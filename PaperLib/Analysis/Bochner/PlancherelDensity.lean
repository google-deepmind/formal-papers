module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

import PaperLib.Analysis.Fourier.BochnerPlancherel
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Bochner.CharFun.Inversion

/-!
# Plancherel $L^2$ Absolute Continuity and Density Energy Theorem

A finite Borel measure `μ` on `ℝ` has square-integrable characteristic function
`MemLp (charFun μ) 2 volume` (equivalently `Integrable (fun ξ ↦ ‖charFun μ ξ‖ ^ 2) volume`) if and
only if `μ` is absolutely continuous with respect to Lebesgue measure (`μ ≪ volume`) and its
Radon–Nikodym derivative `x ↦ (μ.rnDeriv volume x).toReal` belongs to $L^2(\mathbb{R})$, in which
case the Plancherel energy identity holds:
$$\int_{\mathbb{R}} \left(\frac{\mathrm{d}\mu}{\mathrm{d}x}(x)\right)^2 \mathrm{d}x
  = \frac{1}{2\pi} \int_{\mathbb{R}} |\hat{\mu}(\xi)|^2 \,\mathrm{d}\xi.$$

This strictly extends classical $L^1$ Fourier inversion (`Measure.eq_withDensity_charFunDensity`)
to discontinuous $L^2$ densities (Mattila, *Geometry of Sets and Measures in Euclidean Spaces*,
Chapter 3; Kahane) via Gaussian convolution regularization `μ ∗ gaussianReal 0 ((n + 1)⁻¹)`, the
unitary Bochner–Plancherel equivalence `Lp.bochnerPlancherelEquiv`, Fatou's lemma along an
almost-everywhere convergent subsequence, and `Measure.ext_of_charFun`.

## Main declarations

* `MeasureTheory.memLp_charFun_two_iff_integrable_norm_sq`: equivalence between
  `MemLp (charFun μ) 2 volume` and `Integrable (fun ξ ↦ ‖charFun μ ξ‖ ^ 2) volume`.
* `MeasureTheory.eq_withDensity_ofReal_rnDeriv`, `MeasureTheory.charFun_eq_integral_rnDeriv`,
  `MeasureTheory.memLp_charFun_two_of_absolutelyContinuous`: Radon–Nikodym reconstruction, Fourier
  representation of `charFun μ`, and forward $L^2$ membership for `μ ≪ volume`.
* `MeasureTheory.absolutelyContinuous_of_memLp_charFun_two`,
  `MeasureTheory.memLp_rnDeriv_of_memLp_charFun_two`: converse absolute continuity and $L^2$
  Radon–Nikodym regularity from `MemLp (charFun μ) 2 volume`.
* `MeasureTheory.memLp_charFun_two_iff`, `MeasureTheory.integrable_norm_charFun_sq_iff`: full
  two-way Plancherel $L^2$ characterizations.
* `MeasureTheory.integral_sq_rnDeriv_eq_inv_two_pi_mul_integral_norm_charFun_sq`,
  `MeasureTheory.integral_sq_rnDeriv_eq_inv_two_pi_mul_integral_norm_charFun_sq_of_ac`: Plancherel
  energy identity `∫ x, ((μ.rnDeriv volume x).toReal) ^ 2 = (2 * π)⁻¹ * ∫ ξ, ‖charFun μ ξ‖ ^ 2`.
* `MeasureTheory.memLp_charFun_two_of_norm_le_div_one_add_abs_rpow`,
  `MeasureTheory.absolutelyContinuous_and_memLp_rnDeriv_of_norm_le_div_one_add_abs_rpow`:
  algebraic decay corollary for `M > 1 / 2`.
* `MeasureTheory.isProbabilityMeasure_half_smul_restrict_Icc`,
  `MeasureTheory.memLp_charFun_half_smul_restrict_Icc`,
  `MeasureTheory.not_integrable_charFun_half_smul_restrict_Icc`,
  `MeasureTheory.integral_sq_rnDeriv_half_smul_restrict_Icc`,
  `MeasureTheory.integral_sq_rnDeriv_half_smul_restrict_Icc_pos`,
  `MeasureTheory.exists_probabilityMeasure_memLp_charFun_two_not_integrable`: compactly supported
  uniform law in $L^2 \setminus L^1$ with positive $L^2$ density energy.
* `MeasureTheory.not_absolutelyContinuous_dirac_zero_volume`,
  `MeasureTheory.not_memLp_charFun_dirac_zero_two`,
  `MeasureTheory.exists_probabilityMeasure_not_memLp_charFun_two`: Dirac sharpness counterexample.

## References

* Balázs Bárány, Michał Rams, *Smoothness of random self-similar measures on the line and the
  existence of interior points*, arXiv:2412.06008 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal Real Topology

namespace MeasureTheory

/-! ### Square-integrability of characteristic functions and forward density transform -/

/-- For any $s$-finite Borel measure `μ` on `ℝ`, `charFun μ` belongs to $L^2(\mathbb{R})$ if and
only if its squared modulus `ξ ↦ ‖charFun μ ξ‖ ^ 2` is Lebesgue integrable on `ℝ`. -/
theorem memLp_charFun_two_iff_integrable_norm_sq {μ : Measure ℝ} [SFinite μ] :
    MemLp (charFun μ) 2 (volume : Measure ℝ) ↔
      Integrable (fun ξ : ℝ ↦ ‖charFun μ ξ‖ ^ 2) volume :=
  memLp_two_iff_integrable_sq_norm stronglyMeasurable_charFun.aestronglyMeasurable

/-- A finite Borel measure `μ` on `ℝ` that is absolutely continuous with respect to Lebesgue
measure equals `volume.withDensity (fun x ↦ ENNReal.ofReal ((μ.rnDeriv volume x).toReal))`. -/
theorem eq_withDensity_ofReal_rnDeriv {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≪ volume) :
    μ = volume.withDensity fun x ↦ ENNReal.ofReal ((μ.rnDeriv volume x).toReal) := by
  have hae : (fun x ↦ ENNReal.ofReal ((μ.rnDeriv volume x).toReal)) =ᵐ[volume]
      μ.rnDeriv volume := by
    filter_upwards [Measure.rnDeriv_ne_top μ volume] with x hx
    exact ENNReal.ofReal_toReal hx
  rw [withDensity_congr_ae hae, Measure.withDensity_rnDeriv_eq μ volume hμ]

/-- If `μ` is a finite Borel measure on `ℝ` with `μ ≪ volume`, its characteristic function is the
Fourier integral of its real Radon–Nikodym density `x ↦ (μ.rnDeriv volume x).toReal`. -/
theorem charFun_eq_integral_rnDeriv {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ ≪ volume) (ξ : ℝ) :
    charFun μ ξ =
      ∫ x : ℝ, Complex.exp (↑ξ * ↑x * Complex.I) * ((μ.rnDeriv volume x).toReal : ℂ) := by
  rw [charFun_apply_real, ← integral_rnDeriv_smul hμ]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [Complex.real_smul, mul_comm]

private lemma memLp_complex_ofReal {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    MemLp (fun x : ℝ ↦ (f x : ℂ)) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable)]
  simp_rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact hf.integrable_sq

private lemma charFun_withDensity_ofReal {f : ℝ → ℝ} (hf₁ : Integrable f volume)
    (hf_nonneg : 0 ≤ᵐ[volume] f) (ξ : ℝ) :
    charFun (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) ξ =
      ∫ x : ℝ, Complex.exp (↑ξ * ↑x * Complex.I) * (f x : ℂ) := by
  rw [charFun_apply_real,
    integral_withDensity_eq_integral_toReal_smul₀
      hf₁.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hf_nonneg] with x hx
  simp only [ENNReal.toReal_ofReal hx, Complex.real_smul, mul_comm]

private lemma fourier_density_eq_sqrt_two_pi_smul_bochnerFourierInv (f : ℝ → ℝ) (ξ : ℝ) :
    (∫ x : ℝ, Complex.exp (↑ξ * ↑x * Complex.I) * (f x : ℂ)) =
      ((2 * π) ^ ((1 : ℝ) / 2) : ℝ) • bochnerFourierInv (fun x : ℝ ↦ (f x : ℂ)) ξ := by
  rw [bochnerFourierInv_def, Module.finrank_self, smul_smul]
  have hpos : (0 : ℝ) < 2 * π := by positivity
  have hmul : (2 * π) ^ ((1 : ℝ) / 2) * (2 * π) ^ (-(1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hpos]; norm_num
  rw [Nat.cast_one, hmul, one_smul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul]
  congr 2
  rw [RCLike.inner_apply, conj_trivial]
  push_cast; ring

private lemma memLp_and_plancherel_withDensity_ofReal {f : ℝ → ℝ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) (hf_nonneg : 0 ≤ᵐ[volume] f) :
    let ν := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
    MemLp (charFun ν) 2 volume ∧
      (∀ hφ : MemLp (charFun ν) 2 volume,
        (Lp.bochnerPlancherelEquiv ℝ ℂ).symm
            ((memLp_complex_ofReal hf₂).toLp (fun x : ℝ ↦ (f x : ℂ))) =
          (((2 * π) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) • hφ.toLp (charFun ν)) ∧
      ∫ x : ℝ, (f x) ^ 2 = (2 * π)⁻¹ * ∫ ξ : ℝ, ‖charFun ν ξ‖ ^ 2 := by
  intro ν
  let g : ℝ → ℂ := fun x ↦ (f x : ℂ)
  have hg₁ : Integrable g volume := hf₁.ofReal
  have hg₂ : MemLp g 2 volume := memLp_complex_ofReal hf₂
  have hchar_eq (ξ : ℝ) :
      charFun ν ξ = ((2 * π) ^ ((1 : ℝ) / 2) : ℝ) • bochnerFourierInv g ξ := by
    rw [charFun_withDensity_ofReal hf₁ hf_nonneg ξ,
      fourier_density_eq_sqrt_two_pi_smul_bochnerFourierInv]
  have hbf_inv_two : MemLp (bochnerFourierInv g) 2 volume := by
    rw [funext (bochnerFourierInv_eq_bochnerFourier_neg g)]
    simpa using (hg₁.memLp_bochnerFourier_two hg₂).unitaryDilate (c := -1) (by norm_num)
  have hφ_two : MemLp (charFun ν) 2 volume := by
    rw [funext hchar_eq]
    exact hbf_inv_two.const_smul ((2 * π) ^ ((1 : ℝ) / 2) : ℝ)
  have hpos : (0 : ℝ) < 2 * π := by positivity
  have hsymm_eq (hφ : MemLp (charFun ν) 2 volume) :
      (Lp.bochnerPlancherelEquiv ℝ ℂ).symm (hg₂.toLp g) =
        (((2 * π) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) • hφ.toLp (charFun ν) := by
    apply Lp.ext_iff.mpr
    have hmul : (2 * π) ^ (-(1 : ℝ) / 2) * (2 * π) ^ ((1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hpos]; norm_num
    filter_upwards [hg₁.coeFn_bochnerPlancherelEquiv_symm_toLp hg₂,
      Lp.coeFn_smul (((2 * π) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) (hφ.toLp (charFun ν)),
      hφ.coeFn_toLp] with ξ hξ1 hξ2 hξ3
    rw [hξ1, hξ2, Pi.smul_apply, hξ3, hchar_eq ξ, ← Complex.coe_smul, smul_smul,
      ← Complex.ofReal_mul, hmul, Complex.ofReal_one, one_smul]
  have henergy : ∫ x : ℝ, (f x) ^ 2 = (2 * π)⁻¹ * ∫ ξ : ℝ, ‖charFun ν ξ‖ ^ 2 := by
    have hsq_scale : (((2 * π) ^ ((1 : ℝ) / 2)) ^ 2 : ℝ) = 2 * π := by
      rw [← Real.rpow_natCast ((2 * π) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hpos.le]; norm_num
    have hchar_norm (ξ : ℝ) : ‖charFun ν ξ‖ ^ 2 = (2 * π) * ‖bochnerFourier g (-ξ)‖ ^ 2 := by
      rw [hchar_eq ξ, bochnerFourierInv_eq_bochnerFourier_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hpos _), mul_pow, hsq_scale]
    have hint_char : ∫ ξ : ℝ, ‖charFun ν ξ‖ ^ 2 =
        (2 * π) * ∫ ξ : ℝ, ‖bochnerFourier g ξ‖ ^ 2 := by
      simp_rw [hchar_norm, integral_const_mul]
      exact congrArg ((2 * π) * ·)
        (integral_neg_eq_self (fun ξ : ℝ ↦ ‖bochnerFourier g ξ‖ ^ 2) volume)
    rw [hint_char, hg₁.integral_norm_sq_bochnerFourier_eq hg₂, inv_mul_cancel_left₀ hpos.ne']
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [g]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact ⟨hφ_two, hsymm_eq, henergy⟩

/-- **Forward Plancherel $L^2$ theorem**: if `μ` is a finite Borel measure on `ℝ` with
`μ ≪ volume` and `MemLp (fun x ↦ (μ.rnDeriv volume x).toReal) 2 volume`, then
`MemLp (charFun μ) 2 volume`. -/
theorem memLp_charFun_two_of_absolutelyContinuous {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ ≪ volume) (hrn : MemLp (fun x : ℝ ↦ (μ.rnDeriv volume x).toReal) 2 volume) :
    MemLp (charFun μ) 2 (volume : Measure ℝ) := by
  obtain ⟨hmem, -, -⟩ := memLp_and_plancherel_withDensity_ofReal Measure.integrable_toReal_rnDeriv
    hrn (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
  rwa [← eq_withDensity_ofReal_rnDeriv hμ] at hmem

/-- **Plancherel energy identity** under `μ ≪ volume` and $L^2$ Radon–Nikodym density. -/
theorem integral_sq_rnDeriv_eq_inv_two_pi_mul_integral_norm_charFun_sq_of_ac
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≪ volume)
    (hrn : MemLp (fun x : ℝ ↦ (μ.rnDeriv volume x).toReal) 2 volume) :
    ∫ x : ℝ, ((μ.rnDeriv volume x).toReal) ^ 2 =
      (2 * π)⁻¹ * ∫ ξ : ℝ, ‖charFun μ ξ‖ ^ 2 := by
  obtain ⟨-, -, henergy⟩ := memLp_and_plancherel_withDensity_ofReal
    Measure.integrable_toReal_rnDeriv hrn (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
  rwa [← eq_withDensity_ofReal_rnDeriv hμ] at henergy

/-! ### Converse Gaussian-regularization $L^2$ inversion -/

private noncomputable def regVar (n : ℕ) : ℝ≥0 := ⟨((n : ℝ) + 1)⁻¹, by positivity⟩

private lemma regVar_ne_zero (n : ℕ) : regVar n ≠ 0 := fun h ↦
  inv_ne_zero (by positivity) (congrArg NNReal.toReal h : ((n : ℝ) + 1)⁻¹ = 0)

private lemma charFun_conv_gaussianReal_regVar (μ : Measure ℝ) [IsFiniteMeasure μ]
    (n : ℕ) (ξ : ℝ) :
    charFun (μ ∗ gaussianReal 0 (regVar n)) ξ =
      charFun μ ξ * (Real.exp (-((regVar n : ℝ) * ξ ^ 2 / 2)) : ℂ) := by
  rw [charFun_conv, charFun_gaussianReal]
  congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Complex.ofReal_exp]
  push_cast; rfl

private lemma conv_gaussianReal_univ (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) :
    (μ ∗ gaussianReal 0 (regVar n)) Set.univ = μ Set.univ := by
  have h0 : charFun (μ ∗ gaussianReal 0 (regVar n)) 0 = charFun μ 0 := by
    rw [charFun_conv_gaussianReal_regVar]; simp
  simp only [charFun_zero, Complex.ofReal_inj] at h0
  rwa [measureReal_def, measureReal_def,
    ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at h0

private lemma integrable_charFun_conv_gaussianReal (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) :
    Integrable (charFun (μ ∗ gaussianReal 0 (regVar n))) volume := by
  have hb : (0 : ℝ) < (regVar n : ℝ) / 2 := by
    have hv : (0 : ℝ) < regVar n := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (regVar_ne_zero n))
    positivity
  have hgauss : Integrable (fun ξ : ℝ ↦ Real.exp (-((regVar n : ℝ) / 2 * ξ ^ 2))) volume := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq hb
  refine (hgauss.const_mul (μ.real Set.univ)).mono' stronglyMeasurable_charFun.aestronglyMeasurable
    (ae_of_all _ fun ξ ↦ ?_)
  rw [charFun_conv_gaussianReal_regVar, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _),
    show -((regVar n : ℝ) * ξ ^ 2 / 2) = -((regVar n : ℝ) / 2 * ξ ^ 2) by ring]
  exact mul_le_mul_of_nonneg_right (norm_charFun_le ξ) (Real.exp_nonneg _)

private lemma memLp_and_tendsto_charFun_conv_gaussianReal {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hφ : MemLp (charFun μ) 2 volume) :
    ∃ hφ_n : ∀ n : ℕ, MemLp (charFun (μ ∗ gaussianReal 0 (regVar n))) 2 volume,
      Tendsto (fun n : ℕ ↦ (hφ_n n).toLp (charFun (μ ∗ gaussianReal 0 (regVar n))))
        atTop (𝓝 (hφ.toLp (charFun μ))) := by
  have hexp_le_one (n : ℕ) (ξ : ℝ) : Real.exp (-((regVar n : ℝ) * ξ ^ 2 / 2)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    linarith [mul_nonneg (NNReal.coe_nonneg (regVar n)) (sq_nonneg ξ)]
  have hφ_n (n : ℕ) : MemLp (charFun (μ ∗ gaussianReal 0 (regVar n))) 2 volume := by
    refine hφ.norm.mono' stronglyMeasurable_charFun.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    rw [charFun_conv_gaussianReal_regVar, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (hexp_le_one n ξ)
  refine ⟨hφ_n, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have hnorm_sq (n : ℕ) :
      ‖(hφ_n n).toLp (charFun (μ ∗ gaussianReal 0 (regVar n))) - hφ.toLp (charFun μ)‖ ^ 2 =
        ∫ ξ : ℝ, ‖charFun (μ ∗ gaussianReal 0 (regVar n)) ξ - charFun μ ξ‖ ^ 2 := by
    let d := (hφ_n n).toLp (charFun (μ ∗ gaussianReal 0 (regVar n))) - hφ.toLp (charFun μ)
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) d, L2.inner_def, ← integral_re (L2.integrable_inner d d)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((hφ_n n).toLp _) (hφ.toLp _), (hφ_n n).coeFn_toLp,
      hφ.coeFn_toLp] with ξ hsub h1 h2
    dsimp only [d] at hsub ⊢
    rw [inner_self_eq_norm_sq (𝕜 := ℂ) (d ξ), hsub, Pi.sub_apply, h1, h2]
  have hmeas_diff (n : ℕ) : AEStronglyMeasurable
      (fun ξ : ℝ ↦ ‖charFun (μ ∗ gaussianReal 0 (regVar n)) ξ - charFun μ ξ‖ ^ 2) volume :=
    ((stronglyMeasurable_charFun.sub stronglyMeasurable_charFun).norm.pow 2).aestronglyMeasurable
  have hbound_diff (n : ℕ) : ∀ᵐ ξ ∂volume,
      ‖‖charFun (μ ∗ gaussianReal 0 (regVar n)) ξ - charFun μ ξ‖ ^ 2‖ ≤ ‖charFun μ ξ‖ ^ 2 := by
    refine ae_of_all _ fun ξ ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), charFun_conv_gaussianReal_regVar,
      show charFun μ ξ * (Real.exp (-((regVar n : ℝ) * ξ ^ 2 / 2)) : ℂ) - charFun μ ξ =
        charFun μ ξ * ((Real.exp (-((regVar n : ℝ) * ξ ^ 2 / 2)) - 1 : ℝ) : ℂ) by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have h0 : 0 < Real.exp (-((regVar n : ℝ) * ξ ^ 2 / 2)) := Real.exp_pos _
    have h1 : Real.exp (-((regVar n : ℝ) * ξ ^ 2 / 2)) ≤ 1 := hexp_le_one n ξ
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith)
  have hpt_tendsto : ∀ᵐ ξ ∂volume,
      Tendsto (fun n : ℕ ↦ ‖charFun (μ ∗ gaussianReal 0 (regVar n)) ξ - charFun μ ξ‖ ^ 2)
        atTop (𝓝 0) := by
    refine ae_of_all _ fun ξ ↦ ?_
    have hv_zero : Tendsto (fun n : ℕ ↦ (regVar n : ℝ)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hexp_one : Tendsto (fun n : ℕ ↦ Real.exp (-((regVar n : ℝ) * ξ ^ 2 / 2)))
        atTop (𝓝 1) := by
      have harg : Tendsto (fun n : ℕ ↦ -((regVar n : ℝ) * ξ ^ 2 / 2)) atTop (𝓝 0) := by
        simpa using ((hv_zero.mul_const (ξ ^ 2)).div_const 2).neg
      have hcomp := (Real.continuous_exp.tendsto 0).comp harg
      rwa [Real.exp_zero] at hcomp
    have hsub_zero : Tendsto
        (fun n : ℕ ↦ ‖charFun (μ ∗ gaussianReal 0 (regVar n)) ξ - charFun μ ξ‖ ^ 2)
        atTop (𝓝 (‖charFun μ ξ * (1 : ℂ) - charFun μ ξ‖ ^ 2)) := by
      simp_rw [charFun_conv_gaussianReal_regVar]
      exact (((tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
        hexp_one)).sub tendsto_const_nhds).norm.pow 2)
    simpa using hsub_zero
  have hint_tendsto : Tendsto
      (fun n : ℕ ↦ ∫ ξ : ℝ, ‖charFun (μ ∗ gaussianReal 0 (regVar n)) ξ - charFun μ ξ‖ ^ 2)
      atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖charFun μ ξ‖ ^ 2)
      hmeas_diff (memLp_charFun_two_iff_integrable_norm_sq.mp hφ) hbound_diff hpt_tendsto
  filter_upwards [hint_tendsto.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with n hn
  rw [dist_eq_norm]
  rw [← hnorm_sq n] at hn
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hn

private lemma exists_nonneg_limit_of_tendsto_Lp {f_n : ℕ → ℝ → ℝ}
    (hf_n_nonneg : ∀ n x, 0 ≤ f_n n x) (hf_n_cont : ∀ n, Continuous (f_n n))
    (hf_n_two : ∀ n, MemLp (f_n n) 2 volume) {M : ℝ≥0∞} (hM : M < ⊤)
    (hf_n_lint : ∀ n, ∫⁻ x : ℝ, ENNReal.ofReal (f_n n x) = M)
    {G : Lp ℂ 2 volume}
    (hG_tendsto : Tendsto (fun n ↦
      (memLp_complex_ofReal (hf_n_two n)).toLp (fun x : ℝ ↦ (f_n n x : ℂ))) atTop (𝓝 G)) :
    ∃ f : ℝ → ℝ, (∀ x, 0 ≤ f x) ∧ Integrable f volume ∧ MemLp f 2 volume ∧
      ∫⁻ x : ℝ, ENNReal.ofReal (f x) < ⊤ ∧
      (∀ hf₂ : MemLp f 2 volume,
        (memLp_complex_ofReal hf₂).toLp (fun x : ℝ ↦ (f x : ℂ)) = G) := by
  obtain ⟨ns, -, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hG_tendsto).exists_seq_tendsto_ae
  have hGn_coe_all : ∀ᵐ x ∂volume, ∀ k : ℕ,
      ((memLp_complex_ofReal (hf_n_two (ns k))).toLp (fun y : ℝ ↦ (f_n (ns k) y : ℂ))) x =
        (f_n (ns k) x : ℂ) :=
    ae_all_iff.mpr fun k ↦ (memLp_complex_ofReal (hf_n_two (ns k))).coeFn_toLp
  let f : ℝ → ℝ := fun x ↦ max 0 (G x).re
  have hf_nonneg (x : ℝ) : 0 ≤ f x := le_max_left 0 _
  have hf_meas : AEStronglyMeasurable f volume :=
    aestronglyMeasurable_const.sup
      (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable G))
  have hfn_tendsto_f : ∀ᵐ x ∂volume,
      Tendsto (fun k : ℕ ↦ f_n (ns k) x) atTop (𝓝 (f x)) ∧ (f x : ℂ) = G x := by
    filter_upwards [hns_ae, hGn_coe_all] with x hx hcoe
    have hre_lim : Tendsto (fun k : ℕ ↦ f_n (ns k) x) atTop (𝓝 (G x).re) :=
      (Complex.continuous_re.continuousAt.tendsto.comp hx).congr fun k ↦ by
        rw [Function.comp_apply, hcoe k, Complex.ofReal_re]
    have him_lim : Tendsto (fun k : ℕ ↦ (0 : ℝ)) atTop (𝓝 (G x).im) :=
      (Complex.continuous_im.continuousAt.tendsto.comp hx).congr fun k ↦ by
        rw [Function.comp_apply, hcoe k, Complex.ofReal_im]
    have him_zero : (G x).im = 0 := tendsto_nhds_unique him_lim tendsto_const_nhds
    have hf_eq : f x = (G x).re := max_eq_right (ge_of_tendsto' hre_lim fun k ↦ hf_n_nonneg _ x)
    refine ⟨hf_eq ▸ hre_lim, Complex.ext ?_ ?_⟩
    · rw [Complex.ofReal_re, hf_eq]
    · rw [Complex.ofReal_im, him_zero]
  have hf_two : MemLp f 2 volume := by
    refine (Complex.reCLM.comp_memLp G).congr_norm hf_meas (hfn_tendsto_f.mono fun x hx ↦ ?_)
    have hre : f x = (G x).re := by simpa using congrArg Complex.re hx.2
    dsimp only [Function.comp_apply, Complex.reCLM_apply]
    rw [hre]
  have hf_lint_lt_top : ∫⁻ x : ℝ, ENNReal.ofReal (f x) < ⊤ := by
    have hae_liminf : (fun x : ℝ ↦ ENNReal.ofReal (f x)) =ᵐ[volume]
        fun x : ℝ ↦ liminf (fun k : ℕ ↦ ENNReal.ofReal (f_n (ns k) x)) atTop := by
      filter_upwards [hfn_tendsto_f] with x hx
      exact ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx.1).liminf_eq).symm
    calc ∫⁻ x : ℝ, ENNReal.ofReal (f x)
        = ∫⁻ x : ℝ, liminf (fun k : ℕ ↦ ENNReal.ofReal (f_n (ns k) x)) atTop :=
          lintegral_congr_ae hae_liminf
      _ ≤ liminf (fun k : ℕ ↦ ∫⁻ x : ℝ, ENNReal.ofReal (f_n (ns k) x)) atTop :=
          lintegral_liminf_le' fun k ↦ (hf_n_cont (ns k)).measurable.ennreal_ofReal.aemeasurable
      _ = M := by simp_rw [hf_n_lint, liminf_const]
      _ < ⊤ := hM
  have hf_int : Integrable f volume :=
    ⟨hf_meas, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf_nonneg)).mpr hf_lint_lt_top⟩
  refine ⟨f, hf_nonneg, hf_int, hf_two, hf_lint_lt_top, fun hf₂ ↦ Lp.ext_iff.mpr ?_⟩
  filter_upwards [(memLp_complex_ofReal hf₂).coeFn_toLp, hfn_tendsto_f] with x hx1 hx2
  rw [hx1, hx2.2]

private lemma exists_nonneg_integrable_memLp_two_eq_withDensity {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hφ : MemLp (charFun μ) 2 volume) :
    ∃ f : ℝ → ℝ, (∀ x, 0 ≤ f x) ∧ Integrable f volume ∧ MemLp f 2 volume ∧
      μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x) := by
  let μ_n : ℕ → Measure ℝ := fun n ↦ μ ∗ gaussianReal 0 (regVar n)
  let f_n : ℕ → ℝ → ℝ := fun n ↦ (μ_n n).charFunDensity
  have hf_n_nonneg (n : ℕ) (x : ℝ) : 0 ≤ f_n n x := Measure.charFunDensity_nonneg x
  have hf_n_cont (n : ℕ) : Continuous (f_n n) := Measure.continuous_charFunDensity
  have hμ_n_eq (n : ℕ) : μ_n n = volume.withDensity fun x ↦ ENNReal.ofReal (f_n n x) :=
    Measure.eq_withDensity_charFunDensity (integrable_charFun_conv_gaussianReal μ n)
  have hf_n_lint (n : ℕ) : ∫⁻ x : ℝ, ENNReal.ofReal (f_n n x) = μ Set.univ := by
    have huniv := congrArg (fun ν : Measure ℝ ↦ ν Set.univ) (hμ_n_eq n)
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      conv_gaussianReal_univ] at huniv
    exact huniv.symm
  have hf_n_int (n : ℕ) : Integrable (f_n n) volume := by
    refine ⟨(hf_n_cont n).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (hf_n_nonneg n)), hf_n_lint n]
    exact measure_lt_top μ Set.univ
  have hf_n_two (n : ℕ) : MemLp (f_n n) 2 volume := by
    rw [memLp_two_iff_integrable_sq (hf_n_cont n).aestronglyMeasurable]
    refine ((hf_n_int n).const_mul ((2 * π)⁻¹ * ∫ t : ℝ, ‖charFun (μ_n n) t‖)).mono'
      (((hf_n_cont n).pow 2).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (Measure.charFunDensity_le (μ_n n) x) (hf_n_nonneg n x)
  obtain ⟨hφ_n, hΦ_tendsto⟩ := memLp_and_tendsto_charFun_conv_gaussianReal hφ
  let U := Lp.bochnerPlancherelEquiv ℝ ℂ
  let c : ℂ := (((2 * π) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)
  have hGn_eq (n : ℕ) :
      (memLp_complex_ofReal (hf_n_two n)).toLp (fun x : ℝ ↦ (f_n n x : ℂ)) =
        c • U ((hφ_n n).toLp (charFun (μ_n n))) := by
    obtain ⟨hφ_wd, hsymm, -⟩ := memLp_and_plancherel_withDensity_ofReal (hf_n_int n) (hf_n_two n)
      (ae_of_all _ (hf_n_nonneg n))
    have hsymm_n := hsymm hφ_wd
    have heq_toLp : hφ_wd.toLp (charFun (volume.withDensity fun x ↦ ENNReal.ofReal (f_n n x))) =
        (hφ_n n).toLp (charFun (μ_n n)) := by
      apply Lp.ext_iff.mpr
      filter_upwards [hφ_wd.coeFn_toLp, (hφ_n n).coeFn_toLp] with ξ h1 h2
      rw [h1, h2]
      exact congrFun (congrArg charFun (hμ_n_eq n).symm) ξ
    rw [heq_toLp] at hsymm_n
    exact U.symm.injective (hsymm_n.trans (by rw [map_smul, U.symm_apply_apply]))
  let G : Lp ℂ 2 volume := c • U (hφ.toLp (charFun μ))
  have hG_tendsto : Tendsto
      (fun n ↦ (memLp_complex_ofReal (hf_n_two n)).toLp (fun x : ℝ ↦ (f_n n x : ℂ)))
      atTop (𝓝 G) := by
    simp_rw [hGn_eq]
    exact ((U.continuous.tendsto _).comp hΦ_tendsto).const_smul c
  obtain ⟨f, hf_nonneg, hf_int, hf_two, hf_lint_lt_top, htoLp_f⟩ :=
    exists_nonneg_limit_of_tendsto_Lp hf_n_nonneg hf_n_cont hf_n_two (measure_lt_top μ Set.univ)
      hf_n_lint hG_tendsto
  let ν : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hf_lint_lt_top
  obtain ⟨hφν, hsymm_ν, -⟩ :=
    memLp_and_plancherel_withDensity_ofReal hf_int hf_two (ae_of_all _ hf_nonneg)
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne'
  have htoLp_char_eq : hφν.toLp (charFun ν) = hφ.toLp (charFun μ) := by
    refine smul_right_injective (Lp ℂ 2 volume) hc_ne ?_
    have hs := hsymm_ν hφν
    rw [htoLp_f hf_two, show U.symm G = c • hφ.toLp (charFun μ) by
      dsimp only [G]; rw [map_smul, U.symm_apply_apply]] at hs
    exact hs.symm
  have hchar_ae : charFun ν =ᵐ[volume] charFun μ :=
    hφν.coeFn_toLp.symm.trans ((Lp.ext_iff.mp htoLp_char_eq).trans hφ.coeFn_toLp)
  have hμ_eq_ν : μ = ν :=
    Measure.ext_of_charFun (Measure.eq_of_ae_eq hchar_ae continuous_charFun continuous_charFun).symm
  exact ⟨f, hf_nonneg, hf_int, hf_two, hμ_eq_ν⟩

/-- **Converse Plancherel absolute continuity**: if `μ` is a finite Borel measure on `ℝ` with
`MemLp (charFun μ) 2 volume`, then `μ` is absolutely continuous with respect to Lebesgue
measure. -/
theorem absolutelyContinuous_of_memLp_charFun_two {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hφ : MemLp (charFun μ) 2 (volume : Measure ℝ)) :
    μ ≪ volume := by
  obtain ⟨f, -, -, -, hμ_eq⟩ := exists_nonneg_integrable_memLp_two_eq_withDensity hφ
  rw [hμ_eq]
  exact withDensity_absolutelyContinuous volume _

/-- **Converse Plancherel $L^2$ Radon–Nikodym regularity**: if `μ` is a finite Borel measure on `ℝ`
with `MemLp (charFun μ) 2 volume`, then `x ↦ (μ.rnDeriv volume x).toReal` belongs to
$L^2(\mathbb{R})$. -/
theorem memLp_rnDeriv_of_memLp_charFun_two {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hφ : MemLp (charFun μ) 2 (volume : Measure ℝ)) :
    MemLp (fun x : ℝ ↦ (μ.rnDeriv volume x).toReal) 2 volume := by
  obtain ⟨f, hf_nn, hf_int, hf_two, hμ_eq⟩ :=
    exists_nonneg_integrable_memLp_two_eq_withDensity hφ
  have hrn_ae : μ.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (f x) := by
    rw [hμ_eq]
    exact Measure.rnDeriv_withDensity₀ volume
      hf_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  refine hf_two.ae_eq ?_
  filter_upwards [hrn_ae] with x hx
  rw [hx, ENNReal.toReal_ofReal (hf_nn x)]

/-- **Plancherel $L^2$ Absolute Continuity Characterization** (Mattila / Kahane): for a finite Borel
measure `μ` on `ℝ`, `MemLp (charFun μ) 2 volume` holds if and only if `μ ≪ volume` and its
Radon–Nikodym density `x ↦ (μ.rnDeriv volume x).toReal` belongs to $L^2(\mathbb{R})$. -/
theorem memLp_charFun_two_iff {μ : Measure ℝ} [IsFiniteMeasure μ] :
    MemLp (charFun μ) 2 (volume : Measure ℝ) ↔
      μ ≪ volume ∧ MemLp (fun x : ℝ ↦ (μ.rnDeriv volume x).toReal) 2 volume :=
  ⟨fun hφ ↦ ⟨absolutelyContinuous_of_memLp_charFun_two hφ,
      memLp_rnDeriv_of_memLp_charFun_two hφ⟩,
    fun ⟨hμ, hrn⟩ ↦ memLp_charFun_two_of_absolutelyContinuous hμ hrn⟩

/-- Squared-modulus integrability form of `memLp_charFun_two_iff`. -/
theorem integrable_norm_charFun_sq_iff {μ : Measure ℝ} [IsFiniteMeasure μ] :
    Integrable (fun ξ : ℝ ↦ ‖charFun μ ξ‖ ^ 2) volume ↔
      μ ≪ volume ∧ MemLp (fun x : ℝ ↦ (μ.rnDeriv volume x).toReal) 2 volume :=
  memLp_charFun_two_iff_integrable_norm_sq.symm.trans memLp_charFun_two_iff

/-- **Plancherel Density Energy Identity**: for any finite Borel measure `μ` on `ℝ` with
`MemLp (charFun μ) 2 volume`,
`∫ x, ((μ.rnDeriv volume x).toReal) ^ 2 = (2 * π)⁻¹ * ∫ ξ, ‖charFun μ ξ‖ ^ 2`. -/
theorem integral_sq_rnDeriv_eq_inv_two_pi_mul_integral_norm_charFun_sq
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hφ : MemLp (charFun μ) 2 (volume : Measure ℝ)) :
    ∫ x : ℝ, ((μ.rnDeriv volume x).toReal) ^ 2 =
      (2 * π)⁻¹ * ∫ ξ : ℝ, ‖charFun μ ξ‖ ^ 2 :=
  integral_sq_rnDeriv_eq_inv_two_pi_mul_integral_norm_charFun_sq_of_ac
    (absolutelyContinuous_of_memLp_charFun_two hφ)
    (memLp_rnDeriv_of_memLp_charFun_two hφ)

/-! ### Algebraic frequency-decay criterion -/

/-- **Algebraic decay criterion for `MemLp (charFun μ) 2 volume`**: if `μ` is a finite Borel
measure on `ℝ` satisfying `‖charFun μ ξ‖ ≤ C / (1 + |ξ|) ^ M` for some `C ≥ 0` and `M > 1 / 2`,
then `MemLp (charFun μ) 2 volume`. -/
theorem memLp_charFun_two_of_norm_le_div_one_add_abs_rpow {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : ∃ C ≥ 0, ∃ M > (1 / 2 : ℝ), ∀ ξ : ℝ, ‖charFun μ ξ‖ ≤ C / (1 + |ξ|) ^ M) :
    MemLp (charFun μ) 2 (volume : Measure ℝ) := by
  rcases h with ⟨C, hC, M, hM, hbound⟩
  have h2M : (Module.finrank ℝ ℝ : ℝ) < 2 * M := by
    rw [Module.finrank_self, Nat.cast_one]; linarith
  have hprof_meas : AEStronglyMeasurable (fun ξ : ℝ ↦ C / (1 + |ξ|) ^ M) volume := by
    refine (continuous_const.div ?_ ?_).aestronglyMeasurable
    · refine (continuous_const.add continuous_abs).rpow_const fun ξ ↦ Or.inl ?_
      exact (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg ξ)).ne'
    · exact fun ξ ↦
        (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg ξ)) M).ne'
  have hprof_mem : MemLp (fun ξ : ℝ ↦ C / (1 + |ξ|) ^ M) 2 volume := by
    rw [memLp_two_iff_integrable_sq hprof_meas]
    refine ((integrable_one_add_norm h2M).const_mul (C ^ 2)).congr (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    have hpos : 0 < 1 + |ξ| := by positivity
    rw [Real.norm_eq_abs, div_pow, div_eq_mul_inv,
      ← Real.rpow_natCast ((1 + |ξ|) ^ M) 2, ← Real.rpow_mul hpos.le, ← Real.rpow_neg hpos.le]
    congr 2; ring
  refine hprof_mem.mono stronglyMeasurable_charFun.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
  have hpos : 0 < 1 + |ξ| := by positivity
  rw [Real.norm_of_nonneg (div_nonneg hC (Real.rpow_nonneg hpos.le M))]
  exact hbound ξ

/-- **Algebraic decay corollary for absolute continuity and $L^2$ density**: if `μ` is a finite
Borel measure on `ℝ` satisfying `‖charFun μ ξ‖ ≤ C / (1 + |ξ|) ^ M` for some `C ≥ 0` and
`M > 1 / 2`, then `μ ≪ volume` and `x ↦ (μ.rnDeriv volume x).toReal` belongs to
$L^2(\mathbb{R})$. -/
theorem absolutelyContinuous_and_memLp_rnDeriv_of_norm_le_div_one_add_abs_rpow
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : ∃ C ≥ 0, ∃ M > (1 / 2 : ℝ), ∀ ξ : ℝ, ‖charFun μ ξ‖ ≤ C / (1 + |ξ|) ^ M) :
    μ ≪ volume ∧ MemLp (fun x : ℝ ↦ (μ.rnDeriv volume x).toReal) 2 volume :=
  memLp_charFun_two_iff.mp (memLp_charFun_two_of_norm_le_div_one_add_abs_rpow h)

/-! ### Non-vacuity and sharpness witnesses -/

private lemma rnDeriv_half_smul_restrict_Icc_ae :
    (fun x : ℝ ↦
        ((((2 : ℝ≥0∞)⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1)).rnDeriv
          volume x).toReal)) =ᵐ[volume]
      (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (2⁻¹ : ℝ)) := by
  let μ₀ : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1)
  let w : ℝ → ℝ≥0∞ := (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (2 : ℝ≥0∞)⁻¹)
  have hw_meas : Measurable w := measurable_const.indicator measurableSet_Icc
  have hμ₀_eq : μ₀ = (volume : Measure ℝ).withDensity w := by
    ext s hs
    rw [smul_apply, Measure.restrict_apply hs, withDensity_apply _ hs, smul_eq_mul,
      ← lintegral_indicator hs]
    have hind : s.indicator w = (s ∩ Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (2 : ℝ≥0∞)⁻¹) := by
      ext x
      by_cases hxs : x ∈ s <;> by_cases hxi : x ∈ Set.Icc (-1 : ℝ) 1 <;> simp [w, hxs, hxi]
    rw [hind, lintegral_indicator (hs.inter measurableSet_Icc), setLIntegral_const]
  have hrn : μ₀.rnDeriv volume =ᵐ[volume] w := hμ₀_eq ▸ Measure.rnDeriv_withDensity volume hw_meas
  filter_upwards [hrn] with x hx
  change (μ₀.rnDeriv volume x).toReal = (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (2⁻¹ : ℝ)) x
  rw [hx]
  by_cases hxi : x ∈ Set.Icc (-1 : ℝ) 1 <;> simp [w, hxi]

/-- The normalized restriction `(2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc (-1 : ℝ) 1)` is a Borel
probability measure on `ℝ`. -/
theorem isProbabilityMeasure_half_smul_restrict_Icc :
    IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1)) := by
  refine ⟨?_⟩
  rw [smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Icc, smul_eq_mul]
  norm_num
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- **Active $L^2$ witness**: the symmetric uniform law on `[-1, 1]` satisfies
`MemLp (charFun ...) 2 volume`. -/
theorem memLp_charFun_half_smul_restrict_Icc :
    MemLp (charFun ((2 : ℝ≥0∞)⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1)))
      2 volume := by
  let μ₀ := (2 : ℝ≥0∞)⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1)
  have hprob : IsProbabilityMeasure μ₀ := isProbabilityMeasure_half_smul_restrict_Icc
  have hac : μ₀ ≪ volume := (Measure.restrict_le_self.absolutelyContinuous).smul_left (2 : ℝ≥0∞)⁻¹
  have hind_mem : MemLp ((Set.Icc (-1 : ℝ) 1).indicator (fun _ : ℝ ↦ (2⁻¹ : ℝ))) 2 volume := by
    rw [memLp_two_iff_integrable_sq (aestronglyMeasurable_const.indicator measurableSet_Icc)]
    have hsq_eq : (fun x : ℝ ↦ ((Set.Icc (-1 : ℝ) 1).indicator (fun _ : ℝ ↦ (2⁻¹ : ℝ)) x) ^ 2) =
        (Set.Icc (-1 : ℝ) 1).indicator (fun _ : ℝ ↦ (4⁻¹ : ℝ)) := by
      ext x; by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hx]; norm_num
    rw [hsq_eq, integrable_indicator_iff measurableSet_Icc]
    refine integrableOn_const (hs := ?_)
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  exact memLp_charFun_two_of_absolutelyContinuous hac
    (hind_mem.ae_eq rnDeriv_half_smul_restrict_Icc_ae.symm)

/-- **$L^2 \setminus L^1$ sharpness witness**: the characteristic function of the symmetric uniform
law on `[-1, 1]` is **not** integrable on `ℝ` (even though it lies in $L^2(\mathbb{R})$), because
any finite measure with integrable characteristic function has a continuous Lebesgue density. -/
theorem not_integrable_charFun_half_smul_restrict_Icc :
    ¬ Integrable (charFun ((2 : ℝ≥0∞)⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1)))
      volume := by
  let μ₀ := (2 : ℝ≥0∞)⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1)
  have hprob : IsProbabilityMeasure μ₀ := isProbabilityMeasure_half_smul_restrict_Icc
  intro hint
  let g : ℝ → ℝ := μ₀.charFunDensity
  have hg_cont : Continuous g := Measure.continuous_charFunDensity
  have hμ₀_eq : μ₀ = volume.withDensity fun x ↦ ENNReal.ofReal (g x) :=
    Measure.eq_withDensity_charFunDensity hint
  have hrn_g : (fun x : ℝ ↦ (μ₀.rnDeriv volume x).toReal) =ᵐ[volume] g := by
    have hrn : μ₀.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (g x) :=
      hμ₀_eq ▸ Measure.rnDeriv_withDensity volume hg_cont.measurable.ennreal_ofReal
    filter_upwards [hrn] with x hx
    rw [hx, ENNReal.toReal_ofReal (Measure.charFunDensity_nonneg x)]
  have hg_ae : g =ᵐ[volume] (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (2⁻¹ : ℝ)) :=
    hrn_g.symm.trans rnDeriv_half_smul_restrict_Icc_ae
  have hg_on_Icc : Set.EqOn g (fun _ ↦ (2⁻¹ : ℝ)) (Set.Icc (-1 : ℝ) 1) := by
    refine Measure.eqOn_Icc_of_ae_eq volume (by norm_num) ?_ hg_cont.continuousOn
      continuousOn_const
    filter_upwards [ae_restrict_of_ae hg_ae,
      self_mem_ae_restrict measurableSet_Icc] with x hx hmem
    rw [hx, Set.indicator_of_mem hmem]
  have hg_on_Ico : Set.EqOn g (fun _ ↦ (0 : ℝ)) (Set.Ico (1 : ℝ) 2) := by
    refine Measure.eqOn_Ico_of_ae_eq volume ?_ hg_cont.continuousOn continuousOn_const
    have hnot1 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by
      simp only [ae_iff, not_ne_iff]; exact measure_singleton (1 : ℝ)
    filter_upwards [ae_restrict_of_ae hg_ae, ae_restrict_of_ae hnot1,
      self_mem_ae_restrict measurableSet_Ico] with x hx hne hmem
    have hx_not_Icc : x ∉ Set.Icc (-1 : ℝ) 1 :=
      fun hc ↦ not_lt_of_ge hc.2 (lt_of_le_of_ne hmem.1 hne.symm)
    rw [hx, Set.indicator_of_notMem hx_not_Icc]
  linarith [hg_on_Icc ⟨by norm_num, le_rfl⟩, hg_on_Ico ⟨le_rfl, by norm_num⟩]

/-- Exact $L^2$ Radon–Nikodym density energy of
`(2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc (-1) 1)`. -/
theorem integral_sq_rnDeriv_half_smul_restrict_Icc :
    ∫ x : ℝ, ((((2 : ℝ≥0∞)⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1)).rnDeriv
        volume x).toReal) ^ 2 = 1 / 2 := by
  have hcongr : ∫ x : ℝ, ((((2 : ℝ≥0∞)⁻¹ •
        (volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1)).rnDeriv volume x).toReal) ^ 2 =
      ∫ x : ℝ, (Set.Icc (-1 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 / 4 : ℝ)) x := by
    refine integral_congr_ae ?_
    filter_upwards [rnDeriv_half_smul_restrict_Icc_ae] with x hx
    rw [hx]
    by_cases hmem : x ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hmem]; norm_num
  rw [hcongr, integral_indicator measurableSet_Icc, setIntegral_const, Measure.real,
    Real.volume_Icc, smul_eq_mul]
  norm_num

/-- Positive $L^2$ Radon–Nikodym density energy of the uniform probability law on `[-1, 1]`. -/
theorem integral_sq_rnDeriv_half_smul_restrict_Icc_pos :
    0 < ∫ x : ℝ, ((((2 : ℝ≥0∞)⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1)).rnDeriv
        volume x).toReal) ^ 2 := by
  rw [integral_sq_rnDeriv_half_smul_restrict_Icc]; norm_num

/-- **Combined non-vacuity witness**: there exists a Borel probability measure `μ` on `ℝ` whose
characteristic function lies in $L^2(\mathbb{R}) \setminus L^1(\mathbb{R})$ with strictly positive
$L^2$ Radon–Nikodym density energy. -/
theorem exists_probabilityMeasure_memLp_charFun_two_not_integrable :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ MemLp (charFun μ) 2 volume ∧
      ¬ Integrable (charFun μ) volume ∧ 0 < ∫ x : ℝ, ((μ.rnDeriv volume x).toReal) ^ 2 :=
  ⟨(2 : ℝ≥0∞)⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1),
    isProbabilityMeasure_half_smul_restrict_Icc, memLp_charFun_half_smul_restrict_Icc,
    not_integrable_charFun_half_smul_restrict_Icc, integral_sq_rnDeriv_half_smul_restrict_Icc_pos⟩

/-- The Dirac point mass `Measure.dirac (0 : ℝ)` is not absolutely continuous with respect to
Lebesgue measure on `ℝ`. -/
theorem not_absolutelyContinuous_dirac_zero_volume :
    ¬ (Measure.dirac (0 : ℝ) ≪ (volume : Measure ℝ)) := by
  intro hac
  have h0 : Measure.dirac (0 : ℝ) {(0 : ℝ)} = 0 := hac (measure_singleton (0 : ℝ))
  simp at h0

/-- The characteristic function of `Measure.dirac (0 : ℝ)` does not belong to $L^2(\mathbb{R})$. -/
theorem not_memLp_charFun_dirac_zero_two :
    ¬ MemLp (charFun (Measure.dirac (0 : ℝ))) 2 (volume : Measure ℝ) := fun hmem ↦
  not_absolutelyContinuous_dirac_zero_volume (absolutelyContinuous_of_memLp_charFun_two hmem)

/-- **Combined negative witness**: there exists a Borel probability measure `μ` on `ℝ` failing both
`MemLp (charFun μ) 2 volume` and `μ ≪ volume`. -/
theorem exists_probabilityMeasure_not_memLp_charFun_two :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ¬ MemLp (charFun μ) 2 volume ∧ ¬ (μ ≪ volume) :=
  ⟨Measure.dirac (0 : ℝ), inferInstance, not_memLp_charFun_dirac_zero_two,
    not_absolutelyContinuous_dirac_zero_volume⟩

end MeasureTheory

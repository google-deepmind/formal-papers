module

public import PaperLib.Probability.CentralLimitTheorem.Edgeworth.Basic
public import PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Kernel
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.Edgeworth.Smoothing
import PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Parseval
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# One-Term Edgeworth Approximation, Cramér's Condition, and Smoothing

Foundational analytic infrastructure for uniform one-term Edgeworth expansions of real probability
distributions under standard Lean axioms:

1. **One-term Edgeworth cumulative approximation**: unit-scale specialization
   `ProbabilityTheory.edgeworthOneTermCDF` of `ProbabilityTheory.edgeworthApprox`, degenerate
   reductions, explicit derivative, uniform Gaussian gap, and uniform Lipschitz regularity across
   all sample sizes `n : ℕ`.
2. **Cramér's nonlattice condition & Riemann–Lebesgue spectral gap**:
   `ProbabilityTheory.IsCramerNonlattice`, threshold characterizations, affine invariance,
   cocompact Riemann–Lebesgue decay for `μ ≪ volume`, coset support rigidity when
   `‖charFun μ s‖ = 1`, and uniform spectral gap on `[δ, ∞)`.
3. **Edgeworth Fourier transform & Fejér–sinc smoothing**: exact Fourier transform of
   `(1 - z ^ 2) * gaussianPDFReal 0 1 z`, Parseval–Fubini convolution identity against
   `ProbabilityTheory.fejerSincKernel`, and Esseen-type smoothing inequality for
   `|cdf ρ x - edgeworthOneTermCDF γ₁ n x|`.

## Main declarations

* `ProbabilityTheory.edgeworthOneTermCDF`: unit-scale specialization
  `edgeworthApprox γ₁ 1 n z = Φ(z) + (γ₁ / (6 √n)) * (1 - z ^ 2) * φ(z)`, with
  `edgeworthOneTermCDF_eq_edgeworthApprox`, `edgeworthApprox_mul_cube_eq_edgeworthOneTermCDF`,
  `edgeworthOneTermCDF_def`, `edgeworthOneTermCDF_zero_left`, `edgeworthOneTermCDF_zero_right`,
  `hasDerivAt_edgeworthOneTermCDF`, `differentiable_edgeworthOneTermCDF`,
  `continuous_edgeworthOneTermCDF`, `deriv_edgeworthOneTermCDF`,
  `abs_one_sub_sq_mul_gaussianPDFReal_le`, `abs_edgeworthOneTermCDF_sub_cdf_le`,
  `abs_edgeworthOneTermCDF_sub_le`, and `lipschitzWith_edgeworthOneTermCDF`.
* `ProbabilityTheory.IsCramerNonlattice`: Cramér's nonlattice condition
  `limsup_{t → +∞} ‖charFun μ t‖ < 1`, with `isCramerNonlattice_def`, `isCramerNonlattice_iff`,
  `isCramerNonlattice_iff_abs_ge`, `isCramerNonlattice_map_affine_iff`,
  `isCramerNonlattice_map_affine`, `tendsto_charFun_nhds_zero_of_absolutelyContinuous`,
  `isCramerNonlattice_of_absolutelyContinuous`, `isCramerNonlattice_withDensity`,
  `isCramerNonlattice_withDensity_ofReal`, `ae_mem_coset_of_norm_charFun_eq_one`,
  `norm_charFun_lt_one_of_isCramerNonlattice`, and
  `exists_lt_one_norm_charFun_le_of_isCramerNonlattice`.
* `ProbabilityTheory.integrable_one_sub_sq_mul_gaussianPDFReal`,
  `ProbabilityTheory.integral_cexp_I_mul_one_sub_sq_mul_gaussianPDFReal`,
  `ProbabilityTheory.ofReal_integral_cdf_sub_edgeworthOneTermCDF_mul_fejerSincKernel`,
  `ProbabilityTheory.abs_cdf_sub_edgeworthOneTermCDF_le_of_integrableOn_Ioc`: exact Fourier
  transform, Parseval–Fubini identity, and Esseen smoothing inequality for the one-term Edgeworth
  approximation.

## References

* Shaul K. Bar-Lev, Linard Hoessly, *Exact two-sided p-values in natural exponential families:
  coincidence, non-uniqueness, and sample-size stability*, arXiv:2608.28221 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate ENNReal NNReal Topology FourierTransform

namespace ProbabilityTheory

/-! ### 1. One-Term Edgeworth Cumulative Approximation and Regularity -/

/-- One-term Edgeworth cumulative approximation:
`Φ(z) + (γ₁ / (6 √n)) * (1 - z ^ 2) * φ(z)`, realized as the unit-scale specialization
`ProbabilityTheory.edgeworthApprox γ₁ 1 n z`. -/
@[expose, pp_nodot]
noncomputable def edgeworthOneTermCDF (γ₁ : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  edgeworthApprox γ₁ 1 n z

/-- `edgeworthOneTermCDF γ₁ n` is the unit-scale specialization `edgeworthApprox γ₁ 1 n`. -/
theorem edgeworthOneTermCDF_eq_edgeworthApprox (γ₁ : ℝ) (n : ℕ) (z : ℝ) :
    edgeworthOneTermCDF γ₁ n z = edgeworthApprox γ₁ 1 n z :=
  rfl

/-- For any nonzero scale `σ ≠ 0`, `edgeworthApprox (γ₁ * σ ^ 3) σ n` coincides with
`edgeworthOneTermCDF γ₁ n`. -/
theorem edgeworthApprox_mul_cube_eq_edgeworthOneTermCDF (γ₁ : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (n : ℕ) (z : ℝ) :
    edgeworthApprox (γ₁ * σ ^ 3) σ n z = edgeworthOneTermCDF γ₁ n z := by
  rw [edgeworthOneTermCDF_eq_edgeworthApprox, edgeworthApprox_def, edgeworthApprox_def]
  congr 2
  have hσ3 : σ ^ 3 ≠ 0 := pow_ne_zero 3 hσ
  field_simp [hσ3]

/-- Unfolding equation for `ProbabilityTheory.edgeworthOneTermCDF`. -/
theorem edgeworthOneTermCDF_def (γ₁ : ℝ) (n : ℕ) (z : ℝ) :
    edgeworthOneTermCDF γ₁ n z =
      cdf (gaussianReal 0 1) z + γ₁ / (6 * Real.sqrt n) * (1 - z ^ 2) * gaussianPDFReal 0 1 z := by
  simp [edgeworthOneTermCDF_eq_edgeworthApprox, edgeworthApprox_def, edgeworthDensityFactor_def,
    mul_assoc]

/-- At `γ₁ = 0`, `edgeworthOneTermCDF 0 n` reduces to the standard Gaussian `cdf`. -/
@[simp, grind =]
theorem edgeworthOneTermCDF_zero_left (n : ℕ) (z : ℝ) :
    edgeworthOneTermCDF 0 n z = cdf (gaussianReal 0 1) z :=
  edgeworthApprox_zero_left 1 n z

/-- At `n = 0`, `edgeworthOneTermCDF γ₁ 0` reduces to the standard Gaussian `cdf`. -/
@[simp, grind =]
theorem edgeworthOneTermCDF_zero_right (γ₁ : ℝ) (z : ℝ) :
    edgeworthOneTermCDF γ₁ 0 z = cdf (gaussianReal 0 1) z :=
  edgeworthApprox_zero_right γ₁ 1 z

private lemma charFun_gaussianReal_zero_one (t : ℝ) :
    charFun (gaussianReal 0 1) t = Complex.exp (-((t : ℂ) ^ 2 / 2)) := by
  rw [charFun_gaussianReal]; congr 1; simp

private lemma norm_cexp_real_mul_I (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * (b : ℂ) * Complex.I)‖ = 1 := by
  rw [show (a : ℂ) * (b : ℂ) * Complex.I = ((a * b : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma integrable_cexp_real_mul_I (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) μ :=
  Integrable.of_bound (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ (norm_cexp_real_mul_I t x).le)

/-- Differentiability and explicit derivative of `edgeworthOneTermCDF γ₁ n` at every `z : ℝ`. -/
theorem hasDerivAt_edgeworthOneTermCDF (γ₁ : ℝ) (n : ℕ) (z : ℝ) :
    HasDerivAt (edgeworthOneTermCDF γ₁ n) (gaussianPDFReal 0 1 z +
        γ₁ / (6 * Real.sqrt n) * (z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z) z := by
  convert (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero z).add
    ((hasDerivAt_edgeworthDensityFactor z).const_mul (γ₁ / (6 * Real.sqrt n))) using 1
  · ext x; simp [edgeworthOneTermCDF_eq_edgeworthApprox, edgeworthApprox_def]
  · ring

/-- `edgeworthOneTermCDF γ₁ n` is everywhere differentiable on `ℝ`. -/
theorem differentiable_edgeworthOneTermCDF (γ₁ : ℝ) (n : ℕ) :
    Differentiable ℝ (edgeworthOneTermCDF γ₁ n) :=
  fun z ↦ (hasDerivAt_edgeworthOneTermCDF γ₁ n z).differentiableAt

/-- `edgeworthOneTermCDF γ₁ n` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_edgeworthOneTermCDF (γ₁ : ℝ) (n : ℕ) :
    Continuous (edgeworthOneTermCDF γ₁ n) :=
  continuous_edgeworthApprox γ₁ 1 n

/-- Derivative formula for `ProbabilityTheory.edgeworthOneTermCDF`. -/
@[simp]
theorem deriv_edgeworthOneTermCDF (γ₁ : ℝ) (n : ℕ) (z : ℝ) :
    deriv (edgeworthOneTermCDF γ₁ n) z =
      gaussianPDFReal 0 1 z + γ₁ / (6 * Real.sqrt n) * (z ^ 3 - 3 * z) * gaussianPDFReal 0 1 z :=
  (hasDerivAt_edgeworthOneTermCDF γ₁ n z).deriv

/-- Uniform bound `|(1 - z ^ 2) * gaussianPDFReal 0 1 z| ≤ 1` for all `z : ℝ`. -/
theorem abs_one_sub_sq_mul_gaussianPDFReal_le (z : ℝ) :
    |(1 - z ^ 2) * gaussianPDFReal 0 1 z| ≤ 1 := by
  simpa only [edgeworthDensityFactor_def] using abs_edgeworthDensityFactor_le z

private lemma abs_div_six_sqrt_le (γ₁ : ℝ) (n : ℕ) : |γ₁ / (6 * Real.sqrt n)| ≤ |γ₁| / 6 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, div_zero, abs_zero]; positivity
  · have hsqrt1 : 1 ≤ Real.sqrt n :=
      Real.one_le_sqrt.mpr (by exact_mod_cast Nat.pos_of_ne_zero hn)
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by linarith)

/-- Uniform gap between `edgeworthOneTermCDF γ₁ n` and the standard Gaussian `cdf`. -/
theorem abs_edgeworthOneTermCDF_sub_cdf_le (γ₁ : ℝ) (n : ℕ) (z : ℝ) :
    |edgeworthOneTermCDF γ₁ n z - cdf (gaussianReal 0 1) z| ≤ |γ₁| / 6 := by
  rw [edgeworthOneTermCDF_def, add_sub_cancel_left, mul_assoc, abs_mul]
  exact (mul_le_mul (abs_div_six_sqrt_le γ₁ n) (abs_one_sub_sq_mul_gaussianPDFReal_le z)
    (abs_nonneg _) (by positivity)).trans_eq (mul_one _)

private lemma inv_sqrt_two_pi_le_one : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three]))

/-- Uniform global Lipschitz bound for `edgeworthOneTermCDF γ₁ n` across all `n : ℕ`. -/
theorem abs_edgeworthOneTermCDF_sub_le (γ₁ : ℝ) (n : ℕ) (u v : ℝ) :
    |edgeworthOneTermCDF γ₁ n u - edgeworthOneTermCDF γ₁ n v| ≤ (1 + 2 * |γ₁|) * |u - v| := by
  have h1 := abs_edgeworthApprox_sub_le γ₁ 1 n u v
  have h2 : (Real.sqrt (2 * Real.pi))⁻¹ + 2 * |γ₁ / (6 * (1 : ℝ) ^ 3 * Real.sqrt n)| ≤
      1 + 2 * |γ₁| := by
    have hdiv : |γ₁ / (6 * (1 : ℝ) ^ 3 * Real.sqrt n)| ≤ |γ₁| := by
      rw [one_pow, mul_one]
      exact (abs_div_six_sqrt_le γ₁ n).trans (by linarith [abs_nonneg γ₁])
    linarith [inv_sqrt_two_pi_le_one]
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))

/-- `LipschitzWith` formulation of `ProbabilityTheory.abs_edgeworthOneTermCDF_sub_le`. -/
theorem lipschitzWith_edgeworthOneTermCDF (γ₁ : ℝ) (n : ℕ) :
    LipschitzWith (⟨1 + 2 * |γ₁|, by positivity⟩ : ℝ≥0) (edgeworthOneTermCDF γ₁ n) :=
  lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ by
    rw [Real.dist_eq]; exact abs_edgeworthOneTermCDF_sub_le γ₁ n u v

/-! ### 2. Cramér's Nonlattice Condition and the Riemann–Lebesgue Spectral Gap -/

/-- **Cramér's nonlattice condition (Condition (C))**: `limsup_{t → +∞} ‖charFun μ t‖ < 1`. -/
def IsCramerNonlattice (μ : Measure ℝ) : Prop :=
  Filter.limsup (fun t : ℝ ↦ ‖charFun μ t‖) Filter.atTop < 1

/-- Definitional unfolding of `ProbabilityTheory.IsCramerNonlattice`. -/
theorem isCramerNonlattice_def (μ : Measure ℝ) :
    IsCramerNonlattice μ = (Filter.limsup (fun t : ℝ ↦ ‖charFun μ t‖) Filter.atTop < 1) := by
  rfl

/-- Threshold characterization of `ProbabilityTheory.IsCramerNonlattice`. -/
theorem isCramerNonlattice_iff (μ : Measure ℝ) :
    IsCramerNonlattice μ ↔ ∃ θ : ℝ, θ < 1 ∧ ∃ T : ℝ, ∀ t : ℝ, T ≤ t → ‖charFun μ t‖ ≤ θ := by
  constructor
  · intro h; rw [isCramerNonlattice_def] at h
    set L : ℝ := Filter.limsup (fun t : ℝ ↦ ‖charFun μ t‖) Filter.atTop
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt
      (show L < (L + 1) / 2 by linarith)
      (Filter.isBoundedUnder_of ⟨μ.real Set.univ, fun _ ↦ norm_charFun_le _⟩))
    exact ⟨(L + 1) / 2, by linarith, T, fun t ht ↦ (hT t ht).le⟩
  · rintro ⟨θ, hθ, T, hT⟩
    exact (Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le Filter.atTop (x := 0)
      fun _ ↦ norm_nonneg _) (Filter.eventually_atTop.mpr ⟨T, hT⟩)).trans_lt hθ

/-- Absolute-value threshold characterization of `ProbabilityTheory.IsCramerNonlattice`. -/
theorem isCramerNonlattice_iff_abs_ge (μ : Measure ℝ) :
    IsCramerNonlattice μ ↔
      ∃ θ : ℝ, θ < 1 ∧ ∃ T : ℝ, ∀ t : ℝ, T ≤ |t| → ‖charFun μ t‖ ≤ θ := by
  rw [isCramerNonlattice_iff]
  refine ⟨fun ⟨θ, hθ, T, hT⟩ ↦ ⟨θ, hθ, T, fun t ht ↦ ?_⟩,
    fun ⟨θ, hθ, T, hT⟩ ↦ ⟨θ, hθ, max T 0, fun t ht ↦ hT t (by
      rw [abs_of_nonneg ((le_max_right T 0).trans ht)]; exact (le_max_left T 0).trans ht)⟩⟩
  rcases le_or_gt 0 t with ht0 | ht0
  · exact hT t (by rwa [abs_of_nonneg ht0] at ht)
  · rw [← RCLike.norm_conj (charFun μ t), ← charFun_neg]
    exact hT (-t) (by rwa [abs_of_neg ht0] at ht)

/-- Affine invariance of `ProbabilityTheory.IsCramerNonlattice` for any `a ≠ 0` and `b : ℝ`. -/
theorem isCramerNonlattice_map_affine_iff (μ : Measure ℝ) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    IsCramerNonlattice (μ.map (fun x : ℝ ↦ a * x + b)) ↔ IsCramerNonlattice μ := by
  have hnorm_aff (t : ℝ) :
      ‖charFun (μ.map (fun x : ℝ ↦ a * x + b)) t‖ = ‖charFun μ (a * t)‖ := by
    rw [show (fun x : ℝ ↦ a * x + b) = fun x : ℝ ↦ b + a * x by ext _; ring,
      TauCeti.Probability.charFun_map_affine, norm_mul,
      show ‖Complex.exp ((b : ℂ) * (t : ℂ) * Complex.I)‖ = 1 from norm_cexp_real_mul_I b t,
      one_mul]
  rw [isCramerNonlattice_iff_abs_ge, isCramerNonlattice_iff_abs_ge]; constructor
  · rintro ⟨θ, hθ, T, hT⟩; refine ⟨θ, hθ, |a| * T, fun t ht ↦ ?_⟩
    have hn := hT (t / a) (by rw [abs_div, le_div_iff₀ (abs_pos.mpr ha), mul_comm]; exact ht)
    rwa [hnorm_aff, mul_div_cancel₀ _ ha] at hn
  · rintro ⟨θ, hθ, T, hT⟩; refine ⟨θ, hθ, T / |a|, fun t ht ↦ ?_⟩
    rw [hnorm_aff]; exact hT (a * t) (by rw [abs_mul, ← div_le_iff₀' (abs_pos.mpr ha)]; exact ht)

/-- Forward affine invariance of `ProbabilityTheory.IsCramerNonlattice` for `a ≠ 0` and `b : ℝ`. -/
theorem isCramerNonlattice_map_affine {μ : Measure ℝ} (hμ : IsCramerNonlattice μ) {a : ℝ}
    (ha : a ≠ 0) (b : ℝ) : IsCramerNonlattice (μ.map (fun x : ℝ ↦ a * x + b)) :=
  (isCramerNonlattice_map_affine_iff μ ha b).mpr hμ

/-- **Riemann–Lebesgue decay for absolutely continuous finite measures**. -/
private lemma tendsto_charFun_cocompact_of_absolutelyContinuous {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hμ : μ ≪ volume) : Tendsto (charFun μ) (cocompact ℝ) (𝓝 0) := by
  let f : ℝ → ℂ := fun x : ℝ ↦ ((μ.rnDeriv volume x).toReal : ℂ)
  have hchar (t : ℝ) : charFun μ t = ∫ x : ℝ, 𝐞 (-(x * (-t / (2 * Real.pi)))) • f x := by
    have h1 : charFun μ t =
        ∫ x : ℝ, (μ.rnDeriv volume x).toReal • Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) := by
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ volume hμ, charFun_apply_real]
      exact integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv μ volume)
        (Measure.rnDeriv_lt_top μ volume) _
    rw [h1]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hexp : 2 * Real.pi * -(x * (-t / (2 * Real.pi))) = t * x := by
      field_simp [Real.two_pi_pos.ne']
    simp only [Complex.real_smul, Circle.smul_def, Real.fourierChar_apply, f]
    rw [hexp, smul_eq_mul, mul_comm]; push_cast; rfl
  let e := (Homeomorph.neg ℝ).trans
    (Homeomorph.mulRight₀ (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne'))
  have hfreq : Tendsto (fun t : ℝ ↦ -t / (2 * Real.pi)) (cocompact ℝ) (cocompact ℝ) := by
    rw [show (fun t : ℝ ↦ -t / (2 * Real.pi)) = e from by ext t; simp [e, div_eq_mul_inv]]
    exact e.toCocompactMap.cocompact_tendsto'
  simpa only [Function.comp_def, ← hchar] using
    (Real.tendsto_integral_exp_smul_cocompact f).comp hfreq

/-- If `μ ≪ volume` is a finite measure on `ℝ`, then `‖charFun μ t‖ → 0` as `t → +∞`. -/
theorem tendsto_charFun_nhds_zero_of_absolutelyContinuous {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ ≪ volume) : Tendsto (fun t : ℝ ↦ ‖charFun μ t‖) atTop (𝓝 0) :=
  ((tendsto_charFun_cocompact_of_absolutelyContinuous hμ).mono_left
    atTop_le_cocompact).norm.trans_eq (by simp only [norm_zero])

/-- Every finite Borel measure on `ℝ` with `μ ≪ volume` satisfies `IsCramerNonlattice μ`. -/
theorem isCramerNonlattice_of_absolutelyContinuous {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ ≪ volume) : IsCramerNonlattice μ := by
  rw [isCramerNonlattice_iff]
  obtain ⟨T, hT⟩ := ((tendsto_charFun_nhds_zero_of_absolutelyContinuous hμ).eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists_forall_of_atTop
  exact ⟨1 / 2, by norm_num, T, fun t ht ↦ (hT t ht).le⟩

/-- Any probability measure `μ = volume.withDensity (fun x ↦ ENNReal.ofReal (h x))` satisfies
`IsCramerNonlattice μ`. -/
theorem isCramerNonlattice_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ] {h : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (h x)) : IsCramerNonlattice μ :=
  isCramerNonlattice_of_absolutelyContinuous (hμ ▸ withDensity_absolutelyContinuous _ _)

/-- Direct `volume.withDensity` form of `ProbabilityTheory.isCramerNonlattice_withDensity`. -/
theorem isCramerNonlattice_withDensity_ofReal (h : ℝ → ℝ)
    [IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (h x))] :
    IsCramerNonlattice (volume.withDensity fun x ↦ ENNReal.ofReal (h x)) :=
  isCramerNonlattice_withDensity rfl

private lemma ae_cexp_eq_charFun_of_norm_charFun_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s : ℝ} (hs : ‖charFun μ s‖ = 1) :
    ∀ᵐ x : ℝ ∂μ, Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I) = charFun μ s := by
  let u : ℂ := charFun μ s
  have hnorm_e (x : ℝ) : ‖starRingEnd ℂ u * Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I)‖ = 1 := by
    rw [norm_mul, RCLike.norm_conj, hs, one_mul, norm_cexp_real_mul_I]
  have hexp_int := integrable_cexp_real_mul_I μ s
  have hg_zero : ∫ x : ℝ, (1 : ℝ) - Complex.reCLM (starRingEnd ℂ u *
      Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I)) ∂μ = 0 := by
    rw [integral_sub (integrable_const 1) (Complex.reCLM.integrable_comp (hexp_int.const_mul _)),
      integral_const, probReal_univ, one_smul, Complex.reCLM.integral_comp_comm
        (hexp_int.const_mul _), integral_const_mul, ← charFun_apply_real]
    change 1 - (starRingEnd ℂ u * u).re = 0
    rw [show starRingEnd ℂ u * u = ((‖u‖ ^ 2 : ℝ) : ℂ) by
      rw [Complex.conj_mul', Complex.ofReal_pow], hs, one_pow]; simp
  have hae_re : ∀ᵐ x : ℝ ∂μ,
      (starRingEnd ℂ u * Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I)).re = 1 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x ↦ by
      change 0 ≤ 1 - (starRingEnd ℂ u * Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I)).re
      linarith [(Complex.re_le_norm _).trans_eq (hnorm_e x)]) ((integrable_const 1).sub
      (Complex.reCLM.integrable_comp (hexp_int.const_mul _)))).mp hg_zero] with x hx
    change 1 - (starRingEnd ℂ u * Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I)).re = 0 at hx
    linarith
  filter_upwards [hae_re] with x hx
  set w := starRingEnd ℂ u * Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I)
  have hw1 : w = 1 := by
    have hnsq := Complex.normSq_eq_norm_sq w
    rw [Complex.normSq_apply, hnorm_e x, one_pow, ← sq, ← sq] at hnsq
    exact Complex.ext hx (sq_eq_zero_iff.mp (by rw [hx, one_pow] at hnsq; linarith))
  have hu : u * starRingEnd ℂ u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hs, one_pow, Complex.ofReal_one]
  calc Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I)
      = (u * starRingEnd ℂ u) * Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I) := by rw [hu, one_mul]
    _ = u * w := by dsimp only [w]; ring
    _ = charFun μ s := by rw [hw1, mul_one]

/-- If `‖charFun μ s‖ = 1` at `s ≠ 0`, then `μ` is supported almost everywhere on a coset
`α + (2π / s)ℤ` and `‖charFun μ (k * s)‖ = 1` for every `k : ℕ`. -/
theorem ae_mem_coset_of_norm_charFun_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ] {s : ℝ}
    (hs0 : s ≠ 0) (hs : ‖charFun μ s‖ = 1) :
    (∃ α : ℝ, ∀ᵐ x : ℝ ∂μ, ∃ k : ℤ, x = α + (k : ℝ) * (2 * Real.pi / s)) ∧
      (∀ k : ℕ, ‖charFun μ ((k : ℝ) * s)‖ = 1) := by
  have hae := ae_cexp_eq_charFun_of_norm_charFun_eq_one hs
  refine ⟨⟨Complex.arg (charFun μ s) / s, ?_⟩, fun k ↦ ?_⟩
  · have hu_eq : Complex.exp ((Complex.arg (charFun μ s) : ℂ) * Complex.I) = charFun μ s := by
      simpa [hs] using Complex.norm_mul_exp_arg_mul_I (charFun μ s)
    filter_upwards [hae] with x hx
    rw [← hu_eq, Complex.exp_eq_exp_iff_exists_int] at hx; obtain ⟨k, hk⟩ := hx; refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, zero_mul, Complex.add_im, Complex.intCast_im] at him
    have him' : s * x = Complex.arg (charFun μ s) + (k : ℝ) * (2 * Real.pi) := by
      simpa [mul_assoc] using him
    field_simp [hs0]; linarith
  · have hcongr : (fun x : ℝ ↦ Complex.exp (((k : ℝ) * s : ℝ) * (x : ℂ) * Complex.I)) =ᵐ[μ]
        fun _ ↦ charFun μ s ^ k := by
      filter_upwards [hae] with x hx
      rw [show (((k : ℝ) * s : ℝ) : ℂ) * (x : ℂ) * Complex.I =
          (k : ℕ) * ((s : ℂ) * (x : ℂ) * Complex.I) by push_cast; ring, Complex.exp_natCast_mul, hx]
    rw [charFun_apply_real, integral_congr_ae hcongr, integral_const, probReal_univ, one_smul,
      norm_pow, hs, one_pow]

/-- Under `IsCramerNonlattice μ`, `‖charFun μ s‖ < 1` for every `s ≠ 0`. -/
theorem norm_charFun_lt_one_of_isCramerNonlattice {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : IsCramerNonlattice μ) {s : ℝ} (hs : s ≠ 0) : ‖charFun μ s‖ < 1 := by
  by_contra hnot
  have heq : ‖charFun μ s‖ = 1 := le_antisymm (norm_charFun_le_one s) (not_lt.mp hnot)
  have heq' : ‖charFun μ |s|‖ = 1 := by
    rcases le_or_gt 0 s with h | h
    · simpa [abs_of_nonneg h] using heq
    · simpa [abs_of_neg h, charFun_neg] using heq
  obtain ⟨_, hpow⟩ := ae_mem_coset_of_norm_charFun_eq_one (abs_pos.mpr hs).ne' heq'
  obtain ⟨θ, hθ, T, hT⟩ := (isCramerNonlattice_iff μ).mp hμ
  obtain ⟨k, hk⟩ := ((tendsto_natCast_atTop_atTop.atTop_mul_const (abs_pos.mpr hs)).eventually
    (eventually_ge_atTop T)).exists
  have hle := hT ((k : ℝ) * |s|) hk; rw [hpow k] at hle; linarith

/-- **Global spectral gap on `[δ, ∞)`** under `IsCramerNonlattice μ`. -/
theorem exists_lt_one_norm_charFun_le_of_isCramerNonlattice {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : IsCramerNonlattice μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ s : ℝ, δ ≤ s → ‖charFun μ s‖ ≤ ρ := by
  obtain ⟨θ, hθ, T₀, hT₀⟩ := (isCramerNonlattice_iff μ).mp hμ
  obtain ⟨s₀, hs₀_mem, hs₀_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨δ, le_rfl, le_max_left δ T₀⟩ (continuous_charFun (μ := μ)).norm.continuousOn
  have hs₀_lt : ‖charFun μ s₀‖ < 1 :=
    norm_charFun_lt_one_of_isCramerNonlattice hμ (lt_of_lt_of_le hδ hs₀_mem.1).ne'
  refine ⟨max θ ‖charFun μ s₀‖, le_max_of_le_right (norm_nonneg _), max_lt hθ hs₀_lt,
    fun s hs ↦ ?_⟩
  rcases le_or_gt s (max δ T₀) with hsA | hsA
  · exact (hs₀_max ⟨hs, hsA⟩).trans (le_max_right θ _)
  · exact (hT₀ s ((le_max_right δ T₀).trans hsA.le)).trans (le_max_left θ _)

/-! ### 3. Edgeworth Fourier Transform and Fejér–Sinc Smoothing Identity -/

/-- `(1 - z ^ 2) * gaussianPDFReal 0 1 z` is Lebesgue integrable on `ℝ`. -/
theorem integrable_one_sub_sq_mul_gaussianPDFReal :
    Integrable (fun z : ℝ ↦ (1 - z ^ 2) * gaussianPDFReal 0 1 z) :=
  integrable_edgeworthDensityFactor.congr (ae_of_all _ fun z ↦ edgeworthDensityFactor_def z)

/-- Exact Fourier transform of `(1 - z ^ 2) * gaussianPDFReal 0 1 z`. -/
theorem integral_cexp_I_mul_one_sub_sq_mul_gaussianPDFReal (t : ℝ) :
    ∫ z : ℝ, Complex.exp (Complex.I * (t : ℂ) * (z : ℂ)) *
        (((1 - z ^ 2) * gaussianPDFReal 0 1 z : ℝ) : ℂ) =
      (t : ℂ) ^ 2 * Complex.exp (-((t : ℂ) ^ 2 / 2)) := by
  have h := integral_edgeworthDensityFactor_mul_cexp t
  simpa only [edgeworthDensityFactor_def, mul_comm] using h

/-- **Parseval–Fubini identity for the one-term Edgeworth approximation**. -/
theorem ofReal_integral_cdf_sub_edgeworthOneTermCDF_mul_fejerSincKernel
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (γ₁ : ℝ) (n : ℕ) {T : ℝ} (hT : 0 < T)
    (hint : IntegrableOn (fun t : ℝ ↦ ‖charFun ρ t - charFun (gaussianReal 0 1) t‖ / |t|)
      (Set.Icc (-T) T)) (x : ℝ) :
    ((∫ y : ℝ, (cdf ρ (x - y) - edgeworthOneTermCDF γ₁ n (x - y)) *
        fejerSincKernel T y : ℝ) : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t in Set.Icc (-T) T,
        Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) *
          ((charFun ρ t - Complex.exp (-((t : ℂ) ^ 2 / 2)) *
              (1 - Complex.I * ((γ₁ / (6 * Real.sqrt n) : ℝ) : ℂ) * (t : ℂ) ^ 3)) /
            (-Complex.I * (t : ℂ))) * (1 - ((|t| / T : ℝ) : ℂ)) := by
  let c : ℝ := γ₁ / (6 * Real.sqrt n)
  have h_diff_int : Integrable (fun y : ℝ ↦
      (cdf ρ (x - y) - cdf (gaussianReal 0 1) (x - y)) * fejerSincKernel T y) :=
    ((integrable_cdf_sub_mul_fejerSincKernel ρ T x).sub
      (integrable_cdf_sub_mul_fejerSincKernel (gaussianReal 0 1) T x)).congr
      (ae_of_all _ fun y ↦ by simp only [Pi.sub_apply]; ring)
  have hg_conv_int : Integrable
      (fun y : ℝ ↦ c * (edgeworthDensityFactor (x - y) * fejerSincKernel T y)) :=
    ((integrable_edgeworthDensityFactor.comp_sub_left x).mul_bdd
      (continuous_fejerSincKernel T).aestronglyMeasurable (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (fejerSincKernel_nonneg hT.le y)]
        exact fejerSincKernel_le_div_two_pi hT.le y)).const_mul c
  have hsplit : ∫ y : ℝ, (cdf ρ (x - y) - edgeworthOneTermCDF γ₁ n (x - y)) * fejerSincKernel T y =
      (∫ y : ℝ, (cdf ρ (x - y) - cdf (gaussianReal 0 1) (x - y)) * fejerSincKernel T y) -
        c * ∫ y : ℝ, edgeworthDensityFactor (x - y) * fejerSincKernel T y := by
    rw [← integral_const_mul, ← integral_sub h_diff_int hg_conv_int]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [edgeworthOneTermCDF_eq_edgeworthApprox, edgeworthApprox_def, one_pow, mul_one, c]
    ring
  have hi2 : IntegrableOn
      (fun t : ℝ ↦ (c : ℂ) * (Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) *
        ((t : ℂ) ^ 2 * Complex.exp (-((t : ℂ) ^ 2 / 2))) * (1 - ((|t| / T : ℝ) : ℂ))))
      (Set.Icc (-T) T) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) *
      ((t : ℂ) ^ 2 * Complex.exp (-((t : ℂ) ^ 2 / 2))) *
      (1 - ((|t| / T : ℝ) : ℂ))).integrableOn_Icc.const_mul _
  rw [hsplit, Complex.ofReal_sub, Complex.ofReal_mul,
    ofReal_integral_cdf_sub_cdf_mul_fejerSincKernel ρ (gaussianReal 0 1) hT hint x,
    ofReal_integral_edgeworthDensityFactor_mul_fejerSincKernel hT x, ← mul_assoc,
    mul_comm (c : ℂ) (2 * Real.pi : ℂ)⁻¹, mul_assoc, ← mul_sub, ← integral_const_mul,
    ← integral_sub (integrableOn_Icc_cexp_mul_charFun_sub_div hT hint x) hi2]
  congr 1; refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  rw [charFun_gaussianReal_zero_one]
  rcases eq_or_ne t 0 with rfl | ht
  · simp [c]
  · have ht_ne : (-Complex.I * (t : ℂ)) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr ht)
    dsimp only [c]; field_simp [ht_ne]; ring

/-- **Esseen-type smoothing inequality for the one-term Edgeworth approximation**. -/
theorem abs_cdf_sub_edgeworthOneTermCDF_le_of_integrableOn_Ioc
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (γ₁ : ℝ) (n : ℕ) {T : ℝ} (hT : 0 < T)
    (hint : IntegrableOn (fun t : ℝ ↦ ‖charFun ρ t - charFun (gaussianReal 0 1) t‖ / t)
      (Set.Ioc 0 T)) (x : ℝ) :
    |cdf ρ x - edgeworthOneTermCDF γ₁ n x| ≤
      2 / Real.pi * (∫ t in Set.Ioc 0 T,
        ‖charFun ρ t - Complex.exp (-((t : ℂ) ^ 2 / 2)) *
            (1 - Complex.I * ((γ₁ / (6 * Real.sqrt n) : ℝ) : ℂ) * (t : ℂ) ^ 3)‖ / t) +
        24 * (1 + 2 * |γ₁|) / (Real.pi * T) := by
  have hint' : IntegrableOn (fun t : ℝ ↦ ‖charFun ρ t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖ / t)
      (Set.Ioc 0 T) := by
    simpa only [charFun_gaussianReal_zero_one] using hint
  have hsm := abs_cdf_sub_edgeworthApprox_le_smoothing ρ γ₁ 1 n hT hint' x
  rw [← edgeworthOneTermCDF_eq_edgeworthApprox, intervalIntegral.integral_of_le hT.le] at hsm
  have hint_eq :
      (∫ t in Set.Ioc 0 T, ‖charFun ρ t - Complex.exp (-((t : ℂ) ^ 2 / 2)) *
          (1 + (Complex.I * (t : ℂ)) ^ 3 *
            ((γ₁ / (6 * (1 : ℝ) ^ 3 * Real.sqrt (n : ℝ)) : ℝ) : ℂ))‖ / t) =
        ∫ t in Set.Ioc 0 T, ‖charFun ρ t - Complex.exp (-((t : ℂ) ^ 2 / 2)) *
          (1 - Complex.I * ((γ₁ / (6 * Real.sqrt n) : ℝ) : ℂ) * (t : ℂ) ^ 3)‖ / t := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    have hI3 : (Complex.I * (t : ℂ)) ^ 3 = -Complex.I * (t : ℂ) ^ 3 := by
      rw [mul_pow, show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
    rw [hI3, one_pow, mul_one]; ring_nf
  have htail : 24 * ((Real.sqrt (2 * Real.pi))⁻¹ +
      2 * |γ₁ / (6 * (1 : ℝ) ^ 3 * Real.sqrt (n : ℝ))|) / (Real.pi * T) ≤
      24 * (1 + 2 * |γ₁|) / (Real.pi * T) := by
    have h1 : (Real.sqrt (2 * Real.pi))⁻¹ +
        2 * |γ₁ / (6 * (1 : ℝ) ^ 3 * Real.sqrt (n : ℝ))| ≤ 1 + 2 * |γ₁| := by
      have hdiv : |γ₁ / (6 * (1 : ℝ) ^ 3 * Real.sqrt (n : ℝ))| ≤ |γ₁| := by
        rw [one_pow, mul_one]
        exact (abs_div_six_sqrt_le γ₁ n).trans (by linarith [abs_nonneg γ₁])
      linarith [inv_sqrt_two_pi_le_one]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num))
      (mul_pos Real.pi_pos hT).le
  rw [hint_eq] at hsm
  linarith

end ProbabilityTheory

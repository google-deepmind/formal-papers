module

public import PaperLib.Probability.Concentration.TalagrandCorollaries
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Analysis.Complex.Euclidean.Space
public import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import PaperLib.Probability.Concentration.SubWeibullBernstein
import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Chi.Moments

/-!
# Spherical Lévy Concentration and Complex Unit-Sphere $L^p$ Coordinate Moments

This module develops two reusable probabilistic tools on high-dimensional real and complex unit
spheres, proved completely in Lean under standard Lean axioms:

1. **Spherical Lévy concentration via Gaussian logarithmic Sobolev inequality**:
   for any finite-dimensional real inner product space `E` with `[Nontrivial E]`
   (`d = Module.finrank ℝ E ≥ 1`), any `L > 0`, any `L`-Lipschitz function
   `f : Metric.sphere (0 : E) 1 → ℝ`, and any median `m` of `f` under
   `TauCeti.Probability.uniformSphereMeasure E`,
   `(uniformSphereMeasure E).real {u | r ≤ |f u - m|} ≤ 2 * exp (-(1 / 8192) * d * r ^ 2 / L ^ 2)`
   for all `r ≥ 0`. The proof radially extends `f - m` to a `(4 * L)`-Lipschitz function on `E`,
   applies Gaussian Lipschitz concentration from `PaperLib.Probability.LogSobolev.Gaussian`
   together with radial independence (`stdGaussian_map_sphereDirection_prod_norm`) and the chi
   mean lower bound (`mul_sqrt_div_two_le_integral_id_chiMeasure`), and derives median–mean gap and
   $L^p$ median–expectation transfer corollaries (mean concentration is provided upstream by
   `TauCeti.Probability.Distributions.Uniform.Sphere.Concentration`).
2. **Complex unit-sphere coordinate marginals and exact $L^p$ moments**:
   identifying `ι → ℂ` with `EuclideanSpace ℝ (ι ⊕ ι)` via `TauCeti.complexToRealEuclidean ι`,
   each coordinate modulus squared `‖complexSphereSample u i₀‖ ^ 2` for `N = Fintype.card ι ≥ 2`
   has law `betaMeasure 1 (N - 1)`, yielding the exact spherical cap tail
   `(uniformSphereMeasure ...).real {u | cos θ < ‖complexSphereSample u i₀‖}` equal to
   `(sin θ) ^ (2 * N - 2)` for `0 ≤ θ ≤ π / 2`. By unitary invariance on `EuclideanSpace ℂ ι`,
   every complex linear form `∑ i, complexSphereSample u i * v i` (`N ≥ 1`, `p > 0`) has exact
   $L^p$ moment `(∑ i, ‖v i‖ ^ 2) ^ (p / 2) * (Γ(p / 2 + 1) * Γ(N) / Γ(p / 2 + N))`, paired with
   continuous Stirling Gamma-ratio upper and lower bounds and concrete witnesses
   (`N = 1`, `N = 2`, `p = 2`).

## Main declarations

* `ProbabilityTheory.uniformSphereMeasure_abs_sub_median_ge_le_of_lipschitzWith`,
  `ProbabilityTheory.uniformSphereMeasure_abs_sub_median_gt_le_of_lipschitzWith`,
  `ProbabilityTheory.uniformSphereMeasure_abs_sub_median_ge_le_exists_const`,
  `ProbabilityTheory.HasLaw.isMedian_comp_iff`,
  `ProbabilityTheory.HasLaw.abs_sub_median_ge_le_uniformSphereMeasure`,
  `ProbabilityTheory.HasLaw.abs_sub_median_gt_le_uniformSphereMeasure`:
  spherical Lévy concentration around a median.
* `ProbabilityTheory.abs_integral_sub_median_le_of_lipschitzWith_uniformSphereMeasure`,
  `ProbabilityTheory.integral_abs_sub_median_rpow_le_of_lipschitzWith_uniformSphereMeasure`,
  `ProbabilityTheory.rpow_integral_abs_sub_median_rpow_le_of_lipschitzWith_uniformSphereMeasure`,
  `abs_rpow_integral_abs_rpow_sub_abs_median_le_of_lipschitzWith_uniformSphereMeasure`,
  `ProbabilityTheory.rpow_integral_abs_sub_integral_rpow_le_of_lipschitzWith_uniformSphereMeasure`:
  median–mean gap and $L^p$ median–expectation transfers.
* `ProbabilityTheory.complexSphereSample`, `ProbabilityTheory.complexSphereSample_def`,
  `ProbabilityTheory.complexSphereSample_apply`,
  `ProbabilityTheory.map_norm_sq_eval_complexSphereSample`,
  `ProbabilityTheory.HasLaw.norm_sq_eval_complexSphereSample`,
  `ProbabilityTheory.uniformSphereMeasure_cos_lt_norm_complexSphereSample`,
  `ProbabilityTheory.uniformSphereMeasure_cos_le_norm_complexSphereSample`,
  `ProbabilityTheory.HasLaw.cos_lt_norm_complexSphereSample`,
  `ProbabilityTheory.integral_norm_sum_mul_rpow_complexSphereSample`,
  `ProbabilityTheory.integral_norm_sum_mul_sq_complexSphereSample`:
  complex unit-sphere coordinate marginals, tail probabilities, and exact $L^p$ moment formulas.
* `Real.gamma_div_gamma_add_lt_exp_mul_rpow`, `Real.gamma_div_gamma_add_lt_two_mul_rpow`,
  `Real.exp_mul_rpow_lt_gamma_div_gamma_add`,
  `ProbabilityTheory.integral_norm_sum_mul_rpow_complexSphereSample_le`,
  `ProbabilityTheory.rpow_integral_norm_sum_mul_rpow_complexSphereSample_le`:
  Stirling Gamma-ratio asymptotics and $L^p$ moment upper bounds.
* `ProbabilityTheory.sphericalLevy_finTwo_witness`,
  `ProbabilityTheory.complexSphereSample_finOne_moment_witness`,
  `ProbabilityTheory.complexSphereSample_finTwo_sq_moment_witness`,
  `ProbabilityTheory.complexSphereSample_finTwo_tail_witness`:
  nontrivial concrete specializations.

## References

* Bingrong Huang, Stephen Lester, Igor Wigman, Nadav Yesha, *On the supremum of random cusp
  forms*, arXiv:2508.16813 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Spherical Lévy Concentration via Gaussian Logarithmic Sobolev Inequality -/

section SphericalLevy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma exists_unit_sphere_point [Nontrivial E] : Nonempty (sphere (0 : E) 1) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  exact ⟨⟨NormedSpace.normalize x, mem_sphere_zero_iff_norm.mpr (by
    rw [NormedSpace.normalize, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])⟩⟩

private lemma abs_sub_median_le_two_mul_lipschitzWith
    {L : ℝ≥0} {f : sphere (0 : E) 1 → ℝ} (hf : LipschitzWith L f)
    {m : ℝ} (hm : IsMedian (uniformSphereMeasure E) f m) (u : sphere (0 : E) 1) :
    |f u - m| ≤ 2 * (L : ℝ) := by
  rw [isMedian_iff] at hm
  have hne₁ : {v : sphere (0 : E) 1 | f v ≤ m}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, measureReal_empty] at hm
    linarith [hm.1]
  have hne₂ : {v : sphere (0 : E) 1 | m ≤ f v}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, measureReal_empty] at hm
    linarith [hm.2]
  obtain ⟨u₁, hu₁⟩ := hne₁
  obtain ⟨u₂, hu₂⟩ := hne₂
  have hdist : ∀ a b : sphere (0 : E) 1, dist a b ≤ 2 := fun a b ↦ by
    rw [Subtype.dist_eq, dist_eq_norm]
    calc ‖(a : E) - (b : E)‖ ≤ ‖(a : E)‖ + ‖(b : E)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_eq_of_mem_sphere a, norm_eq_of_mem_sphere b]
      _ = 2 := by norm_num
  have hupper : f u - m ≤ 2 * (L : ℝ) := by
    have hlip := hf.dist_le_mul u u₁
    rw [Real.dist_eq] at hlip
    calc f u - m ≤ f u - f u₁ := sub_le_sub_left hu₁ _
      _ ≤ |f u - f u₁| := le_abs_self _
      _ ≤ (L : ℝ) * dist u u₁ := hlip
      _ ≤ (L : ℝ) * 2 := mul_le_mul_of_nonneg_left (hdist u u₁) L.coe_nonneg
      _ = 2 * (L : ℝ) := mul_comm _ _
  have hlower : m - f u ≤ 2 * (L : ℝ) := by
    have hlip := hf.dist_le_mul u₂ u
    rw [Real.dist_eq] at hlip
    calc m - f u ≤ f u₂ - f u := sub_le_sub_right hu₂ _
      _ ≤ |f u₂ - f u| := le_abs_self _
      _ ≤ (L : ℝ) * dist u₂ u := hlip
      _ ≤ (L : ℝ) * 2 := mul_le_mul_of_nonneg_left (hdist u₂ u) L.coe_nonneg
      _ = 2 * (L : ℝ) := mul_comm _ _
  exact abs_le.mpr ⟨by linarith, hupper⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_mul_norm_sphereDirection_sub_le (e₀ : sphere (0 : E) 1) {x y : E}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖x‖ * ‖(sphereDirection e₀ x : E) - (sphereDirection e₀ y : E)‖ ≤ 2 * ‖x - y‖ := by
  rw [coe_sphereDirection_of_ne_zero e₀ hx, coe_sphereDirection_of_ne_zero e₀ hy,
    NormedSpace.normalize, NormedSpace.normalize, ← Real.norm_of_nonneg (norm_nonneg x),
    ← norm_smul, smul_sub, smul_smul, smul_smul,
    Real.norm_of_nonneg (norm_nonneg x), mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
  have hsplit : x - (‖x‖ * ‖y‖⁻¹) • y = (x - y) + ((‖y‖ - ‖x‖) * ‖y‖⁻¹) • y := by
    rw [sub_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), sub_smul, one_smul]
    abel
  rw [hsplit]
  calc ‖(x - y) + ((‖y‖ - ‖x‖) * ‖y‖⁻¹) • y‖
      ≤ ‖x - y‖ + ‖((‖y‖ - ‖x‖) * ‖y‖⁻¹) • y‖ := norm_add_le _ _
    _ = ‖x - y‖ + |‖y‖ - ‖x‖| * ‖y‖⁻¹ * ‖y‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg y)),
          mul_assoc]
    _ = ‖x - y‖ + |‖y‖ - ‖x‖| := by
        rw [mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy), mul_one]
    _ ≤ ‖x - y‖ + ‖x - y‖ := by
        gcongr; rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y
    _ = 2 * ‖x - y‖ := (two_mul _).symm

private lemma lipschitzWith_radialExtension (e₀ : sphere (0 : E) 1)
    {L : ℝ≥0} {f : sphere (0 : E) 1 → ℝ} (hf : LipschitzWith L f)
    {m : ℝ} (hm : IsMedian (uniformSphereMeasure E) f m) :
    LipschitzWith (4 * L) (fun x : E ↦ ‖x‖ * (f (sphereDirection e₀ x) - m)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_mul, NNReal.coe_ofNat]
  have hbd := abs_sub_median_le_two_mul_lipschitzWith hf hm
  by_cases hx : x = 0
  · subst hx
    rw [norm_zero, zero_mul, zero_sub, abs_neg, abs_mul, abs_of_nonneg (norm_nonneg y),
      zero_sub, norm_neg, mul_assoc]
    have h4 : |f (sphereDirection e₀ y) - m| ≤ 4 * (L : ℝ) :=
      (hbd (sphereDirection e₀ y)).trans (by linarith [L.coe_nonneg])
    calc ‖y‖ * |f (sphereDirection e₀ y) - m|
        ≤ ‖y‖ * (4 * (L : ℝ)) := mul_le_mul_of_nonneg_left h4 (norm_nonneg y)
      _ = 4 * ((L : ℝ) * ‖y‖) := by ring
  by_cases hy : y = 0
  · subst hy
    rw [norm_zero, zero_mul, sub_zero, abs_mul, abs_of_nonneg (norm_nonneg x), sub_zero, mul_assoc]
    have h4 : |f (sphereDirection e₀ x) - m| ≤ 4 * (L : ℝ) :=
      (hbd (sphereDirection e₀ x)).trans (by linarith [L.coe_nonneg])
    calc ‖x‖ * |f (sphereDirection e₀ x) - m|
        ≤ ‖x‖ * (4 * (L : ℝ)) := mul_le_mul_of_nonneg_left h4 (norm_nonneg x)
      _ = 4 * ((L : ℝ) * ‖x‖) := by ring
  have hsplit : ‖x‖ * (f (sphereDirection e₀ x) - m) - ‖y‖ * (f (sphereDirection e₀ y) - m) =
      ‖x‖ * (f (sphereDirection e₀ x) - f (sphereDirection e₀ y)) +
        (‖x‖ - ‖y‖) * (f (sphereDirection e₀ y) - m) := by ring
  rw [hsplit]
  have hterm₁ : |‖x‖ * (f (sphereDirection e₀ x) - f (sphereDirection e₀ y))| ≤
      2 * (L : ℝ) * ‖x - y‖ := by
    rw [abs_mul, abs_of_nonneg (norm_nonneg x), ← Real.dist_eq]
    calc ‖x‖ * dist (f (sphereDirection e₀ x)) (f (sphereDirection e₀ y))
        ≤ ‖x‖ * ((L : ℝ) * dist (sphereDirection e₀ x) (sphereDirection e₀ y)) :=
          mul_le_mul_of_nonneg_left (hf.dist_le_mul _ _) (norm_nonneg x)
      _ = (L : ℝ) * (‖x‖ * ‖(sphereDirection e₀ x : E) - (sphereDirection e₀ y : E)‖) := by
          rw [Subtype.dist_eq, dist_eq_norm]; ring
      _ ≤ (L : ℝ) * (2 * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_norm_sphereDirection_sub_le e₀ hx hy) L.coe_nonneg
      _ = 2 * (L : ℝ) * ‖x - y‖ := by ring
  have hterm₂ : |(‖x‖ - ‖y‖) * (f (sphereDirection e₀ y) - m)| ≤ 2 * (L : ℝ) * ‖x - y‖ := by
    rw [abs_mul]
    calc |‖x‖ - ‖y‖| * |f (sphereDirection e₀ y) - m|
        ≤ ‖x - y‖ * (2 * (L : ℝ)) :=
          mul_le_mul (abs_norm_sub_norm_le x y) (hbd _) (abs_nonneg _) (norm_nonneg _)
      _ = 2 * (L : ℝ) * ‖x - y‖ := by ring
  calc |‖x‖ * (f (sphereDirection e₀ x) - f (sphereDirection e₀ y)) +
        (‖x‖ - ‖y‖) * (f (sphereDirection e₀ y) - m)|
      ≤ |‖x‖ * (f (sphereDirection e₀ x) - f (sphereDirection e₀ y))| +
          |(‖x‖ - ‖y‖) * (f (sphereDirection e₀ y) - m)| := abs_add_le _ _
    _ ≤ 2 * (L : ℝ) * ‖x - y‖ + 2 * (L : ℝ) * ‖x - y‖ := add_le_add hterm₁ hterm₂
    _ = 4 * (L : ℝ) * ‖x - y‖ := by ring

private lemma isMedian_radialExtension (e₀ : sphere (0 : E) 1)
    {f : sphere (0 : E) 1 → ℝ} (hf_cont : Continuous f)
    {m : ℝ} (hm : IsMedian (uniformSphereMeasure E) f m) :
    IsMedian (stdGaussian E) (fun x : E ↦ ‖x‖ * (f (sphereDirection e₀ x) - m)) 0 := by
  rw [isMedian_iff] at hm ⊢
  have hmap := stdGaussian_map_sphereDirection e₀
  have hmeas_sd : Measurable (sphereDirection e₀) := measurable_sphereDirection e₀
  have hsub₁ : (sphereDirection e₀) ⁻¹' {u | f u ≤ m} ⊆
      {x : E | ‖x‖ * (f (sphereDirection e₀ x) - m) ≤ 0} := fun x hx ↦
    mul_nonpos_of_nonneg_of_nonpos (norm_nonneg x) (sub_nonpos.mpr hx)
  have hsub₂ : (sphereDirection e₀) ⁻¹' {u | m ≤ f u} ⊆
      {x : E | 0 ≤ ‖x‖ * (f (sphereDirection e₀ x) - m)} := fun x hx ↦
    mul_nonneg (norm_nonneg x) (sub_nonneg.mpr hx)
  refine ⟨?_, ?_⟩
  · have hmeas₁ : MeasurableSet {u : sphere (0 : E) 1 | f u ≤ m} :=
      measurableSet_le hf_cont.measurable measurable_const
    have heq₁ : (uniformSphereMeasure E).real {u | f u ≤ m} =
        (stdGaussian E).real ((sphereDirection e₀) ⁻¹' {u | f u ≤ m}) := by
      rw [← hmap, Measure.real, Measure.map_apply hmeas_sd hmeas₁, ← Measure.real]
    rw [heq₁] at hm
    exact hm.1.trans (measureReal_mono hsub₁)
  · have hmeas₂ : MeasurableSet {u : sphere (0 : E) 1 | m ≤ f u} :=
      measurableSet_le measurable_const hf_cont.measurable
    have heq₂ : (uniformSphereMeasure E).real {u | m ≤ f u} =
        (stdGaussian E).real ((sphereDirection e₀) ⁻¹' {u | m ≤ f u}) := by
      rw [← hmap, Measure.real, Measure.map_apply hmeas_sd hmeas₂, ← Measure.real]
    rw [heq₂] at hm
    exact hm.2.trans (measureReal_mono hsub₂)

private lemma abs_integral_radialExtension_le (e₀ : sphere (0 : E) 1)
    {L : ℝ≥0} (hL : 0 < L) {f : sphere (0 : E) 1 → ℝ} (hf : LipschitzWith L f)
    {m : ℝ} (hm : IsMedian (uniformSphereMeasure E) f m) :
    |∫ x, ‖x‖ * (f (sphereDirection e₀ x) - m) ∂stdGaussian E| ≤ 8 * (L : ℝ) := by
  let g : E → ℝ := fun x ↦ ‖x‖ * (f (sphereDirection e₀ x) - m)
  let μ_g : ℝ := ∫ x, g x ∂stdGaussian E
  have hg_lip := lipschitzWith_radialExtension e₀ hf hm
  have hg_med := isMedian_radialExtension e₀ hf.continuous hm
  rw [isMedian_iff] at hg_med
  have htail := measureReal_stdGaussian_abs_sub_integral_ge_le_of_lipschitzWith hg_lip
    (ε := 8 * (L : ℝ)) (by positivity)
  have hexp_lt : 2 * Real.exp (-(8 * (L : ℝ)) ^ 2 / (2 * ((4 * L : ℝ≥0) : ℝ) ^ 2)) < 1 / 2 := by
    have hL' : (0 : ℝ) < L := NNReal.coe_pos.mpr hL
    have hpow : -(8 * (L : ℝ)) ^ 2 / (2 * ((4 * L : ℝ≥0) : ℝ) ^ 2) = -2 := by
      push_cast; field_simp; ring
    rw [hpow, Real.exp_neg, ← div_eq_mul_inv]
    have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hexp2 : (4 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    rw [div_lt_div_iff₀ (Real.exp_pos 2) zero_lt_two]
    linarith
  rw [abs_le]
  constructor <;> by_contra hbad
  · push Not at hbad
    have hsub : {x : E | 0 ≤ g x} ⊆ {x : E | 8 * (L : ℝ) ≤ |g x - μ_g|} := fun x hx ↦ by
      change 8 * (L : ℝ) ≤ |g x - μ_g|
      exact le_trans (by linarith [show 0 ≤ g x from hx]) (le_abs_self (g x - μ_g))
    linarith [hg_med.2, measureReal_mono (μ := stdGaussian E) hsub, htail]
  · push Not at hbad
    have hsub : {x : E | g x ≤ 0} ⊆ {x : E | 8 * (L : ℝ) ≤ |g x - μ_g|} := fun x hx ↦ by
      change 8 * (L : ℝ) ≤ |g x - μ_g|
      rw [abs_sub_comm]
      exact le_trans (by linarith [show g x ≤ 0 from hx]) (le_abs_self (μ_g - g x))
    linarith [hg_med.1, measureReal_mono (μ := stdGaussian E) hsub, htail]

private lemma chiMeasure_ge_half_sqrt_ge_one_div_51 [Nontrivial E] :
    (1 / 51 : ℝ) ≤ (chiMeasure (Module.finrank ℝ E) 1).real
      {t : ℝ | Real.sqrt (Module.finrank ℝ E) / 2 ≤ t} := by
  let d : ℕ := Module.finrank ℝ E
  have hd : 1 ≤ (d : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
  have hmean : Real.sqrt ((d : ℝ) / 2) ≤ ∫ x, ‖x‖ ∂stdGaussian E := by
    have hmap := stdGaussian_map_norm E
    have hid := integral_map (μ := stdGaussian E) (φ := fun x : E ↦ ‖x‖)
      continuous_norm.measurable.aemeasurable continuous_id.aestronglyMeasurable
    rw [hmap] at hid
    have hchi := mul_sqrt_div_two_le_integral_id_chiMeasure hd zero_le_one
    rw [one_mul] at hchi
    exact hchi.trans_eq hid
  have hneg_lip : LipschitzWith 1 (fun x : E ↦ -‖x‖) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, neg_sub_neg, abs_sub_comm, NNReal.coe_one, one_mul, dist_eq_norm]
      exact abs_norm_sub_norm_le x y
  have hgap : (1 / 5 : ℝ) * Real.sqrt d ≤ Real.sqrt ((d : ℝ) / 2) - Real.sqrt d / 2 := by
    have h710 : (7 / 10 : ℝ) ≤ 1 / Real.sqrt 2 := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
      have hsq : (7 / 10 * Real.sqrt 2) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt zero_le_two]
        norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hmul : (7 / 10 : ℝ) * Real.sqrt d ≤ (1 / Real.sqrt 2) * Real.sqrt d :=
      mul_le_mul_of_nonneg_right h710 (Real.sqrt_nonneg d)
    rw [Real.sqrt_div (by positivity)]
    linarith [show (1 / Real.sqrt 2) * Real.sqrt d = Real.sqrt d / Real.sqrt 2 by ring]
  have hlt_sub : {x : E | ‖x‖ < Real.sqrt d / 2} ⊆
      {x : E | (1 / 5 : ℝ) * Real.sqrt d ≤ (-‖x‖) - ∫ y, -‖y‖ ∂stdGaussian E} := by
    intro x hx
    change (1 / 5 : ℝ) * Real.sqrt d ≤ -‖x‖ - ∫ y, -‖y‖ ∂stdGaussian E
    rw [integral_neg]
    linarith [show ‖x‖ < Real.sqrt d / 2 from hx]
  have htail := measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith hneg_lip
    (ε := (1 / 5 : ℝ) * Real.sqrt d) (by positivity)
  have hexp_le : Real.exp (-((1 / 5 : ℝ) * Real.sqrt d) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)) ≤
      50 / 51 := by
    have hexp_eq :
        -((1 / 5 : ℝ) * Real.sqrt d) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2) = -(d : ℝ) / 50 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num; ring
    rw [hexp_eq]
    have h1 : -(d : ℝ) / 50 ≤ -(1 / 50 : ℝ) := by linarith
    have h2 : Real.exp (-(1 / 50 : ℝ)) ≤ 50 / 51 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp (1 / 50 : ℝ)]
    exact (Real.exp_le_exp.mpr h1).trans h2
  have hlt_le : (chiMeasure d 1).real (Set.Iio (Real.sqrt d / 2)) ≤ 50 / 51 := by
    have heq : (chiMeasure d 1).real (Set.Iio (Real.sqrt d / 2)) =
        (stdGaussian E).real {x : E | ‖x‖ < Real.sqrt d / 2} := by
      rw [← stdGaussian_map_norm E, Measure.real, Measure.map_apply continuous_norm.measurable
        measurableSet_Iio, ← Measure.real]
      rfl
    rw [heq]
    exact (measureReal_mono hlt_sub).trans (htail.trans hexp_le)
  have hcompl : {t : ℝ | Real.sqrt d / 2 ≤ t} = (Set.Iio (Real.sqrt d / 2))ᶜ := by
    ext t; simp
  have := isProbabilityMeasure_chiMeasure (by positivity : (0 : ℝ) ≤ d) one_pos
  rw [hcompl, probReal_compl_eq_one_sub measurableSet_Iio]
  exact le_trans (by linarith) (sub_le_sub_left hlt_le 1)

/-- **Spherical Lévy concentration around a median**: for any finite-dimensional real inner
product space `E` with `[Nontrivial E]`, any `L > 0`, any `L`-Lipschitz function
`f : Metric.sphere (0 : E) 1 → ℝ`, any median `m` of `f` under `uniformSphereMeasure E`, and any
`r ≥ 0`, `(uniformSphereMeasure E).real {u | r ≤ |f u - m|} ≤
  2 * exp (-(1 / 8192) * finrank ℝ E * r ^ 2 / L ^ 2)`. -/
theorem uniformSphereMeasure_abs_sub_median_ge_le_of_lipschitzWith [Nontrivial E]
    {L : ℝ≥0} (hL : 0 < L) {f : sphere (0 : E) 1 → ℝ} (hf : LipschitzWith L f)
    {m : ℝ} (hm : IsMedian (uniformSphereMeasure E) f m) {r : ℝ} (hr : 0 ≤ r) :
    (uniformSphereMeasure E).real {u | r ≤ |f u - m|} ≤
      2 * Real.exp (-(1 / 8192 : ℝ) * (Module.finrank ℝ E : ℝ) * r ^ 2 / (L : ℝ) ^ 2) := by
  let d : ℕ := Module.finrank ℝ E
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  have hL' : (0 : ℝ) < L := NNReal.coe_pos.mpr hL
  by_cases hsmall : (d : ℝ) * r ^ 2 ≤ 4096 * (L : ℝ) ^ 2
  · have hexp_ge : 1 / 2 ≤ Real.exp (-(1 / 8192 : ℝ) * (d : ℝ) * r ^ 2 / (L : ℝ) ^ 2) := by
      have harg : -(1 / 2 : ℝ) ≤ -(1 / 8192 : ℝ) * (d : ℝ) * r ^ 2 / (L : ℝ) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hL')]
        linarith
      have hexp1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
          rw [← exp_natCast_mul]
          norm_num
          linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      calc (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
        _ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := (inv_le_inv₀ zero_lt_two (Real.exp_pos _)).mpr hexp1
        _ = Real.exp (-(1 / 2 : ℝ)) := (Real.exp_neg _).symm
        _ ≤ Real.exp (-(1 / 8192 : ℝ) * (d : ℝ) * r ^ 2 / (L : ℝ) ^ 2) := Real.exp_le_exp.mpr harg
    have hle1 : (uniformSphereMeasure E).real {u | r ≤ |f u - m|} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    linarith
  push Not at hsmall
  obtain ⟨e₀⟩ := exists_unit_sphere_point (E := E)
  let g : E → ℝ := fun x ↦ ‖x‖ * (f (sphereDirection e₀ x) - m)
  have hg_lip := lipschitzWith_radialExtension e₀ hf hm
  have hmean_bd := abs_integral_radialExtension_le e₀ hL hf hm
  have h64 : 64 * (L : ℝ) ≤ Real.sqrt d * r := by
    have hsq : (64 * (L : ℝ)) ^ 2 ≤ (Real.sqrt d * r) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hd.le]
      nlinarith
    calc 64 * (L : ℝ) = Real.sqrt ((64 * (L : ℝ)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt ((Real.sqrt d * r) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt d * r := Real.sqrt_sq (by positivity)
  have heps_nn : 0 ≤ Real.sqrt d / 4 * r := by positivity
  have hgauss := measureReal_stdGaussian_abs_sub_integral_ge_le_of_lipschitzWith hg_lip heps_nn
  have hsub : (fun x : E ↦ (sphereDirection e₀ x, ‖x‖)) ⁻¹'
      ({u | r ≤ |f u - m|} ×ˢ {t | Real.sqrt d / 2 ≤ t}) ⊆
      {x : E | Real.sqrt d / 4 * r ≤ |g x - ∫ y, g y ∂stdGaussian E|} := by
    rintro x ⟨hx1, hx2⟩
    have hgx : Real.sqrt d / 2 * r ≤ |g x| := by
      dsimp only [g]
      rw [abs_mul, abs_of_nonneg (norm_nonneg x)]
      exact mul_le_mul hx2 hx1 hr (by positivity)
    have htri := abs_sub_abs_le_abs_sub (g x) (∫ y, g y ∂stdGaussian E)
    change Real.sqrt d / 4 * r ≤ |g x - ∫ y, g y ∂stdGaussian E|
    linarith
  have : IsProbabilityMeasure (chiMeasure (d : ℝ) 1) :=
    isProbabilityMeasure_chiMeasure (by positivity) one_pos
  have hprod : (uniformSphereMeasure E).real {u | r ≤ |f u - m|} *
      (chiMeasure d 1).real {t | Real.sqrt d / 2 ≤ t} ≤
      2 * Real.exp (-((Real.sqrt d / 4 * r) ^ 2) / (2 * ((4 * L : ℝ≥0) : ℝ) ^ 2)) := by
    have hA : MeasurableSet {u : sphere (0 : E) 1 | r ≤ |f u - m|} :=
      measurableSet_le measurable_const
        (continuous_abs.comp (hf.continuous.sub continuous_const)).measurable
    have hB : MeasurableSet {t : ℝ | Real.sqrt d / 2 ≤ t} := measurableSet_Ici
    have hmap := stdGaussian_map_sphereDirection_prod_norm e₀
    have hmeas : Measurable (fun x : E ↦ (sphereDirection e₀ x, ‖x‖)) :=
      (measurable_sphereDirection e₀).prodMk measurable_norm
    have hfact : (uniformSphereMeasure E).real {u | r ≤ |f u - m|} *
        (chiMeasure d 1).real {t | Real.sqrt d / 2 ≤ t} =
        (stdGaussian E).real ((fun x : E ↦ (sphereDirection e₀ x, ‖x‖)) ⁻¹'
          ({u | r ≤ |f u - m|} ×ˢ {t | Real.sqrt d / 2 ≤ t})) := by
      rw [Measure.real, Measure.real, Measure.real, ← ENNReal.toReal_mul, ← Measure.prod_prod,
        ← hmap, Measure.map_apply hmeas (hA.prod hB)]
    rw [hfact]
    exact (measureReal_mono hsub).trans hgauss
  have h51 := chiMeasure_ge_half_sqrt_ge_one_div_51 (E := E)
  have hus : (uniformSphereMeasure E).real {u | r ≤ |f u - m|} ≤
      2 * (51 * Real.exp (-((Real.sqrt d / 4 * r) ^ 2) / (2 * ((4 * L : ℝ≥0) : ℝ) ^ 2))) := by
    have hle := mul_le_mul_of_nonneg_left h51
      (measureReal_nonneg (μ := uniformSphereMeasure E) (s := {u | r ≤ |f u - m|}))
    linarith
  have hexp_abs : 51 * Real.exp (-((Real.sqrt d / 4 * r) ^ 2) / (2 * ((4 * L : ℝ≥0) : ℝ) ^ 2)) ≤
      Real.exp (-(1 / 8192 : ℝ) * (d : ℝ) * r ^ 2 / (L : ℝ) ^ 2) := by
    have hexp_eq : -((Real.sqrt d / 4 * r) ^ 2) / (2 * ((4 * L : ℝ≥0) : ℝ) ^ 2) =
        -(1 / 512 : ℝ) * (d : ℝ) * r ^ 2 / (L : ℝ) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt hd.le]
      push_cast; field_simp; ring
    rw [hexp_eq]
    have h51_exp : (51 : ℝ) ≤ Real.exp ((15 / 8192 : ℝ) * ((d : ℝ) * r ^ 2 / (L : ℝ) ^ 2)) := by
      have harg6 : (6 : ℝ) ≤ (15 / 8192 : ℝ) * ((d : ℝ) * r ^ 2 / (L : ℝ) ^ 2) := by
        rw [show (15 / 8192 : ℝ) * ((d : ℝ) * r ^ 2 / (L : ℝ) ^ 2) =
            (15 * (d : ℝ) * r ^ 2) / (8192 * (L : ℝ) ^ 2) by ring,
          le_div_iff₀ (by positivity)]
        nlinarith
      calc (51 : ℝ) ≤ (2 : ℝ) ^ 6 := by norm_num
        _ ≤ Real.exp 1 ^ 6 :=
            pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) 6
        _ = Real.exp 6 := by rw [← exp_natCast_mul]; norm_num
        _ ≤ Real.exp ((15 / 8192 : ℝ) * ((d : ℝ) * r ^ 2 / (L : ℝ) ^ 2)) :=
            Real.exp_le_exp.mpr harg6
    calc 51 * Real.exp (-(1 / 512 : ℝ) * (d : ℝ) * r ^ 2 / (L : ℝ) ^ 2)
        ≤ Real.exp ((15 / 8192 : ℝ) * ((d : ℝ) * r ^ 2 / (L : ℝ) ^ 2)) *
            Real.exp (-(1 / 512 : ℝ) * (d : ℝ) * r ^ 2 / (L : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right h51_exp (Real.exp_pos _).le
      _ = Real.exp (-(1 / 8192 : ℝ) * (d : ℝ) * r ^ 2 / (L : ℝ) ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
  exact hus.trans (mul_le_mul_of_nonneg_left hexp_abs zero_le_two)

/-- **Strict spherical Lévy concentration around a median**: strict-inequality version of
`ProbabilityTheory.uniformSphereMeasure_abs_sub_median_ge_le_of_lipschitzWith`. -/
theorem uniformSphereMeasure_abs_sub_median_gt_le_of_lipschitzWith [Nontrivial E]
    {L : ℝ≥0} (hL : 0 < L) {f : sphere (0 : E) 1 → ℝ} (hf : LipschitzWith L f)
    {m : ℝ} (hm : IsMedian (uniformSphereMeasure E) f m) {r : ℝ} (hr : 0 ≤ r) :
    (uniformSphereMeasure E).real {u | r < |f u - m|} ≤
      2 * Real.exp (-(1 / 8192 : ℝ) * (Module.finrank ℝ E : ℝ) * r ^ 2 / (L : ℝ) ^ 2) :=
  (measureReal_mono (s₁ := {u | r < |f u - m|}) (s₂ := {u | r ≤ |f u - m|})
    fun _ hx ↦ le_of_lt (Set.mem_ofPred_eq.mp hx)).trans
    (uniformSphereMeasure_abs_sub_median_ge_le_of_lipschitzWith hL hf hm hr)

/-- **Existential-constant spherical Lévy concentration**: there exists a universal constant
`c > 0` (independent of `E`, `L`, `f`, `m`, and `r`) giving sub-Gaussian spherical concentration. -/
theorem uniformSphereMeasure_abs_sub_median_ge_le_exists_const :
    ∃ c : ℝ, 0 < c ∧ ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
      {L : ℝ≥0}, 0 < L → ∀ {f : sphere (0 : E) 1 → ℝ}, LipschitzWith L f →
      ∀ {m : ℝ}, IsMedian (uniformSphereMeasure E) f m → ∀ {r : ℝ}, 0 ≤ r →
      (uniformSphereMeasure E).real {u | r ≤ |f u - m|} ≤
        2 * Real.exp (-c * (Module.finrank ℝ E : ℝ) * r ^ 2 / (L : ℝ) ^ 2) :=
  ⟨1 / 8192, by norm_num, fun {_} _ _ _ _ _ _ {_} hL {_} hf {_} hm {_} hr ↦
    uniformSphereMeasure_abs_sub_median_ge_le_of_lipschitzWith hL hf hm hr⟩

/-- Pushing a median back along `HasLaw U μ P` for a measurable observable `f`. -/
theorem HasLaw.isMedian_comp_iff {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {μ : Measure α} {U : Ω → α} (hU : HasLaw U μ P)
    {f : α → ℝ} (hf : Measurable f) (m : ℝ) :
    IsMedian P (fun ω ↦ f (U ω)) m ↔ IsMedian μ f m := by
  have h1 : MeasurableSet {a : α | f a ≤ m} := measurableSet_le hf measurable_const
  have h2 : MeasurableSet {a : α | m ≤ f a} := measurableSet_le measurable_const hf
  rw [isMedian_iff, isMedian_iff, hU.measureReal_eq (p := fun a ↦ f a ≤ m) h1,
    hU.measureReal_eq (p := fun a ↦ m ≤ f a) h2]

/-- **Random-variable spherical Lévy concentration around a median (closed tail)**: if `U` has
law `uniformSphereMeasure E` under `P` and `f` is `L`-Lipschitz (`L > 0`) with `P`-median `m`,
then `P.real {ω | r ≤ |f (U ω) - m|} ≤ 2 * exp (-(1 / 8192) * finrank ℝ E * r ^ 2 / L ^ 2)`. -/
theorem HasLaw.abs_sub_median_ge_le_uniformSphereMeasure [Nontrivial E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → sphere (0 : E) 1}
    (hU : HasLaw U (uniformSphereMeasure E) P)
    {L : ℝ≥0} (hL : 0 < L) {f : sphere (0 : E) 1 → ℝ} (hf : LipschitzWith L f)
    {m : ℝ} (hm : IsMedian P (fun ω ↦ f (U ω)) m) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r ≤ |f (U ω) - m|} ≤
      2 * Real.exp (-(1 / 8192 : ℝ) * (Module.finrank ℝ E : ℝ) * r ^ 2 / (L : ℝ) ^ 2) := by
  have hm' := (hU.isMedian_comp_iff hf.continuous.measurable m).mp hm
  have hset : MeasurableSet {u : sphere (0 : E) 1 | r ≤ |f u - m|} :=
    measurableSet_le measurable_const
      (continuous_abs.comp (hf.continuous.sub continuous_const)).measurable
  rw [hU.measureReal_eq (p := fun u ↦ r ≤ |f u - m|) hset]
  exact uniformSphereMeasure_abs_sub_median_ge_le_of_lipschitzWith hL hf hm' hr

/-- **Random-variable spherical Lévy concentration around a median (strict tail)**. -/
theorem HasLaw.abs_sub_median_gt_le_uniformSphereMeasure [Nontrivial E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → sphere (0 : E) 1}
    (hU : HasLaw U (uniformSphereMeasure E) P)
    {L : ℝ≥0} (hL : 0 < L) {f : sphere (0 : E) 1 → ℝ} (hf : LipschitzWith L f)
    {m : ℝ} (hm : IsMedian P (fun ω ↦ f (U ω)) m) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r < |f (U ω) - m|} ≤
      2 * Real.exp (-(1 / 8192 : ℝ) * (Module.finrank ℝ E : ℝ) * r ^ 2 / (L : ℝ) ^ 2) := by
  have := hU.isProbabilityMeasure
  exact (measureReal_mono (s₁ := {ω | r < |f (U ω) - m|}) (s₂ := {ω | r ≤ |f (U ω) - m|})
    fun _ hx ↦ le_of_lt (Set.mem_ofPred_eq.mp hx)).trans
    (hU.abs_sub_median_ge_le_uniformSphereMeasure hL hf hm hr)

/-! ### 2. Median–Mean Gap and $L^p$ Transfers on the Sphere -/

private lemma uniformSphereMeasure_gaussian_median_tail [Nontrivial E]
    {L : ℝ≥0} (hL : 0 < L) {f : sphere (0 : E) 1 → ℝ} (hf : LipschitzWith L f)
    {m : ℝ} (hm : IsMedian (uniformSphereMeasure E) f m) (s : ℝ) (hs : 0 ≤ s) :
    (uniformSphereMeasure E).real {u | s ≤ |f u - m|} ≤
      2 * Real.exp (-(s ^ 2) / (8192 * (L : ℝ) ^ 2 / (Module.finrank ℝ E : ℝ))) := by
  refine (uniformSphereMeasure_abs_sub_median_ge_le_of_lipschitzWith hL hf hm hs).trans_eq ?_
  have hd : (Module.finrank ℝ E : ℝ) ≠ 0 := (Nat.cast_pos.mpr Module.finrank_pos).ne'
  have hL' : (L : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hL).ne'
  congr 2
  field_simp [hd, hL']

private lemma hasSubWeibullTail_sub_median_uniformSphereMeasure [Nontrivial E]
    {L : ℝ≥0} (hL : 0 < L) {f : sphere (0 : E) 1 → ℝ} (hf : LipschitzWith L f)
    {m : ℝ} (hm : IsMedian (uniformSphereMeasure E) f m) :
    HasSubWeibullTail (fun u ↦ f u - m) (uniformSphereMeasure E) 2
      ((L : ℝ) * Real.sqrt (8192 / (Module.finrank ℝ E : ℝ))) 2 := by
  have hd : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
  have hL' : (0 : ℝ) < L := NNReal.coe_pos.mpr hL
  rw [hasSubWeibullTail_iff_measureReal]
  refine ⟨zero_lt_two, by positivity, zero_lt_two, fun t ht ↦ ?_⟩
  refine (uniformSphereMeasure_abs_sub_median_ge_le_of_lipschitzWith hL hf hm ht).trans_eq ?_
  congr 2
  rw [Real.rpow_two, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp [hd.ne', hL'.ne']

/-- **Spherical Lipschitz median–mean gap**: every median `m` of an `L`-Lipschitz function `f`
(`L > 0`) on `sphere (0 : E) 1` satisfies
`|∫ u, f u ∂uniformSphereMeasure E - m| ≤ L * √(8192 * π / finrank ℝ E)`. -/
theorem abs_integral_sub_median_le_of_lipschitzWith_uniformSphereMeasure [Nontrivial E]
    {L : ℝ≥0} (hL : 0 < L) {f : sphere (0 : E) 1 → ℝ} (hf : LipschitzWith L f)
    {m : ℝ} (hm : IsMedian (uniformSphereMeasure E) f m) :
    |∫ u, f u ∂uniformSphereMeasure E - m| ≤
      (L : ℝ) * Real.sqrt (8192 * Real.pi / (Module.finrank ℝ E : ℝ)) := by
  have hd : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
  have hL' : (0 : ℝ) < L := NNReal.coe_pos.mpr hL
  have hgap := abs_integral_sub_le_of_gaussian_median_tail hf.continuous.measurable zero_lt_two
    (v := 8192 * (L : ℝ) ^ 2 / (Module.finrank ℝ E : ℝ)) (by positivity)
    (uniformSphereMeasure_gaussian_median_tail hL hf hm)
  refine hgap.trans_eq ?_
  rw [show Real.pi * (8192 * (L : ℝ) ^ 2 / (Module.finrank ℝ E : ℝ)) =
      (L : ℝ) ^ 2 * (8192 * Real.pi / (Module.finrank ℝ E : ℝ)) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hL'.le]
  ring

/-- **$L^p$ moment bound around a median for Lipschitz observables on the sphere** (`p > 0`). -/
theorem integral_abs_sub_median_rpow_le_of_lipschitzWith_uniformSphereMeasure [Nontrivial E]
    {L : ℝ≥0} (hL : 0 < L) {f : sphere (0 : E) 1 → ℝ} (hf : LipschitzWith L f)
    {m : ℝ} (hm : IsMedian (uniformSphereMeasure E) f m) {p : ℝ} (hp : 0 < p) :
    ∫ u, |f u - m| ^ p ∂uniformSphereMeasure E ≤
      2 * ((L : ℝ) * Real.sqrt (8192 / (Module.finrank ℝ E : ℝ))) ^ p * Real.Gamma (p / 2 + 1) :=
  (hasSubWeibullTail_sub_median_uniformSphereMeasure hL hf hm).integral_abs_rpow_le
    (hf.continuous.sub continuous_const).measurable.aemeasurable hp

/-- **$L^p$-norm bound around a median for Lipschitz observables on the sphere** (`p > 0`). -/
theorem rpow_integral_abs_sub_median_rpow_le_of_lipschitzWith_uniformSphereMeasure [Nontrivial E]
    {L : ℝ≥0} (hL : 0 < L) {f : sphere (0 : E) 1 → ℝ} (hf : LipschitzWith L f)
    {m : ℝ} (hm : IsMedian (uniformSphereMeasure E) f m) {p : ℝ} (hp : 0 < p) :
    (∫ u, |f u - m| ^ p ∂uniformSphereMeasure E) ^ (1 / p) ≤
      (2 * Real.Gamma (p / 2 + 1)) ^ (1 / p) *
        ((L : ℝ) * Real.sqrt (8192 / (Module.finrank ℝ E : ℝ))) := by
  have hd : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
  have hL' : (0 : ℝ) < L := NNReal.coe_pos.mpr hL
  let K : ℝ := (L : ℝ) * Real.sqrt (8192 / (Module.finrank ℝ E : ℝ))
  have hK : 0 ≤ K := by positivity
  have hint := integral_abs_sub_median_rpow_le_of_lipschitzWith_uniformSphereMeasure hL hf hm hp
  have hpow := Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    hint (one_div_nonneg.mpr hp.le)
  rw [show 2 * K ^ p * Real.Gamma (p / 2 + 1) = (2 * Real.Gamma (p / 2 + 1)) * K ^ p by ring,
    Real.mul_rpow (by positivity [Real.Gamma_pos_of_pos (by positivity : 0 < p / 2 + 1)])
      (Real.rpow_nonneg hK p),
    ← Real.rpow_mul hK, mul_one_div_cancel hp.ne', Real.rpow_one] at hpow
  exact hpow

private lemma eLpNorm_toReal_eq_rpow_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} {p : ℝ} (hp0 : 0 < p) (hg : MemLp g (ENNReal.ofReal p) μ) :
    (eLpNorm g (ENNReal.ofReal p) μ).toReal = (∫ a, |g a| ^ p ∂μ) ^ (1 / p) := by
  have hp_pos : (0 : ℝ≥0∞) < ENNReal.ofReal p := ENNReal.ofReal_pos.mpr hp0
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hint : Integrable (fun a ↦ |g a| ^ p) μ := by
    have h := hg.integrable_norm_rpow hp_pos.ne' hp_top
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using h
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_pos.ne' hp_top hg.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  have hlin : ∫⁻ a, ‖g a‖ₑ ^ p ∂μ = ENNReal.ofReal (∫ a, |g a| ^ p ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
    refine lintegral_congr fun a ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  rw [hlin, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]

private lemma memLp_of_lipschitzWith_sphere
    {L : ℝ≥0} {f : sphere (0 : E) 1 → ℝ} (hf : LipschitzWith L f)
    {m : ℝ} (hm : IsMedian (uniformSphereMeasure E) f m) (p : ℝ≥0∞) :
    MemLp f p (uniformSphereMeasure E) :=
  MemLp.of_bound hf.continuous.aestronglyMeasurable (|m| + 2 * (L : ℝ))
    (.of_forall fun u ↦ by
      rw [Real.norm_eq_abs]
      have hbd := abs_sub_median_le_two_mul_lipschitzWith hf hm u
      linarith [abs_sub_abs_le_abs_sub (f u) m])

/-- **$L^p$ median–expectation transfer for Lipschitz observables on the sphere** (`1 ≤ p`):
`|‖f‖_{L^p} - |m|| ≤ (2 * Γ(p / 2 + 1)) ^ (1 / p) * L * √(8192 / finrank ℝ E)`. -/
theorem abs_rpow_integral_abs_rpow_sub_abs_median_le_of_lipschitzWith_uniformSphereMeasure
    [Nontrivial E] {L : ℝ≥0} (hL : 0 < L) {f : sphere (0 : E) 1 → ℝ} (hf : LipschitzWith L f)
    {m : ℝ} (hm : IsMedian (uniformSphereMeasure E) f m) {p : ℝ} (hp : 1 ≤ p) :
    abs ((∫ u, |f u| ^ p ∂uniformSphereMeasure E) ^ (1 / p) - |m|) ≤
      (2 * Real.Gamma (p / 2 + 1)) ^ (1 / p) *
        ((L : ℝ) * Real.sqrt (8192 / (Module.finrank ℝ E : ℝ))) := by
  let μ := uniformSphereMeasure E
  have hp0 : 0 < p := by linarith
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hf_mem := memLp_of_lipschitzWith_sphere hf hm (ENNReal.ofReal p)
  have hm_mem : MemLp (fun _ : sphere (0 : E) 1 ↦ m) (ENNReal.ofReal p) μ := memLp_const m
  have hdiff_mem : MemLp (fun u ↦ f u - m) (ENNReal.ofReal p) μ := hf_mem.sub hm_mem
  have hf_norm := eLpNorm_toReal_eq_rpow_integral hp0 hf_mem
  have hm_norm : (eLpNorm (fun _ : sphere (0 : E) 1 ↦ m) (ENNReal.ofReal p) μ).toReal = |m| := by
    rw [eLpNorm_toReal_eq_rpow_integral hp0 hm_mem, integral_const, probReal_univ, one_smul,
      ← Real.rpow_mul (abs_nonneg m), mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hdiff_norm := eLpNorm_toReal_eq_rpow_integral hp0 hdiff_mem
  have htri₁ : eLpNorm f (ENNReal.ofReal p) μ ≤
      eLpNorm (fun u ↦ f u - m) (ENNReal.ofReal p) μ +
        eLpNorm (fun _ : sphere (0 : E) 1 ↦ m) (ENNReal.ofReal p) μ := by
    have hsum : f = (fun u ↦ f u - m) + (fun _ : sphere (0 : E) 1 ↦ m) := by ext u; simp
    conv_lhs => rw [hsum]
    exact eLpNorm_add_le hp_enn
  have htri₂ : eLpNorm (fun _ : sphere (0 : E) 1 ↦ m) (ENNReal.ofReal p) μ ≤
      eLpNorm f (ENNReal.ofReal p) μ + eLpNorm (fun u ↦ f u - m) (ENNReal.ofReal p) μ := by
    have hsum : (fun _ : sphere (0 : E) 1 ↦ m) = f + -(fun u ↦ f u - m) := by ext u; simp
    conv_lhs => rw [hsum]
    refine (eLpNorm_add_le hp_enn).trans_eq ?_
    rw [eLpNorm_neg]
  have hreal₁ : (∫ u, |f u| ^ p ∂μ) ^ (1 / p) ≤ (∫ u, |f u - m| ^ p ∂μ) ^ (1 / p) + |m| := by
    rw [← hf_norm, ← hdiff_norm, ← hm_norm, ← ENNReal.toReal_add hdiff_mem.eLpNorm_ne_top
      hm_mem.eLpNorm_ne_top]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hdiff_mem.eLpNorm_ne_top,
      hm_mem.eLpNorm_ne_top⟩) htri₁
  have hreal₂ : |m| ≤ (∫ u, |f u| ^ p ∂μ) ^ (1 / p) + (∫ u, |f u - m| ^ p ∂μ) ^ (1 / p) := by
    rw [← hm_norm, ← hf_norm, ← hdiff_norm, ← ENNReal.toReal_add hf_mem.eLpNorm_ne_top
      hdiff_mem.eLpNorm_ne_top]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf_mem.eLpNorm_ne_top,
      hdiff_mem.eLpNorm_ne_top⟩) htri₂
  have hbd :=
    rpow_integral_abs_sub_median_rpow_le_of_lipschitzWith_uniformSphereMeasure hL hf hm hp0
  exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans hbd

/-- **$L^p$-norm bound around the expectation for Lipschitz observables on the sphere**
(`1 ≤ p`). -/
theorem rpow_integral_abs_sub_integral_rpow_le_of_lipschitzWith_uniformSphereMeasure
    [Nontrivial E] {L : ℝ≥0} (hL : 0 < L) {f : sphere (0 : E) 1 → ℝ} (hf : LipschitzWith L f)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫ u, |f u - ∫ y, f y ∂uniformSphereMeasure E| ^ p ∂uniformSphereMeasure E) ^ (1 / p) ≤
      2 * (2 * Real.Gamma (p / 2 + 1)) ^ (1 / p) *
        ((L : ℝ) * Real.sqrt (8192 / (Module.finrank ℝ E : ℝ))) := by
  let μ := uniformSphereMeasure E
  obtain ⟨m, hm⟩ := exists_isMedian μ hf.continuous.measurable
  have hp0 : 0 < p := by linarith
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  let μf : ℝ := ∫ y, f y ∂μ
  have hf_mem := memLp_of_lipschitzWith_sphere hf hm (ENNReal.ofReal p)
  have hfm_mem : MemLp (fun u ↦ f u - m) (ENNReal.ofReal p) μ := hf_mem.sub (memLp_const m)
  have hgap_mem : MemLp (fun _ : sphere (0 : E) 1 ↦ m - μf) (ENNReal.ofReal p) μ :=
    memLp_const (m - μf)
  have hfμ_mem : MemLp (fun u ↦ f u - μf) (ENNReal.ofReal p) μ := hf_mem.sub (memLp_const μf)
  have htri : eLpNorm (fun u ↦ f u - μf) (ENNReal.ofReal p) μ ≤
      eLpNorm (fun u ↦ f u - m) (ENNReal.ofReal p) μ +
        eLpNorm (fun _ : sphere (0 : E) 1 ↦ m - μf) (ENNReal.ofReal p) μ := by
    have hsum : (fun u ↦ f u - μf) = (fun u ↦ f u - m) + (fun _ : sphere (0 : E) 1 ↦ m - μf) := by
      ext u; simp [sub_add_sub_cancel]
    conv_lhs => rw [hsum]
    exact eLpNorm_add_le hp_enn
  have hreal_tri : (∫ u, |f u - μf| ^ p ∂μ) ^ (1 / p) ≤
      (∫ u, |f u - m| ^ p ∂μ) ^ (1 / p) + |m - μf| := by
    rw [← eLpNorm_toReal_eq_rpow_integral hp0 hfμ_mem,
      ← eLpNorm_toReal_eq_rpow_integral hp0 hfm_mem,
      ← show (eLpNorm (fun _ : sphere (0 : E) 1 ↦ m - μf) (ENNReal.ofReal p) μ).toReal =
          |m - μf| by
        rw [eLpNorm_toReal_eq_rpow_integral hp0 hgap_mem, integral_const, probReal_univ, one_smul,
          ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one],
      ← ENNReal.toReal_add hfm_mem.eLpNorm_ne_top hgap_mem.eLpNorm_ne_top]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfm_mem.eLpNorm_ne_top,
      hgap_mem.eLpNorm_ne_top⟩) htri
  have hmean_le_lp : |m - μf| ≤ (∫ u, |f u - m| ^ p ∂μ) ^ (1 / p) := by
    rw [abs_sub_comm]
    calc |μf - m| = |∫ u, (f u - m) ∂μ| := by
          rw [integral_sub (hf_mem.integrable hp_enn) (integrable_const m),
            integral_const, probReal_univ, one_smul]
      _ ≤ ∫ u, |f u - m| ∂μ := abs_integral_le_integral_abs
      _ = (eLpNorm (fun u ↦ f u - m) (ENNReal.ofReal 1) μ).toReal := by
          have h1_mem : MemLp (fun u ↦ f u - m) (ENNReal.ofReal 1) μ :=
            (memLp_of_lipschitzWith_sphere hf hm (ENNReal.ofReal 1)).sub (memLp_const m)
          have h1 := eLpNorm_toReal_eq_rpow_integral one_pos h1_mem
          simpa using h1.symm
      _ ≤ (eLpNorm (fun u ↦ f u - m) (ENNReal.ofReal p) μ).toReal := by
          refine ENNReal.toReal_mono hfm_mem.eLpNorm_ne_top ?_
          rw [ENNReal.ofReal_one]
          exact eLpNorm_le_eLpNorm_of_exponent_le hp_enn
      _ = (∫ u, |f u - m| ^ p ∂μ) ^ (1 / p) := eLpNorm_toReal_eq_rpow_integral hp0 hfm_mem
  have hbd :=
    rpow_integral_abs_sub_median_rpow_le_of_lipschitzWith_uniformSphereMeasure hL hf hm hp0
  linarith

end SphericalLevy

/-! ### 3. Complex Unit-Sphere Coordinate Marginals and Exact $L^p$ Moments -/

section ComplexSphere

variable {ι : Type*} [Fintype ι]

/-- Identify a real unit vector in `EuclideanSpace ℝ (ι ⊕ ι)` with its corresponding complex
unit vector in `ι → ℂ` via `TauCeti.complexToRealEuclidean ι`. -/
@[expose]
def complexSphereSample (u : sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1) : ι → ℂ :=
  (complexToRealEuclidean ι).symm u.val

/-- Definitional unfolding of `ProbabilityTheory.complexSphereSample`. -/
theorem complexSphereSample_def (u : sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1) :
    complexSphereSample u = (complexToRealEuclidean ι).symm u.val := rfl

/-- Coordinatewise formula for `ProbabilityTheory.complexSphereSample`. -/
@[simp, grind =]
theorem complexSphereSample_apply (u : sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1) (i : ι) :
    complexSphereSample u i = (u.val (Sum.inl i) : ℂ) + (u.val (Sum.inr i) : ℂ) * Complex.I := by
  rw [complexSphereSample, complexToRealEuclidean_symm_apply]

/-- Real part of a coordinate of `ProbabilityTheory.complexSphereSample`. -/
theorem complexSphereSample_re (u : sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1) (i : ι) :
    (complexSphereSample u i).re = u.val (Sum.inl i) := by
  rw [complexSphereSample, complexToRealEuclidean_symm_apply_re]

/-- Imaginary part of a coordinate of `ProbabilityTheory.complexSphereSample`. -/
theorem complexSphereSample_im (u : sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1) (i : ι) :
    (complexSphereSample u i).im = u.val (Sum.inr i) := by
  rw [complexSphereSample, complexToRealEuclidean_symm_apply_im]

/-- `ProbabilityTheory.complexSphereSample` is continuous. -/
theorem continuous_complexSphereSample :
    Continuous (complexSphereSample (ι := ι)) :=
  (complexToRealEuclidean ι).symm.continuous.comp continuous_subtypeVal

/-- `ProbabilityTheory.complexSphereSample` is measurable. -/
@[fun_prop]
theorem measurable_complexSphereSample :
    Measurable (complexSphereSample (ι := ι)) :=
  continuous_complexSphereSample.measurable

/-- Squared complex modulus of a coordinate of `complexSphereSample` in real coordinates. -/
theorem norm_sq_complexSphereSample_apply (u : sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1) (i : ι) :
    ‖complexSphereSample u i‖ ^ 2 = (u.val (Sum.inl i)) ^ 2 + (u.val (Sum.inr i)) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, complexSphereSample_re, complexSphereSample_im,
    sq, sq]

/-- A `complexSphereSample` vector always has complex $\ell^2$-norm squared equal to `1`. -/
theorem sum_norm_sq_complexSphereSample (u : sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1) :
    ∑ i, ‖complexSphereSample u i‖ ^ 2 = 1 := by
  have h1 : ‖u.val‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere u, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at h1
  simpa only [Fintype.sum_sum_type, Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib,
    ← norm_sq_complexSphereSample_apply] using h1

/-- **Beta marginal of squared complex sphere coordinates**: for `N = Fintype.card ι ≥ 2` and
any coordinate `i₀ : ι`, `‖complexSphereSample u i₀‖ ^ 2` under
`uniformSphereMeasure (EuclideanSpace ℝ (ι ⊕ ι))` has law `betaMeasure 1 (N - 1)`. -/
theorem map_norm_sq_eval_complexSphereSample [Nontrivial ι] (i₀ : ι) :
    (uniformSphereMeasure (EuclideanSpace ℝ (ι ⊕ ι))).map
        (fun u ↦ ‖complexSphereSample u i₀‖ ^ 2) =
      betaMeasure 1 ((Fintype.card ι : ℝ) - 1) := by
  classical
  let s : Finset (ι ⊕ ι) := {Sum.inl i₀, Sum.inr i₀}
  have hs : s.Nonempty := ⟨Sum.inl i₀, by simp [s]⟩
  have hsc : sᶜ.Nonempty := by
    obtain ⟨j, hj⟩ := exists_ne i₀
    exact ⟨Sum.inl j, by simp [s, hj]⟩
  have hcard : s.card = 2 := Finset.card_pair (by simp)
  have hcompl_card : sᶜ.card = 2 * Fintype.card ι - 2 := by
    rw [Finset.card_compl, Fintype.card_sum, hcard]
    omega
  have hle2 : 2 ≤ 2 * Fintype.card ι := by
    have := Fintype.one_lt_card (α := ι); omega
  have hblock := map_sum_sq_uniformSphereMeasure (ι := ι ⊕ ι) hs hsc
  have hfun : (fun u : sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1 ↦ ∑ k ∈ s, (u.val k) ^ 2) =
      fun u ↦ ‖complexSphereSample u i₀‖ ^ 2 := by
    ext u
    simp only [s, Finset.sum_pair (by simp : Sum.inl i₀ ≠ Sum.inr i₀),
      norm_sq_complexSphereSample_apply]
  rw [hfun] at hblock
  refine hblock.trans ?_
  rw [hcard, hcompl_card, Nat.cast_sub hle2]
  congr 1 <;> [norm_num; (push_cast; ring)]

/-- Random-variable version of `ProbabilityTheory.map_norm_sq_eval_complexSphereSample`. -/
theorem HasLaw.norm_sq_eval_complexSphereSample [Nontrivial ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1}
    (hU : HasLaw U (uniformSphereMeasure (EuclideanSpace ℝ (ι ⊕ ι))) P) (i₀ : ι) :
    HasLaw (fun ω ↦ ‖complexSphereSample (U ω) i₀‖ ^ 2)
      (betaMeasure 1 ((Fintype.card ι : ℝ) - 1)) P :=
  (HasLaw.mk (by fun_prop) (map_norm_sq_eval_complexSphereSample i₀)).fun_comp hU

/-- **Exact spherical cap tail of a complex unit-sphere coordinate**: for `N = Fintype.card ι ≥ 2`,
`i₀ : ι`, and `0 ≤ θ ≤ π / 2`,
`(uniformSphereMeasure (EuclideanSpace ℝ (ι ⊕ ι))).real {u | cos θ < ‖complexSphereSample u i₀‖}`
equals `(sin θ) ^ (2 * N - 2)`. -/
theorem uniformSphereMeasure_cos_lt_norm_complexSphereSample [Nontrivial ι] (i₀ : ι)
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ Real.pi / 2) :
    (uniformSphereMeasure (EuclideanSpace ℝ (ι ⊕ ι))).real
        {u | Real.cos θ < ‖complexSphereSample u i₀‖} =
      Real.sin θ ^ (2 * Fintype.card ι - 2) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hb : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hN
    linarith
  have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ₁⟩
  have hset : {u : sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1 |
        Real.cos θ < ‖complexSphereSample u i₀‖} =
      (fun u ↦ ‖complexSphereSample u i₀‖ ^ 2) ⁻¹' Set.Ioi (Real.cos θ ^ 2) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
    exact (sq_lt_sq₀ hcos_nn (norm_nonneg _)).symm
  have hmeas : Measurable (fun u : sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1 ↦
      ‖complexSphereSample u i₀‖ ^ 2) := by fun_prop
  rw [hset, Measure.real, ← Measure.map_apply hmeas measurableSet_Ioi,
    map_norm_sq_eval_complexSphereSample i₀, ← Measure.real,
    measureReal_Ioi_betaMeasure one_pos hb,
    regularizedIncompleteBeta_one_left hb (sq_nonneg _) (Real.cos_sq_le_one θ)]
  have h1sub : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  rw [sub_sub_cancel, h1sub,
    show (Fintype.card ι : ℝ) - 1 = ((Fintype.card ι - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega), Nat.cast_one],
    Real.rpow_natCast, ← pow_mul, show 2 * (Fintype.card ι - 1) = 2 * Fintype.card ι - 2 by omega]

/-- **Non-strict spherical cap tail of a complex unit-sphere coordinate**: since the Beta law has
no atoms, replacing `<` by `≤` yields the same exact probability `(sin θ) ^ (2 * N - 2)`. -/
theorem uniformSphereMeasure_cos_le_norm_complexSphereSample [Nontrivial ι] (i₀ : ι)
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ Real.pi / 2) :
    (uniformSphereMeasure (EuclideanSpace ℝ (ι ⊕ ι))).real
        {u | Real.cos θ ≤ ‖complexSphereSample u i₀‖} =
      Real.sin θ ^ (2 * Fintype.card ι - 2) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hb : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hN
    linarith
  have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ₁⟩
  have hset_le : {u : sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1 |
        Real.cos θ ≤ ‖complexSphereSample u i₀‖} =
      (fun u ↦ ‖complexSphereSample u i₀‖ ^ 2) ⁻¹' Set.Ici (Real.cos θ ^ 2) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici]
    exact (sq_le_sq₀ hcos_nn (norm_nonneg _)).symm
  have hmeas : Measurable (fun u : sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1 ↦
      ‖complexSphereSample u i₀‖ ^ 2) := by fun_prop
  have hsing : betaMeasure 1 ((Fintype.card ι : ℝ) - 1) {Real.cos θ ^ 2} = 0 := by
    rw [betaMeasure_eq_withDensity_ofReal, withDensity_apply _ (measurableSet_singleton _),
      Measure.restrict_singleton, Real.volume_singleton, zero_smul, lintegral_zero_measure]
  have hIci_eq : (betaMeasure 1 ((Fintype.card ι : ℝ) - 1)).real (Set.Ici (Real.cos θ ^ 2)) =
      (betaMeasure 1 ((Fintype.card ι : ℝ) - 1)).real (Set.Ioi (Real.cos θ ^ 2)) := by
    have := isProbabilityMeasureBeta one_pos hb
    refine le_antisymm ?_ (measureReal_mono Set.Ioi_subset_Ici_self)
    have hsub : Set.Ici (Real.cos θ ^ 2) ⊆ Set.Ioi (Real.cos θ ^ 2) ∪ {Real.cos θ ^ 2} :=
      fun x hx ↦ by
        rcases lt_or_eq_of_le (Set.mem_Ici.mp hx) with h | h
        · exact Or.inl h
        · exact Or.inr h.symm
    have h0 : (betaMeasure 1 ((Fintype.card ι : ℝ) - 1)).real {Real.cos θ ^ 2} = 0 := by
      simp [Measure.real, hsing]
    linarith [measureReal_mono (μ := betaMeasure 1 ((Fintype.card ι : ℝ) - 1)) hsub,
      measureReal_union_le (μ := betaMeasure 1 ((Fintype.card ι : ℝ) - 1))
        (Set.Ioi (Real.cos θ ^ 2)) {Real.cos θ ^ 2}]
  rw [hset_le, Measure.real, ← Measure.map_apply hmeas measurableSet_Ici,
    map_norm_sq_eval_complexSphereSample i₀, ← Measure.real, hIci_eq,
    measureReal_Ioi_betaMeasure one_pos hb,
    regularizedIncompleteBeta_one_left hb (sq_nonneg _) (Real.cos_sq_le_one θ)]
  have h1sub : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  rw [sub_sub_cancel, h1sub,
    show (Fintype.card ι : ℝ) - 1 = ((Fintype.card ι - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega), Nat.cast_one],
    Real.rpow_natCast, ← pow_mul, show 2 * (Fintype.card ι - 1) = 2 * Fintype.card ι - 2 by omega]

/-- Random-variable version of
`ProbabilityTheory.uniformSphereMeasure_cos_lt_norm_complexSphereSample`. -/
theorem HasLaw.cos_lt_norm_complexSphereSample [Nontrivial ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1}
    (hU : HasLaw U (uniformSphereMeasure (EuclideanSpace ℝ (ι ⊕ ι))) P)
    (i₀ : ι) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ Real.pi / 2) :
    P.real {ω | Real.cos θ < ‖complexSphereSample (U ω) i₀‖} =
      Real.sin θ ^ (2 * Fintype.card ι - 2) := by
  have hset : MeasurableSet {u : sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1 |
      Real.cos θ < ‖complexSphereSample u i₀‖} :=
    measurableSet_lt measurable_const (continuous_norm.comp
      ((continuous_apply i₀).comp continuous_complexSphereSample)).measurable
  rw [hU.measureReal_eq (p := fun u ↦ Real.cos θ < ‖complexSphereSample u i₀‖) hset]
  exact uniformSphereMeasure_cos_lt_norm_complexSphereSample i₀ hθ₀ hθ₁

private def unitaryToRealIsometry (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) :
    EuclideanSpace ℝ (ι ⊕ ι) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι ⊕ ι) where
  toFun x :=
    complexToRealEuclidean ι (U (WithLp.toLp 2 ((complexToRealEuclidean ι).symm x))).ofLp
  invFun x :=
    complexToRealEuclidean ι (U.symm (WithLp.toLp 2 ((complexToRealEuclidean ι).symm x))).ofLp
  left_inv x := by
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    erw [WithLp.toLp_ofLp, U.symm_apply_apply, WithLp.ofLp_toLp,
      ContinuousLinearEquiv.apply_symm_apply]
  right_inv x := by
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    erw [WithLp.toLp_ofLp, U.apply_symm_apply, WithLp.ofLp_toLp,
      ContinuousLinearEquiv.apply_symm_apply]
  map_add' x y := by
    have hadd : WithLp.toLp 2 ((complexToRealEuclidean ι).symm (x + y)) =
        WithLp.toLp 2 ((complexToRealEuclidean ι).symm x) +
          WithLp.toLp 2 ((complexToRealEuclidean ι).symm y) := by
      ext i; simp [map_add]
    rw [hadd, U.map_add, WithLp.ofLp_add, map_add]
  map_smul' r x := by
    have hsmul : WithLp.toLp 2 ((complexToRealEuclidean ι).symm (r • x)) =
        (r : ℂ) • WithLp.toLp 2 ((complexToRealEuclidean ι).symm x) := by
      ext i; simp [map_smul]
    rw [hsmul, U.map_smul, WithLp.ofLp_smul]
    ext k
    rcases k with j | j <;> simp
  norm_map' x := by
    change ‖complexToRealEuclidean ι (U (WithLp.toLp 2 ((complexToRealEuclidean ι).symm x))).ofLp‖ =
      ‖x‖
    rw [TauCeti.norm_complexToRealEuclidean]
    erw [WithLp.toLp_ofLp, U.norm_map, ← TauCeti.norm_complexToRealEuclidean,
      ContinuousLinearEquiv.apply_symm_apply]

private lemma integral_norm_eval_rpow_complexSphereSample [Nonempty ι] (i₀ : ι)
    {p : ℝ} (hp : 0 < p) :
    ∫ u, ‖complexSphereSample u i₀‖ ^ p ∂uniformSphereMeasure (EuclideanSpace ℝ (ι ⊕ ι)) =
      Real.Gamma (p / 2 + 1) * Real.Gamma (Fintype.card ι) /
        Real.Gamma (p / 2 + (Fintype.card ι : ℝ)) := by
  by_cases hN : Nontrivial ι
  · have hb : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
      have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.one_lt_card (α := ι)
      linarith
    have hpow : (fun u : sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1 ↦
          ‖complexSphereSample u i₀‖ ^ p) =
        fun u ↦ (‖complexSphereSample u i₀‖ ^ 2) ^ (p / 2) := by
      ext u
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; ring
    have hmeas : Measurable (fun u : sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1 ↦
        ‖complexSphereSample u i₀‖ ^ 2) := by fun_prop
    have hint := integral_map (μ := uniformSphereMeasure (EuclideanSpace ℝ (ι ⊕ ι)))
      hmeas.aemeasurable
      (continuous_id.rpow_const (p := p / 2) (fun _ ↦ Or.inr (by positivity))).aestronglyMeasurable
    rw [map_norm_sq_eval_complexSphereSample i₀] at hint
    change ∫ x, x ^ (p / 2) ∂betaMeasure 1 ((Fintype.card ι : ℝ) - 1) =
        ∫ u, (‖complexSphereSample u i₀‖ ^ 2) ^ (p / 2)
          ∂uniformSphereMeasure (EuclideanSpace ℝ (ι ⊕ ι)) at hint
    rw [hpow, ← hint]
    have hbeta := integral_rpow_mul_one_sub_rpow_betaMeasure (α := 1)
      (β := (Fintype.card ι : ℝ) - 1) (q := p / 2) (s := 0) one_pos hb (by positivity)
      (by linarith)
    simp only [Real.rpow_zero, mul_one, add_zero] at hbeta
    rw [hbeta, ProbabilityTheory.beta, ProbabilityTheory.beta]
    have h1 : Real.Gamma 1 = 1 := Real.Gamma_one
    have h2 : (0 : ℝ) < Real.Gamma (p / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    have h3 : (0 : ℝ) < Real.Gamma ((Fintype.card ι : ℝ) - 1) := Real.Gamma_pos_of_pos hb
    have h4 : (0 : ℝ) < Real.Gamma (Fintype.card ι) :=
      Real.Gamma_pos_of_pos (by linarith)
    have h5 : (0 : ℝ) < Real.Gamma (p / 2 + (Fintype.card ι : ℝ)) :=
      Real.Gamma_pos_of_pos (by linarith)
    rw [show 1 + p / 2 = p / 2 + 1 by ring,
      show p / 2 + 1 + ((Fintype.card ι : ℝ) - 1) = p / 2 + (Fintype.card ι : ℝ) by ring,
      show 1 + ((Fintype.card ι : ℝ) - 1) = (Fintype.card ι : ℝ) by ring, h1]
    field_simp [h3.ne', h4.ne', h5.ne']
  · have : Subsingleton ι := not_nontrivial_iff_subsingleton.mp hN
    have hcard : Fintype.card ι = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨i₀, fun j ↦ Subsingleton.elim j i₀⟩
    have hconst : ∀ u : sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1,
        ‖complexSphereSample u i₀‖ ^ p = 1 := fun u ↦ by
      have hsq := sum_norm_sq_complexSphereSample u
      rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ absurd (Subsingleton.elim j i₀) hj)
        (fun h ↦ absurd (Finset.mem_univ i₀) h)] at hsq
      have hnorm1 : ‖complexSphereSample u i₀‖ = 1 := by
        nlinarith [norm_nonneg (complexSphereSample u i₀)]
      rw [hnorm1, Real.one_rpow]
    have : Nontrivial (ι ⊕ ι) := ⟨⟨Sum.inl i₀, Sum.inr i₀, by simp⟩⟩
    rw [integral_congr_ae (.of_forall hconst), integral_const, probReal_univ, one_smul, hcard,
      Nat.cast_one, Real.Gamma_one, mul_one,
      div_self (Real.Gamma_pos_of_pos (by positivity)).ne']

/-- **Exact $L^p$ moment of any complex linear form on the complex unit sphere**: for any
nonempty finite index set `ι` (`N = Fintype.card ι ≥ 1`), any `v : ι → ℂ`, and any `p > 0`,
`∫ u, ‖∑ i, complexSphereSample u i * v i‖ ^ p ∂uniformSphereMeasure (EuclideanSpace ℝ (ι ⊕ ι)) =
  (∑ i, ‖v i‖ ^ 2) ^ (p / 2) * (Γ(p / 2 + 1) * Γ(N) / Γ(p / 2 + N))`. -/
theorem integral_norm_sum_mul_rpow_complexSphereSample [Nonempty ι] (v : ι → ℂ)
    {p : ℝ} (hp : 0 < p) :
    ∫ u, ‖∑ i, complexSphereSample u i * v i‖ ^ p
        ∂uniformSphereMeasure (EuclideanSpace ℝ (ι ⊕ ι)) =
      (∑ i, ‖v i‖ ^ 2) ^ (p / 2) *
        (Real.Gamma (p / 2 + 1) * Real.Gamma (Fintype.card ι) /
          Real.Gamma (p / 2 + (Fintype.card ι : ℝ))) := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  let vC : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i ↦ star (v i))
  let wC : EuclideanSpace ℂ ι := ‖vC‖ • EuclideanSpace.single i₀ (1 : ℂ)
  have hnorm_vw : ‖vC‖ = ‖wC‖ := by
    simp [wC, norm_smul, PiLp.norm_single]
  have hgram : ∀ a b : Unit,
      inner ℂ ((fun _ : Unit ↦ vC) a) ((fun _ : Unit ↦ vC) b) =
        inner ℂ ((fun _ : Unit ↦ wC) a) ((fun _ : Unit ↦ wC) b) := fun _ _ ↦ by
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hnorm_vw]
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_of_inner_eq hgram
  have hUv : U vC = wC := hU ()
  let T : EuclideanSpace ℝ (ι ⊕ ι) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι ⊕ ι) := unitaryToRealIsometry U
  let Ts : sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1 →
      sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1 := Subtype.map T fun x hx ↦ by simpa using hx
  have hTs_meas : Measurable Ts := T.continuous.measurable.subtype_map _
  have hmap : (uniformSphereMeasure (EuclideanSpace ℝ (ι ⊕ ι))).map Ts =
      uniformSphereMeasure (EuclideanSpace ℝ (ι ⊕ ι)) := T.map_uniformSphereMeasure
  have hpoint : ∀ u : sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1,
      ‖∑ i, complexSphereSample u i * v i‖ = ‖vC‖ * ‖complexSphereSample (Ts u) i₀‖ := fun u ↦ by
    let zu : EuclideanSpace ℂ ι := WithLp.toLp 2 (complexSphereSample u)
    have hzu : WithLp.toLp 2 (complexSphereSample (Ts u)) = U zu := by
      ext i
      change (complexToRealEuclidean ι).symm (T u.val) i = (U zu).ofLp i
      have hT : T u.val = complexToRealEuclidean ι
          (U (WithLp.toLp 2 ((complexToRealEuclidean ι).symm u.val))).ofLp := rfl
      rw [hT, ContinuousLinearEquiv.symm_apply_apply]
      rfl
    have hsum : ∑ i, complexSphereSample u i * v i = inner ℂ vC zu := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [vC, zu, mul_comm]
    have hinner : inner ℂ vC zu = (‖vC‖ : ℂ) * complexSphereSample (Ts u) i₀ := by
      rw [← U.inner_map_map, hUv, ← hzu]
      change inner ℂ ((‖vC‖ : ℂ) • EuclideanSpace.single i₀ (1 : ℂ))
          (WithLp.toLp 2 (complexSphereSample (Ts u))) =
        (‖vC‖ : ℂ) * complexSphereSample (Ts u) i₀
      rw [inner_smul_left, EuclideanSpace.inner_single_left]
      simp [Complex.conj_ofReal]
    rw [hsum, hinner, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg vC)]
  have hv_sq : ‖vC‖ ^ p = (∑ i, ‖v i‖ ^ 2) ^ (p / 2) := by
    have hsq : ‖vC‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [vC]
    rw [← hsq, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg vC)]
    congr 1; ring
  have hfun : (fun u : sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1 ↦
        ‖∑ i, complexSphereSample u i * v i‖ ^ p) =
      fun u ↦ (∑ i, ‖v i‖ ^ 2) ^ (p / 2) * ‖complexSphereSample (Ts u) i₀‖ ^ p := by
    ext u
    rw [hpoint u, Real.mul_rpow (norm_nonneg vC) (norm_nonneg _), hv_sq]
  rw [hfun, integral_const_mul]
  have hint := integral_map (μ := uniformSphereMeasure (EuclideanSpace ℝ (ι ⊕ ι)))
    hTs_meas.aemeasurable ((continuous_norm.comp
      ((continuous_apply i₀).comp continuous_complexSphereSample)).rpow_const
        (fun _ ↦ Or.inr hp.le)).aestronglyMeasurable
  rw [hmap] at hint
  change ∫ y, ‖complexSphereSample y i₀‖ ^ p
      ∂uniformSphereMeasure (EuclideanSpace ℝ (ι ⊕ ι)) =
      ∫ x, ‖complexSphereSample (Ts x) i₀‖ ^ p
        ∂uniformSphereMeasure (EuclideanSpace ℝ (ι ⊕ ι)) at hint
  rw [← hint, integral_norm_eval_rpow_complexSphereSample i₀ hp]

/-- **Exact second moment of a complex linear form on the complex unit sphere**:
`∫ u, ‖∑ i, complexSphereSample u i * v i‖ ^ (2 : ℝ) ∂uniformSphereMeasure ... =
  (∑ i, ‖v i‖ ^ 2) / Fintype.card ι`. -/
theorem integral_norm_sum_mul_sq_complexSphereSample [Nonempty ι] (v : ι → ℂ) :
    ∫ u, ‖∑ i, complexSphereSample u i * v i‖ ^ (2 : ℝ)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (ι ⊕ ι)) =
      (∑ i, ‖v i‖ ^ 2) / (Fintype.card ι : ℝ) := by
  rw [integral_norm_sum_mul_rpow_complexSphereSample v zero_lt_two]
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, add_comm 1 (Fintype.card ι : ℝ),
    Real.Gamma_add_one hN.ne', show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, one_mul]
  field_simp [(Real.Gamma_pos_of_pos hN).ne', hN.ne']

end ComplexSphere

end ProbabilityTheory

/-! ### 4. Continuous Stirling Gamma-Ratio Bounds and $L^p$ Upper Bounds -/

namespace Real

/-- **Continuous Stirling upper bound for the Gamma ratio** (`0 < p`, `1 ≤ N`):
`Γ(p / 2 + 1) * Γ(N) / Γ(p / 2 + N) <
  exp (1 / (12 * N) + (p / 2) / (2 * (N + p / 2))) * (N ^ (-p / 2) * Γ(p / 2 + 1))`. -/
theorem gamma_div_gamma_add_lt_exp_mul_rpow {p N : ℝ} (hp : 0 < p) (hN : 1 ≤ N) :
    Real.Gamma (p / 2 + 1) * Real.Gamma N / Real.Gamma (p / 2 + N) <
      Real.exp (1 / (12 * N) + (p / 2) / (2 * (N + p / 2))) *
        (N ^ (-p / 2) * Real.Gamma (p / 2 + 1)) := by
  let q : ℝ := p / 2
  have hq : 0 < q := by positivity
  have hN0 : 0 < N := by linarith
  have hqN : 0 < q + N := by positivity
  have hG1 : 0 < Real.Gamma (q + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hG_up := Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp hN0
  have hG_lo := Real.sqrt_two_pi_mul_rpow_lt_Gamma hqN
  have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hdiv : Real.Gamma N / Real.Gamma (q + N) <
      (N ^ (N - 1 / 2) * Real.exp (-N) * Real.exp (1 / (12 * N))) /
        ((q + N) ^ (q + N - 1 / 2) * Real.exp (-(q + N))) := by
    have hnum_lt : Real.Gamma N <
        Real.sqrt (2 * Real.pi) * (N ^ (N - 1 / 2) * Real.exp (-N) * Real.exp (1 / (12 * N))) := by
      linarith
    have hden_gt : Real.sqrt (2 * Real.pi) * ((q + N) ^ (q + N - 1 / 2) * Real.exp (-(q + N))) <
        Real.Gamma (q + N) := by
      linarith
    have h1 := div_lt_div_of_pos_right hnum_lt (Real.Gamma_pos_of_pos hqN)
    have h2 : (Real.sqrt (2 * Real.pi) *
          (N ^ (N - 1 / 2) * Real.exp (-N) * Real.exp (1 / (12 * N)))) / Real.Gamma (q + N) <
        (Real.sqrt (2 * Real.pi) *
          (N ^ (N - 1 / 2) * Real.exp (-N) * Real.exp (1 / (12 * N)))) /
          (Real.sqrt (2 * Real.pi) * ((q + N) ^ (q + N - 1 / 2) * Real.exp (-(q + N)))) :=
      div_lt_div_of_pos_left (by positivity) (by positivity) hden_gt
    refine h1.trans (h2.trans_eq ?_)
    field_simp [hsqrt.ne']
  have hlog : q / (q + N) ≤ Real.log ((q + N) / N) := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hqN hN0)
    rw [inv_div] at h
    refine le_trans (le_of_eq ?_) h
    field_simp [hqN.ne', hN0.ne']
    ring
  have hexp_bound : (N ^ (N - 1 / 2) * Real.exp (-N) * Real.exp (1 / (12 * N))) /
        ((q + N) ^ (q + N - 1 / 2) * Real.exp (-(q + N))) ≤
      Real.exp (1 / (12 * N) + q / (2 * (N + q))) * N ^ (-q) := by
    rw [Real.rpow_def_of_pos hN0, Real.rpow_def_of_pos hqN, Real.rpow_def_of_pos hN0,
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hlog_sub : Real.log ((q + N) / N) = Real.log (q + N) - Real.log N :=
      Real.log_div hqN.ne' hN0.ne'
    have hqN_half : 0 < q + N - 1 / 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hlog hqN_half.le
    rw [hlog_sub] at hmul
    have halg : (q + N - 1 / 2) * (q / (q + N)) = q - q / (2 * (N + q)) := by
      field_simp [hqN.ne', (by linarith : N + q ≠ 0)]
      ring
    linarith
  have hratio : Real.Gamma N / Real.Gamma (q + N) <
      Real.exp (1 / (12 * N) + q / (2 * (N + q))) * N ^ (-q) :=
    hdiv.trans_le hexp_bound
  have hfin := mul_lt_mul_of_pos_right hratio hG1
  have hlhs : Real.Gamma (p / 2 + 1) * Real.Gamma N / Real.Gamma (p / 2 + N) =
      Real.Gamma N / Real.Gamma (q + N) * Real.Gamma (q + 1) := by
    dsimp [q]; ring
  have hrhs : Real.exp (1 / (12 * N) + q / (2 * (N + q))) * N ^ (-q) * Real.Gamma (q + 1) =
      Real.exp (1 / (12 * N) + (p / 2) / (2 * (N + p / 2))) *
        (N ^ (-p / 2) * Real.Gamma (p / 2 + 1)) := by
    rw [show -q = -p / 2 by dsimp [q]; ring]; dsimp [q]; ring
  rw [hlhs, ← hrhs]
  exact hfin

/-- **Uniform factor-`2` Stirling upper bound for the Gamma ratio** (`0 < p`, `1 ≤ N`):
`Γ(p / 2 + 1) * Γ(N) / Γ(p / 2 + N) < 2 * (N ^ (-p / 2) * Γ(p / 2 + 1))`. -/
theorem gamma_div_gamma_add_lt_two_mul_rpow {p N : ℝ} (hp : 0 < p) (hN : 1 ≤ N) :
    Real.Gamma (p / 2 + 1) * Real.Gamma N / Real.Gamma (p / 2 + N) <
      2 * (N ^ (-p / 2) * Real.Gamma (p / 2 + 1)) := by
  have hlt := gamma_div_gamma_add_lt_exp_mul_rpow hp hN
  have hN0 : 0 < N := by linarith
  have hexp_le : Real.exp (1 / (12 * N) + (p / 2) / (2 * (N + p / 2))) ≤ 2 := by
    have h1 : 1 / (12 * N) ≤ 1 / 12 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]
      linarith
    have h2 : (p / 2) / (2 * (N + p / 2)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]
      linarith
    have hsum : 1 / (12 * N) + (p / 2) / (2 * (N + p / 2)) ≤ 7 / 12 := by linarith
    have hpow : Real.exp (7 / 12 : ℝ) ^ 12 ≤ (2 : ℝ) ^ 12 := by
      rw [← exp_natCast_mul, show (12 : ℕ) * (7 / 12 : ℝ) = 7 by norm_num]
      have h3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 7 = Real.exp ((7 : ℕ) * (1 : ℝ)) := by norm_num
        _ = Real.exp 1 ^ 7 := exp_natCast_mul 7 1
        _ ≤ (3 : ℝ) ^ 7 := pow_le_pow_left₀ (Real.exp_pos 1).le h3.le 7
        _ ≤ (2 : ℝ) ^ 12 := by norm_num
    have h712 : Real.exp (7 / 12 : ℝ) ≤ 2 := by
      by_contra hbad
      push Not at hbad
      have : (2 : ℝ) ^ 12 < Real.exp (7 / 12 : ℝ) ^ 12 :=
        pow_lt_pow_left₀ hbad zero_le_two (by norm_num)
      linarith
    exact (Real.exp_le_exp.mpr hsum).trans h712
  have hpos : 0 < N ^ (-p / 2) * Real.Gamma (p / 2 + 1) :=
    mul_pos (Real.rpow_pos_of_pos hN0 _) (Real.Gamma_pos_of_pos (by positivity))
  exact hlt.trans_le (mul_le_mul_of_nonneg_right hexp_le hpos.le)

/-- **Continuous Stirling lower bound for the Gamma ratio** (`1 ≤ p`, `1 ≤ N`):
`exp (-((p / 2) * (p / 2 - 1 / 2) / N + 1 / (12 * (N + p / 2)))) *
  (N ^ (-p / 2) * Γ(p / 2 + 1)) < Γ(p / 2 + 1) * Γ(N) / Γ(p / 2 + N)`. -/
theorem exp_mul_rpow_lt_gamma_div_gamma_add {p N : ℝ} (hp : 1 ≤ p) (hN : 1 ≤ N) :
    Real.exp (-((p / 2) * (p / 2 - 1 / 2) / N + 1 / (12 * (N + p / 2)))) *
        (N ^ (-p / 2) * Real.Gamma (p / 2 + 1)) <
      Real.Gamma (p / 2 + 1) * Real.Gamma N / Real.Gamma (p / 2 + N) := by
  let q : ℝ := p / 2
  have hq : 1 / 2 ≤ q := by dsimp [q]; linarith
  have hN0 : 0 < N := by linarith
  have hqN : 0 < q + N := by positivity
  have hG1 : 0 < Real.Gamma (q + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hG_lo := Real.sqrt_two_pi_mul_rpow_lt_Gamma hN0
  have hG_up := Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp hqN
  have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hdiv : (N ^ (N - 1 / 2) * Real.exp (-N)) /
        ((q + N) ^ (q + N - 1 / 2) * Real.exp (-(q + N)) * Real.exp (1 / (12 * (q + N)))) <
      Real.Gamma N / Real.Gamma (q + N) := by
    have hnum_gt : Real.sqrt (2 * Real.pi) * (N ^ (N - 1 / 2) * Real.exp (-N)) <
        Real.Gamma N := by linarith
    have hden_lt : Real.Gamma (q + N) <
        Real.sqrt (2 * Real.pi) *
          ((q + N) ^ (q + N - 1 / 2) * Real.exp (-(q + N)) * Real.exp (1 / (12 * (q + N)))) := by
      linarith
    have h2 : (Real.sqrt (2 * Real.pi) * (N ^ (N - 1 / 2) * Real.exp (-N))) /
          (Real.sqrt (2 * Real.pi) *
            ((q + N) ^ (q + N - 1 / 2) * Real.exp (-(q + N)) * Real.exp (1 / (12 * (q + N))))) <
        (Real.sqrt (2 * Real.pi) * (N ^ (N - 1 / 2) * Real.exp (-N))) / Real.Gamma (q + N) :=
      div_lt_div_of_pos_left (by positivity) (Real.Gamma_pos_of_pos hqN) hden_lt
    have h3 : (Real.sqrt (2 * Real.pi) * (N ^ (N - 1 / 2) * Real.exp (-N))) / Real.Gamma (q + N) <
        Real.Gamma N / Real.Gamma (q + N) :=
      div_lt_div_of_pos_right hnum_gt (Real.Gamma_pos_of_pos hqN)
    have hcancel : (Real.sqrt (2 * Real.pi) * (N ^ (N - 1 / 2) * Real.exp (-N))) /
          (Real.sqrt (2 * Real.pi) *
            ((q + N) ^ (q + N - 1 / 2) * Real.exp (-(q + N)) * Real.exp (1 / (12 * (q + N))))) =
        (N ^ (N - 1 / 2) * Real.exp (-N)) /
          ((q + N) ^ (q + N - 1 / 2) * Real.exp (-(q + N)) * Real.exp (1 / (12 * (q + N)))) := by
      field_simp [hsqrt.ne']
    rw [← hcancel]
    exact h2.trans h3
  have hlog : Real.log ((q + N) / N) ≤ q / N := by
    have h := Real.log_le_sub_one_of_pos (div_pos hqN hN0)
    refine h.trans_eq ?_
    field_simp [hN0.ne']
    ring
  have hexp_bound : Real.exp (-(q * (q - 1 / 2) / N + 1 / (12 * (N + q)))) * N ^ (-q) ≤
      (N ^ (N - 1 / 2) * Real.exp (-N)) /
        ((q + N) ^ (q + N - 1 / 2) * Real.exp (-(q + N)) * Real.exp (1 / (12 * (q + N)))) := by
    rw [Real.rpow_def_of_pos hN0, Real.rpow_def_of_pos hN0, Real.rpow_def_of_pos hqN,
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
    refine Real.exp_le_exp.mpr ?_
    have hlog_sub : Real.log ((q + N) / N) = Real.log (q + N) - Real.log N :=
      Real.log_div hqN.ne' hN0.ne'
    have hqN_half : 0 < q + N - 1 / 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hlog hqN_half.le
    rw [hlog_sub] at hmul
    have halg : (q + N - 1 / 2) * (q / N) = q + q * (q - 1 / 2) / N := by
      field_simp [hN0.ne']
      ring
    have hN_comm : 12 * (N + q) = 12 * (q + N) := by ring
    rw [hN_comm]
    linarith
  have hratio : Real.exp (-(q * (q - 1 / 2) / N + 1 / (12 * (N + q)))) * N ^ (-q) <
      Real.Gamma N / Real.Gamma (q + N) := hexp_bound.trans_lt hdiv
  have hfin := mul_lt_mul_of_pos_right hratio hG1
  have hlhs : Real.exp (-((p / 2) * (p / 2 - 1 / 2) / N + 1 / (12 * (N + p / 2)))) *
        (N ^ (-p / 2) * Real.Gamma (p / 2 + 1)) =
      Real.exp (-(q * (q - 1 / 2) / N + 1 / (12 * (N + q)))) * N ^ (-q) *
        Real.Gamma (q + 1) := by rw [show -p / 2 = -q by dsimp [q]; ring]; dsimp [q]; ring
  have hrhs : Real.Gamma N / Real.Gamma (q + N) * Real.Gamma (q + 1) =
      Real.Gamma (p / 2 + 1) * Real.Gamma N / Real.Gamma (p / 2 + N) := by dsimp [q]; ring
  rw [hlhs, ← hrhs]; exact hfin

end Real

namespace ProbabilityTheory
section ComplexSphereBoundsAndWitnesses
variable {ι : Type*} [Fintype ι]

/-- **Stirling $L^p$ upper bound for complex linear forms on the complex unit sphere**:
for any nonempty finite index set `ι` (`N = Fintype.card ι ≥ 1`), any `v : ι → ℂ`, and any `p > 0`,
`∫ u, ‖∑ i, complexSphereSample u i * v i‖ ^ p ∂uniformSphereMeasure ... ≤
  2 * (∑ i, ‖v i‖ ^ 2) ^ (p / 2) * (N ^ (-p / 2) * Γ(p / 2 + 1))`. -/
theorem integral_norm_sum_mul_rpow_complexSphereSample_le [Nonempty ι] (v : ι → ℂ)
    {p : ℝ} (hp : 0 < p) :
    ∫ u, ‖∑ i, complexSphereSample u i * v i‖ ^ p
        ∂uniformSphereMeasure (EuclideanSpace ℝ (ι ⊕ ι)) ≤
      2 * (∑ i, ‖v i‖ ^ 2) ^ (p / 2) *
        ((Fintype.card ι : ℝ) ^ (-p / 2) * Real.Gamma (p / 2 + 1)) := by
  rw [integral_norm_sum_mul_rpow_complexSphereSample v hp]
  have hN : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.mpr Fintype.card_pos
  have hgamma := (Real.gamma_div_gamma_add_lt_two_mul_rpow hp hN).le
  have hsum_nn : 0 ≤ (∑ i, ‖v i‖ ^ 2) ^ (p / 2) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
  calc (∑ i, ‖v i‖ ^ 2) ^ (p / 2) *
        (Real.Gamma (p / 2 + 1) * Real.Gamma (Fintype.card ι) /
          Real.Gamma (p / 2 + (Fintype.card ι : ℝ)))
      ≤ (∑ i, ‖v i‖ ^ 2) ^ (p / 2) *
          (2 * ((Fintype.card ι : ℝ) ^ (-p / 2) * Real.Gamma (p / 2 + 1))) :=
        mul_le_mul_of_nonneg_left hgamma hsum_nn
    _ = 2 * (∑ i, ‖v i‖ ^ 2) ^ (p / 2) *
          ((Fintype.card ι : ℝ) ^ (-p / 2) * Real.Gamma (p / 2 + 1)) := by ring

/-- **$L^p$-norm upper bound for complex linear forms on the complex unit sphere** (`p > 0`). -/
theorem rpow_integral_norm_sum_mul_rpow_complexSphereSample_le [Nonempty ι] (v : ι → ℂ)
    {p : ℝ} (hp : 0 < p) :
    (∫ u, ‖∑ i, complexSphereSample u i * v i‖ ^ p
        ∂uniformSphereMeasure (EuclideanSpace ℝ (ι ⊕ ι))) ^ (1 / p) ≤
      (2 * Real.Gamma (p / 2 + 1)) ^ (1 / p) *
        Real.sqrt (∑ i, ‖v i‖ ^ 2) / Real.sqrt (Fintype.card ι) := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hint := integral_norm_sum_mul_rpow_complexSphereSample_le v hp
  have hpow := Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hint
    (one_div_nonneg.mpr hp.le)
  have hsum_nn : 0 ≤ ∑ i, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hG : 0 < 2 * Real.Gamma (p / 2 + 1) := by
    positivity [Real.Gamma_pos_of_pos (by positivity : 0 < p / 2 + 1)]
  have hrewrite : 2 * (∑ i, ‖v i‖ ^ 2) ^ (p / 2) *
        ((Fintype.card ι : ℝ) ^ (-p / 2) * Real.Gamma (p / 2 + 1)) =
      (2 * Real.Gamma (p / 2 + 1)) *
        (Real.sqrt (∑ i, ‖v i‖ ^ 2) / Real.sqrt (Fintype.card ι)) ^ p := by
    rw [Real.div_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hsum_nn, ← Real.rpow_mul hN.le,
      show (1 / 2 : ℝ) * p = p / 2 by ring, show -p / 2 = -(p / 2) by ring,
      Real.rpow_neg hN.le, div_eq_mul_inv]; ring
  rw [hrewrite, Real.mul_rpow hG.le (Real.rpow_nonneg (by positivity) p),
    ← Real.rpow_mul (by positivity), mul_one_div_cancel hp.ne', Real.rpow_one] at hpow
  simpa [mul_div_assoc] using hpow

/-! ### 5. Nontrivial Concrete Witnesses -/

/-- **Concrete spherical Lévy witness in `ℝ²`**: coordinate `u ↦ u.1 0` on the unit circle is
`1`-Lipschitz with median `0` and explicit Gaussian tail bound at every `r ≥ 0`. -/
theorem sphericalLevy_finTwo_witness {r : ℝ} (hr : 0 ≤ r) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).real {u | r ≤ |(u.val 0 : ℝ)|} ≤
      2 * Real.exp (-(1 / 8192 : ℝ) * 2 * r ^ 2) := by
  let f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ := fun u ↦ u.val 0
  have hlip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [Real.dist_eq, NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_norm]
    calc |u.val 0 - v.val 0| = ‖(u.val - v.val : EuclideanSpace ℝ (Fin 2)) 0‖ := by
          simp [Real.norm_eq_abs]
      _ ≤ ‖u.val - v.val‖ := PiLp.norm_apply_le _ 0
  have hmed : IsMedian (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) f 0 := by
    rw [isMedian_iff]
    let negMap : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      Subtype.map (LinearIsometryEquiv.neg ℝ) fun x hx ↦ by simpa using hx
    have hneg : (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).map negMap =
        uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) :=
      (LinearIsometryEquiv.neg ℝ).map_uniformSphereMeasure
    have hmeas_neg : Measurable negMap :=
      (LinearIsometryEquiv.neg ℝ).continuous.measurable.subtype_map _
    have hpre : negMap ⁻¹' {u | f u ≤ 0} = {u | 0 ≤ f u} := by
      ext u; change (-u.val) 0 ≤ 0 ↔ 0 ≤ u.val 0; simp
    have hmeas₀ : MeasurableSet {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | f u ≤ 0} :=
      measurableSet_le hlip.continuous.measurable measurable_const
    have heq_mass : (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).real {u | f u ≤ 0} =
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).real {u | 0 ≤ f u} := by
      nth_rewrite 1 [← hneg]
      rw [Measure.real, Measure.map_apply hmeas_neg hmeas₀, hpre, ← Measure.real]
    have huniv : {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | f u ≤ 0} ∪ {u | 0 ≤ f u} =
        Set.univ := by ext u; simp [le_total]
    have hsum : (1 : ℝ) ≤
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).real {u | f u ≤ 0} +
          (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).real {u | 0 ≤ f u} := by
      calc (1 : ℝ) = (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).real Set.univ :=
            probReal_univ.symm
        _ = (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).real
              ({u | f u ≤ 0} ∪ {u | 0 ≤ f u}) := by rw [huniv]
        _ ≤ _ := measureReal_union_le _ _
    constructor <;> linarith
  have hconc :=
    uniformSphereMeasure_abs_sub_median_ge_le_of_lipschitzWith (L := 1) one_pos hlip hmed hr
  simpa [f, finrank_euclideanSpace_fin] using hconc

/-- **Concrete `N = 1` witness for complex sphere $L^p$ moments**: on `S¹ ⊂ ℂ`, every
`v : Fin 1 → ℂ` and `p > 0` gives `∫ u, ‖complexSphereSample u 0 * v 0‖ ^ p = ‖v 0‖ ^ p`. -/
theorem complexSphereSample_finOne_moment_witness (v : Fin 1 → ℂ) {p : ℝ} (hp : 0 < p) :
    ∫ u, ‖∑ i : Fin 1, complexSphereSample u i * v i‖ ^ p
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) = ‖v 0‖ ^ p := by
  rw [integral_norm_sum_mul_rpow_complexSphereSample v hp, Fintype.card_fin, Nat.cast_one,
    Fin.sum_univ_one, Real.Gamma_one, mul_one,
    div_self (Real.Gamma_pos_of_pos (by positivity)).ne', mul_one, ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg _), show ((2 : ℕ) : ℝ) * (p / 2) = p by norm_num; ring]

/-- **Concrete `N = 2, p = 2` witness for complex sphere $L^2$ moments**: on `S³ ⊂ ℂ²`,
`∫ u, ‖z₀ v₀ + z₁ v₁‖ ^ 2 = (‖v₀‖ ^ 2 + ‖v₁‖ ^ 2) / 2`. -/
theorem complexSphereSample_finTwo_sq_moment_witness (v : Fin 2 → ℂ) :
    ∫ u, ‖∑ i : Fin 2, complexSphereSample u i * v i‖ ^ (2 : ℝ)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) =
      (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) / 2 := by
  rw [integral_norm_sum_mul_sq_complexSphereSample v, Fin.sum_univ_two, Fintype.card_fin]; norm_num

/-- **Concrete `N = 2` coordinate-tail witness**: on `S³ ⊂ ℂ²`,
`(uniformSphereMeasure ...).real {u | 1 / 2 < ‖complexSphereSample u 0‖} = 3 / 4`. -/
theorem complexSphereSample_finTwo_tail_witness :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))).real
        {u | (1 / 2 : ℝ) < ‖complexSphereSample u 0‖} = 3 / 4 := by
  have h := uniformSphereMeasure_cos_lt_norm_complexSphereSample (ι := Fin 2) 0
    (θ := Real.pi / 3) (by positivity) (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_three, Real.sin_pi_div_three, Fintype.card_fin] at h
  norm_num only at h
  rw [h, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

end ComplexSphereBoundsAndWitnesses
end ProbabilityTheory

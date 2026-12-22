module

public import PaperLib.Probability.Concentration.SubGamma
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Concentration.Poincare.LogSobolev

import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.Basic
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.FDeriv
import TauCeti.Analysis.SpecialFunctions.Exp.Half
import TauCeti.Probability.Concentration.Poincare.Gaussian.Basic

/-!
# Exponential Concentration from Poincaré Inequalities (Gromov–Milman / Bobkov–Ledoux)

This module develops exponential integrability, centered two-sided sub-gamma moment-generating
function bounds, and sub-exponential concentration inequalities under a smooth-test Poincaré
inequality (`MeasureTheory.Measure.PoincareInequality`), following Gromov–Milman (1983),
Borovkov–Utev, and Bobkov–Ledoux (1997):

1. **Bobkov–Ledoux dyadic recurrence**: testing `μ.PoincareInequality C` against
   `x ↦ exp (t * g x / 2)` yields `(1 - C * K ^ 2 * t ^ 2 / 4) * mgf g μ t ≤ mgf g μ (t / 2) ^ 2`;
   iterating across `t / 2 ^ m` and passing to `mgf g μ (t / 2 ^ m) ^ (2 ^ m) → exp (t * ∫ g ∂μ)`
   gives centered MGF and `(C * K ^ 2, NNReal.sqrt C * K / 2)` sub-gamma bounds.
2. **Unbounded smooth `K`-gradient observables (`[OpensMeasurableSpace E]`)**: smooth bounded
   `1`-Lipschitz approximations and sub-gamma quantile control of truncated means establish `L^p`
   and exponential integrability, symmetric MGF bounds, and tail/quantile bounds without
   boundedness or integrability hypotheses on `f`.
3. **Arbitrary `K`-Lipschitz observables (`[FiniteDimensional ℝ E] [BorelSpace E]`)**: smooth
   `K`-Lipschitz uniform mollification (`LipschitzWith.exists_contDiff_lipschitzWith_dist_lt`)
   transfers all `L^p`, exponential moment, MGF, and tail/quantile bounds to `K`-Lipschitz `f`.
4. **Sharpness, witnesses & Bernoulli obstruction**: Dirac point masses (`C = 0`), univariate and
   multivariate standard Gaussians (`C = 1`), and two-point Bernoulli laws (`Ber((1 : ℝ), 0, p)`).

## Main declarations (all in `namespace MeasureTheory.Measure`)

* **Bobkov–Ledoux recurrence & bounded smooth observables**:
  `one_sub_mul_div_four_pow_pos`, `prod_inv_one_sub_div_four_pow_le_exp`,
  `PoincareInequality.one_sub_mul_mgf_le_sq_mgf_div_two`,
  `PoincareInequality.mgf_le_pow_mgf_div_two_pow_mul_prod`,
  `PoincareInequality.mgf_sub_integral_le_of_bdd_of_norm_fderiv_le`,
  `PoincareInequality.hasTwoSidedSubGammaMGF_sub_integral_of_bdd_of_norm_fderiv_le`
* **Unbounded smooth `K`-gradient observables (`[OpensMeasurableSpace E]`)**:
  `PoincareInequality.integrable_exp_mul_of_norm_fderiv_le`,
  `PoincareInequality.integrable_of_norm_fderiv_le`, `PoincareInequality.memLp_of_norm_fderiv_le`,
  `PoincareInequality.mgf_sub_integral_le_of_norm_fderiv_le`,
  `PoincareInequality.hasTwoSidedSubGammaMGF_sub_integral_of_norm_fderiv_le`,
  `PoincareInequality.measureReal_sub_integral_ge_le_of_norm_fderiv_le`,
  `PoincareInequality.measureReal_abs_sub_integral_ge_le_of_norm_fderiv_le`,
  `PoincareInequality.measureReal_abs_sub_integral_gt_quantile_le_of_norm_fderiv_le`,
  `PoincareInequality.measureReal_abs_sub_integral_ge_quantile_le_of_norm_fderiv_le`
* **Arbitrary `K`-Lipschitz observables (`[FiniteDimensional ℝ E] [BorelSpace E]`)**:
  `PoincareInequality.integrable_exp_mul_of_lipschitzWith`,
  `PoincareInequality.integrable_of_lipschitzWith`, `PoincareInequality.memLp_of_lipschitzWith`,
  `PoincareInequality.mgf_sub_integral_le_of_lipschitzWith`,
  `PoincareInequality.hasTwoSidedSubGammaMGF_sub_integral_of_lipschitzWith`,
  `PoincareInequality.measureReal_sub_integral_ge_le_of_lipschitzWith`,
  `PoincareInequality.measureReal_abs_sub_integral_ge_le_of_lipschitzWith`,
  `PoincareInequality.measureReal_abs_sub_integral_gt_quantile_le_of_lipschitzWith`,
  `PoincareInequality.measureReal_abs_sub_integral_ge_quantile_le_of_lipschitzWith`
* **Sharpness, Gaussian specializations & Bernoulli obstruction**:
  `poincareInequality_dirac_zero`, `poincareInequality_dirac`, `ae_sub_integral_dirac_eq_zero`,
  `hasTwoSidedSubGammaMGF_sub_integral_gaussianReal_zero_one_of_lipschitzWith`,
  `measureReal_abs_sub_integral_ge_le_gaussianReal_zero_one_of_lipschitzWith`,
  `hasTwoSidedSubGammaMGF_sub_integral_stdGaussian_of_lipschitzWith`,
  `hasSubgaussianMGF_sub_integral_bernoulliMeasure_of_lipschitzWith`,
  `hasTwoSidedSubGammaMGF_sub_integral_bernoulliMeasure_of_lipschitzWith`,
  `exists_nontrivial_poincareInequality_exponential_concentration`,
  `exists_nontrivial_lipschitz_subgaussian_and_not_poincareInequality`
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff Topology NNReal ENNReal unitInterval

namespace MeasureTheory.Measure

/-! ### 1. Analytic, Fatou, and sub-gamma exponent helpers -/

section AnalyticHelpers

private lemma integrable_and_mgf_le_of_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {gseq : ℕ → Ω → ℝ} {g : Ω → ℝ} {B : ℝ} (hg : Measurable g)
    (hgseq_meas : ∀ n, Measurable (gseq n))
    (htend : ∀ x, Tendsto (fun n ↦ gseq n x) atTop (𝓝 (g x))) {t : ℝ}
    (hint : ∀ n, Integrable (fun x ↦ exp (t * gseq n x)) μ)
    (hle : ∀ n, mgf (gseq n) μ t ≤ exp B) :
    Integrable (fun x ↦ exp (t * g x)) μ ∧ mgf g μ t ≤ exp B := by
  have hlim (x : Ω) : Tendsto (fun n ↦ ENNReal.ofReal (exp (t * gseq n x))) atTop
      (𝓝 (ENNReal.ofReal (exp (t * g x)))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((continuous_exp.tendsto _).comp (tendsto_const_nhds.mul (htend x)))
  have hbound : ∫⁻ x, ENNReal.ofReal (exp (t * g x)) ∂μ ≤ ENNReal.ofReal (exp B) :=
    (lintegral_congr fun x ↦ (hlim x).liminf_eq.symm).trans_le <|
      (lintegral_liminf_le (f := fun n x ↦ ENNReal.ofReal (exp (t * gseq n x))) fun n ↦
        ENNReal.measurable_ofReal.comp ((hgseq_meas n).const_mul t).exp).trans <|
      (le_trans liminf_le_limsup limsup_le_iSup).trans <| iSup_le fun n ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (hint n) (.of_forall fun _ ↦ (exp_pos _).le)]
        exact ENNReal.ofReal_le_ofReal (hle n)
  have hint_g : Integrable (fun x ↦ exp (t * g x)) μ :=
    (integrable_toReal_of_lintegral_ne_top
      (ENNReal.measurable_ofReal.comp (hg.const_mul t).exp).aemeasurable
      (hbound.trans_lt ENNReal.ofReal_lt_top).ne).congr
      (.of_forall fun _ ↦ ENNReal.toReal_ofReal (exp_pos _).le)
  refine ⟨hint_g, (ENNReal.ofReal_le_ofReal_iff (exp_pos _).le).mp ?_⟩
  rwa [mgf, ofReal_integral_eq_lintegral_ofReal hint_g (.of_forall fun _ ↦ (exp_pos _).le)]

private lemma integrable_exp_mul_sub_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {t : ℝ} (hf : Integrable (fun x ↦ exp (t * f x)) μ) (c : ℝ) :
    Integrable (fun x ↦ exp (t * (f x - c))) μ :=
  (hf.const_mul (exp (-t * c))).congr (.of_forall fun x ↦ by
    change exp (-t * c) * exp (t * f x) = exp (t * (f x - c)); rw [← exp_add]; congr 1; ring)

private lemma mul_sq_lt_four_iff_sqrt_mul_abs_lt_two {C K : ℝ≥0} {t : ℝ} :
    (C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 < 4 ↔ √(C : ℝ) * (K : ℝ) * |t| < 2 := by
  rw [← show (√(C : ℝ) * (K : ℝ) * |t|) ^ 2 = (C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 by
    rw [mul_pow, mul_pow, Real.sq_sqrt C.coe_nonneg, sq_abs], show (4 : ℝ) = 2 ^ 2 by norm_num]
  exact sq_lt_sq₀ (by positivity) zero_le_two

private lemma subgamma_scale_lt_one_iff_sqrt_mul_abs_lt_two {C K : ℝ≥0} {t : ℝ} :
    ((NNReal.sqrt C * K / 2 : ℝ≥0) : ℝ) * |t| < 1 ↔ √(C : ℝ) * (K : ℝ) * |t| < 2 := by
  push_cast; constructor <;> intro h <;> linarith

private lemma symmetric_poincare_exponent_le_subgamma {C K : ℝ≥0} {t : ℝ}
    (ht : ((NNReal.sqrt C * K / 2 : ℝ≥0) : ℝ) * |t| < 1) :
    (C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 / (2 * (1 - (C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 / 4)) ≤
      (((C * K ^ 2 : ℝ≥0) : ℝ) * t ^ 2) /
        (2 * (1 - ((NNReal.sqrt C * K / 2 : ℝ≥0) : ℝ) * |t|)) := by
  set r : ℝ := ((NNReal.sqrt C * K / 2 : ℝ≥0) : ℝ) * |t|
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr_sq : (C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 / 4 = r ^ 2 := by
    dsimp [r]; push_cast
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt C.coe_nonneg, sq_abs]; ring
  rw [hr_sq]; push_cast
  exact div_le_div_of_nonneg_left (by positivity) (by linarith [sub_pos.mpr ht]) (by nlinarith)

private lemma poincare_bernstein_denom_eq (C K : ℝ≥0) (t : ℝ) :
    2 * (((C * K ^ 2 : ℝ≥0) : ℝ) + ((NNReal.sqrt C * K / 2 : ℝ≥0) : ℝ) * t) =
      2 * (C : ℝ) * (K : ℝ) ^ 2 + √(C : ℝ) * (K : ℝ) * t := by push_cast; ring

private lemma poincare_quantile_eq (C K : ℝ≥0) (s : ℝ) :
    √(2 * ((C * K ^ 2 : ℝ≥0) : ℝ) * s) + ((NNReal.sqrt C * K / 2 : ℝ≥0) : ℝ) * s =
      √(2 * (C : ℝ)) * (K : ℝ) * √s + √(C : ℝ) * (K : ℝ) * s / 2 := by
  rw [show √(2 * ((C * K ^ 2 : ℝ≥0) : ℝ) * s) = √(2 * (C : ℝ)) * (K : ℝ) * √s by
    push_cast
    rw [show 2 * ((C : ℝ) * (K : ℝ) ^ 2) * s = (2 * (C : ℝ)) * ((K : ℝ) ^ 2 * s) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg (K : ℝ)),
      Real.sqrt_sq K.coe_nonneg]; ring]
  push_cast; ring

/-- Positivity of `1 - C * K ^ 2 * t ^ 2 / 4 ^ (k + 1)` whenever `C * K ^ 2 * t ^ 2 < 4`. -/
theorem one_sub_mul_div_four_pow_pos {C K : ℝ≥0} {t : ℝ}
    (ht : (C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 < 4) (k : ℕ) :
    0 < 1 - (C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 / 4 ^ (k + 1) := by
  set u : ℝ := (C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 / 4
  rw [show (C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 / 4 ^ (k + 1) = u / 4 ^ k by
    dsimp [u]; rw [pow_succ']; ring]
  linarith [show u < 1 by dsimp [u]; linarith,
    div_le_self (by dsimp [u]; positivity : 0 ≤ u)
      (one_le_pow₀ (n := k) (by norm_num : (1 : ℝ) ≤ 4))]

/-- Geometric-series bound on the Bobkov–Ledoux finite product: for `0 ≤ u < 1` and every `m : ℕ`,
`∏ k ∈ Finset.range m, ((1 - u / 4 ^ k)⁻¹) ^ (2 ^ k) ≤ exp (2 * u / (1 - u))`. -/
theorem prod_inv_one_sub_div_four_pow_le_exp {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (m : ℕ) :
    ∏ k ∈ Finset.range m, ((1 - u / 4 ^ k)⁻¹) ^ (2 ^ k) ≤ exp (2 * u / (1 - u)) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hpos (k : ℕ) : 0 < 1 - u / 4 ^ k := by
    linarith [div_le_self hu0 (one_le_pow₀ (n := k) (by norm_num : (1 : ℝ) ≤ 4))]
  have hterm (k : ℕ) : ((1 - u / 4 ^ k)⁻¹) ^ (2 ^ k) ≤ exp ((u / (1 - u)) * (1 / 2) ^ k) := by
    set w : ℝ := u / 4 ^ k
    have hw0 : 0 ≤ w := by dsimp [w]; positivity
    have h1wk_ge : 1 - u ≤ 1 - w := by
      linarith [div_le_self hu0 (one_le_pow₀ (n := k) (by norm_num : (1 : ℝ) ≤ 4))]
    have hk_pos : 0 < 1 - w := by linarith
    have hinv_le : (1 - w)⁻¹ ≤ exp (w / (1 - w)) := by
      have hk_ne : 1 - w ≠ 0 := hk_pos.ne'
      rw [show (1 - w)⁻¹ = 1 + w / (1 - w) by field_simp; ring]
      linarith [add_one_le_exp (w / (1 - w))]
    calc ((1 - w)⁻¹) ^ (2 ^ k)
        ≤ (exp (w / (1 - w))) ^ (2 ^ k) :=
          pow_le_pow_left₀ (inv_nonneg.mpr hk_pos.le) hinv_le (2 ^ k)
      _ = exp (((2 ^ k : ℕ) : ℝ) * (w / (1 - w))) := by rw [← exp_natCast_mul]
      _ ≤ exp (((2 ^ k : ℕ) : ℝ) * (w / (1 - u))) := exp_le_exp.mpr <|
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hw0 h1u h1wk_ge) (Nat.cast_nonneg _)
      _ = exp ((u / (1 - u)) * (1 / 2) ^ k) := by
          congr 1; dsimp [w]
          rw [Nat.cast_pow, Nat.cast_ofNat, show (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k by
            rw [← mul_pow]; norm_num, one_div_pow]; field_simp
  calc ∏ k ∈ Finset.range m, ((1 - u / 4 ^ k)⁻¹) ^ (2 ^ k)
      ≤ ∏ k ∈ Finset.range m, exp ((u / (1 - u)) * (1 / 2) ^ k) :=
        Finset.prod_le_prod₀ (fun k _ ↦ pow_nonneg (inv_nonneg.mpr (hpos k).le) _)
          (fun k _ ↦ hterm k)
    _ = exp ((u / (1 - u)) * ∑ k ∈ Finset.range m, ((1 / 2 : ℝ) ^ k)) := by
        rw [← exp_sum, Finset.mul_sum]
    _ ≤ exp (2 * u / (1 - u)) := exp_le_exp.mpr <| by
        have hgeom : ∑ k ∈ Finset.range m, ((1 / 2 : ℝ) ^ k) ≤ 2 := by
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1),
            show ((1 / 2 : ℝ) ^ m - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ m by ring]
          linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]
        exact (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by ring)

end AnalyticHelpers

/-! ### 2. Bobkov–Ledoux dyadic recurrence and bounded smooth MGF bound -/

section BoundedSmooth

private lemma tendsto_mgf_div_two_pow_pow_two_pow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : Measurable g)
    {M : ℝ} (hM : ∀ x, |g x| ≤ M) (t : ℝ) :
    Tendsto (fun m : ℕ ↦ mgf g μ (t / 2 ^ m) ^ (2 ^ m)) atTop (𝓝 (exp (t * ∫ x, g x ∂μ))) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [mgf]
  · let Z : ℝ → ℝ := fun s ↦ mgf g μ s
    have hZ_int (s : ℝ) : Integrable (fun x ↦ exp (s * g x)) μ :=
      integrable_exp_mul_of_mem_Icc (a := -M) (b := M) hg.aemeasurable
        (.of_forall fun x ↦ abs_le.mp (hM x))
    have hZ_pos (s : ℝ) : 0 < Z s := mgf_pos (hZ_int s)
    have hZ0 : Z 0 = 1 := by simp [Z, mgf]
    have h0 : (0 : ℝ) ∈ interior (integrableExpSet g μ) := by
      simp [integrableExpSet, hZ_int]
    have hderiv0 : HasDerivAt (fun s ↦ Real.log (Z s)) (∫ x, g x ∂μ) 0 := by
      simpa [Z, hZ0] using (hasDerivAt_mgf h0).log (by linarith : Z 0 ≠ 0)
    have hslope : Tendsto (fun m : ℕ ↦ slope (fun s ↦ Real.log (Z s)) 0 (t / 2 ^ m)) atTop
        (𝓝 (∫ x, g x ∂μ)) :=
      (hasDerivAt_iff_tendsto_slope.mp hderiv0).comp <|
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
          (.of_forall fun m ↦ div_ne_zero ht0 (pow_ne_zero m two_ne_zero))
    have hlog : Tendsto (fun m : ℕ ↦ ((2 ^ m : ℕ) : ℝ) * Real.log (Z (t / 2 ^ m))) atTop
        (𝓝 (t * ∫ x, g x ∂μ)) :=
      (tendsto_const_nhds.mul hslope).congr fun m ↦ by
        have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
        simp only [slope_def_field, sub_zero, hZ0, Real.log_one, Nat.cast_pow, Nat.cast_ofNat]
        field_simp
    refine (Real.continuous_exp.tendsto _).comp hlog |>.congr fun m ↦ ?_
    simp only [Function.comp_apply, exp_natCast_mul, exp_log (hZ_pos _), Z]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ]

/-- **Single-step Bobkov–Ledoux recurrence.** Under `PoincareInequality μ C`, smooth bounded
`g : E → ℝ` with `‖fderiv ℝ g x‖ ≤ K` satisfies
`(1 - C * K ^ 2 * t ^ 2 / 4) * mgf g μ t ≤ mgf g μ (t / 2) ^ 2` for all `t : ℝ`. -/
theorem PoincareInequality.one_sub_mul_mgf_le_sq_mgf_div_two
    {C K : ℝ≥0} (hP : μ.PoincareInequality C) {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    (hbdd : ∃ M : ℝ, ∀ x, |g x| ≤ M) (hgd : ∀ x, ‖fderiv ℝ g x‖ ≤ K) (t : ℝ) :
    (1 - (C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 / 4) * mgf g μ t ≤ mgf g μ (t / 2) ^ 2 := by
  obtain ⟨M, hM⟩ := hbdd
  have hgm : Measurable g := hg.continuous.measurable
  let h : E → ℝ := fun x ↦ exp (t * g x / 2)
  have hh_smooth : ContDiff ℝ ∞ h := by dsimp [h]; fun_prop
  have hh_sq (x : E) : h x ^ 2 = exp (t * g x) := by
    dsimp [h]; rw [pow_two, Real.exp_half_mul_exp_half]
  have htx_le (x : E) : t * g x / 2 ≤ |t| * M / 2 :=
    div_le_div_of_nonneg_right ((le_abs_self _).trans <| by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg t)) zero_le_two
  have hh_L2 : MemLp h 2 μ :=
    MemLp.of_bound hh_smooth.continuous.aestronglyMeasurable (exp (|t| * M / 2))
      (.of_forall fun x ↦ by
        change ‖exp (t * g x / 2)‖ ≤ exp (|t| * M / 2)
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact exp_le_exp.mpr (htx_le x))
  have hhd_le (x : E) : ‖fderiv ℝ h x‖ ≤ |t| / 2 * (K : ℝ) * exp (t * g x / 2) := by
    have hgd_at : DifferentiableAt ℝ g x := (hg.differentiable (by simp)).differentiableAt
    have hfeq : h = fun y ↦ exp (((t / 2 : ℝ) • g) y) := by
      ext y; simp only [h, Pi.smul_apply, smul_eq_mul]; congr 1; ring
    rw [hfeq, fderiv_exp (hgd_at.const_smul _), fderiv_const_smul hgd_at, norm_smul, norm_smul,
      Real.norm_eq_abs, abs_of_pos (exp_pos _), Real.norm_eq_abs, abs_div, abs_two,
      show ((t / 2 : ℝ) • g) x = t * g x / 2 by simp only [Pi.smul_apply, smul_eq_mul]; ring]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hgd x) (by positivity)) (exp_pos _).le).trans_eq (by ring)
  have hhd_L2 : MemLp (fun x ↦ ‖fderiv ℝ h x‖) 2 μ :=
    MemLp.of_bound ((hh_smooth.continuous_fderiv (by simp)).norm.aestronglyMeasurable)
      (|t| / 2 * (K : ℝ) * exp (|t| * M / 2)) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact (hhd_le x).trans
          (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (htx_le x)) (by positivity)))
  have hvar : variance h μ = mgf g μ t - mgf g μ (t / 2) ^ 2 := by
    rw [variance_eq_sub hh_L2,
      show ∫ x, (h ^ 2) x ∂μ = mgf g μ t from integral_congr_ae (.of_forall fun x ↦ hh_sq x),
      show ∫ x, h x ∂μ = mgf g μ (t / 2) from
        integral_congr_ae (.of_forall fun x ↦ by dsimp [h]; congr 1; ring)]
  have hgrad : ∫ x, ‖fderiv ℝ h x‖ ^ 2 ∂μ ≤ (K : ℝ) ^ 2 * t ^ 2 / 4 * mgf g μ t := by
    have hpt (x : E) : ‖fderiv ℝ h x‖ ^ 2 ≤ (K : ℝ) ^ 2 * t ^ 2 / 4 * exp (t * g x) :=
      (pow_le_pow_left₀ (norm_nonneg _) (hhd_le x) 2).trans_eq
        (by rw [mul_pow, mul_pow, div_pow, sq_abs, pow_two (exp _), Real.exp_half_mul_exp_half]
            ring)
    exact (integral_mono hhd_L2.integrable_sq
      ((integrable_exp_mul_of_mem_Icc (a := -M) (b := M) hgm.aemeasurable
        (.of_forall fun x ↦ abs_le.mp (hM x))).const_mul _) hpt).trans_eq (integral_const_mul _ _)
  have hp := hP.apply h hh_smooth hh_L2 hhd_L2
  rw [hvar] at hp; linarith [mul_le_mul_of_nonneg_left hgrad C.coe_nonneg]

/-- **Iterated dyadic Bobkov–Ledoux recurrence.** For bounded smooth `g` with `‖fderiv ℝ g x‖ ≤ K`,
`C * K ^ 2 * t ^ 2 < 4`, and `m : ℕ`, `mgf g μ t ≤ mgf g μ (t / 2 ^ m) ^ (2 ^ m) *
∏ k ∈ Finset.range m, ((1 - C * K ^ 2 * t ^ 2 / 4 ^ (k + 1))⁻¹) ^ (2 ^ k)`. -/
theorem PoincareInequality.mgf_le_pow_mgf_div_two_pow_mul_prod
    {C K : ℝ≥0} (hP : μ.PoincareInequality C) {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    (hbdd : ∃ M : ℝ, ∀ x, |g x| ≤ M) (hgd : ∀ x, ‖fderiv ℝ g x‖ ≤ K)
    {t : ℝ} (ht : (C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 < 4) (m : ℕ) :
    mgf g μ t ≤ mgf g μ (t / 2 ^ m) ^ (2 ^ m) *
      ∏ k ∈ Finset.range m,
        ((1 - (C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 / 4 ^ (k + 1))⁻¹) ^ (2 ^ k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpos : 0 < 1 - (C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 / 4 ^ (m + 1) :=
      one_sub_mul_div_four_pow_pos ht m
    have hstep := hP.one_sub_mul_mgf_le_sq_mgf_div_two hg hbdd hgd (t / 2 ^ m)
    rw [show (C : ℝ) * (K : ℝ) ^ 2 * (t / 2 ^ m) ^ 2 / 4 =
          (C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 / 4 ^ (m + 1) by
        rw [div_pow, pow_succ', show ((2 : ℝ) ^ m) ^ 2 = 4 ^ m by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num]; ring,
      show t / 2 ^ m / 2 = t / 2 ^ (m + 1) by rw [div_div, ← pow_succ]] at hstep
    have hstep_div : mgf g μ (t / 2 ^ m) ≤
        ((1 - (C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 / 4 ^ (m + 1))⁻¹) *
          mgf g μ (t / 2 ^ (m + 1)) ^ 2 := by rwa [← div_eq_inv_mul, le_div_iff₀' hpos]
    have hstep_pow : mgf g μ (t / 2 ^ m) ^ (2 ^ m) ≤
        (((1 - (C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 / 4 ^ (m + 1))⁻¹) ^ (2 ^ m)) *
          mgf g μ (t / 2 ^ (m + 1)) ^ (2 ^ (m + 1)) :=
      (pow_le_pow_left₀ mgf_nonneg hstep_div (2 ^ m)).trans_eq
        (by rw [mul_pow, ← pow_mul, ← pow_succ'])
    have hprod_nonneg : 0 ≤ ∏ k ∈ Finset.range m,
        ((1 - (C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 / 4 ^ (k + 1))⁻¹) ^ (2 ^ k) :=
      Finset.prod_nonneg fun k _ ↦
        pow_nonneg (inv_nonneg.mpr (one_sub_mul_div_four_pow_pos ht k).le) _
    exact ih.trans <| (mul_le_mul_of_nonneg_right hstep_pow hprod_nonneg).trans_eq <| by
      rw [Finset.prod_range_succ]; ring

/-- **Bounded smooth centered MGF bound.** Under `PoincareInequality μ C`, smooth bounded `g` with
`‖fderiv ℝ g x‖ ≤ K` and `C * K ^ 2 * t ^ 2 < 4` satisfies `mgf (fun x ↦ g x - ∫ y, g y ∂μ) μ t ≤
exp (C * K ^ 2 * t ^ 2 / (2 * (1 - C * K ^ 2 * t ^ 2 / 4)))`. -/
theorem PoincareInequality.mgf_sub_integral_le_of_bdd_of_norm_fderiv_le
    {C K : ℝ≥0} (hP : μ.PoincareInequality C) {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    (hbdd : ∃ M : ℝ, ∀ x, |g x| ≤ M) (hgd : ∀ x, ‖fderiv ℝ g x‖ ≤ K)
    {t : ℝ} (ht : (C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 < 4) :
    mgf (fun x ↦ g x - ∫ y, g y ∂μ) μ t ≤
      exp ((C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 /
        (2 * (1 - (C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 / 4))) := by
  obtain ⟨M, hM⟩ := hbdd
  have hgm : Measurable g := hg.continuous.measurable
  set u : ℝ := (C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 / 4
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u < 1 := by dsimp [u]; linarith
  have hseq (m : ℕ) : mgf g μ t ≤ mgf g μ (t / 2 ^ m) ^ (2 ^ m) * exp (2 * u / (1 - u)) := by
    have hrec := hP.mgf_le_pow_mgf_div_two_pow_mul_prod hg ⟨M, hM⟩ hgd ht m
    rw [show (∏ k ∈ Finset.range m,
          ((1 - (C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 / 4 ^ (k + 1))⁻¹) ^ (2 ^ k)) =
        ∏ k ∈ Finset.range m, ((1 - u / 4 ^ k)⁻¹) ^ (2 ^ k) from
      Finset.prod_congr rfl fun k _ ↦ by congr 3; dsimp [u]; rw [pow_succ']; ring] at hrec
    exact hrec.trans (mul_le_mul_of_nonneg_left
      (prod_inv_one_sub_div_four_pow_le_exp hu0 hu1 m) (pow_nonneg mgf_nonneg _))
  have hmgf_uncentered : mgf g μ t ≤ exp (t * ∫ y, g y ∂μ) * exp (2 * u / (1 - u)) :=
    ge_of_tendsto ((tendsto_mgf_div_two_pow_pow_two_pow hgm hM t).mul tendsto_const_nhds)
      (.of_forall hseq)
  set μg : ℝ := ∫ y, g y ∂μ
  rw [show (fun x ↦ g x - μg) = fun x ↦ g x + -μg from funext fun _ ↦ sub_eq_add_neg _ _,
    mgf_add_const]
  refine (mul_le_mul_of_nonneg_right hmgf_uncentered (exp_pos _).le).trans_eq ?_
  rw [mul_right_comm, ← exp_add, show t * μg + t * -μg = 0 by ring, exp_zero, one_mul]
  congr 1; have h1u : 1 - u ≠ 0 := (sub_pos.mpr hu1).ne'
  dsimp [u] at h1u ⊢; field_simp; ring

/-- **Bounded smooth Bobkov–Ledoux sub-gamma MGF bound.** Smooth bounded `g : E → ℝ` with
`‖fderiv ℝ g x‖ ≤ K` satisfies `HasTwoSidedSubGammaMGF` with `(C * K ^ 2, NNReal.sqrt C * K / 2)`
under `PoincareInequality μ C`. -/
theorem PoincareInequality.hasTwoSidedSubGammaMGF_sub_integral_of_bdd_of_norm_fderiv_le
    {C K : ℝ≥0} (hP : μ.PoincareInequality C) {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    (hbdd : ∃ M : ℝ, ∀ x, |g x| ≤ M) (hgd : ∀ x, ‖fderiv ℝ g x‖ ≤ K) :
    HasTwoSidedSubGammaMGF (fun x ↦ g x - ∫ y, g y ∂μ) (C * K ^ 2) (NNReal.sqrt C * K / 2) μ := by
  obtain ⟨M, hM⟩ := hbdd
  rw [hasTwoSidedSubGammaMGF_iff_abs]
  refine ⟨fun t _ ↦ integrable_exp_mul_sub_const
      (integrable_exp_mul_of_mem_Icc (a := -M) (b := M) hg.continuous.measurable.aemeasurable
        (.of_forall fun x ↦ abs_le.mp (hM x))) _,
    fun t hct ↦ ?_⟩
  exact (hP.mgf_sub_integral_le_of_bdd_of_norm_fderiv_le hg ⟨M, hM⟩ hgd
    (mul_sq_lt_four_iff_sqrt_mul_abs_lt_two.mpr
      (subgamma_scale_lt_one_iff_sqrt_mul_abs_lt_two.mp hct))).trans
    (exp_le_exp.mpr (symmetric_poincare_exponent_le_subgamma hct))

end BoundedSmooth

/-! ### 3. Smooth saturation and unbounded `K`-gradient observables on normed spaces -/

section SmoothSaturation

private noncomputable def truncSin {E : Type*} (h : E → ℝ) (n : ℕ) (x : E) : ℝ :=
  ((n : ℝ) + 1) * Real.sin (h x / ((n : ℝ) + 1))

private lemma truncSin_def {E : Type*} (h : E → ℝ) (n : ℕ) (x : E) :
    truncSin h n x = ((n : ℝ) + 1) * Real.sin (h x / ((n : ℝ) + 1)) := rfl

private lemma contDiff_truncSin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} (hh : ContDiff ℝ ∞ h) (n : ℕ) : ContDiff ℝ ∞ (truncSin h n) :=
  contDiff_const.mul (Real.contDiff_sin.comp (hh.div_const ((n : ℝ) + 1)))

private lemma abs_truncSin_le_add_one {E : Type*} (h : E → ℝ) (n : ℕ) (x : E) :
    |truncSin h n x| ≤ (n : ℝ) + 1 := by
  rw [truncSin_def]; have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [abs_mul, abs_of_pos hn_pos]
  exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hn_pos.le).trans_eq (mul_one _)

private lemma abs_truncSin_le_abs {E : Type*} (h : E → ℝ) (n : ℕ) (x : E) :
    |truncSin h n x| ≤ |h x| := by
  rw [truncSin_def]; have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [abs_mul, abs_of_pos hn_pos]
  exact (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs hn_pos.le).trans_eq
    (by rw [abs_div, abs_of_pos hn_pos, mul_div_cancel₀ _ hn_pos.ne'])

private lemma norm_fderiv_truncSin_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} {K : ℝ≥0} (hh : ContDiff ℝ ∞ h) (hhd : ∀ x, ‖fderiv ℝ h x‖ ≤ K)
    (n : ℕ) (x : E) : ‖fderiv ℝ (truncSin h n) x‖ ≤ K := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let α : E → ℝ := (((n : ℝ) + 1)⁻¹ : ℝ) • h
  have hhd_at : DifferentiableAt ℝ h x := (hh.differentiable (by simp)).differentiableAt
  have hα_diff : DifferentiableAt ℝ α x := hhd_at.const_smul (((n : ℝ) + 1)⁻¹ : ℝ)
  have hd1 : DifferentiableAt ℝ (Real.sin ∘ α) x :=
    (Real.differentiable_sin _).comp x hα_diff
  have heq : truncSin h n = ((n : ℝ) + 1) • (Real.sin ∘ α) := by
    ext y; simp [truncSin, α, div_eq_inv_mul]
  rw [heq, fderiv_const_smul hd1, fderiv_comp x (Real.differentiable_sin _) hα_diff,
    show α = (((n : ℝ) + 1)⁻¹ : ℝ) • h from rfl, fderiv_const_smul hhd_at,
    ContinuousLinearMap.comp_smul, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
  have hsin_norm : ‖fderiv ℝ Real.sin (α x)‖ ≤ 1 := by
    rw [← norm_deriv_eq_norm_fderiv, Real.deriv_sin, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul hsin_norm (hhd x) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

private lemma tendsto_truncSin {E : Type*} (h : E → ℝ) (x : E) :
    Tendsto (fun n ↦ truncSin h n x) atTop (𝓝 (h x)) := by
  rcases eq_or_ne (h x) 0 with h0 | hne
  · simp [truncSin, h0]
  · have htend_div : Tendsto (fun n : ℕ ↦ h x / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (.of_forall fun n ↦ div_ne_zero hne (by positivity))
    have hslope := (hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sin 0)).comp htend_div
    rw [Real.cos_zero] at hslope
    have hmul : Tendsto (fun n : ℕ ↦ h x * slope Real.sin 0 (h x / ((n : ℝ) + 1)))
        atTop (𝓝 (h x)) := by simpa using tendsto_const_nhds.mul hslope
    refine hmul.congr fun n ↦ ?_
    have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [slope_def_field, sub_zero, Real.sin_zero, truncSin]
    field_simp

private lemma abs_mean_le_of_hasTwoSidedSubGammaMGF_sub {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {fn : Ω → ℝ} {m : ℝ} {v c : ℝ≥0}
    (hsub : HasTwoSidedSubGammaMGF (fun x ↦ fn x - m) v c μ)
    {R : ℝ} (hmed : (1 / 2 : ℝ) ≤ μ.real {x | |fn x| ≤ R}) :
    |m| ≤ R + √(2 * (v : ℝ) * Real.log 8) + (c : ℝ) * Real.log 8 := by
  set B : ℝ := √(2 * (v : ℝ) * Real.log 8) + (c : ℝ) * Real.log 8
  have htail : μ.real {x | B < |fn x - m|} < 1 / 2 := by
    have hle := hsub.measureReal_abs_gt_quantile_le (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 8))
    have hexp : Real.exp (-Real.log 8) = 1 / 8 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 8)]; norm_num
    dsimp [B]; linarith
  have hne : ({x | |fn x| ≤ R} ∩ {x | B < |fn x - m|}ᶜ).Nonempty := by
    by_contra hemp
    have hsub_c : {x | |fn x| ≤ R} ⊆ {x | B < |fn x - m|} :=
      Set.disjoint_compl_right_iff_subset.mp
        (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hemp))
    linarith [measureReal_mono hsub_c (measure_ne_top μ _)]
  obtain ⟨x, hxR, hxB⟩ := hne
  simp only [mem_ofPred_eq, mem_compl_iff, not_lt] at hxR hxB; dsimp [B] at hxB
  linarith [abs_sub_abs_le_abs_sub m (fn x), abs_sub_comm (fn x) m]

private lemma zero_mem_interior_of_forall_lt_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {C K : ℝ≥0} {f : Ω → ℝ}
    (hint : ∀ {t : ℝ}, √(C : ℝ) * (K : ℝ) * |t| < 2 → Integrable (fun x ↦ exp (t * f x)) μ) :
    (0 : ℝ) ∈ interior (integrableExpSet f μ) := by
  set t₀ : ℝ := (√(C : ℝ) * (K : ℝ) + 1)⁻¹
  have ht₀_pos : 0 < t₀ := by dsimp [t₀]; positivity
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset (Ioo_mem_nhds (neg_lt_zero.mpr ht₀_pos) ht₀_pos) fun t ht ↦ ?_
  refine hint ((mul_le_mul_of_nonneg_left (abs_lt.mpr ht).le (by positivity)).trans_lt ?_)
  have h1 : √(C : ℝ) * (K : ℝ) * t₀ < 1 := by
    dsimp [t₀]; rw [mul_inv_lt_iff₀ (by positivity)]; linarith
  exact h1.trans one_lt_two

end SmoothSaturation

section UnboundedSmooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ]

/-- **Exponential integrability (smooth case).** On any normed space `E` with measurable open sets,
under `PoincareInequality μ C`, smooth `f : E → ℝ` with `‖fderiv ℝ f x‖ ≤ K` and `√C * K * |t| < 2`
satisfies `Integrable (fun x ↦ exp (t * f x)) μ`. -/
theorem PoincareInequality.integrable_exp_mul_of_norm_fderiv_le
    {C K : ℝ≥0} (hP : μ.PoincareInequality C) {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfd : ∀ x, ‖fderiv ℝ f x‖ ≤ K) {t : ℝ} (ht : √(C : ℝ) * (K : ℝ) * |t| < 2) :
    Integrable (fun x ↦ exp (t * f x)) μ := by
  have ht4 : (C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 < 4 :=
    mul_sq_lt_four_iff_sqrt_mul_abs_lt_two.mpr ht
  let h : E → ℝ := fun x ↦ f x - f 0
  have hh_smooth : ContDiff ℝ ∞ h := hf.sub contDiff_const
  have hh_grad (x : E) : ‖fderiv ℝ h x‖ ≤ K := by simpa [h, fderiv_sub_const] using hfd x
  have hsub_n (n : ℕ) := hP.hasTwoSidedSubGammaMGF_sub_integral_of_bdd_of_norm_fderiv_le
    (contDiff_truncSin hh_smooth n) ⟨(n : ℝ) + 1, abs_truncSin_le_add_one h n⟩
    (norm_fderiv_truncSin_le hh_smooth hh_grad n)
  obtain ⟨R, hR⟩ : ∃ R : ℕ, (1 / 2 : ℝ) ≤ μ.real {x | |h x| ≤ R} := by
    have hunion : (⋃ R : ℕ, {x : E | |h x| ≤ (R : ℝ)}) = univ :=
      eq_univ_of_forall fun x ↦ mem_iUnion.mpr (exists_nat_ge |h x|)
    have hmono : Monotone fun R : ℕ ↦ {x : E | |h x| ≤ (R : ℝ)} := fun m n hmn x hx ↦
      mem_ofPred_eq.mpr ((mem_ofPred_eq.mp hx).trans (Nat.cast_le.mpr hmn))
    have htend : Tendsto (fun R : ℕ ↦ μ {x | |h x| ≤ (R : ℝ)}) atTop (𝓝 (μ univ)) := by
      rw [← hunion]; exact tendsto_measure_iUnion_atTop hmono
    rw [measure_univ] at htend
    have hreal : Tendsto (fun R : ℕ ↦ μ.real {x | |h x| ≤ (R : ℝ)}) atTop (𝓝 1) := by
      simpa [Function.comp_def, Measure.real] using
        (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp htend
    obtain ⟨R, hR⟩ := (hreal.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
    exact ⟨R, hR.le⟩
  let M_mean : ℝ := (R : ℝ) + √(2 * ((C * K ^ 2 : ℝ≥0) : ℝ) * Real.log 8) +
    ((NNReal.sqrt C * K / 2 : ℝ≥0) : ℝ) * Real.log 8
  have hmean_bdd (n : ℕ) : |∫ y, truncSin h n y ∂μ| ≤ M_mean :=
    abs_mean_le_of_hasTwoSidedSubGammaMGF_sub (hsub_n n)
      (hR.trans (measureReal_mono (fun x hx ↦ (abs_truncSin_le_abs h n x).trans hx)
        (measure_ne_top μ _)))
  let E_bound : ℝ :=
    (C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 / (2 * (1 - (C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 / 4))
  have hint_h := (integrable_and_mgf_le_of_tendsto
    (B := |t| * M_mean + E_bound) hh_smooth.continuous.measurable
    (fun n ↦ (contDiff_truncSin hh_smooth n).continuous.measurable) (tendsto_truncSin h)
    (fun n ↦ integrable_exp_mul_of_mem_Icc (a := -((n : ℝ) + 1)) (b := (n : ℝ) + 1)
      (contDiff_truncSin hh_smooth n).continuous.measurable.aemeasurable
      (.of_forall fun x ↦ abs_le.mp (abs_truncSin_le_add_one h n x)))
    fun n ↦ by
      set mn := ∫ y, truncSin h n y ∂μ
      have hmgf_n : mgf (fun x ↦ truncSin h n x - mn) μ t ≤ exp E_bound :=
        hP.mgf_sub_integral_le_of_bdd_of_norm_fderiv_le
          (contDiff_truncSin hh_smooth n) ⟨(n : ℝ) + 1, abs_truncSin_le_add_one h n⟩
          (norm_fderiv_truncSin_le hh_smooth hh_grad n) ht4
      rw [show (fun x ↦ truncSin h n x - mn) = fun x ↦ truncSin h n x + -mn from
          funext fun _ ↦ sub_eq_add_neg _ _, mgf_add_const] at hmgf_n
      have hmgf_un := (mul_le_mul_of_nonneg_left hmgf_n (exp_pos (t * mn)).le).trans_eq
        (exp_add _ _).symm
      rw [mul_left_comm, ← exp_add, show t * mn + t * -mn = 0 by ring, exp_zero,
        mul_one] at hmgf_un
      refine hmgf_un.trans (exp_le_exp.mpr (add_le_add_left ?_ _))
      exact (le_abs_self _).trans <| by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hmean_bdd n) (abs_nonneg t)).1
  refine (hint_h.const_mul (exp (t * f 0))).congr (.of_forall fun x ↦ ?_)
  change exp (t * f 0) * exp (t * (f x - f 0)) = exp (t * f x); rw [← exp_add]; congr 1; ring

/-- **`L^p` integrability (smooth case).** Under `PoincareInequality μ C`, smooth `f : E → ℝ` with
`‖fderiv ℝ f x‖ ≤ K` belongs to `MemLp f p μ` for every `p : ℝ≥0`. -/
theorem PoincareInequality.memLp_of_norm_fderiv_le
    {C K : ℝ≥0} (hP : μ.PoincareInequality C) {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfd : ∀ x, ‖fderiv ℝ f x‖ ≤ K) (p : ℝ≥0) : MemLp f p μ :=
  memLp_of_mem_interior_integrableExpSet
    (zero_mem_interior_of_forall_lt_two (hP.integrable_exp_mul_of_norm_fderiv_le hf hfd)) p

/-- **Integrability under a Poincaré inequality (smooth case).** Under `PoincareInequality μ C`
(`C : ℝ≥0`), every smooth `f : E → ℝ` with `‖fderiv ℝ f x‖ ≤ K` (`K : ℝ≥0`) is `μ`-integrable. -/
theorem PoincareInequality.integrable_of_norm_fderiv_le
    {C K : ℝ≥0} (hP : μ.PoincareInequality C) {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfd : ∀ x, ‖fderiv ℝ f x‖ ≤ K) : Integrable f μ :=
  integrable_of_mem_interior_integrableExpSet
    (zero_mem_interior_of_forall_lt_two (hP.integrable_exp_mul_of_norm_fderiv_le hf hfd))

/-- **Symmetric Bobkov–Ledoux MGF bound (smooth case).** Under `PoincareInequality μ C`, smooth
`f : E → ℝ` with `‖fderiv ℝ f x‖ ≤ K` and `C * K ^ 2 * t ^ 2 < 4` satisfies
`mgf (fun x ↦ f x - ∫ y, f y ∂μ) μ t ≤ exp (C * K ^ 2 * t ^ 2 / (2 * (1 - C * K ^ 2 * t ^ 2 / 4)))`.
-/
theorem PoincareInequality.mgf_sub_integral_le_of_norm_fderiv_le
    {C K : ℝ≥0} (hP : μ.PoincareInequality C) {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfd : ∀ x, ‖fderiv ℝ f x‖ ≤ K) {t : ℝ} (ht : (C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 < 4) :
    mgf (fun x ↦ f x - ∫ y, f y ∂μ) μ t ≤
      exp ((C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 /
        (2 * (1 - (C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 / 4))) := by
  let h : E → ℝ := fun x ↦ f x - f 0
  have hh_smooth : ContDiff ℝ ∞ h := hf.sub contDiff_const
  have hh_grad (x : E) : ‖fderiv ℝ h x‖ ≤ K := by simpa [h, fderiv_sub_const] using hfd x
  have hf_int : Integrable f μ := hP.integrable_of_norm_fderiv_le hf hfd
  have hh_int : Integrable h μ := hf_int.sub (integrable_const _)
  have hint_tend : Tendsto (fun n ↦ ∫ y, truncSin h n y ∂μ) atTop (𝓝 (∫ y, h y ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ ‖h x‖)
      (fun n ↦ (contDiff_truncSin hh_smooth n).continuous.aestronglyMeasurable) hh_int.norm
      (fun n ↦ .of_forall fun x ↦ by simpa [Real.norm_eq_abs] using abs_truncSin_le_abs h n x)
      (.of_forall (tendsto_truncSin h))
  have hlim_h := (integrable_and_mgf_le_of_tendsto
    (gseq := fun n x ↦ truncSin h n x - ∫ y, truncSin h n y ∂μ)
    (g := fun x ↦ h x - ∫ y, h y ∂μ)
    (B := (C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 / (2 * (1 - (C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 / 4)))
    (hh_smooth.continuous.measurable.sub measurable_const)
    (fun n ↦ (contDiff_truncSin hh_smooth n).continuous.measurable.sub measurable_const)
    (fun x ↦ (tendsto_truncSin h x).sub hint_tend)
    (fun n ↦ integrable_exp_mul_sub_const
      (integrable_exp_mul_of_mem_Icc (a := -((n : ℝ) + 1)) (b := (n : ℝ) + 1)
        (contDiff_truncSin hh_smooth n).continuous.measurable.aemeasurable
        (.of_forall fun x ↦ abs_le.mp (abs_truncSin_le_add_one h n x))) _)
    (fun n ↦ hP.mgf_sub_integral_le_of_bdd_of_norm_fderiv_le
      (contDiff_truncSin hh_smooth n) ⟨(n : ℝ) + 1, abs_truncSin_le_add_one h n⟩
      (norm_fderiv_truncSin_le hh_smooth hh_grad n) ht)).2
  rwa [show (fun x ↦ f x - ∫ y, f y ∂μ) = fun x ↦ h x - ∫ y, h y ∂μ by
    ext x; dsimp [h]; rw [integral_sub hf_int (integrable_const _)]; simp]

/-- **Gromov–Milman / Bobkov–Ledoux two-sided sub-gamma MGF theorem (smooth case).** Under
`PoincareInequality μ C` (`C : ℝ≥0`), every smooth `f : E → ℝ` with `‖fderiv ℝ f x‖ ≤ K` (`K : ℝ≥0`)
satisfies `HasTwoSidedSubGammaMGF` with `(C * K ^ 2, NNReal.sqrt C * K / 2)` under `μ`. -/
theorem PoincareInequality.hasTwoSidedSubGammaMGF_sub_integral_of_norm_fderiv_le
    {C K : ℝ≥0} (hP : μ.PoincareInequality C) {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfd : ∀ x, ‖fderiv ℝ f x‖ ≤ K) :
    HasTwoSidedSubGammaMGF (fun x ↦ f x - ∫ y, f y ∂μ) (C * K ^ 2) (NNReal.sqrt C * K / 2) μ := by
  rw [hasTwoSidedSubGammaMGF_iff_abs]
  refine ⟨fun t hct ↦ ?_, fun t hct ↦ ?_⟩
  · exact integrable_exp_mul_sub_const (hP.integrable_exp_mul_of_norm_fderiv_le hf hfd
      (subgamma_scale_lt_one_iff_sqrt_mul_abs_lt_two.mp hct)) _
  · exact (hP.mgf_sub_integral_le_of_norm_fderiv_le hf hfd
      (mul_sq_lt_four_iff_sqrt_mul_abs_lt_two.mpr
        (subgamma_scale_lt_one_iff_sqrt_mul_abs_lt_two.mp hct))).trans
      (exp_le_exp.mpr (symmetric_poincare_exponent_le_subgamma hct))

/-- **One-sided concentration bound (smooth case).** Under `PoincareInequality μ C`, smooth `f`
with `‖fderiv ℝ f x‖ ≤ K` and `t ≥ 0` satisfies
`μ.real {x | t ≤ f x - ∫ y, f y ∂μ} ≤ exp (-t ^ 2 / (2 * C * K ^ 2 + √C * K * t))`. -/
theorem PoincareInequality.measureReal_sub_integral_ge_le_of_norm_fderiv_le
    {C K : ℝ≥0} (hP : μ.PoincareInequality C) {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfd : ∀ x, ‖fderiv ℝ f x‖ ≤ K) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {x | t ≤ f x - ∫ y, f y ∂μ} ≤
      exp (-t ^ 2 / (2 * (C : ℝ) * (K : ℝ) ^ 2 + √(C : ℝ) * (K : ℝ) * t)) := by
  simpa only [poincare_bernstein_denom_eq] using
    (hP.hasTwoSidedSubGammaMGF_sub_integral_of_norm_fderiv_le hf hfd).right.measureReal_ge_le ht

/-- **Two-sided concentration bound (smooth case).** Under `PoincareInequality μ C`, smooth `f`
with `‖fderiv ℝ f x‖ ≤ K` and `t ≥ 0` satisfies
`μ.real {x | t ≤ |f x - ∫ y, f y ∂μ|} ≤ 2 * exp (-t ^ 2 / (2 * C * K ^ 2 + √C * K * t))`. -/
theorem PoincareInequality.measureReal_abs_sub_integral_ge_le_of_norm_fderiv_le
    {C K : ℝ≥0} (hP : μ.PoincareInequality C) {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfd : ∀ x, ‖fderiv ℝ f x‖ ≤ K) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {x | t ≤ |f x - ∫ y, f y ∂μ|} ≤
      2 * exp (-t ^ 2 / (2 * (C : ℝ) * (K : ℝ) ^ 2 + √(C : ℝ) * (K : ℝ) * t)) := by
  simpa only [poincare_bernstein_denom_eq] using
    (hP.hasTwoSidedSubGammaMGF_sub_integral_of_norm_fderiv_le hf hfd).measureReal_abs_ge_le ht

/-- **Strict quantile bound (smooth case).** Under `PoincareInequality μ C`, smooth `f` with
`‖fderiv ℝ f x‖ ≤ K` and `s ≥ 0` satisfies
`μ.real {x | √(2 * C) * K * √s + √C * K * s / 2 < |f x - ∫ y, f y ∂μ|} ≤ 2 * exp (-s)`. -/
theorem PoincareInequality.measureReal_abs_sub_integral_gt_quantile_le_of_norm_fderiv_le
    {C K : ℝ≥0} (hP : μ.PoincareInequality C) {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfd : ∀ x, ‖fderiv ℝ f x‖ ≤ K) {s : ℝ} (hs : 0 ≤ s) :
    μ.real {x | √(2 * (C : ℝ)) * (K : ℝ) * √s + √(C : ℝ) * (K : ℝ) * s / 2 <
        |f x - ∫ y, f y ∂μ|} ≤ 2 * exp (-s) := by
  simpa only [poincare_quantile_eq C K s] using
    (hP.hasTwoSidedSubGammaMGF_sub_integral_of_norm_fderiv_le hf hfd).measureReal_abs_gt_quantile_le
      hs

/-- **Weak quantile bound (smooth case, `0 < C` and `0 < K`).** Smooth `f` with `‖fderiv ℝ f x‖ ≤ K`
and `s ≥ 0` satisfies
`μ.real {x | √(2 * C) * K * √s + √C * K * s / 2 ≤ |f x - ∫ y, f y ∂μ|} ≤ 2 * exp (-s)`. -/
theorem PoincareInequality.measureReal_abs_sub_integral_ge_quantile_le_of_norm_fderiv_le
    {C K : ℝ≥0} (hP : μ.PoincareInequality C) (hC : 0 < C) (hK : 0 < K)
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hfd : ∀ x, ‖fderiv ℝ f x‖ ≤ K) {s : ℝ} (hs : 0 ≤ s) :
    μ.real {x | √(2 * (C : ℝ)) * (K : ℝ) * √s + √(C : ℝ) * (K : ℝ) * s / 2 ≤
        |f x - ∫ y, f y ∂μ|} ≤ 2 * exp (-s) := by
  simpa only [poincare_quantile_eq C K s] using
    (hP.hasTwoSidedSubGammaMGF_sub_integral_of_norm_fderiv_le hf hfd
      ).measureReal_abs_ge_quantile_le (Or.inl (by positivity)) hs

end UnboundedSmooth

/-! ### 4. Full `K`-Lipschitz Gromov–Milman / Bobkov–Ledoux theorem on finite-dimensional spaces -/

section LipschitzPoincare

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ]

/-- **Exponential integrability (Lipschitz case).** On finite-dimensional Borel `E` under
`PoincareInequality μ C`, `K`-Lipschitz `f` and `√C * K * |t| < 2` satisfy
`Integrable (fun x ↦ exp (t * f x)) μ`. -/
theorem PoincareInequality.integrable_exp_mul_of_lipschitzWith
    {C K : ℝ≥0} (hP : μ.PoincareInequality C) {f : E → ℝ} (hf : LipschitzWith K f)
    {t : ℝ} (ht : √(C : ℝ) * (K : ℝ) * |t| < 2) :
    Integrable (fun x ↦ exp (t * f x)) μ := by
  obtain ⟨g₀, hg₀s, hg₀K, hg₀f⟩ := hf.exists_contDiff_lipschitzWith_dist_lt zero_lt_one
  have hg₀_exp : Integrable (fun x ↦ exp (t * g₀ x)) μ :=
    hP.integrable_exp_mul_of_norm_fderiv_le hg₀s
      (fun _ ↦ norm_fderiv_le_of_lipschitz ℝ hg₀K) ht
  refine (hg₀_exp.const_mul (exp |t|)).mono'
    ((hf.continuous.measurable.const_mul t).exp.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add]
  have hd : |f x - g₀ x| ≤ 1 := by rw [← Real.dist_eq, dist_comm]; exact (hg₀f x).le
  refine exp_le_exp.mpr ?_
  have hdiff : t * f x - t * g₀ x ≤ |t| := by
    rw [← mul_sub]
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le
      ((mul_le_mul_of_nonneg_left hd (abs_nonneg t)).trans_eq (mul_one _)))
  linarith

/-- **`L^p` integrability (Lipschitz case).** On finite-dimensional Borel `E` under
`PoincareInequality μ C`, `K`-Lipschitz `f` satisfies `MemLp f p μ` for every `p : ℝ≥0`. -/
theorem PoincareInequality.memLp_of_lipschitzWith
    {C K : ℝ≥0} (hP : μ.PoincareInequality C) {f : E → ℝ} (hf : LipschitzWith K f) (p : ℝ≥0) :
    MemLp f p μ :=
  memLp_of_mem_interior_integrableExpSet
    (zero_mem_interior_of_forall_lt_two (hP.integrable_exp_mul_of_lipschitzWith hf)) p

/-- **Integrability (Lipschitz case).** On finite-dimensional Borel `E` under
`PoincareInequality μ C`, every `K`-Lipschitz `f : E → ℝ` is `μ`-integrable. -/
theorem PoincareInequality.integrable_of_lipschitzWith
    {C K : ℝ≥0} (hP : μ.PoincareInequality C) {f : E → ℝ} (hf : LipschitzWith K f) :
    Integrable f μ :=
  integrable_of_mem_interior_integrableExpSet
    (zero_mem_interior_of_forall_lt_two (hP.integrable_exp_mul_of_lipschitzWith hf))

/-- **Symmetric Bobkov–Ledoux MGF bound (Lipschitz case).** On finite-dimensional Borel `E` under
`PoincareInequality μ C`, `K`-Lipschitz `f` and `C * K ^ 2 * t ^ 2 < 4` satisfy `mgf (fun x ↦ f x -
∫ y, f y ∂μ) μ t ≤ exp (C * K ^ 2 * t ^ 2 / (2 * (1 - C * K ^ 2 * t ^ 2 / 4)))`. -/
theorem PoincareInequality.mgf_sub_integral_le_of_lipschitzWith
    {C K : ℝ≥0} (hP : μ.PoincareInequality C) {f : E → ℝ} (hf : LipschitzWith K f)
    {t : ℝ} (ht : (C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 < 4) :
    mgf (fun x ↦ f x - ∫ y, f y ∂μ) μ t ≤
      exp ((C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 /
        (2 * (1 - (C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 / 4))) := by
  have ht2 : √(C : ℝ) * (K : ℝ) * |t| < 2 := mul_sq_lt_four_iff_sqrt_mul_abs_lt_two.mp ht
  choose gn hgns hgnK hgnf using fun n : ℕ ↦
    hf.exists_contDiff_lipschitzWith_dist_lt (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hgn_tend (x : E) : Tendsto (fun n ↦ gn n x) atTop (𝓝 (f x)) :=
    tendsto_iff_dist_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hgnf n x).le) hinv
  have hf_int : Integrable f μ := hP.integrable_of_lipschitzWith hf
  have hint_tend : Tendsto (fun n ↦ ∫ y, gn n y ∂μ) atTop (𝓝 (∫ y, f y ∂μ)) := by
    refine tendsto_iff_dist_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hinv
    have hgn_int : Integrable (gn n) μ := hP.integrable_of_lipschitzWith (hgnK n)
    rw [Real.dist_eq, ← integral_sub hgn_int hf_int]
    calc |∫ y, (gn n y - f y) ∂μ|
        ≤ ∫ y, |gn n y - f y| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _, (1 / ((n : ℝ) + 1)) ∂μ := integral_mono (hgn_int.sub hf_int).abs
            (integrable_const _) (fun y ↦ by rw [← Real.dist_eq]; exact (hgnf n y).le)
      _ = 1 / ((n : ℝ) + 1) := by simp
  exact (integrable_and_mgf_le_of_tendsto
    (gseq := fun n x ↦ gn n x - ∫ y, gn n y ∂μ) (g := fun x ↦ f x - ∫ y, f y ∂μ)
    (B := (C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 / (2 * (1 - (C : ℝ) * (K : ℝ) ^ 2 * t ^ 2 / 4)))
    (hf.continuous.measurable.sub measurable_const)
    (fun n ↦ (hgnK n).continuous.measurable.sub measurable_const)
    (fun x ↦ (hgn_tend x).sub hint_tend)
    (fun n ↦ integrable_exp_mul_sub_const (hP.integrable_exp_mul_of_norm_fderiv_le (hgns n)
      (fun _ ↦ norm_fderiv_le_of_lipschitz ℝ (hgnK n)) ht2) _)
    (fun n ↦ hP.mgf_sub_integral_le_of_norm_fderiv_le (hgns n)
      (fun _ ↦ norm_fderiv_le_of_lipschitz ℝ (hgnK n)) ht)).2

/-- **Two-sided sub-gamma MGF theorem (Lipschitz case).** On finite-dimensional Borel `E` under
`PoincareInequality μ C`, `K`-Lipschitz `f` satisfies `HasTwoSidedSubGammaMGF` with
`(C * K ^ 2, NNReal.sqrt C * K / 2)`. -/
theorem PoincareInequality.hasTwoSidedSubGammaMGF_sub_integral_of_lipschitzWith
    {C K : ℝ≥0} (hP : μ.PoincareInequality C) {f : E → ℝ} (hf : LipschitzWith K f) :
    HasTwoSidedSubGammaMGF (fun x ↦ f x - ∫ y, f y ∂μ) (C * K ^ 2) (NNReal.sqrt C * K / 2) μ := by
  rw [hasTwoSidedSubGammaMGF_iff_abs]
  refine ⟨fun t hct ↦ ?_, fun t hct ↦ ?_⟩
  · exact integrable_exp_mul_sub_const (hP.integrable_exp_mul_of_lipschitzWith hf
      (subgamma_scale_lt_one_iff_sqrt_mul_abs_lt_two.mp hct)) _
  · exact (hP.mgf_sub_integral_le_of_lipschitzWith hf
      (mul_sq_lt_four_iff_sqrt_mul_abs_lt_two.mpr
        (subgamma_scale_lt_one_iff_sqrt_mul_abs_lt_two.mp hct))).trans
      (exp_le_exp.mpr (symmetric_poincare_exponent_le_subgamma hct))

/-- **One-sided concentration bound (Lipschitz case).** On finite-dimensional Borel `E` under
`PoincareInequality μ C`, `K`-Lipschitz `f` and `t ≥ 0` satisfy
`μ.real {x | t ≤ f x - ∫ y, f y ∂μ} ≤ exp (-t ^ 2 / (2 * C * K ^ 2 + √C * K * t))`. -/
theorem PoincareInequality.measureReal_sub_integral_ge_le_of_lipschitzWith
    {C K : ℝ≥0} (hP : μ.PoincareInequality C) {f : E → ℝ} (hf : LipschitzWith K f)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {x | t ≤ f x - ∫ y, f y ∂μ} ≤
      exp (-t ^ 2 / (2 * (C : ℝ) * (K : ℝ) ^ 2 + √(C : ℝ) * (K : ℝ) * t)) := by
  simpa only [poincare_bernstein_denom_eq] using
    (hP.hasTwoSidedSubGammaMGF_sub_integral_of_lipschitzWith hf).right.measureReal_ge_le ht

/-- **Two-sided concentration bound (Lipschitz case).** On finite-dimensional Borel `E` under
`PoincareInequality μ C`, `K`-Lipschitz `f` and `t ≥ 0` satisfy
`μ.real {x | t ≤ |f x - ∫ y, f y ∂μ|} ≤ 2 * exp (-t ^ 2 / (2 * C * K ^ 2 + √C * K * t))`. -/
theorem PoincareInequality.measureReal_abs_sub_integral_ge_le_of_lipschitzWith
    {C K : ℝ≥0} (hP : μ.PoincareInequality C) {f : E → ℝ} (hf : LipschitzWith K f)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {x | t ≤ |f x - ∫ y, f y ∂μ|} ≤
      2 * exp (-t ^ 2 / (2 * (C : ℝ) * (K : ℝ) ^ 2 + √(C : ℝ) * (K : ℝ) * t)) := by
  simpa only [poincare_bernstein_denom_eq] using
    (hP.hasTwoSidedSubGammaMGF_sub_integral_of_lipschitzWith hf).measureReal_abs_ge_le ht

/-- **Strict quantile bound (Lipschitz case).** On finite-dimensional Borel `E` under
`PoincareInequality μ C`, `K`-Lipschitz `f` and `s ≥ 0` satisfy
`μ.real {x | √(2 * C) * K * √s + √C * K * s / 2 < |f x - ∫ y, f y ∂μ|} ≤ 2 * exp (-s)`. -/
theorem PoincareInequality.measureReal_abs_sub_integral_gt_quantile_le_of_lipschitzWith
    {C K : ℝ≥0} (hP : μ.PoincareInequality C) {f : E → ℝ} (hf : LipschitzWith K f)
    {s : ℝ} (hs : 0 ≤ s) :
    μ.real {x | √(2 * (C : ℝ)) * (K : ℝ) * √s + √(C : ℝ) * (K : ℝ) * s / 2 <
        |f x - ∫ y, f y ∂μ|} ≤ 2 * exp (-s) := by
  simpa only [poincare_quantile_eq C K s] using
    (hP.hasTwoSidedSubGammaMGF_sub_integral_of_lipschitzWith hf).measureReal_abs_gt_quantile_le hs

/-- **Weak quantile bound (Lipschitz case, `0 < C` and `0 < K`).** On finite-dimensional Borel `E`,
`K`-Lipschitz `f` and `s ≥ 0` satisfy
`μ.real {x | √(2 * C) * K * √s + √C * K * s / 2 ≤ |f x - ∫ y, f y ∂μ|} ≤ 2 * exp (-s)`. -/
theorem PoincareInequality.measureReal_abs_sub_integral_ge_quantile_le_of_lipschitzWith
    {C K : ℝ≥0} (hP : μ.PoincareInequality C) (hC : 0 < C) (hK : 0 < K)
    {f : E → ℝ} (hf : LipschitzWith K f) {s : ℝ} (hs : 0 ≤ s) :
    μ.real {x | √(2 * (C : ℝ)) * (K : ℝ) * √s + √(C : ℝ) * (K : ℝ) * s / 2 ≤
        |f x - ∫ y, f y ∂μ|} ≤ 2 * exp (-s) := by
  simpa only [poincare_quantile_eq C K s] using
    (hP.hasTwoSidedSubGammaMGF_sub_integral_of_lipschitzWith hf
      ).measureReal_abs_ge_quantile_le (Or.inl (by positivity)) hs

end LipschitzPoincare

/-! ### 5. Sharpness, Gaussian witnesses, and two-point disconnected-support obstruction -/

section Witnesses

/-- `Measure.dirac x₀` satisfies `PoincareInequality` with constant `0 : ℝ≥0`. -/
theorem poincareInequality_dirac_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSingletonClass E] (x₀ : E) :
    (Measure.dirac x₀).PoincareInequality (0 : ℝ≥0) := by
  rw [PoincareInequality_def]; intro _ _ _ _; simp [variance_dirac]

/-- `Measure.dirac x₀` satisfies `PoincareInequality` for every `C ≥ 0`. -/
theorem poincareInequality_dirac {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSingletonClass E] (x₀ : E) {C : ℝ} (hC : 0 ≤ C) :
    (Measure.dirac x₀).PoincareInequality C := (poincareInequality_dirac_zero x₀).mono hC

/-- Under `Measure.dirac x₀`, every centered observable `f - ∫ f ∂δ_{x₀}` vanishes a.e. -/
theorem ae_sub_integral_dirac_eq_zero {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] (x₀ : E) (f : E → ℝ) :
    (fun x ↦ f x - ∫ y, f y ∂Measure.dirac x₀) =ᵐ[Measure.dirac x₀] 0 := by
  rw [Filter.EventuallyEq, ae_dirac_eq]; exact Filter.eventually_pure.mpr (by simp [integral_dirac])

/-- **Standard Gaussian specialization on `ℝ` (sub-gamma MGF).** Under `gaussianReal 0 1`, every
`K`-Lipschitz `f : ℝ → ℝ` satisfies `HasTwoSidedSubGammaMGF` with `(K ^ 2, K / 2)`. -/
theorem hasTwoSidedSubGammaMGF_sub_integral_gaussianReal_zero_one_of_lipschitzWith
    {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f) :
    HasTwoSidedSubGammaMGF (fun x ↦ f x - ∫ y, f y ∂gaussianReal 0 1)
      (K ^ 2) (K / 2) (gaussianReal 0 1) := by
  have hP : (gaussianReal 0 1).PoincareInequality (1 : ℝ≥0) :=
    TauCeti.Probability.poincareInequality_gaussianReal_zero_one
  simpa using hP.hasTwoSidedSubGammaMGF_sub_integral_of_lipschitzWith hf

/-- **Standard Gaussian specialization on `ℝ` (two-sided tail bound).** Under `gaussianReal 0 1`,
`K`-Lipschitz `f : ℝ → ℝ` and `t ≥ 0` satisfy two-sided `2 * exp (-t ^ 2 / (2 * K ^ 2 + K * t))`
tail decay. -/
theorem measureReal_abs_sub_integral_ge_le_gaussianReal_zero_one_of_lipschitzWith
    {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f) {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 1).real {x | t ≤ |f x - ∫ y, f y ∂gaussianReal 0 1|} ≤
      2 * exp (-t ^ 2 / (2 * (K : ℝ) ^ 2 + (K : ℝ) * t)) := by
  have hP : (gaussianReal 0 1).PoincareInequality (1 : ℝ≥0) :=
    TauCeti.Probability.poincareInequality_gaussianReal_zero_one
  simpa using hP.measureReal_abs_sub_integral_ge_le_of_lipschitzWith hf ht

/-- **Multivariate standard Gaussian specialization.** Under `stdGaussian E`, every `K`-Lipschitz
`f : E → ℝ` satisfies `HasTwoSidedSubGammaMGF` with `(K ^ 2, K / 2)`. -/
theorem hasTwoSidedSubGammaMGF_sub_integral_stdGaussian_of_lipschitzWith
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith K f) :
    HasTwoSidedSubGammaMGF (fun x ↦ f x - ∫ y, f y ∂stdGaussian E)
      (K ^ 2) (K / 2) (stdGaussian E) := by
  have hP : (stdGaussian E).PoincareInequality (1 : ℝ≥0) :=
    TauCeti.Probability.poincareInequality_stdGaussian E
  simpa using hP.hasTwoSidedSubGammaMGF_sub_integral_of_lipschitzWith hf

/-- **Lipschitz sub-Gaussianity on two-point Bernoulli laws.** For `p : unitInterval` and
`K`-Lipschitz `f : ℝ → ℝ`, `f - ∫ f ∂Ber(1, 0, p)` has a `(K ^ 2)`-sub-Gaussian MGF. -/
theorem hasSubgaussianMGF_sub_integral_bernoulliMeasure_of_lipschitzWith
    (p : I) {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f) :
    HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂Ber((1 : ℝ), 0, p))
      (K ^ 2) Ber((1 : ℝ), 0, p) := by
  have hf_diff : |f 1 - f 0| ≤ (K : ℝ) := by simpa [Real.dist_eq] using hf.dist_le_mul 1 0
  have hae : ∀ᵐ x ∂Ber((1 : ℝ), 0, p), f x ∈ Set.Icc (f 0 - (K : ℝ)) (f 0 + (K : ℝ)) := by
    rw [bernoulliMeasure_def]
    refine ae_add_measure_iff.2 ⟨Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure ?_ _⟩
    · rw [ae_dirac_eq]
      exact Filter.eventually_pure.2 ⟨by linarith [abs_le.mp hf_diff],
        by linarith [abs_le.mp hf_diff]⟩
    · rw [ae_dirac_eq]
      exact Filter.eventually_pure.2 ⟨by linarith [K.coe_nonneg], by linarith [K.coe_nonneg]⟩
  have hsub := hasSubgaussianMGF_of_mem_Icc (X := f) (μ := Ber((1 : ℝ), 0, p))
    hf.continuous.measurable.aemeasurable hae
  rwa [show (‖(f 0 + (K : ℝ)) - (f 0 - (K : ℝ))‖₊ / 2) ^ 2 = K ^ 2 by
    ext; push_cast
    rw [show (f 0 + (K : ℝ)) - (f 0 - (K : ℝ)) = 2 * (K : ℝ) by ring,
      Real.norm_of_nonneg (by positivity)]; ring] at hsub

/-- **Lipschitz sub-gamma MGF on two-point Bernoulli laws.** For `p : unitInterval` and
`K`-Lipschitz `f : ℝ → ℝ`, `HasTwoSidedSubGammaMGF` holds with `(K ^ 2, 0)` under `Ber(1, 0, p)`. -/
theorem hasTwoSidedSubGammaMGF_sub_integral_bernoulliMeasure_of_lipschitzWith
    (p : I) {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f) :
    HasTwoSidedSubGammaMGF (fun x ↦ f x - ∫ y, f y ∂Ber((1 : ℝ), 0, p))
      (K ^ 2) 0 Ber((1 : ℝ), 0, p) :=
  (hasSubgaussianMGF_sub_integral_bernoulliMeasure_of_lipschitzWith p hf).hasTwoSidedSubGammaMGF

/-- **Positive `[Nontrivial]` witness for Poincaré exponential concentration.** On `ℝ`,
`gaussianReal 0 1` has sharp Poincaré constant `1` (`¬ PoincareInequality μ (1 / 2)`) and gives
`(K ^ 2, K / 2)`-sub-gamma concentration for every `K`-Lipschitz `f : ℝ → ℝ`. -/
theorem exists_nontrivial_poincareInequality_exponential_concentration :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (_ : MeasurableSpace E) (_ : BorelSpace E) (_ : Nontrivial E)
      (μ : Measure E),
      IsProbabilityMeasure μ ∧ PoincareInequality μ (1 : ℝ≥0) ∧ ¬ PoincareInequality μ (1 / 2) ∧
        ∀ (K : ℝ≥0) (f : E → ℝ), LipschitzWith K f →
          HasTwoSidedSubGammaMGF (fun x ↦ f x - ∫ y, f y ∂μ) (K ^ 2) (K / 2) μ := by
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, gaussianReal 0 1, inferInstance,
    TauCeti.Probability.poincareInequality_gaussianReal_zero_one, ?_,
    fun _ _ hf ↦ hasTwoSidedSubGammaMGF_sub_integral_gaussianReal_zero_one_of_lipschitzWith hf⟩
  intro hP
  have h := hP.apply (fun y : ℝ ↦ y) contDiff_id (memLp_id_gaussianReal 2)
    (by simpa [fderiv_fun_id] using memLp_const (1 : ℝ))
  rw [show variance (fun y : ℝ ↦ y) (gaussianReal 0 1) = 1 by simp,
    show ∫ x : ℝ, ‖fderiv ℝ (fun y : ℝ ↦ y) x‖ ^ 2 ∂gaussianReal 0 1 = 1 by
      simp [fderiv_fun_id]] at h
  norm_num at h

/-- **Disconnected-support non-converse `[Nontrivial]` witness.** On `ℝ`, `Ber((1 : ℝ), 0, 1 / 2)`
gives `(K ^ 2)`-sub-Gaussian centered exponential moments for every `K`-Lipschitz `f : ℝ → ℝ`, yet
fails `PoincareInequality` for every `C : ℝ`. -/
theorem exists_nontrivial_lipschitz_subgaussian_and_not_poincareInequality :
    ∃ (μ : Measure ℝ), IsProbabilityMeasure μ ∧
      (∀ (K : ℝ≥0) (f : ℝ → ℝ), LipschitzWith K f →
        HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂μ) (K ^ 2) μ) ∧
      ∀ C : ℝ, ¬ PoincareInequality μ C := by
  let p : I := ⟨1 / 2, by constructor <;> norm_num⟩
  exact ⟨Ber((1 : ℝ), 0, p), inferInstance,
    fun _ _ hf ↦ hasSubgaussianMGF_sub_integral_bernoulliMeasure_of_lipschitzWith p hf,
    TauCeti.Probability.not_poincareInequality_bernoulliMeasure
      (p := p) (by norm_num [p]) (by norm_num [p])⟩

end Witnesses

end MeasureTheory.Measure

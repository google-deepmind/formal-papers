module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Chi-Squared Central Limit Theorem, Chernoff Tails, and Standardized Moments

This module develops asymptotic normality, sharp Cramér–Chernoff upper and lower tail inequalities,
and uniform standardized `Lᵖ` moment bounds for `TauCeti.Probability.chiSquaredMeasure`:

1. **Chi-squared central limit theorem**:
   - `ProbabilityTheory.charFun_chiSquaredMeasure_standardized`: closed-form characteristic function
     of `(chiSquaredMeasure k).map (fun x ↦ (x - k) / √(2 * k))` for `k > 0`.
   - `ProbabilityTheory.tendsto_chiSquaredMeasure_standardized`: for any real sequence `k : ℕ → ℝ`
     with `0 < k n` and `Tendsto k atTop atTop`, the standardized law
     `(chiSquaredMeasure (k n)).map (fun x ↦ (x - k n) / √(2 * k n))` converges weakly in
     `ProbabilityMeasure ℝ` to `gaussianReal 0 1`, proved via `charFun_chiSquaredMeasure`, cubic
     complex logarithm remainder bounds (`Complex.norm_log_sub_logTaylor_le`), and Lévy's continuity
     theorem (`ProbabilityMeasure.tendsto_of_tendsto_charFun`).
   - `ProbabilityTheory.tendstoInDistribution_chiSquared_standardized`: `TendstoInDistribution`
     counterpart for any sequence of random variables `X n` with `HasLaw (X n) (chiSquaredMeasure
     (k n)) (P n)` and target `Z` with `HasLaw Z (gaussianReal 0 1) P'`.
2. **Cramér–Chernoff upper and lower tail bounds**:
   - `ProbabilityTheory.measureReal_chiSquaredMeasure_Ici_le_exp` and
     `ProbabilityTheory.measureReal_chiSquaredMeasure_Ioi_le_exp`: for `k > 0` and `ε > 0`,
     `(chiSquaredMeasure k).real (Ici ((1 + ε) * k)) ≤ exp (-k * (ε - log (1 + ε)) / 2)` (and the
     same bound for `Ioi ((1 + ε) * k)`), via `mgf_id_chiSquaredMeasure` at the exact Cramér tilt
     `t = ε / (2 * (1 + ε)) < 1 / 2`.
   - `ProbabilityTheory.measureReal_chiSquaredMeasure_Iic_le_exp` and
     `ProbabilityTheory.measureReal_chiSquaredMeasure_Iio_le_exp`: for `k > 0` and `0 < ε < 1`,
     `(chiSquaredMeasure k).real (Iio ((1 - ε) * k)) ≤ exp (-k * (-ε - log (1 - ε)) / 2)` (and the
     same bound for `Iic ((1 - ε) * k)`), at the exact negative Cramér tilt
     `t = -ε / (2 * (1 - ε)) < 0`.
   - `ProbabilityTheory.measureReal_gaussianReal_sq_Ici_le_exp` and
     `ProbabilityTheory.measureReal_gaussianReal_sq_Ioi_le_exp`: for every `t : ℝ`,
     `(gaussianReal 0 1).real {x | t < x ^ 2} ≤ √2 * exp (-t / 4)`, obtained from
     `TauCeti.Probability.gaussianReal_map_sq` and `mgf_id_chiSquaredMeasure` at tilt `1 / 4`.
3. **Uniform standardized `Lᵖ` moment bounds**:
   - `ProbabilityTheory.mgf_standardized_chiSquaredMeasure_le` and
     `ProbabilityTheory.integral_exp_abs_div_four_standardized_chiSquared_le`: for all `k ≥ 1`, the
     standardized variable `Z_k(x) = (x - k) / √(2 * k)` satisfies
     `∫ x, exp (|Z_k(x)| / 4) ∂(chiSquaredMeasure k) ≤ 2 * exp (1 / 8)`.
   - `ProbabilityTheory.exists_chiSquared_standardized_moment_bound`: for every `p : ℕ`, there
     exists `C > 0` independent of `k` such that for all `k ≥ 1`,
     `∫ x, |(x - k) / √(2 * k)| ^ p ∂(chiSquaredMeasure k) ≤ C`.
4. **Nontrivial witness and hypothesis sharpness**:
   - `ProbabilityTheory.exists_nontrivial_chiSquared_clt_and_moment_bound`: concrete `[Nontrivial]`
     witness on `ℝ` combining weak convergence, Cramér–Chernoff tails, and uniform moment bounds.
   - `ProbabilityTheory.not_tendsto_chiSquaredMeasure_standardized_const`: constant degree `k n = 2`
     refutes convergence to `gaussianReal 0 1` because `(chiSquaredMeasure 2).map ...` lacks a
     finite exponential moment at rate `t = 1` whereas `gaussianReal 0 1` has entire MGF.

## Main declarations

* `ProbabilityTheory.charFun_chiSquaredMeasure_standardized`
* `ProbabilityTheory.tendsto_chiSquaredMeasure_standardized`
* `ProbabilityTheory.tendstoInDistribution_chiSquared_standardized`
* `ProbabilityTheory.measureReal_chiSquaredMeasure_Ici_le_exp`
* `ProbabilityTheory.measureReal_chiSquaredMeasure_Ioi_le_exp`
* `ProbabilityTheory.measureReal_chiSquaredMeasure_Iic_le_exp`
* `ProbabilityTheory.measureReal_chiSquaredMeasure_Iio_le_exp`
* `ProbabilityTheory.measureReal_gaussianReal_sq_Ici_le_exp`
* `ProbabilityTheory.measureReal_gaussianReal_sq_Ioi_le_exp`
* `ProbabilityTheory.mgf_standardized_chiSquaredMeasure_le`
* `ProbabilityTheory.integral_exp_abs_div_four_standardized_chiSquared_le`
* `ProbabilityTheory.exists_chiSquared_standardized_moment_bound`
* `ProbabilityTheory.exists_nontrivial_chiSquared_clt_and_moment_bound`
* `ProbabilityTheory.not_tendsto_chiSquaredMeasure_standardized_const`

## References

* Nayef Shkeir, Tobias Grafke, *Optimal scaling and curvature correction for constrained MCMC on
  spheres*, arXiv:2610.17946 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Characteristic function and central limit theorem for standardized chi-squared laws -/

section CentralLimitTheorem

/-- The pushforward `(chiSquaredMeasure k).map (fun x ↦ (x - k) / √(2 * k))` is a probability
measure for every `k ≥ 0`. -/
theorem isProbabilityMeasure_chiSquaredMeasure_standardized {k : ℝ} (hk : 0 ≤ k) :
    IsProbabilityMeasure ((chiSquaredMeasure k).map (fun x : ℝ ↦ (x - k) / √(2 * k))) := by
  let _ := isProbabilityMeasure_chiSquaredMeasure hk
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- Characteristic function of the standardized chi-squared distribution
`(chiSquaredMeasure k).map (fun x ↦ (x - k) / √(2 * k))` for `k > 0`:
`charFun ... t = (1 - 2 * I * (t / √(2 * k))) ^ (-(k : ℂ) / 2) * exp (-I * t * √(k / 2))`. -/
theorem charFun_chiSquaredMeasure_standardized {k : ℝ} (hk : 0 < k) (t : ℝ) :
    charFun ((chiSquaredMeasure k).map (fun x : ℝ ↦ (x - k) / √(2 * k))) t =
      (1 - 2 * Complex.I * ((t : ℂ) / (√(2 * k) : ℂ))) ^ (-(k : ℂ) / 2) *
        Complex.exp (-Complex.I * (t : ℂ) * (√(k / 2) : ℂ)) := by
  have hmap : (chiSquaredMeasure k).map (fun x : ℝ ↦ (x - k) / √(2 * k)) =
      ((chiSquaredMeasure k).map (· + (-k))).map ((√(2 * k))⁻¹ * ·) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext x; simp only [Function.comp_apply]; ring
  rw [hmap, charFun_map_mul, charFun_map_add_const, charFun_chiSquaredMeasure hk.le]
  have hinner : inner ℝ (-k) ((√(2 * k))⁻¹ * t) = -(t * √(k / 2)) := by
    rw [real_inner_eq_re_inner ℝ, RCLike.inner_apply, conj_trivial]
    dsimp only [RCLike.re]
    have hsq : k * (√(2 * k))⁻¹ = √(k / 2) := by
      have hdiv : √(k ^ 2) / √(2 * k) = √(k / 2) := by
        rw [← Real.sqrt_div (sq_nonneg k)]
        congr 1; field_simp
      rw [Real.sqrt_sq hk.le, div_eq_mul_inv] at hdiv
      exact hdiv
    calc ((√(2 * k))⁻¹ * t) * (-k) = -(t * (k * (√(2 * k))⁻¹)) := by ring
      _ = -(t * √(k / 2)) := by rw [hsq]
  rw [hinner]
  push_cast
  congr 1
  · congr 1; ring
  · congr 1; ring

private lemma tendsto_charFun_chiSquared_standardized_atTop (t : ℝ) :
    Tendsto (fun k : ℝ ↦
        (1 - 2 * Complex.I * ((t : ℂ) / (√(2 * k) : ℂ))) ^ (-(k : ℂ) / 2) *
          Complex.exp (-Complex.I * (t : ℂ) * (√(k / 2) : ℂ)))
      atTop (𝓝 (Complex.exp (-(t : ℂ) ^ 2 / 2))) := by
  let z : ℝ → ℂ := fun k ↦ -2 * Complex.I * ((t : ℂ) / (√(2 * k) : ℂ))
  have hz_tend : Tendsto z atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℝ ↦ (t : ℂ) / (√(2 * k) : ℂ)) atTop (𝓝 0) := by
      have hreal : Tendsto (fun k : ℝ ↦ t / √(2 * k)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp (Filter.Tendsto.const_mul_atTop two_pos tendsto_id))
      have hcomp := (Complex.continuous_ofReal.tendsto 0).comp hreal
      refine hcomp.congr fun k ↦ ?_
      simp [Function.comp_apply]
    simpa [z] using h1.const_mul (-2 * Complex.I)
  have hlog_rem : Tendsto (fun k : ℝ ↦ (-(k : ℂ) / 2) *
      (Complex.log (1 + z k) - z k + z k ^ 2 / 2)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h_half : ∀ᶠ k : ℝ in atTop, ‖z k‖ ≤ 1 / 2 := by
      filter_upwards [hz_tend (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
      have hk' : dist (z k) 0 < 1 / 2 := hk
      rw [dist_zero_right] at hk'
      exact hk'.le
    have h_large : ∀ᶠ k : ℝ in atTop, 1 ≤ k ∧ 2 * |t| ^ 3 / ε < √(2 * k) := by
      refine (eventually_ge_atTop 1).and ?_
      exact (Real.tendsto_sqrt_atTop.comp
        (Filter.Tendsto.const_mul_atTop two_pos tendsto_id)).eventually_gt_atTop _
    filter_upwards [h_half, h_large] with k hk_half ⟨hk1, hk_gt⟩
    have hk_pos : 0 < k := zero_lt_one.trans_le hk1
    have hsqrt_pos : 0 < √(2 * k) := Real.sqrt_pos.mpr (by positivity)
    have hnorm_z : ‖z k‖ = 2 * |t| / √(2 * k) := by
      dsimp only [z]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one, norm_div,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
        Real.norm_of_nonneg hsqrt_pos.le, mul_div_assoc]
    have htaylor := Complex.norm_log_sub_logTaylor_le 2
      (hk_half.trans_lt (by norm_num : (1 / 2 : ℝ) < 1))
    have hpoly : Complex.logTaylor (2 + 1) (z k) = z k - z k ^ 2 / 2 := by
      simp [Complex.logTaylor_succ, Complex.logTaylor_zero]
      ring
    rw [hpoly, show Complex.log (1 + z k) - (z k - z k ^ 2 / 2) =
        Complex.log (1 + z k) - z k + z k ^ 2 / 2 by ring,
      show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num] at htaylor
    have hinv_le : (1 - ‖z k‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    have hrem_le : ‖Complex.log (1 + z k) - z k + z k ^ 2 / 2‖ ≤ (2 / 3 : ℝ) * ‖z k‖ ^ 3 := by
      calc ‖Complex.log (1 + z k) - z k + z k ^ 2 / 2‖
          ≤ ‖z k‖ ^ 3 * (1 - ‖z k‖)⁻¹ / 3 := htaylor
        _ ≤ ‖z k‖ ^ 3 * 2 / 3 := by gcongr
        _ = (2 / 3 : ℝ) * ‖z k‖ ^ 3 := by ring
    rw [dist_zero_right, norm_mul, norm_div, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hk_pos.le, Complex.norm_ofNat]
    have hprod_eq : k / 2 * ((2 / 3 : ℝ) * ‖z k‖ ^ 3) =
        (4 / 3 : ℝ) * |t| ^ 3 / √(2 * k) := by
      rw [hnorm_z, div_pow]
      have hcube : (√(2 * k)) ^ 3 = 2 * k * √(2 * k) := by
        calc (√(2 * k)) ^ 3 = (√(2 * k)) ^ 2 * √(2 * k) := by ring
          _ = 2 * k * √(2 * k) := by rw [Real.sq_sqrt (by positivity)]
      rw [hcube]
      field_simp [hsqrt_pos.ne', hk_pos.ne']
      ring
    have hle1 : k / 2 * ‖Complex.log (1 + z k) - z k + z k ^ 2 / 2‖ ≤
        (4 / 3 : ℝ) * |t| ^ 3 / √(2 * k) :=
      (mul_le_mul_of_nonneg_left hrem_le (by positivity)).trans_eq hprod_eq
    have hle2 : (4 / 3 : ℝ) * |t| ^ 3 / √(2 * k) ≤ 2 * |t| ^ 3 / √(2 * k) := by
      gcongr; norm_num
    have hlt3 : 2 * |t| ^ 3 / √(2 * k) < ε :=
      (div_lt_iff₀ hsqrt_pos).mpr ((div_lt_iff₀ hε).mp hk_gt |>.trans_eq (mul_comm _ _))
    exact hle1.trans_lt (hle2.trans_lt hlt3)
  have hexp_tend : Tendsto (fun k : ℝ ↦ Complex.exp
      ((-(k : ℂ) / 2) * (Complex.log (1 + z k) - z k + z k ^ 2 / 2) - (t : ℂ) ^ 2 / 2))
      atTop (𝓝 (Complex.exp (-(t : ℂ) ^ 2 / 2))) := by
    have harg : Tendsto (fun k : ℝ ↦
        (-(k : ℂ) / 2) * (Complex.log (1 + z k) - z k + z k ^ 2 / 2) - (t : ℂ) ^ 2 / 2)
        atTop (𝓝 (-(t : ℂ) ^ 2 / 2)) := by
      have hsub := hlog_rem.sub_const ((t : ℂ) ^ 2 / 2)
      rwa [show (0 : ℂ) - (t : ℂ) ^ 2 / 2 = -(t : ℂ) ^ 2 / 2 by ring] at hsub
    exact (Complex.continuous_exp.tendsto _).comp harg
  refine hexp_tend.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk_pos
  have h1z_ne : 1 + z k ≠ 0 := by
    intro h0
    have hre : (1 + z k).re = 1 := by
      have hz_eq : z k = Complex.ofReal (-2 * (t / √(2 * k))) * Complex.I := by
        dsimp only [z]; push_cast; ring
      rw [hz_eq, Complex.add_re, Complex.one_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
        add_zero]
    rw [h0, Complex.zero_re] at hre
    norm_num at hre
  have hbase : 1 - 2 * Complex.I * ((t : ℂ) / (√(2 * k) : ℂ)) = 1 + z k := by
    dsimp only [z]; ring
  rw [hbase, Complex.cpow_def_of_ne_zero h1z_ne, ← Complex.exp_add]
  congr 1
  have hz_lin : (-(k : ℂ) / 2) * z k - Complex.I * (t : ℂ) * (√(k / 2) : ℂ) = 0 := by
    dsimp only [z]
    have hsq_real : k / √(2 * k) = √(k / 2) := by
      have hdiv : √(k ^ 2) / √(2 * k) = √(k / 2) := by
        rw [← Real.sqrt_div (sq_nonneg k)]
        congr 1; field_simp
      rwa [Real.sqrt_sq hk_pos.le] at hdiv
    have hsq_c : (k : ℂ) / (√(2 * k) : ℂ) = (√(k / 2) : ℂ) := by
      exact_mod_cast hsq_real
    calc (-(k : ℂ) / 2) * (-2 * Complex.I * ((t : ℂ) / (√(2 * k) : ℂ))) -
          Complex.I * (t : ℂ) * (√(k / 2) : ℂ)
        = Complex.I * (t : ℂ) * ((k : ℂ) / (√(2 * k) : ℂ)) -
            Complex.I * (t : ℂ) * (√(k / 2) : ℂ) := by ring
      _ = 0 := by rw [hsq_c, sub_self]
  have hz_quad : (-(k : ℂ) / 2) * (z k ^ 2 / 2) = (t : ℂ) ^ 2 / 2 := by
    have hz_sq : z k ^ 2 = -2 * (t : ℂ) ^ 2 / (k : ℂ) := by
      dsimp only [z]
      have hsq_2k : ((√(2 * k) : ℂ)) ^ 2 = 2 * (k : ℂ) := by
        norm_cast; exact Real.sq_sqrt (by positivity)
      have hk_ne_c : (k : ℂ) ≠ 0 := by exact_mod_cast hk_pos.ne'
      calc (-2 * Complex.I * ((t : ℂ) / (√(2 * k) : ℂ))) ^ 2
          = 4 * Complex.I ^ 2 * (t : ℂ) ^ 2 / ((√(2 * k) : ℂ) ^ 2) := by ring
        _ = -4 * (t : ℂ) ^ 2 / (2 * (k : ℂ)) := by rw [Complex.I_sq, hsq_2k]; ring
        _ = -2 * (t : ℂ) ^ 2 / (k : ℂ) := by field_simp [hk_ne_c]; ring
    have hk_ne_c : (k : ℂ) ≠ 0 := by exact_mod_cast hk_pos.ne'
    rw [hz_sq]
    field_simp [hk_ne_c]
  calc (-(k : ℂ) / 2) * (Complex.log (1 + z k) - z k + z k ^ 2 / 2) - (t : ℂ) ^ 2 / 2
      = Complex.log (1 + z k) * (-(k : ℂ) / 2) -
          ((-(k : ℂ) / 2) * z k - Complex.I * (t : ℂ) * (√(k / 2) : ℂ)) +
          ((-(k : ℂ) / 2) * (z k ^ 2 / 2) - (t : ℂ) ^ 2 / 2) +
          (-Complex.I * (t : ℂ) * (√(k / 2) : ℂ)) := by ring
    _ = Complex.log (1 + z k) * (-(k : ℂ) / 2) + (-Complex.I * (t : ℂ) * (√(k / 2) : ℂ)) := by
          rw [hz_lin, hz_quad, sub_self, sub_zero, add_zero]

/-- **Chi-squared central limit theorem (`ProbabilityMeasure` form).** For any sequence
`k : ℕ → ℝ` with `0 < k n` for all `n` and `Tendsto k atTop atTop`, the standardized chi-squared
laws `(chiSquaredMeasure (k n)).map (fun x ↦ (x - k n) / √(2 * k n))` converge weakly in
`ProbabilityMeasure ℝ` to the standard Gaussian law `gaussianReal 0 1`. -/
theorem tendsto_chiSquaredMeasure_standardized {k : ℕ → ℝ}
    (hk_pos : ∀ n, 0 < k n) (hk_top : Tendsto k atTop atTop) :
    Tendsto
      (fun n ↦ @Measure.toProbabilityMeasure ℝ _
        ((chiSquaredMeasure (k n)).map (fun x : ℝ ↦ (x - k n) / √(2 * k n)))
        (isProbabilityMeasure_chiSquaredMeasure_standardized (hk_pos n).le))
      atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  change Tendsto (fun n ↦ charFun ((chiSquaredMeasure (k n)).map
      (fun x : ℝ ↦ (x - k n) / √(2 * k n))) t)
    atTop (𝓝 (charFun (gaussianReal 0 1) t))
  simp_rw [fun n ↦ charFun_chiSquaredMeasure_standardized (hk_pos n) t]
  have hgauss : charFun (gaussianReal 0 1) t = Complex.exp (-(t : ℂ) ^ 2 / 2) := by
    rw [charFun_gaussianReal]
    simp [neg_div]
  rw [hgauss]
  exact (tendsto_charFun_chiSquared_standardized_atTop t).comp hk_top

/-- **Chi-squared central limit theorem (`TendstoInDistribution` form).** Let `k : ℕ → ℝ` satisfy
`0 < k n` and `Tendsto k atTop atTop`. If `X n : Ω n → ℝ` has law `chiSquaredMeasure (k n)` under
`P n` for every `n`, and `Z : Ω' → ℝ` has law `gaussianReal 0 1` under `P'`, then the standardized
sequence `n ↦ (X n - k n) / √(2 * k n)` converges in distribution to `Z`. -/
theorem tendstoInDistribution_chiSquared_standardized
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ∀ n, Ω n → ℝ} {Z : Ω' → ℝ} {k : ℕ → ℝ}
    (hk_pos : ∀ n, 0 < k n) (hk_top : Tendsto k atTop atTop)
    (hX : ∀ n, HasLaw (X n) (chiSquaredMeasure (k n)) (P n))
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (fun n ω ↦ (X n ω - k n) / √(2 * k n)) atTop Z P P' where
  forall_aemeasurable n := ((hX n).aemeasurable.sub_const (k n)).div_const _
  aemeasurable_limit := hZ.aemeasurable
  tendsto := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro t
    have hmap_seq : ∀ n, (P n).map (fun ω ↦ (X n ω - k n) / √(2 * k n)) =
        (chiSquaredMeasure (k n)).map (fun x : ℝ ↦ (x - k n) / √(2 * k n)) := fun n ↦ by
      change (P n).map ((fun x : ℝ ↦ (x - k n) / √(2 * k n)) ∘ X n) = _
      rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hX n).aemeasurable, (hX n).map_eq]
    change Tendsto
      (fun n ↦ charFun ((P n).map (fun ω ↦ (X n ω - k n) / √(2 * k n))) t)
      atTop (𝓝 (charFun (P'.map Z) t))
    simp_rw [hmap_seq, hZ.map_eq, fun n ↦ charFun_chiSquaredMeasure_standardized (hk_pos n) t]
    have hgauss : charFun (gaussianReal 0 1) t = Complex.exp (-(t : ℂ) ^ 2 / 2) := by
      rw [charFun_gaussianReal]
      simp [neg_div]
    rw [hgauss]
    exact (tendsto_charFun_chiSquared_standardized_atTop t).comp hk_top

end CentralLimitTheorem

/-! ### 2. Cramér–Chernoff upper and lower tail bounds -/

section ChernoffTails

/-- **Chi-squared Cramér–Chernoff closed upper tail bound.** For `k > 0` and `ε > 0`,
`(chiSquaredMeasure k).real (Ici ((1 + ε) * k)) ≤ exp (-k * (ε - log (1 + ε)) / 2)`. -/
theorem measureReal_chiSquaredMeasure_Ici_le_exp {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε) :
    (chiSquaredMeasure k).real (Ici ((1 + ε) * k)) ≤
      Real.exp (-k * (ε - Real.log (1 + ε)) / 2) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure k) := isProbabilityMeasure_chiSquaredMeasure hk.le
  have h1ε : 0 < 1 + ε := by linarith
  let t : ℝ := ε / (2 * (1 + ε))
  have ht_nn : 0 ≤ t := by dsimp only [t]; positivity
  have ht_lt : t < 2⁻¹ := by
    dsimp only [t]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hint : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (chiSquaredMeasure k) := by
    have hmem : t ∈ integrableExpSet id (chiSquaredMeasure k) := by
      rw [integrableExpSet_id_chiSquaredMeasure hk, Set.mem_Iio, one_div]
      exact ht_lt
    simpa only [integrableExpSet, Set.mem_ofPred_eq, id_eq] using hmem
  have hch := measure_ge_le_exp_mul_mgf (X := id) (μ := chiSquaredMeasure k)
    ((1 + ε) * k) ht_nn hint
  rw [mgf_id_chiSquaredMeasure hk.le ht_lt] at hch
  have h1_sub : 1 - 2 * t = (1 + ε)⁻¹ := by
    dsimp only [t]; field_simp [h1ε.ne']; ring
  have hrpow : (1 - 2 * t) ^ (-(k / 2)) = Real.exp (k / 2 * Real.log (1 + ε)) := by
    rw [h1_sub, Real.rpow_def_of_pos (inv_pos.mpr h1ε), Real.log_inv]
    congr 1; ring
  have hexp_eq : Real.exp (-t * ((1 + ε) * k)) * (1 - 2 * t) ^ (-(k / 2)) =
      Real.exp (-k * (ε - Real.log (1 + ε)) / 2) := by
    rw [hrpow, ← Real.exp_add]
    congr 1; dsimp only [t]; field_simp [h1ε.ne']; ring
  simpa only [Set.Ici, id_eq, hexp_eq] using hch

/-- **Chi-squared Cramér–Chernoff strict upper tail bound.** For `k > 0` and `ε > 0`,
`(chiSquaredMeasure k).real (Ioi ((1 + ε) * k)) ≤ exp (-k * (ε - log (1 + ε)) / 2)`. -/
theorem measureReal_chiSquaredMeasure_Ioi_le_exp {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε) :
    (chiSquaredMeasure k).real (Ioi ((1 + ε) * k)) ≤
      Real.exp (-k * (ε - Real.log (1 + ε)) / 2) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure k) := isProbabilityMeasure_chiSquaredMeasure hk.le
  exact (measureReal_mono Ioi_subset_Ici_self).trans
    (measureReal_chiSquaredMeasure_Ici_le_exp hk hε)

/-- **Chi-squared Cramér–Chernoff closed lower tail bound.** For `k > 0` and `0 < ε < 1`,
`(chiSquaredMeasure k).real (Iic ((1 - ε) * k)) ≤ exp (-k * (-ε - log (1 - ε)) / 2)`. -/
theorem measureReal_chiSquaredMeasure_Iic_le_exp {k ε : ℝ}
    (hk : 0 < k) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    (chiSquaredMeasure k).real (Iic ((1 - ε) * k)) ≤
      Real.exp (-k * (-ε - Real.log (1 - ε)) / 2) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure k) := isProbabilityMeasure_chiSquaredMeasure hk.le
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε₁
  let t : ℝ := -ε / (2 * (1 - ε))
  have ht_np : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε₀.le) (by positivity)
  have ht_lt : t < 2⁻¹ := ht_np.trans_lt (by norm_num)
  have hint : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (chiSquaredMeasure k) := by
    have hmem : t ∈ integrableExpSet id (chiSquaredMeasure k) := by
      rw [integrableExpSet_id_chiSquaredMeasure hk, Set.mem_Iio, one_div]
      exact ht_lt
    simpa only [integrableExpSet, Set.mem_ofPred_eq, id_eq] using hmem
  have hch := measure_le_le_exp_mul_mgf (X := id) (μ := chiSquaredMeasure k)
    ((1 - ε) * k) ht_np hint
  rw [mgf_id_chiSquaredMeasure hk.le ht_lt] at hch
  have h1_sub : 1 - 2 * t = (1 - ε)⁻¹ := by
    dsimp only [t]; field_simp [h1ε.ne']; ring
  have hrpow : (1 - 2 * t) ^ (-(k / 2)) = Real.exp (k / 2 * Real.log (1 - ε)) := by
    rw [h1_sub, Real.rpow_def_of_pos (inv_pos.mpr h1ε), Real.log_inv]
    congr 1; ring
  have hexp_eq : Real.exp (-t * ((1 - ε) * k)) * (1 - 2 * t) ^ (-(k / 2)) =
      Real.exp (-k * (-ε - Real.log (1 - ε)) / 2) := by
    rw [hrpow, ← Real.exp_add]
    congr 1; dsimp only [t]; field_simp [h1ε.ne']; ring
  simpa only [Set.Iic, id_eq, hexp_eq] using hch

/-- **Chi-squared Cramér–Chernoff strict lower tail bound.** For `k > 0` and `0 < ε < 1`,
`(chiSquaredMeasure k).real (Iio ((1 - ε) * k)) ≤ exp (-k * (-ε - log (1 - ε)) / 2)`. -/
theorem measureReal_chiSquaredMeasure_Iio_le_exp {k ε : ℝ}
    (hk : 0 < k) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    (chiSquaredMeasure k).real (Iio ((1 - ε) * k)) ≤
      Real.exp (-k * (-ε - Real.log (1 - ε)) / 2) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure k) := isProbabilityMeasure_chiSquaredMeasure hk.le
  exact (measureReal_mono Iio_subset_Iic_self).trans
    (measureReal_chiSquaredMeasure_Iic_le_exp hk hε₀ hε₁)

/-- **Closed upper tail bound for a squared standard Gaussian at rate `1 / 4`.** For every
`t : ℝ`, `(gaussianReal 0 1).real {x | t ≤ x ^ 2} ≤ √2 * exp (-t / 4)`. -/
theorem measureReal_gaussianReal_sq_Ici_le_exp (t : ℝ) :
    (gaussianReal 0 1).real {x : ℝ | t ≤ x ^ 2} ≤ √2 * Real.exp (-t / 4) := by
  have hprob : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hmap : (gaussianReal 0 1).real {x : ℝ | t ≤ x ^ 2} =
      (chiSquaredMeasure 1).real (Ici t) := by
    rw [← gaussianReal_map_sq,
      map_measureReal_apply (f := fun x : ℝ ↦ x ^ 2) (by fun_prop) measurableSet_Ici]
    rfl
  rw [hmap]
  have hint : Integrable (fun y : ℝ ↦ Real.exp ((1 / 4 : ℝ) * y)) (chiSquaredMeasure 1) := by
    have hmem : (1 / 4 : ℝ) ∈ integrableExpSet id (chiSquaredMeasure 1) := by
      rw [integrableExpSet_id_chiSquaredMeasure zero_lt_one]
      norm_num
    simpa only [integrableExpSet, Set.mem_ofPred_eq, id_eq] using hmem
  have hch := measure_ge_le_exp_mul_mgf (X := id) (μ := chiSquaredMeasure 1)
    t (by norm_num : (0 : ℝ) ≤ 1 / 4) hint
  rw [mgf_id_chiSquaredMeasure zero_le_one (by norm_num : (1 / 4 : ℝ) < 2⁻¹)] at hch
  have hsqrt2 : (1 - 2 * (1 / 4 : ℝ)) ^ (-(1 / 2 : ℝ)) = √2 := by
    rw [show (1 : ℝ) - 2 * (1 / 4 : ℝ) = 2⁻¹ by norm_num,
      Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le, inv_inv, ← Real.sqrt_eq_rpow]
  have hrhs : Real.exp (-(1 / 4 : ℝ) * t) * (1 - 2 * (1 / 4 : ℝ)) ^ (-(1 / 2 : ℝ)) =
      √2 * Real.exp (-t / 4) := by
    rw [hsqrt2, mul_comm]
    congr 2; ring
  simpa only [Set.Ici, id_eq, hrhs] using hch

/-- **Strict upper tail bound for a squared standard Gaussian at rate `1 / 4`.** For every
`t : ℝ`, `(gaussianReal 0 1).real {x | t < x ^ 2} ≤ √2 * exp (-t / 4)`. -/
theorem measureReal_gaussianReal_sq_Ioi_le_exp (t : ℝ) :
    (gaussianReal 0 1).real {x : ℝ | t < x ^ 2} ≤ √2 * Real.exp (-t / 4) := by
  have hsub : {x : ℝ | t < x ^ 2} ⊆ {x : ℝ | t ≤ x ^ 2} := fun _ (hx : t < _ ^ 2) ↦ hx.le
  exact (measureReal_mono hsub).trans (measureReal_gaussianReal_sq_Ici_le_exp t)

end ChernoffTails

/-! ### 3. Uniform standardized `Lᵖ` moment bounds for `chiSquaredMeasure` -/

section StandardizedMoments

private lemma neg_log_one_sub_sub_le_quad {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1 / 2) :
    -Real.log (1 - u) - u ≤ u ^ 2 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2 + Real.log (1 - x) + x
  have hderiv : ∀ x ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt f (x * (1 - 2 * x) / (1 - x)) x :=
    fun x hx ↦ by
      have hx1 : 0 < 1 - x := by linarith [hx.2]
      have hd1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
        simpa using (hasDerivAt_id' x).const_sub 1
      exact ((((hasDerivAt_id' x).pow 2).add (hd1.log hx1.ne')).add
        (hasDerivAt_id' x)).congr_deriv (by field_simp [hx1.ne']; ring)
  have hle : f 0 ≤ f u := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 2))
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ by
      have hx' := interior_subset hx
      exact div_nonneg (mul_nonneg hx'.1 (by linarith [hx'.2])) (by linarith [hx'.2]))
    (left_mem_Icc.mpr (by norm_num)) ⟨hu₀, hu₁⟩ hu₀
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at hle
  dsimp only [f] at hle
  linarith

private lemma neg_log_one_add_add_le_half_sq {u : ℝ} (hu : 0 ≤ u) :
    -Real.log (1 + u) + u ≤ u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x ↦ x ^ 2 / 2 + Real.log (1 + x) - x
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt g (x ^ 2 / (1 + x)) x := fun x hx ↦ by
    have hx1 : 0 < 1 + x := by linarith [show 0 ≤ x from hx]
    exact ((((hasDerivAt_id' x).pow 2).div_const 2).add
      (((hasDerivAt_id' x).const_add 1).log hx1.ne') |>.sub
      (hasDerivAt_id' x)).congr_deriv (by field_simp [hx1.ne']; ring)
  have hle : g 0 ≤ g u := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ by have hx' : 0 ≤ x := interior_subset hx; positivity)
    (Set.mem_Ici.mpr le_rfl) hu hu
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hle
  dsimp only [g] at hle
  linarith

/-- **Uniform sub-exponential MGF bound for standardized chi-squared laws.** For every `k ≥ 1` and
every `s ∈ ℝ` with `|s| ≤ 1 / 4`, `x ↦ exp (s * ((x - k) / √(2 * k)))` is integrable under
`chiSquaredMeasure k` and its integral is at most `exp (2 * s ^ 2)`. -/
theorem mgf_standardized_chiSquaredMeasure_le {k s : ℝ} (hk : 1 ≤ k) (hs : |s| ≤ 1 / 4) :
    Integrable (fun x : ℝ ↦ Real.exp (s * ((x - k) / √(2 * k)))) (chiSquaredMeasure k) ∧
      (∫ x : ℝ, Real.exp (s * ((x - k) / √(2 * k))) ∂chiSquaredMeasure k) ≤
        Real.exp (2 * s ^ 2) := by
  have hk_pos : 0 < k := zero_lt_one.trans_le hk
  have hsqrt_ge : √2 ≤ √(2 * k) := Real.sqrt_le_sqrt (by linarith)
  have hsqrt2_gt : (1 : ℝ) < √2 := by
    rw [Real.lt_sqrt zero_le_one]; norm_num
  have hsqrt_pos : 0 < √(2 * k) := by linarith
  let r : ℝ := s / √(2 * k)
  have hr_abs : 2 * |r| ≤ 1 / 2 := by
    dsimp only [r]
    rw [abs_div, abs_of_pos hsqrt_pos]
    have h1 : 2 * (|s| / √(2 * k)) ≤ 2 * ((1 / 4 : ℝ) / 1) := by
      gcongr
      linarith
    linarith
  have hr_lt : r < 2⁻¹ := by
    have hle := le_abs_self r
    linarith
  have hint_id : Integrable (fun x : ℝ ↦ Real.exp (r * x)) (chiSquaredMeasure k) := by
    have hmem : r ∈ integrableExpSet id (chiSquaredMeasure k) := by
      rw [integrableExpSet_id_chiSquaredMeasure hk_pos, Set.mem_Iio, one_div]
      exact hr_lt
    simpa only [integrableExpSet, Set.mem_ofPred_eq, id_eq] using hmem
  have hfun_eq : (fun x : ℝ ↦ Real.exp (s * ((x - k) / √(2 * k)))) =
      fun x : ℝ ↦ Real.exp (-(r * k)) * Real.exp (r * x) := by
    funext x
    rw [← Real.exp_add]
    congr 1; dsimp only [r]; ring
  have hint : Integrable (fun x : ℝ ↦ Real.exp (s * ((x - k) / √(2 * k))))
      (chiSquaredMeasure k) := by
    rw [hfun_eq]; exact hint_id.const_mul _
  refine ⟨hint, ?_⟩
  have hm : (∫ x : ℝ, Real.exp (s * ((x - k) / √(2 * k))) ∂chiSquaredMeasure k) =
      Real.exp ((k / 2) * (-Real.log (1 - 2 * r) - 2 * r)) := by
    rw [hfun_eq, integral_const_mul]
    change Real.exp (-(r * k)) * mgf id (chiSquaredMeasure k) r = _
    rw [mgf_id_chiSquaredMeasure hk_pos.le hr_lt,
      Real.rpow_def_of_pos (by linarith : 0 < 1 - 2 * r), ← Real.exp_add]
    congr 1; ring
  rw [hm]
  refine Real.exp_le_exp.mpr ?_
  have hr_sq : 4 * r ^ 2 = 2 * s ^ 2 / k := by
    dsimp only [r]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hk_pos.ne']; ring
  rcases le_total 0 r with hr_nn | hr_np
  · have hquad := neg_log_one_sub_sub_le_quad (u := 2 * r) (by positivity)
      (by rwa [abs_of_nonneg hr_nn] at hr_abs)
    calc (k / 2) * (-Real.log (1 - 2 * r) - 2 * r)
        ≤ (k / 2) * (2 * r) ^ 2 := mul_le_mul_of_nonneg_left hquad (by positivity)
      _ = (k / 2) * (4 * r ^ 2) := by ring
      _ = s ^ 2 := by rw [hr_sq]; field_simp [hk_pos.ne']
      _ ≤ 2 * s ^ 2 := by nlinarith [sq_nonneg s]
  · have hquad := neg_log_one_add_add_le_half_sq (u := -2 * r) (by linarith)
    have hrew : -Real.log (1 - 2 * r) - 2 * r = -Real.log (1 + (-2 * r)) + (-2 * r) := by
      rw [show 1 - 2 * r = 1 + (-2 * r) by ring]; ring
    calc (k / 2) * (-Real.log (1 - 2 * r) - 2 * r)
        = (k / 2) * (-Real.log (1 + (-2 * r)) + (-2 * r)) := by rw [hrew]
      _ ≤ (k / 2) * ((-2 * r) ^ 2 / 2) := mul_le_mul_of_nonneg_left hquad (by positivity)
      _ = (k / 4) * (4 * r ^ 2) := by ring
      _ = s ^ 2 / 2 := by rw [hr_sq]; field_simp [hk_pos.ne']; ring
      _ ≤ 2 * s ^ 2 := by nlinarith [sq_nonneg s]

/-- **Uniform `exp(|Z_k| / 4)` bound for standardized chi-squared laws.** For every `k ≥ 1`,
`x ↦ exp (|(x - k) / √(2 * k)| / 4)` is integrable under `chiSquaredMeasure k` and its expectation
is at most `2 * exp (1 / 8)`. -/
theorem integral_exp_abs_div_four_standardized_chiSquared_le {k : ℝ} (hk : 1 ≤ k) :
    Integrable (fun x : ℝ ↦ Real.exp (|(x - k) / √(2 * k)| / 4)) (chiSquaredMeasure k) ∧
      (∫ x : ℝ, Real.exp (|(x - k) / √(2 * k)| / 4) ∂chiSquaredMeasure k) ≤
        2 * Real.exp (1 / 8) := by
  obtain ⟨hint_pos, hle_pos⟩ := mgf_standardized_chiSquaredMeasure_le hk
    (s := 1 / 4) (by norm_num)
  obtain ⟨hint_neg, hle_neg⟩ := mgf_standardized_chiSquaredMeasure_le hk
    (s := -(1 / 4)) (by norm_num)
  let Z : ℝ → ℝ := fun x ↦ (x - k) / √(2 * k)
  have hp : ∀ x : ℝ, Real.exp (|Z x| / 4) ≤
      Real.exp ((1 / 4 : ℝ) * Z x) + Real.exp (-(1 / 4 : ℝ) * Z x) := fun x ↦ by
    rcases le_total 0 (Z x) with hz | hz
    · have heq : |Z x| / 4 = (1 / 4 : ℝ) * Z x := by rw [abs_of_nonneg hz]; ring
      rw [heq]; linarith [Real.exp_pos (-(1 / 4 : ℝ) * Z x)]
    · have heq : |Z x| / 4 = -(1 / 4 : ℝ) * Z x := by rw [abs_of_nonpos hz]; ring
      rw [heq]; linarith [Real.exp_pos ((1 / 4 : ℝ) * Z x)]
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (|Z x| / 4)) (chiSquaredMeasure k) := by
    dsimp only [Z]; fun_prop
  have hint_sum : Integrable
      (fun x : ℝ ↦ Real.exp ((1 / 4 : ℝ) * Z x) + Real.exp (-(1 / 4 : ℝ) * Z x))
      (chiSquaredMeasure k) := hint_pos.add hint_neg
  have hint_abs : Integrable (fun x : ℝ ↦ Real.exp (|Z x| / 4)) (chiSquaredMeasure k) :=
    hint_sum.mono' hmeas (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hp x)
  refine ⟨hint_abs, ?_⟩
  calc (∫ x : ℝ, Real.exp (|Z x| / 4) ∂chiSquaredMeasure k)
      ≤ ∫ x : ℝ, (Real.exp ((1 / 4 : ℝ) * Z x) + Real.exp (-(1 / 4 : ℝ) * Z x))
          ∂chiSquaredMeasure k := integral_mono hint_abs hint_sum hp
    _ = (∫ x : ℝ, Real.exp ((1 / 4 : ℝ) * Z x) ∂chiSquaredMeasure k) +
          (∫ x : ℝ, Real.exp (-(1 / 4 : ℝ) * Z x) ∂chiSquaredMeasure k) :=
        integral_add hint_pos hint_neg
    _ ≤ Real.exp (2 * (1 / 4 : ℝ) ^ 2) + Real.exp (2 * (-(1 / 4 : ℝ)) ^ 2) :=
        add_le_add hle_pos hle_neg
    _ = 2 * Real.exp (1 / 8) := by norm_num; ring

/-- **Uniform standardized `Lᵖ` moment bound for `chiSquaredMeasure`.** For every natural exponent
`p : ℕ`, there exists a constant `C > 0` independent of `k` such that for every `k ≥ 1`,
`∫ x, |(x - k) / √(2 * k)| ^ p ∂(chiSquaredMeasure k) ≤ C`. -/
theorem exists_chiSquared_standardized_moment_bound (p : ℕ) :
    ∃ C > 0, ∀ k : ℝ, 1 ≤ k →
      ∫ x, |(x - k) / √(2 * k)| ^ p ∂(chiSquaredMeasure k) ≤ C := by
  let C : ℝ := 2 * (4 : ℝ) ^ p * (Nat.factorial p : ℝ) * Real.exp (1 / 8)
  have hC_pos : 0 < C := by
    dsimp only [C]
    exact mul_pos (mul_pos (mul_pos two_pos (by positivity))
      (Nat.cast_pos.mpr (Nat.factorial_pos p))) (Real.exp_pos _)
  refine ⟨C, hC_pos, fun k hk ↦ ?_⟩
  obtain ⟨hint_exp, hle_exp⟩ := integral_exp_abs_div_four_standardized_chiSquared_le hk
  let Z : ℝ → ℝ := fun x ↦ (x - k) / √(2 * k)
  have hpt : ∀ x : ℝ, |Z x| ^ p ≤ (4 : ℝ) ^ p * (Nat.factorial p : ℝ) * Real.exp (|Z x| / 4) :=
    fun x ↦ by
      have hnn : 0 ≤ |Z x| / 4 := div_nonneg (abs_nonneg _) (by norm_num)
      have hterm : (|Z x| / 4) ^ p / (Nat.factorial p : ℝ) ≤ Real.exp (|Z x| / 4) := by
        have hsum := Real.sum_le_exp_of_nonneg hnn (p + 1)
        have hmem : (|Z x| / 4) ^ p / (Nat.factorial p : ℝ) ≤
            ∑ i ∈ Finset.range (p + 1), (|Z x| / 4) ^ i / (Nat.factorial i : ℝ) :=
          Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg hnn i) (Nat.cast_nonneg _))
            (Finset.mem_range.mpr (Nat.lt_succ_self p))
        exact hmem.trans hsum
      have hfac_pos : (0 : ℝ) < (Nat.factorial p : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
      have hmul := mul_le_mul_of_nonneg_left hterm
        (by positivity : 0 ≤ (4 : ℝ) ^ p * (Nat.factorial p : ℝ))
      have hlhs : (4 : ℝ) ^ p * (Nat.factorial p : ℝ) *
          ((|Z x| / 4) ^ p / (Nat.factorial p : ℝ)) = |Z x| ^ p := by
        rw [div_pow]; field_simp [hfac_pos.ne']
      rwa [hlhs] at hmul
  have hmeas_pow : AEStronglyMeasurable (fun x : ℝ ↦ |Z x| ^ p) (chiSquaredMeasure k) := by
    dsimp only [Z]; fun_prop
  have hint_rhs : Integrable
      (fun x : ℝ ↦ (4 : ℝ) ^ p * (Nat.factorial p : ℝ) * Real.exp (|Z x| / 4))
      (chiSquaredMeasure k) := hint_exp.const_mul _
  have hint_pow : Integrable (fun x : ℝ ↦ |Z x| ^ p) (chiSquaredMeasure k) :=
    hint_rhs.mono' hmeas_pow (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) p)]; exact hpt x)
  calc (∫ x : ℝ, |Z x| ^ p ∂chiSquaredMeasure k)
      ≤ ∫ x : ℝ, (4 : ℝ) ^ p * (Nat.factorial p : ℝ) * Real.exp (|Z x| / 4)
          ∂chiSquaredMeasure k := integral_mono hint_pow hint_rhs hpt
    _ = (4 : ℝ) ^ p * (Nat.factorial p : ℝ) *
          ∫ x : ℝ, Real.exp (|Z x| / 4) ∂chiSquaredMeasure k := integral_const_mul _ _
    _ ≤ (4 : ℝ) ^ p * (Nat.factorial p : ℝ) * (2 * Real.exp (1 / 8)) :=
        mul_le_mul_of_nonneg_left hle_exp (by positivity)
    _ = C := by dsimp only [C]; ring

end StandardizedMoments

/-! ### 4. Nontrivial witness and hypothesis-sharpness counterexample -/

section Witnesses

/-- **Nontrivial witness on `ℝ`.** Along `k n = n + 1`, the standardized chi-squared laws on the
`[Nontrivial]` carrier `ℝ` converge weakly to `gaussianReal 0 1`, satisfy Cramér–Chernoff upper
tail bounds at `ε = 1 / 2`, and have uniformly bounded standardized fourth moments. -/
theorem exists_nontrivial_chiSquared_clt_and_moment_bound :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : MeasurableSpace E) (_ : BorelSpace E)
      (_ : Nontrivial E) (μs : ℕ → ProbabilityMeasure E) (ν : ProbabilityMeasure E) (C : ℝ),
      Tendsto μs atTop (𝓝 ν) ∧ 0 < C ∧
      (∀ n : ℕ, (chiSquaredMeasure ((n : ℝ) + 1)).real (Ioi ((3 / 2 : ℝ) * ((n : ℝ) + 1))) ≤
        Real.exp (-((n : ℝ) + 1) * ((1 / 2 : ℝ) - Real.log (3 / 2)) / 2)) ∧
      (∀ n : ℕ, ∫ x, |(x - ((n : ℝ) + 1)) / √(2 * ((n : ℝ) + 1))| ^ 4
        ∂(chiSquaredMeasure ((n : ℝ) + 1)) ≤ C) := by
  let k : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hk_pos : ∀ n, 0 < k n := fun n ↦ by dsimp only [k]; positivity
  have hk_top : Tendsto k atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  obtain ⟨C, hC_pos, hC⟩ := exists_chiSquared_standardized_moment_bound 4
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    fun n ↦ @Measure.toProbabilityMeasure ℝ _
      ((chiSquaredMeasure (k n)).map (fun x : ℝ ↦ (x - k n) / √(2 * k n)))
      (isProbabilityMeasure_chiSquaredMeasure_standardized (hk_pos n).le),
    (gaussianReal 0 1).toProbabilityMeasure, C,
    tendsto_chiSquaredMeasure_standardized hk_pos hk_top, hC_pos,
    fun n ↦ ?_, fun n ↦ hC (k n) (by dsimp only [k]; linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have htail := measureReal_chiSquaredMeasure_Ioi_le_exp (hk_pos n) (by norm_num : (0 : ℝ) < 1 / 2)
  dsimp only [k] at htail
  rwa [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at htail

/-- **Sharpness of `Tendsto k atTop atTop` in the chi-squared CLT.** For the bounded constant
sequence `k n = 2`, the standardized law `(chiSquaredMeasure 2).map (fun x ↦ (x - 2) / √(2 * 2))`
does *not* converge weakly to `gaussianReal 0 1`, because `exp x` fails to be integrable under the
standardized `χ²(2)` law whereas `gaussianReal 0 1` has finite exponential moments at all rates. -/
theorem not_tendsto_chiSquaredMeasure_standardized_const :
    let μ₂ : ProbabilityMeasure ℝ := @Measure.toProbabilityMeasure ℝ _
      ((chiSquaredMeasure 2).map (fun x : ℝ ↦ (x - 2) / √(2 * 2)))
      (isProbabilityMeasure_chiSquaredMeasure_standardized (by norm_num))
    ¬ Tendsto (fun _ : ℕ ↦ μ₂) atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure) := by
  intro μ₂ htend
  have h_eq : μ₂ = (gaussianReal 0 1).toProbabilityMeasure :=
    tendsto_nhds_unique tendsto_const_nhds htend
  have h_meas_eq : (μ₂ : Measure ℝ) = gaussianReal 0 1 :=
    congrArg Subtype.val h_eq
  have hint_gauss : Integrable (fun y : ℝ ↦ Real.exp (1 * y)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal 1
  rw [← h_meas_eq] at hint_gauss
  change Integrable (fun y : ℝ ↦ Real.exp (1 * y))
    ((chiSquaredMeasure 2).map (fun x : ℝ ↦ (x - 2) / √(2 * 2))) at hint_gauss
  rw [integrable_map_measure (by fun_prop) (by fun_prop)] at hint_gauss
  have hsqrt4 : √((2 : ℝ) * 2) = 2 := by
    rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
  have hint_half : Integrable (fun x : ℝ ↦ Real.exp ((1 / 2 : ℝ) * x)) (chiSquaredMeasure 2) := by
    have hmul : (fun x : ℝ ↦ Real.exp ((1 / 2 : ℝ) * x)) =
        fun x : ℝ ↦ Real.exp 1 * ((fun y : ℝ ↦ Real.exp (1 * y)) ∘
          fun x : ℝ ↦ (x - 2) / √(2 * 2)) x := by
      funext x
      simp only [Function.comp_apply, hsqrt4, ← Real.exp_add]
      congr 1; ring
    rw [hmul]
    exact hint_gauss.const_mul _
  have hmem : (1 / 2 : ℝ) ∈ integrableExpSet id (chiSquaredMeasure 2) := by
    simpa only [integrableExpSet, Set.mem_ofPred_eq, id_eq] using hint_half
  rw [integrableExpSet_id_chiSquaredMeasure two_pos, Set.mem_Iio] at hmem
  linarith

end Witnesses

end ProbabilityTheory

end

module

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Derivatives of the Beta and Digamma Functions and Logarithmic Beta Integrals

This module develops the real-variable differential calculus of Euler's beta function
`ProbabilityTheory.beta` and the real digamma function `Real.digamma`, together with the
associated logarithmic beta integrals and integration-by-parts identity on `[0, 1]`:

1. **Beta step recurrences and parameter derivatives**: diagonal step formula
   `ProbabilityTheory.beta_add_one_self`,
   together with exact derivatives of `t ↦ beta t y`, `t ↦ Real.log (beta t y)`, `t ↦ beta t t`,
   and `t ↦ Real.log (beta t t)` on `(0, ∞)`.
2. **Real digamma duplication, derivative, and logarithmic increments**: the real duplication
   formula `Real.digamma_two_mul_of_pos`, the derivative
   `HasDerivAt Real.digamma (polygamma 1 x) x`, the strict trigamma lower bound
   `1 / x < Real.polygamma 1 x` via telescoping series comparison, and the strict increment bound
   `Real.log ((x + y) / x) < Real.digamma (x + y) - Real.digamma x`.
3. **Logarithmic beta integrals and integration by parts**: interval integrability of the
   logarithmic beta kernels on `[0, 1]`, their exact evaluation in terms of `ProbabilityTheory.beta`
   and `Real.digamma` via differentiation under the integral sign, and the integration-by-parts
   identity `MeasureTheory.integral_beta_log_ibp` valid for `0 < α` and `-1 < β`.

## Main declarations

* `ProbabilityTheory.beta_add_one_self`: diagonal unit-step recurrence for Euler's beta function.
* `ProbabilityTheory.hasDerivAt_beta_left`, `ProbabilityTheory.hasDerivAt_log_beta_left`,
  `ProbabilityTheory.hasDerivAt_beta_self_two_mul`, `ProbabilityTheory.hasDerivAt_beta_self`,
  `ProbabilityTheory.hasDerivAt_log_beta_self`: derivatives of `beta` and `Real.log ∘ beta`.
* `Real.digamma_two_mul_of_pos`, `Real.hasDerivAt_digamma_of_pos`,
  `Real.one_div_lt_polygamma_one`, `Real.log_add_div_lt_digamma_sub`: real digamma duplication,
  derivative, trigamma lower bound, and logarithmic increment inequality.
* `MeasureTheory.intervalIntegrable_rpow_mul_one_sub_rpow_mul_log_general`,
  `MeasureTheory.intervalIntegrable_rpow_mul_one_sub_rpow_mul_log`,
  `MeasureTheory.intervalIntegrable_rpow_mul_one_sub_rpow_mul_log_one_sub`,
  `MeasureTheory.intervalIntegrable_rpow_mul_rpow_sub_one_mul_log`: interval integrability of
  logarithmic beta kernels on `[0, 1]`.
* `MeasureTheory.integral_rpow_mul_one_sub_rpow_mul_log`,
  `MeasureTheory.integral_rpow_mul_one_sub_rpow_mul_log_one_sub`,
  `MeasureTheory.integral_beta_log_ibp`: exact logarithmic beta integrals and integration by parts.

## References

* Jean-Marcel T. Dje, Eyram A. K. Schwinger, Benoit F. Sehba, *Some inequalities for the beta
  function and its ratios*, arXiv:2508.02327 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Real

/-! ### Real digamma duplication, derivative, and logarithmic increments -/

/-- Legendre duplication formula for `Real.digamma` on `(0, ∞)`:
`digamma (2 * x) = (1 / 2) * (digamma x + digamma (x + 1 / 2)) + log 2`. -/
theorem digamma_two_mul_of_pos {x : ℝ} (hx : 0 < x) :
    digamma (2 * x) = (1 / 2) * (digamma x + digamma (x + 1 / 2)) + log 2 := by
  have hs : ∀ m : ℕ, 2 * (x : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      Complex.natCast_re] at hre
    norm_num at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hc := Complex.digamma_two_mul hs
  have hlog : (Real.log 2 : ℂ) = Complex.log 2 := by simp
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat, ← Complex.digamma_ofReal, hlog]
  exact hc

/-- At every `x > 0`, `Real.digamma` has derivative `Real.polygamma 1 x`. -/
theorem hasDerivAt_digamma_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt digamma (polygamma 1 x) x := by
  have hdiff : DifferentiableAt ℝ (polygamma 0) x :=
    ((contDiffOn_polygamma_Ioi 0).differentiableOn (by simp) x hx).differentiableAt
      (isOpen_Ioi.mem_nhds hx)
  rw [show polygamma 0 = digamma from funext polygamma_zero] at hdiff
  simpa [← polygamma_one x] using hdiff.hasDerivAt

/-- Strict lower bound `1 / x < Real.polygamma 1 x` for `x > 0`, obtained by comparing the
telescoping series `∑ 1 / ((x + k) * (x + k + 1)) = 1 / x` against the Hurwitz series for
trigamma. -/
theorem one_div_lt_polygamma_one {x : ℝ} (hx : 0 < x) : 1 / x < polygamma 1 x := by
  have htel : HasSum (fun k : ℕ ↦ 1 / ((x + k) * (x + k + 1))) (1 / x) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ ?_) _).2 ?_
    · have hxk : 0 < x + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
      positivity
    · have hsum_eq : ∀ N : ℕ,
          ∑ k ∈ Finset.range N, 1 / ((x + k) * (x + k + 1)) = 1 / x - 1 / (x + N) := fun N ↦ by
        have hpart : ∀ k : ℕ, 1 / ((x + k) * (x + k + 1)) =
            1 / (x + k) - 1 / (x + ((k + 1 : ℕ) : ℝ)) := fun k ↦ by
          have hk0 : x + k ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have hk1 : x + k + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          push_cast
          field_simp [hk0, hk1]
          ring
        simp_rw [hpart]
        rw [Finset.sum_range_sub' (fun k : ℕ ↦ 1 / (x + k)) N, Nat.cast_zero, add_zero]
      simp_rw [hsum_eq]
      have hadd : Tendsto (fun N : ℕ ↦ x + (N : ℝ)) atTop atTop :=
        tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
      have hinv : Tendsto (fun N : ℕ ↦ 1 / (x + (N : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hadd
      simpa using tendsto_const_nhds.sub hinv
  have htri : HasSum (fun k : ℕ ↦ 1 / (x + k) ^ 2) (polygamma 1 x) := by
    simpa using hasSum_polygamma_of_pos (le_refl 1) hx
  have hlt : ∀ k : ℕ, 1 / ((x + k) * (x + k + 1)) < 1 / (x + k) ^ 2 := fun k ↦ by
    have hxk : 0 < x + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hsq : (x + (k : ℝ)) ^ 2 < (x + (k : ℝ)) * (x + (k : ℝ) + 1) := by nlinarith
    gcongr
  exact hasSum_lt (i := 0) (fun k ↦ (hlt k).le) (hlt 0) htel htri

/-- Strict logarithmic increment bound `log ((x + y) / x) < digamma (x + y) - digamma x` for
`x > 0` and `y > 0`. -/
theorem log_add_div_lt_digamma_sub {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log ((x + y) / x) < digamma (x + y) - digamma x := by
  have hxy : x < x + y := by linarith
  have hcont_inv : ContinuousOn (fun t : ℝ ↦ 1 / t) (Icc x (x + y)) :=
    continuousOn_const.div continuousOn_id fun t ht ↦ (lt_of_lt_of_le hx ht.1).ne'
  have hcont_tri : ContinuousOn (polygamma 1) (Icc x (x + y)) :=
    (contDiffOn_polygamma_Ioi 1).continuousOn.mono fun t ht ↦ lt_of_lt_of_le hx ht.1
  have hint_lt : (∫ t in x..(x + y), 1 / t) < ∫ t in x..(x + y), polygamma 1 t :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hxy hcont_inv
      hcont_tri (fun t ht ↦ (one_div_lt_polygamma_one (lt_trans hx ht.1)).le)
      ⟨x, left_mem_Icc.mpr hxy.le, one_div_lt_polygamma_one hx⟩
  have hleft : ∫ t in x..(x + y), 1 / t = log ((x + y) / x) :=
    integral_one_div_of_pos hx (by linarith)
  have hright : ∫ t in x..(x + y), polygamma 1 t = digamma (x + y) - digamma x := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_)
      (hcont_tri.intervalIntegrable_of_Icc hxy.le)
    rw [uIcc_of_le hxy.le] at ht
    exact hasDerivAt_digamma_of_pos (lt_of_lt_of_le hx ht.1)
  linarith

end Real

namespace ProbabilityTheory

/-! ### Beta step recurrences and parameter derivatives -/

/-- Diagonal unit step of Euler's beta function:
`beta a (a + 1) = (1 / 2) * beta a a` for `a ≠ 0`. -/
theorem beta_add_one_self {a : ℝ} (ha : a ≠ 0) : beta a (a + 1) = (1 / 2) * beta a a := by
  have hab : a + a ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero ha
  rw [beta_add_one_right ha hab]
  have hhalf : a / (a + a) = 1 / 2 := by field_simp [ha]; ring
  rw [hhalf]

private theorem hasDerivAt_Gamma_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.Gamma (Real.Gamma x * Real.digamma x) x := by
  have hreg : ∀ m : ℕ, x ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  refine (Real.differentiableAt_Gamma hreg).hasDerivAt.congr_deriv ?_
  rw [Real.digamma_def, logDeriv_apply, mul_div_cancel₀ _ (Real.Gamma_pos_of_pos hx).ne']

/-- Derivative of `t ↦ beta t y` at `x > 0` for fixed `y > 0`:
`beta x y * (Real.digamma x - Real.digamma (x + y))`. -/
theorem hasDerivAt_beta_left {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun t ↦ beta t y) (beta x y * (Real.digamma x - Real.digamma (x + y))) x := by
  have hxy : 0 < x + y := add_pos hx hy
  have hnum : HasDerivAt (fun t ↦ Real.Gamma t * Real.Gamma y)
      (Real.Gamma x * Real.digamma x * Real.Gamma y) x :=
    (hasDerivAt_Gamma_of_pos hx).mul_const (Real.Gamma y)
  have hden : HasDerivAt (fun t ↦ Real.Gamma (t + y))
      (Real.Gamma (x + y) * Real.digamma (x + y)) x := by
    simpa [Function.comp_def] using
      (hasDerivAt_Gamma_of_pos hxy).comp x ((hasDerivAt_id x).add_const y)
  have hdiv := hnum.div hden (Real.Gamma_pos_of_pos hxy).ne'
  refine (hdiv.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp [beta]
  · have hGxy : Real.Gamma (x + y) ≠ 0 := (Real.Gamma_pos_of_pos hxy).ne'
    rw [beta]
    field_simp [hGxy]

/-- Logarithmic derivative of `t ↦ beta t y` at `x > 0` for fixed `y > 0`:
`Real.digamma x - Real.digamma (x + y)`. -/
theorem hasDerivAt_log_beta_left {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun t ↦ Real.log (beta t y)) (Real.digamma x - Real.digamma (x + y)) x := by
  have hbeta := (hasDerivAt_beta_left hx hy).log (beta_pos hx hy).ne'
  refine hbeta.congr_deriv ?_
  exact mul_div_cancel_left₀ _ (beta_pos hx hy).ne'

/-- Derivative of `t ↦ beta t t` at `x > 0` in doubled-digamma form:
`beta x x * (2 * Real.digamma x - 2 * Real.digamma (2 * x))`. -/
theorem hasDerivAt_beta_self_two_mul {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ beta t t)
      (beta x x * (2 * Real.digamma x - 2 * Real.digamma (2 * x))) x := by
  have hx2 : 0 < 2 * x := by linarith
  have hG := hasDerivAt_Gamma_of_pos hx
  have hnum := hG.mul hG
  have hden : HasDerivAt (fun t ↦ Real.Gamma (t + t))
      (Real.Gamma (2 * x) * Real.digamma (2 * x) * 2) x := by
    have hcomp := (hasDerivAt_Gamma_of_pos hx2).comp x ((hasDerivAt_id' x).const_mul 2)
    refine (hcomp.congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp [two_mul])).congr_deriv (by ring)
  have hdiv := hnum.div hden (by rw [← two_mul]; exact (Real.Gamma_pos_of_pos hx2).ne')
  refine (hdiv.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp [beta]
  · have hG2 : Real.Gamma (2 * x) ≠ 0 := (Real.Gamma_pos_of_pos hx2).ne'
    simp only [Pi.mul_apply]
    rw [beta, two_mul x]
    field_simp [hG2]
    ring

/-- Derivative of `t ↦ beta t t` at `x > 0` via Legendre duplication:
`beta x x * (Real.digamma x - Real.digamma (x + 1 / 2) - Real.log 4)`. -/
theorem hasDerivAt_beta_self {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ beta t t)
      (beta x x * (Real.digamma x - Real.digamma (x + 1 / 2) - Real.log 4)) x := by
  refine (hasDerivAt_beta_self_two_mul hx).congr_deriv ?_
  rw [Real.digamma_two_mul_of_pos hx, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow,
    Nat.cast_ofNat]
  ring

/-- Logarithmic derivative of `t ↦ beta t t` at `x > 0`:
`Real.digamma x - Real.digamma (x + 1 / 2) - Real.log 4`. -/
theorem hasDerivAt_log_beta_self {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ Real.log (beta t t))
      (Real.digamma x - Real.digamma (x + 1 / 2) - Real.log 4) x := by
  have hbeta := (hasDerivAt_beta_self hx).log (beta_pos hx hx).ne'
  refine hbeta.congr_deriv ?_
  exact mul_div_cancel_left₀ _ (beta_pos hx hx).ne'

end ProbabilityTheory

namespace MeasureTheory

/-! ### Logarithmic beta integrals and integration by parts -/

private theorem continuousOn_rpow_mul_one_sub_rpow_Ioo {p q a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) :
    ContinuousOn (fun t : ℝ ↦ t ^ p * (1 - t) ^ q) (Ioo a b) := by
  refine (ContinuousOn.rpow_const continuousOn_id fun t (ht : t ∈ Ioo a b) ↦
    Or.inl (lt_of_le_of_lt ha ht.1).ne').mul ?_
  exact (continuousOn_const.sub continuousOn_id).rpow_const fun t (ht : t ∈ Ioo a b) ↦
    Or.inl (sub_pos.mpr (lt_of_lt_of_le ht.2 hb)).ne'

private theorem continuousOn_rpow_mul_one_sub_rpow_mul_log_Ioo {p q a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) :
    ContinuousOn (fun t : ℝ ↦ t ^ p * (1 - t) ^ q * Real.log t) (Ioo a b) :=
  (continuousOn_rpow_mul_one_sub_rpow_Ioo ha hb).mul
    (Real.continuousOn_log.mono fun t (ht : t ∈ Ioo a b) ↦ (lt_of_le_of_lt ha ht.1).ne')

/-- General unit-interval integrability of `t ^ p * (1 - t) ^ q * Real.log t` for `p > -1` and
`q > -2`. Near `0`, `|log t| ≪ t ^ (-ε)` handles `p > -1`; near `1`, `|log t| ≤ (1 - t) / t`
lifts the exponent of `1 - t` by `1` to `q + 1 > -1`. -/
theorem intervalIntegrable_rpow_mul_one_sub_rpow_mul_log_general {p q : ℝ}
    (hp : -1 < p) (hq : -2 < q) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ p * (1 - t) ^ q * Real.log t) volume 0 1 := by
  have hmeas : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 1 →
      AEStronglyMeasurable (fun t : ℝ ↦ t ^ p * (1 - t) ^ q * Real.log t)
        (volume.restrict (Ioo a b)) := fun ha hb ↦
    (continuousOn_rpow_mul_one_sub_rpow_mul_log_Ioo ha hb).aestronglyMeasurable measurableSet_Ioo
  have hleft :
      IntervalIntegrable (fun t : ℝ ↦ t ^ p * (1 - t) ^ q * Real.log t) volume 0 (1 / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    set ε : ℝ := (p + 1) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hpε : -1 < p - ε := by dsimp [ε]; linarith
    have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (p - ε)) (Ioo (0 : ℝ) (1 / 2)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp
        (intervalIntegral.intervalIntegrable_rpow' hpε)
    let C : ℝ := max 1 ((1 / 2 : ℝ) ^ q) / ε
    refine (hrpow.const_mul C).mono' (hmeas le_rfl (by norm_num))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_)
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 / 2 := ht.2
    have h1t : 1 / 2 < 1 - t := by linarith
    have h1t_le : (1 - t) ^ q ≤ max 1 ((1 / 2 : ℝ) ^ q) := by
      rcases le_or_gt 0 q with hq0 | hq0
      · exact (Real.rpow_le_one (by linarith) (by linarith) hq0).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) h1t.le hq0.le).trans (le_max_right _ _)
    have hlog_neg : Real.log t ≤ 0 := Real.log_nonpos ht0.le (by linarith)
    have hlog_bd : |Real.log t| ≤ t ^ (-ε) / ε := by
      rw [abs_of_nonpos hlog_neg]
      have hneg := Real.neg_rpow_div_le_log ht0.le hε
      rw [neg_div] at hneg
      linarith
    have hpow_eq : t ^ p * t ^ (-ε) = t ^ (p - ε) := by
      rw [← Real.rpow_add ht0, sub_eq_add_neg]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le p),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ 1 - t) q)]
    calc
      t ^ p * (1 - t) ^ q * |Real.log t|
          ≤ t ^ p * max 1 ((1 / 2 : ℝ) ^ q) * (t ^ (-ε) / ε) := by gcongr
        _ = C * (t ^ p * t ^ (-ε)) := by dsimp [C]; ring
        _ = C * t ^ (p - ε) := by rw [hpow_eq]
  have hright :
      IntervalIntegrable (fun t : ℝ ↦ t ^ p * (1 - t) ^ q * Real.log t) volume (1 / 2) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    have hbeta : IntervalIntegrable (fun t : ℝ ↦ t ^ ((1 : ℝ) - 1) * (1 - t) ^ ((q + 2) - 1))
        volume (1 / 2) 1 :=
      TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow zero_lt_one (by linarith : 0 < q + 2)
    have hrpow : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (q + 1)) (Ioo (1 / 2 : ℝ) 1) volume := by
      refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le
        (by norm_num : (1 / 2 : ℝ) ≤ 1)).mp hbeta).congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
      simp [show q + 2 - 1 = q + 1 by ring]
    let C : ℝ := max 1 ((1 / 2 : ℝ) ^ (p - 1))
    refine (hrpow.const_mul C).mono' (hmeas (by norm_num) le_rfl)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_)
    have ht0 : 1 / 2 < t := ht.1
    have ht1 : t < 1 := ht.2
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have htp_le : t ^ (p - 1) ≤ C := by
      rcases le_or_gt 0 (p - 1) with hp0 | hp0
      · exact (Real.rpow_le_one (by linarith) ht1.le hp0).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) ht0.le hp0.le).trans (le_max_right _ _)
    have hlog_bd : |Real.log t| ≤ (1 - t) / t := by
      rw [abs_of_nonpos (Real.log_nonpos (by linarith) ht1.le), ← Real.log_inv]
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < t))
      calc
        Real.log t⁻¹ ≤ t⁻¹ - 1 := hinv
        _ = (1 - t) / t := by field_simp [(by linarith : t ≠ 0)]
    have hpow_t : t ^ p / t = t ^ (p - 1) := by
      rw [Real.rpow_sub_one (by linarith : t ≠ 0)]
    have hpow_1t : (1 - t) ^ q * (1 - t) = (1 - t) ^ (q + 1) :=
      (Real.rpow_add_one h1t.ne' q).symm
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) p),
      abs_of_nonneg (Real.rpow_nonneg h1t.le q)]
    calc
      t ^ p * (1 - t) ^ q * |Real.log t|
          ≤ t ^ p * (1 - t) ^ q * ((1 - t) / t) := by gcongr
        _ = (t ^ p / t) * ((1 - t) ^ q * (1 - t)) := by ring
        _ = t ^ (p - 1) * (1 - t) ^ (q + 1) := by rw [hpow_t, hpow_1t]
        _ ≤ C * (1 - t) ^ (q + 1) := by gcongr
  exact hleft.trans hright

/-- Interval integrability of `t ^ (a - 1) * (1 - t) ^ (b - 1) * Real.log t` on `[0, 1]` for
`0 < a` and `0 < b`. -/
theorem intervalIntegrable_rpow_mul_one_sub_rpow_mul_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1) * Real.log t) volume 0 1 :=
  intervalIntegrable_rpow_mul_one_sub_rpow_mul_log_general (by linarith) (by linarith)

/-- Interval integrability of `t ^ (a - 1) * (1 - t) ^ (b - 1) * Real.log (1 - t)` on `[0, 1]`
for `0 < a` and `0 < b`. -/
theorem intervalIntegrable_rpow_mul_one_sub_rpow_mul_log_one_sub {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1) * Real.log (1 - t))
      volume 0 1 := by
  have h := ((intervalIntegrable_rpow_mul_one_sub_rpow_mul_log hb ha).comp_sub_left 1).symm
  simp only [sub_zero, sub_self, sub_sub_cancel] at h
  refine h.congr_uIoo fun t _ ↦ ?_
  dsimp only
  ring

/-- Interval integrability of `t ^ a * (1 - t) ^ (b - 1) * Real.log t` on `[0, 1]` for `0 < a`
and `-1 < b`. -/
theorem intervalIntegrable_rpow_mul_rpow_sub_one_mul_log {a b : ℝ} (ha : 0 < a) (hb : -1 < b) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ a * (1 - t) ^ (b - 1) * Real.log t) volume 0 1 :=
  intervalIntegrable_rpow_mul_one_sub_rpow_mul_log_general (by linarith) (by linarith)

/-- Exact first-logarithmic beta integral on `[0, 1]` for `0 < a` and `0 < b`:
`∫ t in 0..1, t ^ (a - 1) * (1 - t) ^ (b - 1) * Real.log t =
  beta a b * (Real.digamma a - Real.digamma (a + b))`. -/
theorem integral_rpow_mul_one_sub_rpow_mul_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) * Real.log t =
      ProbabilityTheory.beta a b * (Real.digamma a - Real.digamma (a + b)) := by
  let F : ℝ → ℝ → ℝ := fun x t ↦ t ^ (x - 1) * (1 - t) ^ (b - 1)
  let F' : ℝ → ℝ → ℝ := fun x t ↦ t ^ (x - 1) * (1 - t) ^ (b - 1) * Real.log t
  let s : Set ℝ := Ioo (a / 2) (a + 1)
  let bound : ℝ → ℝ := fun t ↦ -(t ^ (a / 2 - 1) * (1 - t) ^ (b - 1) * Real.log t)
  have hs : s ∈ 𝓝 a := Ioo_mem_nhds (half_lt_self ha) (by linarith)
  have hmeas_F : ∀ x : ℝ,
      AEStronglyMeasurable (F x) (volume.restrict (Ioo (0 : ℝ) 1)) := fun x ↦
    (continuousOn_rpow_mul_one_sub_rpow_Ioo le_rfl le_rfl).aestronglyMeasurable measurableSet_Ioo
  have hmeas_F' : AEStronglyMeasurable (F' a) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (continuousOn_rpow_mul_one_sub_rpow_mul_log_Ioo le_rfl le_rfl).aestronglyMeasurable
      measurableSet_Ioo
  have hbound_int : Integrable bound (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegrable_rpow_mul_one_sub_rpow_mul_log (half_pos ha) hb)).neg
  have hderiv_param := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (μ := volume.restrict (Ioo (0 : ℝ) 1)) (x₀ := a) (bound := bound) hs
    (Eventually.of_forall hmeas_F)
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha, hb⟩)
    hmeas_F'
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht x hx ↦ by
      have hpow : t ^ (x - 1) ≤ t ^ (a / 2 - 1) :=
        Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by linarith [hx.1])
      have h1t : 0 ≤ (1 - t) ^ (b - 1) := Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _
      have hlog : Real.log t ≤ 0 := Real.log_nonpos ht.1.le ht.2.le
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.1.le _),
        abs_of_nonneg h1t, abs_of_nonpos hlog]
      dsimp [bound]
      nlinarith [mul_nonneg h1t (neg_nonneg.mpr hlog)])
    hbound_int
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht x _ ↦ by
      have hr : HasDerivAt (fun u : ℝ ↦ t ^ (u - 1)) (Real.log t * t ^ (x - 1)) x := by
        simpa [Function.comp_def] using
          ((hasDerivAt_id x).sub_const 1).const_rpow ht.1
      exact (hr.mul_const ((1 - t) ^ (b - 1))).congr_deriv (by dsimp [F']; ring))
  have hev : (fun x : ℝ ↦ ProbabilityTheory.beta x b) =ᶠ[𝓝 a]
      fun x : ℝ ↦ ∫ t in Ioo (0 : ℝ) 1, F x t := by
    filter_upwards [hs] with x hx
    have hx_pos : 0 < x := lt_trans (half_pos ha) hx.1
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact (TauCeti.integral_rpow_mul_one_sub_rpow hx_pos hb).symm
  have hbeta_deriv := ProbabilityTheory.hasDerivAt_beta_left ha hb
  have heq := (hderiv_param.2.congr_of_eventuallyEq hev).unique hbeta_deriv
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact heq

/-- Exact second-logarithmic beta integral on `[0, 1]` for `0 < a` and `0 < b`:
`∫ t in 0..1, t ^ (a - 1) * (1 - t) ^ (b - 1) * Real.log (1 - t) =
  beta a b * (Real.digamma b - Real.digamma (a + b))`. -/
theorem integral_rpow_mul_one_sub_rpow_mul_log_one_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) * Real.log (1 - t) =
      ProbabilityTheory.beta a b * (Real.digamma b - Real.digamma (a + b)) := by
  have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
    (fun t : ℝ ↦ t ^ (b - 1) * (1 - t) ^ (a - 1) * Real.log t) 1
  simp only [sub_zero, sub_self, sub_sub_cancel] at hsub
  rw [intervalIntegral.integral_congr fun t _ ↦ show
      t ^ (a - 1) * (1 - t) ^ (b - 1) * Real.log (1 - t) =
        (1 - t) ^ (b - 1) * t ^ (a - 1) * Real.log (1 - t) by ring,
    hsub, integral_rpow_mul_one_sub_rpow_mul_log hb ha, ProbabilityTheory.beta_comm, add_comm b a]

/-- Dominated convergence along the exhausting intervals `[1 / (n + 3), 1 - 1 / (n + 3)] ⊂ (0, 1)`
as `n → ∞`. -/
private theorem tendsto_intervalIntegral_shrink_Ioo {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) :
    Tendsto (fun n : ℕ ↦ ∫ t in (1 / ((n : ℝ) + 3))..(1 - 1 / ((n : ℝ) + 3)), f t) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, f t)) := by
  have hIoo : IntegrableOn f (Ioo (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hf
  have hle : ∀ n : ℕ, 1 / ((n : ℝ) + 3) ≤ 1 - 1 / ((n : ℝ) + 3) := fun n ↦ by
    have hn : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h13 : 1 / ((n : ℝ) + 3) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) hn
    linarith
  have ha_pos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 3) := fun n ↦ by positivity
  have hsub : ∀ n : ℕ, Ioo (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) ⊆ Ioo (0 : ℝ) 1 :=
    fun n t ht ↦ ⟨lt_trans (ha_pos n) ht.1, lt_trans ht.2 (by linarith [ha_pos n])⟩
  have hrewrite : ∀ n : ℕ,
      ∫ t in (1 / ((n : ℝ) + 3))..(1 - 1 / ((n : ℝ) + 3)), f t =
        ∫ t in Ioo (0 : ℝ) 1,
          (Ioo (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))).indicator f t := fun n ↦ by
    rw [intervalIntegral.integral_of_le (hle n), MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.setIntegral_indicator measurableSet_Ioo,
      inter_eq_self_of_subset_right (hsub n)]
  simp_rw [hrewrite]
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (bound := fun t ↦ ‖f t‖)
    (Eventually.of_forall fun n ↦ hIoo.aestronglyMeasurable.indicator measurableSet_Ioo)
    (Eventually.of_forall fun n ↦ ae_of_all _ fun t ↦ by
      rw [norm_indicator_eq_indicator_norm]
      simp only [Set.indicator_apply]
      split_ifs
      · exact le_rfl
      · exact abs_nonneg _)
    hIoo.norm
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
  have htend : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hev : ∀ᶠ n : ℕ in atTop,
      1 / ((n : ℝ) + 3) < min t (1 - t) :=
    htend.eventually (Iio_mem_nhds (lt_min ht.1 (sub_pos.mpr ht.2)))
  refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
  dsimp only
  rw [indicator_of_mem]
  exact ⟨lt_of_lt_of_le hn (min_le_left _ _), by linarith [lt_of_lt_of_le hn (min_le_right _ _)]⟩

/-- Integration-by-parts identity for the logarithmic beta kernel on `[0, 1]`, valid for `0 < α`
and `-1 < β`:
`(∫ t in 0..1, t ^ (α - 1) * (1 - t) ^ β) + α * (∫ t in 0..1, t ^ (α - 1) * (1 - t) ^ β * log t)
  = β * (∫ t in 0..1, t ^ α * (1 - t) ^ (β - 1) * log t)`. -/
theorem integral_beta_log_ibp {α β : ℝ} (hα : 0 < α) (hβ : -1 < β) :
    (∫ t in (0 : ℝ)..1, t ^ (α - 1) * (1 - t) ^ β) +
      α * (∫ t in (0 : ℝ)..1, t ^ (α - 1) * (1 - t) ^ β * Real.log t) =
      β * (∫ t in (0 : ℝ)..1, t ^ α * (1 - t) ^ (β - 1) * Real.log t) := by
  let f₁ : ℝ → ℝ := fun t ↦ t ^ (α - 1) * (1 - t) ^ β
  let f₂ : ℝ → ℝ := fun t ↦ t ^ (α - 1) * (1 - t) ^ β * Real.log t
  let f₃ : ℝ → ℝ := fun t ↦ t ^ α * (1 - t) ^ (β - 1) * Real.log t
  let g : ℝ → ℝ := fun t ↦ f₁ t + α * f₂ t - β * f₃ t
  let F : ℝ → ℝ := fun t ↦ t ^ α * (1 - t) ^ β * Real.log t
  have hf₁ : IntervalIntegrable f₁ volume 0 1 := by
    simpa [f₁, add_sub_cancel_right] using
      TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hα (by linarith : 0 < β + 1)
  have hf₂ : IntervalIntegrable f₂ volume 0 1 := by
    simpa [f₂, add_sub_cancel_right] using
      intervalIntegrable_rpow_mul_one_sub_rpow_mul_log hα (by linarith : 0 < β + 1)
  have hf₃ : IntervalIntegrable f₃ volume 0 1 :=
    intervalIntegrable_rpow_mul_rpow_sub_one_mul_log hα hβ
  have hg : IntervalIntegrable g volume 0 1 := (hf₁.add (hf₂.const_mul α)).sub (hf₃.const_mul β)
  let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
  let b : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 3)
  have ha_bd : ∀ n : ℕ, 0 < a n ∧ a n ≤ 1 / 3 := fun n ↦ by
    have hn : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) hn⟩
  have hFTC : ∀ n : ℕ, ∫ t in (a n)..(b n), g t = F (b n) - F (a n) := fun n ↦ by
    have hab : a n ≤ b n := by linarith [(ha_bd n).2]
    have hg_sub : IntervalIntegrable g volume (a n) (b n) :=
      hg.mono_set (uIcc_subset_uIcc
        (by rw [uIcc_of_le zero_le_one]; exact ⟨(ha_bd n).1.le, by linarith [(ha_bd n).2]⟩)
        (by rw [uIcc_of_le zero_le_one]; exact ⟨by linarith [(ha_bd n).2],
          by linarith [(ha_bd n).1]⟩))
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_) hg_sub
    rw [uIcc_of_le hab] at ht
    have ht0 : 0 < t := lt_of_lt_of_le (ha_bd n).1 ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 (by linarith [(ha_bd n).1])
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have hd1 : HasDerivAt (fun u : ℝ ↦ u ^ α) (α * t ^ (α - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
    have hd2 : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ β) (-(β * (1 - t) ^ (β - 1))) t := by
      have hc := (Real.hasDerivAt_rpow_const (Or.inl h1t.ne') (p := β)).comp t
        ((hasDerivAt_id t).const_sub 1)
      exact hc.congr_deriv (by ring)
    have hd3 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
    have hpow : t ^ α * t⁻¹ = t ^ (α - 1) := by
      rw [Real.rpow_sub_one ht0.ne', div_eq_mul_inv]
    refine ((hd1.mul hd2).mul hd3).congr_deriv ?_
    dsimp [g, f₁, f₂, f₃]
    linear_combination (1 - t) ^ β * hpow
  have ha_tend : Tendsto a atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hFa : Tendsto (fun n : ℕ ↦ F (a n)) atTop (𝓝 0) := by
    have ha_gt : Tendsto a atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_tend
        (Eventually.of_forall fun n ↦ (ha_bd n).1)
    have h1 : Tendsto (fun n : ℕ ↦ a n ^ α * Real.log (a n)) atTop (𝓝 0) := by
      simpa [Function.comp_def, mul_comm] using (tendsto_log_mul_rpow_nhdsGT_zero hα).comp ha_gt
    have h2 : Tendsto (fun n : ℕ ↦ (1 - a n) ^ β) atTop (𝓝 1) := by
      have hc : ContinuousAt (fun y : ℝ ↦ y ^ β) 1 :=
        Real.continuousAt_rpow_const 1 β (Or.inl one_ne_zero)
      have hsub : Tendsto (fun n : ℕ ↦ 1 - a n) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ha_tend
      simpa [Function.comp_def] using hc.tendsto.comp hsub
    have hmul : Tendsto (fun n : ℕ ↦ a n ^ α * Real.log (a n) * (1 - a n) ^ β) atTop (𝓝 0) := by
      simpa using h1.mul h2
    refine hmul.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp [F]
    ring
  have hFb : Tendsto (fun n : ℕ ↦ F (b n)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    simp only [Real.norm_eq_abs]
    have hbound_tend : Tendsto (fun n : ℕ ↦ (3 / 2 : ℝ) * a n ^ (β + 1)) atTop (𝓝 0) := by
      have hc : ContinuousAt (fun y : ℝ ↦ y ^ (β + 1)) 0 :=
        Real.continuousAt_rpow_const 0 (β + 1) (Or.inr (by linarith))
      have hpow0 := hc.tendsto.comp ha_tend
      rw [Real.zero_rpow (by linarith)] at hpow0
      simpa [Function.comp_def] using (tendsto_const_nhds (x := (3 / 2 : ℝ))).mul hpow0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_tend
      (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
    have ha0 : 0 < a n := (ha_bd n).1
    have ha13 : a n ≤ 1 / 3 := (ha_bd n).2
    have hb_pos : 2 / 3 ≤ b n := by dsimp [b]; linarith
    have hb_lt1 : b n < 1 := by dsimp [b]; linarith
    have h1b : 1 - b n = a n := by dsimp [b]; ring
    have hlog_neg : Real.log (b n) ≤ 0 := Real.log_nonpos (by linarith) hb_lt1.le
    have hlog_bd : |Real.log (b n)| ≤ (3 / 2) * a n := by
      rw [abs_of_nonpos hlog_neg, ← Real.log_inv]
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < b n))
      have hsub_eq : (b n)⁻¹ - 1 = a n / b n := by
        rw [show a n = 1 - b n from h1b.symm]
        field_simp [(by linarith : b n ≠ 0)]
      have hdiv_le : a n / b n ≤ (3 / 2) * a n := by
        rw [div_eq_mul_inv, mul_comm (a n)]
        exact mul_le_mul_of_nonneg_right
          ((inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)) ha0.le
      linarith
    have hba : (b n) ^ α ≤ 1 := Real.rpow_le_one (by linarith) hb_lt1.le hα.le
    have hap : 0 ≤ (a n) ^ β := Real.rpow_nonneg ha0.le β
    have hpow_eq : (a n) ^ β * a n = a n ^ (β + 1) := (Real.rpow_add_one ha0.ne' β).symm
    dsimp only [F]
    rw [h1b, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) α),
      abs_of_nonneg hap]
    calc
      b n ^ α * a n ^ β * |Real.log (b n)|
          ≤ 1 * a n ^ β * ((3 / 2) * a n) := by gcongr
        _ = (3 / 2) * (a n ^ β * a n) := by ring
        _ = (3 / 2) * a n ^ (β + 1) := by rw [hpow_eq]
  have hlim_rhs : Tendsto (fun n : ℕ ↦ ∫ t in (a n)..(b n), g t) atTop (𝓝 0) := by
    simp_rw [hFTC]
    simpa using hFb.sub hFa
  have hlim_lhs : Tendsto (fun n : ℕ ↦ ∫ t in (a n)..(b n), g t) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, g t)) := tendsto_intervalIntegral_shrink_Ioo hg
  have hg_zero : ∫ t in (0 : ℝ)..1, g t = 0 := tendsto_nhds_unique hlim_lhs hlim_rhs
  dsimp only [g] at hg_zero
  rw [intervalIntegral.integral_sub (hf₁.add (hf₂.const_mul α)) (hf₃.const_mul β),
    intervalIntegral.integral_add hf₁ (hf₂.const_mul α),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hg_zero
  linarith

end MeasureTheory

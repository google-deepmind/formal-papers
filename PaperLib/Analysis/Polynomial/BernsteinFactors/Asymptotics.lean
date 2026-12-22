module

public import PaperLib.Analysis.Polynomial.BernsteinFactors.EulerAsymptotics

import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Erdélyi's $L^q$ and $L^\infty$ Bernstein Factors for Ultraflat Kahane Sequences

This module proves Erdélyi's $L^q$ and $L^\infty$ Bernstein factor asymptotics for ultraflat
sequences of Kahane unimodular polynomials $P_n \in \mathcal{K}_n$, together with explicit
sharpness counterexamples:
1. `Polynomial.tendsto_integral_norm_derivative_pow_even_of_isUltraflat_kahane`: for every
   $m \in \mathbb{N}$, $\frac{1}{2\pi n^{2m}(n+1)^m} \int_0^{2\pi} |P_n'(e^{it})|^{2m}\,\mathrm{d}t
   \to \frac{1}{2m+1}$.
2. `Polynomial.tendsto_div_integral_norm_derivative_rpow_of_isUltraflat_kahane`: for every real
   $q > 0$, $\frac{1}{n^q} \frac{\int_0^{2\pi} |P_n'(e^{it})|^q\,\mathrm{d}t}{\int_0^{2\pi}
   |P_n(e^{it})|^q\,\mathrm{d}t} \to \frac{1}{q+1}$ (via Weierstrass polynomial approximation on
   $[0, 2]$).
3. `Polynomial.tendsto_circleSupNorm_derivative_div_of_isUltraflat_kahane`:
   $\frac{\|P_n'\|_{\mathbb{T}}}{n \|P_n\|_{\mathbb{T}}} \to 1$.
4. `Polynomial.bernsteinSharpnessTrinomial`,
   `Polynomial.isUltraflat_bernsteinSharpnessTrinomial`,
   `Polynomial.tendsto_circleSupNorm_derivative_div_bernsteinSharpnessTrinomial`,
   `Polynomial.tendsto_div_integral_norm_derivative_sq_bernsteinSharpnessTrinomial`,
   `Polynomial.not_isUltraflat_sum_X_pow`, and
   `Polynomial.circleSupNorm_derivative_div_sum_X_pow`: sharpness counterexamples showing that
   neither intermediate-coefficient unimodularity nor ultraflatness can be omitted.

## Main declarations

- `Polynomial.tendsto_integral_norm_derivative_pow_even_of_isUltraflat_kahane`,
  `Polynomial.tendsto_div_integral_norm_derivative_rpow_of_isUltraflat_kahane`,
  `Polynomial.tendsto_circleSupNorm_derivative_div_of_isUltraflat_kahane`.
- `Polynomial.bernsteinSharpnessTrinomial`, `Polynomial.bernsteinSharpnessTrinomial_def`,
  `Polynomial.coeff_bernsteinSharpnessTrinomial_of_three_le`,
  `Polynomial.eval_bernsteinSharpnessTrinomial`,
  `Polynomial.isUltraflat_bernsteinSharpnessTrinomial`,
  `Polynomial.tendsto_circleSupNorm_derivative_div_bernsteinSharpnessTrinomial`,
  `Polynomial.tendsto_div_integral_norm_derivative_sq_bernsteinSharpnessTrinomial`,
  `Polynomial.not_isUltraflat_sum_X_pow`, `Polynomial.circleSupNorm_derivative_div_sum_X_pow`.

## References

* Tamás Erdélyi, *The sequence of partial sums of a unimodular power series is not ultraflat*,
  arXiv:2504.19336 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Polynomial Real Topology

namespace Polynomial

/-! ### Erdélyi's $L^q$ and $L^\infty$ Bernstein Factors for Ultraflat Kahane Sequences -/

section BernsteinFactors

private def normDerivProfile (P : ℕ → ℂ[X]) (n : ℕ) (t : ℝ) : ℝ :=
  ‖(P n).derivative.eval (Complex.exp (t * Complex.I))‖ /
    ((n : ℝ) * √((n : ℝ) + 1))

private lemma normDerivProfile_nonneg (P : ℕ → ℂ[X]) (n : ℕ) (t : ℝ) :
    0 ≤ normDerivProfile P n t := by
  unfold normDerivProfile
  positivity

private lemma continuous_normDerivProfile (P : ℕ → ℂ[X]) (n : ℕ) :
    Continuous (normDerivProfile P n) := by
  unfold normDerivProfile
  fun_prop

private lemma normDerivProfile_le_one_add_deviation {P : ℕ → ℂ[X]}
    (hK : ∀ n : ℕ, P n ∈ kahanePolynomials n) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    normDerivProfile P n t ≤ 1 + (P n).circleFlatDeviation := by
  have hKn := mem_kahanePolynomials_iff.mp (hK n)
  have hs_pos : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbern := norm_eval_derivative_le_mul_circleSupNorm hKn.2
    (Complex.norm_exp_ofReal_mul_I t)
  have hsup : (P n).circleSupNorm ≤ (1 + (P n).circleFlatDeviation) * √((n : ℝ) + 1) := by
    refine circleSupNorm_le_iff.mpr fun z hz ↦ ?_
    have hz_mem : z ∈ Metric.sphere (0 : ℂ) 1 := by simp [hz]
    have habs := abs_norm_eval_div_l2Norm_sub_one_le (p := P n) hz_mem
    rw [hKn.l2Norm_eq_sqrt] at habs
    have hdiv : ‖(P n).eval z‖ / √((n : ℝ) + 1) ≤ 1 + (P n).circleFlatDeviation := by
      linarith [(abs_le.mp habs).2]
    exact (div_le_iff₀ hs_pos).mp hdiv
  unfold normDerivProfile
  rw [div_le_iff₀ (mul_pos hn_pos hs_pos)]
  calc
    ‖(P n).derivative.eval (Complex.exp (t * Complex.I))‖
      ≤ (n : ℝ) * (P n).circleSupNorm := hbern
    _ ≤ (n : ℝ) * ((1 + (P n).circleFlatDeviation) * √((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hsup hn_pos.le
    _ = (1 + (P n).circleFlatDeviation) * ((n : ℝ) * √((n : ℝ) + 1)) := by ring

private lemma normDerivProfile_pow_two_mul_eq (P : ℕ → ℂ[X]) {n : ℕ} (hn : 1 ≤ n)
    (m : ℕ) (t : ℝ) :
    normDerivProfile P n t ^ (2 * m) =
      (1 / ((n : ℝ) ^ (2 * m) * ((n : ℝ) + 1) ^ m)) *
        ‖(P n).derivative.eval (Complex.exp (t * Complex.I))‖ ^ (2 * m) := by
  unfold normDerivProfile
  simp only [div_pow, mul_pow, pow_mul, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1),
    one_div, inv_mul_eq_div]

private lemma normDerivProfile_rpow_eq (P : ℕ → ℂ[X]) {n : ℕ} (hn : 1 ≤ n)
    (q : ℝ) (t : ℝ) :
    normDerivProfile P n t ^ q =
      (1 / ((n : ℝ) ^ q * ((n : ℝ) + 1) ^ (q / 2))) *
        ‖(P n).derivative.eval (Complex.exp (t * Complex.I))‖ ^ q := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  unfold normDerivProfile
  rw [Real.div_rpow (norm_nonneg _) (by positivity),
    Real.mul_rpow hn_pos.le (Real.sqrt_nonneg _),
    Real.sqrt_eq_rpow, ← Real.rpow_mul hn1_pos.le,
    show (1 / 2 : ℝ) * q = q / 2 by ring, one_div, inv_mul_eq_div]

/-- **Erdélyi's even derivative moments for ultraflat Kahane sequences**: for any ultraflat
sequence $(P_n)_{n \ge 0}$ with $P_n \in \mathcal{K}_n$ and any $m \in \mathbb{N}$,
$\lim_{n \to \infty} \frac{1}{2\pi\,n^{2m}(n + 1)^m} \int_0^{2\pi} |P_n'(e^{it})|^{2m}\,\mathrm{d}t
= \frac{1}{2m + 1}$. -/
theorem tendsto_integral_norm_derivative_pow_even_of_isUltraflat_kahane {P : ℕ → ℂ[X]}
    (hK : ∀ n : ℕ, P n ∈ kahanePolynomials n) (hU : IsUltraflat P) (m : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (1 / (2 * Real.pi * (n : ℝ) ^ (2 * m) * ((n : ℝ) + 1) ^ m)) *
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖(P n).derivative.eval (Complex.exp (t * Complex.I))‖ ^ (2 * m))
      Filter.atTop (nhds (1 / (2 * (m : ℝ) + 1))) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · have hconst :
        (fun n : ℕ ↦
          (1 / (2 * Real.pi * (n : ℝ) ^ (2 * 0) * ((n : ℝ) + 1) ^ 0)) *
            ∫ t in (0 : ℝ)..(2 * Real.pi),
              ‖(P n).derivative.eval (Complex.exp (t * Complex.I))‖ ^ (2 * 0)) =
        fun _ ↦ (1 : ℝ) := by
      ext n
      simp only [Nat.mul_zero, pow_zero, mul_one, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul]
      field_simp [Real.two_pi_pos.ne']
    have hlim1 : (1 : ℝ) = 1 / (2 * ((0 : ℕ) : ℝ) + 1) := by norm_num
    rw [hconst]
    exact hlim1 ▸ tendsto_const_nhds
  have heuler := tendsto_circleSupNorm_iterate_eulerDerivation_sub_norm_deriv_pow hU
    (fun n k hk ↦ (mem_kahanePolynomials_iff.mp (hK n)).2 k hk) m
  rw [isUltraflat_def] at hU
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hU.2 (1 / 4 : ℝ) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp heuler 1 zero_lt_one
  let N₀ : ℕ := max 1 (max N₁ N₂)
  let ρ : ℕ → ℝ := fun n ↦
    sSup ((fun z : ℂ ↦
      ‖((eulerDerivation ℂ : ℂ[X] → ℂ[X])^[m] (P n)).eval z /
          ((n : ℂ) ^ m * ((P n).l2Norm : ℂ)) -
        ((‖(P n).derivative.eval z‖ / ((n : ℝ) * (P n).l2Norm)) ^ m : ℂ) *
          ((P n).eval z / ((P n).l2Norm : ℂ))‖) '' Metric.sphere 0 1)
  let δ : ℕ → ℝ := fun n ↦ (P n).circleFlatDeviation
  have hδ_le : ∀ n ≥ N₀, δ n ≤ 1 / 4 := fun n hn ↦ by
    have hd := hN₁ n (le_trans (le_trans (le_max_left N₁ N₂) (le_max_right 1 _)) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (P n).circleFlatDeviation_nonneg] at hd
    exact hd.le
  have hρ_le : ∀ n ≥ N₀, ρ n ≤ 1 := fun n hn ↦ by
    have hd := hN₂ n (le_trans (le_trans (le_max_right N₁ N₂) (le_max_right 1 _)) hn)
    have hρ0 : 0 ≤ ρ n := Real.sSup_nonneg (by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hρ0] at hd
    exact hd.le
  let C : ℝ := (2 * (5 / 4 : ℝ) ^ (m + 1) + 1)
  have hC_pos : 0 < C := by positivity
  have hdiff_tendsto :
      Filter.Tendsto
        (fun n : ℕ ↦
          (1 / (2 * Real.pi)) *
            ∫ t in (0 : ℝ)..(2 * Real.pi),
              (normDerivProfile P n t ^ (2 * m) -
                ‖((eulerDerivation ℂ : ℂ[X] → ℂ[X])^[m] (P n)).eval
                    (Complex.exp (t * Complex.I)) /
                  ((n : ℂ) ^ m * ((P n).l2Norm : ℂ))‖ ^ 2))
        Filter.atTop (nhds 0) := by
    have hbound_t :
        Filter.Tendsto (fun n : ℕ ↦ C * ρ n + (5 / 4 : ℝ) ^ (2 * m) * ((9 / 4 : ℝ) * δ n))
          Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ C * ρ n) Filter.atTop (nhds 0) := by
        have hmul := heuler.const_mul C
        rwa [mul_zero] at hmul
      have h2 : Filter.Tendsto (fun n : ℕ ↦ (5 / 4 : ℝ) ^ (2 * m) * ((9 / 4 : ℝ) * δ n))
          Filter.atTop (nhds 0) := by
        simpa using (hU.2.const_mul (9 / 4 : ℝ)).const_mul ((5 / 4 : ℝ) ^ (2 * m))
      simpa using h1.add h2
    refine squeeze_zero_norm' ?_ hbound_t
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
    have hKn := mem_kahanePolynomials_iff.mp (hK n)
    have hL : (P n).l2Norm = √((n : ℝ) + 1) := hKn.l2Norm_eq_sqrt
    have hs_pos : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hf_le : ∀ t : ℝ, normDerivProfile P n t ≤ 5 / 4 := fun t ↦
      (normDerivProfile_le_one_add_deviation hK hn1 t).trans (by linarith [hδ_le n hn])
    have hp_abs : ∀ t : ℝ,
        |‖(P n).eval (Complex.exp (t * Complex.I))‖ / √((n : ℝ) + 1) - 1| ≤ δ n := fun t ↦ by
      have hz_mem : Complex.exp (t * Complex.I) ∈ Metric.sphere (0 : ℂ) 1 := by
        simp [Complex.norm_exp_ofReal_mul_I]
      have h := abs_norm_eval_div_l2Norm_sub_one_le (p := P n) hz_mem
      rwa [hL] at h
    have hp_le : ∀ t : ℝ, ‖(P n).eval (Complex.exp (t * Complex.I))‖ / √((n : ℝ) + 1) ≤ 5 / 4 :=
      fun t ↦ by linarith [(abs_le.mp (hp_abs t)).2, hδ_le n hn]
    have hpt_bound : ∀ t : ℝ,
        |normDerivProfile P n t ^ (2 * m) -
          ‖((eulerDerivation ℂ : ℂ[X] → ℂ[X])^[m] (P n)).eval (Complex.exp (t * Complex.I)) /
            ((n : ℂ) ^ m * ((P n).l2Norm : ℂ))‖ ^ 2| ≤
          C * ρ n + (5 / 4 : ℝ) ^ (2 * m) * ((9 / 4 : ℝ) * δ n) := by
      intro t
      let z : ℂ := Complex.exp (t * Complex.I)
      let A : ℂ :=
        ((eulerDerivation ℂ : ℂ[X] → ℂ[X])^[m] (P n)).eval z /
          ((n : ℂ) ^ m * ((P n).l2Norm : ℂ))
      let B : ℂ := ((normDerivProfile P n t) ^ m : ℂ) * ((P n).eval z / ((P n).l2Norm : ℂ))
      have hB_eq : B =
          ((‖(P n).derivative.eval z‖ / ((n : ℝ) * (P n).l2Norm)) ^ m : ℂ) *
            ((P n).eval z / ((P n).l2Norm : ℂ)) := by
        dsimp only [B, normDerivProfile, z]
        rw [hL]
        push_cast
        rfl
      have hAB_err : ‖A - B‖ ≤ ρ n := by
        rw [hB_eq]
        refine le_csSup ?_ ⟨z, by simp [z], rfl⟩
        exact (isCompact_sphere (0 : ℂ) 1).bddAbove_image (by fun_prop)
      have hB_norm : ‖B‖ ≤ (5 / 4 : ℝ) ^ (m + 1) := by
        have h1 : ‖B‖ = normDerivProfile P n t ^ m *
            (‖(P n).eval z‖ / √((n : ℝ) + 1)) := by
          simp [B, norm_pow, hL, abs_of_pos hs_pos, abs_of_nonneg (normDerivProfile_nonneg P n t)]
        rw [h1, pow_succ]
        exact mul_le_mul (pow_le_pow_left₀ (normDerivProfile_nonneg P n t) (hf_le t) m)
          (hp_le t) (by positivity) (by positivity)
      have hA_norm : ‖A‖ ≤ (5 / 4 : ℝ) ^ (m + 1) + 1 := by
        have htri := norm_add_le B (A - B)
        rw [add_sub_cancel] at htri
        linarith [hρ_le n hn]
      have hAB_sq : |‖B‖ ^ 2 - ‖A‖ ^ 2| ≤ C * ρ n := by
        have hfac : |‖B‖ ^ 2 - ‖A‖ ^ 2| = (‖B‖ + ‖A‖) * |‖B‖ - ‖A‖| := by
          rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
        rw [hfac]
        have hdiff_le : |‖B‖ - ‖A‖| ≤ ‖A - B‖ := by
          rw [abs_sub_comm]
          exact abs_norm_sub_norm_le A B
        exact mul_le_mul (by dsimp [C]; linarith) (hdiff_le.trans hAB_err) (abs_nonneg _)
          hC_pos.le
      have hB_sq : ‖B‖ ^ 2 =
          normDerivProfile P n t ^ (2 * m) *
            (‖(P n).eval z‖ / √((n : ℝ) + 1)) ^ 2 := by
        have h1 : ‖B‖ = normDerivProfile P n t ^ m *
            (‖(P n).eval z‖ / √((n : ℝ) + 1)) := by
          simp [B, norm_pow, hL, abs_of_pos hs_pos, abs_of_nonneg (normDerivProfile_nonneg P n t)]
        rw [h1, mul_pow, ← pow_mul, mul_comm m 2]
      have hBf_sq :
          |normDerivProfile P n t ^ (2 * m) - ‖B‖ ^ 2| ≤
            (5 / 4 : ℝ) ^ (2 * m) * ((9 / 4 : ℝ) * δ n) := by
        rw [hB_sq, show normDerivProfile P n t ^ (2 * m) -
            normDerivProfile P n t ^ (2 * m) * (‖(P n).eval z‖ / √((n : ℝ) + 1)) ^ 2 =
            normDerivProfile P n t ^ (2 * m) *
              (1 - (‖(P n).eval z‖ / √((n : ℝ) + 1)) ^ 2) by ring,
          abs_mul, abs_of_nonneg (pow_nonneg (normDerivProfile_nonneg P n t) _), abs_sub_comm]
        have hsq_fac :
            |(‖(P n).eval z‖ / √((n : ℝ) + 1)) ^ 2 - 1| =
              (‖(P n).eval z‖ / √((n : ℝ) + 1) + 1) *
                |‖(P n).eval z‖ / √((n : ℝ) + 1) - 1| := by
          have h1 : (‖(P n).eval z‖ / √((n : ℝ) + 1)) ^ 2 - 1 =
              (‖(P n).eval z‖ / √((n : ℝ) + 1) + 1) *
                (‖(P n).eval z‖ / √((n : ℝ) + 1) - 1) := by ring
          rw [h1, abs_mul, abs_of_nonneg (by positivity)]
        rw [hsq_fac]
        refine mul_le_mul
          (pow_le_pow_left₀ (normDerivProfile_nonneg P n t) (hf_le t) (2 * m)) ?_
          (by positivity) (by positivity)
        exact mul_le_mul (by linarith [hp_le t]) (hp_abs t) (abs_nonneg _) (by norm_num)
      have htri_r := abs_add_le (normDerivProfile P n t ^ (2 * m) - ‖B‖ ^ 2) (‖B‖ ^ 2 - ‖A‖ ^ 2)
      rw [sub_add_sub_cancel] at htri_r
      change |normDerivProfile P n t ^ (2 * m) - ‖A‖ ^ 2| ≤ _
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
    have hint_bound := intervalIntegral.abs_integral_le_integral_abs
      (μ := MeasureTheory.volume) Real.two_pi_pos.le
      (f := fun t : ℝ ↦
        normDerivProfile P n t ^ (2 * m) -
          ‖((eulerDerivation ℂ : ℂ[X] → ℂ[X])^[m] (P n)).eval (Complex.exp (t * Complex.I)) /
            ((n : ℂ) ^ m * ((P n).l2Norm : ℂ))‖ ^ 2)
    have hcont_err : Continuous fun t : ℝ ↦
        |normDerivProfile P n t ^ (2 * m) -
          ‖((eulerDerivation ℂ : ℂ[X] → ℂ[X])^[m] (P n)).eval (Complex.exp (t * Complex.I)) /
            ((n : ℂ) ^ m * ((P n).l2Norm : ℂ))‖ ^ 2| := by
      have := continuous_normDerivProfile P n
      fun_prop
    have hint_le :
        (∫ t in (0 : ℝ)..(2 * Real.pi),
          |normDerivProfile P n t ^ (2 * m) -
            ‖((eulerDerivation ℂ : ℂ[X] → ℂ[X])^[m] (P n)).eval (Complex.exp (t * Complex.I)) /
              ((n : ℂ) ^ m * ((P n).l2Norm : ℂ))‖ ^ 2|) ≤
        (C * ρ n + (5 / 4 : ℝ) ^ (2 * m) * ((9 / 4 : ℝ) * δ n)) * (2 * Real.pi) := by
      have h1 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) Real.two_pi_pos.le
        (hcont_err.intervalIntegrable _ _) intervalIntegrable_const fun t _ ↦ hpt_bound t
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
      exact h1.trans_eq (mul_comm _ _)
    calc
      1 / (2 * Real.pi) *
          |∫ t in (0 : ℝ)..(2 * Real.pi),
            (normDerivProfile P n t ^ (2 * m) -
              ‖((eulerDerivation ℂ : ℂ[X] → ℂ[X])^[m] (P n)).eval (Complex.exp (t * Complex.I)) /
                ((n : ℂ) ^ m * ((P n).l2Norm : ℂ))‖ ^ 2)|
        ≤ 1 / (2 * Real.pi) *
            ((C * ρ n + (5 / 4 : ℝ) ^ (2 * m) * ((9 / 4 : ℝ) * δ n)) * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left (hint_bound.trans hint_le) (by positivity)
      _ = C * ρ n + (5 / 4 : ℝ) ^ (2 * m) * ((9 / 4 : ℝ) * δ n) := by
          field_simp [Real.two_pi_pos.ne']
  have hA_parseval :
      Filter.Tendsto
        (fun n : ℕ ↦
          (1 / (2 * Real.pi)) *
            ∫ t in (0 : ℝ)..(2 * Real.pi),
              ‖((eulerDerivation ℂ : ℂ[X] → ℂ[X])^[m] (P n)).eval (Complex.exp (t * Complex.I)) /
                ((n : ℂ) ^ m * ((P n).l2Norm : ℂ))‖ ^ 2)
        Filter.atTop (nhds (1 / (2 * (m : ℝ) + 1))) := by
    have hriemann := Real.tendsto_sum_range_pow_div (2 * m)
    rw [Nat.cast_mul, Nat.cast_ofNat] at hriemann
    refine hriemann.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hKn := mem_kahanePolynomials_iff.mp (hK n)
    have hL : (P n).l2Norm = √((n : ℝ) + 1) := hKn.l2Norm_eq_sqrt
    have hs_pos : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hsq_l2 := hKn.sq_l2Norm_iterate_eulerDerivation m
    have havg := (((eulerDerivation ℂ : ℂ[X] → ℂ[X])^[m]) (P n)).sq_l2Norm_eq_circleAverage
    rw [Real.circleAverage_def, smul_eq_mul] at havg
    have hcongr :
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖((eulerDerivation ℂ : ℂ[X] → ℂ[X])^[m] (P n)).eval (circleMap 0 1 θ)‖ ^ 2) =
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          ‖((eulerDerivation ℂ : ℂ[X] → ℂ[X])^[m] (P n)).eval
            (Complex.exp (t * Complex.I))‖ ^ 2 := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp [circleMap_zero]
    rw [hcongr, hsq_l2] at havg
    have hnorm_pull :
        (∫ t in (0 : ℝ)..(2 * Real.pi),
          ‖((eulerDerivation ℂ : ℂ[X] → ℂ[X])^[m] (P n)).eval (Complex.exp (t * Complex.I)) /
            ((n : ℂ) ^ m * ((P n).l2Norm : ℂ))‖ ^ 2) =
        (1 / ((n : ℝ) ^ (2 * m) * ((n : ℝ) + 1))) *
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖((eulerDerivation ℂ : ℂ[X] → ℂ[X])^[m] (P n)).eval
              (Complex.exp (t * Complex.I))‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp only [norm_div, norm_mul, norm_pow, Complex.norm_natCast, hL,
        Complex.norm_of_nonneg hs_pos.le, div_pow, mul_pow, ← pow_mul, mul_comm m 2,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1), one_div, inv_mul_eq_div]
    rw [hnorm_pull]
    have hring :
        (1 / (2 * Real.pi)) *
            ((1 / ((n : ℝ) ^ (2 * m) * ((n : ℝ) + 1))) *
              ∫ t in (0 : ℝ)..(2 * Real.pi),
                ‖((eulerDerivation ℂ : ℂ[X] → ℂ[X])^[m] (P n)).eval
                  (Complex.exp (t * Complex.I))‖ ^ 2) =
          ((n : ℝ) ^ (2 * m) * ((n : ℝ) + 1))⁻¹ *
            ((2 * Real.pi)⁻¹ *
              ∫ t in (0 : ℝ)..(2 * Real.pi),
                ‖((eulerDerivation ℂ : ℂ[X] → ℂ[X])^[m] (P n)).eval
                  (Complex.exp (t * Complex.I))‖ ^ 2) := by
      ring
    rw [hring, ← havg]
    field_simp [hn_pos.ne', (by positivity : ((n : ℝ) + 1) ≠ 0)]
  have hf_moment :
      Filter.Tendsto
        (fun n : ℕ ↦
          (1 / (2 * Real.pi)) *
            ∫ t in (0 : ℝ)..(2 * Real.pi), normDerivProfile P n t ^ (2 * m))
        Filter.atTop (nhds (1 / (2 * (m : ℝ) + 1))) := by
    have hadd := hdiff_tendsto.add hA_parseval
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n _
    have hcont1 : Continuous fun t : ℝ ↦ normDerivProfile P n t ^ (2 * m) :=
      (continuous_normDerivProfile P n).pow (2 * m)
    have hcont2 : Continuous fun t : ℝ ↦
        ‖((eulerDerivation ℂ : ℂ[X] → ℂ[X])^[m] (P n)).eval (Complex.exp (t * Complex.I)) /
          ((n : ℂ) ^ m * ((P n).l2Norm : ℂ))‖ ^ 2 := by fun_prop
    rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _)
      (hcont2.intervalIntegrable _ _)]
    ring
  refine hf_moment.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp_rw [normDerivProfile_pow_two_mul_eq P hn m]
  rw [intervalIntegral.integral_const_mul, ← mul_assoc]
  congr 1
  field_simp [Real.two_pi_pos.ne', hn_pos.ne', hn1_pos.ne']

/-- **Erdélyi's $L^q$ Bernstein factor for ultraflat Kahane sequences**: for any ultraflat
sequence $(P_n)_{n \ge 0}$ with $P_n \in \mathcal{K}_n$ and every real $q > 0$,
$\lim_{n \to \infty} \frac{1}{n^q}
\frac{\int_0^{2\pi} |P_n'(e^{it})|^q\,\mathrm{d}t}{\int_0^{2\pi} |P_n(e^{it})|^q\,\mathrm{d}t}
= \frac{1}{q + 1}$. -/
theorem tendsto_div_integral_norm_derivative_rpow_of_isUltraflat_kahane {P : ℕ → ℂ[X]}
    (hK : ∀ n : ℕ, P n ∈ kahanePolynomials n) (hU : IsUltraflat P) {q : ℝ} (hq : 0 < q) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (1 / (n : ℝ) ^ q) *
          ((∫ t in (0 : ℝ)..(2 * Real.pi),
              ‖(P n).derivative.eval (Complex.exp (t * Complex.I))‖ ^ q) /
            (∫ t in (0 : ℝ)..(2 * Real.pi),
              ‖(P n).eval (Complex.exp (t * Complex.I))‖ ^ q)))
      Filter.atTop (nhds (1 / (q + 1))) := by
  have heven : ∀ m : ℕ,
      Filter.Tendsto
        (fun n : ℕ ↦
          (1 / (2 * Real.pi * (n : ℝ) ^ (2 * m) * ((n : ℝ) + 1) ^ m)) *
            ∫ t in (0 : ℝ)..(2 * Real.pi),
              ‖(P n).derivative.eval (Complex.exp (t * Complex.I))‖ ^ (2 * m))
        Filter.atTop (nhds (1 / (2 * (m : ℝ) + 1))) :=
    tendsto_integral_norm_derivative_pow_even_of_isUltraflat_kahane hK hU
  rw [isUltraflat_def] at hU
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hU.2 (1 / 4 : ℝ) (by norm_num)
  have hδ_le : ∀ n ≥ max 1 N₀, (P n).circleFlatDeviation ≤ 1 / 4 := fun n hn ↦ by
    have hd := hN₀ n ((le_max_right 1 N₀).trans hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (P n).circleFlatDeviation_nonneg] at hd
    exact hd.le
  have hf_sq_mem : ∀ n ≥ max 1 N₀, ∀ t : ℝ, normDerivProfile P n t ^ 2 ∈ Set.Icc (0 : ℝ) 2 := by
    intro n hn t
    have hn1 : 1 ≤ n := (le_max_left 1 N₀).trans hn
    have h0 : 0 ≤ normDerivProfile P n t := normDerivProfile_nonneg P n t
    have hle : normDerivProfile P n t ≤ 5 / 4 :=
      (normDerivProfile_le_one_add_deviation hK hn1 t).trans (by linarith [hδ_le n hn])
    refine ⟨sq_nonneg _, ?_⟩
    nlinarith
  have hpoly_test : ∀ Q : ℝ[X],
      Filter.Tendsto
        (fun n : ℕ ↦
          (1 / (2 * Real.pi)) *
            ∫ t in (0 : ℝ)..(2 * Real.pi), Q.eval (normDerivProfile P n t ^ 2))
        Filter.atTop (nhds (∫ x in (0 : ℝ)..(1 : ℝ), Q.eval (x ^ 2))) := by
    intro Q
    have hterm : ∀ m : ℕ,
        Filter.Tendsto
          (fun n : ℕ ↦
            Q.coeff m * ((1 / (2 * Real.pi)) *
              ∫ t in (0 : ℝ)..(2 * Real.pi), normDerivProfile P n t ^ (2 * m)))
          Filter.atTop (nhds (Q.coeff m * ∫ x in (0 : ℝ)..(1 : ℝ), x ^ (2 * m))) := by
      intro m
      have hm := heven m
      have hm' : Filter.Tendsto
          (fun n : ℕ ↦ (1 / (2 * Real.pi)) *
            ∫ t in (0 : ℝ)..(2 * Real.pi), normDerivProfile P n t ^ (2 * m))
          Filter.atTop (nhds (1 / (2 * (m : ℝ) + 1))) := by
        refine hm.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        simp_rw [normDerivProfile_pow_two_mul_eq P hn m]
        rw [intervalIntegral.integral_const_mul, ← mul_assoc]
        congr 1
        field_simp [Real.two_pi_pos.ne', hn_pos.ne', hn1_pos.ne']
      have hint_x : ∫ x in (0 : ℝ)..(1 : ℝ), x ^ (2 * m) = 1 / (2 * (m : ℝ) + 1) := by
        rw [integral_pow]
        norm_num
      rw [hint_x]
      exact hm'.const_mul (Q.coeff m)
    have hsum_s : ∀ s : Finset ℕ,
        Filter.Tendsto
          (fun n : ℕ ↦ ∑ m ∈ s,
            Q.coeff m * ((1 / (2 * Real.pi)) *
              ∫ t in (0 : ℝ)..(2 * Real.pi), normDerivProfile P n t ^ (2 * m)))
          Filter.atTop
          (nhds (∑ m ∈ s, Q.coeff m * ∫ x in (0 : ℝ)..(1 : ℝ), x ^ (2 * m))) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hterm a).add ih
    have hint_sum : ∀ {a b : ℝ} (s : Finset ℕ) (f : ℕ → ℝ → ℝ),
        (∀ m ∈ s, Continuous (f m)) →
        (∫ x in a..b, ∑ m ∈ s, f m x) = ∑ m ∈ s, ∫ x in a..b, f m x := by
      intro a b s f hf
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert m s hm ih =>
        have hcont_rest : Continuous (fun x : ℝ ↦ ∑ i ∈ s, f i x) := by
          have haux : ∀ t : Finset ℕ, (∀ i ∈ t, Continuous (f i)) →
              Continuous (fun x : ℝ ↦ ∑ i ∈ t, f i x) := by
            intro t ht
            induction t using Finset.induction_on with
            | empty => simpa using continuous_const
            | @insert j s' hj ihs =>
              simp only [Finset.sum_insert hj]
              exact (ht j (Finset.mem_insert_self j s')).add
                (ihs fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
          exact haux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
        simp only [Finset.sum_insert hm]
        rw [intervalIntegral.integral_add
          ((hf m (Finset.mem_insert_self m s)).intervalIntegrable a b)
          (hcont_rest.intervalIntegrable a b),
          ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
    have h_int_right :
        (∫ x in (0 : ℝ)..(1 : ℝ), Q.eval (x ^ 2)) =
          ∑ m ∈ Finset.range (Q.natDegree + 1),
            Q.coeff m * ∫ x in (0 : ℝ)..(1 : ℝ), x ^ (2 * m) := by
      have hev : ∀ x : ℝ, Q.eval (x ^ 2) =
          ∑ m ∈ Finset.range (Q.natDegree + 1), Q.coeff m * x ^ (2 * m) := fun x ↦ by
        rw [Polynomial.eval_eq_sum_range]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← pow_mul, mul_comm 2 m]
      simp_rw [hev]
      rw [hint_sum _ (fun m x ↦ Q.coeff m * x ^ (2 * m)) (fun m _ ↦ by fun_prop)]
      refine Finset.sum_congr rfl fun m _ ↦ intervalIntegral.integral_const_mul _ _
    rw [h_int_right]
    refine (hsum_s (Finset.range (Q.natDegree + 1))).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n _
    have h_int_left :
        (∫ t in (0 : ℝ)..(2 * Real.pi), Q.eval (normDerivProfile P n t ^ 2)) =
          ∑ m ∈ Finset.range (Q.natDegree + 1),
            Q.coeff m * ∫ t in (0 : ℝ)..(2 * Real.pi), normDerivProfile P n t ^ (2 * m) := by
      have hev : ∀ t : ℝ, Q.eval (normDerivProfile P n t ^ 2) =
          ∑ m ∈ Finset.range (Q.natDegree + 1),
            Q.coeff m * normDerivProfile P n t ^ (2 * m) := fun t ↦ by
        rw [Polynomial.eval_eq_sum_range]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← pow_mul, mul_comm 2 m]
      simp_rw [hev]
      rw [hint_sum _ (fun m t ↦ Q.coeff m * normDerivProfile P n t ^ (2 * m)) fun m _ ↦
        continuous_const.mul ((continuous_normDerivProfile P n).pow (2 * m))]
      refine Finset.sum_congr rfl fun m _ ↦ intervalIntegral.integral_const_mul _ _
    rw [h_int_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hcont_test : ∀ Φ : ℝ → ℝ, ContinuousOn Φ (Set.Icc 0 2) →
      Filter.Tendsto
        (fun n : ℕ ↦
          (1 / (2 * Real.pi)) *
            ∫ t in (0 : ℝ)..(2 * Real.pi), Φ (normDerivProfile P n t ^ 2))
        Filter.atTop (nhds (∫ x in (0 : ℝ)..(1 : ℝ), Φ (x ^ 2))) := by
    intro Φ hΦ
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨Q, hQ⟩ := exists_polynomial_near_of_continuousOn 0 2 Φ hΦ (ε / 6) (by positivity)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hpoly_test Q) (ε / 6) (by positivity)
    refine ⟨max (max 1 N₀) N₁, fun n hn ↦ ?_⟩
    have hn_base : max 1 N₀ ≤ n := (le_max_left _ _).trans hn
    have hQ_int := hN₁ n ((le_max_right _ _).trans hn)
    have hcont_Φf : ContinuousOn (fun t : ℝ ↦ Φ (normDerivProfile P n t ^ 2))
        (Set.Icc 0 (2 * Real.pi)) :=
      hΦ.comp ((continuous_normDerivProfile P n).pow 2).continuousOn fun t _ ↦ hf_sq_mem n hn_base t
    have hcont_Qf : ContinuousOn (fun t : ℝ ↦ Q.eval (normDerivProfile P n t ^ 2))
        (Set.Icc 0 (2 * Real.pi)) :=
      (Q.continuous.comp ((continuous_normDerivProfile P n).pow 2)).continuousOn
    have hdiff1 :
        |((1 / (2 * Real.pi)) *
            ∫ t in (0 : ℝ)..(2 * Real.pi), Φ (normDerivProfile P n t ^ 2)) -
          ((1 / (2 * Real.pi)) *
            ∫ t in (0 : ℝ)..(2 * Real.pi), Q.eval (normDerivProfile P n t ^ 2))| ≤ ε / 6 := by
      rw [← mul_sub, ← intervalIntegral.integral_sub
        (hcont_Φf.intervalIntegrable_of_Icc Real.two_pi_pos.le)
        (hcont_Qf.intervalIntegrable_of_Icc Real.two_pi_pos.le),
        abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
      have habs_int := intervalIntegral.abs_integral_le_integral_abs
        (μ := MeasureTheory.volume) Real.two_pi_pos.le
        (f := fun t : ℝ ↦ Φ (normDerivProfile P n t ^ 2) - Q.eval (normDerivProfile P n t ^ 2))
      have hint_le :
          (∫ t in (0 : ℝ)..(2 * Real.pi),
            |Φ (normDerivProfile P n t ^ 2) - Q.eval (normDerivProfile P n t ^ 2)|) ≤
          (ε / 6) * (2 * Real.pi) := by
        have h1 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) Real.two_pi_pos.le
          ((hcont_Φf.sub hcont_Qf).abs.intervalIntegrable_of_Icc Real.two_pi_pos.le)
          intervalIntegrable_const fun t _ ↦ by
            dsimp only [Pi.sub_apply]
            rw [abs_sub_comm]
            exact (hQ _ (hf_sq_mem n hn_base t)).le
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
        simpa only [Pi.sub_apply] using h1.trans_eq (mul_comm _ _)
      calc
        1 / (2 * Real.pi) *
            |∫ t in (0 : ℝ)..(2 * Real.pi),
              (Φ (normDerivProfile P n t ^ 2) - Q.eval (normDerivProfile P n t ^ 2))|
          ≤ 1 / (2 * Real.pi) * ((ε / 6) * (2 * Real.pi)) :=
            mul_le_mul_of_nonneg_left (habs_int.trans hint_le) (by positivity)
        _ = ε / 6 := by field_simp [Real.two_pi_pos.ne']
    have hx_mem : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ^ 2 ∈ Set.Icc (0 : ℝ) 2 := fun x hx ↦
      ⟨sq_nonneg x, by nlinarith [hx.1, hx.2]⟩
    have hcont_Φx : ContinuousOn (fun x : ℝ ↦ Φ (x ^ 2)) (Set.Icc 0 1) :=
      hΦ.comp (continuous_pow 2).continuousOn hx_mem
    have hcont_Qx : ContinuousOn (fun x : ℝ ↦ Q.eval (x ^ 2)) (Set.Icc 0 1) :=
      (Q.continuous.comp (continuous_pow 2)).continuousOn
    have hdiff2 :
        |(∫ x in (0 : ℝ)..(1 : ℝ), Q.eval (x ^ 2)) -
          ∫ x in (0 : ℝ)..(1 : ℝ), Φ (x ^ 2)| ≤ ε / 6 := by
      rw [← intervalIntegral.integral_sub
        (hcont_Qx.intervalIntegrable_of_Icc zero_le_one)
        (hcont_Φx.intervalIntegrable_of_Icc zero_le_one)]
      have habs_int := intervalIntegral.abs_integral_le_integral_abs
        (μ := MeasureTheory.volume) zero_le_one
        (f := fun x : ℝ ↦ Q.eval (x ^ 2) - Φ (x ^ 2))
      have hint_le :
          (∫ x in (0 : ℝ)..(1 : ℝ), |Q.eval (x ^ 2) - Φ (x ^ 2)|) ≤ ε / 6 := by
        have h1 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
          ((hcont_Qx.sub hcont_Φx).abs.intervalIntegrable_of_Icc zero_le_one)
          intervalIntegrable_const fun x hx ↦ by
            dsimp only [Pi.sub_apply]
            exact (hQ _ (hx_mem x hx)).le
        simpa [intervalIntegral.integral_const, smul_eq_mul] using h1
      exact habs_int.trans hint_le
    rw [Real.dist_eq] at hQ_int ⊢
    have htri1 := abs_add_le
      (((1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), Φ (normDerivProfile P n t ^ 2)) -
        ((1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), Q.eval (normDerivProfile P n t ^ 2)))
      (((1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), Q.eval (normDerivProfile P n t ^ 2)) -
        ∫ x in (0 : ℝ)..(1 : ℝ), Φ (x ^ 2))
    rw [sub_add_sub_cancel] at htri1
    have htri2 := abs_add_le
      (((1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), Q.eval (normDerivProfile P n t ^ 2)) -
        ∫ x in (0 : ℝ)..(1 : ℝ), Q.eval (x ^ 2))
      ((∫ x in (0 : ℝ)..(1 : ℝ), Q.eval (x ^ 2)) - ∫ x in (0 : ℝ)..(1 : ℝ), Φ (x ^ 2))
    rw [sub_add_sub_cancel] at htri2
    linarith
  have hnum :
      Filter.Tendsto
        (fun n : ℕ ↦
          (1 / (2 * Real.pi * (n : ℝ) ^ q * ((n : ℝ) + 1) ^ (q / 2))) *
            ∫ t in (0 : ℝ)..(2 * Real.pi),
              ‖(P n).derivative.eval (Complex.exp (t * Complex.I))‖ ^ q)
        Filter.atTop (nhds (1 / (q + 1))) := by
    have hΦ : ContinuousOn (fun s : ℝ ↦ s ^ (q / 2)) (Set.Icc 0 2) :=
      (Real.continuous_rpow_const (by positivity)).continuousOn
    have ht := hcont_test (fun s : ℝ ↦ s ^ (q / 2)) hΦ
    have hint_xq : (∫ x in (0 : ℝ)..(1 : ℝ), (x ^ 2) ^ (q / 2)) = 1 / (q + 1) := by
      have hcongr : (∫ x in (0 : ℝ)..(1 : ℝ), (x ^ 2) ^ (q / 2)) =
          ∫ x in (0 : ℝ)..(1 : ℝ), x ^ q := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at hx
        rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx.1]
        congr 1; push_cast; ring
      rw [hcongr, integral_rpow (Or.inl (by linarith)), Real.one_rpow,
        Real.zero_rpow (by linarith)]
      ring
    rw [hint_xq] at ht
    refine ht.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hcongr :
        (∫ t in (0 : ℝ)..(2 * Real.pi), (normDerivProfile P n t ^ 2) ^ (q / 2)) =
        ∫ t in (0 : ℝ)..(2 * Real.pi), normDerivProfile P n t ^ q := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (normDerivProfile_nonneg P n t)]
      congr 1; push_cast; ring
    rw [hcongr]
    simp_rw [normDerivProfile_rpow_eq P hn q]
    rw [intervalIntegral.integral_const_mul, ← mul_assoc]
    congr 1
    field_simp [Real.two_pi_pos.ne', hn_pos.ne', hn1_pos.ne']
  have hden :
      Filter.Tendsto
        (fun n : ℕ ↦
          (1 / (2 * Real.pi * ((n : ℝ) + 1) ^ (q / 2))) *
            ∫ t in (0 : ℝ)..(2 * Real.pi),
              ‖(P n).eval (Complex.exp (t * Complex.I))‖ ^ q)
        Filter.atTop (nhds 1) := by
    have hlow : Filter.Tendsto (fun n : ℕ ↦ (1 - (P n).circleFlatDeviation) ^ q)
        Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 - (P n).circleFlatDeviation)
          Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub hU.2
      have h2 := ((Real.continuous_rpow_const hq.le).tendsto 1).comp h1
      rwa [Real.one_rpow] at h2
    have hupp : Filter.Tendsto (fun n : ℕ ↦ (1 + (P n).circleFlatDeviation) ^ q)
        Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 + (P n).circleFlatDeviation)
          Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.add hU.2
      have h2 := ((Real.continuous_rpow_const hq.le).tendsto 1).comp h1
      rwa [Real.one_rpow] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (max 1 N₀)] with n hn
      have hKn := mem_kahanePolynomials_iff.mp (hK n)
      have hs_pos : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hδn : (P n).circleFlatDeviation ≤ 1 / 4 := hδ_le n hn
      have hpt : ∀ t : ℝ,
          ((1 - (P n).circleFlatDeviation) * √((n : ℝ) + 1)) ^ q ≤
            ‖(P n).eval (Complex.exp (t * Complex.I))‖ ^ q := fun t ↦ by
        have hz_mem : Complex.exp (t * Complex.I) ∈ Metric.sphere (0 : ℂ) 1 := by
          simp [Complex.norm_exp_ofReal_mul_I]
        have habs := abs_norm_eval_div_l2Norm_sub_one_le (p := P n) hz_mem
        rw [hKn.l2Norm_eq_sqrt] at habs
        have h1 : 1 - (P n).circleFlatDeviation ≤
            ‖(P n).eval (Complex.exp (t * Complex.I))‖ / √((n : ℝ) + 1) := by
          linarith [(abs_le.mp habs).1]
        have h2 := (le_div_iff₀ hs_pos).mp h1
        exact Real.rpow_le_rpow (by nlinarith) h2 hq.le
      have hcont_p : Continuous fun t : ℝ ↦ ‖(P n).eval (Complex.exp (t * Complex.I))‖ ^ q :=
        (Real.continuous_rpow_const hq.le).comp (by fun_prop)
      have hint := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) Real.two_pi_pos.le
        intervalIntegrable_const (hcont_p.intervalIntegrable _ _) fun t _ ↦ hpt t
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        Real.mul_rpow (by linarith) hs_pos.le, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hn1_pos.le, show (1 / 2 : ℝ) * q = q / 2 by ring] at hint
      calc
        (1 - (P n).circleFlatDeviation) ^ q
          = (1 / (2 * Real.pi * ((n : ℝ) + 1) ^ (q / 2))) *
              (2 * Real.pi * ((1 - (P n).circleFlatDeviation) ^ q * ((n : ℝ) + 1) ^ (q / 2))) := by
            field_simp [Real.two_pi_pos.ne', (Real.rpow_pos_of_pos hn1_pos (q / 2)).ne']
        _ ≤ (1 / (2 * Real.pi * ((n : ℝ) + 1) ^ (q / 2))) *
              ∫ t in (0 : ℝ)..(2 * Real.pi),
                ‖(P n).eval (Complex.exp (t * Complex.I))‖ ^ q :=
            mul_le_mul_of_nonneg_left hint (by positivity)
    · filter_upwards [Filter.eventually_ge_atTop (max 1 N₀)] with n hn
      have hKn := mem_kahanePolynomials_iff.mp (hK n)
      have hs_pos : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hpt : ∀ t : ℝ,
          ‖(P n).eval (Complex.exp (t * Complex.I))‖ ^ q ≤
            ((1 + (P n).circleFlatDeviation) * √((n : ℝ) + 1)) ^ q := fun t ↦ by
        have hz_mem : Complex.exp (t * Complex.I) ∈ Metric.sphere (0 : ℂ) 1 := by
          simp [Complex.norm_exp_ofReal_mul_I]
        have habs := abs_norm_eval_div_l2Norm_sub_one_le (p := P n) hz_mem
        rw [hKn.l2Norm_eq_sqrt] at habs
        have h1 : ‖(P n).eval (Complex.exp (t * Complex.I))‖ / √((n : ℝ) + 1) ≤
            1 + (P n).circleFlatDeviation := by
          linarith [(abs_le.mp habs).2]
        have h2 := (div_le_iff₀ hs_pos).mp h1
        exact Real.rpow_le_rpow (norm_nonneg _) h2 hq.le
      have hcont_p : Continuous fun t : ℝ ↦ ‖(P n).eval (Complex.exp (t * Complex.I))‖ ^ q :=
        (Real.continuous_rpow_const hq.le).comp (by fun_prop)
      have hint := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) Real.two_pi_pos.le
        (hcont_p.intervalIntegrable _ _) intervalIntegrable_const fun t _ ↦ hpt t
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        Real.mul_rpow (by linarith [(P n).circleFlatDeviation_nonneg]) hs_pos.le,
        Real.sqrt_eq_rpow, ← Real.rpow_mul hn1_pos.le, show (1 / 2 : ℝ) * q = q / 2 by ring] at hint
      calc
        (1 / (2 * Real.pi * ((n : ℝ) + 1) ^ (q / 2))) *
            ∫ t in (0 : ℝ)..(2 * Real.pi),
              ‖(P n).eval (Complex.exp (t * Complex.I))‖ ^ q
          ≤ (1 / (2 * Real.pi * ((n : ℝ) + 1) ^ (q / 2))) *
              (2 * Real.pi * ((1 + (P n).circleFlatDeviation) ^ q * ((n : ℝ) + 1) ^ (q / 2))) :=
            mul_le_mul_of_nonneg_left hint (by positivity)
        _ = (1 + (P n).circleFlatDeviation) ^ q := by
            field_simp [Real.two_pi_pos.ne', (Real.rpow_pos_of_pos hn1_pos (q / 2)).ne']
  have hdiv := hnum.div hden one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  dsimp only [Pi.div_apply]
  have hcongr_num :
      (∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖(P n).derivative.eval (Complex.exp (t * Complex.I))‖ ^ q) =
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖(P n).derivative.eval (Complex.exp (Complex.I * t))‖ ^ q :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [mul_comm]
  rw [hcongr_num]
  field_simp [Real.two_pi_pos.ne', (Real.rpow_pos_of_pos hn_pos q).ne',
    (Real.rpow_pos_of_pos hn1_pos (q / 2)).ne']

/-- **Erdélyi's uniform $L^\infty$ Bernstein factor for ultraflat Kahane sequences**: for any
ultraflat sequence $(P_n)_{n \ge 0}$ with $P_n \in \mathcal{K}_n$,
$\lim_{n \to \infty} \frac{\|P_n'\|_{\mathbb{T}}}{n \|P_n\|_{\mathbb{T}}} = 1$. -/
theorem tendsto_circleSupNorm_derivative_div_of_isUltraflat_kahane {P : ℕ → ℂ[X]}
    (hK : ∀ n : ℕ, P n ∈ kahanePolynomials n) (hU : IsUltraflat P) :
    Filter.Tendsto
      (fun n : ℕ ↦ (P n).derivative.circleSupNorm / ((n : ℝ) * (P n).circleSupNorm))
      Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_le_eps : δ ≤ ε / 2 := min_le_left _ _
  have h1mδ_pos : 0 < 1 - δ := by linarith
  have hquad_bern : ∀ k : ℕ,
      1 + (k : ℝ) * δ + ((k : ℝ) * ((k : ℝ) - 1) / 2) * δ ^ 2 ≤ (1 + δ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep :
          (1 + (k : ℝ) * δ + ((k : ℝ) * ((k : ℝ) - 1) / 2) * δ ^ 2) * (1 + δ) ≤
            (1 + δ) ^ (k + 1) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right ih (by linarith)
      have hnonneg_cub : 0 ≤ ((k : ℝ) * ((k : ℝ) - 1) / 2) * δ ^ 3 := by
        have hk1 : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
          cases k with
          | zero => simp
          | succ k' =>
            have : (0 : ℝ) ≤ (k' : ℝ) := Nat.cast_nonneg k'
            push_cast
            nlinarith
        positivity
      calc
        1 + ((k + 1 : ℕ) : ℝ) * δ +
            (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2) * δ ^ 2
          = (1 + (k : ℝ) * δ + ((k : ℝ) * ((k : ℝ) - 1) / 2) * δ ^ 2) * (1 + δ) -
              ((k : ℝ) * ((k : ℝ) - 1) / 2) * δ ^ 3 := by
            push_cast
            ring
        _ ≤ (1 + (k : ℝ) * δ + ((k : ℝ) * ((k : ℝ) - 1) / 2) * δ ^ 2) * (1 + δ) := by
            linarith
        _ ≤ (1 + δ) ^ (k + 1) := hstep
  obtain ⟨m, hm1, hm_bern⟩ : ∃ m : ℕ, 1 ≤ m ∧
      (1 - δ) ^ (2 * m) ≤ 1 / (2 * (m : ℝ) + 1) := by
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / δ ^ 2 + 1)
    let m : ℕ := max 1 m₀
    refine ⟨m, le_max_left 1 m₀, ?_⟩
    have hm_gt : 1 / δ ^ 2 + 1 < m := hm₀.trans_le (Nat.cast_le.mpr (le_max_right 1 m₀))
    have hmul : 2 < (2 * (m : ℝ) - 1) * δ ^ 2 := by
      have h1 : 1 / δ ^ 2 < (m : ℝ) - 1 := by linarith
      have h2 : 1 < ((m : ℝ) - 1) * δ ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hδ_pos)).mp h1
      nlinarith [sq_pos_of_pos hδ_pos]
    have hbern := hquad_bern (2 * m)
    have h2m : 2 * (m : ℝ) + 1 ≤ (1 + δ) ^ (2 * m) := by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (le_max_left 1 m₀)
      have hquad_ge : 2 * (m : ℝ) ≤ (2 * (m : ℝ)) * (2 * (m : ℝ) - 1) / 2 * δ ^ 2 := by
        calc
          2 * (m : ℝ) = (m : ℝ) * 2 := by ring
          _ ≤ (m : ℝ) * ((2 * (m : ℝ) - 1) * δ ^ 2) :=
              mul_le_mul_of_nonneg_left hmul.le hm_pos.le
          _ = (2 * (m : ℝ)) * (2 * (m : ℝ) - 1) / 2 * δ ^ 2 := by ring
      have hlin_ge : 0 ≤ 2 * (m : ℝ) * δ := by positivity
      push_cast at hbern
      linarith
    have hprod_le : ((1 - δ) * (1 + δ)) ^ (2 * m) ≤ 1 := by
      refine pow_le_one₀ (by positivity) ?_
      nlinarith
    rw [mul_pow] at hprod_le
    have h1pδ_pow_pos : 0 < (1 + δ) ^ (2 * m) := by positivity
    calc
      (1 - δ) ^ (2 * m) ≤ 1 / (1 + δ) ^ (2 * m) := (le_div_iff₀ h1pδ_pow_pos).mpr hprod_le
      _ ≤ 1 / (2 * (m : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) h2m
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm1
    linarith
  have hmoment := tendsto_integral_norm_derivative_pow_even_of_isUltraflat_kahane hK hU m
  have hrpow_t :
      Filter.Tendsto
        (fun n : ℕ ↦
          ((1 / (2 * Real.pi * (n : ℝ) ^ (2 * m) * ((n : ℝ) + 1) ^ m)) *
              ∫ t in (0 : ℝ)..(2 * Real.pi),
                ‖(P n).derivative.eval (Complex.exp (t * Complex.I))‖ ^ (2 * m)) ^
            ((2 * (m : ℝ))⁻¹))
        Filter.atTop (nhds ((1 / (2 * (m : ℝ) + 1)) ^ ((2 * (m : ℝ))⁻¹))) :=
    ((Real.continuous_rpow_const (inv_nonneg.mpr h2m_pos.le)).tendsto
      (1 / (2 * (m : ℝ) + 1))).comp hmoment
  have hsup_ratio :
      Filter.Tendsto (fun n : ℕ ↦ (P n).circleSupNorm / √((n : ℝ) + 1))
        Filter.atTop (nhds 1) := by
    have h1 := hU.tendsto_circleSupNorm_div_l2Norm
    refine h1.congr fun n ↦ ?_
    rw [(mem_kahanePolynomials_iff.mp (hK n)).l2Norm_eq_sqrt]
  have hquot_t :
      Filter.Tendsto
        (fun n : ℕ ↦
          (((1 / (2 * Real.pi * (n : ℝ) ^ (2 * m) * ((n : ℝ) + 1) ^ m)) *
              ∫ t in (0 : ℝ)..(2 * Real.pi),
                ‖(P n).derivative.eval (Complex.exp (t * Complex.I))‖ ^ (2 * m)) ^
            ((2 * (m : ℝ))⁻¹)) /
          ((P n).circleSupNorm / √((n : ℝ) + 1)))
        Filter.atTop (nhds ((1 / (2 * (m : ℝ) + 1)) ^ ((2 * (m : ℝ))⁻¹))) := by
    have hdiv := hrpow_t.div hsup_ratio one_ne_zero
    rwa [div_one] at hdiv
  have hbase_ge : 1 - δ ≤ (1 / (2 * (m : ℝ) + 1)) ^ ((2 * (m : ℝ))⁻¹) := by
    have h1 := Real.rpow_le_rpow (by positivity) hm_bern (inv_nonneg.mpr h2m_pos.le)
    have hexp : ((2 * m : ℕ) : ℝ) * (2 * (m : ℝ))⁻¹ = 1 := by
      push_cast
      exact mul_inv_cancel₀ h2m_pos.ne'
    rwa [← Real.rpow_natCast (1 - δ) (2 * m), ← Real.rpow_mul h1mδ_pos.le, hexp,
      Real.rpow_one] at h1
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hquot_t (ε / 2) (by positivity)
  refine ⟨max 1 N₁, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 N₁).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hKn := mem_kahanePolynomials_iff.mp (hK n)
  have hs_pos : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsup_pos : 0 < (P n).circleSupNorm := lt_of_lt_of_le hs_pos hKn.sqrt_le_circleSupNorm
  have hupp : (P n).derivative.circleSupNorm / ((n : ℝ) * (P n).circleSupNorm) ≤ 1 := by
    rw [div_le_one (mul_pos hn_pos hsup_pos)]
    exact circleSupNorm_derivative_le hKn.2
  have hpt : ∀ t : ℝ,
      ‖(P n).derivative.eval (Complex.exp (t * Complex.I))‖ ^ (2 * m) ≤
        (P n).derivative.circleSupNorm ^ (2 * m) := fun t ↦
    pow_le_pow_left₀ (norm_nonneg _)
      (norm_eval_le_circleSupNorm_of_norm_le_one (Complex.norm_exp_ofReal_mul_I t).le) _
  have hcont_d : Continuous fun t : ℝ ↦
      ‖(P n).derivative.eval (Complex.exp (t * Complex.I))‖ ^ (2 * m) := by fun_prop
  have hint := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) Real.two_pi_pos.le
    (hcont_d.intervalIntegrable _ _) intervalIntegrable_const fun t _ ↦ hpt t
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
  have hmom_le :
      (1 / (2 * Real.pi * (n : ℝ) ^ (2 * m) * ((n : ℝ) + 1) ^ m)) *
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖(P n).derivative.eval (Complex.exp (t * Complex.I))‖ ^ (2 * m) ≤
        ((P n).derivative.circleSupNorm / ((n : ℝ) * √((n : ℝ) + 1))) ^ (2 * m) := by
    calc
      (1 / (2 * Real.pi * (n : ℝ) ^ (2 * m) * ((n : ℝ) + 1) ^ m)) *
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖(P n).derivative.eval (Complex.exp (t * Complex.I))‖ ^ (2 * m)
        ≤ (1 / (2 * Real.pi * (n : ℝ) ^ (2 * m) * ((n : ℝ) + 1) ^ m)) *
            (2 * Real.pi * (P n).derivative.circleSupNorm ^ (2 * m)) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ = ((P n).derivative.circleSupNorm / ((n : ℝ) * √((n : ℝ) + 1))) ^ (2 * m) := by
          rw [div_pow, mul_pow,
            show √((n : ℝ) + 1) ^ (2 * m) = (√((n : ℝ) + 1) ^ 2) ^ m by rw [pow_mul],
            Real.sq_sqrt (by positivity)]
          field_simp [Real.two_pi_pos.ne', hn_pos.ne', (by positivity : ((n : ℝ) + 1) ≠ 0)]
  have hrpow_le :
      ((1 / (2 * Real.pi * (n : ℝ) ^ (2 * m) * ((n : ℝ) + 1) ^ m)) *
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖(P n).derivative.eval (Complex.exp (t * Complex.I))‖ ^ (2 * m)) ^
        ((2 * (m : ℝ))⁻¹) ≤
      (P n).derivative.circleSupNorm / ((n : ℝ) * √((n : ℝ) + 1)) := by
    have hnonneg :
        0 ≤ (1 / (2 * Real.pi * (n : ℝ) ^ (2 * m) * ((n : ℝ) + 1) ^ m)) *
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖(P n).derivative.eval (Complex.exp (t * Complex.I))‖ ^ (2 * m) :=
      mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ by positivity)
    have h1 := Real.rpow_le_rpow hnonneg hmom_le (inv_nonneg.mpr h2m_pos.le)
    have hexp : ((2 * m : ℕ) : ℝ) * (2 * (m : ℝ))⁻¹ = 1 := by
      push_cast
      exact mul_inv_cancel₀ h2m_pos.ne'
    have hbase_rhs :
        (((P n).derivative.circleSupNorm / ((n : ℝ) * √((n : ℝ) + 1))) ^ (2 * m)) ^
          ((2 * (m : ℝ))⁻¹) =
        (P n).derivative.circleSupNorm / ((n : ℝ) * √((n : ℝ) + 1)) := by
      rw [← Real.rpow_natCast _ (2 * m),
        ← Real.rpow_mul (div_nonneg (circleSupNorm_nonneg _) (mul_pos hn_pos hs_pos).le),
        hexp, Real.rpow_one]
    exact h1.trans_eq hbase_rhs
  have hrel_id :
      ((P n).derivative.circleSupNorm / ((n : ℝ) * √((n : ℝ) + 1))) /
        ((P n).circleSupNorm / √((n : ℝ) + 1)) =
      (P n).derivative.circleSupNorm / ((n : ℝ) * (P n).circleSupNorm) := by
    field_simp [hn_pos.ne', hs_pos.ne', hsup_pos.ne']
  have hlow_quot :
      (((1 / (2 * Real.pi * (n : ℝ) ^ (2 * m) * ((n : ℝ) + 1) ^ m)) *
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖(P n).derivative.eval (Complex.exp (t * Complex.I))‖ ^ (2 * m)) ^
        ((2 * (m : ℝ))⁻¹)) /
      ((P n).circleSupNorm / √((n : ℝ) + 1)) ≤
      (P n).derivative.circleSupNorm / ((n : ℝ) * (P n).circleSupNorm) := by
    rw [← hrel_id]
    exact div_le_div_of_nonneg_right hrpow_le (by positivity)
  have hd := hN₁ n ((le_max_right 1 N₁).trans hn)
  rw [Real.dist_eq, abs_lt] at hd
  rw [Real.dist_eq, abs_lt]
  refine ⟨by linarith [hd.1], by linarith⟩

end BernsteinFactors

/-! ### Sharpness Counterexamples for Coefficient Unimodularity and Ultraflatness -/

section Sharpness

/-- The ultraflat trinomial $R_n(X) = 1 + \sqrt{n + 1}\,X^{\lfloor n/2 \rfloor} + X^n \in
\mathbb{C}[X]$, demonstrating that intermediate-coefficient unimodularity cannot be dropped from
Erdélyi's Bernstein factor asymptotics. -/
@[expose]
def bernsteinSharpnessTrinomial (n : ℕ) : ℂ[X] :=
  1 + C (√((n : ℝ) + 1) : ℂ) * X ^ (n / 2) + X ^ n

/-- Unfolding equation for `Polynomial.bernsteinSharpnessTrinomial`. -/
theorem bernsteinSharpnessTrinomial_def (n : ℕ) :
    bernsteinSharpnessTrinomial n =
      1 + C (√((n : ℝ) + 1) : ℂ) * X ^ (n / 2) + X ^ n := rfl

@[simp, grind =]
theorem eval_bernsteinSharpnessTrinomial (n : ℕ) (z : ℂ) :
    (bernsteinSharpnessTrinomial n).eval z =
      1 + (√((n : ℝ) + 1) : ℂ) * z ^ (n / 2) + z ^ n := by
  simp [bernsteinSharpnessTrinomial_def]

@[simp, grind =]
theorem coeff_bernsteinSharpnessTrinomial_of_three_le {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    (bernsteinSharpnessTrinomial n).coeff k =
      if k = 0 then 1
      else if k = n / 2 then (√((n : ℝ) + 1) : ℂ)
      else if k = n then 1
      else 0 := by
  have h1 : 0 < n / 2 := by omega
  have h2 : n / 2 < n := by omega
  rw [bernsteinSharpnessTrinomial_def]
  simp only [coeff_add, coeff_one, coeff_C_mul, coeff_X_pow]
  split_ifs <;> first | omega | simp

private lemma bernsteinSharpnessTrinomial_ne_zero (n : ℕ) :
    bernsteinSharpnessTrinomial n ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : ℂ[X] ↦ p.coeff n) h0
  rcases Nat.lt_or_ge n 3 with hlt | hge
  · interval_cases n <;> simp [bernsteinSharpnessTrinomial_def, coeff_one, coeff_X_pow] at hc
    norm_num at hc
  · rw [coeff_bernsteinSharpnessTrinomial_of_three_le hge n] at hc
    have h1 : n ≠ 0 := by omega
    have h2 : n ≠ n / 2 := by omega
    simp [h1, h2] at hc

private lemma sq_l2Norm_bernsteinSharpnessTrinomial_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (bernsteinSharpnessTrinomial n).l2Norm ^ 2 = (n : ℝ) + 3 := by
  have hsupp : (bernsteinSharpnessTrinomial n).support ⊆ Finset.range (n + 1) := by
    intro k hk
    rw [Finset.mem_range, Nat.lt_succ_iff]
    by_contra! hgt
    rw [mem_support_iff, coeff_bernsteinSharpnessTrinomial_of_three_le hn] at hk
    have : k ≠ 0 ∧ k ≠ n / 2 ∧ k ≠ n := ⟨by omega, by omega, by omega⟩
    simp [this.1, this.2.1, this.2.2] at hk
  rw [(bernsteinSharpnessTrinomial n).sq_l2Norm_eq_sum_of_support_subset hsupp]
  have h0_mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hm_mem : n / 2 ∈ (Finset.range (n + 1)).erase 0 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  have hn_mem : n ∈ ((Finset.range (n + 1)).erase 0).erase (n / 2) :=
    Finset.mem_erase.mpr
      ⟨by omega, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩⟩
  rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ hm_mem,
    ← Finset.add_sum_erase _ _ hn_mem]
  have hrest :
      ∑ k ∈ (((Finset.range (n + 1)).erase 0).erase (n / 2)).erase n,
        ‖(bernsteinSharpnessTrinomial n).coeff k‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp only [Finset.mem_erase] at hk
    rw [coeff_bernsteinSharpnessTrinomial_of_three_le hn k]
    simp [hk.2.2.1, hk.2.1, hk.1]
  rw [hrest, add_zero, coeff_bernsteinSharpnessTrinomial_of_three_le hn 0,
    coeff_bernsteinSharpnessTrinomial_of_three_le hn (n / 2),
    coeff_bernsteinSharpnessTrinomial_of_three_le hn n]
  have h1 : n / 2 ≠ 0 := by omega
  have h2 : n ≠ 0 := by omega
  have h3 : n ≠ n / 2 := by omega
  simp only [↓reduceIte, h1, h2, h3, norm_one, one_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  ring

/-- The trinomial sequence $R_n(X) = 1 + \sqrt{n + 1}\,X^{\lfloor n/2 \rfloor} + X^n$ is
ultraflat on the unit circle. -/
theorem isUltraflat_bernsteinSharpnessTrinomial : IsUltraflat bernsteinSharpnessTrinomial := by
  rw [isUltraflat_def]
  refine ⟨Filter.Eventually.of_forall bernsteinSharpnessTrinomial_ne_zero, ?_⟩
  have hbound : Filter.Tendsto (fun n : ℕ ↦ 4 / √((n : ℝ) + 3)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  have hL : (bernsteinSharpnessTrinomial n).l2Norm = √((n : ℝ) + 3) := by
    rw [← Real.sqrt_sq (bernsteinSharpnessTrinomial n).l2Norm_nonneg,
      sq_l2Norm_bernsteinSharpnessTrinomial_of_three_le hn]
  have hs3_pos : 0 < √((n : ℝ) + 3) := Real.sqrt_pos.mpr (by positivity)
  have hs1_le : √((n : ℝ) + 1) ≤ √((n : ℝ) + 3) := Real.sqrt_le_sqrt (by linarith)
  have hs_diff : √((n : ℝ) + 3) - √((n : ℝ) + 1) ≤ 2 := by
    have hsq : √((n : ℝ) + 3) ^ 2 ≤ (√((n : ℝ) + 1) + 2) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt (by positivity)]
      linarith [Real.sqrt_nonneg ((n : ℝ) + 1)]
    have hle := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp hsq
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (bernsteinSharpnessTrinomial n).circleFlatDeviation_nonneg,
    circleFlatDeviation_def]
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨z, hz, rfl⟩
  dsimp only
  have hz1 : ‖z‖ = 1 := by simpa using hz
  rw [hL, eval_bernsteinSharpnessTrinomial]
  have hmid : ‖(√((n : ℝ) + 1) : ℂ) * z ^ (n / 2)‖ = √((n : ℝ) + 1) := by
    rw [norm_mul, norm_pow, hz1, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  have hdiff_z : |‖1 + (√((n : ℝ) + 1) : ℂ) * z ^ (n / 2) + z ^ n‖ - √((n : ℝ) + 1)| ≤ 2 := by
    have h1 := abs_norm_sub_norm_le
      (1 + (√((n : ℝ) + 1) : ℂ) * z ^ (n / 2) + z ^ n)
      ((√((n : ℝ) + 1) : ℂ) * z ^ (n / 2))
    have heq : 1 + (√((n : ℝ) + 1) : ℂ) * z ^ (n / 2) + z ^ n -
        (√((n : ℝ) + 1) : ℂ) * z ^ (n / 2) = 1 + z ^ n := by ring
    rw [heq, hmid] at h1
    have h2 : ‖1 + z ^ n‖ ≤ 2 := by
      calc
        ‖1 + z ^ n‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ n‖ := norm_add_le _ _
        _ = 2 := by simp [hz1]; norm_num
    exact h1.trans h2
  have h_eq1 : (-(4 / √((n : ℝ) + 3)) + 1) * √((n : ℝ) + 3) = √((n : ℝ) + 3) - 4 := by
    rw [add_mul, neg_mul, one_mul, div_mul_cancel₀ _ hs3_pos.ne']
    ring
  have h_eq2 : (4 / √((n : ℝ) + 3) + 1) * √((n : ℝ) + 3) = √((n : ℝ) + 3) + 4 := by
    rw [add_mul, one_mul, div_mul_cancel₀ _ hs3_pos.ne']
    ring
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · rw [le_sub_iff_add_le, le_div_iff₀ hs3_pos, h_eq1]
    linarith [(abs_le.mp hdiff_z).1, hs_diff]
  · rw [sub_le_iff_le_add, div_le_iff₀ hs3_pos, h_eq2]
    linarith [(abs_le.mp hdiff_z).2, hs1_le]

private lemma circleSupNorm_bernsteinSharpnessTrinomial_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (bernsteinSharpnessTrinomial n).circleSupNorm = √((n : ℝ) + 1) + 2 := by
  refine le_antisymm ?_ ?_
  · refine circleSupNorm_le_iff.mpr fun z hz ↦ ?_
    rw [eval_bernsteinSharpnessTrinomial]
    calc
      ‖1 + (√((n : ℝ) + 1) : ℂ) * z ^ (n / 2) + z ^ n‖
        ≤ ‖1 + (√((n : ℝ) + 1) : ℂ) * z ^ (n / 2)‖ + ‖z ^ n‖ := norm_add_le _ _
      _ ≤ (‖(1 : ℂ)‖ + ‖(√((n : ℝ) + 1) : ℂ) * z ^ (n / 2)‖) + ‖z ^ n‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = √((n : ℝ) + 1) + 2 := by
          simp [hz, abs_of_nonneg (Real.sqrt_nonneg _)]
          ring
  · have h1 := norm_eval_le_circleSupNorm_of_norm_le_one
      (p := bernsteinSharpnessTrinomial n) (z := 1) (by simp)
    rw [eval_bernsteinSharpnessTrinomial, one_pow, one_pow, mul_one] at h1
    have hreal : (1 : ℂ) + (√((n : ℝ) + 1) : ℂ) + 1 = ((√((n : ℝ) + 1) + 2 : ℝ) : ℂ) := by
      push_cast; ring
    rwa [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1

private lemma circleSupNorm_derivative_bernsteinSharpnessTrinomial_of_three_le {n : ℕ}
    (hn : 3 ≤ n) :
    (bernsteinSharpnessTrinomial n).derivative.circleSupNorm =
      ((n / 2 : ℕ) : ℝ) * √((n : ℝ) + 1) + (n : ℝ) := by
  have hm1 : 1 ≤ n / 2 := by omega
  have hn1 : 1 ≤ n := by omega
  have hderiv_eq : (bernsteinSharpnessTrinomial n).derivative =
      C (((n / 2 : ℕ) : ℂ) * (√((n : ℝ) + 1) : ℂ)) * X ^ (n / 2 - 1) +
        C (n : ℂ) * X ^ (n - 1) := by
    rw [bernsteinSharpnessTrinomial_def, derivative_add, derivative_add, derivative_one, zero_add,
      derivative_C_mul, derivative_X_pow, derivative_X_pow]
    rw [← mul_assoc, ← Polynomial.C_mul, mul_comm (√((n : ℝ) + 1) : ℂ)]
  refine le_antisymm ?_ ?_
  · refine circleSupNorm_le_iff.mpr fun z hz ↦ ?_
    rw [hderiv_eq, eval_add, eval_mul, eval_mul, eval_C, eval_C, eval_pow, eval_pow, eval_X]
    calc
      ‖((n / 2 : ℕ) : ℂ) * (√((n : ℝ) + 1) : ℂ) * z ^ (n / 2 - 1) + (n : ℂ) * z ^ (n - 1)‖
        ≤ ‖((n / 2 : ℕ) : ℂ) * (√((n : ℝ) + 1) : ℂ) * z ^ (n / 2 - 1)‖ +
            ‖(n : ℂ) * z ^ (n - 1)‖ := norm_add_le _ _
      _ = ((n / 2 : ℕ) : ℝ) * √((n : ℝ) + 1) + (n : ℝ) := by
          simp [hz, abs_of_nonneg (Real.sqrt_nonneg _)]
  · have h1 := norm_eval_le_circleSupNorm_of_norm_le_one
      (p := (bernsteinSharpnessTrinomial n).derivative) (z := 1) (by simp)
    have hev1 :
        (bernsteinSharpnessTrinomial n).derivative.eval 1 =
          ((((n / 2 : ℕ) : ℝ) * √((n : ℝ) + 1) + (n : ℝ) : ℝ) : ℂ) := by
      rw [hderiv_eq]
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
      push_cast; ring
    rwa [hev1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1

/-- **Sharpness of coefficient unimodularity ($L^\infty$ Bernstein factor)**: for the ultraflat
trinomial sequence $R_n(X) = 1 + \sqrt{n + 1}\,X^{\lfloor n/2 \rfloor} + X^n$,
$\lim_{n \to \infty} \frac{\|R_n'\|_{\mathbb{T}}}{n \|R_n\|_{\mathbb{T}}} = \frac{1}{2} \ne 1$. -/
theorem tendsto_circleSupNorm_derivative_div_bernsteinSharpnessTrinomial :
    Filter.Tendsto
      (fun n : ℕ ↦
        (bernsteinSharpnessTrinomial n).derivative.circleSupNorm /
          ((n : ℝ) * (bernsteinSharpnessTrinomial n).circleSupNorm))
      Filter.atTop (nhds (1 / 2)) := by
  have hhalf : Filter.Tendsto (fun n : ℕ ↦ ((n / 2 : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds (1 / 2)) := by
    have hlow : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - 1 / (n : ℝ))
        Filter.atTop (nhds (1 / 2)) := by
      have h1 := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
      rwa [sub_zero] at h1
    have hupp : Filter.Tendsto (fun _ : ℕ ↦ (1 / 2 : ℝ)) Filter.atTop (nhds (1 / 2)) :=
      tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsub_eq : (1 / 2 : ℝ) - 1 / (n : ℝ) = ((n : ℝ) - 2) / (2 * (n : ℝ)) := by
        field_simp [hn_pos.ne']
      rw [hsub_eq, div_le_div_iff₀ (by positivity) hn_pos]
      have hnat : n ≤ 2 * (n / 2) + 1 := by omega
      have hreal : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
      nlinarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [div_le_iff₀ hn_pos]
      have hnat : 2 * (n / 2) ≤ n := by omega
      have hreal : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
      linarith
  have hinv_s : Filter.Tendsto (fun n : ℕ ↦ 1 / √((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hnum : Filter.Tendsto
      (fun n : ℕ ↦ ((n / 2 : ℕ) : ℝ) / (n : ℝ) + 1 / √((n : ℝ) + 1))
      Filter.atTop (nhds (1 / 2)) := by
    have h1 := hhalf.add hinv_s
    rwa [add_zero] at h1
  have hden : Filter.Tendsto
      (fun n : ℕ ↦ (1 : ℝ) + 2 / √((n : ℝ) + 1))
      Filter.atTop (nhds 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add (hinv_s.const_mul 2)
    rw [mul_zero, add_zero] at h1
    refine h1.congr fun n ↦ ?_
    ring
  have hquot := hnum.div hden one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  simp only [Pi.div_apply]
  rw [circleSupNorm_derivative_bernsteinSharpnessTrinomial_of_three_le hn,
    circleSupNorm_bernsteinSharpnessTrinomial_of_three_le hn]
  field_simp [hn_pos.ne', hs_pos.ne']

/-- **Sharpness of coefficient unimodularity ($L^2$ Bernstein factor)**: for the ultraflat
trinomial sequence $R_n(X) = 1 + \sqrt{n + 1}\,X^{\lfloor n/2 \rfloor} + X^n$,
$\lim_{n \to \infty} \frac{1}{n^2}
\frac{\int_0^{2\pi} |R_n'(e^{it})|^2\,\mathrm{d}t}{\int_0^{2\pi} |R_n(e^{it})|^2\,\mathrm{d}t}
= \frac{1}{4} \ne \frac{1}{3}$. -/
theorem tendsto_div_integral_norm_derivative_sq_bernsteinSharpnessTrinomial :
    Filter.Tendsto
      (fun n : ℕ ↦
        (1 / (n : ℝ) ^ 2) *
          ((∫ t in (0 : ℝ)..(2 * Real.pi),
              ‖(bernsteinSharpnessTrinomial n).derivative.eval (Complex.exp (t * Complex.I))‖ ^ 2) /
            (∫ t in (0 : ℝ)..(2 * Real.pi),
              ‖(bernsteinSharpnessTrinomial n).eval (Complex.exp (t * Complex.I))‖ ^ 2)))
      Filter.atTop (nhds (1 / 4)) := by
  have hhalf : Filter.Tendsto (fun n : ℕ ↦ ((n / 2 : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds (1 / 2)) := by
    have hlow : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - 1 / (n : ℝ))
        Filter.atTop (nhds (1 / 2)) := by
      have h1 := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
      rwa [sub_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsub_eq : (1 / 2 : ℝ) - 1 / (n : ℝ) = ((n : ℝ) - 2) / (2 * (n : ℝ)) := by
        field_simp [hn_pos.ne']
      rw [hsub_eq, div_le_div_iff₀ (by positivity) hn_pos]
      have hreal : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
      nlinarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [div_le_iff₀ hn_pos]
      have hreal : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
      linarith
  have hratio1 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 3))
      Filter.atTop (nhds 1) := by
    have hsub : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - 2 / ((n : ℝ) + 3))
        Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 3)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub (h0.const_mul 2)
      rw [mul_zero, sub_zero] at h1
      refine h1.congr fun n ↦ ?_
      ring
    refine hsub.congr fun n ↦ ?_
    have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
    field_simp [hn3]; ring
  have hinv3 : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 3)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ (((n / 2 : ℕ) : ℝ) / (n : ℝ)) ^ 2 * (((n : ℝ) + 1) / ((n : ℝ) + 3)) +
        1 / ((n : ℝ) + 3))
      Filter.atTop (nhds (1 / 4)) := by
    have h1 := ((hhalf.pow 2).mul hratio1).add hinv3
    have hval : ((1 / 2 : ℝ) ^ 2 * 1 + 0) = 1 / 4 := by norm_num
    rwa [hval] at h1
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn3_pos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have hparseval : ∀ Q : ℂ[X],
      (∫ t in (0 : ℝ)..(2 * Real.pi), ‖Q.eval (Complex.exp (t * Complex.I))‖ ^ 2) =
        2 * Real.pi * Q.l2Norm ^ 2 := fun Q ↦ by
    have havg := Q.sq_l2Norm_eq_circleAverage
    symm at havg
    rw [Real.circleAverage_def, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ Real.two_pi_pos.ne'] at havg
    have hcongr :
        (∫ t in (0 : ℝ)..(2 * Real.pi), ‖Q.eval (Complex.exp (t * Complex.I))‖ ^ 2) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖Q.eval (circleMap 0 1 θ)‖ ^ 2 :=
      intervalIntegral.integral_congr fun t _ ↦ by simp [circleMap_zero]
    rw [hcongr, havg]
  have hderiv_l2 : (bernsteinSharpnessTrinomial n).derivative.l2Norm ^ 2 =
      ((n / 2 : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1) + (n : ℝ) ^ 2 := by
    have hderiv_eq : (bernsteinSharpnessTrinomial n).derivative =
        C (((n / 2 : ℕ) : ℂ) * (√((n : ℝ) + 1) : ℂ)) * X ^ (n / 2 - 1) +
          C (n : ℂ) * X ^ (n - 1) := by
      rw [bernsteinSharpnessTrinomial_def, derivative_add, derivative_add, derivative_one, zero_add,
        derivative_C_mul, derivative_X_pow, derivative_X_pow]
      rw [← mul_assoc, ← Polynomial.C_mul, mul_comm (√((n : ℝ) + 1) : ℂ)]
    have hne_idx : n / 2 - 1 ≠ n - 1 := by omega
    have hsupp : (bernsteinSharpnessTrinomial n).derivative.support ⊆ {n / 2 - 1, n - 1} := by
      intro k hk
      rw [mem_support_iff, hderiv_eq, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow,
        coeff_X_pow] at hk
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra! hnot
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot.1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot.2] at hk
      simp at hk
    rw [(bernsteinSharpnessTrinomial n).derivative.sq_l2Norm_eq_sum_of_support_subset hsupp,
      Finset.sum_pair hne_idx, hderiv_eq]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, ↓reduceIte, hne_idx, hne_idx.symm, mul_zero,
      add_zero, zero_add, norm_mul, mul_one, Complex.norm_natCast,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  rw [hparseval, hparseval, sq_l2Norm_bernsteinSharpnessTrinomial_of_three_le hn, hderiv_l2]
  field_simp [Real.two_pi_pos.ne', hn_pos.ne', hn3_pos.ne']

/-- **Sharpness of ultraflatness (non-ultraflatness of Dirichlet geometric sums)**: the sequence
$D_n(X) = \sum_{k=0}^n X^k \in \mathcal{L}_n \subseteq \mathcal{K}_n$ is not ultraflat. -/
theorem not_isUltraflat_sum_X_pow :
    ¬ IsUltraflat (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), (X : ℂ[X]) ^ k) := by
  intro hU
  have h1 := hU.tendsto_circleSupNorm_div_l2Norm
  have heq :
      (fun n : ℕ ↦
        (∑ k ∈ Finset.range (n + 1), (X : ℂ[X]) ^ k).circleSupNorm /
          (∑ k ∈ Finset.range (n + 1), (X : ℂ[X]) ^ k).l2Norm) =
      fun n : ℕ ↦ √((n : ℝ) + 1) := by
    ext n
    have hK := isKahanePoly_sum_X_pow n
    have hsup : (∑ k ∈ Finset.range (n + 1), (X : ℂ[X]) ^ k).circleSupNorm = (n : ℝ) + 1 := by
      refine le_antisymm ?_ ?_
      · refine circleSupNorm_le_iff.mpr fun z hz ↦ ?_
        rw [eval_finsetSum]
        calc
          ‖∑ k ∈ Finset.range (n + 1), (X ^ k : ℂ[X]).eval z‖
            ≤ ∑ k ∈ Finset.range (n + 1), ‖(X ^ k : ℂ[X]).eval z‖ := norm_sum_le _ _
          _ = (n : ℝ) + 1 := by simp [hz]
      · have hle := norm_eval_le_circleSupNorm_of_norm_le_one
          (p := ∑ k ∈ Finset.range (n + 1), (X : ℂ[X]) ^ k) (z := 1) (by simp)
        have hev1 :
            (∑ k ∈ Finset.range (n + 1), (X : ℂ[X]) ^ k).eval 1 =
              (((n : ℝ) + 1 : ℝ) : ℂ) := by
          rw [eval_finsetSum]
          simp only [eval_pow, eval_X, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            mul_one, Nat.cast_add, Nat.cast_one]
          push_cast; rfl
        rwa [hev1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hle
    rw [hsup, hK.l2Norm_eq_sqrt]
    have hs_pos : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    rw [div_eq_iff hs_pos.ne', Real.mul_self_sqrt (by positivity)]
  rw [heq] at h1
  have hlim_inf : Filter.Tendsto (fun n : ℕ ↦ √((n : ℝ) + 1)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact not_tendsto_nhds_of_tendsto_atTop hlim_inf 1 h1

/-- **Sharpness of ultraflatness ($L^\infty$ Bernstein factor)**: for every $n \ge 1$, the
Dirichlet geometric polynomial $D_n(X) = \sum_{k=0}^n X^k$ satisfies
$\frac{\|D_n'\|_{\mathbb{T}}}{n \|D_n\|_{\mathbb{T}}} = \frac{1}{2} \ne 1$. -/
theorem circleSupNorm_derivative_div_sum_X_pow {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.range (n + 1), (X : ℂ[X]) ^ k).derivative.circleSupNorm /
      ((n : ℝ) * (∑ k ∈ Finset.range (n + 1), (X : ℂ[X]) ^ k).circleSupNorm) = 1 / 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsup : (∑ k ∈ Finset.range (n + 1), (X : ℂ[X]) ^ k).circleSupNorm = (n : ℝ) + 1 := by
    refine le_antisymm ?_ ?_
    · refine circleSupNorm_le_iff.mpr fun z hz ↦ ?_
      rw [eval_finsetSum]
      calc
        ‖∑ k ∈ Finset.range (n + 1), (X ^ k : ℂ[X]).eval z‖
          ≤ ∑ k ∈ Finset.range (n + 1), ‖(X ^ k : ℂ[X]).eval z‖ := norm_sum_le _ _
        _ = (n : ℝ) + 1 := by simp [hz]
    · have hle := norm_eval_le_circleSupNorm_of_norm_le_one
        (p := ∑ k ∈ Finset.range (n + 1), (X : ℂ[X]) ^ k) (z := 1) (by simp)
      have hev1 :
          (∑ k ∈ Finset.range (n + 1), (X : ℂ[X]) ^ k).eval 1 =
            (((n : ℝ) + 1 : ℝ) : ℂ) := by
        rw [eval_finsetSum]
        simp only [eval_pow, eval_X, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_one, Nat.cast_add, Nat.cast_one]
        push_cast; rfl
      rwa [hev1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hle
  have hderiv_sup :
      (∑ k ∈ Finset.range (n + 1), (X : ℂ[X]) ^ k).derivative.circleSupNorm =
        (n : ℝ) * ((n : ℝ) + 1) / 2 := by
    have hsum_nat : (∑ k ∈ Finset.range (n + 1), (k : ℝ)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
      have h2 := Finset.sum_range_id_mul_two (n + 1)
      rw [Nat.add_sub_cancel] at h2
      have hreal : (∑ k ∈ Finset.range (n + 1), (k : ℝ)) * 2 = ((n + 1) * n : ℕ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast h2
      push_cast at hreal
      linarith
    refine le_antisymm ?_ ?_
    · refine circleSupNorm_le_iff.mpr fun z hz ↦ ?_
      rw [map_sum derivative, eval_finsetSum]
      calc
        ‖∑ k ∈ Finset.range (n + 1), ((X ^ k : ℂ[X]).derivative).eval z‖
          ≤ ∑ k ∈ Finset.range (n + 1), ‖((X ^ k : ℂ[X]).derivative).eval z‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.range (n + 1), (k : ℝ) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp [derivative_X_pow, hz]
        _ = (n : ℝ) * ((n : ℝ) + 1) / 2 := hsum_nat
    · have hle := norm_eval_le_circleSupNorm_of_norm_le_one
        (p := (∑ k ∈ Finset.range (n + 1), (X : ℂ[X]) ^ k).derivative) (z := 1) (by simp)
      have hev1 :
          ((∑ k ∈ Finset.range (n + 1), (X : ℂ[X]) ^ k).derivative).eval 1 =
            (((n : ℝ) * ((n : ℝ) + 1) / 2 : ℝ) : ℂ) := by
        rw [map_sum derivative, eval_finsetSum]
        have h1 :
            (∑ k ∈ Finset.range (n + 1), ((X ^ k : ℂ[X]).derivative).eval (1 : ℂ)) =
              ∑ k ∈ Finset.range (n + 1), (k : ℂ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [derivative_X_pow]
        rw [h1, ← hsum_nat]
        push_cast; rfl
      rwa [hev1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hle
  rw [hsup, hderiv_sup]
  field_simp [hn_pos.ne', (by positivity : ((n : ℝ) + 1) ≠ 0)]

end Sharpness

end Polynomial

end

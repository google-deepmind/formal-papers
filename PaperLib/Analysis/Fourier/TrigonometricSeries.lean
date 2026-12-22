module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.ZetaValues

/-!
# Trigonometric Series, Dirichlet Convergence, and Fourier Sine/Cosine Summations

This module establishes Dirichlet's summation-by-parts convergence criterion in complete normed
spaces and derives exact closed-form evaluations for classical conditionally and absolutely
convergent trigonometric series:

1. **Dirichlet's convergence test** (`Fourier.tendsto_sum_range_smul_of_antitone`): whenever
   `a : ℕ → ℝ` decreases monotonically to `0` and partial sums of `b : ℕ → E` are uniformly bounded
   in a Banach space `E`, `∑ k < n, a k • b k` converges as `n → ∞`.
2. **Sawtooth and odd-harmonic sine series** (`Fourier.tendsto_sum_sin_div`,
   `Fourier.tendsto_sum_sin_odd_div`, `Fourier.tendsto_sum_sin_odd_div_pi_half`): the conditional
   identities `∑_{m=1}^∞ sin (m x) / m = (π - x) / 2` (`0 < x < 2π`) and
   `∑_{n=0}^∞ sin ((2n + 1) θ) / (2n + 1) = π / 4` (`0 < θ < π`), together with the boundary
   value `0` at `θ = 0`.
3. **Higher-order odd-harmonic Bernoulli sums** (`Fourier.hasSum_sin_odd_div_cube`,
   `Fourier.hasSum_cos_odd_div_pow_four`, `Fourier.hasSum_sin_odd_div_pow_five`): exact closed
   polynomial evaluations on `[0, 2]` deduced from `Mathlib.NumberTheory.ZetaValues`.
4. **Hyperbolic sine Fourier series and squared resolvent series**
   (`Fourier.hasSum_sin_div_mul_sq_add`, `Fourier.tendsto_sum_mul_sin_div_sq_add`,
   `Fourier.hasSum_mul_sin_div_sq_add_sq`): exact evaluations of
   `∑_{m=1}^∞ m sin (m x) / (m² + b²)` on `(0, 2π)` and `∑_{m=1}^∞ m sin (m x) / (m² + b²)²` on
   `[0, 2π]` for `b ≠ 0`.

## Main declarations

* `Fourier.tendsto_sum_range_smul_of_antitone`: Dirichlet's test for series `∑ a_k • b_k` in a
  complete normed space.
* `Fourier.tendsto_sum_sin_div`: `∑_{m=1}^∞ sin (m x) / m = (π - x) / 2` for `0 < x < 2π`.
* `Fourier.tendsto_sum_sin_odd_div`, `Fourier.tendsto_sum_sin_odd_div_pi_half`,
  `Fourier.sum_sin_odd_div_pi_half_zero`: odd-harmonic sine series `π / 4` on `(0, π)` / `(0, 2)`
  and vanishing at `0`.
* `Fourier.hasSum_sin_odd_div_cube`, `Fourier.hasSum_cos_odd_div_pow_four`,
  `Fourier.hasSum_sin_odd_div_pow_five`: odd-harmonic sums of orders `3`, `4`, `5` on `[0, 2]`.
* `Fourier.hasSum_sin_div_mul_sq_add`, `Fourier.tendsto_sum_mul_sin_div_sq_add`,
  `Fourier.hasSum_mul_sin_div_sq_add_sq`: hyperbolic sine Fourier series and its `b`-derivative.

## References

* Swagat S. Mishra, Edmund J. Copeland, Anne M. Green, *Eigenvalue formulation of Stochastic
  Inflation and application to large perturbation generating inflationary features*,
  arXiv:2606.00176 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped Real Interval ComplexConjugate

namespace Fourier

/-! ### 1. Dirichlet's Convergence Criterion -/

section DirichletTest

/-- **Dirichlet's convergence criterion** in a complete normed space: if `a : ℕ → ℝ` is antitone
with limit `0` and the partial sums `∑ k ∈ Finset.range n, b k` are uniformly bounded in norm by
`M`, then the partial sums `∑ k ∈ Finset.range n, a k • b k` converge in `E`. -/
theorem tendsto_sum_range_smul_of_antitone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a : ℕ → ℝ} {b : ℕ → E} (ha_anti : Antitone a)
    (ha_tend : Tendsto a atTop (𝓝 0)) {M : ℝ}
    (hb_bdd : ∀ n : ℕ, ‖∑ k ∈ Finset.range n, b k‖ ≤ M) :
    ∃ l : E, Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, a k • b k) atTop (𝓝 l) := by
  have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := fun n ↦
    ha_anti.le_of_tendsto ha_tend n
  have hM_nonneg : 0 ≤ M := by
    have h0 := hb_bdd 0
    simpa using h0
  let B : ℕ → E := fun n ↦ ∑ k ∈ Finset.range n, b k
  let S : ℕ → E := fun n ↦ ∑ k ∈ Finset.range n, a k • b k
  have hcauchy : CauchySeq S := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hlim := Metric.tendsto_atTop.mp (ha_tend.const_mul (2 * M + 1)) ε hε
    obtain ⟨N, hN⟩ := hlim
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]
      exact this n hn m hm (le_of_not_ge hmn)
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · simp [hε]
    · rw [dist_eq_norm]
      have hS_diff : S n - S m = ∑ k ∈ Finset.Ico m n, a k • b k := by
        dsimp [S]
        rw [← Finset.sum_range_add_sum_Ico _ hmn, add_sub_cancel_left]
      have hB_diff : ∀ k, B (k + 1) - B k = b k := fun k ↦ by
        dsimp [B]
        rw [Finset.sum_range_succ, add_sub_cancel_left]
      have hibp : ∑ k ∈ Finset.Ico m n, a k • b k =
          a (n - 1) • B n - a m • B m -
            ∑ k ∈ Finset.Ico m (n - 1), (a (k + 1) - a k) • B (k + 1) := by
        simpa [B] using Finset.sum_Ico_by_parts a b hlt
      have hsum_nonneg : ∀ k ∈ Finset.Ico m (n - 1),
          ‖(a (k + 1) - a k) • B (k + 1)‖ ≤ (a k - a (k + 1)) * M := by
        intro k _
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (ha_anti (Nat.le_succ k))),
          neg_sub]
        exact mul_le_mul_of_nonneg_left (hb_bdd (k + 1)) (sub_nonneg.mpr (ha_anti (Nat.le_succ k)))
      have htele : ∑ k ∈ Finset.Ico m (n - 1), (a k - a (k + 1)) = a m - a (n - 1) := by
        have hle : m ≤ n - 1 := Nat.le_sub_one_of_lt hlt
        have hsum := Finset.sum_range_sub' a (n - 1)
        have hsum_m := Finset.sum_range_sub' a m
        rw [← Finset.sum_range_add_sum_Ico (fun k ↦ a k - a (k + 1)) hle] at hsum
        linarith
      have hnorm_sum : ‖∑ k ∈ Finset.Ico m (n - 1), (a (k + 1) - a k) • B (k + 1)‖ ≤
          (a m - a (n - 1)) * M := by
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum hsum_nonneg).trans ?_
        rw [← Finset.sum_mul, htele]
      have hn_pos : 1 ≤ n := lt_of_le_of_lt (Nat.zero_le m) hlt
      have hm_le_n1 : m ≤ n - 1 := Nat.le_sub_one_of_lt hlt
      have han_le : a (n - 1) ≤ a m := ha_anti hm_le_n1
      have hbound : ‖S n - S m‖ ≤ 2 * M * a m := by
        rw [hS_diff, hibp]
        have h1 : ‖a (n - 1) • B n‖ ≤ a (n - 1) * M := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hb_bdd n) (ha_nonneg _)
        have h2 : ‖a m • B m‖ ≤ a m * M := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hb_bdd m) (ha_nonneg _)
        calc
          ‖a (n - 1) • B n - a m • B m -
              ∑ k ∈ Finset.Ico m (n - 1), (a (k + 1) - a k) • B (k + 1)‖
              ≤ ‖a (n - 1) • B n - a m • B m‖ +
                  ‖∑ k ∈ Finset.Ico m (n - 1), (a (k + 1) - a k) • B (k + 1)‖ := norm_sub_le _ _
          _ ≤ (‖a (n - 1) • B n‖ + ‖a m • B m‖) +
                ‖∑ k ∈ Finset.Ico m (n - 1), (a (k + 1) - a k) • B (k + 1)‖ := by
              gcongr; exact norm_sub_le _ _
          _ ≤ (a (n - 1) * M + a m * M) + (a m - a (n - 1)) * M := by
              gcongr
          _ = 2 * M * a m := by ring
      have hNm := hN m hm
      rw [Real.dist_eq, mul_zero, sub_zero,
        abs_of_nonneg (mul_nonneg (by positivity) (ha_nonneg m))] at hNm
      have h2M : 2 * M * a m ≤ (2 * M + 1) * a m := by
        nlinarith [ha_nonneg m]
      rw [norm_sub_rev]
      exact (hbound.trans h2M).trans_lt hNm
  exact cauchySeq_tendsto_of_complete hcauchy

end DirichletTest

/-! ### 2. Sawtooth and Odd-Harmonic First-Power Sine Series -/

section FirstPowerSineSeries

private lemma norm_sum_sin_mul_le {x : ℝ} (hx0 : 0 < x) (hx2pi : x < 2 * π) (n : ℕ) :
    ‖∑ m ∈ Finset.range n, Real.sin ((m : ℝ) * x)‖ ≤ 1 / Real.sin (x / 2) := by
  have hx2_pos : 0 < x / 2 := by linarith
  have hx2_lt : x / 2 < π := by linarith
  have hsin_pos : 0 < Real.sin (x / 2) := Real.sin_pos_of_pos_of_lt_pi hx2_pos hx2_lt
  have hsum_id : (∑ m ∈ Finset.range n, Real.sin ((m : ℝ) * x)) * (2 * Real.sin (x / 2)) =
      Real.cos (x / 2) - Real.cos (((n : ℝ) - 1 / 2) * x) := by
    rw [Finset.sum_mul]
    have htele : ∀ m ∈ Finset.range n,
        Real.sin ((m : ℝ) * x) * (2 * Real.sin (x / 2)) =
          Real.cos (((m : ℝ) - 1 / 2) * x) - Real.cos ((((m + 1 : ℕ) : ℝ) - 1 / 2) * x) := by
      intro m _
      have hcos := Real.cos_sub_cos (((m : ℝ) + 1 / 2) * x) (((m : ℝ) - 1 / 2) * x)
      have h1 : (((m : ℝ) + 1 / 2) * x + ((m : ℝ) - 1 / 2) * x) / 2 = (m : ℝ) * x := by ring
      have h2 : (((m : ℝ) + 1 / 2) * x - ((m : ℝ) - 1 / 2) * x) / 2 = x / 2 := by ring
      rw [h1, h2] at hcos
      have harg : (((m + 1 : ℕ) : ℝ) - 1 / 2) * x = ((m : ℝ) + 1 / 2) * x := by
        push_cast; ring
      rw [harg]
      linarith
    rw [Finset.sum_congr rfl htele, Finset.sum_range_sub' (fun k : ℕ ↦
      Real.cos (((k : ℝ) - 1 / 2) * x)) n]
    simp only [CharP.cast_eq_zero, zero_sub, neg_mul, Real.cos_neg]
    ring_nf
  have h2s_pos : 0 < 2 * Real.sin (x / 2) := mul_pos two_pos hsin_pos
  rw [Real.norm_eq_abs]
  have heq : ∑ m ∈ Finset.range n, Real.sin ((m : ℝ) * x) =
      (Real.cos (x / 2) - Real.cos (((n : ℝ) - 1 / 2) * x)) / (2 * Real.sin (x / 2)) :=
    (eq_div_iff h2s_pos.ne').mpr hsum_id
  have hnum : |Real.cos (x / 2) - Real.cos (((n : ℝ) - 1 / 2) * x)| ≤ 2 := by
    calc |Real.cos (x / 2) - Real.cos (((n : ℝ) - 1 / 2) * x)|
        ≤ |Real.cos (x / 2)| + |Real.cos (((n : ℝ) - 1 / 2) * x)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      _ = 2 := by norm_num
  calc |∑ m ∈ Finset.range n, Real.sin ((m : ℝ) * x)|
      = |Real.cos (x / 2) - Real.cos (((n : ℝ) - 1 / 2) * x)| / (2 * Real.sin (x / 2)) := by
          rw [heq, abs_div, abs_of_pos h2s_pos]
    _ ≤ 2 / (2 * Real.sin (x / 2)) := by gcongr
    _ = 1 / Real.sin (x / 2) := by ring

private lemma tsum_pow_mul_sin_div_eq_arcsin {x r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' m : ℕ, (if m = 0 then (0 : ℝ) else Real.sin ((m : ℝ) * x) / (m : ℝ)) * r ^ m) =
      Real.arcsin (r * Real.sin x / Real.sqrt (1 - 2 * r * Real.cos x + r ^ 2)) := by
  let z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (x : ℂ))
  have hz_norm : ‖z‖ = r := by
    dsimp [z]
    rw [norm_mul, Complex.norm_of_nonneg hr0, mul_comm (Complex.I : ℂ),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz_lt : ‖z‖ < 1 := hz_norm.symm ▸ hr1
  have hsumC := Complex.hasSum_taylorSeries_neg_log hz_lt
  have him_sum := Complex.imCLM.hasSum hsumC
  have hterm : ∀ m : ℕ, Complex.imCLM (z ^ m / (m : ℂ)) =
      (if m = 0 then (0 : ℝ) else Real.sin ((m : ℝ) * x) / (m : ℝ)) * r ^ m := by
    intro m
    rcases m with _ | m
    · simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Complex.imCLM_apply, z]
      rw [mul_pow, ← Complex.exp_natCast_mul, show (m + 1 : ℕ) * (Complex.I * (x : ℂ)) =
        (((m + 1 : ℕ) : ℝ) * x : ℝ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
      have hofR : (((r : ℂ) ^ (m + 1) : ℂ) / ((m + 1 : ℕ) : ℂ)) =
          ((r ^ (m + 1) / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [div_eq_mul_inv, mul_comm _ (((m + 1 : ℕ) : ℂ)⁻¹), ← mul_assoc,
        mul_comm (((m + 1 : ℕ) : ℂ)⁻¹)]
      rw [← div_eq_mul_inv, hofR]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
        Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
        Complex.I_re, Complex.I_im]
      push_cast; ring
  have htsum_eq : (∑' m : ℕ,
      (if m = 0 then (0 : ℝ) else Real.sin ((m : ℝ) * x) / (m : ℝ)) * r ^ m) =
      (-Complex.log (1 - z)).im := by
    have him_eq : Complex.imCLM (-Complex.log (1 - z)) = (-Complex.log (1 - z)).im := rfl
    rw [← him_eq, ← him_sum.tsum_eq]
    exact tsum_congr fun m ↦ (hterm m).symm
  rw [htsum_eq, Complex.neg_im, Complex.log_im]
  have h1mz_re : (1 - z).re = 1 - r * Real.cos x := by
    simp [z, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  have h1mz_im : (1 - z).im = -(r * Real.sin x) := by
    simp [z, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
  have hre_pos : 0 ≤ (1 - z).re := by
    rw [h1mz_re]
    nlinarith [Real.cos_le_one x]
  have hnorm_sq : ‖1 - z‖ = Real.sqrt (1 - 2 * r * Real.cos x + r ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply, h1mz_re, h1mz_im]
    congr 1
    have hsc := Real.sin_sq_add_cos_sq x
    nlinarith
  rw [Complex.arg_of_re_nonneg hre_pos, h1mz_im, hnorm_sq, neg_div, Real.arcsin_neg, neg_neg]

/-- The classical Fourier sine series `∑_{m=1}^∞ sin (m x) / m` converges to `(π - x) / 2` for
every `x ∈ (0, 2π)`. -/
theorem tendsto_sum_sin_div {x : ℝ} (hx0 : 0 < x) (hx2pi : x < 2 * π) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Ico 1 N, Real.sin ((m : ℝ) * x) / (m : ℝ))
      atTop (𝓝 ((π - x) / 2)) := by
  let a : ℕ → ℝ := fun m ↦ if m = 0 then 1 else 1 / (m : ℝ)
  let b : ℕ → ℝ := fun m ↦ if m = 0 then 0 else Real.sin ((m : ℝ) * x)
  have ha_anti : Antitone a := by
    intro m n hmn
    rcases m with _ | m
    · rcases n with _ | n
      · exact le_rfl
      · simp only [a, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, one_div]
        exact inv_le_one_of_one_le₀ (by norm_cast; omega)
    · have hn0 : n ≠ 0 := by omega
      simp only [a, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hn0, one_div]
      exact inv_anti₀ (by positivity) (Nat.cast_le.mpr hmn)
  have ha_tend : Tendsto a atTop (𝓝 0) := by
    refine (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop |>.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    simp [a, Nat.ne_of_gt hm]
  have hb_bdd : ∀ n : ℕ, ‖∑ m ∈ Finset.range n, b m‖ ≤ 1 / Real.sin (x / 2) := by
    intro n
    have hsum_eq : ∑ m ∈ Finset.range n, b m = ∑ m ∈ Finset.range n, Real.sin ((m : ℝ) * x) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rcases m with _ | m <;> simp [b]
    rw [hsum_eq]
    exact norm_sum_sin_mul_le hx0 hx2pi n
  obtain ⟨l, hl⟩ := tendsto_sum_range_smul_of_antitone ha_anti ha_tend hb_bdd
  have hl_eq : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Ico 1 N, Real.sin ((m : ℝ) * x) / (m : ℝ))
      atTop (𝓝 l) := by
    refine hl.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [← Finset.sum_range_add_sum_Ico _ hN, Finset.sum_range_one]
    simp only [b, ↓reduceIte, smul_zero, zero_add]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm0 : m ≠ 0 := Nat.ne_of_gt (Finset.mem_Ico.mp hm).1
    simp [a, hm0, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hconv : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N,
      (if m = 0 then (0 : ℝ) else Real.sin ((m : ℝ) * x) / (m : ℝ))) atTop (𝓝 l) := by
    refine hl.congr fun N ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rcases m with _ | m <;> simp [a, b, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have habel := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hconv
  have hr_lim : Tendsto (fun r : ℝ ↦
      Real.arcsin (r * Real.sin x / Real.sqrt (1 - 2 * r * Real.cos x + r ^ 2)))
      (𝓝[<] 1) (𝓝 ((π - x) / 2)) := by
    have hden_pos : 0 < 1 - 2 * 1 * Real.cos x + 1 ^ 2 := by
      have hcos_lt : Real.cos x < 1 := by
        by_contra h
        rw [not_lt] at h
        have heq1 : Real.cos x = 1 := le_antisymm (Real.cos_le_one x) h
        rw [Real.cos_eq_one_iff] at heq1
        obtain ⟨k, hk⟩ := heq1
        have hk0 : (k : ℝ) * (2 * π) = x := hk
        have hpos : (0 : ℝ) < k := by
          by_contra hk0'
          rw [not_lt] at hk0'
          nlinarith [Real.pi_pos]
        have hk1 : (1 : ℤ) ≤ k := by
          have hkZ : 0 < k := Int.cast_pos.mp hpos
          omega
        have : (2 * π : ℝ) ≤ (k : ℝ) * (2 * π) := by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          nlinarith [Real.pi_pos]
        linarith
      linarith
    have hcont : ContinuousWithinAt (fun r : ℝ ↦
        Real.arcsin (r * Real.sin x / Real.sqrt (1 - 2 * r * Real.cos x + r ^ 2)))
        (Set.Iio 1) 1 := by
      refine ContinuousAt.continuousWithinAt ?_
      refine Real.continuous_arcsin.continuousAt.comp ?_
      refine ContinuousAt.div (by fun_prop) ?_ (Real.sqrt_ne_zero'.mpr hden_pos)
      exact (by fun_prop :
        Continuous (fun r : ℝ ↦ 1 - 2 * r * Real.cos x + r ^ 2)).continuousAt.sqrt
    have htend := hcont.tendsto
    have hval : Real.arcsin (1 * Real.sin x / Real.sqrt (1 - 2 * 1 * Real.cos x + 1 ^ 2)) =
        (π - x) / 2 := by
      have hx2_pos : 0 < x / 2 := by linarith
      have hx2_lt : x / 2 < π := by linarith
      have hsin_half : 0 < Real.sin (x / 2) := Real.sin_pos_of_pos_of_lt_pi hx2_pos hx2_lt
      have hcos_id : 1 - 2 * 1 * Real.cos x + 1 ^ 2 = (2 * Real.sin (x / 2)) ^ 2 := by
        have h := Real.cos_two_mul (x / 2)
        have h2 : 2 * (x / 2) = x := by ring
        rw [h2] at h
        have hsc := Real.sin_sq_add_cos_sq (x / 2)
        linarith
      have hsin_id : 1 * Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
        have h := Real.sin_two_mul (x / 2)
        rw [show 2 * (x / 2) = x by ring] at h
        linarith
      rw [hcos_id, Real.sqrt_sq (by positivity), hsin_id]
      have hdiv : 2 * Real.sin (x / 2) * Real.cos (x / 2) / (2 * Real.sin (x / 2)) =
          Real.cos (x / 2) := by field_simp [hsin_half.ne']
      rw [hdiv, ← Real.sin_pi_div_two_sub, Real.arcsin_sin (by linarith) (by linarith)]
      ring
    rwa [hval] at htend
  have hev_eq : (fun r : ℝ ↦
      ∑' m : ℕ, (if m = 0 then (0 : ℝ) else Real.sin ((m : ℝ) * x) / (m : ℝ)) * r ^ m) =ᶠ[𝓝[<] 1]
      fun r : ℝ ↦ Real.arcsin (r * Real.sin x / Real.sqrt (1 - 2 * r * Real.cos x + r ^ 2)) := by
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    exact tsum_pow_mul_sin_div_eq_arcsin hr.1 hr.2
  have hl_eq_rhs : l = (π - x) / 2 :=
    tendsto_nhds_unique (habel.congr' hev_eq) hr_lim
  rwa [hl_eq_rhs] at hl_eq

/-- For `0 < θ < π`, the odd-harmonic sine series `∑_{n=0}^∞ sin ((2n + 1) θ) / (2n + 1)`
converges to `π / 4`. -/
theorem tendsto_sum_sin_odd_div {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < π) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, Real.sin ((2 * n + 1 : ℕ) * θ) / (2 * n + 1 : ℕ))
      atTop (𝓝 (π / 4)) := by
  have h1 := tendsto_sum_sin_div hθ0 (by linarith)
  have h2 := tendsto_sum_sin_div (by linarith : 0 < 2 * θ) (by linarith : 2 * θ < 2 * π)
  have h1' : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Ico 1 (2 * N + 1),
      Real.sin ((m : ℝ) * θ) / (m : ℝ)) atTop (𝓝 ((π - θ) / 2)) :=
    h1.comp (tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun N hN ↦ by omega⟩)
  have h2' : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) * ∑ k ∈ Finset.Ico 1 (N + 1),
      Real.sin ((k : ℝ) * (2 * θ)) / (k : ℝ)) atTop (𝓝 ((1 / 2 : ℝ) * ((π - 2 * θ) / 2))) :=
    (h2.comp (tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun N hN ↦ by omega⟩)).const_mul (1 / 2)
  have hsub := h1'.sub h2'
  have hrhs : (π - θ) / 2 - 1 / 2 * ((π - 2 * θ) / 2) = π / 4 := by ring
  rw [hrhs] at hsub
  refine hsub.congr fun N ↦ ?_
  have hsplit : ∑ m ∈ Finset.Ico 1 (2 * N + 1), Real.sin ((m : ℝ) * θ) / (m : ℝ) =
      (∑ n ∈ Finset.range N, Real.sin ((2 * n + 1 : ℕ) * θ) / (2 * n + 1 : ℕ)) +
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Ico 1 (N + 1), Real.sin ((k : ℝ) * (2 * θ)) / (k : ℝ) := by
    clear h1 h2 h1' h2' hsub hrhs
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 2 by ring,
        Finset.sum_Ico_succ_top (by omega : 1 ≤ 2 * N + 1 + 1),
        Finset.sum_Ico_succ_top (by omega : 1 ≤ 2 * N + 1), ih,
        Finset.sum_range_succ, Finset.sum_Ico_succ_top (by omega : 1 ≤ N + 1)]
      push_cast
      have hsin_eq : Real.sin (((2 * (N : ℝ) + 1) + 1) * θ) / ((2 * (N : ℝ) + 1) + 1) =
          1 / 2 * (Real.sin (((N : ℝ) + 1) * (2 * θ)) / ((N : ℝ) + 1)) := by
        have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
        rw [show ((2 * (N : ℝ) + 1) + 1) * θ = ((N : ℝ) + 1) * (2 * θ) by ring,
          show (2 * (N : ℝ) + 1) + 1 = 2 * ((N : ℝ) + 1) by ring]
        field_simp [hN1]
      linarith
  linarith

/-- Rescaled odd-harmonic sine series for `0 < f < 2`:
`∑_{n=0}^∞ sin ((2n + 1) (π / 2) f) / (2n + 1) = π / 4`. -/
theorem tendsto_sum_sin_odd_div_pi_half {f : ℝ} (hf0 : 0 < f) (hf2 : f < 2) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        Real.sin ((2 * n + 1 : ℕ) * (π / 2) * f) / (2 * n + 1 : ℕ))
      atTop (𝓝 (π / 4)) := by
  have h := tendsto_sum_sin_odd_div (mul_pos Real.pi_div_two_pos hf0)
    (by nlinarith [Real.pi_pos])
  refine h.congr fun N ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  ring_nf

/-- At `f = 0`, every partial sum (and hence the limit) of the odd-harmonic sine series vanishes,
strictly differing from `π / 4`. -/
theorem sum_sin_odd_div_pi_half_zero (N : ℕ) :
    (∑ n ∈ Finset.range N,
      Real.sin ((2 * n + 1 : ℕ) * (π / 2) * (0 : ℝ)) / (2 * n + 1 : ℕ)) = 0 := by
  simp

end FirstPowerSineSeries

/-! ### 3. Higher-Order Odd-Harmonic Bernoulli Sums -/

section OddHarmonicBernoulli

private lemma hasSum_congr_eq {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    {f g : α → β} {a b : β} (h : HasSum f a) (hf : ∀ x, f x = g x) (ha : a = b) :
    HasSum g b :=
  (funext hf) ▸ ha ▸ h

private lemma hasSum_odd_of_hasSum_nat {g : ℕ → ℝ} {S_all S_even : ℝ}
    (h_all : HasSum g S_all)
    (h_even : HasSum (fun k : ℕ ↦ g (2 * k)) S_even) :
    HasSum (fun n : ℕ ↦ g (2 * n + 1)) (S_all - S_even) := by
  have h_even_sum : Summable (fun k : ℕ ↦ g (2 * k)) := h_even.summable
  have h_odd_sum : Summable (fun n : ℕ ↦ g (2 * n + 1)) :=
    h_all.summable.comp_injective fun a b h ↦ by omega
  have htsum : (∑' k : ℕ, g (2 * k)) + ∑' n : ℕ, g (2 * n + 1) = ∑' n : ℕ, g n :=
    tsum_even_add_odd h_even_sum h_odd_sum
  have hodd_eq : ∑' n : ℕ, g (2 * n + 1) = S_all - S_even := by
    linarith [h_all.tsum_eq, h_even.tsum_eq]
  rw [← hodd_eq]
  exact h_odd_sum.hasSum

private lemma bernoulli_three_eq : bernoulli 3 = 0 :=
  bernoulli_eq_zero_of_odd (by decide) (by norm_num)

private lemma bernoulli_four_eq : bernoulli 4 = (-1 / 30 : ℚ) := by
  rw [bernoulli_four]
  norm_num

private lemma bernoulli_five_eq : bernoulli 5 = 0 :=
  bernoulli_eq_zero_of_odd (by decide) (by norm_num)

private lemma bernoulliFun_three (x : ℝ) :
    bernoulliFun 3 x = x ^ 3 - (3 / 2 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * x := by
  simp only [bernoulliFun, Polynomial.bernoulli_def, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  norm_num [bernoulli_three_eq, show Nat.choose 3 0 = 1 by decide,
    show Nat.choose 3 1 = 3 by decide, show Nat.choose 3 2 = 3 by decide,
    show Nat.choose 3 3 = 1 by decide]
  ring

private lemma bernoulliFun_four (x : ℝ) :
    bernoulliFun 4 x = x ^ 4 - 2 * x ^ 3 + x ^ 2 - (1 / 30 : ℝ) := by
  simp only [bernoulliFun, Polynomial.bernoulli_def, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  norm_num [bernoulli_three_eq, bernoulli_four_eq, show Nat.choose 4 0 = 1 by decide,
    show Nat.choose 4 1 = 4 by decide, show Nat.choose 4 2 = 6 by decide,
    show Nat.choose 4 3 = 4 by decide, show Nat.choose 4 4 = 1 by decide]
  ring

private lemma bernoulliFun_five (x : ℝ) :
    bernoulliFun 5 x =
      x ^ 5 - (5 / 2 : ℝ) * x ^ 4 + (5 / 3 : ℝ) * x ^ 3 - (1 / 6 : ℝ) * x := by
  simp only [bernoulliFun, Polynomial.bernoulli_def, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  norm_num [bernoulli_three_eq, bernoulli_four_eq, bernoulli_five_eq,
    show Nat.choose 5 0 = 1 by decide, show Nat.choose 5 1 = 5 by decide,
    show Nat.choose 5 2 = 10 by decide, show Nat.choose 5 3 = 10 by decide,
    show Nat.choose 5 4 = 5 by decide, show Nat.choose 5 5 = 1 by decide]
  ring

private lemma sin_quarter_term_eq (f : ℝ) (p : ℕ) (n : ℕ) :
    1 / (n : ℝ) ^ p * Real.sin (2 * π * (n : ℝ) * (f / 4)) =
      Real.sin ((n : ℝ) * (π / 2) * f) / (n : ℝ) ^ p := by
  have harg : 2 * π * (n : ℝ) * (f / 4) = (n : ℝ) * (π / 2) * f := by ring
  rw [harg, one_div, inv_mul_eq_div]

private lemma sin_half_even_term_eq (f : ℝ) (p : ℕ) (k : ℕ) :
    (1 / (2 : ℝ) ^ p) * (1 / (k : ℝ) ^ p * Real.sin (2 * π * (k : ℝ) * (f / 2))) =
      Real.sin (((2 * k : ℕ) : ℝ) * (π / 2) * f) / ((2 * k : ℕ) : ℝ) ^ p := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    have harg : 2 * π * (k : ℝ) * (f / 2) = ((2 * k : ℕ) : ℝ) * (π / 2) * f := by
      push_cast; ring
    rw [harg]
    push_cast
    rw [mul_pow]
    field_simp [hk0]

private lemma cos_half_even_term_eq (f : ℝ) (k : ℕ) :
    (1 / 16 : ℝ) * (1 / (k : ℝ) ^ 4 * Real.cos (2 * π * (k : ℝ) * (f / 2))) =
      if 2 * k = 0 then 0 else
        Real.cos (((2 * k : ℕ) : ℝ) * (π / 2) * f) / ((2 * k : ℕ) : ℝ) ^ 4 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have h2k0 : 2 * k ≠ 0 := by omega
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    simp only [h2k0, ↓reduceIte]
    have harg : 2 * π * (k : ℝ) * (f / 2) = ((2 * k : ℕ) : ℝ) * (π / 2) * f := by
      push_cast; ring
    rw [harg]
    push_cast
    field_simp [hk0]
    ring

/-- Odd-harmonic inverse-cube sine series for `0 ≤ f ≤ 2`:
`∑_{n=0}^∞ sin ((2n + 1) (π / 2) f) / (2n + 1)^3 = (π^3 / 16) f (1 - f / 2)`. -/
theorem hasSum_sin_odd_div_cube {f : ℝ} (hf0 : 0 ≤ f) (hf2 : f ≤ 2) :
    HasSum (fun n : ℕ ↦
        Real.sin ((2 * n + 1 : ℕ) * (π / 2) * f) / ((2 * n + 1 : ℕ) : ℝ) ^ 3)
      (π ^ 3 / 16 * f * (1 - f / 2)) := by
  have hx1 : f / 4 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hx2 : f / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h1 := hasSum_one_div_nat_pow_mul_sin (k := 1) one_ne_zero hx1
  have h2 := hasSum_one_div_nat_pow_mul_sin (k := 1) one_ne_zero hx2
  let g : ℕ → ℝ := fun n ↦ Real.sin ((n : ℝ) * (π / 2) * f) / (n : ℝ) ^ 3
  have hcoef : (-1 : ℝ) ^ (1 + 1) * (2 * π) ^ (2 * 1 + 1) / 2 / ↑(2 * 1 + 1).factorial =
      2 * π ^ 3 / 3 := by
    norm_num [Nat.factorial]; ring
  have h_all : HasSum g ((2 * π ^ 3 / 3) * bernoulliFun 3 (f / 4)) := by
    refine hasSum_congr_eq h1 (fun n ↦ by simpa [g] using sin_quarter_term_eq f 3 n) ?_
    rw [bernoulliFun, show 2 * 1 + 1 = 3 by decide, hcoef]
  have h_even : HasSum (fun k : ℕ ↦ g (2 * k))
      ((1 / 8 : ℝ) * ((2 * π ^ 3 / 3) * bernoulliFun 3 (f / 2))) := by
    refine hasSum_congr_eq (h2.mul_left (1 / 8 : ℝ)) (fun k ↦ ?_) ?_
    · simpa [g, show (2 : ℝ) ^ 3 = 8 by norm_num] using sin_half_even_term_eq f 3 k
    · rw [bernoulliFun, show 2 * 1 + 1 = 3 by decide, hcoef]
  refine hasSum_congr_eq (hasSum_odd_of_hasSum_nat h_all h_even) (fun n ↦ rfl) ?_
  rw [bernoulliFun_three, bernoulliFun_three]
  ring

/-- Odd-harmonic inverse-quartic cosine series for `0 ≤ f ≤ 2`:
`∑_{n=0}^∞ cos ((2n + 1) (π / 2) f) / (2n + 1)^4 = (π^4 / 192) (2 - 3 f^2 + f^3)`. -/
theorem hasSum_cos_odd_div_pow_four {f : ℝ} (hf0 : 0 ≤ f) (hf2 : f ≤ 2) :
    HasSum (fun n : ℕ ↦
        Real.cos ((2 * n + 1 : ℕ) * (π / 2) * f) / ((2 * n + 1 : ℕ) : ℝ) ^ 4)
      (π ^ 4 / 192 * (2 - 3 * f ^ 2 + f ^ 3)) := by
  have hx1 : f / 4 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hx2 : f / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h1 := hasSum_one_div_nat_pow_mul_cos (k := 2) two_ne_zero hx1
  have h2 := hasSum_one_div_nat_pow_mul_cos (k := 2) two_ne_zero hx2
  let g : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else Real.cos ((n : ℝ) * (π / 2) * f) / (n : ℝ) ^ 4
  have hcoef : (-1 : ℝ) ^ (2 + 1) * (2 * π) ^ (2 * 2) / 2 / ↑(2 * 2).factorial =
      -(π ^ 4 / 3) := by
    norm_num [Nat.factorial]; ring
  have h_all : HasSum g (-(π ^ 4 / 3) * bernoulliFun 4 (f / 4)) := by
    refine hasSum_congr_eq h1 (fun n ↦ ?_) ?_
    · dsimp [g]
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp only [hn, ↓reduceIte]
        have harg : 2 * π * (n : ℝ) * (f / 4) = (n : ℝ) * (π / 2) * f := by ring
        rw [harg, one_div, inv_mul_eq_div]
    · rw [bernoulliFun, show 2 * 2 = 4 by decide, hcoef]
  have h_even : HasSum (fun k : ℕ ↦ g (2 * k))
      ((1 / 16 : ℝ) * (-(π ^ 4 / 3) * bernoulliFun 4 (f / 2))) := by
    refine hasSum_congr_eq (h2.mul_left (1 / 16 : ℝ)) (fun k ↦ ?_) ?_
    · simpa [g] using cos_half_even_term_eq f k
    · rw [bernoulliFun, show 2 * 2 = 4 by decide, hcoef]
  refine hasSum_congr_eq (hasSum_odd_of_hasSum_nat h_all h_even) (fun n ↦ by dsimp [g]) ?_
  rw [bernoulliFun_four, bernoulliFun_four]
  ring

/-- Odd-harmonic inverse-fifth-power sine series for `0 ≤ f ≤ 2`:
`∑_{n=0}^∞ sin ((2n + 1) (π / 2) f) / (2n + 1)^5 = (π^5 / 384) f (2 - f^2 + f^3 / 4)`. -/
theorem hasSum_sin_odd_div_pow_five {f : ℝ} (hf0 : 0 ≤ f) (hf2 : f ≤ 2) :
    HasSum (fun n : ℕ ↦
        Real.sin ((2 * n + 1 : ℕ) * (π / 2) * f) / ((2 * n + 1 : ℕ) : ℝ) ^ 5)
      (π ^ 5 / 384 * f * (2 - f ^ 2 + f ^ 3 / 4)) := by
  have hx1 : f / 4 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hx2 : f / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h1 := hasSum_one_div_nat_pow_mul_sin (k := 2) two_ne_zero hx1
  have h2 := hasSum_one_div_nat_pow_mul_sin (k := 2) two_ne_zero hx2
  let g : ℕ → ℝ := fun n ↦ Real.sin ((n : ℝ) * (π / 2) * f) / (n : ℝ) ^ 5
  have hcoef : (-1 : ℝ) ^ (2 + 1) * (2 * π) ^ (2 * 2 + 1) / 2 / ↑(2 * 2 + 1).factorial =
      -(2 * π ^ 5 / 15) := by
    norm_num [Nat.factorial]; ring
  have h_all : HasSum g (-(2 * π ^ 5 / 15) * bernoulliFun 5 (f / 4)) := by
    refine hasSum_congr_eq h1 (fun n ↦ by simpa [g] using sin_quarter_term_eq f 5 n) ?_
    rw [bernoulliFun, show 2 * 2 + 1 = 5 by decide, hcoef]
  have h_even : HasSum (fun k : ℕ ↦ g (2 * k))
      ((1 / 32 : ℝ) * (-(2 * π ^ 5 / 15) * bernoulliFun 5 (f / 2))) := by
    refine hasSum_congr_eq (h2.mul_left (1 / 32 : ℝ)) (fun k ↦ ?_) ?_
    · simpa [g, show (2 : ℝ) ^ 5 = 32 by norm_num] using sin_half_even_term_eq f 5 k
    · rw [bernoulliFun, show 2 * 2 + 1 = 5 by decide, hcoef]
  refine hasSum_congr_eq (hasSum_odd_of_hasSum_nat h_all h_even) (fun n ↦ rfl) ?_
  rw [bernoulliFun_five, bernoulliFun_five]
  ring

end OddHarmonicBernoulli

/-! ### 4. Hyperbolic Sine Fourier Series and Squared Resolvent Derivative -/

section HyperbolicSineSeries

private noncomputable def hypSawtooth (b x : ℝ) : ℝ :=
  (π / 2) * Real.sinh (b * (π - x)) / Real.sinh (π * b) - (π - x) / 2

private noncomputable def hypSawtoothDeriv (b x : ℝ) : ℝ :=
  -(π * b / 2) * Real.cosh (b * (π - x)) / Real.sinh (π * b) + 1 / 2

private noncomputable def hypSawtoothSecondDeriv (b x : ℝ) : ℝ :=
  (π * b ^ 2 / 2) * Real.sinh (b * (π - x)) / Real.sinh (π * b)

private lemma hypSawtooth_zero (b : ℝ) (hb : b ≠ 0) : hypSawtooth b 0 = 0 := by
  have hsh : Real.sinh (π * b) ≠ 0 := Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hb)
  simp only [hypSawtooth, sub_zero, mul_comm b π]
  field_simp [hsh]
  ring

private lemma hypSawtooth_two_pi (b : ℝ) (hb : b ≠ 0) : hypSawtooth b (2 * π) = 0 := by
  have hsh : Real.sinh (π * b) ≠ 0 := Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hb)
  simp only [hypSawtooth, show π - 2 * π = -π by ring, mul_neg, Real.sinh_neg, neg_div,
    mul_comm b π]
  field_simp [hsh]
  ring

private lemma hypSawtoothDeriv_zero_eq_two_pi (b : ℝ) :
    hypSawtoothDeriv b 0 = hypSawtoothDeriv b (2 * π) := by
  simp only [hypSawtoothDeriv, sub_zero, show π - 2 * π = -π by ring, mul_neg, Real.cosh_neg]

private lemma hasDerivAt_hypSawtooth (b x : ℝ) :
    HasDerivAt (hypSawtooth b) (hypSawtoothDeriv b x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ b * (π - y)) (-b) x := by
    have := ((hasDerivAt_const x π).sub (hasDerivAt_id x)).const_mul b
    simpa using this
  have h2 := ((h1.sinh).const_mul (π / 2)).div_const (Real.sinh (π * b))
  have h3 := ((hasDerivAt_const x π).sub (hasDerivAt_id x)).div_const 2
  refine (h2.sub h3).congr_deriv ?_
  dsimp [hypSawtoothDeriv]
  ring

private lemma hasDerivAt_hypSawtoothDeriv (b x : ℝ) :
    HasDerivAt (hypSawtoothDeriv b) (hypSawtoothSecondDeriv b x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ b * (π - y)) (-b) x := by
    have := ((hasDerivAt_const x π).sub (hasDerivAt_id x)).const_mul b
    simpa using this
  have h2 := ((h1.cosh).const_mul (-(π * b / 2))).div_const (Real.sinh (π * b))
  have h3 := hasDerivAt_const x (1 / 2 : ℝ)
  refine (h2.add h3).congr_deriv ?_
  dsimp [hypSawtoothSecondDeriv]
  ring

private lemma hypSawtoothSecondDeriv_eq (b x : ℝ) :
    hypSawtoothSecondDeriv b x = b ^ 2 * hypSawtooth b x + (b ^ 2 / 2) * (π - x) := by
  dsimp [hypSawtoothSecondDeriv, hypSawtooth]
  ring

private noncomputable def periodizedHypSawtooth (hFact : Fact ((0 : ℝ) < 2 * π)) (b : ℝ) :
    AddCircle (2 * π) → ℝ :=
  AddCircle.liftIco (2 * π) 0 (hypSawtooth b)

private lemma continuous_periodizedHypSawtooth (hFact : Fact ((0 : ℝ) < 2 * π)) (b : ℝ)
    (hb : b ≠ 0) : Continuous (periodizedHypSawtooth hFact b) := by
  have : Fact ((0 : ℝ) < 2 * π) := hFact
  refine AddCircle.liftIco_zero_continuous (p := 2 * π) (f := hypSawtooth b) ?_ ?_
  · rw [hypSawtooth_zero b hb, hypSawtooth_two_pi b hb]
  · exact ((continuous_const.mul (Real.continuous_sinh.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))).div_const _ |>.sub
      ((continuous_const.sub continuous_id).div_const 2)).continuousOn

private lemma fourierCoeffOn_pi_sub {n : ℤ} (hn : n ≠ 0) :
    AddCircle.fourierCoeffOn (by positivity : (0 : ℝ) < 2 * π) (fun y : ℝ ↦ ((π - y : ℝ) : ℂ)) n =
      -Complex.I / (n : ℂ) := by
  have hT : (0 : ℝ) < 2 * π := by positivity
  have hderiv : ∀ y ∈ [[(0 : ℝ), 2 * π]],
      HasDerivAt (fun z : ℝ ↦ ((π - z : ℝ) : ℂ)) (-1 : ℂ) y := by
    intro y _
    simpa using ((hasDerivAt_const y π).sub (hasDerivAt_id y)).ofReal_comp
  have hint : IntervalIntegrable (fun _ : ℝ ↦ (-1 : ℂ)) volume 0 (2 * π) :=
    intervalIntegrable_const
  rw [AddCircle.fourierCoeffOn_of_hasDerivAt hT hn hderiv hint]
  have hconst : AddCircle.fourierCoeffOn hT (fun _ : ℝ ↦ (-1 : ℂ)) n = 0 := by
    have : Fact ((0 : ℝ) < 2 * π) := ⟨hT⟩
    have hLift : AddCircle.fourierCoeff (fun _ : AddCircle (2 * π) ↦ (-1 : ℂ)) n = 0 := by
      rw [AddCircle.fourierCoeff_const]
      simp [hn]
    have hEq : AddCircle.fourierCoeffOn hT (fun _ : ℝ ↦ (-1 : ℂ)) n =
        AddCircle.fourierCoeff (fun _ : AddCircle (2 * π) ↦ (-1 : ℂ)) n := by
      rw [AddCircle.fourierCoeffOn_eq_integral, AddCircle.fourierCoeff_eq_intervalIntegral _ n 0,
        sub_zero, zero_add]
    rw [hEq, hLift]
  rw [hconst, mul_zero, sub_zero]
  simp only [AddCircle.fourier_coe_apply, Complex.ofReal_zero, mul_zero, zero_div,
    Complex.exp_zero, one_mul]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  calc
    1 / (-2 * (π : ℂ) * Complex.I * (n : ℂ)) * (((π - 2 * π : ℝ) : ℂ) - ((π - 0 : ℝ) : ℂ))
        = (-2 * (π : ℂ)) / (-2 * (π : ℂ) * Complex.I * (n : ℂ)) := by
          push_cast; ring
    _ = 1 / (Complex.I * (n : ℂ)) := by field_simp [hpi, hnC, hI]
    _ = -Complex.I / (n : ℂ) := by
          field_simp [hnC, hI]
          rw [Complex.I_sq]; ring

private lemma fourierCoeff_periodizedHypSawtooth_zero (hFact : Fact ((0 : ℝ) < 2 * π)) (b : ℝ) :
    AddCircle.fourierCoeff ((↑) ∘ periodizedHypSawtooth hFact b : AddCircle (2 * π) → ℂ) 0 = 0 := by
  have : Fact ((0 : ℝ) < 2 * π) := hFact
  have heq : ((↑) ∘ periodizedHypSawtooth hFact b : AddCircle (2 * π) → ℂ) =
      AddCircle.liftIco (2 * π) 0 ((↑) ∘ hypSawtooth b) := by
    ext x; dsimp [periodizedHypSawtooth]; rfl
  rw [heq, AddCircle.fourierCoeff_liftIco_eq, AddCircle.fourierCoeffOn_eq_integral, zero_add]
  simp only [Int.cast_zero, neg_zero, AddCircle.fourier_coe_apply, mul_zero, zero_mul, zero_div,
    Complex.exp_zero, one_smul, Function.comp_apply, intervalIntegral.integral_ofReal]
  have hodd : ∀ x : ℝ, hypSawtooth b (2 * π - x) = -hypSawtooth b x := fun x ↦ by
    dsimp [hypSawtooth]
    rw [show π - (2 * π - x) = -(π - x) by ring, mul_neg, Real.sinh_neg]
    ring
  have hint : ∫ x in (0 : ℝ)..2 * π, hypSawtooth b x = 0 := by
    have hcomp := intervalIntegral.integral_comp_sub_left (f := hypSawtooth b) (a := 0) (b := 2 * π)
      (2 * π)
    simp only [sub_zero, sub_self] at hcomp
    have hneg : ∫ x in (0 : ℝ)..2 * π, hypSawtooth b (2 * π - x) =
        -∫ x in (0 : ℝ)..2 * π, hypSawtooth b x := by
      simp_rw [hodd, intervalIntegral.integral_neg]
    linarith
  simp [hint]

private lemma fourierCoeff_periodizedHypSawtooth_ne_zero (hFact : Fact ((0 : ℝ) < 2 * π)) (b : ℝ)
    (hb : b ≠ 0) {n : ℤ} (hn : n ≠ 0) :
    AddCircle.fourierCoeff ((↑) ∘ periodizedHypSawtooth hFact b : AddCircle (2 * π) → ℂ) n =
      Complex.I * (b : ℂ) ^ 2 / (2 * (n : ℂ) * ((n : ℂ) ^ 2 + (b : ℂ) ^ 2)) := by
  have : Fact ((0 : ℝ) < 2 * π) := hFact
  have hT : (0 : ℝ) < 2 * π := hFact.out
  have heq : ((↑) ∘ periodizedHypSawtooth hFact b : AddCircle (2 * π) → ℂ) =
      AddCircle.liftIco (2 * π) 0 ((↑) ∘ hypSawtooth b) := by
    ext x; dsimp [periodizedHypSawtooth]; rfl
  let gC : ℝ → ℂ := fun y ↦ ((hypSawtooth b y : ℝ) : ℂ)
  let g1C : ℝ → ℂ := fun y ↦ ((hypSawtoothDeriv b y : ℝ) : ℂ)
  let g2C : ℝ → ℂ := fun y ↦ ((hypSawtoothSecondDeriv b y : ℝ) : ℂ)
  have hshift : AddCircle.fourierCoeff (AddCircle.liftIco (2 * π) 0 ((↑) ∘ hypSawtooth b)) n =
      AddCircle.fourierCoeffOn hT gC n := by
    rw [AddCircle.fourierCoeff_liftIco_eq, AddCircle.fourierCoeffOn_eq_integral,
        AddCircle.fourierCoeffOn_eq_integral]
    simp [gC, zero_add]
  rw [heq, hshift]
  have hg1_cont : Continuous g1C := by
    dsimp [g1C, hypSawtoothDeriv]
    fun_prop
  have hg2_cont : Continuous g2C := by
    dsimp [g2C, hypSawtoothSecondDeriv]
    fun_prop
  have hstep1 := AddCircle.fourierCoeffOn_of_hasDerivAt hT hn
    (fun y _ ↦ (hasDerivAt_hypSawtooth b y).ofReal_comp)
    (hg1_cont.intervalIntegrable 0 (2 * π))
  have hstep2 := AddCircle.fourierCoeffOn_of_hasDerivAt hT hn
    (fun y _ ↦ (hasDerivAt_hypSawtoothDeriv b y).ofReal_comp)
    (hg2_cont.intervalIntegrable 0 (2 * π))
  have hbd1 : gC (2 * π) - gC 0 = 0 := by
    dsimp [gC]
    rw [hypSawtooth_zero b hb, hypSawtooth_two_pi b hb, sub_self]
  have hbd2 : g1C (2 * π) - g1C 0 = 0 := by
    dsimp [g1C]
    rw [hypSawtoothDeriv_zero_eq_two_pi b, sub_self]
  have hg2_eq : g2C = (fun y ↦ ((b : ℂ) ^ 2) * gC y + (((b : ℂ) ^ 2 / 2) * ((π - y : ℝ) : ℂ))) := by
    ext y
    dsimp [g2C, gC]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    push_cast [hypSawtoothSecondDeriv_eq]
    ring
  have hg_cont : Continuous gC := by
    dsimp [gC, hypSawtooth]
    fun_prop
  have hpi_sub_cont : Continuous (fun y : ℝ ↦ ((π - y : ℝ) : ℂ)) := by fun_prop
  have hlin : AddCircle.fourierCoeffOn hT g2C n =
      (b : ℂ) ^ 2 * AddCircle.fourierCoeffOn hT gC n +
        ((b : ℂ) ^ 2 / 2) * AddCircle.fourierCoeffOn hT (fun y : ℝ ↦ ((π - y : ℝ) : ℂ)) n := by
    rw [hg2_eq, AddCircle.fourierCoeffOn_eq_integral, AddCircle.fourierCoeffOn_eq_integral,
      AddCircle.fourierCoeffOn_eq_integral]
    simp only [sub_zero, smul_eq_mul, mul_add]
    have h_int1 : IntervalIntegrable (fun x : ℝ ↦
        (@AddCircle.fourier (2 * π - 0) (-n) (x : AddCircle (2 * π - 0))) * ((b : ℂ) ^ 2 * gC x))
        volume 0 (2 * π) := by
      refine Continuous.intervalIntegrable ?_ 0 (2 * π)
      exact ((@AddCircle.fourier _ (-n)).continuous.comp (AddCircle.continuous_mk' _)).mul
        (continuous_const.mul hg_cont)
    have h_int2 : IntervalIntegrable (fun x : ℝ ↦
        (@AddCircle.fourier (2 * π - 0) (-n) (x : AddCircle (2 * π - 0))) *
          ((b : ℂ) ^ 2 / 2 * ((π - x : ℝ) : ℂ))) volume 0 (2 * π) := by
      refine Continuous.intervalIntegrable ?_ 0 (2 * π)
      exact ((@AddCircle.fourier _ (-n)).continuous.comp (AddCircle.continuous_mk' _)).mul
        (continuous_const.mul hpi_sub_cont)
    rw [intervalIntegral.integral_add]
    · simp_rw [← mul_assoc]
      have hcomm1 : ∀ x : ℝ, @AddCircle.fourier (2 * π - 0) (-n) (x : AddCircle (2 * π - 0)) *
          (b : ℂ) ^ 2 * gC x = (b : ℂ) ^ 2 *
            (@AddCircle.fourier (2 * π - 0) (-n) (x : AddCircle (2 * π - 0)) * gC x) :=
                fun x ↦ by ring
      have hcomm2 : ∀ x : ℝ, @AddCircle.fourier (2 * π - 0) (-n) (x : AddCircle (2 * π - 0)) *
          ((b : ℂ) ^ 2 / 2) * ((π - x : ℝ) : ℂ) = ((b : ℂ) ^ 2 / 2) *
            (@AddCircle.fourier (2 * π - 0) (-n) (x : AddCircle (2 * π - 0)) * ((π - x : ℝ) : ℂ)) :=
        fun x ↦ by ring
      simp_rw [hcomm1, hcomm2, intervalIntegral.integral_const_mul]
      simp only [Algebra.smul_def]
      ring
    · exact h_int1
    · exact h_int2
  rw [hbd1, mul_zero, zero_sub] at hstep1
  rw [hbd2, mul_zero, zero_sub] at hstep2
  rw [hstep2, hlin, fourierCoeffOn_pi_sub hn] at hstep1
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hsum_ne : (n : ℂ) ^ 2 + (b : ℂ) ^ 2 ≠ 0 := by
    have hpos : 0 < (n : ℝ) ^ 2 + b ^ 2 := by positivity
    exact_mod_cast hpos.ne'
  have hsimp : AddCircle.fourierCoeffOn hT gC n =
      -(1 / (n : ℂ) ^ 2) *
        ((b : ℂ) ^ 2 * AddCircle.fourierCoeffOn hT gC n +
            (b : ℂ) ^ 2 / 2 * (-Complex.I / (n : ℂ))) := by
    calc AddCircle.fourierCoeffOn hT gC n = _ := hstep1
      _ = -(1 / (n : ℂ) ^ 2) *
          ((b : ℂ) ^ 2 * AddCircle.fourierCoeffOn hT gC n +
              (b : ℂ) ^ 2 / 2 * (-Complex.I / (n : ℂ))) := by
        simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero, sub_zero]
        field_simp [hpi, hnC, hI]
        rw [Complex.I_sq]; ring
  have hlin_eq : ((n : ℂ) ^ 2 + (b : ℂ) ^ 2) * AddCircle.fourierCoeffOn hT gC n =
      Complex.I * (b : ℂ) ^ 2 / (2 * (n : ℂ)) := by
    have h1 := congrArg (fun z : ℂ ↦ (n : ℂ) ^ 2 * z) hsimp
    have hrhs : (n : ℂ) ^ 2 * (-(1 / (n : ℂ) ^ 2) *
        ((b : ℂ) ^ 2 * AddCircle.fourierCoeffOn hT gC n +
            (b : ℂ) ^ 2 / 2 * (-Complex.I / (n : ℂ)))) =
        -(b : ℂ) ^ 2 * AddCircle.fourierCoeffOn hT gC n +
            Complex.I * (b : ℂ) ^ 2 / (2 * (n : ℂ)) := by
      field_simp [hnC]
      ring
    rw [hrhs] at h1
    linear_combination h1
  calc AddCircle.fourierCoeffOn hT gC n
      = (((n : ℂ) ^ 2 + (b : ℂ) ^ 2) * AddCircle.fourierCoeffOn hT gC n) / ((n : ℂ) ^ 2 +
          (b : ℂ) ^ 2) := by
          field_simp [hsum_ne]
    _ = Complex.I * (b : ℂ) ^ 2 / (2 * (n : ℂ) * ((n : ℂ) ^ 2 + (b : ℂ) ^ 2)) := by
          rw [hlin_eq]
          field_simp [hnC, hsum_ne]

/-- Absolutely convergent Fourier sine series `(C.5)` rearranged by `1 / m - m / (m^2 + b^2)` for
`b ≠ 0` and `x ∈ [0, 2π]`:
`∑_{m=1}^∞ sin (m x) / (m (m^2 + b^2)) = ((π - x)/2 - (π/2) sinh(b(π - x)) / sinh(π b)) / b^2`. -/
theorem hasSum_sin_div_mul_sq_add {b : ℝ} (hb : b ≠ 0) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (2 * π)) :
    HasSum (fun m : ℕ ↦ if m = 0 then (0 : ℝ) else
        Real.sin ((m : ℝ) * x) / ((m : ℝ) * ((m : ℝ) ^ 2 + b ^ 2)))
      (((π - x) / 2 - (π / 2) * Real.sinh (b * (π - x)) / Real.sinh (π * b)) / b ^ 2) := by
  suffices ∀ {y : ℝ}, y ∈ Set.Ico (0 : ℝ) (2 * π) →
      HasSum (fun m : ℕ ↦ if m = 0 then (0 : ℝ) else
          Real.sin ((m : ℝ) * y) / ((m : ℝ) * ((m : ℝ) ^ 2 + b ^ 2)))
        (((π - y) / 2 - (π / 2) * Real.sinh (b * (π - y)) / Real.sinh (π * b)) / b ^ 2) by
    rw [← Set.insert_right_Ico (by positivity : (0 : ℝ) ≤ 2 * π), Set.mem_insert_iff, or_comm]
      at hx
    rcases hx with hy | rfl
    · exact this hy
    · have h0 := this (Set.left_mem_Ico.mpr (by positivity : (0 : ℝ) < 2 * π))
      refine hasSum_congr_eq h0 (fun m ↦ ?_) ?_
      · rcases eq_or_ne m 0 with rfl | hm
        · simp
        · simp only [hm, ↓reduceIte, mul_zero, Real.sin_zero, zero_div]
          have harg : (m : ℝ) * (2 * π) = ((2 * m : ℕ) : ℝ) * π := by push_cast; ring
          rw [harg, Real.sin_nat_mul_pi, zero_div]
      · have h0' : (π - 0) / 2 - (π / 2) * Real.sinh (b * (π - 0)) / Real.sinh (π * b) = 0 := by
          have hzero := hypSawtooth_zero b hb
          dsimp [hypSawtooth] at hzero
          linarith
        have h2pi' : (π - 2 * π) / 2 -
            (π / 2) * Real.sinh (b * (π - 2 * π)) / Real.sinh (π * b) = 0 := by
          have h2pi := hypSawtooth_two_pi b hb
          dsimp [hypSawtooth] at h2pi
          linarith
        rw [h0', h2pi']
  intro y hy
  have hT : Fact ((0 : ℝ) < 2 * π) := ⟨by positivity⟩
  let F : C(AddCircle (2 * π), ℂ) :=
    ContinuousMap.mk ((↑) ∘ periodizedHypSawtooth hT b)
      (Complex.continuous_ofReal.comp (continuous_periodizedHypSawtooth hT b hb))
  have hF0 : AddCircle.fourierCoeff F 0 = 0 := by
    simpa [F] using fourierCoeff_periodizedHypSawtooth_zero hT b
  have hFnz : ∀ {n : ℤ}, n ≠ 0 → AddCircle.fourierCoeff F n =
      Complex.I * (b : ℂ) ^ 2 / (2 * (n : ℂ) * ((n : ℂ) ^ 2 + (b : ℂ) ^ 2)) := by
    intro n hn
    simpa [F] using fourierCoeff_periodizedHypSawtooth_ne_zero hT b hb hn
  have hc_summ : Summable (AddCircle.fourierCoeff F) := by
    have hcoeff : ∀ n : ℤ, ‖AddCircle.fourierCoeff F n‖ ≤
        if n = 0 then 0 else (b ^ 2 / 2) / |(n : ℝ)| ^ 3 := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · rw [hF0]
        simp
      · simp only [hn, ↓reduceIte]
        rw [hFnz hn, norm_div, norm_mul, Complex.norm_I, one_mul, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, sq_abs]
        have hden : ‖2 * (n : ℂ) * ((n : ℂ) ^ 2 + (b : ℂ) ^ 2)‖ =
            2 * |(n : ℝ)| * ((n : ℝ) ^ 2 + b ^ 2) := by
          rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_intCast]
          congr 1
          have hpos : 0 ≤ (n : ℝ) ^ 2 + b ^ 2 := by positivity
          have : (n : ℂ) ^ 2 + (b : ℂ) ^ 2 = (((n : ℝ) ^ 2 + b ^ 2 : ℝ) : ℂ) := by push_cast; rfl
          rw [this, Complex.norm_of_nonneg hpos]
        rw [hden]
        have hposn : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
        have hsq : |(n : ℝ)| ^ 2 ≤ (n : ℝ) ^ 2 + b ^ 2 := by
          rw [sq_abs]
          linarith [sq_nonneg b]
        calc b ^ 2 / (2 * |(n : ℝ)| * ((n : ℝ) ^ 2 + b ^ 2))
            ≤ b ^ 2 / (2 * |(n : ℝ)| * |(n : ℝ)| ^ 2) := by gcongr
          _ = b ^ 2 / 2 / |(n : ℝ)| ^ 3 := by ring
    refine .of_norm_bounded
      (g := fun n : ℤ ↦ if n = 0 then (0 : ℝ) else (b ^ 2 / 2) / |(n : ℝ)| ^ 3) ?_ hcoeff
    have hpow : Summable (fun n : ℤ ↦ (b ^ 2 / 2) * (1 / |(n : ℝ)| ^ 3)) := by
      refine Summable.mul_left _ ?_
      have hs : Summable (fun n : ℤ ↦ |1 / (n : ℝ) ^ 3|) := by
        rw [summable_abs_iff, Real.summable_one_div_int_pow]
        norm_num
      refine hs.congr fun n ↦ ?_
      simp [abs_pow]
    refine hpow.congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn, div_eq_mul_inv]
  have hpt := AddCircle.hasSum_fourier_series_apply_of_summable hc_summ (y : AddCircle (2 * π))
  have hnat := hpt.nat_add_neg
  have hval : F (y : AddCircle (2 * π)) = ((hypSawtooth b y : ℝ) : ℂ) := by
    simp only [F, ContinuousMap.coe_mk, Function.comp_apply, Complex.ofReal_inj,
      periodizedHypSawtooth]
    rw [AddCircle.liftIco_coe_apply (show y ∈ Set.Ico 0 (0 + 2 * π) by simpa using hy)]
  rw [hval] at hnat
  have hre := (Complex.hasSum_iff _ _).mp (hnat.div_const (-(b : ℂ) ^ 2)) |>.1
  refine hasSum_congr_eq hre (fun m ↦ ?_) ?_
  · rcases eq_or_ne m 0 with rfl | hm
    · simp only [↓reduceIte, CharP.cast_eq_zero, neg_zero, hF0, zero_smul, add_zero, zero_div,
        Complex.zero_re]
    · have hmZ : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm
      have hnegZ : -(m : ℤ) ≠ 0 := neg_ne_zero.mpr hmZ
      simp only [hm, ↓reduceIte]
      rw [hFnz hmZ, hFnz hnegZ]
      have hf1 : AddCircle.fourier (m : ℤ) (y : AddCircle (2 * π)) =
          Complex.exp (Complex.I * (m : ℂ) * (y : ℂ)) := by
        rw [AddCircle.fourier_coe_apply]
        congr 1
        have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        push_cast; field_simp [hpi]
      have hf2 : AddCircle.fourier (-(m : ℤ)) (y : AddCircle (2 * π)) =
          Complex.exp (-Complex.I * (m : ℂ) * (y : ℂ)) := by
        rw [AddCircle.fourier_coe_apply]
        congr 1
        have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        push_cast; field_simp [hpi]
      rw [smul_eq_mul, smul_eq_mul, hf1, hf2]
      have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
      have hdenC : (m : ℂ) ^ 2 + (b : ℂ) ^ 2 ≠ 0 := by
        have hpos : 0 < (m : ℝ) ^ 2 + b ^ 2 := by positivity
        exact_mod_cast hpos.ne'
      simp only [Int.cast_neg, Int.cast_natCast]
      have hcomb : (Complex.I * (b : ℂ) ^ 2 / (2 * (m : ℂ) * ((m : ℂ) ^ 2 + (b : ℂ) ^ 2)) *
            Complex.exp (Complex.I * (m : ℂ) * (y : ℂ)) +
          Complex.I * (b : ℂ) ^ 2 /
            (2 * -(m : ℂ) * ((-(m : ℂ)) ^ 2 + (b : ℂ) ^ 2)) *
            Complex.exp (-Complex.I * (m : ℂ) * (y : ℂ))) / (-(b : ℂ) ^ 2) =
          Complex.sin ((m : ℂ) * (y : ℂ)) / ((m : ℂ) * ((m : ℂ) ^ 2 + (b : ℂ) ^ 2)) := by
        rw [Complex.sin]
        have he1 : Complex.I * (m : ℂ) * (y : ℂ) = (m : ℂ) * (y : ℂ) * Complex.I := by ring
        have he2 : -Complex.I * (m : ℂ) * (y : ℂ) = -((m : ℂ) * (y : ℂ) * Complex.I) := by ring
        rw [he1, he2]
        field_simp [hmC, hbC, hdenC, Complex.I_ne_zero]
        ring
      rw [hcomb]
      have hreal : Complex.sin ((m : ℂ) * (y : ℂ)) / ((m : ℂ) * ((m : ℂ) ^ 2 + (b : ℂ) ^ 2)) =
          ((Real.sin ((m : ℝ) * y) / ((m : ℝ) * ((m : ℝ) ^ 2 + b ^ 2)) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hreal, Complex.ofReal_re]
  · rw [hF0, zero_smul, add_zero]
    have hdiv : ((hypSawtooth b y : ℝ) : ℂ) / (-(b : ℂ) ^ 2) =
        ((-hypSawtooth b y / b ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hdiv, Complex.ofReal_re]
    dsimp [hypSawtooth]
    ring

/-- Conditional trigonometric-hyperbolic identity `(C.5)` for `b ≠ 0` and `0 < x < 2π`:
`∑_{m=1}^∞ m sin (m x) / (m^2 + b^2) = (π / 2) sinh(b(π - x)) / sinh(π b)`. -/
theorem tendsto_sum_mul_sin_div_sq_add {b : ℝ} (hb : b ≠ 0) {x : ℝ} (hx0 : 0 < x)
    (hx2pi : x < 2 * π) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Ico 1 N,
        (m : ℝ) * Real.sin ((m : ℝ) * x) / ((m : ℝ) ^ 2 + b ^ 2))
      atTop (𝓝 ((π / 2) * Real.sinh (b * (π - x)) / Real.sinh (π * b))) := by
  have h1 := tendsto_sum_sin_div hx0 hx2pi
  have h2 := (hasSum_sin_div_mul_sq_add hb ⟨hx0.le, hx2pi.le⟩).mul_left (b ^ 2)
  have h2_tend : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Ico 1 N,
      b ^ 2 * Real.sin ((m : ℝ) * x) / ((m : ℝ) * ((m : ℝ) ^ 2 + b ^ 2)))
      atTop (𝓝 ((π - x) / 2 - (π / 2) * Real.sinh (b * (π - x)) / Real.sinh (π * b))) := by
    have hlim := h2.tendsto_sum_nat
    have hrhs : b ^ 2 * (((π - x) / 2 - (π / 2) * Real.sinh (b * (π - x)) /
        Real.sinh (π * b)) / b ^ 2) =
        (π - x) / 2 - (π / 2) * Real.sinh (b * (π - x)) / Real.sinh (π * b) := by
      field_simp [hb]
    rw [hrhs] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [← Finset.sum_range_add_sum_Ico _ hN, Finset.sum_range_one]
    simp only [↓reduceIte, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm0 : m ≠ 0 := Nat.ne_of_gt (Finset.mem_Ico.mp hm).1
    simp only [hm0, ↓reduceIte]
    ring
  have hsub := h1.sub h2_tend
  have hrhs : (π - x) / 2 - ((π - x) / 2 - (π / 2) * Real.sinh (b * (π - x)) /
      Real.sinh (π * b)) = (π / 2) * Real.sinh (b * (π - x)) / Real.sinh (π * b) := by ring
  rw [hrhs] at hsub
  refine hsub.congr fun N ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.mem_Ico.mp hm).1)
  have hden : (m : ℝ) ^ 2 + b ^ 2 ≠ 0 := by positivity
  field_simp [hm0, hden]
  ring

/-- Squared-resolvent trigonometric-hyperbolic identity for `b ≠ 0` and `x ∈ [0, 2π]`:
`∑_{m=1}^∞ m sin (m x) / (m^2 + b^2)^2 =
(π / (4 b sinh^2(π b))) * (x sinh(π b) cosh(b(π - x)) - π sinh(b x))`. -/
theorem hasSum_mul_sin_div_sq_add_sq {b : ℝ} (hb : b ≠ 0) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (2 * π)) :
    HasSum (fun m : ℕ ↦ if m = 0 then (0 : ℝ) else
        (m : ℝ) * Real.sin ((m : ℝ) * x) / ((m : ℝ) ^ 2 + b ^ 2) ^ 2)
      ((π / (4 * b * Real.sinh (π * b) ^ 2)) *
        (x * Real.sinh (π * b) * Real.cosh (b * (π - x)) - π * Real.sinh (b * x))) := by
  let t : Set ℝ := if 0 < b then Set.Ioo (b / 2) (2 * b) else Set.Ioo (2 * b) (b / 2)
  have hb_mem : b ∈ t := by
    dsimp [t]
    split_ifs with hpos
    · constructor <;> linarith
    · have hb_neg : b < 0 := lt_of_le_of_ne (not_lt.mp hpos) hb
      constructor <;> linarith
  have ht_open : IsOpen t := by dsimp [t]; split_ifs <;> exact isOpen_Ioo
  have ht_pre : IsPreconnected t := by dsimp [t]; split_ifs <;> exact isPreconnected_Ioo
  have ht_ne : ∀ y ∈ t, y ≠ 0 := fun y hy ↦ by
    dsimp [t] at hy; split_ifs at hy with hpos <;> linarith [hy.1, hy.2]
  have ht_bdd : ∀ y ∈ t, |y| ≤ 2 * |b| := fun y hy ↦ by
    dsimp [t] at hy
    split_ifs at hy with hpos
    · rw [abs_of_pos (by linarith [hy.1]), abs_of_pos hpos]; linarith [hy.2]
    · have hb_neg : b < 0 := lt_of_le_of_ne (not_lt.mp hpos) hb
      rw [abs_of_neg (by linarith [hy.2]), abs_of_neg hb_neg]; linarith [hy.1]
  let g : ℕ → ℝ → ℝ := fun m y ↦ if m = 0 then 0 else
    y ^ 2 * Real.sin ((m : ℝ) * x) / ((m : ℝ) * ((m : ℝ) ^ 2 + y ^ 2))
  let g' : ℕ → ℝ → ℝ := fun m y ↦ if m = 0 then 0 else
    2 * y * (m : ℝ) * Real.sin ((m : ℝ) * x) / ((m : ℝ) ^ 2 + y ^ 2) ^ 2
  let u : ℕ → ℝ := fun m ↦ if m = 0 then 0 else 4 * |b| / (m : ℝ) ^ 3
  have hu : Summable u := by
    have hpow : Summable (fun m : ℕ ↦ (4 * |b|) * (1 / (m : ℝ) ^ 3)) :=
      (Real.summable_one_div_nat_pow.mpr (by norm_num)).mul_left (4 * |b|)
    refine hpow.congr fun m ↦ ?_
    rcases eq_or_ne m 0 with rfl | hm
    · simp [u]
    · simp [u, hm, div_eq_mul_inv]
  have hg_deriv : ∀ m y, y ∈ t → HasDerivAt (g m) (g' m y) y := by
    intro m y _
    rcases eq_or_ne m 0 with rfl | hm
    · simpa [g, g'] using hasDerivAt_const y (0 : ℝ)
    · simp only [g, g', hm, ↓reduceIte]
      have hden : (m : ℝ) * ((m : ℝ) ^ 2 + y ^ 2) ≠ 0 := by
        have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
        positivity
      have hnum : HasDerivAt (fun z : ℝ ↦ z ^ 2 * Real.sin ((m : ℝ) * x))
          (2 * y * Real.sin ((m : ℝ) * x)) y := by
        simpa using ((hasDerivAt_pow 2 y).mul_const (Real.sin ((m : ℝ) * x)))
      have hden_d : HasDerivAt (fun z : ℝ ↦ (m : ℝ) * ((m : ℝ) ^ 2 + z ^ 2))
          ((m : ℝ) * (2 * y)) y := by
        have hz := ((hasDerivAt_const y ((m : ℝ) ^ 2)).add (hasDerivAt_pow 2 y)).const_mul (m : ℝ)
        simpa using hz
      refine (hnum.div hden_d hden).congr_deriv ?_
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      have hm2y : (m : ℝ) ^ 2 + y ^ 2 ≠ 0 := by positivity
      field_simp [hm0, hm2y]
      ring
  have hg'_bdd : ∀ m y, y ∈ t → ‖g' m y‖ ≤ u m := by
    intro m y hy
    rcases eq_or_ne m 0 with rfl | hm
    · simp [g', u]
    · simp only [g', u, hm, ↓reduceIte, Real.norm_eq_abs, abs_div]
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      have hden_pos : 0 < ((m : ℝ) ^ 2 + y ^ 2) ^ 2 :=
        pow_pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos hm_pos) (sq_nonneg y)) 2
      have hden : ((m : ℝ) ^ 2 + y ^ 2) ^ 2 ≥ (m : ℝ) ^ 4 := by
        have h1 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 + y ^ 2 := le_add_of_nonneg_right (sq_nonneg y)
        nlinarith [sq_nonneg (m : ℝ)]
      have habs_num : |2 * y * (m : ℝ) * Real.sin ((m : ℝ) * x)| ≤ 4 * |b| * (m : ℝ) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hm_pos]
        have hy_le := ht_bdd y hy
        calc 2 * |y| * (m : ℝ) * |Real.sin ((m : ℝ) * x)|
            ≤ 2 * (2 * |b|) * (m : ℝ) * 1 := by
              gcongr; exact Real.abs_sin_le_one _
          _ = 4 * |b| * (m : ℝ) := by ring
      rw [abs_of_pos hden_pos]
      calc |2 * y * (m : ℝ) * Real.sin ((m : ℝ) * x)| / ((m : ℝ) ^ 2 + y ^ 2) ^ 2
          ≤ (4 * |b| * (m : ℝ)) / (m : ℝ) ^ 4 :=
            div_le_div₀ (by positivity) habs_num (by positivity) hden
        _ = 4 * |b| / (m : ℝ) ^ 3 := by
          field_simp [hm_pos.ne']
  have hg_sum : ∀ y ∈ t, HasSum (fun m ↦ g m y)
      ((π - x) / 2 - (π / 2) * Real.sinh (y * (π - x)) / Real.sinh (π * y)) := by
    intro y hy
    have h0 := (hasSum_sin_div_mul_sq_add (ht_ne y hy) hx).mul_left (y ^ 2)
    refine hasSum_congr_eq h0 (fun m ↦ ?_) ?_
    · rcases eq_or_ne m 0 with rfl | hm
      · simp [g]
      · simp only [g, hm, ↓reduceIte]
        ring
    · field_simp [ht_ne y hy]
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hu ht_open ht_pre hg_deriv hg'_bdd hb_mem
    (hg_sum b hb_mem).summable hb_mem
  have htsum_eq : Set.EqOn (fun y : ℝ ↦ ∑' m : ℕ, g m y)
      (fun y : ℝ ↦ (π - x) / 2 - (π / 2) * Real.sinh (y * (π - x)) / Real.sinh (π * y)) t :=
    fun y hy ↦ (hg_sum y hy).tsum_eq
  have htsum_deriv' : HasDerivAt (fun y : ℝ ↦ (π - x) / 2 - (π / 2) * Real.sinh (y * (π - x)) /
      Real.sinh (π * y)) (∑' m : ℕ, g' m b) b :=
    htsum_deriv.congr_of_eventuallyEq (htsum_eq.eventuallyEq_of_mem (ht_open.mem_nhds hb_mem)).symm
  have hsh_ne : Real.sinh (π * b) ≠ 0 := Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hb)
  have hcalc_deriv : HasDerivAt (fun y : ℝ ↦ (π - x) / 2 - (π / 2) * Real.sinh (y * (π - x)) /
      Real.sinh (π * y))
      (-(π / 2) * (((π - x) * Real.cosh (b * (π - x)) * Real.sinh (π * b) -
        π * Real.sinh (b * (π - x)) * Real.cosh (π * b)) / Real.sinh (π * b) ^ 2)) b := by
    have hnum_d : HasDerivAt (fun y : ℝ ↦ Real.sinh (y * (π - x)))
        ((π - x) * Real.cosh (b * (π - x))) b := by
      have h1 : HasDerivAt (fun y : ℝ ↦ y * (π - x)) (π - x) b := by
        simpa using (hasDerivAt_id b).mul_const (π - x)
      simpa [mul_comm] using h1.sinh
    have hden_d : HasDerivAt (fun y : ℝ ↦ Real.sinh (π * y)) (π * Real.cosh (π * b)) b := by
      have h1 : HasDerivAt (fun y : ℝ ↦ π * y) π b := by
        simpa using (hasDerivAt_id b).const_mul π
      simpa [mul_comm] using h1.sinh
    have hq := (hnum_d.div hden_d hsh_ne).const_mul (π / 2)
    have hsub := (hasDerivAt_const b ((π - x) / 2)).sub hq
    have hfun : (fun y : ℝ ↦ (π - x) / 2 - (π / 2) * Real.sinh (y * (π - x)) / Real.sinh (π * y)) =
        (fun _ ↦ (π - x) / 2) -
          fun y ↦ (π / 2) * (Real.sinh (y * (π - x)) / Real.sinh (π * y)) := by
      ext y; simp [Pi.sub_apply, mul_div_assoc]
    rw [hfun]
    refine hsub.congr_deriv ?_
    ring
  have htsum_val := htsum_deriv'.unique hcalc_deriv
  have hg'_summ : Summable (fun m ↦ g' m b) :=
    .of_norm_bounded hu fun m ↦ hg'_bdd m b hb_mem
  have hdiv2b := hg'_summ.hasSum.mul_left (1 / (2 * b))
  have hsinh_id : (π - x) * Real.cosh (b * (π - x)) * Real.sinh (π * b) -
      π * Real.sinh (b * (π - x)) * Real.cosh (π * b) =
      -(x * Real.sinh (π * b) * Real.cosh (b * (π - x)) - π * Real.sinh (b * x)) := by
    have h1 := Real.sinh_sub (b * (π - x)) (π * b)
    have harg : b * (π - x) - π * b = -(b * x) := by ring
    rw [harg, Real.sinh_neg] at h1
    linear_combination π * h1
  refine hasSum_congr_eq hdiv2b (fun m ↦ ?_) ?_
  · rcases eq_or_ne m 0 with rfl | hm
    · simp [g']
    · simp only [g', hm, ↓reduceIte]
      field_simp [hb]
  · rw [htsum_val, hsinh_id]
    field_simp [hb, hsh_ne]
    ring

end HyperbolicSineSeries

end Fourier

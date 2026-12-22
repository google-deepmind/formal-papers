module

public import PaperLib.Analysis.SpecialFunctions.PolylogSingularity
public import PaperLib.Analysis.SpecialFunctions.RealPolylog
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Harmonic.Defs

import PaperLib.NumberTheory.BernoulliPolynomial.HyperbolicGenerating
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Integer-Weight Singular Expansion of the Polylogarithm

This module establishes the DLMF 25.12.12 integer-weight singular expansion of the polylogarithm
at positive integer weights `n ≥ 1`, complementing the non-integer expansion in
`PaperLib.Analysis.SpecialFunctions.PolylogSingularity`:
$$
  \mathrm{Li}_n(e^\mu) = \frac{\mu^{n-1}}{(n-1)!}\bigl(H_{n-1} - \log(-\mu)\bigr)
    + \sum_{\substack{k=0 \\ k \neq n - 1}}^{\infty} \frac{\zeta(n - k)}{k!}\,\mu^k,
$$
where $H_{n-1} = \sum_{j=1}^{n-1} 1/j$ is the $(n-1)$-th harmonic number and
`Complex.zetaSeriesWithoutPole n μ` denotes the regularized zeta power series omitting the pole
term `k + 1 = n`.

On the open punctured half-disc `μ.re < 0`, `‖μ‖ < 2 * Real.pi`, the identity holds for all
`1 ≤ n`. On the closed half-disc `μ.re ≤ 0`, `μ ≠ 0`, `‖μ‖ < 2 * Real.pi`, the identity holds
for `Complex.polylog n` for all `2 ≤ n`; at `n = 1` and `μ.re = 0`, the Dirichlet series defining
`Complex.polylog 1 (Complex.exp μ)` is not unconditionally convergent and therefore evaluates to
`0` (for instance at `μ = Complex.I * Real.pi`), whereas the analytic continuation
`-Complex.log (1 - Complex.exp μ)` satisfies the `n = 1` singular expansion across the full
punctured half-disc. Specializing to `μ = -(α : ℂ)` for real `0 < α < 2 * Real.pi` yields the
real expansion for all `1 ≤ n` and sharp small-`α` asymptotics for `n = 2`, `n = 3`, and general
`n`.

## Main declarations

* `Complex.zetaSeriesWithoutPole`, `Complex.zetaSeriesWithoutPole_def`,
  `Complex.summable_zetaSeriesWithoutPole`, `Complex.hasDerivAt_zetaSeriesWithoutPole`,
  `Complex.continuousAt_zetaSeriesWithoutPole`: regularized zeta power series omitting
  `k + 1 = n`, its convergence on `‖μ‖ < 2 * Real.pi`, termwise derivative, and continuity.
* `Complex.norm_zetaSeriesWithoutPole_sub_sum_range_le`,
  `Complex.zetaSeriesWithoutPole_sub_sum_range_isBigO`: uniform tail bound and `O(μ ^ n)`
  estimate for `‖μ‖ ≤ Real.pi`.
* `Complex.neg_log_one_sub_exp_eq_tsum`: weight-one singular expansion of
  `-Complex.log (1 - Complex.exp μ)` on `μ.re ≤ 0`, `μ ≠ 0`, `‖μ‖ < 2 * Real.pi`.
* `Complex.polylog_exp_eq_harmonic_add_tsum_of_re_neg`,
  `Complex.polylog_exp_eq_harmonic_add_tsum`: integer-weight DLMF 25.12.12 singular expansion on
  `μ.re < 0` (`1 ≤ n`) and on `μ.re ≤ 0`, `μ ≠ 0` (`2 ≤ n`), together with the boundary sharpness
  witness `Complex.polylog_one_exp_I_mul_pi_ne`.
* `Real.polylog_exp_neg_eq_harmonic_add_tsum`: real integer-weight expansion of
  `Real.polylog n (Real.exp (-α))` for `1 ≤ n` and `0 < α < 2 * Real.pi`.
* `Real.polylog_exp_neg_sub_partial_isBigO`, `Real.polylog_two_exp_neg_isBigO`,
  `Real.polylog_two_exp_neg_isEquivalent`, `Real.tendsto_polylog_two_exp_neg_sub_zeta_div`,
  `Real.polylog_three_exp_neg_isBigO`, `Real.polylog_exp_neg_sub_zeta_linear_isLittleO`,
  `Real.tendsto_polylog_exp_neg_sub_zeta_div`,
  `Real.polylog_exp_neg_sub_zeta_linear_isBigO`: small-`α` expansion corollaries as `α → 0⁺`.

## References

* Piotr Bialas, Zdzislaw Burda, Desmond A. Johnston, *R\'enyi Entropy of Zeta-Urns*,
  arXiv:2307.14472 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Asymptotics Nat Topology

namespace Complex

private lemma two_pi_pos : (0 : ℝ) < 2 * Real.pi :=
  mul_pos two_pos Real.pi_pos

private lemma exp_sub_one_ne_zero_of_ne_zero {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 2 * Real.pi) :
    Complex.exp z - 1 ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h)
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Int.cast_zero, zero_mul] at hk
    exact hz0 hk
  · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    have hnorm_k : 2 * Real.pi ≤ ‖z‖ := by
      rw [hk, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      nlinarith [two_pi_pos]
    linarith

private lemma one_sub_exp_mem_slitPlane {μ : ℂ} (hμ_re : μ.re ≤ 0) (hμ_ne : μ ≠ 0)
    (hμ_norm : ‖μ‖ < 2 * Real.pi) : 1 - Complex.exp μ ∈ Complex.slitPlane := by
  rw [Complex.slitPlane_eq_union]
  by_cases him : (1 - Complex.exp μ).im = 0
  · left
    change 0 < (1 - Complex.exp μ).re
    by_contra hle
    push Not at hle
    have hexp_norm : ‖Complex.exp μ‖ ≤ 1 := by
      rw [Complex.norm_exp]
      exact Real.exp_le_one_iff.mpr hμ_re
    have hexp_re_le : (Complex.exp μ).re ≤ 1 := (Complex.re_le_norm _).trans hexp_norm
    have hexp_re : (Complex.exp μ).re = 1 := by
      simp only [Complex.sub_re, Complex.one_re] at hle
      linarith
    have hexp_im : (Complex.exp μ).im = 0 := by
      simp only [Complex.sub_im, Complex.one_im, zero_sub, neg_eq_zero] at him
      exact him
    have hexp1 : Complex.exp μ - 1 = 0 := sub_eq_zero.mpr (Complex.ext hexp_re hexp_im)
    exact exp_sub_one_ne_zero_of_ne_zero hμ_ne hμ_norm hexp1
  · exact Or.inr him

private lemma neg_mem_slitPlane_of_re_nonpos {μ : ℂ} (hμ_re : μ.re ≤ 0) (hμ_ne : μ ≠ 0) :
    -μ ∈ Complex.slitPlane := by
  rw [Complex.slitPlane_eq_union]
  by_cases hre0 : μ.re = 0
  · right
    intro him0
    apply hμ_ne
    exact Complex.ext hre0 (by simpa using him0)
  · left
    have hlt : μ.re < 0 := lt_of_le_of_ne hμ_re hre0
    simp [hlt]

private lemma tendsto_sub_ofReal (μ : ℂ) :
    Tendsto (fun ε : ℝ ↦ μ - (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 μ) := by
  have hc : ContinuousAt (fun ε : ℝ ↦ μ - (ε : ℂ)) 0 :=
    continuousAt_const.sub Complex.continuous_ofReal.continuousAt
  simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))

/-! ### Regularized Zeta Power Series -/

/-- The regularized zeta power series obtained from `∑' k : ℕ, ζ(n - k) / k! * z ^ k` by
omitting the pole term `k + 1 = n` (where `n - k = 1`). -/
@[expose] noncomputable def zetaSeriesWithoutPole (n : ℕ) (z : ℂ) : ℂ :=
  ∑' k : ℕ,
    if k + 1 = n then 0
    else riemannZeta ((n : ℂ) - (k : ℂ)) / (k.factorial : ℂ) * z ^ k

/-- Definitional unfolding of `Complex.zetaSeriesWithoutPole`. -/
theorem zetaSeriesWithoutPole_def (n : ℕ) (z : ℂ) :
    zetaSeriesWithoutPole n z =
      ∑' k : ℕ,
        if k + 1 = n then 0
        else riemannZeta ((n : ℂ) - (k : ℂ)) / (k.factorial : ℂ) * z ^ k :=
  rfl

private lemma norm_riemannZeta_neg_nat_le (m : ℕ) :
    ‖riemannZeta (-(m : ℂ))‖ ≤ (m.factorial : ℝ) / (2 * Real.pi) ^ m := by
  rcases m with _ | m
  · simp [riemannZeta_zero]
    norm_num
  · rcases Nat.even_or_odd (m + 1) with ⟨j, hj⟩ | ⟨j, hj⟩
    · rcases j with _ | j
      · omega
      · have hcast : -(((m + 1 : ℕ) : ℂ)) = -2 * ((j : ℂ) + 1) := by
          have : m + 1 = 2 * (j + 1) := by omega
          rw [this]
          push_cast
          ring
        rw [hcast, riemannZeta_neg_two_mul_nat_add_one, norm_zero]
        positivity
    · have hm : m + 1 = 2 * j + 1 := by omega
      have hb := Bernoulli.abs_bernoulli_le_factorial (j + 1)
      rw [show 2 * (j + 1) = 2 * j + 2 by ring,
        show 2 * j + 2 - 1 = 2 * j + 1 by omega] at hb
      have hnorm : ‖riemannZeta (-((2 * j + 1 : ℕ) : ℂ))‖ =
          |(_root_.bernoulli (2 * j + 2) : ℝ)| / ((2 * j + 2 : ℕ) : ℝ) := by
        rw [← ofReal_riemannZeta_neg_nat_re (2 * j + 1), Complex.norm_real, Real.norm_eq_abs,
          riemannZeta_neg_nat_re (2 * j + 1), Odd.neg_one_pow ⟨j, rfl⟩,
          neg_one_mul, abs_div, abs_neg]
        have hpos : (0 : ℝ) < ((2 * j + 1 : ℕ) : ℝ) + 1 := by positivity
        rw [abs_of_pos hpos, show (2 * j + 1 : ℕ) + 1 = 2 * j + 2 by omega,
          show ((2 * j + 1 : ℕ) : ℝ) + 1 = ((2 * j + 2 : ℕ) : ℝ) by push_cast; ring]
      rw [hm, hnorm]
      have hden_pos : (0 : ℝ) < (2 * j + 2 : ℝ) := by positivity
      calc
        |(_root_.bernoulli (2 * j + 2) : ℝ)| / ((2 * j + 2 : ℕ) : ℝ)
            ≤ (((2 * j + 2).factorial : ℝ) / (2 * Real.pi) ^ (2 * j + 1)) /
                ((2 * j + 2 : ℕ) : ℝ) := by gcongr
        _ = ((2 * j + 1).factorial : ℝ) / (2 * Real.pi) ^ (2 * j + 1) := by
              rw [show 2 * j + 2 = (2 * j + 1) + 1 by ring, Nat.factorial_succ, Nat.cast_mul,
                Nat.cast_add, Nat.cast_one]
              field_simp [hden_pos.ne', two_pi_pos.ne']

private lemma summable_norm_zetaSeriesWithoutPole_term (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < 2 * Real.pi) :
    Summable fun k : ℕ ↦
      ‖if k + 1 = n then 0 else
        riemannZeta ((n : ℂ) - (k : ℂ)) / (k.factorial : ℂ)‖ * r ^ k := by
  have hq0 : 0 ≤ r / (2 * Real.pi) := div_nonneg hr0 two_pi_pos.le
  have hq1 : r / (2 * Real.pi) < 1 := (div_lt_one two_pi_pos).mpr hr
  have hgeom : Summable fun j : ℕ ↦ r ^ n * (r / (2 * Real.pi)) ^ j :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left (r ^ n)
  refine (summable_nat_add_iff n).1 ?_
  refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_
  have hne : (j + n) + 1 ≠ n := by omega
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
  have hsub : (n : ℂ) - ((j + n : ℕ) : ℂ) = -(j : ℂ) := by push_cast; ring
  have hfac_le : (j.factorial : ℝ) ≤ ((j + n).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_add_right j n)
  have hfac_pos : (0 : ℝ) < ((j + n).factorial : ℝ) := by positivity
  rw [hsub, norm_div, Complex.norm_natCast, pow_add]
  have hzeta := norm_riemannZeta_neg_nat_le j
  have hdiv : ‖riemannZeta (-(j : ℂ))‖ / ((j + n).factorial : ℝ) ≤ 1 / (2 * Real.pi) ^ j := by
    calc
      ‖riemannZeta (-(j : ℂ))‖ / ((j + n).factorial : ℝ)
          ≤ ((j.factorial : ℝ) / (2 * Real.pi) ^ j) / ((j + n).factorial : ℝ) := by gcongr
      _ = ((j.factorial : ℝ) / ((j + n).factorial : ℝ)) / (2 * Real.pi) ^ j := by ring
      _ ≤ 1 / (2 * Real.pi) ^ j := by
            gcongr
            exact (div_le_one hfac_pos).mpr hfac_le
  calc
    ‖riemannZeta (-(j : ℂ))‖ / ((j + n).factorial : ℝ) * (r ^ j * r ^ n)
        ≤ (1 / (2 * Real.pi) ^ j) * (r ^ j * r ^ n) := by gcongr
    _ = r ^ n * (r / (2 * Real.pi)) ^ j := by rw [div_pow]; ring

/-- On the disc `‖μ‖ < 2 * Real.pi`, the regularized zeta power series is summable for every
`n : ℕ`. -/
theorem summable_zetaSeriesWithoutPole (n : ℕ) {μ : ℂ} (hμ : ‖μ‖ < 2 * Real.pi) :
    Summable fun k : ℕ ↦
      if k + 1 = n then 0
      else riemannZeta ((n : ℂ) - (k : ℂ)) / (k.factorial : ℂ) * μ ^ k := by
  refine (summable_norm_zetaSeriesWithoutPole_term n (norm_nonneg μ) hμ).of_norm_bounded
    fun k ↦ ?_
  by_cases hk : k + 1 = n
  · simp [hk]
  · simp [hk, norm_pow]

/-- Evaluation of `Complex.zetaSeriesWithoutPole n` at `z = 0`. -/
theorem zetaSeriesWithoutPole_zero (n : ℕ) :
    zetaSeriesWithoutPole n 0 = if n = 1 then 0 else riemannZeta (n : ℂ) := by
  rw [zetaSeriesWithoutPole_def,
    (summable_zetaSeriesWithoutPole n (by simpa using two_pi_pos)).tsum_eq_zero_add]
  have htail : (∑' k : ℕ,
      if (k + 1) + 1 = n then (0 : ℂ) else
        riemannZeta ((n : ℂ) - ((k + 1 : ℕ) : ℂ)) / ((k + 1).factorial : ℂ) *
          (0 : ℂ) ^ (k + 1)) = 0 := by
    have h0 : ∀ k : ℕ,
        (if (k + 1) + 1 = n then (0 : ℂ) else
          riemannZeta ((n : ℂ) - ((k + 1 : ℕ) : ℂ)) / ((k + 1).factorial : ℂ) *
            (0 : ℂ) ^ (k + 1)) = 0 := fun k ↦ by
      simp [zero_pow (Nat.succ_ne_zero k)]
    simp_rw [h0]
    exact tsum_zero
  rw [htail, add_zero]
  rcases eq_or_ne n 1 with rfl | hn
  · simp
  · have h01 : (0 : ℕ) + 1 ≠ n := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h01), ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]
    simp

/-- At weight `1` and `z = 0`, `Complex.zetaSeriesWithoutPole 1 0 = 0`. -/
@[simp]
theorem zetaSeriesWithoutPole_one_zero : zetaSeriesWithoutPole 1 0 = 0 := by
  simp [zetaSeriesWithoutPole_zero]

/-- For `n ≠ 1`, `Complex.zetaSeriesWithoutPole n 0 = riemannZeta (n : ℂ)`. -/
theorem zetaSeriesWithoutPole_zero_of_ne_one {n : ℕ} (hn : n ≠ 1) :
    zetaSeriesWithoutPole n 0 = riemannZeta (n : ℂ) := by
  rw [zetaSeriesWithoutPole_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]

/-- Termwise complex differentiation of the regularized zeta power series on `‖μ‖ < 2 * Real.pi`:
`d/dμ zetaSeriesWithoutPole (n + 1) μ = zetaSeriesWithoutPole n μ`. -/
theorem hasDerivAt_zetaSeriesWithoutPole (n : ℕ) {μ : ℂ} (hμ : ‖μ‖ < 2 * Real.pi) :
    HasDerivAt (zetaSeriesWithoutPole (n + 1)) (zetaSeriesWithoutPole n μ) μ := by
  let r : ℝ := (‖μ‖ + 2 * Real.pi) / 2
  have hr_pos : 0 < r := half_pos (add_pos_of_nonneg_of_pos (norm_nonneg μ) two_pi_pos)
  have hr_lt : r < 2 * Real.pi := by dsimp [r]; linarith
  have hμ_mem : μ ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [r]; linarith
  let g : ℕ → ℂ → ℂ := fun k z ↦
    if k + 1 = n + 1 then 0 else
      riemannZeta (((n + 1 : ℕ) : ℂ) - (k : ℂ)) / (k.factorial : ℂ) * z ^ k
  let g' : ℕ → ℂ → ℂ := fun k z ↦
    if k = 0 then 0 else
      if (k - 1) + 1 = n then 0 else
        riemannZeta ((n : ℂ) - ((k - 1 : ℕ) : ℂ)) / ((k - 1).factorial : ℂ) * z ^ (k - 1)
  let u : ℕ → ℝ := fun k ↦
    if k = 0 then 0 else
      ‖if (k - 1) + 1 = n then 0 else
        riemannZeta ((n : ℂ) - ((k - 1 : ℕ) : ℂ)) / ((k - 1).factorial : ℂ)‖ * r ^ (k - 1)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    simpa [u] using summable_norm_zetaSeriesWithoutPole_term n hr_pos.le hr_lt
  have hg : ∀ k z, z ∈ Metric.ball (0 : ℂ) r → HasDerivAt (g k) (g' k z) z := by
    intro k z _
    cases k with
    | zero =>
      dsimp [g, g']
      split_ifs
      · exact hasDerivAt_const z (0 : ℂ)
      · simp only [pow_zero, mul_one]
        exact hasDerivAt_const z _
    | succ m =>
      by_cases hm : m + 1 = n
      · have hfun : g (m + 1) = fun _ ↦ (0 : ℂ) := funext fun _ ↦ by simp [g, hm]
        have hg'0 : g' (m + 1) z = 0 := by
          dsimp [g']
          split_ifs
          rfl
        rw [hfun, hg'0]
        exact hasDerivAt_const z (0 : ℂ)
      · have hfun : g (m + 1) = fun w ↦
            riemannZeta (((n + 1 : ℕ) : ℂ) - ((m + 1 : ℕ) : ℂ)) / ((m + 1).factorial : ℂ) *
              w ^ (m + 1) :=
          funext fun _ ↦ by simp [g, hm]
        rw [hfun]
        have hd := ((hasDerivAt_pow (m + 1) z).const_mul
          (riemannZeta (((n + 1 : ℕ) : ℂ) - ((m + 1 : ℕ) : ℂ)) / ((m + 1).factorial : ℂ)))
        refine hd.congr_deriv ?_
        simp only [g', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, hm]
        have hm1 : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        have hfac : (((m + 1).factorial : ℕ) : ℂ) = (m + 1 : ℂ) * (m.factorial : ℂ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hsub : ((n + 1 : ℕ) : ℂ) - ((m + 1 : ℕ) : ℂ) = (n : ℂ) - (m : ℂ) := by
          push_cast; ring
        rw [hfac, hsub]
        field_simp [hm1]
        push_cast
        ring
  have hg' : ∀ k z, z ∈ Metric.ball (0 : ℂ) r → ‖g' k z‖ ≤ u k := by
    intro k z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    cases k with
    | zero => simp [g', u]
    | succ m =>
      simp only [g', u, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      by_cases hm : m + 1 = n
      · simp [hm]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hm), norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz.le m)
          (norm_nonneg _)
  have hg0 : Summable fun k : ℕ ↦ g k 0 :=
    summable_zetaSeriesWithoutPole (n + 1) (by simpa using two_pi_pos)
  have hmain := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected hg hg' (Metric.mem_ball_self hr_pos) hg0 hμ_mem
  have hfun : (fun z ↦ ∑' k : ℕ, g k z) = zetaSeriesWithoutPole (n + 1) :=
    funext fun z ↦ (zetaSeriesWithoutPole_def (n + 1) z).symm
  rw [hfun] at hmain
  refine hmain.congr_deriv ?_
  have hg'μ : Summable fun k : ℕ ↦ g' k μ := hu.of_norm_bounded fun k ↦ hg' k μ hμ_mem
  rw [hg'μ.tsum_eq_zero_add]
  simp [g', zetaSeriesWithoutPole_def]

/-- Continuity of `Complex.zetaSeriesWithoutPole n` on the open disc `‖μ‖ < 2 * Real.pi`. -/
theorem continuousAt_zetaSeriesWithoutPole (n : ℕ) {μ : ℂ} (hμ : ‖μ‖ < 2 * Real.pi) :
    ContinuousAt (zetaSeriesWithoutPole n) μ := by
  let r : ℝ := (‖μ‖ + 2 * Real.pi) / 2
  have hr_pos : 0 < r := half_pos (add_pos_of_nonneg_of_pos (norm_nonneg μ) two_pi_pos)
  have hr_lt : r < 2 * Real.pi := by dsimp [r]; linarith
  have hμ_mem : μ ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [r]; linarith
  let u : ℕ → ℝ := fun k ↦
    ‖if k + 1 = n then 0 else riemannZeta ((n : ℂ) - (k : ℂ)) / (k.factorial : ℂ)‖ * r ^ k
  have hu : Summable u := summable_norm_zetaSeriesWithoutPole_term n hr_pos.le hr_lt
  have hcont : ContinuousOn (zetaSeriesWithoutPole n) (Metric.closedBall (0 : ℂ) r) := by
    rw [show zetaSeriesWithoutPole n = fun z ↦ ∑' k : ℕ, if k + 1 = n then 0 else
        riemannZeta ((n : ℂ) - (k : ℂ)) / (k.factorial : ℂ) * z ^ k from
      funext (zetaSeriesWithoutPole_def n)]
    refine continuousOn_tsum (fun k ↦ ?_) hu (fun k z hz ↦ ?_)
    · by_cases hk : k + 1 = n
      · simp [hk, continuousOn_const]
      · simp only [hk, ↓reduceIte]
        exact (continuous_const.mul (continuous_pow k)).continuousOn
    · rw [Metric.mem_closedBall, dist_zero_right] at hz
      by_cases hk : k + 1 = n
      · simp [hk, u]
      · simp only [hk, ↓reduceIte, u, norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz k) (norm_nonneg _)
  exact hcont.continuousAt (Metric.closedBall_mem_nhds_of_mem hμ_mem)

/-- Explicit remainder bound for truncating `Complex.zetaSeriesWithoutPole n μ` at
`Finset.range n` for `‖μ‖ ≤ Real.pi`. -/
theorem norm_zetaSeriesWithoutPole_sub_sum_range_le (n : ℕ) {μ : ℂ} (hμ : ‖μ‖ ≤ Real.pi) :
    ‖zetaSeriesWithoutPole n μ - ∑ k ∈ Finset.range n,
        if k + 1 = n then 0 else
          riemannZeta ((n : ℂ) - (k : ℂ)) / (k.factorial : ℂ) * μ ^ k‖ ≤
      2 * ‖μ‖ ^ n := by
  have hμ_lt : ‖μ‖ < 2 * Real.pi := lt_of_le_of_lt hμ (by linarith [Real.pi_pos])
  let f : ℕ → ℂ := fun k ↦
    if k + 1 = n then 0 else riemannZeta ((n : ℂ) - (k : ℂ)) / (k.factorial : ℂ) * μ ^ k
  have hf_sum : Summable f := summable_zetaSeriesWithoutPole n hμ_lt
  have hsplit := hf_sum.sum_add_tsum_nat_add n
  rw [zetaSeriesWithoutPole_def]
  change ‖(∑' k, f k) - ∑ k ∈ Finset.range n, f k‖ ≤ 2 * ‖μ‖ ^ n
  rw [← hsplit, add_sub_cancel_left]
  have hq : ‖μ‖ / (2 * Real.pi) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ two_pi_pos zero_lt_two]
    linarith
  have hterm : ∀ j : ℕ, ‖f (j + n)‖ ≤ ‖μ‖ ^ n * (1 / 2 : ℝ) ^ j := by
    intro j
    dsimp [f]
    have hne : (j + n) + 1 ≠ n := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    have hsub : (n : ℂ) - ((j + n : ℕ) : ℂ) = -(j : ℂ) := by push_cast; ring
    have hfac_le : (j.factorial : ℝ) ≤ ((j + n).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_right j n)
    have hfac_pos : (0 : ℝ) < ((j + n).factorial : ℝ) := by positivity
    rw [hsub, norm_mul, norm_div, Complex.norm_natCast, norm_pow, pow_add]
    have hdiv : ‖riemannZeta (-(j : ℂ))‖ / ((j + n).factorial : ℝ) ≤ 1 / (2 * Real.pi) ^ j := by
      calc
        ‖riemannZeta (-(j : ℂ))‖ / ((j + n).factorial : ℝ)
            ≤ ((j.factorial : ℝ) / (2 * Real.pi) ^ j) / ((j + n).factorial : ℝ) := by
              gcongr
              exact norm_riemannZeta_neg_nat_le j
        _ = ((j.factorial : ℝ) / ((j + n).factorial : ℝ)) / (2 * Real.pi) ^ j := by ring
        _ ≤ 1 / (2 * Real.pi) ^ j := by
              gcongr
              exact (div_le_one hfac_pos).mpr hfac_le
    calc
      ‖riemannZeta (-(j : ℂ))‖ / ((j + n).factorial : ℝ) * (‖μ‖ ^ j * ‖μ‖ ^ n)
          ≤ (1 / (2 * Real.pi) ^ j) * (‖μ‖ ^ j * ‖μ‖ ^ n) := by gcongr
      _ = ‖μ‖ ^ n * (‖μ‖ / (2 * Real.pi)) ^ j := by rw [div_pow]; ring
      _ ≤ ‖μ‖ ^ n * (1 / 2 : ℝ) ^ j := by gcongr
  have hgeom : Summable fun j : ℕ ↦ ‖μ‖ ^ n * (1 / 2 : ℝ) ^ j :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (‖μ‖ ^ n)
  have hsum_shift : Summable fun j : ℕ ↦ f (j + n) := (summable_nat_add_iff n).2 hf_sum
  have hnorm_sum : Summable fun j : ℕ ↦ ‖f (j + n)‖ := hsum_shift.norm
  calc
    ‖∑' j : ℕ, f (j + n)‖ ≤ ∑' j : ℕ, ‖f (j + n)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' j : ℕ, ‖μ‖ ^ n * (1 / 2 : ℝ) ^ j := hnorm_sum.tsum_le_tsum hterm hgeom
    _ = ‖μ‖ ^ n * ∑' j : ℕ, (1 / 2 : ℝ) ^ j := tsum_mul_left
    _ = ‖μ‖ ^ n * 2 := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
    _ = 2 * ‖μ‖ ^ n := mul_comm _ _

/-- Big-O tail estimate for `Complex.zetaSeriesWithoutPole n μ` around `μ = 0`. -/
theorem zetaSeriesWithoutPole_sub_sum_range_isBigO (n : ℕ) :
    (fun μ : ℂ ↦ zetaSeriesWithoutPole n μ - ∑ k ∈ Finset.range n,
        if k + 1 = n then 0 else
          riemannZeta ((n : ℂ) - (k : ℂ)) / (k.factorial : ℂ) * μ ^ k) =O[𝓝 (0 : ℂ)]
      (fun μ : ℂ ↦ μ ^ n) := by
  refine Asymptotics.isBigO_iff.2 ⟨2, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) Real.pi_pos] with μ hμ
  rw [Metric.mem_closedBall, dist_zero_right] at hμ
  simpa [norm_pow] using norm_zetaSeriesWithoutPole_sub_sum_range_le n hμ

/-! ### Weight-One Base Case via Bernoulli Generating Series -/

private lemma tsum_bernoulli_div_factorial_mul_pow {z : ℂ} (hz0 : z ≠ 0)
    (hz : ‖z‖ < 2 * Real.pi) :
    (∑' m : ℕ, (_root_.bernoulli m : ℂ) / (m.factorial : ℂ) * z ^ m) =
      z / (Complex.exp z - 1) := by
  let f : ℕ → ℂ := fun m ↦ (_root_.bernoulli m : ℂ) / (m.factorial : ℂ) * z ^ m
  let g : ℕ → ℂ := fun m ↦ (if m = 0 then (0 : ℂ) else (m.factorial : ℂ)⁻¹) * z ^ m
  have hq0 : 0 ≤ ‖z‖ / (2 * Real.pi) := div_nonneg (norm_nonneg z) two_pi_pos.le
  have hq1 : ‖z‖ / (2 * Real.pi) < 1 := (div_lt_one two_pi_pos).mpr hz
  have hf_norm : Summable fun m : ℕ ↦ ‖f m‖ := by
    refine (summable_nat_add_iff 2).1 ?_
    refine ((summable_geometric_of_lt_one hq0 hq1).mul_left (2 * Real.pi)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    dsimp [f]
    rcases Nat.even_or_odd (k + 2) with ⟨j, hj⟩ | hodd
    · have hk2 : k + 2 = 2 * j := by omega
      have hb := Bernoulli.abs_bernoulli_le_factorial j
      have hfac_pos : (0 : ℝ) < ((2 * j).factorial : ℝ) := by positivity
      have hle_term :
          ‖(_root_.bernoulli (k + 2) : ℂ) / ((k + 2).factorial : ℂ) * z ^ (k + 2)‖ ≤
            (2 * Real.pi) * (‖z‖ / (2 * Real.pi)) ^ (k + 2) := by
        rw [hk2, norm_mul, norm_div, Complex.norm_natCast, norm_pow]
        have heq : ((_root_.bernoulli (2 * j) : ℚ) : ℂ) =
            (((_root_.bernoulli (2 * j) : ℚ) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [heq, Complex.norm_real, Real.norm_eq_abs]
        calc
          |(_root_.bernoulli (2 * j) : ℝ)| / ((2 * j).factorial : ℝ) * ‖z‖ ^ (2 * j)
              ≤ (((2 * j).factorial : ℝ) / (2 * Real.pi) ^ (2 * j - 1)) /
                  ((2 * j).factorial : ℝ) * ‖z‖ ^ (2 * j) := by gcongr
          _ = (2 * Real.pi) * (‖z‖ / (2 * Real.pi)) ^ (2 * j) := by
                rw [div_pow, show (2 * Real.pi) ^ (2 * j) =
                    (2 * Real.pi) ^ (2 * j - 1) * (2 * Real.pi) by
                  rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
                field_simp [hfac_pos.ne', two_pi_pos.ne']
      calc
        ‖(_root_.bernoulli (k + 2) : ℂ) / ((k + 2).factorial : ℂ) * z ^ (k + 2)‖
            ≤ (2 * Real.pi) * (‖z‖ / (2 * Real.pi)) ^ (k + 2) := hle_term
        _ ≤ (2 * Real.pi) * (‖z‖ / (2 * Real.pi)) ^ k :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_of_le_one hq0 hq1.le (by omega : k ≤ k + 2)) two_pi_pos.le
    · rw [bernoulli_eq_zero_of_odd hodd (by omega)]
      simp only [Rat.cast_zero, zero_div, zero_mul, norm_zero]
      positivity
  have hg_norm : Summable fun m : ℕ ↦ ‖g m‖ := by
    refine (Real.summable_pow_div_factorial ‖z‖).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    dsimp [g]
    by_cases hm : m = 0
    · simp [hm]
    · simp [hm, norm_pow, div_eq_inv_mul]
  have hg_sum : HasSum g (Complex.exp z - 1) := by
    have hexp := NormedSpace.expSeries_div_hasSum_exp z
    rw [← Complex.exp_eq_exp_ℂ] at hexp
    have hsub := hexp.sub (hasSum_ite_eq (0 : ℕ) (1 : ℂ))
    refine hsub.congr_fun fun m ↦ ?_
    dsimp [g]
    cases m with
    | zero => simp
    | succ m => simp [div_eq_inv_mul]
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
  rw [hg_sum.tsum_eq] at hcauchy
  have hcb : ∀ k : ℕ, PowerSeries.coeff k (bernoulliPowerSeries ℂ) =
      (_root_.bernoulli k : ℂ) / (k.factorial : ℂ) := fun k ↦ by
    change PowerSeries.coeff k
        (PowerSeries.mk fun n ↦ algebraMap ℚ ℂ (_root_.bernoulli n / (n ! : ℚ))) =
      (_root_.bernoulli k : ℂ) / (k.factorial : ℂ)
    rw [PowerSeries.coeff_mk, Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast,
      Rat.cast_div, Rat.cast_natCast]
  have hcoeff : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), f k * g (n - k)) =
      if n = 1 then z else 0 := by
    intro n
    have hterm : ∀ k ∈ Finset.range (n + 1), f k * g (n - k) =
        (PowerSeries.coeff k (bernoulliPowerSeries ℂ) *
          PowerSeries.coeff (n - k) (PowerSeries.exp ℂ - 1)) * z ^ n := by
      intro k hk
      have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
      dsimp [f, g]
      rw [hcb k, map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_one,
        Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_one,
        Rat.cast_natCast]
      have hpow : z ^ k * z ^ (n - k) = z ^ n := by
        rw [← pow_add, Nat.add_sub_of_le hkn]
      rcases eq_or_ne (n - k) 0 with h0 | hne
      · simp [h0]
      · simp only [hne, ↓reduceIte, sub_zero, one_div]
        calc
          ((_root_.bernoulli k : ℂ) / (k.factorial : ℂ) * z ^ k) *
              (((n - k).factorial : ℂ)⁻¹ * z ^ (n - k))
              = ((_root_.bernoulli k : ℂ) / (k.factorial : ℂ) *
                  ((n - k).factorial : ℂ)⁻¹) * (z ^ k * z ^ (n - k)) := by ring
          _ = ((_root_.bernoulli k : ℂ) / (k.factorial : ℂ) *
                  ((n - k).factorial : ℂ)⁻¹) * z ^ n := by rw [hpow]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
      ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
        PowerSeries.coeff a (bernoulliPowerSeries ℂ) *
          PowerSeries.coeff b (PowerSeries.exp ℂ - 1)) n,
      ← PowerSeries.coeff_mul, bernoulliPowerSeries_mul_exp_sub_one ℂ, PowerSeries.coeff_X]
    rcases eq_or_ne n 1 with rfl | hn
    · simp
    · simp [hn]
  simp_rw [hcoeff] at hcauchy
  have hprod : (∑' m : ℕ, f m) * (Complex.exp z - 1) = z :=
    hcauchy.unique (hasSum_ite_eq (1 : ℕ) z)
  exact eq_div_of_mul_eq (exp_sub_one_ne_zero_of_ne_zero hz0 hz) hprod

private lemma zetaSeriesWithoutPole_zero_eq_inv_exp_neg_sub_one {μ : ℂ} (hμ_ne : μ ≠ 0)
    (hμ_norm : ‖μ‖ < 2 * Real.pi) :
    zetaSeriesWithoutPole 0 μ = (Complex.exp (-μ) - 1)⁻¹ + μ⁻¹ := by
  have hneg0 : -μ ≠ 0 := neg_ne_zero.mpr hμ_ne
  have hneg_norm : ‖-μ‖ < 2 * Real.pi := by simpa using hμ_norm
  have hexp_ne : Complex.exp (-μ) - 1 ≠ 0 := exp_sub_one_ne_zero_of_ne_zero hneg0 hneg_norm
  have hsum_full := tsum_bernoulli_div_factorial_mul_pow hneg0 hneg_norm
  have hterm : ∀ m : ℕ,
      (_root_.bernoulli (m + 1) : ℂ) / ((m + 1).factorial : ℂ) * (-μ) ^ (m + 1) =
        (-μ) * (if m + 1 = 0 then (0 : ℂ) else
          riemannZeta (((0 : ℕ) : ℂ) - (m : ℂ)) / (m.factorial : ℂ) * μ ^ m) := by
    intro m
    have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
    have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast hne
    have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), Nat.cast_zero, zero_sub,
      riemannZeta_neg_nat_eq_bernoulli, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, pow_succ', neg_pow]
    field_simp [hm1, hfac]
  have hsum1 : Summable fun m : ℕ ↦
      (_root_.bernoulli (m + 1) : ℂ) / ((m + 1).factorial : ℂ) * (-μ) ^ (m + 1) := by
    simpa only [hterm] using (summable_zetaSeriesWithoutPole 0 hμ_norm).mul_left (-μ)
  have hf_sum : Summable fun m : ℕ ↦ (_root_.bernoulli m : ℂ) / (m.factorial : ℂ) * (-μ) ^ m :=
    (summable_nat_add_iff 1).1 hsum1
  rw [hf_sum.tsum_eq_zero_add] at hsum_full
  simp_rw [hterm] at hsum_full
  rw [tsum_mul_left,
    show (∑' m : ℕ, if m + 1 = 0 then (0 : ℂ) else
      riemannZeta (((0 : ℕ) : ℂ) - (m : ℂ)) / (m.factorial : ℂ) * μ ^ m) =
        zetaSeriesWithoutPole 0 μ from (zetaSeriesWithoutPole_def 0 μ).symm] at hsum_full
  have h0_val : (_root_.bernoulli 0 : ℂ) / ((0 : ℕ).factorial : ℂ) * (-μ) ^ 0 = 1 := by simp
  rw [h0_val] at hsum_full
  have hmul : (-μ) * zetaSeriesWithoutPole 0 μ = (-μ) / (Complex.exp (-μ) - 1) - 1 :=
    eq_sub_of_add_eq' hsum_full
  have hmul2 : (-μ) * zetaSeriesWithoutPole 0 μ = (-μ) * ((Complex.exp (-μ) - 1)⁻¹ + μ⁻¹) := by
    rw [hmul]
    field_simp [hneg0, hμ_ne, hexp_ne]
    ring
  exact mul_left_cancel₀ hneg0 hmul2

private lemma isOpen_negRe_inter_ball :
    IsOpen ({z : ℂ | z.re < 0} ∩ Metric.ball (0 : ℂ) (2 * Real.pi)) :=
  (isOpen_lt Complex.continuous_re continuous_const).inter Metric.isOpen_ball

private lemma convex_negRe_inter_ball :
    Convex ℝ ({z : ℂ | z.re < 0} ∩ Metric.ball (0 : ℂ) (2 * Real.pi)) := by
  refine Convex.inter ?_ (convex_ball (0 : ℂ) (2 * Real.pi))
  intro x hx y hy a b ha hb hab
  change (a • x + b • y).re < 0
  have hx' : x.re < 0 := hx
  have hy' : y.re < 0 := hy
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb' : b = 1 := by linarith
    subst hb'; simpa using hy'
  · have h1 : a * x.re < 0 := mul_neg_of_pos_of_neg ha' hx'
    have h2 : b * y.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hy'.le
    linarith

private noncomputable def logOneSubExpRemainder (μ : ℂ) : ℂ :=
  -Complex.log (1 - Complex.exp μ) - (-Complex.log (-μ) + zetaSeriesWithoutPole 1 μ)

private lemma neg_log_one_sub_exp_eq_tsum_of_re_neg {μ : ℂ} (hμ_re : μ.re < 0)
    (hμ_norm : ‖μ‖ < 2 * Real.pi) :
    -Complex.log (1 - Complex.exp μ) = -Complex.log (-μ) + zetaSeriesWithoutPole 1 μ := by
  let Ω : Set ℂ := {z : ℂ | z.re < 0} ∩ Metric.ball (0 : ℂ) (2 * Real.pi)
  have hderiv0 : ∀ z ∈ Ω, HasDerivAt logOneSubExpRemainder 0 z := by
    intro z hz
    have hz_re : z.re < 0 := hz.1
    have hz_norm : ‖z‖ < 2 * Real.pi := by simpa [Metric.mem_ball, dist_zero_right] using hz.2
    have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz_re
    have h1_slit : 1 - Complex.exp z ∈ Complex.slitPlane :=
      one_sub_exp_mem_slitPlane hz_re.le hz_ne hz_norm
    have hneg_slit : -z ∈ Complex.slitPlane := neg_mem_slitPlane_of_re_nonpos hz_re.le hz_ne
    have h1 : HasDerivAt (fun w : ℂ ↦ -Complex.log (1 - Complex.exp w))
        (Complex.exp z / (1 - Complex.exp z)) z := by
      have hd := (((hasDerivAt_const z (1 : ℂ)).sub (Complex.hasDerivAt_exp z)).clog h1_slit).neg
      refine hd.congr_deriv ?_
      simp only [Pi.sub_apply]
      ring
    have h2 : HasDerivAt (fun w : ℂ ↦ -Complex.log (-w)) (-z⁻¹) z := by
      have hd := ((hasDerivAt_neg z).clog hneg_slit).neg
      refine hd.congr_deriv ?_
      have hneg_ne : -z ≠ 0 := neg_ne_zero.mpr hz_ne
      field_simp [hz_ne, hneg_ne]
    have h3 := hasDerivAt_zetaSeriesWithoutPole 0 hz_norm
    have hexp_sub_ne : 1 - Complex.exp z ≠ 0 := Complex.slitPlane_ne_zero h1_slit
    have hexp_neg_ne : Complex.exp (-z) - 1 ≠ 0 :=
      exp_sub_one_ne_zero_of_ne_zero (neg_ne_zero.mpr hz_ne) (by simpa using hz_norm)
    have htot := h1.sub (h2.add h3)
    refine htot.congr_deriv ?_
    rw [zetaSeriesWithoutPole_zero_eq_inv_exp_neg_sub_one hz_ne hz_norm, Complex.exp_neg]
    field_simp [hexp_sub_ne, hexp_neg_ne, Complex.exp_ne_zero z]
    ring
  obtain ⟨C, hC⟩ := isOpen_negRe_inter_ball.exists_is_const_of_deriv_eq_zero
    convex_negRe_inter_ball.isPreconnected
    (fun z hz ↦ (hderiv0 z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hderiv0 z hz).deriv)
  have hC0 : C = 0 := by
    have hIoo : Set.Ioo (0 : ℝ) Real.pi ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT Real.pi_pos
    have hconst : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), logOneSubExpRemainder (-(t : ℂ)) = C := by
      filter_upwards [hIoo] with t ht
      refine hC (-(t : ℂ)) ⟨?_, ?_⟩
      · simp [ht.1]
      · rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg ht.1.le]
        linarith [ht.2, Real.pi_pos]
    have hratio : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-t)) / t) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hd : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) 1 0 := by
        have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
          ((Real.hasDerivAt_exp (-0)).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ)))
        refine h.congr_deriv ?_
        norm_num
      have hslope : Tendsto
          (fun t : ℝ ↦ t⁻¹ • (1 - Real.exp (-(0 + t)) - (1 - Real.exp (-0))))
          (𝓝[>] (0 : ℝ)) (𝓝 1) :=
        (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
          (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi (0 : ℝ)) (t := ({0}ᶜ : Set ℝ))
            fun _ ht ↦ Set.mem_compl_singleton_iff.mpr (Set.mem_Ioi.mp ht).ne')
      refine hslope.congr fun t ↦ ?_
      simp [div_eq_inv_mul]
    have hlog_lim : Tendsto (fun t : ℝ ↦ -((Real.log ((1 - Real.exp (-t)) / t) : ℝ) : ℂ))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hr : Tendsto (fun t : ℝ ↦ -Real.log ((1 - Real.exp (-t)) / t))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc := ((Real.continuousAt_log one_ne_zero).neg).tendsto.comp hratio
        simpa only [Function.comp_def, Pi.neg_apply, Real.log_one, neg_zero] using hc
      simpa only [Function.comp_def, Complex.ofReal_neg, Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp hr
    have harg_lim : Tendsto (fun t : ℝ ↦ -(t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Tendsto (fun t : ℝ ↦ -(t : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (-(0 : ℂ))) :=
        (Complex.continuous_ofReal.neg).continuousAt.tendsto
      simpa using hc.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hzeta_lim : Tendsto (fun t : ℝ ↦ zetaSeriesWithoutPole 1 (-(t : ℂ)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      rw [← zetaSeriesWithoutPole_one_zero]
      exact (continuousAt_zetaSeriesWithoutPole 1 (by simpa using two_pi_pos)).tendsto.comp
        harg_lim
    have hrem_lim : Tendsto (fun t : ℝ ↦ logOneSubExpRemainder (-(t : ℂ)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hsub := hlog_lim.sub hzeta_lim
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have h1exp : 0 < 1 - Real.exp (-t) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
      dsimp only [logOneSubExpRemainder]
      conv_rhs =>
        rw [neg_neg, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one,
          ← Complex.ofReal_sub, ← Complex.ofReal_log h1exp.le, ← Complex.ofReal_log ht.le]
      rw [Real.log_div h1exp.ne' ht.ne']
      push_cast; ring
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm)) hrem_lim
  have hmem : μ ∈ Ω := ⟨hμ_re, by simpa [Metric.mem_ball, dist_zero_right] using hμ_norm⟩
  exact sub_eq_zero.mp ((hC μ hmem).trans hC0)

/-- Weight-one singular expansion of the analytic continuation `-Complex.log (1 - Complex.exp μ)`
on the punctured half-disc `μ.re ≤ 0`, `μ ≠ 0`, `‖μ‖ < 2 * Real.pi`. -/
theorem neg_log_one_sub_exp_eq_tsum {μ : ℂ} (hμ_re : μ.re ≤ 0) (hμ_ne : μ ≠ 0)
    (hμ_norm : ‖μ‖ < 2 * Real.pi) :
    -Complex.log (1 - Complex.exp μ) = -Complex.log (-μ) + zetaSeriesWithoutPole 1 μ := by
  rw [← sub_eq_zero]
  change logOneSubExpRemainder μ = 0
  have hIoo : Set.Ioo (0 : ℝ) (2 * Real.pi - ‖μ‖) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (sub_pos.mpr hμ_norm)
  have hzero_ev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), logOneSubExpRemainder (μ - (ε : ℂ)) = 0 := by
    filter_upwards [hIoo] with ε hε
    have hre : (μ - (ε : ℂ)).re < 0 := by
      simp only [Complex.sub_re, Complex.ofReal_re]
      linarith [hε.1]
    have hnorm : ‖μ - (ε : ℂ)‖ < 2 * Real.pi := by
      calc
        ‖μ - (ε : ℂ)‖ ≤ ‖μ‖ + ‖(ε : ℂ)‖ := norm_sub_le μ (ε : ℂ)
        _ = ‖μ‖ + ε := by rw [Complex.norm_real, Real.norm_of_nonneg hε.1.le]
        _ < 2 * Real.pi := by linarith [hε.2]
    exact sub_eq_zero.mpr (neg_log_one_sub_exp_eq_tsum_of_re_neg hre hnorm)
  have harg_lim := tendsto_sub_ofReal μ
  have h1_slit : 1 - Complex.exp μ ∈ Complex.slitPlane :=
    one_sub_exp_mem_slitPlane hμ_re hμ_ne hμ_norm
  have hneg_slit : -μ ∈ Complex.slitPlane := neg_mem_slitPlane_of_re_nonpos hμ_re hμ_ne
  have hlog1 : Tendsto (fun ε : ℝ ↦ -Complex.log (1 - Complex.exp (μ - (ε : ℂ))))
      (𝓝[>] (0 : ℝ)) (𝓝 (-Complex.log (1 - Complex.exp μ))) :=
    (((tendsto_const_nhds (x := (1 : ℂ))).sub
      (Complex.continuous_exp.continuousAt.tendsto.comp harg_lim)).clog h1_slit).neg
  have hlog2 : Tendsto (fun ε : ℝ ↦ -Complex.log (-(μ - (ε : ℂ))))
      (𝓝[>] (0 : ℝ)) (𝓝 (-Complex.log (-μ))) :=
    (harg_lim.neg.clog hneg_slit).neg
  have hzeta : Tendsto (fun ε : ℝ ↦ zetaSeriesWithoutPole 1 (μ - (ε : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (zetaSeriesWithoutPole 1 μ)) :=
    (continuousAt_zetaSeriesWithoutPole 1 hμ_norm).tendsto.comp harg_lim
  have hrem : Tendsto (fun ε : ℝ ↦ logOneSubExpRemainder (μ - (ε : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (logOneSubExpRemainder μ)) :=
    hlog1.sub (hlog2.add hzeta)
  exact tendsto_nhds_unique hrem (tendsto_const_nhds.congr' (hzero_ev.mono fun _ h ↦ h.symm))

/-! ### Integer-Weight Upward Induction and Boundary Extension -/

private noncomputable def integerRemainder (n : ℕ) (μ : ℂ) : ℂ :=
  polylog (n : ℂ) (Complex.exp μ) -
    (μ ^ (n - 1) / ((n - 1).factorial : ℂ) * ((harmonic (n - 1) : ℂ) - Complex.log (-μ)) +
      zetaSeriesWithoutPole n μ)

private lemma hasDerivAt_integerRemainder {n : ℕ} (hn : 1 ≤ n) {μ : ℂ} (hμ_re : μ.re < 0)
    (hμ_norm : ‖μ‖ < 2 * Real.pi) :
    HasDerivAt (integerRemainder (n + 1)) (integerRemainder n μ) μ := by
  have hμ_ne : μ ≠ 0 := fun h ↦ by simp [h] at hμ_re
  have hneg_slit : -μ ∈ Complex.slitPlane := neg_mem_slitPlane_of_re_nonpos hμ_re.le hμ_ne
  have h1 : HasDerivAt (fun z ↦ polylog ((n + 1 : ℕ) : ℂ) (Complex.exp z))
      (polylog (n : ℂ) (Complex.exp μ)) μ := by
    have h := hasDerivAt_polylog_exp ((n + 1 : ℕ) : ℂ) hμ_re
    simpa [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using h
  have hd_pow : HasDerivAt (fun z : ℂ ↦ z ^ n / (n.factorial : ℂ))
      ((n : ℂ) * μ ^ (n - 1) / (n.factorial : ℂ)) μ := by
    simpa using (hasDerivAt_pow n μ).div_const (n.factorial : ℂ)
  have hd_log : HasDerivAt (fun z : ℂ ↦ (harmonic n : ℂ) - Complex.log (-z)) (-μ⁻¹) μ := by
    have hlog := ((hasDerivAt_neg μ).clog hneg_slit).const_sub (harmonic n : ℂ)
    refine hlog.congr_deriv ?_
    have hneg_ne : -μ ≠ 0 := neg_ne_zero.mpr hμ_ne
    field_simp [hμ_ne, hneg_ne]
  have h2 : HasDerivAt
      (fun z : ℂ ↦ z ^ n / (n.factorial : ℂ) * ((harmonic n : ℂ) - Complex.log (-z)))
      (μ ^ (n - 1) / ((n - 1).factorial : ℂ) *
        ((harmonic (n - 1) : ℂ) - Complex.log (-μ))) μ := by
    refine (hd_pow.mul hd_log).congr_deriv ?_
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    have hfac : (n.factorial : ℂ) = (n : ℂ) * ((n - 1).factorial : ℂ) := by
      conv_lhs => rw [hn_eq, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      congr 1
      exact_mod_cast (Nat.sub_add_cancel hn)
    have hharm : (harmonic n : ℂ) = (harmonic (n - 1) : ℂ) + (n : ℂ)⁻¹ := by
      conv_lhs => rw [hn_eq, harmonic_succ]
      push_cast
      rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
    have hpow : μ ^ n = μ ^ (n - 1) * μ := by
      conv_lhs => rw [hn_eq, pow_succ]
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac1_ne : ((n - 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
    rw [hfac, hharm, hpow]
    field_simp [hn_ne, hfac1_ne, hμ_ne]
    ring
  have h3 := hasDerivAt_zetaSeriesWithoutPole n hμ_norm
  have htot := h1.sub (h2.add h3)
  refine htot.congr_deriv ?_
  dsimp [integerRemainder]

private lemma integerRemainder_eq_zero_of_re_neg :
    ∀ (m : ℕ) {μ : ℂ}, μ.re < 0 → ‖μ‖ < 2 * Real.pi → integerRemainder (m + 1) μ = 0
  | 0, μ, hμ_re, hμ_norm => by
    have hnorm : ‖Complex.exp μ‖ < 1 := by
      rw [Complex.norm_exp, Real.exp_lt_one_iff]
      exact hμ_re
    dsimp [integerRemainder]
    rw [Nat.cast_one, polylog_one_eq hnorm,
      neg_log_one_sub_exp_eq_tsum_of_re_neg hμ_re hμ_norm]
    simp
  | m + 1, μ, hμ_re, hμ_norm => by
    let n : ℕ := m + 1
    have hn : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le m)
    let Ω : Set ℂ := {z : ℂ | z.re < 0} ∩ Metric.ball (0 : ℂ) (2 * Real.pi)
    have hderiv0 : ∀ z ∈ Ω, HasDerivAt (integerRemainder (n + 1)) 0 z := fun z hz ↦ by
      have hzn : ‖z‖ < 2 * Real.pi := by simpa [Metric.mem_ball, dist_zero_right] using hz.2
      have hd := hasDerivAt_integerRemainder hn hz.1 hzn
      rwa [integerRemainder_eq_zero_of_re_neg m hz.1 hzn] at hd
    obtain ⟨C, hC⟩ := isOpen_negRe_inter_ball.exists_is_const_of_deriv_eq_zero
      convex_negRe_inter_ball.isPreconnected
      (fun z hz ↦ (hderiv0 z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hderiv0 z hz).deriv)
    have hC0 : C = 0 := by
      have hIoo : Set.Ioo (0 : ℝ) Real.pi ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT Real.pi_pos
      have hconst : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), integerRemainder (n + 1) (-(t : ℂ)) = C := by
        filter_upwards [hIoo] with t ht
        refine hC (-(t : ℂ)) ⟨?_, ?_⟩
        · simp [ht.1]
        · rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg ht.1.le]
          linarith [ht.2, Real.pi_pos]
      have harg_lim : Tendsto (fun t : ℝ ↦ -(t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc : Tendsto (fun t : ℝ ↦ -(t : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (-(0 : ℂ))) :=
          (Complex.continuous_ofReal.neg).continuousAt.tendsto
        simpa using hc.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have hn1_gt : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 1)
      have hpoly_lim : Tendsto (fun t : ℝ ↦ polylog ((n + 1 : ℕ) : ℂ) (Complex.exp (-(t : ℂ))))
          (𝓝[>] (0 : ℝ)) (𝓝 (riemannZeta ((n + 1 : ℕ) : ℂ))) := by
        have hc_eq : riemannZeta ((n + 1 : ℕ) : ℂ) = polylog ((n + 1 : ℕ) : ℂ) 1 := by
          simpa using (polylog_one_eq_riemannZeta hn1_gt).symm
        rw [hc_eq]
        have hexp_lim : Tendsto (fun t : ℝ ↦ Complex.exp (-(t : ℂ))) (𝓝[>] (0 : ℝ))
            (𝓝[Metric.closedBall 0 1] 1) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have hc := Complex.continuous_exp.continuousAt.tendsto.comp harg_lim
            simpa only [Function.comp_def, Complex.exp_zero] using hc
          · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
            rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp, Complex.neg_re,
              Complex.ofReal_re]
            exact Real.exp_le_one_iff.mpr (by linarith)
        have hcont := ((continuousOn_polylog_closedBall hn1_gt).continuousWithinAt
          (by simp)).tendsto.comp hexp_lim
        simpa only [Function.comp_def, Complex.ofReal_natCast] using hcont
      have hsing_lim : Tendsto
          (fun t : ℝ ↦ (-(t : ℂ)) ^ n / (n.factorial : ℂ) *
            ((harmonic n : ℂ) - Complex.log (-(-(t : ℂ)))))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hreal : Tendsto
            (fun t : ℝ ↦ t ^ n * (harmonic n : ℝ) - t ^ (n - 1) * (t * Real.log t))
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have hc1 : ContinuousAt (fun t : ℝ ↦ t ^ n * (harmonic n : ℝ)) 0 :=
            ((continuous_pow n).mul continuous_const).continuousAt
          have hc2 : ContinuousAt (fun t : ℝ ↦ t ^ (n - 1) * (t * Real.log t)) 0 :=
            ((continuous_pow (n - 1)).mul Real.continuous_mul_log).continuousAt
          have hc : Tendsto
              (fun t : ℝ ↦ t ^ n * (harmonic n : ℝ) - t ^ (n - 1) * (t * Real.log t))
              (𝓝[>] (0 : ℝ))
              (𝓝 ((0 : ℝ) ^ n * (harmonic n : ℝ) - (0 : ℝ) ^ (n - 1) * (0 * Real.log 0))) :=
            (hc1.sub hc2).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          simpa only [zero_pow (by omega : n ≠ 0), mul_zero, zero_mul, sub_zero] using hc
        have hcomp : Tendsto (fun t : ℝ ↦ (-1 : ℂ) ^ n / (n.factorial : ℂ) *
            ((t ^ n * (harmonic n : ℝ) - t ^ (n - 1) * (t * Real.log t) : ℝ) : ℂ))
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa only [Function.comp_def, Complex.ofReal_zero, mul_zero] using
            (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).const_mul
              ((-1 : ℂ) ^ n / (n.factorial : ℂ))
        refine hcomp.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [neg_neg, ← Complex.ofReal_log ht.le]
        have hpow_t : (-(t : ℂ)) ^ n = (-1 : ℂ) ^ n * ((t ^ n : ℝ) : ℂ) := by
          rw [neg_pow, Complex.ofReal_pow]
        have hpow_split : t ^ n = t ^ (n - 1) * t := by
          conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
        rw [hpow_t, hpow_split]
        push_cast
        ring
      have hzeta_lim : Tendsto (fun t : ℝ ↦ zetaSeriesWithoutPole (n + 1) (-(t : ℂ)))
          (𝓝[>] (0 : ℝ)) (𝓝 (riemannZeta ((n + 1 : ℕ) : ℂ))) := by
        rw [← zetaSeriesWithoutPole_zero_of_ne_one (by omega : n + 1 ≠ 1)]
        exact (continuousAt_zetaSeriesWithoutPole (n + 1)
          (by simpa using two_pi_pos)).tendsto.comp harg_lim
      have hrem_lim : Tendsto (fun t : ℝ ↦ integerRemainder (n + 1) (-(t : ℂ)))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h := hpoly_lim.sub (hsing_lim.add hzeta_lim)
        simpa [integerRemainder] using h
      exact tendsto_nhds_unique
        (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm)) hrem_lim
    have hmem : μ ∈ Ω := ⟨hμ_re, by simpa [Metric.mem_ball, dist_zero_right] using hμ_norm⟩
    exact (hC μ hmem).trans hC0

/-! ### Main Complex Integer-Weight Singular Expansions -/

/-- DLMF 25.12.12 integer-weight singular expansion on the open punctured half-disc `μ.re < 0`,
`‖μ‖ < 2 * Real.pi`, valid for all positive integers `1 ≤ n`. -/
theorem polylog_exp_eq_harmonic_add_tsum_of_re_neg {n : ℕ} (hn : 1 ≤ n) {μ : ℂ} (hμ_re : μ.re < 0)
    (hμ_norm : ‖μ‖ < 2 * Real.pi) :
    polylog (n : ℂ) (Complex.exp μ) =
      μ ^ (n - 1) / ((n - 1).factorial : ℂ) * ((harmonic (n - 1) : ℂ) - Complex.log (-μ)) +
        zetaSeriesWithoutPole n μ := by
  have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  rw [hn_eq]
  exact sub_eq_zero.mp (integerRemainder_eq_zero_of_re_neg (n - 1) hμ_re hμ_norm)

/-- DLMF 25.12.12 integer-weight singular expansion on the closed punctured half-disc `μ.re ≤ 0`,
`μ ≠ 0`, `‖μ‖ < 2 * Real.pi`, valid for all integers `2 ≤ n`. -/
theorem polylog_exp_eq_harmonic_add_tsum {n : ℕ} (hn : 2 ≤ n) {μ : ℂ} (hμ_re : μ.re ≤ 0)
    (hμ_ne : μ ≠ 0) (hμ_norm : ‖μ‖ < 2 * Real.pi) :
    polylog (n : ℂ) (Complex.exp μ) =
      μ ^ (n - 1) / ((n - 1).factorial : ℂ) * ((harmonic (n - 1) : ℂ) - Complex.log (-μ)) +
        zetaSeriesWithoutPole n μ := by
  rw [← sub_eq_zero]
  change integerRemainder n μ = 0
  have hIoo : Set.Ioo (0 : ℝ) (2 * Real.pi - ‖μ‖) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (sub_pos.mpr hμ_norm)
  have hzero_ev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), integerRemainder n (μ - (ε : ℂ)) = 0 := by
    filter_upwards [hIoo] with ε hε
    have hre : (μ - (ε : ℂ)).re < 0 := by
      simp only [Complex.sub_re, Complex.ofReal_re]
      linarith [hε.1]
    have hnorm : ‖μ - (ε : ℂ)‖ < 2 * Real.pi := by
      calc
        ‖μ - (ε : ℂ)‖ ≤ ‖μ‖ + ‖(ε : ℂ)‖ := norm_sub_le μ (ε : ℂ)
        _ = ‖μ‖ + ε := by rw [Complex.norm_real, Real.norm_of_nonneg hε.1.le]
        _ < 2 * Real.pi := by linarith [hε.2]
    exact sub_eq_zero.mpr (polylog_exp_eq_harmonic_add_tsum_of_re_neg (by omega) hre hnorm)
  have harg_lim := tendsto_sub_ofReal μ
  have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hpoly_lim : Tendsto (fun ε : ℝ ↦ polylog (n : ℂ) (Complex.exp (μ - (ε : ℂ))))
      (𝓝[>] (0 : ℝ)) (𝓝 (polylog (n : ℂ) (Complex.exp μ))) := by
    have hexp_mem : Complex.exp μ ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp]
      exact Real.exp_le_one_iff.mpr hμ_re
    have hexp_lim : Tendsto (fun ε : ℝ ↦ Complex.exp (μ - (ε : ℂ))) (𝓝[>] (0 : ℝ))
        (𝓝[Metric.closedBall 0 1] (Complex.exp μ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨Complex.continuous_exp.continuousAt.tendsto.comp harg_lim, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp, Complex.sub_re,
        Complex.ofReal_re]
      exact Real.exp_le_one_iff.mpr (by linarith)
    have hcont := ((continuousOn_polylog_closedBall hn_gt).continuousWithinAt
      hexp_mem).tendsto.comp hexp_lim
    simpa only [Function.comp_def, Complex.ofReal_natCast] using hcont
  have hsing_lim : Tendsto
      (fun ε : ℝ ↦ (μ - (ε : ℂ)) ^ (n - 1) / ((n - 1).factorial : ℂ) *
        ((harmonic (n - 1) : ℂ) - Complex.log (-(μ - (ε : ℂ)))))
      (𝓝[>] (0 : ℝ))
      (𝓝 (μ ^ (n - 1) / ((n - 1).factorial : ℂ) *
        ((harmonic (n - 1) : ℂ) - Complex.log (-μ)))) := by
    have hpow := ((continuous_pow (n - 1)).continuousAt.div_const
      ((n - 1).factorial : ℂ)).tendsto.comp harg_lim
    have hneg_slit : -μ ∈ Complex.slitPlane := neg_mem_slitPlane_of_re_nonpos hμ_re hμ_ne
    have hlog := (tendsto_const_nhds (x := (harmonic (n - 1) : ℂ))).sub
      (harg_lim.neg.clog hneg_slit)
    exact hpow.mul hlog
  have hzeta_lim : Tendsto (fun ε : ℝ ↦ zetaSeriesWithoutPole n (μ - (ε : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (zetaSeriesWithoutPole n μ)) :=
    (continuousAt_zetaSeriesWithoutPole n hμ_norm).tendsto.comp harg_lim
  have hrem_lim : Tendsto (fun ε : ℝ ↦ integerRemainder n (μ - (ε : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (integerRemainder n μ)) :=
    hpoly_lim.sub (hsing_lim.add hzeta_lim)
  exact tendsto_nhds_unique hrem_lim (tendsto_const_nhds.congr' (hzero_ev.mono fun _ h ↦ h.symm))

/-- Boundary sharpness at `n = 1`, `μ = Complex.I * Real.pi`: the raw series `Complex.polylog 1`
is not unconditionally summable on the unit circle and therefore evaluates to `0`. -/
theorem polylog_one_exp_I_mul_pi_eq_zero :
    polylog 1 (Complex.exp (Complex.I * Real.pi)) = 0 := by
  have hexp : Complex.exp (Complex.I * Real.pi) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  rw [hexp, polylog_def]
  refine tsum_eq_zero_of_not_summable ?_
  intro hsum
  have hnorm : Summable fun k : ℕ ↦ ‖(-1 : ℂ) ^ (k + 1) / ((k + 1 : ℂ) ^ (1 : ℂ))‖ :=
    hsum.norm
  have heq : (fun k : ℕ ↦ ‖(-1 : ℂ) ^ (k + 1) / ((k + 1 : ℂ) ^ (1 : ℂ))‖) =
      fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ (1 : ℝ))⁻¹ := by
    ext k
    have hpos : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [Complex.cpow_one, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div,
      show (k : ℂ) + 1 = (((k + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg hpos, Real.rpow_one]
  rw [heq, summable_nat_add_iff (f := fun k : ℕ ↦ ((k : ℝ) ^ (1 : ℝ))⁻¹) 1,
    Real.summable_nat_rpow_inv] at hnorm
  exact lt_irrefl (1 : ℝ) hnorm

/-- Boundary value of the `n = 1` singular expansion at `μ = Complex.I * Real.pi`. -/
theorem neg_log_one_sub_exp_I_mul_pi :
    -Complex.log (-(Complex.I * Real.pi)) + zetaSeriesWithoutPole 1 (Complex.I * Real.pi) =
      -(Real.log 2 : ℂ) := by
  have hre : (Complex.I * Real.pi).re ≤ 0 := by simp
  have hne : Complex.I * Real.pi ≠ 0 :=
    mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hnorm : ‖Complex.I * Real.pi‖ < 2 * Real.pi := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    linarith [Real.pi_pos]
  rw [← neg_log_one_sub_exp_eq_tsum hre hne hnorm, mul_comm Complex.I, Complex.exp_pi_mul_I]
  norm_num [← Complex.ofReal_log]

/-- Separation showing that `Complex.polylog_exp_eq_harmonic_add_tsum` cannot extend verbatim to
`n = 1` on the boundary `μ.re = 0`. -/
theorem polylog_one_exp_I_mul_pi_ne :
    polylog 1 (Complex.exp (Complex.I * Real.pi)) ≠
      (Complex.I * Real.pi) ^ (1 - 1) / (((1 - 1 : ℕ).factorial : ℂ)) *
          ((harmonic (1 - 1) : ℂ) - Complex.log (-(Complex.I * Real.pi))) +
        zetaSeriesWithoutPole 1 (Complex.I * Real.pi) := by
  rw [polylog_one_exp_I_mul_pi_eq_zero]
  simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, harmonic_zero,
    Rat.cast_zero, zero_sub, one_mul]
  rw [neg_log_one_sub_exp_I_mul_pi]
  intro h
  have hre := congrArg Complex.re h
  simp only [zero_re, neg_re, ofReal_re] at hre
  have hpos : 0 < Real.log 2 := Real.log_pos one_lt_two
  linarith

end Complex

/-! ### Real Integer-Weight Expansion and Small-Parameter Asymptotics -/

namespace Real

private lemma riemannZeta_nat_sub_nat_im {n k : ℕ} (hk : k + 1 ≠ n) :
    (riemannZeta ((n : ℂ) - (k : ℂ))).im = 0 := by
  rcases lt_or_ge (k + 1) n with hlt | hge
  · have hsub : (n : ℂ) - (k : ℂ) = (((n - k : ℕ) : ℝ) : ℂ) := by
      have hk_le : k ≤ n := by omega
      push_cast [Nat.cast_sub hk_le]
      rfl
    have hgt : (1 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n - k)
    rw [hsub]
    exact riemannZeta_im_eq_zero_of_one_lt hgt
  · have hsub : (n : ℂ) - (k : ℂ) = -((k - n : ℕ) : ℂ) := by
      have hn_le : n ≤ k := by omega
      push_cast [Nat.cast_sub hn_le]
      ring
    rw [hsub]
    exact riemannZeta_neg_nat_im (k - n)

private lemma real_zetaSeries_term_re (n k : ℕ) (α : ℝ) :
    (if k + 1 = n then (0 : ℂ) else
      riemannZeta ((n : ℂ) - (k : ℂ)) / (k.factorial : ℂ) * (-(α : ℂ)) ^ k).re =
      if k + 1 = n then (0 : ℝ) else
        (-1 : ℝ) ^ k * (riemannZeta ((n : ℂ) - (k : ℂ))).re / (k.factorial : ℝ) * α ^ k := by
  by_cases hk : k + 1 = n
  · simp [hk]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
    have hzeta_eq : riemannZeta ((n : ℂ) - (k : ℂ)) =
        ((riemannZeta ((n : ℂ) - (k : ℂ))).re : ℂ) :=
      Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, riemannZeta_nat_sub_nat_im hk])
    have hterm : riemannZeta ((n : ℂ) - (k : ℂ)) / (k.factorial : ℂ) * (-(α : ℂ)) ^ k =
        (((-1 : ℝ) ^ k * (riemannZeta ((n : ℂ) - (k : ℂ))).re / (k.factorial : ℝ) *
          α ^ k : ℝ) : ℂ) := by
      conv_lhs => rw [hzeta_eq]
      rw [neg_pow]
      push_cast
      ring
    rw [hterm, Complex.ofReal_re]

private lemma complex_zetaSeries_re (n : ℕ) {α : ℝ} (hα : 0 < α) (hα_lt : α < 2 * Real.pi) :
    (Complex.zetaSeriesWithoutPole n (-(α : ℂ))).re =
      ∑' k : ℕ, if k + 1 = n then 0 else
        (-1 : ℝ) ^ k * (riemannZeta ((n : ℂ) - (k : ℂ))).re / (k.factorial : ℝ) * α ^ k := by
  have hnorm : ‖-(α : ℂ)‖ < 2 * Real.pi := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hα.le] using hα_lt
  rw [Complex.zetaSeriesWithoutPole_def]
  have hmap := Complex.reCLM.map_tsum (Complex.summable_zetaSeriesWithoutPole n hnorm)
  simp only [Complex.reCLM_apply] at hmap
  rw [hmap]
  exact tsum_congr fun k ↦ real_zetaSeries_term_re n k α

private lemma real_zetaSeries_range_split {n : ℕ} (hn : 3 ≤ n) (α : ℝ) :
    (∑ k ∈ Finset.range n, if k + 1 = n then (0 : ℝ) else
      (-1 : ℝ) ^ k * (riemannZeta ((n : ℂ) - (k : ℂ))).re / (k.factorial : ℝ) * α ^ k) =
      (riemannZeta (n : ℂ)).re - (riemannZeta ((n : ℂ) - 1)).re * α +
        ∑ k ∈ Finset.Ico 2 n, if k + 1 = n then (0 : ℝ) else
          (-1 : ℝ) ^ k * (riemannZeta ((n : ℂ) - (k : ℂ))).re / (k.factorial : ℝ) * α ^ k := by
  have hsplit : Finset.range n = insert 0 (insert 1 (Finset.Ico 2 n)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have h01 : (0 : ℕ) + 1 ≠ n := by omega
  have h11 : (1 : ℕ) + 1 ≠ n := by omega
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h01),
    ite_eq_right_iff.mpr (fun h ↦ absurd h h11)]
  simp only [pow_zero, one_mul, Nat.cast_zero, sub_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, pow_one, neg_mul, Nat.factorial_one]
  ring

/-- Real DLMF 25.12.12 integer-weight singular expansion of `Real.polylog n (Real.exp (-α))`
for `1 ≤ n` and `0 < α < 2 * Real.pi`. -/
theorem polylog_exp_neg_eq_harmonic_add_tsum {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    (hα_lt : α < 2 * Real.pi) :
    Real.polylog n (Real.exp (-α)) =
      (-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ) *
          ((harmonic (n - 1) : ℝ) - Real.log α) * α ^ (n - 1) +
        ∑' k : ℕ, if k + 1 = n then 0 else
          (-1 : ℝ) ^ k * (riemannZeta ((n : ℂ) - (k : ℂ))).re /
            (k.factorial : ℝ) * α ^ k := by
  have hexp_abs : |Real.exp (-α)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    linarith
  have hre_neg : (-(α : ℂ)).re < 0 := by simpa using hα
  have hnorm : ‖-(α : ℂ)‖ < 2 * Real.pi := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hα.le] using hα_lt
  have hc := Complex.polylog_exp_eq_harmonic_add_tsum_of_re_neg hn hre_neg hnorm
  have hpoly_re : Real.polylog n (Real.exp (-α)) =
      (Complex.polylog (n : ℂ) (Complex.exp (-(α : ℂ)))).re := by
    rw [Real.polylog_eq_re_complexPolylog n hexp_abs, Complex.ofReal_natCast,
      Complex.ofReal_exp, Complex.ofReal_neg]
  rw [hpoly_re, hc, Complex.add_re, complex_zetaSeries_re n hα hα_lt]
  congr 1
  have hcast : (-(α : ℂ)) ^ (n - 1) / ((n - 1).factorial : ℂ) *
      ((harmonic (n - 1) : ℂ) - Complex.log (-(-(α : ℂ)))) =
      (((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ) *
        ((harmonic (n - 1) : ℝ) - Real.log α) * α ^ (n - 1) : ℝ) : ℂ) := by
    rw [neg_neg, ← Complex.ofReal_log hα.le, neg_pow]
    push_cast
    ring
  rw [hcast, Complex.ofReal_re]

/-- Truncating the regularized series in `Real.polylog_exp_neg_eq_harmonic_add_tsum` at
`Finset.range n` leaves an `O(α ^ n)` remainder as `α → 0⁺`. -/
theorem polylog_exp_neg_sub_partial_isBigO {n : ℕ} (hn : 1 ≤ n) :
    (fun α : ℝ ↦ Real.polylog n (Real.exp (-α)) -
      ((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ) *
          ((harmonic (n - 1) : ℝ) - Real.log α) * α ^ (n - 1) +
        ∑ k ∈ Finset.range n, if k + 1 = n then 0 else
          (-1 : ℝ) ^ k * (riemannZeta ((n : ℂ) - (k : ℂ))).re /
            (k.factorial : ℝ) * α ^ k))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun α ↦ α ^ n) := by
  refine Asymptotics.isBigO_iff.2 ⟨2, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with α hα
  have hα_pos : 0 < α := hα.1
  have hα_le : α ≤ Real.pi := hα.2.le
  have hα_lt : α < 2 * Real.pi := by linarith [Real.pi_pos]
  have hnorm_le : ‖-(α : ℂ)‖ ≤ Real.pi := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hα_pos.le] using hα_le
  have hc := Complex.norm_zetaSeriesWithoutPole_sub_sum_range_le n hnorm_le
  have hsum_re :
      (∑ k ∈ Finset.range n,
          if k + 1 = n then (0 : ℂ) else
            riemannZeta ((n : ℂ) - (k : ℂ)) / (k.factorial : ℂ) * (-(α : ℂ)) ^ k).re =
        ∑ k ∈ Finset.range n, if k + 1 = n then (0 : ℝ) else
          (-1 : ℝ) ^ k * (riemannZeta ((n : ℂ) - (k : ℂ))).re / (k.factorial : ℝ) * α ^ k := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ ↦ real_zetaSeries_term_re n k α
  rw [polylog_exp_neg_eq_harmonic_add_tsum hn hα_pos hα_lt]
  have hdiff :
      ((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ) *
          ((harmonic (n - 1) : ℝ) - Real.log α) * α ^ (n - 1) +
        ∑' k : ℕ, if k + 1 = n then 0 else
          (-1 : ℝ) ^ k * (riemannZeta ((n : ℂ) - (k : ℂ))).re / (k.factorial : ℝ) * α ^ k) -
      ((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ) *
          ((harmonic (n - 1) : ℝ) - Real.log α) * α ^ (n - 1) +
        ∑ k ∈ Finset.range n, if k + 1 = n then 0 else
          (-1 : ℝ) ^ k * (riemannZeta ((n : ℂ) - (k : ℂ))).re / (k.factorial : ℝ) * α ^ k) =
      (Complex.zetaSeriesWithoutPole n (-(α : ℂ)) - ∑ k ∈ Finset.range n,
        if k + 1 = n then (0 : ℂ) else
          riemannZeta ((n : ℂ) - (k : ℂ)) / (k.factorial : ℂ) * (-(α : ℂ)) ^ k).re := by
    rw [Complex.sub_re, complex_zetaSeries_re n hα_pos hα_lt, hsum_re]
    ring
  rw [hdiff, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hα_pos.le n)]
  have hre_le := (Complex.abs_re_le_norm _).trans hc
  simpa [Complex.norm_real, Real.norm_of_nonneg hα_pos.le] using hre_le

/-- Small-parameter asymptotic expansion of the real dilogarithm `Li_2(e^{-α})` as `α → 0⁺`:
`Li_2(e^{-α}) = ζ(2) + α log α - α + O(α ^ 2)`. -/
theorem polylog_two_exp_neg_isBigO :
    (fun α : ℝ ↦ Real.polylog 2 (Real.exp (-α)) - ((riemannZeta 2).re + α * Real.log α - α))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun α ↦ α ^ 2) := by
  have h := polylog_exp_neg_sub_partial_isBigO (n := 2) (by omega)
  refine h.congr' (Eventually.of_forall fun α ↦ ?_) EventuallyEq.rfl
  simp [Finset.sum_range_succ, harmonic_succ, harmonic_zero]
  ring

/-- Leading small-parameter equivalence for `Real.polylog 2 (Real.exp (-α)) - ζ(2)` as `α → 0⁺`:
`Li_2(e^{-α}) - ζ(2) ~ α * Real.log α`. -/
theorem polylog_two_exp_neg_isEquivalent :
    (fun α : ℝ ↦ Real.polylog 2 (Real.exp (-α)) - (riemannZeta 2).re)
      ~[nhdsWithin 0 (Set.Ioi 0)] (fun α ↦ α * Real.log α) := by
  have hinv : Tendsto (fun α : ℝ ↦ (Real.log α)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero
  have hα_o : (fun α : ℝ ↦ α) =o[nhdsWithin 0 (Set.Ioi 0)] (fun α ↦ α * Real.log α) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · refine hinv.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT one_pos] with α hα
      have hne : α ≠ 0 := hα.1.ne'
      field_simp [hne]
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with α hα hzero
      exfalso
      have hlog : Real.log α < 0 := Real.log_neg hα.1 hα.2
      nlinarith [mul_neg_of_pos_of_neg hα.1 hlog]
  have hα2_o : (fun α : ℝ ↦ α ^ 2) =o[nhdsWithin 0 (Set.Ioi 0)] (fun α ↦ α * Real.log α) := by
    have hlim : Tendsto (fun α : ℝ ↦ α ^ 2 / (α * Real.log α)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hid : Tendsto (fun α : ℝ ↦ α) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        continuous_id.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have hprod := hid.mul hinv
      rw [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      field_simp [hα.ne']
    rw [Asymptotics.isLittleO_iff_tendsto']
    · exact hlim
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with α hα hzero
      exfalso
      have hlog : Real.log α < 0 := Real.log_neg hα.1 hα.2
      nlinarith [mul_neg_of_pos_of_neg hα.1 hlog]
  have hrem : (fun α : ℝ ↦
      Real.polylog 2 (Real.exp (-α)) - ((riemannZeta 2).re + α * Real.log α - α))
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun α ↦ α * Real.log α) :=
    polylog_two_exp_neg_isBigO.trans_isLittleO hα2_o
  refine ((hrem.sub hα_o).congr_left fun α ↦ ?_).isEquivalent
  dsimp only [Pi.sub_apply]
  ring

/-- Small-parameter limit `(Li_2(e^{-α}) - ζ(2)) / (α * Real.log α) → 1` as `α → 0⁺`. -/
theorem tendsto_polylog_two_exp_neg_sub_zeta_div :
    Tendsto
      (fun α : ℝ ↦ (Real.polylog 2 (Real.exp (-α)) - (riemannZeta 2).re) / (α * Real.log α))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have ho : ((fun α : ℝ ↦ Real.polylog 2 (Real.exp (-α)) - (riemannZeta 2).re) -
      fun α ↦ α * Real.log α) =o[nhdsWithin 0 (Set.Ioi 0)] (fun α ↦ α * Real.log α) :=
    polylog_two_exp_neg_isEquivalent
  rw [Asymptotics.isLittleO_iff_tendsto'] at ho
  · have hlim : Tendsto
        (fun α : ℝ ↦ (Real.polylog 2 (Real.exp (-α)) - (riemannZeta 2).re) / (α * Real.log α))
        (𝓝[>] (0 : ℝ)) (𝓝 (1 + 0)) := by
      refine ((tendsto_const_nhds (x := (1 : ℝ))).add ho).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT one_pos] with α hα
      have hlog : Real.log α ≠ 0 := (Real.log_neg hα.1 hα.2).ne
      dsimp only [Pi.sub_apply]
      field_simp [hα.1.ne', hlog]
      ring
    simpa only [add_zero] using hlim
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with α hα hzero
    exfalso
    have hlog : Real.log α < 0 := Real.log_neg hα.1 hα.2
    nlinarith [mul_neg_of_pos_of_neg hα.1 hlog]

/-- Small-parameter asymptotic expansion of the real trilogarithm `Li_3(e^{-α})` as `α → 0⁺`:
`Li_3(e^{-α}) = ζ(3) - ζ(2) α + (3/4 - (log α)/2) α^2 + O(α^3)`. -/
theorem polylog_three_exp_neg_isBigO :
    (fun α : ℝ ↦ Real.polylog 3 (Real.exp (-α)) -
        ((riemannZeta 3).re - (riemannZeta 2).re * α + (3 / 4 - Real.log α / 2) * α ^ 2))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun α ↦ α ^ 3) := by
  have h := polylog_exp_neg_sub_partial_isBigO (n := 3) (by omega)
  refine h.congr' (Eventually.of_forall fun α ↦ ?_) EventuallyEq.rfl
  simp [Finset.sum_range_succ, harmonic_succ, harmonic_zero, Nat.factorial_succ]
  norm_num
  ring

/-- First-order small-parameter little-o expansion of `Real.polylog n (Real.exp (-α))` for
`3 ≤ n`: `Li_n(e^{-α}) = ζ(n) - ζ(n - 1) α + o(α)` as `α → 0⁺`. -/
theorem polylog_exp_neg_sub_zeta_linear_isLittleO {n : ℕ} (hn : 3 ≤ n) :
    (fun α : ℝ ↦ Real.polylog n (Real.exp (-α)) -
        ((riemannZeta (n : ℂ)).re - (riemannZeta ((n : ℂ) - 1)).re * α))
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun α ↦ α) := by
  have hbig := polylog_exp_neg_sub_partial_isBigO (n := n) (by omega)
  have hp_o : (fun α : ℝ ↦ α ^ n) =o[nhdsWithin 0 (Set.Ioi 0)] (fun α ↦ α) := by
    have hlim : Tendsto (fun α : ℝ ↦ α ^ (n - 1)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      have hc : ContinuousAt (fun α : ℝ ↦ α ^ (n - 1)) 0 := (continuous_pow (n - 1)).continuousAt
      simpa [zero_pow (by omega : n - 1 ≠ 0)] using
        hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rw [Asymptotics.isLittleO_iff_tendsto']
    · refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      have hpow : α ^ n = α ^ (n - 1) * α := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hpow, mul_div_cancel_right₀ _ hα.ne']
    · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α) h0
      exact absurd h0 hα.ne'
  have hsing_o : (fun α : ℝ ↦ (-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ) *
      ((harmonic (n - 1) : ℝ) - Real.log α) * α ^ (n - 1))
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun α ↦ α) := by
    have hlim : Tendsto (fun α : ℝ ↦ (-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ) *
        ((harmonic (n - 1) : ℝ) * α ^ (n - 2) - α ^ (n - 3) * (α * Real.log α)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc1 : ContinuousAt (fun α : ℝ ↦ (harmonic (n - 1) : ℝ) * α ^ (n - 2)) 0 :=
        (continuous_const.mul (continuous_pow (n - 2))).continuousAt
      have hc2 : ContinuousAt (fun α : ℝ ↦ α ^ (n - 3) * (α * Real.log α)) 0 :=
        ((continuous_pow (n - 3)).mul Real.continuous_mul_log).continuousAt
      have hc := (hc1.sub hc2).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa [zero_pow (by omega : n - 2 ≠ 0)] using hc.const_mul
        ((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ))
    have hrew : (fun α : ℝ ↦
        ((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ) *
          ((harmonic (n - 1) : ℝ) - Real.log α) * α ^ (n - 1)) / α) =ᶠ[𝓝[>] 0]
        fun α ↦ (-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ) *
          ((harmonic (n - 1) : ℝ) * α ^ (n - 2) - α ^ (n - 3) * (α * Real.log α)) := by
      filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      have hn1 : α ^ (n - 1) = α ^ (n - 2) * α := by
        conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
      have hn2 : α ^ (n - 2) = α ^ (n - 3) * α := by
        conv_lhs => rw [show n - 2 = (n - 3) + 1 by omega, pow_succ]
      rw [hn1, ← mul_assoc _ (α ^ (n - 2)) α, mul_div_cancel_right₀ _ hα.ne', hn2]
      ring
    rw [Asymptotics.isLittleO_iff_tendsto']
    · exact hlim.congr' hrew.symm
    · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α) h0
      exact absurd h0 hα.ne'
  have hmid_o : (fun α : ℝ ↦
      ∑ k ∈ Finset.Ico 2 n, if k + 1 = n then 0 else
        (-1 : ℝ) ^ k * (riemannZeta ((n : ℂ) - (k : ℂ))).re / (k.factorial : ℝ) * α ^ k)
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun α ↦ α) := by
    have hsum : (∑ k ∈ Finset.Ico 2 n, fun α : ℝ ↦
        if k + 1 = n then 0 else
          (-1 : ℝ) ^ k * (riemannZeta ((n : ℂ) - (k : ℂ))).re / (k.factorial : ℝ) * α ^ k)
        =o[nhdsWithin 0 (Set.Ioi 0)] (fun α ↦ α) := by
      refine Asymptotics.IsLittleO.sum fun k hk ↦ ?_
      have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
      by_cases hkn : k + 1 = n
      · simp [hkn]
      · simp only [hkn, ↓reduceIte]
        have hpow_o : (fun α : ℝ ↦ α ^ k) =o[nhdsWithin 0 (Set.Ioi 0)] (fun α ↦ α) := by
          have hlim : Tendsto (fun α : ℝ ↦ α ^ (k - 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            have hc : ContinuousAt (fun α : ℝ ↦ α ^ (k - 1)) 0 :=
              (continuous_pow (k - 1)).continuousAt
            simpa [zero_pow (by omega : k - 1 ≠ 0)] using
              hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          rw [Asymptotics.isLittleO_iff_tendsto']
          · refine hlim.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
            have hk1 : α ^ k = α ^ (k - 1) * α := by
              rw [← pow_succ, Nat.sub_add_cancel (by omega)]
            rw [hk1, mul_div_cancel_right₀ _ hα.ne']
          · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α) h0
            exact absurd h0 hα.ne'
        exact hpow_o.const_mul_left _
    refine hsum.congr_left fun α ↦ ?_
    simp
  have htot := (hbig.trans_isLittleO hp_o).add (hsing_o.add hmid_o)
  refine htot.congr_left fun α ↦ ?_
  rw [real_zetaSeries_range_split hn α]
  ring

/-- Derivative limit at `α = 0⁺` for `Real.polylog n (Real.exp (-α))` when `3 ≤ n`:
`(Li_n(e^{-α}) - ζ(n)) / α → -ζ(n - 1)` as `α → 0⁺`. -/
theorem tendsto_polylog_exp_neg_sub_zeta_div {n : ℕ} (hn : 3 ≤ n) :
    Tendsto (fun α : ℝ ↦ (Real.polylog n (Real.exp (-α)) - (riemannZeta (n : ℂ)).re) / α)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(riemannZeta ((n : ℂ) - 1)).re)) := by
  have ho := polylog_exp_neg_sub_zeta_linear_isLittleO hn
  rw [Asymptotics.isLittleO_iff_tendsto'] at ho
  · have hlim : Tendsto
        (fun α : ℝ ↦ (Real.polylog n (Real.exp (-α)) - (riemannZeta (n : ℂ)).re) / α)
        (𝓝[>] (0 : ℝ)) (𝓝 (-(riemannZeta ((n : ℂ) - 1)).re + 0)) := by
      refine ((tendsto_const_nhds (x := -(riemannZeta ((n : ℂ) - 1)).re)).add ho).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      field_simp [hα.ne']
      ring
    simpa only [add_zero] using hlim
  · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α) h0
    exact absurd h0 hα.ne'

/-- Quadratic error bound for the first-order expansion of `Real.polylog n (Real.exp (-α))`
when `4 ≤ n`: `Li_n(e^{-α}) - (ζ(n) - ζ(n - 1) α) = O(α ^ 2)` as `α → 0⁺`. -/
theorem polylog_exp_neg_sub_zeta_linear_isBigO {n : ℕ} (hn : 4 ≤ n) :
    (fun α : ℝ ↦ Real.polylog n (Real.exp (-α)) -
        ((riemannZeta (n : ℂ)).re - (riemannZeta ((n : ℂ) - 1)).re * α))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun α ↦ α ^ 2) := by
  have hbig := polylog_exp_neg_sub_partial_isBigO (n := n) (by omega)
  have hp_O : (fun α : ℝ ↦ α ^ n) =O[nhdsWithin 0 (Set.Ioi 0)] (fun α ↦ α ^ 2) := by
    refine Asymptotics.isBigO_iff.2 ⟨1, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT one_pos] with α hα
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (pow_nonneg hα.1.le n),
      abs_of_nonneg (pow_nonneg hα.1.le 2)]
    exact pow_le_pow_of_le_one hα.1.le hα.2.le (by omega)
  have hsing_O : (fun α : ℝ ↦ (-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ) *
      ((harmonic (n - 1) : ℝ) - Real.log α) * α ^ (n - 1))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun α ↦ α ^ 2) := by
    have hlim : Tendsto (fun α : ℝ ↦ (-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ) *
        ((harmonic (n - 1) : ℝ) * α ^ (n - 3) - α ^ (n - 4) * (α * Real.log α)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc1 : ContinuousAt (fun α : ℝ ↦ (harmonic (n - 1) : ℝ) * α ^ (n - 3)) 0 :=
        (continuous_const.mul (continuous_pow (n - 3))).continuousAt
      have hc2 : ContinuousAt (fun α : ℝ ↦ α ^ (n - 4) * (α * Real.log α)) 0 :=
        ((continuous_pow (n - 4)).mul Real.continuous_mul_log).continuousAt
      have hc := (hc1.sub hc2).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa [zero_pow (by omega : n - 3 ≠ 0)] using hc.const_mul
        ((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ))
    have hrew : (fun α : ℝ ↦
        ((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ) *
          ((harmonic (n - 1) : ℝ) - Real.log α) * α ^ (n - 1)) / α ^ 2) =ᶠ[𝓝[>] 0]
        fun α ↦ (-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ) *
          ((harmonic (n - 1) : ℝ) * α ^ (n - 3) - α ^ (n - 4) * (α * Real.log α)) := by
      filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      have hn1 : α ^ (n - 1) = α ^ (n - 3) * α ^ 2 := by
        rw [← pow_add, show n - 3 + 2 = n - 1 by omega]
      have hn2 : α ^ (n - 3) = α ^ (n - 4) * α := by
        rw [← pow_succ, show n - 4 + 1 = n - 3 by omega]
      rw [hn1, ← mul_assoc _ (α ^ (n - 3)) (α ^ 2),
        mul_div_cancel_right₀ _ (pow_ne_zero 2 hα.ne'), hn2]
      ring
    have ho : (fun α : ℝ ↦ (-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ) *
        ((harmonic (n - 1) : ℝ) - Real.log α) * α ^ (n - 1))
        =o[nhdsWithin 0 (Set.Ioi 0)] (fun α ↦ α ^ 2) :=
      (Asymptotics.isLittleO_iff_tendsto' (by
        filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α) h0
        exact absurd h0 (pow_ne_zero 2 hα.ne'))).2 (hlim.congr' hrew.symm)
    exact ho.isBigO
  have hmid_O : (fun α : ℝ ↦
      ∑ k ∈ Finset.Ico 2 n, if k + 1 = n then 0 else
        (-1 : ℝ) ^ k * (riemannZeta ((n : ℂ) - (k : ℂ))).re / (k.factorial : ℝ) * α ^ k)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun α ↦ α ^ 2) := by
    have hsum : (∑ k ∈ Finset.Ico 2 n, fun α : ℝ ↦
        if k + 1 = n then 0 else
          (-1 : ℝ) ^ k * (riemannZeta ((n : ℂ) - (k : ℂ))).re / (k.factorial : ℝ) * α ^ k)
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun α ↦ α ^ 2) := by
      refine Asymptotics.IsBigO.sum fun k hk ↦ ?_
      have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
      by_cases hkn : k + 1 = n
      · simp only [hkn, ↓reduceIte]
        exact Asymptotics.isBigO_zero _ _
      · simp only [hkn, ↓reduceIte]
        have hpow_O : (fun α : ℝ ↦ α ^ k) =O[nhdsWithin 0 (Set.Ioi 0)] (fun α ↦ α ^ 2) := by
          refine Asymptotics.isBigO_iff.2 ⟨1, ?_⟩
          filter_upwards [Ioo_mem_nhdsGT one_pos] with α hα
          rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
            abs_of_nonneg (pow_nonneg hα.1.le k), abs_of_nonneg (pow_nonneg hα.1.le 2)]
          exact pow_le_pow_of_le_one hα.1.le hα.2.le hk2
        exact hpow_O.const_mul_left _
    refine hsum.congr_left fun α ↦ ?_
    simp
  have htot := (hbig.trans hp_O).add (hsing_O.add hmid_O)
  refine htot.congr_left fun α ↦ ?_
  rw [real_zetaSeries_range_split (by omega) α]
  ring

end Real

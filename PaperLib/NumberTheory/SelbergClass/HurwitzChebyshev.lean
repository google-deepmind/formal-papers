module

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

import PaperLib.NumberTheory.Harmonic.EulerConstant
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate

/-!
# Integer-Order Hurwitz Zeta Series, Digamma Expansions, and Chebyshev Critical-Line Calculus

Reusable analytic infrastructure linking the integer-order Hurwitz zeta series `hurwitzZetaNat`,
`Complex.polygamma` / `Complex.digamma`, complex Bose–Einstein integrals on $(0, \infty)$,
Chebyshev polynomial calculus (`Polynomial.Chebyshev.T`, `Polynomial.Chebyshev.U`), and the
critical-line Möbius ratio $w_a(\gamma) = \frac{(1/2 + i\gamma) - a}{(1/2 + i\gamma) + a - 1}$.

## Main declarations

* **Hurwitz zeta series**: `hurwitzZetaNat`, `hurwitzZetaNat_def`,
  `summable_norm_hurwitzZetaNat_term`, `summable_hurwitzZetaNat_term`, `hasSum_hurwitzZetaNat`,
  `not_summable_hurwitzZetaNat_zero`, `not_summable_hurwitzZetaNat_one`, `hurwitzZetaNat_zero`,
  `hurwitzZetaNat_one`, `hurwitzZetaNat_add_one`, `hurwitzZetaNat_add_nat`, `hurwitzZetaNat_conj`,
  `norm_hurwitzZetaNat_le`, `hurwitzZetaNat_ofReal_re_ge`.
* **Polygamma bridge & scaled derivatives**: `polygamma_eq_hurwitzZetaNat`,
  `hurwitzZetaNat_eq_polygamma`, `hurwitzZetaNat_two_one`, `hurwitzZetaNat_two_one_half`,
  `iteratedDeriv_comp_digamma`, `iteratedDeriv_comp_digamma_eq_hurwitzZetaNat`.
* **Digamma series & shift expansion**: `summable_digamma_euler_series`, `digamma_eq_euler_series`,
  `isBigO_digamma_nat_add_one_sub_log`, `summable_norm_pow_mul_hurwitzZetaNat`,
  `summable_pow_mul_hurwitzZetaNat`, `digamma_sub_digamma_eq_tsum`,
  `not_summable_pow_mul_hurwitzZetaNat_of_le_norm`.
* **Complex Bose–Einstein / digamma integrals**:
  `integrableOn_pow_mul_exp_div_one_sub_exp_complex`, `integral_pow_mul_exp_div_one_sub_exp_Ioi`,
  `integrableOn_exp_sub_exp_div_one_sub_exp_complex`, `digamma_sub_digamma_eq_integral_complex`.
* **Chebyshev $T$/$U$ calculus**: `hasDerivAt_chebyshev_T_eval_int`,
  `hasDerivAt_chebyshev_T_eval`, `intervalIntegral_chebyshev_U_comp_of_hasDerivAt`,
  `intervalIntegral_chebyshev_U_comp`, `re_zpow_eq_chebyshev_T_eval_re`,
  `re_pow_eq_chebyshev_T_eval_re`, `im_pow_succ_eq_chebyshev_U_eval_re`,
  `re_one_sub_pow_eq_chebyshev`.
* **Critical-line ratio & smooth angle**: `criticalLineRatio`, `criticalLineRatio_def`,
  `criticalLineCosArg`, `criticalLineCosArg_def`, `criticalLineSinArg`, `criticalLineSinArg_def`,
  `criticalLineAngle`, `criticalLineAngle_def`, `criticalLineCosArg_eq`,
  `criticalLineCosArg_eq_expanded`, `criticalLineCosArg_eq_one_sub`, `criticalLineSinArg_eq`,
  `norm_criticalLineRatio`, `norm_criticalLineRatio_of_ne_half`,
  `criticalLineCosArg_sq_add_sinArg_sq`, `criticalLineCosArg_neg`, `criticalLineSinArg_neg`,
  `criticalLineRatio_neg`, `criticalLineCosArg_zero`, `criticalLineSinArg_zero`,
  `criticalLineCosArg_mem_Icc`, `strictMonoOn_criticalLineCosArg`,
  `tendsto_criticalLineCosArg_atTop`, `hasDerivAt_criticalLineCosArg`,
  `hasDerivAt_criticalLineCosArg_of_ne_half`, `re_one_sub_criticalLineRatio_pow`,
  `intervalIntegral_criticalLineCosArg_chebyshev_U`, `criticalLineAngle_zero`,
  `criticalLineAngle_eq_two_mul_arctan_inv`, `cos_criticalLineAngle`, `sin_criticalLineAngle`,
  `exp_neg_criticalLineAngle_mul_I`, `cos_nat_mul_criticalLineAngle`,
  `hasDerivAt_criticalLineAngle`, `hasDerivAt_one_sub_cos_nat_mul_criticalLineAngle`,
  `hasDerivAt_one_sub_cos_nat_mul_criticalLineAngle_eq_chebyshev_U`,
  `tendsto_criticalLineAngle_atTop_of_lt_half`.

## References

* Karl Dilcher, Christophe Vignat, *Further Classes of Series Involving Central Binomial
  Coefficients*, arXiv:2511.00109 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Nat Polynomial Topology

namespace SelbergClass

/-! ### Integer-Order Hurwitz Zeta Series -/

/-- Integer-order Hurwitz zeta series $\zeta(k, z) = \sum_{m=0}^\infty (m + z)^{-k}$ for
$k \in \mathbb{N}$ and $z \in \mathbb{C}$ (totalized to `0` at divergent orders $k = 0, 1$). -/
def hurwitzZetaNat (k : ℕ) (z : ℂ) : ℂ :=
  ∑' m : ℕ, (1 : ℂ) / ((m : ℂ) + z) ^ k

/-- Definitional unfolding of `SelbergClass.hurwitzZetaNat`. -/
theorem hurwitzZetaNat_def (k : ℕ) (z : ℂ) :
    hurwitzZetaNat k z = ∑' m : ℕ, (1 : ℂ) / ((m : ℂ) + z) ^ k := (rfl)

/-- For $k \ge 2$ and every $z \in \mathbb{C}$, $\sum_{m=0}^\infty \|(m + z)^{-k}\|$ converges. -/
theorem summable_norm_hurwitzZetaNat_term {k : ℕ} (hk : 2 ≤ k) (z : ℂ) :
    Summable fun m : ℕ ↦ ‖(1 : ℂ) / ((m : ℂ) + z) ^ k‖ := by
  have hk1 : k - 1 + 1 = k := by omega
  have hfac_pos : (0 : ℝ) < ((k - 1).factorial : ℝ) := by positivity
  refine ((Complex.summable_norm_polygamma_series (n := k - 1) (by omega) z).mul_left
    (((k - 1).factorial : ℝ)⁻¹)).congr fun m ↦ ?_
  rw [hk1, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast, norm_div, norm_one, ← mul_div_assoc, inv_mul_cancel₀ hfac_pos.ne']

/-- For $k \ge 2$ and every $z \in \mathbb{C}$, $\sum_{m=0}^\infty (m + z)^{-k}$ is summable. -/
theorem summable_hurwitzZetaNat_term {k : ℕ} (hk : 2 ≤ k) (z : ℂ) :
    Summable fun m : ℕ ↦ (1 : ℂ) / ((m : ℂ) + z) ^ k :=
  (summable_norm_hurwitzZetaNat_term hk z).of_norm

/-- For $k \ge 2$ and every $z \in \mathbb{C}$, $(m + z)^{-k}$ sums to `hurwitzZetaNat k z`. -/
theorem hasSum_hurwitzZetaNat {k : ℕ} (hk : 2 ≤ k) (z : ℂ) :
    HasSum (fun m : ℕ ↦ (1 : ℂ) / ((m : ℂ) + z) ^ k) (hurwitzZetaNat k z) :=
  (summable_hurwitzZetaNat_term hk z).hasSum

/-- At $k = 0$, the constant series $\sum_{m=0}^\infty (m + z)^0$ diverges for all
$z \in \mathbb{C}$. -/
theorem not_summable_hurwitzZetaNat_zero (z : ℂ) :
    ¬ Summable (fun m : ℕ ↦ (1 : ℂ) / ((m : ℂ) + z) ^ 0) := by
  intro h
  have ht := h.tendsto_atTop_zero
  rw [show (fun m : ℕ ↦ (1 : ℂ) / ((m : ℂ) + z) ^ 0) = fun _ ↦ (1 : ℂ) by ext; simp] at ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

private theorem not_summable_div_mul_nat (c : ℝ) (hc : 0 < c) (N : ℕ) :
    ¬ Summable (fun m : ℕ ↦ (1 : ℝ) / (c * ((m + N : ℕ) : ℝ))) := by
  intro h
  have h1 : Summable (fun m : ℕ ↦ (1 : ℝ) / (c * (m : ℝ))) := (summable_nat_add_iff N).mp h
  refine Real.not_summable_one_div_natCast ((h1.mul_left c).congr fun m ↦ ?_)
  by_cases hm : (m : ℝ) = 0
  · simp [hm]
  · field_simp [hm, hc.ne']

/-- At $k = 1$, the shifted complex harmonic series $\sum_{m=0}^\infty (m + z)^{-1}$ diverges for
every $z \in \mathbb{C}$. -/
theorem not_summable_hurwitzZetaNat_one (z : ℂ) :
    ¬ Summable (fun m : ℕ ↦ (1 : ℂ) / ((m : ℂ) + z) ^ 1) := by
  intro h
  let N : ℕ := 2 * (⌈‖z‖⌉₊ + 1)
  have hshift := (summable_nat_add_iff N).mpr (Complex.hasSum_re h.hasSum).summable
  refine not_summable_div_mul_nat 10 (by norm_num) N
    (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hshift)
  set M : ℝ := ((m + N : ℕ) : ℝ)
  have hM : 2 * (‖z‖ + 1) ≤ M := by
    have hMN : (N : ℝ) ≤ M := by dsimp [M]; exact_mod_cast Nat.le_add_left N m
    dsimp [N] at hMN; push_cast at hMN; linarith [Nat.le_ceil ‖z‖]
  have hre : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have him : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  have hre_lo : M / 2 ≤ M + z.re := by linarith [neg_abs_le z.re, norm_nonneg z]
  have hre_hi : M + z.re ≤ 2 * M := by linarith [le_abs_self z.re, norm_nonneg z]
  have him_sq : z.im ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp him, norm_nonneg z]
  have hns : Complex.normSq ((M : ℂ) + z) = (M + z.re) ^ 2 + z.im ^ 2 := by
    rw [Complex.normSq_apply]; simp [sq]
  have hterm : ((1 : ℂ) / (((m + N : ℕ) : ℂ) + z) ^ 1).re =
      (M + z.re) / Complex.normSq ((M : ℂ) + z) := by
    rw [pow_one, one_div, Complex.inv_re]; simp [M]
  rw [hterm, div_le_div_iff₀ (by positivity) (by rw [hns]; nlinarith [norm_nonneg z])]
  rw [hns]; nlinarith [norm_nonneg z]

/-- Totalized value at $k = 0$: `hurwitzZetaNat 0 z = 0`. -/
@[simp, grind =]
theorem hurwitzZetaNat_zero (z : ℂ) : hurwitzZetaNat 0 z = 0 :=
  tsum_eq_zero_of_not_summable (not_summable_hurwitzZetaNat_zero z)

/-- Totalized value at $k = 1$: `hurwitzZetaNat 1 z = 0`. -/
@[simp, grind =]
theorem hurwitzZetaNat_one (z : ℂ) : hurwitzZetaNat 1 z = 0 :=
  tsum_eq_zero_of_not_summable (not_summable_hurwitzZetaNat_one z)

/-- Shift recurrence for `hurwitzZetaNat`: for $k \ge 2$ and every $z \in \mathbb{C}$,
$\zeta(k, z) = z^{-k} + \zeta(k, z + 1)$. -/
theorem hurwitzZetaNat_add_one {k : ℕ} (hk : 2 ≤ k) (z : ℂ) :
    hurwitzZetaNat k z = 1 / z ^ k + hurwitzZetaNat k (z + 1) := by
  rw [hurwitzZetaNat_def, (summable_hurwitzZetaNat_term hk z).tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, hurwitzZetaNat_def]
  congr 1; exact tsum_congr fun m ↦ by congr 2; push_cast; ring

/-- Iterated shift recurrence for `hurwitzZetaNat`: for $k \ge 2$, $z \in \mathbb{C}$, and
$n \in \mathbb{N}$, $\zeta(k, z) = \sum_{m=0}^{n-1} (m + z)^{-k} + \zeta(k, z + n)$. -/
theorem hurwitzZetaNat_add_nat {k : ℕ} (hk : 2 ≤ k) (z : ℂ) (n : ℕ) :
    hurwitzZetaNat k z =
      (∑ m ∈ Finset.range n, (1 : ℂ) / ((m : ℂ) + z) ^ k) + hurwitzZetaNat k (z + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc, add_assoc (∑ m ∈ Finset.range n, _),
      show (1 : ℂ) / ((n : ℂ) + z) ^ k + hurwitzZetaNat k (z + (n : ℂ) + 1) =
          hurwitzZetaNat k (z + (n : ℂ)) by
        rw [hurwitzZetaNat_add_one hk (z + n), add_comm (n : ℂ) z]]
    exact ih

/-- Conjugation symmetry: $\zeta(k, \bar{z}) = \overline{\zeta(k, z)}$ for all $k, z$. -/
theorem hurwitzZetaNat_conj (k : ℕ) (z : ℂ) :
    hurwitzZetaNat k (starRingEnd ℂ z) = starRingEnd ℂ (hurwitzZetaNat k z) := by
  rw [hurwitzZetaNat_def, hurwitzZetaNat_def, Complex.conj_tsum]
  exact tsum_congr fun m ↦ by simp [map_pow]

private theorem inv_add_one_pow_le_telescope {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ^ (p + 1) ≤ (1 / x ^ p - 1 / (x + 1) ^ p) / (p : ℝ) := by
  have hind (n : ℕ) : (x + (n : ℝ) + 1) * x ^ n ≤ (x + 1) ^ (n + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : (x + 1) * ((x + (n : ℝ) + 1) * x ^ n) ≤ (x + 1) * (x + 1) ^ (n + 1) :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      rw [← pow_succ'] at h1
      push_cast; rw [pow_succ']
      nlinarith [pow_nonneg hx.le n]
  have hkey : (p : ℝ) * x ^ p ≤ (x + 1) ^ (p + 1) - (x + 1) * x ^ p := by
    linarith [hind p]
  have hfac : (x + 1) ^ (p + 1) - (x + 1) * x ^ p = (x + 1) * ((x + 1) ^ p - x ^ p) := by
    rw [pow_succ']; ring
  have hsub : (p : ℝ) * x ^ p * (x + 1) ^ p ≤ ((x + 1) ^ p - x ^ p) * (x + 1) ^ (p + 1) := by
    have hmul := mul_le_mul_of_nonneg_right hkey (pow_nonneg (by linarith : 0 ≤ x + 1) p)
    rw [hfac] at hmul
    rw [pow_succ']
    linarith
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_sub_div _ _ (pow_ne_zero p hx.ne') (pow_ne_zero p (by linarith)), one_mul, mul_one,
    div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private theorem tsum_norm_hurwitzZetaNat_le {k : ℕ} (hk : 2 ≤ k) {z : ℂ} (hz : 0 < z.re) :
    ∑' m : ℕ, ‖(1 : ℂ) / ((m : ℂ) + z) ^ k‖ ≤
      1 / z.re ^ k + 1 / (((k : ℝ) - 1) * z.re ^ (k - 1)) := by
  have hreal_sum : Summable fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + z.re) ^ k := by
    refine (summable_norm_hurwitzZetaNat_term hk (z.re : ℂ)).congr fun m ↦ ?_
    have hcast : (m : ℂ) + (z.re : ℂ) = (((m : ℝ) + z.re : ℝ) : ℂ) := by push_cast; rfl
    rw [norm_div, norm_one, norm_pow, hcast, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hle1 : ∑' m : ℕ, ‖(1 : ℂ) / ((m : ℂ) + z) ^ k‖ ≤
      ∑' m : ℕ, (1 : ℝ) / ((m : ℝ) + z.re) ^ k :=
    (summable_norm_hurwitzZetaNat_term hk z).tsum_le_tsum (fun m ↦ by
      rw [norm_div, norm_one, norm_pow]
      have hre : (m : ℝ) + z.re ≤ ‖(m : ℂ) + z‖ := by
        simpa [Complex.add_re, Complex.natCast_re] using Complex.re_le_norm ((m : ℂ) + z)
      exact one_div_le_one_div_of_le (by positivity) (by gcongr)) hreal_sum
  rw [hreal_sum.tsum_eq_zero_add] at hle1
  simp only [Nat.cast_zero, zero_add] at hle1
  have htail_sum : Summable fun m : ℕ ↦ (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + z.re) ^ k :=
    (summable_nat_add_iff 1).mpr hreal_sum
  have htail_le : ∑' m : ℕ, (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + z.re) ^ k ≤
      1 / (((k : ℝ) - 1) * z.re ^ (k - 1)) := by
    refine le_of_tendsto htail_sum.hasSum.tendsto_sum_nat (Eventually.of_forall fun N ↦ ?_)
    have hk_eq : k - 1 + 1 = k := by omega
    have hcast_k : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    calc
      ∑ m ∈ Finset.range N, (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + z.re) ^ k
        ≤ ∑ m ∈ Finset.range N, (1 / ((m : ℝ) + z.re) ^ (k - 1) -
            1 / (((m + 1 : ℕ) : ℝ) + z.re) ^ (k - 1)) / ((k - 1 : ℕ) : ℝ) :=
          Finset.sum_le_sum fun m _ ↦ by
            have h := inv_add_one_pow_le_telescope (p := k - 1) (by omega)
              (x := (m : ℝ) + z.re) (by positivity)
            rw [hk_eq] at h
            simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm (1 : ℝ) z.re, add_left_comm]
              using h
      _ = (1 / z.re ^ (k - 1) - 1 / ((N : ℝ) + z.re) ^ (k - 1)) / ((k - 1 : ℕ) : ℝ) := by
          rw [← Finset.sum_div,
            Finset.sum_range_sub' (fun m : ℕ ↦ 1 / ((m : ℝ) + z.re) ^ (k - 1)) N]; simp
      _ ≤ (1 / z.re ^ (k - 1)) / ((k - 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
      _ = 1 / (((k : ℝ) - 1) * z.re ^ (k - 1)) := by rw [hcast_k, div_div, mul_comm]
  linarith

/-- Quantitative telescoping upper bound for `hurwitzZetaNat`: for $k \ge 2$ and
$\mathrm{Re}(z) > 0$,
$\|\zeta(k, z)\| \le \mathrm{Re}(z)^{-k} + \frac{1}{(k - 1)\,\mathrm{Re}(z)^{k - 1}}$. -/
theorem norm_hurwitzZetaNat_le {k : ℕ} (hk : 2 ≤ k) {z : ℂ} (hz : 0 < z.re) :
    ‖hurwitzZetaNat k z‖ ≤ 1 / z.re ^ k + 1 / (((k : ℝ) - 1) * z.re ^ (k - 1)) :=
  (norm_tsum_le_tsum_norm (summable_norm_hurwitzZetaNat_term hk z)).trans
    (tsum_norm_hurwitzZetaNat_le hk hz)

/-- For $k \ge 2$ and real $x > 0$, $\mathrm{Re}(\zeta(k, x)) \ge x^{-k}$. -/
theorem hurwitzZetaNat_ofReal_re_ge {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 0 < x) :
    1 / x ^ k ≤ (hurwitzZetaNat k (x : ℂ)).re := by
  have hsum := Complex.hasSum_re (hasSum_hurwitzZetaNat hk (x : ℂ))
  have hterm (m : ℕ) : ((1 : ℂ) / ((m : ℂ) + (x : ℂ)) ^ k).re = 1 / ((m : ℝ) + x) ^ k := by
    have hcast : (1 : ℂ) / ((m : ℂ) + (x : ℂ)) ^ k =
        (((1 : ℝ) / ((m : ℝ) + x) ^ k : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  have hge := le_hasSum hsum 0 fun m _ ↦ by rw [hterm m]; positivity
  rw [hterm 0, Nat.cast_zero, zero_add] at hge
  exact hge

/-! ### Polygamma Bridge and Iterated Scaled Derivatives -/

/-- Exact bridge between complex polygamma and `hurwitzZetaNat`: for $m \ge 1$ and
$z \notin -\mathbb{N}$, $\psi^{(m)}(z) = (-1)^{m + 1} m!\,\zeta(m + 1, z)$. -/
theorem polygamma_eq_hurwitzZetaNat {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : ∀ k : ℕ, z + k ≠ 0) :
    Complex.polygamma m z =
      (-1 : ℂ) ^ (m + 1) * (m.factorial : ℂ) * hurwitzZetaNat (m + 1) z := by
  refine (Complex.hasSum_polygamma hm fun k h ↦ hz k (by linear_combination h)).unique
    (((hasSum_hurwitzZetaNat (by omega : 2 ≤ m + 1) z).mul_left
      ((-1 : ℂ) ^ (m + 1) * (m.factorial : ℂ))).congr_fun fun k ↦ ?_)
  rw [mul_one_div]

/-- Inverse polygamma bridge: for $m \ge 1$ and $z \notin -\mathbb{N}$,
$\zeta(m + 1, z) = \frac{(-1)^{m + 1}}{m!} \psi^{(m)}(z)$. -/
theorem hurwitzZetaNat_eq_polygamma {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : ∀ k : ℕ, z + k ≠ 0) :
    hurwitzZetaNat (m + 1) z =
      (-1 : ℂ) ^ (m + 1) / (m.factorial : ℂ) * Complex.polygamma m z := by
  rw [polygamma_eq_hurwitzZetaNat hm hz]
  have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hsq : ((-1 : ℂ) ^ (m + 1)) ^ 2 = 1 := by rw [sq, ← mul_pow]; norm_num
  field_simp [hfac]
  rw [hsq, mul_one]

/-- Basel evaluation witness: $\zeta(2, 1) = \pi^2 / 6$. -/
@[simp, grind =]
theorem hurwitzZetaNat_two_one : hurwitzZetaNat 2 1 = (Real.pi : ℂ) ^ 2 / 6 := by
  have hz : ∀ k : ℕ, (1 : ℂ) + k ≠ 0 := fun k h ↦ by
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h := hurwitzZetaNat_eq_polygamma (m := 1) le_rfl hz
  rw [Complex.polygamma_one_one] at h
  simpa [show (-1 : ℂ) ^ (1 + 1) = 1 by norm_num] using h

/-- Half-integer evaluation witness: $\zeta(2, 1 / 2) = \pi^2 / 2$. -/
theorem hurwitzZetaNat_two_one_half : hurwitzZetaNat 2 (1 / 2) = (Real.pi : ℂ) ^ 2 / 2 := by
  have hz : ∀ k : ℕ, (1 / 2 : ℂ) + k ≠ 0 := fun k h ↦ by
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at this
    have hhalf : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
    rw [hhalf] at this; linarith [Nat.cast_nonneg (α := ℝ) k]
  have h := hurwitzZetaNat_eq_polygamma (m := 1) le_rfl hz
  rw [Complex.polygamma_one_one_half] at h
  simpa [show (-1 : ℂ) ^ (1 + 1) = 1 by norm_num] using h

/-- Scaled chain rule for iterated derivatives of `Complex.digamma`: for all $m \in \mathbb{N}$ and
$c, \mu, s \in \mathbb{C}$,
$\frac{\mathrm{d}^m}{\mathrm{d}s^m} \psi(c s + \mu) = c^m \psi^{(m)}(c s + \mu)$. -/
theorem iteratedDeriv_comp_digamma (m : ℕ) (c μ s : ℂ) :
    iteratedDeriv m (fun z : ℂ ↦ Complex.digamma (c * z + μ)) s =
      c ^ m * Complex.polygamma m (c * s + μ) := by
  have h1 := congrFun (TauCeti.iteratedDeriv_comp_mul_left m c fun w : ℂ ↦
    Complex.digamma (w + μ)) s
  have h2 := congrFun (iteratedDeriv_comp_add_const m Complex.digamma μ) (c * s)
  rw [h1, h2, smul_eq_mul, Complex.polygamma_def]

/-- Combined scaled chain rule and Hurwitz zeta identity for $m \ge 1$ and
$c s + \mu \notin -\mathbb{N}$. -/
theorem iteratedDeriv_comp_digamma_eq_hurwitzZetaNat {m : ℕ} (hm : 1 ≤ m) (c μ s : ℂ)
    (hs : ∀ k : ℕ, c * s + μ + k ≠ 0) :
    iteratedDeriv m (fun z : ℂ ↦ Complex.digamma (c * z + μ)) s =
      (-1 : ℂ) ^ (m + 1) * (m.factorial : ℂ) * c ^ m * hurwitzZetaNat (m + 1) (c * s + μ) := by
  rw [iteratedDeriv_comp_digamma m c μ s, polygamma_eq_hurwitzZetaNat hm hs]; ring

/-! ### Archimedean Digamma Series, Harmonic Asymptotics, and Shift Expansion -/

/-- For every $z \in \mathbb{C}$, the Euler partial-fraction series
$\sum_{l=0}^\infty \frac{z}{(l + 1)(l + 1 + z)}$ converges absolutely. -/
theorem summable_digamma_euler_series (z : ℂ) :
    Summable fun l : ℕ ↦ z / (((l + 1 : ℕ) : ℂ) * (((l + 1 : ℕ) : ℂ) + z)) := by
  have hu : Summable fun l : ℕ ↦ (2 * ‖z‖) / ((l : ℝ) ^ 2) :=
    ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))).mul_left
      (2 * ‖z‖)).congr fun l ↦ by ring
  refine hu.of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop (2 * ⌈‖z‖⌉₊ + 1)] with l hl
  have hlR : (2 : ℝ) * (⌈‖z‖⌉₊ : ℝ) + 1 ≤ l := by exact_mod_cast hl
  have hl_pos : (0 : ℝ) < l := by linarith [Nat.cast_nonneg (α := ℝ) ⌈‖z‖⌉₊]
  have htri : ((l + 1 : ℕ) : ℝ) - ‖z‖ ≤ ‖((l + 1 : ℕ) : ℂ) + z‖ := by
    simpa only [Complex.norm_natCast] using norm_sub_le_norm_add ((l + 1 : ℕ) : ℂ) z
  have hlow : (l : ℝ) / 2 ≤ ‖((l + 1 : ℕ) : ℂ) + z‖ := by
    have : (l : ℝ) + 1 = ((l + 1 : ℕ) : ℝ) := by push_cast; rfl
    linarith [Nat.le_ceil ‖z‖]
  have hnorm_pos : 0 < ‖((l + 1 : ℕ) : ℂ) + z‖ := by linarith
  rw [norm_div, norm_mul, Complex.norm_natCast,
    div_le_div_iff₀ (by positivity) (by positivity : 0 < (l : ℝ) ^ 2)]
  have hprod : (l : ℝ) ^ 2 / 2 ≤ ((l + 1 : ℕ) : ℝ) * ‖((l + 1 : ℕ) : ℂ) + z‖ := by
    have : (l : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hprod (norm_nonneg z)]

/-- Euler partial-fraction series for complex digamma: for every $z \notin -\mathbb{N}$,
$\psi(z) = -\gamma - \frac{1}{z} + \sum_{l=0}^\infty \frac{z}{(l + 1)(l + 1 + z)}$. -/
theorem digamma_eq_euler_series {z : ℂ} (hz : ∀ m : ℕ, z + m ≠ 0) :
    Complex.digamma z =
      -(Real.eulerMascheroniConstant : ℂ) - 1 / z +
        ∑' l : ℕ, z / (((l + 1 : ℕ) : ℂ) * (((l + 1 : ℕ) : ℂ) + z)) := by
  rw [Complex.digamma_eq_gaussSeries fun m h ↦ hz m (by linear_combination h)]
  have hterm (l : ℕ) : z / (((l + 1 : ℕ) : ℂ) * (((l + 1 : ℕ) : ℂ) + z)) =
      1 / ((l + 1 : ℕ) : ℂ) - 1 / (((l + 1 : ℕ) : ℂ) + z) := by
    rw [div_sub_div _ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero l))
      (by simpa [add_comm] using hz (l + 1))]
    ring
  have hdiff_sum := (Complex.summable_gaussSeries z).hasSum.sub
    (summable_digamma_euler_series z).hasSum
  have hpart (N : ℕ) : ∑ l ∈ Finset.range N, ((1 / ((l : ℂ) + 1) - 1 / (z + l)) -
      z / (((l + 1 : ℕ) : ℂ) * (((l + 1 : ℕ) : ℂ) + z))) = 1 / (z + N) - 1 / z := by
    have hre (l : ℕ) : (1 / ((l : ℂ) + 1) - 1 / (z + l)) -
        z / (((l + 1 : ℕ) : ℂ) * (((l + 1 : ℕ) : ℂ) + z)) =
        1 / (z + ((l + 1 : ℕ) : ℂ)) - 1 / (z + (l : ℂ)) := by
      rw [hterm l]; push_cast; ring
    simp_rw [hre]
    simpa [Nat.cast_zero, add_zero] using
      Finset.sum_range_sub (fun l : ℕ ↦ (1 : ℂ) / (z + (l : ℂ))) N
  have hinv_tendsto : Tendsto (fun N : ℕ ↦ (1 : ℂ) / (z + (N : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hgrow : Tendsto (fun N : ℕ ↦ ‖z + (N : ℂ)‖) atTop atTop :=
      tendsto_atTop_mono (fun N ↦ by
        simpa only [add_comm, Complex.norm_natCast, sub_eq_add_neg] using
          norm_sub_le_norm_add (N : ℂ) z)
        (tendsto_atTop_add_const_right atTop (-‖z‖) tendsto_natCast_atTop_atTop)
    simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hgrow
  have hlim : Tendsto (fun N : ℕ ↦ ∑ l ∈ Finset.range N, ((1 / ((l : ℂ) + 1) - 1 / (z + l)) -
      z / (((l + 1 : ℕ) : ℂ) * (((l + 1 : ℕ) : ℂ) + z)))) atTop (𝓝 (-(1 / z))) := by
    simp_rw [hpart]; simpa using hinv_tendsto.sub (tendsto_const_nhds (x := 1 / z))
  linear_combination tendsto_nhds_unique hdiff_sum.tendsto_sum_nat hlim

/-- Quantitative $O(n^{-1})$ asymptotic $\psi(n + 1) - \log n = O(n^{-1})$ as $n \to \infty$,
bridging `Complex.digamma_nat_add_one` with `Real.isBigO_harmonic_sub_log_sub_eulerMascheroni`. -/
theorem isBigO_digamma_nat_add_one_sub_log :
    (fun n : ℕ ↦ Complex.digamma ((n : ℂ) + 1) - (Real.log n : ℂ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp Real.isBigO_harmonic_sub_log_sub_eulerMascheroni
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hC] with n hn
  have heq : Complex.digamma ((n : ℂ) + 1) - (Real.log n : ℂ) =
      (((harmonic n : ℝ) - Real.log n - Real.eulerMascheroniConstant : ℝ) : ℂ) := by
    rw [Complex.digamma_nat_add_one n]; push_cast; ring
  rw [heq, Complex.norm_real]; exact hn

private theorem pow_mul_tsum_norm_hurwitz_le {z w : ℂ} (hz : 0 < z.re) (k : ℕ) :
    ‖w‖ ^ (k + 1) * ∑' m : ℕ, ‖(1 : ℂ) / ((m : ℂ) + z) ^ (k + 2)‖ ≤
      (1 / z.re + 1) * (‖w‖ / z.re) ^ (k + 1) := by
  have hbd := tsum_norm_hurwitzZetaNat_le (k := k + 2) (by omega) hz
  rw [show k + 2 - 1 = k + 1 by omega] at hbd
  have hk_ge : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
  have h2 : 1 / ((((k + 2 : ℕ) : ℝ) - 1) * z.re ^ (k + 1)) ≤ 1 / z.re ^ (k + 1) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity)
      (le_mul_of_one_le_left (by positivity) hk_ge)
  have h3 : 1 / z.re ^ (k + 2) = (1 / z.re) / z.re ^ (k + 1) := by rw [pow_succ', div_div]
  have htot : ∑' m : ℕ, ‖(1 : ℂ) / ((m : ℂ) + z) ^ (k + 2)‖ ≤
      (1 / z.re + 1) / z.re ^ (k + 1) := by
    rw [add_div]; linarith
  calc
    ‖w‖ ^ (k + 1) * ∑' m : ℕ, ‖(1 : ℂ) / ((m : ℂ) + z) ^ (k + 2)‖
      ≤ ‖w‖ ^ (k + 1) * ((1 / z.re + 1) / z.re ^ (k + 1)) := by gcongr
    _ = (1 / z.re + 1) * (‖w‖ / z.re) ^ (k + 1) := by rw [div_pow]; ring

/-- For $\mathrm{Re}(z) > 0$ and $\|w\| < \mathrm{Re}(z)$,
$\sum_{k=0}^\infty \|w^{k+1} \zeta(k+2, z)\|$ converges. -/
theorem summable_norm_pow_mul_hurwitzZetaNat {z w : ℂ} (hz : 0 < z.re) (hw : ‖w‖ < z.re) :
    Summable fun k : ℕ ↦ ‖w ^ (k + 1) * hurwitzZetaNat (k + 2) z‖ := by
  have hgeom : Summable fun k : ℕ ↦ (1 / z.re + 1) * (‖w‖ / z.re) ^ (k + 1) :=
    ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hz).mpr hw)).mul_left
      (‖w‖ / z.re)).mul_left (1 / z.re + 1) |>.congr fun k ↦ by
      rw [pow_succ', ← mul_assoc]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hgeom
  rw [norm_mul, norm_pow]
  have hle : ‖hurwitzZetaNat (k + 2) z‖ ≤ ∑' m : ℕ, ‖(1 : ℂ) / ((m : ℂ) + z) ^ (k + 2)‖ :=
    norm_tsum_le_tsum_norm (summable_norm_hurwitzZetaNat_term (by omega) z)
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans (pow_mul_tsum_norm_hurwitz_le hz k)

/-- For $\mathrm{Re}(z) > 0$ and $\|w\| < \mathrm{Re}(z)$,
$\sum_{k=0}^\infty w^{k+1} \zeta(k+2, z)$ is summable. -/
theorem summable_pow_mul_hurwitzZetaNat {z w : ℂ} (hz : 0 < z.re) (hw : ‖w‖ < z.re) :
    Summable fun k : ℕ ↦ w ^ (k + 1) * hurwitzZetaNat (k + 2) z :=
  (summable_norm_pow_mul_hurwitzZetaNat hz hw).of_norm

/-- Hurwitz power-series expansion for complex digamma differences: for $\mathrm{Re}(z) > 0$ and
$\|w\| < \mathrm{Re}(z)$,
$\psi(z - w) - \psi(z) = -\sum_{k=0}^\infty w^{k+1} \zeta(k + 2, z)$. -/
theorem digamma_sub_digamma_eq_tsum {z w : ℂ} (hz : 0 < z.re) (hw : ‖w‖ < z.re) :
    Complex.digamma (z - w) - Complex.digamma z =
      -∑' k : ℕ, w ^ (k + 1) * hurwitzZetaNat (k + 2) z := by
  have hzw_re : 0 < (z - w).re := by rw [Complex.sub_re]; linarith [Complex.re_le_norm w]
  have hnonpole {u : ℂ} (hu : 0 < u.re) (m : ℕ) : u ≠ -(m : ℂ) := fun h ↦ by
    have := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [Complex.digamma_eq_gaussSeries (hnonpole hzw_re),
    Complex.digamma_eq_gaussSeries (hnonpole hz), add_sub_add_left_eq_sub,
    ← (Complex.summable_gaussSeries (z - w)).tsum_sub (Complex.summable_gaussSeries z)]
  have hdiff : ∑' m : ℕ, ((1 / ((m : ℂ) + 1) - 1 / (z - w + m)) -
      (1 / ((m : ℂ) + 1) - 1 / (z + m))) =
      ∑' m : ℕ, (1 / ((m : ℂ) + z) - 1 / ((m : ℂ) + z - w)) :=
    tsum_congr fun m ↦ by ring_nf
  rw [hdiff]
  let g : ℕ → ℕ → ℂ := fun k m ↦ w ^ (k + 1) / ((m : ℂ) + z) ^ (k + 2)
  have hmz_lb (m : ℕ) : (m : ℝ) + z.re ≤ ‖(m : ℂ) + z‖ := by
    simpa [Complex.add_re, Complex.natCast_re] using Complex.re_le_norm ((m : ℂ) + z)
  have hmz_ne (m : ℕ) : (m : ℂ) + z ≠ 0 :=
    norm_pos_iff.mp (by linarith [hmz_lb m, Nat.cast_nonneg (α := ℝ) m])
  have hqm_lt (m : ℕ) : ‖w / ((m : ℂ) + z)‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (hmz_ne m))]
    linarith [hmz_lb m, Nat.cast_nonneg (α := ℝ) m]
  have hrow (m : ℕ) : HasSum (fun k : ℕ ↦ g k m)
      (-(1 / ((m : ℂ) + z) - 1 / ((m : ℂ) + z - w))) := by
    have hg := (hasSum_geometric_of_norm_lt_one (hqm_lt m)).mul_left (w / ((m : ℂ) + z) ^ 2)
    have hmzw : (m : ℂ) + z - w ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.zero_re] at this
      linarith [Complex.re_le_norm w, Nat.cast_nonneg (α := ℝ) m]
    have hval : w / ((m : ℂ) + z) ^ 2 * (1 - w / ((m : ℂ) + z))⁻¹ =
        -(1 / ((m : ℂ) + z) - 1 / ((m : ℂ) + z - w)) := by
      rw [show 1 - w / ((m : ℂ) + z) = ((m : ℂ) + z - w) / ((m : ℂ) + z) by
        field_simp [hmz_ne m], inv_div]
      field_simp [hmz_ne m, hmzw]; ring
    rw [hval] at hg
    refine hg.congr_fun fun k ↦ ?_
    dsimp only [g]; rw [div_pow, pow_succ, pow_succ', pow_add]; field_simp [hmz_ne m]
  have hg_col (k : ℕ) : Summable (fun m : ℕ ↦ g k m) :=
    ((summable_hurwitzZetaNat_term (k := k + 2) (by omega) z).mul_left (w ^ (k + 1))).congr
      fun m ↦ by dsimp [g]; rw [mul_one_div]
  have hg_norm_sum : Summable (fun p : ℕ × ℕ ↦ ‖Function.uncurry g p‖) := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun k ↦ (hg_col k).norm, ?_⟩
    have hgeom : Summable fun k : ℕ ↦ (1 / z.re + 1) * (‖w‖ / z.re) ^ (k + 1) :=
      ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hz).mpr hw)).mul_left
        (‖w‖ / z.re)).mul_left (1 / z.re + 1) |>.congr fun k ↦ by
        rw [pow_succ', ← mul_assoc]
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hgeom
    have heq : ∑' m : ℕ, ‖g k m‖ =
        ‖w‖ ^ (k + 1) * ∑' m : ℕ, ‖(1 : ℂ) / ((m : ℂ) + z) ^ (k + 2)‖ := by
      rw [← tsum_mul_left]
      exact tsum_congr fun m ↦ by dsimp [g]; rw [norm_div, norm_pow, norm_div, norm_one]; ring
    rw [show (∑' m : ℕ, ‖Function.uncurry g (k, m)‖) = ∑' m : ℕ, ‖g k m‖ from rfl, heq]
    exact pow_mul_tsum_norm_hurwitz_le hz k
  have hcomm : ∑' k : ℕ, ∑' m : ℕ, g k m = ∑' m : ℕ, ∑' k : ℕ, g k m :=
    (hg_norm_sum.of_norm.tsum_comm' hg_col (fun m ↦ (hrow m).summable)).symm
  have hlhs : ∑' m : ℕ, (1 / ((m : ℂ) + z) - 1 / ((m : ℂ) + z - w)) =
      -∑' m : ℕ, ∑' k : ℕ, g k m := by
    rw [← tsum_neg]; exact tsum_congr fun m ↦ by rw [(hrow m).tsum_eq, neg_neg]
  rw [hlhs, ← hcomm]
  congr 1; refine tsum_congr fun k ↦ ?_
  rw [hurwitzZetaNat_def, ← tsum_mul_left]
  exact tsum_congr fun m ↦ by dsimp [g]; rw [mul_one_div]

/-- Radius-of-convergence sharpness: for real $x > 0$ and $w \in \mathbb{C}$ with $x \le \|w\|$,
$\sum_{k=0}^\infty w^{k+1} \zeta(k+2, x)$ diverges. -/
theorem not_summable_pow_mul_hurwitzZetaNat_of_le_norm {x : ℝ} (hx : 0 < x) {w : ℂ}
    (hw : x ≤ ‖w‖) :
    ¬ Summable fun k : ℕ ↦ w ^ (k + 1) * hurwitzZetaNat (k + 2) (x : ℂ) := by
  intro h
  have ht := h.tendsto_atTop_zero.norm; rw [norm_zero] at ht
  have hge (k : ℕ) : 1 / x ≤ ‖w ^ (k + 1) * hurwitzZetaNat (k + 2) (x : ℂ)‖ := by
    rw [norm_mul, norm_pow]
    have hre : 1 / x ^ (k + 2) ≤ ‖hurwitzZetaNat (k + 2) (x : ℂ)‖ :=
      (hurwitzZetaNat_ofReal_re_ge (k := k + 2) (by omega) hx).trans (Complex.re_le_norm _)
    have hpow : x ^ (k + 1) ≤ ‖w‖ ^ (k + 1) := by gcongr
    calc
      1 / x = x ^ (k + 1) * (1 / x ^ (k + 2)) := by field_simp [hx.ne']; ring
      _ ≤ ‖w‖ ^ (k + 1) * ‖hurwitzZetaNat (k + 2) (x : ℂ)‖ :=
        mul_le_mul hpow hre (by positivity) (by positivity)
  linarith [le_of_tendsto_of_tendsto tendsto_const_nhds ht (Eventually.of_forall hge),
    one_div_pos.mpr hx]

/-! ### Complex Bose–Einstein and Digamma Integrals on `(0, ∞)` -/

private theorem hasSum_geometric_cexp_neg {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ ↦ Complex.exp (-((m : ℂ) * (t : ℂ))))
      ((1 - Complex.exp (-(t : ℂ)))⁻¹) := by
  have hlt : ‖Complex.exp (-(t : ℂ))‖ < 1 := by rw [Complex.norm_exp]; simp [ht]
  refine (hasSum_geometric_of_norm_lt_one hlt).congr_fun fun m ↦ ?_
  rw [← Complex.exp_natCast_mul]; congr 1; ring

/-- Integrability of the complex Bose–Einstein kernel $t^k e^{-z t} / (1 - e^{-t})$ on
$(0, \infty)$ for $k \ge 1$ and $\mathrm{Re}(z) > 0$. -/
theorem integrableOn_pow_mul_exp_div_one_sub_exp_complex {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : 0 < z.re) :
    IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ k * Complex.exp (-z * (t : ℂ)) / (1 - Complex.exp (-(t : ℂ))))
      (Set.Ioi 0) := by
  refine (Real.integrableOn_pow_mul_exp_div_one_sub_exp_Ioi hk hz).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hden_pos : 0 < 1 - Real.exp (-t) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have hden_cast : 1 - Complex.exp (-(t : ℂ)) = ((1 - Real.exp (-t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_neg]
  rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le,
    Complex.norm_exp, hden_cast, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
  simp

/-- Complex Bose–Einstein integral representation of `hurwitzZetaNat`: for $k \ge 1$ and
$\mathrm{Re}(z) > 0$,
$\int_0^\infty \frac{t^k e^{-z t}}{1 - e^{-t}}\,\mathrm{d}t = k!\,\zeta(k + 1, z)$. -/
theorem integral_pow_mul_exp_div_one_sub_exp_Ioi {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Set.Ioi (0 : ℝ),
        (t : ℂ) ^ k * Complex.exp (-z * (t : ℂ)) / (1 - Complex.exp (-(t : ℂ))) =
      (k.factorial : ℂ) * hurwitzZetaNat (k + 1) z := by
  let F : ℕ → ℝ → ℂ := fun m t ↦ (t : ℂ) ^ k * Complex.exp (-(z + (m : ℂ)) * (t : ℂ))
  have hpoint (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      (t : ℂ) ^ k * Complex.exp (-z * (t : ℂ)) / (1 - Complex.exp (-(t : ℂ))) =
        ∑' m : ℕ, F m t := by
    have hsum := (hasSum_geometric_cexp_neg ht).mul_left ((t : ℂ) ^ k * Complex.exp (-z * (t : ℂ)))
    rw [← div_eq_mul_inv] at hsum
    exact hsum.tsum_eq.symm.trans (tsum_congr fun m ↦ by
      dsimp [F]; rw [mul_assoc, ← Complex.exp_add]; congr 2; ring)
  have hnorm_fin : (∑' m : ℕ, ∫⁻ t in Ioi (0 : ℝ), ‖F m t‖ₑ) ≠ ∞ := by
    rw [← lintegral_tsum fun m ↦ (by fun_prop : Measurable fun t : ℝ ↦ ‖F m t‖ₑ).aemeasurable]
    have hsum_norm : ∀ t ∈ Ioi (0 : ℝ), ∑' m : ℕ, ‖F m t‖ₑ =
        ENNReal.ofReal (t ^ k * Real.exp (-z.re * t) / (1 - Real.exp (-t))) := by
      intro t ht
      have ht0 : 0 < t := ht
      have hterm (m : ℕ) : ‖F m t‖ₑ = ENNReal.ofReal (t ^ k * Real.exp (-(z.re + m) * t)) := by
        dsimp [F]
        rw [← ofReal_norm, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le,
          Complex.norm_exp]
        have hre : (-(z + (m : ℂ)) * (t : ℂ)).re = -(z.re + m) * t := by simp
        rw [hre]
      simp_rw [hterm]
      have hgeom : HasSum (fun m : ℕ ↦ t ^ k * Real.exp (-(z.re + m) * t))
          (t ^ k * Real.exp (-z.re * t) / (1 - Real.exp (-t))) := by
        have hg := (hasSum_geometric_of_lt_one (Real.exp_pos (-t)).le
          (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht0))).mul_left (t ^ k * Real.exp (-z.re * t))
        rw [← div_eq_mul_inv] at hg
        exact hg.congr_fun fun m ↦ by
          rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom.summable, hgeom.tsum_eq]
    rw [setLIntegral_congr_fun measurableSet_Ioi hsum_norm]
    have hfin := (Real.integrableOn_pow_mul_exp_div_one_sub_exp_Ioi hk hz).hasFiniteIntegral
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun t : ℝ ↦ t ^ k * Real.exp (-z.re * t) / (1 - Real.exp (-t)) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by
        have : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
        positivity
    rw [hasFiniteIntegral_iff_ofReal hnn] at hfin
    exact hfin.ne
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint,
    integral_tsum (fun m ↦ Measurable.aestronglyMeasurable (by fun_prop)) hnorm_fin]
  have hterm_int (m : ℕ) :
      ∫ t in Ioi (0 : ℝ), F m t = (k.factorial : ℂ) / ((m : ℂ) + z) ^ (k + 1) := by
    have hre_pos : 0 < (z + (m : ℂ)).re := by
      simp only [Complex.add_re, Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hs_pos : 0 < ((k : ℂ) + 1).re := by
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]; positivity
    have hval := Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hs_pos hre_pos
    have hcongr : ∫ t in Ioi (0 : ℝ), F m t =
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (((k : ℂ) + 1) - 1) *
          Complex.exp (-((z + (m : ℂ)) * (t : ℂ))) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        dsimp [F]; rw [add_sub_cancel_right, Complex.cpow_natCast, neg_mul]
    rw [hcongr, hval, Complex.Gamma_nat_eq_factorial, add_comm z (m : ℂ),
      show -((k : ℂ) + 1) = -((k + 1 : ℕ) : ℂ) by push_cast; rfl,
      Complex.cpow_neg, Complex.cpow_natCast, div_eq_mul_inv]
  simp_rw [hterm_int]
  rw [hurwitzZetaNat_def, ← tsum_mul_left]
  exact tsum_congr fun m ↦ by rw [mul_one_div]

private theorem norm_cexp_sub_cexp_le {z₁ z₂ : ℂ} {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.exp (-z₂ * (t : ℂ)) - Complex.exp (-z₁ * (t : ℂ))‖ ≤
      ‖z₁ - z₂‖ * t * Real.exp (-min z₁.re z₂.re * t) := by
  let g : ℝ → ℂ := fun s ↦ Complex.exp (-((1 - (s : ℂ)) * z₂ + (s : ℂ) * z₁) * (t : ℂ))
  let g' : ℝ → ℂ := fun s ↦ -(z₁ - z₂) * (t : ℂ) * g s
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt g (g' s) s := fun s _ ↦ by
    have hs : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have hlin := ((((hasDerivAt_const s (1 : ℂ)).sub hs).mul_const z₂).add
      (hs.mul_const z₁)).neg.mul_const (t : ℂ)
    exact hlin.cexp.congr_deriv (by dsimp [g, g']; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous g').intervalIntegrable _ _)
  have hnorm_sub : ‖Complex.exp (-z₂ * (t : ℂ)) - Complex.exp (-z₁ * (t : ℂ))‖ = ‖g 1 - g 0‖ := by
    simp [g, norm_sub_rev]
  rw [hnorm_sub, ← hftc]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := ‖z₁ - z₂‖ * t * Real.exp (-min z₁.re z₂.re * t)) fun s hs ↦ by
      rw [uIoc_of_le zero_le_one] at hs
      dsimp [g', g]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht, Complex.norm_exp]
      have hre : (-((1 - (s : ℂ)) * z₂ + (s : ℂ) * z₁) * (t : ℂ)).re =
          -((1 - s) * z₂.re + s * z₁.re) * t := by simp
      rw [hre]
      have hmin : min z₁.re z₂.re ≤ (1 - s) * z₂.re + s * z₁.re := by
        nlinarith [min_le_left z₁.re z₂.re, min_le_right z₁.re z₂.re, hs.1, hs.2]
      gcongr

/-- Integrability of $(e^{-z_2 t} - e^{-z_1 t}) / (1 - e^{-t})$ on $(0, \infty)$ for
$\mathrm{Re}(z_1), \mathrm{Re}(z_2) > 0$. -/
theorem integrableOn_exp_sub_exp_div_one_sub_exp_complex {z₁ z₂ : ℂ} (hz₁ : 0 < z₁.re)
    (hz₂ : 0 < z₂.re) :
    IntegrableOn
      (fun t : ℝ ↦ (Complex.exp (-z₂ * (t : ℂ)) - Complex.exp (-z₁ * (t : ℂ))) /
        (1 - Complex.exp (-(t : ℂ))))
      (Set.Ioi 0) := by
  have hdom := (Real.integrableOn_pow_mul_exp_div_one_sub_exp_Ioi (m := 1) le_rfl
    (lt_min hz₁ hz₂)).const_mul ‖z₁ - z₂‖
  refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hden_pos : 0 < 1 - Real.exp (-t) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have hden_cast : 1 - Complex.exp (-(t : ℂ)) = ((1 - Real.exp (-t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_neg]
  rw [norm_div, hden_cast, Complex.norm_real, Real.norm_of_nonneg hden_pos.le, pow_one,
    mul_div_assoc']
  exact div_le_div_of_nonneg_right
    (by simpa [mul_assoc] using norm_cexp_sub_cexp_le (z₁ := z₁) (z₂ := z₂) ht.le) hden_pos.le

/-- Complex digamma difference integral on $(0, \infty)$: for $\mathrm{Re}(z_1) > 0$ and
$\mathrm{Re}(z_2) > 0$,
$\psi(z_1) - \psi(z_2) = \int_0^\infty \frac{e^{-z_2 t} - e^{-z_1 t}}{1 - e^{-t}}\,\mathrm{d}t$. -/
theorem digamma_sub_digamma_eq_integral_complex {z₁ z₂ : ℂ} (hz₁ : 0 < z₁.re) (hz₂ : 0 < z₂.re) :
    Complex.digamma z₁ - Complex.digamma z₂ =
      ∫ t in Set.Ioi (0 : ℝ),
        (Complex.exp (-z₂ * (t : ℂ)) - Complex.exp (-z₁ * (t : ℂ))) /
          (1 - Complex.exp (-(t : ℂ))) := by
  let G : ℕ → ℝ → ℂ := fun m t ↦
    Complex.exp (-(z₂ + (m : ℂ)) * (t : ℂ)) - Complex.exp (-(z₁ + (m : ℂ)) * (t : ℂ))
  have hpoint (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      (Complex.exp (-z₂ * (t : ℂ)) - Complex.exp (-z₁ * (t : ℂ))) /
          (1 - Complex.exp (-(t : ℂ))) = ∑' m : ℕ, G m t := by
    have hsum := (hasSum_geometric_cexp_neg ht).mul_left
      (Complex.exp (-z₂ * (t : ℂ)) - Complex.exp (-z₁ * (t : ℂ)))
    rw [← div_eq_mul_inv] at hsum
    exact hsum.tsum_eq.symm.trans (tsum_congr fun m ↦ by
      dsimp [G]; rw [sub_mul, ← Complex.exp_add, ← Complex.exp_add]; congr 2 <;> ring)
  have hnorm_fin : (∑' m : ℕ, ∫⁻ t in Ioi (0 : ℝ), ‖G m t‖ₑ) ≠ ∞ := by
    rw [← lintegral_tsum fun m ↦ (by fun_prop : Measurable fun t : ℝ ↦ ‖G m t‖ₑ).aemeasurable]
    have hdom_le : ∫⁻ t in Ioi (0 : ℝ), (∑' m : ℕ, ‖G m t‖ₑ) ≤
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖z₁ - z₂‖ *
          (t ^ 1 * Real.exp (-min z₁.re z₂.re * t) / (1 - Real.exp (-t)))) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hterm_le (m : ℕ) : ‖G m t‖ₑ ≤
          ENNReal.ofReal (‖z₁ - z₂‖ * (t * Real.exp (-(min z₁.re z₂.re + m) * t))) := by
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        have hfac : G m t = Complex.exp (-((m : ℂ) * (t : ℂ))) *
            (Complex.exp (-z₂ * (t : ℂ)) - Complex.exp (-z₁ * (t : ℂ))) := by
          dsimp [G]; rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]; congr 2 <;> ring
        rw [hfac, norm_mul, Complex.norm_exp,
          show (-((m : ℂ) * (t : ℂ))).re = -(m : ℝ) * t by simp]
        calc
          Real.exp (-(m : ℝ) * t) * ‖Complex.exp (-z₂ * (t : ℂ)) - Complex.exp (-z₁ * (t : ℂ))‖
            ≤ Real.exp (-(m : ℝ) * t) * (‖z₁ - z₂‖ * t * Real.exp (-min z₁.re z₂.re * t)) :=
              mul_le_mul_of_nonneg_left (norm_cexp_sub_cexp_le ht.le) (Real.exp_pos _).le
          _ = ‖z₁ - z₂‖ * (t * Real.exp (-(min z₁.re z₂.re + m) * t)) := by
              rw [show -(min z₁.re z₂.re + (m : ℝ)) * t = -(m : ℝ) * t + (-min z₁.re z₂.re * t)
                by ring, Real.exp_add]; ring
      refine (tsum_le_tsum hterm_le).trans ?_
      have hgeom : HasSum (fun m : ℕ ↦ ‖z₁ - z₂‖ * (t * Real.exp (-(min z₁.re z₂.re + m) * t)))
          (‖z₁ - z₂‖ * (t ^ 1 * Real.exp (-min z₁.re z₂.re * t) / (1 - Real.exp (-t)))) := by
        have hg := (hasSum_geometric_of_lt_one (Real.exp_pos (-t)).le
          (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).mul_left
          (‖z₁ - z₂‖ * (t * Real.exp (-min z₁.re z₂.re * t)))
        rw [mul_assoc, ← div_eq_mul_inv, pow_one] at *
        exact hg.congr_fun fun m ↦ by
          rw [← Real.exp_natCast_mul]
          have hmul_exp : Real.exp (-min z₁.re z₂.re * t) * Real.exp ((m : ℝ) * -t) =
              Real.exp (-(min z₁.re z₂.re + (m : ℝ)) * t) := by
            rw [← Real.exp_add]; congr 1; ring
          calc
            ‖z₁ - z₂‖ * (t * Real.exp (-(min z₁.re z₂.re + (m : ℝ)) * t))
              = ‖z₁ - z₂‖ * (t * (Real.exp (-min z₁.re z₂.re * t) * Real.exp ((m : ℝ) * -t))) := by
                rw [hmul_exp]
            _ = ‖z₁ - z₂‖ * (t * Real.exp (-min z₁.re z₂.re * t)) * Real.exp ((m : ℝ) * -t) := by
                ring
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom.summable, hgeom.tsum_eq]
    have hfin := ((Real.integrableOn_pow_mul_exp_div_one_sub_exp_Ioi (m := 1) le_rfl
      (lt_min hz₁ hz₂)).const_mul ‖z₁ - z₂‖).hasFiniteIntegral
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t : ℝ ↦
        ‖z₁ - z₂‖ * (t ^ 1 * Real.exp (-min z₁.re z₂.re * t) / (1 - Real.exp (-t))) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by
        have : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
        positivity
    rw [hasFiniteIntegral_iff_ofReal hnn] at hfin
    exact (hdom_le.trans_lt hfin).ne
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint,
    integral_tsum (fun m ↦ Measurable.aestronglyMeasurable (by fun_prop)) hnorm_fin]
  have hterm_int (m : ℕ) : ∫ t in Ioi (0 : ℝ), G m t = 1 / (z₂ + m) - 1 / (z₁ + m) := by
    have h1 : 0 < (z₁ + (m : ℂ)).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) m]
    have h2 : 0 < (z₂ + (m : ℂ)).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hi1 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(z₁ + (m : ℂ)) * (t : ℂ))) (Ioi 0) :=
      (Complex.integrableOn_cpow_mul_exp_neg_mul_Ioi (s := 1) (by simp) h1).congr_fun
        (fun _ _ ↦ by simp only [sub_self, Complex.cpow_zero, one_mul, neg_mul]) measurableSet_Ioi
    have hi2 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(z₂ + (m : ℂ)) * (t : ℂ))) (Ioi 0) :=
      (Complex.integrableOn_cpow_mul_exp_neg_mul_Ioi (s := 1) (by simp) h2).congr_fun
        (fun _ _ ↦ by simp only [sub_self, Complex.cpow_zero, one_mul, neg_mul]) measurableSet_Ioi
    have hv1 : ∫ t in Ioi (0 : ℝ), Complex.exp (-(z₁ + (m : ℂ)) * (t : ℂ)) = 1 / (z₁ + m) := by
      have hv := Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos (s := 1) (by simp) h1
      simpa only [sub_self, Complex.cpow_zero, one_mul, neg_mul, Complex.Gamma_one,
        Complex.cpow_neg_one, one_div] using hv
    have hv2 : ∫ t in Ioi (0 : ℝ), Complex.exp (-(z₂ + (m : ℂ)) * (t : ℂ)) = 1 / (z₂ + m) := by
      have hv := Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos (s := 1) (by simp) h2
      simpa only [sub_self, Complex.cpow_zero, one_mul, neg_mul, Complex.Gamma_one,
        Complex.cpow_neg_one, one_div] using hv
    dsimp [G]
    rw [integral_sub hi2 hi1, hv1, hv2]
  simp_rw [hterm_int]
  have hnp {u : ℂ} (hu : 0 < u.re) (m : ℕ) : u ≠ -(m : ℂ) := fun h ↦ by
    have := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [Complex.digamma_eq_gaussSeries (hnp hz₁), Complex.digamma_eq_gaussSeries (hnp hz₂),
    add_sub_add_left_eq_sub, ← (Complex.summable_gaussSeries z₁).tsum_sub
      (Complex.summable_gaussSeries z₂)]
  exact tsum_congr fun m ↦ by ring

/-! ### Chebyshev `T`/`U` Calculus and Unit-Circle Powers -/

/-- Analytic derivative of the integer-indexed Chebyshev polynomial $T_n$:
$\frac{\mathrm{d}}{\mathrm{d}t} T_n(t) = n\,U_{n-1}(t)$. -/
theorem hasDerivAt_chebyshev_T_eval_int (n : ℤ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Polynomial.Chebyshev.T ℝ n).eval t)
      ((n : ℝ) * (Polynomial.Chebyshev.U ℝ (n - 1)).eval x) x := by
  have hd := (Polynomial.Chebyshev.T ℝ n).hasDerivAt x
  rw [Polynomial.Chebyshev.T_derivative_eq_U, Polynomial.eval_mul, Polynomial.eval_intCast] at hd
  exact hd

/-- Analytic derivative of the natural-indexed Chebyshev polynomial $T_n$:
$\frac{\mathrm{d}}{\mathrm{d}t} T_n(t) = n\,U_{n-1}(t)$. -/
theorem hasDerivAt_chebyshev_T_eval (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Polynomial.Chebyshev.T ℝ n).eval t)
      ((n : ℝ) * (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval x) x := by
  simpa using hasDerivAt_chebyshev_T_eval_int (n : ℤ) x

/-- Substitution integral for Chebyshev polynomials with an explicit derivative `u'`:
$\int_c^d n\,U_{n-1}(u(\gamma)) u'(\gamma)\,\mathrm{d}\gamma = T_n(u(d)) - T_n(u(c))$. -/
theorem intervalIntegral_chebyshev_U_comp_of_hasDerivAt (n : ℕ) {c d : ℝ} {u u' : ℝ → ℝ}
    (hu : ∀ x ∈ Set.uIcc c d, HasDerivAt u (u' x) x)
    (hu' : ContinuousOn u' (Set.uIcc c d)) :
    ∫ γ in c..d, (n : ℝ) * (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval (u γ) * u' γ =
      (Polynomial.Chebyshev.T ℝ n).eval (u d) - (Polynomial.Chebyshev.T ℝ n).eval (u c) := by
  have hu_cont : ContinuousOn u (uIcc c d) := fun x hx ↦ (hu x hx).continuousAt.continuousWithinAt
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ (hasDerivAt_chebyshev_T_eval n (u x)).comp x (hu x hx))
    (ContinuousOn.intervalIntegrable ?_)
  have hcont_U : Continuous fun y : ℝ ↦ (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval y :=
    continuous_iff_continuousAt.mpr fun y ↦
      ((Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).hasDerivAt y).continuousAt
  exact (continuousOn_const.mul (hcont_U.comp_continuousOn hu_cont)).mul hu'

/-- Substitution integral for Chebyshev polynomials expressed with `deriv u`. -/
theorem intervalIntegral_chebyshev_U_comp (n : ℕ) {c d : ℝ} {u : ℝ → ℝ}
    (hu : ∀ x ∈ Set.uIcc c d, DifferentiableAt ℝ u x)
    (hu' : ContinuousOn (deriv u) (Set.uIcc c d)) :
    ∫ γ in c..d, (n : ℝ) * (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval (u γ) * deriv u γ =
      (Polynomial.Chebyshev.T ℝ n).eval (u d) - (Polynomial.Chebyshev.T ℝ n).eval (u c) :=
  intervalIntegral_chebyshev_U_comp_of_hasDerivAt n (fun x hx ↦ (hu x hx).hasDerivAt) hu'

/-- For every unit-modulus $w \in \mathbb{C}$ and $n \in \mathbb{Z}$,
$\mathrm{Re}(w^n) = T_n(\mathrm{Re}\,w)$. -/
theorem re_zpow_eq_chebyshev_T_eval_re {w : ℂ} (hw : ‖w‖ = 1) (n : ℤ) :
    (w ^ n).re = (Polynomial.Chebyshev.T ℝ n).eval w.re := by
  set θ : ℝ := w.arg
  have hw_exp : w = Complex.exp ((θ : ℂ) * Complex.I) := by
    simpa [hw, θ] using (Complex.norm_mul_exp_arg_mul_I w).symm
  have hw_re : w.re = Real.cos θ := by
    rw [hw_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
  have hpow : w ^ n = Complex.exp ((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [hw_exp, ← Complex.exp_intCast_mul]; congr 1; push_cast; ring
  rw [hpow, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero,
    hw_re, Polynomial.Chebyshev.T_real_cos]

/-- For every unit-modulus $w \in \mathbb{C}$ and $n \in \mathbb{N}$,
$\mathrm{Re}(w^n) = T_n(\mathrm{Re}\,w)$. -/
theorem re_pow_eq_chebyshev_T_eval_re {w : ℂ} (hw : ‖w‖ = 1) (n : ℕ) :
    (w ^ n).re = (Polynomial.Chebyshev.T ℝ n).eval w.re := by
  simpa using re_zpow_eq_chebyshev_T_eval_re hw (n : ℤ)

/-- For every unit-modulus $w \in \mathbb{C}$ and $n \in \mathbb{N}$,
$\mathrm{Im}(w^{n+1}) = U_n(\mathrm{Re}\,w)\,\mathrm{Im}(w)$. -/
theorem im_pow_succ_eq_chebyshev_U_eval_re {w : ℂ} (hw : ‖w‖ = 1) (n : ℕ) :
    (w ^ (n + 1)).im = (Polynomial.Chebyshev.U ℝ n).eval w.re * w.im := by
  set θ : ℝ := w.arg
  have hw_exp : w = Complex.exp ((θ : ℂ) * Complex.I) := by
    simpa [hw, θ] using (Complex.norm_mul_exp_arg_mul_I w).symm
  have hw_re : w.re = Real.cos θ := by
    rw [hw_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
  have hw_im : w.im = Real.sin θ := by
    rw [hw_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
  have hpow : w ^ (n + 1) = Complex.exp (((((n : ℤ) + 1 : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [hw_exp, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  rw [hpow, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add,
    hw_re, hw_im, Polynomial.Chebyshev.U_real_cos]

/-- For every unit-modulus $w \in \mathbb{C}$ and $n \in \mathbb{N}$,
$\mathrm{Re}(1 - w^n) = 1 - T_n(\mathrm{Re}\,w)$. -/
theorem re_one_sub_pow_eq_chebyshev {w : ℂ} (hw : ‖w‖ = 1) (n : ℕ) :
    (1 - w ^ n).re = 1 - (Polynomial.Chebyshev.T ℝ n).eval w.re := by
  rw [Complex.sub_re, Complex.one_re, re_pow_eq_chebyshev_T_eval_re hw n]

/-! ### Critical-Line Ratios and Smooth Angle Calculus -/

/-- Critical-line Möbius ratio
$w_a(\gamma) = \frac{(1/2 + i\gamma) - a}{(1/2 + i\gamma) + a - 1}$. -/
def criticalLineRatio (a γ : ℝ) : ℂ :=
  ((1 / 2 + (γ : ℂ) * Complex.I) - (a : ℂ)) / ((1 / 2 + (γ : ℂ) * Complex.I) + (a : ℂ) - 1)

/-- Definitional unfolding of `SelbergClass.criticalLineRatio`. -/
theorem criticalLineRatio_def (a γ : ℝ) :
    criticalLineRatio a γ =
      ((1 / 2 + (γ : ℂ) * Complex.I) - (a : ℂ)) /
        ((1 / 2 + (γ : ℂ) * Complex.I) + (a : ℂ) - 1) := (rfl)

/-- Real part $\mathrm{Re}(w_a(\gamma))$ of `criticalLineRatio`. -/
def criticalLineCosArg (a γ : ℝ) : ℝ := (criticalLineRatio a γ).re

/-- Definitional unfolding of `SelbergClass.criticalLineCosArg`. -/
theorem criticalLineCosArg_def (a γ : ℝ) :
    criticalLineCosArg a γ = (criticalLineRatio a γ).re := (rfl)

/-- Imaginary part $\mathrm{Im}(w_a(\gamma))$ of `criticalLineRatio`. -/
def criticalLineSinArg (a γ : ℝ) : ℝ := (criticalLineRatio a γ).im

/-- Definitional unfolding of `SelbergClass.criticalLineSinArg`. -/
theorem criticalLineSinArg_def (a γ : ℝ) :
    criticalLineSinArg a γ = (criticalLineRatio a γ).im := (rfl)

/-- Globally smooth critical-line angle
$\theta_a(\gamma) = \pi - 2\arctan(\frac{2\gamma}{1 - 2a})$. -/
def criticalLineAngle (a γ : ℝ) : ℝ := Real.pi - 2 * Real.arctan (2 * γ / (1 - 2 * a))

/-- Definitional unfolding of `SelbergClass.criticalLineAngle`. -/
theorem criticalLineAngle_def (a γ : ℝ) :
    criticalLineAngle a γ = Real.pi - 2 * Real.arctan (2 * γ / (1 - 2 * a)) := (rfl)

private theorem denom_criticalLineRatio_normSq (a γ : ℝ) :
    Complex.normSq ((1 / 2 + (γ : ℂ) * Complex.I) + (a : ℂ) - 1) =
      (4 * γ ^ 2 + (1 - 2 * a) ^ 2) / 4 := by
  rw [Complex.normSq_apply]; simp; ring

private theorem four_mul_sq_add_sq_ne_zero_of_ne_half {a : ℝ} (ha : a ≠ 1 / 2) (γ : ℝ) :
    4 * γ ^ 2 + (1 - 2 * a) ^ 2 ≠ 0 := by
  have : 1 - 2 * a ≠ 0 := fun h ↦ ha (by linarith)
  positivity

/-- Exact rational formula:
$\mathrm{Re}(w_a(\gamma)) = \frac{4\gamma^2 - (1 - 2a)^2}{4\gamma^2 + (1 - 2a)^2}$. -/
theorem criticalLineCosArg_eq (a γ : ℝ) :
    criticalLineCosArg a γ = (4 * γ ^ 2 - (1 - 2 * a) ^ 2) / (4 * γ ^ 2 + (1 - 2 * a) ^ 2) := by
  rw [criticalLineCosArg_def, criticalLineRatio_def, Complex.div_re, denom_criticalLineRatio_normSq]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im,
    Complex.one_im, mul_zero, sub_zero, mul_one, add_zero, sub_self,
    show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num, show ((1 / 2 : ℂ)).im = 0 by norm_num]
  by_cases h0 : 4 * γ ^ 2 + (1 - 2 * a) ^ 2 = 0
  · have hγ : γ = 0 := by nlinarith
    have ha : a = 1 / 2 := by nlinarith
    simp [hγ, ha]
  · field_simp [h0]; ring

/-- Expanded rational formula:
$\mathrm{Re}(w_a(\gamma)) = \frac{4\gamma^2 - 4a^2 + 4a - 1}{4\gamma^2 + 4a^2 - 4a + 1}$. -/
theorem criticalLineCosArg_eq_expanded (a γ : ℝ) :
    criticalLineCosArg a γ =
      (4 * γ ^ 2 - 4 * a ^ 2 + 4 * a - 1) / (4 * γ ^ 2 + 4 * a ^ 2 - 4 * a + 1) := by
  rw [criticalLineCosArg_eq]; congr 1 <;> ring

/-- Decomposition `1 - 2(1 - 2a)^2 / (4γ^2 + (1 - 2a)^2)` of `criticalLineCosArg`. -/
theorem criticalLineCosArg_eq_one_sub {a γ : ℝ} (h : 4 * γ ^ 2 + (1 - 2 * a) ^ 2 ≠ 0) :
    criticalLineCosArg a γ = 1 - 2 * (1 - 2 * a) ^ 2 / (4 * γ ^ 2 + (1 - 2 * a) ^ 2) := by
  rw [criticalLineCosArg_eq]; field_simp [h]; ring

/-- Exact rational formula:
$\mathrm{Im}(w_a(\gamma)) = \frac{4(2a - 1)\gamma}{4\gamma^2 + (1 - 2a)^2}$. -/
theorem criticalLineSinArg_eq (a γ : ℝ) :
    criticalLineSinArg a γ = 4 * (2 * a - 1) * γ / (4 * γ ^ 2 + (1 - 2 * a) ^ 2) := by
  rw [criticalLineSinArg_def, criticalLineRatio_def, Complex.div_im, denom_criticalLineRatio_normSq]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im,
    Complex.one_im, mul_zero, sub_zero, mul_one, add_zero, sub_self,
    show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num, show ((1 / 2 : ℂ)).im = 0 by norm_num]
  by_cases h0 : 4 * γ ^ 2 + (1 - 2 * a) ^ 2 = 0
  · have hγ : γ = 0 := by nlinarith
    simp [hγ]
  · field_simp [h0]; ring

/-- Unit-modulus property: $\|w_a(\gamma)\| = 1$ whenever $4\gamma^2 + (1 - 2a)^2 \ne 0$. -/
theorem norm_criticalLineRatio {a γ : ℝ} (h : 4 * γ ^ 2 + (1 - 2 * a) ^ 2 ≠ 0) :
    ‖criticalLineRatio a γ‖ = 1 := by
  rw [criticalLineRatio_def, norm_div]
  have hden := denom_criticalLineRatio_normSq a γ
  have hnum : Complex.normSq ((1 / 2 + (γ : ℂ) * Complex.I) - (a : ℂ)) =
      (4 * γ ^ 2 + (1 - 2 * a) ^ 2) / 4 := by
    rw [Complex.normSq_apply]; simp; ring
  have hpos : 0 < (4 * γ ^ 2 + (1 - 2 * a) ^ 2) / 4 := by
    have := lt_of_le_of_ne (by positivity : 0 ≤ 4 * γ ^ 2 + (1 - 2 * a) ^ 2) h.symm
    linarith
  rw [Complex.norm_def, Complex.norm_def, hnum, hden, div_self (Real.sqrt_pos.mpr hpos).ne']

/-- Specialization of `norm_criticalLineRatio` to $a \ne 1/2$. -/
theorem norm_criticalLineRatio_of_ne_half {a : ℝ} (ha : a ≠ 1 / 2) (γ : ℝ) :
    ‖criticalLineRatio a γ‖ = 1 :=
  norm_criticalLineRatio (four_mul_sq_add_sq_ne_zero_of_ne_half ha γ)

/-- Pythagorean identity whenever $4\gamma^2 + (1 - 2a)^2 \ne 0$. -/
theorem criticalLineCosArg_sq_add_sinArg_sq {a γ : ℝ} (h : 4 * γ ^ 2 + (1 - 2 * a) ^ 2 ≠ 0) :
    criticalLineCosArg a γ ^ 2 + criticalLineSinArg a γ ^ 2 = 1 := by
  rw [criticalLineCosArg_eq, criticalLineSinArg_eq]; field_simp [h]; ring

/-- Evenness of `criticalLineCosArg` in $\gamma$. -/
@[simp, grind =]
theorem criticalLineCosArg_neg (a γ : ℝ) : criticalLineCosArg a (-γ) = criticalLineCosArg a γ := by
  rw [criticalLineCosArg_eq, criticalLineCosArg_eq]; ring_nf

/-- Oddness of `criticalLineSinArg` in $\gamma$. -/
@[simp, grind =]
theorem criticalLineSinArg_neg (a γ : ℝ) : criticalLineSinArg a (-γ) = -criticalLineSinArg a γ := by
  rw [criticalLineSinArg_eq, criticalLineSinArg_eq]; ring_nf

/-- Conjugation symmetry: $w_a(-\gamma) = \overline{w_a(\gamma)}$. -/
theorem criticalLineRatio_neg (a γ : ℝ) :
    criticalLineRatio a (-γ) = starRingEnd ℂ (criticalLineRatio a γ) :=
  Complex.ext (by simpa [criticalLineCosArg_def] using criticalLineCosArg_neg a γ)
    (by simpa [criticalLineSinArg_def] using criticalLineSinArg_neg a γ)

/-- At $\gamma = 0$ with $a \ne 1/2$, `criticalLineCosArg a 0 = -1`. -/
theorem criticalLineCosArg_zero {a : ℝ} (ha : a ≠ 1 / 2) : criticalLineCosArg a 0 = -1 := by
  rw [criticalLineCosArg_eq]
  have hc : (1 - 2 * a) ^ 2 ≠ 0 := pow_ne_zero 2 (fun h ↦ ha (by linarith))
  field_simp [hc]; ring

/-- At $\gamma = 0$, `criticalLineSinArg a 0 = 0`. -/
@[simp, grind =]
theorem criticalLineSinArg_zero (a : ℝ) : criticalLineSinArg a 0 = 0 := by
  rw [criticalLineSinArg_eq]; simp

/-- For all $a, \gamma \in \mathbb{R}$, `criticalLineCosArg a γ ∈ [-1, 1]`. -/
theorem criticalLineCosArg_mem_Icc (a γ : ℝ) : criticalLineCosArg a γ ∈ Set.Icc (-1 : ℝ) 1 := by
  by_cases h : 4 * γ ^ 2 + (1 - 2 * a) ^ 2 = 0
  · rw [criticalLineCosArg_eq, h, div_zero]; exact ⟨by norm_num, by norm_num⟩
  · exact abs_le.mp <| by
      rw [criticalLineCosArg_def, ← norm_criticalLineRatio h]; exact Complex.abs_re_le_norm _

/-- For $a \ne 1/2$, `criticalLineCosArg a` is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_criticalLineCosArg {a : ℝ} (ha : a ≠ 1 / 2) :
    StrictMonoOn (criticalLineCosArg a) (Set.Ici 0) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  have hc_pos : 0 < (1 - 2 * a) ^ 2 := by
    have : 1 - 2 * a ≠ 0 := fun h ↦ ha (by linarith)
    positivity
  rw [criticalLineCosArg_eq_one_sub (four_mul_sq_add_sq_ne_zero_of_ne_half ha γ₁),
    criticalLineCosArg_eq_one_sub (four_mul_sq_add_sq_ne_zero_of_ne_half ha γ₂)]
  have hsq : γ₁ ^ 2 < γ₂ ^ 2 := sq_lt_sq' (by linarith [Set.mem_Ici.mp hγ₁]) hlt
  have hden_lt : 4 * γ₁ ^ 2 + (1 - 2 * a) ^ 2 < 4 * γ₂ ^ 2 + (1 - 2 * a) ^ 2 := by linarith
  have hfrac := div_lt_div_of_pos_left (by positivity : 0 < 2 * (1 - 2 * a) ^ 2)
    (by positivity : 0 < 4 * γ₁ ^ 2 + (1 - 2 * a) ^ 2) hden_lt
  linarith

/-- As $\gamma \to +\infty$, `criticalLineCosArg a γ → 1` for every $a \in \mathbb{R}$. -/
theorem tendsto_criticalLineCosArg_atTop (a : ℝ) :
    Tendsto (criticalLineCosArg a) atTop (𝓝 1) := by
  have hden : Tendsto (fun γ : ℝ ↦ 4 * γ ^ 2 + (1 - 2 * a) ^ 2) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).const_mul_atTop
      (by norm_num : (0 : ℝ) < 4)).atTop_add tendsto_const_nhds
  have hlim : Tendsto (fun γ : ℝ ↦ 1 - 2 * (1 - 2 * a) ^ 2 / (4 * γ ^ 2 + (1 - 2 * a) ^ 2))
      atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.sub
      ((tendsto_inv_atTop_zero.comp hden).const_mul (2 * (1 - 2 * a) ^ 2))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
  exact (criticalLineCosArg_eq_one_sub (by positivity)).symm

/-- Exact derivative of `criticalLineCosArg a`:
$\frac{\mathrm{d}}{\mathrm{d}\gamma} \mathrm{Re}(w_a(\gamma)) =
\frac{16(1 - 2a)^2 \gamma}{(4\gamma^2 + (1 - 2a)^2)^2}$ whenever
$4\gamma^2 + (1 - 2a)^2 \ne 0$. -/
theorem hasDerivAt_criticalLineCosArg {a γ : ℝ} (h : 4 * γ ^ 2 + (1 - 2 * a) ^ 2 ≠ 0) :
    HasDerivAt (criticalLineCosArg a)
      (16 * (1 - 2 * a) ^ 2 * γ / (4 * γ ^ 2 + (1 - 2 * a) ^ 2) ^ 2) γ := by
  rw [show criticalLineCosArg a = fun t : ℝ ↦
      (4 * t ^ 2 - (1 - 2 * a) ^ 2) / (4 * t ^ 2 + (1 - 2 * a) ^ 2) from
    funext (criticalLineCosArg_eq a)]
  have hsq : HasDerivAt (fun t : ℝ ↦ 4 * t ^ 2) (8 * γ) γ :=
    ((hasDerivAt_pow 2 γ).const_mul (4 : ℝ)).congr_deriv (by ring)
  exact ((hsq.sub_const _).div (hsq.add_const _) h).congr_deriv (by ring)

/-- Specialization of `hasDerivAt_criticalLineCosArg` to $a \ne 1/2$. -/
theorem hasDerivAt_criticalLineCosArg_of_ne_half {a : ℝ} (ha : a ≠ 1 / 2) (γ : ℝ) :
    HasDerivAt (criticalLineCosArg a)
      (16 * (1 - 2 * a) ^ 2 * γ / (4 * γ ^ 2 + (1 - 2 * a) ^ 2) ^ 2) γ :=
  hasDerivAt_criticalLineCosArg (four_mul_sq_add_sq_ne_zero_of_ne_half ha γ)

/-- Chebyshev evaluation of the critical-line Li factor:
$\mathrm{Re}(1 - w_a(\gamma)^n) = 1 - T_n(\mathrm{Re}(w_a(\gamma)))$. -/
theorem re_one_sub_criticalLineRatio_pow {a γ : ℝ} (h : 4 * γ ^ 2 + (1 - 2 * a) ^ 2 ≠ 0) (n : ℕ) :
    (1 - criticalLineRatio a γ ^ n).re =
      1 - (Polynomial.Chebyshev.T ℝ n).eval (criticalLineCosArg a γ) := by
  rw [re_one_sub_pow_eq_chebyshev (norm_criticalLineRatio h) n, criticalLineCosArg_def]

/-- Exact Chebyshev $U_{n-1}$ substitution integral for `criticalLineCosArg a` ($a \ne 1/2$). -/
theorem intervalIntegral_criticalLineCosArg_chebyshev_U {a : ℝ} (ha : a ≠ 1 / 2) (n : ℕ)
    (c d : ℝ) :
    ∫ γ in c..d, (n : ℝ) * (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval (criticalLineCosArg a γ) *
        (16 * (1 - 2 * a) ^ 2 * γ / (4 * γ ^ 2 + (1 - 2 * a) ^ 2) ^ 2) =
      (Polynomial.Chebyshev.T ℝ n).eval (criticalLineCosArg a d) -
        (Polynomial.Chebyshev.T ℝ n).eval (criticalLineCosArg a c) := by
  refine intervalIntegral_chebyshev_U_comp_of_hasDerivAt n
    (fun γ _ ↦ hasDerivAt_criticalLineCosArg_of_ne_half ha γ)
    (Continuous.continuousOn (Continuous.div (by fun_prop) (by fun_prop) fun γ ↦
      pow_ne_zero 2 (four_mul_sq_add_sq_ne_zero_of_ne_half ha γ)))

/-- At $\gamma = 0$, `criticalLineAngle a 0 = π`. -/
@[simp, grind =]
theorem criticalLineAngle_zero (a : ℝ) : criticalLineAngle a 0 = Real.pi := by
  simp [criticalLineAngle_def]

/-- For $a < 1/2$ and $\gamma > 0$, `criticalLineAngle a γ = 2 * arctan ((1 - 2 * a) / (2 * γ))`. -/
theorem criticalLineAngle_eq_two_mul_arctan_inv {a γ : ℝ} (ha : a < 1 / 2) (hγ : 0 < γ) :
    criticalLineAngle a γ = 2 * Real.arctan ((1 - 2 * a) / (2 * γ)) := by
  rw [criticalLineAngle_def]
  have hc : 0 < 1 - 2 * a := by linarith
  have hinv := Real.arctan_inv_of_pos (by positivity : 0 < 2 * γ / (1 - 2 * a))
  rw [inv_div] at hinv; linarith

/-- Cosine identity: $\cos(\theta_a(\gamma)) = \mathrm{Re}(w_a(\gamma))$ for $a \ne 1/2$. -/
theorem cos_criticalLineAngle {a : ℝ} (ha : a ≠ 1 / 2) (γ : ℝ) :
    Real.cos (criticalLineAngle a γ) = criticalLineCosArg a γ := by
  set t : ℝ := 2 * γ / (1 - 2 * a)
  have hc : 1 - 2 * a ≠ 0 := fun h ↦ ha (by linarith)
  have hsq : (1 / √(1 + t ^ 2)) ^ 2 = 1 / (1 + t ^ 2) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  rw [criticalLineAngle_def, Real.cos_pi_sub, Real.cos_two_mul, Real.cos_arctan, hsq,
    criticalLineCosArg_eq]
  have hden := four_mul_sq_add_sq_ne_zero_of_ne_half ha γ
  dsimp [t]; field_simp [hc, hden]; ring

/-- Sine identity: $\sin(\theta_a(\gamma)) = -\mathrm{Im}(w_a(\gamma))$ for $a \ne 1/2$. -/
theorem sin_criticalLineAngle {a : ℝ} (ha : a ≠ 1 / 2) (γ : ℝ) :
    Real.sin (criticalLineAngle a γ) = -criticalLineSinArg a γ := by
  set t : ℝ := 2 * γ / (1 - 2 * a)
  have hc : 1 - 2 * a ≠ 0 := fun h ↦ ha (by linarith)
  rw [criticalLineAngle_def, Real.sin_pi_sub, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan,
    mul_assoc,
    show t / √(1 + t ^ 2) * (1 / √(1 + t ^ 2)) = t / (1 + t ^ 2) by
      rw [div_mul_div_comm, mul_one, Real.mul_self_sqrt (by positivity)],
    criticalLineSinArg_eq]
  have hden := four_mul_sq_add_sq_ne_zero_of_ne_half ha γ
  dsimp [t]; field_simp [hc, hden]; ring

/-- Exponential identity: $e^{-i\theta_a(\gamma)} = w_a(\gamma)$ for $a \ne 1/2$. -/
theorem exp_neg_criticalLineAngle_mul_I {a : ℝ} (ha : a ≠ 1 / 2) (γ : ℝ) :
    Complex.exp (-(criticalLineAngle a γ : ℂ) * Complex.I) = criticalLineRatio a γ := by
  have hcos := cos_criticalLineAngle ha γ
  have hsin := sin_criticalLineAngle ha γ
  rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, hcos, hsin, criticalLineCosArg_def, criticalLineSinArg_def]
  apply Complex.ext <;> simp

/-- Multiple-angle identity: $\cos(n\theta_a(\gamma)) = T_n(\mathrm{Re}(w_a(\gamma)))$. -/
theorem cos_nat_mul_criticalLineAngle {a : ℝ} (ha : a ≠ 1 / 2) (n : ℕ) (γ : ℝ) :
    Real.cos ((n : ℝ) * criticalLineAngle a γ) =
      (Polynomial.Chebyshev.T ℝ n).eval (criticalLineCosArg a γ) := by
  rw [← cos_criticalLineAngle ha γ]
  simp

/-- Exact derivative of the smooth critical-line angle ($a \ne 1/2$):
$\theta_a'(\gamma) = -\frac{4(1 - 2a)}{4\gamma^2 + (1 - 2a)^2}$. -/
theorem hasDerivAt_criticalLineAngle {a : ℝ} (ha : a ≠ 1 / 2) (γ : ℝ) :
    HasDerivAt (criticalLineAngle a)
      (-4 * (1 - 2 * a) / (4 * γ ^ 2 + (1 - 2 * a) ^ 2)) γ := by
  rw [show criticalLineAngle a = fun t : ℝ ↦ Real.pi - 2 * Real.arctan (2 * t / (1 - 2 * a)) from
    funext (criticalLineAngle_def a)]
  have hc : 1 - 2 * a ≠ 0 := fun h ↦ ha (by linarith)
  have hden := four_mul_sq_add_sq_ne_zero_of_ne_half ha γ
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t / (1 - 2 * a)) (2 / (1 - 2 * a)) γ := by
    simpa [mul_div_assoc] using ((hasDerivAt_id' γ).const_mul (2 : ℝ)).div_const (1 - 2 * a)
  refine (((Real.hasDerivAt_arctan _).comp γ hlin).const_mul (2 : ℝ)).const_sub Real.pi
    |>.congr_deriv ?_
  field_simp [hc, hden]; ring

/-- Exact derivative of $1 - \cos(n \theta_a(\gamma))$ retaining the chain-rule factor
$\theta_a'(\gamma)$. -/
theorem hasDerivAt_one_sub_cos_nat_mul_criticalLineAngle {a : ℝ} (ha : a ≠ 1 / 2) (n : ℕ) (γ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - Real.cos ((n : ℝ) * criticalLineAngle a t))
      (-(4 * (1 - 2 * a) * (n : ℝ) / (4 * γ ^ 2 + (1 - 2 * a) ^ 2)) *
        Real.sin ((n : ℝ) * criticalLineAngle a γ)) γ := by
  have hcos := (Real.hasDerivAt_cos ((n : ℝ) * criticalLineAngle a γ)).comp γ
    ((hasDerivAt_criticalLineAngle ha γ).const_mul (n : ℝ))
  exact (hcos.const_sub (1 : ℝ)).congr_deriv (by ring)

/-- Chebyshev $U_{n-1}$ form of the derivative of $1 - \cos(n \theta_a(\gamma))$ ($a \ne 1/2$). -/
theorem hasDerivAt_one_sub_cos_nat_mul_criticalLineAngle_eq_chebyshev_U {a : ℝ} (ha : a ≠ 1 / 2)
    (n : ℕ) (γ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - Real.cos ((n : ℝ) * criticalLineAngle a t))
      (-(16 * (1 - 2 * a) ^ 2 * (n : ℝ) * γ / (4 * γ ^ 2 + (1 - 2 * a) ^ 2) ^ 2) *
        (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval (criticalLineCosArg a γ)) γ := by
  rw [show (fun t : ℝ ↦ 1 - Real.cos ((n : ℝ) * criticalLineAngle a t)) =
      fun t : ℝ ↦ 1 - (Polynomial.Chebyshev.T ℝ n).eval (criticalLineCosArg a t) from
    funext fun t ↦ by rw [cos_nat_mul_criticalLineAngle ha n t]]
  exact (((hasDerivAt_chebyshev_T_eval n (criticalLineCosArg a γ)).comp γ
    (hasDerivAt_criticalLineCosArg_of_ne_half ha γ)).const_sub (1 : ℝ)).congr_deriv (by ring)

/-- For $a < 1/2$, `criticalLineAngle a γ → 0` as $\gamma \to +\infty$. -/
theorem tendsto_criticalLineAngle_atTop_of_lt_half {a : ℝ} (ha : a < 1 / 2) :
    Tendsto (criticalLineAngle a) atTop (𝓝 0) := by
  have hc : 0 < 1 - 2 * a := by linarith
  have hlin : Tendsto (fun γ : ℝ ↦ 2 * γ / (1 - 2 * a)) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_div_const hc
  have harctan : Tendsto (fun γ : ℝ ↦ Real.arctan (2 * γ / (1 - 2 * a))) atTop (𝓝 (Real.pi / 2)) :=
    tendsto_nhds_of_tendsto_nhdsWithin (Real.tendsto_arctan_atTop.comp hlin)
  have hlim := tendsto_const_nhds (x := Real.pi) |>.sub (harctan.const_mul 2)
  rw [show Real.pi - 2 * (Real.pi / 2) = 0 by ring] at hlim
  exact hlim.congr fun γ ↦ (criticalLineAngle_def a γ).symm

end SelbergClass

end

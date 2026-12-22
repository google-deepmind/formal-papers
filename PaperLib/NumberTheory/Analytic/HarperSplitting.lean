module

public import PaperLib.NumberTheory.Analytic.DirichletMoment
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Truncated Exponential Polynomials, Weighted Abel Summation, and Harper Splitting

Analytic building blocks for Harper's dyadic interval-splitting method:
1. `AnalyticNumberTheory.truncExp` (degree-$r$ Taylor truncation of $\exp$), Stirling lower bound
   `(n / e)^n ≤ n!`, remainder bounds, and `exp(2 * Re z) ≤ (1 + 4 * (1/2)^r) * ‖truncExp r z‖^2`.
2. Soundararajan's $2k$-th moment and Markov upper-tail measure bound on `[T, 2T]` via
   `AnalyticNumberTheory.intervalIntegral_norm_sum_prime_cpow_pow_two_mul_le`.
3. `AnalyticNumberTheory.weightedChebyshevSum` and weighted Abel summation for
   $\sum_{x < n \le y} \Lambda(n)\,f(n) / (n (\log n)^2)$.
4. Abstract Harper dyadic interval-splitting bound `AnalyticNumberTheory.harper_splitting_bound`.

## Main declarations

- `AnalyticNumberTheory.truncExp`, `truncExp_def`, `truncExp_zero_left`, `truncExp_zero_right`,
  `truncExp_succ`, `div_exp_pow_le_factorial`, `norm_exp_sub_truncExp_le`,
  `norm_exp_sub_truncExp_le_half_pow`, `exp_two_re_le_mul_norm_sq_truncExp`.
- `AnalyticNumberTheory.intervalIntegral_norm_sum_prime_div_sqrt_pow_two_mul_le`,
  `volume_norm_sum_prime_div_sqrt_ge_le`.
- `AnalyticNumberTheory.weightedChebyshevSum`, `weightedChebyshevSum_def`,
  `weightedChebyshevSum_zero_left`, `weightedChebyshevSum_of_lt_two`, `weightedChebyshevSum_succ`,
  `norm_sum_vonMangoldt_div_mul_log_sq_sub_le`.
- `AnalyticNumberTheory.harper_splitting_bound`, `truncExp_one_one`,
  `div_exp_pow_le_factorial_two`, `weightedChebyshevSum_one_two`,
  `harper_splitting_bound_witness_one`.

## References

* Winston Heap, Junxian Li, *Simultaneous extreme values of zeta and L-functions*,
  arXiv:2306.07777 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace AnalyticNumberTheory

/-! ### Truncated Exponential Polynomial and Exponential Comparison -/

/-- The degree-$r$ Taylor truncation $\sum_{k=0}^{r} z^k / k!$ of $\exp(z)$. -/
noncomputable def truncExp (r : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (r + 1), z ^ k / (k.factorial : ℂ)

/-- Definitional equality for `AnalyticNumberTheory.truncExp`. -/
theorem truncExp_def (r : ℕ) (z : ℂ) :
    truncExp r z = ∑ k ∈ Finset.range (r + 1), z ^ k / (k.factorial : ℂ) := rfl

/-- At truncation degree $0$, `AnalyticNumberTheory.truncExp` is identically $1$. -/
@[simp, grind =]
theorem truncExp_zero_left (z : ℂ) : truncExp 0 z = 1 := by simp [truncExp]

/-- At argument $0$, `AnalyticNumberTheory.truncExp` equals $1$ for every degree $r$. -/
@[simp, grind =]
theorem truncExp_zero_right (r : ℕ) : truncExp r 0 = 1 := by
  rw [truncExp_def, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [hk]
  · simp

/-- Step recurrence for `AnalyticNumberTheory.truncExp`: adding the degree-$(r + 1)$ term. -/
theorem truncExp_succ (r : ℕ) (z : ℂ) :
    truncExp (r + 1) z = truncExp r z + z ^ (r + 1) / ((r + 1).factorial : ℂ) := by
  simp [truncExp, Finset.sum_range_succ]

/-- Stirling-type factorial lower bound: $(n / e)^n \le n!$ for every $n \in \mathbb{N}$. -/
theorem div_exp_pow_le_factorial (n : ℕ) :
    ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  have hpow := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  have hexp : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by rw [← Real.exp_natCast_mul]; simp
  rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) n)]
  rw [hexp, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))] at hpow; linarith

private lemma real_exp_sub_sum_le_div_factorial_mul_exp (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp t - ∑ m ∈ Finset.range n, t ^ m / (m.factorial : ℝ) ≤
      t ^ n / (n.factorial : ℝ) * Real.exp t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    let g : ℕ → ℝ → ℝ := fun k u ↦ Real.exp u - ∑ m ∈ Finset.range k, u ^ m / (m.factorial : ℝ)
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (g (n + 1)) (g n u) u := fun u _ ↦ by
      have hterm : ∀ m ∈ Finset.range (n + 1), HasDerivAt (fun v : ℝ ↦ v ^ m / (m.factorial : ℝ))
          (if m = 0 then 0 else u ^ (m - 1) / ((m - 1).factorial : ℝ)) u := fun m _ ↦ by
        cases m with
        | zero => simp [hasDerivAt_const]
        | succ k =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          convert (hasDerivAt_pow (k + 1) u).div_const (((k + 1).factorial : ℕ) : ℝ) using 1
          rw [Nat.factorial_succ]; push_cast
          field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
      exact (Real.hasDerivAt_exp u).sub <| by
        convert HasDerivAt.fun_sum hterm using 1; rw [Finset.sum_range_succ']; simp
    have hcont : Continuous (g n) := by dsimp [g]; fun_prop
    have hftc :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t)
    have hg0 : g (n + 1) 0 = 0 := by
      dsimp [g]; rw [Finset.sum_range_succ', Finset.sum_eq_zero] <;> simp
    rw [hg0, sub_zero] at hftc; change g (n + 1) t ≤ _; rw [← hftc]
    refine (intervalIntegral.integral_mono_on ht (hcont.intervalIntegrable 0 t)
      ((by fun_prop : Continuous fun u : ℝ ↦
        u ^ n / (n.factorial : ℝ) * Real.exp t).intervalIntegrable 0 t)
      fun u hu ↦ (ih hu.1).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu.2)
        (div_nonneg (pow_nonneg hu.1 n) (Nat.cast_nonneg _)))).trans_eq ?_
    rw [intervalIntegral.integral_mul_const, show (fun u : ℝ ↦ u ^ n / (n.factorial : ℝ)) =
        fun u ↦ (n.factorial : ℝ)⁻¹ * u ^ n by ext u; rw [div_eq_inv_mul],
      intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero,
      Nat.factorial_succ]
    push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

/-- Remainder bound for `AnalyticNumberTheory.truncExp`:
`‖Complex.exp z - truncExp r z‖ ≤ ‖z‖ ^ (r + 1) / ((r + 1).factorial : ℝ) * Real.exp ‖z‖`. -/
theorem norm_exp_sub_truncExp_le (r : ℕ) (z : ℂ) :
    ‖Complex.exp z - truncExp r z‖ ≤
      ‖z‖ ^ (r + 1) / ((r + 1).factorial : ℝ) * Real.exp ‖z‖ := by
  rw [truncExp_def]
  exact (Complex.norm_exp_sub_sum_le_exp_norm_sub_sum z (r + 1)).trans
    (real_exp_sub_sum_le_div_factorial_mul_exp (r + 1) (norm_nonneg z))

private lemma exp_five_fourth_le_four : Real.exp (5 / 4 : ℝ) ≤ 4 := by
  have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hpow : (Real.exp (5 / 4 : ℝ)) ^ 4 < (4 : ℝ) ^ 4 := by
    rw [show (Real.exp (5 / 4 : ℝ)) ^ 4 = Real.exp 5 by rw [← Real.exp_natCast_mul]; norm_num,
      show Real.exp (5 : ℝ) = (Real.exp 1) ^ 5 by rw [← Real.exp_natCast_mul]; norm_num]
    exact (pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
  exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num)).mp hpow.le

/-- Exponential-error decay for `AnalyticNumberTheory.truncExp` when `1 ≤ r` and `‖z‖ ≤ r / 8`:
`‖Complex.exp z - truncExp r z‖ ≤ (1 / 2) ^ (r + 1) * Real.exp z.re`. -/
theorem norm_exp_sub_truncExp_le_half_pow {r : ℕ} {z : ℂ} (hr : 1 ≤ r)
    (hz : ‖z‖ ≤ (r : ℝ) / 8) :
    ‖Complex.exp z - truncExp r z‖ ≤ (1 / 2 : ℝ) ^ (r + 1) * Real.exp z.re := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hre : -z.re ≤ ‖z‖ := (neg_le_abs z.re).trans (Complex.abs_re_le_norm z)
  have hexp_diff : Real.exp ‖z‖ ≤ Real.exp ((r : ℝ) / 4) * Real.exp z.re := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hdiv_fac : ‖z‖ ^ (r + 1) / ((r + 1).factorial : ℝ) ≤
      (1 / 8 : ℝ) ^ (r + 1) * (Real.exp 1) ^ (r + 1) := by
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz _)
      (by positivity)).trans ((div_le_div_of_nonneg_left (by positivity) (by positivity)
        (div_exp_pow_le_factorial (r + 1))).trans ?_)
    rw [div_pow (r : ℝ) 8, div_pow ((r + 1 : ℕ) : ℝ) (Real.exp 1), div_div_eq_mul_div,
      div_le_iff₀ (by positivity)]
    have hrat : (r : ℝ) ^ (r + 1) ≤ ((r + 1 : ℕ) : ℝ) ^ (r + 1) :=
      pow_le_pow_left₀ (Nat.cast_nonneg r) (by push_cast; linarith) (r + 1)
    rw [show (r : ℝ) ^ (r + 1) / 8 ^ (r + 1) * (Real.exp 1) ^ (r + 1) =
        (r : ℝ) ^ (r + 1) * ((1 / 8 : ℝ) ^ (r + 1) * (Real.exp 1) ^ (r + 1)) by
      rw [one_div, inv_pow]; ring]
    exact (mul_le_mul_of_nonneg_right hrat (by positivity)).trans_eq (by ring)
  have hexp_mul : (Real.exp 1) ^ (r + 1) * Real.exp ((r : ℝ) / 4) ≤ 4 ^ (r + 1) := by
    rw [show (Real.exp 1) ^ (r + 1) * Real.exp ((r : ℝ) / 4) =
        Real.exp (((r + 1 : ℕ) : ℝ) + (r : ℝ) / 4) by
      rw [← Real.exp_natCast_mul, mul_one, ← Real.exp_add]]
    refine (Real.exp_le_exp.mpr (by rw [Nat.cast_add, Nat.cast_one]; linarith :
      ((r + 1 : ℕ) : ℝ) + (r : ℝ) / 4 ≤ ((r + 1 : ℕ) : ℝ) * (5 / 4))).trans ?_
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le exp_five_fourth_le_four (r + 1)
  calc ‖Complex.exp z - truncExp r z‖
      ≤ ‖z‖ ^ (r + 1) / ((r + 1).factorial : ℝ) * Real.exp ‖z‖ := norm_exp_sub_truncExp_le r z
    _ ≤ ((1 / 8 : ℝ) ^ (r + 1) * (Real.exp 1) ^ (r + 1)) *
          (Real.exp ((r : ℝ) / 4) * Real.exp z.re) := by gcongr
    _ = (1 / 8 : ℝ) ^ (r + 1) * ((Real.exp 1) ^ (r + 1) * Real.exp ((r : ℝ) / 4)) *
          Real.exp z.re := by ring
    _ ≤ (1 / 8 : ℝ) ^ (r + 1) * 4 ^ (r + 1) * Real.exp z.re := by gcongr
    _ = (1 / 2 : ℝ) ^ (r + 1) * Real.exp z.re := by rw [← mul_pow]; norm_num

/-- Squared-modulus comparison for `AnalyticNumberTheory.truncExp`: when `1 ≤ r` and
`‖z‖ ≤ r / 8`, `Real.exp (2 * z.re) ≤ (1 + 4 * (1 / 2) ^ r) * ‖truncExp r z‖ ^ 2`. -/
theorem exp_two_re_le_mul_norm_sq_truncExp {r : ℕ} {z : ℂ} (hr : 1 ≤ r)
    (hz : ‖z‖ ≤ (r : ℝ) / 8) :
    Real.exp (2 * z.re) ≤ (1 + 4 * (1 / 2 : ℝ) ^ r) * ‖truncExp r z‖ ^ 2 := by
  let ε : ℝ := (1 / 2 : ℝ) ^ (r + 1)
  have hε_le : ε ≤ 1 / 4 := by
    simpa [ε] using (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by omega : 1 + 1 ≤ r + 1) : (1 / 2 : ℝ) ^ (r + 1) ≤ (1 / 2 : ℝ) ^ (1 + 1)).trans_eq
      (by norm_num)
  have herr := norm_exp_sub_truncExp_le_half_pow hr hz
  have hrev := norm_sub_norm_le (Complex.exp z) (truncExp r z); rw [Complex.norm_exp] at hrev
  have hlower : (1 - ε) * Real.exp z.re ≤ ‖truncExp r z‖ := by linarith
  have hsq : (1 - ε) ^ 2 * Real.exp (2 * z.re) ≤ ‖truncExp r z‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (mul_nonneg (by linarith) (Real.exp_pos _).le) hlower 2
    have hexp2 : (Real.exp z.re) ^ 2 = Real.exp (2 * z.re) := by rw [← Real.exp_natCast_mul]; simp
    simpa [mul_pow, hexp2] using h1
  have h4_eq : 4 * (1 / 2 : ℝ) ^ r = 8 * ε := by dsimp [ε]; rw [pow_succ]; ring
  have hpoly : 1 ≤ (1 + 8 * ε) * (1 - ε) ^ 2 := by nlinarith [sq_nonneg ε, show 0 ≤ ε by positivity]
  calc Real.exp (2 * z.re)
      ≤ (1 + 8 * ε) * (1 - ε) ^ 2 * Real.exp (2 * z.re) := by
        simpa using mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    _ = (1 + 4 * (1 / 2 : ℝ) ^ r) * ((1 - ε) ^ 2 * Real.exp (2 * z.re)) := by rw [h4_eq]; ring
    _ ≤ (1 + 4 * (1 / 2 : ℝ) ^ r) * ‖truncExp r z‖ ^ 2 := by gcongr

/-! ### Soundararajan's Prime Dirichlet Polynomial $2k$-th Moment and Markov Bound -/

/-- **Soundararajan's $2k$-th moment bound for prime Dirichlet polynomials**: for $T > 0$,
$x \ge 2$, and $x^k \le T$,
$$\frac{1}{T}\int_T^{2T}\left|\sum_{p \le x}\frac{c_p}{p^{1/2 + it}}\right|^{2k}\,dt
  \le (1 + 2\pi)\, k! \left(\sum_{p \le x} \frac{|c_p|^2}{p}\right)^k.$$ -/
theorem intervalIntegral_norm_sum_prime_div_sqrt_pow_two_mul_le
    {T x : ℝ} {k : ℕ} (hT : 0 < T) (hx : 2 ≤ x) (hxk : x ^ k ≤ T) (c : ℕ → ℂ) :
    (1 / T) * ∫ t in T..(2 * T),
        ‖∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
          c p / (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k) ≤
      (1 + 2 * Real.pi) * (k.factorial : ℝ) *
        (∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), ‖c p‖ ^ 2 / (p : ℝ)) ^ k := by
  let s := Nat.primesBelow (⌊x⌋₊ + 1)
  have hs : ∀ p ∈ s, p.Prime := fun p hp ↦ (Nat.mem_primesBelow.mp hp).2
  have hM : ∀ p ∈ s, p ≤ ⌊x⌋₊ := fun p hp ↦ Nat.lt_succ_iff.mp (Nat.mem_primesBelow.mp hp).1
  let c' : ℕ → ℂ := fun p ↦ c p / (p : ℂ) ^ (1 / 2 : ℂ)
  have hint_eq : (∫ t in T..(2 * T), ‖∑ p ∈ s,
      c p / (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k)) =
      ∫ t in T..(2 * T), ‖∑ p ∈ s, c' p * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ (2 * k) :=
    intervalIntegral.integral_congr fun t _ ↦ by
      congr 2; refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (hs p hp).ne_zero), div_mul_eq_div_div,
        div_eq_mul_inv, ← Complex.cpow_neg _ ((t : ℂ) * Complex.I), mul_comm (t : ℂ) Complex.I]
  have hmom := intervalIntegral_norm_sum_prime_cpow_pow_two_mul_le (q := k) hs hM
    (Nat.floor_pos.mpr (by linarith)) c' (by linarith : T ≤ 2 * T)
  have hsum_eq : ∑ p ∈ s, ‖c' p‖ ^ 2 = ∑ p ∈ s, ‖c p‖ ^ 2 / (p : ℝ) :=
    Finset.sum_congr rfl fun p hp ↦ by
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hs p hp).pos
      rw [norm_div, div_pow, Complex.norm_natCast_cpow_of_pos (hs p hp).pos,
        show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sq_sqrt hp_pos.le]
  have hfloor_pow : (⌊x⌋₊ : ℝ) ^ k ≤ T :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by linarith)) k).trans hxk
  have hfac_le : (2 * T - T) + 2 * Real.pi * (⌊x⌋₊ : ℝ) ^ k ≤ T * (1 + 2 * Real.pi) := by
    nlinarith [Real.pi_pos]
  rw [hint_eq]
  have hbound : ∫ t in T..(2 * T),
      ‖∑ p ∈ s, c' p * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ (2 * k) ≤
      T * (1 + 2 * Real.pi) * (k.factorial : ℝ) * (∑ p ∈ s, ‖c p‖ ^ 2 / (p : ℝ)) ^ k := by
    refine hmom.trans ?_; rw [hsum_eq]; gcongr
  exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq
    (by dsimp [s]; field_simp [hT.ne'])

/-- **Markov measure bound for prime Dirichlet polynomials**: for $T > 0$, $x \ge 2$,
$x^k \le T$, and $V > 0$, the measure of $\{t \in [T, 2T] : |\sum_{p \le x} c_p p^{-1/2-it}|
\ge V\}$ is at most $T(1 + 2\pi)\,k! (\sum_{p \le x} |c_p|^2 / p)^k / V^{2k}$. -/
theorem volume_norm_sum_prime_div_sqrt_ge_le
    {T x V : ℝ} {k : ℕ} (hT : 0 < T) (hx : 2 ≤ x) (hxk : x ^ k ≤ T) (hV : 0 < V)
    (c : ℕ → ℂ) :
    (MeasureTheory.volume {t ∈ Set.Icc T (2 * T) |
        V ≤ ‖∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
          c p / (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖}).toReal ≤
      T * (1 + 2 * Real.pi) * (k.factorial : ℝ) *
        (∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), ‖c p‖ ^ 2 / (p : ℝ)) ^ k / V ^ (2 * k) := by
  let s := Nat.primesBelow (⌊x⌋₊ + 1)
  let F : ℝ → ℝ := fun t ↦ ‖∑ p ∈ s, c p / (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖
  change (MeasureTheory.volume {t ∈ Set.Icc T (2 * T) | V ≤ F t}).toReal ≤ _
  by_cases hk : k = 0
  · subst hk
    have hmeas := ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (MeasureTheory.measure_mono fun _ (ht : _ ∈ {t ∈ Set.Icc T (2 * T) | V ≤ F t}) ↦ ht.1)
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at hmeas
    simp only [Nat.factorial_zero, Nat.cast_one, mul_one, pow_zero, mul_zero, div_one]
    nlinarith [Real.pi_pos]
  · have h2k : 0 < 2 * k := by omega
    have hs : ∀ p ∈ s, p.Prime := fun p hp ↦ (Nat.mem_primesBelow.mp hp).2
    have hF_cont : Continuous F := (continuous_finsetSum s fun p hp ↦
      Continuous.div continuous_const (Continuous.cpow continuous_const
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
        (fun _ ↦ Or.inl (by exact_mod_cast (hs p hp).pos)))
        (fun _ ↦ Complex.cpow_ne_zero_iff.mpr
          (Or.inl (Nat.cast_ne_zero.mpr (hs p hp).ne_zero)))).norm
    have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (μ := MeasureTheory.volume.restrict (Set.Icc T (2 * T)))
      (Filter.Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) _)
      (hF_cont.pow (2 * k)).continuousOn.integrableOn_Icc (V ^ (2 * k))
    have hmeas_eq : (MeasureTheory.volume.restrict (Set.Icc T (2 * T))).real
        {t : ℝ | V ^ (2 * k) ≤ F t ^ (2 * k)} =
        (MeasureTheory.volume {t ∈ Set.Icc T (2 * T) | V ≤ F t}).toReal := by
      rw [show {t : ℝ | V ^ (2 * k) ≤ F t ^ (2 * k)} = {t : ℝ | V ≤ F t} from
          Set.ext fun t ↦ pow_le_pow_iff_left₀ hV.le (norm_nonneg _) h2k.ne',
        MeasureTheory.measureReal_def, MeasureTheory.Measure.restrict_apply' measurableSet_Icc]
      congr 2; ext t; simp [and_comm]
    have hint_le : ∫ t in Set.Icc T (2 * T), F t ^ (2 * k) ≤
        T * (1 + 2 * Real.pi) * (k.factorial : ℝ) * (∑ p ∈ s, ‖c p‖ ^ 2 / (p : ℝ)) ^ k := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T)]
      have hmul := mul_le_mul_of_nonneg_left
        (intervalIntegral_norm_sum_prime_div_sqrt_pow_two_mul_le hT hx hxk c) hT.le
      rw [← mul_assoc, mul_one_div_cancel hT.ne', one_mul] at hmul; simpa [F, mul_assoc] using hmul
    rw [hmeas_eq] at hmarkov
    rw [le_div_iff₀ (pow_pos hV (2 * k)), mul_comm _ (V ^ (2 * k))]; exact hmarkov.trans hint_le

/-! ### Exact Weighted Abel Summation -/

/-- The weighted Chebyshev sum $\sum_{1 \le n \le x} (\log n)\,\Lambda(n)\,f(n) / n$. -/
noncomputable def weightedChebyshevSum (f : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
    (Real.log (n : ℝ) : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) * f n / (n : ℂ)

/-- Definitional equality for `AnalyticNumberTheory.weightedChebyshevSum`. -/
theorem weightedChebyshevSum_def (f : ℕ → ℂ) (x : ℝ) :
    weightedChebyshevSum f x =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (Real.log (n : ℝ) : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) * f n / (n : ℂ) := rfl

/-- With zero weights, `AnalyticNumberTheory.weightedChebyshevSum` vanishes. -/
@[simp, grind =]
theorem weightedChebyshevSum_zero_left (x : ℝ) : weightedChebyshevSum 0 x = 0 := by
  simp [weightedChebyshevSum]

/-- For $x < 2$, `AnalyticNumberTheory.weightedChebyshevSum f x = 0`. -/
theorem weightedChebyshevSum_of_lt_two {f : ℕ → ℂ} {x : ℝ} (hx : x < 2) :
    weightedChebyshevSum f x = 0 := by
  rw [weightedChebyshevSum_def]
  by_cases hx0 : 0 ≤ x
  · refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hn_lt : n < 2 := by
      by_contra h2; have h2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      linarith [(Nat.le_floor_iff hx0).mp (Finset.mem_Icc.mp hn).2]
    have hn_eq : n = 1 := by have := (Finset.mem_Icc.mp hn).1; omega
    subst hn_eq; simp
  · rw [Nat.floor_of_nonpos (le_of_not_ge hx0)]; simp

/-- Step recurrence for `AnalyticNumberTheory.weightedChebyshevSum` at natural-number thresholds. -/
theorem weightedChebyshevSum_succ (f : ℕ → ℂ) (n : ℕ) :
    weightedChebyshevSum f ((n + 1 : ℕ) : ℝ) =
      weightedChebyshevSum f (n : ℝ) +
        (Real.log ((n + 1 : ℕ) : ℝ) : ℂ) * (ArithmeticFunction.vonMangoldt (n + 1) : ℂ) *
          f (n + 1) / ((n + 1 : ℕ) : ℂ) := by
  rw [weightedChebyshevSum_def, weightedChebyshevSum_def, Nat.floor_natCast, Nat.floor_natCast,
    show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), add_comm]

private lemma sum_Ioc_sub_mul_eq {α : Type*} [CommRing α] (S g : ℕ → α) {N M : ℕ} (hNM : N ≤ M) :
    ∑ n ∈ Finset.Ioc N M, (S n - S (n - 1)) * g n =
      S M * g M - S N * g N + ∑ n ∈ Finset.Ico N M, S n * (g n - g (n + 1)) := by
  induction M, hNM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ioc_succ_top hk, Finset.sum_Ico_succ_top hk, ih, Nat.add_sub_cancel]; ring

private lemma sum_Ico_telescoping {N M : ℕ} (hNM : N ≤ M) (h : ℕ → ℝ) :
    ∑ n ∈ Finset.Ico N M, (h n - h (n + 1)) = h N - h M := by
  induction M, hNM using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; ring

private lemma sum_Ico_inv_sq_le_two_thirds {N M : ℕ} (hN : 2 ≤ N) (hNM : N ≤ M) :
    ∑ n ∈ Finset.Ico N M, 1 / (n : ℝ) ^ 2 ≤ 2 / 3 := by
  have hstep : ∀ n ∈ Finset.Ico N M,
      1 / (n : ℝ) ^ 2 ≤ 1 / ((n : ℝ) - 1 / 2) - 1 / ((n : ℝ) + 1 / 2) := fun n hn ↦ by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hN (Finset.mem_Ico.mp hn).1
    rw [div_sub_div _ _ (by linarith) (by linarith),
      div_le_div_iff₀ (by positivity) (mul_pos (by linarith) (by linarith))]; nlinarith
  refine (Finset.sum_le_sum hstep).trans ?_
  have hcast : ∀ n : ℕ, 1 / (((n + 1 : ℕ) : ℝ) - 1 / 2) = 1 / ((n : ℝ) + 1 / 2) := fun n ↦ by
    push_cast; ring_nf
  simp_rw [← hcast, sum_Ico_telescoping hNM fun n ↦ 1 / ((n : ℝ) - 1 / 2)]
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_trans hN hNM
  have hA : 1 / ((N : ℝ) - 1 / 2) ≤ 2 / 3 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  linarith [div_nonneg zero_le_one (by linarith : 0 ≤ (M : ℝ) - 1 / 2)]

private lemma log_sub_log_floor_le_half {z : ℝ} (hz : 2 ≤ z) :
    Real.log z - Real.log (⌊z⌋₊ : ℝ) ≤ 1 / 2 := by
  have hN2 : (2 : ℝ) ≤ (⌊z⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by exact_mod_cast hz)
  have hz_lt : z < ((⌊z⌋₊ : ℝ) + 1) := Nat.lt_floor_add_one z
  rw [← Real.log_div (by linarith) (by linarith)]
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]; linarith

private lemma inv_log_floor_sub_inv_log_le {z : ℝ} (hz : 2 ≤ z) :
    0 ≤ 1 / Real.log (⌊z⌋₊ : ℝ) - 1 / Real.log z ∧
      1 / Real.log (⌊z⌋₊ : ℝ) - 1 / Real.log z ≤ 1 / (2 * (Real.log (⌊z⌋₊ : ℝ)) ^ 2) := by
  have hN2 : (2 : ℝ) ≤ (⌊z⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by exact_mod_cast hz)
  have hlogN : 0 < Real.log (⌊z⌋₊ : ℝ) := Real.log_pos (by linarith)
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  have hlog_le : Real.log (⌊z⌋₊ : ℝ) ≤ Real.log z :=
    Real.log_le_log (by linarith) (Nat.floor_le (by linarith))
  refine ⟨sub_nonneg.mpr (one_div_le_one_div_of_le hlogN hlog_le), ?_⟩
  rw [div_sub_div _ _ hlogN.ne' hlogz.ne', one_mul, mul_one,
    div_le_div_iff₀ (mul_pos hlogN hlogz) (by positivity)]
  have hmul := mul_le_mul_of_nonneg_right (log_sub_log_floor_le_half hz)
    (by positivity : 0 ≤ 2 * (Real.log (⌊z⌋₊ : ℝ)) ^ 2)
  have hsq : (Real.log (⌊z⌋₊ : ℝ)) ^ 2 ≤ Real.log (⌊z⌋₊ : ℝ) * Real.log z := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hlog_le hlogN.le
  linarith

private lemma abel_alg_id_one {A B : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) :
    A ^ 2 * (1 / A ^ 3 - 1 / B ^ 3) - 3 * (1 / A - 1 / B) =
      -((B - A) ^ 2 * (A + 2 * B) / (A * B ^ 3)) := by
  rw [div_sub_div _ _ (pow_ne_zero 3 hA) (pow_ne_zero 3 hB), div_sub_div _ _ hA hB]
  field_simp; ring

private lemma abel_alg_id_two {A B : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) :
    (3 / 2 : ℝ) * (1 / A ^ 2 - 1 / B ^ 2) - A * (1 / A ^ 3 - 1 / B ^ 3) =
      (B - A) ^ 2 * (B + 2 * A) / (2 * A ^ 2 * B ^ 3) := by
  rw [div_sub_div _ _ (pow_ne_zero 2 hA) (pow_ne_zero 2 hB),
    div_sub_div _ _ (pow_ne_zero 3 hA) (pow_ne_zero 3 hB)]; field_simp; ring

private lemma sum_abel_main_diff_le {N M : ℕ} (hN : 2 ≤ N) (hNM : N ≤ M) :
    |(1 / 2 : ℝ) * (1 / Real.log (M : ℝ) - 1 / Real.log (N : ℝ) +
        ∑ n ∈ Finset.Ico N M, (Real.log (n : ℝ)) ^ 2 *
          (1 / (Real.log (n : ℝ)) ^ 3 - 1 / (Real.log ((n + 1 : ℕ) : ℝ)) ^ 3)) -
        (1 / Real.log (N : ℝ) - 1 / Real.log (M : ℝ))| ≤
      2 / (Real.log 2 * (Real.log (N : ℝ)) ^ 2) := by
  let L : ℕ → ℝ := fun k ↦ Real.log (k : ℝ)
  have hrewrite : (1 / 2 : ℝ) * (1 / L M - 1 / L N + ∑ n ∈ Finset.Ico N M,
        (L n) ^ 2 * (1 / (L n) ^ 3 - 1 / (L (n + 1)) ^ 3)) - (1 / L N - 1 / L M) =
      (1 / 2 : ℝ) * ∑ n ∈ Finset.Ico N M, ((L n) ^ 2 *
        (1 / (L n) ^ 3 - 1 / (L (n + 1)) ^ 3) - 3 * (1 / L n - 1 / L (n + 1))) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_Ico_telescoping hNM fun n ↦ 1 / L n]; ring
  have hlogN_pos : 0 < L N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hterm : ∀ n ∈ Finset.Ico N M,
      |(L n) ^ 2 * (1 / (L n) ^ 3 - 1 / (L (n + 1)) ^ 3) - 3 * (1 / L n - 1 / L (n + 1))| ≤
        (3 / (Real.log 2 * (L N) ^ 2)) * (1 / (n : ℝ) ^ 2) := fun n hn ↦ by
    have hnN : N ≤ n := (Finset.mem_Ico.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hA_pos : 0 < L n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hAB : L n ≤ L (n + 1) := Real.log_le_log hn_pos (by push_cast; linarith)
    have hB_pos : 0 < L (n + 1) := lt_of_lt_of_le hA_pos hAB
    have hdiff : L (n + 1) - L n ≤ 1 / (n : ℝ) := by
      dsimp [L]; rw [← Real.log_div (by positivity) hn_pos.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos (by positivity) hn_pos)).trans ?_
      rw [sub_le_iff_le_add, div_le_iff₀ hn_pos, add_mul, one_div_mul_cancel hn_pos.ne', one_mul]
      push_cast; linarith
    have hden : Real.log 2 * (L N) ^ 2 ≤ L n * (L (n + 1)) ^ 2 :=
      mul_le_mul (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n)))
        (pow_le_pow_left₀ hlogN_pos.le ((Real.log_le_log (by exact_mod_cast (by omega : 0 < N))
          (by exact_mod_cast hnN)).trans hAB) 2) (sq_nonneg _) hA_pos.le
    rw [abel_alg_id_one hA_pos.ne' hB_pos.ne', abs_neg, abs_of_nonneg (by positivity)]
    calc (L (n + 1) - L n) ^ 2 * (L n + 2 * L (n + 1)) / (L n * L (n + 1) ^ 3)
        ≤ (1 / (n : ℝ)) ^ 2 * (3 * L (n + 1)) / (L n * L (n + 1) ^ 3) := by gcongr; linarith
      _ = 3 * (1 / (n : ℝ) ^ 2) / (L n * L (n + 1) ^ 2) := by
          field_simp [hn_pos.ne', hA_pos.ne', hB_pos.ne']
      _ ≤ (3 / (Real.log 2 * (L N) ^ 2)) * (1 / (n : ℝ) ^ 2) := by
          rw [div_eq_mul_inv, mul_assoc, mul_comm (1 / (n : ℝ) ^ 2), ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden) (by positivity)
  change |(1 / 2 : ℝ) * (1 / L M - 1 / L N + ∑ n ∈ Finset.Ico N M,
      (L n) ^ 2 * (1 / (L n) ^ 3 - 1 / (L (n + 1)) ^ 3)) - (1 / L N - 1 / L M)| ≤
    2 / (Real.log 2 * (L N) ^ 2)
  rw [hrewrite, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc (1 / 2 : ℝ) * |∑ n ∈ Finset.Ico N M, _|
      ≤ (1 / 2 : ℝ) * ((3 / (Real.log 2 * (L N) ^ 2)) * ∑ n ∈ Finset.Ico N M, 1 / (n : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ((3 / (Real.log 2 * (L N) ^ 2)) * (2 / 3)) := by
        gcongr; exact sum_Ico_inv_sq_le_two_thirds hN hNM
    _ ≤ 2 / (Real.log 2 * (L N) ^ 2) := by
        rw [show (1 / 2 : ℝ) * ((3 / (Real.log 2 * (L N) ^ 2)) * (2 / 3)) =
          1 / (Real.log 2 * (L N) ^ 2) by ring]; gcongr; norm_num

private lemma sum_abel_error_le {N M : ℕ} {C : ℝ} {E : ℕ → ℂ} (hN : 2 ≤ N) (hNM : N ≤ M)
    (hC : 0 ≤ C) (hE_bound : ∀ n : ℕ, N ≤ n → n ≤ M → ‖E n‖ ≤ C * Real.log (n : ℝ)) :
    ‖E M * ((1 / (Real.log (M : ℝ)) ^ 3 : ℝ) : ℂ) -
        E N * ((1 / (Real.log (N : ℝ)) ^ 3 : ℝ) : ℂ) +
        ∑ n ∈ Finset.Ico N M, E n * (((1 / (Real.log (n : ℝ)) ^ 3 : ℝ) : ℂ) -
          ((1 / (Real.log ((n + 1 : ℕ) : ℝ)) ^ 3 : ℝ) : ℂ))‖ ≤
      (7 / 2 : ℝ) * C / (Real.log (N : ℝ)) ^ 2 := by
  let L : ℕ → ℝ := fun k ↦ Real.log (k : ℝ)
  have hlogN_pos : 0 < L N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hbd : ∀ k : ℕ, N ≤ k → k ≤ M →
      ‖E k * ((1 / (L k) ^ 3 : ℝ) : ℂ)‖ ≤ C / (L N) ^ 2 := fun k hkN hkM ↦ by
    have hlogk : 0 < L k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc ‖E k‖ * (1 / (L k) ^ 3) ≤ (C * L k) * (1 / (L k) ^ 3) :=
          mul_le_mul_of_nonneg_right (hE_bound k hkN hkM) (by positivity)
      _ = C / (L k) ^ 2 := by field_simp [hlogk.ne']
      _ ≤ C / (L N) ^ 2 := div_le_div_of_nonneg_left hC (sq_pos_of_pos hlogN_pos)
          (pow_le_pow_left₀ hlogN_pos.le (Real.log_le_log (by positivity) (Nat.cast_le.mpr hkN)) 2)
  have hEsum : ‖∑ n ∈ Finset.Ico N M,
      E n * (((1 / (L n) ^ 3 : ℝ) : ℂ) - ((1 / (L (n + 1)) ^ 3 : ℝ) : ℂ))‖ ≤
      (3 / 2 : ℝ) * C / (L N) ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ n ∈ Finset.Ico N M,
        ‖E n * (((1 / (L n) ^ 3 : ℝ) : ℂ) - ((1 / (L (n + 1)) ^ 3 : ℝ) : ℂ))‖ ≤
          (3 / 2 : ℝ) * C * (1 / (L n) ^ 2 - 1 / (L (n + 1)) ^ 2) := fun n hn ↦ by
      have hn_mem := Finset.mem_Ico.mp hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hA_pos : 0 < L n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hAB : L n ≤ L (n + 1) := Real.log_le_log hn_pos (by push_cast; linarith)
      have hB_pos : 0 < L (n + 1) := lt_of_lt_of_le hA_pos hAB
      have hgn_nn : 0 ≤ 1 / (L n) ^ 3 - 1 / (L (n + 1)) ^ 3 :=
        sub_nonneg.mpr
          (one_div_le_one_div_of_le (pow_pos hA_pos 3) (pow_le_pow_left₀ hA_pos.le hAB 3))
      have halg : L n * (1 / (L n) ^ 3 - 1 / (L (n + 1)) ^ 3) ≤
          (3 / 2 : ℝ) * (1 / (L n) ^ 2 - 1 / (L (n + 1)) ^ 2) := by
        rw [← sub_nonneg, abel_alg_id_two hA_pos.ne' hB_pos.ne']
        exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity)
      rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hgn_nn]
      calc ‖E n‖ * (1 / (L n) ^ 3 - 1 / (L (n + 1)) ^ 3)
          ≤ C * (L n * (1 / (L n) ^ 3 - 1 / (L (n + 1)) ^ 3)) := by
            linarith [mul_le_mul_of_nonneg_right (hE_bound n hn_mem.1 hn_mem.2.le) hgn_nn]
        _ ≤ (3 / 2 : ℝ) * C * (1 / (L n) ^ 2 - 1 / (L (n + 1)) ^ 2) :=
            (mul_le_mul_of_nonneg_left halg hC).trans_eq (by ring)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum, sum_Ico_telescoping hNM fun n ↦ 1 / (L n) ^ 2]
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)).trans_eq
      (by ring)
  calc ‖E M * ((1 / (L M) ^ 3 : ℝ) : ℂ) - E N * ((1 / (L N) ^ 3 : ℝ) : ℂ) +
        ∑ n ∈ Finset.Ico N M,
          E n * (((1 / (L n) ^ 3 : ℝ) : ℂ) - ((1 / (L (n + 1)) ^ 3 : ℝ) : ℂ))‖
      ≤ ‖E M * _‖ + ‖E N * _‖ + ‖∑ n ∈ Finset.Ico N M, _‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ C / (L N) ^ 2 + C / (L N) ^ 2 + (3 / 2 : ℝ) * C / (L N) ^ 2 :=
        add_le_add (add_le_add (hbd M hNM le_rfl) (hbd N le_rfl hNM)) hEsum
    _ = (7 / 2 : ℝ) * C / (L N) ^ 2 := by ring

/-- **Weighted Abel summation from a Liu–Ye Chebyshev asymptotic**: if
$\left|\sum_{1 \le k \le n} (\log k)\Lambda(k) f(k) / k - \frac{\delta}{2}(\log n)^2\right|
\le C\log n$ for all integers $n \in [\lfloor x \rfloor_+, \lfloor y \rfloor_+]$ with
$2 \le x \le y$ and $C \ge 0$, then
$$\left|\sum_{x < n \le y} \frac{\Lambda(n)\,f(n)}{n\,(\log n)^2}
  - \delta\left(\frac{1}{\log x} - \frac{1}{\log y}\right)\right|
  \le \frac{12\,C + 12\,\|\delta\|}{(\log x)^2}.$$ -/
theorem norm_sum_vonMangoldt_div_mul_log_sq_sub_le {f : ℕ → ℂ} {δ : ℂ} {C x y : ℝ}
    (hC : 0 ≤ C) (hx : 2 ≤ x) (hxy : x ≤ y)
    (hasymp : ∀ n : ℕ, ⌊x⌋₊ ≤ n → n ≤ ⌊y⌋₊ →
      ‖weightedChebyshevSum f (n : ℝ) - (δ / 2) * ((Real.log (n : ℝ)) ^ 2 : ℂ)‖ ≤
        C * Real.log (n : ℝ)) :
    ‖(∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊,
        (ArithmeticFunction.vonMangoldt n : ℂ) * f n /
          ((n : ℂ) * ((Real.log (n : ℝ)) ^ 2 : ℂ))) -
        δ * ((1 / Real.log x - 1 / Real.log y : ℝ) : ℂ)‖ ≤
      (12 * C + 12 * ‖δ‖) / (Real.log x) ^ 2 := by
  let N := ⌊x⌋₊; let M := ⌊y⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hNM : N ≤ M := Nat.floor_mono hxy
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  let S : ℕ → ℂ := fun n ↦ weightedChebyshevSum f (n : ℝ)
  let g : ℕ → ℝ := fun n ↦ 1 / (Real.log (n : ℝ)) ^ 3
  let gC : ℕ → ℂ := fun n ↦ (g n : ℂ)
  let E : ℕ → ℂ := fun n ↦ S n - (δ / 2) * ((Real.log (n : ℝ)) ^ 2 : ℂ)
  have hsum_eq : (∑ n ∈ Finset.Ioc N M, (ArithmeticFunction.vonMangoldt n : ℂ) * f n /
        ((n : ℂ) * ((Real.log (n : ℝ)) ^ 2 : ℂ))) =
      ∑ n ∈ Finset.Ioc N M, (S n - S (n - 1)) * gC n :=
    Finset.sum_congr rfl fun n hn ↦ by
      have hn_gt : N < n := (Finset.mem_Ioc.mp hn).1
      have hstep := weightedChebyshevSum_succ f (n - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hstep
      rw [show S n - S (n - 1) = (Real.log (n : ℝ) : ℂ) *
          (ArithmeticFunction.vonMangoldt n : ℂ) * f n / (n : ℂ) by dsimp [S]; rw [hstep]; ring]
      dsimp [gC, g]; push_cast
      field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0),
        Complex.ofReal_ne_zero.mpr (Real.log_pos (Nat.one_lt_cast.mpr (by omega : 1 < n))).ne']
  rw [hsum_eq, sum_Ioc_sub_mul_eq S gC hNM]
  let d₁ : ℝ := (1 / 2 : ℝ) * (1 / Real.log (M : ℝ) - 1 / Real.log (N : ℝ) +
      ∑ n ∈ Finset.Ico N M, (Real.log (n : ℝ)) ^ 2 * (g n - g (n + 1))) -
    (1 / Real.log (N : ℝ) - 1 / Real.log (M : ℝ))
  let d₂ : ℝ := (1 / Real.log (N : ℝ) - 1 / Real.log (M : ℝ)) - (1 / Real.log x - 1 / Real.log y)
  let mainDiff : ℝ := d₁ + d₂
  have hsplit_eq : S M * gC M - S N * gC N + ∑ n ∈ Finset.Ico N M, S n * (gC n - gC (n + 1)) -
        δ * ((1 / Real.log x - 1 / Real.log y : ℝ) : ℂ) =
      δ * (mainDiff : ℂ) +
        (E M * gC M - E N * gC N + ∑ n ∈ Finset.Ico N M, E n * (gC n - gC (n + 1))) := by
    have hS_eq : ∀ n : ℕ, S n = (δ / 2) * ((Real.log (n : ℝ)) ^ 2 : ℂ) + E n := fun n ↦ by
      dsimp [E]; ring
    have hmain_k : ∀ k : ℕ, 1 < k → (δ / 2) * ((Real.log (k : ℝ)) ^ 2 : ℂ) * gC k =
        δ * ((1 / 2 : ℝ) * (1 / Real.log (k : ℝ)) : ℝ) := fun k hk ↦ by
      dsimp [gC, g]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr (Real.log_pos (Nat.one_lt_cast.mpr hk)).ne']
    have hsum_main : (∑ n ∈ Finset.Ico N M,
          (δ / 2) * ((Real.log (n : ℝ)) ^ 2 : ℂ) * (gC n - gC (n + 1))) =
        δ * ((1 / 2 : ℝ) * ∑ n ∈ Finset.Ico N M,
          (Real.log (n : ℝ)) ^ 2 * (g n - g (n + 1)) : ℝ) := by
      simp_rw [show ∀ n : ℕ, (δ / 2) * ((Real.log (n : ℝ)) ^ 2 : ℂ) * (gC n - gC (n + 1)) =
          (δ / 2) * (((Real.log (n : ℝ)) ^ 2 * (g n - g (n + 1)) : ℝ) : ℂ) from fun n ↦ by
        dsimp [gC]; push_cast; ring, ← Finset.mul_sum, ← Complex.ofReal_sum]; push_cast; ring
    simp_rw [hS_eq, add_mul, Finset.sum_add_distrib]
    rw [hmain_k M (by omega), hmain_k N (by omega), hsum_main]
    dsimp [mainDiff, d₁, d₂]; push_cast; ring
  have hmainDiff_bound : |mainDiff| ≤ (2 / Real.log 2 + 1 / 2) / (Real.log (N : ℝ)) ^ 2 := by
    have hx_diff := inv_log_floor_sub_inv_log_le hx
    have hy_diff := inv_log_floor_sub_inv_log_le (le_trans hx hxy)
    have hd₂ : |d₂| ≤ 1 / (2 * (Real.log (N : ℝ)) ^ 2) := by
      rw [show d₂ = (1 / Real.log (N : ℝ) - 1 / Real.log x) -
          (1 / Real.log (M : ℝ) - 1 / Real.log y) by dsimp [d₂]; ring, abs_le]
      have hM_le_N := one_div_le_one_div_of_le (by positivity : 0 < 2 * (Real.log (N : ℝ)) ^ 2)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogN_pos.le (Real.log_le_log
          (by exact_mod_cast (by omega : 0 < N)) (Nat.cast_le.mpr hNM)) 2) (by norm_num))
      exact ⟨by linarith [hy_diff.2], by linarith [hx_diff.2, hy_diff.1]⟩
    calc |mainDiff| ≤ |d₁| + |d₂| := abs_add_le d₁ d₂
      _ ≤ 2 / (Real.log 2 * (Real.log (N : ℝ)) ^ 2) + 1 / (2 * (Real.log (N : ℝ)) ^ 2) :=
          add_le_add (sum_abel_main_diff_le hN2 hNM) hd₂
      _ = (2 / Real.log 2 + 1 / 2) / (Real.log (N : ℝ)) ^ 2 := by ring
  have hlogx_bound : 1 / (Real.log (N : ℝ)) ^ 2 ≤ (49 / 16 : ℝ) / (Real.log x) ^ 2 := by
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hsq := pow_le_pow_left₀ hlogx_pos.le (by
      linarith [log_sub_log_floor_le_half hx, Real.log_two_gt_d9,
        Real.log_le_log (by norm_num) (by exact_mod_cast hN2 : (2 : ℝ) ≤ (N : ℝ))] :
      Real.log x ≤ (7 / 4 : ℝ) * Real.log (N : ℝ)) 2
    rw [div_le_div_iff₀ (sq_pos_of_pos hlogN_pos) (sq_pos_of_pos hlogx_pos)]
    linarith [show ((7 / 4 : ℝ) * Real.log (N : ℝ)) ^ 2 =
      (49 / 16 : ℝ) * (Real.log (N : ℝ)) ^ 2 by ring]
  have hnorm_E := sum_abel_error_le hN2 hNM hC hasymp
  have hnorm_main : ‖δ * (mainDiff : ℂ)‖ ≤
      ‖δ‖ * ((2 / Real.log 2 + 1 / 2) / (Real.log (N : ℝ)) ^ 2) := by
    simpa [Real.norm_eq_abs] using mul_le_mul_of_nonneg_left hmainDiff_bound (norm_nonneg δ)
  have hk2_num : (2 / Real.log 2 + 1 / 2) * (49 / 16 : ℝ) ≤ 12 := by
    nlinarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)
      Real.log_two_gt_d9.le]
  rw [hsplit_eq]
  calc ‖δ * (mainDiff : ℂ) +
        (E M * gC M - E N * gC N + ∑ n ∈ Finset.Ico N M, E n * (gC n - gC (n + 1)))‖
      ≤ ((7 / 2 : ℝ) * C + (2 / Real.log 2 + 1 / 2) * ‖δ‖) * (1 / (Real.log (N : ℝ)) ^ 2) :=
        ((norm_add_le _ _).trans (add_le_add hnorm_main hnorm_E)).trans_eq (by ring)
    _ ≤ ((7 / 2 : ℝ) * C + (2 / Real.log 2 + 1 / 2) * ‖δ‖) *
          ((49 / 16 : ℝ) / (Real.log x) ^ 2) :=
        mul_le_mul_of_nonneg_left hlogx_bound (by positivity)
    _ ≤ (12 * C + 12 * ‖δ‖) / (Real.log x) ^ 2 := by
        rw [show ((7 / 2 : ℝ) * C + (2 / Real.log 2 + 1 / 2) * ‖δ‖) *
            ((49 / 16 : ℝ) / (Real.log x) ^ 2) = ((7 / 2 * (49 / 16)) * C +
            ((2 / Real.log 2 + 1 / 2) * (49 / 16)) * ‖δ‖) / (Real.log x) ^ 2 by ring]
        gcongr; norm_num

/-! ### Abstract Harper Dyadic Interval-Splitting Bound -/

/-- **Abstract Harper dyadic interval-splitting bound**: given scale-indexed partial sums
`P i j`, truncation degrees `r i ≥ 1`, thresholds `0 < ell i ≤ r i / 8`, and Chandee-type
exponential bounds `M ≤ K * exp(2 ∑_{i ≤ j} Re(P i j) + 2 B j)` for `j ≤ J` with
`‖P 0 j‖ ≤ ell 0`, `M` is bounded by the full truncated-exponential product at `J` plus the sum
over intermediate splitting levels `j < J`. -/
theorem harper_splitting_bound {J : ℕ} {P : ℕ → ℕ → ℂ} {ell : ℕ → ℝ} {r : ℕ → ℕ}
    {B : ℕ → ℝ} {M K : ℝ}
    (hell_pos : ∀ i ≤ J, 0 < ell i) (hr_pos : ∀ i ≤ J, 1 ≤ r i) (hK : 0 < K)
    (h_ell_le : ∀ i ≤ J, ell i ≤ (r i : ℝ) / 8)
    (h_chandee : ∀ j ≤ J,
      M ≤ K * Real.exp (2 * ∑ i ∈ Finset.range (j + 1), (P i j).re + 2 * B j))
    (h_not_excep : ∀ j ≤ J, ‖P 0 j‖ ≤ ell 0) :
    M ≤ K * (∏ i ∈ Finset.range (J + 1), (1 + 4 * (1 / 2 : ℝ) ^ r i)) * Real.exp (2 * B J) *
        (∏ i ∈ Finset.range (J + 1), ‖truncExp (r i) (P i J)‖ ^ 2) +
      K * ∑ j ∈ Finset.range J,
        (∏ i ∈ Finset.range (j + 1), (1 + 4 * (1 / 2 : ℝ) ^ r i)) * Real.exp (2 * B j) *
          (∑ l ∈ Finset.Icc (j + 1) J, (‖P (j + 1) l‖ / ell (j + 1)) ^ (2 * r j)) *
          (∏ i ∈ Finset.range (j + 1), ‖truncExp (r i) (P i j)‖ ^ 2) := by
  classical
  let W : ℕ → ℝ := fun j ↦ K * (∏ i ∈ Finset.range (j + 1), (1 + 4 * (1 / 2 : ℝ) ^ r i)) *
    Real.exp (2 * B j) * (∏ i ∈ Finset.range (j + 1), ‖truncExp (r i) (P i j)‖ ^ 2)
  have hprod_exp_le : ∀ j ≤ J, (∀ i ≤ j, ‖P i j‖ ≤ ell i) →
      K * Real.exp (2 * ∑ i ∈ Finset.range (j + 1), (P i j).re + 2 * B j) ≤ W j :=
    fun j hj hP_le ↦ by
      have hprod : Real.exp (2 * ∑ i ∈ Finset.range (j + 1), (P i j).re) ≤
          (∏ i ∈ Finset.range (j + 1), (1 + 4 * (1 / 2 : ℝ) ^ r i)) *
            (∏ i ∈ Finset.range (j + 1), ‖truncExp (r i) (P i j)‖ ^ 2) := by
        rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun i hi ↦ ?_
        have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact exp_two_re_le_mul_norm_sq_truncExp (hr_pos i (le_trans hij hj))
          ((hP_le i hij).trans (h_ell_le i (le_trans hij hj)))
      rw [Real.exp_add]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le)
        hK.le).trans_eq (by dsimp [W]; ring)
  have hterm1_nn : 0 ≤ W J := by dsimp [W]; positivity
  have hsum_nn : ∀ j ∈ Finset.range J,
      0 ≤ (∏ i ∈ Finset.range (j + 1), (1 + 4 * (1 / 2 : ℝ) ^ r i)) * Real.exp (2 * B j) *
        (∑ l ∈ Finset.Icc (j + 1) J, (‖P (j + 1) l‖ / ell (j + 1)) ^ (2 * r j)) *
        (∏ i ∈ Finset.range (j + 1), ‖truncExp (r i) (P i j)‖ ^ 2) := fun j hj ↦ by
    have := hell_pos (j + 1) (Finset.mem_range.mp hj); positivity
  let bad := (Finset.range (J + 1)).filter fun i ↦ ∃ l ∈ Finset.Icc i J, ell i < ‖P i l‖
  by_cases hbad : bad.Nonempty
  · set i₀ := bad.min' hbad with hi₀_eq
    have hi₀_flt := Finset.mem_filter.mp (hi₀_eq ▸ Finset.min'_mem bad hbad)
    have hi₀_le : i₀ ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀_flt.1)
    have hi₀_ne : i₀ ≠ 0 := fun h0 ↦ by
      rw [h0] at hi₀_flt; obtain ⟨l, hl, hgt⟩ := hi₀_flt.2
      exact (not_lt.mpr (h_not_excep l (Finset.mem_Icc.mp hl).2)) hgt
    obtain ⟨j, hj_eq⟩ := Nat.exists_eq_succ_of_ne_zero hi₀_ne
    have hj_lt : j < J := by omega
    have hP_le : ∀ i ≤ j, ‖P i j‖ ≤ ell i := fun i hij ↦ by
      by_contra hlt; push Not at hlt
      have hmin := Finset.min'_le bad i (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), ⟨j, Finset.mem_Icc.mpr ⟨hij, hj_lt.le⟩, hlt⟩⟩)
      change i₀ ≤ i at hmin; omega
    rw [hj_eq] at hi₀_flt hi₀_le; obtain ⟨l₀, hl₀_mem, hl₀_gt⟩ := hi₀_flt.2
    have hsum_ge : 1 ≤ ∑ l ∈ Finset.Icc (j + 1) J, (‖P (j + 1) l‖ / ell (j + 1)) ^ (2 * r j) :=
      (one_le_pow₀ ((one_lt_div (hell_pos (j + 1) hi₀_le)).mpr hl₀_gt).le).trans
        (Finset.single_le_sum (fun _ _ ↦ pow_nonneg (div_nonneg (norm_nonneg _)
          (hell_pos (j + 1) hi₀_le).le) _) hl₀_mem)
    have hterm_le : W j ≤ K * ((∏ i ∈ Finset.range (j + 1), (1 + 4 * (1 / 2 : ℝ) ^ r i)) *
        Real.exp (2 * B j) * (∑ l ∈ Finset.Icc (j + 1) J,
          (‖P (j + 1) l‖ / ell (j + 1)) ^ (2 * r j)) *
        (∏ i ∈ Finset.range (j + 1), ‖truncExp (r i) (P i j)‖ ^ 2)) := by
      rw [show W j = K * ((∏ i ∈ Finset.range (j + 1), (1 + 4 * (1 / 2 : ℝ) ^ r i)) *
          Real.exp (2 * B j) * 1 * (∏ i ∈ Finset.range (j + 1), ‖truncExp (r i) (P i j)‖ ^ 2)) by
        dsimp [W]; ring]
      gcongr
    have hM_le := (h_chandee j hj_lt.le).trans (hprod_exp_le j hj_lt.le hP_le)
    have hK_le := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum hsum_nn (Finset.mem_range.mpr hj_lt)) hK.le
    change M ≤ W J + _; linarith
  · have hP_le : ∀ i ≤ J, ‖P i J‖ ≤ ell i := fun i hi ↦ by
      by_contra hlt; push Not at hlt
      exact hbad ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi), ⟨J, Finset.mem_Icc.mpr ⟨hi, le_rfl⟩, hlt⟩⟩⟩
    have hM_le := (h_chandee J le_rfl).trans (hprod_exp_le J le_rfl hP_le)
    have hsum_total : 0 ≤ K * ∑ j ∈ Finset.range J, _ :=
      mul_nonneg hK.le (Finset.sum_nonneg hsum_nn)
    change M ≤ W J + _; linarith

/-! ### Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness: `truncExp 1 1 = 2`. -/
theorem truncExp_one_one : truncExp 1 1 = 2 := by rw [truncExp_succ, truncExp_zero_left]; norm_num

/-- Non-vacuity witness: concrete Stirling bound `(2 / e)^2 ≤ 2!`. -/
theorem div_exp_pow_le_factorial_two : ((2 : ℝ) / Real.exp 1) ^ 2 ≤ ((2 : ℕ).factorial : ℝ) :=
  div_exp_pow_le_factorial 2

/-- Non-vacuity witness: `weightedChebyshevSum (fun _ ↦ 1) 2 = (Real.log 2) ^ 2 / 2`. -/
theorem weightedChebyshevSum_one_two :
    weightedChebyshevSum (fun _ ↦ 1) 2 = ((Real.log 2) ^ 2 / 2 : ℂ) := by
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [weightedChebyshevSum_def, Nat.floor_ofNat, hIcc, Finset.sum_pair (by decide)]
  simp [ArithmeticFunction.vonMangoldt_apply_one,
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]; ring

/-- Non-vacuity witness: concrete `J = 1` instantiation of `harper_splitting_bound` exercising
an exceptional scale `‖P 1 1‖ = 2 > 1 = ell 1`. -/
theorem harper_splitting_bound_witness_one :
    (1 : ℝ) ≤
      (1 : ℝ) * (∏ _i ∈ Finset.range 2, (1 + 4 * (1 / 2 : ℝ) ^ (8 : ℕ))) * Real.exp 0 *
          (∏ i ∈ Finset.range 2, ‖truncExp 8 (if i = 0 then (0 : ℂ) else 2)‖ ^ 2) +
        (1 : ℝ) * ∑ j ∈ Finset.range 1,
          (∏ _i ∈ Finset.range (j + 1), (1 + 4 * (1 / 2 : ℝ) ^ (8 : ℕ))) * Real.exp 0 *
            (∑ l ∈ Finset.Icc (j + 1) 1,
              (‖if j + 1 = 1 ∧ l = 1 then (2 : ℂ) else 0‖ / 1) ^ (2 * 8)) *
            (∏ _i ∈ Finset.range (j + 1), ‖truncExp 8 (0 : ℂ)‖ ^ 2) := by
  simpa [Finset.prod_range_succ, Finset.sum_range_one] using
    harper_splitting_bound (J := 1) (P := fun i l ↦ if i = 1 ∧ l = 1 then (2 : ℂ) else 0)
      (ell := fun _ ↦ 1) (r := fun _ ↦ 8) (B := fun _ ↦ 0) (M := 1) (K := 1)
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) (by norm_num) (fun _ _ ↦ by norm_num)
      (fun j hj ↦ by rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
        simp [Finset.sum_range_succ]) (fun _ _ ↦ by simp)

end AnalyticNumberTheory

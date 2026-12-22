module

public import PaperLib.NumberTheory.Additive.FibonacciPartition.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Asymptotic Growth of the Fibonacci Partition Summatory Function

This module establishes the quantitative asymptotic theory for the Fibonacci sequence $(F_n)$ and
the Fibonacci partition summatory function $A(H) = \sum_{n=0}^{H} R(n)$:

* the Fibonacci partition growth exponent $\lambda = \log 2 / \log \varphi$, satisfying
  $1 < \lambda < 2$ and $\varphi^\lambda = 2$;
* explicit two-sided exponential and logarithmic bounds $\varphi^{n-2} \le F_n \le \varphi^{n-1}$
  and $(n - 2) \log \varphi \le \log F_n \le (n - 1) \log \varphi$ for all $n \ge 1$;
* the Chow--Slattery order of magnitude $\frac{1}{8} H^\lambda \le A(H) \le 2 H^\lambda$ for all
  $H \ge 1$, together with `Asymptotics.IsTheta` versions, positive-index summatory bounds, and
  an explicit upper bound for shifted Fibonacci sums $\sum_{t=1}^{H} R(F_k + t)$;
* the exponent comparison $\alpha \lambda < \lambda - 1 + \alpha$ for all $\alpha < 1$.

## Main declarations

* `PaperLib.Nat.fibPartitionExponent`, `PaperLib.Nat.fibPartitionExponent_def`,
  `PaperLib.Nat.one_lt_fibPartitionExponent`, `PaperLib.Nat.fibPartitionExponent_lt_two`,
  `PaperLib.Nat.fibPartitionExponent_pos`, `PaperLib.Nat.goldenRatio_rpow_fibPartitionExponent`,
  `PaperLib.Nat.goldenRatio_pow_rpow_fibPartitionExponent`,
  `PaperLib.Nat.goldenRatio_zpow_rpow_fibPartitionExponent`: the growth exponent
  $\lambda = \log 2 / \log \varphi$ and its basic power identities.
* `PaperLib.Nat.goldenRatio_pow_sub_two_le_fib`, `PaperLib.Nat.goldenRatio_zpow_sub_two_le_fib`,
  `PaperLib.Nat.fib_le_goldenRatio_pow_sub_one`, `PaperLib.Nat.fib_asymp_goldenRatio_pow`,
  `PaperLib.Nat.fib_isTheta_goldenRatio_pow`, `PaperLib.Nat.log_fib_ge`, `PaperLib.Nat.log_fib_le`,
  `PaperLib.Nat.log_fib_pos`, `PaperLib.Nat.log_fib_asymp_self`: two-sided exponential and
  logarithmic bounds for $F_n$.
* `PaperLib.Nat.fibPartitionSum_le_two_mul_rpow`,
  `PaperLib.Nat.one_eighth_mul_rpow_le_fibPartitionSum`, `PaperLib.Nat.fibPartitionSum_asymp_rpow`,
  `PaperLib.Nat.fibPartitionSum_isTheta_rpow`,
  `PaperLib.Nat.sum_Icc_one_fibPartition_le_two_mul_rpow`,
  `PaperLib.Nat.one_sixteenth_mul_rpow_le_sum_Icc_one_fibPartition`,
  `PaperLib.Nat.sum_Icc_one_fibPartition_fib_add_le_fibPartitionSum`,
  `PaperLib.Nat.sum_Icc_one_fibPartition_fib_add_le_eight_mul_rpow`: the Chow--Slattery two-sided
  power bounds for $A(H)$, positive-index summatory bounds, and shifted Fibonacci sum upper bounds.
* `PaperLib.Nat.mul_fibPartitionExponent_lt`: the exponent inequality
  $\alpha \lambda < \lambda - 1 + \alpha$ for $\alpha < 1$.

## References

* D. A. Klarner, *Partitions of $N$ into Distinct Fibonacci Numbers*, The Fibonacci Quarterly
  **6** (1968), no. 4, 235–244, `doi:10.1080/00150517.1968.12431215`.
* G. E. Andrews, *The Theory of Partitions*, Cambridge Mathematical Library, Cambridge University
  Press, 1984, `doi:10.1017/cbo9780511608650`.
* M. B. Nathanson, *Additive Number Theory*, Springer New York, 1996,
  `doi:10.1007/978-1-4757-3845-2`.
* T. Koshy, *Fibonacci and Lucas Numbers with Applications*, Wiley, 2001,
  `doi:10.1002/9781118033067`.
* G. Everest, A. van der Poorten, I. Shparlinski, and T. Ward, *Recurrence Sequences*, American
  Mathematical Society, 2003, `doi:10.1090/surv/104`.
* A. Knopfmacher, R. F. Tichy, S. Wagner, and V. Ziegler, *Graphs, partitions and Fibonacci
  numbers*, Discrete Applied Mathematics **155** (2007), no. 10, 1175–1187,
  `doi:10.1016/j.dam.2006.10.010`.
* Sam Chow, Owen Jones, *On short averages of the Fibonacci partition function*,
  arXiv:2610.39817 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Nat

open _root_.Nat Asymptotics Filter Real

/-! ### The Fibonacci partition growth exponent -/

/-- The Fibonacci partition growth exponent $\lambda = \log 2 / \log \varphi$. -/
noncomputable def fibPartitionExponent : ℝ :=
  Real.log 2 / Real.log Real.goldenRatio

theorem fibPartitionExponent_def :
    fibPartitionExponent = Real.log 2 / Real.log Real.goldenRatio := by
  rfl

private lemma log_goldenRatio_pos : 0 < Real.log Real.goldenRatio :=
  Real.log_pos Real.one_lt_goldenRatio

private lemma two_lt_goldenRatio_sq : (2 : ℝ) < Real.goldenRatio ^ 2 := by
  have hsqrt : (2 : ℝ) < √5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hphi : (3 / 2 : ℝ) < Real.goldenRatio := by
    rw [Real.goldenRatio]
    linarith
  rw [Real.goldenRatio_sq]
  linarith

/-- The Fibonacci partition growth exponent satisfies $1 < \lambda$. -/
theorem one_lt_fibPartitionExponent : 1 < fibPartitionExponent := by
  rw [fibPartitionExponent_def, one_lt_div log_goldenRatio_pos]
  exact Real.log_lt_log Real.goldenRatio_pos Real.goldenRatio_lt_two

/-- The Fibonacci partition growth exponent satisfies $\lambda < 2$. -/
theorem fibPartitionExponent_lt_two : fibPartitionExponent < 2 := by
  rw [fibPartitionExponent_def, div_lt_iff₀ log_goldenRatio_pos]
  have hlog : Real.log 2 < Real.log (Real.goldenRatio ^ 2) :=
    Real.log_lt_log two_pos two_lt_goldenRatio_sq
  rwa [Real.log_pow, Nat.cast_ofNat] at hlog

/-- The Fibonacci partition growth exponent is strictly positive. -/
theorem fibPartitionExponent_pos : 0 < fibPartitionExponent :=
  lt_trans zero_lt_one one_lt_fibPartitionExponent

/-- The defining power identity $\varphi^\lambda = 2$. -/
@[simp]
theorem goldenRatio_rpow_fibPartitionExponent :
    Real.goldenRatio ^ fibPartitionExponent = 2 := by
  rw [Real.rpow_def_of_pos Real.goldenRatio_pos, fibPartitionExponent_def]
  have hne : Real.log Real.goldenRatio ≠ 0 := ne_of_gt log_goldenRatio_pos
  rw [mul_div_cancel₀ _ hne, Real.exp_log two_pos]

/-- Raising $\varphi^n$ to the growth exponent $\lambda$ gives $2^n$. -/
theorem goldenRatio_pow_rpow_fibPartitionExponent (n : ℕ) :
    (Real.goldenRatio ^ n) ^ fibPartitionExponent = (2 : ℝ) ^ n := by
  rw [← Real.rpow_natCast Real.goldenRatio n, ← Real.rpow_mul Real.goldenRatio_pos.le,
    mul_comm, Real.rpow_mul Real.goldenRatio_pos.le, goldenRatio_rpow_fibPartitionExponent,
    Real.rpow_natCast]

/-- Raising $\varphi^n$ ($n \in \mathbb{Z}$) to the growth exponent $\lambda$ gives $2^n$. -/
theorem goldenRatio_zpow_rpow_fibPartitionExponent (n : ℤ) :
    (Real.goldenRatio ^ n) ^ fibPartitionExponent = (2 : ℝ) ^ n := by
  rw [← Real.rpow_intCast Real.goldenRatio n, ← Real.rpow_mul Real.goldenRatio_pos.le,
    mul_comm, Real.rpow_mul Real.goldenRatio_pos.le, goldenRatio_rpow_fibPartitionExponent,
    Real.rpow_intCast]

/-! ### Two-sided exponential and logarithmic bounds for Fibonacci numbers -/

/-- Lower exponential bound $\varphi^{n - 2} \le F_n$ for every $n \ge 2$. -/
theorem goldenRatio_pow_sub_two_le_fib {n : ℕ} (hn : 2 ≤ n) :
    Real.goldenRatio ^ (n - 2) ≤ (fib n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 => omega
    | 2 => simp
    | 3 =>
      have hfib : (fib 3 : ℝ) = 2 := by norm_num
      rw [hfib]
      simpa using Real.goldenRatio_lt_two.le
    | k + 4 =>
      have h1 : Real.goldenRatio ^ k ≤ (fib (k + 2) : ℝ) := by
        simpa using ih (k + 2) (by omega) (by omega)
      have h2 : Real.goldenRatio ^ (k + 1) ≤ (fib (k + 3) : ℝ) := by
        simpa using ih (k + 3) (by omega) (by omega)
      have hrec : (fib (k + 4) : ℝ) = (fib (k + 2) : ℝ) + (fib (k + 3) : ℝ) := by
        exact_mod_cast fib_add_two (n := k + 2)
      have hphi : Real.goldenRatio ^ (k + 2) =
          Real.goldenRatio ^ k + Real.goldenRatio ^ (k + 1) := by
        calc
          Real.goldenRatio ^ (k + 2) = Real.goldenRatio ^ k * Real.goldenRatio ^ 2 := pow_add _ _ _
          _ = Real.goldenRatio ^ k * (Real.goldenRatio + 1) := by rw [Real.goldenRatio_sq]
          _ = Real.goldenRatio ^ k + Real.goldenRatio ^ (k + 1) := by ring
      change Real.goldenRatio ^ (k + 2) ≤ (fib (k + 4) : ℝ)
      linarith

/-- Lower exponential bound $\varphi^{n - 2} \le F_n$ in integer exponents for every $n \ge 1$. -/
theorem goldenRatio_zpow_sub_two_le_fib {n : ℕ} (hn : 1 ≤ n) :
    Real.goldenRatio ^ ((n : ℤ) - 2) ≤ (fib n : ℝ) := by
  match n with
  | 0 => omega
  | 1 =>
    have hinv : Real.goldenRatio ^ (-1 : ℤ) ≤ 1 := by
      rw [zpow_neg_one]
      exact (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio).le
    simpa using hinv
  | k + 2 =>
    have h := goldenRatio_pow_sub_two_le_fib (n := k + 2) (by omega)
    have hexp : ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) := by omega
    rw [hexp, zpow_natCast]
    simpa using h

/-- Upper exponential bound $F_n \le \varphi^{n - 1}$ for every $n \ge 1$. -/
theorem fib_le_goldenRatio_pow_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (fib n : ℝ) ≤ Real.goldenRatio ^ (n - 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => simp
    | 2 =>
      simpa using Real.one_lt_goldenRatio.le
    | k + 3 =>
      have h1 : (fib (k + 1) : ℝ) ≤ Real.goldenRatio ^ k := by
        simpa using ih (k + 1) (by omega) (by omega)
      have h2 : (fib (k + 2) : ℝ) ≤ Real.goldenRatio ^ (k + 1) := by
        simpa using ih (k + 2) (by omega) (by omega)
      have hrec : (fib (k + 3) : ℝ) = (fib (k + 1) : ℝ) + (fib (k + 2) : ℝ) := by
        exact_mod_cast fib_add_two (n := k + 1)
      have hphi : Real.goldenRatio ^ (k + 2) =
          Real.goldenRatio ^ k + Real.goldenRatio ^ (k + 1) := by
        calc
          Real.goldenRatio ^ (k + 2) = Real.goldenRatio ^ k * Real.goldenRatio ^ 2 := pow_add _ _ _
          _ = Real.goldenRatio ^ k * (Real.goldenRatio + 1) := by rw [Real.goldenRatio_sq]
          _ = Real.goldenRatio ^ k + Real.goldenRatio ^ (k + 1) := by ring
      change (fib (k + 3) : ℝ) ≤ Real.goldenRatio ^ (k + 2)
      linarith

/-- Two-sided multiplicative comparison $\varphi^{-2} \varphi^n \le F_n \le \varphi^{-1} \varphi^n$
for every $n \ge 1$. -/
theorem fib_asymp_goldenRatio_pow {n : ℕ} (hn : 1 ≤ n) :
    Real.goldenRatio ^ (-2 : ℤ) * Real.goldenRatio ^ n ≤ (fib n : ℝ) ∧
      (fib n : ℝ) ≤ Real.goldenRatio ^ (-1 : ℤ) * Real.goldenRatio ^ n := by
  constructor
  · have h := goldenRatio_zpow_sub_two_le_fib hn
    have hmul : Real.goldenRatio ^ (-2 : ℤ) * Real.goldenRatio ^ n =
        Real.goldenRatio ^ ((n : ℤ) - 2) := by
      have hexp : (-2 : ℤ) + (n : ℤ) = (n : ℤ) - 2 := by omega
      rw [← zpow_natCast Real.goldenRatio n, ← zpow_add₀ Real.goldenRatio_ne_zero, hexp]
    rwa [hmul]
  · have h := fib_le_goldenRatio_pow_sub_one hn
    have hmul : Real.goldenRatio ^ (-1 : ℤ) * Real.goldenRatio ^ n =
        Real.goldenRatio ^ (n - 1) := by
      have hexp : (-1 : ℤ) + (n : ℤ) = ((n - 1 : ℕ) : ℤ) := by omega
      rw [← zpow_natCast Real.goldenRatio n, ← zpow_add₀ Real.goldenRatio_ne_zero, hexp,
        zpow_natCast]
    rwa [hmul]

/-- Asymptotic equivalence $F_n = \Theta(\varphi^n)$ as $n \to \infty$. -/
theorem fib_isTheta_goldenRatio_pow :
    (fun n : ℕ ↦ (fib n : ℝ)) =Θ[atTop] fun n : ℕ ↦ Real.goldenRatio ^ n := by
  refine ⟨?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound (Real.goldenRatio ^ (-1 : ℤ)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hfn : 0 ≤ (fib n : ℝ) := Nat.cast_nonneg _
    have hpn : 0 ≤ Real.goldenRatio ^ n := pow_nonneg Real.goldenRatio_pos.le _
    rw [Real.norm_of_nonneg hfn, Real.norm_of_nonneg hpn]
    exact (fib_asymp_goldenRatio_pow hn).2
  · refine Asymptotics.IsBigO.of_bound (Real.goldenRatio ^ (2 : ℤ)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hfn : 0 ≤ (fib n : ℝ) := Nat.cast_nonneg _
    have hpn : 0 ≤ Real.goldenRatio ^ n := pow_nonneg Real.goldenRatio_pos.le _
    rw [Real.norm_of_nonneg hfn, Real.norm_of_nonneg hpn]
    have hlow := (fib_asymp_goldenRatio_pow hn).1
    have hpos : (0 : ℝ) < Real.goldenRatio ^ (2 : ℤ) := zpow_pos Real.goldenRatio_pos _
    have hmul := mul_le_mul_of_nonneg_left hlow hpos.le
    have hcancel : Real.goldenRatio ^ (2 : ℤ) *
        (Real.goldenRatio ^ (-2 : ℤ) * Real.goldenRatio ^ n) = Real.goldenRatio ^ n := by
      rw [← mul_assoc, ← zpow_add₀ Real.goldenRatio_ne_zero]
      simp
    rwa [hcancel] at hmul

/-- Lower logarithmic bound $(n - 2) \log \varphi \le \log F_n$ for every $n \ge 1$. -/
theorem log_fib_ge {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) - 2) * Real.log Real.goldenRatio ≤ Real.log (fib n : ℝ) := by
  have hpos : (0 : ℝ) < Real.goldenRatio ^ ((n : ℤ) - 2) :=
    zpow_pos Real.goldenRatio_pos _
  have hlog := Real.log_le_log hpos (goldenRatio_zpow_sub_two_le_fib hn)
  rw [Real.log_zpow] at hlog
  simpa using hlog

/-- Upper logarithmic bound $\log F_n \le (n - 1) \log \varphi$ for every $n \ge 1$. -/
theorem log_fib_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log (fib n : ℝ) ≤ ((n : ℝ) - 1) * Real.log Real.goldenRatio := by
  have hpos : (0 : ℝ) < (fib n : ℝ) := by
    exact_mod_cast fib_pos.mpr (by omega)
  have hlog := Real.log_le_log hpos (fib_le_goldenRatio_pow_sub_one hn)
  rw [Real.log_pow] at hlog
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  rwa [hcast] at hlog

/-- Positivity $\log F_m > 0$ for every $m \ge 3$. -/
theorem log_fib_pos {m : ℕ} (hm : 3 ≤ m) :
    0 < Real.log (fib m : ℝ) := by
  apply Real.log_pos
  have h2 : 2 ≤ fib m := by
    calc
      2 = fib 3 := by decide
      _ ≤ fib m := fib_mono hm
  have h2r : (2 : ℝ) ≤ (fib m : ℝ) := by exact_mod_cast h2
  linarith

/-- Explicit linear comparison $\frac{\log \varphi}{3} m \le \log F_m \le (\log \varphi) m$ for
every $m \ge 3$. -/
theorem log_fib_asymp_self {m : ℕ} (hm : 3 ≤ m) :
    (Real.log Real.goldenRatio / 3) * (m : ℝ) ≤ Real.log (fib m : ℝ) ∧
      Real.log (fib m : ℝ) ≤ Real.log Real.goldenRatio * (m : ℝ) := by
  have hlogφ : 0 < Real.log Real.goldenRatio := log_goldenRatio_pos
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  constructor
  · have h1 : (m : ℝ) / 3 ≤ (m : ℝ) - 2 := by linarith
    have h2 : ((m : ℝ) / 3) * Real.log Real.goldenRatio ≤
        ((m : ℝ) - 2) * Real.log Real.goldenRatio :=
      mul_le_mul_of_nonneg_right h1 hlogφ.le
    calc
      (Real.log Real.goldenRatio / 3) * (m : ℝ) =
          ((m : ℝ) / 3) * Real.log Real.goldenRatio := by ring
      _ ≤ ((m : ℝ) - 2) * Real.log Real.goldenRatio := h2
      _ ≤ Real.log (fib m : ℝ) := log_fib_ge (by omega)
  · have h1 : ((m : ℝ) - 1) * Real.log Real.goldenRatio ≤
        Real.log Real.goldenRatio * (m : ℝ) := by
      nlinarith
    exact (log_fib_le (by omega)).trans h1

/-! ### Chow--Slattery order of magnitude for the summatory function -/

/-- Upper bound in the Chow--Slattery theorem: $A(H) \le 2 H^\lambda$ for every $H \ge 1$. -/
theorem fibPartitionSum_le_two_mul_rpow {H : ℕ} (hH : 1 ≤ H) :
    (fibPartitionSum H : ℝ) ≤ 2 * (H : ℝ) ^ fibPartitionExponent := by
  by_cases hH1 : H = 1
  · subst hH1
    have hA1 : fibPartitionSum 1 = 2 := by
      rw [fibPartitionSum_succ, fibPartitionSum_zero, fibPartition_one]
    rw [hA1]
    simp
  · have hH2 : 2 ≤ H := by omega
    set M := greatestFib H
    have hM3 : 3 ≤ M := by
      rw [le_greatestFib]
      have hf3 : fib 3 = 2 := by decide
      omega
    have hFM_le : fib M ≤ H := fib_greatestFib_le H
    have hH_lt : H < fib (M + 1) := lt_fib_greatestFib_add_one H
    have hA_le : fibPartitionSum H ≤ 2 ^ (M - 1) := by
      calc
        fibPartitionSum H ≤ fibPartitionSum (fib (M + 1) - 1) :=
          fibPartitionSum_mono (by omega)
        _ ≤ 2 ^ ((M + 1) - 2) := fibPartitionSum_fib_sub_one_le (by omega)
        _ = 2 ^ (M - 1) := by congr 1
    have hA_real : (fibPartitionSum H : ℝ) ≤ 2 * (2 : ℝ) ^ (M - 2) := by
      have hcast : (fibPartitionSum H : ℝ) ≤ (2 : ℝ) ^ (M - 1) := by
        exact_mod_cast hA_le
      have hexp : M - 1 = (M - 2) + 1 := by omega
      have hpow : (2 : ℝ) ^ (M - 1) = 2 * (2 : ℝ) ^ (M - 2) := by
        rw [hexp, pow_succ, mul_comm]
      linarith
    have hphi_le : Real.goldenRatio ^ (M - 2) ≤ (H : ℝ) :=
      (goldenRatio_pow_sub_two_le_fib (by omega)).trans (by exact_mod_cast hFM_le)
    calc
      (fibPartitionSum H : ℝ) ≤ 2 * (2 : ℝ) ^ (M - 2) := hA_real
      _ = 2 * (Real.goldenRatio ^ (M - 2)) ^ fibPartitionExponent := by
        rw [goldenRatio_pow_rpow_fibPartitionExponent]
      _ ≤ 2 * (H : ℝ) ^ fibPartitionExponent := by
        gcongr
        exact fibPartitionExponent_pos.le

/-- Lower bound in the Chow--Slattery theorem: $\frac{1}{8} H^\lambda \le A(H)$ for every
$H \ge 1$. -/
theorem one_eighth_mul_rpow_le_fibPartitionSum {H : ℕ} (hH : 1 ≤ H) :
    (1 / 8 : ℝ) * (H : ℝ) ^ fibPartitionExponent ≤ (fibPartitionSum H : ℝ) := by
  by_cases hH1 : H = 1
  · subst hH1
    have hA1 : fibPartitionSum 1 = 2 := by
      rw [fibPartitionSum_succ, fibPartitionSum_zero, fibPartition_one]
    rw [hA1]
    norm_num
  · have hH2 : 2 ≤ H := by omega
    set M := greatestFib H
    have hM3 : 3 ≤ M := by
      rw [le_greatestFib]
      have hf3 : fib 3 = 2 := by decide
      omega
    have hFM_le : fib M ≤ H := fib_greatestFib_le H
    have hH_lt : H < fib (M + 1) := lt_fib_greatestFib_add_one H
    have hA_ge : 2 ^ (M - 3) ≤ fibPartitionSum H := by
      calc
        2 ^ (M - 3) = 2 ^ ((M - 1) - 2) := by congr 1
        _ ≤ fibPartitionSum (fib ((M - 1) + 1) - 2) :=
          two_pow_le_fibPartitionSum_fib_sub_two (by omega)
        _ = fibPartitionSum (fib M - 2) := by
          have : M - 1 + 1 = M := by omega
          rw [this]
        _ ≤ fibPartitionSum H := fibPartitionSum_mono (by omega)
    have hA_real : (1 / 8 : ℝ) * (2 : ℝ) ^ M ≤ (fibPartitionSum H : ℝ) := by
      have hcast : (2 : ℝ) ^ (M - 3) ≤ (fibPartitionSum H : ℝ) := by
        exact_mod_cast hA_ge
      have hpow : (2 : ℝ) ^ M = 8 * (2 : ℝ) ^ (M - 3) := by
        have hexp : M = (M - 3) + 3 := by omega
        calc
          (2 : ℝ) ^ M = (2 : ℝ) ^ ((M - 3) + 3) := by rw [← hexp]
          _ = (2 : ℝ) ^ (M - 3) * (2 : ℝ) ^ 3 := pow_add _ _ _
          _ = 8 * (2 : ℝ) ^ (M - 3) := by ring
      linarith
    have hH_le_phi : (H : ℝ) ≤ Real.goldenRatio ^ M := by
      have h1 : (H : ℝ) ≤ (fib (M + 1) : ℝ) := by exact_mod_cast hH_lt.le
      have h2 : (fib (M + 1) : ℝ) ≤ Real.goldenRatio ^ M := by
        simpa using fib_le_goldenRatio_pow_sub_one (n := M + 1) (by omega)
      exact h1.trans h2
    calc
      (1 / 8 : ℝ) * (H : ℝ) ^ fibPartitionExponent
          ≤ (1 / 8 : ℝ) * (Real.goldenRatio ^ M) ^ fibPartitionExponent := by
        gcongr
        exact fibPartitionExponent_pos.le
      _ = (1 / 8 : ℝ) * (2 : ℝ) ^ M := by
        rw [goldenRatio_pow_rpow_fibPartitionExponent]
      _ ≤ (fibPartitionSum H : ℝ) := hA_real

/-- Chow--Slattery theorem: $A(H) \asymp H^\lambda$ uniformly for all $H \ge 1$. -/
theorem fibPartitionSum_asymp_rpow :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ H : ℕ, 1 ≤ H →
      c₁ * (H : ℝ) ^ fibPartitionExponent ≤ (fibPartitionSum H : ℝ) ∧
        (fibPartitionSum H : ℝ) ≤ c₂ * (H : ℝ) ^ fibPartitionExponent :=
  ⟨1 / 8, by norm_num, 2, by norm_num, fun _ hH ↦
    ⟨one_eighth_mul_rpow_le_fibPartitionSum hH, fibPartitionSum_le_two_mul_rpow hH⟩⟩

/-- Asymptotic equivalence $A(H) = \Theta(H^\lambda)$ as $H \to \infty$. -/
theorem fibPartitionSum_isTheta_rpow :
    (fun H : ℕ ↦ (fibPartitionSum H : ℝ)) =Θ[atTop]
      fun H : ℕ ↦ (H : ℝ) ^ fibPartitionExponent := by
  refine ⟨?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop 1] with H hH
    have hA : 0 ≤ (fibPartitionSum H : ℝ) := Nat.cast_nonneg _
    have hHpow : 0 ≤ (H : ℝ) ^ fibPartitionExponent := Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [Real.norm_of_nonneg hA, Real.norm_of_nonneg hHpow]
    exact fibPartitionSum_le_two_mul_rpow hH
  · refine Asymptotics.IsBigO.of_bound 8 ?_
    filter_upwards [eventually_ge_atTop 1] with H hH
    have hA : 0 ≤ (fibPartitionSum H : ℝ) := Nat.cast_nonneg _
    have hHpow : 0 ≤ (H : ℝ) ^ fibPartitionExponent := Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [Real.norm_of_nonneg hA, Real.norm_of_nonneg hHpow]
    linarith [one_eighth_mul_rpow_le_fibPartitionSum hH]

/-- Upper bound for the positive-index summatory function $\sum_{t=1}^{H} R(t) \le 2 H^\lambda$
for every $H \ge 1$. -/
theorem sum_Icc_one_fibPartition_le_two_mul_rpow {H : ℕ} (hH : 1 ≤ H) :
    ((∑ t ∈ Finset.Icc 1 H, fibPartition t : ℕ) : ℝ) ≤ 2 * (H : ℝ) ^ fibPartitionExponent := by
  rw [sum_Icc_one_fibPartition]
  have hle : ((fibPartitionSum H - 1 : ℕ) : ℝ) ≤ (fibPartitionSum H : ℝ) := by
    exact_mod_cast Nat.sub_le (fibPartitionSum H) 1
  exact hle.trans (fibPartitionSum_le_two_mul_rpow hH)

/-- Lower bound for the positive-index summatory function
$\frac{1}{16} H^\lambda \le \sum_{t=1}^{H} R(t)$ for every $H \ge 1$. -/
theorem one_sixteenth_mul_rpow_le_sum_Icc_one_fibPartition {H : ℕ} (hH : 1 ≤ H) :
    (1 / 16 : ℝ) * (H : ℝ) ^ fibPartitionExponent ≤
      ((∑ t ∈ Finset.Icc 1 H, fibPartition t : ℕ) : ℝ) := by
  rw [sum_Icc_one_fibPartition]
  have hA2 : 2 ≤ fibPartitionSum H := by
    calc
      2 = fibPartitionSum 1 := by
        rw [fibPartitionSum_succ, fibPartitionSum_zero, fibPartition_one]
      _ ≤ fibPartitionSum H := fibPartitionSum_mono hH
  have hhalf : (fibPartitionSum H : ℝ) / 2 ≤ ((fibPartitionSum H - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hA2r : (2 : ℝ) ≤ (fibPartitionSum H : ℝ) := by exact_mod_cast hA2
    linarith
  have hlow := one_eighth_mul_rpow_le_fibPartitionSum hH
  linarith

/-- Any shifted Fibonacci sum $\sum_{t=1}^{H} R(F_k + t)$ is bounded above by $A(F_k + H)$. -/
theorem sum_Icc_one_fibPartition_fib_add_le_fibPartitionSum (k H : ℕ) :
    ∑ t ∈ Finset.Icc 1 H, fibPartition (fib k + t) ≤ fibPartitionSum (fib k + H) := by
  rw [fibPartitionSum_def]
  have hsub : (Finset.Icc 1 H).image (fun t ↦ fib k + t) ⊆ Finset.range (fib k + H + 1) := by
    intro n hn
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hn
    rw [Finset.mem_Icc] at ht
    rw [Finset.mem_range]
    omega
  calc
    ∑ t ∈ Finset.Icc 1 H, fibPartition (fib k + t)
        = ∑ n ∈ (Finset.Icc 1 H).image (fun t ↦ fib k + t), fibPartition n :=
      (Finset.sum_image (f := fibPartition) (by simp)).symm
    _ ≤ ∑ n ∈ Finset.range (fib k + H + 1), fibPartition n :=
      Finset.sum_le_sum_of_subset hsub

/-- Explicit upper bound $\sum_{t=1}^{H} R(F_k + t) \le 8 F_k^\lambda$ whenever $k \ge 1$ and
$H \le F_k$. -/
theorem sum_Icc_one_fibPartition_fib_add_le_eight_mul_rpow {k H : ℕ} (hk : 1 ≤ k)
    (hH : H ≤ fib k) :
    ((∑ t ∈ Finset.Icc 1 H, fibPartition (fib k + t) : ℕ) : ℝ) ≤
      8 * (fib k : ℝ) ^ fibPartitionExponent := by
  have hfib_pos : 1 ≤ fib k := fib_pos.mpr (by omega)
  have hle1 : ((∑ t ∈ Finset.Icc 1 H, fibPartition (fib k + t) : ℕ) : ℝ) ≤
      (fibPartitionSum (fib k + H) : ℝ) := by
    exact_mod_cast sum_Icc_one_fibPartition_fib_add_le_fibPartitionSum k H
  have hle2 : (fibPartitionSum (fib k + H) : ℝ) ≤
      2 * ((fib k + H : ℕ) : ℝ) ^ fibPartitionExponent :=
    fibPartitionSum_le_two_mul_rpow (by omega)
  have hsum_le : ((fib k + H : ℕ) : ℝ) ≤ 2 * (fib k : ℝ) := by
    have : fib k + H ≤ 2 * fib k := by omega
    exact_mod_cast this
  have h2pow : (2 : ℝ) ^ fibPartitionExponent ≤ 4 := by
    have hlt : (2 : ℝ) ^ fibPartitionExponent < (2 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two fibPartitionExponent_lt_two
    have _h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    linarith
  have hfib_nonneg : (0 : ℝ) ≤ (fib k : ℝ) := Nat.cast_nonneg _
  calc
    ((∑ t ∈ Finset.Icc 1 H, fibPartition (fib k + t) : ℕ) : ℝ)
        ≤ 2 * ((fib k + H : ℕ) : ℝ) ^ fibPartitionExponent := hle1.trans hle2
    _ ≤ 2 * (2 * (fib k : ℝ)) ^ fibPartitionExponent := by
      gcongr
      exact fibPartitionExponent_pos.le
    _ = 2 * (2 : ℝ) ^ fibPartitionExponent * (fib k : ℝ) ^ fibPartitionExponent := by
      rw [Real.mul_rpow two_pos.le hfib_nonneg, mul_assoc]
    _ ≤ 2 * 4 * (fib k : ℝ) ^ fibPartitionExponent := by gcongr
    _ = 8 * (fib k : ℝ) ^ fibPartitionExponent := by ring

/-! ### Exponent comparison for short averages -/

/-- For every $\alpha < 1$, the short-average exponent satisfies
$\alpha \lambda < \lambda - 1 + \alpha$. -/
theorem mul_fibPartitionExponent_lt {α : ℝ} (hα : α < 1) :
    α * fibPartitionExponent < fibPartitionExponent - 1 + α := by
  have _h1 : 0 < 1 - α := sub_pos.mpr hα
  have h2 : 0 < fibPartitionExponent - 1 := sub_pos.mpr one_lt_fibPartitionExponent
  nlinarith

end PaperLib.Nat

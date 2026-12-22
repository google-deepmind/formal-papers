module

public import PaperLib.NumberTheory.ColossallyAbundant.RobinClasses
public import PaperLib.NumberTheory.EulerProduct.MertensProduct
public import Mathlib.NumberTheory.Chebyshev

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeLogError

/-!
# Mertens Logarithmic Sums, the Modified Mertens Remainder, and Gronwall's Theorem

This module develops the foundational analytic and multiplicative definitions and unconditional
theorems connecting prime Euler sums, Chebyshev's first function $\theta(x)$, the Meissel–Mertens
constant $B_1$, the Gronwall–Robin quotient $G(n) = \sigma_1(n) / (n \log\log n)$, Ramanujan's
asymptotic inequality, and Robin's explicit inequality:
* domain positivity (`1 < Chebyshev.theta x` and `0 < Real.log (Chebyshev.theta x)` for $x \ge 3$)
  and prime-interval step constancy of `Chebyshev.theta` on $[p_k, p_{k+1})$;
* the Mertens logarithmic sum `PaperLib.EulerProduct.mertensLogSum`
  ($S(x) = \sum_{p \le \lfloor x \rfloor} \log(p / (p - 1))$), the classical remainder
  `PaperLib.EulerProduct.mertensLogRem` ($R(x) = S(x) - \log\log x - \gamma$), and Nicolas's
  modified Mertens remainder `PaperLib.EulerProduct.modifiedMertensRem`
  ($Q(x) = S(x) - \log\log\theta(x) - \gamma$);
* step constancy on $[p_k, p_{k+1})$, prime-enumerated sum formulas via `Nat.nth Nat.Prime`, exact
  identities and explicit tail bounds linking `PaperLib.EulerProduct.mertensLogSum` to
  `EulerProduct.mertensSecondSum` and `EulerProduct.meisselMertensConstant`, the $O(1 / \log x)$
  bound on `PaperLib.EulerProduct.mertensLogRem`, the limits $R(x) \to 0$ and $Q(x) \to 0$ as
  $x \to \infty$, and the prime-indexed Meissel–Mertens limit
  $\sum_{j=0}^k 1 / p_j - \log\log\theta(p_k) \to B_1$;
* canonical open-conjecture predicates `PaperLib.Nat.RamanujanInequality` and
  `PaperLib.Nat.RobinInequality` with unfolding lemmas and the implication
  `PaperLib.Nat.RobinInequality.ramanujanInequality`;
* Gronwall's theorem (1913) $\limsup_{n \to \infty} G(n) = e^\gamma$, proved unconditionally under
  standard Lean axioms via eventual upper bounds and `Nat.lcmUpto` lower-limit witnesses.

## Main definitions

- `PaperLib.EulerProduct.mertensLogSum`, `PaperLib.EulerProduct.mertensLogRem`,
  `PaperLib.EulerProduct.modifiedMertensRem`: the Mertens logarithmic sum $S(x)$, the classical
  remainder $R(x)$, and the modified Mertens remainder $Q(x)$.
- `PaperLib.Nat.RamanujanInequality`, `PaperLib.Nat.RobinInequality`: canonical open-conjecture
  predicates for Ramanujan's asymptotic inequality and Robin's explicit inequality.

## Main results

- `PaperLib.Chebyshev.theta_three`, `PaperLib.Chebyshev.one_lt_theta_of_three_le`,
  `PaperLib.Chebyshev.log_theta_pos_of_three_le`,
  `PaperLib.Chebyshev.theta_eq_of_mem_Ico_nth_prime`: domain positivity and step constancy for
  $\theta(x)$.
- `PaperLib.EulerProduct.mertensLogSum_eq_neg_log_mertensGenProd_one`,
  `PaperLib.EulerProduct.exp_mertensLogSum`,
  `PaperLib.EulerProduct.mertensLogSum_eq_of_mem_Ico_nth_prime`,
  `PaperLib.EulerProduct.modifiedMertensRem_eq_of_mem_Ico_nth_prime`,
  `PaperLib.EulerProduct.mertensLogSum_nth_prime`,
  `PaperLib.EulerProduct.mertensSecondSum_nth_prime`: Euler product bridge, step constancy, and
  prime-indexed sums.
- `PaperLib.EulerProduct.mertensLogSum_eq_mertensSecondSum_add_sum_primeLogDefect`,
  `PaperLib.EulerProduct.summable_primeLogDefect_gt`,
  `PaperLib.EulerProduct.mertensLogSum_sub_mertensSecondSum_eq_sub_tsum_gt`,
  `PaperLib.EulerProduct.tsum_primeLogDefect_gt_nonneg`,
  `PaperLib.EulerProduct.tsum_primeLogDefect_gt_le`,
  `PaperLib.EulerProduct.abs_sum_one_div_add_log_one_sub_nth_prime_sub_le`,
  `PaperLib.EulerProduct.exists_abs_mertensLogRem_le`,
  `PaperLib.EulerProduct.tendsto_mertensLogRem_atTop`,
  `PaperLib.EulerProduct.tendsto_modifiedMertensRem_atTop`,
  `PaperLib.EulerProduct.tendsto_sum_one_div_nth_prime_sub_log_log_theta`: Meissel–Mertens bridge,
  tail estimates, and remainder limits.
- `PaperLib.Nat.RobinInequality.ramanujanInequality`,
  `PaperLib.Nat.eventually_robinQuotient_lt_add`,
  `PaperLib.Nat.tendsto_robinQuotient_lcmUpto`,
  `PaperLib.Nat.frequently_gt_sub_robinQuotient`,
  `PaperLib.Nat.isBoundedUnder_le_robinQuotient`,
  `PaperLib.Nat.isCoboundedUnder_le_robinQuotient`,
  `PaperLib.Nat.limsup_robinQuotient_eq_exp_eulerMascheroni`: Gronwall's upper-limit theorem.

## References

- F. Mertens, *Ein Beitrag zur analytischen Zahlentheorie*, J. Reine Angew. Math. **78** (1874),
  46–62.
- T. H. Gronwall, *Some asymptotic expressions in the theory of numbers*, Trans. Amer. Math. Soc.
  **14** (1913), 113–122.
- S. Ramanujan, *Highly composite numbers*, Proc. London Math. Soc. (2) **14** (1915), 347–409
  (annotated by J.-L. Nicolas and G. Robin, Ramanujan J. **1** (1997), 119–153).
- G. Robin, *Grandes valeurs de la fonction somme des diviseurs et hypothèse de Riemann*,
  J. Math. Pures Appl. (9) **63** (1984), no. 2, 187–213.
* Gennadiy Kalyabin, *Remainder in the Modified Mertens Formula and Ramanujan Inequality*,
  arXiv:2201.02663 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset
open scoped Topology

/-! ### Prime-Enumeration Finset Helpers -/

private lemma primesLE_floor_eq_of_mem_Ico_nth_prime {k : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ico (Nat.nth Nat.Prime k : ℝ) (Nat.nth Nat.Prime (k + 1) : ℝ)) :
    Nat.primesLE ⌊x⌋₊ = Nat.primesLE (Nat.nth Nat.Prime k) := by
  have hx0 : 0 ≤ x := (Nat.cast_nonneg (Nat.nth Nat.Prime k)).trans hx.1
  have hpk_le : Nat.nth Nat.Prime k ≤ ⌊x⌋₊ := Nat.le_floor hx.1
  have hfl_lt : ⌊x⌋₊ < Nat.nth Nat.Prime (k + 1) := (Nat.floor_lt hx0).mpr hx.2
  ext q
  simp only [Nat.mem_primesLE]
  exact ⟨fun ⟨hqx, hqp⟩ ↦ ⟨Nat.le_nth_of_lt_nth_succ (hqx.trans_lt hfl_lt) hqp, hqp⟩,
    fun ⟨hqk, hqp⟩ ↦ ⟨hqk.trans hpk_le, hqp⟩⟩

private lemma primesLE_nth_prime_eq_image_range (k : ℕ) :
    Nat.primesLE (Nat.nth Nat.Prime k) = (Finset.range (k + 1)).image (Nat.nth Nat.Prime) := by
  classical
  ext q
  simp only [Nat.mem_primesLE, Finset.mem_image, Finset.mem_range]
  refine ⟨fun ⟨hq_le, hq_pr⟩ ↦ ?_, ?_⟩
  · refine ⟨Nat.count Nat.Prime q, ?_, Nat.nth_count hq_pr⟩
    exact Nat.lt_succ_of_le ((Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mpr hq_le)
  · rintro ⟨j, hj, rfl⟩
    exact ⟨(Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr (Nat.lt_succ_iff.mp hj),
      Nat.prime_nth_prime j⟩

private lemma tendsto_nth_prime_real_atTop :
    Tendsto (fun k : ℕ ↦ (Nat.nth Nat.Prime k : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun k : ℕ ↦ ?_) tendsto_natCast_atTop_atTop
  have hle : k ≤ Nat.nth Nat.Prime k := by
    have := Nat.add_two_le_nth_prime k
    omega
  exact_mod_cast hle

private lemma tendsto_log_div_log_of_tendsto_div_self {f : ℝ → ℝ}
    (hf : Tendsto (fun x : ℝ ↦ f x / x) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ ↦ Real.log (f x) / Real.log x) atTop (𝓝 1) := by
  have hlog_ratio : Tendsto (fun x : ℝ ↦ Real.log (f x / x)) atTop (𝓝 0) := by
    rw [← Real.log_one]
    exact (Real.continuousAt_log one_ne_zero).tendsto.comp hf
  have hquot : Tendsto (fun x : ℝ ↦ 1 + Real.log (f x / x) / Real.log x) atTop (𝓝 1) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (hlog_ratio.div_atTop Real.tendsto_log_atTop)
  have hev_pos : ∀ᶠ x : ℝ in atTop, 0 < f x / x :=
    hf.eventually (lt_mem_nhds zero_lt_one)
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ), hev_pos] with x hx2 hfx_div
  have hx_pos : 0 < x := by linarith
  have hlogx_ne : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hfx_pos : 0 < f x := by
    have hmul := mul_pos hfx_div hx_pos
    rwa [div_mul_cancel₀ _ hx_pos.ne'] at hmul
  rw [Real.log_div hfx_pos.ne' hx_pos.ne']
  field_simp [hlogx_ne]
  ring

/-! ### Domain Positivity and Step Constancy for `Chebyshev.theta` -/

namespace PaperLib.Chebyshev

/-- Evaluation of Chebyshev's first function at $3$: $\theta(3) = \log 6$. -/
theorem theta_three : Chebyshev.theta 3 = Real.log 6 := by
  rw [Chebyshev.theta_eq_log_primorial]
  have hfl : ⌊(3 : ℝ)⌋₊ = 3 := by norm_num
  have hprim : primorial 3 = 6 := by decide
  rw [hfl, hprim]
  norm_num

/-- For every real number $x \ge 3$, Chebyshev's first function satisfies $1 < \theta(x)$. -/
theorem one_lt_theta_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 < Chebyshev.theta x := by
  have h3 : 1 < Chebyshev.theta 3 := by
    rw [theta_three, Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  exact h3.trans_le (Chebyshev.theta_mono hx)

/-- For every real number $x \ge 3$, $\log\theta(x) > 0$. -/
theorem log_theta_pos_of_three_le {x : ℝ} (hx : 3 ≤ x) : 0 < Real.log (Chebyshev.theta x) :=
  Real.log_pos (one_lt_theta_of_three_le hx)

/-- Step constancy of Chebyshev's first function $\theta(x)$ on each half-open prime interval
$[p_k, p_{k+1})$. -/
theorem theta_eq_of_mem_Ico_nth_prime {k : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ico (Nat.nth Nat.Prime k : ℝ) (Nat.nth Nat.Prime (k + 1) : ℝ)) :
    Chebyshev.theta x = Chebyshev.theta (Nat.nth Nat.Prime k) := by
  rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE_log,
    primesLE_floor_eq_of_mem_Ico_nth_prime hx]

end PaperLib.Chebyshev

/-! ### Mertens Logarithmic Sum, Remainders, and Meissel–Mertens Bridge -/

namespace PaperLib.EulerProduct

open _root_.EulerProduct

section MertensLogSumDefs

/-- The Mertens logarithmic sum
$S(x) = \sum_{1 \le p \le \lfloor x \rfloor,\, p \text{ prime}} \log\frac{p}{p - 1}$ for
$x \in \mathbb{R}$ (vanishing when $x < 2$). -/
noncomputable def mertensLogSum (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log ((p : ℝ) / ((p : ℝ) - 1))

/-- Defining equation for `PaperLib.EulerProduct.mertensLogSum`. -/
theorem mertensLogSum_def (x : ℝ) :
    mertensLogSum x =
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log ((p : ℝ) / ((p : ℝ) - 1)) := by
  rfl

/-- Below $2$, there are no primes at most $\lfloor x \rfloor$, so `mertensLogSum x = 0`. -/
@[simp, grind =]
theorem mertensLogSum_of_lt_two {x : ℝ} (hx : x < 2) : mertensLogSum x = 0 := by
  rw [mertensLogSum_def]
  refine sum_eq_zero fun p hp ↦ False.elim ?_
  rcases mem_filter.mp hp with ⟨hpIcc, hp_pr⟩
  have hp2 : 2 ≤ p := hp_pr.two_le
  have hle : p ≤ ⌊x⌋₊ := (mem_Icc.mp hpIcc).2
  rcases le_or_gt 0 x with hx0 | hx0
  · have h2x : (2 : ℝ) ≤ x :=
      (by exact_mod_cast hp2.trans hle : (2 : ℝ) ≤ ⌊x⌋₊).trans (Nat.floor_le hx0)
    linarith
  · rw [Nat.floor_of_nonpos hx0.le] at hle
    omega

/-- Concrete evaluation at $x = 3$: `mertensLogSum 3 = log 3`. -/
theorem mertensLogSum_three : mertensLogSum 3 = Real.log 3 := by
  rw [mertensLogSum_def]
  have hfl : ⌊(3 : ℝ)⌋₊ = 3 := by norm_num
  have hset : (Finset.Icc 1 3).filter Nat.Prime = {2, 3} := by decide
  rw [hfl, hset, sum_pair (by decide)]
  have h2 : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) = 2 := by norm_num
  have h3 : ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 1) = 3 / 2 := by norm_num
  rw [h2, h3, ← Real.log_mul two_ne_zero (by norm_num)]
  norm_num

/-- For every $x \in \mathbb{R}$, `mertensLogSum x` is nonnegative. -/
theorem mertensLogSum_nonneg (x : ℝ) : 0 ≤ mertensLogSum x := by
  rw [mertensLogSum_def]
  exact sum_nonneg fun _ hp ↦
    Real.log_nonneg (Nat.one_lt_prime_div_pred (mem_filter.mp hp).2).le

/-- The Mertens logarithmic sum `mertensLogSum` is monotone on $\mathbb{R}$. -/
theorem mertensLogSum_mono : Monotone mertensLogSum := fun _ _ hxy ↦ by
  rw [mertensLogSum_def, mertensLogSum_def]
  refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun _ hp _ ↦
    Real.log_nonneg (Nat.one_lt_prime_div_pred (mem_filter.mp hp).2).le
  simp only [mem_filter, mem_Icc] at hp ⊢
  exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono hxy)⟩, hp.2⟩

/-- Connection to the truncated Euler product `EulerProduct.mertensGenProd 1 x`:
$S(x) = -\log \prod_{p \le \lfloor x \rfloor} (1 - 1 / p)$. -/
theorem mertensLogSum_eq_neg_log_mertensGenProd_one (x : ℝ) :
    mertensLogSum x = -Real.log (mertensGenProd 1 x) := by
  rw [← Real.log_inv, inv_mertensGenProd_one_eq_prod_prime_div_sub_one, mertensLogSum_def,
    Real.log_prod fun _ hp ↦
      (zero_lt_one.trans (Nat.one_lt_prime_div_pred (mem_filter.mp hp).2)).ne']

/-- Exponential of `mertensLogSum`:
$\exp(S(x)) = \prod_{p \le \lfloor x \rfloor} \frac{p}{p - 1}$. -/
theorem exp_mertensLogSum (x : ℝ) :
    Real.exp (mertensLogSum x) =
      ∏ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1)) := by
  rw [mertensLogSum_def, Real.exp_sum]
  exact prod_congr rfl fun _ hp ↦
    Real.exp_log (zero_lt_one.trans (Nat.one_lt_prime_div_pred (mem_filter.mp hp).2))

/-- The classical Mertens logarithmic remainder
$R(x) = S(x) - \log\log x - \gamma$. -/
noncomputable def mertensLogRem (x : ℝ) : ℝ :=
  mertensLogSum x - Real.log (Real.log x) - Real.eulerMascheroniConstant

/-- Defining equation for `PaperLib.EulerProduct.mertensLogRem`. -/
theorem mertensLogRem_def (x : ℝ) :
    mertensLogRem x =
      mertensLogSum x - Real.log (Real.log x) - Real.eulerMascheroniConstant := by
  rfl

/-- Decomposition $S(x) = \log\log x + \gamma + R(x)$. -/
theorem mertensLogSum_eq_log_log_add_mertensLogRem (x : ℝ) :
    mertensLogSum x =
      Real.log (Real.log x) + Real.eulerMascheroniConstant + mertensLogRem x := by
  rw [mertensLogRem_def]
  ring

/-- Nicolas's modified Mertens remainder
$Q(x) = S(x) - \log\log\theta(x) - \gamma$. -/
noncomputable def modifiedMertensRem (x : ℝ) : ℝ :=
  mertensLogSum x - Real.log (Real.log (Chebyshev.theta x)) - Real.eulerMascheroniConstant

/-- Defining equation for `PaperLib.EulerProduct.modifiedMertensRem`. -/
theorem modifiedMertensRem_def (x : ℝ) :
    modifiedMertensRem x =
      mertensLogSum x - Real.log (Real.log (Chebyshev.theta x)) -
        Real.eulerMascheroniConstant := by
  rfl

/-- Decomposition $S(x) = \log\log\theta(x) + \gamma + Q(x)$. -/
theorem mertensLogSum_eq_log_log_theta_add_modifiedMertensRem (x : ℝ) :
    mertensLogSum x =
      Real.log (Real.log (Chebyshev.theta x)) + Real.eulerMascheroniConstant +
        modifiedMertensRem x := by
  rw [modifiedMertensRem_def]
  ring

/-- Exact difference identity $R(x) - Q(x) = \log\log\theta(x) - \log\log x$. -/
theorem mertensLogRem_sub_modifiedMertensRem (x : ℝ) :
    mertensLogRem x - modifiedMertensRem x =
      Real.log (Real.log (Chebyshev.theta x)) - Real.log (Real.log x) := by
  rw [mertensLogRem_def, modifiedMertensRem_def]
  ring

end MertensLogSumDefs

section StepConstancyAndBridge

/-- Step constancy of `mertensLogSum` on each half-open prime interval $[p_k, p_{k+1})$. -/
theorem mertensLogSum_eq_of_mem_Ico_nth_prime {k : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ico (Nat.nth Nat.Prime k : ℝ) (Nat.nth Nat.Prime (k + 1) : ℝ)) :
    mertensLogSum x = mertensLogSum (Nat.nth Nat.Prime k) := by
  rw [mertensLogSum_def, mertensLogSum_def, ← Nat.primesLE_eq_filter_Icc_one,
    ← Nat.primesLE_eq_filter_Icc_one, Nat.floor_natCast,
    primesLE_floor_eq_of_mem_Ico_nth_prime hx]

/-- Step constancy of `modifiedMertensRem` on each half-open prime interval $[p_k, p_{k+1})$. -/
theorem modifiedMertensRem_eq_of_mem_Ico_nth_prime {k : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ico (Nat.nth Nat.Prime k : ℝ) (Nat.nth Nat.Prime (k + 1) : ℝ)) :
    modifiedMertensRem x = modifiedMertensRem (Nat.nth Nat.Prime k) := by
  rw [modifiedMertensRem_def, modifiedMertensRem_def,
    mertensLogSum_eq_of_mem_Ico_nth_prime hx, Chebyshev.theta_eq_of_mem_Ico_nth_prime hx]

/-- Evaluation of `mertensLogSum` at the $k$-th prime $p_k$ as a sum over $0 \le j \le k$. -/
theorem mertensLogSum_nth_prime (k : ℕ) :
    mertensLogSum (Nat.nth Nat.Prime k) =
      ∑ j ∈ Finset.range (k + 1),
        Real.log ((Nat.nth Nat.Prime j : ℝ) / ((Nat.nth Nat.Prime j : ℝ) - 1)) := by
  rw [mertensLogSum_def, ← Nat.primesLE_eq_filter_Icc_one, Nat.floor_natCast,
    primesLE_nth_prime_eq_image_range,
    Finset.sum_image fun _ _ _ _ h ↦ Nat.nth_injective Nat.infinite_setOfPred_prime h]

/-- Evaluation of `mertensSecondSum` at the $k$-th prime $p_k$ as a sum over $0 \le j \le k$. -/
theorem mertensSecondSum_nth_prime (k : ℕ) :
    mertensSecondSum (Nat.nth Nat.Prime k) =
      ∑ j ∈ Finset.range (k + 1), 1 / (Nat.nth Nat.Prime j : ℝ) := by
  rw [mertensSecondSum_eq, Nat.floor_natCast, primesLE_nth_prime_eq_image_range,
    Finset.sum_image fun _ _ _ _ h ↦ Nat.nth_injective Nat.infinite_setOfPred_prime h]

private lemma log_prime_div_pred_eq_one_div_add_primeLogDefect {p : ℕ} (hp : p.Prime) :
    Real.log ((p : ℝ) / ((p : ℝ) - 1)) = 1 / (p : ℝ) + primeLogDefect p := by
  rw [primeLogDefect_apply_of_prime hp]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hinv : (1 - 1 / (p : ℝ)) = (((p : ℝ) / ((p : ℝ) - 1)))⁻¹ := by
    field_simp
  rw [hinv, Real.log_inv]
  ring

/-- Exact decomposition $S(x) = M_2(x) + \sum_{1 \le n \le \lfloor x \rfloor} d_n$ valid for
every real number $x \in \mathbb{R}$. -/
theorem mertensLogSum_eq_mertensSecondSum_add_sum_primeLogDefect (x : ℝ) :
    mertensLogSum x = mertensSecondSum x + ∑ p ∈ Finset.Icc 1 ⌊x⌋₊, primeLogDefect p := by
  rw [mertensLogSum_def, mertensSecondSum_eq, Nat.primesLE_eq_filter_Icc_one]
  have hdef : ∑ p ∈ Finset.Icc 1 ⌊x⌋₊, primeLogDefect p =
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, primeLogDefect p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p.Prime
    · rw [ite_eq_left hp]
    · rw [primeLogDefect_apply_of_not_prime hp, ite_eq_right hp]
  rw [hdef, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ hp ↦
    log_prime_div_pred_eq_one_div_add_primeLogDefect (Finset.mem_filter.mp hp).2

/-- For every real threshold $x$, the tail series of `primeLogDefect` over $p > x$ is summable. -/
theorem summable_primeLogDefect_gt (x : ℝ) :
    Summable (fun p : ℕ ↦ if x < (p : ℝ) then primeLogDefect p else 0) :=
  summable_primeLogDefect.of_nonneg_of_le
    (fun p ↦ by split_ifs <;> [exact primeLogDefect_nonneg p; exact le_rfl])
    (fun _ ↦ by split_ifs <;> [exact le_rfl; exact primeLogDefect_nonneg _])

/-- For every $x \ge 0$,
$S(x) - M_2(x) = (\gamma - B_1) - \sum_{p > x} d_p$. -/
theorem mertensLogSum_sub_mertensSecondSum_eq_sub_tsum_gt {x : ℝ} (hx : 0 ≤ x) :
    mertensLogSum x - mertensSecondSum x =
      (Real.eulerMascheroniConstant - meisselMertensConstant) -
        ∑' p : ℕ, if x < (p : ℝ) then primeLogDefect p else 0 := by
  let f₁ : ℕ → ℝ := fun p ↦ if p ≤ ⌊x⌋₊ then primeLogDefect p else 0
  let f₂ : ℕ → ℝ := fun p ↦ if x < (p : ℝ) then primeLogDefect p else 0
  have hf₁_supp : ∀ p ∉ Finset.Icc 1 ⌊x⌋₊, f₁ p = 0 := by
    intro p hp
    simp only [f₁]
    split_ifs with hle
    · have hp0 : p = 0 := by
        rw [Finset.mem_Icc, not_and_or] at hp
        omega
      rw [hp0, primeLogDefect_zero]
    · rfl
  have hf₁_sum : Summable f₁ := summable_of_ne_finset_zero hf₁_supp
  have hf₁_tsum : (∑' p : ℕ, f₁ p) = ∑ p ∈ Finset.Icc 1 ⌊x⌋₊, primeLogDefect p := by
    rw [tsum_eq_sum hf₁_supp]
    exact Finset.sum_congr rfl fun p hp ↦ ite_eq_left (Finset.mem_Icc.mp hp).2
  have hf₂_sum : Summable f₂ := summable_primeLogDefect_gt x
  have hsplit_pt : primeLogDefect = fun p : ℕ ↦ f₁ p + f₂ p := by
    funext p
    have hiff : p ≤ ⌊x⌋₊ ↔ (p : ℝ) ≤ x := Nat.le_floor_iff hx
    simp only [f₁, f₂]
    by_cases hle : p ≤ ⌊x⌋₊
    · have hnot : ¬ (x < (p : ℝ)) := not_lt.mpr (hiff.mp hle)
      rw [ite_eq_left hle, ite_eq_right hnot, add_zero]
    · have hgt : x < (p : ℝ) := lt_of_not_ge (mt hiff.mpr hle)
      rw [ite_eq_right hle, ite_eq_left hgt, zero_add]
  have htsum_eq : (∑' p : ℕ, primeLogDefect p) = (∑' p : ℕ, f₁ p) + ∑' p : ℕ, f₂ p := by
    rw [hsplit_pt]
    exact hf₁_sum.tsum_add hf₂_sum
  have hfin : mertensLogSum x - mertensSecondSum x = ∑ p ∈ Finset.Icc 1 ⌊x⌋₊, primeLogDefect p := by
    linarith [mertensLogSum_eq_mertensSecondSum_add_sum_primeLogDefect x]
  linarith [meisselMertensConstant_add_tsum_primeLogDefect, htsum_eq, hf₁_tsum, hfin]

/-- For every $x \in \mathbb{R}$, the prime logarithmic defect tail $\sum_{p > x} d_p$ is
nonnegative. -/
theorem tsum_primeLogDefect_gt_nonneg (x : ℝ) :
    0 ≤ ∑' p : ℕ, if x < (p : ℝ) then primeLogDefect p else 0 :=
  tsum_nonneg fun p ↦ by split_ifs <;> [exact primeLogDefect_nonneg p; exact le_rfl]

private lemma primeLogDefect_le_inv_pred_sub_inv {p : ℕ} (hp : 2 ≤ p) :
    primeLogDefect p ≤ 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) := by
  have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  by_cases hpr : p.Prime
  · rw [primeLogDefect_apply_of_prime hpr]
    have hu : 1 / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr (by linarith)
    have hub := neg_log_one_sub_sub_le hu
    have halg : (1 / (p : ℝ)) ^ 2 / (1 - 1 / (p : ℝ)) = 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) := by
      field_simp
      ring
    linarith
  · rw [primeLogDefect_apply_of_not_prime hpr]
    have hdiff : 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) = 1 / (((p : ℝ) - 1) * (p : ℝ)) := by
      field_simp
      ring
    rw [hdiff]
    positivity

private lemma tsum_primeLogDefect_gt_nat_le {N : ℕ} (hN : 1 ≤ N) :
    (∑' p : ℕ, if (N : ℝ) < (p : ℝ) then primeLogDefect p else 0) ≤ 1 / (N : ℝ) := by
  refine (summable_primeLogDefect_gt (N : ℝ)).tsum_le_of_sum_le fun s ↦ ?_
  let K : ℕ := s.sup id + 1
  have hsub : s.filter (fun p : ℕ ↦ (N : ℝ) < (p : ℝ)) ⊆ Finset.Ico (N + 1) (N + 1 + K) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hps, hNp⟩
    have hNp' : N < p := by exact_mod_cast hNp
    have hp_sup : p ≤ s.sup id := Finset.le_sup (f := id) hps
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  calc (∑ p ∈ s, if (N : ℝ) < (p : ℝ) then primeLogDefect p else 0)
      = ∑ p ∈ s.filter (fun p : ℕ ↦ (N : ℝ) < (p : ℝ)), primeLogDefect p :=
        (Finset.sum_filter _ _).symm
    _ ≤ ∑ p ∈ Finset.Ico (N + 1) (N + 1 + K), primeLogDefect p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ primeLogDefect_nonneg p
    _ ≤ ∑ p ∈ Finset.Ico (N + 1) (N + 1 + K), (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
        refine Finset.sum_le_sum fun p hp ↦ primeLogDefect_le_inv_pred_sub_inv ?_
        have := (Finset.mem_Ico.mp hp).1
        omega
    _ = ∑ j ∈ Finset.range K, (1 / ((N + j : ℕ) : ℝ) - 1 / ((N + (j + 1) : ℕ) : ℝ)) := by
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : ((N + 1 + j : ℕ) : ℝ) - 1 = ((N + j : ℕ) : ℝ) := by push_cast; ring
        have h2 : N + 1 + j = N + (j + 1) := by omega
        rw [h1, h2]
    _ = 1 / ((N + 0 : ℕ) : ℝ) - 1 / ((N + K : ℕ) : ℝ) :=
        Finset.sum_range_sub' (fun j : ℕ ↦ 1 / ((N + j : ℕ) : ℝ)) K
    _ ≤ 1 / (N : ℝ) := by
        rw [Nat.add_zero]
        have hnn : 0 ≤ 1 / ((N + K : ℕ) : ℝ) := by positivity
        linarith

/-- Explicit logarithmic defect tail bound: for every real number $x > e$,
$\sum_{p > x} d_p \le \frac{8 \log 4}{x \log x}$. -/
theorem tsum_primeLogDefect_gt_le {x : ℝ} (hx : Real.exp 1 < x) :
    (∑' p : ℕ, if x < (p : ℝ) then primeLogDefect p else 0) ≤
      8 * Real.log 4 / (x * Real.log x) := by
  have hle_pt : ∀ p : ℕ,
      (if x < (p : ℝ) then primeLogDefect p else 0) ≤
        2 * (if p.Prime ∧ x < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) := by
    intro p
    by_cases hxp : x < (p : ℝ)
    · by_cases hp : p.Prime
      · rw [ite_eq_left hxp, ite_eq_left ⟨hp, hxp⟩, primeLogDefect_apply_of_prime hp]
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        have hu : 1 / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr (by linarith)
        have hub := neg_log_one_sub_sub_le hu
        have hden : 1 / 2 ≤ 1 - 1 / (p : ℝ) := by
          have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hp2
          linarith
        have hdiv : (1 / (p : ℝ)) ^ 2 / (1 - 1 / (p : ℝ)) ≤ (1 / (p : ℝ)) ^ 2 / (1 / 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hden
        have halg : (1 / (p : ℝ)) ^ 2 / (1 / 2) = 2 * (1 / (p : ℝ) ^ 2) := by ring
        linarith
      · have hnot : ¬ (p.Prime ∧ x < (p : ℝ)) := fun h ↦ hp h.1
        rw [ite_eq_left hxp, primeLogDefect_apply_of_not_prime hp, ite_eq_right hnot, mul_zero]
    · have hnot : ¬ (p.Prime ∧ x < (p : ℝ)) := fun h ↦ hxp h.2
      rw [ite_eq_right hxp, ite_eq_right hnot, mul_zero]
  have htsum_le : (∑' p : ℕ, if x < (p : ℝ) then primeLogDefect p else 0) ≤
      2 * ∑' p : ℕ, if p.Prime ∧ x < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0 := by
    rw [← tsum_mul_left]
    exact (summable_primeLogDefect_gt x).tsum_le_tsum hle_pt
      ((summable_prime_gt_one_div_sq x).mul_left 2)
  calc (∑' p : ℕ, if x < (p : ℝ) then primeLogDefect p else 0)
      ≤ 2 * (4 * Real.log 4 / (x * Real.log x)) :=
        htsum_le.trans (mul_le_mul_of_nonneg_left (tsum_prime_gt_one_div_sq_le hx) zero_le_two)
    _ = 8 * Real.log 4 / (x * Real.log x) := by ring

/-- Prime-indexed Meissel–Mertens tail estimate: for every $k \in \mathbb{N}$,
$\bigl|\sum_{j=0}^k (1 / p_j + \log(1 - 1 / p_j)) - (B_1 - \gamma)\bigr| \le 4 / p_k$. -/
theorem abs_sum_one_div_add_log_one_sub_nth_prime_sub_le (k : ℕ) :
    |(∑ j ∈ Finset.range (k + 1),
        (1 / (Nat.nth Nat.Prime j : ℝ) +
          Real.log (1 - 1 / (Nat.nth Nat.Prime j : ℝ)))) -
      (meisselMertensConstant - Real.eulerMascheroniConstant)| ≤
      4 / (Nat.nth Nat.Prime k : ℝ) := by
  set pk : ℕ := Nat.nth Nat.Prime k
  have hpk_pr : pk.Prime := Nat.prime_nth_prime k
  have hsum_eq :
      ∑ j ∈ Finset.range (k + 1),
          (1 / (Nat.nth Nat.Prime j : ℝ) + Real.log (1 - 1 / (Nat.nth Nat.Prime j : ℝ))) =
        -(mertensLogSum (pk : ℝ) - mertensSecondSum (pk : ℝ)) := by
    rw [mertensLogSum_nth_prime, mertensSecondSum_nth_prime, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpj : (Nat.nth Nat.Prime j).Prime := Nat.prime_nth_prime j
    rw [log_prime_div_pred_eq_one_div_add_primeLogDefect hpj, primeLogDefect_apply_of_prime hpj]
    ring
  have hdiff_eq :
      (∑ j ∈ Finset.range (k + 1),
          (1 / (Nat.nth Nat.Prime j : ℝ) + Real.log (1 - 1 / (Nat.nth Nat.Prime j : ℝ)))) -
        (meisselMertensConstant - Real.eulerMascheroniConstant) =
      ∑' p : ℕ, if (pk : ℝ) < (p : ℝ) then primeLogDefect p else 0 := by
    rw [hsum_eq, mertensLogSum_sub_mertensSecondSum_eq_sub_tsum_gt (Nat.cast_nonneg pk)]
    ring
  rw [hdiff_eq, abs_of_nonneg (tsum_primeLogDefect_gt_nonneg (pk : ℝ))]
  have hpk_pos : (0 : ℝ) < (pk : ℝ) := Nat.cast_pos.mpr hpk_pr.pos
  calc (∑' p : ℕ, if (pk : ℝ) < (p : ℝ) then primeLogDefect p else 0)
      ≤ 1 / (pk : ℝ) := tsum_primeLogDefect_gt_nat_le hpk_pr.one_le
    _ ≤ 4 / (pk : ℝ) := div_le_div_of_nonneg_right (by norm_num) hpk_pos.le

/-- Classical $O(1 / \log x)$ bound on the Mertens logarithmic remainder: there exists $C > 0$
such that $|R(x)| \le C / \log x$ for all $x \ge 2$. -/
theorem exists_abs_mertensLogRem_le :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x → |mertensLogRem x| ≤ C / Real.log x := by
  refine ⟨17, by norm_num, fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hN2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hN1 : 1 ≤ ⌊x⌋₊ := by omega
  have hN_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := Nat.cast_pos.mpr hN1
  have hrem_eq : mertensLogRem x =
      (mertensSecondSum x - Real.log (Real.log x) - meisselMertensConstant) -
        ∑' p : ℕ, if x < (p : ℝ) then primeLogDefect p else 0 := by
    have hbridge := mertensLogSum_sub_mertensSecondSum_eq_sub_tsum_gt hx0
    rw [mertensLogRem_def]
    linarith
  have htail_eq :
      (fun p : ℕ ↦ if x < (p : ℝ) then primeLogDefect p else 0) =
        fun p : ℕ ↦ if (⌊x⌋₊ : ℝ) < (p : ℝ) then primeLogDefect p else 0 := by
    funext p
    have hiff : x < (p : ℝ) ↔ (⌊x⌋₊ : ℝ) < (p : ℝ) := by
      rw [← Nat.floor_lt hx0, Nat.cast_lt]
    by_cases hxp : x < (p : ℝ)
    · rw [ite_eq_left hxp, ite_eq_left (hiff.mp hxp)]
    · rw [ite_eq_right hxp, ite_eq_right (mt hiff.mpr hxp)]
  have htail_le :
      (∑' p : ℕ, if x < (p : ℝ) then primeLogDefect p else 0) ≤ 2 / Real.log x := by
    have hfl_gt : x < 2 * (⌊x⌋₊ : ℝ) := by
      have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have h2 : (2 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hN2
      linarith
    have hlog_le_x : Real.log x ≤ x := by
      linarith [Real.log_le_sub_one_of_pos hx_pos]
    calc (∑' p : ℕ, if x < (p : ℝ) then primeLogDefect p else 0)
        = ∑' p : ℕ, if (⌊x⌋₊ : ℝ) < (p : ℝ) then primeLogDefect p else 0 := by rw [htail_eq]
      _ ≤ 1 / (⌊x⌋₊ : ℝ) := tsum_primeLogDefect_gt_nat_le hN1
      _ = 2 / (2 * (⌊x⌋₊ : ℝ)) := by ring
      _ ≤ 2 / x := div_le_div_of_nonneg_left zero_le_two hx_pos hfl_gt.le
      _ ≤ 2 / Real.log x := div_le_div_of_nonneg_left zero_le_two hlogx_pos hlog_le_x
  rw [hrem_eq]
  calc |(mertensSecondSum x - Real.log (Real.log x) - meisselMertensConstant) -
          ∑' p : ℕ, if x < (p : ℝ) then primeLogDefect p else 0|
      ≤ |mertensSecondSum x - Real.log (Real.log x) - meisselMertensConstant| +
          |∑' p : ℕ, if x < (p : ℝ) then primeLogDefect p else 0| := abs_sub _ _
    _ ≤ 15 / Real.log x + 2 / Real.log x := by
        refine add_le_add (abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hx) ?_
        rw [abs_of_nonneg (tsum_primeLogDefect_gt_nonneg x)]
        exact htail_le
    _ = 17 / Real.log x := by ring

/-- As $x \to \infty$, the classical Mertens logarithmic remainder `mertensLogRem x` converges to
$0$. -/
theorem tendsto_mertensLogRem_atTop : Tendsto mertensLogRem atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_abs_mertensLogRem_le
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop Real.tendsto_log_atTop)
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  rw [Real.norm_eq_abs]
  exact hC x hx

/-- As $x \to \infty$, Nicolas's modified Mertens remainder `modifiedMertensRem x` converges to
$0$. -/
theorem tendsto_modifiedMertensRem_atTop : Tendsto modifiedMertensRem atTop (𝓝 0) := by
  have hlog_ratio := tendsto_log_div_log_of_tendsto_div_self Chebyshev.tendsto_theta_div_self_atTop
  have hlog_log_diff :
      Tendsto (fun x : ℝ ↦ Real.log (Real.log (Chebyshev.theta x)) - Real.log (Real.log x))
        atTop (𝓝 0) := by
    have hcomp :
        Tendsto (fun x : ℝ ↦ Real.log (Real.log (Chebyshev.theta x) / Real.log x))
          atTop (𝓝 0) := by
      rw [← Real.log_one]
      exact (Real.continuousAt_log one_ne_zero).tendsto.comp hlog_ratio
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    exact Real.log_div (Chebyshev.log_theta_pos_of_three_le hx).ne'
      (Real.log_pos (by linarith)).ne'
  have hsub :
      Tendsto (fun x : ℝ ↦
          mertensLogRem x - (Real.log (Real.log (Chebyshev.theta x)) - Real.log (Real.log x)))
        atTop (𝓝 0) := by
    simpa only [sub_zero] using tendsto_mertensLogRem_atTop.sub hlog_log_diff
  refine hsub.congr fun x ↦ ?_
  linarith [mertensLogRem_sub_modifiedMertensRem x]

/-- Prime-indexed modified Meissel–Mertens limit:
$\lim_{k \to \infty} \bigl(\sum_{j=0}^k \frac{1}{p_j} - \log\log\theta(p_k)\bigr) = B_1$. -/
theorem tendsto_sum_one_div_nth_prime_sub_log_log_theta :
    Tendsto (fun k : ℕ ↦
        (∑ j ∈ Finset.range (k + 1), 1 / (Nat.nth Nat.Prime j : ℝ)) -
          Real.log (Real.log (Chebyshev.theta (Nat.nth Nat.Prime k))))
      atTop (𝓝 meisselMertensConstant) := by
  have hQ : Tendsto (fun k : ℕ ↦ modifiedMertensRem (Nat.nth Nat.Prime k)) atTop (𝓝 0) :=
    tendsto_modifiedMertensRem_atTop.comp tendsto_nth_prime_real_atTop
  have htail :
      Tendsto (fun k : ℕ ↦
          ∑' p : ℕ, if (Nat.nth Nat.Prime k : ℝ) < (p : ℝ) then primeLogDefect p else 0)
        atTop (𝓝 0) := by
    refine squeeze_zero
      (fun k ↦ tsum_primeLogDefect_gt_nonneg (Nat.nth Nat.Prime k : ℝ))
      (fun k ↦ tsum_primeLogDefect_gt_nat_le (Nat.prime_nth_prime k).one_le) ?_
    exact (tendsto_inv_atTop_zero.comp tendsto_nth_prime_real_atTop).congr
      fun k ↦ (one_div _).symm
  have hsum := (hQ.add (tendsto_const_nhds (x := meisselMertensConstant))).add htail
  rw [zero_add, add_zero] at hsum
  refine hsum.congr fun k ↦ ?_
  have hbridge :=
    mertensLogSum_sub_mertensSecondSum_eq_sub_tsum_gt (Nat.cast_nonneg (Nat.nth Nat.Prime k))
  rw [← mertensSecondSum_nth_prime k, modifiedMertensRem_def]
  linarith

end StepConstancyAndBridge

end PaperLib.EulerProduct

/-! ### Canonical Open-Conjecture Predicates and Gronwall's Theorem -/

namespace PaperLib.Nat

open _root_.Nat

section RamanujanAndRobinConjectures

/-- **Ramanujan's asymptotic inequality** (open conjecture, equivalent to the Riemann Hypothesis):
there exists a threshold $n_0 \in \mathbb{N}$ such that every integer $n > n_0$ satisfies
$G(n) = \sigma_1(n) / (n \log\log n) < e^\gamma$, where $\gamma$ is the Euler–Mascheroni constant
(S. Ramanujan, *Highly composite numbers*, annotated by J.-L. Nicolas and G. Robin, Ramanujan J.
**1** (1997), 119–153; G. Robin, *Grandes valeurs de la fonction somme des diviseurs et hypothèse
de Riemann*, J. Math. Pures Appl. (9) **63** (1984), 187–213). -/
@[expose] def RamanujanInequality : Prop :=
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n → n.robinQuotient < Real.exp Real.eulerMascheroniConstant

/-- Definitional equality for `PaperLib.Nat.RamanujanInequality`. -/
theorem ramanujanInequality_def :
    RamanujanInequality =
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n → n.robinQuotient < Real.exp Real.eulerMascheroniConstant :=
  rfl

/-- Unfolding characterization of `PaperLib.Nat.RamanujanInequality`. -/
@[grind =]
theorem ramanujanInequality_iff :
    RamanujanInequality ↔
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n → n.robinQuotient < Real.exp Real.eulerMascheroniConstant :=
  Iff.rfl

/-- **Robin's inequality** (open conjecture, equivalent to the Riemann Hypothesis): every integer
$n > 5040$ satisfies $G(n) = \sigma_1(n) / (n \log\log n) < e^\gamma$, where $\gamma$ is the
Euler–Mascheroni constant (G. Robin, *Grandes valeurs de la fonction somme des diviseurs et
hypothèse de Riemann*, J. Math. Pures Appl. (9) **63** (1984), no. 2, 187–213). -/
@[expose] def RobinInequality : Prop :=
  ∀ n : ℕ, 5040 < n → n.robinQuotient < Real.exp Real.eulerMascheroniConstant

/-- Definitional equality for `PaperLib.Nat.RobinInequality`. -/
theorem robinInequality_def :
    RobinInequality =
      ∀ n : ℕ, 5040 < n → n.robinQuotient < Real.exp Real.eulerMascheroniConstant :=
  rfl

/-- Unfolding characterization of `PaperLib.Nat.RobinInequality`. -/
@[grind =]
theorem robinInequality_iff :
    RobinInequality ↔
      ∀ n : ℕ, 5040 < n → n.robinQuotient < Real.exp Real.eulerMascheroniConstant :=
  Iff.rfl

/-- Robin's explicit inequality ($n > 5040$) implies Ramanujan's asymptotic inequality with
threshold $n_0 = 5040$. -/
theorem RobinInequality.ramanujanInequality (h : RobinInequality) : RamanujanInequality :=
  ⟨5040, h⟩

end RamanujanAndRobinConjectures

section GronwallTheorem

private lemma val_le_of_strictMono_fin {m : ℕ} {g : Fin m → ℕ} (hg : StrictMono g) :
    ∀ i : Fin m, i.val ≤ g i := by
  intro ⟨a, ha⟩
  induction a with
  | zero => exact Nat.zero_le _
  | succ a ih =>
    have hlt : g ⟨a, Nat.lt_of_succ_lt ha⟩ < g ⟨a + 1, ha⟩ :=
      hg (Fin.mk_lt_mk.mpr (Nat.lt_succ_self a))
    have hprev : a ≤ g ⟨a, Nat.lt_of_succ_lt ha⟩ := ih (Nat.lt_of_succ_lt ha)
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hprev hlt)

private lemma nth_prime_le_orderEmbOfFin_of_prime {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime)
    (i : Fin #s) :
    Nat.nth Nat.Prime i.val ≤ s.orderEmbOfFin rfl i := by
  classical
  let e := s.orderEmbOfFin rfl
  have he_pr : ∀ j : Fin #s, (e j).Prime := fun j ↦ hs (e j) (orderEmbOfFin_mem s rfl j)
  have hg_mono : StrictMono (fun j : Fin #s ↦ Nat.count Nat.Prime (e j)) := fun j₁ j₂ hj ↦
    Nat.count_strict_mono (he_pr j₁) (e.strictMono hj)
  have hle_cnt : i.val ≤ Nat.count Nat.Prime (e i) := val_le_of_strictMono_fin hg_mono i
  calc Nat.nth Nat.Prime i.val
      ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime (e i)) :=
        Nat.nth_monotone Nat.infinite_setOfPred_prime hle_cnt
    _ = e i := Nat.nth_count (he_pr i)

private lemma abundancyIndex_lt_and_theta_le_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (n.abundancyIndex : ℝ) <
        Real.exp (EulerProduct.mertensLogSum (Nat.nth Nat.Prime (#n.primeFactors - 1))) ∧
      Chebyshev.theta (Nat.nth Nat.Prime (#n.primeFactors - 1)) ≤ Real.log (n : ℝ) := by
  set s := n.primeFactors
  have hs_pr : ∀ q ∈ s, q.Prime := fun _ hq ↦ prime_of_mem_primeFactors hq
  have hs_ne : s.Nonempty :=
    ⟨n.minFac, mem_primeFactors.mpr ⟨minFac_prime (by omega), minFac_dvd n, by omega⟩⟩
  have hk_pos : 1 ≤ #s := Finset.card_pos.mpr hs_ne
  set m : ℕ := #s - 1
  have hm_eq : #s = m + 1 := by omega
  let e := s.orderIsoOfFin hm_eq
  have hnth_le : ∀ i : Fin (m + 1), Nat.nth Nat.Prime i.val ≤ (e i : ℕ) := by
    intro i
    let i' : Fin #s := ⟨i.val, by omega⟩
    have h := nth_prime_le_orderEmbOfFin_of_prime hs_pr i'
    have heq : (e i : ℕ) = s.orderEmbOfFin rfl i' := by
      rw [Finset.coe_orderIsoOfFin_apply, Finset.orderEmbOfFin_apply, Finset.orderEmbOfFin_apply]
      rfl
    rwa [← heq] at h
  have hprod_euler :
      n.abundancyEulerProd ≤
        Real.exp (EulerProduct.mertensLogSum (Nat.nth Nat.Prime m)) := by
    rw [abundancyEulerProd_def, ← Finset.prod_coe_sort s, ← e.prod_comp]
    rw [EulerProduct.exp_mertensLogSum, ← Nat.primesLE_eq_filter_Icc_one, Nat.floor_natCast,
      primesLE_nth_prime_eq_image_range,
      Finset.prod_image fun _ _ _ _ h ↦ Nat.nth_injective Nat.infinite_setOfPred_prime h,
      ← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_le_prod₀
      (fun i _ ↦ (zero_lt_one.trans (one_lt_prime_div_pred (hs_pr (e i) (e i).property))).le)
      fun i _ ↦ nat_div_pred_le (Nat.prime_nth_prime i.val).two_le (hnth_le i)
  have hprod_nat : (∏ j ∈ Finset.range (m + 1), Nat.nth Nat.Prime j) ≤ n := by
    have hdvd : (∏ q ∈ s, q) ∣ n := prod_primeFactors_dvd n
    have hrad_le : (∏ q ∈ s, q) ≤ n := Nat.le_of_dvd (by omega) hdvd
    have hle_rad : (∏ j ∈ Finset.range (m + 1), Nat.nth Nat.Prime j) ≤ ∏ q ∈ s, q := by
      rw [← Fin.prod_univ_eq_prod_range, ← Finset.prod_coe_sort s, ← e.prod_comp]
      exact Finset.prod_le_prod fun i _ ↦ hnth_le i
    exact hle_rad.trans hrad_le
  have htheta_le : Chebyshev.theta (Nat.nth Nat.Prime m) ≤ Real.log (n : ℝ) := by
    have htheta_eq : Chebyshev.theta (Nat.nth Nat.Prime m) =
        Real.log ((∏ j ∈ Finset.range (m + 1), Nat.nth Nat.Prime j : ℕ) : ℝ) := by
      rw [Chebyshev.theta_eq_sum_primesLE_log, primesLE_nth_prime_eq_image_range,
        Finset.sum_image fun _ _ _ _ h ↦ Nat.nth_injective Nat.infinite_setOfPred_prime h,
        Nat.cast_prod,
        Real.log_prod fun j _ ↦ (Nat.cast_pos.mpr (Nat.prime_nth_prime j).pos).ne']
    have hprod_pos : 0 < ∏ j ∈ Finset.range (m + 1), Nat.nth Nat.Prime j :=
      Finset.prod_pos fun j _ ↦ (Nat.prime_nth_prime j).pos
    rw [htheta_eq]
    exact Real.log_le_log (Nat.cast_pos.mpr hprod_pos) (by exact_mod_cast hprod_nat)
  exact ⟨(abundancyIndex_lt_abundancyEulerProd_of_two_le hn).trans_le hprod_euler, htheta_le⟩

/-- **Gronwall's upper bound (1913)**: for every $\varepsilon > 0$, all sufficiently large integers
$n$ satisfy $G(n) < e^\gamma + \varepsilon$. -/
theorem eventually_robinQuotient_lt_add {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, n.robinQuotient < Real.exp Real.eulerMascheroniConstant + ε := by
  set γ := Real.eulerMascheroniConstant
  have hexp_lt :
      ∃ δ > 0, Real.exp (γ + δ) < Real.exp γ + ε := by
    have hcont : Continuous (fun t : ℝ ↦ Real.exp (γ + t)) :=
      Real.continuous_exp.comp (continuous_const.add continuous_id)
    have htend : Tendsto (fun t : ℝ ↦ Real.exp (γ + t)) (𝓝 0) (𝓝 (Real.exp γ)) := by
      simpa only [add_zero] using hcont.tendsto (0 : ℝ)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp
      (htend.eventually (gt_mem_nhds (lt_add_of_pos_right (Real.exp γ) hε)))
    refine ⟨δ / 2, half_pos hδ_pos, hball (y := δ / 2) ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
    linarith
  obtain ⟨δ, hδ_pos, hδ_exp⟩ := hexp_lt
  have hQ_ev :
      ∀ᶠ m : ℕ in atTop, EulerProduct.modifiedMertensRem (Nat.nth Nat.Prime m) < δ :=
    (EulerProduct.tendsto_modifiedMertensRem_atTop.comp tendsto_nth_prime_real_atTop).eventually
      (gt_mem_nhds hδ_pos)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hQ_ev
  set K : ℕ := max 1 M₀
  set A : ℝ := Real.exp (EulerProduct.mertensLogSum (Nat.nth Nat.Prime K))
  have hll_atTop : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hsmall_ev :
      ∀ᶠ n : ℕ in atTop, A / Real.log (Real.log (n : ℝ)) < Real.exp γ + ε := by
    have h0 : Tendsto (fun n : ℕ ↦ A / Real.log (Real.log (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hll_atTop
    exact h0.eventually (gt_mem_nhds (by positivity))
  filter_upwards [eventually_ge_atTop 3, hsmall_ev] with n hn3 hn_small
  obtain ⟨hab_lt, htheta_le⟩ := abundancyIndex_lt_and_theta_le_of_two_le (by omega : 2 ≤ n)
  set m : ℕ := #n.primeFactors - 1
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := by
    have hexp : Real.exp 1 < (n : ℝ) := by
      have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith [Real.exp_one_lt_d9]
    exact Real.log_pos ((Real.lt_log_iff_exp_lt (by positivity)).mpr hexp)
  rcases le_or_gt m K with hmK | hmK
  · have hmono_S :
        Real.exp (EulerProduct.mertensLogSum (Nat.nth Nat.Prime m)) ≤ A := by
      refine Real.exp_le_exp.mpr (EulerProduct.mertensLogSum_mono ?_)
      exact_mod_cast (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr hmK
    rw [robinQuotient_def]
    exact (div_lt_div_of_pos_right (hab_lt.trans_le hmono_S) hll_pos).trans hn_small
  · have hm1 : 1 ≤ m := (le_max_left 1 M₀).trans hmK.le
    have hmM₀ : M₀ ≤ m := (le_max_right 1 M₀).trans hmK.le
    have hpm3 : (3 : ℝ) ≤ (Nat.nth Nat.Prime m : ℝ) := by
      have h3 : 3 ≤ Nat.nth Nat.Prime m := by
        calc 3 = Nat.nth Nat.Prime 1 := Nat.nth_prime_one_eq_three.symm
          _ ≤ Nat.nth Nat.Prime m := (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr hm1
      exact_mod_cast h3
    have hlogθ_pos : 0 < Real.log (Chebyshev.theta (Nat.nth Nat.Prime m)) :=
      Chebyshev.log_theta_pos_of_three_le hpm3
    have hlogθ_le :
        Real.log (Chebyshev.theta (Nat.nth Nat.Prime m)) ≤ Real.log (Real.log (n : ℝ)) :=
      Real.log_le_log (Chebyshev.theta_pos (by linarith)) htheta_le
    have hexp_eq :
        Real.exp (EulerProduct.mertensLogSum (Nat.nth Nat.Prime m)) /
            Real.log (Chebyshev.theta (Nat.nth Nat.Prime m)) =
          Real.exp (γ + EulerProduct.modifiedMertensRem (Nat.nth Nat.Prime m)) := by
      rw [EulerProduct.mertensLogSum_eq_log_log_theta_add_modifiedMertensRem, add_assoc,
        Real.exp_add, Real.exp_log hlogθ_pos, mul_div_cancel_left₀ _ hlogθ_pos.ne']
    rw [robinQuotient_def]
    calc (n.abundancyIndex : ℝ) / Real.log (Real.log (n : ℝ))
        < Real.exp (EulerProduct.mertensLogSum (Nat.nth Nat.Prime m)) /
            Real.log (Real.log (n : ℝ)) :=
          div_lt_div_of_pos_right hab_lt hll_pos
      _ ≤ Real.exp (EulerProduct.mertensLogSum (Nat.nth Nat.Prime m)) /
            Real.log (Chebyshev.theta (Nat.nth Nat.Prime m)) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le hlogθ_pos hlogθ_le
      _ = Real.exp (γ + EulerProduct.modifiedMertensRem (Nat.nth Nat.Prime m)) := hexp_eq
      _ < Real.exp (γ + δ) := Real.exp_lt_exp.mpr (by linarith [hM₀ m hmM₀])
      _ < Real.exp γ + ε := hδ_exp

private lemma one_sub_mul_le_pow_of_le_one {u : ℝ} (hu1 : u ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * u ≤ (1 - u) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hmul : (1 - (k : ℝ) * u) * (1 - u) ≤ (1 - u) ^ k * (1 - u) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    nlinarith [sq_nonneg u]

private lemma tendsto_primeCounting_div_self :
    Tendsto (fun m : ℕ ↦ (m.primeCounting : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := Chebyshev.exists_abs_primeCounting_sub_div_log_le
  have hreal : Tendsto (fun x : ℝ ↦ (⌊x⌋₊.primeCounting : ℝ) / x) atTop (𝓝 0) := by
    have hupper :
        Tendsto (fun x : ℝ ↦ 1 / Real.log x + C / (Real.log x) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ 1 / Real.log x) atTop (𝓝 0) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop Real.tendsto_log_atTop
      have h2 : Tendsto (fun x : ℝ ↦ C / (Real.log x) ^ 2) atTop (𝓝 0) :=
        (tendsto_const_nhds (x := C)).div_atTop
          ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp Real.tendsto_log_atTop)
      simpa only [add_zero] using h1.add h2
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_nonneg (Nat.cast_nonneg _) hx.le
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      have hpi : (⌊x⌋₊.primeCounting : ℝ) ≤ x / Real.log x + C * x / (Real.log x) ^ 2 := by
        linarith [(abs_le.mp (hC x hx)).2]
      calc (⌊x⌋₊.primeCounting : ℝ) / x
          ≤ (x / Real.log x + C * x / (Real.log x) ^ 2) / x :=
            div_le_div_of_nonneg_right hpi hx_pos.le
        _ = 1 / Real.log x + C / (Real.log x) ^ 2 := by
            field_simp [hx_pos.ne']
  exact (hreal.comp tendsto_natCast_atTop_atTop).congr fun m ↦ by
    simp only [Function.comp_apply, Nat.floor_natCast]

/-- Along the least common multiples $\mathrm{lcm}(1, \dots, m)$, the Gronwall–Robin quotient
$G(\mathrm{lcm}(1, \dots, m))$ converges to $e^\gamma$ as $m \to \infty$. -/
theorem tendsto_robinQuotient_lcmUpto :
    Tendsto (fun m : ℕ ↦ (lcmUpto m).robinQuotient)
      atTop (𝓝 (Real.exp Real.eulerMascheroniConstant)) := by
  have hfac1 :
      Tendsto (fun m : ℕ ↦ Real.exp (EulerProduct.mertensLogSum (m : ℝ)) / Real.log (m : ℝ))
        atTop (𝓝 (Real.exp Real.eulerMascheroniConstant)) := by
    have hprod := EulerProduct.tendsto_prod_prime_div_sub_one_div_log.congr fun x ↦ by
      rw [← EulerProduct.exp_mertensLogSum]
    exact hprod.comp tendsto_natCast_atTop_atTop
  have hfac2 :
      Tendsto (fun m : ℕ ↦ Real.log (m : ℝ) / Real.log (Chebyshev.psi (m : ℝ))) atTop (𝓝 1) := by
    have hpsi_log := tendsto_log_div_log_of_tendsto_div_self Chebyshev.tendsto_psi_div_self_atTop
    have hinv := (hpsi_log.inv₀ one_ne_zero).congr fun x ↦ inv_div (Real.log (Chebyshev.psi x)) _
    rw [inv_one] at hinv
    exact hinv.comp tendsto_natCast_atTop_atTop
  have hfac3 :
      Tendsto (fun m : ℕ ↦
          ∏ p ∈ (lcmUpto m).primeFactors,
            (1 - 1 / (p : ℝ) ^ ((lcmUpto m).factorization p + 1)))
        atTop (𝓝 1) := by
    have hlo : Tendsto (fun m : ℕ ↦ 1 - (m.primeCounting : ℝ) * (1 / (m : ℝ))) atTop (𝓝 1) := by
      have h0 : Tendsto (fun m : ℕ ↦ (m.primeCounting : ℝ) * (1 / (m : ℝ))) atTop (𝓝 0) :=
        tendsto_primeCounting_div_self.congr fun m ↦ div_eq_mul_one_div _ _
      simpa only [sub_zero] using tendsto_const_nhds.sub h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hu1 : 1 / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast (by omega : 1 ≤ m))
      have h1sub : 0 ≤ 1 - 1 / (m : ℝ) := by linarith
      calc 1 - (m.primeCounting : ℝ) * (1 / (m : ℝ))
          ≤ (1 - 1 / (m : ℝ)) ^ m.primeCounting := one_sub_mul_le_pow_of_le_one hu1 _
        _ = ∏ _p ∈ (lcmUpto m).primeFactors, (1 - 1 / (m : ℝ)) := by
            rw [Finset.prod_const, primeFactors_lcmUpto, primesLE_card_eq_primeCounting]
        _ ≤ ∏ p ∈ (lcmUpto m).primeFactors,
              (1 - 1 / (p : ℝ) ^ ((lcmUpto m).factorization p + 1)) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ h1sub) fun p hp ↦ ?_
            have hp_pr : p.Prime := prime_of_mem_primeFactors hp
            rw [factorization_lcmUpto m hp_pr]
            have hlt : m < p ^ (p.log m + 1) := lt_pow_succ_log_self hp_pr.one_lt m
            have hle_div : 1 / (p : ℝ) ^ (p.log m + 1) ≤ 1 / (m : ℝ) :=
              one_div_le_one_div_of_le hm_pos (by exact_mod_cast hlt.le)
            linarith
    · filter_upwards [eventually_ge_atTop 2] with m _
      refine Finset.prod_le_one₀ (fun p hp ↦ ?_) (fun p _ ↦ ?_)
      · have hp_pr : p.Prime := prime_of_mem_primeFactors hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
        have hpow : (2 : ℝ) ≤ (p : ℝ) ^ ((lcmUpto m).factorization p + 1) := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (p : ℝ) ^ ((lcmUpto m).factorization p + 1) :=
                pow_le_pow_left₀ zero_le_two hp2 1 |>.trans
                  (pow_le_pow_right₀ (by linarith) (by omega))
        have hdiv : 1 / (p : ℝ) ^ ((lcmUpto m).factorization p + 1) ≤ 1 :=
          (div_le_one (by positivity)).mpr (by linarith)
        linarith
      · have hnn : 0 ≤ 1 / (p : ℝ) ^ ((lcmUpto m).factorization p + 1) := by positivity
        linarith
  have hprod_lim := (hfac1.mul hfac2).mul hfac3
  rw [mul_one, mul_one] at hprod_lim
  refine hprod_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 7] with m hm7
  have hm_log_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hlcm_ge : 8 ≤ lcmUpto m := by
    have h2 : 2 ^ 7 ≤ 2 ^ m := Nat.pow_le_pow_right two_pos hm7
    have h7 := Chebyshev.two_pow_le_lcmUpto hm7
    omega
  have hpsi_eq : Chebyshev.psi (m : ℝ) = Real.log (lcmUpto m : ℝ) := Chebyshev.psi_eq_log_lcmUpto m
  have hlog_psi_pos : 0 < Real.log (Chebyshev.psi (m : ℝ)) := by
    rw [hpsi_eq]
    have hexp : Real.exp 1 < (lcmUpto m : ℝ) := by
      have h8 : (8 : ℝ) ≤ (lcmUpto m : ℝ) := by exact_mod_cast hlcm_ge
      linarith [Real.exp_one_lt_d9]
    exact Real.log_pos ((Real.lt_log_iff_exp_lt (by positivity)).mpr hexp)
  have heuler_eq :
      (lcmUpto m).abundancyEulerProd = Real.exp (EulerProduct.mertensLogSum (m : ℝ)) := by
    rw [abundancyEulerProd_def, primeFactors_lcmUpto, Nat.primesLE_eq_filter_Icc_one,
      EulerProduct.exp_mertensLogSum, Nat.floor_natCast]
  rw [robinQuotient_def, cast_abundancyIndex_eq_abundancyEulerProd_mul (lcmUpto_ne_zero m),
    heuler_eq, ← hpsi_eq]
  field_simp [hm_log_pos.ne', hlog_psi_pos.ne']

/-- **Gronwall's lower oscillation (1913)**: for every $\varepsilon > 0$, infinitely many integers
$n$ satisfy $e^\gamma - \varepsilon < G(n)$. -/
theorem frequently_gt_sub_robinQuotient {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n : ℕ in atTop, Real.exp Real.eulerMascheroniConstant - ε < n.robinQuotient := by
  rw [Filter.frequently_atTop]
  intro N₀
  have hev := tendsto_robinQuotient_lcmUpto.eventually
    (lt_mem_nhds (sub_lt_self (Real.exp Real.eulerMascheroniConstant) hε))
  obtain ⟨M, hM⟩ := eventually_atTop.mp hev
  set m : ℕ := max M (max 7 N₀)
  have hm7 : 7 ≤ m := (le_max_left 7 N₀).trans (le_max_right M _)
  have hmN₀ : N₀ ≤ m := (le_max_right 7 N₀).trans (le_max_right M _)
  have hm_lt_pow : m ≤ 2 ^ m := m.lt_two_pow_self.le
  refine ⟨lcmUpto m, hmN₀.trans (hm_lt_pow.trans (Chebyshev.two_pow_le_lcmUpto hm7)),
    hM m (le_max_left M _)⟩

/-- The Gronwall–Robin quotient $n \mapsto G(n)$ is eventually bounded above along `atTop`. -/
theorem isBoundedUnder_le_robinQuotient :
    Filter.IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ n.robinQuotient) := by
  refine ⟨Real.exp Real.eulerMascheroniConstant + 1, ?_⟩
  rw [Filter.eventually_map]
  exact (eventually_robinQuotient_lt_add zero_lt_one).mono fun _ h ↦ h.le

/-- The Gronwall–Robin quotient $n \mapsto G(n)$ is cobounded under `(· ≤ ·)` along `atTop`. -/
theorem isCoboundedUnder_le_robinQuotient :
    Filter.IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ n.robinQuotient) := by
  refine ⟨0, fun a ha ↦ ?_⟩
  rw [Filter.eventually_map] at ha
  obtain ⟨N, hN⟩ := eventually_atTop.mp ha
  exact (robinQuotient_pos (le_max_left 3 N)).le.trans (hN (max 3 N) (le_max_right 3 N))

/-- **Gronwall's Theorem (1913)**:
$\limsup_{n \to \infty} \frac{\sigma_1(n)}{n \log\log n} = e^\gamma$. -/
theorem limsup_robinQuotient_eq_exp_eulerMascheroni :
    Filter.limsup (fun n : ℕ ↦ n.robinQuotient) atTop =
      Real.exp Real.eulerMascheroniConstant := by
  refine le_antisymm ?_ ?_
  · rw [Filter.limsup_le_iff isCoboundedUnder_le_robinQuotient isBoundedUnder_le_robinQuotient]
    intro y hy
    have h := eventually_robinQuotient_lt_add (sub_pos.mpr hy)
    exact h.mono fun _ hn ↦ by linarith
  · rw [Filter.le_limsup_iff isCoboundedUnder_le_robinQuotient isBoundedUnder_le_robinQuotient]
    intro y hy
    have h := frequently_gt_sub_robinQuotient (sub_pos.mpr hy)
    exact h.mono fun _ hn ↦ by linarith

end GronwallTheorem

end PaperLib.Nat

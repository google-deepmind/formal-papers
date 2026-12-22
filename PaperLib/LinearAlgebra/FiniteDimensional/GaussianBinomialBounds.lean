module

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Analytic Bounds and Asymptotics for Gaussian Binomial Coefficients

This module develops reusable real-analytic bounds and asymptotics for the Gaussian $q$-binomial
coefficients $\binom{n}{r}_q$ (`qBinom`) for real parameters $q > 1$ (and their $\mathbb{N}$-cast
specializations for $q \ge 2$):
- The Euler/$q$-Pochhammer reciprocal constant $C_q := \prod_{j=0}^{\infty} (1 - q^{-(j+1)})^{-1}$
  (`qBinomConst`), its convergence (`multipliable_qBinomConst`), partial-product lower bound
  (`prod_range_le_qBinomConst`), strict lower bound $C_q > 1$ (`one_lt_qBinomConst`), explicit
  exponential upper bound $C_q \le \exp(q / (q - 1)^2)$ (`qBinomConst_le_exp`), and asymptotic
  limit $\lim_{q \to \infty} C_q = 1$ (`tendsto_qBinomConst_atTop`).
- Product representations of $\binom{n}{r}_q$ (`qBinom_eq_prod_div_prod`,
  `qBinom_eq_pow_mul_prod_div_prod`), uniform two-sided bounds
  $q^{r(n-r)} \le \binom{n}{r}_q \le C_q q^{r(n-r)}$ (`pow_mul_sub_le_qBinom`,
  `qBinom_le_qBinomConst_mul_pow`, and their $\mathbb{N}$-cast counterparts), and uniform
  $(1 + o(1))$ convergence as $q \to \infty$ (`qBinom_uniform_bounds_atTop`).
- Total subspace-sum bounds and logarithmic asymptotics
  $\lim_{t \to \infty} t^{-2} \log_q \sum_{r=0}^t \binom{t}{r}_q = 1/4$
  (`pow_middle_le_sum_qBinom`, `sum_qBinom_le_mul_qBinomConst_mul_pow_middle`,
  `middle_le_logb_sum_qBinom`, `logb_sum_qBinom_le`, `tendsto_logb_sum_qBinom_div_sq`).
- Step ratio bound $\binom{t-1}{r}_q \le q^{-r} \binom{t}{r}_q$ (`qBinom_sub_one_le`) and the
  middle-layer asymptotic
  $\lim_{t \to \infty} (\binom{t}{\lfloor t/2 \rfloor}_q - t \binom{t-1}{\lfloor t/2 \rfloor}_q) /
  \binom{t}{\lfloor t/2 \rfloor}_q = 1$ (`one_sub_mul_qBinom_middle_le_sub`,
  `tendsto_qBinom_middle_sub_div`).
- Concrete evaluation and constant-bound witnesses at $q = 2$
  (`two_pow_four_le_qBinom_two_four_two`, `one_lt_qBinomConst_two`,
  `qBinomConst_two_le_exp_two`).

## Main declarations

- `qBinomConst`, `qBinomConst_def`: the Euler/$q$-Pochhammer reciprocal constant
  $C_q = \prod_{j=0}^{\infty} (1 - q^{-(j+1)})^{-1}$.
- `multipliable_qBinomConst`, `prod_range_le_qBinomConst`, `one_lt_qBinomConst`,
  `qBinomConst_pos`, `qBinomConst_le_exp`, `tendsto_qBinomConst_atTop`: convergence, bounds, and
  $q \to \infty$ limit of `qBinomConst`.
- `qBinom_nonneg`, `one_le_qBinom`, `qBinom_pos`, `qBinom_natCast`: nonnegativity, positivity, and
  natural-number cast compatibility for `qBinom`.
- `qBinom_eq_prod_div_prod`, `qBinom_eq_pow_mul_prod_div_prod`, `pow_mul_sub_le_qBinom`,
  `qBinom_le_qBinomConst_mul_pow`, `natCast_pow_mul_sub_le_qBinom`,
  `natCast_qBinom_le_qBinomConst_mul_pow`, `qBinom_uniform_bounds_atTop`: product formulas and
  uniform two-sided estimates.
- `pow_middle_le_sum_qBinom`, `sum_qBinom_le_mul_qBinomConst_mul_pow_middle`,
  `middle_le_logb_sum_qBinom`, `logb_sum_qBinom_le`, `tendsto_logb_sum_qBinom_div_sq`:
  total subspace-sum bounds and $1/4$ logarithmic growth rate.
- `qBinom_sub_one_le`, `one_sub_mul_qBinom_middle_le_sub`, `tendsto_qBinom_middle_sub_div`:
  dimension-decrement ratio bound and middle-layer asymptotic ratio.
- `two_pow_four_le_qBinom_two_four_two`, `one_lt_qBinomConst_two`,
  `qBinomConst_two_le_exp_two`: concrete witnesses at $q = 2$.

## References

* Simon R. Blackburn, Jessica Claridge, *The Capacity of a Finite Field Matrix Channel*,
  arXiv:2210.14100 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology

section QBinomConst

/-- The Euler/$q$-Pochhammer reciprocal constant
$C_q = \prod_{j=0}^{\infty} (1 - q^{-(j+1)})^{-1}$ governing the uniform upper bound on Gaussian
$q$-binomial coefficients for $q > 1$. -/
noncomputable def qBinomConst (q : ℝ) : ℝ :=
  ∏' j : ℕ, (1 - q⁻¹ ^ (j + 1))⁻¹

/-- Definitional unfolding of `qBinomConst` as an infinite product. -/
theorem qBinomConst_def (q : ℝ) :
    qBinomConst q = ∏' j : ℕ, (1 - q⁻¹ ^ (j + 1))⁻¹ := rfl

private lemma inv_pow_lt_one {q : ℝ} (hq : 1 < q) (k : ℕ) : q⁻¹ ^ (k + 1) < 1 := by
  have hinv_pos : 0 < q⁻¹ := inv_pos.mpr (zero_lt_one.trans hq)
  have hinv_lt : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  exact pow_lt_one₀ hinv_pos.le hinv_lt (Nat.succ_ne_zero k)

private lemma one_sub_inv_pow_pos {q : ℝ} (hq : 1 < q) (k : ℕ) : 0 < 1 - q⁻¹ ^ (k + 1) :=
  sub_pos.mpr (inv_pow_lt_one hq k)

private lemma one_lt_inv_one_sub_inv_pow {q : ℝ} (hq : 1 < q) (k : ℕ) :
    1 < (1 - q⁻¹ ^ (k + 1))⁻¹ := by
  have hpos : 0 < 1 - q⁻¹ ^ (k + 1) := one_sub_inv_pow_pos hq k
  have hlt : 1 - q⁻¹ ^ (k + 1) < 1 := by
    have : 0 < q⁻¹ ^ (k + 1) := pow_pos (inv_pos.mpr (zero_lt_one.trans hq)) _
    linarith
  exact one_lt_inv_iff₀.mpr ⟨hpos, hlt⟩

private lemma log_inv_one_sub_inv_pow_le {q : ℝ} (hq : 1 < q) (j : ℕ) :
    Real.log ((1 - q⁻¹ ^ (j + 1))⁻¹) ≤ (1 - q⁻¹)⁻¹ * q⁻¹ ^ (j + 1) := by
  have hqpos : 0 < q := zero_lt_one.trans hq
  have hinv_pos : 0 < q⁻¹ := inv_pos.mpr hqpos
  have hinv_lt : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hpow_le : q⁻¹ ^ (j + 1) ≤ q⁻¹ := by
    calc q⁻¹ ^ (j + 1) = q⁻¹ ^ j * q⁻¹ := pow_succ q⁻¹ j
      _ ≤ 1 * q⁻¹ :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hinv_pos.le hinv_lt.le) hinv_pos.le
      _ = q⁻¹ := one_mul _
  have hden_pos : 0 < 1 - q⁻¹ ^ (j + 1) := one_sub_inv_pow_pos hq j
  have h1_pos : 0 < 1 - q⁻¹ := sub_pos.mpr hinv_lt
  have hsub : (1 - q⁻¹ ^ (j + 1))⁻¹ - 1 = (1 - q⁻¹ ^ (j + 1))⁻¹ * q⁻¹ ^ (j + 1) := by
    calc (1 - q⁻¹ ^ (j + 1))⁻¹ - 1
        = (1 - q⁻¹ ^ (j + 1))⁻¹ * (1 - (1 - q⁻¹ ^ (j + 1))) := by
          rw [mul_sub, mul_one, inv_mul_cancel₀ hden_pos.ne']
      _ = (1 - q⁻¹ ^ (j + 1))⁻¹ * q⁻¹ ^ (j + 1) := by ring
  calc Real.log ((1 - q⁻¹ ^ (j + 1))⁻¹)
      ≤ (1 - q⁻¹ ^ (j + 1))⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hden_pos)
    _ = (1 - q⁻¹ ^ (j + 1))⁻¹ * q⁻¹ ^ (j + 1) := hsub
    _ ≤ (1 - q⁻¹)⁻¹ * q⁻¹ ^ (j + 1) := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hinv_pos.le _)
        exact inv_anti₀ h1_pos (by linarith)

private lemma hasSum_geom_bound {q : ℝ} (hq : 1 < q) :
    HasSum (fun j : ℕ ↦ (1 - q⁻¹)⁻¹ * q⁻¹ ^ (j + 1)) (q / (q - 1) ^ 2) := by
  have hqpos : 0 < q := zero_lt_one.trans hq
  have hinv_nonneg : 0 ≤ q⁻¹ := (inv_pos.mpr hqpos).le
  have hinv_lt : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hgeom : HasSum (fun j : ℕ ↦ q⁻¹ ^ j) (1 - q⁻¹)⁻¹ :=
    hasSum_geometric_of_lt_one hinv_nonneg hinv_lt
  have hmul : HasSum (fun j : ℕ ↦ ((1 - q⁻¹)⁻¹ * q⁻¹) * q⁻¹ ^ j)
      (((1 - q⁻¹)⁻¹ * q⁻¹) * (1 - q⁻¹)⁻¹) := hgeom.mul_left _
  have hval : ((1 - q⁻¹)⁻¹ * q⁻¹) * (1 - q⁻¹)⁻¹ = q / (q - 1) ^ 2 := by
    have hq0 : q ≠ 0 := hqpos.ne'
    have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq.ne'
    field_simp [hq0, hq1]
  rw [hval] at hmul
  refine hmul.congr_fun fun j ↦ ?_
  rw [pow_succ', mul_assoc]

private lemma summable_log_qBinomConst {q : ℝ} (hq : 1 < q) :
    Summable (fun j : ℕ ↦ Real.log ((1 - q⁻¹ ^ (j + 1))⁻¹)) := by
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (log_inv_one_sub_inv_pow_le hq)
    (hasSum_geom_bound hq).summable
  exact Real.log_nonneg (one_lt_inv_one_sub_inv_pow hq j).le

/-- For every real $q > 1$, the infinite product defining `qBinomConst q` converges. -/
theorem multipliable_qBinomConst {q : ℝ} (hq : 1 < q) :
    Multipliable (fun j : ℕ ↦ (1 - q⁻¹ ^ (j + 1))⁻¹) :=
  Real.multipliable_of_summable_log (fun j ↦ inv_pos.mpr (one_sub_inv_pow_pos hq j))
    (summable_log_qBinomConst hq)

/-- For every real $q > 1$ and $r \in \mathbb{N}$, the finite prefix product
$\prod_{j=0}^{r-1} (1 - q^{-(j+1)})^{-1}$ is bounded above by `qBinomConst q`. -/
theorem prod_range_le_qBinomConst {q : ℝ} (hq : 1 < q) (r : ℕ) :
    ∏ j ∈ Finset.range r, (1 - q⁻¹ ^ (j + 1))⁻¹ ≤ qBinomConst q := by
  rw [qBinomConst_def]
  exact (multipliable_qBinomConst hq).prod_le_tprod_of_nonneg
    (fun j _ ↦ (inv_pos.mpr (one_sub_inv_pow_pos hq j)).le)
    (fun j _ ↦ (one_lt_inv_one_sub_inv_pow hq j).le)

/-- For every real $q > 1$, the Euler/$q$-Pochhammer reciprocal constant satisfies
$1 < C_q$. -/
theorem one_lt_qBinomConst {q : ℝ} (hq : 1 < q) : 1 < qBinomConst q := by
  have h1 : 1 < (1 - q⁻¹ ^ (0 + 1))⁻¹ := one_lt_inv_one_sub_inv_pow hq 0
  have h2 : ∏ j ∈ Finset.range 1, (1 - q⁻¹ ^ (j + 1))⁻¹ ≤ qBinomConst q :=
    prod_range_le_qBinomConst hq 1
  rw [Finset.prod_range_one] at h2
  exact h1.trans_le h2

/-- For every real $q > 1$, the Euler/$q$-Pochhammer reciprocal constant is strictly positive. -/
theorem qBinomConst_pos {q : ℝ} (hq : 1 < q) : 0 < qBinomConst q :=
  zero_lt_one.trans (one_lt_qBinomConst hq)

/-- For every real $q > 1$, the Euler/$q$-Pochhammer reciprocal constant satisfies the explicit
exponential upper bound $C_q \le \exp(q / (q - 1)^2)$. -/
theorem qBinomConst_le_exp {q : ℝ} (hq : 1 < q) :
    qBinomConst q ≤ Real.exp (q / (q - 1) ^ 2) := by
  have hexp : Real.exp (∑' j : ℕ, Real.log ((1 - q⁻¹ ^ (j + 1))⁻¹)) = qBinomConst q := by
    rw [qBinomConst_def]
    exact Real.rexp_tsum_eq_tprod (fun j ↦ inv_pos.mpr (one_sub_inv_pow_pos hq j))
      (summable_log_qBinomConst hq)
  rw [← hexp]
  apply Real.exp_le_exp.mpr
  rw [← (hasSum_geom_bound hq).tsum_eq]
  exact (summable_log_qBinomConst hq).tsum_le_tsum (log_inv_one_sub_inv_pow_le hq)
    (hasSum_geom_bound hq).summable

/-- As $q \to \infty$, the Euler/$q$-Pochhammer reciprocal constant converges to $1$. -/
theorem tendsto_qBinomConst_atTop : Tendsto qBinomConst atTop (nhds 1) := by
  have hzero : Tendsto (fun q : ℝ ↦ q / (q - 1) ^ 2) atTop (nhds 0) := by
    have hupper : Tendsto (fun q : ℝ ↦ (2 : ℝ) * (q - 1)⁻¹) atTop (nhds 0) := by
      have hsub : Tendsto (fun q : ℝ ↦ q - 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-1) tendsto_id
      simpa using (tendsto_inv_atTop_zero.comp hsub).const_mul (2 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with q hq
      positivity
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with q hq
      have hqm1 : 0 < q - 1 := by linarith
      rw [div_le_iff₀ (sq_pos_of_pos hqm1)]
      have hinv : (q - 1)⁻¹ * (q - 1) ^ 2 = q - 1 := by
        field_simp [hqm1.ne']
      rw [mul_assoc, hinv]
      linarith
  have hexp : Tendsto (fun q : ℝ ↦ Real.exp (q / (q - 1) ^ 2)) atTop (nhds 1) := by
    simpa [Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp hzero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with q hq
    exact (one_lt_qBinomConst hq).le
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with q hq
    exact qBinomConst_le_exp hq

end QBinomConst

section QBinomProductAndUniformBounds

/-- For every real $q \ge 0$ and all $n, r \in \mathbb{N}$, $\binom{n}{r}_q \ge 0$. -/
theorem qBinom_nonneg {q : ℝ} (hq : 0 ≤ q) (n r : ℕ) : 0 ≤ qBinom q n r := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => simp
    | succ r => simp
  | succ n ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [qBinom_succ_succ]
      exact add_nonneg (mul_nonneg (pow_nonneg hq _) (ih (r + 1))) (ih r)

/-- For every real $q \ge 0$ and $r \le n$, $\binom{n}{r}_q \ge 1$. -/
theorem one_le_qBinom {q : ℝ} (hq : 0 ≤ q) {n r : ℕ} (hr : r ≤ n) : 1 ≤ qBinom q n r := by
  induction n generalizing r with
  | zero =>
    obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hr
    simp
  | succ n ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [qBinom_succ_succ]
      have hterm : 0 ≤ q ^ (r + 1) * qBinom q n (r + 1) :=
        mul_nonneg (pow_nonneg hq _) (qBinom_nonneg hq n (r + 1))
      linarith [ih (Nat.le_of_succ_le_succ hr)]

/-- For every real $q \ge 0$ and $r \le n$, $\binom{n}{r}_q > 0$. -/
theorem qBinom_pos {q : ℝ} (hq : 0 ≤ q) {n r : ℕ} (hr : r ≤ n) : 0 < qBinom q n r :=
  zero_lt_one.trans_le (one_le_qBinom hq hr)

/-- Natural-number casts commute with Gaussian $q$-binomial coefficients into any semiring $R$. -/
theorem qBinom_natCast {R : Type*} [Semiring R] (q n r : ℕ) :
    ((qBinom q n r : ℕ) : R) = qBinom (q : R) n r :=
  RingHom.map_qBinom (Nat.castRingHom R) q n r

/-- Classical product representation of the Gaussian $q$-binomial coefficient for real $q > 1$ and
$r \le n$: $\binom{n}{r}_q = \prod_{j=0}^{r-1} (q^{n-j} - 1) / \prod_{j=0}^{r-1} (q^{j+1} - 1)$. -/
theorem qBinom_eq_prod_div_prod {q : ℝ} (hq : 1 < q) {n r : ℕ} (hr : r ≤ n) :
    qBinom q n r =
      (∏ j ∈ Finset.range r, (q ^ (n - j) - 1)) /
        (∏ j ∈ Finset.range r, (q ^ (j + 1) - 1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hrn : r ≤ n := Nat.le_of_succ_le hr
    have hstep := qBinom_mul_pow_sub_one_ring q n r
    have hden_pos : 0 < q ^ (r + 1) - 1 :=
      sub_pos.mpr (one_lt_pow₀ hq (Nat.succ_ne_zero r))
    have hprod_ne : (∏ j ∈ Finset.range r, (q ^ (j + 1) - 1)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j _
      exact (sub_pos.mpr (one_lt_pow₀ hq (Nat.succ_ne_zero j))).ne'
    have hq_succ : qBinom q n (r + 1) = qBinom q n r * (q ^ (n - r) - 1) / (q ^ (r + 1) - 1) := by
      rw [eq_div_iff hden_pos.ne']
      exact hstep
    rw [hq_succ, ih hrn, Finset.prod_range_succ, Finset.prod_range_succ]
    field_simp [hden_pos.ne', hprod_ne]

private lemma sum_sub_eq_mul_add_sum_succ {n r : ℕ} (hr : r ≤ n) :
    ∑ j ∈ Finset.range r, (n - j) = r * (n - r) + ∑ j ∈ Finset.range r, (j + 1) := by
  calc ∑ j ∈ Finset.range r, (n - j)
      = ∑ j ∈ Finset.range r, (n - (r - 1 - j)) := by
        simpa using (Finset.sum_range_reflect (fun j ↦ n - j) r).symm
    _ = ∑ j ∈ Finset.range r, ((n - r) + (j + 1)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjr : j < r := Finset.mem_range.mp hj
        omega
    _ = r * (n - r) + ∑ j ∈ Finset.range r, (j + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Normalized product representation of the Gaussian $q$-binomial coefficient for real $q > 1$ and
$r \le n$:
$\binom{n}{r}_q = q^{r(n-r)} \prod_{j=0}^{r-1} (1 - q^{-(n-j)}) /
\prod_{j=0}^{r-1} (1 - q^{-(j+1)})$. -/
theorem qBinom_eq_pow_mul_prod_div_prod {q : ℝ} (hq : 1 < q) {n r : ℕ} (hr : r ≤ n) :
    qBinom q n r =
      q ^ (r * (n - r)) *
        (∏ j ∈ Finset.range r, (1 - q⁻¹ ^ (n - j))) /
        (∏ j ∈ Finset.range r, (1 - q⁻¹ ^ (j + 1))) := by
  have hqpos : 0 < q := zero_lt_one.trans hq
  have hfactor : ∀ m : ℕ, q ^ m - 1 = q ^ m * (1 - q⁻¹ ^ m) := fun m ↦ by
    rw [mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ hqpos.ne', one_pow]
  have hnum : ∏ j ∈ Finset.range r, (q ^ (n - j) - 1) =
      q ^ (∑ j ∈ Finset.range r, (n - j)) * ∏ j ∈ Finset.range r, (1 - q⁻¹ ^ (n - j)) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ hfactor (n - j)
  have hden : ∏ j ∈ Finset.range r, (q ^ (j + 1) - 1) =
      q ^ (∑ j ∈ Finset.range r, (j + 1)) * ∏ j ∈ Finset.range r, (1 - q⁻¹ ^ (j + 1)) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ hfactor (j + 1)
  have hpow_ne : q ^ (∑ j ∈ Finset.range r, (j + 1)) ≠ 0 := (pow_pos hqpos _).ne'
  have hden2_ne : (∏ j ∈ Finset.range r, (1 - q⁻¹ ^ (j + 1))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact (one_sub_inv_pow_pos hq j).ne'
  rw [qBinom_eq_prod_div_prod hq hr, hnum, hden, sum_sub_eq_mul_add_sum_succ hr, pow_add]
  field_simp [hpow_ne, hden2_ne]

/-- Uniform lower bound for real Gaussian $q$-binomial coefficients: for $q > 1$ and $r \le n$,
$q^{r(n-r)} \le \binom{n}{r}_q$. -/
theorem pow_mul_sub_le_qBinom {q : ℝ} (hq : 1 < q) {n r : ℕ} (hr : r ≤ n) :
    q ^ (r * (n - r)) ≤ qBinom q n r := by
  have hqpos : 0 < q := zero_lt_one.trans hq
  have hinv_pos : 0 < q⁻¹ := inv_pos.mpr hqpos
  have hinv_le : q⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ hq).le
  rw [qBinom_eq_pow_mul_prod_div_prod hq hr]
  have hden_pos : 0 < ∏ j ∈ Finset.range r, (1 - q⁻¹ ^ (j + 1)) :=
    Finset.prod_pos fun j _ ↦ one_sub_inv_pow_pos hq j
  have hrefl : ∏ j ∈ Finset.range r, (1 - q⁻¹ ^ (n - j)) =
      ∏ j ∈ Finset.range r, (1 - q⁻¹ ^ (n - r + (j + 1))) := by
    calc ∏ j ∈ Finset.range r, (1 - q⁻¹ ^ (n - j))
        = ∏ j ∈ Finset.range r, (1 - q⁻¹ ^ (n - (r - 1 - j))) := by
          simpa using (Finset.prod_range_reflect (fun j ↦ 1 - q⁻¹ ^ (n - j)) r).symm
      _ = ∏ j ∈ Finset.range r, (1 - q⁻¹ ^ (n - r + (j + 1))) := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hjr : j < r := Finset.mem_range.mp hj
          congr 2
          omega
  have hprod_le : ∏ j ∈ Finset.range r, (1 - q⁻¹ ^ (j + 1)) ≤
      ∏ j ∈ Finset.range r, (1 - q⁻¹ ^ (n - j)) := by
    rw [hrefl]
    refine Finset.prod_le_prod₀ (fun j _ ↦ (one_sub_inv_pow_pos hq j).le) fun j _ ↦ ?_
    have hpow : q⁻¹ ^ (n - r + (j + 1)) ≤ q⁻¹ ^ (j + 1) :=
      pow_le_pow_of_le_one hinv_pos.le hinv_le (Nat.le_add_left (j + 1) (n - r))
    linarith
  rw [le_div_iff₀ hden_pos]
  exact mul_le_mul_of_nonneg_left hprod_le (pow_nonneg hqpos.le _)

/-- Uniform upper bound for real Gaussian $q$-binomial coefficients: for $q > 1$ and $r \le n$,
$\binom{n}{r}_q \le C_q \, q^{r(n-r)}$. -/
theorem qBinom_le_qBinomConst_mul_pow {q : ℝ} (hq : 1 < q) {n r : ℕ} (hr : r ≤ n) :
    qBinom q n r ≤ qBinomConst q * q ^ (r * (n - r)) := by
  have hqpos : 0 < q := zero_lt_one.trans hq
  have hinv_nonneg : 0 ≤ q⁻¹ := (inv_pos.mpr hqpos).le
  rw [qBinom_eq_pow_mul_prod_div_prod hq hr]
  have hden_pos : 0 < ∏ j ∈ Finset.range r, (1 - q⁻¹ ^ (j + 1)) :=
    Finset.prod_pos fun j _ ↦ one_sub_inv_pow_pos hq j
  have hnum_le : ∏ j ∈ Finset.range r, (1 - q⁻¹ ^ (n - j)) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun j hj ↦ ?_) (fun j _ ↦ ?_)
    · have hjr : j < r := Finset.mem_range.mp hj
      have hnj : 1 ≤ n - j := by omega
      have hlt : q⁻¹ ^ (n - j) < 1 :=
        pow_lt_one₀ hinv_nonneg (inv_lt_one_of_one_lt₀ hq) (by omega)
      linarith
    · linarith [pow_nonneg hinv_nonneg (n - j)]
  calc q ^ (r * (n - r)) * (∏ j ∈ Finset.range r, (1 - q⁻¹ ^ (n - j))) /
        (∏ j ∈ Finset.range r, (1 - q⁻¹ ^ (j + 1)))
      ≤ q ^ (r * (n - r)) * 1 / (∏ j ∈ Finset.range r, (1 - q⁻¹ ^ (j + 1))) := by
        apply div_le_div_of_nonneg_right _ hden_pos.le
        exact mul_le_mul_of_nonneg_left hnum_le (pow_nonneg hqpos.le _)
    _ = (∏ j ∈ Finset.range r, (1 - q⁻¹ ^ (j + 1))⁻¹) * q ^ (r * (n - r)) := by
        rw [mul_one, div_eq_mul_inv, Finset.prod_inv_distrib, mul_comm]
    _ ≤ qBinomConst q * q ^ (r * (n - r)) :=
        mul_le_mul_of_nonneg_right (prod_range_le_qBinomConst hq r) (pow_nonneg hqpos.le _)

/-- Natural-number cast lower bound: for $q \in \mathbb{N}$ with $q \ge 2$ and $r \le n$,
$q^{r(n-r)} \le \binom{n}{r}_q$ in $\mathbb{R}$. -/
theorem natCast_pow_mul_sub_le_qBinom {q : ℕ} (hq : 2 ≤ q) {n r : ℕ} (hr : r ≤ n) :
    (q : ℝ) ^ (r * (n - r)) ≤ ((qBinom q n r : ℕ) : ℝ) := by
  have hq' : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  rw [qBinom_natCast]
  exact pow_mul_sub_le_qBinom hq' hr

/-- Natural-number cast upper bound: for $q \in \mathbb{N}$ with $q \ge 2$ and $r \le n$,
$\binom{n}{r}_q \le C_q \, q^{r(n-r)}$ in $\mathbb{R}$. -/
theorem natCast_qBinom_le_qBinomConst_mul_pow {q : ℕ} (hq : 2 ≤ q) {n r : ℕ} (hr : r ≤ n) :
    ((qBinom q n r : ℕ) : ℝ) ≤ qBinomConst (q : ℝ) * (q : ℝ) ^ (r * (n - r)) := by
  have hq' : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  rw [qBinom_natCast]
  exact qBinom_le_qBinomConst_mul_pow hq' hr

/-- Uniform $(1 + o(1))$ convergence of Gaussian $q$-binomial coefficients as $q \to \infty$:
for every $\varepsilon > 0$ there exists $Q > 1$ such that for all $q \ge Q$ and all $r \le n$,
$q^{r(n-r)} \le \binom{n}{r}_q \le (1 + \varepsilon) q^{r(n-r)}$. -/
theorem qBinom_uniform_bounds_atTop :
    ∀ ε > (0 : ℝ), ∃ Q > (1 : ℝ), ∀ q ≥ Q, ∀ n r : ℕ, r ≤ n →
      q ^ (r * (n - r)) ≤ qBinom q n r ∧ qBinom q n r ≤ (1 + ε) * q ^ (r * (n - r)) := by
  intro ε hε
  have hev : ∀ᶠ q : ℝ in atTop, qBinomConst q < 1 + ε :=
    tendsto_qBinomConst_atTop.eventually (gt_mem_nhds (by linarith))
  rw [eventually_atTop] at hev
  obtain ⟨Q₀, hQ₀⟩ := hev
  refine ⟨max Q₀ 2, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun q hq n r hr ↦ ?_⟩
  have hq1 : 1 < q := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hq)
  have hqQ₀ : Q₀ ≤ q := (le_max_left _ _).trans hq
  refine ⟨pow_mul_sub_le_qBinom hq1 hr, ?_⟩
  calc qBinom q n r
      ≤ qBinomConst q * q ^ (r * (n - r)) := qBinom_le_qBinomConst_mul_pow hq1 hr
    _ ≤ (1 + ε) * q ^ (r * (n - r)) :=
        mul_le_mul_of_nonneg_right (hQ₀ q hqQ₀).le (pow_nonneg (zero_lt_one.trans hq1).le _)

end QBinomProductAndUniformBounds

section QBinomSumAndMiddleLayer

private lemma mul_sub_le_middle {t r : ℕ} (hr : r ≤ t) :
    r * (t - r) ≤ (t / 2) * (t - t / 2) := by
  have hm : t / 2 ≤ t := Nat.div_le_self t 2
  have h2m_le : 2 * (t / 2) ≤ t := Nat.mul_div_le t 2
  have ht_le : t ≤ 2 * (t / 2) + 1 := by omega
  zify [hr, hm]
  rcases le_or_gt r (t / 2) with hrm | hmr
  · have h1 : (0 : ℤ) ≤ (t / 2 : ℕ) - r := by omega
    have h2 : (0 : ℤ) ≤ (t : ℤ) - (t / 2 : ℕ) - r := by omega
    nlinarith
  · have h1 : (0 : ℤ) ≤ (r : ℤ) - (t / 2 : ℕ) := by omega
    have h2 : (0 : ℤ) ≤ (r : ℤ) + (t / 2 : ℕ) - t := by omega
    nlinarith

private lemma middle_le_sq_div_four (t : ℕ) :
    (((t / 2) * (t - t / 2) : ℕ) : ℝ) ≤ (t : ℝ) ^ 2 / 4 := by
  set m := t / 2
  have hm : m ≤ t := Nat.div_le_self t 2
  have hnat : 4 * (m * (t - m)) ≤ t ^ 2 := by
    zify [hm]
    nlinarith [sq_nonneg ((t : ℤ) - 2 * m)]
  have hreal : (4 : ℝ) * ((m * (t - m) : ℕ) : ℝ) ≤ (t : ℝ) ^ 2 := by
    exact_mod_cast hnat
  linarith

private lemma sq_div_four_sub_le_middle (t : ℕ) :
    (t : ℝ) ^ 2 / 4 - 1 / 4 ≤ (((t / 2) * (t - t / 2) : ℕ) : ℝ) := by
  have hm : t / 2 ≤ t := Nat.div_le_self t 2
  have h2m : 2 * (t / 2) ≤ t := Nat.mul_div_le t 2
  have ht : t ≤ 2 * (t / 2) + 1 := by omega
  have hnat : t ^ 2 ≤ 4 * ((t / 2) * (t - t / 2)) + 1 := by
    zify [hm]
    have hdiff : (t : ℤ) - 2 * (t / 2 : ℕ) = 0 ∨ (t : ℤ) - 2 * (t / 2 : ℕ) = 1 := by omega
    rcases hdiff with h | h <;> nlinarith
  have hreal : (t : ℝ) ^ 2 ≤ (4 : ℝ) * (((t / 2) * (t - t / 2) : ℕ) : ℝ) + 1 := by
    exact_mod_cast hnat
  linarith

/-- Lower bound for the total subspace-counting sum: for $q > 1$ and $t \in \mathbb{N}$,
$q^{\lfloor t/2 \rfloor (t - \lfloor t/2 \rfloor)} \le \sum_{r=0}^t \binom{t}{r}_q$. -/
theorem pow_middle_le_sum_qBinom {q : ℝ} (hq : 1 < q) (t : ℕ) :
    q ^ ((t / 2) * (t - t / 2)) ≤ ∑ r ∈ Finset.range (t + 1), qBinom q t r := by
  have hm : t / 2 ≤ t := Nat.div_le_self t 2
  calc q ^ ((t / 2) * (t - t / 2))
      ≤ qBinom q t (t / 2) := pow_mul_sub_le_qBinom hq hm
    _ ≤ ∑ r ∈ Finset.range (t + 1), qBinom q t r :=
        Finset.single_le_sum (fun r _ ↦ qBinom_nonneg (zero_lt_one.trans hq).le t r)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))

/-- Upper bound for the total subspace-counting sum: for $q > 1$ and $t \in \mathbb{N}$,
$\sum_{r=0}^t \binom{t}{r}_q \le (t + 1) C_q q^{\lfloor t/2 \rfloor (t - \lfloor t/2 \rfloor)}$. -/
theorem sum_qBinom_le_mul_qBinomConst_mul_pow_middle {q : ℝ} (hq : 1 < q) (t : ℕ) :
    ∑ r ∈ Finset.range (t + 1), qBinom q t r ≤
      (t + 1 : ℝ) * qBinomConst q * q ^ ((t / 2) * (t - t / 2)) := by
  have hCpos : 0 < qBinomConst q := qBinomConst_pos hq
  calc ∑ r ∈ Finset.range (t + 1), qBinom q t r
      ≤ ∑ _r ∈ Finset.range (t + 1), qBinomConst q * q ^ ((t / 2) * (t - t / 2)) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hrt : r ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        calc qBinom q t r
            ≤ qBinomConst q * q ^ (r * (t - r)) := qBinom_le_qBinomConst_mul_pow hq hrt
          _ ≤ qBinomConst q * q ^ ((t / 2) * (t - t / 2)) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le (mul_sub_le_middle hrt)) hCpos.le
    _ = (t + 1 : ℝ) * qBinomConst q * q ^ ((t / 2) * (t - t / 2)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
          mul_assoc]

/-- Base-$q$ logarithmic lower bound for the total subspace-counting sum: for $q > 1$ and
$t \in \mathbb{N}$,
$\lfloor t/2 \rfloor (t - \lfloor t/2 \rfloor) \le \log_q \sum_{r=0}^t \binom{t}{r}_q$. -/
theorem middle_le_logb_sum_qBinom {q : ℝ} (hq : 1 < q) (t : ℕ) :
    (((t / 2) * (t - t / 2) : ℕ) : ℝ) ≤
      Real.logb q (∑ r ∈ Finset.range (t + 1), qBinom q t r) := by
  have hqpos : 0 < q := zero_lt_one.trans hq
  have hpow_pos : 0 < q ^ ((t / 2) * (t - t / 2)) := pow_pos hqpos _
  calc (((t / 2) * (t - t / 2) : ℕ) : ℝ)
      = Real.logb q (q ^ ((t / 2) * (t - t / 2))) := by
        rw [Real.logb_pow, Real.logb_self_eq_one hq, mul_one]
    _ ≤ Real.logb q (∑ r ∈ Finset.range (t + 1), qBinom q t r) :=
        Real.logb_le_logb_of_le hq hpow_pos (pow_middle_le_sum_qBinom hq t)

/-- Base-$q$ logarithmic upper bound for the total subspace-counting sum: for $q > 1$ and
$t \in \mathbb{N}$,
$\log_q \sum_{r=0}^t \binom{t}{r}_q \le t^2 / 4 + \log_q((t + 1) C_q)$. -/
theorem logb_sum_qBinom_le {q : ℝ} (hq : 1 < q) (t : ℕ) :
    Real.logb q (∑ r ∈ Finset.range (t + 1), qBinom q t r) ≤
      (t : ℝ) ^ 2 / 4 + Real.logb q ((t + 1 : ℝ) * qBinomConst q) := by
  have hqpos : 0 < q := zero_lt_one.trans hq
  have hpow_pos : 0 < q ^ ((t / 2) * (t - t / 2)) := pow_pos hqpos _
  have hsum_pos : 0 < ∑ r ∈ Finset.range (t + 1), qBinom q t r :=
    hpow_pos.trans_le (pow_middle_le_sum_qBinom hq t)
  have hcoeff_pos : 0 < (t + 1 : ℝ) * qBinomConst q :=
    mul_pos (by positivity) (qBinomConst_pos hq)
  calc Real.logb q (∑ r ∈ Finset.range (t + 1), qBinom q t r)
      ≤ Real.logb q (((t + 1 : ℝ) * qBinomConst q) * q ^ ((t / 2) * (t - t / 2))) :=
        Real.logb_le_logb_of_le hq hsum_pos (sum_qBinom_le_mul_qBinomConst_mul_pow_middle hq t)
    _ = Real.logb q ((t + 1 : ℝ) * qBinomConst q) +
          Real.logb q (q ^ ((t / 2) * (t - t / 2))) :=
        Real.logb_mul hcoeff_pos.ne' hpow_pos.ne'
    _ = (((t / 2) * (t - t / 2) : ℕ) : ℝ) + Real.logb q ((t + 1 : ℝ) * qBinomConst q) := by
        rw [Real.logb_pow, Real.logb_self_eq_one hq, mul_one, add_comm]
    _ ≤ (t : ℝ) ^ 2 / 4 + Real.logb q ((t + 1 : ℝ) * qBinomConst q) :=
        add_le_add_left (middle_le_sq_div_four t) _

/-- Logarithmic growth rate of the total subspace-counting sum: for every real $q > 1$,
$\lim_{t \to \infty} t^{-2} \log_q \sum_{r=0}^t \binom{t}{r}_q = 1/4$. -/
theorem tendsto_logb_sum_qBinom_div_sq {q : ℝ} (hq : 1 < q) :
    Tendsto (fun t : ℕ ↦ Real.logb q (∑ r ∈ Finset.range (t + 1), qBinom q t r) / (t : ℝ) ^ 2)
      atTop (nhds (1 / 4)) := by
  have hlogq : 0 < Real.log q := Real.log_pos hq
  have hCpos : 0 < qBinomConst q := qBinomConst_pos hq
  have hinv_nat : Tendsto (fun t : ℕ ↦ ((t : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hinv_sq : Tendsto (fun t : ℕ ↦ ((t : ℝ) ^ 2)⁻¹) atTop (nhds 0) := by
    have h := hinv_nat.mul hinv_nat
    simpa [mul_zero, sq, mul_inv] using h
  have hlower : Tendsto (fun t : ℕ ↦ (1 : ℝ) / 4 - (1 / 4) * ((t : ℝ) ^ 2)⁻¹)
      atTop (nhds (1 / 4)) := by
    simpa using tendsto_const_nhds.sub (hinv_sq.const_mul ((1 : ℝ) / 4))
  have hlog_div : Tendsto (fun t : ℕ ↦ Real.logb q ((t + 1 : ℝ) * qBinomConst q) / (t : ℝ) ^ 2)
      atTop (nhds 0) := by
    have hupper_err : Tendsto
        (fun t : ℕ ↦ ((t : ℝ)⁻¹ + Real.log (qBinomConst q) * ((t : ℝ) ^ 2)⁻¹) / Real.log q)
        atTop (nhds 0) := by
      have hnum : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ + Real.log (qBinomConst q) * ((t : ℝ) ^ 2)⁻¹)
          atTop (nhds 0) := by
        simpa using hinv_nat.add (hinv_sq.const_mul (Real.log (qBinomConst q)))
      simpa using hnum.div_const (Real.log q)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_err ?_ ?_
    · filter_upwards with t
      have hprod_ge : 1 ≤ (t + 1 : ℝ) * qBinomConst q := by
        have ht1 : (1 : ℝ) ≤ t + 1 := by linarith
        nlinarith [one_lt_qBinomConst hq]
      exact div_nonneg (Real.logb_nonneg hq hprod_ge) (sq_nonneg _)
    · filter_upwards [eventually_ge_atTop 1] with t ht
      have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
      have ht1pos : (0 : ℝ) < t + 1 := by linarith
      have hlog_le : Real.log ((t : ℝ) + 1) ≤ (t : ℝ) := by
        have h := Real.log_le_sub_one_of_pos ht1pos
        linarith
      rw [← Real.log_div_log, Real.log_mul ht1pos.ne' hCpos.ne', div_right_comm]
      apply div_le_div_of_nonneg_right _ hlogq.le
      calc (Real.log ((t : ℝ) + 1) + Real.log (qBinomConst q)) / (t : ℝ) ^ 2
          ≤ ((t : ℝ) + Real.log (qBinomConst q)) / (t : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (add_le_add_left hlog_le _) (sq_nonneg _)
        _ = (t : ℝ)⁻¹ + Real.log (qBinomConst q) * ((t : ℝ) ^ 2)⁻¹ := by
            field_simp [htpos.ne']
  have hupper : Tendsto
      (fun t : ℕ ↦ (1 : ℝ) / 4 + Real.logb q ((t + 1 : ℝ) * qBinomConst q) / (t : ℝ) ^ 2)
      atTop (nhds (1 / 4)) := by
    simpa using tendsto_const_nhds.add hlog_div
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    have h1 : (1 : ℝ) / 4 - (1 / 4) * ((t : ℝ) ^ 2)⁻¹ =
        ((t : ℝ) ^ 2 / 4 - 1 / 4) / (t : ℝ) ^ 2 := by
      field_simp [htpos.ne']
    rw [h1]
    exact div_le_div_of_nonneg_right
      ((sq_div_four_sub_le_middle t).trans (middle_le_logb_sum_qBinom hq t)) (sq_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    have h1 : (1 : ℝ) / 4 + Real.logb q ((t + 1 : ℝ) * qBinomConst q) / (t : ℝ) ^ 2 =
        ((t : ℝ) ^ 2 / 4 + Real.logb q ((t + 1 : ℝ) * qBinomConst q)) / (t : ℝ) ^ 2 := by
      field_simp [htpos.ne']
    rw [h1]
    exact div_le_div_of_nonneg_right (logb_sum_qBinom_le hq t) (sq_nonneg _)

/-- Dimension-decrement ratio bound for real Gaussian $q$-binomial coefficients: for $q > 0$,
$t \ge 1$, and $r \in \mathbb{N}$, $\binom{t-1}{r}_q \le q^{-r} \binom{t}{r}_q$. -/
theorem qBinom_sub_one_le {q : ℝ} (hq : 0 < q) {t : ℕ} (ht : 1 ≤ t) (r : ℕ) :
    qBinom q (t - 1) r ≤ q⁻¹ ^ r * qBinom q t r := by
  cases t with
  | zero => omega
  | succ m =>
    rw [Nat.add_sub_cancel]
    cases r with
    | zero => simp
    | succ r =>
      have hrec : qBinom q (m + 1) (r + 1) =
          q ^ (r + 1) * qBinom q m (r + 1) + qBinom q m r := qBinom_succ_succ q m r
      have hge : q ^ (r + 1) * qBinom q m (r + 1) ≤ qBinom q (m + 1) (r + 1) := by
        linarith [qBinom_nonneg hq.le m r]
      have hpow_pos : 0 < q⁻¹ ^ (r + 1) := pow_pos (inv_pos.mpr hq) _
      calc qBinom q m (r + 1)
          = q⁻¹ ^ (r + 1) * (q ^ (r + 1) * qBinom q m (r + 1)) := by
            rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hq.ne', one_pow, one_mul]
        _ ≤ q⁻¹ ^ (r + 1) * qBinom q (m + 1) (r + 1) :=
            mul_le_mul_of_nonneg_left hge hpow_pos.le

/-- Middle-layer difference lower bound: for real $q > 0$ and $t \ge 1$,
$(1 - t q^{-\lfloor t/2 \rfloor}) \binom{t}{\lfloor t/2 \rfloor}_q \le
\binom{t}{\lfloor t/2 \rfloor}_q - t \binom{t-1}{\lfloor t/2 \rfloor}_q$. -/
theorem one_sub_mul_qBinom_middle_le_sub {q : ℝ} (hq : 0 < q) {t : ℕ} (ht : 1 ≤ t) :
    (1 - (t : ℝ) * q⁻¹ ^ (t / 2)) * qBinom q t (t / 2) ≤
      qBinom q t (t / 2) - (t : ℝ) * qBinom q (t - 1) (t / 2) := by
  have hratio := qBinom_sub_one_le hq ht (t / 2)
  have hmul : (t : ℝ) * qBinom q (t - 1) (t / 2) ≤
      (t : ℝ) * (q⁻¹ ^ (t / 2) * qBinom q t (t / 2)) :=
    mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg t)
  linarith

/-- Middle-layer ratio asymptotic: for every real $q > 1$,
$\lim_{t \to \infty} (\binom{t}{\lfloor t/2 \rfloor}_q - t \binom{t-1}{\lfloor t/2 \rfloor}_q) /
\binom{t}{\lfloor t/2 \rfloor}_q = 1$. -/
theorem tendsto_qBinom_middle_sub_div {q : ℝ} (hq : 1 < q) :
    Tendsto
      (fun t : ℕ ↦
        (qBinom q t (t / 2) - (t : ℝ) * qBinom q (t - 1) (t / 2)) / qBinom q t (t / 2))
      atTop (nhds 1) := by
  have hqpos : 0 < q := zero_lt_one.trans hq
  have hhalf : Tendsto (fun t : ℕ ↦ t / 2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨2 * b, fun t ht ↦ ?_⟩
    omega
  have hlin_div : Tendsto (fun m : ℕ ↦ (m : ℝ) / q ^ m) atTop (nhds 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 hq
  have hpow_zero : Tendsto (fun m : ℕ ↦ q⁻¹ ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr hqpos).le (inv_lt_one_of_one_lt₀ hq)
  have herr_zero : Tendsto (fun t : ℕ ↦ (t : ℝ) * q⁻¹ ^ (t / 2)) atTop (nhds 0) := by
    have hdom : Tendsto (fun t : ℕ ↦ 2 * ((t / 2 : ℕ) : ℝ) / q ^ (t / 2) + q⁻¹ ^ (t / 2))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun t : ℕ ↦ 2 * (((t / 2 : ℕ) : ℝ) / q ^ (t / 2))) atTop (nhds 0) := by
        simpa using (hlin_div.comp hhalf).const_mul (2 : ℝ)
      have h2 : Tendsto (fun t : ℕ ↦ q⁻¹ ^ (t / 2)) atTop (nhds 0) := hpow_zero.comp hhalf
      simpa [mul_div_assoc] using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
    · filter_upwards with t
      positivity
    · filter_upwards with t
      have ht_le : (t : ℝ) ≤ 2 * ((t / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : t ≤ 2 * (t / 2) + 1)
      calc (t : ℝ) * q⁻¹ ^ (t / 2)
          ≤ (2 * ((t / 2 : ℕ) : ℝ) + 1) * q⁻¹ ^ (t / 2) :=
            mul_le_mul_of_nonneg_right ht_le (pow_nonneg (inv_pos.mpr hqpos).le _)
        _ = 2 * ((t / 2 : ℕ) : ℝ) / q ^ (t / 2) + q⁻¹ ^ (t / 2) := by
            rw [add_mul, one_mul, inv_pow, div_eq_mul_inv]
  have hlower : Tendsto (fun t : ℕ ↦ 1 - (t : ℝ) * q⁻¹ ^ (t / 2)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub herr_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have hpos : 0 < qBinom q t (t / 2) := qBinom_pos hqpos.le (Nat.div_le_self t 2)
    rw [le_div_iff₀ hpos]
    exact one_sub_mul_qBinom_middle_le_sub hqpos ht
  · filter_upwards [eventually_ge_atTop 1] with t _
    have hpos : 0 < qBinom q t (t / 2) := qBinom_pos hqpos.le (Nat.div_le_self t 2)
    rw [div_le_one hpos]
    have hsub : 0 ≤ (t : ℝ) * qBinom q (t - 1) (t / 2) :=
      mul_nonneg (Nat.cast_nonneg t) (qBinom_nonneg hqpos.le (t - 1) (t / 2))
    linarith

end QBinomSumAndMiddleLayer

section QBinomBoundsWitnesses

/-- Concrete lower-bound witness at $q = 2$, $n = 4$, $r = 2$:
$2^4 = 16 \le 35 = \binom{4}{2}_2$. -/
theorem two_pow_four_le_qBinom_two_four_two : (2 : ℝ) ^ 4 ≤ qBinom (2 : ℝ) 4 2 := by
  simpa using pow_mul_sub_le_qBinom (q := (2 : ℝ)) (by norm_num) (n := 4) (r := 2) (by decide)

/-- Concrete strict lower-bound witness for the Euler/$q$-Pochhammer reciprocal constant at
$q = 2$: $1 < C_2$. -/
theorem one_lt_qBinomConst_two : 1 < qBinomConst 2 :=
  one_lt_qBinomConst (by norm_num)

/-- Concrete exponential upper-bound witness for the Euler/$q$-Pochhammer reciprocal constant at
$q = 2$: $C_2 \le e^2$. -/
theorem qBinomConst_two_le_exp_two : qBinomConst 2 ≤ Real.exp 2 := by
  have h := qBinomConst_le_exp (q := (2 : ℝ)) (by norm_num)
  norm_num at h
  exact h

end QBinomBoundsWitnesses

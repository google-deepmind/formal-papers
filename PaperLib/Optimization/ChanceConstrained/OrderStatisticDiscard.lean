module

public import TauCeti.Probability.Distributions.Binomial.Cdf
public import TauCeti.Probability.Distributions.OrderStatistic.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Binomial.StochasticOrder
import TauCeti.Probability.Quantile

/-!
# Order-Statistic Discarding and Binomial Tail Sample Bounds

Cumulative distribution function `ChanceConstrained.binomialCdf` for $\mathrm{Bin}(N, p)$,
first-order stochastic antitonicity in $p \in [0, 1]$, Alamo's logarithmic-radical sample-size
bound, the strictly increasing Borel-measurable embedding `ChanceConstrained.ennrealUnitEmbed` from
$[0, \infty]$ into $[0, 1]$, measurability of extended-real order-statistic sublevel and
implication events, the extended-real order-statistic probabilistic scaling theorem
`ChanceConstrained.orderStatistic_scaling` (atoms allowed) proved under standard Lean axioms, and
explicit non-vacuity and boundary-sharpness witnesses.

## Main declarations

- `ChanceConstrained.binomialCdf`, `ChanceConstrained.binomialCdf_def`,
  `ChanceConstrained.binomialCdf_zero_left`, `ChanceConstrained.binomialCdf_zero_prob`,
  `ChanceConstrained.binomialCdf_one_prob_of_lt`, `ChanceConstrained.binomialCdf_nonneg`,
  `ChanceConstrained.binomialCdf_mono_left`, `ChanceConstrained.binomialCdf_eq_one_of_le`,
  `ChanceConstrained.binomialCdf_le_one`, `ChanceConstrained.binomialCdf_eq_binomial_real`,
  `ChanceConstrained.binomialCdf_anti_prob`, `ChanceConstrained.lt_of_binomialCdf_le`: binomial
  cumulative distribution function, boundary evaluations, bridge to `ProbabilityTheory.binomial`,
  first-order stochastic antitonicity on $[0, 1]$, and strict sample-size bound $r < N$.
- `ChanceConstrained.binomialCdf_le_of_alamo_bound`: Alamo's logarithmic-radical sample-size bound
  for binomial lower tails.
- `ChanceConstrained.ennrealUnitEmbed`, `ChanceConstrained.ennrealUnitEmbed_def`,
  `ChanceConstrained.ennrealUnitEmbed_coe`, `ChanceConstrained.ennrealUnitEmbed_top`,
  `ChanceConstrained.ennrealUnitEmbed_zero`, `ChanceConstrained.ennrealUnitEmbed_nonneg`,
  `ChanceConstrained.ennrealUnitEmbed_le_one`, `ChanceConstrained.ennrealUnitEmbed_lt_one_iff`,
  `ChanceConstrained.strictMono_ennrealUnitEmbed`, `ChanceConstrained.ennrealUnitEmbed_lt_iff`,
  `ChanceConstrained.ennrealUnitEmbed_le_iff`, `ChanceConstrained.ennrealUnitEmbed_injective`,
  `ChanceConstrained.ennrealUnitEmbed_inj`, `ChanceConstrained.measurable_ennrealUnitEmbed`:
  strictly increasing Borel-measurable embedding $\psi : [0, \infty] \to [0, 1]$ and order API.
- `ChanceConstrained.measurableSet_measureReal_Iio_orderStatistic_le`,
  `ChanceConstrained.measurableSet_lt_measureReal_Iio_orderStatistic`,
  `ChanceConstrained.measurableSet_pos_orderStatistic_imp_measureReal_Iio_le`: measurability of
  extended-real order-statistic scaling events.
- `ChanceConstrained.orderStatistic_scaling`: extended-real order-statistic probabilistic scaling
  guarantee for i.i.d. $[0, \infty]$-valued random variables with arbitrary atoms.
- `ChanceConstrained.alamo_bound_witness_and_sharpness`,
  `ChanceConstrained.orderStatistic_scaling_witness`: explicit sample-bound, positive-discarding,
  boundary-sharpness, and two-point $\{0, \infty\}$ probability-law witnesses.

## References

* Martina Mammarella, Victor Mirasierra, Matthias Lorenzen, Teodoro Alamo, Fabrizio Dabbene,
  *Chance constrained sets approximation: A probabilistic scaling approach -- EXTENDED VERSION*,
  arXiv:2101.06052 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal unitInterval

noncomputable section

namespace ChanceConstrained

/-! ### Binomial Cumulative Distribution Function -/

/-- Binomial cumulative distribution function
$B(k; N, p) = \sum_{i=0}^{k} \binom{N}{i} p^i (1 - p)^{N - i}$. -/
def binomialCdf (k N : ℕ) (p : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), (N.choose i : ℝ) * p ^ i * (1 - p) ^ (N - i)

/-- Definitional unfolding of `ChanceConstrained.binomialCdf`. -/
theorem binomialCdf_def (k N : ℕ) (p : ℝ) :
    binomialCdf k N p =
      ∑ i ∈ Finset.range (k + 1), (N.choose i : ℝ) * p ^ i * (1 - p) ^ (N - i) := by
  rfl

/-- At `k = 0`, `binomialCdf 0 N p` equals `(1 - p) ^ N`. -/
@[simp, grind =]
theorem binomialCdf_zero_left (N : ℕ) (p : ℝ) :
    binomialCdf 0 N p = (1 - p) ^ N := by
  simp [binomialCdf_def]

/-- At `p = 0`, `binomialCdf k N 0` equals `1` for every `k, N : ℕ`. -/
@[simp, grind =]
theorem binomialCdf_zero_prob (k N : ℕ) :
    binomialCdf k N 0 = 1 := by
  rw [binomialCdf_def, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    simp [zero_pow hi]
  · simp

/-- At `p = 1`, `binomialCdf k N 1 = 0` whenever `k < N`. -/
theorem binomialCdf_one_prob_of_lt {k N : ℕ} (hk : k < N) :
    binomialCdf k N 1 = 0 := by
  rw [binomialCdf_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hiN : N - i ≠ 0 := by
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    omega
  simp [zero_pow hiN]

/-- Nonnegativity of `binomialCdf k N p` for `p ∈ [0, 1]`. -/
theorem binomialCdf_nonneg {k N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binomialCdf k N p := by
  rw [binomialCdf_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 i))
    (pow_nonneg (sub_nonneg.mpr hp1) (N - i))

/-- Monotonicity of `k ↦ binomialCdf k N p` for `p ∈ [0, 1]`. -/
theorem binomialCdf_mono_left {k₁ k₂ N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hk : k₁ ≤ k₂) : binomialCdf k₁ N p ≤ binomialCdf k₂ N p := by
  rw [binomialCdf_def, binomialCdf_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.add_le_add_right hk 1)) fun i _ _ ↦ ?_
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 i))
    (pow_nonneg (sub_nonneg.mpr hp1) (N - i))

/-- When `N ≤ k`, `binomialCdf k N p = 1` for every `p : ℝ`. -/
theorem binomialCdf_eq_one_of_le {k N : ℕ} (hNk : N ≤ k) (p : ℝ) :
    binomialCdf k N p = 1 := by
  rw [binomialCdf_def, ← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hNk 1))]
  · have hbin := add_pow p (1 - p) N
    rw [add_sub_cancel, one_pow] at hbin
    nth_rw 2 [hbin]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  · intro i _ hi
    have hNi : N < i := by
      simp only [Finset.mem_range, not_lt] at hi
      omega
    simp [Nat.choose_eq_zero_of_lt hNi]

/-- Upper bound `binomialCdf k N p ≤ 1` for `p ∈ [0, 1]`. -/
theorem binomialCdf_le_one {k N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomialCdf k N p ≤ 1 := by
  rcases le_or_gt N k with hNk | hkN
  · exact (binomialCdf_eq_one_of_le hNk p).le
  · rw [← binomialCdf_eq_one_of_le (le_refl N) p]
    exact binomialCdf_mono_left hp0 hp1 hkN.le

/-- Bridge identifying `binomialCdf k N p` with `(ProbabilityTheory.binomial N p).real (Iic k)`. -/
theorem binomialCdf_eq_binomial_real (k N : ℕ) (p : unitInterval) :
    binomialCdf k N p = (binomial N p).real (Set.Iic k) := by
  rw [← integral_indicator_one (μ := binomial N p) (s := Set.Iic k) .of_discrete,
    integral_binomial, binomialCdf_def]
  have hsum1 :
      ∑ j ∈ Finset.Iic N, ((N.choose j : ℝ) * (p : ℝ) ^ j * (1 - p) ^ (N - j)) •
        (Set.Iic k).indicator (1 : ℕ → ℝ) j =
      ∑ j ∈ (Finset.range (k + 1)) ∩ (Finset.Iic N),
        (N.choose j : ℝ) * (p : ℝ) ^ j * (1 - p) ^ (N - j) := by
    simp only [smul_eq_mul, Set.indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero,
      ← Finset.sum_filter]
    have hfilt : (Finset.Iic N).filter (fun j ↦ j ∈ Set.Iic k) =
        (Finset.range (k + 1)) ∩ (Finset.Iic N) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Iic, Set.mem_Iic, Finset.mem_inter,
        Finset.mem_range]
      omega
    rw [hfilt]
  rw [hsum1]
  refine (Finset.sum_subset Finset.inter_subset_left fun j hj hjn ↦ ?_).symm
  have hNj : N < j := by
    simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_Iic, not_and, not_le] at hjn
    exact hjn (Finset.mem_range.mp hj)
  simp [Nat.choose_eq_zero_of_lt hNj]

/-- Antitonicity of `p ↦ binomialCdf k N p` on `[0, 1]` by first-order stochastic dominance. -/
theorem binomialCdf_anti_prob (k N : ℕ) :
    AntitoneOn (binomialCdf k N) (Set.Icc 0 1) := by
  intro p hp q hq hpq
  let p' : unitInterval := ⟨p, hp⟩
  let q' : unitInterval := ⟨q, hq⟩
  change binomialCdf k N (q' : ℝ) ≤ binomialCdf k N (p' : ℝ)
  rw [binomialCdf_eq_binomial_real, binomialCdf_eq_binomial_real]
  have hcdf := TauCeti.Probability.cdf_map_cast_binomial_le_of_le_prob N
    (show p' ≤ q' from hpq) (k : ℝ)
  rwa [Measure.cdf_map_natCast (binomial N q') (Nat.cast_nonneg k),
    Measure.cdf_map_natCast (binomial N p') (Nat.cast_nonneg k),
    Nat.floor_natCast] at hcdf

/-- If `binomialCdf r N ε ≤ δ` with `ε ∈ [0, 1]` and `δ < 1`, then `r < N`. -/
theorem lt_of_binomialCdf_le {r N : ℕ} {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hδ1 : δ < 1) (hB : binomialCdf r N ε ≤ δ) : r < N := by
  by_contra hNr
  have hle1 : binomialCdf r N ε ≤ 1 := binomialCdf_le_one hε0 hε1
  have h1 : binomialCdf r N ε = 1 := binomialCdf_eq_one_of_le (not_lt.mp hNr) ε
  linarith

/-! ### Multiplicative Chernoff Lower Tail and Alamo's Logarithmic-Radical Bound -/

private lemma binomial_lower_tail_chernoff {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {r N : ℕ} (hr : 0 < r) (hrm : (r : ℝ) < ε * N) :
    binomialCdf r N ε ≤ Real.exp (-(ε * N - r - r * Real.log (ε * N / r))) := by
  set m : ℝ := ε * N
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hNpos : 0 < N := by
    by_contra hN0
    have h0 : N = 0 := Nat.eq_zero_of_not_pos hN0
    subst h0
    simp only [m, Nat.cast_zero, mul_zero] at hrm
    linarith
  have hmN : m < N := by
    have hlt := mul_lt_mul_of_pos_right hε1 (Nat.cast_pos.mpr hNpos)
    simpa [m] using hlt
  have hNr_pos : (0 : ℝ) < (N : ℝ) - r := by linarith
  have hNm_pos : (0 : ℝ) < (N : ℝ) - m := by linarith
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  set u : ℝ := (r * (1 - ε)) / (ε * ((N : ℝ) - r))
  have hupos : 0 < u := by positivity
  have hu1 : u < 1 := by
    rw [div_lt_one (by positivity)]
    have h1 : (r : ℝ) * (1 - ε) = r - r * ε := by ring
    have h2 : ε * ((N : ℝ) - r) = m - r * ε := by dsimp [m]; ring
    linarith
  have hur_pos : 0 < u ^ r := pow_pos hupos r
  have hpow_sum : u ^ r * binomialCdf r N ε ≤ (ε * u + (1 - ε)) ^ N := by
    rw [binomialCdf_def, Finset.mul_sum]
    have hterm : ∀ i ∈ Finset.range (r + 1),
        u ^ r * ((N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i)) ≤
          (N.choose i : ℝ) * (ε * u) ^ i * (1 - ε) ^ (N - i) := by
      intro i hi
      have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hui : u ^ r ≤ u ^ i := pow_le_pow_of_le_one hupos.le hu1.le hir
      calc
        u ^ r * ((N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i))
            = (N.choose i : ℝ) * (ε ^ i * u ^ r) * (1 - ε) ^ (N - i) := by ring
        _ ≤ (N.choose i : ℝ) * (ε ^ i * u ^ i) * (1 - ε) ^ (N - i) := by
            gcongr
        _ = (N.choose i : ℝ) * (ε * u) ^ i * (1 - ε) ^ (N - i) := by rw [mul_pow]
    have hrN : r ≤ N := by
      have : (r : ℝ) < N := hrm.trans hmN
      exact_mod_cast this.le
    calc
      ∑ i ∈ Finset.range (r + 1), u ^ r * ((N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i))
          ≤ ∑ i ∈ Finset.range (r + 1), (N.choose i : ℝ) * (ε * u) ^ i * (1 - ε) ^ (N - i) :=
            Finset.sum_le_sum hterm
      _ ≤ ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * (ε * u) ^ i * (1 - ε) ^ (N - i) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (Nat.add_le_add_right hrN 1)) fun i _ _ ↦ ?_
            exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by positivity) i))
              (pow_nonneg h1ε_pos.le (N - i))
      _ = (ε * u + (1 - ε)) ^ N := by
            rw [add_pow]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
  have hbase : ε * u + (1 - ε) = (N : ℝ) * (1 - ε) / ((N : ℝ) - r) := by
    dsimp [u]
    field_simp
    ring
  have hdiv_u : (ε * u + (1 - ε)) / u = m / r := by
    rw [hbase]
    dsimp [u, m]
    field_simp
  have hrN : r ≤ N := by
    have : (r : ℝ) < N := hrm.trans hmN
    exact_mod_cast this.le
  have hsplit_N : (ε * u + (1 - ε)) ^ N =
      (ε * u + (1 - ε)) ^ r * (ε * u + (1 - ε)) ^ (N - r) := by
    rw [← pow_add, Nat.add_sub_cancel' hrN]
  have hbound_pow : binomialCdf r N ε ≤
      (m / r) ^ r * (((N : ℝ) - m) / ((N : ℝ) - r)) ^ (N - r) := by
    rw [← le_div_iff₀' hur_pos] at hpow_sum
    have hdiv_r : (ε * u + (1 - ε)) ^ r / u ^ r = (m / r) ^ r := by
      rw [← div_pow, hdiv_u]
    have hdiv_eq : (ε * u + (1 - ε)) ^ N / u ^ r =
        (m / r) ^ r * (((N : ℝ) - m) / ((N : ℝ) - r)) ^ (N - r) := by
      rw [hsplit_N, ← div_mul_eq_mul_div, hdiv_r, hbase]
      congr 2
      dsimp [m]
      ring
    exact hpow_sum.trans_eq hdiv_eq
  have hlog_tail :
      (N - r : ℕ) * Real.log (((N : ℝ) - m) / ((N : ℝ) - r)) ≤ (r : ℝ) - m := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hNm_pos hNr_pos)
    have hcast : ((N - r : ℕ) : ℝ) = (N : ℝ) - r := Nat.cast_sub hrN
    have hmul := mul_le_mul_of_nonneg_left hlog hNr_pos.le
    have hsub : ((N : ℝ) - r) * (((N : ℝ) - m) / ((N : ℝ) - r) - 1) = (r : ℝ) - m := by
      field_simp
      ring
    rw [hcast]
    linarith
  have hexp_eq : (m / r) ^ r * (((N : ℝ) - m) / ((N : ℝ) - r)) ^ (N - r) =
      Real.exp (r * Real.log (m / r) +
        (N - r : ℕ) * Real.log (((N : ℝ) - m) / ((N : ℝ) - r))) := by
    rw [Real.exp_add, ← Real.log_pow, Real.exp_log (pow_pos (div_pos (by linarith) hrpos) r),
      ← Real.log_pow, Real.exp_log (pow_pos (div_pos hNm_pos hNr_pos) (N - r))]
  refine hbound_pow.trans (hexp_eq ▸ Real.exp_le_exp.mpr ?_)
  linarith

/-- **Alamo's logarithmic-radical sample-size bound**: for $\varepsilon \in (0, 1)$,
$\delta \in (0, 1]$, and $r, N \in \mathbb{N}$, if
$N \ge \varepsilon^{-1}\bigl(r + \ln(1/\delta) + \sqrt{2 r \ln(1/\delta)}\bigr)$,
then $B(r; N, \varepsilon) \le \delta$. -/
theorem binomialCdf_le_of_alamo_bound {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {r N : ℕ}
    (hN : (1 / ε) * (r + Real.log (1 / δ) + Real.sqrt (2 * r * Real.log (1 / δ))) ≤ N) :
    binomialCdf r N ε ≤ δ := by
  rcases eq_or_lt_of_le hδ1 with rfl | hδlt
  · exact binomialCdf_le_one hε0.le hε1.le
  set L : ℝ := Real.log (1 / δ)
  have hLpos : 0 < L := Real.log_pos ((one_lt_div hδ0).mpr hδlt)
  have hm_ge : (r : ℝ) + L + Real.sqrt (2 * r * L) ≤ ε * N := by
    have hmul := mul_le_mul_of_nonneg_left hN hε0.le
    rwa [← mul_assoc, mul_one_div_cancel hε0.ne', one_mul] at hmul
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp only [Nat.cast_zero, zero_add, mul_zero, zero_mul, Real.sqrt_zero, add_zero] at hm_ge
    rw [binomialCdf_zero_left]
    have h1 : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
    calc
      (1 - ε) ^ N ≤ (Real.exp (-ε)) ^ N := pow_le_pow_left₀ (sub_nonneg.mpr hε1.le) h1 N
      _ = Real.exp (-(ε * N)) := by rw [← exp_natCast_mul]; ring_nf
      _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr (neg_le_neg hm_ge)
      _ = δ := by simp [L, Real.exp_log hδ0]
  have hrposR : (0 : ℝ) < r := Nat.cast_pos.mpr hrpos
  have hsqrt_pos : 0 < Real.sqrt (2 * r * L) := Real.sqrt_pos.mpr (by positivity)
  set m : ℝ := ε * N
  have hrm : (r : ℝ) < m := by linarith
  have hchern := binomial_lower_tail_chernoff hε0 hε1 hrpos hrm
  set x : ℝ := Real.sqrt (2 * L / r)
  have hxpos : 0 < x := Real.sqrt_pos.mpr (by positivity)
  set m₀ : ℝ := r * (1 + x + x ^ 2 / 2)
  have hrx : r * x = Real.sqrt (2 * r * L) := by
    nth_rw 1 [← Real.sqrt_sq hrposR.le]
    rw [← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    field_simp
  have hm₀_eq : m₀ = r + L + Real.sqrt (2 * r * L) := by
    have hxsq : x ^ 2 = 2 * L / r := Real.sq_sqrt (by positivity)
    dsimp [m₀]
    rw [mul_add, mul_add, mul_one, hrx, hxsq]
    field_simp
    ring
  have hm₀_pos : 0 < m₀ := by linarith
  have hrm₀ : (r : ℝ) ≤ m₀ := by linarith
  have hm₀m : m₀ ≤ m := hm₀_eq ▸ hm_ge
  have hconc : 0 ≤ m - m₀ - r * Real.log (m / m₀) := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hm₀_pos.trans_le hm₀m) hm₀_pos)
    have hmul := mul_le_mul_of_nonneg_left hlog hrposR.le
    have hdiff : m - m₀ - r * (m / m₀ - 1) = (m - m₀) * (1 - r / m₀) := by
      field_simp
    have hprod : 0 ≤ (m - m₀) * (1 - r / m₀) :=
      mul_nonneg (sub_nonneg.mpr hm₀m) (sub_nonneg.mpr ((div_le_one hm₀_pos).mpr hrm₀))
    linarith
  have hexp_poly : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    have hsum := Real.sum_le_exp_of_nonneg hxpos.le 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    linarith
  have hlog_m₀ : Real.log (m₀ / r) ≤ x := by
    have hdiv : m₀ / r = 1 + x + x ^ 2 / 2 := by
      dsimp [m₀]
      field_simp
    calc
      Real.log (m₀ / r) = Real.log (1 + x + x ^ 2 / 2) := by rw [hdiv]
      _ ≤ Real.log (Real.exp x) := Real.log_le_log (by positivity) hexp_poly
      _ = x := Real.log_exp x
  have hsplit_log : Real.log (m / r) = Real.log (m / m₀) + Real.log (m₀ / r) := by
    have hmul_div : m / r = (m / m₀) * (m₀ / r) := by field_simp
    rw [hmul_div, Real.log_mul (div_pos (hm₀_pos.trans_le hm₀m) hm₀_pos).ne'
      (div_pos hm₀_pos hrposR).ne']
  have hrate_ge : L ≤ m - r - r * Real.log (m / r) := by
    have hrx2 : (r : ℝ) * (x ^ 2 / 2) = L := by
      rw [Real.sq_sqrt (by positivity)]
      field_simp
    have hmul_log : r * Real.log (m₀ / r) ≤ r * x :=
      mul_le_mul_of_nonneg_left hlog_m₀ hrposR.le
    have hid : m - r - r * (Real.log (m / m₀) + Real.log (m₀ / r)) =
        (m - m₀ - r * Real.log (m / m₀)) + (r * x - r * Real.log (m₀ / r)) +
          (m₀ - r - r * x) := by ring
    have hm₀_sub : m₀ - r - r * x = r * (x ^ 2 / 2) := by
      dsimp [m₀]; ring
    rw [hsplit_log, hid, hm₀_sub, hrx2]
    linarith
  calc
    binomialCdf r N ε ≤ Real.exp (-(m - r - r * Real.log (m / r))) := hchern
    _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith)
    _ = δ := by simp [L, Real.exp_log hδ0]

/-! ### Extended-Real Unit Embedding -/

/-- Strictly increasing Borel-measurable embedding $\psi : [0, \infty] \to [0, 1]$ sending
$r \in [0, \infty)$ to $r / (1 + r)$ and $\infty$ to $1$. -/
def ennrealUnitEmbed : ℝ≥0∞ → ℝ
  | (r : ℝ≥0) => (r : ℝ) / (1 + (r : ℝ))
  | ⊤ => 1

/-- Definitional unfolding of `ChanceConstrained.ennrealUnitEmbed`. -/
theorem ennrealUnitEmbed_def (x : ℝ≥0∞) :
    ennrealUnitEmbed x = match x with
      | (r : ℝ≥0) => (r : ℝ) / (1 + (r : ℝ))
      | ⊤ => 1 := by
  rfl

/-- Evaluation of `ChanceConstrained.ennrealUnitEmbed` on finite nonnegative reals. -/
@[simp, grind =]
theorem ennrealUnitEmbed_coe (r : ℝ≥0) :
    ennrealUnitEmbed (r : ℝ≥0∞) = (r : ℝ) / (1 + (r : ℝ)) := by
  rfl

/-- Evaluation of `ChanceConstrained.ennrealUnitEmbed` at `⊤`. -/
@[simp, grind =]
theorem ennrealUnitEmbed_top : ennrealUnitEmbed ⊤ = 1 := by
  rfl

/-- Evaluation of `ChanceConstrained.ennrealUnitEmbed` at `0`. -/
@[simp, grind =]
theorem ennrealUnitEmbed_zero : ennrealUnitEmbed 0 = 0 := by
  rw [← ENNReal.coe_zero, ennrealUnitEmbed_coe]
  norm_num

/-- Nonnegativity of `ChanceConstrained.ennrealUnitEmbed`. -/
theorem ennrealUnitEmbed_nonneg (x : ℝ≥0∞) : 0 ≤ ennrealUnitEmbed x := by
  rcases eq_or_ne x ⊤ with rfl | hx
  · simp
  · lift x to ℝ≥0 using hx
    rw [ennrealUnitEmbed_coe]
    positivity

/-- Upper bound `ennrealUnitEmbed x ≤ 1` for all `x : ℝ≥0∞`. -/
theorem ennrealUnitEmbed_le_one (x : ℝ≥0∞) : ennrealUnitEmbed x ≤ 1 := by
  rcases eq_or_ne x ⊤ with rfl | hx
  · simp
  · lift x to ℝ≥0 using hx
    rw [ennrealUnitEmbed_coe, div_le_one (by positivity)]
    linarith

/-- Characterization `ennrealUnitEmbed x < 1 ↔ x < ⊤`. -/
theorem ennrealUnitEmbed_lt_one_iff {x : ℝ≥0∞} : ennrealUnitEmbed x < 1 ↔ x < ⊤ := by
  rcases eq_or_ne x ⊤ with rfl | hx
  · simp
  · lift x to ℝ≥0 using hx
    rw [ennrealUnitEmbed_coe, div_lt_one (by positivity)]
    simp

/-- Strict monotonicity of `ChanceConstrained.ennrealUnitEmbed` on `ℝ≥0∞`. -/
theorem strictMono_ennrealUnitEmbed : StrictMono ennrealUnitEmbed := by
  intro x y hxy
  rcases eq_or_ne y ⊤ with rfl | hy
  · rw [ennrealUnitEmbed_top]
    exact ennrealUnitEmbed_lt_one_iff.mpr hxy
  · lift y to ℝ≥0 using hy
    lift x to ℝ≥0 using hxy.ne_top
    have hpq : (x : ℝ) < (y : ℝ) := NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hxy)
    rw [ennrealUnitEmbed_coe, ennrealUnitEmbed_coe, div_lt_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith

/-- Strict order equivalence under `ChanceConstrained.ennrealUnitEmbed`. -/
@[simp, grind =]
theorem ennrealUnitEmbed_lt_iff {x y : ℝ≥0∞} :
    ennrealUnitEmbed x < ennrealUnitEmbed y ↔ x < y :=
  strictMono_ennrealUnitEmbed.lt_iff_lt

/-- Weak order equivalence under `ChanceConstrained.ennrealUnitEmbed`. -/
@[simp, grind =]
theorem ennrealUnitEmbed_le_iff {x y : ℝ≥0∞} :
    ennrealUnitEmbed x ≤ ennrealUnitEmbed y ↔ x ≤ y :=
  strictMono_ennrealUnitEmbed.le_iff_le

/-- Injectivity of `ChanceConstrained.ennrealUnitEmbed`. -/
theorem ennrealUnitEmbed_injective : Function.Injective ennrealUnitEmbed :=
  strictMono_ennrealUnitEmbed.injective

/-- Equality equivalence under `ChanceConstrained.ennrealUnitEmbed`. -/
@[simp, grind =]
theorem ennrealUnitEmbed_inj {x y : ℝ≥0∞} :
    ennrealUnitEmbed x = ennrealUnitEmbed y ↔ x = y :=
  ennrealUnitEmbed_injective.eq_iff

/-- Borel measurability of `ChanceConstrained.ennrealUnitEmbed`. -/
@[fun_prop]
theorem measurable_ennrealUnitEmbed : Measurable ennrealUnitEmbed :=
  strictMono_ennrealUnitEmbed.monotone.measurable

/-! ### Measurability of Extended-Real Order-Statistic Events -/

private lemma measurable_measureReal_Iio (μ : Measure ℝ≥0∞) :
    Measurable (fun z : ℝ≥0∞ ↦ μ.real (Set.Iio z)) := by
  have hmono : Monotone (fun z : ℝ≥0∞ ↦ μ (Set.Iio z)) :=
    fun _ _ h ↦ measure_mono (Set.Iio_subset_Iio h)
  exact ENNReal.measurable_toReal.comp hmono.measurable

/-- Measurability of the sublevel event `{ω | μ.real (Iio (orderStatistic k (X · ω))) ≤ ε}`. -/
theorem measurableSet_measureReal_Iio_orderStatistic_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure ℝ≥0∞) {N : ℕ} (k : Fin N) {X : Fin N → Ω → ℝ≥0∞}
    (hX : ∀ i, Measurable (X i)) (ε : ℝ) :
    MeasurableSet {ω | μ.real (Set.Iio (TauCeti.orderStatistic k (fun i ↦ X i ω))) ≤ ε} :=
  measurableSet_Iic.preimage
    ((measurable_measureReal_Iio μ).comp
      ((TauCeti.measurable_orderStatistic k).comp (Measurable.of_eval hX)))

/-- Measurability of the strict exceedance event
`{ω | ε < μ.real (Iio (orderStatistic k (X · ω)))}`. -/
theorem measurableSet_lt_measureReal_Iio_orderStatistic {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure ℝ≥0∞) {N : ℕ} (k : Fin N) {X : Fin N → Ω → ℝ≥0∞}
    (hX : ∀ i, Measurable (X i)) (ε : ℝ) :
    MeasurableSet {ω | ε < μ.real (Set.Iio (TauCeti.orderStatistic k (fun i ↦ X i ω)))} :=
  measurableSet_Ioi.preimage
    ((measurable_measureReal_Iio μ).comp
      ((TauCeti.measurable_orderStatistic k).comp (Measurable.of_eval hX)))

/-- Measurability of the positive-scaling implication event
`{ω | 0 < orderStatistic k (X · ω) → μ.real (Iio (orderStatistic k (X · ω))) ≤ ε}`. -/
theorem measurableSet_pos_orderStatistic_imp_measureReal_Iio_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure ℝ≥0∞) {N : ℕ} (k : Fin N) {X : Fin N → Ω → ℝ≥0∞}
    (hX : ∀ i, Measurable (X i)) (ε : ℝ) :
    MeasurableSet {ω | 0 < TauCeti.orderStatistic k (fun i ↦ X i ω) →
      μ.real (Set.Iio (TauCeti.orderStatistic k (fun i ↦ X i ω))) ≤ ε} := by
  have hpos : MeasurableSet {ω | 0 < TauCeti.orderStatistic k (fun i ↦ X i ω)} :=
    measurableSet_Ioi.preimage
      ((TauCeti.measurable_orderStatistic k).comp (Measurable.of_eval hX))
  have hle := measurableSet_measureReal_Iio_orderStatistic_le μ k hX ε
  have heq :
      {ω | 0 < TauCeti.orderStatistic k (fun i ↦ X i ω) →
        μ.real (Set.Iio (TauCeti.orderStatistic k (fun i ↦ X i ω))) ≤ ε} =
      {ω | 0 < TauCeti.orderStatistic k (fun i ↦ X i ω)}ᶜ ∪
        {ω | μ.real (Set.Iio (TauCeti.orderStatistic k (fun i ↦ X i ω))) ≤ ε} := by
    ext ω
    simp [imp_iff_not_or]
  rw [heq]
  exact hpos.compl.union hle

/-! ### Extended-Real Order-Statistic Probabilistic Scaling -/

private lemma one_sub_sum_Icc_eq_binomialCdf {r N : ℕ} (hrN : r < N) (p : ℝ) :
    1 - ∑ j ∈ Finset.Icc (r + 1) N, (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j) =
      binomialCdf r N p := by
  let f : ℕ → ℝ := fun j ↦ (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j)
  have hdisj : Disjoint (Finset.range (r + 1)) (Finset.Icc (r + 1) N) :=
    Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ by
      simp only [Finset.mem_range, Finset.mem_Icc] at hj₁ hj₂
      omega
  have hun : Finset.range (r + 1) ∪ Finset.Icc (r + 1) N = Finset.range (N + 1) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
    omega
  have htotal : binomialCdf r N p + ∑ j ∈ Finset.Icc (r + 1) N, f j = 1 := by
    rw [binomialCdf_def]
    change (∑ j ∈ Finset.range (r + 1), f j) + ∑ j ∈ Finset.Icc (r + 1) N, f j = 1
    rw [← Finset.sum_union hdisj, hun, ← binomialCdf_def, binomialCdf_eq_one_of_le (le_refl N) p]
  linarith

/-- **Extended-real order-statistic probabilistic scaling**: for i.i.d. $[0, \infty]$-valued random
variables $X_0, \dots, X_{N-1}$ with common law $\mu$ (atoms allowed) and parameters
$\varepsilon \in (0, 1)$, $\delta < 1$ satisfying $B(r; N, \varepsilon) \le \delta$ (which forces
$r < N$), the $(r + 1)$-st order statistic $X_{(r : N)}$ satisfies
$\mathbb{P}_{\mathbb{R}}\{\varepsilon < \mu_{\mathbb{R}}([0, X_{(r : N)}))\} \le \delta$,
$\mathbb{P}_{\mathbb{R}}\{\mu_{\mathbb{R}}([0, X_{(r : N)})) \le \varepsilon\} \ge 1 - \delta$,
and $\mathbb{P}_{\mathbb{R}}\{0 < X_{(r : N)} \Rightarrow
\mu_{\mathbb{R}}([0, X_{(r : N)})) \le \varepsilon\} \ge 1 - \delta$. -/
theorem orderStatistic_scaling {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (μ : Measure ℝ≥0∞) [IsProbabilityMeasure μ]
    {N r : ℕ} {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ1 : δ < 1)
    (hBin : binomialCdf r N ε ≤ δ) {X : Fin N → Ω → ℝ≥0∞}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) :
    let r' : Fin N := ⟨r, lt_of_binomialCdf_le hε0.le hε1.le hδ1 hBin⟩
    P.real {ω | ε < μ.real (Set.Iio (TauCeti.orderStatistic r' (fun i ↦ X i ω)))} ≤ δ ∧
      1 - δ ≤ P.real {ω | μ.real (Set.Iio (TauCeti.orderStatistic r' (fun i ↦ X i ω))) ≤ ε} ∧
      1 - δ ≤ P.real {ω | 0 < TauCeti.orderStatistic r' (fun i ↦ X i ω) →
        μ.real (Set.Iio (TauCeti.orderStatistic r' (fun i ↦ X i ω))) ≤ ε} := by
  have hrN : r < N := lt_of_binomialCdf_le hε0.le hε1.le hδ1 hBin
  let r' : Fin N := ⟨r, hrN⟩
  change
    P.real {ω | ε < μ.real (Set.Iio (TauCeti.orderStatistic r' (fun i ↦ X i ω)))} ≤ δ ∧
      1 - δ ≤ P.real {ω | μ.real (Set.Iio (TauCeti.orderStatistic r' (fun i ↦ X i ω))) ≤ ε} ∧
      1 - δ ≤ P.real {ω | 0 < TauCeti.orderStatistic r' (fun i ↦ X i ω) →
        μ.real (Set.Iio (TauCeti.orderStatistic r' (fun i ↦ X i ω))) ≤ ε}
  let ν : Measure ℝ := μ.map ennrealUnitEmbed
  have : IsProbabilityMeasure ν := inferInstance
  let Y : Fin N → Ω → ℝ := fun i ↦ ennrealUnitEmbed ∘ X i
  have hY_indep : iIndepFun Y P :=
    hindep.comp (fun _ ↦ ennrealUnitEmbed) (fun _ ↦ measurable_ennrealUnitEmbed)
  have hY_law : ∀ i, HasLaw (Y i) ν P :=
    fun i ↦ (hasLaw_map measurable_ennrealUnitEmbed.aemeasurable).comp (hlaw i)
  have hIio_eq : ∀ z : ℝ≥0∞,
      μ.real (Set.Iio z) = ν.real (Set.Iio (ennrealUnitEmbed z)) := fun z ↦ by
    have hpre : ennrealUnitEmbed ⁻¹' Set.Iio (ennrealUnitEmbed z) = Set.Iio z := by
      ext x
      simp [ennrealUnitEmbed_lt_iff]
    rw [map_measureReal_apply measurable_ennrealUnitEmbed measurableSet_Iio, hpre]
  let Z : Ω → ℝ := fun ω ↦ TauCeti.orderStatistic r' (fun i ↦ Y i ω)
  have hZ_eq : ∀ ω : Ω, Z ω = ennrealUnitEmbed (TauCeti.orderStatistic r' (fun i ↦ X i ω)) :=
    fun ω ↦ TauCeti.orderStatistic_comp_of_monotone ennrealUnitEmbed
      strictMono_ennrealUnitEmbed.monotone r' (fun i ↦ X i ω)
  let u : ℝ := ν.upperQuantile ε
  have h_le_set :
      {ω | μ.real (Set.Iio (TauCeti.orderStatistic r' (fun i ↦ X i ω))) ≤ ε} =
        {ω | Z ω ≤ u} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hIio_eq, ← hZ_eq ω]
    exact (Measure.le_upperQuantile_iff ν hε0 hε1).symm
  have h_lt_set :
      {ω | ε < μ.real (Set.Iio (TauCeti.orderStatistic r' (fun i ↦ X i ω)))} =
        {ω | Z ω ≤ u}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le, hIio_eq, ← hZ_eq ω]
    exact (Measure.upperQuantile_lt_iff ν hε0 hε1).symm
  have hZ_ae : AEMeasurable Z P :=
    (TauCeti.measurable_orderStatistic r').comp_aemeasurable
      (AEMeasurable.of_eval fun i ↦ (hY_law i).aemeasurable)
  have hZ_null : NullMeasurableSet {ω | Z ω ≤ u} P :=
    hZ_ae.nullMeasurable measurableSet_Iic
  have h_compl : P.real {ω | Z ω ≤ u}ᶜ = 1 - P.real {ω | Z ω ≤ u} := by
    rw [measureReal_compl₀ hZ_null, probReal_univ]
  have h_cdf_eq :
      P.real {ω | Z ω ≤ u}ᶜ = binomialCdf r N (cdf ν u) := by
    rw [h_compl, TauCeti.Probability.measureReal_setOf_orderStatistic_le_iid hY_indep hY_law r' u]
    exact one_sub_sum_Icc_eq_binomialCdf hrN (cdf ν u)
  have h_le_cdf : ε ≤ cdf ν u := Measure.le_cdf_upperQuantile ν hε1
  have h_bin_mono : binomialCdf r N (cdf ν u) ≤ binomialCdf r N ε :=
    binomialCdf_anti_prob r N ⟨hε0.le, hε1.le⟩ ⟨hε0.le.trans h_le_cdf, cdf_le_one ν u⟩ h_le_cdf
  have h_gt :
      P.real {ω | ε < μ.real (Set.Iio (TauCeti.orderStatistic r' (fun i ↦ X i ω)))} ≤ δ := by
    rw [h_lt_set, h_cdf_eq]
    exact h_bin_mono.trans hBin
  have h_le :
      1 - δ ≤ P.real {ω | μ.real (Set.Iio (TauCeti.orderStatistic r' (fun i ↦ X i ω))) ≤ ε} := by
    rw [h_lt_set, h_compl] at h_gt
    rw [h_le_set]
    linarith
  have h_imp :
      1 - δ ≤ P.real {ω | 0 < TauCeti.orderStatistic r' (fun i ↦ X i ω) →
        μ.real (Set.Iio (TauCeti.orderStatistic r' (fun i ↦ X i ω))) ≤ ε} := by
    refine h_le.trans (measureReal_mono ?_)
    intro ω hω _
    exact hω
  exact ⟨h_gt, h_le, h_imp⟩

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Explicit sample-bound witnesses for `ChanceConstrained.binomialCdf_le_of_alamo_bound` at
`(r, ε, δ, N) = (0, 1 / 2, exp (-1), 2)` and `(1, 1 / 2, exp (-2), 10)` (with positive discarding
`r = 1`), alongside boundary sharpness `binomialCdf 1 1 0.5 = 1 > 0.5`. -/
theorem alamo_bound_witness_and_sharpness :
    let ε : ℝ := 1 / 2
    let δ₀ : ℝ := Real.exp (-1)
    let δ₁ : ℝ := Real.exp (-2)
    (1 / ε) * ((0 : ℕ) + Real.log (1 / δ₀) + Real.sqrt (2 * (0 : ℕ) * Real.log (1 / δ₀))) ≤
        (2 : ℕ) ∧
      binomialCdf 0 2 ε ≤ δ₀ ∧
      (1 / ε) * ((1 : ℕ) + Real.log (1 / δ₁) + Real.sqrt (2 * (1 : ℕ) * Real.log (1 / δ₁))) ≤
        (10 : ℕ) ∧
      binomialCdf 1 10 ε ≤ δ₁ ∧
      binomialCdf 1 1 0.5 = 1 ∧
      ¬ binomialCdf 1 1 0.5 ≤ 0.5 := by
  intro ε δ₀ δ₁
  have hlog₀ : Real.log (1 / δ₀) = 1 := by
    dsimp [δ₀]
    rw [one_div, Real.log_inv, Real.log_exp]
    norm_num
  have hlog₁ : Real.log (1 / δ₁) = 2 := by
    dsimp [δ₁]
    rw [one_div, Real.log_inv, Real.log_exp]
    norm_num
  have hN₀ :
      (1 / ε) * ((0 : ℕ) + Real.log (1 / δ₀) + Real.sqrt (2 * (0 : ℕ) * Real.log (1 / δ₀))) ≤
        (2 : ℕ) := by
    rw [hlog₀]
    simp [ε]
  have hδ₀_le : δ₀ ≤ 1 := by
    calc
      δ₀ = Real.exp (-1) := rfl
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by norm_num)
      _ = 1 := Real.exp_zero
  have hB₀ : binomialCdf 0 2 ε ≤ δ₀ :=
    binomialCdf_le_of_alamo_bound (by norm_num [ε]) (by norm_num [ε]) (Real.exp_pos _) hδ₀_le hN₀
  have hsqrt4 : Real.sqrt (2 * (1 : ℕ) * 2) = 2 := by
    rw [show (2 * ((1 : ℕ) : ℝ) * 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hN₁ :
      (1 / ε) * ((1 : ℕ) + Real.log (1 / δ₁) + Real.sqrt (2 * (1 : ℕ) * Real.log (1 / δ₁))) ≤
        (10 : ℕ) := by
    rw [hlog₁, hsqrt4]
    norm_num [ε]
  have hδ₁_le : δ₁ ≤ 1 := by
    calc
      δ₁ = Real.exp (-2) := rfl
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by norm_num)
      _ = 1 := Real.exp_zero
  have hB₁ : binomialCdf 1 10 ε ≤ δ₁ :=
    binomialCdf_le_of_alamo_bound (by norm_num [ε]) (by norm_num [ε]) (Real.exp_pos _) hδ₁_le hN₁
  have hsharp : binomialCdf 1 1 0.5 = 1 :=
    binomialCdf_eq_one_of_le (le_refl 1) 0.5
  refine ⟨hN₀, hB₀, hN₁, hB₁, hsharp, ?_⟩
  rw [hsharp]
  norm_num

/-- Joint non-vacuity witness for `ChanceConstrained.orderStatistic_scaling` on the two-point
probability measure $\mu = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_\infty$ on $[0, \infty]$ with
$N = 1$, $r = 0$, $\varepsilon = 1/2$, and $\delta = 1/2$, where the positive-scaling event
$\{0 < X_{(0 : 1)}\}$ has probability $1/2$. -/
theorem orderStatistic_scaling_witness :
    let μ : Measure ℝ≥0∞ :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac ⊤
    let Ω := Fin 1 → ℝ≥0∞
    let P : Measure Ω := Measure.pi fun _ ↦ μ
    let X : Fin 1 → Ω → ℝ≥0∞ := fun i ω ↦ ω i
    let ε : ℝ := 1 / 2
    let δ : ℝ := 1 / 2
    let r' : Fin 1 := ⟨0, by decide⟩
    IsProbabilityMeasure μ ∧
      IsProbabilityMeasure P ∧
      0 < ε ∧
      ε < 1 ∧
      δ < 1 ∧
      binomialCdf 0 1 ε ≤ δ ∧
      iIndepFun X P ∧
      (∀ i, HasLaw (X i) μ P) ∧
      P.real {ω | 0 < TauCeti.orderStatistic r' (fun i ↦ X i ω)} = 1 / 2 ∧
      P.real {ω | ε < μ.real (Set.Iio (TauCeti.orderStatistic r' (fun i ↦ X i ω)))} ≤ δ ∧
      1 - δ ≤ P.real {ω | μ.real (Set.Iio (TauCeti.orderStatistic r' (fun i ↦ X i ω))) ≤ ε} ∧
      1 - δ ≤ P.real {ω | 0 < TauCeti.orderStatistic r' (fun i ↦ X i ω) →
        μ.real (Set.Iio (TauCeti.orderStatistic r' (fun i ↦ X i ω))) ≤ ε} := by
  intro μ Ω P X ε δ r'
  have hμ : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp [μ, ENNReal.inv_two_add_inv_two]
  have hP : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure _
  have hε0 : 0 < ε := by norm_num [ε]
  have hε1 : ε < 1 := by norm_num [ε]
  have hδ1 : δ < 1 := by norm_num [δ]
  have hBin : binomialCdf 0 1 ε ≤ δ := by
    rw [binomialCdf_zero_left]
    norm_num [ε, δ]
  have hindep : iIndepFun X P := iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hlaw : ∀ i, HasLaw (X i) μ P :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin 1 ↦ μ) i).hasLaw
  have hpos : P.real {ω | 0 < TauCeti.orderStatistic r' (fun i ↦ X i ω)} = 1 / 2 := by
    have hset :
        {ω : Ω | 0 < TauCeti.orderStatistic r' (fun i ↦ X i ω)} =
          {ω : Ω | (0 : ℝ≥0∞) < X 0 ω} := by
      ext ω
      have hr0 : r' = (0 : Fin 1) := Fin.ext rfl
      simp [X, hr0, TauCeti.orderStatistic_zero]
    rw [hset, (hlaw 0).measureReal_eq (measurableSet_Ioi (a := (0 : ℝ≥0∞)))]
    simp [μ, measureReal_def]
  obtain ⟨h1, h2, h3⟩ := orderStatistic_scaling μ hε0 hε1 hδ1 hBin hindep hlaw
  exact ⟨hμ, hP, hε0, hε1, hδ1, hBin, hindep, hlaw, hpos, h1, h2, h3⟩

end ChanceConstrained

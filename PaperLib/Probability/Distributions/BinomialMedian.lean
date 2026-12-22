module

public import TauCeti.Probability.Distributions.Beta.Quantile
public import TauCeti.Probability.Distributions.Binomial.Quantile

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Beta Mode–Median–Mean Inequalities and Binomial Medians

For positive shape parameters `a, b > 0`, `TauCeti.regularizedIncompleteBeta a b` is the
cumulative distribution function of `ProbabilityTheory.betaMeasure a b`, with interior inverse
`(betaMeasure a b).quantile u = TauCeti.inverseRegularizedIncompleteBeta a b u` for `u ∈ (0, 1)`.
Through `TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta` and
`TauCeti.Probability.binomial_cumulative_eq_regularizedIncompleteBeta`, sharp comparisons at level
`1 / 2` for `betaMeasure` translate directly into exact tail inequalities and median localization
for `ProbabilityTheory.binomial`:

1. **Reflection symmetry and midpoint comparisons**: reflection exchanges shape parameters via
   `Q_{a, b}(u) = 1 - Q_{b, a}(1 - u)`, fixes `1 / 2` at equal positive shapes, and yields strict
   midpoint comparisons whenever `a ≠ b`.
2. **Groeneveld–Meeden (1977) mode–median–mean inequalities for `betaMeasure`**: for `1 < a < b`,
   `(a - 1) / (a + b - 2) < (betaMeasure a b).quantile (1 / 2)`, and for `1 ≤ a < b`,
   `(betaMeasure a b).quantile (1 / 2) < a / (a + b)`, together with reflected forms for `b < a`.
3. **Lord (2010) strict integer-mean binomial tails and unique median**: for `1 ≤ m < n` and
   `(p : ℝ) = m / n`, both `Bin(n, p).real {j | m ≤ j} > 1 / 2` and
   `Bin(n, p).real {j | j ≤ m} > 1 / 2`; for all `n, m : ℕ` and `p : unitInterval` with
   `(n : ℝ) * (p : ℝ) = m`, `Bin(ℝ, n, p).quantile (1 / 2) = m`.
4. **Kaas–Buhrman (1980) general binomial tail bounds and floor–ceiling median localization**:
   for every `n : ℕ` and `p : unitInterval`, `1 / 2 < Bin(n, p).real (Ici ⌊n * p⌋₊)` and
   `1 / 2 < Bin(n, p).real (Iic ⌈n * p⌉₊)`, so `Bin(ℝ, n, p).quantile (1 / 2)` lies in
   `{⌊n * p⌋₊, ⌈n * p⌉₊}`.
5. **Concrete `[Nontrivial]` and floor–ceiling sharpness witnesses**: explicit evaluations for
   `betaMeasure 2 4`, `Bin(3, 1 / 3)`, `Bin(3, 2 / 5)`, and `Bin(3, 3 / 5)`.

## Main declarations

In the `ProbabilityTheory` namespace:

- `quantile_betaMeasure_symm`,
  `regularizedIncompleteBeta_self_one_half`, `inverseRegularizedIncompleteBeta_self_one_half`,
  `quantile_betaMeasure_self_one_half`, `one_half_lt_regularizedIncompleteBeta_one_half`,
  `quantile_betaMeasure_one_half_lt_one_half`, `regularizedIncompleteBeta_one_half_lt_one_half`,
  `one_half_lt_quantile_betaMeasure_one_half`.
- `regularizedIncompleteBeta_mode_lt_one_half`, `mode_lt_quantile_betaMeasure_one_half`,
  `one_half_lt_regularizedIncompleteBeta_mode`, `quantile_betaMeasure_one_half_lt_mode`,
  `one_half_lt_regularizedIncompleteBeta_mean`, `quantile_betaMeasure_one_half_lt_mean`,
  `regularizedIncompleteBeta_mean_lt_one_half`, `mean_lt_quantile_betaMeasure_one_half`.
- `one_half_lt_binomial_real_setOf_le_of_eq_div`, `one_half_lt_binomial_real_Ici_of_eq_div`,
  `one_half_lt_binomial_real_setOf_ge_of_eq_div`, `one_half_lt_binomial_real_Iic_of_eq_div`,
  `quantile_map_cast_binomial_one_half_of_mul_eq_natCast`.
- `one_half_lt_binomial_real_Ici_floor`, `one_half_le_binomial_real_Ici_floor`,
  `one_half_le_binomial_real_setOf_floor_le`, `one_half_lt_binomial_real_Iic_ceil`,
  `one_half_le_binomial_real_Iic_ceil`, `one_half_le_binomial_real_setOf_le_ceil`,
  `floor_mul_le_quantile_map_cast_binomial_one_half`,
  `quantile_map_cast_binomial_one_half_le_ceil_mul`,
  `quantile_map_cast_binomial_one_half_eq_floor_or_ceil`.
- `regularizedIncompleteBeta_two_four`, `one_fourth_lt_quantile_betaMeasure_two_four_lt_one_third`,
  `binomial_three_one_third_tails_and_median`, `binomial_three_two_fifths_ceil_tail_lt_one_half`,
  `binomial_three_three_fifths_floor_tail_lt_one_half`, `exists_binomial_real_Ici_ceil_lt_one_half`,
  `exists_binomial_real_Iic_floor_lt_one_half`.

## References

* Jinyoung Park, Huy Tuan Pham, *On a conjecture of Talagrand on selector processes and a
  consequence on positive empirical processes*, arXiv:2204.10309 (2022) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set TauCeti TauCeti.Probability
open scoped ProbabilityTheory Topology unitInterval

namespace ProbabilityTheory

/-! ### Reflection symmetry and midpoint comparisons for Beta laws -/

section BetaMidpoint

/-- **Reflection formula for interior Beta quantiles**: for `0 < a`, `0 < b`, and `u ∈ (0, 1)`,
`(betaMeasure a b).quantile u = 1 - (betaMeasure b a).quantile (1 - u)`. -/
theorem quantile_betaMeasure_symm {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : u ∈ Ioo 0 1) :
    (betaMeasure a b).quantile u = 1 - (betaMeasure b a).quantile (1 - u) := by
  have hu' : 1 - u ∈ Ioo 0 1 := ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩
  rw [quantile_betaMeasure ha hb hu, quantile_betaMeasure hb ha hu',
    TauCeti.inverseRegularizedIncompleteBeta_symm ha hb hu.1 hu.2]

/-- At equal positive shape parameters `0 < a`, `regularizedIncompleteBeta a a (1 / 2) = 1 / 2`. -/
theorem regularizedIncompleteBeta_self_one_half {a : ℝ} (ha : 0 < a) :
    regularizedIncompleteBeta a a (1 / 2) = 1 / 2 := by
  have h := regularizedIncompleteBeta_symm ha ha (1 / 2)
  norm_num at h
  linarith

/-- At equal positive shape parameters `0 < a`,
`inverseRegularizedIncompleteBeta a a (1 / 2) = 1 / 2`. -/
theorem inverseRegularizedIncompleteBeta_self_one_half {a : ℝ} (ha : 0 < a) :
    inverseRegularizedIncompleteBeta a a (1 / 2) = 1 / 2 := by
  conv_lhs => rw [← regularizedIncompleteBeta_self_one_half ha]
  exact inverseRegularizedIncompleteBeta_regularizedIncompleteBeta ha ha (by norm_num) (by norm_num)

/-- At equal positive shape parameters `0 < a`, the median `(betaMeasure a a).quantile (1 / 2)`
equals `1 / 2`. -/
theorem quantile_betaMeasure_self_one_half {a : ℝ} (ha : 0 < a) :
    (betaMeasure a a).quantile (1 / 2) = 1 / 2 := by
  rw [quantile_betaMeasure ha ha ⟨by norm_num, by norm_num⟩,
    inverseRegularizedIncompleteBeta_self_one_half ha]

private lemma quantile_betaMeasure_one_half_lt_iff {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    (betaMeasure a b).quantile (1 / 2) < x ↔ 1 / 2 < regularizedIncompleteBeta a b x := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  rw [quantile_betaMeasure ha hb hhalf]
  set q := inverseRegularizedIncompleteBeta a b (1 / 2)
  have hq : q ∈ Ioo 0 1 := inverseRegularizedIncompleteBeta_mem_Ioo ha hb hhalf.1 hhalf.2
  have hIq : regularizedIncompleteBeta a b q = 1 / 2 :=
    regularizedIncompleteBeta_inverse ha hb hhalf.1 hhalf.2
  rw [← hIq]
  exact ((strictMonoOn_regularizedIncompleteBeta ha hb).lt_iff_lt ⟨hq.1.le, hq.2.le⟩ hx).symm

private lemma lt_quantile_betaMeasure_one_half_iff {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) :
    x < (betaMeasure a b).quantile (1 / 2) ↔ regularizedIncompleteBeta a b x < 1 / 2 := by
  rw [Measure.lt_quantile_iff (betaMeasure a b) (by norm_num) (by norm_num),
    cdf_betaMeasure_eq ha hb]

/-- **Skewed Beta midpoint CDF inequality (`0 < a < b`)**: for `0 < a` and `a < b`, more than half
of the Beta mass lies below `1 / 2`, i.e., `1 / 2 < regularizedIncompleteBeta a b (1 / 2)`. -/
theorem one_half_lt_regularizedIncompleteBeta_one_half {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    1 / 2 < regularizedIncompleteBeta a b (1 / 2) := by
  have hb : 0 < b := ha.trans hab
  let g : ℝ → ℝ := fun t ↦ t ^ (a - 1) * (1 - t) ^ (b - 1)
  have hmem0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hmemh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmem1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hI_left : IntervalIntegrable g volume 0 (1 / 2) :=
    intervalIntegrable_rpow_mul_one_sub_rpow ha hb
  have hI_right : IntervalIntegrable g volume (1 / 2) 1 :=
    intervalIntegrable_rpow_mul_one_sub_rpow ha hb
  have hI_refl : IntervalIntegrable (fun t ↦ g (1 - t)) volume 0 (1 / 2) := by
    refine (intervalIntegrable_rpow_mul_one_sub_rpow hb ha).congr fun t _ ↦ ?_
    dsimp [g]; rw [sub_sub_cancel, mul_comm]
  have hsub_int : ∫ t in (0 : ℝ)..(1 / 2), g (1 - t) = ∫ t in (1 / 2 : ℝ)..1, g t := by
    have h := intervalIntegral.integral_comp_sub_left g (1 : ℝ) (a := 0) (b := 1 / 2)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_zero] at h
    exact h
  have htotal : (∫ t in (0 : ℝ)..(1 / 2), g t) + ∫ t in (0 : ℝ)..(1 / 2), g (1 - t) =
      beta a b := by
    rw [hsub_int, intervalIntegral.integral_add_adjacent_intervals hI_left hI_right,
      integral_rpow_mul_one_sub_rpow ha hb]
  have hpos_diff : 0 < ∫ t in (0 : ℝ)..(1 / 2), (g t - g (1 - t)) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hI_left.sub hI_refl)
      (fun t ht ↦ ?_) (by norm_num)
    have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hsplit1 : (1 - t) ^ (b - 1) = (1 - t) ^ (a - 1) * (1 - t) ^ (b - a) := by
      rw [← Real.rpow_add h1t]; congr 1; ring
    have hsplit2 : t ^ (b - 1) = t ^ (a - 1) * t ^ (b - a) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    dsimp [g]
    rw [sub_sub_cancel, hsplit1, hsplit2,
      show t ^ (a - 1) * ((1 - t) ^ (a - 1) * (1 - t) ^ (b - a)) -
          (1 - t) ^ (a - 1) * (t ^ (a - 1) * t ^ (b - a)) =
          t ^ (a - 1) * (1 - t) ^ (a - 1) * ((1 - t) ^ (b - a) - t ^ (b - a)) by ring]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos ht0 _) (Real.rpow_pos_of_pos h1t _))
      (sub_pos.mpr (Real.rpow_lt_rpow ht0.le (by linarith [ht.2]) (sub_pos.mpr hab)))
  rw [intervalIntegral.integral_sub hI_left hI_refl] at hpos_diff
  rw [regularizedIncompleteBeta_def_of_mem_Icc ha hb hmemh]
  change 1 / 2 < (∫ t in (0 : ℝ)..(1 / 2), g t) / beta a b
  rw [lt_div_iff₀ (beta_pos ha hb)]; linarith

/-- **Skewed Beta midpoint quantile inequality (`0 < a < b`)**: for `0 < a` and `a < b`, the median
`(betaMeasure a b).quantile (1 / 2)` is strictly less than `1 / 2`. -/
theorem quantile_betaMeasure_one_half_lt_one_half {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (betaMeasure a b).quantile (1 / 2) < 1 / 2 :=
  (quantile_betaMeasure_one_half_lt_iff ha (ha.trans hab) ⟨by norm_num, by norm_num⟩).2
    (one_half_lt_regularizedIncompleteBeta_one_half ha hab)

/-- **Reflected Beta midpoint CDF inequality (`0 < b < a`)**: for `0 < b` and `b < a`,
`regularizedIncompleteBeta a b (1 / 2) < 1 / 2`. -/
theorem regularizedIncompleteBeta_one_half_lt_one_half {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    regularizedIncompleteBeta a b (1 / 2) < 1 / 2 := by
  rw [regularizedIncompleteBeta_symm (hb.trans hba) hb (1 / 2),
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  linarith [one_half_lt_regularizedIncompleteBeta_one_half hb hba]

/-- **Reflected Beta midpoint quantile inequality (`0 < b < a`)**: for `0 < b` and `b < a`,
`1 / 2 < (betaMeasure a b).quantile (1 / 2)`. -/
theorem one_half_lt_quantile_betaMeasure_one_half {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    1 / 2 < (betaMeasure a b).quantile (1 / 2) :=
  (lt_quantile_betaMeasure_one_half_iff (hb.trans hba) hb).2
    (regularizedIncompleteBeta_one_half_lt_one_half hb hba)

end BetaMidpoint

/-! ### Groeneveld–Meeden mode–median–mean inequalities for Beta laws -/

section GroeneveldMeeden

/-- Derivative of the symmetric Beta log-kernel difference around a point `c ∈ (0, 1 / 2)` at
displacement `u ∈ [0, c)`. -/
private lemma hasDerivAt_betaSymLogDiff {a b c u : ℝ} (hc0 : 0 < c) (hc2 : 2 * c < 1)
    (hu0 : 0 ≤ u) (huc : u < c) :
    HasDerivAt
      (fun t ↦ (a - 1) * Real.log (c + t) + (b - 1) * Real.log (1 - c - t) -
        (a - 1) * Real.log (c - t) - (b - 1) * Real.log (1 - c + t))
      (2 * (((b - 1) * (1 - c) - (a - 1) * c) * u ^ 2 -
        c * (1 - c) * ((b - 1) * c - (a - 1) * (1 - c))) /
        ((c ^ 2 - u ^ 2) * ((1 - c) ^ 2 - u ^ 2))) u := by
  have hcu_pos : 0 < c + u := by linarith
  have h1cu_pos : 0 < 1 - c - u := by linarith
  have hc_sub_pos : 0 < c - u := by linarith
  have h1c_add_pos : 0 < 1 - c + u := by linarith
  have h1 : HasDerivAt (fun t ↦ (a - 1) * Real.log (c + t)) ((a - 1) * (1 / (c + u))) u := by
    simpa using (((hasDerivAt_id u).const_add c).log hcu_pos.ne').const_mul (a - 1)
  have h2 : HasDerivAt (fun t ↦ (b - 1) * Real.log (1 - c - t))
      ((b - 1) * (-1 / (1 - c - u))) u := by
    simpa [div_eq_mul_inv] using
      (((hasDerivAt_id u).const_sub (1 - c)).log h1cu_pos.ne').const_mul (b - 1)
  have h3 : HasDerivAt (fun t ↦ (a - 1) * Real.log (c - t)) ((a - 1) * (-1 / (c - u))) u := by
    simpa [div_eq_mul_inv] using
      (((hasDerivAt_id u).const_sub c).log hc_sub_pos.ne').const_mul (a - 1)
  have h4 : HasDerivAt (fun t ↦ (b - 1) * Real.log (1 - c + t))
      ((b - 1) * (1 / (1 - c + u))) u := by
    simpa using (((hasDerivAt_id u).const_add (1 - c)).log h1c_add_pos.ne').const_mul (b - 1)
  refine (((h1.add h2).sub h3).sub h4).congr_deriv ?_
  rw [show c ^ 2 - u ^ 2 = (c + u) * (c - u) by ring,
    show (1 - c) ^ 2 - u ^ 2 = (1 - c - u) * (1 - c + u) by ring]
  field_simp [hcu_pos.ne', h1cu_pos.ne', hc_sub_pos.ne', h1c_add_pos.ne']; ring

/-- Relation between the sign of the symmetric log-kernel difference and the unnormalized Beta
kernel `t ^ (a - 1) * (1 - t) ^ (b - 1)`. -/
private lemma betaSymLogDiff_pos_iff {a b c u : ℝ} (hc0 : 0 < c) (hc2 : 2 * c < 1)
    (hu0 : 0 ≤ u) (huc : u < c) :
    0 < (a - 1) * Real.log (c + u) + (b - 1) * Real.log (1 - c - u) -
        (a - 1) * Real.log (c - u) - (b - 1) * Real.log (1 - c + u) ↔
      (c - u) ^ (a - 1) * (1 - (c - u)) ^ (b - 1) <
        (c + u) ^ (a - 1) * (1 - (c + u)) ^ (b - 1) := by
  have hcu : 0 < c + u := by linarith
  have h1cu : 0 < 1 - c - u := by linarith
  have hc_sub : 0 < c - u := by linarith
  have h1c_add : 0 < 1 - c + u := by linarith
  have hL : (c - u) ^ (a - 1) * (1 - (c - u)) ^ (b - 1) =
      Real.exp ((a - 1) * Real.log (c - u) + (b - 1) * Real.log (1 - c + u)) := by
    rw [show 1 - (c - u) = 1 - c + u by ring, Real.exp_add,
      Real.rpow_def_of_pos hc_sub, Real.rpow_def_of_pos h1c_add]; ring_nf
  have hR : (c + u) ^ (a - 1) * (1 - (c + u)) ^ (b - 1) =
      Real.exp ((a - 1) * Real.log (c + u) + (b - 1) * Real.log (1 - c - u)) := by
    rw [show 1 - (c + u) = 1 - c - u by ring, Real.exp_add,
      Real.rpow_def_of_pos hcu, Real.rpow_def_of_pos h1cu]; ring_nf
  rw [hL, hR, Real.exp_lt_exp]
  constructor <;> intro h <;> linarith

/-- **Groeneveld–Meeden Mode–Median CDF Inequality (`1 < a < b`)**: for `1 < a` and `a < b`, the
cumulative mass at the interior mode `M = (a - 1) / (a + b - 2)` satisfies
`regularizedIncompleteBeta a b ((a - 1) / (a + b - 2)) < 1 / 2`. -/
theorem regularizedIncompleteBeta_mode_lt_one_half {a b : ℝ} (ha : 1 < a) (hab : a < b) :
    regularizedIncompleteBeta a b ((a - 1) / (a + b - 2)) < 1 / 2 := by
  have hb : 1 < b := ha.trans hab
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hden : 0 < a + b - 2 := by linarith
  set M := (a - 1) / (a + b - 2)
  have hM0 : 0 < M := div_pos (by linarith) hden
  have h2M : 2 * M < 1 := by
    dsimp [M]; rw [mul_div_assoc', div_lt_one hden]; linarith
  have hbal : (b - 1) * M - (a - 1) * (1 - M) = 0 := by
    have h1M : 1 - M = (b - 1) / (a + b - 2) := by dsimp [M]; field_simp [hden.ne']; ring
    rw [h1M]; dsimp [M]; field_simp [hden.ne']; ring
  have hA : 0 < (b - 1) * (1 - M) - (a - 1) * M := by
    have hM_lt : M < 1 - M := by linarith
    nlinarith [mul_lt_mul_of_pos_left hM_lt (sub_pos.mpr ha)]
  let h : ℝ → ℝ := fun t ↦
    (a - 1) * Real.log (M + t) + (b - 1) * Real.log (1 - M - t) -
      (a - 1) * Real.log (M - t) - (b - 1) * Real.log (1 - M + t)
  have hh0 : h 0 = 0 := by simp [h]
  have hmono : StrictMonoOn h (Ico 0 M) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 M)
      (fun u hu ↦ (hasDerivAt_betaSymLogDiff hM0 h2M hu.1 hu.2).continuousAt.continuousWithinAt)
      fun u hu ↦ ?_
    rw [interior_Ico] at hu
    have hd := hasDerivAt_betaSymLogDiff (a := a) (b := b) hM0 h2M hu.1.le hu.2
    rw [hbal, mul_zero, sub_zero] at hd
    rw [hd.deriv]
    have hm2 : 0 < M ^ 2 - u ^ 2 := by
      rw [show M ^ 2 - u ^ 2 = (M - u) * (M + u) by ring]
      exact mul_pos (by linarith [hu.2]) (by linarith [hu.1, hM0])
    have h1m2 : 0 < (1 - M) ^ 2 - u ^ 2 := by
      rw [show (1 - M) ^ 2 - u ^ 2 = (1 - M - u) * (1 - M + u) by ring]
      exact mul_pos (by linarith [hu.2, h2M]) (by linarith [hu.1, h2M])
    have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu.1
    positivity
  let k : ℝ → ℝ := fun x ↦ x ^ (a - 1) * (1 - x) ^ (b - 1)
  have hk_cont : Continuous k :=
    (Real.continuous_rpow_const (sub_pos.mpr ha).le).mul
      ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr (sub_pos.mpr hb).le)
  have hk_lt : ∀ u ∈ Ioo 0 M, k (M - u) < k (M + u) := fun u hu ↦
    (betaSymLogDiff_pos_iff hM0 h2M hu.1.le hu.2).1
      (hh0 ▸ hmono ⟨le_rfl, hM0⟩ ⟨hu.1.le, hu.2⟩ hu.1)
  have hIk_minus : IntervalIntegrable (fun u ↦ k (M - u)) volume 0 M :=
    (hk_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable (μ := volume) 0 M
  have hIk_plus : IntervalIntegrable (fun u ↦ k (M + u)) volume 0 M :=
    (hk_cont.comp (continuous_const.add continuous_id)).intervalIntegrable (μ := volume) 0 M
  have hint_minus : ∫ u in (0 : ℝ)..M, k (M - u) = ∫ t in (0 : ℝ)..M, k t := by
    have hc := intervalIntegral.integral_comp_sub_left k M (a := 0) (b := M)
    rw [sub_self, sub_zero] at hc
    exact hc
  have hint_plus : ∫ u in (0 : ℝ)..M, k (M + u) = ∫ t in M..(2 * M), k t := by
    have hc := intervalIntegral.integral_comp_add_left k M (a := 0) (b := M)
    rw [add_zero, ← two_mul] at hc
    exact hc
  have hdiff_pos : 0 < ∫ u in (0 : ℝ)..M, (k (M + u) - k (M - u)) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hIk_plus.sub hIk_minus)
      (fun u hu ↦ sub_pos.mpr (hk_lt u hu)) hM0
  rw [intervalIntegral.integral_sub hIk_plus hIk_minus, hint_plus, hint_minus] at hdiff_pos
  have htail_nonneg : 0 ≤ ∫ t in (2 * M)..1, k t :=
    intervalIntegral.integral_nonneg h2M.le fun t ht ↦
      mul_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _) (Real.rpow_nonneg (by linarith [ht.2]) _)
  have hM1_split := intervalIntegral.integral_add_adjacent_intervals
    (hk_cont.intervalIntegrable (μ := volume) M (2 * M))
    (hk_cont.intervalIntegrable (μ := volume) (2 * M) 1)
  have h01_split := intervalIntegral.integral_add_adjacent_intervals
    (hk_cont.intervalIntegrable (μ := volume) 0 M)
    (hk_cont.intervalIntegrable (μ := volume) M 1)
  rw [integral_rpow_mul_one_sub_rpow ha0 hb0] at h01_split
  rw [regularizedIncompleteBeta_def_of_mem_Icc ha0 hb0 ⟨hM0.le, by linarith⟩]
  change (∫ t in (0 : ℝ)..M, k t) / beta a b < 1 / 2
  rw [div_lt_iff₀ (beta_pos ha0 hb0)]
  linarith

/-- **Groeneveld–Meeden Mode–Median Inequality (`1 < a < b`)**: for `1 < a` and `a < b`, the mode
`(a - 1) / (a + b - 2)` is strictly less than the median `(betaMeasure a b).quantile (1 / 2)`. -/
theorem mode_lt_quantile_betaMeasure_one_half {a b : ℝ} (ha : 1 < a) (hab : a < b) :
    (a - 1) / (a + b - 2) < (betaMeasure a b).quantile (1 / 2) :=
  (lt_quantile_betaMeasure_one_half_iff (zero_lt_one.trans ha)
    (zero_lt_one.trans (ha.trans hab))).2 (regularizedIncompleteBeta_mode_lt_one_half ha hab)

/-- **Reflected Mode–Median CDF Inequality (`1 < b < a`)**: for `1 < b` and `b < a`,
`1 / 2 < regularizedIncompleteBeta a b ((a - 1) / (a + b - 2))`. -/
theorem one_half_lt_regularizedIncompleteBeta_mode {a b : ℝ} (hb : 1 < b) (hba : b < a) :
    1 / 2 < regularizedIncompleteBeta a b ((a - 1) / (a + b - 2)) := by
  have ha0 : 0 < a := zero_lt_one.trans (hb.trans hba)
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hden : a + b - 2 ≠ 0 := by linarith
  have hrefl : 1 - (a - 1) / (a + b - 2) = (b - 1) / (b + a - 2) := by
    rw [show b + a - 2 = a + b - 2 by ring]; field_simp [hden]; ring
  rw [regularizedIncompleteBeta_symm ha0 hb0, hrefl]
  linarith [regularizedIncompleteBeta_mode_lt_one_half hb hba]

/-- **Reflected Mode–Median Inequality (`1 < b < a`)**: for `1 < b` and `b < a`, the median
`(betaMeasure a b).quantile (1 / 2)` is strictly less than the mode `(a - 1) / (a + b - 2)`. -/
theorem quantile_betaMeasure_one_half_lt_mode {a b : ℝ} (hb : 1 < b) (hba : b < a) :
    (betaMeasure a b).quantile (1 / 2) < (a - 1) / (a + b - 2) := by
  have ha0 : 0 < a := zero_lt_one.trans (hb.trans hba)
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hden : 0 < a + b - 2 := by linarith
  have hmem : (a - 1) / (a + b - 2) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).2 (by linarith)⟩
  exact (quantile_betaMeasure_one_half_lt_iff ha0 hb0 hmem).2
    (one_half_lt_regularizedIncompleteBeta_mode hb hba)

/-- Single-crossing lemma at the Beta median `m` when `1 < a < b`: there exists `u₀ ∈ (0, m)` such
that `(u - u₀) * (k (m + u) - k (m - u)) ≥ 0` for all `u ∈ [0, m]`. -/
private lemma exists_single_crossing_at_beta_median {a b m : ℝ} (ha : 1 < a) (hab : a < b)
    (hMm : (a - 1) / (a + b - 2) < m) (hm2 : m < 1 / 2) :
    ∃ u₀ ∈ Ioo 0 m, ∀ u ∈ Icc 0 m,
      0 ≤ (u - u₀) *
        (((m + u) ^ (a - 1) * (1 - (m + u)) ^ (b - 1)) -
          ((m - u) ^ (a - 1) * (1 - (m - u)) ^ (b - 1))) := by
  have hb : 1 < b := ha.trans hab
  have ha1 : 0 < a - 1 := sub_pos.mpr ha
  have hb1 : 0 < b - 1 := sub_pos.mpr hb
  have hden : 0 < a + b - 2 := by linarith
  have hm0 : 0 < m := (div_pos ha1 hden).trans hMm
  have h2m : 2 * m < 1 := by linarith
  have hbal_pos : 0 < (b - 1) * m - (a - 1) * (1 - m) := by
    have hlt := (div_lt_iff₀ hden).1 hMm; linarith
  set A := (b - 1) * (1 - m) - (a - 1) * m
  set B := m * (1 - m) * ((b - 1) * m - (a - 1) * (1 - m))
  have hA : 0 < A := by
    have hm_lt : m < 1 - m := by linarith
    dsimp [A]; nlinarith [mul_lt_mul_of_pos_left hm_lt ha1]
  have hB : 0 < B := mul_pos (mul_pos hm0 (by linarith)) hbal_pos
  let k : ℝ → ℝ := fun x ↦ x ^ (a - 1) * (1 - x) ^ (b - 1)
  have hk_cont : Continuous k :=
    (Real.continuous_rpow_const ha1.le).mul
      ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hb1.le)
  let D : ℝ → ℝ := fun u ↦ k (m + u) - k (m - u)
  have hD_cont : Continuous D :=
    (hk_cont.comp (continuous_const.add continuous_id)).sub
      (hk_cont.comp (continuous_const.sub continuous_id))
  have hDm_pos : 0 < D m := by
    dsimp [D, k]
    rw [sub_self, Real.zero_rpow ha1.ne', zero_mul, sub_zero, ← two_mul]
    exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by linarith) _)
  obtain ⟨u₁, hu₁_mem, hDu₁⟩ : ∃ u₁ ∈ Ioo 0 m, 0 < D u₁ :=
    (Filter.eventually_and.2 ⟨Ioo_mem_nhdsLT hm0,
      (hD_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (lt_mem_nhds hDm_pos)⟩).exists
  let h : ℝ → ℝ := fun t ↦
    (a - 1) * Real.log (m + t) + (b - 1) * Real.log (1 - m - t) -
      (a - 1) * Real.log (m - t) - (b - 1) * Real.log (1 - m + t)
  have hh0 : h 0 = 0 := by simp [h]
  have hhu₁ : 0 < h u₁ :=
    (betaSymLogDiff_pos_iff hm0 h2m hu₁_mem.1.le hu₁_mem.2).2 (sub_pos.mp hDu₁)
  set r := √(B / A)
  have hr0 : 0 < r := Real.sqrt_pos.mpr (div_pos hB hA)
  have hr_sq : A * r ^ 2 = B := by
    rw [Real.sq_sqrt (div_pos hB hA).le, mul_div_cancel₀ _ hA.ne']
  have hderiv : ∀ u ∈ Ico 0 m,
      HasDerivAt h (2 * (A * u ^ 2 - B) / ((m ^ 2 - u ^ 2) * ((1 - m) ^ 2 - u ^ 2))) u :=
    fun u hu ↦ hasDerivAt_betaSymLogDiff hm0 h2m hu.1 hu.2
  have hcont_Ico : ContinuousOn h (Ico 0 m) :=
    fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt
  have hden_pos_of : ∀ {u : ℝ}, 0 < u → u < m → 0 < (m ^ 2 - u ^ 2) * ((1 - m) ^ 2 - u ^ 2) := by
    intro u hu0 hum
    rw [show m ^ 2 - u ^ 2 = (m - u) * (m + u) by ring,
      show (1 - m) ^ 2 - u ^ 2 = (1 - m - u) * (1 - m + u) by ring]
    exact mul_pos (mul_pos (by linarith) (by linarith))
      (mul_pos (by linarith) (by linarith))
  have hanti_sub : ∀ {w : ℝ}, w < m → w ≤ r → StrictAntiOn h (Icc 0 w) := by
    intro w hwm hwr
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 w)
      (hcont_Ico.mono fun x hx ↦ ⟨hx.1, hx.2.trans_lt hwm⟩) fun u hu ↦ ?_
    rw [interior_Icc] at hu
    rw [(hderiv u ⟨hu.1.le, hu.2.trans hwm⟩).deriv]
    have hsq : u ^ 2 < r ^ 2 := pow_lt_pow_left₀ (hu.2.trans_le hwr) hu.1.le two_ne_zero
    have hnum : 2 * (A * u ^ 2 - B) < 0 := by
      rw [← hr_sq, show A * u ^ 2 - A * r ^ 2 = A * (u ^ 2 - r ^ 2) by ring]
      exact mul_neg_of_pos_of_neg two_pos (mul_neg_of_pos_of_neg hA (sub_neg.mpr hsq))
    exact div_neg_of_neg_of_pos hnum (hden_pos_of hu.1 (hu.2.trans hwm))
  have hr_lt_u₁ : r < u₁ := by
    by_contra! hu₁_le_r
    linarith [hanti_sub hu₁_mem.2 hu₁_le_r ⟨le_rfl, hu₁_mem.1.le⟩
      ⟨hu₁_mem.1.le, le_rfl⟩ hu₁_mem.1]
  have hanti_r : StrictAntiOn h (Icc 0 r) := hanti_sub (hr_lt_u₁.trans hu₁_mem.2) le_rfl
  have hmono_r : StrictMonoOn h (Ico r m) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico r m)
      (hcont_Ico.mono fun x hx ↦ ⟨hr0.le.trans hx.1, hx.2⟩) fun u hu ↦ ?_
    rw [interior_Ico] at hu
    rw [(hderiv u ⟨(hr0.trans hu.1).le, hu.2⟩).deriv]
    have hsq : r ^ 2 < u ^ 2 := pow_lt_pow_left₀ hu.1 hr0.le two_ne_zero
    have hnum : 0 < 2 * (A * u ^ 2 - B) := by
      rw [← hr_sq, show A * u ^ 2 - A * r ^ 2 = A * (u ^ 2 - r ^ 2) by ring]
      exact mul_pos two_pos (mul_pos hA (sub_pos.mpr hsq))
    exact div_pos hnum (hden_pos_of (hr0.trans hu.1) hu.2)
  have hhr_neg : h r < 0 := hh0 ▸ hanti_r ⟨le_rfl, hr0.le⟩ ⟨hr0.le, le_rfl⟩ hr0
  obtain ⟨u₀, hu₀_mem, hhu₀⟩ : ∃ u₀ ∈ Ioo r u₁, h u₀ = 0 :=
    intermediate_value_Ioo hr_lt_u₁.le
      (hcont_Ico.mono fun x hx ↦ ⟨hr0.le.trans hx.1, hx.2.trans_lt hu₁_mem.2⟩) ⟨hhr_neg, hhu₁⟩
  have hu₀_Ioo : u₀ ∈ Ioo 0 m := ⟨hr0.trans hu₀_mem.1, hu₀_mem.2.trans hu₁_mem.2⟩
  refine ⟨u₀, hu₀_Ioo, fun u hu ↦ ?_⟩
  rcases eq_or_lt_of_le hu.1 with rfl | hu0_pos
  · simp [sub_self]
  rcases eq_or_lt_of_le hu.2 with rfl | hum_lt
  · exact mul_nonneg (sub_nonneg.mpr hu₀_Ioo.2.le) hDm_pos.le
  rcases lt_trichotomy u u₀ with hu_lt | rfl | hu_gt
  · have hh_neg : h u < 0 := by
      rcases le_or_gt u r with hur | hru
      · exact hh0 ▸ hanti_r ⟨le_rfl, hr0.le⟩ ⟨hu0_pos.le, hur⟩ hu0_pos
      · exact hhu₀ ▸ hmono_r ⟨hru.le, hum_lt⟩ ⟨hu₀_mem.1.le, hu₀_Ioo.2⟩ hu_lt
    have hD_le : D u ≤ 0 := by
      by_contra! hD_pos
      linarith [(betaSymLogDiff_pos_iff hm0 h2m hu0_pos.le hum_lt).2 (sub_pos.mp hD_pos)]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hu_lt.le) hD_le
  · simp
  · have hh_pos : 0 < h u := hhu₀ ▸ hmono_r ⟨hu₀_mem.1.le, hu₀_Ioo.2⟩
      ⟨(hu₀_mem.1.trans hu_gt).le, hum_lt⟩ hu_gt
    have hD_pos : 0 < D u :=
      sub_pos.mpr ((betaSymLogDiff_pos_iff hm0 h2m hu0_pos.le hum_lt).1 hh_pos)
    exact mul_nonneg (sub_nonneg.mpr hu_gt.le) hD_pos.le

/-- **Groeneveld–Meeden Median–Mean Inequality (`1 ≤ a < b`)**: for `1 ≤ a` and `a < b`, the median
`(betaMeasure a b).quantile (1 / 2)` is strictly less than the mean `a / (a + b)`. -/
theorem quantile_betaMeasure_one_half_lt_mean {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) :
    (betaMeasure a b).quantile (1 / 2) < a / (a + b) := by
  have hb : 1 < b := ha.trans_lt hab
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hab_pos : 0 < a + b := add_pos ha0 hb0
  have hmean_mem : a / (a + b) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ha0.le hab_pos.le, (div_le_one hab_pos).2 (by linarith)⟩
  rcases ha.eq_or_lt with rfl | ha1
  · rw [quantile_betaMeasure_one_half_lt_iff one_pos hb0 hmean_mem,
      regularizedIncompleteBeta_one_left hb0 hmean_mem.1 hmean_mem.2]
    have h1 : 1 - (1 : ℝ) / (1 + b) = (1 + b⁻¹)⁻¹ := by field_simp [hb0.ne', hab_pos.ne']; ring
    have hbern : 2 < (1 + b⁻¹) ^ b := by
      have h := one_add_mul_self_lt_rpow_one_add (s := b⁻¹)
        (by linarith [inv_nonneg.mpr hb0.le]) (inv_ne_zero hb0.ne') hb
      rwa [mul_inv_cancel₀ hb0.ne', show (1 : ℝ) + 1 = 2 by norm_num] at h
    rw [h1, Real.inv_rpow (by positivity)]
    have hinv_lt : ((1 + b⁻¹) ^ b)⁻¹ < 1 / 2 := by
      rw [one_div]; exact inv_strictAnti₀ two_pos hbern
    linarith
  · set m := (betaMeasure a b).quantile (1 / 2)
    have hMm : (a - 1) / (a + b - 2) < m := mode_lt_quantile_betaMeasure_one_half ha1 hab
    have hm2 : m < 1 / 2 := quantile_betaMeasure_one_half_lt_one_half ha0 hab
    have hden : 0 < a + b - 2 := by linarith
    have hm0 : 0 < m := (div_pos (sub_pos.mpr ha1) hden).trans hMm
    have hm1 : m < 1 := by linarith
    have hIm : regularizedIncompleteBeta a b m = 1 / 2 := by
      have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
      rw [show m = (betaMeasure a b).quantile (1 / 2) from rfl,
        quantile_betaMeasure ha0 hb0 hhalf,
        regularizedIncompleteBeta_inverse ha0 hb0 hhalf.1 hhalf.2]
    obtain ⟨u₀, hu₀, hcross⟩ := exists_single_crossing_at_beta_median ha1 hab hMm hm2
    let k : ℝ → ℝ := fun x ↦ x ^ (a - 1) * (1 - x) ^ (b - 1)
    have hk_cont : Continuous k :=
      (Real.continuous_rpow_const (sub_pos.mpr ha1).le).mul
        ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr (sub_pos.mpr hb).le)
    have hint_01 : ∫ x in (0 : ℝ)..1, k x = beta a b :=
      integral_rpow_mul_one_sub_rpow ha0 hb0
    have hint_0m : ∫ x in (0 : ℝ)..m, k x = beta a b / 2 := by
      rw [regularizedIncompleteBeta_def_of_mem_Icc ha0 hb0 ⟨hm0.le, hm1.le⟩] at hIm
      have hne := (beta_pos ha0 hb0).ne'
      field_simp [hne] at hIm ⊢; linarith
    have hint_m1 : ∫ x in m..1, k x = beta a b / 2 := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hk_cont.intervalIntegrable (μ := volume) 0 m)
        (hk_cont.intervalIntegrable (μ := volume) m 1)
      linarith
    have hint_xk : ∫ x in (0 : ℝ)..1, x * k x = a / (a + b) * beta a b := by
      have hcongr : ∫ x in (0 : ℝ)..1, x * k x =
          ∫ x in (0 : ℝ)..1, x ^ ((a + 1) - 1) * (1 - x) ^ (b - 1) := by
        refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ ?_)
        rw [uIoc_of_le zero_le_one] at hx
        dsimp [k]
        rw [add_sub_cancel_right, ← mul_assoc, mul_comm x (x ^ (a - 1)),
          ← Real.rpow_add_one hx.1.ne', sub_add_cancel]
      rw [hcongr, integral_rpow_mul_one_sub_rpow (by linarith) hb0,
        beta_add_one_left ha0.ne' hab_pos.ne']
    have hci {f : ℝ → ℝ} (hf : Continuous f) (u v : ℝ) : IntervalIntegrable f volume u v :=
      hf.intervalIntegrable u v
    have hlhs : (a / (a + b) - m) * beta a b =
        (∫ u in (0 : ℝ)..m, (u - u₀) * (k (m + u) - k (m - u))) +
          ∫ u in m..(1 - m), (u - u₀) * k (m + u) := by
      have hxm_split : (a / (a + b) - m) * beta a b =
          (∫ x in (0 : ℝ)..m, (x - m) * k x) + ∫ x in m..1, (x - m) * k x := by
        have h4 : ∫ x in (0 : ℝ)..1, (x - m) * k x = (a / (a + b) - m) * beta a b := by
          have hsub : (fun x ↦ (x - m) * k x) = fun x ↦ x * k x - m * k x := by ext x; ring
          rw [hsub, intervalIntegral.integral_sub (hci (by fun_prop) 0 1) (hci (by fun_prop) 0 1),
            intervalIntegral.integral_const_mul, hint_xk, hint_01]; ring
        have h3 := intervalIntegral.integral_add_adjacent_intervals
          (f := fun x ↦ (x - m) * k x) (hci (by fun_prop) 0 m) (hci (by fun_prop) m 1)
        linarith
      have hcov1 : ∫ u in (0 : ℝ)..m, (m - u - m + u₀) * k (m - u) =
          ∫ x in (0 : ℝ)..m, (x - m + u₀) * k x := by
        have hc := intervalIntegral.integral_comp_sub_left
          (fun x ↦ (x - m + u₀) * k x) m (a := 0) (b := m)
        rw [sub_self, sub_zero] at hc; exact hc
      have hcov2' : ∫ u in (0 : ℝ)..(1 - m), (u - u₀) * k (m + u) =
          ∫ x in m..1, (x - m - u₀) * k x := by
        have hc := intervalIntegral.integral_comp_add_left
          (fun x ↦ (x - m - u₀) * k x) m (a := 0) (b := 1 - m)
        rw [add_zero, add_sub_cancel] at hc; simpa only [add_sub_cancel_left] using hc
      have hcov2_split := (intervalIntegral.integral_add_adjacent_intervals
        (hci (by fun_prop : Continuous fun u ↦ (u - u₀) * k (m + u)) 0 m)
        (hci (by fun_prop) m (1 - m))).symm
      have h1_lin : ∫ x in (0 : ℝ)..m, (x - m + u₀) * k x =
          (∫ x in (0 : ℝ)..m, (x - m) * k x) + u₀ * (beta a b / 2) := by
        have hadd : (fun x ↦ (x - m + u₀) * k x) = fun x ↦ (x - m) * k x + u₀ * k x := by
          ext x; ring
        rw [hadd, intervalIntegral.integral_add (hci (by fun_prop) 0 m) (hci (by fun_prop) 0 m),
          intervalIntegral.integral_const_mul, hint_0m]
      have h2_lin : ∫ x in m..1, (x - m - u₀) * k x =
          (∫ x in m..1, (x - m) * k x) - u₀ * (beta a b / 2) := by
        have hsub : (fun x ↦ (x - m - u₀) * k x) = fun x ↦ (x - m) * k x - u₀ * k x := by
          ext x; ring
        rw [hsub, intervalIntegral.integral_sub (hci (by fun_prop) m 1) (hci (by fun_prop) m 1),
          intervalIntegral.integral_const_mul, hint_m1]
      have hcomb : (∫ u in (0 : ℝ)..m, (u - u₀) * k (m + u)) +
            (∫ u in (0 : ℝ)..m, (m - u - m + u₀) * k (m - u)) =
          ∫ u in (0 : ℝ)..m, (u - u₀) * (k (m + u) - k (m - u)) := by
        rw [← intervalIntegral.integral_add (hci (by fun_prop) 0 m) (hci (by fun_prop) 0 m)]
        exact intervalIntegral.integral_congr fun u _ ↦ by ring
      linarith
    have hI1_nonneg : 0 ≤ ∫ u in (0 : ℝ)..m, (u - u₀) * (k (m + u) - k (m - u)) :=
      intervalIntegral.integral_nonneg hm0.le fun u hu ↦ hcross u hu
    have hI2_pos : 0 < ∫ u in m..(1 - m), (u - u₀) * k (m + u) := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on (hci (by fun_prop) m (1 - m))
        (fun u hu ↦ mul_pos (by linarith [hu₀.2, hu.1])
          (mul_pos (Real.rpow_pos_of_pos (by linarith [hm0, hu.1]) _)
            (Real.rpow_pos_of_pos (by linarith [hu.2]) _))) (by linarith)
    linarith [pos_of_mul_pos_left (by linarith : 0 < (a / (a + b) - m) * beta a b)
      (beta_pos ha0 hb0).le]

/-- **Groeneveld–Meeden Median–Mean CDF Inequality (`1 ≤ a < b`)**: for `1 ≤ a` and `a < b`,
`1 / 2 < regularizedIncompleteBeta a b (a / (a + b))`. -/
theorem one_half_lt_regularizedIncompleteBeta_mean {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) :
    1 / 2 < regularizedIncompleteBeta a b (a / (a + b)) := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hb0 : 0 < b := ha0.trans hab
  have hab_pos : 0 < a + b := add_pos ha0 hb0
  have hmem : a / (a + b) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ha0.le hab_pos.le, (div_le_one hab_pos).2 (by linarith)⟩
  exact (quantile_betaMeasure_one_half_lt_iff ha0 hb0 hmem).1
    (quantile_betaMeasure_one_half_lt_mean ha hab)

/-- **Reflected Median–Mean CDF Inequality (`1 ≤ b < a`)**: for `1 ≤ b` and `b < a`,
`regularizedIncompleteBeta a b (a / (a + b)) < 1 / 2`. -/
theorem regularizedIncompleteBeta_mean_lt_one_half {a b : ℝ} (hb : 1 ≤ b) (hba : b < a) :
    regularizedIncompleteBeta a b (a / (a + b)) < 1 / 2 := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have ha0 : 0 < a := hb0.trans hba
  have hab : a + b ≠ 0 := (add_pos ha0 hb0).ne'
  have hrefl : 1 - a / (a + b) = b / (b + a) := by
    rw [add_comm b a]; field_simp [hab]; ring
  rw [regularizedIncompleteBeta_symm ha0 hb0, hrefl]
  linarith [one_half_lt_regularizedIncompleteBeta_mean hb hba]

/-- **Reflected Median–Mean Inequality (`1 ≤ b < a`)**: for `1 ≤ b` and `b < a`, the mean
`a / (a + b)` is strictly less than the median `(betaMeasure a b).quantile (1 / 2)`. -/
theorem mean_lt_quantile_betaMeasure_one_half {a b : ℝ} (hb : 1 ≤ b) (hba : b < a) :
    a / (a + b) < (betaMeasure a b).quantile (1 / 2) :=
  (lt_quantile_betaMeasure_one_half_iff ((zero_lt_one.trans_le hb).trans hba)
    (zero_lt_one.trans_le hb)).2 (regularizedIncompleteBeta_mean_lt_one_half hb hba)

end GroeneveldMeeden

/-! ### Lord's strict integer-mean binomial tails and Kaas–Buhrman median bounds -/

section BinomialMedian

/-- **Lord's strict upper-tail inequality at an integer binomial mean**: for `1 ≤ m`, `m < n`, and
`(p : ℝ) = m / n`, strictly more than half of the mass of `Bin(n, p)` lies in `{j | m ≤ j}`. -/
theorem one_half_lt_binomial_real_setOf_le_of_eq_div {n m : ℕ} {p : unitInterval}
    (hm : 1 ≤ m) (hmn : m < n) (hp : (p : ℝ) = (m : ℝ) / (n : ℝ)) :
    1 / 2 < Bin(n, p).real {j | m ≤ j} := by
  set k : ℕ := n - m
  have hk : 1 ≤ k := by omega
  have hmk : m + k = n := Nat.add_sub_of_le hmn.le
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn_eq : (n : ℝ) = (m : ℝ) + (k : ℝ) := by exact_mod_cast hmk.symm
  have hsub_eq : (n : ℝ) - (m : ℝ) + 1 = (k : ℝ) + 1 := by linarith
  rw [binomial_tail_eq_regularizedIncompleteBeta p, hsub_eq, hp, hn_eq]
  set x := (m : ℝ) / ((m : ℝ) + (k : ℝ))
  have hx0 : 0 < x := div_pos hm_pos (add_pos hm_pos hk_pos)
  have hx1 : x < 1 := (div_lt_one (add_pos hm_pos hk_pos)).2 (by linarith)
  have h1x : 1 - x = (k : ℝ) / ((m : ℝ) + (k : ℝ)) := by
    dsimp [x]; field_simp [(add_pos hm_pos hk_pos).ne']; ring
  have hstep := regularizedIncompleteBeta_add_one_right hm_pos hk_pos hx0.le hx1.le
  have hinc_pos : 0 < x ^ (m : ℝ) * (1 - x) ^ (k : ℝ) / ((k : ℝ) * beta (m : ℝ) (k : ℝ)) :=
    div_pos (mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.rpow_pos_of_pos (sub_pos.mpr hx1) _))
      (mul_pos hk_pos (beta_pos hm_pos hk_pos))
  rcases lt_trichotomy m k with hlt | h_eq | hgt
  · have hlt' : (m : ℝ) < (k : ℝ) := by exact_mod_cast hlt
    linarith [one_half_lt_regularizedIncompleteBeta_mean hm1 hlt']
  · have hx_half : x = 1 / 2 := by dsimp [x]; rw [h_eq]; field_simp [hk_pos.ne']; ring
    have hmid : regularizedIncompleteBeta (m : ℝ) (k : ℝ) x = 1 / 2 := by
      rw [h_eq, hx_half, regularizedIncompleteBeta_self_one_half hk_pos]
    linarith
  · rw [regularizedIncompleteBeta_symm hm_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1) x, h1x]
    suffices hlt_half :
        regularizedIncompleteBeta ((k : ℝ) + 1) (m : ℝ) ((k : ℝ) / ((m : ℝ) + (k : ℝ))) < 1 / 2 by
      linarith
    rcases (Nat.succ_le_of_lt hgt).eq_or_lt with h_succ | h_gt_succ
    · have hm_cast : (m : ℝ) = (k : ℝ) + 1 := by exact_mod_cast h_succ.symm
      rw [hm_cast]
      have harg_lt : (k : ℝ) / ((k : ℝ) + 1 + (k : ℝ)) < 1 / 2 := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      calc regularizedIncompleteBeta ((k : ℝ) + 1) ((k : ℝ) + 1)
            ((k : ℝ) / ((k : ℝ) + 1 + (k : ℝ)))
          < regularizedIncompleteBeta ((k : ℝ) + 1) ((k : ℝ) + 1) (1 / 2) :=
            strictMonoOn_regularizedIncompleteBeta (by positivity) (by positivity)
              ⟨by positivity, by linarith⟩ ⟨by norm_num, by norm_num⟩ harg_lt
        _ = 1 / 2 := regularizedIncompleteBeta_self_one_half (by positivity)
    · have hk1_gt : 1 < (k : ℝ) + 1 := by linarith
      have hkm_lt : (k : ℝ) + 1 < (m : ℝ) := by exact_mod_cast h_gt_succ
      have hmode_le : (k : ℝ) / ((m : ℝ) + (k : ℝ)) ≤
          (((k : ℝ) + 1) - 1) / (((k : ℝ) + 1) + (m : ℝ) - 2) := by
        rw [add_sub_cancel_right]
        exact div_le_div_of_nonneg_left hk_pos.le (by linarith) (by linarith)
      exact (regularizedIncompleteBeta_monotone ((k : ℝ) + 1) (m : ℝ) hmode_le).trans_lt
        (regularizedIncompleteBeta_mode_lt_one_half hk1_gt hkm_lt)

/-- `Set.Ici` form of `ProbabilityTheory.one_half_lt_binomial_real_setOf_le_of_eq_div`. -/
theorem one_half_lt_binomial_real_Ici_of_eq_div {n m : ℕ} {p : unitInterval}
    (hm : 1 ≤ m) (hmn : m < n) (hp : (p : ℝ) = (m : ℝ) / (n : ℝ)) :
    1 / 2 < Bin(n, p).real (Ici m) :=
  one_half_lt_binomial_real_setOf_le_of_eq_div hm hmn hp

/-- **Lord's strict lower-tail inequality at an integer binomial mean**: for `1 ≤ m`, `m < n`, and
`(p : ℝ) = m / n`, strictly more than half of the mass of `Bin(n, p)` lies in `{j | j ≤ m}`. -/
theorem one_half_lt_binomial_real_setOf_ge_of_eq_div {n m : ℕ} {p : unitInterval}
    (hm : 1 ≤ m) (hmn : m < n) (hp : (p : ℝ) = (m : ℝ) / (n : ℝ)) :
    1 / 2 < Bin(n, p).real {j | j ≤ m} := by
  set k : ℕ := n - m
  have hk : 1 ≤ k := by omega
  have hkn : k < n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  let q : unitInterval := unitInterval.symm p
  have hq : (q : ℝ) = (k : ℝ) / (n : ℝ) := by
    have hsub : (n : ℝ) - (m : ℝ) = (k : ℝ) := (Nat.cast_sub hmn.le).symm
    change 1 - (p : ℝ) = (k : ℝ) / (n : ℝ)
    rw [hp, ← hsub]; field_simp [hn_pos.ne']
  have htail := one_half_lt_binomial_real_setOf_le_of_eq_div (n := n) (m := k) (p := q) hk hkn hq
  rw [binomial_tail_eq_regularizedIncompleteBeta q] at htail
  rw [binomial_cumulative_eq_regularizedIncompleteBeta hmn.le p]
  have h1 : (n : ℝ) - (m : ℝ) = (k : ℝ) := (Nat.cast_sub hmn.le).symm
  have h2 : (m : ℝ) + 1 = (n : ℝ) - (k : ℝ) + 1 := by linarith
  rwa [h1, h2]

/-- `Set.Iic` form of `ProbabilityTheory.one_half_lt_binomial_real_setOf_ge_of_eq_div`. -/
theorem one_half_lt_binomial_real_Iic_of_eq_div {n m : ℕ} {p : unitInterval}
    (hm : 1 ≤ m) (hmn : m < n) (hp : (p : ℝ) = (m : ℝ) / (n : ℝ)) :
    1 / 2 < Bin(n, p).real (Iic m) :=
  one_half_lt_binomial_real_setOf_ge_of_eq_div hm hmn hp

/-- **Strict Kaas–Buhrman upper-tail bound (`Set.Ici` form)**: for every `n : ℕ` and
`p : unitInterval`, `1 / 2 < Bin(n, p).real (Ici ⌊(n : ℝ) * (p : ℝ)⌋₊)`. -/
theorem one_half_lt_binomial_real_Ici_floor (n : ℕ) (p : unitInterval) :
    1 / 2 < Bin(n, p).real (Ici ⌊(n : ℝ) * (p : ℝ)⌋₊) := by
  set m := ⌊(n : ℝ) * (p : ℝ)⌋₊
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := unitInterval.nonneg p
  have hp1 : (p : ℝ) ≤ 1 := unitInterval.le_one p
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · rw [hm0, show (Ici (0 : ℕ) : Set ℕ) = univ by ext; simp, probReal_univ]; norm_num
  · have hm_le_np : (m : ℝ) ≤ (n : ℝ) * (p : ℝ) :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hp0)
    have hnp_le_n : (n : ℝ) * (p : ℝ) ≤ (n : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left hp1 (Nat.cast_nonneg n)
    have hmn : m ≤ n := by exact_mod_cast hm_le_np.trans hnp_le_n
    rcases hmn.eq_or_lt with hmn_eq | hmn_lt
    · have hm_pos' : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      have hn_eq : (n : ℝ) = (m : ℝ) := by exact_mod_cast hmn_eq.symm
      have hp_eq_one : (p : ℝ) = 1 := by nlinarith
      change 1 / 2 < Bin(n, p).real {j | m ≤ j}
      rw [binomial_tail_eq_regularizedIncompleteBeta p, hn_eq, sub_self, zero_add, hp_eq_one,
        regularizedIncompleteBeta_eq_one_of_one_le hm_pos'.le one_pos le_rfl]
      norm_num
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hm_pos.trans hmn_lt)
      let q : unitInterval := ⟨(m : ℝ) / (n : ℝ),
        ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hmn_lt.le) (Nat.cast_nonneg n)⟩⟩
      have hqp : (q : ℝ) ≤ (p : ℝ) := (div_le_iff₀' hn_pos).2 hm_le_np
      have hlord := one_half_lt_binomial_real_setOf_le_of_eq_div (n := n) (m := m) (p := q)
        hm_pos hmn_lt rfl
      change 1 / 2 < Bin(n, p).real {j | m ≤ j}
      rw [binomial_tail_eq_regularizedIncompleteBeta q] at hlord
      rw [binomial_tail_eq_regularizedIncompleteBeta p]
      exact hlord.trans_le (regularizedIncompleteBeta_monotone _ _ hqp)

/-- **Kaas–Buhrman upper-tail bound (`Set.Ici` form)**: for every `n : ℕ` and `p : unitInterval`,
`1 / 2 ≤ Bin(n, p).real (Ici ⌊(n : ℝ) * (p : ℝ)⌋₊)`. -/
theorem one_half_le_binomial_real_Ici_floor (n : ℕ) (p : unitInterval) :
    1 / 2 ≤ Bin(n, p).real (Ici ⌊(n : ℝ) * (p : ℝ)⌋₊) :=
  (one_half_lt_binomial_real_Ici_floor n p).le

/-- **Kaas–Buhrman upper-tail bound (`{j | ...}` form)**: for every `n : ℕ` and `p : unitInterval`,
`1 / 2 ≤ Bin(n, p).real {j | ⌊(n : ℝ) * (p : ℝ)⌋₊ ≤ j}`. -/
theorem one_half_le_binomial_real_setOf_floor_le (n : ℕ) (p : unitInterval) :
    1 / 2 ≤ Bin(n, p).real {j | ⌊(n : ℝ) * (p : ℝ)⌋₊ ≤ j} :=
  (one_half_lt_binomial_real_Ici_floor n p).le

/-- **Strict Kaas–Buhrman lower-tail bound (`Set.Iic` form)**: for every `n : ℕ` and
`p : unitInterval`, `1 / 2 < Bin(n, p).real (Iic ⌈(n : ℝ) * (p : ℝ)⌉₊)`. -/
theorem one_half_lt_binomial_real_Iic_ceil (n : ℕ) (p : unitInterval) :
    1 / 2 < Bin(n, p).real (Iic ⌈(n : ℝ) * (p : ℝ)⌉₊) := by
  set c := ⌈(n : ℝ) * (p : ℝ)⌉₊
  rcases le_or_gt n c with hnc | hcn
  · rw [binomial_real_Iic, ite_eq_left hnc]; norm_num
  rcases Nat.eq_zero_or_pos c with hc0 | hc_pos
  · have hnp_nonpos : (n : ℝ) * (p : ℝ) ≤ 0 := Nat.ceil_eq_zero.mp hc0
    have hn_pos : 0 < n := by omega
    have hp_zero : (p : ℝ) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hnp_nonpos (Nat.cast_pos.mpr hn_pos))
        (unitInterval.nonneg p)
    rw [hc0, show (Iic (0 : ℕ) : Set ℕ) = {0} by ext; simp, binomial_real_zero, hp_zero]
    norm_num
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hc_pos.trans hcn)
    have hnp_le_c : (n : ℝ) * (p : ℝ) ≤ (c : ℝ) := Nat.le_ceil _
    let q : unitInterval := ⟨(c : ℝ) / (n : ℝ),
      ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hcn.le) (Nat.cast_nonneg n)⟩⟩
    have hpq : (p : ℝ) ≤ (q : ℝ) := (le_div_iff₀' hn_pos).2 hnp_le_c
    have hlord := one_half_lt_binomial_real_setOf_ge_of_eq_div (n := n) (m := c) (p := q)
      hc_pos hcn rfl
    change 1 / 2 < Bin(n, p).real {j | j ≤ c}
    rw [binomial_cumulative_eq_regularizedIncompleteBeta hcn.le q] at hlord
    rw [binomial_cumulative_eq_regularizedIncompleteBeta hcn.le p]
    exact hlord.trans_le (regularizedIncompleteBeta_monotone _ _ (sub_le_sub_left hpq 1))

/-- **Kaas–Buhrman lower-tail bound (`Set.Iic` form)**: for every `n : ℕ` and `p : unitInterval`,
`1 / 2 ≤ Bin(n, p).real (Iic ⌈(n : ℝ) * (p : ℝ)⌉₊)`. -/
theorem one_half_le_binomial_real_Iic_ceil (n : ℕ) (p : unitInterval) :
    1 / 2 ≤ Bin(n, p).real (Iic ⌈(n : ℝ) * (p : ℝ)⌉₊) :=
  (one_half_lt_binomial_real_Iic_ceil n p).le

/-- **Kaas–Buhrman lower-tail bound (`{j | ...}` form)**: for every `n : ℕ` and `p : unitInterval`,
`1 / 2 ≤ Bin(n, p).real {j | j ≤ ⌈(n : ℝ) * (p : ℝ)⌉₊}`. -/
theorem one_half_le_binomial_real_setOf_le_ceil (n : ℕ) (p : unitInterval) :
    1 / 2 ≤ Bin(n, p).real {j | j ≤ ⌈(n : ℝ) * (p : ℝ)⌉₊} :=
  (one_half_lt_binomial_real_Iic_ceil n p).le

/-- **Kaas–Buhrman lower median bound**: for every `n : ℕ` and `p : unitInterval`,
`(⌊(n : ℝ) * (p : ℝ)⌋₊ : ℝ) ≤ Bin(ℝ, n, p).quantile (1 / 2)`. -/
theorem floor_mul_le_quantile_map_cast_binomial_one_half (n : ℕ) (p : unitInterval) :
    (⌊(n : ℝ) * (p : ℝ)⌋₊ : ℝ) ≤ Bin(ℝ, n, p).quantile (1 / 2) := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  rw [Measure.quantile_map_natCast_eq_floor Bin(n, p) hhalf, Nat.cast_le]
  have hleast := Measure.isLeast_quantile_map_natCast Bin(n, p) hhalf
  by_contra! hlt
  have hdisj : Disjoint (Iic ⌊Bin(ℝ, n, p).quantile (1 / 2)⌋₊) (Ici ⌊(n : ℝ) * (p : ℝ)⌋₊) := by
    rw [disjoint_left]; intro j hj1 hj2; simp only [mem_Iic, mem_Ici] at hj1 hj2; omega
  have hunion := measureReal_union (μ := Bin(n, p)) hdisj .of_discrete
  have hle1 : Bin(n, p).real
      (Iic ⌊Bin(ℝ, n, p).quantile (1 / 2)⌋₊ ∪ Ici ⌊(n : ℝ) * (p : ℝ)⌋₊) ≤ 1 := measureReal_le_one
  have h1 : 1 / 2 ≤ Bin(n, p).real (Iic ⌊Bin(ℝ, n, p).quantile (1 / 2)⌋₊) := hleast.1
  linarith [one_half_lt_binomial_real_Ici_floor n p]

/-- **Kaas–Buhrman upper median bound**: for every `n : ℕ` and `p : unitInterval`,
`Bin(ℝ, n, p).quantile (1 / 2) ≤ (⌈(n : ℝ) * (p : ℝ)⌉₊ : ℝ)`. -/
theorem quantile_map_cast_binomial_one_half_le_ceil_mul (n : ℕ) (p : unitInterval) :
    Bin(ℝ, n, p).quantile (1 / 2) ≤ (⌈(n : ℝ) * (p : ℝ)⌉₊ : ℝ) := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  rw [Measure.quantile_map_natCast_eq_floor Bin(n, p) hhalf, Nat.cast_le]
  exact (Measure.isLeast_quantile_map_natCast Bin(n, p) hhalf).2
    (one_half_le_binomial_real_Iic_ceil n p)

/-- **Kaas–Buhrman median dichotomy**: for every `n : ℕ` and `p : unitInterval`, the lower median
`Bin(ℝ, n, p).quantile (1 / 2)` equals either `⌊(n : ℝ) * (p : ℝ)⌋₊` or `⌈(n : ℝ) * (p : ℝ)⌉₊`. -/
theorem quantile_map_cast_binomial_one_half_eq_floor_or_ceil (n : ℕ) (p : unitInterval) :
    Bin(ℝ, n, p).quantile (1 / 2) = ⌊(n : ℝ) * (p : ℝ)⌋₊ ∨
      Bin(ℝ, n, p).quantile (1 / 2) = ⌈(n : ℝ) * (p : ℝ)⌉₊ := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hq_eq := Measure.quantile_map_natCast_eq_floor Bin(n, p) hhalf
  set q := ⌊Bin(ℝ, n, p).quantile (1 / 2)⌋₊
  have hlo : ⌊(n : ℝ) * (p : ℝ)⌋₊ ≤ q := by
    have h := floor_mul_le_quantile_map_cast_binomial_one_half n p
    rwa [hq_eq, Nat.cast_le] at h
  have hhi : q ≤ ⌈(n : ℝ) * (p : ℝ)⌉₊ := by
    have h := quantile_map_cast_binomial_one_half_le_ceil_mul n p
    rwa [hq_eq, Nat.cast_le] at h
  have hgap : ⌈(n : ℝ) * (p : ℝ)⌉₊ ≤ ⌊(n : ℝ) * (p : ℝ)⌋₊ + 1 :=
    Nat.ceil_le_floor_add_one _
  have h_or : q = ⌊(n : ℝ) * (p : ℝ)⌋₊ ∨ q = ⌈(n : ℝ) * (p : ℝ)⌉₊ := by omega
  rw [hq_eq]
  exact h_or.imp (congrArg Nat.cast) (congrArg Nat.cast)

/-- **Exact binomial median at integer mean**: for all `n, m : ℕ` and `p : unitInterval` satisfying
`(n : ℝ) * (p : ℝ) = (m : ℝ)`, the lower median `Bin(ℝ, n, p).quantile (1 / 2)` equals `m`. -/
theorem quantile_map_cast_binomial_one_half_of_mul_eq_natCast {n m : ℕ} {p : unitInterval}
    (hnp : (n : ℝ) * (p : ℝ) = (m : ℝ)) :
    Bin(ℝ, n, p).quantile (1 / 2) = m := by
  rcases quantile_map_cast_binomial_one_half_eq_floor_or_ceil n p with h | h <;>
    simpa [hnp] using h

end BinomialMedian

/-! ### Concrete `[Nontrivial]` and sharpness witnesses -/

section Witnesses

private lemma regularizedIncompleteBeta_two_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    regularizedIncompleteBeta 2 2 x = 1 - (1 + 2 * x) * (1 - x) ^ 2 := by
  have hb2 : (0 : ℝ) < 2 := by norm_num
  have h := regularizedIncompleteBeta_add_one_left one_pos hb2 hx0 hx1
  rw [regularizedIncompleteBeta_one_left hb2 hx0 hx1, beta_one_left hb2.le, Real.rpow_one] at h
  norm_num at h; linarith

/-- Closed-form polynomial evaluation `I_x(2, 4) = 1 - (1 + 4 * x) * (1 - x) ^ 4` for
`x ∈ [0, 1]`. -/
theorem regularizedIncompleteBeta_two_four {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    regularizedIncompleteBeta 2 4 x = 1 - (1 + 4 * x) * (1 - x) ^ 4 := by
  have hb4 : (0 : ℝ) < 4 := by norm_num
  have h := regularizedIncompleteBeta_add_one_left one_pos hb4 hx0 hx1
  rw [regularizedIncompleteBeta_one_left hb4 hx0 hx1, beta_one_left hb4.le, Real.rpow_one] at h
  norm_num at h; linarith

/-- **Concrete `Beta(2, 4)` mode–median–mean witness**: the mode `1 / 4` and mean `1 / 3` strictly
bracket `(betaMeasure 2 4).quantile (1 / 2)`. -/
theorem one_fourth_lt_quantile_betaMeasure_two_four_lt_one_third :
    1 / 4 < (betaMeasure 2 4).quantile (1 / 2) ∧ (betaMeasure 2 4).quantile (1 / 2) < 1 / 3 := by
  have ha : (0 : ℝ) < 2 := by norm_num
  have hb : (0 : ℝ) < 4 := by norm_num
  refine ⟨(lt_quantile_betaMeasure_one_half_iff ha hb).2 ?_,
    (quantile_betaMeasure_one_half_lt_iff ha hb ⟨by norm_num, by norm_num⟩).2 ?_⟩ <;>
    (rw [regularizedIncompleteBeta_two_four (by norm_num) (by norm_num)]; norm_num)

/-- **Concrete `Bin(3, 1 / 3)` integer-mean witness**: at `n = 3, p = 1 / 3` (`n * p = 1`),
`Bin(3, 1 / 3).real {j | 1 ≤ j} = 19 / 27`, `Bin(3, 1 / 3).real {j | j ≤ 1} = 20 / 27`, and
`Bin(ℝ, 3, 1 / 3).quantile (1 / 2) = 1`. -/
theorem binomial_three_one_third_tails_and_median :
    Bin(3, ⟨1 / 3, ⟨by norm_num, by norm_num⟩⟩).real {j | 1 ≤ j} = 19 / 27 ∧
      Bin(3, ⟨1 / 3, ⟨by norm_num, by norm_num⟩⟩).real {j | j ≤ 1} = 20 / 27 ∧
      Bin(ℝ, 3, ⟨1 / 3, ⟨by norm_num, by norm_num⟩⟩).quantile (1 / 2) = 1 := by
  let p : unitInterval := ⟨1 / 3, ⟨by norm_num, by norm_num⟩⟩
  have hp : (p : ℝ) = 1 / 3 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [binomial_tail_eq_regularizedIncompleteBeta p, hp]
    norm_num [regularizedIncompleteBeta_one_left]
  · rw [binomial_cumulative_eq_regularizedIncompleteBeta (by omega) p, hp]
    norm_num [regularizedIncompleteBeta_two_two]
  · exact_mod_cast quantile_map_cast_binomial_one_half_of_mul_eq_natCast
      (n := 3) (m := 1) (p := p) (by rw [hp]; norm_num)

/-- **Ceiling-replacement counterexample on `Bin(3, 2 / 5)`**: at `n = 3, p = 2 / 5`
(`n * p = 6 / 5`, `⌊n * p⌋₊ = 1`, `⌈n * p⌉₊ = 2`), `Bin(3, 2 / 5).real {j | 2 ≤ j} = 44 / 125`
and `Bin(ℝ, 3, 2 / 5).quantile (1 / 2) = 1`. -/
theorem binomial_three_two_fifths_ceil_tail_lt_one_half :
    Bin(3, ⟨2 / 5, ⟨by norm_num, by norm_num⟩⟩).real {j | 2 ≤ j} = 44 / 125 ∧
      Bin(3, ⟨2 / 5, ⟨by norm_num, by norm_num⟩⟩).real {j | 2 ≤ j} < 1 / 2 ∧
      Bin(ℝ, 3, ⟨2 / 5, ⟨by norm_num, by norm_num⟩⟩).quantile (1 / 2) = 1 := by
  let p : unitInterval := ⟨2 / 5, ⟨by norm_num, by norm_num⟩⟩
  have hp : (p : ℝ) = 2 / 5 := rfl
  have hval : Bin(3, p).real {j | 2 ≤ j} = 44 / 125 := by
    rw [binomial_tail_eq_regularizedIncompleteBeta p, hp]
    norm_num [regularizedIncompleteBeta_two_two]
  have hlt : Bin(3, p).real {j | 2 ≤ j} < 1 / 2 := by rw [hval]; norm_num
  refine ⟨hval, hlt, ?_⟩
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hsucc : Bin(ℝ, 3, p).quantile (1 / 2) = ((0 + 1 : ℕ) : ℝ) := by
    rw [Measure.quantile_map_natCast_eq_succ_iff Bin(3, p) hhalf 0]
    refine ⟨?_, ?_⟩
    · rw [show (Iic (0 : ℕ) : Set ℕ) = {0} by ext; simp, binomial_real_zero, hp]
      norm_num
    · have hcompl : ({j : ℕ | j ≤ 1} : Set ℕ)ᶜ = {j : ℕ | 2 ≤ j} := by
        ext j; simp only [mem_compl_iff, mem_ofPred_eq]; omega
      have hm := measureReal_compl (μ := Bin(3, p)) (s := {j : ℕ | j ≤ 1}) .of_discrete
      rw [hcompl, probReal_univ, hval] at hm
      change 1 / 2 ≤ Bin(3, p).real {j | j ≤ 1}; linarith
  simpa using hsucc

/-- **Floor-replacement counterexample on `Bin(3, 3 / 5)`**: at `n = 3, p = 3 / 5`
(`n * p = 9 / 5`, `⌊n * p⌋₊ = 1`, `⌈n * p⌉₊ = 2`), `Bin(3, 3 / 5).real {j | j ≤ 1} = 44 / 125`
and `Bin(ℝ, 3, 3 / 5).quantile (1 / 2) = 2`. -/
theorem binomial_three_three_fifths_floor_tail_lt_one_half :
    Bin(3, ⟨3 / 5, ⟨by norm_num, by norm_num⟩⟩).real {j | j ≤ 1} = 44 / 125 ∧
      Bin(3, ⟨3 / 5, ⟨by norm_num, by norm_num⟩⟩).real {j | j ≤ 1} < 1 / 2 ∧
      Bin(ℝ, 3, ⟨3 / 5, ⟨by norm_num, by norm_num⟩⟩).quantile (1 / 2) = 2 := by
  let p : unitInterval := ⟨3 / 5, ⟨by norm_num, by norm_num⟩⟩
  have hp : (p : ℝ) = 3 / 5 := rfl
  have hval : Bin(3, p).real {j | j ≤ 1} = 44 / 125 := by
    rw [binomial_cumulative_eq_regularizedIncompleteBeta (by omega) p, hp]
    norm_num [regularizedIncompleteBeta_two_two]
  have hlt : Bin(3, p).real {j | j ≤ 1} < 1 / 2 := by rw [hval]; norm_num
  refine ⟨hval, hlt, ?_⟩
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hsucc : Bin(ℝ, 3, p).quantile (1 / 2) = ((1 + 1 : ℕ) : ℝ) := by
    rw [Measure.quantile_map_natCast_eq_succ_iff Bin(3, p) hhalf 1]
    refine ⟨hlt, ?_⟩
    have hcl : ⌈((3 : ℕ) : ℝ) * (p : ℝ)⌉₊ = 2 := by
      change ⌈((3 : ℕ) : ℝ) * (3 / 5)⌉₊ = 2
      exact (Nat.ceil_eq_iff (by omega)).2 ⟨by norm_num, by norm_num⟩
    have hceil := one_half_le_binomial_real_Iic_ceil 3 p
    rwa [hcl] at hceil
  simpa using hsucc

/-- **Sharpness witness**: `⌊n * p⌋₊` cannot be replaced by `⌈n * p⌉₊` in
`ProbabilityTheory.one_half_le_binomial_real_Ici_floor`. -/
theorem exists_binomial_real_Ici_ceil_lt_one_half :
    ∃ (n : ℕ) (p : unitInterval), Bin(n, p).real (Ici ⌈(n : ℝ) * (p : ℝ)⌉₊) < 1 / 2 := by
  let p : unitInterval := ⟨2 / 5, ⟨by norm_num, by norm_num⟩⟩
  have hcl : ⌈((3 : ℕ) : ℝ) * (p : ℝ)⌉₊ = 2 :=
    (Nat.ceil_eq_iff (by omega)).2 (by change (1 : ℕ) < (3 : ℝ) * (2 / 5) ∧ _; norm_num)
  exact ⟨3, p, hcl.symm ▸ binomial_three_two_fifths_ceil_tail_lt_one_half.2.1⟩

/-- **Sharpness witness**: `⌈n * p⌉₊` cannot be replaced by `⌊n * p⌋₊` in
`ProbabilityTheory.one_half_le_binomial_real_Iic_ceil`. -/
theorem exists_binomial_real_Iic_floor_lt_one_half :
    ∃ (n : ℕ) (p : unitInterval), Bin(n, p).real (Iic ⌊(n : ℝ) * (p : ℝ)⌋₊) < 1 / 2 := by
  let p : unitInterval := ⟨3 / 5, ⟨by norm_num, by norm_num⟩⟩
  have hfl : ⌊((3 : ℕ) : ℝ) * (p : ℝ)⌋₊ = 1 :=
    (Nat.floor_eq_iff (by positivity)).2 (by change (1 : ℕ) ≤ (3 : ℝ) * (3 / 5) ∧ _; norm_num)
  exact ⟨3, p, hfl.symm ▸ binomial_three_three_fifths_floor_tail_lt_one_half.2.1⟩

end Witnesses

end ProbabilityTheory

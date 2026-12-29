module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Quantitative Logarithmic Bounds, Alternating Series, and Dyadic Riemann Sums

Elementary sharp inequalities and asymptotic estimates for the real natural logarithm, supporting
bracketing-cover cardinality analyses and general analytic number theory.

## Main declarations

- `neg_div_one_sub_le_log_one_sub`, `neg_sub_sq_le_log_one_sub`, `abs_log_one_sub_add_le_sq`,
  `inv_log_one_sub_add_inv_nonneg`, `inv_log_one_sub_add_inv_le_one`,
  `abs_inv_log_one_sub_add_inv_le_one`, `isBigO_inv_log_one_sub_add_inv`,
  `isBigO_log_one_sub_add`, `abs_log_one_sub_div_add_one_le`, `abs_div_log_one_sub_add_one_le`:
  explicit inequalities, `(0, 1)` reciprocal bounds, ratios, and $O$-bounds for $\ln(1 - \delta)$.
- `div_le_one_sub_rpow_inv`, `one_sub_rpow_inv_le_div`, `log_one_sub_rpow_inv_sub_nonneg`,
  `log_one_sub_rpow_inv_sub_le`, `abs_log_one_sub_rpow_inv_sub_le`, `isBigO_log_one_sub_rpow_inv`:
  root-difference and asymptotic bounds for $\ln(1 - (1 - \delta)^{1/d})$ ($d \ge 1$).
- `sub_sq_div_two_le_log_one_add`, `log_one_add_le_sub_sq_div_two_add_cube`,
  `inv_sub_inv_two_mul_sq_le_log_one_add_inv`, `log_one_add_inv_le_inv`,
  `inv_add_one_le_log_one_add_inv`, `abs_log_one_add_inv_sub_inv_le`,
  `hasSum_log_one_add_alternating`, `hasSum_log_one_add_inv_alternating`,
  `hasSum_log_one_add_inv_tail`, `log_one_add_inv_eq_inv_sub_inv_sq_mul_tsum`:
  polynomial bounds and alternating Mercator series for $\ln(1 + x)$ and $\ln(1 + 1/h)$.
- `weightedLogSum`, `weightedLogSum_def`, `weightedLogSum_zero`, `weightedLogSum_one`,
  `half_le_weightedLogSum`, `weightedLogSum_le_half_add`, `abs_weightedLogSum_sub_half_le`,
  `tendsto_weightedLogSum`, `dyadicLogSum`, `dyadicLogSum_def`, `dyadicLogSum_zero`,
  `dyadicLogSum_eq_weightedLogSum`, `half_le_dyadicLogSum`, `dyadicLogSum_le_half_add`,
  `abs_dyadicLogSum_sub_half_le`, `tendsto_dyadicLogSum`:
  weighted and dyadic logarithmic Riemann sums and convergence to $1/2$.
- `log_two_gt_069314718`, `log_two_lt_069314719`, `two_mul_log_two_gt_1386294`,
  `two_mul_log_two_lt_1386295`, `two_mul_log_two_sq_gt_1921812`, `two_mul_log_two_sq_lt_1921813`,
  `one_lt_two_mul_log_two`, `two_mul_log_two_lt_sq`:
  certified decimal enclosures and comparison inequalities for $\ln 2$, $2 \ln 2$, $(2 \ln 2)^2$.
- `log_div_le_sum_inv_Ico`, `log_add_one_div_le_sum_inv_Icc`, `log_le_sum_inv_Icc`,
  `sum_inv_Icc_le_log_div`, `sum_Icc_inv_le_one_add_log`, `weightedLogSum_le_half_add_log`:
  harmonic interval telescoping bounds and sharpened $O((\ln N)/N^2)$ bound for `weightedLogSum`.
-/

@[expose] public section

namespace NumberTheory.BracketingCover

open Filter Real
open scoped Topology

private lemma le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {s : Set ℝ} {a x : ℝ}
    (hs : Convex ℝ s) (ha : a ∈ s) (hx : x ∈ s) (hax : a ≤ x)
    (hderiv : ∀ t ∈ s, HasDerivAt f (f' t) t) (hnn : ∀ t ∈ s, 0 ≤ f' t) : f a ≤ f x := by
  refine monotoneOn_of_deriv_nonneg hs
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ ?_) ha hx hax
  rw [(hderiv t (interior_subset ht)).deriv]
  exact hnn t (interior_subset ht)

/-! ### Section 1: Elementary and Asymptotic Bounds for $\ln(1 - \delta)$ -/

section LogOneSub

/-- For any real number $\delta < 1$, we have $-\delta / (1 - \delta) \le \ln(1 - \delta)$. -/
theorem neg_div_one_sub_le_log_one_sub {δ : ℝ} (hδ : δ < 1) :
    -(δ / (1 - δ)) ≤ Real.log (1 - δ) := by
  have hpos : 0 < 1 - δ := sub_pos.mpr hδ
  have heq : 1 - (1 - δ)⁻¹ = -(δ / (1 - δ)) := by field_simp [hpos.ne']; ring
  exact heq ▸ Real.one_sub_inv_le_log_of_pos hpos

/-- For $0 \le \delta \le 1 / 2$, we have $-\delta - \delta^2 \le \ln(1 - \delta)$. -/
theorem neg_sub_sq_le_log_one_sub {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    -δ - δ ^ 2 ≤ Real.log (1 - δ) := by
  have hle := le_of_hasDerivAt_nonneg (f := fun t ↦ Real.log (1 - t) + t + t ^ 2)
    (f' := fun t ↦ t * (1 - 2 * t) / (1 - t)) (convex_Icc 0 (1 / 2))
    ⟨le_rfl, by norm_num⟩ ⟨hδ0, hδ1⟩ hδ0
    (fun t ht ↦ by
      have h1 : 1 - t ≠ 0 := by linarith [ht.2]
      have hlog : HasDerivAt (fun s ↦ Real.log (1 - s)) (-1 / (1 - t)) t := by
        simpa [neg_div] using ((hasDerivAt_id' t).const_sub 1).log h1
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      convert (hlog.add (hasDerivAt_id' t)).add hsq using 1; field_simp [h1]; ring)
    (fun t ht ↦ div_nonneg (mul_nonneg ht.1 (by linarith [ht.2])) (by linarith [ht.2]))
  simp only [sub_zero, log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero] at hle
  linarith

/-- For $0 \le \delta \le 1 / 2$, we have $|\ln(1 - \delta) + \delta| \le \delta^2$. -/
theorem abs_log_one_sub_add_le_sq {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    |Real.log (1 - δ) + δ| ≤ δ ^ 2 := by
  have hhi : Real.log (1 - δ) ≤ -δ := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 - δ by linarith)]
  exact abs_le.mpr ⟨by linarith [neg_sub_sq_le_log_one_sub hδ0 hδ1], by linarith [sq_nonneg δ]⟩

/-- For all $\delta \in (0, 1)$, we have $0 \le (\ln(1 - \delta))^{-1} + \delta^{-1}$. -/
theorem inv_log_one_sub_add_inv_nonneg {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 ≤ (Real.log (1 - δ))⁻¹ + δ⁻¹ := by
  have hinv := inv_anti₀ hδ0
    (show δ ≤ -Real.log (1 - δ) by linarith [Real.log_le_sub_one_of_pos (sub_pos.mpr hδ1)])
  rw [inv_neg] at hinv; linarith

/-- For all $\delta \in (0, 1)$, we have $(\ln(1 - \delta))^{-1} + \delta^{-1} \le 1$. -/
theorem inv_log_one_sub_add_inv_le_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (Real.log (1 - δ))⁻¹ + δ⁻¹ ≤ 1 := by
  have hinv := inv_anti₀ (neg_pos.mpr (Real.log_neg (sub_pos.mpr hδ1) (by linarith)))
    (show -Real.log (1 - δ) ≤ δ / (1 - δ) by linarith [neg_div_one_sub_le_log_one_sub hδ1])
  rw [inv_neg, inv_div] at hinv
  have heq : (1 - δ) / δ = δ⁻¹ - 1 := by field_simp [hδ0.ne']
  linarith

/-- For all $\delta \in (0, 1)$, we have $|(\ln(1 - \delta))^{-1} + \delta^{-1}| \le 1$. -/
theorem abs_inv_log_one_sub_add_inv_le_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    |(Real.log (1 - δ))⁻¹ + δ⁻¹| ≤ 1 := by
  rw [abs_of_nonneg (inv_log_one_sub_add_inv_nonneg hδ0 hδ1)]
  exact inv_log_one_sub_add_inv_le_one hδ0 hδ1

/-- Asymptotic expansion $(\ln(1 - \delta))^{-1} = -\delta^{-1} + O(1)$ as $\delta \to 0^+$. -/
theorem isBigO_inv_log_one_sub_add_inv :
    (fun δ : ℝ ↦ (Real.log (1 - δ))⁻¹ + δ⁻¹) =O[nhdsWithin 0 (Set.Ioi 0)] (fun _ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ
  simpa [Real.norm_eq_abs] using abs_inv_log_one_sub_add_inv_le_one hδ.1 hδ.2

/-- Quadratic remainder estimate $\ln(1 - \delta) + \delta = O(\delta^2)$ as $\delta \to 0^+$. -/
theorem isBigO_log_one_sub_add :
    (fun δ : ℝ ↦ Real.log (1 - δ) + δ) =O[nhdsWithin 0 (Set.Ioi 0)] (fun δ ↦ δ ^ 2) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
  simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg δ)] using
    abs_log_one_sub_add_le_sq hδ.1.le hδ.2.le

/-- Ratio bound $|\ln(1 - \delta) / \delta + 1| \le \delta$ for $0 < \delta \le 1 / 2$. -/
theorem abs_log_one_sub_div_add_one_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    |Real.log (1 - δ) / δ + 1| ≤ δ := by
  have heq : Real.log (1 - δ) / δ + 1 = (Real.log (1 - δ) + δ) / δ := by field_simp [hδ0.ne']
  rw [heq, abs_div, abs_of_pos hδ0, div_le_iff₀ hδ0]
  simpa [sq] using abs_log_one_sub_add_le_sq hδ0.le hδ1

/-- Reciprocal ratio bound $|\delta / \ln(1 - \delta) + 1| \le \delta$ for $\delta \in (0, 1)$. -/
theorem abs_div_log_one_sub_add_one_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    |δ / Real.log (1 - δ) + 1| ≤ δ := by
  have heq : δ / Real.log (1 - δ) + 1 = δ * ((Real.log (1 - δ))⁻¹ + δ⁻¹) := by
    field_simp [hδ0.ne']
  rw [heq, abs_mul, abs_of_pos hδ0, abs_of_nonneg (inv_log_one_sub_add_inv_nonneg hδ0 hδ1)]
  exact mul_le_of_le_one_right hδ0.le (inv_log_one_sub_add_inv_le_one hδ0 hδ1)

/-- For real $d \ge 1$ and $\delta \in (0, 1)$, we have $\delta / d \le 1 - (1 - \delta)^{1/d}$. -/
theorem div_le_one_sub_rpow_inv {d δ : ℝ} (hd : 1 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ / d ≤ 1 - (1 - δ) ^ (1 / d) := by
  have hd_pos : 0 < d := hδ0.trans (hδ1.trans_le hd)
  have hpos : 0 < 1 - δ := sub_pos.mpr hδ1
  have hderiv (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun x : ℝ ↦ x ^ (1 / d)) ((1 / d) * t ^ (1 / d - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope
    (fun t : ℝ ↦ t ^ (1 / d)) (fun t : ℝ ↦ (1 / d) * t ^ (1 / d - 1))
    (show 1 - δ < 1 by linarith)
    (fun t ht ↦ (hderiv t (hpos.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (hpos.trans ht.1))
  change (1 / d) * c ^ (1 / d - 1) = ((1 : ℝ) ^ (1 / d) - (1 - δ) ^ (1 / d)) /
    (1 - (1 - δ)) at h
  rw [Real.one_rpow, show 1 - (1 - δ) = δ by ring] at h
  have hc_pow : 1 ≤ c ^ (1 / d - 1) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hpos.trans hc.1) hc.2.le
      (sub_nonpos.mpr ((div_le_one hd_pos).2 hd))
  have hle := mul_le_mul_of_nonneg_left hc_pow (div_nonneg zero_le_one hd_pos.le)
  rw [mul_one, h, le_div_iff₀ hδ0, one_div_mul_eq_div] at hle
  exact hle

/-- For $d > 0$ and $\delta \in (0, 1)$, $1 - (1 - \delta)^{1/d} \le \delta / (d(1 - \delta))$. -/
theorem one_sub_rpow_inv_le_div {d δ : ℝ} (hd : 0 < d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - (1 - δ) ^ (1 / d) ≤ δ / (d * (1 - δ)) := by
  have hpos : 0 < 1 - δ := sub_pos.mpr hδ1
  have hexp : Real.log (1 - δ) * (1 / d) + 1 ≤ (1 - δ) ^ (1 / d) := by
    rw [Real.rpow_def_of_pos hpos (1 / d)]; exact Real.add_one_le_exp _
  have hdiv := div_le_div_of_nonneg_right
    (show -Real.log (1 - δ) ≤ δ / (1 - δ) by linarith [neg_div_one_sub_le_log_one_sub hδ1]) hd.le
  have hmul : -Real.log (1 - δ) / d = -(Real.log (1 - δ) * (1 / d)) := by ring
  have heq : δ / (1 - δ) / d = δ / (d * (1 - δ)) := by field_simp [hd.ne', hpos.ne', hδ0.ne']
  linarith

/-- For $d \ge 1$ and $\delta \in (0, 1)$,
$0 \le \ln(1 - (1 - \delta)^{1/d}) - (\ln \delta - \ln d)$. -/
theorem log_one_sub_rpow_inv_sub_nonneg {d δ : ℝ} (hd : 1 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 ≤ Real.log (1 - (1 - δ) ^ (1 / d)) - (Real.log δ - Real.log d) := by
  have hd_pos : 0 < d := by linarith
  have hlog := Real.log_le_log (div_pos hδ0 hd_pos) (div_le_one_sub_rpow_inv hd hδ0 hδ1)
  rw [Real.log_div hδ0.ne' hd_pos.ne'] at hlog; linarith

/-- For $d > 0$ and $\delta \in (0, 1)$,
$\ln(1 - (1 - \delta)^{1/d}) - (\ln\delta - \ln d) \le -\ln(1 - \delta)$. -/
theorem log_one_sub_rpow_inv_sub_le {d δ : ℝ} (hd : 0 < d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.log (1 - (1 - δ) ^ (1 / d)) - (Real.log δ - Real.log d) ≤ -Real.log (1 - δ) := by
  have hpos : 0 < 1 - δ := sub_pos.mpr hδ1
  have hdiff_pos := sub_pos.mpr (Real.rpow_lt_one hpos.le (by linarith) (div_pos one_pos hd))
  have hlog := Real.log_le_log hdiff_pos (one_sub_rpow_inv_le_div hd hδ0 hδ1)
  rw [Real.log_div hδ0.ne' (mul_pos hd hpos).ne', Real.log_mul hd.ne' hpos.ne'] at hlog; linarith

/-- For $d \ge 1$ and $0 < \delta \le 1/2$,
$|\ln(1 - (1 - \delta)^{1/d}) - (\ln \delta - \ln d)| \le 2\delta$. -/
theorem abs_log_one_sub_rpow_inv_sub_le {d δ : ℝ} (hd : 1 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    |Real.log (1 - (1 - δ) ^ (1 / d)) - (Real.log δ - Real.log d)| ≤ 2 * δ := by
  have hlt1 : δ < 1 := by linarith
  have h1 := log_one_sub_rpow_inv_sub_le (show 0 < d by linarith) hδ0 hlt1
  have h2 : -Real.log (1 - δ) ≤ δ / (1 - δ) := by linarith [neg_div_one_sub_le_log_one_sub hlt1]
  have h3 : δ / (1 - δ) ≤ 2 * δ := by rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - δ)]; nlinarith
  rw [abs_of_nonneg (log_one_sub_rpow_inv_sub_nonneg hd hδ0 hlt1)]; linarith

/-- Expansion $\ln(1 - (1 - \delta)^{1/d}) = \ln \delta - \ln d + O(\delta)$ as
$\delta \to 0^+$ for real $d \ge 1$. -/
theorem isBigO_log_one_sub_rpow_inv {d : ℝ} (hd : 1 ≤ d) :
    (fun δ : ℝ ↦ Real.log (1 - (1 - δ) ^ (1 / d)) - (Real.log δ - Real.log d))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun δ ↦ δ) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨2, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
  simpa [Real.norm_eq_abs, abs_of_pos hδ.1] using
    abs_log_one_sub_rpow_inv_sub_le hd hδ.1 hδ.2.le

end LogOneSub

/-! ### Section 2: Logarithm Bounds for $\ln(1 + x)$ and Alternating Series -/

section LogOneAdd

private lemma hasDerivAt_log_one_add {t : ℝ} (ht : 1 + t ≠ 0) :
    HasDerivAt (fun s ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
  simpa using ((hasDerivAt_id' t).const_add 1).log ht

private lemma hasDerivAt_sq_div_two (t : ℝ) : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
  convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1; ring

/-- For $x \ge 0$, the quadratic lower bound $x - x^2 / 2 \le \ln(1 + x)$ holds. -/
theorem sub_sq_div_two_le_log_one_add {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  refine le_trans ?_ (Real.le_log_one_add_of_nonneg hx)
  apply (le_div_iff₀ (by positivity : 0 < x + 2)).2
  nlinarith [pow_nonneg hx 3]

/-- For $x \ge 0$, the cubic upper bound $\ln(1 + x) \le x - x^2 / 2 + x^3 / 3$ holds. -/
theorem log_one_add_le_sub_sq_div_two_add_cube {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  have hle := le_of_hasDerivAt_nonneg (f := fun t ↦ (t - t ^ 2 / 2 + t ^ 3 / 3) - Real.log (1 + t))
    (f' := fun t ↦ t ^ 3 / (1 + t)) (convex_Ici 0) le_rfl hx hx
    (fun t ht ↦ by
      have h1 : 1 + t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
      have hcube : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t := by
        convert (hasDerivAt_pow 3 t).div_const (3 : ℝ) using 1; ring
      convert (((hasDerivAt_id' t).sub (hasDerivAt_sq_div_two t)).add hcube).sub
        (hasDerivAt_log_one_add h1) using 1; field_simp [h1]; ring)
    (fun t ht ↦ div_nonneg (pow_nonneg (Set.mem_Ici.mp ht) 3) (by linarith [Set.mem_Ici.mp ht]))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
    add_zero, log_one] at hle
  linarith

/-- For any positive integer $h \ge 1$, we have $1 / h - 1 / (2 h^2) \le \ln(1 + 1 / h)$. -/
theorem inv_sub_inv_two_mul_sq_le_log_one_add_inv {h : ℕ} (hh : 1 ≤ h) :
    1 / (h : ℝ) - 1 / (2 * (h : ℝ) ^ 2) ≤ Real.log (1 + 1 / (h : ℝ)) := by
  have hh0 : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have heq : (1 / (h : ℝ)) ^ 2 / 2 = 1 / (2 * (h : ℝ) ^ 2) := by field_simp [hh0.ne']
  linarith [sub_sq_div_two_le_log_one_add (div_nonneg zero_le_one hh0.le)]

/-- For any positive integer $h \ge 1$, we have $\ln(1 + 1 / h) \le 1 / h$. -/
theorem log_one_add_inv_le_inv {h : ℕ} (hh : 1 ≤ h) :
    Real.log (1 + 1 / (h : ℝ)) ≤ 1 / (h : ℝ) := by
  have hh0 : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  linarith [Real.log_le_sub_one_of_pos (add_pos zero_lt_one (div_pos one_pos hh0))]

/-- For any positive integer $h \ge 1$, we have $1 / (h + 1) \le \ln(1 + 1 / h)$. -/
theorem inv_add_one_le_log_one_add_inv {h : ℕ} (hh : 1 ≤ h) :
    1 / ((h : ℝ) + 1) ≤ Real.log (1 + 1 / (h : ℝ)) := by
  have hh0 : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have h1 : (h : ℝ) + 1 ≠ 0 := by positivity
  have heq : 1 - (1 + 1 / (h : ℝ))⁻¹ = 1 / ((h : ℝ) + 1) := by field_simp [hh0.ne', h1]; ring
  linarith [Real.one_sub_inv_le_log_of_pos (add_pos zero_lt_one (div_pos one_pos hh0))]

/-- For any positive integer $h \ge 1$, $|\ln(1 + 1 / h) - 1 / h| \le 1 / (2 h^2)$. -/
theorem abs_log_one_add_inv_sub_inv_le {h : ℕ} (hh : 1 ≤ h) :
    |Real.log (1 + 1 / (h : ℝ)) - 1 / (h : ℝ)| ≤ 1 / (2 * (h : ℝ) ^ 2) := by
  have hnn : (0 : ℝ) ≤ 1 / (2 * (h : ℝ) ^ 2) := by positivity
  exact abs_le.mpr ⟨by linarith [inv_sub_inv_two_mul_sq_le_log_one_add_inv hh],
    by linarith [log_one_add_inv_le_inv hh]⟩

/-- Alternating Mercator series $\sum_{n=0}^\infty (-1)^n x^{n+1}/(n+1) = \ln(1+x)$ for
$|x| < 1$. -/
theorem hasSum_log_one_add_alternating {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * x ^ (n + 1) / (n + 1)) (Real.log (1 + x)) := by
  have hs := (Real.hasSum_pow_div_log_of_abs_lt_one (x := -x) (by rwa [abs_neg])).neg
  rw [show -(-Real.log (1 - -x)) = Real.log (1 + x) by ring_nf] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [show (-x) ^ (n + 1) = -((-1 : ℝ) ^ n * x ^ (n + 1)) by
    rw [neg_eq_neg_one_mul, mul_pow, pow_succ]; ring]; ring

/-- Alternating power series expansion of $\ln(1 + 1 / h)$ for integers $h \ge 2$. -/
theorem hasSum_log_one_add_inv_alternating {h : ℕ} (hh : 2 ≤ h) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (1 / (h : ℝ)) ^ (n + 1) / (n + 1))
      (Real.log (1 + 1 / (h : ℝ))) := by
  have hh0 : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  refine hasSum_log_one_add_alternating ?_
  rw [abs_of_pos (div_pos one_pos hh0), div_lt_one hh0]
  exact_mod_cast (by omega : 1 < h)

/-- Shifted alternating tail series for $h \ge 2$:
$\sum_{k=0}^\infty (-1)^k h^{-k} / (k + 2) = h^2 (h^{-1} - \ln(1 + 1 / h))$. -/
theorem hasSum_log_one_add_inv_tail {h : ℕ} (hh : 2 ≤ h) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * ((h : ℝ)⁻¹ ^ k / ((k : ℝ) + 2)))
      ((h : ℝ) ^ 2 * ((h : ℝ)⁻¹ - Real.log (1 + 1 / (h : ℝ)))) := by
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have hshift := (hasSum_nat_add_iff' 1).mpr (hasSum_log_one_add_inv_alternating hh)
  rw [show ∑ i ∈ Finset.range 1,
    (-1 : ℝ) ^ i * (1 / (h : ℝ)) ^ (i + 1) / ((i : ℝ) + 1) = (h : ℝ)⁻¹ by simp] at hshift
  have hmul := hshift.neg.mul_left ((h : ℝ) ^ 2)
  rw [show (h : ℝ) ^ 2 * -(Real.log (1 + 1 / (h : ℝ)) - (h : ℝ)⁻¹) =
    (h : ℝ) ^ 2 * ((h : ℝ)⁻¹ - Real.log (1 + 1 / (h : ℝ))) by ring] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  have hc : (h : ℝ) ^ 2 * (h : ℝ)⁻¹ ^ 2 = 1 := by field_simp [hh_pos.ne']
  rw [show (1 / (h : ℝ)) ^ (k + 1 + 1) = (h : ℝ)⁻¹ ^ 2 * (h : ℝ)⁻¹ ^ k by
    rw [one_div, pow_add, pow_two]; ring, pow_succ]
  push_cast
  rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
  calc (-1 : ℝ) ^ k * ((h : ℝ)⁻¹ ^ k / ((k : ℝ) + 2))
      = ((h : ℝ) ^ 2 * (h : ℝ)⁻¹ ^ 2) *
          ((-1 : ℝ) ^ k * ((h : ℝ)⁻¹ ^ k / ((k : ℝ) + 2))) := by rw [hc, one_mul]
    _ = (h : ℝ) ^ 2 * -((-1 : ℝ) ^ k * -1 * ((h : ℝ)⁻¹ ^ 2 * (h : ℝ)⁻¹ ^ k) /
          ((k : ℝ) + 2)) := by ring

/-- Exact alternating-series factorization for $h \ge 2$:
$\ln(1 + 1 / h) = h^{-1} - h^{-2} \sum_{k=0}^\infty (-1)^k h^{-k} / (k + 2)$. -/
theorem log_one_add_inv_eq_inv_sub_inv_sq_mul_tsum {h : ℕ} (hh : 2 ≤ h) :
    Real.log (1 + 1 / (h : ℝ)) =
      (h : ℝ)⁻¹ - (h : ℝ)⁻¹ ^ 2 *
        ∑' k : ℕ, (-1 : ℝ) ^ k * ((h : ℝ)⁻¹ ^ k / ((k : ℝ) + 2)) := by
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  rw [(hasSum_log_one_add_inv_tail hh).tsum_eq]; field_simp [hh_pos.ne']; ring

end LogOneAdd

/-! ### Section 3: Weighted and Dyadic Logarithmic Riemann Sums -/

section WeightedLogSum

/-- Weighted logarithmic Riemann sum $\sum_{h=1}^N \ln(1 + 1 / h) (h / N)^2$. -/
noncomputable def weightedLogSum (N : ℕ) : ℝ :=
  ∑ h ∈ Finset.Icc 1 N, Real.log (1 + 1 / (h : ℝ)) * ((h : ℝ) / (N : ℝ)) ^ 2

/-- Definitional unfolding lemma for `weightedLogSum`. -/
theorem weightedLogSum_def (N : ℕ) : weightedLogSum N =
    ∑ h ∈ Finset.Icc 1 N, Real.log (1 + 1 / (h : ℝ)) * ((h : ℝ) / (N : ℝ)) ^ 2 := rfl

@[simp] theorem weightedLogSum_zero : weightedLogSum 0 = 0 := by simp [weightedLogSum_def]

@[simp] theorem weightedLogSum_one : weightedLogSum 1 = Real.log 2 := by
  simp [weightedLogSum_def]; norm_num

/-- Dyadic specialization $\sum_{h=1}^{2^p} \ln(1 + 1 / h) (h / 2^p)^2$. -/
noncomputable def dyadicLogSum (p : ℕ) : ℝ :=
  ∑ h ∈ Finset.Icc (1 : ℕ) (2 ^ p), Real.log (1 + 1 / (h : ℝ)) * ((h : ℝ) / (2 : ℝ) ^ p) ^ 2

/-- Definitional unfolding lemma for `dyadicLogSum`. -/
theorem dyadicLogSum_def (p : ℕ) : dyadicLogSum p =
    ∑ h ∈ Finset.Icc (1 : ℕ) (2 ^ p),
      Real.log (1 + 1 / (h : ℝ)) * ((h : ℝ) / (2 : ℝ) ^ p) ^ 2 := rfl

@[simp] theorem dyadicLogSum_zero : dyadicLogSum 0 = Real.log 2 := by
  simp [dyadicLogSum_def]; norm_num

/-- Express `dyadicLogSum p` as `weightedLogSum (2 ^ p)`. -/
theorem dyadicLogSum_eq_weightedLogSum (p : ℕ) : dyadicLogSum p = weightedLogSum (2 ^ p) := by
  simp [dyadicLogSum_def, weightedLogSum_def]

private lemma weightedLogSum_eq_sum_div_sq (N : ℕ) :
    weightedLogSum N =
      (∑ h ∈ Finset.Icc 1 N, Real.log (1 + 1 / (h : ℝ)) * (h : ℝ) ^ 2) / (N : ℝ) ^ 2 := by
  rw [weightedLogSum_def, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_Icc_nat_cast (N : ℕ) :
    ∑ h ∈ Finset.Icc 1 N, (h : ℝ) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp), ih]; push_cast; ring

private lemma sum_Icc_sub_half (N : ℕ) :
    ∑ h ∈ Finset.Icc 1 N, ((h : ℝ) - 1 / 2) = (N : ℝ) ^ 2 / 2 := by
  rw [Finset.sum_sub_distrib, sum_Icc_nat_cast, Finset.sum_const, Nat.card_Icc]
  simp only [nsmul_eq_mul, Nat.add_sub_cancel]; ring

/-- Exact lower bound `1 / 2 ≤ weightedLogSum N` for every positive integer $N \ge 1$. -/
theorem half_le_weightedLogSum {N : ℕ} (hN : 1 ≤ N) : 1 / 2 ≤ weightedLogSum N := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [weightedLogSum_eq_sum_div_sq, le_div_iff₀ (pow_pos hN0 2)]
  have hsum : ∑ h ∈ Finset.Icc 1 N, ((h : ℝ) - 1 / 2) ≤
      ∑ h ∈ Finset.Icc 1 N, Real.log (1 + 1 / (h : ℝ)) * (h : ℝ) ^ 2 := by
    refine Finset.sum_le_sum fun h hh ↦ ?_
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    have hh0 : (0 : ℝ) < h := Nat.cast_pos.mpr hh1
    have hlhs : (1 / (h : ℝ) - 1 / (2 * (h : ℝ) ^ 2)) * (h : ℝ) ^ 2 = (h : ℝ) - 1 / 2 := by
      field_simp [hh0.ne']
    linarith [mul_le_mul_of_nonneg_right
      (inv_sub_inv_two_mul_sq_le_log_one_add_inv hh1) (sq_nonneg (h : ℝ))]
  rw [sum_Icc_sub_half N] at hsum; linarith

/-- Explicit upper bound `weightedLogSum N ≤ 1 / 2 + 1 / (2 * N)` for every $N \ge 1$. -/
theorem weightedLogSum_le_half_add {N : ℕ} (hN : 1 ≤ N) :
    weightedLogSum N ≤ 1 / 2 + 1 / (2 * (N : ℝ)) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [weightedLogSum_eq_sum_div_sq, div_le_iff₀ (pow_pos hN0 2)]
  have hsum : ∑ h ∈ Finset.Icc 1 N, Real.log (1 + 1 / (h : ℝ)) * (h : ℝ) ^ 2 ≤
      ∑ h ∈ Finset.Icc 1 N, (h : ℝ) := by
    refine Finset.sum_le_sum fun h hh ↦ ?_
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    have hh0 : (0 : ℝ) < h := Nat.cast_pos.mpr hh1
    have hrhs : (1 / (h : ℝ)) * (h : ℝ) ^ 2 = (h : ℝ) := by field_simp [hh0.ne']
    linarith [mul_le_mul_of_nonneg_right (log_one_add_inv_le_inv hh1) (sq_nonneg (h : ℝ))]
  rw [sum_Icc_nat_cast N] at hsum
  have hrhs : (1 / 2 + 1 / (2 * (N : ℝ))) * (N : ℝ) ^ 2 = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
    field_simp [hN0.ne']
  linarith

/-- Quantitative error estimate `|weightedLogSum N - 1 / 2| ≤ 1 / (2 * N)` for $N \ge 1$. -/
theorem abs_weightedLogSum_sub_half_le {N : ℕ} (hN : 1 ≤ N) :
    |weightedLogSum N - 1 / 2| ≤ 1 / (2 * (N : ℝ)) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (half_le_weightedLogSum hN))]
  linarith [weightedLogSum_le_half_add hN]

/-- Convergence $\lim_{N \to \infty} \mathrm{weightedLogSum}(N) = 1 / 2$. -/
theorem tendsto_weightedLogSum : Filter.Tendsto weightedLogSum Filter.atTop (nhds (1 / 2)) := by
  have hhi : Filter.Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) + 1 / (2 * (N : ℝ))) Filter.atTop
      (nhds (1 / 2)) := by
    have hadd := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
    simp only [mul_zero, add_zero] at hadd
    exact hadd.congr fun N ↦ by dsimp [Function.comp_def]; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
    (eventually_atTop.mpr ⟨1, fun N hN ↦ half_le_weightedLogSum (N := N) hN⟩)
    (eventually_atTop.mpr ⟨1, fun N hN ↦ weightedLogSum_le_half_add (N := N) hN⟩)

/-- Exact lower bound `1 / 2 ≤ dyadicLogSum p` for all $p \in \mathbb{N}$. -/
theorem half_le_dyadicLogSum (p : ℕ) : 1 / 2 ≤ dyadicLogSum p := by
  rw [dyadicLogSum_eq_weightedLogSum]; exact half_le_weightedLogSum Nat.one_le_two_pow

/-- Explicit upper bound `dyadicLogSum p ≤ 1 / 2 + 1 / (2 * 2 ^ p)` for all $p \in \mathbb{N}$. -/
theorem dyadicLogSum_le_half_add (p : ℕ) :
    dyadicLogSum p ≤ 1 / 2 + 1 / (2 * (2 : ℝ) ^ p) := by
  rw [dyadicLogSum_eq_weightedLogSum]
  simpa using weightedLogSum_le_half_add (N := 2 ^ p) Nat.one_le_two_pow

/-- Quantitative error estimate `|dyadicLogSum p - 1 / 2| ≤ 1 / (2 * 2 ^ p)`. -/
theorem abs_dyadicLogSum_sub_half_le (p : ℕ) :
    |dyadicLogSum p - 1 / 2| ≤ 1 / (2 * (2 : ℝ) ^ p) := by
  rw [dyadicLogSum_eq_weightedLogSum]
  simpa using abs_weightedLogSum_sub_half_le (N := 2 ^ p) Nat.one_le_two_pow

/-- Convergence $\lim_{p \to \infty} \mathrm{dyadicLogSum}(p) = 1 / 2$. -/
theorem tendsto_dyadicLogSum : Filter.Tendsto dyadicLogSum Filter.atTop (nhds (1 / 2)) := by
  have hpow : Filter.Tendsto (fun p : ℕ ↦ (2 ^ p : ℕ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun p ↦ (Nat.lt_two_pow_self (n := p)).le) tendsto_id
  exact (tendsto_weightedLogSum.comp hpow).congr fun p ↦ (dyadicLogSum_eq_weightedLogSum p).symm

end WeightedLogSum

/-! ### Section 4: Sharp Decimal Bounds for $\ln 2$ -/

section LogTwoBounds

/-- Certified lower bound $0.69314718 < \ln 2$. -/
theorem log_two_gt_069314718 : (0.69314718 : ℝ) < Real.log 2 :=
  lt_trans (by norm_num) Real.log_two_gt_d9

/-- Certified upper bound $\ln 2 < 0.69314719$. -/
theorem log_two_lt_069314719 : Real.log 2 < (0.69314719 : ℝ) :=
  lt_trans Real.log_two_lt_d9 (by norm_num)

/-- Certified lower bound $1.386294 < 2 \ln 2$. -/
theorem two_mul_log_two_gt_1386294 : (1.386294 : ℝ) < 2 * Real.log 2 := by
  linarith [Real.log_two_gt_d9]

/-- Certified upper bound $2 \ln 2 < 1.386295$. -/
theorem two_mul_log_two_lt_1386295 : 2 * Real.log 2 < (1.386295 : ℝ) := by
  linarith [Real.log_two_lt_d9]

/-- Certified lower bound $1.921812 < (2 \ln 2)^2$. -/
theorem two_mul_log_two_sq_gt_1921812 : (1.921812 : ℝ) < (2 * Real.log 2) ^ 2 := by
  nlinarith [Real.log_two_gt_d9]

/-- Certified upper bound $(2 \ln 2)^2 < 1.921813$. -/
theorem two_mul_log_two_sq_lt_1921813 : (2 * Real.log 2) ^ 2 < (1.921813 : ℝ) := by
  nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- Ordering inequality $1 < 2 \ln 2$. -/
theorem one_lt_two_mul_log_two : (1 : ℝ) < 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]

/-- Ordering inequality $2 \ln 2 < (2 \ln 2)^2$. -/
theorem two_mul_log_two_lt_sq : 2 * Real.log 2 < (2 * Real.log 2) ^ 2 := by
  nlinarith [one_lt_two_mul_log_two]

end LogTwoBounds

/-! ### Section 5: Harmonic Sum and Reciprocal Telescoping Estimates -/

section HarmonicBounds

private lemma log_succ_sub_log {k : ℕ} (hk : 1 ≤ k) :
    Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) = Real.log (1 + 1 / (k : ℝ)) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [← Real.log_div (by positivity) hk0.ne']; congr 1; push_cast; field_simp [hk0.ne']

/-- For $1 \le a \le b$, $\ln(b / a) \le \sum_{k=a}^{b-1} 1 / k$. -/
theorem log_div_le_sum_inv_Ico {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log ((b : ℝ) / a) ≤ ∑ k ∈ Finset.Ico a b, (1 : ℝ) / k := by
  have htele : Real.log (b : ℝ) - Real.log (a : ℝ) =
      ∑ k ∈ Finset.Ico a b, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) := by
    induction hab with
    | refl => simp
    | @step m hm ih => rw [Finset.sum_Ico_succ_top hm, ← ih]; ring
  rw [Real.log_div (Nat.cast_pos.mpr (ha.trans hab)).ne' (Nat.cast_pos.mpr ha).ne', htele]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk1 : 1 ≤ k := ha.trans (Finset.mem_Ico.mp hk).1
  rw [log_succ_sub_log hk1]; exact log_one_add_inv_le_inv hk1

/-- For $1 \le a \le b$, $\ln((b + 1) / a) \le \sum_{k=a}^{b} 1 / k$. -/
theorem log_add_one_div_le_sum_inv_Icc {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log (((b : ℝ) + 1) / a) ≤ ∑ k ∈ Finset.Icc a b, (1 : ℝ) / k := by
  have hico := log_div_le_sum_inv_Ico (a := a) (b := b + 1) ha (Nat.le_succ_of_le hab)
  rw [show Finset.Ico a (b + 1) = Finset.Icc a b by ext k; simp] at hico
  simpa [Nat.cast_add, Nat.cast_one] using hico

/-- For $1 \le a \le b$, $\ln(b / a) \le \sum_{k=a}^{b} 1 / k$. -/
theorem log_le_sum_inv_Icc {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log ((b : ℝ) / a) ≤ ∑ k ∈ Finset.Icc a b, (1 : ℝ) / k := by
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  exact (Real.log_le_log (div_pos (Nat.cast_pos.mpr (ha.trans hab)) ha0)
    (div_le_div_of_nonneg_right (by linarith) ha0.le)).trans (log_add_one_div_le_sum_inv_Icc ha hab)

/-- For $1 \le a \le b$, $\sum_{k=a+1}^{b} 1 / k \le \ln(b / a)$. -/
theorem sum_inv_Icc_le_log_div {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc (a + 1) b, (1 : ℝ) / k ≤ Real.log ((b : ℝ) / a) := by
  have hmain : ∑ k ∈ Finset.Icc (a + 1) b, (1 : ℝ) / k ≤
      Real.log (b : ℝ) - Real.log (a : ℝ) := by
    induction hab with
    | refl => simp
    | @step m hm ih =>
      have hm1 : 1 ≤ m := ha.trans hm
      rw [Finset.sum_Icc_succ_top (Nat.add_le_add_right hm 1)]
      have hstep := inv_add_one_le_log_one_add_inv hm1
      rw [← log_succ_sub_log hm1] at hstep
      have hcast : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / ((m : ℝ) + 1) := by push_cast; rfl
      linarith
  rwa [Real.log_div (Nat.cast_pos.mpr (ha.trans hab)).ne' (Nat.cast_pos.mpr ha).ne']

/-- Classical harmonic upper bound $\sum_{k=1}^n 1 / k \le 1 + \ln n$ for every $n \ge 1$. -/
theorem sum_Icc_inv_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k ≤ 1 + Real.log (n : ℝ) := by
  have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hbound := sum_inv_Icc_le_log_div (a := 1) (b := n) le_rfl hn
  simp only [Nat.cast_one, div_one] at hbound ⊢
  linarith

/-- Sharpened $O((\ln N) / N^2)$ upper bound for `weightedLogSum N` ($N \ge 1$). -/
theorem weightedLogSum_le_half_add_log {N : ℕ} (hN : 1 ≤ N) :
    weightedLogSum N ≤ 1 / 2 + (1 + Real.log (N : ℝ)) / (3 * (N : ℝ) ^ 2) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [weightedLogSum_eq_sum_div_sq, div_le_iff₀ (pow_pos hN0 2)]
  have hsum : ∑ h ∈ Finset.Icc 1 N, Real.log (1 + 1 / (h : ℝ)) * (h : ℝ) ^ 2 ≤
      ∑ h ∈ Finset.Icc 1 N, (((h : ℝ) - 1 / 2) + (1 / 3) * (1 / (h : ℝ))) := by
    refine Finset.sum_le_sum fun h hh ↦ ?_
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    have hh0 : (0 : ℝ) < h := Nat.cast_pos.mpr hh1
    have hrhs : (1 / (h : ℝ) - (1 / (h : ℝ)) ^ 2 / 2 + (1 / (h : ℝ)) ^ 3 / 3) * (h : ℝ) ^ 2 =
        ((h : ℝ) - 1 / 2) + (1 / 3) * (1 / (h : ℝ)) := by field_simp [hh0.ne']
    linarith [mul_le_mul_of_nonneg_right
      (log_one_add_le_sub_sq_div_two_add_cube (div_nonneg zero_le_one hh0.le))
      (sq_nonneg (h : ℝ))]
  rw [Finset.sum_add_distrib, sum_Icc_sub_half N, ← Finset.mul_sum] at hsum
  have hrhs : (1 / 2 + (1 + Real.log (N : ℝ)) / (3 * (N : ℝ) ^ 2)) * (N : ℝ) ^ 2 =
      (N : ℝ) ^ 2 / 2 + (1 / 3) * (1 + Real.log (N : ℝ)) := by field_simp [hN0.ne']
  linarith [sum_Icc_inv_le_one_add_log hN]

end HarmonicBounds

end NumberTheory.BracketingCover

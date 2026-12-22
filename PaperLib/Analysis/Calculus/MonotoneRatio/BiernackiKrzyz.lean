/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The Biernacki–Krzyż Power Series Ratio Monotonicity Theorem

This module formalizes the Biernacki–Krzyż power series ratio monotonicity theorem
(Biernacki–Krzyż, 1955; Alzer–Qiu, 2004; Heikkala–Vamanamurthy–Vuorinen, 2009) on intervals inside
the open disk of convergence `(-T, T)`, proved algebraically via finite-partial-sum Korkine
symmetrization and passage to the limit without differential calculus.

Specifically, we establish:
1. Conditional-to-absolute summability of real power series on `(-T, T)` from convergence of
   partial sums on `(-T, T)`.
2. Positivity `0 < b 0 ∧ b 0 ≤ ∑' n, b n * x ^ n` on `[0, T)` and strict/non-strict monotonicity
   and antitonicity of `x ↦ (∑' n, a n * x ^ n) / (∑' n, b n * x ^ n)` on `[0, T)` and `(0, T)`
   under both `Summable` and partial-sum convergence hypotheses whenever `∀ n, 0 < b n`.
3. Monotonicity and antitonicity of general shifted monomial power series ratios
   `x ↦ (∑' j, a (m + j) * x ^ ((p * (m + j) : ℤ) + q)) /
     (∑' j, b (m + j) * x ^ ((p * (m + j) : ℤ) + q))` on `(0, T)` for `m : ℕ`, `1 ≤ p`, and
   `q : ℤ`, together with equivalence between convergence on `(0, T)` and on `(-T ^ p, T ^ p)`.
4. Sharpness of `∀ n, 0 < b n`, witnessed both by the explicit rational-sum counterexample
   `PaperLib.Real.bkCounterexampleA` / `PaperLib.Real.bkCounterexampleB` on `(0, 3 / 2)`
   (convergent for `|x| < 2` with `1 < ∑' n, bkCounterexampleB n * x ^ n` on `[0, 3 / 2)` and
   ratio `n ↦ (n : ℝ)`) and by `PaperLib.Real.exists_not_monotoneOn_tsum_pow_div_of_neg_coeff`
   on `(0, 1)`.
5. Sharp two-sided endpoint sandwich bounds between `a 0 / b 0` and the left boundary limit `L` at
   `T` for strictly monotone or strictly antitone coefficient ratios.

## Main declarations

* **Conditional-to-absolute power series summability**:
  `PaperLib.Real.summable_abs_pow_of_tendsto_sum_range`,
  `PaperLib.Real.summable_pow_of_tendsto_sum_range`,
  `PaperLib.Real.summable_abs_of_summable_pow_Ioo`.
* **Biernacki–Krzyż power series ratio monotonicity**:
  `PaperLib.Real.le_tsum_pow_of_pos`, `PaperLib.Real.le_tsum_pow_of_tendsto_sum_range`,
  `PaperLib.Real.monotoneOn_Ico_tsum_pow_div_of_monotone`,
  `PaperLib.Real.antitoneOn_Ico_tsum_pow_div_of_antitone`,
  `PaperLib.Real.strictMonoOn_Ico_tsum_pow_div_of_strictMono`,
  `PaperLib.Real.strictAntiOn_Ico_tsum_pow_div_of_strictAnti`,
  `PaperLib.Real.monotoneOn_Ico_tsum_pow_div_of_tendsto_sum_range`,
  `PaperLib.Real.antitoneOn_Ico_tsum_pow_div_of_tendsto_sum_range`,
  `PaperLib.Real.strictMonoOn_Ico_tsum_pow_div_of_tendsto_sum_range`,
  `PaperLib.Real.strictAntiOn_Ico_tsum_pow_div_of_tendsto_sum_range`,
  `PaperLib.Real.monotoneOn_tsum_pow_div_of_monotone`,
  `PaperLib.Real.antitoneOn_tsum_pow_div_of_antitone`,
  `PaperLib.Real.strictMonoOn_tsum_pow_div_of_strictMono`,
  `PaperLib.Real.strictAntiOn_tsum_pow_div_of_strictAnti`,
  `PaperLib.Real.monotoneOn_tsum_pow_div_of_tendsto_sum_range`,
  `PaperLib.Real.antitoneOn_tsum_pow_div_of_tendsto_sum_range`,
  `PaperLib.Real.strictMonoOn_tsum_pow_div_of_tendsto_sum_range`,
  `PaperLib.Real.strictAntiOn_tsum_pow_div_of_tendsto_sum_range`.
* **Shifted monomial ratios and positivity sharpness**:
  `PaperLib.Real.tendsto_zpow_prog_Ioo_iff_tendsto_pow`, `PaperLib.Real.tsum_zpow_prog_pos`,
  `PaperLib.Real.monotoneOn_tsum_zpow_prog_div`, `PaperLib.Real.antitoneOn_tsum_zpow_prog_div`,
  `PaperLib.Real.strictMonoOn_tsum_zpow_prog_div`, `PaperLib.Real.strictAntiOn_tsum_zpow_prog_div`,
  `PaperLib.Real.monotoneOn_tsum_shifted_pow_div_of_monotone`,
  `PaperLib.Real.antitoneOn_tsum_shifted_pow_div_of_antitone`,
  `PaperLib.Real.strictMonoOn_tsum_shifted_pow_div_of_strictMono`,
  `PaperLib.Real.strictAntiOn_tsum_shifted_pow_div_of_strictAnti`,
  `PaperLib.Real.bkCounterexampleB`, `PaperLib.Real.bkCounterexampleB_def`,
  `PaperLib.Real.bkCounterexampleB_zero`, `PaperLib.Real.bkCounterexampleB_one`,
  `PaperLib.Real.bkCounterexampleB_add_two`, `PaperLib.Real.bkCounterexampleA`,
  `PaperLib.Real.bkCounterexampleA_def`, `PaperLib.Real.bkCounterexampleA_zero`,
  `PaperLib.Real.bkCounterexample_properties`,
  `PaperLib.Real.exists_not_monotoneOn_tsum_pow_div_of_neg_coeff`.
* **Two-sided endpoint sandwich bounds**:
  `PaperLib.Real.tsum_pow_div_bounds_of_strictMono`,
  `PaperLib.Real.tsum_pow_div_bounds_of_strictAnti`.

## References

* Christophe Chesneau, Marko Kostic, Branko Malesevic, Bojan Banjac, Yogesh J. Bagul, *New
  Refinements of Cusa-Huygens inequality*, arXiv:2009.01688 (2020) (source licensed under CC BY
  4.0).
-/

public section

open Real

namespace PaperLib.Real

/-! ### Conditional-to-absolute summability of power series on `(-T, T)` -/

section PowerSeriesSummability

/-- Geometric comparison at a single radius `r > |x|` where the partial sums converge. -/
private lemma summable_abs_pow_of_tendsto_at_gt {c : ℕ → ℝ} {r x S : ℝ}
    (hr_pos : 0 < r) (hxr : |x| < r)
    (hS : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, c n * r ^ n) Filter.atTop (nhds S)) :
    Summable (fun n : ℕ ↦ |c n * x ^ n|) := by
  have hx_nonneg : 0 ≤ |x| := abs_nonneg x
  have hterm : Filter.Tendsto (fun n : ℕ ↦ c n * r ^ n) Filter.atTop (nhds 0) := by
    have hsub := (hS.comp (Filter.tendsto_add_atTop_nat 1)).sub hS
    rw [sub_self] at hsub
    refine hsub.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  have habs : Filter.Tendsto (fun n : ℕ ↦ |c n * r ^ n|) Filter.atTop (nhds 0) := by
    simpa only [abs_zero] using hterm.abs
  have hev : ∀ᶠ n : ℕ in Filter.atTop, |c n * r ^ n| ≤ 1 :=
    (habs.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ hn ↦ hn.le
  have hgeom : Summable (fun n : ℕ ↦ (|x| / r) ^ n) :=
    summable_geometric_of_lt_one (div_nonneg hx_nonneg hr_pos.le) ((div_lt_one hr_pos).2 hxr)
  refine Summable.of_norm_bounded_eventually_nat hgeom (hev.mono fun n hn ↦ ?_)
  rw [Real.norm_of_nonneg (abs_nonneg _)]
  have hpow_pos : 0 < r ^ n := pow_pos hr_pos n
  have hrew : |c n * x ^ n| = |c n * r ^ n| * (|x| / r) ^ n := by
    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hr_pos, div_pow, mul_div_left_comm,
      mul_div_cancel_right₀ _ hpow_pos.ne', mul_comm]
  rw [hrew]
  exact mul_le_of_le_one_left (pow_nonneg (div_nonneg hx_nonneg hr_pos.le) n) hn

/-- If the partial sums `∑ n ∈ Finset.range N, c n * x ^ n` of a real power series converge at
every point `x` with `|x| < T`, then the power series is absolutely summable at every `x` with
`|x| < T`. -/
theorem summable_abs_pow_of_tendsto_sum_range {c : ℕ → ℝ} {T : ℝ}
    (hconv : ∀ x : ℝ, |x| < T → ∃ S : ℝ,
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, c n * x ^ n) Filter.atTop (nhds S))
    {x : ℝ} (hx : |x| < T) : Summable (fun n : ℕ ↦ |c n * x ^ n|) := by
  obtain ⟨r, hxr, hrT⟩ := exists_between hx
  have hr_pos : 0 < r := (abs_nonneg x).trans_lt hxr
  obtain ⟨S, hS⟩ := hconv r ((abs_of_pos hr_pos).trans_lt hrT)
  exact summable_abs_pow_of_tendsto_at_gt hr_pos hxr hS

/-- If the partial sums `∑ n ∈ Finset.range N, c n * x ^ n` of a real power series converge at
every point `x` with `|x| < T`, then `fun n ↦ c n * x ^ n` is summable at every `x` with
`|x| < T`. -/
theorem summable_pow_of_tendsto_sum_range {c : ℕ → ℝ} {T : ℝ}
    (hconv : ∀ x : ℝ, |x| < T → ∃ S : ℝ,
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, c n * x ^ n) Filter.atTop (nhds S))
    {x : ℝ} (hx : |x| < T) : Summable (fun n : ℕ ↦ c n * x ^ n) := by
  have habs := summable_abs_pow_of_tendsto_sum_range hconv hx
  exact Summable.of_norm (by simpa only [Real.norm_eq_abs] using habs)

/-- Any real power series that is summable at every point of `(-T, T)` is absolutely summable at
every point of `(-T, T)`. -/
theorem summable_abs_of_summable_pow_Ioo {c : ℕ → ℝ} {T : ℝ}
    (hsumm : ∀ x : ℝ, |x| < T → Summable (fun n : ℕ ↦ c n * x ^ n))
    {x : ℝ} (hx : |x| < T) : Summable (fun n : ℕ ↦ |c n * x ^ n|) :=
  summable_abs_pow_of_tendsto_sum_range
    (fun y hy ↦ ⟨∑' n : ℕ, c n * y ^ n, (hsumm y hy).hasSum.tendsto_sum_nat⟩) hx

end PowerSeriesSummability

/-! ### Finite Korkine symmetrization and the Biernacki–Krzyż theorem -/

section BiernackiKrzyz

/-- Finite Korkine identity for power series partial sums: symmetrizing `(n, m)` with `(m, n)`
expresses the cross-difference of partial sums as a double sum of paired differences. -/
private lemma korkine_sum_range {a b : ℕ → ℝ} (hb_ne : ∀ n : ℕ, b n ≠ 0) (x y : ℝ) (N : ℕ) :
    2 * ((∑ n ∈ Finset.range N, a n * y ^ n) * (∑ m ∈ Finset.range N, b m * x ^ m) -
      (∑ n ∈ Finset.range N, a n * x ^ n) * (∑ m ∈ Finset.range N, b m * y ^ m)) =
    ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
      b n * b m * (a n / b n - a m / b m) * (y ^ n * x ^ m - x ^ n * y ^ m) := by
  have h1 :
      (∑ n ∈ Finset.range N, a n * y ^ n) * (∑ m ∈ Finset.range N, b m * x ^ m) -
        (∑ n ∈ Finset.range N, a n * x ^ n) * (∑ m ∈ Finset.range N, b m * y ^ m) =
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        (a n * y ^ n * (b m * x ^ m) - a n * x ^ n * (b m * y ^ m)) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have h2 :
      (∑ n ∈ Finset.range N, a n * y ^ n) * (∑ m ∈ Finset.range N, b m * x ^ m) -
        (∑ n ∈ Finset.range N, a n * x ^ n) * (∑ m ∈ Finset.range N, b m * y ^ m) =
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        (a m * y ^ m * (b n * x ^ n) - a m * x ^ m * (b n * y ^ n)) := by
    rw [h1, Finset.sum_comm]
  have hdouble :
      2 * ((∑ n ∈ Finset.range N, a n * y ^ n) * (∑ m ∈ Finset.range N, b m * x ^ m) -
        (∑ n ∈ Finset.range N, a n * x ^ n) * (∑ m ∈ Finset.range N, b m * y ^ m)) =
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        ((a n * y ^ n * (b m * x ^ m) - a n * x ^ n * (b m * y ^ m)) +
          (a m * y ^ m * (b n * x ^ n) - a m * x ^ m * (b n * y ^ n))) := by
    rw [two_mul]
    conv_lhs => lhs; rw [h1]
    conv_lhs => rhs; rw [h2]
    simp_rw [← Finset.sum_add_distrib]
  rw [hdouble]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  have han : a n = b n * (a n / b n) := (mul_div_cancel₀ (a n) (hb_ne n)).symm
  have ham : a m = b m * (a m / b m) := (mul_div_cancel₀ (a m) (hb_ne m)).symm
  conv_lhs => rw [han, ham]
  ring

/-- For `0 ≤ x ≤ y` and `m ≤ n`, we have `x ^ n * y ^ m ≤ y ^ n * x ^ m`. -/
private lemma pow_mul_pow_le_of_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) {m n : ℕ} (hmn : m ≤ n) :
    x ^ n * y ^ m ≤ y ^ n * x ^ m := by
  have hy : 0 ≤ y := hx.trans hxy
  have hbase : x ^ (n - m) * (x ^ m * y ^ m) ≤ y ^ (n - m) * (x ^ m * y ^ m) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hxy (n - m))
      (mul_nonneg (pow_nonneg hx m) (pow_nonneg hy m))
  have hL : x ^ (n - m) * (x ^ m * y ^ m) = x ^ n * y ^ m := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hmn]
  have hR : y ^ (n - m) * (x ^ m * y ^ m) = y ^ n * x ^ m := by
    calc
      y ^ (n - m) * (x ^ m * y ^ m) = (y ^ (n - m) * y ^ m) * x ^ m := by ring
      _ = y ^ n * x ^ m := by rw [← pow_add, Nat.sub_add_cancel hmn]
  rwa [hL, hR] at hbase

/-- Each Korkine summand is nonnegative whenever `0 < b`, `Monotone (fun n ↦ a n / b n)`, and
`0 ≤ x ≤ y`. -/
private lemma korkine_term_nonneg {a b : ℕ → ℝ} (hb_pos : ∀ n : ℕ, 0 < b n)
    (hc : Monotone (fun n : ℕ ↦ a n / b n)) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (n m : ℕ) :
    0 ≤ b n * b m * (a n / b n - a m / b m) * (y ^ n * x ^ m - x ^ n * y ^ m) := by
  have hbb : 0 ≤ b n * b m := mul_nonneg (hb_pos n).le (hb_pos m).le
  rcases le_total m n with hmn | hnm
  · have hc_diff : 0 ≤ a n / b n - a m / b m := sub_nonneg.mpr (hc hmn)
    have hxy_diff : 0 ≤ y ^ n * x ^ m - x ^ n * y ^ m :=
      sub_nonneg.mpr (pow_mul_pow_le_of_le hx hxy hmn)
    exact mul_nonneg (mul_nonneg hbb hc_diff) hxy_diff
  · have hc_diff : 0 ≤ a m / b m - a n / b n := sub_nonneg.mpr (hc hnm)
    have hxy_diff : 0 ≤ y ^ m * x ^ n - x ^ m * y ^ n :=
      sub_nonneg.mpr (pow_mul_pow_le_of_le hx hxy hnm)
    have hrew :
        b n * b m * (a n / b n - a m / b m) * (y ^ n * x ^ m - x ^ n * y ^ m) =
          b n * b m * (a m / b m - a n / b n) * (y ^ m * x ^ n - x ^ m * y ^ n) := by ring
    rw [hrew]
    exact mul_nonneg (mul_nonneg hbb hc_diff) hxy_diff

/-- A power series with strictly positive coefficients is strictly positive on `[0, T)`. -/
private lemma tsum_pow_pos_of_pos {b : ℕ → ℝ} {T x : ℝ}
    (hb : Summable (fun n : ℕ ↦ b n * x ^ n)) (hb_pos : ∀ n : ℕ, 0 < b n)
    (hx : x ∈ Set.Ico 0 T) : 0 < ∑' n : ℕ, b n * x ^ n :=
  hb.tsum_pos (fun n ↦ mul_nonneg (hb_pos n).le (pow_nonneg hx.1 n)) 0 (by simpa using hb_pos 0)

/-- If `∑ b_n z^n` is summable for `|z| < T` and `0 < b_n` for all `n`, then for every
`x ∈ [0, T)` we have `0 < b 0` and `b 0 ≤ ∑' n, b_n * x^n`. -/
theorem le_tsum_pow_of_pos {b : ℕ → ℝ} {T x : ℝ}
    (hb : ∀ z : ℝ, |z| < T → Summable (fun n : ℕ ↦ b n * z ^ n))
    (hb_pos : ∀ n : ℕ, 0 < b n) (hx : x ∈ Set.Ico 0 T) :
    0 < b 0 ∧ b 0 ≤ ∑' n : ℕ, b n * x ^ n := by
  have hsumm : Summable (fun n : ℕ ↦ b n * x ^ n) := hb x ((abs_of_nonneg hx.1).trans_lt hx.2)
  refine ⟨hb_pos 0, ?_⟩
  simpa only [pow_zero, mul_one] using
    hsumm.le_tsum 0 fun n _ ↦ mul_nonneg (hb_pos n).le (pow_nonneg hx.1 n)

/-- If the partial sums of `∑ b_n z^n` converge for all `|z| < T` and `0 < b_n` for all `n`,
then for every `x ∈ [0, T)` we have `0 < b 0` and `b 0 ≤ ∑' n, b_n * x^n`. -/
theorem le_tsum_pow_of_tendsto_sum_range {b : ℕ → ℝ} {T x : ℝ}
    (hb : ∀ z : ℝ, |z| < T → ∃ S : ℝ,
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, b n * z ^ n) Filter.atTop (nhds S))
    (hb_pos : ∀ n : ℕ, 0 < b n) (hx : x ∈ Set.Ico 0 T) :
    0 < b 0 ∧ b 0 ≤ ∑' n : ℕ, b n * x ^ n :=
  le_tsum_pow_of_pos (fun _ hz ↦ summable_pow_of_tendsto_sum_range hb hz) hb_pos hx

/-- Passage to the limit `N → ∞` for the finite Korkine LHS. -/
private lemma tendsto_korkine_lhs {a b : ℕ → ℝ} {x y : ℝ}
    (hax : Summable (fun n : ℕ ↦ a n * x ^ n)) (hay : Summable (fun n : ℕ ↦ a n * y ^ n))
    (hbx : Summable (fun n : ℕ ↦ b n * x ^ n)) (hby : Summable (fun n : ℕ ↦ b n * y ^ n)) :
    Filter.Tendsto
      (fun N : ℕ ↦
        2 * ((∑ n ∈ Finset.range N, a n * y ^ n) * (∑ m ∈ Finset.range N, b m * x ^ m) -
          (∑ n ∈ Finset.range N, a n * x ^ n) * (∑ m ∈ Finset.range N, b m * y ^ m)))
      Filter.atTop
      (nhds (2 * ((∑' n : ℕ, a n * y ^ n) * (∑' m : ℕ, b m * x ^ m) -
        (∑' n : ℕ, a n * x ^ n) * (∑' m : ℕ, b m * y ^ m)))) :=
  tendsto_const_nhds.mul
    ((hay.tendsto_sum_tsum_nat.mul hbx.tendsto_sum_tsum_nat).sub
      (hax.tendsto_sum_tsum_nat.mul hby.tendsto_sum_tsum_nat))

/-- **Biernacki–Krzyż Theorem (non-strict, `[0, T)`)**: if `∑ a_n x^n` and `∑ b_n x^n` are summable
for `|x| < T`, `0 < b_n` for all `n`, and `n ↦ a_n / b_n` is monotone, then
`x ↦ (∑' n, a_n * x^n) / (∑' n, b_n * x^n)` is monotone on `[0, T)`. -/
theorem monotoneOn_Ico_tsum_pow_div_of_monotone {a b : ℕ → ℝ} {T : ℝ}
    (ha : ∀ x : ℝ, |x| < T → Summable (fun n : ℕ ↦ a n * x ^ n))
    (hb : ∀ x : ℝ, |x| < T → Summable (fun n : ℕ ↦ b n * x ^ n))
    (hb_pos : ∀ n : ℕ, 0 < b n) (hc : Monotone (fun n : ℕ ↦ a n / b n)) :
    MonotoneOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n)) (Set.Ico 0 T) := by
  intro x hx y hy hxy
  have hx_abs : |x| < T := (abs_of_nonneg hx.1).trans_lt hx.2
  have hy_abs : |y| < T := (abs_of_nonneg hy.1).trans_lt hy.2
  have hBx : 0 < ∑' n : ℕ, b n * x ^ n := tsum_pow_pos_of_pos (hb x hx_abs) hb_pos hx
  have hBy : 0 < ∑' n : ℕ, b n * y ^ n := tsum_pow_pos_of_pos (hb y hy_abs) hb_pos hy
  have hlim := tendsto_korkine_lhs (ha x hx_abs) (ha y hy_abs) (hb x hx_abs) (hb y hy_abs)
  have hnonneg :
      0 ≤ 2 * ((∑' n : ℕ, a n * y ^ n) * (∑' m : ℕ, b m * x ^ m) -
        (∑' n : ℕ, a n * x ^ n) * (∑' m : ℕ, b m * y ^ m)) := by
    refine ge_of_tendsto' hlim fun N ↦ ?_
    rw [korkine_sum_range (fun n ↦ (hb_pos n).ne') x y N]
    exact Finset.sum_nonneg fun n _ ↦
      Finset.sum_nonneg fun m _ ↦ korkine_term_nonneg hb_pos hc hx.1 hxy n m
  rw [div_le_div_iff₀ hBx hBy]
  linarith

/-- **Biernacki–Krzyż Theorem (antitone, `[0, T)`)**: if `∑ a_n x^n` and `∑ b_n x^n` are summable
for `|x| < T`, `0 < b_n` for all `n`, and `n ↦ a_n / b_n` is antitone, then
`x ↦ (∑' n, a_n * x^n) / (∑' n, b_n * x^n)` is antitone on `[0, T)`. -/
theorem antitoneOn_Ico_tsum_pow_div_of_antitone {a b : ℕ → ℝ} {T : ℝ}
    (ha : ∀ x : ℝ, |x| < T → Summable (fun n : ℕ ↦ a n * x ^ n))
    (hb : ∀ x : ℝ, |x| < T → Summable (fun n : ℕ ↦ b n * x ^ n))
    (hb_pos : ∀ n : ℕ, 0 < b n) (hc : Antitone (fun n : ℕ ↦ a n / b n)) :
    AntitoneOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n)) (Set.Ico 0 T) := by
  have hneg := monotoneOn_Ico_tsum_pow_div_of_monotone (a := fun n ↦ -a n)
    (fun x hx ↦ by simpa only [neg_mul] using (ha x hx).neg) hb hb_pos
    (by simpa only [neg_div] using hc.neg)
  intro x hx y hy hxy
  have hle := hneg hx hy hxy
  simp only [neg_mul, tsum_neg, neg_div, neg_le_neg_iff] at hle
  exact hle

/-- **Biernacki–Krzyż Theorem (strict, `[0, T)`)**: if `∑ a_n x^n` and `∑ b_n x^n` are summable for
`|x| < T`, `0 < b_n` for all `n`, and `n ↦ a_n / b_n` is strictly increasing, then
`x ↦ (∑' n, a_n * x^n) / (∑' n, b_n * x^n)` is strictly increasing on `[0, T)`. -/
theorem strictMonoOn_Ico_tsum_pow_div_of_strictMono {a b : ℕ → ℝ} {T : ℝ}
    (ha : ∀ x : ℝ, |x| < T → Summable (fun n : ℕ ↦ a n * x ^ n))
    (hb : ∀ x : ℝ, |x| < T → Summable (fun n : ℕ ↦ b n * x ^ n))
    (hb_pos : ∀ n : ℕ, 0 < b n) (hc : StrictMono (fun n : ℕ ↦ a n / b n)) :
    StrictMonoOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n))
      (Set.Ico 0 T) := by
  intro x hx y hy hxy
  have hx_abs : |x| < T := (abs_of_nonneg hx.1).trans_lt hx.2
  have hy_abs : |y| < T := (abs_of_nonneg hy.1).trans_lt hy.2
  have hBx : 0 < ∑' n : ℕ, b n * x ^ n := tsum_pow_pos_of_pos (hb x hx_abs) hb_pos hx
  have hBy : 0 < ∑' n : ℕ, b n * y ^ n := tsum_pow_pos_of_pos (hb y hy_abs) hb_pos hy
  have hlim := tendsto_korkine_lhs (ha x hx_abs) (ha y hy_abs) (hb x hx_abs) (hb y hy_abs)
  set δ : ℝ := b 1 * b 0 * (a 1 / b 1 - a 0 / b 0) * (y - x)
  have hδ_pos : 0 < δ :=
    mul_pos (mul_pos (mul_pos (hb_pos 1) (hb_pos 0)) (sub_pos.mpr (hc zero_lt_one)))
      (sub_pos.mpr hxy)
  have hge :
      δ ≤ 2 * ((∑' n : ℕ, a n * y ^ n) * (∑' m : ℕ, b m * x ^ m) -
        (∑' n : ℕ, a n * x ^ n) * (∑' m : ℕ, b m * y ^ m)) := by
    refine ge_of_tendsto hlim ((Filter.eventually_ge_atTop 2).mono fun N hN ↦ ?_)
    rw [korkine_sum_range (fun n ↦ (hb_pos n).ne') x y N]
    have h1_mem : 1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    have h0_mem : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    have hinner :
        δ ≤ ∑ m ∈ Finset.range N,
          b 1 * b m * (a 1 / b 1 - a m / b m) * (y ^ 1 * x ^ m - x ^ 1 * y ^ m) := by
      have hterm0 :
          b 1 * b 0 * (a 1 / b 1 - a 0 / b 0) * (y ^ 1 * x ^ 0 - x ^ 1 * y ^ 0) = δ := by simp [δ]
      rw [← hterm0]
      exact Finset.single_le_sum
        (fun m _ ↦ korkine_term_nonneg hb_pos hc.monotone hx.1 hxy.le 1 m) h0_mem
    exact hinner.trans <| Finset.single_le_sum
      (fun n _ ↦ Finset.sum_nonneg fun m _ ↦
        korkine_term_nonneg hb_pos hc.monotone hx.1 hxy.le n m) h1_mem
  rw [div_lt_div_iff₀ hBx hBy]
  linarith

/-- **Biernacki–Krzyż Theorem (strict antitone, `[0, T)`)**: if `∑ a_n x^n` and `∑ b_n x^n` are
summable for `|x| < T`, `0 < b_n` for all `n`, and `n ↦ a_n / b_n` is strictly decreasing, then
`x ↦ (∑' n, a_n * x^n) / (∑' n, b_n * x^n)` is strictly decreasing on `[0, T)`. -/
theorem strictAntiOn_Ico_tsum_pow_div_of_strictAnti {a b : ℕ → ℝ} {T : ℝ}
    (ha : ∀ x : ℝ, |x| < T → Summable (fun n : ℕ ↦ a n * x ^ n))
    (hb : ∀ x : ℝ, |x| < T → Summable (fun n : ℕ ↦ b n * x ^ n))
    (hb_pos : ∀ n : ℕ, 0 < b n) (hc : StrictAnti (fun n : ℕ ↦ a n / b n)) :
    StrictAntiOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n))
      (Set.Ico 0 T) := by
  have hneg := strictMonoOn_Ico_tsum_pow_div_of_strictMono (a := fun n ↦ -a n)
    (fun x hx ↦ by simpa only [neg_mul] using (ha x hx).neg) hb hb_pos
    (by simpa only [neg_div] using hc.neg)
  intro x hx y hy hxy
  have hlt := hneg hx hy hxy
  simp only [neg_mul, tsum_neg, neg_div, neg_lt_neg_iff] at hlt
  exact hlt

/-- **Biernacki–Krzyż Theorem (non-strict, `(0, T)`)**: if `∑ a_n x^n` and `∑ b_n x^n` are summable
for `|x| < T`, `0 < b_n` for all `n`, and `n ↦ a_n / b_n` is monotone, then
`x ↦ (∑' n, a_n * x^n) / (∑' n, b_n * x^n)` is monotone on `(0, T)`. -/
theorem monotoneOn_tsum_pow_div_of_monotone {a b : ℕ → ℝ} {T : ℝ}
    (ha : ∀ x : ℝ, |x| < T → Summable (fun n : ℕ ↦ a n * x ^ n))
    (hb : ∀ x : ℝ, |x| < T → Summable (fun n : ℕ ↦ b n * x ^ n))
    (hb_pos : ∀ n : ℕ, 0 < b n) (hc : Monotone (fun n : ℕ ↦ a n / b n)) :
    MonotoneOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n)) (Set.Ioo 0 T) :=
  (monotoneOn_Ico_tsum_pow_div_of_monotone ha hb hb_pos hc).mono Set.Ioo_subset_Ico_self

/-- **Biernacki–Krzyż Theorem (antitone, `(0, T)`)**: if `∑ a_n x^n` and `∑ b_n x^n` are summable
for `|x| < T`, `0 < b_n` for all `n`, and `n ↦ a_n / b_n` is antitone, then
`x ↦ (∑' n, a_n * x^n) / (∑' n, b_n * x^n)` is antitone on `(0, T)`. -/
theorem antitoneOn_tsum_pow_div_of_antitone {a b : ℕ → ℝ} {T : ℝ}
    (ha : ∀ x : ℝ, |x| < T → Summable (fun n : ℕ ↦ a n * x ^ n))
    (hb : ∀ x : ℝ, |x| < T → Summable (fun n : ℕ ↦ b n * x ^ n))
    (hb_pos : ∀ n : ℕ, 0 < b n) (hc : Antitone (fun n : ℕ ↦ a n / b n)) :
    AntitoneOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n)) (Set.Ioo 0 T) :=
  (antitoneOn_Ico_tsum_pow_div_of_antitone ha hb hb_pos hc).mono Set.Ioo_subset_Ico_self

/-- **Biernacki–Krzyż Theorem (strict, `(0, T)`)**: if `∑ a_n x^n` and `∑ b_n x^n` are summable for
`|x| < T`, `0 < b_n` for all `n`, and `n ↦ a_n / b_n` is strictly increasing, then
`x ↦ (∑' n, a_n * x^n) / (∑' n, b_n * x^n)` is strictly increasing on `(0, T)`. -/
theorem strictMonoOn_tsum_pow_div_of_strictMono {a b : ℕ → ℝ} {T : ℝ}
    (ha : ∀ x : ℝ, |x| < T → Summable (fun n : ℕ ↦ a n * x ^ n))
    (hb : ∀ x : ℝ, |x| < T → Summable (fun n : ℕ ↦ b n * x ^ n))
    (hb_pos : ∀ n : ℕ, 0 < b n) (hc : StrictMono (fun n : ℕ ↦ a n / b n)) :
    StrictMonoOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n)) (Set.Ioo 0 T) :=
  (strictMonoOn_Ico_tsum_pow_div_of_strictMono ha hb hb_pos hc).mono Set.Ioo_subset_Ico_self

/-- **Biernacki–Krzyż Theorem (strict antitone, `(0, T)`)**: if `∑ a_n x^n` and `∑ b_n x^n` are
summable for `|x| < T`, `0 < b_n` for all `n`, and `n ↦ a_n / b_n` is strictly decreasing, then
`x ↦ (∑' n, a_n * x^n) / (∑' n, b_n * x^n)` is strictly decreasing on `(0, T)`. -/
theorem strictAntiOn_tsum_pow_div_of_strictAnti {a b : ℕ → ℝ} {T : ℝ}
    (ha : ∀ x : ℝ, |x| < T → Summable (fun n : ℕ ↦ a n * x ^ n))
    (hb : ∀ x : ℝ, |x| < T → Summable (fun n : ℕ ↦ b n * x ^ n))
    (hb_pos : ∀ n : ℕ, 0 < b n) (hc : StrictAnti (fun n : ℕ ↦ a n / b n)) :
    StrictAntiOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n)) (Set.Ioo 0 T) :=
  (strictAntiOn_Ico_tsum_pow_div_of_strictAnti ha hb hb_pos hc).mono Set.Ioo_subset_Ico_self

/-- **Biernacki–Krzyż Theorem under partial-sum convergence (non-strict, `[0, T)`)**: if the
partial sums of `∑ a_n x^n` and `∑ b_n x^n` converge for `|x| < T`, `0 < b_n` for all `n`, and
`n ↦ a_n / b_n` is monotone, then `x ↦ (∑' n, a_n * x^n) / (∑' n, b_n * x^n)` is monotone on
`[0, T)`. -/
theorem monotoneOn_Ico_tsum_pow_div_of_tendsto_sum_range {a b : ℕ → ℝ} {T : ℝ}
    (hA : ∀ x : ℝ, |x| < T → ∃ S : ℝ,
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n * x ^ n) Filter.atTop (nhds S))
    (hB : ∀ x : ℝ, |x| < T → ∃ S : ℝ,
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, b n * x ^ n) Filter.atTop (nhds S))
    (hb_pos : ∀ n : ℕ, 0 < b n) (hc : Monotone (fun n : ℕ ↦ a n / b n)) :
    MonotoneOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n)) (Set.Ico 0 T) :=
  monotoneOn_Ico_tsum_pow_div_of_monotone
    (fun _ hx ↦ summable_pow_of_tendsto_sum_range hA hx)
    (fun _ hx ↦ summable_pow_of_tendsto_sum_range hB hx) hb_pos hc

/-- **Biernacki–Krzyż Theorem under partial-sum convergence (antitone, `[0, T)`)**: if the partial
sums of `∑ a_n x^n` and `∑ b_n x^n` converge for `|x| < T`, `0 < b_n` for all `n`, and
`n ↦ a_n / b_n` is antitone, then `x ↦ (∑' n, a_n * x^n) / (∑' n, b_n * x^n)` is antitone on
`[0, T)`. -/
theorem antitoneOn_Ico_tsum_pow_div_of_tendsto_sum_range {a b : ℕ → ℝ} {T : ℝ}
    (hA : ∀ x : ℝ, |x| < T → ∃ S : ℝ,
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n * x ^ n) Filter.atTop (nhds S))
    (hB : ∀ x : ℝ, |x| < T → ∃ S : ℝ,
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, b n * x ^ n) Filter.atTop (nhds S))
    (hb_pos : ∀ n : ℕ, 0 < b n) (hc : Antitone (fun n : ℕ ↦ a n / b n)) :
    AntitoneOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n)) (Set.Ico 0 T) :=
  antitoneOn_Ico_tsum_pow_div_of_antitone
    (fun _ hx ↦ summable_pow_of_tendsto_sum_range hA hx)
    (fun _ hx ↦ summable_pow_of_tendsto_sum_range hB hx) hb_pos hc

/-- **Biernacki–Krzyż Theorem under partial-sum convergence (strict, `[0, T)`)**: if the partial
sums of `∑ a_n x^n` and `∑ b_n x^n` converge for `|x| < T`, `0 < b_n` for all `n`, and
`n ↦ a_n / b_n` is strictly increasing, then `x ↦ (∑' n, a_n * x^n) / (∑' n, b_n * x^n)` is
strictly increasing on `[0, T)`. -/
theorem strictMonoOn_Ico_tsum_pow_div_of_tendsto_sum_range {a b : ℕ → ℝ} {T : ℝ}
    (hA : ∀ x : ℝ, |x| < T → ∃ S : ℝ,
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n * x ^ n) Filter.atTop (nhds S))
    (hB : ∀ x : ℝ, |x| < T → ∃ S : ℝ,
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, b n * x ^ n) Filter.atTop (nhds S))
    (hb_pos : ∀ n : ℕ, 0 < b n) (hc : StrictMono (fun n : ℕ ↦ a n / b n)) :
    StrictMonoOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n)) (Set.Ico 0 T) :=
  strictMonoOn_Ico_tsum_pow_div_of_strictMono
    (fun _ hx ↦ summable_pow_of_tendsto_sum_range hA hx)
    (fun _ hx ↦ summable_pow_of_tendsto_sum_range hB hx) hb_pos hc

/-- **Biernacki–Krzyż Theorem under partial-sum convergence (strict antitone, `[0, T)`)**: if the
partial sums of `∑ a_n x^n` and `∑ b_n x^n` converge for `|x| < T`, `0 < b_n` for all `n`, and
`n ↦ a_n / b_n` is strictly decreasing, then `x ↦ (∑' n, a_n * x^n) / (∑' n, b_n * x^n)` is
strictly decreasing on `[0, T)`. -/
theorem strictAntiOn_Ico_tsum_pow_div_of_tendsto_sum_range {a b : ℕ → ℝ} {T : ℝ}
    (hA : ∀ x : ℝ, |x| < T → ∃ S : ℝ,
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n * x ^ n) Filter.atTop (nhds S))
    (hB : ∀ x : ℝ, |x| < T → ∃ S : ℝ,
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, b n * x ^ n) Filter.atTop (nhds S))
    (hb_pos : ∀ n : ℕ, 0 < b n) (hc : StrictAnti (fun n : ℕ ↦ a n / b n)) :
    StrictAntiOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n)) (Set.Ico 0 T) :=
  strictAntiOn_Ico_tsum_pow_div_of_strictAnti
    (fun _ hx ↦ summable_pow_of_tendsto_sum_range hA hx)
    (fun _ hx ↦ summable_pow_of_tendsto_sum_range hB hx) hb_pos hc

/-- **Biernacki–Krzyż Theorem under partial-sum convergence (non-strict, `(0, T)`)**: if the
partial sums of `∑ a_n x^n` and `∑ b_n x^n` converge for `|x| < T`, `0 < b_n` for all `n`, and
`n ↦ a_n / b_n` is monotone, then `x ↦ (∑' n, a_n * x^n) / (∑' n, b_n * x^n)` is monotone on
`(0, T)`. -/
theorem monotoneOn_tsum_pow_div_of_tendsto_sum_range {a b : ℕ → ℝ} {T : ℝ}
    (hA : ∀ x : ℝ, |x| < T → ∃ S : ℝ,
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n * x ^ n) Filter.atTop (nhds S))
    (hB : ∀ x : ℝ, |x| < T → ∃ S : ℝ,
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, b n * x ^ n) Filter.atTop (nhds S))
    (hb_pos : ∀ n : ℕ, 0 < b n) (hc : Monotone (fun n : ℕ ↦ a n / b n)) :
    MonotoneOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n)) (Set.Ioo 0 T) :=
  (monotoneOn_Ico_tsum_pow_div_of_tendsto_sum_range hA hB hb_pos hc).mono Set.Ioo_subset_Ico_self

/-- **Biernacki–Krzyż Theorem under partial-sum convergence (antitone, `(0, T)`)**: if the partial
sums of `∑ a_n x^n` and `∑ b_n x^n` converge for `|x| < T`, `0 < b_n` for all `n`, and
`n ↦ a_n / b_n` is antitone, then `x ↦ (∑' n, a_n * x^n) / (∑' n, b_n * x^n)` is antitone on
`(0, T)`. -/
theorem antitoneOn_tsum_pow_div_of_tendsto_sum_range {a b : ℕ → ℝ} {T : ℝ}
    (hA : ∀ x : ℝ, |x| < T → ∃ S : ℝ,
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n * x ^ n) Filter.atTop (nhds S))
    (hB : ∀ x : ℝ, |x| < T → ∃ S : ℝ,
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, b n * x ^ n) Filter.atTop (nhds S))
    (hb_pos : ∀ n : ℕ, 0 < b n) (hc : Antitone (fun n : ℕ ↦ a n / b n)) :
    AntitoneOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n)) (Set.Ioo 0 T) :=
  (antitoneOn_Ico_tsum_pow_div_of_tendsto_sum_range hA hB hb_pos hc).mono Set.Ioo_subset_Ico_self

/-- **Biernacki–Krzyż Theorem under partial-sum convergence (`(0, T)`)**: if the partial sums of
`∑ a_n x^n` and `∑ b_n x^n` converge at every `x` with `|x| < T`, `0 < b_n` for all `n`, and
`n ↦ a_n / b_n` is strictly increasing, then `x ↦ (∑' n, a_n * x^n) / (∑' n, b_n * x^n)` is
strictly increasing on `(0, T)`. -/
theorem strictMonoOn_tsum_pow_div_of_tendsto_sum_range {a b : ℕ → ℝ} {T : ℝ}
    (hA : ∀ x : ℝ, |x| < T → ∃ S : ℝ,
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n * x ^ n) Filter.atTop (nhds S))
    (hB : ∀ x : ℝ, |x| < T → ∃ S : ℝ,
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, b n * x ^ n) Filter.atTop (nhds S))
    (hb_pos : ∀ n : ℕ, 0 < b n) (hc : StrictMono (fun n : ℕ ↦ a n / b n)) :
    StrictMonoOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n)) (Set.Ioo 0 T) :=
  strictMonoOn_tsum_pow_div_of_strictMono
    (fun _ hx ↦ summable_pow_of_tendsto_sum_range hA hx)
    (fun _ hx ↦ summable_pow_of_tendsto_sum_range hB hx) hb_pos hc

/-- **Biernacki–Krzyż Theorem under partial-sum convergence (strict antitone, `(0, T)`)**: if the
partial sums of `∑ a_n x^n` and `∑ b_n x^n` converge at every `x` with `|x| < T`, `0 < b_n` for all
`n`, and `n ↦ a_n / b_n` is strictly decreasing, then `x ↦ (∑' n, a_n * x^n) / (∑' n, b_n * x^n)`
is strictly decreasing on `(0, T)`. -/
theorem strictAntiOn_tsum_pow_div_of_tendsto_sum_range {a b : ℕ → ℝ} {T : ℝ}
    (hA : ∀ x : ℝ, |x| < T → ∃ S : ℝ,
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n * x ^ n) Filter.atTop (nhds S))
    (hB : ∀ x : ℝ, |x| < T → ∃ S : ℝ,
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, b n * x ^ n) Filter.atTop (nhds S))
    (hb_pos : ∀ n : ℕ, 0 < b n) (hc : StrictAnti (fun n : ℕ ↦ a n / b n)) :
    StrictAntiOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n)) (Set.Ioo 0 T) :=
  strictAntiOn_tsum_pow_div_of_strictAnti
    (fun _ hx ↦ summable_pow_of_tendsto_sum_range hA hx)
    (fun _ hx ↦ summable_pow_of_tendsto_sum_range hB hx) hb_pos hc

end BiernackiKrzyz

/-! ### Shifted monomial power series ratios and positivity sharpness -/

section ShiftedAndSharpness

/-- Factoring the leading monomial `x ^ ((p * m : ℤ) + q)` from an arithmetic-progression `zpow`
term at `x > 0`. -/
private lemma term_zpow_prog_eq (d : ℕ → ℝ) (m p j : ℕ) (q : ℤ) {x : ℝ} (hx : 0 < x) :
    d (m + j) * x ^ ((p * (m + j) : ℤ) + q) =
      x ^ ((p * m : ℤ) + q) * (d (m + j) * (x ^ p) ^ j) := by
  have hexp : ((p * (m + j) : ℤ) + q) = ((p * m : ℤ) + q) + ((p * j : ℕ) : ℤ) := by
    push_cast; ring
  rw [hexp, zpow_add₀ hx.ne', zpow_natCast, pow_mul]
  ring

/-- Factoring `x ^ ((p * m : ℤ) + q)` out of an infinite `zpow` progression series at `x > 0`. -/
private lemma tsum_zpow_prog_eq (d : ℕ → ℝ) (m p : ℕ) (q : ℤ) {x : ℝ} (hx : 0 < x) :
    (∑' j : ℕ, d (m + j) * x ^ ((p * (m + j) : ℤ) + q)) =
      x ^ ((p * m : ℤ) + q) * ∑' j : ℕ, d (m + j) * (x ^ p) ^ j := by
  have hfun : (fun j : ℕ ↦ d (m + j) * x ^ ((p * (m + j) : ℤ) + q)) =
      fun j : ℕ ↦ x ^ ((p * m : ℤ) + q) * (d (m + j) * (x ^ p) ^ j) :=
    funext fun j ↦ term_zpow_prog_eq d m p j q hx
  rw [hfun, tsum_mul_left]

/-- Cancelling `x ^ ((p * m : ℤ) + q) > 0` in a ratio of `zpow` progression series at `x > 0`. -/
private lemma tsum_zpow_prog_div_eq (a b : ℕ → ℝ) (m p : ℕ) (q : ℤ) {x : ℝ} (hx : 0 < x) :
    (∑' j : ℕ, a (m + j) * x ^ ((p * (m + j) : ℤ) + q)) /
        (∑' j : ℕ, b (m + j) * x ^ ((p * (m + j) : ℤ) + q)) =
      (∑' j : ℕ, a (m + j) * (x ^ p) ^ j) / (∑' j : ℕ, b (m + j) * (x ^ p) ^ j) := by
  rw [tsum_zpow_prog_eq a m p q hx, tsum_zpow_prog_eq b m p q hx,
    mul_div_mul_left _ _ (zpow_ne_zero _ hx.ne')]

/-- For `1 ≤ p` and `0 < T`, partial-sum convergence of
`∑ j ∈ Finset.range N, c (m + j) * x ^ ((p * (m + j) : ℤ) + q)` at every `x ∈ (0, T)` is equivalent
to partial-sum convergence of `∑ j ∈ Finset.range N, c (m + j) * u ^ j` for all `|u| < T ^ p`. -/
theorem tendsto_zpow_prog_Ioo_iff_tendsto_pow {c : ℕ → ℝ} {m p : ℕ} {q : ℤ} {T : ℝ}
    (hp : 1 ≤ p) (hT : 0 < T) :
    (∀ x ∈ Set.Ioo 0 T, ∃ S : ℝ, Filter.Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.range N, c (m + j) * x ^ ((p * (m + j) : ℤ) + q))
      Filter.atTop (nhds S)) ↔
    (∀ u : ℝ, |u| < T ^ p → ∃ S : ℝ,
      Filter.Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, c (m + j) * u ^ j)
        Filter.atTop (nhds S)) := by
  have hp_ne : p ≠ 0 := Nat.one_le_iff_ne_zero.mp hp
  constructor
  · intro hIoo u hu
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ p) T := (continuous_pow p).continuousAt
    obtain ⟨δ, hδ, hdist⟩ := Metric.continuousAt_iff.mp hcont (T ^ p - |u|) (sub_pos.mpr hu)
    set η : ℝ := min (T / 2) (δ / 2)
    have hη_pos : 0 < η := lt_min (half_pos hT) (half_pos hδ)
    set s : ℝ := T - η
    have hs_mem : s ∈ Set.Ioo 0 T := ⟨by linarith [min_le_left (T / 2) (δ / 2)], by linarith⟩
    have hs_dist : dist s T < δ := by
      rw [Real.dist_eq, show s - T = -η by ring, abs_neg, abs_of_pos hη_pos]
      linarith [min_le_right (T / 2) (δ / 2)]
    have hsp := hdist hs_dist
    rw [Real.dist_eq, abs_lt] at hsp
    have hus : |u| < s ^ p := by linarith
    obtain ⟨Ss, hSs⟩ := hIoo s hs_mem
    have hs_zpow_ne : s ^ ((p * m : ℤ) + q) ≠ 0 := zpow_ne_zero _ hs_mem.1.ne'
    have hSs_pow :
        Filter.Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, c (m + j) * (s ^ p) ^ j)
          Filter.atTop (nhds ((s ^ ((p * m : ℤ) + q))⁻¹ * Ss)) := by
      refine (tendsto_const_nhds.mul hSs).congr fun N ↦ ?_
      simp_rw [term_zpow_prog_eq c m p _ q hs_mem.1, ← Finset.mul_sum,
        inv_mul_cancel_left₀ hs_zpow_ne]
    have habs := summable_abs_pow_of_tendsto_at_gt (pow_pos hs_mem.1 p) hus hSs_pow
    have hsumm : Summable (fun j : ℕ ↦ c (m + j) * u ^ j) :=
      Summable.of_norm (by simpa only [Real.norm_eq_abs] using habs)
    exact ⟨∑' j : ℕ, c (m + j) * u ^ j, hsumm.hasSum.tendsto_sum_nat⟩
  · intro hu x hx
    have hxp_abs : |x ^ p| < T ^ p :=
      (abs_of_pos (pow_pos hx.1 p)).trans_lt (pow_lt_pow_left₀ hx.2 hx.1.le hp_ne)
    obtain ⟨S₀, hS₀⟩ := hu (x ^ p) hxp_abs
    refine ⟨x ^ ((p * m : ℤ) + q) * S₀, (tendsto_const_nhds.mul hS₀).congr fun N ↦ ?_⟩
    simp_rw [Finset.mul_sum, ← term_zpow_prog_eq c m p _ q hx.1]

/-- Summability of `j ↦ c (m + j) * u ^ j` on `(-T ^ p, T ^ p)` extracted from partial-sum
convergence of the `zpow` progression series on `(0, T)`. -/
private lemma summable_pow_of_tendsto_zpow_prog {c : ℕ → ℝ} {m p : ℕ} {q : ℤ} {T : ℝ}
    (hp : 1 ≤ p) (hT : 0 < T)
    (hc : ∀ x ∈ Set.Ioo 0 T, ∃ S : ℝ, Filter.Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.range N, c (m + j) * x ^ ((p * (m + j) : ℤ) + q))
      Filter.atTop (nhds S))
    {u : ℝ} (hu : |u| < T ^ p) : Summable (fun j : ℕ ↦ c (m + j) * u ^ j) :=
  summable_pow_of_tendsto_sum_range ((tendsto_zpow_prog_Ioo_iff_tendsto_pow hp hT).mp hc) hu

/-- Strict positivity of a shifted `zpow` progression series on `(0, T)` when `1 ≤ p`, its partial
sums converge on `(0, T)`, and `0 < b k` for all `k ≥ m`. -/
theorem tsum_zpow_prog_pos {b : ℕ → ℝ} {m p : ℕ} {q : ℤ} {T x : ℝ}
    (hp : 1 ≤ p)
    (hb : ∀ y ∈ Set.Ioo 0 T, ∃ S : ℝ, Filter.Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.range N, b (m + j) * y ^ ((p * (m + j) : ℤ) + q))
      Filter.atTop (nhds S))
    (hb_pos : ∀ k : ℕ, m ≤ k → 0 < b k) (hx : x ∈ Set.Ioo 0 T) :
    0 < ∑' j : ℕ, b (m + j) * x ^ ((p * (m + j) : ℤ) + q) := by
  have hp_ne : p ≠ 0 := Nat.one_le_iff_ne_zero.mp hp
  have hxp_lt : x ^ p < T ^ p := pow_lt_pow_left₀ hx.2 hx.1.le hp_ne
  have hxp_abs : |x ^ p| < T ^ p := (abs_of_pos (pow_pos hx.1 p)).trans_lt hxp_lt
  have hsumm := summable_pow_of_tendsto_zpow_prog hp (hx.1.trans hx.2) hb hxp_abs
  rw [tsum_zpow_prog_eq b m p q hx.1]
  exact mul_pos (zpow_pos hx.1 _)
    (tsum_pow_pos_of_pos hsumm (fun j ↦ hb_pos (m + j) (Nat.le_add_right m j))
      ⟨(pow_pos hx.1 p).le, hxp_lt⟩)

/-- Monotonicity of a general shifted `zpow` progression series ratio on `(0, T)` for `m : ℕ`,
`1 ≤ p`, and `q : ℤ` when the numerator and denominator partial sums converge on `(0, T)`,
`0 < b k` for `k ≥ m`, and `j ↦ a (m + j) / b (m + j)` is monotone. -/
theorem monotoneOn_tsum_zpow_prog_div {a b : ℕ → ℝ} {m p : ℕ} {q : ℤ} {T : ℝ}
    (hp : 1 ≤ p)
    (hA : ∀ x ∈ Set.Ioo 0 T, ∃ S : ℝ, Filter.Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.range N, a (m + j) * x ^ ((p * (m + j) : ℤ) + q))
      Filter.atTop (nhds S))
    (hB : ∀ x ∈ Set.Ioo 0 T, ∃ S : ℝ, Filter.Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.range N, b (m + j) * x ^ ((p * (m + j) : ℤ) + q))
      Filter.atTop (nhds S))
    (hb_pos : ∀ k : ℕ, m ≤ k → 0 < b k) (hc : Monotone (fun j : ℕ ↦ a (m + j) / b (m + j))) :
    MonotoneOn
      (fun x : ℝ ↦ (∑' j : ℕ, a (m + j) * x ^ ((p * (m + j) : ℤ) + q)) /
        (∑' j : ℕ, b (m + j) * x ^ ((p * (m + j) : ℤ) + q)))
      (Set.Ioo 0 T) := by
  have hp_ne : p ≠ 0 := Nat.one_le_iff_ne_zero.mp hp
  intro x hx y hy hxy
  have hT : 0 < T := hx.1.trans hx.2
  have hbase := monotoneOn_tsum_pow_div_of_monotone
    (fun _ hu ↦ summable_pow_of_tendsto_zpow_prog hp hT hA hu)
    (fun _ hu ↦ summable_pow_of_tendsto_zpow_prog hp hT hB hu)
    (fun j ↦ hb_pos (m + j) (Nat.le_add_right m j)) hc
  dsimp only
  rw [tsum_zpow_prog_div_eq a b m p q hx.1, tsum_zpow_prog_div_eq a b m p q hy.1]
  exact hbase ⟨pow_pos hx.1 p, pow_lt_pow_left₀ hx.2 hx.1.le hp_ne⟩
    ⟨pow_pos hy.1 p, pow_lt_pow_left₀ hy.2 hy.1.le hp_ne⟩ (pow_le_pow_left₀ hx.1.le hxy p)

/-- Antitonicity of a general shifted `zpow` progression series ratio on `(0, T)` for `m : ℕ`,
`1 ≤ p`, and `q : ℤ` when the numerator and denominator partial sums converge on `(0, T)`,
`0 < b k` for `k ≥ m`, and `j ↦ a (m + j) / b (m + j)` is antitone. -/
theorem antitoneOn_tsum_zpow_prog_div {a b : ℕ → ℝ} {m p : ℕ} {q : ℤ} {T : ℝ}
    (hp : 1 ≤ p)
    (hA : ∀ x ∈ Set.Ioo 0 T, ∃ S : ℝ, Filter.Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.range N, a (m + j) * x ^ ((p * (m + j) : ℤ) + q))
      Filter.atTop (nhds S))
    (hB : ∀ x ∈ Set.Ioo 0 T, ∃ S : ℝ, Filter.Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.range N, b (m + j) * x ^ ((p * (m + j) : ℤ) + q))
      Filter.atTop (nhds S))
    (hb_pos : ∀ k : ℕ, m ≤ k → 0 < b k) (hc : Antitone (fun j : ℕ ↦ a (m + j) / b (m + j))) :
    AntitoneOn
      (fun x : ℝ ↦ (∑' j : ℕ, a (m + j) * x ^ ((p * (m + j) : ℤ) + q)) /
        (∑' j : ℕ, b (m + j) * x ^ ((p * (m + j) : ℤ) + q)))
      (Set.Ioo 0 T) := by
  have hneg := monotoneOn_tsum_zpow_prog_div (a := fun k ↦ -a k) hp
    (fun x hx ↦ let ⟨S, hS⟩ := hA x hx
      ⟨-S, by simpa only [neg_mul, Finset.sum_neg_distrib] using hS.neg⟩)
    hB hb_pos (by simpa only [neg_div] using hc.neg)
  intro x hx y hy hxy
  have hle := hneg hx hy hxy
  simp only [neg_mul, tsum_neg, neg_div, neg_le_neg_iff] at hle
  exact hle

/-- Strict monotonicity of a general shifted `zpow` progression series ratio on `(0, T)` for
`m : ℕ`, `1 ≤ p`, and `q : ℤ` when the numerator and denominator partial sums converge on `(0, T)`,
`0 < b k` for `k ≥ m`, and `j ↦ a (m + j) / b (m + j)` is strictly increasing. -/
theorem strictMonoOn_tsum_zpow_prog_div {a b : ℕ → ℝ} {m p : ℕ} {q : ℤ} {T : ℝ}
    (hp : 1 ≤ p)
    (hA : ∀ x ∈ Set.Ioo 0 T, ∃ S : ℝ, Filter.Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.range N, a (m + j) * x ^ ((p * (m + j) : ℤ) + q))
      Filter.atTop (nhds S))
    (hB : ∀ x ∈ Set.Ioo 0 T, ∃ S : ℝ, Filter.Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.range N, b (m + j) * x ^ ((p * (m + j) : ℤ) + q))
      Filter.atTop (nhds S))
    (hb_pos : ∀ k : ℕ, m ≤ k → 0 < b k) (hc : StrictMono (fun j : ℕ ↦ a (m + j) / b (m + j))) :
    StrictMonoOn
      (fun x : ℝ ↦ (∑' j : ℕ, a (m + j) * x ^ ((p * (m + j) : ℤ) + q)) /
        (∑' j : ℕ, b (m + j) * x ^ ((p * (m + j) : ℤ) + q)))
      (Set.Ioo 0 T) := by
  have hp_ne : p ≠ 0 := Nat.one_le_iff_ne_zero.mp hp
  intro x hx y hy hxy
  have hT : 0 < T := hx.1.trans hx.2
  have hbase := strictMonoOn_tsum_pow_div_of_strictMono
    (fun _ hu ↦ summable_pow_of_tendsto_zpow_prog hp hT hA hu)
    (fun _ hu ↦ summable_pow_of_tendsto_zpow_prog hp hT hB hu)
    (fun j ↦ hb_pos (m + j) (Nat.le_add_right m j)) hc
  dsimp only
  rw [tsum_zpow_prog_div_eq a b m p q hx.1, tsum_zpow_prog_div_eq a b m p q hy.1]
  exact hbase ⟨pow_pos hx.1 p, pow_lt_pow_left₀ hx.2 hx.1.le hp_ne⟩
    ⟨pow_pos hy.1 p, pow_lt_pow_left₀ hy.2 hy.1.le hp_ne⟩ (pow_lt_pow_left₀ hxy hx.1.le hp_ne)

/-- Strict antitonicity of a general shifted `zpow` progression series ratio on `(0, T)` for
`m : ℕ`, `1 ≤ p`, and `q : ℤ` when the numerator and denominator partial sums converge on `(0, T)`,
`0 < b k` for `k ≥ m`, and `j ↦ a (m + j) / b (m + j)` is strictly decreasing. -/
theorem strictAntiOn_tsum_zpow_prog_div {a b : ℕ → ℝ} {m p : ℕ} {q : ℤ} {T : ℝ}
    (hp : 1 ≤ p)
    (hA : ∀ x ∈ Set.Ioo 0 T, ∃ S : ℝ, Filter.Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.range N, a (m + j) * x ^ ((p * (m + j) : ℤ) + q))
      Filter.atTop (nhds S))
    (hB : ∀ x ∈ Set.Ioo 0 T, ∃ S : ℝ, Filter.Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.range N, b (m + j) * x ^ ((p * (m + j) : ℤ) + q))
      Filter.atTop (nhds S))
    (hb_pos : ∀ k : ℕ, m ≤ k → 0 < b k) (hc : StrictAnti (fun j : ℕ ↦ a (m + j) / b (m + j))) :
    StrictAntiOn
      (fun x : ℝ ↦ (∑' j : ℕ, a (m + j) * x ^ ((p * (m + j) : ℤ) + q)) /
        (∑' j : ℕ, b (m + j) * x ^ ((p * (m + j) : ℤ) + q)))
      (Set.Ioo 0 T) := by
  have hneg := strictMonoOn_tsum_zpow_prog_div (a := fun k ↦ -a k) hp
    (fun x hx ↦ let ⟨S, hS⟩ := hA x hx
      ⟨-S, by simpa only [neg_mul, Finset.sum_neg_distrib] using hS.neg⟩)
    hB hb_pos (by simpa only [neg_div] using hc.neg)
  intro x hx y hy hxy
  have hlt := hneg hx hy hxy
  simp only [neg_mul, tsum_neg, neg_div, neg_lt_neg_iff] at hlt
  exact hlt

/-- Factoring out `x ^ q > 0` reduces a shifted monomial power series ratio at `x > 0` to the
ordinary power series ratio evaluated at `x ^ p`. -/
private lemma tsum_shifted_pow_div_eq (a b : ℕ → ℝ) (p q : ℕ) {x : ℝ} (hx : 0 < x) :
    (∑' k : ℕ, a k * x ^ (p * k + q)) / (∑' k : ℕ, b k * x ^ (p * k + q)) =
      (∑' k : ℕ, a k * (x ^ p) ^ k) / (∑' k : ℕ, b k * (x ^ p) ^ k) := by
  have hfac (d : ℕ → ℝ) :
      (∑' k : ℕ, d k * x ^ (p * k + q)) = (∑' k : ℕ, d k * (x ^ p) ^ k) * x ^ q := by
    have hterm : (fun k : ℕ ↦ d k * x ^ (p * k + q)) = fun k : ℕ ↦ (d k * (x ^ p) ^ k) * x ^ q :=
      funext fun k ↦ by rw [pow_add, pow_mul, mul_assoc]
    rw [hterm, tsum_mul_right]
  rw [hfac a, hfac b, mul_div_mul_right _ _ (pow_ne_zero q hx.ne')]

/-- Monotonicity of the shifted monomial power series ratio
`x ↦ (∑' k, a k * x ^ (p * k + q)) / (∑' k, b k * x ^ (p * k + q))` on `(0, T)` for `1 ≤ p` when
`0 < b k` and `k ↦ a k / b k` is monotone. -/
theorem monotoneOn_tsum_shifted_pow_div_of_monotone {a b : ℕ → ℝ} {p q : ℕ} {T : ℝ}
    (hp : 1 ≤ p) (ha : ∀ u : ℝ, |u| < T ^ p → Summable (fun k : ℕ ↦ a k * u ^ k))
    (hb : ∀ u : ℝ, |u| < T ^ p → Summable (fun k : ℕ ↦ b k * u ^ k))
    (hb_pos : ∀ k : ℕ, 0 < b k) (hc : Monotone (fun k : ℕ ↦ a k / b k)) :
    MonotoneOn
      (fun x : ℝ ↦ (∑' k : ℕ, a k * x ^ (p * k + q)) / (∑' k : ℕ, b k * x ^ (p * k + q)))
      (Set.Ioo 0 T) := by
  have hp_ne : p ≠ 0 := Nat.one_le_iff_ne_zero.mp hp
  have hbase := monotoneOn_tsum_pow_div_of_monotone ha hb hb_pos hc
  intro x hx y hy hxy
  dsimp only
  rw [tsum_shifted_pow_div_eq a b p q hx.1, tsum_shifted_pow_div_eq a b p q hy.1]
  exact hbase ⟨pow_pos hx.1 p, pow_lt_pow_left₀ hx.2 hx.1.le hp_ne⟩
    ⟨pow_pos hy.1 p, pow_lt_pow_left₀ hy.2 hy.1.le hp_ne⟩ (pow_le_pow_left₀ hx.1.le hxy p)

/-- Antitonicity of the shifted monomial power series ratio
`x ↦ (∑' k, a k * x ^ (p * k + q)) / (∑' k, b k * x ^ (p * k + q))` on `(0, T)` for `1 ≤ p` when
`0 < b k` and `k ↦ a k / b k` is antitone. -/
theorem antitoneOn_tsum_shifted_pow_div_of_antitone {a b : ℕ → ℝ} {p q : ℕ} {T : ℝ}
    (hp : 1 ≤ p) (ha : ∀ u : ℝ, |u| < T ^ p → Summable (fun k : ℕ ↦ a k * u ^ k))
    (hb : ∀ u : ℝ, |u| < T ^ p → Summable (fun k : ℕ ↦ b k * u ^ k))
    (hb_pos : ∀ k : ℕ, 0 < b k) (hc : Antitone (fun k : ℕ ↦ a k / b k)) :
    AntitoneOn
      (fun x : ℝ ↦ (∑' k : ℕ, a k * x ^ (p * k + q)) / (∑' k : ℕ, b k * x ^ (p * k + q)))
      (Set.Ioo 0 T) := by
  have hp_ne : p ≠ 0 := Nat.one_le_iff_ne_zero.mp hp
  have hbase := antitoneOn_tsum_pow_div_of_antitone ha hb hb_pos hc
  intro x hx y hy hxy
  dsimp only
  rw [tsum_shifted_pow_div_eq a b p q hx.1, tsum_shifted_pow_div_eq a b p q hy.1]
  exact hbase ⟨pow_pos hx.1 p, pow_lt_pow_left₀ hx.2 hx.1.le hp_ne⟩
    ⟨pow_pos hy.1 p, pow_lt_pow_left₀ hy.2 hy.1.le hp_ne⟩ (pow_le_pow_left₀ hx.1.le hxy p)

/-- Strict monotonicity of the shifted monomial power series ratio
`x ↦ (∑' k, a k * x ^ (p * k + q)) / (∑' k, b k * x ^ (p * k + q))` on `(0, T)` for `1 ≤ p` when
`0 < b k` and `k ↦ a k / b k` is strictly increasing. -/
theorem strictMonoOn_tsum_shifted_pow_div_of_strictMono {a b : ℕ → ℝ} {p q : ℕ} {T : ℝ}
    (hp : 1 ≤ p) (ha : ∀ u : ℝ, |u| < T ^ p → Summable (fun k : ℕ ↦ a k * u ^ k))
    (hb : ∀ u : ℝ, |u| < T ^ p → Summable (fun k : ℕ ↦ b k * u ^ k))
    (hb_pos : ∀ k : ℕ, 0 < b k) (hc : StrictMono (fun k : ℕ ↦ a k / b k)) :
    StrictMonoOn
      (fun x : ℝ ↦ (∑' k : ℕ, a k * x ^ (p * k + q)) / (∑' k : ℕ, b k * x ^ (p * k + q)))
      (Set.Ioo 0 T) := by
  have hp_ne : p ≠ 0 := Nat.one_le_iff_ne_zero.mp hp
  have hbase := strictMonoOn_tsum_pow_div_of_strictMono ha hb hb_pos hc
  intro x hx y hy hxy
  dsimp only
  rw [tsum_shifted_pow_div_eq a b p q hx.1, tsum_shifted_pow_div_eq a b p q hy.1]
  exact hbase ⟨pow_pos hx.1 p, pow_lt_pow_left₀ hx.2 hx.1.le hp_ne⟩
    ⟨pow_pos hy.1 p, pow_lt_pow_left₀ hy.2 hy.1.le hp_ne⟩ (pow_lt_pow_left₀ hxy hx.1.le hp_ne)

/-- Strict antitonicity of the shifted monomial power series ratio
`x ↦ (∑' k, a k * x ^ (p * k + q)) / (∑' k, b k * x ^ (p * k + q))` on `(0, T)` for `1 ≤ p` when
`0 < b k` and `k ↦ a k / b k` is strictly decreasing. -/
theorem strictAntiOn_tsum_shifted_pow_div_of_strictAnti {a b : ℕ → ℝ} {p q : ℕ} {T : ℝ}
    (hp : 1 ≤ p) (ha : ∀ u : ℝ, |u| < T ^ p → Summable (fun k : ℕ ↦ a k * u ^ k))
    (hb : ∀ u : ℝ, |u| < T ^ p → Summable (fun k : ℕ ↦ b k * u ^ k))
    (hb_pos : ∀ k : ℕ, 0 < b k) (hc : StrictAnti (fun k : ℕ ↦ a k / b k)) :
    StrictAntiOn
      (fun x : ℝ ↦ (∑' k : ℕ, a k * x ^ (p * k + q)) / (∑' k : ℕ, b k * x ^ (p * k + q)))
      (Set.Ioo 0 T) := by
  have hneg := strictMonoOn_tsum_shifted_pow_div_of_strictMono (a := fun k ↦ -a k) (q := q) hp
    (fun u hu ↦ by simpa only [neg_mul] using (ha u hu).neg) hb hb_pos
    (by simpa only [neg_div] using hc.neg)
  intro x hx y hy hxy
  have hlt := hneg hx hy hxy
  simp only [neg_mul, tsum_neg, neg_div, neg_lt_neg_iff] at hlt
  exact hlt

/-- **Sharpness of `∀ n, 0 < b n` in the Biernacki–Krzyż theorem**: there exist real power series
`∑ a_n x^n` and `∑ b_n x^n` summable on `(-1, 1)` such that `b_n ≠ 0` for all `n`, `b_k < 0` at a
single index `k` with `0 < b_n` for all `n ≠ k`, the coefficient ratio `n ↦ a_n / b_n` is strictly
increasing, and the denominator sum `∑' n, b_n * x^n` is strictly positive throughout `(0, 1)`, yet
`x ↦ (∑' n, a_n * x^n) / (∑' n, b_n * x^n)` is neither monotone nor antitone on `(0, 1)`. -/
theorem exists_not_monotoneOn_tsum_pow_div_of_neg_coeff :
    ∃ (a b : ℕ → ℝ) (k : ℕ),
      (∀ x : ℝ, |x| < 1 → Summable (fun n : ℕ ↦ a n * x ^ n)) ∧
      (∀ x : ℝ, |x| < 1 → Summable (fun n : ℕ ↦ b n * x ^ n)) ∧
      b k < 0 ∧ (∀ n : ℕ, n ≠ k → 0 < b n) ∧ (∀ n : ℕ, b n ≠ 0) ∧
      StrictMono (fun n : ℕ ↦ a n / b n) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < ∑' n : ℕ, b n * x ^ n) ∧
      ¬ MonotoneOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n)) (Set.Ioo 0 1) ∧
      ¬ AntitoneOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n))
        (Set.Ioo 0 1) := by
  let b : ℕ → ℝ := fun n ↦ if n = 1 then -1 else (1 / 2 : ℝ) ^ n
  let a : ℕ → ℝ := fun n ↦ b n * (3 / 2 : ℝ) ^ n
  have hb_neg : b 1 < 0 := by simp [b]
  have hb_pos_ne : ∀ n : ℕ, n ≠ 1 → 0 < b n := fun n hn ↦ by
    simp only [b, hn, ↓reduceIte]; positivity
  have hb_ne : ∀ n : ℕ, b n ≠ 0 := fun n ↦ by
    by_cases hn : n = 1
    · simp [b, hn]
    · exact (hb_pos_ne n hn).ne'
  have hc_mono : StrictMono (fun n : ℕ ↦ a n / b n) := by
    have hratio : (fun n : ℕ ↦ a n / b n) = fun n : ℕ ↦ (3 / 2 : ℝ) ^ n :=
      funext fun n ↦ mul_div_cancel_left₀ ((3 / 2 : ℝ) ^ n) (hb_ne n)
    rw [hratio]
    exact fun m n hmn ↦ pow_lt_pow_right₀ (by norm_num) hmn
  have hhasSum_b : ∀ x : ℝ, |x| < 1 →
      HasSum (fun n : ℕ ↦ b n * x ^ n) ((1 - 1 / 2 * x)⁻¹ - 3 / 2 * x) := by
    intro x hx
    have hgeom : HasSum (fun n : ℕ ↦ (1 / 2 * x) ^ n) (1 - 1 / 2 * x)⁻¹ :=
      hasSum_geometric_of_abs_lt_one (by rw [abs_mul]; norm_num; linarith)
    have hfun : (fun n : ℕ ↦ b n * x ^ n) =
        fun n : ℕ ↦ (1 / 2 * x) ^ n - if n = 1 then (3 / 2 : ℝ) * x else 0 := by
      ext n
      by_cases hn : n = 1
      · subst hn; simp [b]; ring
      · simp only [b, hn, ↓reduceIte, sub_zero, mul_pow]
    rw [hfun]
    exact hgeom.sub (hasSum_ite_eq 1 (3 / 2 * x))
  have hhasSum_a : ∀ x : ℝ, |x| < 1 →
      HasSum (fun n : ℕ ↦ a n * x ^ n) ((1 - 3 / 4 * x)⁻¹ - 9 / 4 * x) := by
    intro x hx
    have hgeom : HasSum (fun n : ℕ ↦ (3 / 4 * x) ^ n) (1 - 3 / 4 * x)⁻¹ :=
      hasSum_geometric_of_abs_lt_one (by rw [abs_mul]; norm_num; linarith)
    have hfun : (fun n : ℕ ↦ a n * x ^ n) =
        fun n : ℕ ↦ (3 / 4 * x) ^ n - if n = 1 then (9 / 4 : ℝ) * x else 0 := by
      ext n
      by_cases hn : n = 1
      · subst hn; simp [a, b]; ring
      · simp only [a, b, hn, ↓reduceIte, sub_zero]
        rw [← mul_pow, ← mul_pow]; congr 1; ring
    rw [hfun]
    exact hgeom.sub (hasSum_ite_eq 1 (9 / 4 * x))
  have hB_pos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < ∑' n : ℕ, b n * x ^ n := by
    rintro x ⟨hx0, hx1⟩
    rw [(hhasSum_b x (abs_lt.mpr ⟨by linarith, hx1⟩)).tsum_eq]
    have hden : 0 < 1 - 1 / 2 * x := by linarith
    rw [inv_eq_one_div, sub_pos, lt_div_iff₀ hden]
    nlinarith [sq_nonneg (x - 1)]
  have heval : ∀ x : ℝ, |x| < 1 →
      (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n) =
        ((1 - 3 / 4 * x)⁻¹ - 9 / 4 * x) / ((1 - 1 / 2 * x)⁻¹ - 3 / 2 * x) :=
    fun x hx ↦ by rw [(hhasSum_a x hx).tsum_eq, (hhasSum_b x hx).tsum_eq]
  have hnot_mono :
      ¬ MonotoneOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n))
        (Set.Ioo 0 1) := by
    intro hmono
    have hle := hmono (show (1 / 6 : ℝ) ∈ Set.Ioo 0 1 by norm_num)
      (show (1 / 3 : ℝ) ∈ Set.Ioo 0 1 by norm_num) (by norm_num)
    dsimp only at hle
    rw [heval (1 / 6) (by norm_num), heval (1 / 3) (by norm_num)] at hle; norm_num at hle
  have hnot_anti :
      ¬ AntitoneOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n))
        (Set.Ioo 0 1) := by
    intro hanti
    have hle := hanti (show (1 / 3 : ℝ) ∈ Set.Ioo 0 1 by norm_num)
      (show (4 / 5 : ℝ) ∈ Set.Ioo 0 1 by norm_num) (by norm_num)
    dsimp only at hle
    rw [heval (1 / 3) (by norm_num), heval (4 / 5) (by norm_num)] at hle; norm_num at hle
  exact ⟨a, b, 1, fun x hx ↦ (hhasSum_a x hx).summable, fun x hx ↦ (hhasSum_b x hx).summable,
    hb_neg, hb_pos_ne, hb_ne, hc_mono, hB_pos, hnot_mono, hnot_anti⟩

/-- Denominator sequence `b_0 = 4`, `b_1 = -2`, and `b_{n+2} = 2^{-(n+2)}` witnessing that a single
negative denominator coefficient destroys Biernacki–Krzyż monotonicity on `(0, 3 / 2)` even when
`b_n ≠ 0` for all `n` and `B(x) > 1` throughout `[0, 3 / 2)`. -/
@[expose] noncomputable def bkCounterexampleB : ℕ → ℝ
  | 0 => 4
  | 1 => -2
  | n + 2 => (2 : ℝ)⁻¹ ^ (n + 2)

@[simp, grind =] theorem bkCounterexampleB_zero : bkCounterexampleB 0 = 4 := rfl

@[simp, grind =] theorem bkCounterexampleB_one : bkCounterexampleB 1 = -2 := rfl

@[simp, grind =]
theorem bkCounterexampleB_add_two (n : ℕ) : bkCounterexampleB (n + 2) = (2 : ℝ)⁻¹ ^ (n + 2) := rfl

/-- Explicit piecewise formula for `PaperLib.Real.bkCounterexampleB`. -/
theorem bkCounterexampleB_def (n : ℕ) :
    bkCounterexampleB n = if n = 0 then 4 else if n = 1 then -2 else (2 : ℝ)⁻¹ ^ n := by
  rcases n with _ | _ | k <;> rfl

/-- Numerator sequence `a_n = n * b_n` paired with `PaperLib.Real.bkCounterexampleB`, having
strictly increasing coefficient ratio `a_n / b_n = n`. -/
@[expose] noncomputable def bkCounterexampleA (n : ℕ) : ℝ := (n : ℝ) * bkCounterexampleB n

/-- Defining formula for `PaperLib.Real.bkCounterexampleA`. -/
theorem bkCounterexampleA_def (n : ℕ) : bkCounterexampleA n = (n : ℝ) * bkCounterexampleB n := rfl

@[simp, grind =]
theorem bkCounterexampleA_zero : bkCounterexampleA 0 = 0 := by simp [bkCounterexampleA]

/-- Explicit `(0, 3 / 2)` sharpness properties of `PaperLib.Real.bkCounterexampleA` and
`PaperLib.Real.bkCounterexampleB`: every `bkCounterexampleB n` is nonzero, both power series are
summable for `|x| < 2`, the denominator series satisfies `1 < B(x)` on `[0, 3 / 2)`, and the
coefficient ratio `n ↦ bkCounterexampleA n / bkCounterexampleB n` is strictly increasing, yet
`x ↦ A(x) / B(x)` is neither monotone nor antitone on `(0, 3 / 2)`. -/
theorem bkCounterexample_properties :
    (∀ n : ℕ, bkCounterexampleB n ≠ 0) ∧
    (∀ x : ℝ, |x| < 2 → Summable (fun n : ℕ ↦ bkCounterexampleA n * x ^ n) ∧
      Summable (fun n : ℕ ↦ bkCounterexampleB n * x ^ n)) ∧
    (∀ x ∈ Set.Ico (0 : ℝ) (3 / 2), 1 < ∑' n : ℕ, bkCounterexampleB n * x ^ n) ∧
    StrictMono (fun n : ℕ ↦ bkCounterexampleA n / bkCounterexampleB n) ∧
    ¬ MonotoneOn (fun x : ℝ ↦
        (∑' n : ℕ, bkCounterexampleA n * x ^ n) / (∑' n : ℕ, bkCounterexampleB n * x ^ n))
      (Set.Ioo 0 (3 / 2)) ∧
    ¬ AntitoneOn (fun x : ℝ ↦
        (∑' n : ℕ, bkCounterexampleA n * x ^ n) / (∑' n : ℕ, bkCounterexampleB n * x ^ n))
      (Set.Ioo 0 (3 / 2)) := by
  have hb_ne : ∀ n : ℕ, bkCounterexampleB n ≠ 0 := by
    rintro (_ | _ | k) <;> [norm_num; norm_num; (simp only [bkCounterexampleB_add_two]; positivity)]
  have hhasSum : ∀ x : ℝ, |x| < 2 →
      HasSum (fun n : ℕ ↦ bkCounterexampleA n * x ^ n)
        (-2 * x + x ^ 2 * (4 - x) / (2 * (2 - x) ^ 2)) ∧
      HasSum (fun n : ℕ ↦ bkCounterexampleB n * x ^ n) (4 - 2 * x + x ^ 2 / (2 * (2 - x))) := by
    intro x hx
    have hu : ‖(2 : ℝ)⁻¹ * x‖ < 1 := by rw [Real.norm_eq_abs, abs_mul]; norm_num; linarith
    have h2x : 2 - x ≠ 0 := by linarith [(abs_lt.mp hx).2]
    have : 1 - (2 : ℝ)⁻¹ * x ≠ 0 := by linarith [(abs_lt.mp hx).2]
    constructor
    · have hraw := (hasSum_coe_mul_geometric_of_norm_lt_one hu).sub
        (hasSum_ite_eq 1 ((5 / 2 : ℝ) * x))
      have hfun : (fun n : ℕ ↦ bkCounterexampleA n * x ^ n) =
          fun n : ℕ ↦ (n : ℝ) * ((2 : ℝ)⁻¹ * x) ^ n - if n = 1 then (5 / 2 : ℝ) * x else 0 := by
        ext (_ | _ | k)
        · simp
        · simp [bkCounterexampleA_def]; ring
        · simp [bkCounterexampleA_def, mul_pow, mul_assoc]
      have hval : ((2 : ℝ)⁻¹ * x) / (1 - (2 : ℝ)⁻¹ * x) ^ 2 - (5 / 2 : ℝ) * x =
          -2 * x + x ^ 2 * (4 - x) / (2 * (2 - x) ^ 2) := by field_simp; ring
      rwa [hfun, ← hval]
    · have hraw := ((hasSum_geometric_of_norm_lt_one hu).add
        (hasSum_ite_eq 0 (3 : ℝ))).sub (hasSum_ite_eq 1 ((5 / 2 : ℝ) * x))
      have hfun : (fun n : ℕ ↦ bkCounterexampleB n * x ^ n) =
          fun n : ℕ ↦ ((2 : ℝ)⁻¹ * x) ^ n + (if n = 0 then (3 : ℝ) else 0) -
            if n = 1 then (5 / 2 : ℝ) * x else 0 := by
        ext (_ | _ | k)
        · simp; norm_num
        · simp; ring
        · simp [mul_pow]
      have hval : (1 - (2 : ℝ)⁻¹ * x)⁻¹ + 3 - (5 / 2 : ℝ) * x =
          4 - 2 * x + x ^ 2 / (2 * (2 - x)) := by field_simp; ring
      rwa [hfun, ← hval]
  have hB_gt_one : ∀ x ∈ Set.Ico (0 : ℝ) (3 / 2), 1 < ∑' n : ℕ, bkCounterexampleB n * x ^ n := by
    rintro x ⟨hx0, hx32⟩
    rw [((hhasSum x (abs_lt.mpr ⟨by linarith, by linarith⟩)).2).tsum_eq]
    have hnonneg : 0 ≤ x ^ 2 / (2 * (2 - x)) := div_nonneg (sq_nonneg x) (by linarith)
    linarith
  have hc_mono : StrictMono (fun n : ℕ ↦ bkCounterexampleA n / bkCounterexampleB n) := by
    have hratio : (fun n : ℕ ↦ bkCounterexampleA n / bkCounterexampleB n) = fun n : ℕ ↦ (n : ℝ) :=
      funext fun n ↦ mul_div_cancel_right₀ (n : ℝ) (hb_ne n)
    rw [hratio]
    exact Nat.strictMono_cast
  have heval : ∀ x : ℝ, |x| < 2 →
      (∑' n : ℕ, bkCounterexampleA n * x ^ n) / (∑' n : ℕ, bkCounterexampleB n * x ^ n) =
        (-2 * x + x ^ 2 * (4 - x) / (2 * (2 - x) ^ 2)) / (4 - 2 * x + x ^ 2 / (2 * (2 - x))) :=
    fun x hx ↦ by rw [(hhasSum x hx).1.tsum_eq, (hhasSum x hx).2.tsum_eq]
  have hnot_mono : ¬ MonotoneOn (fun x : ℝ ↦
      (∑' n : ℕ, bkCounterexampleA n * x ^ n) / (∑' n : ℕ, bkCounterexampleB n * x ^ n))
      (Set.Ioo 0 (3 / 2)) := by
    intro hmono
    have hle := hmono (show (1 / 3 : ℝ) ∈ Set.Ioo 0 (3 / 2) by norm_num)
      (show (2 / 3 : ℝ) ∈ Set.Ioo 0 (3 / 2) by norm_num) (by norm_num)
    dsimp only at hle
    rw [heval (1 / 3) (by norm_num), heval (2 / 3) (by norm_num)] at hle; norm_num at hle
  have hnot_anti : ¬ AntitoneOn (fun x : ℝ ↦
      (∑' n : ℕ, bkCounterexampleA n * x ^ n) / (∑' n : ℕ, bkCounterexampleB n * x ^ n))
      (Set.Ioo 0 (3 / 2)) := by
    intro hanti
    have hle := hanti (show (2 / 3 : ℝ) ∈ Set.Ioo 0 (3 / 2) by norm_num)
      (show (1 : ℝ) ∈ Set.Ioo 0 (3 / 2) by norm_num) (by norm_num)
    dsimp only at hle
    rw [heval (2 / 3) (by norm_num), heval 1 (by norm_num)] at hle; norm_num at hle
  exact ⟨hb_ne, fun x hx ↦ ⟨(hhasSum x hx).1.summable, (hhasSum x hx).2.summable⟩,
    hB_gt_one, hc_mono, hnot_mono, hnot_anti⟩

end ShiftedAndSharpness

/-! ### Two-sided endpoint sandwich bounds for power series quotients -/

section EndpointBounds

/-- **Two-sided endpoint sandwich bounds (strictly increasing case)**: if the partial sums of
`∑ a_n z^n` and `∑ b_n z^n` converge for `|z| < T`, `0 < b_n` for all `n`, `n ↦ a_n / b_n` is
strictly increasing, and `(∑' n, a_n * x^n) / (∑' n, b_n * x^n) → L` as `x → T⁻`, then for every
`x ∈ (0, T)` we have `a 0 / b 0 < (∑' n, a_n * x^n) / (∑' n, b_n * x^n) < L`. -/
theorem tsum_pow_div_bounds_of_strictMono {a b : ℕ → ℝ} {T L : ℝ}
    (hA : ∀ z : ℝ, |z| < T → ∃ S : ℝ,
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n * z ^ n) Filter.atTop (nhds S))
    (hB : ∀ z : ℝ, |z| < T → ∃ S : ℝ,
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, b n * z ^ n) Filter.atTop (nhds S))
    (hb_pos : ∀ n : ℕ, 0 < b n) (hc : StrictMono (fun n : ℕ ↦ a n / b n))
    (hL : Filter.Tendsto (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n))
      (nhdsWithin T (Set.Iio T)) (nhds L)) {x : ℝ} (hx : x ∈ Set.Ioo 0 T) :
    a 0 / b 0 < (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n) ∧
      (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n) < L := by
  have hmono := strictMonoOn_Ico_tsum_pow_div_of_tendsto_sum_range hA hB hb_pos hc
  have hzero (d : ℕ → ℝ) : (∑' n : ℕ, d n * (0 : ℝ) ^ n) = d 0 := by
    rw [tsum_eq_single 0 fun n hn ↦ by simp [hn], pow_zero, mul_one]
  have hlow : a 0 / b 0 < (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n) := by
    simpa only [hzero] using hmono ⟨le_rfl, hx.1.trans hx.2⟩ (Set.Ioo_subset_Ico_self hx) hx.1
  set y : ℝ := (x + T) / 2 with hy_def
  have hxy : x < y := by linarith [hx.2, hy_def]
  have hyT : y < T := by linarith [hx.2, hy_def]
  have hy_mem : y ∈ Set.Ico 0 T := ⟨by linarith [hx.1, hx.2, hy_def], hyT⟩
  have hlt_y := hmono (Set.Ioo_subset_Ico_self hx) hy_mem hxy
  have hle_L : (∑' n : ℕ, a n * y ^ n) / (∑' n : ℕ, b n * y ^ n) ≤ L :=
    ge_of_tendsto hL (Filter.eventually_of_mem (Ioo_mem_nhdsLT hyT) fun w hw ↦
      (hmono hy_mem ⟨hy_mem.1.trans hw.1.le, hw.2⟩ hw.1).le)
  exact ⟨hlow, hlt_y.trans_le hle_L⟩

/-- **Two-sided endpoint sandwich bounds (strictly decreasing case)**: if the partial sums of
`∑ a_n z^n` and `∑ b_n z^n` converge for `|z| < T`, `0 < b_n` for all `n`, `n ↦ a_n / b_n` is
strictly decreasing, and `(∑' n, a_n * x^n) / (∑' n, b_n * x^n) → L` as `x → T⁻`, then for every
`x ∈ (0, T)` we have `L < (∑' n, a_n * x^n) / (∑' n, b_n * x^n) < a 0 / b 0`. -/
theorem tsum_pow_div_bounds_of_strictAnti {a b : ℕ → ℝ} {T L : ℝ}
    (hA : ∀ z : ℝ, |z| < T → ∃ S : ℝ,
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n * z ^ n) Filter.atTop (nhds S))
    (hB : ∀ z : ℝ, |z| < T → ∃ S : ℝ,
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, b n * z ^ n) Filter.atTop (nhds S))
    (hb_pos : ∀ n : ℕ, 0 < b n) (hc : StrictAnti (fun n : ℕ ↦ a n / b n))
    (hL : Filter.Tendsto (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n))
      (nhdsWithin T (Set.Iio T)) (nhds L)) {x : ℝ} (hx : x ∈ Set.Ioo 0 T) :
    L < (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n) ∧
      (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n) < a 0 / b 0 := by
  have hneg := tsum_pow_div_bounds_of_strictMono (a := fun n ↦ -a n) (L := -L)
    (fun z hz ↦ let ⟨S, hS⟩ := hA z hz
      ⟨-S, by simpa only [neg_mul, Finset.sum_neg_distrib] using hS.neg⟩)
    hB hb_pos (by simpa only [neg_div] using hc.neg)
    (by simpa only [neg_mul, tsum_neg, neg_div] using hL.neg) hx
  simp only [neg_mul, tsum_neg, neg_div, neg_lt_neg_iff] at hneg
  exact hneg.symm

end EndpointBounds

end PaperLib.Real

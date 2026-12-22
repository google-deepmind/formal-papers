/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Harmonic.Defs
public import PaperLib.NumberTheory.MultipleZeta.PolylogIdentities

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Harmonic-Polylogarithm Generating Series and Lewin's Trilogarithm Identity

This module establishes generating-function identities connecting the harmonic numbers
`harmonic : ℕ → ℚ` to real logarithms, dilogarithms, and trilogarithms (`MultipleZeta.polylog`),
all proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
* the real-part Riemann zeta bridge $\mathrm{Li}_k(1) = \mathrm{Re}\,\zeta(k)$ for $k \ge 2$;
* the ordinary generating series $\sum_{n=0}^\infty H_n x^n = -\frac{\log(1 - x)}{1 - x}$ and the
  logarithmic generating series $\sum_{n=0}^\infty \frac{H_n x^{n+1}}{n + 1} =
  \frac{(\log(1 - x))^2}{2}$ on $(-1, 1)$;
* Lewin's quadratic harmonic-trilogarithm generating series
  $\sum_{n=0}^\infty \frac{H_n x^{n+1}}{(n + 1)^2} = \frac{1}{2}\log x\,(\log(1 - x))^2 +
  \log(1 - x)\,\mathrm{Li}_2(1 - x) - \mathrm{Li}_3(1 - x) + \mathrm{Li}_3(1)$ on $(0, 1)$.

## Main results

- `MultipleZeta.polylog_one_eq_re_riemannZeta`: real-part identification
  $\mathrm{Li}_k(1) = \mathrm{Re}\,\zeta(k)$ for $k \ge 2$.
- `MultipleZeta.hasSum_harmonic_mul_pow`, `MultipleZeta.tsum_harmonic_mul_pow`: ordinary generating
  series of harmonic numbers on $|x| < 1$.
- `MultipleZeta.hasSum_harmonic_mul_pow_div_succ`, `MultipleZeta.tsum_harmonic_mul_pow_div_succ`:
  logarithmic harmonic generating series on $|x| < 1$.
- `MultipleZeta.hasSum_harmonic_mul_pow_div_succ_sq`,
  `MultipleZeta.tsum_harmonic_mul_pow_div_succ_sq`: Lewin's quadratic harmonic-trilogarithm
  generating series on $(0, 1)$.

## References

- L. Lewin, *Polylogarithms and Associated Functions*, North-Holland, New York, 1981,
  p. 303, eq. (12).
- E. Remiddi and J. A. M. Vermaseren, *Harmonic Polylogarithms*, Internat. J. Modern Phys. A 15
  (2000), no. 5, 725–754, `doi:10.1142/s0217751x00000367`.
- K. S. Kölbig, *Nielsen's Generalized Polylogarithms*, SIAM J. Math. Anal. 17 (1986), no. 5,
  1232–1258, `doi:10.1137/0517086`.
- H. M. Srivastava and J. Choi, *Series Associated with the Zeta and Related Functions*, Springer
  Netherlands, 2001, `doi:10.1007/978-94-015-9672-5`.
- J. Zhao, *Multiple Zeta Functions, Multiple Polylogarithms and Their Special Values*, World
  Scientific, 2015, `doi:10.1142/9634`.
* Kunle Adegoke, Robert Frontczak, Taras Goy, *Series and sums involving the floor function*,
  arXiv:2303.15478 (2023) (source licensed under CC BY 4.0).

## Tags

harmonic numbers, polylogarithm, generating series, trilogarithm, Lewin identity
-/

public section

namespace MultipleZeta

open Filter Set
open scoped Topology

/-- For every integer $k \ge 2$, the real polylogarithm value $\mathrm{Li}_k(1)$ equals the real
part of the Riemann zeta value $\zeta(k)$. -/
theorem polylog_one_eq_re_riemannZeta {k : ℕ} (hk : 2 ≤ k) :
    polylog k 1 = (riemannZeta (k : ℂ)).re := by
  rw [← polylog_one_eq_riemannZeta hk, Complex.ofReal_re]

section Helpers

private lemma harmonic_cast_nonneg (n : ℕ) : 0 ≤ (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    have hm : 0 ≤ ((m + 1 : ℕ) : ℝ)⁻¹ := by positivity
    linarith

private lemma harmonic_cast_le_nat (n : ℕ) : (harmonic n : ℝ) ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hinv : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
    push_cast at hinv ⊢
    linarith

private lemma norm_harmonic_mul_pow_div_succ_pow_le {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (z : ℝ) :
    ‖(harmonic n : ℝ) * z ^ (n + 1) / ((n + 1 : ℝ) ^ k)‖ ≤ |z| ^ (n + 1) := by
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpow_pos : (0 : ℝ) < (n + 1 : ℝ) ^ k := by positivity
  have hle : (harmonic n : ℝ) ≤ (n + 1 : ℝ) ^ k :=
    (harmonic_cast_le_nat n).trans
      ((by linarith : (n : ℝ) ≤ n + 1).trans (le_self_pow₀ hn1 (by omega)))
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_nonneg (harmonic_cast_nonneg n),
    abs_of_pos hpow_pos]
  calc
    (harmonic n : ℝ) * |z| ^ (n + 1) / ((n + 1 : ℝ) ^ k)
        ≤ (n + 1 : ℝ) ^ k * |z| ^ (n + 1) / ((n + 1 : ℝ) ^ k) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle (pow_nonneg (abs_nonneg z) _)) hpow_pos.le
    _ = |z| ^ (n + 1) := mul_div_cancel_left₀ _ hpow_pos.ne'

private lemma summable_harmonic_mul_pow_div_succ_pow {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ (harmonic n : ℝ) * x ^ (n + 1) / ((n + 1 : ℝ) ^ k)) := by
  have hgeom : Summable (fun n : ℕ ↦ |x| ^ (n + 1)) :=
    (summable_geometric_of_lt_one (abs_nonneg x) hx).comp_injective (add_left_injective 1)
  exact Summable.of_norm_bounded hgeom fun n ↦ norm_harmonic_mul_pow_div_succ_pow_le hk n x

private lemma summable_harmonic_mul_pow {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ (harmonic n : ℝ) * x ^ n) := by
  have hmaj : Summable (fun n : ℕ ↦ (n : ℝ) ^ 1 * |x| ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 1
      (by simpa only [Real.norm_eq_abs, abs_abs] using hx)
  refine Summable.of_norm_bounded hmaj fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (harmonic_cast_nonneg n), pow_one]
  exact mul_le_mul_of_nonneg_right (harmonic_cast_le_nat n) (pow_nonneg (abs_nonneg x) n)

private lemma tendsto_log_one_sub_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ Real.log (1 - t)) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun t : ℝ ↦ Real.log (1 - t)) 0 :=
    ((continuous_const.sub continuous_id).continuousAt).log (by norm_num)
  rw [ContinuousAt, sub_zero, Real.log_one] at hc
  exact hc.mono_left nhdsWithin_le_nhds

private lemma tendsto_log_mul_log_one_sub_sq_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ Real.log t * (Real.log (1 - t)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hmul : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
    have h := Real.continuous_mul_log.continuousAt (x := 0)
    rw [ContinuousAt, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hslope : Tendsto (fun t : ℝ ↦ Real.log (1 - t) / t) (𝓝[>] 0) (𝓝 (-1)) := by
    have hderiv : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1) 0 := by
      have h := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).log (by norm_num)
      exact h.congr_deriv (by norm_num)
    have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
    exact hs.congr fun _ ↦ by simp [div_eq_inv_mul]
  have hprod : Tendsto (fun t : ℝ ↦
      (t * Real.log t) * (Real.log (1 - t) / t) * Real.log (1 - t))
      (𝓝[>] 0) (𝓝 (0 * (-1) * 0)) :=
    (hmul.mul hslope).mul tendsto_log_one_sub_nhdsGT_zero
  rw [zero_mul, zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ne_of_gt ht
  field_simp [ht0]

private lemma tendsto_polylog_one_sub_nhdsGT_zero {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun t : ℝ ↦ polylog k (1 - t)) (𝓝[>] 0) (𝓝 (polylog k 1)) := by
  have h1 : ContinuousWithinAt (polylog k) (Icc (-1) 1) 1 :=
    continuousOn_polylog_of_two_le hk 1 ⟨by norm_num, le_rfl⟩
  have hmap : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[>] 0) (𝓝[Icc (-1) 1] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : ContinuousAt (fun t : ℝ ↦ 1 - t) 0 :=
        (continuous_const.sub continuous_id).continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact h1.tendsto.comp hmap

end Helpers

section GeneratingSeries

/-- Ordinary generating series of the harmonic numbers: for every $x \in \mathbb{R}$ with
$|x| < 1$, $\sum_{n=0}^\infty H_n x^n = -\frac{\log(1 - x)}{1 - x}$. -/
theorem hasSum_harmonic_mul_pow {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (harmonic n : ℝ) * x ^ n) (-Real.log (1 - x) / (1 - x)) := by
  set S : ℝ := ∑' n : ℕ, (harmonic n : ℝ) * x ^ n
  have hs : HasSum (fun n : ℕ ↦ (harmonic n : ℝ) * x ^ n) S :=
    (summable_harmonic_mul_pow hx).hasSum
  have hshift : HasSum (fun n : ℕ ↦ (harmonic (n + 1) : ℝ) * x ^ (n + 1)) S := by
    have h := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (harmonic n : ℝ) * x ^ n) 1).mpr hs
    simpa only [Finset.sum_range_one, harmonic_zero, Rat.cast_zero, zero_mul, sub_zero] using h
  have hmul : HasSum (fun n : ℕ ↦ (harmonic n : ℝ) * x ^ (n + 1)) (S * x) := by
    refine (hs.mul_right x).congr_fun fun n ↦ ?_
    rw [pow_succ, mul_assoc]
  have hdiff : HasSum (fun n : ℕ ↦ x ^ (n + 1) / (n + 1 : ℝ)) (S - S * x) := by
    refine (hshift.sub hmul).congr_fun fun n ↦ ?_
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, Nat.cast_one]
    ring
  have hlog : S - S * x = -Real.log (1 - x) :=
    hdiff.unique (Real.hasSum_pow_div_log_of_abs_lt_one hx)
  have h1x : 1 - x ≠ 0 := by linarith [(abs_lt.mp hx).2]
  have hS : S = -Real.log (1 - x) / (1 - x) := by
    rw [eq_div_iff h1x]
    linarith
  rwa [hS] at hs

/-- Infinite-sum form of the ordinary harmonic generating series: for every $x \in \mathbb{R}$ with
$|x| < 1$, $\sum_{n=0}^\infty H_n x^n = -\frac{\log(1 - x)}{1 - x}$. -/
theorem tsum_harmonic_mul_pow {x : ℝ} (hx : |x| < 1) :
    ∑' n : ℕ, (harmonic n : ℝ) * x ^ n = -Real.log (1 - x) / (1 - x) :=
  (hasSum_harmonic_mul_pow hx).tsum_eq

private lemma hasDerivAt_tsum_harmonic_mul_pow_div_succ {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun z : ℝ ↦ ∑' n : ℕ, (harmonic n : ℝ) * z ^ (n + 1) / (n + 1 : ℝ))
      (∑' n : ℕ, (harmonic n : ℝ) * t ^ n) t := by
  set r : ℝ := (|t| + 1) / 2 with hr
  have hr0 : 0 < r := by linarith [abs_nonneg t]
  have hr1 : r < 1 := by linarith [abs_lt.mpr ht]
  have htr : |t| < r := by linarith [abs_lt.mpr ht]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n z ↦ (harmonic n : ℝ) * z ^ (n + 1) / (n + 1 : ℝ))
    (g' := fun n z ↦ (harmonic n : ℝ) * z ^ n)
    (u := fun n : ℕ ↦ (n : ℝ) ^ 1 * r ^ n)
    (summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_eq_abs, abs_of_pos hr0]))
    isOpen_Ioo isPreconnected_Ioo
    (fun n y _ ↦ ?_) (fun n y hy ↦ ?_) ⟨by linarith, hr0⟩ ?_ (abs_lt.mp htr)
  · have h1 : HasDerivAt (fun z : ℝ ↦ (harmonic n : ℝ) * z ^ (n + 1) / (n + 1 : ℝ))
        (((harmonic n : ℝ) * (((n + 1 : ℕ) : ℝ) * y ^ n)) / (n + 1 : ℝ)) y :=
      ((hasDerivAt_pow (n + 1) y).const_mul (harmonic n : ℝ)).div_const _
    refine h1.congr_deriv ?_
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hn]
  · have hyr : |y| < r := abs_lt.mpr hy
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (harmonic_cast_nonneg n), pow_one]
    calc
      (harmonic n : ℝ) * |y| ^ n ≤ (n : ℝ) * |y| ^ n :=
        mul_le_mul_of_nonneg_right (harmonic_cast_le_nat n) (pow_nonneg (abs_nonneg y) n)
      _ ≤ (n : ℝ) * r ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hyr.le n) (Nat.cast_nonneg n)
  · simp only [pow_succ, mul_zero, zero_div]
    exact summable_zero

/-- Logarithmic harmonic generating series: for every $x \in \mathbb{R}$ with $|x| < 1$,
$\sum_{n=0}^\infty \frac{H_n x^{n+1}}{n + 1} = \frac{(\log(1 - x))^2}{2}$. -/
theorem hasSum_harmonic_mul_pow_div_succ {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (harmonic n : ℝ) * x ^ (n + 1) / (n + 1 : ℝ))
      ((Real.log (1 - x)) ^ 2 / 2) := by
  let G : ℝ → ℝ := fun z ↦
    (∑' n : ℕ, (harmonic n : ℝ) * z ^ (n + 1) / (n + 1 : ℝ)) - (Real.log (1 - z)) ^ 2 / 2
  have hG_deriv : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt G 0 t := by
    intro t ht
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have hderiv_log : HasDerivAt (fun z : ℝ ↦ (Real.log (1 - z)) ^ 2 / 2)
        ((2 * (Real.log (1 - t)) ^ (2 - 1) * (-1 / (1 - t))) / 2) t :=
      ((((hasDerivAt_id t).const_sub 1).log h1t).pow 2).div_const 2
    refine ((hasDerivAt_tsum_harmonic_mul_pow_div_succ ht).sub hderiv_log).congr_deriv ?_
    rw [(hasSum_harmonic_mul_pow (abs_lt.mpr ht)).tsum_eq]
    field_simp [h1t]
    ring
  have hGx : G x = G 0 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu ↦ (hG_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hG_deriv u hu).deriv) (abs_lt.mp hx) ⟨by norm_num, by norm_num⟩
  have hG0 : G 0 = 0 := by simp [G]
  have htsum : ∑' n : ℕ, (harmonic n : ℝ) * x ^ (n + 1) / (n + 1 : ℝ) =
      (Real.log (1 - x)) ^ 2 / 2 := by
    rw [hG0] at hGx
    dsimp only [G] at hGx
    linarith
  rw [← htsum]
  simpa only [pow_one] using summable_harmonic_mul_pow_div_succ_pow le_rfl hx |>.hasSum

/-- Infinite-sum form of the logarithmic harmonic generating series: for every $x \in \mathbb{R}$
with $|x| < 1$, $\sum_{n=0}^\infty \frac{H_n x^{n+1}}{n + 1} = \frac{(\log(1 - x))^2}{2}$. -/
theorem tsum_harmonic_mul_pow_div_succ {x : ℝ} (hx : |x| < 1) :
    ∑' n : ℕ, (harmonic n : ℝ) * x ^ (n + 1) / (n + 1 : ℝ) = (Real.log (1 - x)) ^ 2 / 2 :=
  (hasSum_harmonic_mul_pow_div_succ hx).tsum_eq

end GeneratingSeries

section LewinIdentity

private noncomputable def lewinRhs (z : ℝ) : ℝ :=
  (1 / 2) * Real.log z * (Real.log (1 - z)) ^ 2 +
    Real.log (1 - z) * polylog 2 (1 - z) - polylog 3 (1 - z) + polylog 3 1

private lemma hasDerivAt_tsum_harmonic_mul_pow_div_succ_sq {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun z : ℝ ↦ ∑' n : ℕ, (harmonic n : ℝ) * z ^ (n + 1) / ((n + 1 : ℝ) ^ 2))
      ((Real.log (1 - t)) ^ 2 / (2 * t)) t := by
  have ht0 : t ≠ 0 := ne_of_gt ht.1
  have ht_abs : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
  set r : ℝ := (|t| + 1) / 2 with hr
  have hr0 : 0 < r := by linarith [abs_nonneg t]
  have hr1 : r < 1 := by linarith
  have htr : |t| < r := by linarith
  have hderiv :
      HasDerivAt (fun z : ℝ ↦ ∑' n : ℕ, (harmonic n : ℝ) * z ^ (n + 1) / ((n + 1 : ℝ) ^ 2))
        (∑' n : ℕ, (harmonic n : ℝ) * t ^ n / (n + 1 : ℝ)) t := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun n z ↦ (harmonic n : ℝ) * z ^ (n + 1) / ((n + 1 : ℝ) ^ 2))
      (g' := fun n z ↦ (harmonic n : ℝ) * z ^ n / (n + 1 : ℝ))
      (u := fun n : ℕ ↦ r ^ n)
      (summable_geometric_of_lt_one hr0.le hr1) isOpen_Ioo isPreconnected_Ioo
      (fun n y _ ↦ ?_) (fun n y hy ↦ ?_) ⟨by linarith, hr0⟩ ?_ (abs_lt.mp htr)
    · have h1 : HasDerivAt (fun z : ℝ ↦ (harmonic n : ℝ) * z ^ (n + 1) / ((n + 1 : ℝ) ^ 2))
          (((harmonic n : ℝ) * (((n + 1 : ℕ) : ℝ) * y ^ n)) / ((n + 1 : ℝ) ^ 2)) y :=
        ((hasDerivAt_pow (n + 1) y).const_mul (harmonic n : ℝ)).div_const _
      refine h1.congr_deriv ?_
      have hn : (n + 1 : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hn]
    · have hyr : |y| < r := abs_lt.mpr hy
      have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hle : (harmonic n : ℝ) ≤ (n + 1 : ℝ) :=
        (harmonic_cast_le_nat n).trans (by linarith)
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_nonneg (harmonic_cast_nonneg n),
        abs_of_pos hn1]
      calc
        (harmonic n : ℝ) * |y| ^ n / (n + 1 : ℝ) ≤ (n + 1 : ℝ) * |y| ^ n / (n + 1 : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hle (pow_nonneg (abs_nonneg y) n)) hn1.le
        _ = |y| ^ n := mul_div_cancel_left₀ _ hn1.ne'
        _ ≤ r ^ n := pow_le_pow_left₀ (abs_nonneg y) hyr.le n
    · simp only [pow_succ, mul_zero, zero_div]
      exact summable_zero
  have htsum : ∑' n : ℕ, (harmonic n : ℝ) * t ^ n / (n + 1 : ℝ) =
      (Real.log (1 - t)) ^ 2 / (2 * t) := by
    have hdiv : HasSum (fun n : ℕ ↦ ((harmonic n : ℝ) * t ^ (n + 1) / (n + 1 : ℝ)) / t)
        (((Real.log (1 - t)) ^ 2 / 2) / t) :=
      (hasSum_harmonic_mul_pow_div_succ ht_abs).div_const t
    have hcongr : (fun n : ℕ ↦ ((harmonic n : ℝ) * t ^ (n + 1) / (n + 1 : ℝ)) / t) =
        fun n : ℕ ↦ (harmonic n : ℝ) * t ^ n / (n + 1 : ℝ) := by
      funext n
      rw [pow_succ, ← mul_assoc, div_div, mul_comm (n + 1 : ℝ) t, ← div_div,
        mul_div_cancel_right₀ _ ht0]
    rw [hcongr, div_div] at hdiv
    exact hdiv.tsum_eq
  rwa [htsum] at hderiv

private lemma hasDerivAt_lewinRhs {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt lewinRhs ((Real.log (1 - t)) ^ 2 / (2 * t)) t := by
  have ht0 : t ≠ 0 := ne_of_gt ht.1
  have h1t0 : 1 - t ≠ 0 := ne_of_gt (by linarith [ht.2])
  have h1t_abs : |1 - t| < 1 := abs_lt.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := (hasDerivAt_id t).const_sub 1
  have hl1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
  have hl2 : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) (-1 / (1 - t)) t := hsub.log h1t0
  have hd_li2 : HasDerivAt (fun u : ℝ ↦ polylog 2 (1 - u))
      ((-Real.log (1 - (1 - t)) / (1 - t)) * (-1)) t :=
    HasDerivAt.comp t (hasDerivAt_polylog_two h1t0 h1t_abs) hsub
  have hd_li3 : HasDerivAt (fun u : ℝ ↦ polylog 3 (1 - u))
      ((polylog 2 (1 - t) / (1 - t)) * (-1)) t :=
    HasDerivAt.comp t (hasDerivAt_polylog_three h1t0 h1t_abs) hsub
  have hR1 : HasDerivAt (fun u : ℝ ↦ (1 / 2) * Real.log u * (Real.log (1 - u)) ^ 2)
      (((1 / 2) * t⁻¹) * (Real.log (1 - t)) ^ 2 +
        ((1 / 2) * Real.log t) * (2 * (Real.log (1 - t)) ^ (2 - 1) * (-1 / (1 - t)))) t :=
    (hl1.const_mul (1 / 2)).mul (hl2.pow 2)
  have hR2 : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u) * polylog 2 (1 - u))
      ((-1 / (1 - t)) * polylog 2 (1 - t) +
        Real.log (1 - t) * ((-Real.log (1 - (1 - t)) / (1 - t)) * (-1))) t :=
    hl2.mul hd_li2
  refine (((hR1.add hR2).sub hd_li3).add (hasDerivAt_const t (polylog 3 1))).congr_deriv ?_
  have hsub_t : 1 - (1 - t) = t := by ring
  rw [hsub_t]
  field_simp [ht0, h1t0]
  ring

private lemma tendsto_lewinRhs_nhdsGT_zero : Tendsto lewinRhs (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ (1 / 2) * Real.log t * (Real.log (1 - t)) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_assoc, mul_zero] using
      tendsto_log_mul_log_one_sub_sq_nhdsGT_zero.const_mul (1 / 2 : ℝ)
  have h2 : Tendsto (fun t : ℝ ↦ Real.log (1 - t) * polylog 2 (1 - t)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using
      tendsto_log_one_sub_nhdsGT_zero.mul (tendsto_polylog_one_sub_nhdsGT_zero le_rfl)
  have h3 := tendsto_polylog_one_sub_nhdsGT_zero (k := 3) (by omega)
  unfold lewinRhs
  simpa only [add_zero, zero_sub, neg_add_cancel] using
    ((h1.add h2).sub h3).add (tendsto_const_nhds (x := polylog 3 1))

/-- Lewin's harmonic-trilogarithm generating series: for every $x \in (0, 1)$,
$\sum_{n=0}^\infty \frac{H_n x^{n+1}}{(n + 1)^2} = \frac{1}{2}\log x\,(\log(1 - x))^2 +
\log(1 - x)\,\mathrm{Li}_2(1 - x) - \mathrm{Li}_3(1 - x) + \mathrm{Li}_3(1)$. -/
theorem hasSum_harmonic_mul_pow_div_succ_sq {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ (harmonic n : ℝ) * x ^ (n + 1) / ((n + 1 : ℝ) ^ 2))
      ((1 / 2) * Real.log x * (Real.log (1 - x)) ^ 2 +
        Real.log (1 - x) * polylog 2 (1 - x) - polylog 3 (1 - x) + polylog 3 1) := by
  let B : ℝ → ℝ := fun z ↦ ∑' n : ℕ, (harmonic n : ℝ) * z ^ (n + 1) / ((n + 1 : ℝ) ^ 2)
  -- Step 1: Differentiate `B - lewinRhs` termwise on `(0, 1)` to show it is constant.
  have h_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun z ↦ B z - lewinRhs z) 0 t := fun t ht ↦ by
    have hsub : HasDerivAt (fun z ↦ B z - lewinRhs z)
        ((Real.log (1 - t)) ^ 2 / (2 * t) - (Real.log (1 - t)) ^ 2 / (2 * t)) t :=
      (hasDerivAt_tsum_harmonic_mul_pow_div_succ_sq ht).sub (hasDerivAt_lewinRhs ht)
    rwa [sub_self] at hsub
  have h_const : ∀ t ∈ Ioo (0 : ℝ) 1, B t - lewinRhs t = B x - lewinRhs x := fun t ht ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu ↦ (h_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (h_deriv u hu).deriv) ht hx
  have hlim_const : Tendsto (fun t ↦ B t - lewinRhs t) (𝓝[>] 0) (𝓝 (B x - lewinRhs x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact (h_const t ht).symm
  -- Step 2: Evaluate `lim_{t → 0⁺} B(t) = 0` via uniform geometric majoration on `[-1/2, 1/2]`.
  have hB_cont : ContinuousOn B (Icc (-1 / 2) (1 / 2)) := by
    refine continuousOn_tsum
      (fun n ↦ ((continuous_const.mul (continuous_pow (n + 1))).div_const _).continuousOn)
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).comp_injective
        (add_left_injective 1))
      fun n z hz ↦ ?_
    have hz_abs : |z| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hz.1], hz.2⟩
    exact (norm_harmonic_mul_pow_div_succ_pow_le (by omega) n z).trans
      (pow_le_pow_left₀ (abs_nonneg z) hz_abs (n + 1))
  have hlim_B : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    have h0 : ContinuousAt B 0 :=
      hB_cont.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
    have hB0 : B 0 = 0 := by simp [B]
    rw [ContinuousAt, hB0] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  -- Step 3: Conclude `B x = lewinRhs x` by uniqueness of the `0⁺` limit.
  have hdiff_zero : B x - lewinRhs x = 0 :=
    tendsto_nhds_unique hlim_const
      (by simpa only [sub_self] using hlim_B.sub tendsto_lewinRhs_nhdsGT_zero)
  have hBx : B x = lewinRhs x := sub_eq_zero.mp hdiff_zero
  dsimp only [lewinRhs] at hBx
  have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  rw [← hBx]
  exact (summable_harmonic_mul_pow_div_succ_pow (by omega) hx_abs).hasSum

/-- Infinite-sum form of Lewin's harmonic-trilogarithm generating series on $(0, 1)$:
$\sum_{n=0}^\infty \frac{H_n x^{n+1}}{(n + 1)^2} = \frac{1}{2}\log x\,(\log(1 - x))^2 +
\log(1 - x)\,\mathrm{Li}_2(1 - x) - \mathrm{Li}_3(1 - x) + \mathrm{Li}_3(1)$. -/
theorem tsum_harmonic_mul_pow_div_succ_sq {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∑' n : ℕ, (harmonic n : ℝ) * x ^ (n + 1) / ((n + 1 : ℝ) ^ 2) =
      (1 / 2) * Real.log x * (Real.log (1 - x)) ^ 2 +
        Real.log (1 - x) * polylog 2 (1 - x) - polylog 3 (1 - x) + polylog 3 1 :=
  (hasSum_harmonic_mul_pow_div_succ_sq hx).tsum_eq

end LewinIdentity

end MultipleZeta

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.IteratedFunctionSystem.FourierDecay
public import PaperLib.MeasureTheory.Geometric.FourierDimension
public import PaperLib.NumberTheory.Equidistribution.Basic
public import PaperLib.NumberTheory.NormalNumber.Basic

import Mathlib.Analysis.PSeries
import PaperLib.NumberTheory.Equidistribution.Discrepancy
import PaperLib.NumberTheory.Equidistribution.MetricSpectrum

/-!
# Polynomial Fourier Decay, Equidistribution of Geometric Sequences, and Normal Numbers

This module connects polynomial Fourier decay of Borel probability measures on `ℝ` to
almost-everywhere equidistribution modulo one along geometric progressions `n ↦ r ^ n * z` and
almost-everywhere base-`r` and absolute normality (the Davenport–Erdős–LeVeque normality criterion
for Rajchman measures), proved unconditionally under standard Lean axioms.

## Main results

- `Real.ae_tendsto_weylAvg_zero_of_l2_bound`: almost-everywhere convergence of normalized Weyl
  sums from an `O(N⁻¹)` second-moment bound on a finite measure space, derived from
  `Real.tendsto_stdExp_avg_zero_ae_of_summable`.
- `Real.integral_norm_sq_geom_weylAvg_le`: `O(N⁻¹)` second-moment estimate for normalized
  geometric Weyl sums `N⁻¹ * ∑ n ∈ Finset.Icc 1 N, e(c * r ^ n * x)` (`r ≥ 2`, `c ≥ 1`) under
  polynomial decay of `MeasureTheory.realMeasureFourier μ`.
- `Real.ae_isEquidistributedModOne_pow_of_fourierDecay` and
  `Real.ae_isEquidistributedModOne_pow_of_hasPolynomialFourierDecay`: almost-everywhere
  equidistribution modulo one of `n ↦ r ^ n * z` (`r ≥ 2`) for Borel probability measures with
  polynomial Fourier decay.
- `Real.isSimplyNormal_of_isEquidistributedModOne_pow`: equidistribution modulo one of
  `i ↦ r ^ i * α` (`r > 1`) implies `Real.IsSimplyNormal r α`.
- `Real.ae_isNormalInBase_of_fourierDecay`, `Real.ae_isNormalInBase_of_hasPolynomialFourierDecay`,
  `Real.ae_isSimplyNormal_of_fourierDecay`, `Real.ae_isSimplyNormal_of_hasPolynomialFourierDecay`,
  and `Real.ae_isAbsolutelyNormal_of_hasPolynomialFourierDecay`: almost-everywhere base-`r`
  normality, simple normality, and absolute normality for Borel probability measures with
  polynomial Fourier decay.

## References

- H. Davenport, P. Erdős, and W. J. LeVeque, *On Weyl's criterion for uniform distribution*,
  Michigan Math. J. **10** (1963), no. 3, 311–314, doi:10.1307/mmj/1028998917.
- W. Schmidt, *On normal numbers*, Pacific J. Math. **10** (1960), no. 2, 661–672,
  doi:10.2140/pjm.1960.10.661.
- A. H. Copeland and P. Erdős, *Note on normal numbers*, Bull. Amer. Math. Soc. **52** (1946),
  no. 10, 857–860, doi:10.1090/s0002-9904-1946-08657-7.
- M. Drmota and R. F. Tichy, *Sequences, Discrepancies and Applications*, Lecture Notes in
  Mathematics 1651, Springer, Berlin–Heidelberg, 1997, doi:10.1007/bfb0093404.
- V. I. Bernik and M. M. Dodson, *Metric Diophantine Approximation on Manifolds*, Cambridge
  University Press, 1999, doi:10.1017/cbo9780511565991.
* Ralf Stephan, *Isaac's Condition (TU) is false*, arXiv:2610.21899 (2026) (source licensed
  under CC0 1.0).
* Related companion mechanization (arXiv:2610.21899): https://github.com/rwst/lean-code.

## Tags

equidistribution, normal numbers, Fourier decay, Davenport-Erdős-LeVeque
-/

public section

namespace Real

/-! ### Second-moment Weyl average convergence and geometric $L^2$ estimates -/

private lemma summable_inv_mul_integral_norm_sq_of_bound
    {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    {g : ℕ → α → ℂ} {C : ℝ}
    (hbound : ∀ N : ℕ, 1 ≤ N →
      ∫ x, ‖(N : ℂ)⁻¹ * g N x‖ ^ 2 ∂μ ≤ C / (N : ℝ)) :
    Summable fun N : ℕ ↦
      (N : ℝ)⁻¹ * ∫ x, ‖(N : ℂ)⁻¹ * g N x‖ ^ 2 ∂μ := by
  have hp2 : Summable (fun N : ℕ ↦ max C 0 * ((N : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left (max C 0)
  refine Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _))
    (fun N ↦ ?_) hp2
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have h1 : ∫ x, ‖(N : ℂ)⁻¹ * g N x‖ ^ 2 ∂μ ≤ max C 0 / (N : ℝ) :=
      (hbound N hN).trans (div_le_div_of_nonneg_right (le_max_left C 0) (by positivity))
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)

/-- On a finite measure space $(\alpha, \mu)$, if the $L^2$ norm squared of the normalized Weyl sum
$N^{-1} \sum_{n=1}^N e(s_n(x))$ is bounded by $C / N$ for all $N \ge 1$, then the normalized Weyl
sums converge to $0$ for $\mu$-almost every $x$. -/
theorem ae_tendsto_weylAvg_zero_of_l2_bound
    {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    [MeasureTheory.IsFiniteMeasure μ] {s : ℕ → α → ℝ} (hs : ∀ n, Measurable (s n))
    {C : ℝ}
    (hbound : ∀ N : ℕ, 1 ≤ N →
      ∫ x, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp (s n x)‖ ^ 2 ∂μ ≤
        C / (N : ℝ)) :
    ∀ᵐ x ∂μ, Filter.Tendsto
      (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp (s n x))
      Filter.atTop (nhds 0) :=
  tendsto_stdExp_avg_zero_ae_of_summable μ (f := fun x n ↦ s n x) hs
    (summable_inv_mul_integral_norm_sq_of_bound hbound)

private lemma re_stdExp_eq_cos (x : ℝ) : (CircleMethod.stdExp x).re =
    Real.cos (2 * Real.pi * x) := by
  rw [CircleMethod.stdExp_def,
    show (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_ofReal_mul_I]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]

private lemma norm_sq_sum_stdExp_Icc (a : ℕ → ℝ) (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp (a n)‖ ^ 2 =
      (N : ℝ) + 2 * ∑ n ∈ Finset.Icc 2 N, ∑ m ∈ Finset.Icc 1 (n - 1),
        Real.cos (2 * Real.pi * (a n - a m)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 N)]
    set S : ℂ := ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp (a n)
    set z : ℂ := CircleMethod.stdExp (a (N + 1))
    have hnorm : ‖S + z‖ ^ 2 = ‖S‖ ^ 2 + 1 + 2 * (z * star S).re := by
      have hw : ∀ w : ℂ, ‖w‖ ^ 2 = (w * star w).re := fun w ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      have hz2 : ‖z‖ ^ 2 = 1 := by simp [z]
      have hsym : (S * star z).re = (z * star S).re := by
        rw [show S * star z = star (z * star S) by rw [star_mul, star_star, mul_comm],
          Complex.star_def, Complex.conj_re]
      rw [hw (S + z), star_add, add_mul, mul_add, mul_add, Complex.add_re, Complex.add_re,
        Complex.add_re, ← hw S, ← hw z, hz2, hsym]
      ring
    have hre_sum : (z * star S).re =
        ∑ m ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (a (N + 1) - a m)) := by
      dsimp only [S, z]
      rw [star_sum, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [CircleMethod.star_stdExp, ← CircleMethod.stdExp_add, ← sub_eq_add_neg, re_stdExp_eq_cos]
    rw [hnorm, ih, hre_sum]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ N + 1)]
      simp only [Nat.add_sub_cancel]
      push_cast
      ring

private lemma integral_cos_two_pi_mul_le (μ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsFiniteMeasure μ] (u : ℝ) :
    ∫ x, Real.cos (2 * Real.pi * u * x) ∂μ ≤ ‖MeasureTheory.realMeasureFourier μ u‖ := by
  let f : ℝ → ℂ := fun x ↦ Complex.exp (-((2 * Real.pi * x * u : ℝ) : ℂ) * Complex.I)
  have hf_int : MeasureTheory.Integrable f μ :=
    MeasureTheory.Integrable.of_bound
      (by fun_prop : Continuous f).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ by
        dsimp only [f]
        rw [show -((2 * Real.pi * x * u : ℝ) : ℂ) * Complex.I =
          ((-(2 * Real.pi * x * u) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I])
  have hre : ∀ x : ℝ, (f x).re = Real.cos (2 * Real.pi * u * x) := fun x ↦ by
    dsimp only [f]
    rw [show -((2 * Real.pi * x * u : ℝ) : ℂ) * Complex.I =
      ((-(2 * Real.pi * u * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Real.cos_neg]
  have hint_eq : (∫ x, Real.cos (2 * Real.pi * u * x) ∂μ) =
      (MeasureTheory.realMeasureFourier μ u).re := by
    simp_rw [← hre]
    change (∫ x, RCLike.re (f x) ∂μ) = RCLike.re (MeasureTheory.realMeasureFourier μ u)
    rw [integral_re hf_int, MeasureTheory.realMeasureFourier_def]
  exact hint_eq ▸ Complex.re_le_norm _

private lemma integrable_cos_mul (μ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsFiniteMeasure μ] (ω : ℝ) :
    MeasureTheory.Integrable (fun x : ℝ ↦ Real.cos (ω * x)) μ :=
  MeasureTheory.Integrable.of_bound
    (by fun_prop : Continuous (fun x : ℝ ↦ Real.cos (ω * x))).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

private lemma integral_sum_cos_geom_diff_le
    {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsFiniteMeasure μ]
    {σ C : ℝ} (hσ : 0 < σ) (hC_nn : 0 ≤ C)
    (hdecay : ∀ u : ℝ, 1 ≤ |u| → ‖MeasureTheory.realMeasureFourier μ u‖ ≤ C * |u| ^ (-σ))
    {r : ℕ} (hr : 2 ≤ r) {c : ℝ} (hc : 1 ≤ c) {n : ℕ} (hn : 2 ≤ n) :
    (∫ x, ∑ m ∈ Finset.Icc 1 (n - 1),
      Real.cos (2 * Real.pi * (c * ((r : ℝ) ^ n - (r : ℝ) ^ m)) * x) ∂μ) ≤
      C * (((n - 1 : ℕ) : ℝ) * ((r : ℝ) ^ (-σ)) ^ (n - 1)) := by
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_gt1 : (1 : ℝ) < (r : ℝ) := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := zero_lt_one.trans hr_gt1
  rw [MeasureTheory.integral_finsetSum _ fun m _ ↦ integrable_cos_mul μ _]
  have hm_bound : ∀ m ∈ Finset.Icc 1 (n - 1),
      (∫ x, Real.cos (2 * Real.pi * (c * ((r : ℝ) ^ n - (r : ℝ) ^ m)) * x) ∂μ) ≤
        C * ((r : ℝ) ^ (-σ)) ^ (n - 1) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    set u : ℝ := c * ((r : ℝ) ^ n - (r : ℝ) ^ m)
    have hpow_le : (r : ℝ) ^ m ≤ (r : ℝ) ^ (n - 1) := pow_le_pow_right₀ hr_gt1.le hm.2
    have hpow_ge1 : (1 : ℝ) ≤ (r : ℝ) ^ (n - 1) := one_le_pow₀ hr_gt1.le
    have hn_eq : (r : ℝ) ^ n = (r : ℝ) * (r : ℝ) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    have hdiff_ge : (r : ℝ) ^ (n - 1) ≤ (r : ℝ) ^ n - (r : ℝ) ^ m := by nlinarith
    have hpow_le_u : (r : ℝ) ^ (n - 1) ≤ u := by dsimp only [u]; nlinarith
    have hu_ge1 : 1 ≤ |u| := by
      rw [abs_of_pos (lt_of_lt_of_le zero_lt_one (hpow_ge1.trans hpow_le_u))]
      exact hpow_ge1.trans hpow_le_u
    have hrpow_le : |u| ^ (-σ) ≤ ((r : ℝ) ^ (-σ)) ^ (n - 1) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hr_pos.le, inv_pow,
        ← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le, mul_comm σ, Real.rpow_mul hr_pos.le,
        Real.rpow_natCast]
      exact inv_anti₀ (by positivity)
        (Real.rpow_le_rpow (by positivity) (hpow_le_u.trans (le_abs_self u)) hσ.le)
    exact (integral_cos_two_pi_mul_le μ u).trans
      ((hdecay u hu_ge1).trans (mul_le_mul_of_nonneg_left hrpow_le hC_nn))
  calc ∑ m ∈ Finset.Icc 1 (n - 1),
        ∫ x, Real.cos (2 * Real.pi * (c * ((r : ℝ) ^ n - (r : ℝ) ^ m)) * x) ∂μ
    _ ≤ ∑ _ ∈ Finset.Icc 1 (n - 1), C * ((r : ℝ) ^ (-σ)) ^ (n - 1) :=
      Finset.sum_le_sum hm_bound
    _ = C * (((n - 1 : ℕ) : ℝ) * ((r : ℝ) ^ (-σ)) ^ (n - 1)) := by
      rw [Finset.sum_const, Nat.card_Icc, show n - 1 + 1 - 1 = n - 1 by omega, nsmul_eq_mul]
      ring

private lemma sum_coe_mul_rpow_Icc_le {q : ℝ} (hq : 0 ≤ q)
    (hgeom : Summable fun j : ℕ ↦ (j : ℝ) * q ^ j) (N : ℕ) :
    (∑ n ∈ Finset.Icc 2 N, ((n - 1 : ℕ) : ℝ) * q ^ (n - 1)) ≤
      ∑' j : ℕ, (j : ℝ) * q ^ j := by
  have hbij : (∑ n ∈ Finset.Icc 2 N, ((n - 1 : ℕ) : ℝ) * q ^ (n - 1)) =
      ∑ j ∈ Finset.Icc 1 (N - 1), (j : ℝ) * q ^ j :=
    Finset.sum_bij (fun n _ ↦ n - 1) (fun n hn ↦ by rw [Finset.mem_Icc] at hn ⊢; omega)
      (fun n₁ hn₁ n₂ hn₂ h ↦ by rw [Finset.mem_Icc] at hn₁ hn₂; omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Icc] at hj; omega,
        by rw [Finset.mem_Icc] at hj; omega⟩, by omega⟩) (fun _ _ ↦ rfl)
  rw [hbij]
  exact hgeom.sum_le_tsum _ fun _ _ ↦ by positivity

/-- For a Borel probability measure $\mu$ on $\mathbb{R}$ with polynomial Fourier decay
$\|\widehat{\mu}(u)\| \le C |u|^{-\sigma}$ ($\sigma > 0$, $|u| \ge 1$), any integer base $r \ge 2$,
and any $c \ge 1$, the $L^2$ norm squared of the normalized geometric Weyl sum
$N^{-1} \sum_{n=1}^N e(c r^n x)$ is $O(N^{-1})$. -/
theorem integral_norm_sq_geom_weylAvg_le
    {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure μ]
    {σ C : ℝ} (hσ : 0 < σ)
    (hdecay : ∀ u : ℝ, 1 ≤ |u| → ‖MeasureTheory.realMeasureFourier μ u‖ ≤ C * |u| ^ (-σ))
    {r : ℕ} (hr : 2 ≤ r) {c : ℝ} (hc : 1 ≤ c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
      ∫ x, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        CircleMethod.stdExp (c * ((r : ℝ) ^ n * x))‖ ^ 2 ∂μ ≤ K / (N : ℝ) := by
  -- Step 1: Set `q = r ^ (-σ) ∈ (0, 1)` and define the finite geometric-moment constant `1 + 2CS`.
  have hC_nn : 0 ≤ C := by
    have h1 := hdecay 1 (by norm_num)
    norm_num at h1
    exact (norm_nonneg _).trans h1
  have hr_gt1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
  have hr_pos : (0 : ℝ) < (r : ℝ) := zero_lt_one.trans hr_gt1
  set q : ℝ := (r : ℝ) ^ (-σ)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos hr_pos (-σ)
  have hq_norm : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg hq_pos.le]
    dsimp only [q]
    rw [Real.rpow_neg hr_pos.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hr_gt1 hσ)
  have hgeom : Summable (fun j : ℕ ↦ (j : ℝ) * q ^ j) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hq_norm).summable
  set S : ℝ := ∑' j : ℕ, (j : ℝ) * q ^ j
  have hS_nn : 0 ≤ S := tsum_nonneg fun j ↦ by positivity
  refine ⟨1 + 2 * C * S, by positivity, fun N hN ↦ ?_⟩
  -- Step 2: Expand the squared Weyl sum into diagonal `N` plus off-diagonal cosine integrals.
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpull :
      (∫ x, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        CircleMethod.stdExp (c * ((r : ℝ) ^ n * x))‖ ^ 2 ∂μ) =
      ((N : ℝ) ^ 2)⁻¹ * ∫ x, ‖∑ n ∈ Finset.Icc 1 N,
        CircleMethod.stdExp (c * ((r : ℝ) ^ n * x))‖ ^ 2 ∂μ := by
    simp_rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
    exact MeasureTheory.integral_const_mul _ _
  rw [hpull]
  have hexpand : ∀ x : ℝ,
      ‖∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp (c * ((r : ℝ) ^ n * x))‖ ^ 2 =
        (N : ℝ) + 2 * ∑ n ∈ Finset.Icc 2 N, ∑ m ∈ Finset.Icc 1 (n - 1),
          Real.cos (2 * Real.pi * (c * ((r : ℝ) ^ n - (r : ℝ) ^ m)) * x) := fun x ↦ by
    rw [norm_sq_sum_stdExp_Icc (fun n ↦ c * ((r : ℝ) ^ n * x)) N]
    congr 2
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1; ring
  simp_rw [hexpand]
  have hint_outer : MeasureTheory.Integrable
      (fun x : ℝ ↦ 2 * ∑ n ∈ Finset.Icc 2 N, ∑ m ∈ Finset.Icc 1 (n - 1),
        Real.cos (2 * Real.pi * (c * ((r : ℝ) ^ n - (r : ℝ) ^ m)) * x)) μ :=
    (MeasureTheory.integrable_finsetSum _ fun n _ ↦
      MeasureTheory.integrable_finsetSum _ fun m _ ↦ integrable_cos_mul μ _).const_mul 2
  rw [MeasureTheory.integral_add (MeasureTheory.integrable_const _) hint_outer,
    MeasureTheory.integral_const, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum _ (fun n _ ↦
      MeasureTheory.integrable_finsetSum _ fun m _ ↦ integrable_cos_mul μ _)]
  have hμ_univ : μ.real Set.univ = 1 := by simp [MeasureTheory.Measure.real]
  rw [hμ_univ, smul_eq_mul, one_mul]
  -- Step 3: Bound the off-diagonal cosine sum via Fourier decay and conclude `O(N⁻¹)`.
  have hinner_sum : (∑ n ∈ Finset.Icc 2 N, ∫ x, ∑ m ∈ Finset.Icc 1 (n - 1),
      Real.cos (2 * Real.pi * (c * ((r : ℝ) ^ n - (r : ℝ) ^ m)) * x) ∂μ) ≤ C * S := by
    refine (Finset.sum_le_sum fun n hn ↦
      integral_sum_cos_geom_diff_le hσ hC_nn hdecay hr hc (Finset.mem_Icc.mp hn).1).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_coe_mul_rpow_Icc_le hq_pos.le hgeom N) hC_nn
  have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hcs_le : 2 * (C * S) ≤ 2 * (C * S) * (N : ℝ) :=
    le_mul_of_one_le_right (by positivity) h1N
  calc ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) + 2 * ∑ n ∈ Finset.Icc 2 N, ∫ x,
        ∑ m ∈ Finset.Icc 1 (n - 1),
          Real.cos (2 * Real.pi * (c * ((r : ℝ) ^ n - (r : ℝ) ^ m)) * x) ∂μ)
    _ ≤ ((N : ℝ) ^ 2)⁻¹ * ((1 + 2 * C * S) * (N : ℝ)) := by gcongr; linarith
    _ = (1 + 2 * C * S) / (N : ℝ) := by field_simp

/-! ### Almost-everywhere equidistribution modulo one of geometric sequences -/

private lemma exists_realMeasureFourier_decay_of_hasPolynomialFourierDecay
    {μ : MeasureTheory.Measure ℝ} (hμ : MeasureTheory.HasPolynomialFourierDecay μ) :
    ∃ σ C : ℝ, 0 < σ ∧
      ∀ u : ℝ, 1 ≤ |u| → ‖MeasureTheory.realMeasureFourier μ u‖ ≤ C * |u| ^ (-σ) := by
  obtain ⟨σ, hσ, C, _, hdec⟩ := (MeasureTheory.hasPolynomialFourierDecay_iff).mp hμ
  refine ⟨σ, C * (2 * Real.pi) ^ (-σ), hσ, fun u hu ↦ ?_⟩
  have hu_ne : u ≠ 0 := abs_pos.mp (zero_lt_one.trans_le hu)
  have harg_ne : -2 * Real.pi * u ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) Real.pi_ne_zero) hu_ne
  rw [MeasureTheory.realMeasureFourier_eq_charFun]
  refine (hdec (-2 * Real.pi * u) harg_ne).trans_eq ?_
  have habs : |-2 * Real.pi * u| = (2 * Real.pi) * |u| := by
    rw [abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos Real.pi_pos]
  rw [habs, Real.mul_rpow Real.two_pi_pos.le (abs_nonneg u)]
  ring

private lemma ae_isEquidistributedModOne_pow_mul_of_fourierDecay
    {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure μ]
    {σ C : ℝ} (hσ : 0 < σ)
    (hdecay : ∀ u : ℝ, 1 ≤ |u| → ‖MeasureTheory.realMeasureFourier μ u‖ ≤ C * |u| ^ (-σ))
    {r : ℕ} (hr : 2 ≤ r) {d : ℝ} (hd : 1 ≤ d) :
    ∀ᵐ z ∂μ, IsEquidistributedModOne (fun n : ℕ ↦ (r : ℝ) ^ n * (d * z)) := by
  refine isEquidistributedModOne_ae_of_summable μ (fun n ↦ by fun_prop) fun h hh ↦ ?_
  have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hc : 1 ≤ (h : ℝ) * d := by nlinarith
  obtain ⟨K, _, hbound⟩ := integral_norm_sq_geom_weylAvg_le hσ hdecay hr hc
  refine summable_inv_mul_integral_norm_sq_of_bound (C := K) fun N hN ↦ ?_
  have hmul_eq : ∀ z : ℝ, ∀ n : ℕ,
      (h : ℝ) * ((r : ℝ) ^ n * (d * z)) = ((h : ℝ) * d) * ((r : ℝ) ^ n * z) := fun z n ↦ by ring
  simpa only [hmul_eq] using hbound N hN

/-- If a Borel probability measure $\mu$ on $\mathbb{R}$ satisfies
$\|\widehat{\mu}(u)\| \le C |u|^{-\sigma}$ ($\sigma > 0$, $|u| \ge 1$), then for every integer
$r \ge 2$, the geometric sequence $n \mapsto r^n z$ is equidistributed modulo one for
$\mu$-almost every $z \in \mathbb{R}$. -/
theorem ae_isEquidistributedModOne_pow_of_fourierDecay
    {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure μ]
    {σ C : ℝ} (hσ : 0 < σ)
    (hdecay : ∀ u : ℝ, 1 ≤ |u| → ‖MeasureTheory.realMeasureFourier μ u‖ ≤ C * |u| ^ (-σ))
    {r : ℕ} (hr : 2 ≤ r) :
    ∀ᵐ z ∂μ, IsEquidistributedModOne (fun n : ℕ ↦ (r : ℝ) ^ n * z) := by
  simpa only [one_mul] using
    ae_isEquidistributedModOne_pow_mul_of_fourierDecay hσ hdecay hr le_rfl

/-- If a Borel probability measure $\mu$ on $\mathbb{R}$ has polynomial Fourier decay, then for
every integer $r \ge 2$, the geometric sequence $n \mapsto r^n z$ is equidistributed modulo one
for $\mu$-almost every $z \in \mathbb{R}$. -/
theorem ae_isEquidistributedModOne_pow_of_hasPolynomialFourierDecay
    {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure μ]
    (hμ : MeasureTheory.HasPolynomialFourierDecay μ) {r : ℕ} (hr : 2 ≤ r) :
    ∀ᵐ z ∂μ, IsEquidistributedModOne (fun n : ℕ ↦ (r : ℝ) ^ n * z) := by
  obtain ⟨σ, C, hσ, hdecay⟩ := exists_realMeasureFourier_decay_of_hasPolynomialFourierDecay hμ
  exact ae_isEquidistributedModOne_pow_of_fourierDecay hσ hdecay hr

/-! ### From equidistribution of $i \mapsto r^i \alpha$ to simple, base-$r$,
  and absolute normality -/

private lemma abs_card_filter_range_sub_Icc_div_le (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    |(((Finset.range N).filter P).card : ℝ) / (N : ℝ) -
      (((Finset.Icc 1 N).filter P).card : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hc1 : (((Finset.range N).filter P).card : ℝ) ≤
        (((Finset.Icc 1 N).filter P).card : ℝ) + 1 := by
      exact_mod_cast (Finset.card_le_card (s := (Finset.range N).filter P)
        (t := insert 0 ((Finset.Icc 1 N).filter P)) fun i hi ↦ by
          rw [Finset.mem_filter, Finset.mem_range] at hi
          rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
          rcases eq_or_ne i 0 with rfl | _
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨by omega, by omega⟩, hi.2⟩).trans (Finset.card_insert_le _ _)
    have hc2 : (((Finset.Icc 1 N).filter P).card : ℝ) ≤
        (((Finset.range N).filter P).card : ℝ) + 1 := by
      exact_mod_cast (Finset.card_le_card (s := (Finset.Icc 1 N).filter P)
        (t := insert N ((Finset.range N).filter P)) fun i hi ↦ by
          rw [Finset.mem_filter, Finset.mem_Icc] at hi
          rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
          rcases eq_or_ne i N with rfl | _
          · exact Or.inl rfl
          · exact Or.inr ⟨by omega, hi.2⟩).trans (Finset.card_insert_le _ _)
    rw [← sub_div, abs_div, abs_of_pos hNpos]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hNpos.le

/-- If $i \mapsto r^i \alpha$ is equidistributed modulo one for an integer base $r > 1$, then
$\alpha$ is simply normal in base $r$. -/
theorem isSimplyNormal_of_isEquidistributedModOne_pow
    {r : ℕ} (hr : 1 < r) {α : ℝ}
    (hα : IsEquidistributedModOne (fun i : ℕ ↦ (r : ℝ) ^ i * α)) :
    IsSimplyNormal r α := by
  classical
  have : NeZero r := ⟨by omega⟩
  refine ⟨hr, fun b hb ↦ ?_⟩
  let b' : Fin r := ⟨b, hb⟩
  let w : Fin 1 → Fin r := fun _ ↦ b'
  have hrad : Fin.radixBlockToNat w = b := by simp [Fin.radixBlockToNat_def, w, b']
  have hdig_iff : ∀ i : ℕ, (digits (Int.fract α) r i : ℕ) = b ↔
      (b : ℝ) / (r : ℝ) ≤ Int.fract ((r : ℝ) ^ i * α) ∧
        Int.fract ((r : ℝ) ^ i * α) < ((b : ℝ) + 1) / (r : ℝ) := fun i ↦ by
    have hcyl := radixCylinder_eq_Ico r w
    rw [hrad, pow_one] at hcyl
    rw [← Set.mem_Ico, ← hcyl, mem_radixCylinder_iff,
      and_iff_right ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, Fin.forall_fin_one]
    have hshift := digits_fract_pow_mul hr α i 0
    rw [zero_add] at hshift
    simp only [Fin.val_zero, hshift, w]
    change ((digits (Int.fract α) r i : ℕ) = (b' : ℕ)) ↔ digits (Int.fract α) r i = b'
    exact Fin.ext_iff.symm
  let P : ℕ → Prop := fun i ↦
    (b : ℝ) / (r : ℝ) ≤ Int.fract ((r : ℝ) ^ i * α) ∧
      Int.fract ((r : ℝ) ^ i * α) < ((b : ℝ) + 1) / (r : ℝ)
  have hcnt : ∀ N : ℕ, digitCount r α b N = ((Finset.range N).filter P).card := fun N ↦ by
    rw [digitCount_eq_card_digits_val]
    exact congrArg Finset.card (Finset.filter_congr fun i _ ↦ hdig_iff i)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hlim_Icc := (isEquidistributedModOne_iff_Ico _).mp hα ((b : ℝ) / (r : ℝ))
    (((b : ℝ) + 1) / (r : ℝ)) (by positivity) (div_lt_div_of_pos_right (by linarith) hr_pos)
    ((div_le_one hr_pos).mpr (by exact_mod_cast hb))
  rw [show ((b : ℝ) + 1) / (r : ℝ) - (b : ℝ) / (r : ℝ) = 1 / (r : ℝ) by ring] at hlim_Icc
  have hdiff : Filter.Tendsto (fun N : ℕ ↦
      (((Finset.range N).filter P).card : ℝ) / (N : ℝ) -
        (((Finset.Icc 1 N).filter P).card : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_atTop_nhds_zero_nat (fun _ ↦ norm_nonneg _) fun N ↦ ?_
    simpa only [sub_zero, Real.norm_eq_abs] using abs_card_filter_range_sub_Icc_div_le P N
  have hlim_range := hlim_Icc.add hdiff
  rw [add_zero] at hlim_range
  refine hlim_range.congr fun N ↦ ?_
  rw [hcnt N]
  ring

/-- If a Borel probability measure $\mu$ on $\mathbb{R}$ satisfies
$\|\widehat{\mu}(u)\| \le C |u|^{-\sigma}$ ($\sigma > 0$, $|u| \ge 1$), then for every integer
base $r \ge 2$, $\mu$-almost every real number is normal in base $r$. -/
theorem ae_isNormalInBase_of_fourierDecay
    {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure μ]
    {σ C : ℝ} (hσ : 0 < σ)
    (hdecay : ∀ u : ℝ, 1 ≤ |u| → ‖MeasureTheory.realMeasureFourier μ u‖ ≤ C * |u| ^ (-σ))
    {r : ℕ} (hr : 2 ≤ r) :
    ∀ᵐ z ∂μ, IsNormalInBase r z := by
  have hr1 : 1 < r := by omega
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hall : ∀ᵐ z ∂μ, ∀ n : {n : ℕ // 0 < n}, ∀ m : ℕ,
      IsEquidistributedModOne (fun i : ℕ ↦ ((r ^ n.val : ℕ) : ℝ) ^ i * ((r : ℝ) ^ m * z)) :=
    MeasureTheory.ae_all_iff.mpr fun n ↦ MeasureTheory.ae_all_iff.mpr fun m ↦
      ae_isEquidistributedModOne_pow_mul_of_fourierDecay hσ hdecay
        (hr.trans (Nat.le_self_pow n.property.ne' r)) (one_le_pow₀ hr_ge1)
  filter_upwards [hall] with z hz
  exact ⟨hr1, fun n hn m ↦
    isSimplyNormal_of_isEquidistributedModOne_pow (Nat.one_lt_pow hn.ne' hr1) (hz ⟨n, hn⟩ m)⟩

/-- If a Borel probability measure $\mu$ on $\mathbb{R}$ has polynomial Fourier decay, then for
every integer base $r \ge 2$, $\mu$-almost every real number is normal in base $r$. -/
theorem ae_isNormalInBase_of_hasPolynomialFourierDecay
    {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure μ]
    (hμ : MeasureTheory.HasPolynomialFourierDecay μ) {r : ℕ} (hr : 2 ≤ r) :
    ∀ᵐ z ∂μ, IsNormalInBase r z := by
  obtain ⟨σ, C, hσ, hdecay⟩ := exists_realMeasureFourier_decay_of_hasPolynomialFourierDecay hμ
  exact ae_isNormalInBase_of_fourierDecay hσ hdecay hr

/-- If a Borel probability measure $\mu$ on $\mathbb{R}$ satisfies
$\|\widehat{\mu}(u)\| \le C |u|^{-\sigma}$ ($\sigma > 0$, $|u| \ge 1$), then for every integer
base $r \ge 2$, $\mu$-almost every real number is simply normal in base $r$. -/
theorem ae_isSimplyNormal_of_fourierDecay
    {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure μ]
    {σ C : ℝ} (hσ : 0 < σ)
    (hdecay : ∀ u : ℝ, 1 ≤ |u| → ‖MeasureTheory.realMeasureFourier μ u‖ ≤ C * |u| ^ (-σ))
    {r : ℕ} (hr : 2 ≤ r) :
    ∀ᵐ z ∂μ, IsSimplyNormal r z := by
  filter_upwards [ae_isNormalInBase_of_fourierDecay hσ hdecay hr] with z hz
  exact hz.isSimplyNormal

/-- If a Borel probability measure $\mu$ on $\mathbb{R}$ has polynomial Fourier decay, then for
every integer base $r \ge 2$, $\mu$-almost every real number is simply normal in base $r$. -/
theorem ae_isSimplyNormal_of_hasPolynomialFourierDecay
    {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure μ]
    (hμ : MeasureTheory.HasPolynomialFourierDecay μ) {r : ℕ} (hr : 2 ≤ r) :
    ∀ᵐ z ∂μ, IsSimplyNormal r z := by
  filter_upwards [ae_isNormalInBase_of_hasPolynomialFourierDecay hμ hr] with z hz
  exact hz.isSimplyNormal

/-- Every Borel probability measure $\mu$ on $\mathbb{R}$ with polynomial Fourier decay is
supported on a set of full measure consisting of absolutely normal numbers. -/
theorem ae_isAbsolutelyNormal_of_hasPolynomialFourierDecay
    {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure μ]
    (hμ : MeasureTheory.HasPolynomialFourierDecay μ) :
    ∀ᵐ z ∂μ, IsAbsolutelyNormal z := by
  have hall : ∀ᵐ z ∂μ, ∀ r : {r : ℕ // 2 ≤ r}, IsNormalInBase r.val z :=
    MeasureTheory.ae_all_iff.mpr fun r ↦
      ae_isNormalInBase_of_hasPolynomialFourierDecay hμ r.property
  filter_upwards [hall] with z hz r hr
  exact hz ⟨r, hr⟩

end Real

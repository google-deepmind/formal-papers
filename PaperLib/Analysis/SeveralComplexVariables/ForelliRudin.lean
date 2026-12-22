/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.ShieldsWilliams
public import PaperLib.Analysis.SeveralComplexVariables.UnitBallMeasure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Single-Point Forelli–Rudin Estimates on `S_n` and `B_n`

This module establishes the classical single-point Forelli–Rudin integral expansion and two-sided
asymptotic bounds on the complex unit sphere `S_n` and unit ball `B_n`:

* Exact power-series expansion `Complex.integral_unitSphereMeasure_inv_rpow_eq_tsum` for
  `∫ ξ, ‖1 - ⟪w, ξ⟫_ℂ‖ ^ (-s) ∂(unitSphereMeasure n)` via binomial series and sphere coordinate
  moments.
* Two-sided spherical Forelli–Rudin estimates across all three exponent regimes
  (`Complex.forelliRudin_sphere_pos` for `s = n + c`, `c > 0`;
  `Complex.forelliRudin_sphere_zero` for `s = n`;
  `Complex.forelliRudin_sphere_lt` for `0 ≤ s < n`).
* Two-sided weighted ball Forelli–Rudin estimates (`Complex.forelliRudin_ball_pos`).

## References

* Hongxin Chen, Xuejun Zhang, *Composition Operators on $\bf H^{p,q,s}(B_{n})$ of $\bf
  \mathbb{C}^{n}$*, arXiv:2505.08661 (2025) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace Real

namespace Complex

private lemma one_sub_norm_le_norm_one_sub_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x y : E} (hy : ‖y‖ ≤ 1) :
    1 - ‖x‖ ≤ ‖1 - ⟪x, y⟫_ℂ‖ := by
  have htri := norm_sub_norm_le (1 : ℂ) ⟪x, y⟫_ℂ
  rw [norm_one] at htri
  have hcs := norm_inner_le_norm (𝕜 := ℂ) x y
  nlinarith [norm_nonneg x, norm_nonneg y]

private lemma integrable_sum_range {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] {f : ℕ → α → F} :
    ∀ N : ℕ, (∀ k < N, Integrable (f k) μ) → Integrable (fun x ↦ ∑ k ∈ Finset.range N, f k x) μ
  | 0, _ => by simp
  | N + 1, hf => by
    simp_rw [Finset.sum_range_succ]
    exact (integrable_sum_range N fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)).add
      (hf N (Nat.lt_succ_self N))

private lemma integral_sum_range {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℕ → α → F} :
    ∀ N : ℕ, (∀ k < N, Integrable (f k) μ) →
      ∫ x, (∑ k ∈ Finset.range N, f k x) ∂μ = ∑ k ∈ Finset.range N, ∫ x, f k x ∂μ
  | 0, _ => by simp
  | N + 1, hf => by
    simp_rw [Finset.sum_range_succ]
    rw [integral_add (integrable_sum_range N fun k hk ↦ hf k (Nat.lt_succ_of_lt hk))
        (hf N (Nat.lt_succ_self N)),
      integral_sum_range N fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)]

private lemma telescoping_inv_mul_succ (m : ℕ) :
    ∑ k ∈ Finset.range m, ((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹ ≤ 1 := by
  have hterm : ∀ k : ℕ, ((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹ = (k + 1 : ℝ)⁻¹ - (k + 2 : ℝ)⁻¹ := fun k ↦ by
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp [h1, h2]; ring
  simp_rw [hterm]
  cases m with
  | zero => simp
  | succ m =>
    have htele : ∑ k ∈ Finset.range (m + 1), ((k + 1 : ℝ)⁻¹ - (k + 2 : ℝ)⁻¹) =
        1 - (m + 2 : ℝ)⁻¹ := by
      induction m with
      | zero => norm_num
      | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    rw [htele]
    linarith [show (0 : ℝ) < (m + 2 : ℝ)⁻¹ by positivity]

private lemma exp_prod_bound {f a : ℕ → ℝ} (hstep : ∀ k, f (k + 1) ≤ Real.exp (a k) * f k)
    (m : ℕ) : f m ≤ f 0 * Real.exp (∑ j ∈ Finset.range m, a j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Real.exp_add]
    calc f (m + 1)
        ≤ Real.exp (a m) * f m := hstep m
      _ ≤ Real.exp (a m) * (f 0 * Real.exp (∑ j ∈ Finset.range m, a j)) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = f 0 * (Real.exp (∑ j ∈ Finset.range m, a j) * Real.exp (a m)) := by ring

private lemma norm_cpow_ofReal_of_ne_zero {z : ℂ} (hz : z ≠ 0) (a : ℝ) :
    ‖z ^ (a : ℂ)‖ = ‖z‖ ^ a := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]

private lemma ringChoose_add_sub_one_eq_gamma {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Ring.choose (a + (k : ℝ) - 1) k =
      Real.Gamma ((k : ℝ) + a) / ((k.factorial : ℝ) * Real.Gamma a) := by
  have hga : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hpoch : (k.factorial : ℝ) * Ring.choose (a + (k : ℝ) - 1) k =
      (ascPochhammer ℝ k).eval a := by
    have h1 := Ring.descPochhammer_eq_factorial_smul_choose (a + (k : ℝ) - 1) k
    rw [nsmul_eq_mul] at h1
    rw [← h1, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
      Polynomial.ascPochhammer_smeval_eq_eval]
    congr 1; ring
  have hasc : ∀ m : ℕ, (ascPochhammer ℝ m).eval a = Real.Gamma ((m : ℝ) + a) / Real.Gamma a := by
    intro m
    induction m with
    | zero => simp [hga]
    | succ m ih =>
      rw [ascPochhammer_succ_eval, ih]
      have hma : (m : ℝ) + a ≠ 0 := by positivity
      rw [show ((m + 1 : ℕ) : ℝ) + a = ((m : ℝ) + a) + 1 by push_cast; ring,
        Real.Gamma_add_one hma]; ring
  rw [hasc k] at hpoch
  exact (eq_div_iff_mul_eq (mul_ne_zero hfac hga)).mpr (by
    calc Ring.choose (a + (k : ℝ) - 1) k * ((k.factorial : ℝ) * Real.Gamma a)
        = ((k.factorial : ℝ) * Ring.choose (a + (k : ℝ) - 1) k) * Real.Gamma a := by ring
      _ = (Real.Gamma ((k : ℝ) + a) / Real.Gamma a) * Real.Gamma a := by rw [hpoch]
      _ = Real.Gamma ((k : ℝ) + a) := div_mul_cancel₀ _ hga)

private lemma hasSum_gamma_binomial_real {a r : ℝ} (ha : 0 < a) (hr : |r| < 1) :
    HasSum (fun k : ℕ ↦ (Real.Gamma ((k : ℝ) + a) / ((k.factorial : ℝ) * Real.Gamma a)) * r ^ k)
      ((1 - r) ^ (-a)) := by
  have hr_ball : r ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, ENNReal.ofReal_lt_one]; exact hr
  have hsum := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum_sub hr_ball
  rw [show 1 / (1 - r) ^ a = (1 - r) ^ (-a) by
    rw [Real.rpow_neg (by linarith [(abs_lt.mp hr).2]), one_div]] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  simp only [sub_zero, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    ringChoose_add_sub_one_eq_gamma ha k]

private lemma hasSum_gamma_binomial_complex {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦
      ((Real.Gamma ((k : ℝ) + a) / ((k.factorial : ℝ) * Real.Gamma a) : ℝ) : ℂ) * z ^ k)
      (1 / (1 - z) ^ (a : ℂ)) := by
  have hz_ball : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one]; exact hz
  have hsum := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (a : ℂ)).hasSum_sub hz_ball
  refine hsum.congr_fun fun k ↦ ?_
  have hch : Ring.choose ((a : ℂ) + (k : ℂ) - 1) k =
      ((Ring.choose (a + (k : ℝ) - 1) k : ℝ) : ℂ) := by
    rw [Complex.ofReal_choose]; push_cast; rfl
  simp only [sub_zero, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, hch,
    ringChoose_add_sub_one_eq_gamma ha k]

private noncomputable def forelliRudinCoeff (n : ℕ) (s : ℝ) (k : ℕ) : ℝ :=
  Real.Gamma ((k : ℝ) + s / 2) ^ 2 / ((k.factorial : ℝ) * Real.Gamma ((k : ℝ) + (n : ℝ)))

private lemma forelliRudinCoeff_pos {n : ℕ} [NeZero n] {s : ℝ} (hs : 0 < s) (k : ℕ) :
    0 < forelliRudinCoeff n s k := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  unfold forelliRudinCoeff
  have h1 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + s / 2)
  have h2 : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h3 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + (n : ℝ))
  positivity

private lemma forelliRudinCoeff_succ {n : ℕ} [NeZero n] {s : ℝ} (hs : 0 < s) (k : ℕ) :
    forelliRudinCoeff n s (k + 1) =
      (((k : ℝ) + s / 2) ^ 2 / (((k : ℝ) + 1) * ((k : ℝ) + (n : ℝ)))) *
        forelliRudinCoeff n s k := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hks : (k : ℝ) + s / 2 ≠ 0 := by positivity
  have hkn : (k : ℝ) + (n : ℝ) ≠ 0 := by positivity
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hgkn : Real.Gamma ((k : ℝ) + (n : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  unfold forelliRudinCoeff
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    show (k : ℝ) + 1 + s / 2 = ((k : ℝ) + s / 2) + 1 by ring,
    show (k : ℝ) + 1 + (n : ℝ) = ((k : ℝ) + (n : ℝ)) + 1 by ring,
    Real.Gamma_add_one hks, Real.Gamma_add_one hkn]
  field_simp [hks, hkn, hk1, hkf, hgkn]

/-- Exact power-series expansion of the Forelli–Rudin spherical integral on `S_n` (`n ≠ 0`) for
`s > 0` and `w ∈ B_n`. -/
theorem integral_unitSphereMeasure_inv_rpow_eq_tsum {n : ℕ} [NeZero n] {s : ℝ} (hs : 0 < s)
    {w : EuclideanSpace ℂ (Fin n)} (hw : w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    ∫ ξ, ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-s) ∂(unitSphereMeasure n) =
      (Real.Gamma n / Real.Gamma (s / 2) ^ 2) *
        ∑' k : ℕ, (Real.Gamma (k + s / 2) ^ 2 / (k.factorial * Real.Gamma (k + n))) *
          ‖w‖ ^ (2 * k) := by
  have hr_lt : ‖w‖ < 1 := by simpa [mem_ball_zero_iff] using hw
  have hr_nn : 0 ≤ ‖w‖ := norm_nonneg w
  have ha : 0 < s / 2 := half_pos hs
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_map_eq_norm_smul_single w
  have hrot :
      ∫ ξ, ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-s) ∂(unitSphereMeasure n) =
        ∫ ξ, ‖1 - (‖w‖ : ℂ) * (ξ : EuclideanSpace ℂ (Fin n)) 0‖ ^ (-s)
          ∂(unitSphereMeasure n) := by
    rw [← integral_unitSphereMeasure_linearIsometryEquiv U.symm
      (fun x : EuclideanSpace ℂ (Fin n) ↦ ‖1 - ⟪w, x⟫_ℂ‖ ^ (-s))]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    have hinner : ⟪w, U.symm (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ =
        (‖w‖ : ℂ) * (ξ : EuclideanSpace ℂ (Fin n)) 0 := by
      calc ⟪w, U.symm (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ
          = ⟪U w, U (U.symm (ξ : EuclideanSpace ℂ (Fin n)))⟫_ℂ := (U.inner_map_map _ _).symm
        _ = ⟪(‖w‖ : ℂ) • EuclideanSpace.single 0 1, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ := by
            rw [hU, LinearIsometryEquiv.apply_symm_apply]
        _ = (‖w‖ : ℂ) * (ξ : EuclideanSpace ℂ (Fin n)) 0 := by
            rw [inner_smul_left, EuclideanSpace.inner_single_left]; simp
    dsimp only; rw [hinner]
  rw [hrot]
  set c : ℕ → ℝ := fun k ↦ Real.Gamma ((k : ℝ) + s / 2) / ((k.factorial : ℝ) * Real.Gamma (s / 2))
  have hc_nn : ∀ k, 0 ≤ c k := fun k ↦ by
    dsimp only [c]
    have h1 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + s / 2)
    have h2 : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have h3 := Real.Gamma_pos_of_pos ha
    positivity
  set S : ℕ → sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℂ := fun N ξ ↦
    ∑ k ∈ Finset.range N, ((c k * ‖w‖ ^ k : ℝ) : ℂ) * ((ξ : EuclideanSpace ℂ (Fin n)) 0) ^ k
  have hreal_sum : HasSum (fun k : ℕ ↦ c k * ‖w‖ ^ k) ((1 - ‖w‖) ^ (-(s / 2))) :=
    hasSum_gamma_binomial_real ha (by rwa [abs_of_nonneg hr_nn])
  have hcontS : ∀ N, Continuous (S N) := fun N ↦ by
    dsimp only [S]
    fun_prop
  have hξ0_le : ∀ ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      ‖(ξ : EuclideanSpace ℂ (Fin n)) 0‖ ≤ 1 := fun ξ ↦
    (PiLp.norm_apply_le _ 0).trans_eq (norm_eq_of_mem_sphere ξ)
  have hS_bound : ∀ N, ∀ ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      ‖‖S N ξ‖ ^ 2‖ ≤ ((1 - ‖w‖) ^ (-(s / 2))) ^ 2 := by
    intro N ξ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hnorm_S : ‖S N ξ‖ ≤ (1 - ‖w‖) ^ (-(s / 2)) := by
      calc ‖S N ξ‖
          ≤ ∑ k ∈ Finset.range N,
              ‖((c k * ‖w‖ ^ k : ℝ) : ℂ) * ((ξ : EuclideanSpace ℂ (Fin n)) 0) ^ k‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range N, c k * ‖w‖ ^ k := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (mul_nonneg (hc_nn k) (pow_nonneg hr_nn k)), norm_pow]
            exact mul_le_of_le_one_right (mul_nonneg (hc_nn k) (pow_nonneg hr_nn k))
              (pow_le_one₀ (norm_nonneg _) (hξ0_le ξ))
        _ ≤ (1 - ‖w‖) ^ (-(s / 2)) :=
            (hreal_sum.summable.sum_le_tsum (Finset.range N)
              fun k _ ↦ mul_nonneg (hc_nn k) (pow_nonneg hr_nn k)).trans_eq hreal_sum.tsum_eq
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm_S 2
  have hS_lim : ∀ ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      Tendsto (fun N ↦ ‖S N ξ‖ ^ 2) atTop
        (𝓝 (‖1 - (‖w‖ : ℂ) * (ξ : EuclideanSpace ℂ (Fin n)) 0‖ ^ (-s))) := by
    intro ξ
    set z : ℂ := (‖w‖ : ℂ) * (ξ : EuclideanSpace ℂ (Fin n)) 0
    have hz : ‖z‖ < 1 := by
      dsimp only [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_nn]
      exact (mul_le_of_le_one_right hr_nn (hξ0_le ξ)).trans_lt hr_lt
    have h1z_ne : 1 - z ≠ 0 := fun h0 ↦ by
      have : z = 1 := (sub_eq_zero.mp h0).symm
      rw [this, norm_one] at hz; exact lt_irrefl 1 hz
    have hS_eq : ∀ N, S N ξ = ∑ k ∈ Finset.range N, ((c k : ℝ) : ℂ) * z ^ k := fun N ↦ by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [z]; rw [mul_pow, Complex.ofReal_mul, Complex.ofReal_pow]; ring
    have hnorm_lim : Tendsto (fun N ↦ ‖S N ξ‖ ^ 2) atTop
        (𝓝 (‖1 / (1 - z) ^ ((s / 2 : ℝ) : ℂ)‖ ^ 2)) := by
      simp_rw [hS_eq]
      exact ((hasSum_gamma_binomial_complex ha hz).tendsto_sum_nat.norm).pow 2
    have htarget : ‖1 / (1 - z) ^ ((s / 2 : ℝ) : ℂ)‖ ^ 2 = ‖1 - z‖ ^ (-s) := by
      rw [one_div, norm_inv, norm_cpow_ofReal_of_ne_zero h1z_ne (s / 2),
        ← Real.rpow_neg (norm_nonneg _), ← Real.rpow_natCast,
        ← Real.rpow_mul (norm_nonneg _)]
      congr 1; push_cast; ring
    rwa [htarget] at hnorm_lim
  have hS_int : ∀ N,
      ∫ ξ, ‖S N ξ‖ ^ 2 ∂(unitSphereMeasure n) =
        ∑ k ∈ Finset.range N,
          ((Real.Gamma n / Real.Gamma (s / 2) ^ 2) *
            forelliRudinCoeff n s k * ‖w‖ ^ (2 * k)) := by
    intro N
    have hsq_re : ∀ ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ‖S N ξ‖ ^ 2 = (S N ξ * star (S N ξ)).re := fun ξ ↦ by
      have h := Complex.mul_conj (S N ξ)
      rw [Complex.normSq_eq_norm_sq] at h
      have hre := congrArg Complex.re h
      rw [Complex.ofReal_re] at hre
      exact hre.symm
    have hpair_int : ∀ j k : ℕ,
        Integrable (fun ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
          (((c j * ‖w‖ ^ j) * (c k * ‖w‖ ^ k) : ℝ) : ℂ) *
            (((ξ : EuclideanSpace ℂ (Fin n)) 0) ^ j *
              star (((ξ : EuclideanSpace ℂ (Fin n)) 0) ^ k))) (unitSphereMeasure n) := fun j k ↦
      Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
    have hexpand : ∀ ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        S N ξ * star (S N ξ) =
          ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
            (((c j * ‖w‖ ^ j) * (c k * ‖w‖ ^ k) : ℝ) : ℂ) *
              (((ξ : EuclideanSpace ℂ (Fin n)) 0) ^ j *
                star (((ξ : EuclideanSpace ℂ (Fin n)) 0) ^ k)) := by
      intro ξ
      dsimp only [S]
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [star_mul, Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    have hprod_int : Integrable (fun ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        S N ξ * star (S N ξ)) (unitSphereMeasure n) :=
      ((hcontS N).mul (continuous_star.comp (hcontS N))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hcmplx :
        ∫ ξ, S N ξ * star (S N ξ) ∂(unitSphereMeasure n) =
          ∑ k ∈ Finset.range N,
            (((c k * ‖w‖ ^ k) ^ 2 *
              (Real.Gamma ((k : ℝ) + 1) * Real.Gamma n / Real.Gamma ((k : ℝ) + n)) : ℝ) : ℂ) := by
      simp_rw [hexpand]
      rw [integral_sum_range N fun j _ ↦
        (Continuous.integrable_of_hasCompactSupport (by fun_prop)
          (HasCompactSupport.of_compactSpace _))]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [integral_sum_range N fun k _ ↦ hpair_int j k, Finset.sum_eq_single j]
      · rw [integral_const_mul]
        have hdiag :
            ∫ ξ, ((ξ : EuclideanSpace ℂ (Fin n)) 0) ^ j *
                star (((ξ : EuclideanSpace ℂ (Fin n)) 0) ^ j) ∂(unitSphereMeasure n) =
              ((Real.Gamma ((j : ℝ) + 1) * Real.Gamma n / Real.Gamma ((j : ℝ) + n) : ℝ) : ℂ) := by
          have hpt : ∀ ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
              ((ξ : EuclideanSpace ℂ (Fin n)) 0) ^ j *
                  star (((ξ : EuclideanSpace ℂ (Fin n)) 0) ^ j) =
                ((‖(ξ : EuclideanSpace ℂ (Fin n)) 0‖ ^ (2 * j) : ℝ) : ℂ) := fun ξ ↦ by
            have h := Complex.mul_conj (((ξ : EuclideanSpace ℂ (Fin n)) 0) ^ j)
            rw [Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul, mul_comm j 2] at h
            simpa using h
          simp_rw [hpt]
          have hreal_int : Integrable (fun ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
              ‖(ξ : EuclideanSpace ℂ (Fin n)) 0‖ ^ (2 * j)) (unitSphereMeasure n) :=
            Continuous.integrable_of_hasCompactSupport (by fun_prop)
              (HasCompactSupport.of_compactSpace _)
          rw [show (fun ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
              ((‖(ξ : EuclideanSpace ℂ (Fin n)) 0‖ ^ (2 * j) : ℝ) : ℂ)) =
              (fun ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
                Complex.ofRealCLM (‖(ξ : EuclideanSpace ℂ (Fin n)) 0‖ ^ (2 * j))) from rfl,
            ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hreal_int]
          simp only [Complex.ofRealCLM_apply]
          rw [integral_unitSphereMeasure_norm_coord_pow_eq_gamma n j]
        rw [hdiag, ← Complex.ofReal_mul]; congr 1; ring
      · intro k _ hkj
        rw [integral_const_mul,
          integral_unitSphereMeasure_coord_pow_mul_conj_eq_zero n hkj.symm, mul_zero]
      · intro hjn; exact absurd hj hjn
    have hre_int :
        ∫ ξ, ‖S N ξ‖ ^ 2 ∂(unitSphereMeasure n) =
          (∫ ξ, S N ξ * star (S N ξ) ∂(unitSphereMeasure n)).re := by
      simp_rw [hsq_re]
      exact ContinuousLinearMap.integral_comp_comm Complex.reCLM hprod_int
    rw [hre_int, hcmplx, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.ofReal_re]
    dsimp only [c, forelliRudinCoeff]
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hga : Real.Gamma (s / 2) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hgkn : Real.Gamma ((k : ℝ) + (n : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    rw [Real.Gamma_nat_eq_factorial k, mul_pow, ← pow_mul, mul_comm k 2]
    field_simp [hkf, hga, hgkn]
  have hdct :
      Tendsto (fun N ↦ ∫ ξ, ‖S N ξ‖ ^ 2 ∂(unitSphereMeasure n)) atTop
        (𝓝 (∫ ξ, ‖1 - (‖w‖ : ℂ) * (ξ : EuclideanSpace ℂ (Fin n)) 0‖ ^ (-s)
          ∂(unitSphereMeasure n))) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ ((1 - ‖w‖) ^ (-(s / 2))) ^ 2)
      (fun N ↦ ((hcontS N).norm.pow 2).aestronglyMeasurable) (integrable_const _)
      (fun N ↦ ae_of_all _ (hS_bound N)) (ae_of_all _ hS_lim)
  simp_rw [hS_int] at hdct
  have hhasSum :
      HasSum (fun k : ℕ ↦ (Real.Gamma n / Real.Gamma (s / 2) ^ 2) *
        forelliRudinCoeff n s k * ‖w‖ ^ (2 * k))
        (∫ ξ, ‖1 - (‖w‖ : ℂ) * (ξ : EuclideanSpace ℂ (Fin n)) 0‖ ^ (-s)
          ∂(unitSphereMeasure n)) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ mul_nonneg (mul_nonneg
      (div_nonneg (Real.Gamma_pos_of_pos hn).le (sq_nonneg _))
      (forelliRudinCoeff_pos hs k).le) (pow_nonneg hr_nn _)) _).mpr hdct
  rw [← hhasSum.tsum_eq]
  simp_rw [mul_assoc]
  rw [tsum_mul_left]
  rfl

/-- Positive-exponent single-point Forelli–Rudin estimate on `S_n` (`n ≠ 0`, `c > 0`, Rudin
Proposition 1.4.10): `∫ ξ, ‖1 - ⟪w, ξ⟫_ℂ‖ ^ (-(n + c)) ∂σ ≍ (1 - ‖w‖ ^ 2) ^ (-c)` uniformly
for `w ∈ B_n`. -/
theorem forelliRudin_sphere_pos {n : ℕ} [NeZero n] {c : ℝ} (hc : 0 < c) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      C₁ * (1 - ‖w‖ ^ 2) ^ (-c) ≤
        ∫ ξ, ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-((n : ℝ) + c))
          ∂(unitSphereMeasure n) ∧
      ∫ ξ, ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-((n : ℝ) + c))
          ∂(unitSphereMeasure n) ≤
        C₂ * (1 - ‖w‖ ^ 2) ^ (-c) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))
  have hnc : 0 < (n : ℝ) + c := by linarith
  set A : ℝ := Real.Gamma n / Real.Gamma (((n : ℝ) + c) / 2) ^ 2
  have hA : 0 < A :=
    div_pos (Real.Gamma_pos_of_pos hn) (sq_pos_of_pos (Real.Gamma_pos_of_pos (by positivity)))
  set b : ℕ → ℝ := fun k ↦ Real.Gamma ((k : ℝ) + c) / ((k.factorial : ℝ) * Real.Gamma c)
  have hb_pos : ∀ k, 0 < b k := fun k ↦ by
    dsimp only [b]
    have h1 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + c)
    have h2 : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have h3 := Real.Gamma_pos_of_pos hc
    positivity
  set u : ℕ → ℝ := fun k ↦ forelliRudinCoeff n ((n : ℝ) + c) k / b k
  have hu_pos : ∀ k, 0 < u k := fun k ↦ div_pos (forelliRudinCoeff_pos hnc k) (hb_pos k)
  set D : ℝ := ((n : ℝ) - c) ^ 2 / 4
  have hD : 0 ≤ D := by positivity
  have hu_step : ∀ k, u (k + 1) = (1 + D / (((k : ℝ) + n) * ((k : ℝ) + c))) * u k := by
    intro k
    have hb_succ : b (k + 1) = (((k : ℝ) + c) / ((k : ℝ) + 1)) * b k := by
      dsimp only [b]
      have hkc : (k : ℝ) + c ≠ 0 := by positivity
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hgc : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc).ne'
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        show (k : ℝ) + 1 + c = ((k : ℝ) + c) + 1 by ring, Real.Gamma_add_one hkc]
      field_simp [hkc, hk1, hkf, hgc]
    dsimp only [u, D]
    rw [forelliRudinCoeff_succ hnc k, hb_succ]
    have hkn : (k : ℝ) + n ≠ 0 := by positivity
    have hkc : (k : ℝ) + c ≠ 0 := by positivity
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hkn, hkc, hk1, (hb_pos k).ne']; ring
  have hu_low : ∀ k, u 0 ≤ u k := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [hu_step k]
      have hge1 : 1 ≤ 1 + D / (((k : ℝ) + n) * ((k : ℝ) + c)) := by
        have hnn : 0 ≤ D / (((k : ℝ) + n) * ((k : ℝ) + c)) := by positivity
        linarith
      exact ih.trans (le_mul_of_one_le_left (hu_pos k).le hge1)
  set M : ℝ := u 0 * Real.exp (D * (((n : ℝ) * c)⁻¹ + 1))
  have hM : 0 < M := mul_pos (hu_pos 0) (Real.exp_pos _)
  have hu_up : ∀ k, u k ≤ M := by
    intro k
    have hprod := exp_prod_bound (f := u)
      (a := fun j ↦ D / (((j : ℝ) + n) * ((j : ℝ) + c))) (fun j ↦ by
      rw [hu_step j]
      exact mul_le_mul_of_nonneg_right
        (by simpa [add_comm] using Real.add_one_le_exp (D / (((j : ℝ) + n) * ((j : ℝ) + c))))
        (hu_pos j).le) k
    have hsum_le : ∑ j ∈ Finset.range k, D / (((j : ℝ) + n) * ((j : ℝ) + c)) ≤
        D * (((n : ℝ) * c)⁻¹ + 1) := by
      simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hD
      cases k with
      | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
      | succ k =>
        rw [Finset.sum_range_succ', Nat.cast_zero, zero_add, zero_add, add_comm]
        have htail : ∑ j ∈ Finset.range k, ((((j + 1 : ℕ) : ℝ) + n) * (((j + 1 : ℕ) : ℝ) + c))⁻¹ ≤
            ∑ j ∈ Finset.range k, (((j : ℝ) + 1) * ((j : ℝ) + 2))⁻¹ := by
          refine Finset.sum_le_sum fun j _ ↦ inv_anti₀ (by positivity) ?_
          have h1 : (j : ℝ) + 2 ≤ ((j + 1 : ℕ) : ℝ) + n := by push_cast; linarith
          have h2 : (j : ℝ) + 1 ≤ ((j + 1 : ℕ) : ℝ) + c := by push_cast; linarith
          nlinarith [mul_le_mul h2 h1 (by positivity) (by positivity)]
        linarith [htail, telescoping_inv_mul_succ k]
    exact hprod.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_le) (hu_pos 0).le)
  refine ⟨A * u 0, mul_pos hA (hu_pos 0), A * M, mul_pos hA hM, fun w hw ↦ ?_⟩
  rw [integral_unitSphereMeasure_inv_rpow_eq_tsum hnc hw]
  have hnorm_lt : ‖w‖ ^ 2 < 1 := by
    have h1 : ‖w‖ < 1 := by simpa [mem_ball_zero_iff] using hw
    nlinarith [norm_nonneg w]
  have hsum_b : HasSum (fun k : ℕ ↦ b k * (‖w‖ ^ 2) ^ k) ((1 - ‖w‖ ^ 2) ^ (-c)) :=
    hasSum_gamma_binomial_real hc (by rwa [abs_of_nonneg (sq_nonneg ‖w‖)])
  have hpow_eq : ∀ k : ℕ, ‖w‖ ^ (2 * k) = (‖w‖ ^ 2) ^ k := fun k ↦ pow_mul ‖w‖ 2 k
  have hsum_a : Summable (fun k : ℕ ↦ forelliRudinCoeff n ((n : ℝ) + c) k * ‖w‖ ^ (2 * k)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (forelliRudinCoeff_pos hnc k).le
      (pow_nonneg (norm_nonneg w) _)) (fun k ↦ ?_) (hsum_b.summable.mul_left M)
    rw [hpow_eq k, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (hb_pos k)).mp (hu_up k))
      (pow_nonneg (sq_nonneg ‖w‖) k)
  have hlow_tsum : u 0 * (1 - ‖w‖ ^ 2) ^ (-c) ≤
      ∑' k : ℕ, forelliRudinCoeff n ((n : ℝ) + c) k * ‖w‖ ^ (2 * k) := by
    rw [← hsum_b.tsum_eq, ← tsum_mul_left]
    refine (hsum_b.summable.mul_left (u 0)).tsum_le_tsum (fun k ↦ ?_) hsum_a
    rw [hpow_eq k, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (hb_pos k)).mp (hu_low k))
      (pow_nonneg (sq_nonneg ‖w‖) k)
  have hup_tsum : ∑' k : ℕ, forelliRudinCoeff n ((n : ℝ) + c) k * ‖w‖ ^ (2 * k) ≤
      M * (1 - ‖w‖ ^ 2) ^ (-c) := by
    rw [← hsum_b.tsum_eq, ← tsum_mul_left]
    refine hsum_a.tsum_le_tsum (fun k ↦ ?_) (hsum_b.summable.mul_left M)
    rw [hpow_eq k, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (hb_pos k)).mp (hu_up k))
      (pow_nonneg (sq_nonneg ‖w‖) k)
  change A * u 0 * (1 - ‖w‖ ^ 2) ^ (-c) ≤
      A * ∑' k : ℕ, forelliRudinCoeff n ((n : ℝ) + c) k * ‖w‖ ^ (2 * k) ∧
    A * ∑' k : ℕ, forelliRudinCoeff n ((n : ℝ) + c) k * ‖w‖ ^ (2 * k) ≤
      A * M * (1 - ‖w‖ ^ 2) ^ (-c)
  exact ⟨by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlow_tsum hA.le,
    by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hup_tsum hA.le⟩

/-- Critical-exponent (`s = n`) single-point Forelli–Rudin estimate on `S_n` (`n ≠ 0`, Rudin
Proposition 1.4.10):
`∫ ξ, ‖1 - ⟪w, ξ⟫_ℂ‖ ^ (-n) ∂σ ≍ log (exp 1 / (1 - ‖w‖ ^ 2))` uniformly for `w ∈ B_n`. -/
theorem forelliRudin_sphere_zero {n : ℕ} [NeZero n] :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      C₁ * Real.log (Real.exp 1 / (1 - ‖w‖ ^ 2)) ≤
        ∫ ξ, ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-(n : ℝ))
          ∂(unitSphereMeasure n) ∧
      ∫ ξ, ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-(n : ℝ))
          ∂(unitSphereMeasure n) ≤
        C₂ * Real.log (Real.exp 1 / (1 - ‖w‖ ^ 2)) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))
  set A : ℝ := Real.Gamma n / Real.Gamma ((n : ℝ) / 2) ^ 2
  have hA : 0 < A :=
    div_pos (Real.Gamma_pos_of_pos hn) (sq_pos_of_pos (Real.Gamma_pos_of_pos (by positivity)))
  set v : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1) * forelliRudinCoeff n n (m + 1)
  have hv_pos : ∀ m, 0 < v m := fun m ↦ mul_pos (by positivity) (forelliRudinCoeff_pos hn (m + 1))
  set D : ℝ := (n : ℝ) ^ 2 / 4
  have hD : 0 ≤ D := by positivity
  have hv_step : ∀ m, v (m + 1) = (1 + D / (((m : ℝ) + 1) * ((m : ℝ) + 1 + n))) * v m := by
    intro m
    dsimp only [v, D]
    rw [forelliRudinCoeff_succ hn (m + 1)]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hm2 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
    have hmn : (m : ℝ) + 1 + n ≠ 0 := by positivity
    push_cast; field_simp [hm1, hm2, hmn]; ring
  have hv_low : ∀ m, v 0 ≤ v m := fun m ↦ by
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      rw [hv_step m]
      have hge1 : 1 ≤ 1 + D / (((m : ℝ) + 1) * ((m : ℝ) + 1 + n)) := by
        have hnn : 0 ≤ D / (((m : ℝ) + 1) * ((m : ℝ) + 1 + n)) := by positivity
        linarith
      exact ih.trans (le_mul_of_one_le_left (hv_pos m).le hge1)
  set M₁ : ℝ := v 0 * Real.exp D
  have hM₁ : 0 < M₁ := mul_pos (hv_pos 0) (Real.exp_pos D)
  have hv_up : ∀ m, v m ≤ M₁ := by
    intro m
    have hprod := exp_prod_bound (f := v) (fun j ↦ by
      rw [hv_step j]
      have hle_den : ((j : ℝ) + 1) * ((j : ℝ) + 2) ≤ ((j : ℝ) + 1) * ((j : ℝ) + 1 + n) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h1 : D / (((j : ℝ) + 1) * ((j : ℝ) + 1 + n)) ≤
          D * (((j : ℝ) + 1) * ((j : ℝ) + 2))⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hle_den) hD
      exact mul_le_mul_of_nonneg_right
        ((by linarith : 1 + D / (((j : ℝ) + 1) * ((j : ℝ) + 1 + n)) ≤
            D * (((j : ℝ) + 1) * ((j : ℝ) + 2))⁻¹ + 1).trans (Real.add_one_le_exp _))
        (hv_pos j).le) m
    refine hprod.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hv_pos 0).le)
    rw [← Finset.mul_sum]
    simpa [mul_one] using mul_le_mul_of_nonneg_left (telescoping_inv_mul_succ m) hD
  set cmin : ℝ := min (forelliRudinCoeff n n 0) (v 0)
  set cmax : ℝ := max (forelliRudinCoeff n n 0) M₁
  have hcmin : 0 < cmin := lt_min (forelliRudinCoeff_pos hn 0) (hv_pos 0)
  have hcmax : 0 < cmax := lt_max_of_lt_left (forelliRudinCoeff_pos hn 0)
  refine ⟨A * cmin, mul_pos hA hcmin, A * cmax, mul_pos hA hcmax, fun w hw ↦ ?_⟩
  rw [integral_unitSphereMeasure_inv_rpow_eq_tsum hn hw]
  set x : ℝ := ‖w‖ ^ 2
  have hx_nn : 0 ≤ x := sq_nonneg ‖w‖
  have hx_lt : x < 1 := by
    have h1 : ‖w‖ < 1 := by simpa [mem_ball_zero_iff] using hw
    dsimp only [x]; nlinarith [norm_nonneg w]
  have h1x : 0 < 1 - x := sub_pos.mpr hx_lt
  have hlog_eq : Real.log (Real.exp 1 / (1 - x)) = 1 + (-Real.log (1 - x)) := by
    rw [Real.log_div (Real.exp_pos 1).ne' h1x.ne', Real.log_exp]; ring
  have hlog_sum : HasSum (fun m : ℕ ↦ x ^ (m + 1) / ((m : ℝ) + 1)) (-Real.log (1 - x)) :=
    Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg hx_nn])
  have hpow_eq : ∀ k : ℕ, ‖w‖ ^ (2 * k) = x ^ k := fun k ↦ pow_mul ‖w‖ 2 k
  have htail_summable : Summable (fun m : ℕ ↦ forelliRudinCoeff n n (m + 1) * x ^ (m + 1)) := by
    refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (forelliRudinCoeff_pos hn (m + 1)).le
      (pow_nonneg hx_nn _)) (fun m ↦ ?_) (hlog_sum.summable.mul_left M₁)
    have hle : forelliRudinCoeff n n (m + 1) ≤ M₁ / ((m : ℝ) + 1) :=
      (le_div_iff₀' (by positivity)).mpr (hv_up m)
    calc forelliRudinCoeff n n (m + 1) * x ^ (m + 1)
        ≤ (M₁ / ((m : ℝ) + 1)) * x ^ (m + 1) := mul_le_mul_of_nonneg_right hle (pow_nonneg hx_nn _)
      _ = M₁ * (x ^ (m + 1) / ((m : ℝ) + 1)) := by ring
  have hfull_summable : Summable (fun k : ℕ ↦ forelliRudinCoeff n n k * x ^ k) :=
    (summable_nat_add_iff 1).mp htail_summable
  have hsplit : ∑' k : ℕ, forelliRudinCoeff n n k * ‖w‖ ^ (2 * k) =
      forelliRudinCoeff n n 0 + ∑' m : ℕ, forelliRudinCoeff n n (m + 1) * x ^ (m + 1) := by
    simp_rw [hpow_eq]; rw [hfull_summable.tsum_eq_zero_add]; simp
  have htail_low : v 0 * (-Real.log (1 - x)) ≤
      ∑' m : ℕ, forelliRudinCoeff n n (m + 1) * x ^ (m + 1) := by
    rw [← hlog_sum.tsum_eq, ← tsum_mul_left]
    refine (hlog_sum.summable.mul_left (v 0)).tsum_le_tsum (fun m ↦ ?_) htail_summable
    have hge : v 0 / ((m : ℝ) + 1) ≤ forelliRudinCoeff n n (m + 1) :=
      (div_le_iff₀' (by positivity)).mpr (hv_low m)
    calc v 0 * (x ^ (m + 1) / ((m : ℝ) + 1))
        = (v 0 / ((m : ℝ) + 1)) * x ^ (m + 1) := by ring
      _ ≤ forelliRudinCoeff n n (m + 1) * x ^ (m + 1) :=
          mul_le_mul_of_nonneg_right hge (pow_nonneg hx_nn _)
  have htail_up : ∑' m : ℕ, forelliRudinCoeff n n (m + 1) * x ^ (m + 1) ≤
      M₁ * (-Real.log (1 - x)) := by
    rw [← hlog_sum.tsum_eq, ← tsum_mul_left]
    refine htail_summable.tsum_le_tsum (fun m ↦ ?_) (hlog_sum.summable.mul_left M₁)
    have hle : forelliRudinCoeff n n (m + 1) ≤ M₁ / ((m : ℝ) + 1) :=
      (le_div_iff₀' (by positivity)).mpr (hv_up m)
    calc forelliRudinCoeff n n (m + 1) * x ^ (m + 1)
        ≤ (M₁ / ((m : ℝ) + 1)) * x ^ (m + 1) := mul_le_mul_of_nonneg_right hle (pow_nonneg hx_nn _)
      _ = M₁ * (x ^ (m + 1) / ((m : ℝ) + 1)) := by ring
  have hneg_log_nn : 0 ≤ -Real.log (1 - x) := by
    linarith [Real.log_nonpos h1x.le (by linarith)]
  have hsum_low : cmin * Real.log (Real.exp 1 / (1 - x)) ≤
      ∑' k : ℕ, forelliRudinCoeff n n k * ‖w‖ ^ (2 * k) := by
    rw [hlog_eq, hsplit]
    have h2 : cmin * (-Real.log (1 - x)) ≤ v 0 * (-Real.log (1 - x)) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hneg_log_nn
    linarith [min_le_left (forelliRudinCoeff n n 0) (v 0)]
  have hsum_up : ∑' k : ℕ, forelliRudinCoeff n n k * ‖w‖ ^ (2 * k) ≤
      cmax * Real.log (Real.exp 1 / (1 - x)) := by
    rw [hlog_eq, hsplit]
    have h2 : M₁ * (-Real.log (1 - x)) ≤ cmax * (-Real.log (1 - x)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hneg_log_nn
    linarith [le_max_left (forelliRudinCoeff n n 0) M₁]
  change A * cmin * Real.log (Real.exp 1 / (1 - x)) ≤
      A * ∑' k : ℕ, forelliRudinCoeff n n k * ‖w‖ ^ (2 * k) ∧
    A * ∑' k : ℕ, forelliRudinCoeff n n k * ‖w‖ ^ (2 * k) ≤
      A * cmax * Real.log (Real.exp 1 / (1 - x))
  exact ⟨by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum_low hA.le,
    by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum_up hA.le⟩

/-- Subcritical-exponent (`0 ≤ s < n`) single-point Forelli–Rudin estimate on `S_n` (`n ≠ 0`, Rudin
Proposition 1.4.10): `∫ ξ, ‖1 - ⟪w, ξ⟫_ℂ‖ ^ (-s) ∂σ` is uniformly bounded above and below by
positive constants for `w ∈ B_n`. -/
theorem forelliRudin_sphere_lt {n : ℕ} [NeZero n] {s : ℝ} (hs0 : 0 ≤ s) (hsn : s < n) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      C₁ ≤ ∫ ξ, ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-s) ∂(unitSphereMeasure n) ∧
      ∫ ξ, ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-s) ∂(unitSphereMeasure n) ≤ C₂ := by
  rcases hs0.eq_or_lt with rfl | hs
  · exact ⟨1, one_pos, 1, one_pos, fun _ _ ↦ by simp [Measure.real_def]⟩
  · have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    set A : ℝ := Real.Gamma n / Real.Gamma (s / 2) ^ 2
    have hA : 0 < A :=
      div_pos (Real.Gamma_pos_of_pos hn) (sq_pos_of_pos (Real.Gamma_pos_of_pos (by positivity)))
    set p : ℝ := 1 + ((n : ℝ) - s) / 2
    have hp : 1 < p := by dsimp only [p]; linarith
    have hp_pos : 0 < p := by linarith
    set W : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ p * forelliRudinCoeff n s k
    have hW_pos : ∀ k, 0 < W k := fun k ↦
      mul_pos (Real.rpow_pos_of_pos (by positivity) p) (forelliRudinCoeff_pos hs k)
    obtain ⟨K₀, hK₀⟩ :=
      exists_nat_ge ((p * (n : ℝ) - (n : ℝ) + s ^ 2 / 4) / (((n : ℝ) - s) / 2))
    have hW_dec : ∀ k, K₀ ≤ k → W (k + 1) ≤ W k := by
      intro k hk
      have h1 : (((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) = 1 + ((k : ℝ) + 1)⁻¹ := by
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        push_cast; field_simp [hk1]
      have hpow_le : (((k + 1 : ℕ) : ℝ) + 1) ^ p / ((k : ℝ) + 1) ^ p ≤
          Real.exp (p / ((k : ℝ) + 1)) := by
        rw [← Real.div_rpow (by positivity) (by positivity), h1]
        have he1 : 1 + ((k : ℝ) + 1)⁻¹ ≤ Real.exp (((k : ℝ) + 1)⁻¹) := by
          simpa [add_comm] using Real.add_one_le_exp (((k : ℝ) + 1)⁻¹)
        calc (1 + ((k : ℝ) + 1)⁻¹) ^ p
            ≤ (Real.exp (((k : ℝ) + 1)⁻¹)) ^ p :=
              Real.rpow_le_rpow (by positivity) he1 hp_pos.le
          _ = Real.exp (p / ((k : ℝ) + 1)) := by rw [← Real.exp_mul, div_eq_mul_inv, mul_comm]
      set y : ℝ := -((((n : ℝ) + 1 - s) * (k : ℝ) + ((n : ℝ) - s ^ 2 / 4)) /
        (((k : ℝ) + 1) * ((k : ℝ) + n)))
      have hratio_le : ((k : ℝ) + s / 2) ^ 2 / (((k : ℝ) + 1) * ((k : ℝ) + n)) ≤ Real.exp y := by
        have hratio_eq : ((k : ℝ) + s / 2) ^ 2 / (((k : ℝ) + 1) * ((k : ℝ) + n)) = y + 1 := by
          dsimp only [y]
          have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
          have hkn : (k : ℝ) + n ≠ 0 := by positivity
          field_simp [hk1, hkn]; ring
        rw [hratio_eq]; exact Real.add_one_le_exp y
      have hexp_nonpos : p / ((k : ℝ) + 1) + y ≤ 0 := by
        dsimp only [y]
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hkn : (0 : ℝ) < (k : ℝ) + n := by positivity
        have hnum : p * ((k : ℝ) + n) -
            (((n : ℝ) + 1 - s) * (k : ℝ) + ((n : ℝ) - s ^ 2 / 4)) ≤ 0 := by
          have hkr : (K₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
          have hK0' : p * (n : ℝ) - (n : ℝ) + s ^ 2 / 4 ≤ (((n : ℝ) - s) / 2) * (K₀ : ℝ) :=
            (div_le_iff₀' (by linarith : 0 < ((n : ℝ) - s) / 2)).mp hK₀
          dsimp only [p] at hK0' ⊢; nlinarith
        have hcomb : p / ((k : ℝ) + 1) -
            (((n : ℝ) + 1 - s) * (k : ℝ) + ((n : ℝ) - s ^ 2 / 4)) /
              (((k : ℝ) + 1) * ((k : ℝ) + n)) =
            (p * ((k : ℝ) + n) - (((n : ℝ) + 1 - s) * (k : ℝ) + ((n : ℝ) - s ^ 2 / 4))) /
              (((k : ℝ) + 1) * ((k : ℝ) + n)) := by
          field_simp [hk1.ne', hkn.ne']
        rw [← sub_eq_add_neg, hcomb]
        exact div_nonpos_of_nonpos_of_nonneg hnum (mul_pos hk1 hkn).le
      have hW_ratio : W (k + 1) / W k ≤ 1 := by
        have hW_eq : W (k + 1) / W k =
            ((((k + 1 : ℕ) : ℝ) + 1) ^ p / ((k : ℝ) + 1) ^ p) *
              (((k : ℝ) + s / 2) ^ 2 / (((k : ℝ) + 1) * ((k : ℝ) + n))) := by
          dsimp only [W]
          rw [forelliRudinCoeff_succ hs k]
          field_simp [(Real.rpow_pos_of_pos (by positivity) p).ne',
            (forelliRudinCoeff_pos hs k).ne']
        rw [hW_eq]
        calc ((((k + 1 : ℕ) : ℝ) + 1) ^ p / ((k : ℝ) + 1) ^ p) *
              (((k : ℝ) + s / 2) ^ 2 / (((k : ℝ) + 1) * ((k : ℝ) + n)))
            ≤ Real.exp (p / ((k : ℝ) + 1)) * Real.exp y :=
              mul_le_mul hpow_le hratio_le (by positivity) (Real.exp_pos _).le
          _ = Real.exp (p / ((k : ℝ) + 1) + y) := (Real.exp_add _ _).symm
          _ ≤ Real.exp 0 := Real.exp_le_exp.mpr hexp_nonpos
          _ = 1 := Real.exp_zero
      exact (div_le_one (hW_pos k)).mp hW_ratio
    have hW_shift : ∀ j, W (K₀ + j) ≤ W K₀ := fun j ↦ by
      induction j with
      | zero => simp
      | succ j ih => exact (hW_dec (K₀ + j) (Nat.le_add_right K₀ j)).trans ih
    have hp_sum : Summable (fun k : ℕ ↦ W K₀ * (((k : ℝ) + 1) ^ p)⁻¹) := by
      have hshift : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ p)⁻¹) :=
        (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hp)
      simpa [Nat.cast_add, Nat.cast_one] using hshift.mul_left (W K₀)
    have ha_sum : Summable (forelliRudinCoeff n s) := by
      refine Summable.of_norm_bounded_eventually_nat hp_sum ?_
      filter_upwards [eventually_ge_atTop K₀] with k hk
      rw [Real.norm_of_nonneg (forelliRudinCoeff_pos hs k).le]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      have h1 : forelliRudinCoeff n s (K₀ + j) * (((K₀ + j : ℕ) : ℝ) + 1) ^ p ≤ W K₀ := by
        simpa [W, mul_comm] using hW_shift j
      exact (le_mul_inv_iff₀ (Real.rpow_pos_of_pos (by positivity) p)).mpr h1
    have htsum_pos : 0 < ∑' k : ℕ, forelliRudinCoeff n s k :=
      lt_of_lt_of_le (forelliRudinCoeff_pos hs 0)
        (ha_sum.le_tsum 0 fun k _ ↦ (forelliRudinCoeff_pos hs k).le)
    refine ⟨1, one_pos, A * ∑' k : ℕ, forelliRudinCoeff n s k, mul_pos hA htsum_pos, fun w hw ↦ ?_⟩
    rw [integral_unitSphereMeasure_inv_rpow_eq_tsum hs hw]
    have hr_lt : ‖w‖ < 1 := by simpa [mem_ball_zero_iff] using hw
    have hw_sum : Summable (fun k : ℕ ↦ forelliRudinCoeff n s k * ‖w‖ ^ (2 * k)) :=
      Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (forelliRudinCoeff_pos hs k).le (pow_nonneg (norm_nonneg w) _))
        (fun k ↦ mul_le_of_le_one_right (forelliRudinCoeff_pos hs k).le
          (pow_le_one₀ (norm_nonneg w) hr_lt.le))
        ha_sum
    change 1 ≤ A * ∑' k : ℕ, forelliRudinCoeff n s k * ‖w‖ ^ (2 * k) ∧
      A * ∑' k : ℕ, forelliRudinCoeff n s k * ‖w‖ ^ (2 * k) ≤
        A * ∑' k : ℕ, forelliRudinCoeff n s k
    constructor
    · have h0 : forelliRudinCoeff n s 0 ≤ ∑' k : ℕ, forelliRudinCoeff n s k * ‖w‖ ^ (2 * k) := by
        simpa using hw_sum.le_tsum 0 (fun k _ ↦
          mul_nonneg (forelliRudinCoeff_pos hs k).le (pow_nonneg (norm_nonneg w) _))
      have hA0 : A * forelliRudinCoeff n s 0 = 1 := by
        dsimp only [A, forelliRudinCoeff]
        simp only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul]
        have hgn : Real.Gamma (n : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hn).ne'
        have hgs : Real.Gamma (s / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
        field_simp [hgn, hgs]
      calc (1 : ℝ) = A * forelliRudinCoeff n s 0 := hA0.symm
        _ ≤ A * ∑' k : ℕ, forelliRudinCoeff n s k * ‖w‖ ^ (2 * k) :=
            mul_le_mul_of_nonneg_left h0 hA.le
    · exact mul_le_mul_of_nonneg_left
        (hw_sum.tsum_le_tsum (fun k ↦ mul_le_of_le_one_right (forelliRudinCoeff_pos hs k).le
          (pow_le_one₀ (norm_nonneg w) hr_lt.le)) ha_sum) hA.le

/-- Weighted ball Forelli–Rudin estimate on `B_n` (`n ≠ 0`, `c > 0`, `δ > -1`, Rudin
Proposition 1.4.10):
`∫ u, (1 - ‖u‖ ^ 2) ^ δ / ‖1 - ⟪w, u⟫_ℂ‖ ^ (n + 1 + δ + c) ∂v ≍ (1 - ‖w‖ ^ 2) ^ (-c)`
uniformly for `w ∈ B_n`. -/
theorem forelliRudin_ball_pos {n : ℕ} [NeZero n] {c δ : ℝ} (hc : 0 < c) (hδ : -1 < δ) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      C₁ * (1 - ‖w‖ ^ 2) ^ (-c) ≤
        ∫ u, (1 - ‖u‖ ^ 2) ^ δ / ‖1 - ⟪w, u⟫_ℂ‖ ^ ((n : ℝ) + 1 + δ + c)
          ∂(unitBallVolume n) ∧
      ∫ u, (1 - ‖u‖ ^ 2) ^ δ / ‖1 - ⟪w, u⟫_ℂ‖ ^ ((n : ℝ) + 1 + δ + c)
          ∂(unitBallVolume n) ≤
        C₂ * (1 - ‖w‖ ^ 2) ^ (-c) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hc' : 0 < 1 + δ + c := by linarith
  have hexp_pos : 0 < (n : ℝ) + 1 + δ + c := by linarith
  obtain ⟨A₁, hA₁, A₂, hA₂, hSph⟩ := forelliRudin_sphere_pos (n := n) (c := 1 + δ + c) hc'
  obtain ⟨B₁, hB₁, B₂, hB₂, hSW⟩ :=
    shieldsWilliams_radial_integral_pow_sq (n := n) (a := δ) (b := 1 + δ + c) hδ (by linarith)
  refine ⟨2 * (n : ℝ) * A₁ * B₁, by positivity, 2 * (n : ℝ) * A₂ * B₂, by positivity, fun w hw ↦ ?_⟩
  have hw_lt : ‖w‖ < 1 := by simpa [mem_ball_zero_iff] using hw
  have h1w_pos : 0 < 1 - ‖w‖ := sub_pos.mpr hw_lt
  have hsw_mem : ‖w‖ ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨sq_nonneg ‖w‖, by nlinarith [norm_nonneg w]⟩
  have hwt_int : Integrable (fun u : EuclideanSpace ℂ (Fin n) ↦ (1 - ‖u‖ ^ 2) ^ δ)
      (unitBallVolume n) := by
    have _ : IsProbabilityMeasure (weightedBallVolume n δ) :=
      isProbabilityMeasure_weightedBallVolume n hδ
    have h1 : Integrable (fun _ : EuclideanSpace ℂ (Fin n) ↦ (1 : ℝ)) (weightedBallVolume n δ) :=
      integrable_const (1 : ℝ)
    have h2 := (integrable_weightedBallVolume_iff (n := n) hδ).mp h1
    refine (h2.const_mul (weightedBallNormConst n δ)⁻¹).congr (ae_of_all _ fun u ↦ ?_)
    simp only [smul_eq_mul, mul_one, ← mul_assoc,
      inv_mul_cancel₀ (weightedBallNormConst_pos n hδ).ne', one_mul]
  have hge_ball : ∀ u ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1, 1 - ‖w‖ ≤ ‖1 - ⟪w, u⟫_ℂ‖ :=
    fun u hu ↦ one_sub_norm_le_norm_one_sub_inner (mem_ball_zero_iff.mp hu).le
  have hf_cont : ContinuousOn
      (fun u : EuclideanSpace ℂ (Fin n) ↦
        (1 - ‖u‖ ^ 2) ^ δ / ‖1 - ⟪w, u⟫_ℂ‖ ^ ((n : ℝ) + 1 + δ + c))
      (ball 0 1) :=
    ContinuousOn.div
      (ContinuousOn.rpow_const (continuous_const.sub (continuous_norm.pow 2)).continuousOn
        fun u hu ↦ Or.inl (by
          have hu1 : ‖u‖ < 1 := by simpa [mem_ball_zero_iff] using hu
          nlinarith [norm_nonneg u]))
      (ContinuousOn.rpow_const
        (continuous_const.sub (continuous_const.inner continuous_id)).norm.continuousOn
        fun u hu ↦ Or.inl (h1w_pos.trans_le (hge_ball u hu)).ne')
      fun u hu ↦ (Real.rpow_pos_of_pos (h1w_pos.trans_le (hge_ball u hu)) _).ne'
  have hf_int : Integrable
      (fun u : EuclideanSpace ℂ (Fin n) ↦
        (1 - ‖u‖ ^ 2) ^ δ / ‖1 - ⟪w, u⟫_ℂ‖ ^ ((n : ℝ) + 1 + δ + c))
      (unitBallVolume n) := by
    have hmeas : AEStronglyMeasurable
        (fun u : EuclideanSpace ℂ (Fin n) ↦
          (1 - ‖u‖ ^ 2) ^ δ / ‖1 - ⟪w, u⟫_ℂ‖ ^ ((n : ℝ) + 1 + δ + c))
        (unitBallVolume n) := by
      rw [unitBallVolume_def]
      exact (hf_cont.aestronglyMeasurable measurableSet_ball).smul_measure _
    refine (hwt_int.const_mul ((1 - ‖w‖) ^ ((n : ℝ) + 1 + δ + c))⁻¹).mono' hmeas ?_
    filter_upwards [ae_mem_ball_unitBallVolume n] with u hu
    have hu1 : ‖u‖ < 1 := by simpa [mem_ball_zero_iff] using hu
    have h1u : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg h1u δ)
      (Real.rpow_nonneg (norm_nonneg _) _)), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (Real.rpow_pos_of_pos h1w_pos _)
        (Real.rpow_le_rpow h1w_pos.le (hge_ball u hu) hexp_pos.le))
      (Real.rpow_nonneg h1u δ)
  rw [integral_unitBallVolume_eq_polar hf_int]
  set G : ℝ → ℝ := fun r ↦
    2 * (n : ℝ) * r ^ (2 * n - 1) * (1 - r ^ 2) ^ δ *
      ∫ ξ, ‖1 - ⟪(r : ℂ) • w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-((n : ℝ) + (1 + δ + c)))
        ∂(unitSphereMeasure n)
  have hpol_eq :
      ∫ r in Ioo (0 : ℝ) 1, (2 * (n : ℝ) * r ^ (2 * n - 1)) •
          ∫ ξ, (1 - ‖r • (ξ : EuclideanSpace ℂ (Fin n))‖ ^ 2) ^ δ /
              ‖1 - ⟪w, r • (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ ((n : ℝ) + 1 + δ + c)
            ∂(unitSphereMeasure n) =
        ∫ r in Ioo (0 : ℝ) 1, G r := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    dsimp only [G]
    rw [smul_eq_mul, mul_assoc (2 * (n : ℝ) * r ^ (2 * n - 1))]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    have hnr : ‖r • (ξ : EuclideanSpace ℂ (Fin n))‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere ξ, mul_one, Real.norm_of_nonneg hr.1.le]
    have hinner : ⟪w, r • (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ =
        ⟪(r : ℂ) • w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ := by
      calc ⟪w, r • (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ
          = ⟪w, (r : ℂ) • (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ := by
            rw [← Complex.coe_smul]
        _ = (r : ℂ) * ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ := inner_smul_right _ _ _
        _ = starRingEnd ℂ (r : ℂ) * ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ := by
            rw [Complex.conj_ofReal]
        _ = ⟪(r : ℂ) • w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ := (inner_smul_left _ _ _).symm
    dsimp only
    rw [hnr, hinner, div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _)]
    congr 2; ring
  rw [hpol_eq]
  have hrad_int := integrableOn_Ioo_pow_shieldsWilliams (n := n) (a := δ) (b := 1 + δ + c)
    hδ (by linarith) hsw_mem
  have hge_rw : ∀ r : Ioo (0 : ℝ) 1, ∀ ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      1 - ‖w‖ ≤ ‖1 - ⟪((r : ℝ) : ℂ) • w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ := fun r ξ ↦ by
    have h1 := one_sub_norm_le_norm_one_sub_inner
      (x := ((r : ℝ) : ℂ) • w) (y := (ξ : EuclideanSpace ℂ (Fin n))) (norm_eq_of_mem_sphere ξ).le
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg r.property.1.le] at h1
    nlinarith [r.property.2, norm_nonneg w]
  have hG_meas : AEStronglyMeasurable G (volume.restrict (Ioo 0 1)) := by
    have hsph_cont : Continuous
        (fun r : Ioo (0 : ℝ) 1 ↦
          ∫ ξ, ‖1 - ⟪((r : ℝ) : ℂ) • w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^
              (-((n : ℝ) + (1 + δ + c)))
            ∂(unitSphereMeasure n)) := by
      refine MeasureTheory.continuous_of_dominated
        (bound := fun _ ↦ (1 - ‖w‖) ^ (-((n : ℝ) + (1 + δ + c))))
        (fun r ↦ (Continuous.rpow_const
          (continuous_const.sub (continuous_const.inner continuous_subtypeVal)).norm
          fun ξ ↦ Or.inl (h1w_pos.trans_le (hge_rw r ξ)).ne').aestronglyMeasurable)
        (fun r ↦ ae_of_all _ fun ξ ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact Real.rpow_le_rpow_of_nonpos h1w_pos (hge_rw r ξ) (by linarith))
        (integrable_const _)
        (ae_of_all _ fun ξ ↦ Continuous.rpow_const
          (continuous_const.sub
            (((Complex.continuous_ofReal.comp continuous_subtypeVal).smul continuous_const).inner
              continuous_const)).norm
          fun r ↦ Or.inl (h1w_pos.trans_le (hge_rw r ξ)).ne')
    have hcont_G : ContinuousOn G (Ioo 0 1) :=
      ((continuous_const.mul (continuous_pow (2 * n - 1))).continuousOn.mul
        (ContinuousOn.rpow_const (continuous_const.sub (continuous_pow 2)).continuousOn
          fun r hr ↦ Or.inl (by nlinarith [hr.1, hr.2] : (0 : ℝ) < 1 - r ^ 2).ne')).mul
        (continuousOn_iff_continuous_domRestrict.mpr hsph_cont)
    exact hcont_G.aestronglyMeasurable measurableSet_Ioo
  have hG_bounds : ∀ r ∈ Ioo (0 : ℝ) 1,
      (2 * (n : ℝ) * A₁) * (r ^ (2 * n - 1) * (1 - r ^ 2) ^ δ /
          (1 - r ^ 2 * ‖w‖ ^ 2) ^ (1 + δ + c)) ≤ G r ∧
      G r ≤ (2 * (n : ℝ) * A₂) * (r ^ (2 * n - 1) * (1 - r ^ 2) ^ δ /
          (1 - r ^ 2 * ‖w‖ ^ 2) ^ (1 + δ + c)) := by
    intro r hr
    have hrw_mem : (r : ℂ) • w ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
      rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      nlinarith [hr.1, hr.2, norm_nonneg w]
    have hnrw_sq : ‖(r : ℂ) • w‖ ^ 2 = r ^ 2 * ‖w‖ ^ 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, mul_pow]
    obtain ⟨h1, h2⟩ := hSph ((r : ℂ) • w) hrw_mem
    have h1rw : 0 < 1 - r ^ 2 * ‖w‖ ^ 2 := by nlinarith [hr.1, hr.2, sq_nonneg ‖w‖, hsw_mem.2]
    rw [hnrw_sq, Real.rpow_neg h1rw.le] at h1 h2
    have hfac_nn : 0 ≤ 2 * (n : ℝ) * r ^ (2 * n - 1) * (1 - r ^ 2) ^ δ :=
      mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hr.1.le _))
        (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) δ)
    dsimp only [G]
    constructor
    · calc (2 * (n : ℝ) * A₁) *
            (r ^ (2 * n - 1) * (1 - r ^ 2) ^ δ / (1 - r ^ 2 * ‖w‖ ^ 2) ^ (1 + δ + c))
          = (2 * (n : ℝ) * r ^ (2 * n - 1) * (1 - r ^ 2) ^ δ) *
              (A₁ * ((1 - r ^ 2 * ‖w‖ ^ 2) ^ (1 + δ + c))⁻¹) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hfac_nn
    · calc _ ≤ (2 * (n : ℝ) * r ^ (2 * n - 1) * (1 - r ^ 2) ^ δ) *
              (A₂ * ((1 - r ^ 2 * ‖w‖ ^ 2) ^ (1 + δ + c))⁻¹) :=
            mul_le_mul_of_nonneg_left h2 hfac_nn
        _ = (2 * (n : ℝ) * A₂) *
            (r ^ (2 * n - 1) * (1 - r ^ 2) ^ δ / (1 - r ^ 2 * ‖w‖ ^ 2) ^ (1 + δ + c)) := by ring
  have hG_int : IntegrableOn G (Ioo 0 1) volume := by
    refine (hrad_int.const_mul (2 * (n : ℝ) * A₂)).mono' hG_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hnn : 0 ≤ G r := by
      have hpos : 0 ≤ (2 * (n : ℝ) * A₁) * (r ^ (2 * n - 1) * (1 - r ^ 2) ^ δ /
          (1 - r ^ 2 * ‖w‖ ^ 2) ^ (1 + δ + c)) :=
        mul_nonneg (by positivity) (div_nonneg
          (mul_nonneg (pow_nonneg hr.1.le _) (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) δ))
          (Real.rpow_nonneg (by nlinarith [hr.1, hr.2, sq_nonneg ‖w‖, hsw_mem.2]) _))
      linarith [(hG_bounds r hr).1]
    rw [Real.norm_of_nonneg hnn]
    exact (hG_bounds r hr).2
  have hlow_int :
      (2 * (n : ℝ) * A₁) *
          ∫ r in Ioo (0 : ℝ) 1, r ^ (2 * n - 1) * (1 - r ^ 2) ^ δ /
            (1 - r ^ 2 * ‖w‖ ^ 2) ^ (1 + δ + c) ≤
        ∫ r in Ioo (0 : ℝ) 1, G r := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hrad_int.const_mul _) hG_int measurableSet_Ioo fun r hr ↦
      (hG_bounds r hr).1
  have hup_int :
      ∫ r in Ioo (0 : ℝ) 1, G r ≤
        (2 * (n : ℝ) * A₂) *
          ∫ r in Ioo (0 : ℝ) 1, r ^ (2 * n - 1) * (1 - r ^ 2) ^ δ /
            (1 - r ^ 2 * ‖w‖ ^ 2) ^ (1 + δ + c) := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hG_int (hrad_int.const_mul _) measurableSet_Ioo fun r hr ↦
      (hG_bounds r hr).2
  obtain ⟨hSW1, hSW2⟩ := hSW (‖w‖ ^ 2) hsw_mem
  rw [show δ + 1 - (1 + δ + c) = -c by ring] at hSW1 hSW2
  constructor
  · calc 2 * (n : ℝ) * A₁ * B₁ * (1 - ‖w‖ ^ 2) ^ (-c)
        = (2 * (n : ℝ) * A₁) * (B₁ * (1 - ‖w‖ ^ 2) ^ (-c)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hSW1 (by positivity)).trans hlow_int
  · calc ∫ r in Ioo (0 : ℝ) 1, G r
        ≤ (2 * (n : ℝ) * A₂) * (B₂ * (1 - ‖w‖ ^ 2) ^ (-c)) :=
          hup_int.trans (mul_le_mul_of_nonneg_left hSW2 (by positivity))
      _ = 2 * (n : ℝ) * A₂ * B₂ * (1 - ‖w‖ ^ 2) ^ (-c) := by ring

end Complex

module

public import PaperLib.Analysis.Complex.BohrPhenomenon.Basic
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Analysis.Complex.PowerSeries.FourierCoeff

/-!
# Schur's Toeplitz Contraction, Carlson's Coefficient Inequalities, and Refined Bohr Tails

Quadratic Taylor coefficient theory of the disk Schur class `Complex.IsDiskSchur`:
1. **Schur's finite lower-triangular Toeplitz contraction**
   (`Complex.IsDiskSchur.sum_norm_toeplitz_mul_sq_le`) via radial Bessel projection and
   Cauchy–Fourier coefficient extraction.
2. **Carlson's (1940) odd and even coefficient inequalities and Möbius sharpness**
   (`Complex.IsDiskSchur.norm_taylorCoeffZero_two_mul_add_one_le`,
   `Complex.IsDiskSchur.norm_taylorCoeffZero_two_mul_le`, and equality on `Complex.diskMoebiusAdd`).
3. **Liu–Liu–Ponnusamy (2021) refined Bohr tail inequalities**
   (`Complex.IsDiskSchur.refined_bohr_tail_le`, `Complex.IsDiskSchur.refined_bohr_tail_sign_le`,
   low-order corollaries at `N = 1, 2`, and sharpness on `Complex.diskMoebiusAdd`).

## Main declarations

- `Complex.IsDiskSchur.sum_norm_toeplitz_mul_sq_le`.
- `Complex.IsDiskSchur.norm_taylorCoeffZero_two_mul_add_one_le`,
  `Complex.IsDiskSchur.norm_taylorCoeffZero_two_mul_le`,
  `Complex.norm_taylorCoeffZero_two_mul_add_one_diskMoebiusAdd_eq`,
  `Complex.norm_taylorCoeffZero_two_mul_diskMoebiusAdd_eq`,
  `Complex.norm_taylorCoeffZero_three_diskMoebiusAdd_eq`,
  `Complex.norm_taylorCoeffZero_two_diskMoebiusAdd_eq`.
- `Complex.IsDiskSchur.summable_norm_taylorCoeffZero_mul_pow`,
  `Complex.IsDiskSchur.summable_norm_taylorCoeffZero_sq_mul_pow`,
  `Complex.IsDiskSchur.refined_bohr_tail_le`, `Complex.IsDiskSchur.refined_bohr_tail_sign_le`,
  `Complex.IsDiskSchur.refined_bohr_tail_one_le`, `Complex.IsDiskSchur.refined_bohr_tail_two_le`,
  `Complex.refined_bohr_tail_one_diskMoebiusAdd_eq`,
  `Complex.refined_bohr_tail_two_diskMoebiusAdd_eq`.

## References

* Vasudevarao Allu, Raju Biswas, Rajib Mandal, *The Bohr's Phenomenon involving multiple Schwarz
  functions*, arXiv:2504.19133 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

namespace Complex

/-! ### Schur's finite lower-triangular Toeplitz contraction -/

section SchurToeplitz

private lemma cauchy_fourier_taylorCoeffZero {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (m : ℕ) :
    ((r ^ (2 * m) : ℝ) : ℂ) * taylorCoeffZero h m =
      (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        starRingEnd ℂ (circleMap 0 r θ ^ m) * h (circleMap 0 r θ) := by
  let R : ℝ≥0 := ⟨r, hr0.le⟩
  have hR0 : 0 < R := hr0
  have hcauchy : HasFPowerSeriesAt h (cauchyPowerSeries h 0 r) 0 :=
    ((hh.mono (Metric.closedBall_subset_ball hr1)).hasFPowerSeriesOnBall hR0).hasFPowerSeriesAt
  have htaylor : HasFPowerSeriesAt h (FormalMultilinearSeries.ofScalars ℂ (taylorCoeffZero h)) 0 :=
    (hasFPowerSeriesOnBall_taylorCoeffZero hh).hasFPowerSeriesAt
  have hcoeff : (cauchyPowerSeries h 0 r).coeff m = taylorCoeffZero h m := by
    simpa using congrArg (fun p ↦ p.coeff m) (hcauchy.eq_formalMultilinearSeries htaylor)
  rw [← hcoeff, TauCeti.coeff_cauchyPowerSeries h 0 hr0.ne' m, smul_eq_mul, ← mul_assoc,
    mul_comm ((r ^ (2 * m) : ℝ) : ℂ), mul_assoc, ← intervalIntegral.integral_const_mul]
  congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hnorm : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr0]
  have hnz : circleMap 0 r θ ^ m ≠ 0 := pow_ne_zero m (circleMap_ne_center hr0.ne')
  have hconj : starRingEnd ℂ (circleMap 0 r θ ^ m) * circleMap 0 r θ ^ m =
      ((r ^ (2 * m) : ℝ) : ℂ) := by rw [conj_mul', norm_pow, hnorm]; push_cast; ring
  have hzpow : ((r ^ (2 * m) : ℝ) : ℂ) * circleMap 0 r θ ^ (-(m : ℤ)) =
      starRingEnd ℂ (circleMap 0 r θ ^ m) := by
    rw [zpow_neg, zpow_natCast, ← hconj, mul_inv_cancel_right₀ hnz]
  rw [smul_eq_mul, ← mul_assoc, hzpow]

private lemma intervalIntegral_re_conj_poly_mul {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (N : ℕ) (b : ℕ → ℂ) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (starRingEnd ℂ (∑ m ∈ Finset.range (N + 1), b m * circleMap 0 r θ ^ m) *
          h (circleMap 0 r θ)).re =
      ∑ m ∈ Finset.range (N + 1),
        (starRingEnd ℂ (b m) * taylorCoeffZero h m).re * r ^ (2 * m) := by
  have hmem : ∀ θ : ℝ, circleMap 0 r θ ∈ Metric.ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr0]; exact hr1
  have hcont_h : Continuous fun θ : ℝ ↦ h (circleMap 0 r θ) :=
    continuous_iff_continuousAt.mpr fun θ ↦
      (hh.analyticAt (isOpen_ball.mem_nhds (hmem θ))).continuousAt.comp
        (continuous_circleMap 0 r).continuousAt
  have hcont_term : ∀ m : ℕ, Continuous fun θ : ℝ ↦
      (starRingEnd ℂ (b m) * (starRingEnd ℂ (circleMap 0 r θ ^ m) * h (circleMap 0 r θ))).re :=
    fun m ↦ Complex.continuous_re.comp <| continuous_const.mul <|
      (continuous_conj.comp ((continuous_circleMap 0 r).pow m)).mul hcont_h
  have hpoint : ∀ θ : ℝ,
      (starRingEnd ℂ (∑ m ∈ Finset.range (N + 1), b m * circleMap 0 r θ ^ m) *
        h (circleMap 0 r θ)).re =
      ∑ m ∈ Finset.range (N + 1),
        (starRingEnd ℂ (b m) * (starRingEnd ℂ (circleMap 0 r θ ^ m) *
          h (circleMap 0 r θ))).re := fun θ ↦ by
    rw [map_sum, Finset.sum_mul, Complex.re_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [map_mul, mul_assoc]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum fun m _ ↦ (hcont_term m).intervalIntegrable _ _,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hint : IntervalIntegrable (fun θ : ℝ ↦ starRingEnd ℂ (b m) *
        (starRingEnd ℂ (circleMap 0 r θ ^ m) * h (circleMap 0 r θ))) volume 0 (2 * Real.pi) :=
    (continuous_const.mul ((continuous_conj.comp ((continuous_circleMap 0 r).pow m)).mul
      hcont_h)).intervalIntegrable _ _
  have hre := Complex.reCLM.intervalIntegral_comp_comm hint
  change (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.reCLM (starRingEnd ℂ (b m) *
        (starRingEnd ℂ (circleMap 0 r θ ^ m) * h (circleMap 0 r θ))) = _
  rw [hre, intervalIntegral.integral_const_mul]
  have hc := congrArg (fun z : ℂ ↦ (starRingEnd ℂ (b m) * z).re)
    (cauchy_fourier_taylorCoeffZero hh hr0 hr1 m)
  have hpi : ((2 * Real.pi : ℂ)⁻¹ * (starRingEnd ℂ (b m) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        starRingEnd ℂ (circleMap 0 r θ ^ m) * h (circleMap 0 r θ))).re =
      (2 * Real.pi)⁻¹ * (starRingEnd ℂ (b m) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        starRingEnd ℂ (circleMap 0 r θ ^ m) * h (circleMap 0 r θ)).re := by
    rw [show (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]
  have hrhs : (starRingEnd ℂ (b m) * (((r ^ (2 * m) : ℝ) : ℂ) * taylorCoeffZero h m)).re =
      (starRingEnd ℂ (b m) * taylorCoeffZero h m).re * r ^ (2 * m) := by
    rw [← mul_assoc, mul_comm (starRingEnd ℂ (b m)) ((r ^ (2 * m) : ℝ) : ℂ), mul_assoc,
      re_ofReal_mul, mul_comm]
  change (2 * Real.pi)⁻¹ * (starRingEnd ℂ (b m) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      starRingEnd ℂ (circleMap 0 r θ ^ m) * h (circleMap 0 r θ)).re = _
  rw [← hpi, mul_left_comm ((2 * Real.pi : ℂ)⁻¹), ← hc, hrhs]

private lemma taylorCoeffZero_finset_poly (N : ℕ) (b : ℕ → ℂ) {m : ℕ} (hm : m ≤ N) :
    taylorCoeffZero (fun z : ℂ ↦ ∑ j ∈ Finset.range (N + 1), b j * z ^ j) m = b m := by
  let a : ℕ → ℂ := fun n ↦ if n ≤ N then b n else 0
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ a n * z ^ n) (∑ j ∈ Finset.range (N + 1), b j * z ^ j) := fun z _ ↦ by
    have heq : ∑ j ∈ Finset.range (N + 1), b j * z ^ j = ∑ j ∈ Finset.range (N + 1), a j * z ^ j :=
      Finset.sum_congr rfl fun j hj ↦ by simp [a, Finset.mem_range_succ_iff.mp hj]
    rw [heq]; exact hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      have hgt : ¬ n ≤ N := fun hle ↦ hn (Finset.mem_range_succ_iff.mpr hle); simp [a, hgt]
  simpa [a, hm] using taylorCoeffZero_eq_of_hasSum_on_ball hsum m

private lemma intervalIntegral_norm_finset_poly_sq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (N : ℕ) (b : ℕ → ℂ) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖∑ m ∈ Finset.range (N + 1), b m * circleMap 0 r θ ^ m‖ ^ 2 =
      ∑ m ∈ Finset.range (N + 1), ‖b m‖ ^ 2 * r ^ (2 * m) := by
  let B : ℂ → ℂ := fun z ↦ ∑ m ∈ Finset.range (N + 1), b m * z ^ m
  have hB_diff : DifferentiableOn ℂ B (Metric.ball 0 1) :=
    DifferentiableOn.fun_sum fun m _ ↦ (differentiableOn_id.pow m).const_mul (b m)
  have hpoint : ∀ θ : ℝ, ‖B (circleMap 0 r θ)‖ ^ 2 =
      (starRingEnd ℂ (B (circleMap 0 r θ)) * B (circleMap 0 r θ)).re := fun θ ↦ by
    rw [conj_mul', ← ofReal_pow, ofReal_re]
  simp_rw [show (fun θ : ℝ ↦ ‖∑ m ∈ Finset.range (N + 1), b m * circleMap 0 r θ ^ m‖ ^ 2) =
      fun θ : ℝ ↦ (starRingEnd ℂ (B (circleMap 0 r θ)) * B (circleMap 0 r θ)).re from funext hpoint]
  rw [intervalIntegral_re_conj_poly_mul hB_diff hr0 hr1 N b]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [taylorCoeffZero_finset_poly N b (Finset.mem_range_succ_iff.mp hm), conj_mul', ← ofReal_pow,
    ofReal_re]

private lemma taylorCoeffZero_mul_finset_poly {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (N : ℕ) (c : ℕ → ℂ) {m : ℕ} (hm : m ≤ N) :
    taylorCoeffZero (fun z : ℂ ↦ f z * ∑ j ∈ Finset.range (N + 1), c j * z ^ j) m =
      ∑ j ∈ Finset.range (m + 1), taylorCoeffZero f (m - j) * c j := by
  let d : ℕ → ℂ := fun n ↦
    ∑ j ∈ Finset.range (N + 1), if j ≤ n then taylorCoeffZero f (n - j) * c j else 0
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ d n * z ^ n) (f z * ∑ j ∈ Finset.range (N + 1), c j * z ^ j) :=
    fun z hz ↦ by
      have hterm : ∀ j ∈ Finset.range (N + 1), HasSum
          (fun n : ℕ ↦ (if j ≤ n then taylorCoeffZero f (n - j) * c j else 0) * z ^ n)
          (f z * (c j * z ^ j)) := fun j _ ↦ by
        refine (hasSum_nat_add_iff' j).mp ?_
        have hzero : ∑ i ∈ Finset.range j,
            (if j ≤ i then taylorCoeffZero f (i - j) * c j else 0) * z ^ i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            rw [ite_eq_right (not_le.mpr (Finset.mem_range.mp hi)), zero_mul]
        rw [hzero, sub_zero]
        refine ((hasSum_taylorCoeffZero_mul_pow hf hz).mul_right (c j * z ^ j)).congr_fun fun k ↦ ?_
        rw [ite_eq_left (Nat.le_add_left j k), Nat.add_sub_cancel, pow_add]; ring
      rw [Finset.mul_sum]
      exact (hasSum_sum hterm).congr_fun fun n ↦ by simp only [d, Finset.sum_mul]
  rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum m]; simp only [d]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hm 1))]
  · exact Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_range_succ_iff.mp hj)
  · intro j _ hjnot; exact ite_eq_right fun hle ↦ hjnot (Finset.mem_range_succ_iff.mpr hle)

/-- **Schur's finite lower-triangular Toeplitz contraction**: for every `f ∈ IsDiskSchur`,
every `N : ℕ`, and every coefficient sequence `c : ℕ → ℂ`,
`∑ m ∈ Finset.range (N + 1), ‖∑ j ∈ Finset.range (m + 1), taylorCoeffZero f (m - j) * c j‖ ^ 2 ≤
  ∑ j ∈ Finset.range (N + 1), ‖c j‖ ^ 2`. -/
theorem IsDiskSchur.sum_norm_toeplitz_mul_sq_le {f : ℂ → ℂ} (hf : IsDiskSchur f) (N : ℕ)
    (c : ℕ → ℂ) :
    ∑ m ∈ Finset.range (N + 1),
        ‖∑ j ∈ Finset.range (m + 1), taylorCoeffZero f (m - j) * c j‖ ^ 2 ≤
      ∑ j ∈ Finset.range (N + 1), ‖c j‖ ^ 2 := by
  let P : ℂ → ℂ := fun z ↦ ∑ j ∈ Finset.range (N + 1), c j * z ^ j
  let g : ℂ → ℂ := fun z ↦ f z * P z
  let d : ℕ → ℂ := taylorCoeffZero g
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := hf.differentiableOn.mul
    (DifferentiableOn.fun_sum fun j _ ↦ (differentiableOn_id.pow j).const_mul (c j))
  let Q : ℂ → ℂ := fun z ↦ ∑ m ∈ Finset.range (N + 1), d m * z ^ m
  have hrad : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ∑ m ∈ Finset.range (N + 1), ‖d m‖ ^ 2 * r ^ (2 * m) ≤
        ∑ j ∈ Finset.range (N + 1), ‖c j‖ ^ 2 := by
    rintro r ⟨hr0, hr1⟩
    have hmem : ∀ θ : ℝ, circleMap 0 r θ ∈ Metric.ball (0 : ℂ) 1 := fun θ ↦ by
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr0]; exact hr1
    have hcont_g : Continuous fun θ : ℝ ↦ g (circleMap 0 r θ) :=
      continuous_iff_continuousAt.mpr fun θ ↦
        (hg_diff.analyticAt (isOpen_ball.mem_nhds (hmem θ))).continuousAt.comp
          (continuous_circleMap 0 r).continuousAt
    have hcont_Q : Continuous fun θ : ℝ ↦ Q (circleMap 0 r θ) :=
      continuous_finsetSum _ fun m _ ↦ continuous_const.mul ((continuous_circleMap 0 r).pow m)
    have hcont_P : Continuous fun θ : ℝ ↦ P (circleMap 0 r θ) :=
      continuous_finsetSum _ fun j _ ↦ continuous_const.mul ((continuous_circleMap 0 r).pow j)
    have hint_g2 : IntervalIntegrable (fun θ : ℝ ↦ ‖g (circleMap 0 r θ)‖ ^ 2)
        volume 0 (2 * Real.pi) := ((continuous_norm.comp hcont_g).pow 2).intervalIntegrable _ _
    have hint_P2 : IntervalIntegrable (fun θ : ℝ ↦ ‖P (circleMap 0 r θ)‖ ^ 2)
        volume 0 (2 * Real.pi) := ((continuous_norm.comp hcont_P).pow 2).intervalIntegrable _ _
    have hint_Q2 : IntervalIntegrable (fun θ : ℝ ↦ ‖Q (circleMap 0 r θ)‖ ^ 2)
        volume 0 (2 * Real.pi) := ((continuous_norm.comp hcont_Q).pow 2).intervalIntegrable _ _
    have hint_cross : IntervalIntegrable
        (fun θ : ℝ ↦ (starRingEnd ℂ (Q (circleMap 0 r θ)) * g (circleMap 0 r θ)).re)
        volume 0 (2 * Real.pi) :=
      (Complex.continuous_re.comp ((continuous_conj.comp hcont_Q).mul hcont_g)).intervalIntegrable
        _ _
    have hcross : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (starRingEnd ℂ (Q (circleMap 0 r θ)) * g (circleMap 0 r θ)).re =
        ∑ m ∈ Finset.range (N + 1), ‖d m‖ ^ 2 * r ^ (2 * m) := by
      rw [intervalIntegral_re_conj_poly_mul hg_diff hr0 hr1 N d]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [conj_mul', ← ofReal_pow, ofReal_re]
    have hQ_norm := intervalIntegral_norm_finset_poly_sq hr0 hr1 N d
    have hP_norm := intervalIntegral_norm_finset_poly_sq hr0 hr1 N c
    have hdiff_nn : 0 ≤ (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g (circleMap 0 r θ) - Q (circleMap 0 r θ)‖ ^ 2 :=
      mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
        (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _)
    have hexpand : ∀ θ : ℝ, ‖g (circleMap 0 r θ) - Q (circleMap 0 r θ)‖ ^ 2 =
        ‖g (circleMap 0 r θ)‖ ^ 2 -
          2 * (starRingEnd ℂ (Q (circleMap 0 r θ)) * g (circleMap 0 r θ)).re +
          ‖Q (circleMap 0 r θ)‖ ^ 2 := fun θ ↦ by
      simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, mul_re, conj_re, conj_im]; ring
    simp_rw [hexpand] at hdiff_nn
    rw [intervalIntegral.integral_add (hint_g2.sub (hint_cross.const_mul 2)) hint_Q2,
      intervalIntegral.integral_sub hint_g2 (hint_cross.const_mul 2),
      intervalIntegral.integral_const_mul] at hdiff_nn
    have hbessel : ∑ m ∈ Finset.range (N + 1), ‖d m‖ ^ 2 * r ^ (2 * m) ≤
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g (circleMap 0 r θ)‖ ^ 2 := by
      linarith [hdiff_nn, hcross, hQ_norm]
    have hg_le_P : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g (circleMap 0 r θ)‖ ^ 2 ≤
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖P (circleMap 0 r θ)‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_on Real.two_pi_pos.le hint_g2 hint_P2 fun θ _ ↦ ?_)
        (inv_nonneg.mpr Real.two_pi_pos.le)
      simp only [g, norm_mul, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (hf.norm_le_one (hmem θ)))
    exact (hbessel.trans (hg_le_P.trans_eq hP_norm)).trans
      (Finset.sum_le_sum fun j _ ↦
        mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr0.le hr1.le))
  have hcont_lim : Continuous fun r : ℝ ↦ ∑ m ∈ Finset.range (N + 1), ‖d m‖ ^ 2 * r ^ (2 * m) :=
    continuous_finsetSum _ fun m _ ↦ continuous_const.mul (continuous_pow (2 * m))
  have htend : Tendsto (fun r : ℝ ↦ ∑ m ∈ Finset.range (N + 1), ‖d m‖ ^ 2 * r ^ (2 * m))
      (𝓝[<] (1 : ℝ)) (𝓝 (∑ m ∈ Finset.range (N + 1), ‖d m‖ ^ 2)) := by
    simpa using (hcont_lim.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun m hm ↦ ?_))
    (le_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hrad))
  rw [show d m = taylorCoeffZero g m from rfl,
    taylorCoeffZero_mul_finset_poly hf.differentiableOn N c (Finset.mem_range_succ_iff.mp hm)]

end SchurToeplitz

/-! ### Carlson's odd and even coefficient inequalities and Möbius sharpness -/

section CarlsonBounds

private lemma exists_unit_phase (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ z = (‖z‖ : ℂ) * u := by
  by_cases hz : z = 0
  · exact ⟨1, norm_one, by simp [hz]⟩
  · refine ⟨z / (‖z‖ : ℂ), ?_, (mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hz)).symm⟩
    rw [norm_div, norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]

private lemma sum_range_succ_eq_add_Icc (g : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), g j = g 0 + ∑ j ∈ Finset.Icc 1 m, g j := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega), add_assoc]

/-- **Carlson's odd-index coefficient inequality**: for every `f ∈ IsDiskSchur` and `k : ℕ`,
`‖taylorCoeffZero f (2 * k + 1)‖ ≤
  1 - ‖taylorCoeffZero f 0‖ ^ 2 - ∑ j ∈ Finset.Icc 1 k, ‖taylorCoeffZero f j‖ ^ 2`. -/
theorem IsDiskSchur.norm_taylorCoeffZero_two_mul_add_one_le {f : ℂ → ℂ} (hf : IsDiskSchur f)
    (k : ℕ) :
    ‖taylorCoeffZero f (2 * k + 1)‖ ≤
      1 - ‖taylorCoeffZero f 0‖ ^ 2 - ∑ j ∈ Finset.Icc 1 k, ‖taylorCoeffZero f j‖ ^ 2 := by
  let a : ℕ → ℂ := taylorCoeffZero f
  obtain ⟨u, hu_norm, hu_eq⟩ := exists_unit_phase (a (2 * k + 1))
  let c : ℕ → ℂ := fun j ↦
    if j = 0 then 1 else if j ≤ k then 0
    else if j ≤ 2 * k + 1 then starRingEnd ℂ (a (2 * k + 1 - j)) * u else 0
  let d : ℕ → ℂ := fun m ↦ ∑ j ∈ Finset.range (m + 1), a (m - j) * c j
  have hschur := hf.sum_norm_toeplitz_mul_sq_le (2 * k + 1) c
  have hrhs : ∑ j ∈ Finset.range (2 * k + 2), ‖c j‖ ^ 2 =
      1 + ∑ m ∈ Finset.range (k + 1), ‖a m‖ ^ 2 := by
    rw [show 2 * k + 2 = (k + 1) + (k + 1) by omega, Finset.sum_range_add]; congr 1
    · rw [Finset.sum_eq_single 0 (fun j hj hj0 ↦ by simp [c, hj0, Finset.mem_range_succ_iff.mp hj])
        (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) h0)]; simp [c]
    · rw [← Finset.sum_range_reflect (fun m ↦ ‖a m‖ ^ 2) (k + 1)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i < k + 1 := Finset.mem_range.mp hi
      simp [c, show ¬ k + 1 + i ≤ k by omega, show k + 1 + i ≤ 2 * k + 1 by omega,
        show 2 * k + 1 - (k + 1 + i) = k + 1 - 1 - i by omega, hu_norm]
  have hd_low : ∀ m ≤ k, d m = a m := fun m hm ↦ by
    simp only [d]; rw [Finset.sum_eq_single 0
      (fun j hj hj0 ↦ by simp [c, hj0, (Finset.mem_range_succ_iff.mp hj).trans hm])
      (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) h0)]; simp [c]
  have hd_top : d (2 * k + 1) =
      (((‖a (2 * k + 1)‖ + ∑ m ∈ Finset.range (k + 1), ‖a m‖ ^ 2 : ℝ) : ℂ) * u) := by
    simp only [d]; rw [show 2 * k + 1 + 1 = (k + 1) + (k + 1) by omega, Finset.sum_range_add]
    have hfirst : ∑ j ∈ Finset.range (k + 1), a (2 * k + 1 - j) * c j =
        (‖a (2 * k + 1)‖ : ℂ) * u := by
      rw [Finset.sum_eq_single 0 (fun j hj hj0 ↦ by simp [c, hj0, Finset.mem_range_succ_iff.mp hj])
        (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) h0)]; simp [c, ← hu_eq]
    have hsecond : ∑ i ∈ Finset.range (k + 1), a (2 * k + 1 - (k + 1 + i)) * c (k + 1 + i) =
        (∑ m ∈ Finset.range (k + 1), ((‖a m‖ ^ 2 : ℝ) : ℂ)) * u := by
      rw [Finset.sum_mul, ← Finset.sum_range_reflect (fun m ↦ ((‖a m‖ ^ 2 : ℝ) : ℂ) * u) (k + 1)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i < k + 1 := Finset.mem_range.mp hi
      simp only [c, show k + 1 + i ≠ 0 by omega, show ¬ k + 1 + i ≤ k by omega,
        show k + 1 + i ≤ 2 * k + 1 by omega, ↓reduceIte,
        show 2 * k + 1 - (k + 1 + i) = k + 1 - 1 - i by omega, ← mul_assoc]
      rw [mul_conj', ← ofReal_pow]
    rw [hfirst, hsecond]; push_cast; ring
  have hnn : 0 ≤ ‖a (2 * k + 1)‖ + ∑ m ∈ Finset.range (k + 1), ‖a m‖ ^ 2 :=
    add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hlhs : (∑ m ∈ Finset.range (k + 1), ‖a m‖ ^ 2) +
      (‖a (2 * k + 1)‖ + ∑ m ∈ Finset.range (k + 1), ‖a m‖ ^ 2) ^ 2 ≤
      ∑ m ∈ Finset.range (2 * k + 2), ‖d m‖ ^ 2 := by
    let S : Finset ℕ := insert (2 * k + 1) (Finset.range (k + 1))
    have hnotmem : 2 * k + 1 ∉ Finset.range (k + 1) := by simp only [Finset.mem_range]; omega
    have hsub : S ⊆ Finset.range (2 * k + 2) := fun m hm ↦ by
      rcases Finset.mem_insert.mp hm with rfl | hm' <;> simp only [Finset.mem_range] at * <;> omega
    have hsum_S : ∑ m ∈ S, ‖d m‖ ^ 2 = (∑ m ∈ Finset.range (k + 1), ‖a m‖ ^ 2) +
        (‖a (2 * k + 1)‖ + ∑ m ∈ Finset.range (k + 1), ‖a m‖ ^ 2) ^ 2 := by
      rw [Finset.sum_insert hnotmem, add_comm]; congr 1
      · exact Finset.sum_congr rfl fun m hm ↦ by rw [hd_low m (Finset.mem_range_succ_iff.mp hm)]
      · rw [hd_top, norm_mul, hu_norm, mul_one, norm_real, Real.norm_of_nonneg hnn]
    exact hsum_S ▸ Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
  have hsq : (‖a (2 * k + 1)‖ + ∑ m ∈ Finset.range (k + 1), ‖a m‖ ^ 2) ^ 2 ≤ 1 := by
    linarith [hlhs.trans (hschur.trans_eq hrhs)]
  have hle1 : ‖a (2 * k + 1)‖ + ∑ m ∈ Finset.range (k + 1), ‖a m‖ ^ 2 ≤ 1 := by nlinarith
  linarith [hle1, sum_range_succ_eq_add_Icc (fun j ↦ ‖a j‖ ^ 2) k]

/-- **Carlson's even-index coefficient inequality**: for every `f ∈ IsDiskSchur` and `1 ≤ k`,
`‖taylorCoeffZero f (2 * k)‖ ≤ 1 - ‖taylorCoeffZero f 0‖ ^ 2 -
  ∑ j ∈ Finset.Icc 1 (k - 1), ‖taylorCoeffZero f j‖ ^ 2 -
  ‖taylorCoeffZero f k‖ ^ 2 / (1 + ‖taylorCoeffZero f 0‖)`. -/
theorem IsDiskSchur.norm_taylorCoeffZero_two_mul_le {f : ℂ → ℂ} (hf : IsDiskSchur f) {k : ℕ}
    (hk : 1 ≤ k) :
    ‖taylorCoeffZero f (2 * k)‖ ≤
      1 - ‖taylorCoeffZero f 0‖ ^ 2 - ∑ j ∈ Finset.Icc 1 (k - 1), ‖taylorCoeffZero f j‖ ^ 2 -
        ‖taylorCoeffZero f k‖ ^ 2 / (1 + ‖taylorCoeffZero f 0‖) := by
  let a : ℕ → ℂ := taylorCoeffZero f
  obtain ⟨u, hu_norm, hu_eq⟩ := exists_unit_phase (a (2 * k))
  let lam : ℝ := (1 + ‖a 0‖)⁻¹
  have hden_pos : 0 < 1 + ‖a 0‖ := add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)
  have hlam_pos : 0 < lam := inv_pos.mpr hden_pos
  have hlam_sub : 1 - lam * ‖a 0‖ = lam := by dsimp [lam]; field_simp [hden_pos.ne']; ring
  let c : ℕ → ℂ := fun j ↦
    if j = 0 then 1 else if j < k then 0
    else if j = k then (lam : ℂ) * starRingEnd ℂ (a k) * u
    else if j ≤ 2 * k then starRingEnd ℂ (a (2 * k - j)) * u else 0
  let d : ℕ → ℂ := fun m ↦ ∑ j ∈ Finset.range (m + 1), a (m - j) * c j
  have hschur := hf.sum_norm_toeplitz_mul_sq_le (2 * k) c
  have hrhs : ∑ j ∈ Finset.range (2 * k + 1), ‖c j‖ ^ 2 =
      1 + lam ^ 2 * ‖a k‖ ^ 2 + ∑ m ∈ Finset.range k, ‖a m‖ ^ 2 := by
    rw [show 2 * k + 1 = (k + 1) + k by omega, Finset.sum_range_add, Finset.sum_range_succ]; congr 1
    · congr 1
      · rw [Finset.sum_eq_single 0 (fun j hj hj0 ↦ by simp [c, hj0, Finset.mem_range.mp hj])
          (fun h0 ↦ absurd (Finset.mem_range.mpr (by omega)) h0)]; simp [c]
      · simp [c, show k ≠ 0 by omega, norm_real, Real.norm_of_nonneg hlam_pos.le, hu_norm, mul_pow]
    · rw [← Finset.sum_range_reflect (fun m ↦ ‖a m‖ ^ 2) k]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i < k := Finset.mem_range.mp hi
      simp [c, show ¬ k + 1 + i < k by omega, show k + 1 + i ≠ k by omega,
        show k + 1 + i ≤ 2 * k by omega, show 2 * k - (k + 1 + i) = k - 1 - i by omega, hu_norm]
  have hd_low : ∀ m < k, d m = a m := fun m hm ↦ by
    simp only [d]; rw [Finset.sum_eq_single 0
      (fun j hj hj0 ↦ by simp [c, hj0, lt_of_le_of_lt (Finset.mem_range_succ_iff.mp hj) hm])
      (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) h0)]; simp [c]
  have hd_mid : lam ^ 2 * ‖a k‖ ^ 2 ≤ ‖d k‖ ^ 2 := by
    have hdk : d k = a k + a 0 * ((lam : ℂ) * starRingEnd ℂ (a k) * u) := by
      simp only [d]; rw [Finset.sum_range_succ, Finset.sum_eq_single 0
        (fun j hj hj0 ↦ by simp [c, hj0, Finset.mem_range.mp hj])
        (fun h0 ↦ absurd (Finset.mem_range.mpr (by omega)) h0)]; simp [c, show k ≠ 0 by omega]
    have hsub : a k = d k - a 0 * ((lam : ℂ) * starRingEnd ℂ (a k) * u) := by rw [hdk]; ring
    have htri : ‖a k‖ ≤ ‖d k‖ + lam * ‖a 0‖ * ‖a k‖ :=
      calc ‖a k‖ = ‖d k - a 0 * ((lam : ℂ) * starRingEnd ℂ (a k) * u)‖ := congrArg norm hsub
        _ ≤ ‖d k‖ + ‖a 0 * ((lam : ℂ) * starRingEnd ℂ (a k) * u)‖ := norm_sub_le _ _
        _ = ‖d k‖ + lam * ‖a 0‖ * ‖a k‖ := by
            simp [norm_real, Real.norm_of_nonneg hlam_pos.le, hu_norm]; ring
    have hge : lam * ‖a k‖ ≤ ‖d k‖ := by
      have : (1 - lam * ‖a 0‖) * ‖a k‖ ≤ ‖d k‖ := by linarith
      rwa [hlam_sub] at this
    have hge2 := (sq_le_sq₀ (mul_nonneg hlam_pos.le (norm_nonneg _)) (norm_nonneg _)).mpr hge
    rwa [mul_pow] at hge2
  have hd_top : d (2 * k) =
      (((‖a (2 * k)‖ + lam * ‖a k‖ ^ 2 + ∑ m ∈ Finset.range k, ‖a m‖ ^ 2 : ℝ) : ℂ) * u) := by
    simp only [d]
    rw [show 2 * k + 1 = (k + 1) + k by omega, Finset.sum_range_add, Finset.sum_range_succ]
    have hfirst : ∑ j ∈ Finset.range k, a (2 * k - j) * c j = (‖a (2 * k)‖ : ℂ) * u := by
      rw [Finset.sum_eq_single 0 (fun j hj hj0 ↦ by simp [c, hj0, Finset.mem_range.mp hj])
        (fun h0 ↦ absurd (Finset.mem_range.mpr (by omega)) h0)]; simp [c, ← hu_eq]
    have hmid : a (2 * k - k) * c k = ((lam * ‖a k‖ ^ 2 : ℝ) : ℂ) * u := by
      rw [show 2 * k - k = k by omega]; simp only [c, show k ≠ 0 by omega, lt_irrefl, ↓reduceIte]
      calc a k * ((lam : ℂ) * starRingEnd ℂ (a k) * u)
          = (lam : ℂ) * (a k * starRingEnd ℂ (a k)) * u := by ring
        _ = ((lam * ‖a k‖ ^ 2 : ℝ) : ℂ) * u := by rw [mul_conj', ← ofReal_pow]; push_cast; ring
    have hsecond : ∑ i ∈ Finset.range k, a (2 * k - (k + 1 + i)) * c (k + 1 + i) =
        (∑ m ∈ Finset.range k, ((‖a m‖ ^ 2 : ℝ) : ℂ)) * u := by
      rw [Finset.sum_mul, ← Finset.sum_range_reflect (fun m ↦ ((‖a m‖ ^ 2 : ℝ) : ℂ) * u) k]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i < k := Finset.mem_range.mp hi
      simp only [c, show k + 1 + i ≠ 0 by omega, show ¬ k + 1 + i < k by omega,
        show k + 1 + i ≠ k by omega, show k + 1 + i ≤ 2 * k by omega, ↓reduceIte,
        show 2 * k - (k + 1 + i) = k - 1 - i by omega, ← mul_assoc]
      rw [mul_conj', ← ofReal_pow]
    rw [hfirst, hmid, hsecond]; push_cast; ring
  have hnn : 0 ≤ ‖a (2 * k)‖ + lam * ‖a k‖ ^ 2 + ∑ m ∈ Finset.range k, ‖a m‖ ^ 2 :=
    add_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hlam_pos.le (sq_nonneg _)))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hlhs : (∑ m ∈ Finset.range k, ‖a m‖ ^ 2) + lam ^ 2 * ‖a k‖ ^ 2 +
      (‖a (2 * k)‖ + lam * ‖a k‖ ^ 2 + ∑ m ∈ Finset.range k, ‖a m‖ ^ 2) ^ 2 ≤
      ∑ m ∈ Finset.range (2 * k + 1), ‖d m‖ ^ 2 := by
    let S : Finset ℕ := insert (2 * k) (Finset.range (k + 1))
    have hnotmem : 2 * k ∉ Finset.range (k + 1) := by simp only [Finset.mem_range]; omega
    have hsub : S ⊆ Finset.range (2 * k + 1) := fun m hm ↦ by
      rcases Finset.mem_insert.mp hm with rfl | hm' <;> simp only [Finset.mem_range] at * <;> omega
    have hsum_le : (∑ m ∈ Finset.range k, ‖a m‖ ^ 2) + lam ^ 2 * ‖a k‖ ^ 2 +
        (‖a (2 * k)‖ + lam * ‖a k‖ ^ 2 + ∑ m ∈ Finset.range k, ‖a m‖ ^ 2) ^ 2 ≤
        ∑ m ∈ S, ‖d m‖ ^ 2 := by
      rw [Finset.sum_insert hnotmem, Finset.sum_range_succ]
      have hlow_eq : ∑ m ∈ Finset.range k, ‖d m‖ ^ 2 = ∑ m ∈ Finset.range k, ‖a m‖ ^ 2 :=
        Finset.sum_congr rfl fun m hm ↦ by rw [hd_low m (Finset.mem_range.mp hm)]
      have htop_eq : ‖d (2 * k)‖ ^ 2 =
          (‖a (2 * k)‖ + lam * ‖a k‖ ^ 2 + ∑ m ∈ Finset.range k, ‖a m‖ ^ 2) ^ 2 := by
        rw [hd_top, norm_mul, hu_norm, mul_one, norm_real, Real.norm_of_nonneg hnn]
      linarith [hlow_eq, hd_mid, htop_eq]
    exact hsum_le.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _)
  have hsq : (‖a (2 * k)‖ + lam * ‖a k‖ ^ 2 + ∑ m ∈ Finset.range k, ‖a m‖ ^ 2) ^ 2 ≤ 1 := by
    linarith [hlhs.trans (hschur.trans_eq hrhs)]
  have hle1 : ‖a (2 * k)‖ + lam * ‖a k‖ ^ 2 + ∑ m ∈ Finset.range k, ‖a m‖ ^ 2 ≤ 1 := by nlinarith
  have hrange_split : ∑ m ∈ Finset.range k, ‖a m‖ ^ 2 =
      ‖a 0‖ ^ 2 + ∑ j ∈ Finset.Icc 1 (k - 1), ‖a j‖ ^ 2 := by
    rw [show k = (k - 1) + 1 by omega]; exact sum_range_succ_eq_add_Icc (fun j ↦ ‖a j‖ ^ 2) (k - 1)
  linarith [hle1, hrange_split, inv_mul_eq_div (1 + ‖a 0‖) (‖a k‖ ^ 2)]

private lemma diskMoebiusAdd_carlson_prefix_eq {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1) (m : ℕ) :
    1 - ‖taylorCoeffZero (diskMoebiusAdd a) 0‖ ^ 2 -
        ∑ j ∈ Finset.Icc 1 m, ‖taylorCoeffZero (diskMoebiusAdd a) j‖ ^ 2 =
      (1 - a ^ 2) * a ^ (2 * m) := by
  have ha_ioo : a ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  induction m with
  | zero =>
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_zero,
      taylorCoeffZero_diskMoebiusAdd_zero, norm_real, Real.norm_of_nonneg ha.1, pow_zero, mul_one]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ← sub_sub, ih,
      norm_taylorCoeffZero_diskMoebiusAdd_succ ha_ioo (Nat.le_add_left 1 m),
      Nat.add_sub_cancel, abs_of_nonneg ha.1]; ring

/-- Simultaneous sharpness of Carlson's odd-index coefficient inequality on
`Complex.diskMoebiusAdd a` for every `a ∈ [0, 1)` and every `k : ℕ`. -/
theorem norm_taylorCoeffZero_two_mul_add_one_diskMoebiusAdd_eq {a : ℝ}
    (ha : a ∈ Set.Ico (0 : ℝ) 1) (k : ℕ) :
    ‖taylorCoeffZero (diskMoebiusAdd a) (2 * k + 1)‖ =
      1 - ‖taylorCoeffZero (diskMoebiusAdd a) 0‖ ^ 2 -
        ∑ j ∈ Finset.Icc 1 k, ‖taylorCoeffZero (diskMoebiusAdd a) j‖ ^ 2 := by
  have ha_ioo : a ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  rw [diskMoebiusAdd_carlson_prefix_eq ha k,
    norm_taylorCoeffZero_diskMoebiusAdd_succ ha_ioo (by omega), Nat.add_sub_cancel,
    abs_of_nonneg ha.1]

/-- Simultaneous sharpness of Carlson's even-index coefficient inequality on
`Complex.diskMoebiusAdd a` for every `a ∈ [0, 1)` and every `1 ≤ k`. -/
theorem norm_taylorCoeffZero_two_mul_diskMoebiusAdd_eq {a : ℝ}
    (ha : a ∈ Set.Ico (0 : ℝ) 1) {k : ℕ} (hk : 1 ≤ k) :
    ‖taylorCoeffZero (diskMoebiusAdd a) (2 * k)‖ =
      1 - ‖taylorCoeffZero (diskMoebiusAdd a) 0‖ ^ 2 -
        ∑ j ∈ Finset.Icc 1 (k - 1), ‖taylorCoeffZero (diskMoebiusAdd a) j‖ ^ 2 -
        ‖taylorCoeffZero (diskMoebiusAdd a) k‖ ^ 2 /
          (1 + ‖taylorCoeffZero (diskMoebiusAdd a) 0‖) := by
  have ha_ioo : a ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h1a : 1 + a ≠ 0 := by linarith [ha.1]
  rw [Nat.add_sub_cancel, diskMoebiusAdd_carlson_prefix_eq ha m,
    norm_taylorCoeffZero_diskMoebiusAdd_succ ha_ioo (by omega : 1 ≤ 2 * (m + 1)),
    norm_taylorCoeffZero_diskMoebiusAdd_succ ha_ioo (Nat.le_add_left 1 m),
    taylorCoeffZero_diskMoebiusAdd_zero, norm_real, Real.norm_of_nonneg ha.1,
    abs_of_nonneg ha.1, Nat.add_sub_cancel, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  field_simp [h1a]; ring

/-- Sharpness of Carlson's third-order odd coefficient inequality (`k = 1`) on
`Complex.diskMoebiusAdd a` for `a ∈ [0, 1)`. -/
theorem norm_taylorCoeffZero_three_diskMoebiusAdd_eq {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1) :
    ‖taylorCoeffZero (diskMoebiusAdd a) 3‖ =
      1 - ‖taylorCoeffZero (diskMoebiusAdd a) 0‖ ^ 2 -
        ‖taylorCoeffZero (diskMoebiusAdd a) 1‖ ^ 2 := by
  simpa using norm_taylorCoeffZero_two_mul_add_one_diskMoebiusAdd_eq ha 1

/-- Sharpness of Carlson's second-order even coefficient inequality (`k = 1`) on
`Complex.diskMoebiusAdd a` for `a ∈ [0, 1)`. -/
theorem norm_taylorCoeffZero_two_diskMoebiusAdd_eq {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1) :
    ‖taylorCoeffZero (diskMoebiusAdd a) 2‖ =
      1 - ‖taylorCoeffZero (diskMoebiusAdd a) 0‖ ^ 2 -
        ‖taylorCoeffZero (diskMoebiusAdd a) 1‖ ^ 2 /
          (1 + ‖taylorCoeffZero (diskMoebiusAdd a) 0‖) := by
  simpa using norm_taylorCoeffZero_two_mul_diskMoebiusAdd_eq ha le_rfl

end CarlsonBounds

/-! ### Liu–Liu–Ponnusamy refined Bohr tail inequality and low-order corollaries -/

section RefinedBohrTail

/-- Every Taylor coefficient at `0` of `f ∈ IsDiskSchur` has norm at most `1`. -/
theorem IsDiskSchur.norm_taylorCoeffZero_le_one {f : ℂ → ℂ} (hf : IsDiskSchur f) (n : ℕ) :
    ‖taylorCoeffZero f n‖ ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [taylorCoeffZero_zero]; exact hf.norm_le_one (mem_ball_self one_pos)
  · exact (hf.norm_taylorCoeffZero_le (Nat.one_le_iff_ne_zero.mpr hn)).trans
      (sub_le_self 1 (sq_nonneg _))

/-- For `f ∈ IsDiskSchur` and `r ∈ [0, 1)`, the Bohr majorant series
`∑' n, ‖taylorCoeffZero f n‖ * r ^ n` is summable. -/
theorem IsDiskSchur.summable_norm_taylorCoeffZero_mul_pow {f : ℂ → ℂ} (hf : IsDiskSchur f)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Summable fun n : ℕ ↦ ‖taylorCoeffZero f n‖ * r ^ n :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr.1 _))
    (fun n ↦ mul_le_of_le_one_left (pow_nonneg hr.1 n) (hf.norm_taylorCoeffZero_le_one n))
    (summable_geometric_of_lt_one hr.1 hr.2)

/-- For `f ∈ IsDiskSchur`, `r ∈ [0, 1)`, and any shift `N : ℕ`, the Bohr tail series
`∑' n, ‖taylorCoeffZero f (n + N)‖ * r ^ (n + N)` is summable. -/
theorem IsDiskSchur.summable_norm_taylorCoeffZero_add_mul_pow {f : ℂ → ℂ} (hf : IsDiskSchur f)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) (N : ℕ) :
    Summable fun n : ℕ ↦ ‖taylorCoeffZero f (n + N)‖ * r ^ (n + N) :=
  (summable_nat_add_iff N).mpr (hf.summable_norm_taylorCoeffZero_mul_pow hr)

/-- For `f ∈ IsDiskSchur` and `r ∈ [0, 1)`, the quadratic Taylor series
`∑' n, ‖taylorCoeffZero f n‖ ^ 2 * r ^ (2 * n)` is summable. -/
theorem IsDiskSchur.summable_norm_taylorCoeffZero_sq_mul_pow {f : ℂ → ℂ} (hf : IsDiskSchur f)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Summable fun n : ℕ ↦ ‖taylorCoeffZero f n‖ ^ 2 * r ^ (2 * n) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hr.1 _))
    (fun n ↦ ?_) (summable_geometric_of_lt_one (sq_nonneg r) (sq_lt_one_iff₀ hr.1 |>.mpr hr.2))
  rw [pow_mul]
  exact mul_le_of_le_one_left (pow_nonneg (sq_nonneg r) n)
    (pow_le_one₀ (norm_nonneg _) (hf.norm_taylorCoeffZero_le_one n))

/-- For `f ∈ IsDiskSchur`, `r ∈ [0, 1)`, and any shift `M : ℕ`, the shifted quadratic Taylor
series `∑' n, ‖taylorCoeffZero f (n + M)‖ ^ 2 * r ^ (2 * (n + M))` is summable. -/
theorem IsDiskSchur.summable_norm_taylorCoeffZero_add_sq_mul_pow {f : ℂ → ℂ}
    (hf : IsDiskSchur f) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) (M : ℕ) :
    Summable fun n : ℕ ↦ ‖taylorCoeffZero f (n + M)‖ ^ 2 * r ^ (2 * (n + M)) :=
  (summable_nat_add_iff M).mpr (hf.summable_norm_taylorCoeffZero_sq_mul_pow hr)

private lemma carlson_unified_le {f : ℂ → ℂ} (hf : IsDiskSchur f) {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeffZero f n‖ + (∑ j ∈ Finset.Icc 1 ((n - 1) / 2), ‖taylorCoeffZero f j‖ ^ 2) +
        (if Even n then ‖taylorCoeffZero f (n / 2)‖ ^ 2 / (1 + ‖taylorCoeffZero f 0‖) else 0) ≤
      1 - ‖taylorCoeffZero f 0‖ ^ 2 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hk : 1 ≤ k := by omega
    simp only [even_two_mul, ↓reduceIte, show (2 * k - 1) / 2 = k - 1 by omega,
      show 2 * k / 2 = k by omega]
    linarith [hf.norm_taylorCoeffZero_two_mul_le hk]
  · have hnot : ¬ Even (2 * k + 1) := by simp
    simp only [hnot, ↓reduceIte, add_zero, show (2 * k + 1 - 1) / 2 = k by omega]
    linarith [hf.norm_taylorCoeffZero_two_mul_add_one_le k]

private noncomputable def carlsonWeight (a₀ r : ℝ) (j n : ℕ) : ℝ :=
  if n = 2 * j then (1 / (1 + a₀)) * r ^ (2 * j) else if 2 * j + 1 ≤ n then r ^ n else 0

private lemma hasSum_carlsonWeight (a₀ : ℝ) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    {N j : ℕ} (hNj : N ≤ 2 * j) :
    HasSum (fun k : ℕ ↦ carlsonWeight a₀ r j (k + N))
      ((1 / (1 + a₀) + r / (1 - r)) * r ^ (2 * j)) := by
  let d : ℕ := 2 * j - N
  have hd : d + N = 2 * j := Nat.sub_add_cancel hNj
  refine (hasSum_nat_add_iff' (d + 1)).mp ?_
  have hprefix : ∑ k ∈ Finset.range (d + 1), carlsonWeight a₀ r j (k + N) =
      (1 / (1 + a₀)) * r ^ (2 * j) := by
    rw [Finset.sum_eq_single d]
    · simp [carlsonWeight, hd]
    · intro k hk _; have := Finset.mem_range.mp hk
      simp [carlsonWeight, show k + N ≠ 2 * j by omega, show ¬ 2 * j + 1 ≤ k + N by omega]
    · intro hdnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hdnot
  have hgeom : HasSum (fun m : ℕ ↦ r ^ (2 * j + 1) * r ^ m) (r ^ (2 * j + 1) / (1 - r)) := by
    rw [div_eq_mul_inv]; exact (hasSum_geometric_of_lt_one hr.1 hr.2).mul_left (r ^ (2 * j + 1))
  rw [show (1 / (1 + a₀) + r / (1 - r)) * r ^ (2 * j) -
      ∑ k ∈ Finset.range (d + 1), carlsonWeight a₀ r j (k + N) =
      r ^ (2 * j + 1) / (1 - r) by rw [hprefix, pow_succ]; ring]
  refine hgeom.congr_fun fun m ↦ ?_; dsimp only [carlsonWeight]
  rw [ite_eq_right (by omega), ite_eq_left (by omega),
    show m + (d + 1) + N = 2 * j + 1 + m by omega, pow_add]

private lemma carlson_row_trunc_le {f : ℂ → ℂ} (hf : IsDiskSchur f) {N : ℕ} (hN : 1 ≤ N)
    {r : ℝ} (hr0 : 0 ≤ r) (M : ℕ) {n : ℕ} (hn : N ≤ n) :
    let t : ℕ := (N - 1) / 2
    ‖taylorCoeffZero f n‖ * r ^ n + (∑ j ∈ Finset.Icc 1 t, ‖taylorCoeffZero f j‖ ^ 2 * r ^ n) +
        (∑ m ∈ Finset.range M, ‖taylorCoeffZero f (m + t + 1)‖ ^ 2 *
          carlsonWeight ‖taylorCoeffZero f 0‖ r (m + t + 1) n) ≤
      (1 - ‖taylorCoeffZero f 0‖ ^ 2) * r ^ n := by
  intro t
  let a : ℕ → ℝ := fun j ↦ ‖taylorCoeffZero f j‖
  have ha0_pos : 0 < 1 + a 0 := add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)
  let w₁ : ℕ → ℝ := fun j ↦ if 2 * j + 1 ≤ n then r ^ n else 0
  let w₂ : ℕ → ℝ := fun j ↦ if n = 2 * j then (1 / (1 + a 0)) * r ^ (2 * j) else 0
  have hw_split : ∀ j : ℕ, carlsonWeight (a 0) r j n = w₁ j + w₂ j := fun j ↦ by
    dsimp only [carlsonWeight, w₁, w₂]; by_cases h1 : n = 2 * j
    · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left h1, zero_add]
    · rw [ite_eq_right h1, ite_eq_right h1, add_zero]
  have htail_split :
      ∑ m ∈ Finset.range M, a (m + t + 1) ^ 2 * carlsonWeight (a 0) r (m + t + 1) n =
      (∑ m ∈ Finset.range M, a (m + t + 1) ^ 2 * w₁ (m + t + 1)) +
        ∑ m ∈ Finset.range M, a (m + t + 1) ^ 2 * w₂ (m + t + 1) := by
    simp_rw [hw_split, mul_add, Finset.sum_add_distrib]
  have hw₁_bound : (∑ j ∈ Finset.Icc 1 t, a j ^ 2 * r ^ n) +
      (∑ m ∈ Finset.range M, a (m + t + 1) ^ 2 * w₁ (m + t + 1)) ≤
      ∑ j ∈ Finset.Icc 1 ((n - 1) / 2), a j ^ 2 * r ^ n := by
    have hlow : ∑ j ∈ Finset.Icc 1 t, a j ^ 2 * r ^ n = ∑ j ∈ Finset.Icc 1 t, a j ^ 2 * w₁ j :=
      Finset.sum_congr rfl fun j hj ↦ by
        have := (Finset.mem_Icc.mp hj).2; dsimp only [w₁]; rw [ite_eq_left (by omega)]
    let img : Finset ℕ := (Finset.range M).image (fun m ↦ m + t + 1)
    have himg : ∑ m ∈ Finset.range M, a (m + t + 1) ^ 2 * w₁ (m + t + 1) =
        ∑ j ∈ img, a j ^ 2 * w₁ j :=
      (Finset.sum_image (f := fun j ↦ a j ^ 2 * w₁ j) fun m₁ _ m₂ _ h ↦ by omega).symm
    have hdisj : Disjoint (Finset.Icc 1 t) img := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      rcases Finset.mem_image.mp hj2 with ⟨m, _, rfl⟩; have := (Finset.mem_Icc.mp hj1).2; omega
    rw [hlow, himg, ← Finset.sum_union hdisj]
    let U : Finset ℕ := (Finset.Icc 1 t ∪ img).filter (fun j ↦ 2 * j + 1 ≤ n)
    have hfilter : ∑ j ∈ Finset.Icc 1 t ∪ img, a j ^ 2 * w₁ j = ∑ j ∈ U, a j ^ 2 * r ^ n := by
      simp only [U, w₁, mul_ite, mul_zero, Finset.sum_filter]
    rw [hfilter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_)
      fun _ _ _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hr0 _)
    rcases Finset.mem_filter.mp hj with ⟨hmem, hle⟩
    rw [Finset.mem_Icc]; refine ⟨?_, by omega⟩
    rcases Finset.mem_union.mp hmem with hj1 | hj2
    · exact (Finset.mem_Icc.mp hj1).1
    · rcases Finset.mem_image.mp hj2 with ⟨m, _, rfl⟩; omega
  have hw₂_bound : ∑ m ∈ Finset.range M, a (m + t + 1) ^ 2 * w₂ (m + t + 1) ≤
      (if Even n then a (n / 2) ^ 2 / (1 + a 0) else 0) * r ^ n := by
    by_cases hev : Even n
    · rw [ite_eq_left hev]; rcases hev with ⟨k, hk⟩
      have hn2k : n = 2 * k := by omega
      rw [show n / 2 = k by omega]
      by_cases hex : ∃ m ∈ Finset.range M, m + t + 1 = k
      · rcases hex with ⟨m₀, hm₀, rfl⟩; rw [Finset.sum_eq_single m₀]
        · dsimp only [w₂]; rw [ite_eq_left hn2k, hn2k]; ring_nf; rfl
        · intro m _ hne; dsimp only [w₂]; rw [ite_eq_right (by omega), mul_zero]
        · intro hnot; exact absurd hm₀ hnot
      · push Not at hex
        have hzero : ∑ m ∈ Finset.range M, a (m + t + 1) ^ 2 * w₂ (m + t + 1) = 0 :=
          Finset.sum_eq_zero fun m hm ↦ by
            have := hex m hm; dsimp only [w₂]; rw [ite_eq_right (by omega), mul_zero]
        rw [hzero]; exact mul_nonneg (div_nonneg (sq_nonneg _) ha0_pos.le) (pow_nonneg hr0 _)
    · rw [ite_eq_right hev, zero_mul]
      refine le_of_eq (Finset.sum_eq_zero fun m _ ↦ ?_)
      dsimp only [w₂]; rw [ite_eq_right (fun h ↦ hev ⟨m + t + 1, by omega⟩), mul_zero]
  have hunif := mul_le_mul_of_nonneg_right (carlson_unified_le hf (le_trans hN hn))
    (pow_nonneg hr0 n)
  rw [add_mul, add_mul, Finset.sum_mul] at hunif
  change a n * r ^ n + (∑ j ∈ Finset.Icc 1 t, a j ^ 2 * r ^ n) +
      ∑ m ∈ Finset.range M, a (m + t + 1) ^ 2 * carlsonWeight (a 0) r (m + t + 1) n ≤
    (1 - a 0 ^ 2) * r ^ n
  linarith [htail_split, hw₁_bound, hw₂_bound, hunif]

/-- **Liu–Liu–Ponnusamy refined Bohr tail inequality**: for every `f ∈ IsDiskSchur`,
every `1 ≤ N`, and every `r ∈ [0, 1)` with `t = (N - 1) / 2`,
`(∑' n, ‖a_{n+N}‖ r^{n+N}) + (∑_{n=1}^t ‖a_n‖^2) r^N / (1 - r) +
  (1 / (1 + ‖a_0‖) + r / (1 - r)) ∑' n, ‖a_{n+t+1}‖^2 r^{2(n+t+1)} ≤
  (1 - ‖a_0‖^2) r^N / (1 - r)`. -/
theorem IsDiskSchur.refined_bohr_tail_le {f : ℂ → ℂ} (hf : IsDiskSchur f) {N : ℕ}
    (hN : 1 ≤ N) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    (∑' n : ℕ, ‖taylorCoeffZero f (n + N)‖ * r ^ (n + N)) +
      (∑ n ∈ Finset.Icc 1 ((N - 1) / 2), ‖taylorCoeffZero f n‖ ^ 2) * (r ^ N / (1 - r)) +
      (1 / (1 + ‖taylorCoeffZero f 0‖) + r / (1 - r)) *
        (∑' n : ℕ, ‖taylorCoeffZero f (n + (N - 1) / 2 + 1)‖ ^ 2 *
          r ^ (2 * (n + (N - 1) / 2 + 1))) ≤
      (1 - ‖taylorCoeffZero f 0‖ ^ 2) * r ^ N / (1 - r) := by
  let t : ℕ := (N - 1) / 2
  let a : ℕ → ℝ := fun j ↦ ‖taylorCoeffZero f j‖
  let C : ℝ := 1 / (1 + a 0) + r / (1 - r)
  have hgeom_N : HasSum (fun k : ℕ ↦ r ^ (k + N)) (r ^ N / (1 - r)) := by
    rw [div_eq_mul_inv]
    exact ((hasSum_geometric_of_lt_one hr.1 hr.2).mul_left (r ^ N)).congr_fun fun k ↦ by
      rw [pow_add, mul_comm]
  have hrhs_sum : HasSum (fun k : ℕ ↦ (1 - a 0 ^ 2) * r ^ (k + N))
      ((1 - a 0 ^ 2) * r ^ N / (1 - r)) := by
    rw [mul_div_assoc]; exact hgeom_N.mul_left (1 - a 0 ^ 2)
  have htrunc : ∀ M : ℕ, (∑' k : ℕ, a (k + N) * r ^ (k + N)) +
        (∑ j ∈ Finset.Icc 1 t, a j ^ 2) * (r ^ N / (1 - r)) +
        C * ∑ m ∈ Finset.range M, a (m + t + 1) ^ 2 * r ^ (2 * (m + t + 1)) ≤
      (1 - a 0 ^ 2) * r ^ N / (1 - r) := fun M ↦ by
    have h1 := (hf.summable_norm_taylorCoeffZero_add_mul_pow hr N).hasSum
    have h2 : HasSum (fun k : ℕ ↦ ∑ j ∈ Finset.Icc 1 t, a j ^ 2 * r ^ (k + N))
        ((∑ j ∈ Finset.Icc 1 t, a j ^ 2) * (r ^ N / (1 - r))) := by
      rw [Finset.sum_mul]; exact hasSum_sum fun j _ ↦ hgeom_N.mul_left (a j ^ 2)
    have h3 : HasSum (fun k : ℕ ↦ ∑ m ∈ Finset.range M,
          a (m + t + 1) ^ 2 * carlsonWeight (a 0) r (m + t + 1) (k + N))
        (C * ∑ m ∈ Finset.range M, a (m + t + 1) ^ 2 * r ^ (2 * (m + t + 1))) := by
      rw [Finset.mul_sum]; refine hasSum_sum fun m _ ↦ ?_
      have hNj : N ≤ 2 * (m + t + 1) := by dsimp [t]; omega
      convert (hasSum_carlsonWeight (a 0) hr hNj).mul_left (a (m + t + 1) ^ 2) using 1
      dsimp only [C]; ring
    exact hasSum_le (fun k ↦ carlson_row_trunc_le hf hN hr.1 M (Nat.le_add_left N k))
      ((h1.add h2).add h3) hrhs_sum
  have hsq_summable' : Summable fun m : ℕ ↦ a (m + t + 1) ^ 2 * r ^ (2 * (m + t + 1)) := by
    simpa only [add_assoc] using hf.summable_norm_taylorCoeffZero_add_sq_mul_pow hr (t + 1)
  exact le_of_tendsto
    (tendsto_const_nhds.add (hsq_summable'.hasSum.tendsto_sum_nat.const_mul C))
    (Filter.Eventually.of_forall htrunc)

/-- `Real.sign`-weighted form of `Complex.IsDiskSchur.refined_bohr_tail_le`, matching the explicit
`sgn(t)` factor in the Liu–Liu–Ponnusamy statement. -/
theorem IsDiskSchur.refined_bohr_tail_sign_le {f : ℂ → ℂ} (hf : IsDiskSchur f) {N : ℕ}
    (hN : 1 ≤ N) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    (∑' n : ℕ, ‖taylorCoeffZero f (n + N)‖ * r ^ (n + N)) +
      Real.sign (((N - 1) / 2 : ℕ) : ℝ) *
        (∑ n ∈ Finset.Icc 1 ((N - 1) / 2), ‖taylorCoeffZero f n‖ ^ 2 * (r ^ N / (1 - r))) +
      (1 / (1 + ‖taylorCoeffZero f 0‖) + r / (1 - r)) *
        (∑' n : ℕ, ‖taylorCoeffZero f (n + (N - 1) / 2 + 1)‖ ^ 2 *
          r ^ (2 * (n + (N - 1) / 2 + 1))) ≤
      (1 - ‖taylorCoeffZero f 0‖ ^ 2) * r ^ N / (1 - r) := by
  have hsign : Real.sign (((N - 1) / 2 : ℕ) : ℝ) *
      (∑ n ∈ Finset.Icc 1 ((N - 1) / 2), ‖taylorCoeffZero f n‖ ^ 2 * (r ^ N / (1 - r))) =
      (∑ n ∈ Finset.Icc 1 ((N - 1) / 2), ‖taylorCoeffZero f n‖ ^ 2) * (r ^ N / (1 - r)) := by
    rw [← Finset.sum_mul]; rcases eq_or_ne ((N - 1) / 2) 0 with ht0 | ht_ne
    · simp [ht0]
    · rw [Real.sign_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht_ne)), one_mul]
  rw [hsign]; exact hf.refined_bohr_tail_le hN hr

/-- First-order (`N = 1`) Liu–Liu–Ponnusamy refined Bohr tail inequality for
`f ∈ IsDiskSchur` and `r ∈ [0, 1)`. -/
theorem IsDiskSchur.refined_bohr_tail_one_le {f : ℂ → ℂ} (hf : IsDiskSchur f) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ * r ^ (n + 1)) +
      (1 / (1 + ‖taylorCoeffZero f 0‖) + r / (1 - r)) *
        (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))) ≤
      (1 - ‖taylorCoeffZero f 0‖ ^ 2) * r / (1 - r) := by
  simpa using hf.refined_bohr_tail_le (N := 1) le_rfl hr

/-- Second-order (`N = 2`) Liu–Liu–Ponnusamy refined Bohr tail inequality for
`f ∈ IsDiskSchur` and `r ∈ [0, 1)`. -/
theorem IsDiskSchur.refined_bohr_tail_two_le {f : ℂ → ℂ} (hf : IsDiskSchur f) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    (∑' n : ℕ, ‖taylorCoeffZero f (n + 2)‖ * r ^ (n + 2)) +
      (1 / (1 + ‖taylorCoeffZero f 0‖) + r / (1 - r)) *
        (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))) ≤
      (1 - ‖taylorCoeffZero f 0‖ ^ 2) * r ^ 2 / (1 - r) := by
  simpa using hf.refined_bohr_tail_le (N := 2) (by decide) hr

private lemma tsum_diskMoebiusAdd_linear_tail {a r : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) :
    (∑' n : ℕ, ‖taylorCoeffZero (diskMoebiusAdd a) (n + N)‖ * r ^ (n + N)) =
      (1 - a ^ 2) * a ^ (N - 1) * r ^ N / (1 - a * r) := by
  have ha_ioo : a ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  have har_lt : a * r < 1 := by nlinarith [ha.1, ha.2, hr.1, hr.2]
  have hgeom : HasSum (fun n : ℕ ↦ ((1 - a ^ 2) * a ^ (N - 1) * r ^ N) * (a * r) ^ n)
      ((1 - a ^ 2) * a ^ (N - 1) * r ^ N / (1 - a * r)) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one (mul_nonneg ha.1 hr.1) har_lt).mul_left _
  refine (hgeom.congr_fun fun n ↦ ?_).tsum_eq
  rw [norm_taylorCoeffZero_diskMoebiusAdd_succ ha_ioo (by omega), abs_of_nonneg ha.1,
    show n + N - 1 = (N - 1) + n by omega, pow_add, pow_add, mul_pow]; ring

private lemma diskMoebiusAdd_quad_term_eq {a r : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    (1 / (1 + ‖taylorCoeffZero (diskMoebiusAdd a) 0‖) + r / (1 - r)) *
        (∑' n : ℕ, ‖taylorCoeffZero (diskMoebiusAdd a) (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))) =
      (1 - a ^ 2) * (1 - a) * r ^ 2 / ((1 - r) * (1 - a * r)) := by
  have ha_ioo : a ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  have har_lt : a * r < 1 := by nlinarith [ha.1, ha.2, hr.1, hr.2]
  have har2_lt : a ^ 2 * r ^ 2 < 1 := by
    rw [← mul_pow]; exact sq_lt_one_iff₀ (mul_nonneg ha.1 hr.1) |>.mpr har_lt
  have hgeom : HasSum (fun n : ℕ ↦ ((1 - a ^ 2) ^ 2 * r ^ 2) * (a ^ 2 * r ^ 2) ^ n)
      ((1 - a ^ 2) ^ 2 * r ^ 2 / (1 - a ^ 2 * r ^ 2)) := by
    rw [div_eq_mul_inv]; exact (hasSum_geometric_of_lt_one (by positivity) har2_lt).mul_left _
  have htsum : (∑' n : ℕ, ‖taylorCoeffZero (diskMoebiusAdd a) (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))) =
      (1 - a ^ 2) ^ 2 * r ^ 2 / (1 - a ^ 2 * r ^ 2) := by
    refine (hgeom.congr_fun fun n ↦ ?_).tsum_eq
    rw [norm_taylorCoeffZero_diskMoebiusAdd_succ ha_ioo (Nat.le_add_left 1 n), abs_of_nonneg ha.1,
      Nat.add_sub_cancel]; ring
  have h1a : 1 + a ≠ 0 := by linarith [ha.1]
  have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr.2).ne'
  have h1ar : 1 - a * r ≠ 0 := (sub_pos.mpr har_lt).ne'
  have h1ar2 : 1 - a ^ 2 * r ^ 2 ≠ 0 := (sub_pos.mpr har2_lt).ne'
  rw [htsum, taylorCoeffZero_diskMoebiusAdd_zero, norm_real, Real.norm_of_nonneg ha.1]
  field_simp [h1a, h1r, h1ar, h1ar2]; ring

/-- Sharpness of the first-order (`N = 1`) refined Bohr tail inequality on
`Complex.diskMoebiusAdd a` for all `a ∈ [0, 1)` and `r ∈ [0, 1)`. -/
theorem refined_bohr_tail_one_diskMoebiusAdd_eq {a r : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    (∑' n : ℕ, ‖taylorCoeffZero (diskMoebiusAdd a) (n + 1)‖ * r ^ (n + 1)) +
      (1 / (1 + ‖taylorCoeffZero (diskMoebiusAdd a) 0‖) + r / (1 - r)) *
        (∑' n : ℕ, ‖taylorCoeffZero (diskMoebiusAdd a) (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))) =
      (1 - ‖taylorCoeffZero (diskMoebiusAdd a) 0‖ ^ 2) * r / (1 - r) := by
  have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr.2).ne'
  have h1ar : 1 - a * r ≠ 0 := by nlinarith [ha.1, ha.2, hr.1, hr.2]
  rw [tsum_diskMoebiusAdd_linear_tail ha hr le_rfl, diskMoebiusAdd_quad_term_eq ha hr,
    taylorCoeffZero_diskMoebiusAdd_zero, norm_real, Real.norm_of_nonneg ha.1]
  simp only [Nat.sub_self, pow_zero, pow_one, mul_one]; field_simp [h1r, h1ar]; ring

/-- Sharpness of the second-order (`N = 2`) refined Bohr tail inequality on
`Complex.diskMoebiusAdd a` for all `a ∈ [0, 1)` and `r ∈ [0, 1)`. -/
theorem refined_bohr_tail_two_diskMoebiusAdd_eq {a r : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    (∑' n : ℕ, ‖taylorCoeffZero (diskMoebiusAdd a) (n + 2)‖ * r ^ (n + 2)) +
      (1 / (1 + ‖taylorCoeffZero (diskMoebiusAdd a) 0‖) + r / (1 - r)) *
        (∑' n : ℕ, ‖taylorCoeffZero (diskMoebiusAdd a) (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))) =
      (1 - ‖taylorCoeffZero (diskMoebiusAdd a) 0‖ ^ 2) * r ^ 2 / (1 - r) := by
  have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr.2).ne'
  have h1ar : 1 - a * r ≠ 0 := by nlinarith [ha.1, ha.2, hr.1, hr.2]
  rw [tsum_diskMoebiusAdd_linear_tail ha hr (by decide : 1 ≤ 2), diskMoebiusAdd_quad_term_eq ha hr,
    taylorCoeffZero_diskMoebiusAdd_zero, norm_real, Real.norm_of_nonneg ha.1,
    show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  field_simp [h1r, h1ar]; ring

end RefinedBohrTail

end Complex

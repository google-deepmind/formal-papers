/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.BekolleBonami.Basic
public import PaperLib.Analysis.Complex.BekolleBonami.GridGeometry

import PaperLib.Analysis.Complex.BekolleBonami.DyadicMaximal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Three-Grid Dyadic Domination and Weighted $L^2$ Theory of the Positive Bergman Operator

This module establishes the three-grid dyadic Carleson domination of the positive Bergman kernel
$|1 - \bar{\zeta} z|^{-2}$ on the open unit disc $\mathbb{D} = \mathrm{ball}(0, 1) \subset
\mathbb{C}$ and the Pott–Reguera quantitative Békollé–Bonami weighted $L^2(w)$ bounds for both the
shifted dyadic sparse Carleson averaging operator and the positive Bergman integral operator under
standard Lean axioms.

Combining the three-grid dyadic covering of short circle arcs (`{0, 1/3, 2/3}`) with minimal
spanning circle arcs, we dominate $|1 - \bar{\zeta} z|^{-2}$ pointwise by three shifted dyadic
Carleson averaging operators (`Complex.dyadicBergmanPosOp`). Using top-half disjointness and
Doob's weighted dyadic maximal inequality on $(w, w^{-1})$, we prove the quadratic weighted
$L^2(w)$ bound $\le 1024\,[w]_{B_{2,\mathcal{D}(\alpha)}}^2$ for each shift and deduce weighted
$L^2(w)$ boundedness of the positive Bergman operator for $w \in B_2(\mathbb{D})$, together with
constant-weight, origin-evaluation, and two-grid failure witnesses.

## Main declarations

* `Complex.exists_mem_threeGrid_circleArc_subset_dyadicArc`,
  `Complex.minSpanningArcLen_le_two_mul_norm_one_sub_star_mul`,
  `Complex.norm_one_sub_star_mul_inv_rpow_two_le_threeGrid`,
  `Complex.exists_positiveBergmanKernel_le_threeGrid`: three-grid dyadic arc covering and pointwise
  domination of the positive Bergman kernel $|1 - \bar{\zeta} z|^{-2}$.
* `Complex.dyadicBergmanPosOp`, `Complex.dyadicBergmanPosOp_def`,
  `Complex.dyadicBergmanPosOp_apply`, `Complex.dyadicBergmanPosOp_of_notMem_ball`,
  `Complex.dyadicBergmanPosOp_zero`, `Complex.dyadicBergmanPosOp_mono`,
  `Complex.measurable_dyadicBergmanPosOp`: shifted dyadic Carleson positive averaging operator and
  basic API.
* `Complex.lintegral_dyadicBergmanPosOp_rpow_two_le`,
  `Complex.exists_dyadicBergmanPosOp_l2_bound_of_isDyadicBekolleBonamiBp`: Pott–Reguera weighted
  $L^2(w)$ bound for `Complex.dyadicBergmanPosOp`.
* `Complex.lintegral_positiveBergman_rpow_two_le`,
  `Complex.exists_positiveBergman_l2_bound_of_isBekolleBonamiBp`: weighted $L^2(w)$ boundedness of
  the positive Bergman integral operator under `Complex.IsBekolleBonamiBp`.
* `Complex.isDyadicBekolleBonamiBp_const_one`, `Complex.isBekolleBonamiBp_const_one`,
  `Complex.dyadicBergmanPosOp_apply_zero`, `Complex.exists_circleArc_not_subset_twoGrid`:
  constant-weight non-vacuity witnesses, origin evaluation, and sharpness of three dyadic grids.

## References

* Zipeng Wang, Xianfeng Zhao, *Toeplitz operators on the weighted harmonic Bergman spaces*,
  arXiv:1603.06085 (2016) (source licensed under CC BY 4.0).
-/

public section

namespace Complex

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

private lemma lintegral_mul_le_weighted_l2 {μ : Measure ℂ} {w a b : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w μ) (hw_ae : ∀ᵐ z ∂μ, 0 < w z ∧ w z < ∞)
    (ha : AEMeasurable a μ) (hb : AEMeasurable b μ) :
    ∫⁻ z, a z * b z ∂μ ≤
      (∫⁻ z, a z ^ (2 : ℝ) * w z ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ z, b z ^ (2 : ℝ) * (w z)⁻¹ ∂μ) ^ (1 / 2 : ℝ) := by
  have hsplit : ∀ᵐ z ∂μ, a z * b z =
      (a z * w z ^ (1 / 2 : ℝ)) * (b z * (w z)⁻¹ ^ (1 / 2 : ℝ)) := by
    filter_upwards [hw_ae] with z hz
    have h1 : w z ^ (1 / 2 : ℝ) * (w z)⁻¹ ^ (1 / 2 : ℝ) = 1 := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.mul_inv_cancel hz.1.ne' hz.2.ne, ENNReal.one_rpow]
    calc a z * b z = a z * b z * (w z ^ (1 / 2 : ℝ) * (w z)⁻¹ ^ (1 / 2 : ℝ)) := by
          rw [h1, mul_one]
      _ = _ := by ring
  rw [lintegral_congr_ae hsplit]
  have hsq : ∀ x y : ℝ≥0∞, (x * y ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x ^ (2 : ℝ) * y := fun x y ↦ by
    rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  simpa only [Pi.mul_apply, Pi.inv_apply, hsq] using ENNReal.lintegral_mul_le_Lp_mul_Lq μ
    Real.HolderConjugate.two_two (ha.mul (hw_meas.pow_const (1 / 2 : ℝ)))
    (hb.mul (hw_meas.inv.pow_const (1 / 2 : ℝ)))

/-! ### 1. Three-grid dyadic covering and positive Bergman kernel domination -/

private lemma two_pow_emod_three (n : ℕ) : (2 : ℤ) ^ n % 3 = 1 ∨ (2 : ℤ) ^ n % 3 = 2 := by
  induction n with
  | zero => left; decide
  | succ m ih => rw [pow_succ]; rcases ih with h | h <;> omega

private lemma circleArc_subset_dyadicArc_of_no_interior_grid (α : ℝ) (n : ℕ) (a : ℝ) {len : ℝ}
    (hlen : ¬ ∃ m : ℤ, a < α + (m : ℝ) / (2 : ℝ) ^ n ∧ α + (m : ℝ) / (2 : ℝ) ^ n < a + len) :
    ∃ k < 2 ^ n, circleArc a len ⊆ dyadicArc α n k := by
  push Not at hlen
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2z : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
  let m₀ : ℤ := ⌊(a - α) * (2 : ℝ) ^ n⌋
  have hm₀_lo : α + (m₀ : ℝ) / (2 : ℝ) ^ n ≤ a := by
    rw [← le_sub_iff_add_le', div_le_iff₀ h2n]; exact Int.floor_le _
  have hm₀_hi : a + len ≤ α + ((m₀ + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n := hlen (m₀ + 1) <| by
    rw [← sub_lt_iff_lt_add', lt_div_iff₀ h2n]; simp [m₀, Int.lt_floor_add_one]
  let q : ℤ := m₀ / (2 : ℤ) ^ n; let k : ℕ := (m₀ % (2 : ℤ) ^ n).toNat
  have hk_cast : (k : ℤ) = m₀ % (2 : ℤ) ^ n := Int.toNat_of_nonneg (Int.emod_nonneg m₀ h2z.ne')
  have hk_lt : k < 2 ^ n := by
    have : (k : ℤ) < (2 : ℤ) ^ n := hk_cast.symm ▸ Int.emod_lt_of_pos m₀ h2z
    exact_mod_cast this
  have hm₀_eq : (m₀ : ℝ) = (q : ℝ) * (2 : ℝ) ^ n + (k : ℝ) := by
    have hdiv : m₀ = q * (2 : ℤ) ^ n + (k : ℤ) := by
      dsimp [q]; rw [hk_cast, mul_comm]; exact (Int.mul_ediv_add_emod m₀ ((2 : ℤ) ^ n)).symm
    exact_mod_cast hdiv
  refine ⟨k, hk_lt, fun w hw ↦ ?_⟩
  obtain ⟨t, ht, rfl⟩ := mem_circleArc_iff.mp hw
  rw [dyadicArc_def, mem_circleArc_iff]
  refine ⟨t - q, ⟨?_, ?_⟩, exp_two_pi_I_eq_iff.mpr ⟨q, by ring⟩⟩
  · have : α + (m₀ : ℝ) / (2 : ℝ) ^ n = α + (k : ℝ) / (2 : ℝ) ^ n + q := by
      rw [hm₀_eq, add_div, mul_div_cancel_right₀ _ h2n.ne']; ring
    linarith [ht.1]
  · have : α + ((m₀ + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n =
        α + (k : ℝ) / (2 : ℝ) ^ n + (2 : ℝ)⁻¹ ^ n + q := by
      push_cast; rw [hm₀_eq, inv_pow,
        show ((q : ℝ) * (2 : ℝ) ^ n + (k : ℝ) + 1) / (2 : ℝ) ^ n =
          (q : ℝ) + (k : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ n)⁻¹ by field_simp]; ring
    linarith [ht.2]

/-- **Three-grid dyadic covering lemma**: every normalized circle arc of length at most
`(2 / 3) * 2⁻ⁿ` is contained in a single dyadic arc from one of the three shifted grids
`α ∈ {0, 1 / 3, 2 / 3}`. -/
theorem exists_mem_threeGrid_circleArc_subset_dyadicArc (n : ℕ) (a : ℝ) {len : ℝ}
    (hlen0 : 0 < len) (hlen : len ≤ (2 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ n) :
    ∃ α ∈ ({(0 : ℝ), 1 / 3, 2 / 3} : Finset ℝ), ∃ k < 2 ^ n,
      circleArc a len ⊆ dyadicArc α n k := by
  let _ := hlen0; by_contra! hbad
  have hfail : ∀ j : ℕ, (j : ℝ) / 3 ∈ ({(0 : ℝ), 1 / 3, 2 / 3} : Finset ℝ) →
      ∃ m : ℤ, a < (j : ℝ) / 3 + (m : ℝ) / (2 : ℝ) ^ n ∧
        (j : ℝ) / 3 + (m : ℝ) / (2 : ℝ) ^ n < a + len := fun j hj ↦ by
    by_contra hno
    obtain ⟨k, hk, hsub⟩ := circleArc_subset_dyadicArc_of_no_interior_grid ((j : ℝ) / 3) n a hno
    exact hbad ((j : ℝ) / 3) hj k hk hsub
  obtain ⟨m₀, hm₀1, hm₀2⟩ := hfail 0 (by simp)
  obtain ⟨m₁, hm₁1, hm₁2⟩ := hfail 1 (by norm_num)
  obtain ⟨m₂, hm₂1, hm₂2⟩ := hfail 2 (by norm_num)
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hscale : 3 * (2 : ℝ) ^ n * len ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hlen (by positivity : (0 : ℝ) ≤ 3 * (2 : ℝ) ^ n)
    rwa [inv_pow, show 3 * (2 : ℝ) ^ n * (2 / 3 * ((2 : ℝ) ^ n)⁻¹) = 2 by field_simp] at hmul
  let x : ℝ := 3 * (2 : ℝ) ^ n * a; let K : ℤ := ⌊x⌋
  have hxK0 : (K : ℝ) ≤ x := Int.floor_le x; have hxK1 : x < (K : ℝ) + 1 := Int.lt_floor_add_one x
  have hbound : ∀ (j : ℕ) (m : ℤ), a < (j : ℝ) / 3 + (m : ℝ) / (2 : ℝ) ^ n →
      (j : ℝ) / 3 + (m : ℝ) / (2 : ℝ) ^ n < a + len →
      K + 1 ≤ (j : ℤ) * (2 : ℤ) ^ n + 3 * m ∧ (j : ℤ) * (2 : ℤ) ^ n + 3 * m ≤ K + 2 := by
    intro j m h1 h2; let N : ℤ := (j : ℤ) * (2 : ℤ) ^ n + 3 * m
    have heq : 3 * (2 : ℝ) ^ n * ((j : ℝ) / 3 + (m : ℝ) / (2 : ℝ) ^ n) = (N : ℝ) := by
      dsimp [N]; push_cast; field_simp
    have hlo : x < (N : ℝ) := by
      have := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < 3 * (2 : ℝ) ^ n); linarith
    have hhi : (N : ℝ) < x + 3 * (2 : ℝ) ^ n * len := by
      have := mul_lt_mul_of_pos_left h2 (by positivity : (0 : ℝ) < 3 * (2 : ℝ) ^ n)
      linarith [mul_add (3 * (2 : ℝ) ^ n) a len]
    have hlt1 : K < N := by exact_mod_cast (hxK0.trans_lt hlo)
    have hlt2 : N < K + 3 := by
      have : (N : ℝ) < ((K + 3 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  have hN₀ := hbound 0 m₀ hm₀1 hm₀2; have hN₁ := hbound 1 m₁ hm₁1 hm₁2
  have hN₂ := hbound 2 m₂ hm₂1 hm₂2
  have hdiv := Int.mul_ediv_add_emod ((2 : ℤ) ^ n) 3
  rcases two_pow_emod_three n with hr | hr <;> omega

private lemma four_mul_turnDist_le_norm_argProj_sub' (z ζ : ℂ) :
    4 * turnDist z ζ ≤ ‖argProj z - argProj ζ‖ := by
  let sh : ℤ := if 1 / 2 < argTurn z - argTurn ζ then 1
    else if 1 / 2 < argTurn ζ - argTurn z then -1 else 0
  let s : ℝ := argTurn ζ + sh
  have habs_s : |argTurn z - s| = turnDist z ζ := by
    obtain ⟨_, _⟩ := argTurn_mem_Ico z; obtain ⟨_, _⟩ := argTurn_mem_Ico ζ
    dsimp [s, sh]; rw [turnDist_def]; split_ifs <;> push_cast
    · rw [abs_of_neg (by linarith), abs_of_pos (by linarith), min_eq_right (by linarith)]; ring
    · rw [abs_of_pos (by linarith), abs_of_neg (by linarith), min_eq_right (by linarith)]; ring
    · have : |argTurn z - argTurn ζ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [add_zero, min_eq_left (by linarith)]
  have hexp_ζ : argProj ζ = Complex.exp (2 * Real.pi * I * s) :=
    (exp_two_pi_I_mul_argTurn ζ).symm.trans <|
      exp_two_pi_I_eq_iff.mpr ⟨-sh, by dsimp [s]; push_cast; ring⟩
  rw [← exp_two_pi_I_mul_argTurn z, hexp_ζ,
    show Complex.exp (2 * Real.pi * I * argTurn z) - Complex.exp (2 * Real.pi * I * s) =
      Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * I) *
        (Complex.exp (I * ((2 * Real.pi * (argTurn z - s) : ℝ) : ℂ)) - 1) by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2 <;> (push_cast; ring),
    norm_mul, norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two,
    show 2 * Real.pi * (argTurn z - s) / 2 = Real.pi * (argTurn z - s) by ring]
  have hd := turnDist_le_half z ζ
  have habs : |Real.sin (Real.pi * (argTurn z - s))| = Real.sin (Real.pi * turnDist z ζ) := by
    rw [← habs_s] at hd ⊢; rcases le_total 0 (argTurn z - s) with h0 | h0
    · rw [abs_of_nonneg h0] at hd ⊢
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le h0) (by nlinarith [Real.pi_pos]))
    · rw [abs_of_nonpos h0] at hd ⊢
      rw [show Real.pi * (argTurn z - s) = -(Real.pi * -(argTurn z - s)) by ring,
        Real.sin_neg, abs_neg]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le (neg_nonneg.mpr h0)) (by nlinarith [Real.pi_pos]))
  rw [habs]
  have hj := Real.mul_le_sin (mul_nonneg Real.pi_pos.le (turnDist_nonneg z ζ))
    (by nlinarith [Real.pi_pos])
  linarith [show 2 / Real.pi * (Real.pi * turnDist z ζ) = 2 * turnDist z ζ by
    field_simp [Real.pi_ne_zero]]

/-- On the open unit disc, the minimal spanning circle arc length `minSpanningArcLen z ζ` is at
most `2 * ‖1 - star ζ * z‖`. -/
theorem minSpanningArcLen_le_two_mul_norm_one_sub_star_mul {z ζ : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hζ : ζ ∈ ball (0 : ℂ) 1) :
    minSpanningArcLen z ζ ≤ 2 * ‖1 - star ζ * z‖ := by
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz; have hζn : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
  have hrad : 1 - ‖ζ‖ * ‖z‖ ≤ ‖1 - star ζ * z‖ := by
    simpa [norm_mul, norm_star] using norm_sub_norm_le (1 : ℂ) (star ζ * z)
  have hz_le : 1 - ‖z‖ ≤ ‖1 - star ζ * z‖ :=
    (by nlinarith [norm_nonneg z, norm_nonneg ζ] : 1 - ‖z‖ ≤ 1 - ‖ζ‖ * ‖z‖).trans hrad
  have hζ_le : 1 - ‖ζ‖ ≤ ‖1 - star ζ * z‖ :=
    (by nlinarith [norm_nonneg z, norm_nonneg ζ] : 1 - ‖ζ‖ ≤ 1 - ‖ζ‖ * ‖z‖).trans hrad
  have hturn_le : turnDist z ζ ≤ ‖1 - star ζ * z‖ := by
    by_cases hsmall : ‖z‖ ≤ 1 / 2 ∨ ‖ζ‖ ≤ 1 / 2
    · rcases hsmall with h | h <;> exact (turnDist_le_half z ζ).trans (by linarith)
    · push Not at hsmall; obtain ⟨hz_half, hζ_half⟩ := hsmall
      have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      let u := argProj z; let v := argProj ζ; let r : ℝ := ‖ζ‖ * ‖z‖; let w : ℂ := star v * u
      have hw_sq : w.re ^ 2 + w.im ^ 2 = 1 := by
        have : ‖w‖ ^ 2 = 1 ^ 2 := by simp [w, u, v]
        rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq, one_pow] at this
      have hprod : star ζ * z = (r : ℂ) * w := by
        have hzu : (‖z‖ : ℂ) * u = z := by
          dsimp [u]; rw [argProj_of_ne_zero hz0,
            mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0))]
        have hζv : (‖ζ‖ : ℂ) * v = ζ := by
          dsimp [v]; rw [argProj_of_ne_zero hζ0,
            mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hζ0))]
        rw [← hzu, ← hζv, star_mul, Complex.star_def, Complex.conj_ofReal]
        dsimp [r, w, Complex.star_def]; push_cast; ring
      have huv : ‖u - v‖ = ‖1 - w‖ := by
        have hv1 : star v * v = 1 := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            norm_argProj, one_pow, Complex.ofReal_one]
        calc ‖u - v‖ = ‖star v‖ * ‖u - v‖ := by simp [v]
          _ = ‖star v * (u - v)‖ := (norm_mul _ _).symm
          _ = ‖1 - w‖ := by rw [mul_sub, hv1, norm_sub_rev]
      have hsq : (1 / 2 * ‖1 - w‖) ^ 2 ≤ ‖1 - (r : ℂ) * w‖ ^ 2 := by
        have hr_ge : 1 / 4 ≤ r := by dsimp [r]; nlinarith
        rw [← Complex.normSq_eq_norm_sq (1 - (r : ℂ) * w), mul_pow,
          ← Complex.normSq_eq_norm_sq (1 - w), Complex.normSq_apply, Complex.normSq_apply]
        simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
          sub_im, one_im, mul_im, add_zero, zero_sub]
        nlinarith [sq_nonneg (1 - r), sq_nonneg (1 - w.re), sq_nonneg w.im]
      have hhalf : 1 / 2 * ‖u - v‖ ≤ ‖1 - star ζ * z‖ := by
        rw [huv, hprod]; nlinarith [norm_nonneg (1 - w), norm_nonneg (1 - (r : ℂ) * w)]
      linarith [four_mul_turnDist_le_norm_argProj_sub' z ζ]
  rw [minSpanningArcLen_def]
  exact (min_le_right _ _).trans (max_le (max_le (by linarith) (by linarith)) (by linarith))

/-- **Three-grid dyadic Carleson domination of the positive Bergman kernel**: for all
`z, ζ ∈ ball (0 : ℂ) 1`, `‖1 - star ζ * z‖ₑ⁻¹ ^ (2 : ℝ)` is bounded by `72` times the sum over the
three shifted dyadic grids `α ∈ {0, 1 / 3, 2 / 3}` of `(diskArea Q)⁻¹` over dyadic Carleson squares
`Q` containing both `z` and `ζ`. -/
theorem norm_one_sub_star_mul_inv_rpow_two_le_threeGrid {z ζ : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hζ : ζ ∈ ball (0 : ℂ) 1) :
    ‖1 - star ζ * z‖ₑ⁻¹ ^ (2 : ℝ) ≤
      (72 : ℝ≥0∞) * ∑ α ∈ ({(0 : ℝ), 1 / 3, 2 / 3} : Finset ℝ),
        ∑' n : ℕ, ∑ k ∈ Finset.range (2 ^ n),
          (dyadicSquare α n k).indicator
            (fun _ ↦ (dyadicSquare α n k).indicator
              (fun _ ↦ (diskArea (dyadicSquare α n k))⁻¹) ζ) z := by
  classical
  set a := minSpanningArcStart z ζ; set L := minSpanningArcLen z ζ; set s := ‖1 - star ζ * z‖
  have hL_pos : 0 < L := minSpanningArcLen_pos hz
  have hL_ker : L ≤ 2 * s := minSpanningArcLen_le_two_mul_norm_one_sub_star_mul hz hζ
  have hs_pos : 0 < s := by linarith
  have hlhs : ‖1 - star ζ * z‖ₑ⁻¹ ^ (2 : ℝ) = ENNReal.ofReal ((s ^ 2)⁻¹) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_inv_of_pos hs_pos, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (inv_pos.mpr hs_pos).le, inv_pow]
  have hsingle : ∀ α ∈ ({(0 : ℝ), 1 / 3, 2 / 3} : Finset ℝ), ∀ n k : ℕ, k < 2 ^ n →
      z ∈ dyadicSquare α n k → ζ ∈ dyadicSquare α n k →
        (diskArea (dyadicSquare α n k))⁻¹ ≤
          ∑ β ∈ ({(0 : ℝ), 1 / 3, 2 / 3} : Finset ℝ),
            ∑' m : ℕ, ∑ j ∈ Finset.range (2 ^ m),
              (dyadicSquare β m j).indicator
                (fun _ ↦ (dyadicSquare β m j).indicator
                  (fun _ ↦ (diskArea (dyadicSquare β m j))⁻¹) ζ) z := by
    intro α hα n k hk hzQ hζQ
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) hα)
    refine le_trans ?_ (le_tsum (fun m ↦ ∑ j ∈ Finset.range (2 ^ m),
      (dyadicSquare α m j).indicator (fun _ ↦ (dyadicSquare α m j).indicator
        (fun _ ↦ (diskArea (dyadicSquare α m j))⁻¹) ζ) z) n)
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_range.mpr hk))
    simp [hzQ, hζQ]
  rcases lt_or_ge (2 / 3 : ℝ) L with hbig | hsmall
  · have hinv_le : (s ^ 2)⁻¹ ≤ 72 := by
      rw [inv_le_comm₀ (sq_pos_of_pos hs_pos) (by norm_num)]; nlinarith
    have h1 := hsingle 0 (by simp) 0 0 (by norm_num)
      (by rwa [dyadicSquare_zero_zero]) (by rwa [dyadicSquare_zero_zero])
    rw [dyadicSquare_zero_zero, diskArea_ball, inv_one] at h1
    rw [hlhs]
    calc ENNReal.ofReal ((s ^ 2)⁻¹) ≤ ENNReal.ofReal 72 := ENNReal.ofReal_le_ofReal hinv_le
      _ = (72 : ℝ≥0∞) * 1 := by norm_num
      _ ≤ (72 : ℝ≥0∞) * _ := mul_le_mul_right h1 _
  · have hex : ∃ n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) < 3 / 2 * L := by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 3 / 2 * L)
        (by norm_num : (2 : ℝ)⁻¹ < 1)
      exact ⟨n, (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ n)).trans_lt hn⟩
    let n : ℕ := Nat.find hex
    have hn_lt : (2 : ℝ)⁻¹ ^ (n + 1) < 3 / 2 * L := Nat.find_spec hex
    have hL_ub : L ≤ (2 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ n := by
      by_cases hn0 : n = 0
      · simp [hn0, hsmall]
      · have hmin := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hn0) one_pos)
        push Not at hmin
        rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn0)] at hmin; linarith
    obtain ⟨α, hα, k, hk, hsub⟩ := exists_mem_threeGrid_circleArc_subset_dyadicArc n a hL_pos hL_ub
    have hL_pow : L ≤ (2 : ℝ)⁻¹ ^ n :=
      hL_ub.trans (mul_le_of_le_one_left (by positivity) (by norm_num))
    have hzQ : z ∈ dyadicSquare α n k := by
      rw [dyadicSquare_def, mem_carlesonSquare_iff]
      exact ⟨hz, dyadicArc_def α n k ▸ hsub (pointArc_subset_minSpanningArc_left z ζ
          (pointArc_def z ▸ (mem_carlesonTopHalf_iff.mp (mem_carlesonTopHalf_pointArc hz)).2.1)),
        ((le_max_left _ _).trans max_one_sub_norm_le_minSpanningArcLen).trans hL_pow⟩
    have hζQ : ζ ∈ dyadicSquare α n k := by
      rw [dyadicSquare_def, mem_carlesonSquare_iff]
      exact ⟨hζ, dyadicArc_def α n k ▸ hsub (pointArc_subset_minSpanningArc_right z ζ
          (pointArc_def ζ ▸ (mem_carlesonTopHalf_iff.mp (mem_carlesonTopHalf_pointArc hζ)).2.1)),
        ((le_max_right _ _).trans max_one_sub_norm_le_minSpanningArcLen).trans hL_pow⟩
    set δ : ℝ := (2 : ℝ)⁻¹ ^ n
    have hδ_pos : 0 < δ := by positivity
    have hδ_le1 : δ ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hδ_lt : δ < 6 * s := by
      have : δ = 2 * (2 : ℝ)⁻¹ ^ (n + 1) := by dsimp [δ]; rw [pow_succ]; ring
      linarith
    let A : ℝ := δ * (1 - (1 - δ) ^ 2)
    have hA_pos : 0 < A := by
      dsimp [A]; rw [show δ * (1 - (1 - δ) ^ 2) = δ ^ 2 * (2 - δ) by ring]
      exact mul_pos (sq_pos_of_pos hδ_pos) (by linarith)
    have hinv_le : (s ^ 2)⁻¹ ≤ 72 * A⁻¹ := by
      have hA_le : A ≤ 72 * s ^ 2 := by
        have : A ≤ 2 * δ ^ 2 := by dsimp [A]; nlinarith [sq_nonneg δ]
        nlinarith
      simpa [div_eq_mul_inv] using (div_le_div_iff₀ (sq_pos_of_pos hs_pos) hA_pos).mpr
        (by nlinarith : 1 * A ≤ 72 * s ^ 2)
    rw [hlhs]
    calc ENNReal.ofReal ((s ^ 2)⁻¹)
        ≤ ENNReal.ofReal (72 * A⁻¹) := ENNReal.ofReal_le_ofReal hinv_le
      _ = (72 : ℝ≥0∞) * (diskArea (dyadicSquare α n k))⁻¹ := by
          rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 72 = (72 : ℝ≥0∞) by norm_num,
            dyadicSquare_def, diskArea_carlesonSquare hδ_pos.le hδ_le1,
            ENNReal.ofReal_inv_of_pos hA_pos]
      _ ≤ (72 : ℝ≥0∞) * _ := mul_le_mul_right (hsingle α hα n k hk hzQ hζQ) _

/-- Existential form of the three-grid dyadic Carleson domination of the positive Bergman kernel. -/
theorem exists_positiveBergmanKernel_le_threeGrid :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ z ∈ ball (0 : ℂ) 1, ∀ ζ ∈ ball (0 : ℂ) 1,
      ‖1 - star ζ * z‖ₑ⁻¹ ^ (2 : ℝ) ≤
        (C : ℝ≥0∞) * ∑ α ∈ ({(0 : ℝ), 1 / 3, 2 / 3} : Finset ℝ),
          ∑' n : ℕ, ∑ k ∈ Finset.range (2 ^ n),
            (dyadicSquare α n k).indicator
              (fun _ ↦ (dyadicSquare α n k).indicator
                (fun _ ↦ (diskArea (dyadicSquare α n k))⁻¹) ζ) z :=
  ⟨72, by norm_num, fun _ hz _ hζ ↦ norm_one_sub_star_mul_inv_rpow_two_le_threeGrid hz hζ⟩

/-! ### 2. Dyadic sparse positive Bergman operator and weighted $L^2(w)$ bound -/

/-- The dyadic Carleson positive averaging operator associated with shift `α : ℝ` on the open unit
disc. -/
noncomputable def dyadicBergmanPosOp (α : ℝ) (g : ℂ → ℝ≥0∞) (z : ℂ) : ℝ≥0∞ :=
  ∑' n : ℕ, ∑ k ∈ Finset.range (2 ^ n),
    (ball (0 : ℂ) 1 ∩ dyadicSquare α n k).indicator
      (fun _ ↦ (diskArea (dyadicSquare α n k))⁻¹ * ∫⁻ ζ in dyadicSquare α n k, g ζ ∂diskArea) z

theorem dyadicBergmanPosOp_def (α : ℝ) (g : ℂ → ℝ≥0∞) :
    dyadicBergmanPosOp α g = fun z ↦
      ∑' n : ℕ, ∑ k ∈ Finset.range (2 ^ n),
        (ball (0 : ℂ) 1 ∩ dyadicSquare α n k).indicator
          (fun _ ↦ (diskArea (dyadicSquare α n k))⁻¹ *
            ∫⁻ ζ in dyadicSquare α n k, g ζ ∂diskArea) z := by ext z; rfl

@[simp, grind =]
theorem dyadicBergmanPosOp_apply (α : ℝ) (g : ℂ → ℝ≥0∞) (z : ℂ) :
    dyadicBergmanPosOp α g z =
      ∑' n : ℕ, ∑ k ∈ Finset.range (2 ^ n),
        (ball (0 : ℂ) 1 ∩ dyadicSquare α n k).indicator
          (fun _ ↦ (diskArea (dyadicSquare α n k))⁻¹ *
            ∫⁻ ζ in dyadicSquare α n k, g ζ ∂diskArea) z := by rfl

/-- Off the open unit disc, `dyadicBergmanPosOp α g` vanishes identically. -/
theorem dyadicBergmanPosOp_of_notMem_ball {α : ℝ} {g : ℂ → ℝ≥0∞} {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : dyadicBergmanPosOp α g z = 0 := by
  rw [dyadicBergmanPosOp_apply]
  simp [Set.indicator_of_notMem (fun h : z ∈ ball (0 : ℂ) 1 ∩ _ ↦ hz h.1)]

/-- Action of `dyadicBergmanPosOp α` on the zero function. -/
theorem dyadicBergmanPosOp_zero (α : ℝ) (z : ℂ) : dyadicBergmanPosOp α 0 z = 0 := by
  simp

/-- Pointwise monotonicity of `dyadicBergmanPosOp α`. -/
theorem dyadicBergmanPosOp_mono {α : ℝ} {f g : ℂ → ℝ≥0∞} (hfg : f ≤ g) (z : ℂ) :
    dyadicBergmanPosOp α f z ≤ dyadicBergmanPosOp α g z := by
  rw [dyadicBergmanPosOp_apply, dyadicBergmanPosOp_apply]
  exact tsum_le_tsum fun n ↦ Finset.sum_le_sum fun k _ ↦
    Set.indicator_le_indicator (mul_le_mul_right (lintegral_mono hfg) _)

/-- Measurability of `dyadicBergmanPosOp α g`. -/
theorem measurable_dyadicBergmanPosOp (α : ℝ) (g : ℂ → ℝ≥0∞) :
    Measurable (dyadicBergmanPosOp α g) := by
  rw [dyadicBergmanPosOp_def]
  exact Measurable.tsum fun n ↦ Finset.measurable_sum _ fun k _ ↦
    measurable_const.indicator (isOpen_ball.measurableSet.inter measurableSet_dyadicSquare)

private lemma setLIntegral_pos_of_ae_pos' {E : Set ℂ} (hE : 0 < diskArea E)
    {g : ℂ → ℝ≥0∞} (hg_meas : Measurable g) (hg_pos : ∀ᵐ u ∂diskArea.restrict E, 0 < g u) :
    0 < ∫⁻ u in E, g u ∂diskArea := by
  by_contra! hle
  have h0 := (lintegral_eq_zero_iff hg_meas).mp (nonpos_iff_eq_zero.mp hle)
  have hf : ∀ᵐ _ ∂diskArea.restrict E, False := by
    filter_upwards [hg_pos, h0] with u hu hu0; simp [hu0] at hu
  exact hE.ne' (by simpa using ae_iff.mp hf)

private lemma dyadicSquare_weights_pos_lt_top_and_prod_le {α : ℝ} {w : ℂ → ℝ≥0∞}
    (hw_meas : Measurable w) (hw : IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) 2 w)
    {n k : ℕ} (hk : k < 2 ^ n) :
    let Q := dyadicSquare α n k
    (0 < ∫⁻ u in Q, w u ∂diskArea ∧ ∫⁻ u in Q, w u ∂diskArea < ∞) ∧
      (0 < ∫⁻ u in Q, (w u)⁻¹ ∂diskArea ∧ ∫⁻ u in Q, (w u)⁻¹ ∂diskArea < ∞) ∧
      (diskArea Q)⁻¹ * (∫⁻ u in Q, w u ∂diskArea) * (∫⁻ u in Q, (w u)⁻¹ ∂diskArea) ≤
        dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) 2 w * diskArea Q := by
  intro Q; obtain ⟨_, hw_ae, hw_int, hchar⟩ := isDyadicBekolleBonamiBp_iff.mp hw
  have hQ_sub : Q ⊆ ball (0 : ℂ) 1 := dyadicSquare_subset_ball
  have hQ_pos : 0 < diskArea Q := diskArea_dyadicSquare_pos α n k
  have hQ_top : diskArea Q ≠ ∞ := diskArea_dyadicSquare_ne_top α n k
  have hw_Q : ∀ᵐ u ∂diskArea.restrict Q, 0 < w u ∧ w u < ∞ :=
    ae_mono (Measure.restrict_mono hQ_sub le_rfl) hw_ae
  have hW_pos : 0 < ∫⁻ u in Q, w u ∂diskArea :=
    setLIntegral_pos_of_ae_pos' hQ_pos hw_meas (hw_Q.mono fun _ h ↦ h.1)
  have hσ_pos : 0 < ∫⁻ u in Q, (w u)⁻¹ ∂diskArea :=
    setLIntegral_pos_of_ae_pos' hQ_pos hw_meas.inv (hw_Q.mono fun _ h ↦ ENNReal.inv_pos.mpr h.2.ne)
  have hchar_le : ((diskArea Q)⁻¹ * ∫⁻ u in Q, w u ∂diskArea) *
      ((diskArea Q)⁻¹ * ∫⁻ u in Q, (w u)⁻¹ ∂diskArea) ≤
        dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) 2 w := by
    rw [dyadicBekolleBonamiChar_def]
    refine le_iSup₂_of_le n k (le_iSup_of_le hk ?_)
    have hexp1 : (2 : ℝ) - 1 = 1 := by norm_num
    simp [Set.inter_eq_left.mpr hQ_sub, Q, hexp1, ENNReal.rpow_neg_one]
  have hprod_lt := hchar_le.trans_lt hchar
  have hσ_lt : ∫⁻ u in Q, (w u)⁻¹ ∂diskArea < ∞ := by
    by_contra htop; push Not at htop
    rw [top_le_iff.mp htop, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr hQ_top),
      ENNReal.mul_top (mul_ne_zero (ENNReal.inv_ne_zero.mpr hQ_top) hW_pos.ne')] at hprod_lt
    exact lt_irrefl _ hprod_lt
  have hmul_le : (diskArea Q)⁻¹ * (∫⁻ u in Q, w u ∂diskArea) * (∫⁻ u in Q, (w u)⁻¹ ∂diskArea) ≤
      dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) 2 w * diskArea Q := by
    have h := mul_le_mul_left hchar_le (diskArea Q)
    rwa [show ((diskArea Q)⁻¹ * ∫⁻ u in Q, w u ∂diskArea) *
        ((diskArea Q)⁻¹ * ∫⁻ u in Q, (w u)⁻¹ ∂diskArea) * diskArea Q =
      (diskArea Q)⁻¹ * (∫⁻ u in Q, w u ∂diskArea) * (∫⁻ u in Q, (w u)⁻¹ ∂diskArea) *
        ((diskArea Q)⁻¹ * diskArea Q) by ring,
      ENNReal.inv_mul_cancel hQ_pos.ne' hQ_top, mul_one] at h
  exact ⟨⟨hW_pos, (lintegral_mono_set hQ_sub).trans_lt hw_int⟩, ⟨hσ_pos, hσ_lt⟩, hmul_le⟩

private lemma tsum_lintegral_dyadicTopHalf_eq (α : ℝ) {H : ℂ → ℝ≥0∞} (hH : Measurable H) :
    (∑' n : ℕ, ∑ k ∈ Finset.range (2 ^ n),
      ∫⁻ u in dyadicTopHalf α (1 / 2) n k, H u ∂diskArea) =
        ∫⁻ u in ball (0 : ℂ) 1, H u ∂diskArea := by
  have hm_ind : ∀ n k : ℕ, Measurable ((dyadicTopHalf α (1 / 2) n k).indicator H) :=
    fun n k ↦ hH.indicator (dyadicTopHalf_def α (1 / 2) n k ▸ measurableSet_carlesonTopHalf)
  have hsub : ∀ n k : ℕ, dyadicTopHalf α (1 / 2) n k ⊆ ball (0 : ℂ) 1 := fun n k ↦
    (dyadicTopHalf_def α (1 / 2) n k ▸ carlesonTopHalf_subset_carlesonSquare).trans
      (dyadicSquare_def α n k ▸ dyadicSquare_subset_ball)
  have hterm : ∀ n k : ℕ, ∫⁻ u in dyadicTopHalf α (1 / 2) n k, H u ∂diskArea =
      ∫⁻ u in ball (0 : ℂ) 1, (dyadicTopHalf α (1 / 2) n k).indicator H u ∂diskArea := fun n k ↦ by
    rw [lintegral_indicator (dyadicTopHalf_def α (1 / 2) n k ▸ measurableSet_carlesonTopHalf),
      Measure.restrict_restrict
        (dyadicTopHalf_def α (1 / 2) n k ▸ measurableSet_carlesonTopHalf),
      Set.inter_eq_left.mpr (hsub n k)]
  simp_rw [hterm, ← lintegral_finsetSum (Finset.range _) (fun k _ ↦ hm_ind _ k)]
  rw [← lintegral_tsum (fun n ↦ (Finset.measurable_sum _ fun k _ ↦ hm_ind n k).aemeasurable)]
  refine setLIntegral_congr_fun isOpen_ball.measurableSet fun u hu ↦ ?_
  rw [tsum_eq_single (dyadicGen u)]
  · rw [Finset.sum_eq_single (dyadicIdx α u)]
    · exact Set.indicator_of_mem (mem_dyadicTopHalf_dyadicGen_dyadicIdx α hu) H
    · intro k hk hne
      exact Set.indicator_of_notMem (fun hmem ↦ hne
        (eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf (Finset.mem_range.mp hk) hmem).2) H
    · intro hnot; exact absurd (Finset.mem_range.mpr (dyadicIdx_lt_two_pow α u)) hnot
  · intro n hne
    exact Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (fun hmem ↦ hne
      (eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf (Finset.mem_range.mp hk) hmem).1) H

private lemma lintegral_dyadicBergmanPosOp_pairing_le_meas {α : ℝ} {w : ℂ → ℝ≥0∞}
    (hw_meas : Measurable w) (hw : IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) 2 w)
    {f g : ℂ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ z in ball (0 : ℂ) 1, dyadicBergmanPosOp α f z * g z * w z ∂diskArea ≤
      32 * dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) 2 w *
        (∫⁻ z in ball (0 : ℂ) 1, f z ^ (2 : ℝ) * w z ∂diskArea) ^ (1 / 2 : ℝ) *
        (∫⁻ z in ball (0 : ℂ) 1, g z ^ (2 : ℝ) * w z ∂diskArea) ^ (1 / 2 : ℝ) := by
  obtain ⟨_, hw_ae, hw_int, _⟩ := isDyadicBekolleBonamiBp_iff.mp hw
  let σ : ℂ → ℝ≥0∞ := fun u ↦ (w u)⁻¹
  have hσ_int : ∫⁻ z in ball (0 : ℂ) 1, σ z ∂diskArea < ∞ := by
    have h0 := (dyadicSquare_weights_pos_lt_top_and_prod_le hw_meas hw (n := 0) (k := 0)
      (by norm_num)).2.1.2
    rwa [dyadicSquare_zero_zero] at h0
  let M₁ : ℂ → ℝ≥0∞ := weightedDyadicMaximal α σ (fun ζ ↦ f ζ * w ζ)
  let M₂ : ℂ → ℝ≥0∞ := weightedDyadicMaximal α w g
  have hM₁_meas : Measurable M₁ := measurable_weightedDyadicMaximal α σ (fun ζ ↦ f ζ * w ζ)
  have hM₂_meas : Measurable M₂ := measurable_weightedDyadicMaximal α w g
  set B := dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) 2 w
  have hlhs_eq : ∫⁻ z in ball (0 : ℂ) 1, dyadicBergmanPosOp α f z * g z * w z ∂diskArea =
      ∑' n : ℕ, ∑ k ∈ Finset.range (2 ^ n),
        ((diskArea (dyadicSquare α n k))⁻¹ * ∫⁻ ζ in dyadicSquare α n k, f ζ ∂diskArea) *
          ∫⁻ z in dyadicSquare α n k, g z * w z ∂diskArea := by
    have hexpand : ∀ z, dyadicBergmanPosOp α f z * g z * w z =
        ∑' n : ℕ, ∑ k ∈ Finset.range (2 ^ n),
          (ball (0 : ℂ) 1 ∩ dyadicSquare α n k).indicator
            (fun u ↦ ((diskArea (dyadicSquare α n k))⁻¹ *
              ∫⁻ ζ in dyadicSquare α n k, f ζ ∂diskArea) * (g u * w u)) z := fun z ↦ by
      rw [dyadicBergmanPosOp_apply, mul_assoc, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun n ↦ ?_; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by
        by_cases hz : z ∈ ball (0 : ℂ) 1 ∩ dyadicSquare α n k <;> simp [hz]
    have hm_term : ∀ n k, Measurable ((ball (0 : ℂ) 1 ∩ dyadicSquare α n k).indicator
        (fun u ↦ ((diskArea (dyadicSquare α n k))⁻¹ *
          ∫⁻ ζ in dyadicSquare α n k, f ζ ∂diskArea) * (g u * w u))) :=
      fun n k ↦ (measurable_const.mul (hg.mul hw_meas)).indicator
        (isOpen_ball.measurableSet.inter measurableSet_dyadicSquare)
    simp_rw [hexpand]
    rw [lintegral_tsum (fun n ↦ (Finset.measurable_sum _ fun k _ ↦ hm_term n k).aemeasurable)]
    refine tsum_congr fun n ↦ ?_
    rw [lintegral_finsetSum _ (fun k _ ↦ hm_term n k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Set.inter_eq_right.mpr dyadicSquare_subset_ball,
      lintegral_indicator measurableSet_dyadicSquare,
      Measure.restrict_restrict measurableSet_dyadicSquare,
      Set.inter_eq_left.mpr dyadicSquare_subset_ball]
    exact lintegral_const_mul _ (hg.mul hw_meas)
  rw [hlhs_eq]
  have hterm_le : ∀ n k : ℕ, k < 2 ^ n →
      ((diskArea (dyadicSquare α n k))⁻¹ * ∫⁻ ζ in dyadicSquare α n k, f ζ ∂diskArea) *
          (∫⁻ z in dyadicSquare α n k, g z * w z ∂diskArea) ≤
        4 * B * ∫⁻ u in dyadicTopHalf α (1 / 2) n k, M₁ u * M₂ u ∂diskArea := by
    intro n k hk; set Q := dyadicSquare α n k; set T := dyadicTopHalf α (1 / 2) n k
    obtain ⟨⟨hW_pos, hW_lt⟩, ⟨hσ_pos, hσ_lt⟩, hprod_le⟩ :=
      dyadicSquare_weights_pos_lt_top_and_prod_le hw_meas hw hk
    have hw_Q : ∀ᵐ ζ ∂diskArea.restrict Q, 0 < w ζ ∧ w ζ < ∞ :=
      ae_mono (Measure.restrict_mono dyadicSquare_subset_ball le_rfl) hw_ae
    have hf_eq : ∫⁻ ζ in Q, f ζ ∂diskArea = ∫⁻ ζ in Q, (f ζ * w ζ) * σ ζ ∂diskArea :=
      lintegral_congr_ae (hw_Q.mono fun ζ hζ ↦ by
        dsimp [σ]; rw [mul_assoc, ENNReal.mul_inv_cancel hζ.1.ne' hζ.2.ne, mul_one])
    rw [hf_eq]
    set A₁ := (∫⁻ ζ in Q, σ ζ ∂diskArea)⁻¹ * ∫⁻ ζ in Q, (f ζ * w ζ) * σ ζ ∂diskArea
    set A₂ := (∫⁻ z in Q, w z ∂diskArea)⁻¹ * ∫⁻ z in Q, g z * w z ∂diskArea
    have hrewrite : ((diskArea Q)⁻¹ * ∫⁻ ζ in Q, (f ζ * w ζ) * σ ζ ∂diskArea) *
        (∫⁻ z in Q, g z * w z ∂diskArea) =
        ((diskArea Q)⁻¹ * (∫⁻ z in Q, w z ∂diskArea) * (∫⁻ ζ in Q, σ ζ ∂diskArea)) *
          (A₁ * A₂) := by
      dsimp [A₁, A₂]
      calc _ = (diskArea Q)⁻¹ *
              (((∫⁻ ζ in Q, σ ζ ∂diskArea) * (∫⁻ ζ in Q, σ ζ ∂diskArea)⁻¹) *
                ∫⁻ ζ in Q, (f ζ * w ζ) * σ ζ ∂diskArea) *
              (((∫⁻ z in Q, w z ∂diskArea) * (∫⁻ z in Q, w z ∂diskArea)⁻¹) *
                ∫⁻ z in Q, g z * w z ∂diskArea) := by
              rw [ENNReal.mul_inv_cancel hσ_pos.ne' hσ_lt.ne,
                ENNReal.mul_inv_cancel hW_pos.ne' hW_lt.ne, one_mul, one_mul]
        _ = _ := by ring
    have hQT : diskArea Q ≤ 4 * diskArea T := by
      dsimp [Q, T]; rw [dyadicSquare_def, dyadicTopHalf_def]
      exact diskArea_carlesonSquare_le_four_mul_topHalf (by positivity)
        (pow_le_one₀ (by positivity) (by norm_num))
    have hT_int : diskArea T * (A₁ * A₂) ≤ ∫⁻ u in T, M₁ u * M₂ u ∂diskArea := by
      rw [mul_comm (diskArea T), ← setLIntegral_const T (A₁ * A₂)]
      refine setLIntegral_mono (hM₁_meas.mul hM₂_meas) fun u hu ↦ ?_
      have huQ : u ∈ Q := by
        dsimp [Q]; rw [dyadicSquare_def]; dsimp [T] at hu; rw [dyadicTopHalf_def] at hu
        exact carlesonTopHalf_subset_carlesonSquare hu
      exact mul_le_mul'
        (by dsimp [M₁]; rw [weightedDyadicMaximal_def]
            exact le_iSup₂_of_le n k (le_iSup₂_of_le hk huQ (le_iSup_of_le hσ_pos le_rfl)))
        (by dsimp [M₂]; rw [weightedDyadicMaximal_def]
            exact le_iSup₂_of_le n k (le_iSup₂_of_le hk huQ (le_iSup_of_le hW_pos le_rfl)))
    rw [hrewrite]
    calc _ ≤ (B * diskArea Q) * (A₁ * A₂) := mul_le_mul_left hprod_le _
      _ ≤ (B * (4 * diskArea T)) * (A₁ * A₂) := mul_le_mul_left (mul_le_mul_right hQT B) _
      _ = 4 * B * (diskArea T * (A₁ * A₂)) := by ring
      _ ≤ 4 * B * ∫⁻ u in T, M₁ u * M₂ u ∂diskArea := mul_le_mul_right hT_int _
  have hsum_le : (∑' n : ℕ, ∑ k ∈ Finset.range (2 ^ n),
      ((diskArea (dyadicSquare α n k))⁻¹ * ∫⁻ ζ in dyadicSquare α n k, f ζ ∂diskArea) *
        (∫⁻ z in dyadicSquare α n k, g z * w z ∂diskArea)) ≤
      4 * B * ∫⁻ u in ball (0 : ℂ) 1, M₁ u * M₂ u ∂diskArea := by
    calc _ ≤ ∑' n : ℕ, ∑ k ∈ Finset.range (2 ^ n),
            4 * B * ∫⁻ u in dyadicTopHalf α (1 / 2) n k, M₁ u * M₂ u ∂diskArea :=
          tsum_le_tsum fun n ↦ Finset.sum_le_sum fun k hk ↦ hterm_le n k (Finset.mem_range.mp hk)
      _ = 4 * B * ∑' n : ℕ, ∑ k ∈ Finset.range (2 ^ n),
            ∫⁻ u in dyadicTopHalf α (1 / 2) n k, M₁ u * M₂ u ∂diskArea := by
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun n ↦ (Finset.mul_sum _ _ _).symm
      _ = 4 * B * ∫⁻ u in ball (0 : ℂ) 1, M₁ u * M₂ u ∂diskArea :=
          congrArg (4 * B * ·)
            (tsum_lintegral_dyadicTopHalf_eq α (H := fun u ↦ M₁ u * M₂ u) (hM₁_meas.mul hM₂_meas))
  have hcs : ∫⁻ u in ball (0 : ℂ) 1, M₁ u * M₂ u ∂diskArea ≤
      (∫⁻ u in ball (0 : ℂ) 1, M₁ u ^ (2 : ℝ) * σ u ∂diskArea) ^ (1 / 2 : ℝ) *
        (∫⁻ u in ball (0 : ℂ) 1, M₂ u ^ (2 : ℝ) * w u ∂diskArea) ^ (1 / 2 : ℝ) := by
    have hinv_ae : ∀ᵐ u ∂diskArea.restrict (ball (0 : ℂ) 1), 0 < σ u ∧ σ u < ∞ :=
      hw_ae.mono fun _ hu ↦ ⟨ENNReal.inv_pos.mpr hu.2.ne, ENNReal.inv_lt_top.mpr hu.1⟩
    simpa [σ] using lintegral_mul_le_weighted_l2 (w := σ) hw_meas.inv.aemeasurable hinv_ae
      hM₁_meas.aemeasurable hM₂_meas.aemeasurable
  have hdoob1 : ∫⁻ u in ball (0 : ℂ) 1, M₁ u ^ (2 : ℝ) * σ u ∂diskArea ≤
      8 * ∫⁻ u in ball (0 : ℂ) 1, f u ^ (2 : ℝ) * w u ∂diskArea := by
    have hd := lintegral_weightedDyadicMaximal_rpow_le (α := α) hw_meas.inv hσ_int (hf.mul hw_meas)
      (q := 2) one_lt_two
    rw [show ENNReal.ofReal ((2 : ℝ) ^ (2 : ℝ) * (2 / (2 - 1))) = (8 : ℝ≥0∞) by norm_num] at hd
    refine hd.trans (le_of_eq (congrArg (8 * ·) (lintegral_congr_ae (hw_ae.mono fun u hu ↦ ?_))))
    dsimp [σ]
    rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ENNReal.rpow_two (w u), sq, mul_assoc,
      mul_assoc, ENNReal.mul_inv_cancel hu.1.ne' hu.2.ne, mul_one]
  have hdoob2 : ∫⁻ u in ball (0 : ℂ) 1, M₂ u ^ (2 : ℝ) * w u ∂diskArea ≤
      8 * ∫⁻ u in ball (0 : ℂ) 1, g u ^ (2 : ℝ) * w u ∂diskArea := by
    have hd := lintegral_weightedDyadicMaximal_rpow_le (α := α) hw_meas hw_int hg
      (q := 2) one_lt_two
    rwa [show ENNReal.ofReal ((2 : ℝ) ^ (2 : ℝ) * (2 / (2 - 1))) = (8 : ℝ≥0∞) by norm_num] at hd
  have hhalf_nn : (0 : ℝ) ≤ 1 / 2 := by positivity
  set If := (∫⁻ z in ball (0 : ℂ) 1, f z ^ (2 : ℝ) * w z ∂diskArea) ^ (1 / 2 : ℝ)
  set Ig := (∫⁻ z in ball (0 : ℂ) 1, g z ^ (2 : ℝ) * w z ∂diskArea) ^ (1 / 2 : ℝ)
  calc _ ≤ 4 * B * ∫⁻ u in ball (0 : ℂ) 1, M₁ u * M₂ u ∂diskArea := hsum_le
    _ ≤ 4 * B * ((∫⁻ u in ball (0 : ℂ) 1, M₁ u ^ (2 : ℝ) * σ u ∂diskArea) ^ (1 / 2 : ℝ) *
          (∫⁻ u in ball (0 : ℂ) 1, M₂ u ^ (2 : ℝ) * w u ∂diskArea) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_right hcs _
    _ ≤ 4 * B * ((8 * ∫⁻ u in ball (0 : ℂ) 1, f u ^ (2 : ℝ) * w u ∂diskArea) ^ (1 / 2 : ℝ) *
          (8 * ∫⁻ u in ball (0 : ℂ) 1, g u ^ (2 : ℝ) * w u ∂diskArea) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_right (mul_le_mul' (ENNReal.rpow_le_rpow hdoob1 hhalf_nn)
          (ENNReal.rpow_le_rpow hdoob2 hhalf_nn)) _
    _ = 32 * B * If * Ig := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hhalf_nn, ENNReal.mul_rpow_of_nonneg _ _ hhalf_nn]
        have h8 : (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 8 := by
          rw [← ENNReal.rpow_add _ _ (by norm_num) (by norm_num),
            show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
        calc 4 * B * (((8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * If) * ((8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * Ig))
            = 4 * ((8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * (8 : ℝ≥0∞) ^ (1 / 2 : ℝ)) * B * If * Ig := by ring
          _ = 32 * B * If * Ig := by rw [h8]; ring

private lemma lintegral_dyadicBergmanPosOp_rpow_two_le_meas {α : ℝ} {w : ℂ → ℝ≥0∞}
    (hw_meas : Measurable w) (hw : IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) 2 w)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z in ball (0 : ℂ) 1, (dyadicBergmanPosOp α f z) ^ (2 : ℝ) * w z ∂diskArea ≤
      1024 * (dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) 2 w) ^ (2 : ℝ) *
        ∫⁻ z in ball (0 : ℂ) 1, f z ^ (2 : ℝ) * w z ∂diskArea := by
  obtain ⟨_, _, hw_int, _⟩ := isDyadicBekolleBonamiBp_iff.mp hw
  set B := dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) 2 w
  let g : ℕ → ℂ → ℝ≥0∞ := fun M z ↦ min (M : ℝ≥0∞) (dyadicBergmanPosOp α f z)
  have hg_meas : ∀ M, Measurable (g M) :=
    fun M ↦ measurable_const.min (measurable_dyadicBergmanPosOp α f)
  have hM_bound : ∀ M : ℕ, ∫⁻ z in ball (0 : ℂ) 1, (g M z) ^ (2 : ℝ) * w z ∂diskArea ≤
      1024 * B ^ (2 : ℝ) * ∫⁻ z in ball (0 : ℂ) 1, f z ^ (2 : ℝ) * w z ∂diskArea := by
    intro M; set I_M := ∫⁻ z in ball (0 : ℂ) 1, (g M z) ^ (2 : ℝ) * w z ∂diskArea
    by_cases hI0 : I_M = 0
    · simp [hI0]
    · have hI_lt : I_M < ∞ :=
        (lintegral_mono fun z ↦ mul_le_mul_left
            (ENNReal.rpow_le_rpow (min_le_left _ _) zero_le_two) (w z)).trans_lt <| by
          rw [lintegral_const_mul _ hw_meas]
          exact ENNReal.mul_lt_top
            (ENNReal.rpow_lt_top_of_nonneg zero_le_two (ENNReal.natCast_ne_top M)) hw_int
      have hpair : I_M ^ (1 / 2 : ℝ) * I_M ^ (1 / 2 : ℝ) ≤ 32 * B *
          (∫⁻ z in ball (0 : ℂ) 1, f z ^ (2 : ℝ) * w z ∂diskArea) ^ (1 / 2 : ℝ) *
          I_M ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_add _ _ hI0 hI_lt.ne, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
          ENNReal.rpow_one]
        refine le_trans (lintegral_mono fun z ↦ ?_)
          (lintegral_dyadicBergmanPosOp_pairing_le_meas hw_meas hw hf (hg_meas M))
        rw [ENNReal.rpow_two, sq]
        exact mul_le_mul_left (mul_le_mul_left (min_le_right _ _) (g M z)) (w z)
      have hhalf := (ENNReal.mul_le_mul_iff_left
        (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hI0) hI_lt.ne).ne'
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hI_lt.ne).ne).mp hpair
      have hsq := ENNReal.rpow_le_rpow hhalf zero_le_two
      rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
        ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
        show (32 : ℝ≥0∞) ^ (2 : ℝ) = 1024 by norm_num] at hsq
  have hmono : Monotone fun M : ℕ ↦ fun z ↦ (g M z) ^ (2 : ℝ) * w z := fun _ _ hle z ↦
    mul_le_mul_left (ENNReal.rpow_le_rpow (min_le_min_right _ (Nat.cast_le.mpr hle)) zero_le_two) _
  have hsup : ∀ z, (⨆ M : ℕ, (g M z) ^ (2 : ℝ) * w z) =
      (dyadicBergmanPosOp α f z) ^ (2 : ℝ) * w z := fun z ↦ by
    rw [← ENNReal.iSup_mul]; congr 1
    refine le_antisymm (iSup_le fun M ↦ ENNReal.rpow_le_rpow (min_le_right _ _) zero_le_two) ?_
    set X := dyadicBergmanPosOp α f z
    rcases eq_or_ne X ∞ with hX | hX
    · rw [hX, ENNReal.top_rpow_of_pos zero_lt_two, ← ENNReal.iSup_natCast]
      refine iSup_le fun M ↦ le_iSup_of_le M ?_
      change (M : ℝ≥0∞) ≤ (min (M : ℝ≥0∞) X) ^ (2 : ℝ)
      rw [hX, min_eq_left le_top, ENNReal.rpow_two, sq]
      rcases eq_or_ne M 0 with rfl | hM0
      · simp
      · exact le_mul_of_one_le_right' (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hM0))
    · obtain ⟨M, hM⟩ := exists_nat_ge X.toReal
      refine le_iSup_of_le M ?_
      have hXM : X ≤ M := by
        rw [← ENNReal.ofReal_toReal hX]
        exact (ENNReal.ofReal_le_ofReal hM).trans_eq (ENNReal.ofReal_natCast M)
      change X ^ (2 : ℝ) ≤ (min (M : ℝ≥0∞) X) ^ (2 : ℝ); rw [min_eq_right hXM]
  calc ∫⁻ z in ball (0 : ℂ) 1, (dyadicBergmanPosOp α f z) ^ (2 : ℝ) * w z ∂diskArea
      = ∫⁻ z in ball (0 : ℂ) 1, (⨆ M : ℕ, (g M z) ^ (2 : ℝ) * w z) ∂diskArea := by simp_rw [hsup]
    _ = ⨆ M : ℕ, ∫⁻ z in ball (0 : ℂ) 1, (g M z) ^ (2 : ℝ) * w z ∂diskArea :=
          lintegral_iSup (fun M ↦ ((hg_meas M).pow_const 2).mul hw_meas) hmono
    _ ≤ 1024 * B ^ (2 : ℝ) * ∫⁻ z in ball (0 : ℂ) 1, f z ^ (2 : ℝ) * w z ∂diskArea :=
          iSup_le hM_bound

private lemma dyadicBekolleBonamiChar_congr_ae (α : ℝ) (Ω : Set ℂ) (p : ℝ)
    {w₁ w₂ : ℂ → ℝ≥0∞} (h : w₁ =ᵐ[diskArea] w₂) :
    dyadicBekolleBonamiChar α Ω p w₁ = dyadicBekolleBonamiChar α Ω p w₂ := by
  rw [dyadicBekolleBonamiChar_def, dyadicBekolleBonamiChar_def]
  refine iSup_congr fun n ↦ iSup_congr fun k ↦ iSup_congr fun _ ↦ ?_
  have hS : w₁ =ᵐ[diskArea.restrict (dyadicSquare α n k ∩ Ω)] w₂ :=
    ae_mono Measure.restrict_le_self h
  have hS2 : (fun ζ ↦ w₁ ζ ^ (-1 / (p - 1))) =ᵐ[diskArea.restrict (dyadicSquare α n k ∩ Ω)]
      fun ζ ↦ w₂ ζ ^ (-1 / (p - 1)) := hS.mono fun ζ hζ ↦ congrArg (· ^ (-1 / (p - 1))) hζ
  rw [lintegral_congr_ae hS, lintegral_congr_ae hS2]

/-- **Pott–Reguera quantitative weighted $L^2(w)$ bound** for the dyadic sparse positive Bergman
operator `dyadicBergmanPosOp α` under `IsDyadicBekolleBonamiBp α (ball 0 1) 2 w`. -/
theorem lintegral_dyadicBergmanPosOp_rpow_two_le {α : ℝ} {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea)
    (hw : IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) 2 w)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z in ball (0 : ℂ) 1, (dyadicBergmanPosOp α f z) ^ (2 : ℝ) * w z ∂diskArea ≤
      1024 * (dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) 2 w) ^ (2 : ℝ) *
        ∫⁻ z in ball (0 : ℂ) 1, f z ^ (2 : ℝ) * w z ∂diskArea := by
  let w₀ := hw_meas.mk w; have hae : w =ᵐ[diskArea] w₀ := hw_meas.ae_eq_mk
  have hae_ball : w =ᵐ[diskArea.restrict (ball (0 : ℂ) 1)] w₀ := by rwa [diskArea_restrict_ball]
  have hw₀ : IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) 2 w₀ := by
    obtain ⟨hp, hw_pos, hw_int, hchar⟩ := isDyadicBekolleBonamiBp_iff.mp hw
    exact isDyadicBekolleBonamiBp_iff.mpr ⟨hp,
      by filter_upwards [hw_pos, hae_ball] with z hz heq; rwa [← heq],
      (lintegral_congr_ae hae_ball.symm).trans_lt hw_int,
      (dyadicBekolleBonamiChar_congr_ae α (ball (0 : ℂ) 1) 2 hae).symm ▸ hchar⟩
  have h1 : (fun z ↦ (dyadicBergmanPosOp α f z) ^ (2 : ℝ) * w z) =ᵐ[diskArea.restrict (ball 0 1)]
      fun z ↦ (dyadicBergmanPosOp α f z) ^ (2 : ℝ) * w₀ z :=
    hae_ball.mono fun z hz ↦ congrArg ((dyadicBergmanPosOp α f z) ^ (2 : ℝ) * ·) hz
  have h2 : (fun z ↦ f z ^ (2 : ℝ) * w z) =ᵐ[diskArea.restrict (ball 0 1)]
      fun z ↦ f z ^ (2 : ℝ) * w₀ z := hae_ball.mono fun z hz ↦ congrArg (f z ^ (2 : ℝ) * ·) hz
  rw [lintegral_congr_ae h1, lintegral_congr_ae h2,
    dyadicBekolleBonamiChar_congr_ae α (ball (0 : ℂ) 1) 2 hae]
  exact lintegral_dyadicBergmanPosOp_rpow_two_le_meas hw_meas.measurable_mk hw₀ hf

/-- Existential weighted $L^2(w)$ bound for `dyadicBergmanPosOp α` under
`IsDyadicBekolleBonamiBp α (ball 0 1) 2 w`. -/
theorem exists_dyadicBergmanPosOp_l2_bound_of_isDyadicBekolleBonamiBp {α : ℝ}
    {w : ℂ → ℝ≥0∞} (hw_meas : AEMeasurable w diskArea)
    (hw : IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) 2 w) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ ⦃f : ℂ → ℝ≥0∞⦄, Measurable f →
      ∫⁻ z in ball (0 : ℂ) 1, (dyadicBergmanPosOp α f z) ^ (2 : ℝ) * w z ∂diskArea ≤
        (C : ℝ≥0∞) * ∫⁻ z in ball (0 : ℂ) 1, f z ^ (2 : ℝ) * w z ∂diskArea := by
  obtain ⟨_, _, _, hchar⟩ := isDyadicBekolleBonamiBp_iff.mp hw
  let c : ℝ≥0∞ := max 1 (1024 * (dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) 2 w) ^ (2 : ℝ))
  have hc_lt : c < ∞ := max_lt ENNReal.one_lt_top
    (ENNReal.mul_lt_top (by norm_num) (ENNReal.rpow_lt_top_of_nonneg zero_le_two hchar.ne))
  refine ⟨c.toNNReal, ENNReal.toNNReal_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
    hc_lt.ne, fun f hf ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hc_lt.ne]
  exact (lintegral_dyadicBergmanPosOp_rpow_two_le hw_meas hw hf).trans
    (mul_le_mul_left (le_max_right _ _) _)

/-! ### 3. Weighted $L^2(w)$ boundedness of the positive Bergman operator and witnesses -/

private lemma add_three_rpow_two_le (a b c : ℝ≥0∞) :
    (a + b + c) ^ (2 : ℝ) ≤ 3 * (a ^ (2 : ℝ) + b ^ (2 : ℝ) + c ^ (2 : ℝ)) := by
  have h2 : ∀ x y : ℝ≥0∞, 2 * (x * y) ≤ x * x + y * y := fun x y ↦ by
    wlog hxy : x ≤ y generalizing x y
    · simpa [mul_comm, add_comm] using this y x (le_of_not_ge hxy)
    rcases eq_or_ne y ∞ with rfl | hy_top
    · rcases eq_or_ne x 0 with rfl | hx0 <;> simp [ENNReal.mul_top, *]
    · have hx_top : x ≠ ∞ := ne_top_of_le_ne_top hy_top hxy
      refine (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (by norm_num)
        (ENNReal.mul_ne_top hx_top hy_top)) (ENNReal.add_ne_top.mpr
          ⟨ENNReal.mul_ne_top hx_top hx_top, ENNReal.mul_ne_top hy_top hy_top⟩)).mp ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add
        (ENNReal.mul_ne_top hx_top hx_top) (ENNReal.mul_ne_top hy_top hy_top),
        ENNReal.toReal_mul, ENNReal.toReal_mul]
      norm_num; nlinarith [sq_nonneg (x.toReal - y.toReal)]
  simp only [ENNReal.rpow_two, sq]
  calc (a + b + c) * (a + b + c)
      = (a * a + b * b + c * c) + (2 * (a * b) + 2 * (a * c) + 2 * (b * c)) := by ring
    _ ≤ (a * a + b * b + c * c) +
          ((a * a + b * b) + (a * a + c * c) + (b * b + c * c)) :=
        add_le_add le_rfl (add_le_add (add_le_add (h2 a b) (h2 a c)) (h2 b c))
    _ = 3 * (a * a + b * b + c * c) := by ring

/-- Quantitative weighted $L^2(w)$ bound for the positive Bergman integral operator under
`IsBekolleBonamiBp (ball 0 1) 2 w`. -/
theorem lintegral_positiveBergman_rpow_two_le {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea) (hw : IsBekolleBonamiBp (ball (0 : ℂ) 1) 2 w)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z in ball (0 : ℂ) 1,
        (∫⁻ ζ in ball (0 : ℂ) 1, f ζ * ‖1 - star ζ * z‖ₑ⁻¹ ^ (2 : ℝ) ∂diskArea) ^ (2 : ℝ) *
          w z ∂diskArea ≤
      47775744 * (bekolleBonamiChar (ball (0 : ℂ) 1) 2 w) ^ (2 : ℝ) *
        ∫⁻ z in ball (0 : ℂ) 1, f z ^ (2 : ℝ) * w z ∂diskArea := by
  classical
  have hw_dyad : ∀ α : ℝ, IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) 2 w := fun α ↦
    (isDyadicBekolleBonami_of_one_lt_iff one_lt_two).mp
      (((isBekolleBonami_of_one_lt_iff one_lt_two).mpr hw).isDyadicBekolleBonami α)
  have hpoint : ∀ z ∈ ball (0 : ℂ) 1,
      ∫⁻ ζ in ball (0 : ℂ) 1, f ζ * ‖1 - star ζ * z‖ₑ⁻¹ ^ (2 : ℝ) ∂diskArea ≤
        72 * (dyadicBergmanPosOp 0 f z + dyadicBergmanPosOp (1 / 3) f z +
          dyadicBergmanPosOp (2 / 3) f z) := by
    intro z hz
    let term : ℝ → ℕ → ℕ → ℂ → ℝ≥0∞ := fun α n k ↦ (dyadicSquare α n k).indicator
      (fun u ↦ if z ∈ dyadicSquare α n k then (diskArea (dyadicSquare α n k))⁻¹ * f u else 0)
    have hterm_meas : ∀ α n k, Measurable (term α n k) := fun α n k ↦ by
      dsimp [term]; by_cases hzQ : z ∈ dyadicSquare α n k
      · simp only [hzQ, ↓reduceIte]
        exact (measurable_const.mul hf).indicator measurableSet_dyadicSquare
      · simp only [hzQ, ↓reduceIte]; exact measurable_const.indicator measurableSet_dyadicSquare
    have hker : ∀ ζ ∈ ball (0 : ℂ) 1,
        f ζ * ‖1 - star ζ * z‖ₑ⁻¹ ^ (2 : ℝ) ≤
          72 * ∑ α ∈ ({(0 : ℝ), 1 / 3, 2 / 3} : Finset ℝ),
            ∑' n : ℕ, ∑ k ∈ Finset.range (2 ^ n), term α n k ζ := fun ζ hζ ↦ by
      have h3 := mul_le_mul_right (norm_one_sub_star_mul_inv_rpow_two_le_threeGrid hz hζ) (f ζ)
      rw [← mul_assoc, mul_comm (f ζ) 72, mul_assoc, Finset.mul_sum] at h3
      refine h3.trans_eq (congrArg (72 * ·) (Finset.sum_congr rfl fun α _ ↦ ?_))
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun n ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        dsimp [term]
        by_cases hζQ : ζ ∈ dyadicSquare α n k <;> by_cases hzQ : z ∈ dyadicSquare α n k <;>
          simp [hζQ, hzQ, mul_comm]
    have hsum_meas : Measurable (fun ζ ↦ ∑ α ∈ ({(0 : ℝ), 1 / 3, 2 / 3} : Finset ℝ),
        ∑' n : ℕ, ∑ k ∈ Finset.range (2 ^ n), term α n k ζ) :=
      Finset.measurable_sum _ fun α _ ↦ Measurable.tsum fun n ↦
        Finset.measurable_sum _ fun k _ ↦ hterm_meas α n k
    refine (setLIntegral_mono (measurable_const.mul hsum_meas) hker).trans ?_
    change ∫⁻ ζ in ball (0 : ℂ) 1, 72 * (∑ α ∈ ({(0 : ℝ), 1 / 3, 2 / 3} : Finset ℝ),
      ∑' n : ℕ, ∑ k ∈ Finset.range (2 ^ n), term α n k ζ) ∂diskArea ≤ _
    rw [lintegral_const_mul _ hsum_meas]
    have heval : ∀ α : ℝ, ∫⁻ ζ in ball (0 : ℂ) 1,
        (∑' n : ℕ, ∑ k ∈ Finset.range (2 ^ n), term α n k ζ) ∂diskArea =
        dyadicBergmanPosOp α f z := fun α ↦ by
      have hm_n : ∀ n, AEMeasurable (fun ζ ↦ ∑ k ∈ Finset.range (2 ^ n), term α n k ζ)
          (diskArea.restrict (ball (0 : ℂ) 1)) :=
        fun n ↦ (Finset.measurable_sum _ fun k _ ↦ hterm_meas α n k).aemeasurable
      rw [lintegral_tsum hm_n, dyadicBergmanPosOp_apply]
      refine tsum_congr fun n ↦ ?_
      rw [lintegral_finsetSum _ (fun k _ ↦ hterm_meas α n k)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [term]
      rw [lintegral_indicator measurableSet_dyadicSquare,
        Measure.restrict_restrict measurableSet_dyadicSquare,
        Set.inter_eq_left.mpr dyadicSquare_subset_ball]
      by_cases hzQ : z ∈ dyadicSquare α n k <;> simp [hz, hzQ, lintegral_const_mul _ hf]
    have hfin : ({(0 : ℝ), 1 / 3, 2 / 3} : Finset ℝ) = insert 0 (insert (1 / 3) {2 / 3}) := rfl
    rw [lintegral_finsetSum _ (fun α _ ↦ Measurable.tsum fun n ↦
        Finset.measurable_sum _ fun k _ ↦ hterm_meas α n k),
      hfin, Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_singleton,
      heval 0, heval (1 / 3), heval (2 / 3), ← add_assoc]
  have hsq_point : ∀ z ∈ ball (0 : ℂ) 1,
      (∫⁻ ζ in ball (0 : ℂ) 1, f ζ * ‖1 - star ζ * z‖ₑ⁻¹ ^ (2 : ℝ) ∂diskArea) ^ (2 : ℝ) * w z ≤
        15552 * ((dyadicBergmanPosOp 0 f z) ^ (2 : ℝ) * w z +
          (dyadicBergmanPosOp (1 / 3) f z) ^ (2 : ℝ) * w z +
          (dyadicBergmanPosOp (2 / 3) f z) ^ (2 : ℝ) * w z) := fun z hz ↦ by
    have h1 := ENNReal.rpow_le_rpow (hpoint z hz) zero_le_two
    rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
      show (72 : ℝ≥0∞) ^ (2 : ℝ) = 5184 by norm_num] at h1
    have h2 := h1.trans (mul_le_mul_right (add_three_rpow_two_le _ _ _) (5184 : ℝ≥0∞))
    rw [← mul_assoc, show (5184 : ℝ≥0∞) * 3 = 15552 by norm_num] at h2
    calc _ ≤ (15552 * ((dyadicBergmanPosOp 0 f z) ^ (2 : ℝ) +
          (dyadicBergmanPosOp (1 / 3) f z) ^ (2 : ℝ) +
          (dyadicBergmanPosOp (2 / 3) f z) ^ (2 : ℝ))) * w z := mul_le_mul_left h2 (w z)
      _ = _ := by ring
  have hw_ae_ball : AEMeasurable w (diskArea.restrict (ball (0 : ℂ) 1)) := by
    rwa [diskArea_restrict_ball]
  have hstep : ∀ α : ℝ,
      ∫⁻ z in ball (0 : ℂ) 1, (dyadicBergmanPosOp α f z) ^ (2 : ℝ) * w z ∂diskArea ≤
        1024 * (bekolleBonamiChar (ball (0 : ℂ) 1) 2 w) ^ (2 : ℝ) *
          ∫⁻ z in ball (0 : ℂ) 1, f z ^ (2 : ℝ) * w z ∂diskArea := fun α ↦
    (lintegral_dyadicBergmanPosOp_rpow_two_le hw_meas (hw_dyad α) hf).trans
      (mul_le_mul_left (mul_le_mul_right
        (ENNReal.rpow_le_rpow (dyadicBekolleBonamiChar_le_bekolleBonamiChar α _ _ _) zero_le_two)
        1024) _)
  have hm_shift : ∀ α : ℝ, AEMeasurable (fun z ↦ (dyadicBergmanPosOp α f z) ^ (2 : ℝ) * w z)
      (diskArea.restrict (ball (0 : ℂ) 1)) :=
    fun α ↦ (((measurable_dyadicBergmanPosOp α f).pow_const 2).aemeasurable).mul hw_ae_ball
  calc _ ≤ ∫⁻ z in ball (0 : ℂ) 1,
          15552 * ((dyadicBergmanPosOp 0 f z) ^ (2 : ℝ) * w z +
            (dyadicBergmanPosOp (1 / 3) f z) ^ (2 : ℝ) * w z +
            (dyadicBergmanPosOp (2 / 3) f z) ^ (2 : ℝ) * w z) ∂diskArea :=
        lintegral_mono_ae ((ae_restrict_mem isOpen_ball.measurableSet).mono hsq_point)
    _ = 15552 * (∫⁻ z in ball (0 : ℂ) 1, (dyadicBergmanPosOp 0 f z) ^ (2 : ℝ) * w z ∂diskArea +
          ∫⁻ z in ball (0 : ℂ) 1, (dyadicBergmanPosOp (1 / 3) f z) ^ (2 : ℝ) * w z ∂diskArea +
          ∫⁻ z in ball (0 : ℂ) 1, (dyadicBergmanPosOp (2 / 3) f z) ^ (2 : ℝ) * w z ∂diskArea) := by
        rw [lintegral_const_mul' _ _ (by norm_num : (15552 : ℝ≥0∞) ≠ ∞)]
        congr 1
        rw [lintegral_add_left' (f := fun z ↦ (dyadicBergmanPosOp 0 f z) ^ (2 : ℝ) * w z +
          (dyadicBergmanPosOp (1 / 3) f z) ^ (2 : ℝ) * w z) ((hm_shift 0).add (hm_shift (1 / 3))),
          lintegral_add_left' (hm_shift 0)]
    _ ≤ 15552 * (1024 * (bekolleBonamiChar (ball (0 : ℂ) 1) 2 w) ^ (2 : ℝ) *
            ∫⁻ z in ball (0 : ℂ) 1, f z ^ (2 : ℝ) * w z ∂diskArea +
          1024 * (bekolleBonamiChar (ball (0 : ℂ) 1) 2 w) ^ (2 : ℝ) *
            ∫⁻ z in ball (0 : ℂ) 1, f z ^ (2 : ℝ) * w z ∂diskArea +
          1024 * (bekolleBonamiChar (ball (0 : ℂ) 1) 2 w) ^ (2 : ℝ) *
            ∫⁻ z in ball (0 : ℂ) 1, f z ^ (2 : ℝ) * w z ∂diskArea) :=
        mul_le_mul_right (add_le_add (add_le_add (hstep 0) (hstep (1 / 3))) (hstep (2 / 3))) _
    _ = 47775744 * (bekolleBonamiChar (ball (0 : ℂ) 1) 2 w) ^ (2 : ℝ) *
          ∫⁻ z in ball (0 : ℂ) 1, f z ^ (2 : ℝ) * w z ∂diskArea := by ring

/-- Existential Békollé–Bonami weighted $L^2(w)$ bound for the positive Bergman operator. -/
theorem exists_positiveBergman_l2_bound_of_isBekolleBonamiBp {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea) (hw : IsBekolleBonamiBp (ball (0 : ℂ) 1) 2 w) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ ⦃f : ℂ → ℝ≥0∞⦄, Measurable f →
      ∫⁻ z in ball (0 : ℂ) 1,
          (∫⁻ ζ in ball (0 : ℂ) 1, f ζ * ‖1 - star ζ * z‖ₑ⁻¹ ^ (2 : ℝ) ∂diskArea) ^ (2 : ℝ) *
            w z ∂diskArea ≤
        (C : ℝ≥0∞) * ∫⁻ z in ball (0 : ℂ) 1, f z ^ (2 : ℝ) * w z ∂diskArea := by
  obtain ⟨_, _, _, hchar⟩ := isBekolleBonamiBp_iff.mp hw
  let c : ℝ≥0∞ := max 1 (47775744 * (bekolleBonamiChar (ball (0 : ℂ) 1) 2 w) ^ (2 : ℝ))
  have hc_lt : c < ∞ := max_lt ENNReal.one_lt_top
    (ENNReal.mul_lt_top (by norm_num) (ENNReal.rpow_lt_top_of_nonneg zero_le_two hchar.ne))
  refine ⟨c.toNNReal, ENNReal.toNNReal_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
    hc_lt.ne, fun f hf ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hc_lt.ne]
  exact (lintegral_positiveBergman_rpow_two_le hw_meas hw hf).trans
    (mul_le_mul_left (le_max_right _ _) _)

/-- Constant-weight witness: `w ≡ 1` belongs to `IsDyadicBekolleBonamiBp α Ω p` for every `α`,
`Ω`, and `1 < p`. -/
theorem isDyadicBekolleBonamiBp_const_one (α : ℝ) (Ω : Set ℂ) {p : ℝ} (hp : 1 < p) :
    IsDyadicBekolleBonamiBp α Ω p (fun _ ↦ 1) :=
  (isDyadicBekolleBonami_of_one_lt_iff hp).mp (isDyadicBekolleBonami_const_one α Ω hp.le)

/-- Constant-weight witness: `w ≡ 1` belongs to `IsBekolleBonamiBp Ω p` for every `Ω` and
`1 < p`. -/
theorem isBekolleBonamiBp_const_one (Ω : Set ℂ) {p : ℝ} (hp : 1 < p) :
    IsBekolleBonamiBp Ω p (fun _ ↦ 1) :=
  (isBekolleBonami_of_one_lt_iff hp).mp (isBekolleBonami_const_one Ω hp.le)

/-- Exact evaluation of `dyadicBergmanPosOp α g` at the origin: only the generation-`0` square
`dyadicSquare α 0 0 = ball (0 : ℂ) 1` contains `0`. -/
theorem dyadicBergmanPosOp_apply_zero (α : ℝ) (g : ℂ → ℝ≥0∞) :
    dyadicBergmanPosOp α g 0 = ∫⁻ ζ in ball (0 : ℂ) 1, g ζ ∂diskArea := by
  rw [dyadicBergmanPosOp_apply, tsum_eq_single 0]
  · simp [dyadicSquare_zero_zero, diskArea_ball]
  · intro n hn
    refine Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (fun h0 ↦ ?_) _
    have hlen : 1 - ‖(0 : ℂ)‖ ≤ (2 : ℝ)⁻¹ ^ n :=
      (mem_carlesonSquare_iff.mp (dyadicSquare_def α n k ▸ h0.2)).2.2
    have hpow : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ 1 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.one_le_iff_ne_zero.mpr hn)
    norm_num at hlen hpow; linarith

/-- Sharpness of three shifted grids: at generation `n = 1`, there exists a circle arc of length
`(2 / 3) * 2⁻¹` that is not contained in any dyadic arc from the two grids `{0, 1 / 3}`. -/
theorem exists_circleArc_not_subset_twoGrid :
    ∃ a : ℝ, ∃ len > 0, len ≤ (2 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ 1 ∧
      ∀ α ∈ ({(0 : ℝ), 1 / 3} : Finset ℝ), ∀ k < 2 ^ 1,
        ¬ circleArc a len ⊆ dyadicArc α 1 k := by
  refine ⟨1 / 4, 1 / 3, by positivity, by norm_num, ?_⟩
  have hnot : ∀ b t : ℝ, (∀ m : ℤ, ¬ (b ≤ t - m ∧ t - m < b + 1 / 2)) →
      Complex.exp (2 * Real.pi * I * t) ∉ circleArc b (1 / 2) := by
    rintro b t hno hmem
    obtain ⟨s, hs, heq⟩ := mem_circleArc_iff.mp hmem
    obtain ⟨m, rfl⟩ := exp_two_pi_I_eq_iff.mp heq
    exact hno m ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have ht_mem : ∀ t : ℝ, 1 / 4 ≤ t → t < 7 / 12 →
      Complex.exp (2 * Real.pi * I * t) ∈ circleArc (1 / 4) (1 / 3) :=
    fun t h1 h2 ↦ mem_circleArc_iff.mpr ⟨t, ⟨h1, by linarith⟩, rfl⟩
  intro α hα k hk hsub
  have hα_cases : α = 0 ∨ α = 1 / 3 := by simpa using hα
  have hk_cases : k = 0 ∨ k = 1 := by omega
  rcases hα_cases with rfl | rfl <;> rcases hk_cases with rfl | rfl
  · refine hnot 0 (1 / 2) (fun m ⟨h1, h2⟩ ↦ ?_) ?_
    · have : (0 : ℤ) < 2 * m := by exact_mod_cast (by push_cast; linarith : (0 : ℝ) < (2 * m : ℤ))
      have : 2 * m ≤ (1 : ℤ) := by exact_mod_cast (by push_cast; linarith : ((2 * m : ℤ) : ℝ) ≤ 1)
      omega
    · rw [dyadicArc_def] at hsub; norm_num at hsub
      exact hsub (ht_mem (1 / 2) (by norm_num) (by norm_num))
  · refine hnot (1 / 2) (1 / 4) (fun m ⟨h1, h2⟩ ↦ ?_) ?_
    · have : (-3 : ℤ) < 4 * m := by
        exact_mod_cast (by push_cast; linarith : (-3 : ℝ) < (4 * m : ℤ))
      have : 4 * m ≤ (-1 : ℤ) := by
        exact_mod_cast (by push_cast; linarith : ((4 * m : ℤ) : ℝ) ≤ -1)
      omega
    · rw [dyadicArc_def] at hsub; norm_num at hsub
      exact hsub (ht_mem (1 / 4) (by norm_num) (by norm_num))
  · refine hnot (1 / 3) (1 / 4) (fun m ⟨h1, h2⟩ ↦ ?_) ?_
    · have : (-7 : ℤ) < 12 * m := by
        exact_mod_cast (by push_cast; linarith : (-7 : ℝ) < (12 * m : ℤ))
      have : 12 * m ≤ (-1 : ℤ) := by
        exact_mod_cast (by push_cast; linarith : ((12 * m : ℤ) : ℝ) ≤ -1)
      omega
    · rw [dyadicArc_def] at hsub; norm_num at hsub
      exact hsub (ht_mem (1 / 4) (by norm_num) (by norm_num))
  · refine hnot (5 / 6) (1 / 3) (fun m ⟨h1, h2⟩ ↦ ?_) ?_
    · have : (-6 : ℤ) < 6 * m := by
        exact_mod_cast (by push_cast; linarith : (-6 : ℝ) < (6 * m : ℤ))
      have : 6 * m ≤ (-3 : ℤ) := by
        exact_mod_cast (by push_cast; linarith : ((6 * m : ℤ) : ℝ) ≤ -3)
      omega
    · rw [dyadicArc_def] at hsub; norm_num at hsub
      exact hsub (ht_mem (1 / 3) (by norm_num) (by norm_num))

end Complex

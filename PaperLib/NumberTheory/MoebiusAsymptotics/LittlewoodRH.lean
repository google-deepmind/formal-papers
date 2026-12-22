module

public import PaperLib.NumberTheory.MoebiusAsymptotics.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.Dynamics.NilfactorGowers.LandauLogDeriv
import PaperLib.Dynamics.NilfactorGowers.PerronContour
import PaperLib.NumberTheory.LSeries.AnalyticIdentities
import PaperLib.NumberTheory.ArithmeticFunction.Mertens.ZetaZeros
import PaperLib.NumberTheory.RiemannHypothesis.Generalized
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic

/-!
# Littlewood's Equivalence Between the Riemann Hypothesis and the Mertens Bound

This module establishes Littlewood's (1912) equivalence between `RiemannHypothesis` and the
polynomial Mertens bound $M(x) = O_\varepsilon(x^{1/2 + \varepsilon})$ for all $\varepsilon > 0$
on the canonical Mertens function `PaperLib.ArithmeticFunction.mertens`:

1. **Conditional reciprocal zeta growth under RH**: assuming `RiemannHypothesis`, constructs a
   holomorphic logarithm of $\zeta$ on disks centered at $10 + i t$ ($\lvert t \rvert \ge 20$),
   combines Landau-style local bounds on the unit disk with Borel–Carathéodory and Hadamard's
   three-lines theorem (`Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'`)
   followed by a convexity power absorption trick to prove
   $\lVert (s - 1)\,\zeta_1(s)^{-1} \rVert \le C_\eta (1 + \lvert \mathrm{Im}(s) \rvert)^{\eta / 4}$
   uniformly on $1/2 + \eta/2 \le \mathrm{Re}(s) \le 2$ ($0 < \eta \le 1/4$).
2. **Forward implication ($\rightarrow$) and full equivalences**: shifts the truncated Perron
   contour (`exists_perron_bounded_error_log` and `norm_vertical_integral_shift_simple_pole_one`)
   to $\mathrm{Re}(s) = 1/2 + \eta/2$ with height $T = y^{1/2}$ and absorbs $\log y$ into
   $y^{3\eta/8}$ to establish `mertens_isBigO_of_riemannHypothesis`, and combines with
   `ArithmeticFunction.riemannHypothesis_of_forall_pos_mertens_isBigO` to obtain
   `riemannHypothesis_iff_mertens_isBigO` and `riemannHypothesis_iff_norm_mertens_le`.

Every declaration in this file is proved unconditionally in Lean with standard axioms;
`RiemannHypothesis` enters strictly as an equivalence statement or explicit hypothesis.

## Main declarations

- `ArithmeticFunction.exists_inv_riemannZeta_bound_of_riemannHypothesis` and
  `ArithmeticFunction.exists_norm_inv_riemannZeta_bound_of_riemannHypothesis`: conditional
  $O_\eta((1 + \lvert t \rvert)^{\eta / 4})$ bounds for $\zeta_1(s)^{-1}$ and $\zeta(s)^{-1}$ on
  vertical strips $1/2 + \eta / 2 \le \mathrm{Re}(s) \le 2$ under `RiemannHypothesis`.
- `ArithmeticFunction.mertens_isBigO_of_riemannHypothesis`: forward implication from
  `RiemannHypothesis` to `mertens =O[Filter.atTop] fun x ↦ x ^ (1 / 2 + ε)`.
- `ArithmeticFunction.riemannHypothesis_iff_mertens_isBigO` and
  `ArithmeticFunction.riemannHypothesis_iff_norm_mertens_le`: Littlewood's asymptotic and
  explicit-constant equivalences for `RiemannHypothesis`.

## References

* Joel L. Schiff, *The Arithmetic Fourier Transform*, arXiv:2012.06963 (2020) (source licensed
  under CC BY 4.0).
-/

public section

open Asymptotics Complex Filter Finset Metric Real Topology
open scoped ArithmeticFunction.Moebius

namespace ArithmeticFunction

open PaperLib.ArithmeticFunction

/-! ### Section 1: Conditional Reciprocal Zeta Growth Under `RiemannHypothesis` -/

private lemma rpow_le_one_add_of_nonneg_of_le_one {y θ : ℝ}
    (hy : 0 ≤ y) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) : y ^ θ ≤ 1 + y := by
  by_cases hy1 : y ≤ 1
  · exact (Real.rpow_le_one hy hy1 hθ₀).trans (by linarith)
  · push Not at hy1
    exact ((Real.rpow_le_rpow_of_exponent_le hy1.le hθ₁).trans_eq (Real.rpow_one y)).trans
      (by linarith)

private lemma norm_inv_le_three_div_one_add_abs {z : ℂ} (hz : 1 / 2 ≤ z.re) :
    ‖z‖⁻¹ ≤ 3 / (1 + |z.im|) := by
  have hz_pos : 0 < ‖z‖ :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
      (hz.trans ((le_abs_self _).trans (Complex.abs_re_le_norm z)))
  have hsq : (1 + |z.im|) ^ 2 ≤ (3 * ‖z‖) ^ 2 := by
    have hnsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    have hre2 : (1 / 2 : ℝ) ^ 2 ≤ z.re ^ 2 := by nlinarith
    nlinarith [sq_nonneg (|z.im| - 1 / 8), sq_abs z.im]
  have hle : 1 + |z.im| ≤ 3 * ‖z‖ := by
    by_contra hlt; push Not at hlt; nlinarith [abs_nonneg z.im]
  rw [inv_eq_one_div, div_le_div_iff₀ hz_pos (by positivity)]
  linarith

private lemma exp_five_gt_129 : (129 : ℝ) ≤ Real.exp 5 := by
  have h5 : (2.7 : ℝ) ^ 5 ≤ Real.exp 5 := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 5
  linarith [show (129 : ℝ) ≤ (2.7 : ℝ) ^ 5 by norm_num]

private lemma norm_inv_riemannZeta_bound_large_im (hRH : RiemannHypothesis)
    {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 + η / 2 ≤ s.re → s.re ≤ 2 → 20 ≤ |s.im| →
      ‖(riemannZeta s)⁻¹‖ ≤ C * |s.im| ^ (η / 4) := by
  obtain ⟨C_ld1, hC_ld1_nn, hC_ld1⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_norm_logDeriv_LFunction_le_inv_add
  let R : ℝ := 9.5 - η / 8
  let r₂ : ℝ := 9.5 - η / 4
  let r_mid : ℝ := 9.5 - η / 2
  have hr_mid_gt : (9 : ℝ) < r_mid := by dsimp only [r_mid]; linarith
  have hr_mid_lt_r₂ : r_mid < r₂ := by dsimp only [r_mid, r₂]; linarith
  have hr₂_lt_R : r₂ < R := by dsimp only [r₂, R]; linarith
  have hR_lt10 : R < 10 := by dsimp only [R]; linarith
  have hR_pos : 0 < R := by linarith
  have hr₂_gt1 : 1 < r₂ := by linarith
  have hlog_rmid_pos : 0 < Real.log r_mid := Real.log_pos (by linarith)
  have hlog_r₂_pos : 0 < Real.log r₂ := Real.log_pos hr₂_gt1
  have hlog_rmid_lt : Real.log r_mid < Real.log r₂ :=
    Real.log_lt_log (by linarith) hr_mid_lt_r₂
  let θ : ℝ := Real.log r_mid / Real.log r₂
  have hθ_pos : 0 < θ := div_pos hlog_rmid_pos hlog_r₂_pos
  have hθ_lt1 : θ < 1 := (div_lt_one hlog_r₂_pos).mpr hlog_rmid_lt
  let A : ℝ := 1 + C_ld1
  have hA_ge1 : 1 ≤ A := by dsimp only [A]; linarith
  let B : ℝ := 160 / η
  have hB_ge1 : 1 ≤ B := (one_le_div hη₀).mpr (by linarith)
  let C₄ : ℝ := A * B ^ θ
  have hC₄_pos : 0 < C₄ := mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) θ)
  let K : ℝ := (4 * C₄ / η) ^ (1 / (1 - θ))
  have hK_pos : 0 < K := Real.rpow_pos_of_pos (by positivity) _
  have hK_eq : C₄ * K ^ (θ - 1) = η / 4 := by
    have hsub_ne : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ_lt1.ne'
    have hpow : K ^ (θ - 1) = (4 * C₄ / η) ^ (-1 : ℝ) := by
      dsimp only [K]
      rw [← Real.rpow_mul (by positivity)]
      congr 1
      rw [show (1 / (1 - θ)) * (θ - 1) = -1 by field_simp [hsub_ne]; ring]
    rw [hpow, Real.rpow_neg_one, inv_div]
    field_simp [hC₄_pos.ne']
  let C₅ : ℝ := C₄ * K ^ θ + 5 * η / 4
  let C₆ : ℝ := 3 * Real.exp C₅
  refine ⟨C₆, by positivity, fun s hs_lo hs_hi hsim ↦ ?_⟩
  let t : ℝ := s.im
  let σ : ℝ := s.re
  let s₀ : ℂ := (10 : ℂ) + (t : ℂ) * I
  have hs_nz_ball : ∀ w ∈ ball s₀ R, w.re > 1 / 2 + η / 8 ∧ 10 < |w.im| ∧ w ≠ 1 := by
    intro w hw
    have hdw : ‖w - s₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hw
    have hre_bd := (Complex.abs_re_le_norm (w - s₀)).trans_lt hdw
    rw [Complex.sub_re, show s₀.re = 10 by simp [s₀]] at hre_bd
    have hR_eq : R = 9.5 - η / 8 := rfl
    have hw_re : 1 / 2 + η / 8 < w.re := by linarith [(abs_lt.mp hre_bd).1, hR_eq]
    have him_bd := (Complex.abs_im_le_norm (w - s₀)).trans_lt hdw
    rw [Complex.sub_im, show s₀.im = t by simp [s₀], abs_sub_comm] at him_bd
    have hw_im : 10 < |w.im| := by
      linarith [abs_sub_abs_le_abs_sub t w.im, (abs_lt.mp him_bd).2, hR_eq]
    have hw_ne1 : w ≠ 1 := fun h ↦ by simp [h] at hw_im; linarith
    exact ⟨hw_re, hw_im, hw_ne1⟩
  have hζ_ne0 : ∀ w ∈ ball s₀ R, riemannZeta w ≠ 0 := by
    intro w hw
    obtain ⟨hw_re, _, hw_ne1⟩ := hs_nz_ball w hw
    exact riemannZeta_ne_zero_of_half_lt_re hRH (by linarith) hw_ne1
  have hs₀_mem : s₀ ∈ ball s₀ R := mem_ball_self hR_pos
  have hζ_s₀_ne : riemannZeta s₀ ≠ 0 := hζ_ne0 s₀ hs₀_mem
  have hinv_s₀ : ‖(riemannZeta s₀)⁻¹‖ ≤ 3 := by
    have h1 := MeasureTheory.PolynomialSiegelWalfisz.norm_inv_riemannZeta_le
      (by simp [s₀] : 1 < s₀.re)
    rw [show s₀.re = 10 by simp [s₀]] at h1
    linarith
  have hsc : IsSimplyConnected (ball s₀ R) := by
    have : ContractibleSpace (ball s₀ R) := Metric.contractibleSpace_ball hR_pos
    exact SimplyConnectedSpace.ofContractible _
  have hζ_diff : DifferentiableOn ℂ riemannZeta (ball s₀ R) := fun w hw ↦
    (differentiableAt_riemannZeta (hs_nz_ball w hw).2.2).differentiableWithinAt
  have hζ_not_mem : (0 : ℂ) ∉ riemannZeta '' ball s₀ R := by
    rintro ⟨w, hw, hw0⟩
    exact hζ_ne0 w hw hw0
  obtain ⟨ℓ, hℓ_diff, hℓ_exp⟩ :=
    TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball hζ_diff hζ_not_mem
  let g : ℂ → ℂ := fun u ↦ ℓ (s₀ + u) - ℓ s₀
  have hg_diff : DifferentiableOn ℂ g (ball 0 R) := by
    intro u hu
    have hu' : s₀ + u ∈ ball s₀ R := by simpa [mem_ball, dist_eq_norm] using hu
    exact (((hℓ_diff.differentiableAt (isOpen_ball.mem_nhds hu')).comp u
      (differentiableAt_id.const_add s₀)).sub_const _).differentiableWithinAt
  have hg_zero : g 0 = 0 := by simp [g]
  have hg_exp : ∀ u ∈ ball (0 : ℂ) R,
      Complex.exp (g u) = riemannZeta (s₀ + u) / riemannZeta s₀ := by
    intro u hu
    have hu' : s₀ + u ∈ ball s₀ R := by simpa [mem_ball, dist_eq_norm] using hu
    have h1 : Complex.exp (ℓ (s₀ + u)) = riemannZeta (s₀ + u) := hℓ_exp hu'
    have h0 : Complex.exp (ℓ s₀) = riemannZeta s₀ := hℓ_exp hs₀_mem
    dsimp only [g]
    rw [Complex.exp_sub, h1, h0]
  have hg_unit_ball : ∀ u ∈ closedBall (0 : ℂ) 1, ‖g u‖ ≤ A := by
    intro u hu
    have hg_at : ∀ w ∈ closedBall (0 : ℂ) 1, DifferentiableAt ℂ g w := fun w hw ↦ by
      have hwR : w ∈ ball (0 : ℂ) R := by
        rw [mem_closedBall, dist_zero_right] at hw
        rw [mem_ball, dist_zero_right]
        linarith
      exact hg_diff.differentiableAt (isOpen_ball.mem_nhds hwR)
    have hg_deriv_le : ∀ w ∈ closedBall (0 : ℂ) 1, ‖deriv g w‖ ≤ A := fun w hw ↦ by
      have hw1 : ‖w‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hw
      have hwR : s₀ + w ∈ ball s₀ R := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        linarith
      have hℓ_at : DifferentiableAt ℂ ℓ (s₀ + w) :=
        hℓ_diff.differentiableAt (isOpen_ball.mem_nhds hwR)
      have hd_g : HasDerivAt g (deriv ℓ (s₀ + w)) w := by
        have h1 : HasDerivAt (fun x : ℂ ↦ ℓ (s₀ + x)) (deriv ℓ (s₀ + w) * 1) w :=
          hℓ_at.hasDerivAt.comp w ((hasDerivAt_id w).const_add s₀)
        simpa [g] using h1.sub_const (ℓ s₀)
      have hd_eq : deriv g w = _root_.logDeriv riemannZeta (s₀ + w) := by
        rw [hd_g.deriv, TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp isOpen_ball hℓ_diff hℓ_exp hwR]
      have hre_bd := (Complex.abs_re_le_norm w).trans hw1
      have hsw_re : 9 ≤ (s₀ + w).re := by
        rw [Complex.add_re, show s₀.re = 10 by simp [s₀]]
        linarith [(abs_le.mp hre_bd).1]
      have hld := hC_ld1 1 1 (s₀ + w) (by linarith)
      rw [DirichletCharacter.LFunction_modOne_eq] at hld
      have hinv_le : ((s₀ + w).re - 1)⁻¹ ≤ 1 := (inv_le_one_iff₀.mpr (Or.inr (by linarith)))
      rw [hd_eq]
      exact hld.trans (by dsimp only [A]; linarith)
    have hmvt := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le hg_at hg_deriv_le
      (mem_closedBall_self zero_le_one) hu
    rw [hg_zero, sub_zero, sub_zero] at hmvt
    have hu1 : ‖u‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hu
    exact hmvt.trans (mul_le_of_le_one_right (by dsimp only [A]; linarith) hu1)
  let M : ℝ := Real.log |t| + 5
  have ht20 : (20 : ℝ) ≤ |t| := hsim
  have hM_ge5 : 5 ≤ M := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ |t|)
    dsimp only [M]; linarith
  have hM_pos : 0 < M := by linarith
  have hg_re_le : Set.MapsTo g (ball (0 : ℂ) R) {z : ℂ | z.re ≤ M} := by
    intro u hu
    have huR : ‖u‖ < R := by simpa [mem_ball, dist_zero_right] using hu
    have hsw : s₀ + u ∈ ball s₀ R := by simpa [mem_ball, dist_eq_norm] using hu
    obtain ⟨hw_re, hw_im, hw_ne1⟩ := hs_nz_ball (s₀ + u) hsw
    have hre_hi : (s₀ + u).re ≤ 20 := by
      have h1 := (Complex.abs_re_le_norm u).trans huR.le
      rw [Complex.add_re, show s₀.re = 10 by simp [s₀]]
      linarith [(abs_le.mp h1).2]
    have him_hi : |(s₀ + u).im| ≤ |t| + 10 := by
      have h1 := (Complex.abs_im_le_norm u).trans huR.le
      rw [Complex.add_im, show s₀.im = t by simp [s₀]]
      calc |t + u.im| ≤ |t| + |u.im| := abs_add_le _ _
        _ ≤ |t| + 10 := by linarith
    have hnorm_w : ‖s₀ + u‖ ≤ |t| + 30 := by
      refine (Complex.norm_le_abs_re_add_abs_im (s₀ + u)).trans ?_
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hζ₀_bd := MeasureTheory.PolynomialSiegelWalfisz.norm_riemannZeta₀_le
      (by linarith : 0 < (s₀ + u).re)
    have hdiv_le : ‖s₀ + u‖ / (s₀ + u).re ≤ 2 * (|t| + 30) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg (s₀ + u)]
    have hinv_sub1 : ‖(s₀ + u - 1)⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      refine inv_le_one_of_one_le₀ ?_
      have him1 : 10 ≤ ‖s₀ + u - 1‖ := by
        have h1 := Complex.abs_im_le_norm (s₀ + u - 1)
        rw [Complex.sub_im, Complex.one_im, sub_zero] at h1
        linarith
      linarith
    have hζ_bd : ‖riemannZeta (s₀ + u)‖ ≤ 7 * |t| := by
      rw [riemannZeta_eq_inv_sub_add hw_ne1]
      calc ‖(s₀ + u - 1)⁻¹ + riemannZeta₀ (s₀ + u)‖
          ≤ ‖(s₀ + u - 1)⁻¹‖ + ‖riemannZeta₀ (s₀ + u)‖ := norm_add_le _ _
        _ ≤ 1 + (1 + 2 * (|t| + 30)) := by linarith
        _ ≤ 7 * |t| := by linarith
    have hexp_re : Real.exp (g u).re ≤ Real.exp M := by
      rw [← Complex.norm_exp, hg_exp u hu, norm_div, div_eq_mul_inv, ← norm_inv]
      have h1 : ‖riemannZeta (s₀ + u)‖ * ‖(riemannZeta s₀)⁻¹‖ ≤ 21 * |t| := by
        calc ‖riemannZeta (s₀ + u)‖ * ‖(riemannZeta s₀)⁻¹‖
            ≤ (7 * |t|) * 3 := mul_le_mul hζ_bd hinv_s₀ (norm_nonneg _) (by positivity)
          _ = 21 * |t| := by ring
      have h2 : Real.exp M = |t| * Real.exp 5 := by
        dsimp only [M]
        rw [Real.exp_add, Real.exp_log (by linarith)]
      rw [h2]
      nlinarith [exp_five_gt_129]
    exact Real.exp_le_exp.mp hexp_re
  have hg_r₂ : ∀ u ∈ closedBall (0 : ℂ) r₂, ‖g u‖ ≤ B * M := by
    intro u hu
    have hu_norm : ‖u‖ ≤ r₂ := by simpa [mem_closedBall, dist_zero_right] using hu
    have hu_ball : u ∈ ball (0 : ℂ) R := by
      rw [mem_ball, dist_zero_right]
      linarith
    have hbc := Complex.borelCaratheodory_zero hM_pos hg_diff hg_re_le hR_pos hu_ball hg_zero
    have hden_pos : 0 < R - ‖u‖ := by linarith
    have hden_ge : η / 8 ≤ R - ‖u‖ := by dsimp only [R, r₂] at *; linarith
    calc ‖g u‖ ≤ 2 * M * ‖u‖ / (R - ‖u‖) := hbc
      _ ≤ 2 * M * 10 / (η / 8) :=
          div_le_div₀ (by positivity) (by nlinarith) (by positivity) hden_ge
      _ = B * M := by dsimp only [B]; ring
  let h : ℂ → ℂ := fun z ↦ g (-Complex.exp (z * (Real.log r₂ : ℂ)))
  have hmap_ball : ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1,
      -Complex.exp (z * (Real.log r₂ : ℂ)) ∈ closedBall (0 : ℂ) r₂ := by
    intro z hz
    rw [mem_closedBall, dist_zero_right, norm_neg, Complex.norm_exp]
    have hre : (z * (Real.log r₂ : ℂ)).re = z.re * Real.log r₂ := by simp
    rw [hre]
    have hle : z.re * Real.log r₂ ≤ 1 * Real.log r₂ :=
      mul_le_mul_of_nonneg_right hz.2 hlog_r₂_pos.le
    calc Real.exp (z.re * Real.log r₂) ≤ Real.exp (1 * Real.log r₂) := Real.exp_le_exp.mpr hle
      _ = r₂ := by rw [one_mul, Real.exp_log (by linarith)]
  have hh_dc : DiffContOnCl ℂ h (Complex.HadamardThreeLines.verticalStrip 0 1) := by
    have hh_diff_on :
        DifferentiableOn ℂ h (Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
      intro z hz
      have hmem : -Complex.exp (z * (Real.log r₂ : ℂ)) ∈ ball (0 : ℂ) R := by
        have := hmap_ball z hz
        rw [mem_closedBall, dist_zero_right] at this
        rw [mem_ball, dist_zero_right]
        linarith
      have hg_at := hg_diff.differentiableAt (isOpen_ball.mem_nhds hmem)
      exact (hg_at.comp z
        ((differentiableAt_id.mul_const _).cexp.neg)).differentiableWithinAt
    refine ⟨hh_diff_on.mono (fun z hz ↦ ⟨hz.1.le, hz.2.le⟩), ?_⟩
    refine hh_diff_on.continuousOn.mono (closure_minimal (fun z hz ↦ ⟨hz.1.le, hz.2.le⟩) ?_)
    exact isClosed_Icc.preimage Complex.continuous_re
  have hB_above : BddAbove ((norm ∘ h) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨B * M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hg_r₂ _ (hmap_ball z hz)
  have ha_bd : ∀ z ∈ re ⁻¹' {0}, ‖h z‖ ≤ A := by
    intro z hz
    have hzr : z.re = 0 := hz
    have hmem : -Complex.exp (z * (Real.log r₂ : ℂ)) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall, dist_zero_right, norm_neg, Complex.norm_exp]
      simp [hzr]
    exact hg_unit_ball _ hmem
  have hb_bd : ∀ z ∈ re ⁻¹' {1}, ‖h z‖ ≤ B * M := by
    intro z hz
    have hzr : z.re = 1 := hz
    exact hg_r₂ _ (hmap_ball z ⟨by linarith, by linarith⟩)
  let z₁ : ℂ := ((Real.log (10 - σ) / Real.log r₂ : ℝ) : ℂ)
  have h10σ_lo : (8 : ℝ) ≤ 10 - σ := by dsimp only [σ]; linarith
  have h10σ_hi : 10 - σ ≤ r_mid := by dsimp only [σ, r_mid]; linarith
  have hz₁_mem : z₁ ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := by
    have hzre : z₁.re = Real.log (10 - σ) / Real.log r₂ := by simp [z₁]
    rw [Complex.HadamardThreeLines.verticalClosedStrip, Set.mem_preimage, hzre]
    refine ⟨div_nonneg (Real.log_nonneg (by linarith)) hlog_r₂_pos.le, ?_⟩
    exact (div_le_one hlog_r₂_pos).mpr
      (Real.log_le_log (by linarith) (h10σ_hi.trans hr_mid_lt_r₂.le))
  have hz₁_le_θ : z₁.re ≤ θ := by
    have hzre : z₁.re = Real.log (10 - σ) / Real.log r₂ := by simp [z₁]
    rw [hzre]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) h10σ_hi) hlog_r₂_pos.le
  have harg_eq : -Complex.exp (z₁ * (Real.log r₂ : ℂ)) = ((σ - 10 : ℝ) : ℂ) := by
    have hmul : z₁ * (Real.log r₂ : ℂ) = ((Real.log (10 - σ) : ℝ) : ℂ) := by
      dsimp only [z₁]
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hlog_r₂_pos.ne']
    rw [hmul, ← Complex.ofReal_exp, Real.exp_log (by linarith), ← Complex.ofReal_neg]
    congr 1; ring
  have hhad := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    zero_lt_one hz₁_mem hh_dc hB_above ha_bd hb_bd
  simp only [sub_zero, div_one, h] at hhad
  rw [harg_eq] at hhad
  have hBM_ge1 : 1 ≤ B * M := by nlinarith
  have hg_norm_le : ‖g ((σ - 10 : ℝ) : ℂ)‖ ≤ C₅ + (η / 4) * Real.log |t| := by
    have hpowA : A ^ (1 - z₁.re) ≤ A :=
      (Real.rpow_le_rpow_of_exponent_le hA_ge1 (by linarith [hz₁_mem.1])).trans_eq (Real.rpow_one A)
    have hpowBM : (B * M) ^ z₁.re ≤ (B * M) ^ θ :=
      Real.rpow_le_rpow_of_exponent_le hBM_ge1 hz₁_le_θ
    have hstep1 : ‖g ((σ - 10 : ℝ) : ℂ)‖ ≤ C₄ * M ^ θ := by
      calc ‖g ((σ - 10 : ℝ) : ℂ)‖
          ≤ A ^ (1 - z₁.re) * (B * M) ^ z₁.re := hhad
        _ ≤ A * (B * M) ^ θ :=
            mul_le_mul hpowA hpowBM (Real.rpow_nonneg (by linarith) _) (by linarith)
        _ = C₄ * M ^ θ := by
            rw [Real.mul_rpow (by linarith) hM_pos.le]; dsimp only [C₄]; ring
    have hM_split : M ^ θ = K ^ θ * (M / K) ^ θ := by
      rw [← Real.mul_rpow hK_pos.le (div_nonneg hM_pos.le hK_pos.le),
        mul_div_cancel₀ _ hK_pos.ne']
    have hMK_le : (M / K) ^ θ ≤ 1 + M / K :=
      rpow_le_one_add_of_nonneg_of_le_one (div_nonneg hM_pos.le hK_pos.le) hθ_pos.le hθ_lt1.le
    have hK_rel : K ^ θ * (M / K) = K ^ (θ - 1) * M := by
      rw [Real.rpow_sub hK_pos, Real.rpow_one]
      ring
    calc ‖g ((σ - 10 : ℝ) : ℂ)‖ ≤ C₄ * (K ^ θ * (M / K) ^ θ) := hM_split ▸ hstep1
      _ ≤ C₄ * (K ^ θ * (1 + M / K)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMK_le (by positivity)) hC₄_pos.le
      _ = C₄ * K ^ θ + (C₄ * K ^ (θ - 1)) * M := by
          rw [mul_add, mul_one, mul_add]; congr 1; rw [mul_assoc, hK_rel, ← mul_assoc]
          dsimp only [C₄]; ring
      _ = C₄ * K ^ θ + (η / 4) * (Real.log |t| + 5) := by rw [hK_eq]
      _ = C₅ + (η / 4) * Real.log |t| := by dsimp only [C₅]; ring
  have hσ_ball : ((σ - 10 : ℝ) : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by dsimp only [σ]; linarith), neg_sub]
    linarith
  have hs_eq : s₀ + ((σ - 10 : ℝ) : ℂ) = s := by
    apply Complex.ext <;> simp [s₀, σ, t]
  have hs_ball : s ∈ ball s₀ R := by
    rw [← hs_eq, mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact mem_ball_zero_iff.mp hσ_ball
  have hζ_s_ne : riemannZeta s ≠ 0 := hζ_ne0 s hs_ball
  have hζ_inv_eq :
      (riemannZeta s)⁻¹ = (riemannZeta s₀)⁻¹ * Complex.exp (-g ((σ - 10 : ℝ) : ℂ)) := by
    have h := hg_exp ((σ - 10 : ℝ) : ℂ) hσ_ball
    rw [hs_eq] at h
    rw [Complex.exp_neg, ← div_eq_mul_inv, h]
    field_simp [hζ_s₀_ne, hζ_s_ne]
  rw [hζ_inv_eq, norm_mul, Complex.norm_exp, Complex.neg_re]
  have hre_le : -(g ((σ - 10 : ℝ) : ℂ)).re ≤ C₅ + (η / 4) * Real.log |t| :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hg_norm_le)
  have hexp_bd : Real.exp (-(g ((σ - 10 : ℝ) : ℂ)).re) ≤ Real.exp C₅ * |t| ^ (η / 4) := by
    calc Real.exp (-(g ((σ - 10 : ℝ) : ℂ)).re)
        ≤ Real.exp (C₅ + (η / 4) * Real.log |t|) := Real.exp_le_exp.mpr hre_le
      _ = Real.exp C₅ * Real.exp (Real.log |t| * (η / 4)) := by
          rw [Real.exp_add, mul_comm (η / 4)]
      _ = Real.exp C₅ * |t| ^ (η / 4) := by
          rw [Real.rpow_def_of_pos (by linarith)]
  calc ‖(riemannZeta s₀)⁻¹‖ * Real.exp (-(g ((σ - 10 : ℝ) : ℂ)).re)
      ≤ 3 * (Real.exp C₅ * |t| ^ (η / 4)) :=
          mul_le_mul hinv_s₀ hexp_bd (Real.exp_pos _).le (by norm_num)
    _ = C₆ * |s.im| ^ (η / 4) := by dsimp only [C₆, t]; ring

/-- Conditional polynomial growth bound for `‖(s - 1) * (riemannZeta₁ s)⁻¹‖` on the vertical strip
`1 / 2 + η / 2 ≤ s.re ≤ 2` assuming `RiemannHypothesis`. -/
theorem exists_inv_riemannZeta_bound_of_riemannHypothesis (hRH : RiemannHypothesis)
    {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 + η / 2 ≤ s.re → s.re ≤ 2 →
      riemannZeta₁ s ≠ 0 ∧ ‖(s - 1) * (riemannZeta₁ s)⁻¹‖ ≤ C * (1 + |s.im|) ^ (η / 4) := by
  obtain ⟨C₆, hC₆_pos, hlarge⟩ := norm_inv_riemannZeta_bound_large_im hRH hη₀ hη₁
  let K_rect : Set ℂ := Set.Icc (1 / 2 + η / 2) 2 ×ℂ Set.Icc (-20) 20
  have hK_ne0 : ∀ w ∈ K_rect, riemannZeta₁ w ≠ 0 := by
    intro w hw
    by_cases hw1 : w = 1
    · rw [hw1, riemannZeta₁_one]; exact one_ne_zero
    · have hw_re : 1 / 2 < w.re := by linarith [hw.1.1]
      have hζ_ne := riemannZeta_ne_zero_of_half_lt_re hRH hw_re hw1
      have hw_eq : riemannZeta₁ w = (w - 1) * riemannZeta w := by
        rw [riemannZeta_eq_inv_sub_mul hw1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hw1),
          one_mul]
      rw [hw_eq]
      exact mul_ne_zero (sub_ne_zero.mpr hw1) hζ_ne
  have hK_cont : ContinuousOn (fun w : ℂ ↦ (w - 1) * (riemannZeta₁ w)⁻¹) K_rect := fun w hw ↦
    ((continuous_id.sub continuous_const).continuousAt.mul
      ((differentiable_riemannZeta₁.continuous.continuousAt).inv₀
        (hK_ne0 w hw))).continuousWithinAt
  obtain ⟨C_rect, hC_rect⟩ :=
    (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn hK_cont
  let C : ℝ := max C₆ (max C_rect 1)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₆_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun s hs_lo hs_hi ↦ ?_⟩
  by_cases hsim : 20 ≤ |s.im|
  · have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hsim; linarith
    have hs_re : 1 / 2 < s.re := by linarith
    have hζ_ne : riemannZeta s ≠ 0 :=
      riemannZeta_ne_zero_of_half_lt_re hRH hs_re hs1
    have hζ₁_ne : riemannZeta₁ s ≠ 0 := by
      have hw_eq : riemannZeta₁ s = (s - 1) * riemannZeta s := by
        rw [riemannZeta_eq_inv_sub_mul hs1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs1),
          one_mul]
      rw [hw_eq]
      exact mul_ne_zero (sub_ne_zero.mpr hs1) hζ_ne
    refine ⟨hζ₁_ne, ?_⟩
    rw [← inv_riemannZeta_eq_sub_mul_of_ne_one hs1]
    have h1 := hlarge s hs_lo hs_hi hsim
    have h2 : |s.im| ^ (η / 4) ≤ (1 + |s.im|) ^ (η / 4) :=
      Real.rpow_le_rpow (abs_nonneg _) (by linarith) (by positivity)
    exact h1.trans (mul_le_mul (le_max_left _ _) h2 (by positivity) hC_pos.le)
  · push Not at hsim
    have hs_mem : s ∈ K_rect := ⟨⟨hs_lo, hs_hi⟩, abs_le.mp hsim.le⟩
    refine ⟨hK_ne0 s hs_mem, ?_⟩
    have h1 : ‖(s - 1) * (riemannZeta₁ s)⁻¹‖ ≤ C :=
      (hC_rect s hs_mem).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hpow : 1 ≤ (1 + |s.im|) ^ (η / 4) :=
      Real.one_le_rpow (by linarith [abs_nonneg s.im]) (by positivity)
    exact h1.trans (le_mul_of_one_le_right hC_pos.le hpow)

/-- Conditional growth bound for `‖(riemannZeta s)⁻¹‖` away from `s = 1` on the vertical strip
`1 / 2 + η / 2 ≤ s.re ≤ 2` assuming `RiemannHypothesis`. -/
theorem exists_norm_inv_riemannZeta_bound_of_riemannHypothesis (hRH : RiemannHypothesis)
    {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 + η / 2 ≤ s.re → s.re ≤ 2 → s ≠ 1 →
      riemannZeta s ≠ 0 ∧ ‖(riemannZeta s)⁻¹‖ ≤ C * (1 + |s.im|) ^ (η / 4) := by
  obtain ⟨C, hC, hbd⟩ := exists_inv_riemannZeta_bound_of_riemannHypothesis hRH hη₀ hη₁
  refine ⟨C, hC, fun s hs_lo hs_hi hs1 ↦ ?_⟩
  obtain ⟨hne1, hle⟩ := hbd s hs_lo hs_hi
  refine ⟨?_, ?_⟩
  · rw [riemannZeta_eq_inv_sub_mul hs1]
    exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hs1)) hne1
  · rwa [inv_riemannZeta_eq_sub_mul_of_ne_one hs1]

/-! ### Section 2: Forward Direction (`RH` ⇒ `M(x) = O_ε(x^{1/2+ε})`) and Equivalences -/

/-- Assuming `RiemannHypothesis`, for every `ε > 0`, `mertens x = O(x ^ (1 / 2 + ε))` as
`x → ∞`. -/
theorem mertens_isBigO_of_riemannHypothesis (hRH : RiemannHypothesis)
    {ε : ℝ} (hε : 0 < ε) :
    mertens =O[Filter.atTop] fun x : ℝ ↦ x ^ (1 / 2 + ε) := by
  let η : ℝ := min ε (1 / 4)
  have hη₀ : 0 < η := lt_min hε (by norm_num)
  have hη₁ : η ≤ 1 / 4 := min_le_right _ _
  have hηε : η ≤ ε := min_le_left _ _
  obtain ⟨C₇, hC₇_pos, hζ_inv⟩ :=
    exists_inv_riemannZeta_bound_of_riemannHypothesis hRH hη₀ hη₁
  obtain ⟨C_p, hC_p_pos, hperron⟩ := exists_perron_bounded_error_log
  let C_big : ℝ := (24 * C₇ + C_p) * (8 / (3 * η)) * 2 ^ (1 / 2 + ε)
  refine Asymptotics.isBigO_iff.mpr ⟨C_big, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (4 : ℝ)] with x hx
  have hx_pos : 0 < x := by linarith
  let N : ℕ := ⌊x⌋₊
  have hN4_nat : 4 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hN3_nat : 3 ≤ N := by omega
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN4_nat
  let y : ℝ := (N : ℝ) + 1 / 2
  have hy4 : (4 : ℝ) ≤ y := by dsimp only [y]; linarith
  have hy_pos : 0 < y := by linarith
  have hy_le_2x : y ≤ 2 * x := by
    have : (N : ℝ) ≤ x := Nat.floor_le hx_pos.le
    dsimp only [y]; linarith
  let u : ℝ := Real.log y
  have hu_gt1 : 1 < u := by
    have hexp4 : Real.exp 1 < y := by linarith [Real.exp_one_lt_d9]
    simpa [u, Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp4
  have hu_pos : 0 < u := zero_lt_one.trans hu_gt1
  let c : ℝ := 1 + 1 / u
  have hc1 : 1 < c := by dsimp only [c]; linarith [div_pos zero_lt_one hu_pos]
  have hc2 : c ≤ 2 := by
    have : 1 / u ≤ 1 := (div_le_one hu_pos).mpr hu_gt1.le
    dsimp only [c]; linarith
  let T : ℝ := y ^ (1 / 2 : ℝ)
  have hT2 : 2 ≤ T := by
    have h4sqrt : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have h1 : (4 : ℝ) ^ (1 / 2 : ℝ) ≤ y ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hy4 (by norm_num)
    dsimp only [T]
    exact h4sqrt.symm.le.trans h1
  have hT_pos : 0 < T := by linarith
  have hT_le_y : T ≤ y := by
    dsimp only [T]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq (Real.rpow_one y)
  let r : ℝ := 1 / 2 - η / 2
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  have h1mr_eq : 1 - r = 1 / 2 + η / 2 := by dsimp only [r]; ring
  let f : ℕ → ℂ := fun n ↦ (moebius n : ℂ)
  have hf1 : ∀ n : ℕ, ‖f n‖ ≤ 1 := fun n ↦ by
    dsimp only [f]; rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one (n := n)
  have hper := hperron N T f hN3_nat hT2 hf1
  dsimp only at hper
  let H : ℂ → ℂ := fun s ↦ ((s - 1) * (riemannZeta₁ s)⁻¹) * ((y : ℂ) ^ s / s)
  let rect : Set ℂ := Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T
  have hrect_zf : ∀ s ∈ rect, 1 - r ≤ s.re ∧ s.re ≤ c ∧ riemannZeta₁ s ≠ 0 ∧
      ‖(s - 1) * (riemannZeta₁ s)⁻¹‖ ≤ C₇ * (1 + |s.im|) ^ (η / 4) := fun s hs ↦ by
    have hsre : s.re ∈ Set.Icc (1 - r) c := by
      have h1 := hs.1; rwa [Set.uIcc_of_le (by linarith : 1 - r ≤ c)] at h1
    have hbd := hζ_inv s (by linarith [hsre.1]) (by linarith [hsre.2])
    exact ⟨hsre.1, hsre.2, hbd.1, hbd.2⟩
  have hH_diff : DifferentiableOn ℂ H rect := fun s hs ↦ by
    obtain ⟨hlo, _, hne1, _⟩ := hrect_zf s hs
    have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hlo; linarith
    have hyc0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
    exact (((differentiableAt_id.sub_const 1).mul
      (differentiable_riemannZeta₁.differentiableAt.inv hne1)).mul
        ((differentiableAt_id.const_cpow (Or.inl hyc0)).div
          differentiableAt_id hs0)).differentiableWithinAt
  have h1T_rpow : (1 + T) ^ (η / 4) ≤ 2 * y ^ (η / 8) := by
    have h1T_le : 1 + T ≤ 2 * y ^ (1 / 2 : ℝ) := by dsimp only [T]; linarith
    have h2_le : (2 : ℝ) ^ (η / 4) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq (Real.rpow_one 2)
    have hy_mul : (y ^ (1 / 2 : ℝ)) ^ (η / 4) = y ^ (η / 8) := by
      rw [← Real.rpow_mul hy_pos.le]; congr 1; ring
    calc (1 + T) ^ (η / 4) ≤ (2 * y ^ (1 / 2 : ℝ)) ^ (η / 4) :=
          Real.rpow_le_rpow (by linarith) h1T_le (by positivity)
      _ = (2 : ℝ) ^ (η / 4) * (y ^ (1 / 2 : ℝ)) ^ (η / 4) :=
          Real.mul_rpow zero_le_two (Real.rpow_nonneg hy_pos.le _)
      _ ≤ 2 * y ^ (η / 8) := by rw [hy_mul]; exact mul_le_mul_of_nonneg_right h2_le (by positivity)
  have hlog1T_le : Real.log (1 + T) ≤ 2 * u := by
    have h1 := Real.log_le_log (by linarith : 0 < 1 + T) (by linarith : 1 + T ≤ 2 * y)
    rw [Real.log_mul two_ne_zero hy_pos.ne'] at h1
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    dsimp only [u]; linarith
  have hyc_le : y ^ c ≤ 3 * y := by
    dsimp only [c]
    rw [Real.rpow_add hy_pos, Real.rpow_one, Real.rpow_def_of_pos hy_pos,
      ← show u = Real.log y from rfl, mul_one_div_cancel hu_pos.ne']
    nlinarith [Real.exp_one_lt_d9]
  let M_v : ℝ := 3 * C₇ * (1 + T) ^ (η / 4) * y ^ (1 / 2 + η / 2)
  let M_h : ℝ := 6 * C₇ * y ^ (1 / 2 + η / 8)
  have hleft_bd : ∀ t ∈ Set.Icc (-T) T,
      ‖H (((1 - r : ℝ) : ℂ) + t * I)‖ ≤ M_v / (1 + |t|) := fun t ht ↦ by
    let z : ℂ := ((1 - r : ℝ) : ℂ) + (t : ℂ) * I
    have hz_mem : z ∈ rect :=
      ⟨by rw [Set.uIcc_of_le (by linarith : 1 - r ≤ c)]; exact ⟨by simp [z], by simp [z]; linarith⟩,
       by simpa [z, Set.uIcc_of_le (by linarith : -T ≤ T)] using ht⟩
    obtain ⟨_, _, _, hF⟩ := hrect_zf z hz_mem
    have hz_re : z.re = 1 - r := by simp [z]
    have hz_im : |z.im| = |t| := by simp [z]
    have hF_T : ‖(z - 1) * (riemannZeta₁ z)⁻¹‖ ≤ C₇ * (1 + T) ^ (η / 4) := by
      rw [hz_im] at hF
      have h1 := Real.rpow_le_rpow (by positivity)
        (by linarith [abs_le.mpr ht] : 1 + |t| ≤ 1 + T) (by positivity : 0 ≤ η / 4)
      exact hF.trans (mul_le_mul_of_nonneg_left h1 hC₇_pos.le)
    have hcpow : ‖(y : ℂ) ^ z‖ = y ^ (1 / 2 + η / 2) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, hz_re, h1mr_eq]
    have hinv : ‖z‖⁻¹ ≤ 3 / (1 + |t|) := by
      simpa [z] using norm_inv_le_three_div_one_add_abs (z := z) (by rw [hz_re, h1mr_eq]; linarith)
    calc ‖H z‖ = ‖(z - 1) * (riemannZeta₁ z)⁻¹‖ * (‖(y : ℂ) ^ z‖ * ‖z‖⁻¹) := by
          simp only [H, div_eq_mul_inv, norm_mul, norm_inv]
      _ ≤ (C₇ * (1 + T) ^ (η / 4)) * (y ^ (1 / 2 + η / 2) * (3 / (1 + |t|))) := by
          refine mul_le_mul hF_T ?_ (by positivity) (by positivity)
          rw [hcpow]
          exact mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = M_v / (1 + |t|) := by dsimp only [M_v]; ring
  have hhoriz_bd : ∀ (s_im : ℝ), |s_im| = T → ∀ σ ∈ Set.Icc (1 - r) c,
      ‖H ((σ : ℂ) + (s_im : ℂ) * I)‖ ≤ M_h := fun s_im hsim σ hσ ↦ by
    let z : ℂ := (σ : ℂ) + (s_im : ℂ) * I
    have hz_mem : z ∈ rect :=
      ⟨by simpa [z, Set.uIcc_of_le (by linarith : 1 - r ≤ c)] using hσ,
       by simpa [z, Set.uIcc_of_le (by linarith : -T ≤ T)] using abs_le.mp hsim.le⟩
    obtain ⟨_, _, _, hF⟩ := hrect_zf z hz_mem
    have hz_im : |z.im| = T := by simpa [z] using hsim
    have hF_bd : ‖(z - 1) * (riemannZeta₁ z)⁻¹‖ ≤ 2 * C₇ * y ^ (η / 8) := by
      rw [hz_im] at hF
      exact hF.trans ((mul_le_mul_of_nonneg_left h1T_rpow hC₇_pos.le).trans_eq (by ring))
    have hcpow : ‖(y : ℂ) ^ z‖ ≤ 3 * y := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, show z.re = σ by simp [z]]
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith) hσ.2).trans hyc_le
    have hinv : ‖z‖⁻¹ ≤ y ^ (-(1 / 2 : ℝ)) := by
      have h1 : T ≤ ‖z‖ := by simpa [z, hsim] using Complex.abs_im_le_norm z
      rw [Real.rpow_neg hy_pos.le]
      exact inv_anti₀ hT_pos h1
    have hy_half : y * y ^ (-(1 / 2 : ℝ)) = y ^ (1 / 2 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one y]
      rw [← Real.rpow_add hy_pos]
      congr 1; ring
    have hy_exp : y ^ (η / 8) * y ^ (1 / 2 : ℝ) = y ^ (1 / 2 + η / 8) := by
      rw [← Real.rpow_add hy_pos]; congr 1; ring
    calc ‖H z‖ = ‖(z - 1) * (riemannZeta₁ z)⁻¹‖ * (‖(y : ℂ) ^ z‖ * ‖z‖⁻¹) := by
          simp only [H, div_eq_mul_inv, norm_mul, norm_inv]
      _ ≤ (2 * C₇ * y ^ (η / 8)) * ((3 * y) * y ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul hF_bd (mul_le_mul hcpow hinv (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = 6 * C₇ * (y ^ (η / 8) * (y * y ^ (-(1 / 2 : ℝ)))) := by ring
      _ = M_h := by rw [hy_half, hy_exp]
  have hshift :=
    MeasureTheory.PolynomialSiegelWalfisz.norm_vertical_integral_shift_simple_pole_one
      (H := H) (G := H) (R := 0) hr_pos hc1 hT_pos hH_diff
      (fun _ _ _ ↦ by simp) hleft_bd
      (hhoriz_bd T (abs_of_pos hT_pos))
      (hhoriz_bd (-T) (by rw [abs_neg, abs_of_pos hT_pos]))
  have hint_eq : (∫ t in (-T)..T, LSeries f ((c : ℂ) + t * I) * TauCeti.perronIntegrand y c t) =
      ∫ t in (-T)..T, H ((c : ℂ) + t * I) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hs_gt1 : 1 < ((c : ℂ) + t * I).re := by simp [hc1]
    have hs_ne1 : (c : ℂ) + t * I ≠ 1 := fun h ↦ by simp [h] at hs_gt1
    have hLμ : LSeries f ((c : ℂ) + t * I) = (riemannZeta ((c : ℂ) + t * I))⁻¹ := by
      simpa [f] using PaperLib.ArithmeticFunction.LSeries_moebius hs_gt1
    rw [hLμ, inv_riemannZeta_eq_sub_mul_of_ne_one hs_ne1, TauCeti.perronIntegrand_def]
  rw [hint_eq] at hper
  rw [sub_zero] at hshift
  have hpi1 : (1 : ℝ) ≤ π := by linarith only [Real.pi_gt_three]
  have hMv_bd : M_v * Real.log (1 + T) / π ≤ 12 * C₇ * y ^ (1 / 2 + 5 * η / 8) * u := by
    have hMv_le : M_v ≤ 6 * C₇ * y ^ (1 / 2 + 5 * η / 8) := by
      have hy_exp : y ^ (η / 8) * y ^ (1 / 2 + η / 2) = y ^ (1 / 2 + 5 * η / 8) := by
        rw [← Real.rpow_add hy_pos]; congr 1; ring
      dsimp only [M_v]
      calc 3 * C₇ * (1 + T) ^ (η / 4) * y ^ (1 / 2 + η / 2)
          ≤ 3 * C₇ * (2 * y ^ (η / 8)) * y ^ (1 / 2 + η / 2) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h1T_rpow (by positivity)) (by positivity)
        _ = 6 * C₇ * (y ^ (η / 8) * y ^ (1 / 2 + η / 2)) := by ring
        _ = 6 * C₇ * y ^ (1 / 2 + 5 * η / 8) := by rw [hy_exp]
    exact (div_le_div₀ (by positivity) (mul_le_mul hMv_le hlog1T_le
      (Real.log_nonneg (by linarith)) (by positivity)) one_pos hpi1).trans_eq (by ring)
  have hMh_bd : M_h * (c - (1 - r)) / π ≤ 12 * C₇ * y ^ (1 / 2 + 5 * η / 8) * u := by
    have hcr : c - (1 - r) ≤ 2 := by dsimp only [r]; linarith
    have hy_mono : y ^ (1 / 2 + η / 8) ≤ y ^ (1 / 2 + 5 * η / 8) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h1 : M_h * (c - (1 - r)) / π ≤ 12 * C₇ * y ^ (1 / 2 + η / 8) :=
      (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hcr (by positivity))
        one_pos hpi1).trans_eq (by dsimp only [M_h]; ring)
    have h2 : 12 * C₇ * y ^ (1 / 2 + η / 8) ≤ 12 * C₇ * y ^ (1 / 2 + 5 * η / 8) * u := by
      calc 12 * C₇ * y ^ (1 / 2 + η / 8)
          = (12 * C₇ * y ^ (1 / 2 + η / 8)) * 1 := (mul_one _).symm
        _ ≤ (12 * C₇ * y ^ (1 / 2 + 5 * η / 8)) * u :=
            mul_le_mul (mul_le_mul_of_nonneg_left hy_mono (by positivity)) hu_gt1.le
              zero_le_one (by positivity)
    exact h1.trans h2
  have hper_bd : C_p * y * u / T ≤ C_p * y ^ (1 / 2 + 5 * η / 8) * u := by
    have hy_div : y / T = y ^ (1 / 2 : ℝ) := by
      dsimp only [T]
      rw [div_eq_mul_inv, ← Real.rpow_neg hy_pos.le]
      conv_lhs => arg 1; rw [← Real.rpow_one y]
      rw [← Real.rpow_add hy_pos]; congr 1; ring
    have hy_mono : y ^ (1 / 2 : ℝ) ≤ y ^ (1 / 2 + 5 * η / 8) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [show C_p * y * u / T = C_p * (y / T) * u by ring, hy_div]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy_mono hC_p_pos.le) hu_pos.le
  have htri : ‖∑ n ∈ Finset.Icc 1 N, f n‖ ≤
      ‖((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * I))‖ +
        ‖((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * I)) -
          ∑ n ∈ Finset.Icc 1 N, f n‖ := by
    have h1 := norm_sub_le (((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * I)))
      (((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * I)) -
        ∑ n ∈ Finset.Icc 1 N, f n)
    have heq : ((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * I)) -
        (((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((c : ℂ) + t * I)) -
          ∑ n ∈ Finset.Icc 1 N, f n) = ∑ n ∈ Finset.Icc 1 N, f n := by abel
    rwa [heq] at h1
  have hsum_bd : ‖∑ n ∈ Finset.Icc 1 N, f n‖ ≤ (24 * C₇ + C_p) * y ^ (1 / 2 + 5 * η / 8) * u :=
    htri.trans ((add_le_add (hshift.trans (add_le_add hMv_bd hMh_bd))
      (hper.trans hper_bd)).trans_eq (by ring))
  have hlog_abs : u ≤ (8 / (3 * η)) * y ^ (3 * η / 8) := by
    have h1 := Real.log_le_rpow_div hy_pos.le (by positivity : 0 < 3 * η / 8)
    exact h1.trans_eq (by ring)
  have hy_comb : y ^ (1 / 2 + 5 * η / 8) * u ≤ (8 / (3 * η)) * y ^ (1 / 2 + η) := by
    have hexp : y ^ (1 / 2 + 5 * η / 8) * y ^ (3 * η / 8) = y ^ (1 / 2 + η) := by
      rw [← Real.rpow_add hy_pos]; congr 1; ring
    calc y ^ (1 / 2 + 5 * η / 8) * u
        ≤ y ^ (1 / 2 + 5 * η / 8) * ((8 / (3 * η)) * y ^ (3 * η / 8)) :=
            mul_le_mul_of_nonneg_left hlog_abs (by positivity)
      _ = (8 / (3 * η)) * (y ^ (1 / 2 + 5 * η / 8) * y ^ (3 * η / 8)) := by ring
      _ = (8 / (3 * η)) * y ^ (1 / 2 + η) := by rw [hexp]
  have hy_x : y ^ (1 / 2 + η) ≤ 2 ^ (1 / 2 + ε) * x ^ (1 / 2 + ε) := by
    have h1 : y ^ (1 / 2 + η) ≤ y ^ (1 / 2 + ε) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : y ^ (1 / 2 + ε) ≤ (2 * x) ^ (1 / 2 + ε) :=
      Real.rpow_le_rpow hy_pos.le hy_le_2x (by positivity)
    rw [Real.mul_rpow zero_le_two hx_pos.le] at h2
    exact h1.trans h2
  have hM_eq : |mertens x| = ‖∑ n ∈ Finset.Icc 1 N, f n‖ := by
    rw [mertens_def, ← Real.norm_eq_abs, ← Complex.norm_real]
    congr 1; simp [f, N]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx_pos.le _), hM_eq]
  calc ‖∑ n ∈ Finset.Icc 1 N, f n‖
      ≤ (24 * C₇ + C_p) * (y ^ (1 / 2 + 5 * η / 8) * u) := by linarith
    _ ≤ (24 * C₇ + C_p) * ((8 / (3 * η)) * y ^ (1 / 2 + η)) :=
        mul_le_mul_of_nonneg_left hy_comb (by positivity)
    _ ≤ (24 * C₇ + C_p) * ((8 / (3 * η)) * (2 ^ (1 / 2 + ε) * x ^ (1 / 2 + ε))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy_x (by positivity)) (by positivity)
    _ = C_big * x ^ (1 / 2 + ε) := by dsimp only [C_big]; ring

/-- **Littlewood's equivalence (1912)**: `RiemannHypothesis` holds if and only if for every
`ε > 0`, `mertens x = O(x ^ (1 / 2 + ε))` as `x → ∞`. -/
theorem riemannHypothesis_iff_mertens_isBigO :
    RiemannHypothesis ↔
      ∀ ε : ℝ, 0 < ε → mertens =O[Filter.atTop] fun x : ℝ ↦ x ^ (1 / 2 + ε) :=
  ⟨fun h _ hε ↦ mertens_isBigO_of_riemannHypothesis h hε,
    riemannHypothesis_of_forall_pos_mertens_isBigO⟩

/-- **Littlewood's equivalence (explicit-constant form)**: `RiemannHypothesis` holds if and only if
for every `ε > 0`, there exists `C > 0` such that `|mertens x| ≤ C * x ^ (1 / 2 + ε)` for all
`1 ≤ x`. -/
theorem riemannHypothesis_iff_norm_mertens_le :
    RiemannHypothesis ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
        |mertens x| ≤ C * x ^ (1 / 2 + ε) := by
  constructor
  · intro hRH ε hε
    obtain ⟨C₁, hC₁⟩ := Asymptotics.isBigO_iff.mp (mertens_isBigO_of_riemannHypothesis hRH hε)
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hC₁
    let N₁ : ℝ := max N₀ 1
    let C : ℝ := max C₁ N₁
    have hN₁_pos : 0 < N₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hC_pos : 0 < C := lt_of_lt_of_le hN₁_pos (le_max_right _ _)
    refine ⟨C, hC_pos, fun x hx ↦ ?_⟩
    by_cases hxN : N₁ ≤ x
    · have hxN₀ : N₀ ≤ x := le_trans (le_max_left _ _) hxN
      have h1 := hN₀ x hxN₀
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · push Not at hxN
      have hM : |mertens x| ≤ x := abs_mertens_le (by linarith)
      have hrpow : 1 ≤ x ^ (1 / 2 + ε) := Real.one_le_rpow hx (by positivity)
      calc |mertens x| ≤ x := hM
        _ ≤ N₁ := hxN.le
        _ ≤ C := le_max_right _ _
        _ ≤ C * x ^ (1 / 2 + ε) := le_mul_of_one_le_right hC_pos.le hrpow
  · intro h
    refine riemannHypothesis_of_forall_pos_mertens_isBigO fun ε hε ↦ ?_
    obtain ⟨C, _, hC⟩ := h ε hε
    refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact hC x hx

end ArithmeticFunction

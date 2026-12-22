module

public import PaperLib.Combinatorics.Analytic.DyadicHarmonicSum

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Periodic Horton–Strahler Fluctuation Function

Building on `PaperLib.Combinatorics.Analytic.DyadicHarmonicSum`, this module defines the
1-periodic real Fourier series $\psi(x)$ governing Horton–Strahler register fluctuations after
singularity analysis of square-root tree generating functions and establishes its exponential
Fourier decay, continuity, complex conjugate symmetry, unit periodicity, and non-constancy.

## Main declarations

- `Combinatorics.Analytic.registerPeriodicPsi`.
- `Combinatorics.Analytic.summable_norm_registerPeriodicCoeff`,
  `Combinatorics.Analytic.continuous_registerPeriodicPsi`,
  `Combinatorics.Analytic.registerPeriodicPsi_coe_eq_tsum`,
  `Combinatorics.Analytic.registerPeriodicPsi_add_one`,
  `Combinatorics.Analytic.registerPeriodicPsi_periodic`,
  `Combinatorics.Analytic.registerPeriodicPsi_nonconstant`.

## References

* Helmut Prodinger, *Weighted unary-binary trees, Hex-trees, marked ordered trees, and related
  structures*, arXiv:2106.14782 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology Real Interval ComplexConjugate

namespace Combinatorics.Analytic

private def negNonzeroIntEquiv' : {k : ℤ // k ≠ 0} ≃ {k : ℤ // k ≠ 0} where
  toFun k := ⟨-k.val, neg_ne_zero.mpr k.property⟩
  invFun k := ⟨-k.val, neg_ne_zero.mpr k.property⟩
  left_inv k := by ext; simp
  right_inv k := by ext; simp

/-- Periodic real Fourier series $\psi(x) = \frac{4\sqrt{\pi}}{\log 2} \sum_{k \ne 0}
\mathrm{Re}\!\left(\frac{\Gamma(\chi_k)\zeta(\chi_k)}{\Gamma((\chi_k - 1)/2)} e^{2\pi i k x}\right)$
governing Horton–Strahler register fluctuations. -/
noncomputable def registerPeriodicPsi (x : ℝ) : ℝ :=
  (4 * Real.sqrt Real.pi / Real.log 2) *
    ∑' k : {k : ℤ // k ≠ 0},
      (Complex.Gamma (dyadicMellinPole k.val) * riemannZeta (dyadicMellinPole k.val) /
        Complex.Gamma ((dyadicMellinPole k.val - 1) / 2) *
        Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (x : ℂ))).re

private lemma norm_inv_gamma_half_dyadicMellinPole_le (k : {k : ℤ // k ≠ 0}) :
    ‖(Complex.Gamma ((dyadicMellinPole k.val - 1) / 2))⁻¹‖ ≤
      ((1 + 2 * Real.pi / Real.log 2) / (2 * Real.sqrt Real.pi)) * |(k.val : ℝ)| *
        Real.exp (Real.pi ^ 2 * |(k.val : ℝ)| / (2 * Real.log 2)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set t : ℝ := 2 * Real.pi * (k.val : ℝ) / Real.log 2
  set z : ℂ := ((dyadicMellinPole k.val - 1) / 2)
  have hz_eq : z = (-1 + (t : ℂ) * Complex.I) / 2 := by
    dsimp [z, t]; rw [dyadicMellinPole_def]; push_cast; field_simp; ring
  have hz_ne : z ≠ 0 := by
    intro h; have hre := congrArg Complex.re h
    rw [hz_eq] at hre; simp at hre
  have hz1_eq : z + 1 = (1 + (t : ℂ) * Complex.I) / 2 := by rw [hz_eq]; ring
  have hshift := Complex.Gamma_add_one z hz_ne
  have h1_sub : 1 - (z + 1) = conj (z + 1) := by
    rw [hz1_eq]
    simp only [map_div₀, map_add, map_one, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hrefl := Complex.Gamma_mul_Gamma_one_sub (z + 1)
  rw [h1_sub, Complex.Gamma_conj, Complex.mul_conj] at hrefl
  have hsin_eq : Complex.sin (Real.pi * (z + 1)) = Real.cosh (Real.pi * t / 2) := by
    have harg : (Real.pi : ℂ) * (z + 1) =
        (Real.pi / 2 : ℂ) + ((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I := by
      rw [hz1_eq]; push_cast; ring
    rw [harg, Complex.sin_add, show (Real.pi / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, Real.sin_pi_div_two, Real.cos_pi_div_two,
      Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero, Complex.cos_mul_I,
      ← Complex.ofReal_cosh]
  rw [hsin_eq] at hrefl
  have hnorm_sq : ‖Complex.Gamma (z + 1)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * t / 2) := by
    rw [← Complex.ofReal_div] at hrefl
    have hre := Complex.ofReal_injective hrefl
    rwa [Complex.normSq_eq_norm_sq] at hre
  have hcosh_pos : 0 < Real.cosh (Real.pi * t / 2) := Real.cosh_pos _
  have hcosh_le : Real.cosh (Real.pi * t / 2) ≤
      Real.exp (Real.pi ^ 2 * |(k.val : ℝ)| / Real.log 2) := by
    have habs : Real.pi * |t| / 2 = Real.pi ^ 2 * |(k.val : ℝ)| / Real.log 2 := by
      dsimp [t]
      rw [abs_div, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos Real.pi_pos,
        abs_of_pos hlog2_pos]
      field_simp
    rw [Real.cosh_eq]
    have h1 : Real.exp (Real.pi * t / 2) ≤ Real.exp (Real.pi * |t| / 2) :=
      Real.exp_le_exp.mpr (by nlinarith [le_abs_self t, Real.pi_pos])
    have h2 : Real.exp (-(Real.pi * t / 2)) ≤ Real.exp (Real.pi * |t| / 2) :=
      Real.exp_le_exp.mpr (by nlinarith [neg_le_abs t, Real.pi_pos])
    rw [← habs]; linarith
  have hG1_ge : Real.sqrt Real.pi * Real.exp (-(Real.pi ^ 2 * |(k.val : ℝ)| / (2 * Real.log 2))) ≤
      ‖Complex.Gamma (z + 1)‖ := by
    have hsq_ge : (Real.sqrt Real.pi *
        Real.exp (-(Real.pi ^ 2 * |(k.val : ℝ)| / (2 * Real.log 2)))) ^ 2 ≤
        ‖Complex.Gamma (z + 1)‖ ^ 2 := by
      rw [hnorm_sq, mul_pow, Real.sq_sqrt Real.pi_pos.le, ← Real.exp_natCast_mul]
      have hexp2 : (2 : ℕ) * -(Real.pi ^ 2 * |(k.val : ℝ)| / (2 * Real.log 2)) =
          -(Real.pi ^ 2 * |(k.val : ℝ)| / Real.log 2) := by push_cast; ring
      rw [hexp2, Real.exp_neg, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left Real.pi_pos.le hcosh_pos hcosh_le
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq_ge
  have hG1_pos : 0 < ‖Complex.Gamma (z + 1)‖ := lt_of_lt_of_le (by positivity) hG1_ge
  have hz_norm_le : ‖z‖ ≤ ((1 + 2 * Real.pi / Real.log 2) / 2) * |(k.val : ℝ)| := by
    have hk_ge_one : (1 : ℝ) ≤ |(k.val : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |k.val| := Int.one_le_abs k.property
      have hcast : ((1 : ℤ) : ℝ) ≤ ((|k.val| : ℤ) : ℝ) := Int.cast_mono h1
      simpa only [Int.cast_one, Int.cast_abs] using hcast
    have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [hz_eq, norm_div, hnorm2]
    have htri := norm_add_le (-1 : ℂ) ((t : ℂ) * Complex.I)
    rw [norm_neg, norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs] at htri
    have ht_abs : |t| = (2 * Real.pi / Real.log 2) * |(k.val : ℝ)| := by
      dsimp [t]
      rw [abs_div, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos Real.pi_pos,
        abs_of_pos hlog2_pos]
      ring
    rw [ht_abs] at htri
    calc ‖(-1 : ℂ) + (t : ℂ) * Complex.I‖ / 2
      _ ≤ (1 + 2 * Real.pi / Real.log 2 * |(k.val : ℝ)|) / 2 := by linarith
      _ ≤ (|(k.val : ℝ)| + 2 * Real.pi / Real.log 2 * |(k.val : ℝ)|) / 2 := by linarith
      _ = ((1 + 2 * Real.pi / Real.log 2) / 2) * |(k.val : ℝ)| := by ring
  have hinv_eq : ‖(Complex.Gamma z)⁻¹‖ = ‖z‖ / ‖Complex.Gamma (z + 1)‖ := by
    have hnorm_shift := congrArg norm hshift
    rw [norm_mul] at hnorm_shift
    have hGz_ne : ‖Complex.Gamma z‖ ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hnorm_shift; linarith
    rw [norm_inv, eq_div_iff hG1_pos.ne', hnorm_shift, mul_comm ‖z‖, ← mul_assoc,
      inv_mul_cancel₀ hGz_ne, one_mul]
  rw [hinv_eq]
  calc ‖z‖ / ‖Complex.Gamma (z + 1)‖
    _ ≤ (((1 + 2 * Real.pi / Real.log 2) / 2) * |(k.val : ℝ)|) /
          (Real.sqrt Real.pi * Real.exp (-(Real.pi ^ 2 * |(k.val : ℝ)| / (2 * Real.log 2)))) :=
        div_le_div₀ (by positivity) hz_norm_le (by positivity) hG1_ge
    _ = ((1 + 2 * Real.pi / Real.log 2) / (2 * Real.sqrt Real.pi)) * |(k.val : ℝ)| *
          Real.exp (Real.pi ^ 2 * |(k.val : ℝ)| / (2 * Real.log 2)) := by
        rw [Real.exp_neg, div_mul_eq_div_div, div_inv_eq_mul]
        ring

/-- Exponential bound and absolute summability of the Fourier coefficients of
`registerPeriodicPsi`. -/
theorem summable_norm_registerPeriodicCoeff :
    ∃ C > 0, ∃ κ > 0,
      (∀ k : {k : ℤ // k ≠ 0},
        ‖(4 * Real.sqrt Real.pi / Real.log 2 : ℝ) *
          (Complex.Gamma (dyadicMellinPole k.val) * riemannZeta (dyadicMellinPole k.val) /
            Complex.Gamma ((dyadicMellinPole k.val - 1) / 2))‖ ≤
          C * Real.exp (-κ * |(k.val : ℝ)|)) ∧
      Summable fun k : {k : ℤ // k ≠ 0} ↦
        ‖(4 * Real.sqrt Real.pi / Real.log 2 : ℝ) *
          (Complex.Gamma (dyadicMellinPole k.val) * riemannZeta (dyadicMellinPole k.val) /
            Complex.Gamma ((dyadicMellinPole k.val - 1) / 2))‖ := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Y := 3 * Real.pi / (8 * Real.log 2)
  have hY_lt : Y < Real.pi / (2 * Real.log 2) := by
    dsimp [Y]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  obtain ⟨M, hM_pos, hM_bound⟩ := norm_dyadicStripFourierCoeff_le (by positivity) hY_lt
  set κ := Real.pi ^ 2 / (8 * Real.log 2)
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  set C := 2 * M * (1 + 2 * Real.pi / Real.log 2) * (8 * Real.log 2 / Real.pi ^ 2)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hsum_exp : Summable fun k : {k : ℤ // k ≠ 0} ↦ C * Real.exp (-κ * |(k.val : ℝ)|) := by
    have hnat : Summable fun m : ℕ ↦ Real.exp (-κ * (m : ℝ)) :=
      (summable_geometric_of_lt_one (Real.exp_pos (-κ)).le
        (Real.exp_lt_one_iff.mpr (by linarith))).congr
        fun m ↦ by rw [← Real.exp_natCast_mul]; ring_nf
    have hint : Summable fun n : ℤ ↦ Real.exp (-κ * |(n : ℝ)|) :=
      Summable.of_nat_of_neg
        (hnat.congr fun m ↦ by
          rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)])
        (hnat.congr fun m ↦ by
          rw [Int.cast_neg, Int.cast_natCast, abs_neg,
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)])
    exact (hint.mul_left C).subtype _
  have hbound : ∀ k : {k : ℤ // k ≠ 0},
      ‖(4 * Real.sqrt Real.pi / Real.log 2 : ℝ) *
        (Complex.Gamma (dyadicMellinPole k.val) * riemannZeta (dyadicMellinPole k.val) /
          Complex.Gamma ((dyadicMellinPole k.val - 1) / 2))‖ ≤
        C * Real.exp (-κ * |(k.val : ℝ)|) := by
    intro k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_eq_mul_inv (Complex.Gamma _ * _), norm_mul,
      gamma_mul_riemannZeta_dyadicMellinPole_eq k.property, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hlog2_pos]
    have hc_le := hM_bound (-k.val)
    rw [Int.cast_neg, abs_neg] at hc_le
    have hinv_le := norm_inv_gamma_half_dyadicMellinPole_le k
    have hk_exp : |(k.val : ℝ)| ≤ (1 / κ) * Real.exp (κ * |(k.val : ℝ)|) := by
      have h1 := Real.add_one_le_exp (κ * |(k.val : ℝ)|)
      rw [one_div_mul_eq_div, le_div_iff₀ hκ_pos]
      linarith
    have hprod1 : (4 * Real.sqrt Real.pi / Real.log 2) *
        (Real.log 2 * ‖dyadicStripFourierCoeff (-k.val)‖ *
          ‖(Complex.Gamma ((dyadicMellinPole k.val - 1) / 2))⁻¹‖) ≤
        2 * M * (1 + 2 * Real.pi / Real.log 2) * |(k.val : ℝ)| *
          Real.exp (-2 * κ * |(k.val : ℝ)|) := by
      calc (4 * Real.sqrt Real.pi / Real.log 2) *
            (Real.log 2 * ‖dyadicStripFourierCoeff (-k.val)‖ *
              ‖(Complex.Gamma ((dyadicMellinPole k.val - 1) / 2))⁻¹‖)
        _ ≤ (4 * Real.sqrt Real.pi / Real.log 2) *
              (Real.log 2 * (M * Real.exp (-2 * Real.pi * |(k.val : ℝ)| * Y)) *
                (((1 + 2 * Real.pi / Real.log 2) / (2 * Real.sqrt Real.pi)) * |(k.val : ℝ)| *
                  Real.exp (Real.pi ^ 2 * |(k.val : ℝ)| / (2 * Real.log 2)))) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul_of_nonneg_left hc_le hlog2_pos.le) hinv_le
                (norm_nonneg _) (by positivity)) (by positivity)
        _ = 2 * M * (1 + 2 * Real.pi / Real.log 2) * |(k.val : ℝ)| *
              (Real.exp (-2 * Real.pi * |(k.val : ℝ)| * Y) *
                Real.exp (Real.pi ^ 2 * |(k.val : ℝ)| / (2 * Real.log 2))) := by
            have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
            have hlog2_ne' : Real.log 2 ≠ 0 := hlog2_pos.ne'
            field_simp; ring
        _ = 2 * M * (1 + 2 * Real.pi / Real.log 2) * |(k.val : ℝ)| *
              Real.exp (-2 * κ * |(k.val : ℝ)|) := by
            rw [← Real.exp_add]; congr 2; dsimp [Y, κ]; field_simp; ring
    calc _ ≤ 2 * M * (1 + 2 * Real.pi / Real.log 2) * |(k.val : ℝ)| *
            Real.exp (-2 * κ * |(k.val : ℝ)|) := hprod1
      _ ≤ 2 * M * (1 + 2 * Real.pi / Real.log 2) * ((1 / κ) * Real.exp (κ * |(k.val : ℝ)|)) *
            Real.exp (-2 * κ * |(k.val : ℝ)|) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hk_exp (by positivity)) (Real.exp_pos _).le
      _ = C * Real.exp (-κ * |(k.val : ℝ)|) := by
          have hk_inv : 1 / κ = 8 * Real.log 2 / Real.pi ^ 2 := by dsimp [κ]; field_simp
          rw [hk_inv]
          calc 2 * M * (1 + 2 * Real.pi / Real.log 2) *
                (8 * Real.log 2 / Real.pi ^ 2 * Real.exp (κ * |(k.val : ℝ)|)) *
                Real.exp (-2 * κ * |(k.val : ℝ)|)
            _ = C * (Real.exp (κ * |(k.val : ℝ)|) * Real.exp (-2 * κ * |(k.val : ℝ)|)) := by
                dsimp [C]; ring
            _ = C * Real.exp (-κ * |(k.val : ℝ)|) := by
                rw [← Real.exp_add]; congr 2; ring
  exact ⟨C, hC_pos, κ, hκ_pos, hbound,
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hsum_exp⟩

/-- Continuity of `registerPeriodicPsi` on `ℝ`. -/
theorem continuous_registerPeriodicPsi : Continuous registerPeriodicPsi := by
  obtain ⟨_, _, _, _, _, hsum⟩ := summable_norm_registerPeriodicCoeff
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold registerPeriodicPsi
  refine continuous_const.mul (continuous_tsum (fun k ↦ ?_)
    (hsum.mul_left (Real.log 2 / (4 * Real.sqrt Real.pi))) fun k x ↦ ?_)
  · exact Complex.continuous_re.comp (continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
  · rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (x : ℂ))‖ = 1 := by
      have hrew : 2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (x : ℂ) =
          ((2 * Real.pi * (k.val : ℝ) * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hrew, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hexp_norm, mul_one]
    have hcoeff_eq :
        ‖Complex.Gamma (dyadicMellinPole k.val) * riemannZeta (dyadicMellinPole k.val) /
          Complex.Gamma ((dyadicMellinPole k.val - 1) / 2)‖ =
        (Real.log 2 / (4 * Real.sqrt Real.pi)) *
          ‖(4 * Real.sqrt Real.pi / Real.log 2 : ℝ) *
            (Complex.Gamma (dyadicMellinPole k.val) * riemannZeta (dyadicMellinPole k.val) /
              Complex.Gamma ((dyadicMellinPole k.val - 1) / 2))‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), ← mul_assoc]
      have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
      field_simp
    exact le_of_eq hcoeff_eq

/-- Conjugate symmetry: the complex Fourier series of `registerPeriodicPsi` has zero imaginary
part and equals `(registerPeriodicPsi x : ℂ)`. -/
theorem registerPeriodicPsi_coe_eq_tsum (x : ℝ) :
    (registerPeriodicPsi x : ℂ) =
      (4 * Real.sqrt Real.pi / Real.log 2 : ℝ) *
        ∑' k : {k : ℤ // k ≠ 0},
          Complex.Gamma (dyadicMellinPole k.val) * riemannZeta (dyadicMellinPole k.val) /
            Complex.Gamma ((dyadicMellinPole k.val - 1) / 2) *
            Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (x : ℂ)) := by
  obtain ⟨_, _, _, _, _, hsum⟩ := summable_norm_registerPeriodicCoeff
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let term : {k : ℤ // k ≠ 0} → ℂ := fun k ↦
    Complex.Gamma (dyadicMellinPole k.val) * riemannZeta (dyadicMellinPole k.val) /
      Complex.Gamma ((dyadicMellinPole k.val - 1) / 2) *
      Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (x : ℂ))
  have hterm_sum : Summable term := by
    refine .of_norm_bounded (hsum.mul_left (Real.log 2 / (4 * Real.sqrt Real.pi))) fun k ↦ ?_
    have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (x : ℂ))‖ = 1 := by
      have hrew : 2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (x : ℂ) =
          ((2 * Real.pi * (k.val : ℝ) * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hrew, Complex.norm_exp_ofReal_mul_I]
    dsimp [term]
    rw [norm_mul, hexp_norm, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity), ← mul_assoc]
    have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
    exact le_of_eq (by field_simp)
  have hconj_pole : ∀ k : ℤ, conj (dyadicMellinPole k) = dyadicMellinPole (-k) := by
    intro k; simp only [dyadicMellinPole_def, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I, map_intCast, Int.cast_neg]
    ring
  have hconj_term : ∀ k : {k : ℤ // k ≠ 0}, conj (term k) = term (negNonzeroIntEquiv' k) := by
    intro k
    dsimp [term, negNonzeroIntEquiv']
    rw [map_mul, map_div₀, map_mul, ← Complex.Gamma_conj, ← riemannZeta_conj, ← Complex.Gamma_conj,
      ← Complex.exp_conj]
    have hp1 : conj ((dyadicMellinPole k.val - 1) / 2) = (dyadicMellinPole (-k.val) - 1) / 2 := by
      rw [map_div₀, map_sub, map_one, map_ofNat, hconj_pole]
    have hp2 : conj (2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (x : ℂ)) =
        2 * Real.pi * Complex.I * ((-k.val : ℤ) : ℂ) * (x : ℂ) := by
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast,
        Int.cast_neg]
      ring
    rw [hconj_pole, hp1, hp2]
  have hconj_tsum : conj (∑' k, term k) = ∑' k, term k := by
    rw [← Complex.conjCLE_apply, Complex.conjCLE.map_tsum]
    simp_rw [Complex.conjCLE_apply, hconj_term]
    exact negNonzeroIntEquiv'.tsum_eq term
  have hre_eq : ((∑' k, term k).re : ℂ) = ∑' k, term k :=
    Complex.conj_eq_iff_re.mp hconj_tsum
  unfold registerPeriodicPsi
  rw [Complex.ofReal_mul, ← Complex.re_tsum hterm_sum, hre_eq]

/-- Unit periodicity `registerPeriodicPsi (x + 1) = registerPeriodicPsi x`. -/
theorem registerPeriodicPsi_add_one (x : ℝ) :
    registerPeriodicPsi (x + 1) = registerPeriodicPsi x := by
  unfold registerPeriodicPsi
  congr 1
  refine tsum_congr fun k ↦ ?_
  congr 2
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * ((x + 1 : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * (k.val : ℂ) * (x : ℂ) +
        (k.val : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Unit periodicity of `registerPeriodicPsi` in `Function.Periodic` form. -/
theorem registerPeriodicPsi_periodic : Function.Periodic registerPeriodicPsi 1 :=
  registerPeriodicPsi_add_one

private lemma integral_exp_two_pi_I_mul_int (m : ℤ) :
    (∫ x : ℝ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * x)) =
      if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte]
    set a : ℂ := 2 * Real.pi * Complex.I * (m : ℂ)
    have hne : a ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hm)
    let F : ℝ → ℂ := fun x ↦ Complex.exp (a * x) / a
    have hderiv : ∀ x ∈ [[(0 : ℝ), 1]], HasDerivAt F (Complex.exp (a * x)) x := by
      intro x _
      have hd := (HasDerivAt.scomp (x : ℂ) (Complex.hasDerivAt_exp _)
        ((hasDerivAt_id (x : ℂ)).const_mul a)).comp_ofReal
      refine (hd.div_const a).congr_deriv ?_
      simp only [id_eq, mul_one, smul_eq_mul]
      exact mul_div_cancel_left₀ _ hne
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    dsimp [F]
    have h1 : a * 1 = (m : ℂ) * (2 * Real.pi * Complex.I) := by dsimp [a]; ring
    rw [h1, Complex.exp_int_mul_two_pi_mul_I]
    simp

/-- Non-constancy of `registerPeriodicPsi`: its `k = 1` Fourier coefficient is nonzero since
`riemannZeta (dyadicMellinPole 1) ≠ 0`. -/
theorem registerPeriodicPsi_nonconstant :
    ∃ x₁ x₂ : ℝ, registerPeriodicPsi x₁ ≠ registerPeriodicPsi x₂ := by
  by_contra hconst
  push Not at hconst
  set c := registerPeriodicPsi 0
  have hc_all : ∀ x : ℝ, registerPeriodicPsi x = c := fun x ↦ hconst x 0
  have hint_zero : (∫ x : ℝ in (0 : ℝ)..1,
      (registerPeriodicPsi x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * x)) = 0 := by
    simp_rw [hc_all, intervalIntegral.integral_const_mul]
    have heq : (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ))) =
        fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ((-1 : ℤ) : ℂ) * x) := by
      ext x; congr 1; push_cast; ring
    rw [heq, integral_exp_two_pi_I_mul_int (-1)]; simp
  obtain ⟨_, _, _, _, _, hsum_coeff⟩ := summable_norm_registerPeriodicCoeff
  let coeff : {k : ℤ // k ≠ 0} → ℂ := fun k ↦
    ((4 * Real.sqrt Real.pi / Real.log 2 : ℝ) : ℂ) *
      (Complex.Gamma (dyadicMellinPole k.val) * riemannZeta (dyadicMellinPole k.val) /
        Complex.Gamma ((dyadicMellinPole k.val - 1) / 2))
  let F : {k : ℤ // k ≠ 0} → ℝ → ℂ := fun k x ↦
    coeff k * Complex.exp (2 * Real.pi * Complex.I * ((k.val - 1 : ℤ) : ℂ) * x)
  have hint_coeff : (∫ x : ℝ in (0 : ℝ)..1,
      (registerPeriodicPsi x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * x)) =
      coeff ⟨1, one_ne_zero⟩ := by
    have hrew : ∀ x : ℝ, (registerPeriodicPsi x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * x) =
        ∑' k : {k : ℤ // k ≠ 0}, F k x := by
      intro x
      rw [registerPeriodicPsi_coe_eq_tsum, ← tsum_mul_left, ← tsum_mul_right]
      refine tsum_congr fun k ↦ ?_
      dsimp [F, coeff]
      have hexp_add : Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (x : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * ((k.val - 1 : ℤ) : ℂ) * (x : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination ((4 * Real.sqrt Real.pi / Real.log 2 : ℝ) : ℂ) *
        (Complex.Gamma (dyadicMellinPole k.val) * riemannZeta (dyadicMellinPole k.val) /
          Complex.Gamma ((dyadicMellinPole k.val - 1) / 2)) * hexp_add
    simp_rw [hrew, intervalIntegral.integral_of_le zero_le_one]
    have hF_int : ∀ k, Integrable (F k) (volume.restrict (Ioc 0 1)) := fun k ↦
      (Continuous.integrableOn_Ioc (by unfold F; fun_prop))
    have hF_norm : ∀ k x, ‖F k x‖ = ‖coeff k‖ := fun k x ↦ by
      dsimp [F]
      have hrew' : 2 * (Real.pi : ℂ) * Complex.I * ((k.val - 1 : ℤ) : ℂ) * (x : ℂ) =
          ((2 * Real.pi * ((k.val - 1 : ℤ) : ℝ) * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [norm_mul, hrew', Complex.norm_exp_ofReal_mul_I, mul_one]
    have hF_sum : Summable fun k ↦ ∫ x : ℝ in Ioc 0 1, ‖F k x‖ := by
      refine hsum_coeff.congr fun k ↦ ?_
      simp_rw [hF_norm k]
      rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const,
        sub_zero, one_smul]
    rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
    have horth : ∀ k : {k : ℤ // k ≠ 0},
        (∫ x : ℝ in Ioc 0 1, F k x) =
          if k = ⟨1, one_ne_zero⟩ then coeff ⟨1, one_ne_zero⟩ else 0 := by
      intro k
      rw [← intervalIntegral.integral_of_le zero_le_one]
      dsimp [F]
      rw [intervalIntegral.integral_const_mul, integral_exp_two_pi_I_mul_int (k.val - 1)]
      by_cases hk1 : k = ⟨1, one_ne_zero⟩
      · subst hk1; simp
      · have hne : k.val - 1 ≠ 0 := fun h ↦ hk1 (Subtype.ext (sub_eq_zero.mp h))
        simp [hk1, hne]
    simp_rw [horth, tsum_ite_eq]
  have hc1_zero : coeff ⟨1, one_ne_zero⟩ = 0 := hint_coeff.symm.trans hint_zero
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpole_im : (dyadicMellinPole 1).im = 2 * Real.pi / Real.log 2 := by
    rw [dyadicMellinPole_def]
    have h : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) / (Real.log 2 : ℂ) =
        ((2 * Real.pi / Real.log 2 : ℝ) : ℂ) * Complex.I := by push_cast; field_simp
    rw [h]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero]
  have hpole_re : (dyadicMellinPole 1).re = 0 := by
    rw [dyadicMellinPole_def]
    have h : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) / (Real.log 2 : ℂ) =
        ((2 * Real.pi / Real.log 2 : ℝ) : ℂ) * Complex.I := by push_cast; field_simp
    rw [h]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_self]
  have hG1_ne : Complex.Gamma (dyadicMellinPole 1) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m hm ↦ ?_
    have him := congrArg Complex.im hm
    rw [hpole_im] at him
    simp only [Complex.neg_im, Complex.natCast_im, neg_zero] at him
    linarith [div_pos Real.two_pi_pos hlog2_pos]
  have hG2_ne : Complex.Gamma ((dyadicMellinPole 1 - 1) / 2) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m hm ↦ ?_
    have him := congrArg Complex.im hm
    have him_lhs : ((dyadicMellinPole 1 - 1) / 2).im = Real.pi / Real.log 2 := by
      have : ((dyadicMellinPole 1 - 1) / 2).im = (dyadicMellinPole 1 - 1).im / 2 := by
        rw [div_eq_mul_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_inv, mul_comm,
          Complex.im_ofReal_mul]; ring
      rw [this, Complex.sub_im, Complex.one_im, sub_zero, hpole_im]; ring
    rw [him_lhs] at him
    simp only [Complex.neg_im, Complex.natCast_im, neg_zero] at him
    linarith [div_pos Real.pi_pos hlog2_pos]
  have hzeta_ne : riemannZeta (dyadicMellinPole 1) ≠ 0 := by
    rw [Ne, riemannZeta_eq_zero_iff_of_re_nonpos (by rw [hpole_re])]
    rintro ⟨n, hn⟩
    have him := congrArg Complex.im hn
    have hreal : -2 * ((n : ℂ) + 1) = ((-2 * ((n : ℝ) + 1) : ℝ) : ℂ) := by push_cast; rfl
    rw [hpole_im, hreal, Complex.ofReal_im] at him
    linarith [div_pos Real.two_pi_pos hlog2_pos]
  have hc1_ne : coeff ⟨1, one_ne_zero⟩ ≠ 0 := by
    dsimp [coeff]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
      (div_ne_zero (mul_ne_zero hG1_ne hzeta_ne) hG2_ne)
  exact hc1_ne hc1_zero

end Combinatorics.Analytic

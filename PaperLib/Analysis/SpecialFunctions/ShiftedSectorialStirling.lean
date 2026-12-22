module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.SpecialFunctions.SectorialStirling
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform Shifted Sectorial Stirling Approximations on the Upper Half-Plane

Develops uniform multiplicative Stirling approximations for `Complex.Gamma (u + a)` in terms of
`Complex.log u` rather than `Complex.log (u + a)` for arbitrary real shifts `a : ℝ` and upper
half-plane parameters `u : ℂ` with `0 < u.im` and `0 < (u + a).re`:

1. **Complex exponential and shifted logarithm bounds**:
   `Complex.norm_cexp_sub_one_le` (`‖exp z - 1‖ ≤ ‖z‖ * exp (max 0 z.re)`) and
   `Complex.log_add_ofReal_sub_log` (`log (u + a) - log u = log (1 + a / u)` for `0 < u.im`,
   `2 * |a| ≤ ‖u‖`).
2. **Shifted Stirling ratio**: `Complex.shiftedStirlingRatio a u`, comparing
   `exp ((u + a - 1 / 2) * log u - u + log (2π) / 2)` against `Gamma (u + a)`.
3. **Uniform `O(1 / ‖u‖)` upper-half-plane asymptotic bound**:
   `Complex.exists_norm_shiftedStirlingRatio_sub_one_le`.

## Main declarations

* `Complex.norm_cexp_sub_one_le`: bound `‖exp z - 1‖ ≤ ‖z‖ * exp (max 0 z.re)` for all `z : ℂ`.
* `Complex.log_add_ofReal_sub_log`: branch-safe logarithm shift identity
  `log (u + a) - log u = log (1 + a / u)` for `0 < u.im` and `2 * |a| ≤ ‖u‖`.
* `Complex.shiftedStirlingRatio`, `Complex.shiftedStirlingRatio_def`,
  `Complex.shiftedStirlingRatio_apply`: ratio of the `log u`-based Stirling main term to
  `Gamma (u + a)`.
* `Complex.exists_norm_shiftedStirlingRatio_sub_one_le`: uniform `C / ‖u‖` error bound for
  `shiftedStirlingRatio a u - 1` when `0 < u.im`, `0 < (u + a).re`, and `R₀ ≤ u.im`.

## References

* R B Paris, *Asymptotics of some integrals involving modified Bessel and hyper-Bessel
  functions*, arXiv:2102.02663 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Real

namespace Complex

/-- Complex exponential difference bound `‖exp z - 1‖ ≤ ‖z‖ * Real.exp (max 0 z.re)` valid for
all `z : ℂ`. -/
theorem norm_cexp_sub_one_le (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp (max 0 z.re) := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * z))
      (z * Complex.exp ((t : ℂ) * z)) t :=
    ((hasDerivAt_id t).ofReal_comp.mul_const z).cexp.congr_deriv (by simp; ring)
  have hint : (∫ t in (0 : ℝ)..1, z * Complex.exp ((t : ℂ) * z)) = Complex.exp z - 1 := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
  refine hint ▸ (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := ‖z‖ * Real.exp (max 0 z.re)) fun t ht ↦ ?_).trans_eq (by simp)
  rw [uIoc_of_le zero_le_one] at ht; rw [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    nlinarith [ht.1, ht.2, le_max_left (0 : ℝ) z.re, le_max_right (0 : ℝ) z.re])) (norm_nonneg z)

/-- Branch-safe complex logarithm shift identity `log (u + a) - log u = log (1 + a / u)` on the
open upper half-plane `0 < u.im` whenever `2 * |a| ≤ ‖u‖`. -/
theorem log_add_ofReal_sub_log {u : ℂ} (hu : 0 < u.im) {a : ℝ} (ha : 2 * |a| ≤ ‖u‖) :
    Complex.log (u + (a : ℂ)) - Complex.log u = Complex.log (1 + (a : ℂ) / u) := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hua0 : u + (a : ℂ) ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp at this; linarith
  have h1a_re : 1 / 2 ≤ (1 + (a : ℂ) / u).re := by
    have hdiv : ‖(a : ℂ) / u‖ ≤ 1 / 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (norm_pos_iff.mpr hu0)]
      linarith
    have := neg_le_of_abs_le (Complex.abs_re_le_norm ((a : ℂ) / u)); simp; linarith
  have h1a0 : 1 + (a : ℂ) / u ≠ 0 := fun h ↦ by
    rw [h, Complex.zero_re] at h1a_re; norm_num at h1a_re
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (show Complex.exp
      (Complex.log (u + (a : ℂ)) - Complex.log u - Complex.log (1 + (a : ℂ) / u)) = 1 by
    rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_log hua0, Complex.exp_log hu0,
      Complex.exp_log h1a0]; field_simp [hu0, hua0, h1a0])
  have him := congrArg Complex.im hk; simp [Complex.log_im] at him
  have harg {z : ℂ} (hz : 0 < z.im) : 0 < z.arg ∧ z.arg < Real.pi :=
    ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz.le) (fun h0 ↦ by
        have := (Complex.arg_eq_zero_iff.mp h0.symm).2; linarith),
      Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne')⟩
  have hu_arg := harg hu; have hua_arg := harg (show 0 < (u + (a : ℂ)).im by simpa using hu)
  have h1a_arg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith)))
  have hk0 : k = 0 := by
    have : (-1 : ℤ) < k := by exact_mod_cast (by nlinarith [Real.pi_pos] : (-1 : ℝ) < k)
    have : k < (1 : ℤ) := by exact_mod_cast (by nlinarith [Real.pi_pos] : (k : ℝ) < 1)
    omega
  rw [hk0, Int.cast_zero, zero_mul] at hk; exact sub_eq_zero.mp hk

private def stirlingShift (a : ℝ) (u : ℂ) : ℂ :=
  Complex.stirlingApprox 0 (u + (a : ℂ)) -
    ((u + (a : ℂ) - 1 / 2) * Complex.log u - u + (Real.log (2 * Real.pi) / 2 : ℝ))

private lemma norm_stirlingShift_le {a : ℝ} {u : ℂ} (hu : 0 < u.im) (ha : 2 * |a| ≤ ‖u‖) :
    ‖stirlingShift a u‖ ≤ (a ^ 2 + (3 / 2 : ℝ) * |a - 1 / 2| * |a|) / ‖u‖ := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hdiv_eq : ‖(a : ℂ) / u‖ = |a| / ‖u‖ := by simp
  have hdiv : |a| / ‖u‖ ≤ 1 / 2 := (div_le_iff₀ (norm_pos_iff.mpr hu0)).mpr (by linarith)
  have hlog1 : ‖Complex.log (1 + (a : ℂ) / u) - (a : ℂ) / u‖ ≤ a ^ 2 / ‖u‖ ^ 2 := by
    have h0 := hdiv_eq ▸ Complex.norm_log_one_add_sub_self_le (by rw [hdiv_eq]; linarith)
    have hinv : (1 - |a| / ‖u‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    rw [div_pow, sq_abs] at h0; nlinarith [div_nonneg (sq_nonneg a) (sq_nonneg ‖u‖)]
  have ht1 : ‖u * (Complex.log (1 + (a : ℂ) / u) - (a : ℂ) / u)‖ ≤ a ^ 2 / ‖u‖ := by
    rw [norm_mul]; exact (mul_le_mul_of_nonneg_left hlog1 (norm_nonneg _)).trans_eq
      (by field_simp [(norm_pos_iff.mpr hu0).ne'])
  have ht2 : ‖((a : ℂ) - 1 / 2) * Complex.log (1 + (a : ℂ) / u)‖ ≤
      ((3 / 2 : ℝ) * |a - 1 / 2| * |a|) / ‖u‖ := by
    rw [norm_mul, show (a : ℂ) - 1 / 2 = ((a - 1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hdiv_eq ▸ Complex.norm_log_one_add_half_le_self
      (hdiv_eq ▸ hdiv)) (abs_nonneg _)).trans_eq (by ring)
  rw [show stirlingShift a u = u * (Complex.log (1 + (a : ℂ) / u) - (a : ℂ) / u) +
      ((a : ℂ) - 1 / 2) * Complex.log (1 + (a : ℂ) / u) by
    dsimp [stirlingShift]; rw [Complex.stirlingApprox_zero,
      show Complex.log (u + (a : ℂ)) = Complex.log u + Complex.log (1 + (a : ℂ) / u) by
        linear_combination log_add_ofReal_sub_log hu ha]; field_simp [hu0]; ring]
  exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))

private lemma norm_le_two_of_sub_one_le_one {z : ℂ} (hz : ‖z - 1‖ ≤ 1) : ‖z‖ ≤ 2 := by
  have h := (norm_add_le (z - 1) 1).trans_eq (by rw [norm_one]); rw [sub_add_cancel] at h; linarith

/-- Multiplicative ratio comparing the `log u`-shifted Stirling leading factor
`exp ((u + a - 1 / 2) * log u - u + log (2π) / 2)` against `Complex.Gamma (u + a)`. -/
def shiftedStirlingRatio (a : ℝ) (u : ℂ) : ℂ :=
  Complex.exp ((u + (a : ℂ) - 1 / 2) * Complex.log u - u +
    (Real.log (2 * Real.pi) / 2 : ℝ)) / Complex.Gamma (u + (a : ℂ))

/-- Function-level unfolding of `Complex.shiftedStirlingRatio`. -/
theorem shiftedStirlingRatio_def (a : ℝ) :
    shiftedStirlingRatio a = fun u : ℂ ↦
      Complex.exp ((u + (a : ℂ) - 1 / 2) * Complex.log u - u +
        (Real.log (2 * Real.pi) / 2 : ℝ)) / Complex.Gamma (u + (a : ℂ)) := by rfl

/-- Pointwise evaluation of `Complex.shiftedStirlingRatio`. -/
@[simp] theorem shiftedStirlingRatio_apply (a : ℝ) (u : ℂ) :
    shiftedStirlingRatio a u = Complex.exp ((u + (a : ℂ) - 1 / 2) * Complex.log u - u +
      (Real.log (2 * Real.pi) / 2 : ℝ)) / Complex.Gamma (u + (a : ℂ)) := by rfl

/-- Uniform `O(1 / ‖u‖)` upper-half-plane error bound for `Complex.shiftedStirlingRatio a u - 1`
whenever `0 < u.im`, `0 < (u + a).re`, and `R₀ ≤ u.im`. -/
theorem exists_norm_shiftedStirlingRatio_sub_one_le (a : ℝ) :
    ∃ R₀ ≥ 1, ∃ C ≥ 0, ∀ u : ℂ, 0 < u.im → 0 < (u + (a : ℂ)).re → R₀ ≤ u.im →
      ‖shiftedStirlingRatio a u - 1‖ ≤ C / ‖u‖ := by
  have hπ2_lt : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  let K₁ := Complex.stirlingSectorConst 0 (Real.pi / 2)
  have hK₁ : 0 ≤ K₁ := Complex.stirlingSectorConst_nonneg 0 Real.pi_div_two_pos hπ2_lt
  let K₂ := a ^ 2 + (3 / 2 : ℝ) * |a - 1 / 2| * |a|; have hK₂ : 0 ≤ K₂ := by positivity
  refine ⟨1 + 2 * |a| + 4 * K₁ + 2 * K₂, by linarith [abs_nonneg a], 16 * K₁ + 2 * K₂,
    by positivity, fun u hu_im hua_re huR ↦ ?_⟩
  have hu_norm : 1 + 2 * |a| + 4 * K₁ + 2 * K₂ ≤ ‖u‖ :=
    huR.trans ((le_abs_self u.im).trans (Complex.abs_im_le_norm u))
  let s : ℂ := u + (a : ℂ)
  have hs0 : s ≠ 0 := fun h ↦ by dsimp [s] at h; rw [h, Complex.zero_re] at hua_re; linarith
  have hs_norm : 1 + 2 * |a| + 4 * K₁ + 2 * K₂ ≤ ‖s‖ :=
    huR.trans ((by simp [s] : u.im = s.im) ▸ (le_abs_self s.im).trans (Complex.abs_im_le_norm s))
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  let z₁ : ℂ := Complex.Gamma s / Complex.exp (Complex.stirlingApprox 0 s)
  have hst : ‖z₁ - 1‖ ≤ 2 * K₁ / ‖s‖ := by
    have h := Complex.norm_Gamma_div_exp_stirlingApprox_sub_one_le 0 Real.pi_div_two_pos hπ2_lt
      (by linarith [Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hua_re)]) hs0
      (by rw [show max 0 1 = 1 by rfl, pow_one]; change K₁ ≤ ‖s‖; linarith [abs_nonneg a])
    rwa [show max 0 1 = 1 by rfl, pow_one] at h
  have hz₁_ge : 1 / 2 ≤ ‖z₁‖ := by
    have hsub := norm_sub_norm_le 1 z₁; rw [norm_one, norm_sub_rev] at hsub
    have : 2 * K₁ / ‖s‖ ≤ 1 / 2 := (div_le_iff₀ hs_pos).mpr (by linarith [abs_nonneg a]); linarith
  have hz₁_inv_u : ‖z₁⁻¹ - 1‖ ≤ 8 * K₁ / ‖u‖ := by
    have hnorm_u_s : ‖u‖ ≤ 2 * ‖s‖ := by
      have h1 := (show ‖u‖ = ‖s + -((a : ℂ))‖ by dsimp [s]; ring_nf) ▸
        (norm_add_le _ _).trans_eq (by rw [norm_neg, Complex.norm_real, Real.norm_eq_abs])
      linarith [abs_nonneg a]
    have h1 : ‖z₁⁻¹ - 1‖ ≤ 4 * K₁ / ‖s‖ := by
      rw [show z₁⁻¹ - 1 = (1 - z₁) / z₁ by field_simp [norm_pos_iff.mp (by linarith)],
        norm_div, norm_sub_rev]
      exact (div_le_div₀ (by positivity) hst (by norm_num) hz₁_ge).trans_eq (by ring)
    exact h1.trans ((div_le_div_iff₀ hs_pos (by linarith [abs_nonneg a])).mpr (by nlinarith))
  have hshift_le : ‖-stirlingShift a u‖ ≤ K₂ / ‖u‖ := by
    simpa [norm_neg, K₂] using norm_stirlingShift_le hu_im (by linarith [abs_nonneg a])
  let z₂ : ℂ := Complex.exp (-stirlingShift a u)
  have hz₂_sub : ‖z₂ - 1‖ ≤ 2 * K₂ / ‖u‖ := ((Complex.norm_exp_sub_one_le (hshift_le.trans
    ((div_le_one (by linarith [abs_nonneg a])).mpr (by linarith [abs_nonneg a])))).trans
    (mul_le_mul_of_nonneg_left hshift_le zero_le_two)).trans_eq (by ring)
  have hz₂_le : ‖z₂‖ ≤ 2 := norm_le_two_of_sub_one_le_one (hz₂_sub.trans
    ((div_le_one (by linarith [abs_nonneg a])).mpr (by linarith [abs_nonneg a])))
  have hrat : shiftedStirlingRatio a u = z₁⁻¹ * z₂ := by
    dsimp [shiftedStirlingRatio, z₁]
    rw [show Complex.exp ((u + (a : ℂ) - 1 / 2) * Complex.log u - u + (Real.log (2 * Real.pi) / 2 :
        ℝ)) = Complex.exp (Complex.stirlingApprox 0 s) * z₂ by
      dsimp [z₂, stirlingShift]; rw [← Complex.exp_add]; congr 1; ring]
    dsimp [s]; field_simp [Complex.Gamma_ne_zero_of_re_pos hua_re]
  have h12 : ‖(z₁⁻¹ - 1) * z₂‖ ≤ 16 * K₁ / ‖u‖ := by
    rw [norm_mul]
    exact (mul_le_mul hz₁_inv_u hz₂_le (norm_nonneg _) (by positivity)).trans_eq (by ring)
  rw [hrat, show z₁⁻¹ * z₂ - 1 = (z₁⁻¹ - 1) * z₂ + (z₂ - 1) by ring]
  exact (norm_add_le _ _).trans ((add_le_add h12 hz₂_sub).trans_eq (by ring))

end Complex

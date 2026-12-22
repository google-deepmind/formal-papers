module

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature

import PaperLib.Analysis.MvPolynomial.ZonalHarmonicGeneral
import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerGenerating
import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerPositivity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Zonal Ultraspherical Polynomials, Normalization Constants, and Jacobi Cesàro Kernels

This module develops normalized Beta, Jacobi, and Gegenbauer weight constants,
probability-normalized squared $L^2$ Jacobi norms, zonal ultraspherical polynomials $Z_n^b$
unifying dimensions $d \ge 2$ (including $b = 0$ Chebyshev polynomials of the first kind), the
index-raising double-integral representation of $Z_n^\lambda$, the singular boundary limit of
ultraspherical integrals as $\mu \to 0^+$, and the one-dimensional Jacobi Cesàro $(C, \delta)$
kernel together with its low-degree positivity and threshold sharpness under standard Lean axioms.

## Main declarations

* `Polynomial.jacobiBetaConst`, `Polynomial.jacobiWeightNormConst`,
  `Polynomial.gegenbauerWeightConst`, and `Polynomial.normalizedJacobiNormSq`.
* `Polynomial.zonalGegenbauerPoly`, `Polynomial.zonalGegenbauerPoly_eq_gegenbauerPoly`,
  `Polynomial.zonalGegenbauerPoly_zero_param_succ`, and
  `MvPolynomial.zonalHarmonic_apply_eq_zonalGegenbauerPoly`.
* `Polynomial.zonalGegenbauerPoly_eq_double_integral` and
  `Polynomial.tendsto_gegenbauerWeightConst_integral_zero`.
* `Polynomial.jacobiCesaroKernel`, `Polynomial.jacobiCesaroKernel_zero_nonneg`,
  `Polynomial.jacobiCesaroKernel_one_nonneg`,
  `Polynomial.exists_jacobiCesaroKernel_neg_of_lt_threshold`, and
  `Polynomial.exists_jacobiCesaroKernel_neg_of_beta_lt_neg_half`.

## References

* Yuan Xu, *Fourier orthogonal series on a paraboloid*, arXiv:2108.00247 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory
open scoped Nat Topology

namespace Polynomial

section WeightConstants

private lemma gamma_add_nat_eq_ascPochhammer {x : ℝ} (hx : 0 < x) (m : ℕ) :
    Real.Gamma (x + (m : ℝ)) = (ascPochhammer ℝ m).eval x * Real.Gamma x := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hpos : 0 < x + (k : ℝ) := by positivity
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hpos.ne', ih, ascPochhammer_succ_right,
      eval_mul, eval_add, eval_X, eval_natCast]; ring

private lemma factorial_mul_choose_add_sub_one (s : ℝ) (n : ℕ) :
    (n ! : ℝ) * Ring.choose ((n : ℝ) + s - 1) n = (ascPochhammer ℝ n).eval s := by
  have h : (n ! : ℝ) * Ring.multichoose s n = (ascPochhammer ℕ n).smeval s := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer s n
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval, add_comm] at h

private lemma eval_ascPochhammer_succ_shift (s : ℝ) (n : ℕ) :
    s * (ascPochhammer ℝ n).eval (s + 1) = (ascPochhammer ℝ n).eval s * (s + (n : ℝ)) := by
  have h1 := congrArg (eval s) (ascPochhammer_succ_left ℝ n)
  have h2 := congrArg (eval s) (ascPochhammer_succ_right ℝ n)
  rw [h1] at h2; simpa [eval_mul, eval_comp, eval_add, eval_X, eval_one, eval_natCast] using h2

/-- Reciprocal Beta constant `Γ(α + β + 2) / (Γ(α + 1) * Γ(β + 1))` on `[0, 1]`. -/
noncomputable def jacobiBetaConst (α β : ℝ) : ℝ :=
  Real.Gamma (α + β + 2) / (Real.Gamma (α + 1) * Real.Gamma (β + 1))

/-- Definitional unfolding of `jacobiBetaConst`. -/
theorem jacobiBetaConst_def (α β : ℝ) : jacobiBetaConst α β =
    Real.Gamma (α + β + 2) / (Real.Gamma (α + 1) * Real.Gamma (β + 1)) := (rfl)

/-- Strict positivity of `jacobiBetaConst α β` for `-1 < α` and `-1 < β`. -/
theorem jacobiBetaConst_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) : 0 < jacobiBetaConst α β :=
  div_pos (Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))

/-- Symmetry `jacobiBetaConst α β = jacobiBetaConst β α`. -/
theorem jacobiBetaConst_symm (α β : ℝ) : jacobiBetaConst α β = jacobiBetaConst β α := by
  simp only [jacobiBetaConst_def, add_comm α β, mul_comm (Real.Gamma (α + 1))]

/-- Euler's Beta interval integral `∫ t in 0..1, t^α * (1 - t)^β = (jacobiBetaConst α β)⁻¹`. -/
theorem intervalIntegral_rpow_one_sub_rpow {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∫ t in (0 : ℝ)..1, t ^ α * (1 - t) ^ β = (jacobiBetaConst α β)⁻¹ := by
  have h := TauCeti.integral_rpow_mul_one_sub_rpow (a := α + 1) (b := β + 1)
    (by linarith) (by linarith)
  simp only [add_sub_cancel_right, ProbabilityTheory.beta] at h
  rw [h, jacobiBetaConst_def, inv_div, show α + 1 + (β + 1) = α + β + 2 by ring]

/-- Euler's Beta set integral on `Set.Icc 0 1` for `-1 < α` and `-1 < β`. -/
theorem integral_Icc_rpow_one_sub_rpow {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∫ t in Set.Icc (0 : ℝ) 1, t ^ α * (1 - t) ^ β = (jacobiBetaConst α β)⁻¹ := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral_rpow_one_sub_rpow hα hβ]

/-- Pochhammer ratio identity for shifting the first parameter of `jacobiBetaConst` by `m : ℕ`. -/
theorem jacobiBetaConst_div_add_nat {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (m : ℕ) :
    jacobiBetaConst α β / jacobiBetaConst (α + m) β =
      (ascPochhammer ℝ m).eval (α + 1) / (ascPochhammer ℝ m).eval (α + β + 2) := by
  rw [jacobiBetaConst_def, jacobiBetaConst_def,
    show α + (m : ℝ) + 1 = (α + 1) + (m : ℝ) by ring,
    gamma_add_nat_eq_ascPochhammer (by linarith) m,
    show α + (m : ℝ) + β + 2 = (α + β + 2) + (m : ℝ) by ring,
    gamma_add_nat_eq_ascPochhammer (by linarith) m]
  field_simp [(Real.Gamma_pos_of_pos (by linarith : 0 < α + 1)).ne',
    (Real.Gamma_pos_of_pos (by linarith : 0 < β + 1)).ne',
    (Real.Gamma_pos_of_pos (by linarith : 0 < α + β + 2)).ne',
    (ascPochhammer_pos m (α + β + 2) (by linarith)).ne']

/-- Probability normalization constant `2^(-(α + β + 1)) * jacobiBetaConst α β` on `[-1, 1]`. -/
noncomputable def jacobiWeightNormConst (α β : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(α + β + 1)) * jacobiBetaConst α β

/-- Definitional unfolding of `jacobiWeightNormConst`. -/
theorem jacobiWeightNormConst_def (α β : ℝ) :
    jacobiWeightNormConst α β = (2 : ℝ) ^ (-(α + β + 1)) * jacobiBetaConst α β := (rfl)

/-- Strict positivity of `jacobiWeightNormConst α β` for `-1 < α` and `-1 < β`. -/
theorem jacobiWeightNormConst_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    0 < jacobiWeightNormConst α β :=
  mul_pos (Real.rpow_pos_of_pos two_pos _) (jacobiBetaConst_pos hα hβ)

/-- Exact reciprocal relation `jacobiWeightNormConst α β * jacobiNormSq α β 0 = 1`. -/
theorem jacobiWeightNormConst_mul_jacobiNormSq_zero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    jacobiWeightNormConst α β * jacobiNormSq α β 0 = 1 := by
  rw [jacobiWeightNormConst_def, jacobiNormSq_zero_eq hα hβ, ProbabilityTheory.beta,
    jacobiBetaConst_def, show α + 1 + (β + 1) = α + β + 2 by ring, Real.rpow_neg two_pos.le]
  field_simp [(Real.rpow_pos_of_pos two_pos (α + β + 1)).ne',
    (Real.Gamma_pos_of_pos (by linarith : 0 < α + 1)).ne',
    (Real.Gamma_pos_of_pos (by linarith : 0 < β + 1)).ne',
    (Real.Gamma_pos_of_pos (by linarith : 0 < α + β + 2)).ne']

/-- Total integral of the Jacobi weight on `[-1, 1]`. -/
theorem intervalIntegral_jacobiWeight {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∫ t in (-1 : ℝ)..1, jacobiWeight α β t = (jacobiWeightNormConst α β)⁻¹ := by
  have h0 : jacobiNormSq α β 0 = ∫ t in (-1 : ℝ)..1, jacobiWeight α β t := by
    simp [jacobiNormSq_def, jacobiPoly_zero]
  rw [← h0]; exact eq_inv_of_mul_eq_one_right (jacobiWeightNormConst_mul_jacobiNormSq_zero hα hβ)

/-- Affine change of variables `u = 1 - 2 * t` between `[0, 1]` and `[-1, 1]`. -/
theorem intervalIntegral_comp_one_sub_two_mul_jacobiWeight {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) :
    jacobiBetaConst α β * ∫ t in (0 : ℝ)..1, g (1 - 2 * t) * t ^ α * (1 - t) ^ β =
      jacobiWeightNormConst α β * ∫ u in (-1 : ℝ)..1, g u * jacobiWeight α β u := by
  have hint_u : IntervalIntegrable (fun u ↦ g u * jacobiWeight α β u) volume (-1) 1 :=
    (intervalIntegrable_jacobiWeight_mul hα hβ hg).congr fun u _ ↦ by rw [jacobiWeight_def]; ring
  have hg_sub : ContinuousOn (fun t : ℝ ↦ g (1 - 2 * t)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact hg.comp (by fun_prop : Continuous fun t : ℝ ↦ 1 - 2 * t).continuousOn fun t ht ↦
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hint_t : IntervalIntegrable (fun t ↦ g (1 - 2 * t) * t ^ α * (1 - t) ^ β) volume 0 1 :=
    ((TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := α + 1) (b := β + 1)
      (by linarith) (by linarith)).mul_continuousOn hg_sub).congr fun t _ ↦ by
        simp only [add_sub_cancel_right]; ring
  have hhalf (a b : ℝ) (hab : a ≤ b) (ha0 : 0 ≤ a) (hb1 : b ≤ 1) :
      ∫ t in a..b, g (1 - 2 * t) * t ^ α * (1 - t) ^ β =
        (2 : ℝ) ^ (-(α + β + 1)) * ∫ u in (1 - 2 * b)..(1 - 2 * a), g u * jacobiWeight α β u := by
    have hsub := intervalIntegral.integral_comp_sub_mul
      (a := a) (b := b) (c := (2 : ℝ)) (f := fun u ↦ g u * jacobiWeight α β u) two_ne_zero 1
    rw [smul_eq_mul] at hsub
    have hcongr : ∫ t in a..b, g (1 - 2 * t) * jacobiWeight α β (1 - 2 * t) =
        (2 : ℝ) ^ (α + β) * ∫ t in a..b, g (1 - 2 * t) * t ^ α * (1 - t) ^ β := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hab] at ht
      rw [jacobiWeight_def, show 1 - (1 - 2 * t) = 2 * t by ring,
        show 1 + (1 - 2 * t) = 2 * (1 - t) by ring, Real.mul_rpow two_pos.le (by linarith [ht.1]),
        Real.mul_rpow two_pos.le (by linarith [ht.2]), Real.rpow_add two_pos]; ring
    have h2pow : (2 : ℝ) ^ (-(α + β + 1)) = ((2 : ℝ) ^ (α + β))⁻¹ * (2 : ℝ)⁻¹ := by
      rw [← Real.rpow_neg two_pos.le, ← Real.rpow_neg_one 2, ← Real.rpow_add two_pos]; congr 1; ring
    rw [hcongr] at hsub
    rw [h2pow, mul_assoc, ← hsub, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos two_pos (α + β)).ne']
  have hsub_uIcc {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (h1 : c ≤ a) (h2 : b ≤ d) :
      Set.uIcc a b ⊆ Set.uIcc c d := by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le hcd]; exact Set.Icc_subset_Icc h1 h2
  have ht1 := hint_t.mono_set (hsub_uIcc (a := 0) (b := 1 / 2) (by norm_num) zero_le_one le_rfl
    (by norm_num))
  have ht2 := hint_t.mono_set (hsub_uIcc (a := 1 / 2) (b := 1) (by norm_num) zero_le_one
    (by norm_num) le_rfl)
  have hu1 := hint_u.mono_set (hsub_uIcc (a := -1) (b := 0) (by norm_num) (by norm_num) le_rfl
    (by norm_num))
  have hu2 := hint_u.mono_set (hsub_uIcc (a := 0) (b := 1) zero_le_one (by norm_num)
    (by norm_num) le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals ht1 ht2,
    hhalf 0 (1 / 2) (by norm_num) le_rfl (by norm_num),
    hhalf (1 / 2) 1 (by norm_num) (by norm_num) le_rfl, ← mul_add]
  simp only [mul_zero, sub_zero, show (1 : ℝ) - 2 * (1 / 2) = 0 by ring,
    show (1 : ℝ) - 2 * 1 = -1 by ring]
  rw [add_comm (∫ u in (0 : ℝ)..1, _),
    intervalIntegral.integral_add_adjacent_intervals hu1 hu2, jacobiWeightNormConst_def]; ring

/-- Probability normalization constant `Γ(λ + 1) / (Γ(1 / 2) * Γ(λ + 1 / 2))` on `[-1, 1]`. -/
noncomputable def gegenbauerWeightConst (lam : ℝ) : ℝ :=
  Real.Gamma (lam + 1) / (Real.Gamma (1 / 2) * Real.Gamma (lam + 1 / 2))

/-- Definitional unfolding of `gegenbauerWeightConst`. -/
theorem gegenbauerWeightConst_def (lam : ℝ) :
    gegenbauerWeightConst lam =
      Real.Gamma (lam + 1) / (Real.Gamma (1 / 2) * Real.Gamma (lam + 1 / 2)) := (rfl)

/-- Strict positivity of `gegenbauerWeightConst lam` for `-1 / 2 < lam`. -/
theorem gegenbauerWeightConst_pos {lam : ℝ} (hlam : -1 / 2 < lam) : 0 < gegenbauerWeightConst lam :=
  div_pos (Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (Real.Gamma_pos_of_pos (by norm_num)) (Real.Gamma_pos_of_pos (by linarith)))

/-- Duplication identity `gegenbauerWeightConst lam = jacobiWeightNormConst (lam-1/2) (lam-1/2)`. -/
theorem gegenbauerWeightConst_eq_jacobiWeightNormConst {lam : ℝ} (hlam : -1 / 2 < lam) :
    gegenbauerWeightConst lam = jacobiWeightNormConst (lam - 1 / 2) (lam - 1 / 2) := by
  have hdup := Real.Gamma_mul_Gamma_add_half (lam + 1 / 2)
  rw [show lam + 1 / 2 + 1 / 2 = lam + 1 by ring, show 2 * (lam + 1 / 2) = 2 * lam + 1 by ring,
    show 1 - (2 * lam + 1) = -(2 * lam) by ring, ← Real.Gamma_one_half_eq] at hdup
  rw [gegenbauerWeightConst_def, jacobiWeightNormConst_def, jacobiBetaConst_def,
    show -((lam - 1 / 2) + (lam - 1 / 2) + 1) = -(2 * lam) by ring,
    show (lam - 1 / 2) + (lam - 1 / 2) + 2 = 2 * lam + 1 by ring,
    show lam - 1 / 2 + 1 = lam + 1 / 2 by ring]
  have hΓhalf := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne'
  have hΓlam := (Real.Gamma_pos_of_pos (by linarith : 0 < lam + 1 / 2)).ne'
  rw [div_eq_iff (mul_ne_zero hΓhalf hΓlam)]; symm
  have h1 : (2 : ℝ) ^ (-(2 * lam)) *
        (Real.Gamma (2 * lam + 1) / (Real.Gamma (lam + 1 / 2) * Real.Gamma (lam + 1 / 2))) *
        (Real.Gamma (1 / 2) * Real.Gamma (lam + 1 / 2)) =
      (Real.Gamma (2 * lam + 1) * (2 : ℝ) ^ (-(2 * lam)) * Real.Gamma (1 / 2)) /
        Real.Gamma (lam + 1 / 2) := by field_simp [hΓlam]
  rw [h1, ← hdup, mul_div_cancel_left₀ _ hΓlam]

/-- Total integral of the ultraspherical weight `(1 - t^2)^(lam - 1/2)` on `[-1, 1]`. -/
theorem intervalIntegral_one_sub_sq_rpow {lam : ℝ} (hlam : -1 / 2 < lam) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (lam - 1 / 2) = (gegenbauerWeightConst lam)⁻¹ := by
  rw [gegenbauerWeightConst_eq_jacobiWeightNormConst hlam,
    ← intervalIntegral_jacobiWeight (by linarith) (by linarith)]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
  rw [jacobiWeight_def, show 1 - t ^ 2 = (1 - t) * (1 + t) by ring,
    Real.mul_rpow (sub_nonneg.mpr ht.2) (by linarith [ht.1])]

/-- Polar weight integral `∫ θ in 0..π, (sin θ)^(2 * lam) = (gegenbauerWeightConst lam)⁻¹`. -/
theorem intervalIntegral_sin_rpow {lam : ℝ} (hlam : -1 / 2 < lam) :
    ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (2 * lam) = (gegenbauerWeightConst lam)⁻¹ := by
  rw [← intervalIntegral_one_sub_sq_rpow hlam]
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (a := (0 : ℝ)) (b := Real.pi) (f := Real.cos) (f' := fun θ ↦ -Real.sin θ)
    (g := fun t ↦ (1 - t ^ 2) ^ (lam - 1 / 2)) Real.continuous_cos.continuousOn
    (fun θ _ ↦ Real.hasDerivAt_cos θ) (fun θ hθ ↦ by
      rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hθ
      exact neg_nonpos.mpr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le)
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1 : ℝ) 1] at hsub
  dsimp only [Function.comp_apply] at hsub
  have hneg : ∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos θ ^ 2) ^ (lam - 1 / 2) * (-Real.sin θ) =
      -(∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos θ ^ 2) ^ (lam - 1 / 2) * Real.sin θ) := by
    rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hneg] at hsub; rw [← neg_inj.mp hsub]; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [show ∀ᵐ θ ∂volume, θ ≠ Real.pi by rw [ae_iff]; simp] with θ hθpi hθ
  rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (lt_of_le_of_ne hθ.2 hθpi)
  symm; rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
    ← Real.rpow_natCast (Real.sin θ) 2, ← Real.rpow_mul hsin.le,
    show (2 : ℕ) * (lam - 1 / 2) = 2 * lam - 1 by push_cast; ring]
  conv_lhs => rhs; rw [← Real.rpow_one (Real.sin θ)]
  rw [← Real.rpow_add hsin, sub_add_cancel]

/-- Probability-normalized squared $L^2$ norm of `jacobiPoly ℝ α β n`. -/
noncomputable def normalizedJacobiNormSq (α β : ℝ) (n : ℕ) : ℝ :=
  jacobiWeightNormConst α β * jacobiNormSq α β n

/-- Definitional unfolding of `normalizedJacobiNormSq`. -/
theorem normalizedJacobiNormSq_def (α β : ℝ) (n : ℕ) :
    normalizedJacobiNormSq α β n = jacobiWeightNormConst α β * jacobiNormSq α β n := (rfl)

/-- Degree-zero specialization `normalizedJacobiNormSq α β 0 = 1` for `-1 < α` and `-1 < β`. -/
@[simp] theorem normalizedJacobiNormSq_zero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    normalizedJacobiNormSq α β 0 = 1 := jacobiWeightNormConst_mul_jacobiNormSq_zero hα hβ

/-- Strict positivity of `normalizedJacobiNormSq α β n` for `-1 < α` and `-1 < β`. -/
theorem normalizedJacobiNormSq_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    0 < normalizedJacobiNormSq α β n :=
  mul_pos (jacobiWeightNormConst_pos hα hβ) (jacobiNormSq_pos hα hβ n)

/-- Nonvanishing of `normalizedJacobiNormSq α β n` for `-1 < α` and `-1 < β`. -/
theorem normalizedJacobiNormSq_ne_zero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    normalizedJacobiNormSq α β n ≠ 0 := (normalizedJacobiNormSq_pos hα hβ n).ne'

/-- Closed-form Pochhammer formula for `normalizedJacobiNormSq α β n`. -/
theorem normalizedJacobiNormSq_eq_pochhammer {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    (hn : n ≠ 0 ∨ α + β + 1 ≠ 0) :
    normalizedJacobiNormSq α β n =
      (ascPochhammer ℝ n).eval (α + 1) * (ascPochhammer ℝ n).eval (β + 1) *
          (α + β + (n : ℝ) + 1) /
        ((n ! : ℝ) * (ascPochhammer ℝ n).eval (α + β + 2) * (α + β + 2 * (n : ℝ) + 1)) := by
  have habn : α + β + (n : ℝ) + 1 ≠ 0 := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simpa using hn.resolve_left (not_not.mpr rfl)
    · linarith [show (1 : ℝ) ≤ n by exact_mod_cast Nat.pos_of_ne_zero hn0]
  have hab2n : α + β + 2 * (n : ℝ) + 1 ≠ 0 := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simpa using habn
    · linarith [show (1 : ℝ) ≤ n by exact_mod_cast Nat.pos_of_ne_zero hn0]
  set Pa := (ascPochhammer ℝ n).eval (α + 1); set Pb := (ascPochhammer ℝ n).eval (β + 1)
  set Pab := (ascPochhammer ℝ n).eval (α + β + 2)
  have hΓa : Real.Gamma ((n : ℝ) + α + 1) = Pa * Real.Gamma (α + 1) := by
    rw [show (n : ℝ) + α + 1 = (α + 1) + (n : ℝ) by ring]
    exact gamma_add_nat_eq_ascPochhammer (by linarith) n
  have hΓb : Real.Gamma ((n : ℝ) + β + 1) = Pb * Real.Gamma (β + 1) := by
    rw [show (n : ℝ) + β + 1 = (β + 1) + (n : ℝ) by ring]
    exact gamma_add_nat_eq_ascPochhammer (by linarith) n
  have hΓab_step : (α + β + (n : ℝ) + 1) * Real.Gamma ((n : ℝ) + α + β + 1) =
      Pab * Real.Gamma (α + β + 2) := by
    rw [show (n : ℝ) + α + β + 1 = α + β + (n : ℝ) + 1 by ring,
      ← Real.Gamma_add_one habn, show α + β + (n : ℝ) + 1 + 1 = (α + β + 2) + (n : ℝ) by ring]
    exact gamma_add_nat_eq_ascPochhammer (by linarith) n
  have hΓab_ne : Real.Gamma ((n : ℝ) + α + β + 1) ≠ 0 := fun h0 ↦ by
    have hp := mul_pos (ascPochhammer_pos n (α + β + 2) (by linarith))
      (Real.Gamma_pos_of_pos (by linarith : 0 < α + β + 2))
    rw [← hΓab_step, h0, mul_zero] at hp; exact lt_irrefl 0 hp
  rw [normalizedJacobiNormSq_def, jacobiWeightNormConst_def, jacobiBetaConst_def,
    jacobiNormSq_eq hα hβ n hn, hΓa, hΓb, Real.rpow_neg two_pos.le,
    show 2 * (n : ℝ) + α + β + 1 = α + β + 2 * (n : ℝ) + 1 by ring]
  have hp2 : Pab ≠ 0 := (ascPochhammer_pos n (α + β + 2) (by linarith)).ne'
  have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero hnf hp2) hab2n)]
  have hsimp : ((2 : ℝ) ^ (α + β + 1))⁻¹ *
        (Real.Gamma (α + β + 2) / (Real.Gamma (α + 1) * Real.Gamma (β + 1))) *
        ((2 : ℝ) ^ (α + β + 1) / (α + β + 2 * (n : ℝ) + 1) *
          (Pa * Real.Gamma (α + 1) * (Pb * Real.Gamma (β + 1)) /
            (Real.Gamma ((n : ℝ) + α + β + 1) * (n ! : ℝ)))) *
        ((n ! : ℝ) * Pab * (α + β + 2 * (n : ℝ) + 1)) =
      Pa * Pb * (Pab * Real.Gamma (α + β + 2)) / Real.Gamma ((n : ℝ) + α + β + 1) := by
    field_simp [(Real.rpow_pos_of_pos two_pos (α + β + 1)).ne',
      (Real.Gamma_pos_of_pos (by linarith : 0 < α + 1)).ne',
      (Real.Gamma_pos_of_pos (by linarith : 0 < β + 1)).ne', hΓab_ne, hnf, hab2n]
  rw [hsimp, ← hΓab_step]; field_simp [hΓab_ne]

/-- Probability-normalized orthogonality on `[0, 1]` for shifted Jacobi evaluations. -/
theorem jacobiBetaConst_mul_integral_jacobiPoly_one_sub_two_mul {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) (m n : ℕ) :
    jacobiBetaConst α β * ∫ t in (0 : ℝ)..1,
        (jacobiPoly ℝ α β m).eval (1 - 2 * t) * (jacobiPoly ℝ α β n).eval (1 - 2 * t) *
          t ^ α * (1 - t) ^ β =
      if m = n then normalizedJacobiNormSq α β n else 0 := by
  have hchg := intervalIntegral_comp_one_sub_two_mul_jacobiWeight hα hβ
    (g := fun u ↦ (jacobiPoly ℝ α β m).eval u * (jacobiPoly ℝ α β n).eval u) (by fun_prop)
  simp only [mul_assoc] at hchg ⊢; rw [hchg]
  split_ifs with hmn
  · subst hmn; rw [normalizedJacobiNormSq_def, jacobiNormSq_def]; congr 1
    exact intervalIntegral.integral_congr fun u _ ↦ by ring
  · have horth := integral_jacobiPoly_mul_eq_zero hα hβ hmn
    have hzero : ∫ u in (-1 : ℝ)..1,
        (jacobiPoly ℝ α β m).eval u * ((jacobiPoly ℝ α β n).eval u * jacobiWeight α β u) = 0 := by
      rw [← horth]; exact intervalIntegral.integral_congr fun u _ ↦ by rw [jacobiWeight_def]; ring
    rw [hzero, mul_zero]

end WeightConstants

section ZonalGegenbauer

/-- Zonal ultraspherical polynomial $Z_n^b(X)$, unifying $b > 0$ Gegenbauer and $b = 0$ Chebyshev
reproducing factors. -/
noncomputable def zonalGegenbauerPoly (b : ℝ) (n : ℕ) : ℝ[X] :=
  if n = 0 then 1
  else C ((jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) n).eval 1 /
      normalizedJacobiNormSq (b - 1 / 2) (b - 1 / 2) n) * jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) n

/-- Definitional unfolding of `zonalGegenbauerPoly`. -/
theorem zonalGegenbauerPoly_def (b : ℝ) (n : ℕ) :
    zonalGegenbauerPoly b n = if n = 0 then 1
      else C ((jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) n).eval 1 /
          normalizedJacobiNormSq (b - 1 / 2) (b - 1 / 2) n) *
        jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) n := (rfl)

/-- Degree-zero specialization `zonalGegenbauerPoly b 0 = 1`. -/
@[simp] theorem zonalGegenbauerPoly_zero (b : ℝ) : zonalGegenbauerPoly b 0 = 1 := by
  rw [zonalGegenbauerPoly_def]; simp

/-- Unified Jacobi-quotient expression for `zonalGegenbauerPoly b n` when `-1 / 2 < b`. -/
theorem zonalGegenbauerPoly_eq_jacobi_div {b : ℝ} (hb : -1 / 2 < b) (n : ℕ) :
    zonalGegenbauerPoly b n =
      C ((jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) n).eval 1 /
          normalizedJacobiNormSq (b - 1 / 2) (b - 1 / 2) n) *
        jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) n := by
  rw [zonalGegenbauerPoly_def]; split_ifs with hn
  · subst hn; rw [jacobiPoly_zero, eval_one,
      normalizedJacobiNormSq_zero (by linarith) (by linarith), div_one, map_one, mul_one]
  · rfl

/-- For `0 < b`, `zonalGegenbauerPoly b n = C ((n + b) / b) * gegenbauerPoly ℝ b n`. -/
theorem zonalGegenbauerPoly_eq_gegenbauerPoly {b : ℝ} (hb : 0 < b) (n : ℕ) :
    zonalGegenbauerPoly b n = C (((n : ℝ) + b) / b) * gegenbauerPoly ℝ b n := by
  rw [zonalGegenbauerPoly_eq_jacobi_div (by linarith) n, gegenbauerPoly_eq_C_mul_jacobiPoly hb n,
    ← mul_assoc, ← C_mul]; congr 1; congr 1
  have hα : -1 < b - 1 / 2 := by linarith
  rw [eval_one_jacobiPoly, normalizedJacobiNormSq_eq_pochhammer hα hα n (Or.inr (by linarith)),
    show (n : ℝ) + b - 1 / 2 = b - 1 / 2 + (n : ℝ) by ring]
  have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hc1 : Ring.choose (b - 1 / 2 + (n : ℝ)) n =
      (ascPochhammer ℝ n).eval (b + 1 / 2) / (n ! : ℝ) := by
    rw [eq_div_iff hnf, mul_comm, show b - 1 / 2 + (n : ℝ) = (n : ℝ) + (b + 1 / 2) - 1 by ring]
    exact factorial_mul_choose_add_sub_one (b + 1 / 2) n
  have hc2 : Ring.choose ((n : ℝ) + 2 * b - 1) n =
      (ascPochhammer ℝ n).eval (2 * b) / (n ! : ℝ) := by
    rw [eq_div_iff hnf, mul_comm]; exact factorial_mul_choose_add_sub_one (2 * b) n
  have hshift : (ascPochhammer ℝ n).eval (2 * b + 1) =
      (ascPochhammer ℝ n).eval (2 * b) * (2 * b + (n : ℝ)) / (2 * b) := by
    rw [eq_div_iff (by positivity : 2 * b ≠ 0), mul_comm]
    exact eval_ascPochhammer_succ_shift (2 * b) n
  rw [hc1, hc2, show b - 1 / 2 + 1 = b + 1 / 2 by ring,
    show (b - 1 / 2) + (b - 1 / 2) + (n : ℝ) + 1 = 2 * b + (n : ℝ) by ring,
    show (b - 1 / 2) + (b - 1 / 2) + 2 = 2 * b + 1 by ring,
    show (b - 1 / 2) + (b - 1 / 2) + 2 * (n : ℝ) + 1 = 2 * ((n : ℝ) + b) by ring, hshift]
  field_simp [hb.ne', hnf, (ascPochhammer_pos n (b + 1 / 2) (by linarith)).ne',
    (ascPochhammer_pos n (2 * b) (by positivity)).ne',
    (by positivity : (n : ℝ) + b ≠ 0), (by positivity : 2 * b + (n : ℝ) ≠ 0)]

/-- At `b = 0` and positive degree `n + 1`, `zonalGegenbauerPoly 0 (n + 1) = 2 * T_{n + 1}`. -/
theorem zonalGegenbauerPoly_zero_param_succ (n : ℕ) :
    zonalGegenbauerPoly 0 (n + 1) = C 2 * Polynomial.Chebyshev.T ℝ (n + 1) := by
  set m := n + 1; set T := Polynomial.Chebyshev.T ℝ m
  have hm0 : m ≠ 0 := Nat.succ_ne_zero n
  have hreg : ∀ k < m, (k : ℝ) + (m : ℝ) + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) + 1 ≠ 0 := fun k _ ↦ by
    linarith [show (1 : ℝ) ≤ m by exact_mod_cast Nat.succ_pos n, Nat.cast_nonneg (α := ℝ) k]
  have hode_sp := sphericalGegenbauerPoly_ode ℝ (D := 2) le_rfl m
  rw [sphericalGegenbauerPoly_two_dim_eq_chebyshevT] at hode_sp
  have hode_T : (1 - X ^ 2) * T.derivative.derivative +
      (C ((-1 / 2 : ℝ) - (-1 / 2 : ℝ)) - C ((-1 / 2 : ℝ) + (-1 / 2 : ℝ) + 2) * X) * T.derivative +
      C ((m : ℝ) * ((m : ℝ) + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) + 1)) * T = 0 := by
    rw [sub_self, map_zero, zero_sub,
      show (-1 / 2 : ℝ) + (-1 / 2 : ℝ) + 2 = ((2 : ℕ) : ℝ) - 1 by norm_num,
      show (m : ℝ) + (-1 / 2 : ℝ) + (-1 / 2 : ℝ) + 1 = (m : ℝ) + ((2 : ℕ) : ℝ) - 2 by
        push_cast; ring]; dsimp only [T]
    linear_combination (norm := ring_nf) hode_sp
  have hdeg_T : T.natDegree ≤ m := by
    dsimp only [T]; rw [← sphericalGegenbauerPoly_two_dim_eq_chebyshevT]
    exact natDegree_sphericalGegenbauerPoly_le ℝ 2 m
  have huniq := eq_C_mul_jacobiPoly_of_ode (K := ℝ) (-1 / 2) (-1 / 2) m hreg hdeg_T hode_T
  have hev1 : T.eval 1 = 1 := by
    dsimp only [T]; rw [← sphericalGegenbauerPoly_two_dim_eq_chebyshevT]
    exact eval_one_sphericalGegenbauerPoly ℝ (D := 2) le_rfl m
  have hev_eq := congrArg (eval (1 : ℝ)) huniq; simp only [hev1, eval_mul, eval_C] at hev_eq
  set c := T.coeff m / (jacobiPoly ℝ (-1 / 2) (-1 / 2) m).coeff m
  set J1 := (jacobiPoly ℝ (-1 / 2) (-1 / 2) m).eval 1
  have hnf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hJ1_eq : J1 = (ascPochhammer ℝ m).eval (1 / 2) / (m ! : ℝ) := by
    dsimp only [J1]; rw [eval_one_jacobiPoly, eq_div_iff hnf, mul_comm,
      show (-1 / 2 : ℝ) + (m : ℝ) = (m : ℝ) + (1 / 2) - 1 by ring]
    exact factorial_mul_choose_add_sub_one (1 / 2) m
  have hJ1_ne : J1 ≠ 0 := by
    rw [hJ1_eq]; exact div_ne_zero (ascPochhammer_pos m (1 / 2) (by norm_num)).ne' hnf
  have hjac_T : jacobiPoly ℝ (-1 / 2) (-1 / 2) m = C J1 * T := by
    rw [show C J1 * T = C (J1 * c) * jacobiPoly ℝ (-1 / 2) (-1 / 2) m by
      rw [huniq, ← mul_assoc, ← C_mul], mul_comm J1 c, ← hev_eq, map_one, one_mul]
  have hp1 : ∀ k : ℕ, (ascPochhammer ℝ k).eval 1 = (k ! : ℝ) := fun k ↦ by
    induction k with
    | zero => simp
    | succ j ih =>
      rw [ascPochhammer_succ_right, Nat.factorial_succ, eval_mul, eval_add, eval_X, eval_natCast,
        ih]; push_cast; ring
  have hnorm : normalizedJacobiNormSq (-1 / 2) (-1 / 2) m = J1 ^ 2 / 2 := by
    rw [normalizedJacobiNormSq_eq_pochhammer (by norm_num) (by norm_num) m (Or.inl hm0),
      show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
      show (-1 / 2 : ℝ) + (-1 / 2 : ℝ) + (m : ℝ) + 1 = (m : ℝ) by ring,
      show (-1 / 2 : ℝ) + (-1 / 2 : ℝ) + 2 = 1 by norm_num,
      show (-1 / 2 : ℝ) + (-1 / 2 : ℝ) + 2 * (m : ℝ) + 1 = 2 * (m : ℝ) by ring, hp1 m, hJ1_eq]
    field_simp [hnf, (Nat.cast_ne_zero.mpr hm0 : (m : ℝ) ≠ 0)]
  rw [zonalGegenbauerPoly_eq_jacobi_div (by norm_num) m, show (0 : ℝ) - 1 / 2 = -1 / 2 by ring]
  change C (J1 / normalizedJacobiNormSq (-1 / 2) (-1 / 2) m) *
      jacobiPoly ℝ (-1 / 2) (-1 / 2) m = C 2 * T
  rw [hnorm, hjac_T, ← mul_assoc, ← C_mul]; congr 1; congr 1; field_simp [hJ1_ne]

/-- Reflection parity `(zonalGegenbauerPoly b n).comp (-X) = (-1)^n • zonalGegenbauerPoly b n`. -/
theorem zonalGegenbauerPoly_comp_neg_X {b : ℝ} (hb : -1 / 2 < b) (n : ℕ) :
    (zonalGegenbauerPoly b n).comp (-X) = (-1 : ℝ) ^ n • zonalGegenbauerPoly b n := by
  rw [zonalGegenbauerPoly_eq_jacobi_div hb n, mul_comp, C_comp, jacobiPoly_comp_neg_X,
    smul_eq_C_mul, mul_left_comm]

/-- Degree bound `(zonalGegenbauerPoly b n).natDegree ≤ n`. -/
theorem natDegree_zonalGegenbauerPoly_le (b : ℝ) (n : ℕ) :
    (zonalGegenbauerPoly b n).natDegree ≤ n := by
  rw [zonalGegenbauerPoly_def]; split_ifs with hn
  · simp [hn]
  · exact (natDegree_C_mul_le _ _).trans (natDegree_jacobiPoly_le ℝ (b - 1 / 2) (b - 1 / 2) n)

private lemma integral_zonalWeight_eq_jacobiWeight {b : ℝ} (f : ℝ → ℝ) :
    ∫ t in (-1 : ℝ)..1, f t * (1 - t ^ 2) ^ (b - 1 / 2) =
      ∫ t in (-1 : ℝ)..1, jacobiWeight (b - 1 / 2) (b - 1 / 2) t * f t := by
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
  rw [jacobiWeight_def, show 1 - t ^ 2 = (1 - t) * (1 + t) by ring,
    Real.mul_rpow (sub_nonneg.mpr ht.2) (by linarith [ht.1]), mul_comm]

/-- Orthogonality of `zonalGegenbauerPoly b n` to every polynomial `p` of degree `< n`. -/
theorem gegenbauerWeightConst_mul_integral_poly_mul_zonalGegenbauerPoly {b : ℝ} (hb : -1 / 2 < b)
    (n : ℕ) {p : ℝ[X]} (hp : p.natDegree < n) :
    gegenbauerWeightConst b *
        ∫ t in (-1 : ℝ)..1, p.eval t * (zonalGegenbauerPoly b n).eval t *
          (1 - t ^ 2) ^ (b - 1 / 2) = 0 := by
  have hdeg := lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hp)
  rw [zonalGegenbauerPoly_eq_jacobi_div hb n]
  set J := jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) n
  set c := J.eval 1 / normalizedJacobiNormSq (b - 1 / 2) (b - 1 / 2) n
  have hcongr : ∫ t in (-1 : ℝ)..1, p.eval t * (C c * J).eval t * (1 - t ^ 2) ^ (b - 1 / 2) =
      c * ∫ t in (-1 : ℝ)..1, (1 - t) ^ (b - 1 / 2) * (1 + t) ^ (b - 1 / 2) * p.eval t *
        J.eval t := by
    rw [integral_zonalWeight_eq_jacobiWeight, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [eval_mul, eval_C, jacobiWeight_def]; ring
  rw [hcongr, integral_jacobiWeight_mul_poly_eq_zero (by linarith) (by linarith) n hdeg,
    mul_zero, mul_zero]

/-- Reproducing-at-`1` identity for `zonalGegenbauerPoly b` on polynomials of degree `≤ n`. -/
theorem sum_gegenbauerWeightConst_mul_integral_zonalGegenbauerPoly {b : ℝ} (hb : -1 / 2 < b)
    (n : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    ∑ m ∈ Finset.range (n + 1), gegenbauerWeightConst b *
        ∫ t in (-1 : ℝ)..1, p.eval t * (zonalGegenbauerPoly b m).eval t *
          (1 - t ^ 2) ^ (b - 1 / 2) = p.eval 1 := by
  have hα : -1 < b - 1 / 2 := by linarith
  have hdeg := lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp))
  have hexp := congrArg (eval (1 : ℝ)) (poly_eq_sum_jacobiPoly hα hα (n + 1) hdeg)
  rw [← coe_evalRingHom, map_sum] at hexp; simp only [coe_evalRingHom] at hexp
  rw [← Fin.sum_univ_eq_sum_range, hexp]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [eval_mul, eval_C, gegenbauerWeightConst_eq_jacobiWeightNormConst hb,
    zonalGegenbauerPoly_eq_jacobi_div hb m]
  set J := jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) m
  set c := J.eval 1 / normalizedJacobiNormSq (b - 1 / 2) (b - 1 / 2) m
  have hint : ∫ t in (-1 : ℝ)..1, p.eval t * (C c * J).eval t * (1 - t ^ 2) ^ (b - 1 / 2) =
      c * ∫ x in (-1 : ℝ)..1, jacobiWeight (b - 1 / 2) (b - 1 / 2) x * p.eval x * J.eval x := by
    rw [integral_zonalWeight_eq_jacobiWeight, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_; simp only [eval_mul, eval_C]; ring
  rw [hint]; dsimp only [c]; rw [normalizedJacobiNormSq_def]
  set Cw := jacobiWeightNormConst (b - 1 / 2) (b - 1 / 2)
  have hCw : Cw ≠ 0 := (jacobiWeightNormConst_pos hα hα).ne'
  field_simp [hCw, jacobiNormSq_ne_zero hα hα m]

end ZonalGegenbauer

section DoubleIntegralIdentity

private lemma zonalGegenbauerPoly_one_eq_gegenbauer {ν : ℝ} (hν : 0 ≤ ν) :
    zonalGegenbauerPoly ν 1 = gegenbauerPoly ℝ (ν + 1) 1 := by
  rcases eq_or_lt_of_le hν with rfl | hν_pos
  · rw [zonalGegenbauerPoly_zero_param_succ 0, zero_add]
    simp [Polynomial.Chebyshev.T_one, gegenbauerPoly_one]
  · rw [zonalGegenbauerPoly_eq_gegenbauerPoly hν_pos 1, gegenbauerPoly_one, gegenbauerPoly_one,
      ← mul_assoc, ← C_mul]; congr 1; congr 1; field_simp [hν_pos.ne']; ring

private lemma gegenbauerPoly_sub_add_two_pos (m : ℕ) :
    ∀ {ν : ℝ}, 0 < ν → gegenbauerPoly ℝ (ν + 1) (m + 2) - gegenbauerPoly ℝ (ν + 1) m =
      C (((m : ℝ) + 2 + ν) / ν) * gegenbauerPoly ℝ ν (m + 2) := by
  induction m with
  | zero =>
    intro ν hν; refine Polynomial.funext fun x ↦ ?_
    simp only [gegenbauerPoly_add_two, gegenbauerPoly_one, gegenbauerPoly_zero,
      Nat.cast_zero, zero_add, eval_sub, eval_mul, eval_C, eval_X, eval_one]
    field_simp [hν.ne']; ring
  | succ k ih =>
    intro ν hν; have hν1 : 0 < ν + 1 := by linarith
    have hderiv : (gegenbauerPoly ℝ (ν + 1) ((k + 2) + 1) - gegenbauerPoly ℝ (ν + 1) (k + 1) -
        C (((k + 1 : ℕ) + 2 + ν) / ν) * gegenbauerPoly ℝ ν ((k + 2) + 1)).derivative = 0 := by
      rw [derivative_sub, derivative_sub, derivative_C_mul, derivative_gegenbauerPoly,
        derivative_gegenbauerPoly, derivative_gegenbauerPoly, ← mul_sub, ih hν1,
        ← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul]
      have hc : (2 * (ν + 1)) * (((k : ℝ) + 2 + (ν + 1)) / (ν + 1)) =
          (((k + 1 : ℕ) + 2 + ν) / ν) * (2 * ν) := by
        push_cast; field_simp [hν.ne', hν1.ne']; ring
      rw [hc, sub_self]
    have heval1 : (gegenbauerPoly ℝ (ν + 1) (k + 3) - gegenbauerPoly ℝ (ν + 1) (k + 1) -
        C (((k + 1 : ℕ) + 2 + ν) / ν) * gegenbauerPoly ℝ ν (k + 3)).eval 1 = 0 := by
      rw [eval_sub, eval_sub, eval_mul, eval_C, eval_one_gegenbauerPoly_eq_gamma hν1 (k + 3),
        eval_one_gegenbauerPoly_eq_gamma hν1 (k + 1), eval_one_gegenbauerPoly_eq_gamma hν (k + 3)]
      have hG1 : Real.Gamma (((k + 3 : ℕ) : ℝ) + 2 * (ν + 1)) =
          ((k : ℝ) + 2 * ν + 4) * ((k : ℝ) + 2 * ν + 3) * Real.Gamma ((k : ℝ) + 2 * ν + 3) := by
        rw [show ((k + 3 : ℕ) : ℝ) + 2 * (ν + 1) = ((k : ℝ) + 2 * ν + 4) + 1 by push_cast; ring,
          Real.Gamma_add_one (by positivity),
          show (k : ℝ) + 2 * ν + 4 = ((k : ℝ) + 2 * ν + 3) + 1 by ring,
          Real.Gamma_add_one (by positivity)]; ring
      have hGden : Real.Gamma (2 * (ν + 1)) = (2 * ν + 1) * (2 * ν) * Real.Gamma (2 * ν) := by
        rw [show 2 * (ν + 1) = (2 * ν + 1) + 1 by ring, Real.Gamma_add_one (by positivity),
          show 2 * ν + 1 = (2 * ν) + 1 by ring, Real.Gamma_add_one (by positivity)]; ring
      have hfac : ((k + 3)! : ℝ) = ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k + 1)! : ℝ) := by
        rw [show k + 3 = (k + 2) + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring
      rw [hG1, show ((k + 1 : ℕ) : ℝ) + 2 * (ν + 1) = (k : ℝ) + 2 * ν + 3 by push_cast; ring,
        show ((k + 3 : ℕ) : ℝ) + 2 * ν = (k : ℝ) + 2 * ν + 3 by push_cast; ring, hGden, hfac]
      push_cast; field_simp [hν.ne', Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero,
        (by positivity : (k : ℝ) + 2 ≠ 0), (by positivity : (k : ℝ) + 3 ≠ 0),
        (by positivity : 2 * ν + 1 ≠ 0), (Real.Gamma_pos_of_pos (by positivity)).ne']; ring
    have hconst := eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp hderiv)
    have hc0 := congrArg (eval (1 : ℝ)) hconst
    rw [show (k + 2) + 1 = k + 3 from rfl] at hc0 hconst
    rw [heval1, eval_C] at hc0; rwa [← hc0, map_zero, sub_eq_zero] at hconst

private lemma zonalGegenbauerPoly_add_two_eq_gegenbauer {ν : ℝ} (hν : 0 ≤ ν) (m : ℕ) :
    zonalGegenbauerPoly ν (m + 2) =
      gegenbauerPoly ℝ (ν + 1) (m + 2) - gegenbauerPoly ℝ (ν + 1) m := by
  rcases eq_or_lt_of_le hν with rfl | hν_pos
  · rw [zero_add, zonalGegenbauerPoly_zero_param_succ (m + 1)]; symm
    have hT2 : Polynomial.Chebyshev.T ℝ 2 = 2 * X * X - 1 := by
      simpa [Polynomial.Chebyshev.T_one, Polynomial.Chebyshev.T_zero] using
        Polynomial.Chebyshev.T_add_two ℝ 0
    induction m using Nat.strongRecOn with
    | ind m ih =>
      match m with
      | 0 =>
        refine Polynomial.funext fun x ↦ ?_
        change (gegenbauerPoly ℝ 1 2 - gegenbauerPoly ℝ 1 0).eval x =
          (C 2 * Polynomial.Chebyshev.T ℝ 2).eval x
        rw [hT2, gegenbauerPoly_add_two, gegenbauerPoly_one, gegenbauerPoly_zero]
        simp only [Nat.cast_zero, zero_add, eval_sub, eval_mul, eval_C, eval_X, eval_one,
          eval_ofNat]; norm_num; ring
      | 1 =>
        refine Polynomial.funext fun x ↦ ?_
        have hT3 : Polynomial.Chebyshev.T ℝ 3 = 2 * X * (2 * X * X - 1) - X := by
          simpa [hT2, Polynomial.Chebyshev.T_one] using Polynomial.Chebyshev.T_add_two ℝ 1
        change (gegenbauerPoly ℝ 1 (1 + 2) - gegenbauerPoly ℝ 1 1).eval x =
          (C 2 * Polynomial.Chebyshev.T ℝ 3).eval x
        rw [hT3, gegenbauerPoly_add_two, gegenbauerPoly_add_two, gegenbauerPoly_one,
          gegenbauerPoly_zero]
        simp only [Nat.cast_zero, Nat.cast_one, zero_add, eval_sub, eval_mul, eval_C, eval_X,
          eval_one, eval_ofNat]; norm_num; ring
      | k + 2 =>
        have hk (n : ℕ) : 2 * ((n : ℝ) + 1 + 1) / ((n : ℝ) + 2) = 2 ∧
            ((n : ℝ) + 2 * 1) / ((n : ℝ) + 2) = 1 := by
          have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
          exact ⟨by rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring, mul_div_cancel_right₀ 2 hn2],
            by rw [mul_one, div_self hn2]⟩
        have hg1 := gegenbauerPoly_add_two (K := ℝ) 1 (k + 2)
        have hg2 := gegenbauerPoly_add_two (K := ℝ) 1 k
        rw [(hk (k + 2)).1, (hk (k + 2)).2, map_one, one_mul] at hg1
        rw [(hk k).1, (hk k).2, map_one, one_mul] at hg2
        have hT : Polynomial.Chebyshev.T ℝ ((k + 2 + 1 : ℕ) + 1) =
            2 * X * Polynomial.Chebyshev.T ℝ ((k + 1 + 1 : ℕ) + 1) -
              Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) + 1) := by
          simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
            Polynomial.Chebyshev.T_add_two ℝ ((k : ℤ) + 2)
        rw [hT, show (2 : ℝ[X]) = C 2 from rfl]
        linear_combination (norm := ring_nf)
          hg1 - hg2 + C 2 * X * ih (k + 1) (by omega) - ih k (by omega)
  · rw [zonalGegenbauerPoly_eq_gegenbauerPoly hν_pos (m + 2),
      gegenbauerPoly_sub_add_two_pos m hν_pos, Nat.cast_add, Nat.cast_ofNat]

private lemma abs_zonalGegenbauerPoly_eval_le {ν : ℝ} (hν : 0 ≤ ν) (m : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(zonalGegenbauerPoly ν m).eval x| ≤ 2 * (gegenbauerPoly ℝ (ν + 1) m).eval 1 := by
  have hν1 : 0 < ν + 1 := by linarith
  have hstep (j : ℕ) : (gegenbauerPoly ℝ (ν + 1) j).eval 1 ≤
      (gegenbauerPoly ℝ (ν + 1) (j + 1)).eval 1 := by
    rw [eval_one_gegenbauerPoly_eq_gamma hν1 j, eval_one_gegenbauerPoly_eq_gamma hν1 (j + 1),
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      show (j : ℝ) + 1 + 2 * (ν + 1) = ((j : ℝ) + 2 * (ν + 1)) + 1 by ring,
      Real.Gamma_add_one (by positivity)]
    set q := Real.Gamma ((j : ℝ) + 2 * (ν + 1)) / ((j ! : ℝ) * Real.Gamma (2 * (ν + 1)))
    have hpos : 0 < q := div_pos (Real.Gamma_pos_of_pos (by positivity))
      (mul_pos (Nat.cast_pos.mpr j.factorial_pos) (Real.Gamma_pos_of_pos (by positivity)))
    have hge1 : 1 ≤ ((j : ℝ) + 2 * (ν + 1)) / ((j : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc
      q = 1 * q := (one_mul q).symm
      _ ≤ (((j : ℝ) + 2 * (ν + 1)) / ((j : ℝ) + 1)) * q := mul_le_mul_of_nonneg_right hge1 hpos.le
      _ = _ := by
        dsimp only [q]
        field_simp [(by positivity : (j : ℝ) + 1 ≠ 0), Nat.cast_ne_zero.mpr j.factorial_ne_zero,
          (Real.Gamma_pos_of_pos (by positivity : 0 < 2 * (ν + 1))).ne']
  match m with
  | 0 => simp only [zonalGegenbauerPoly_zero, gegenbauerPoly_zero, eval_one, abs_one]; norm_num
  | 1 =>
    rw [zonalGegenbauerPoly_one_eq_gegenbauer hν]
    linarith [abs_gegenbauerPoly_eval_le_eval_one hν1 1 hx, eval_one_gegenbauerPoly_pos hν1 1]
  | k + 2 =>
    rw [zonalGegenbauerPoly_add_two_eq_gegenbauer hν k, eval_sub]
    linarith [abs_gegenbauerPoly_eval_le_eval_one hν1 (k + 2) hx,
      abs_gegenbauerPoly_eval_le_eval_one hν1 k hx, (hstep k).trans (hstep (k + 1)),
      abs_sub ((gegenbauerPoly ℝ (ν + 1) (k + 2)).eval x) ((gegenbauerPoly ℝ (ν + 1) k).eval x)]

private lemma hasSum_zonalGegenbauerPoly_mul_pow {ν x r : ℝ} (hν : 0 ≤ ν)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hr : |r| < 1) :
    HasSum (fun m : ℕ ↦ (zonalGegenbauerPoly ν m).eval x * r ^ m)
      ((1 - r ^ 2) * (1 - 2 * x * r + r ^ 2) ^ (-(ν + 1))) := by
  have h0 := hasSum_gegenbauerPoly_mul_pow (lam := ν + 1) (by linarith) hx hr
  let g : ℕ → ℝ | 0 => 0 | 1 => 0 | m + 2 => (gegenbauerPoly ℝ (ν + 1) m).eval x * r ^ (m + 2)
  have hg : HasSum g (r ^ 2 * (1 - 2 * x * r + r ^ 2) ^ (-(ν + 1))) := by
    rw [← hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, g, add_zero, sub_zero]
    exact (h0.mul_left (r ^ 2)).congr_fun fun m ↦ by rw [pow_add]; ring
  refine ((h0.sub hg).congr_fun fun m ↦ ?_).trans_eq (by ring_nf)
  match m with
  | 0 => simp [g, zonalGegenbauerPoly_zero, gegenbauerPoly_zero]
  | 1 => simp [g, zonalGegenbauerPoly_one_eq_gegenbauer hν]
  | k + 2 => simp only [g, zonalGegenbauerPoly_add_two_eq_gegenbauer hν k, eval_sub]; ring

private lemma feynman_beta_integral {lam σ A B : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ)
    (hA : 0 < A) (hB : 0 < B) :
    jacobiBetaConst lam (σ - 1) * ∫ u in (0 : ℝ)..1,
        (u * A + (1 - u) * B) ^ (-(lam + σ + 1)) * u ^ lam * (1 - u) ^ (σ - 1) =
      A ^ (-(lam + 1)) * B ^ (-σ) := by
  let D : ℝ → ℝ := fun u ↦ u * A + (1 - u) * B
  have hD_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < D u := fun u hu ↦ by
    rcases eq_or_lt_of_le hu.1 with rfl | hu0 <;> dsimp only [D]
    · linarith
    · linarith [mul_nonneg (sub_nonneg.mpr hu.2) hB.le, mul_pos hu0 hA]
  let f : ℝ → ℝ := fun u ↦ u * A / D u
  let f' : ℝ → ℝ := fun u ↦ A * B / (D u) ^ 2
  have hf_cont : ContinuousOn f (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (by fun_prop : Continuous fun u : ℝ ↦ u * A).continuousOn.div
      (by fun_prop : Continuous D).continuousOn fun u hu ↦ (hD_pos u hu).ne'
  have hf_deriv : ∀ u ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt f (f' u) u := by
    intro u hu; rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hu
    have hd1 : HasDerivAt (fun x : ℝ ↦ x * A) A u := by simpa using (hasDerivAt_id u).mul_const A
    have ha : HasDerivAt (fun x : ℝ ↦ (1 - x) * B) (-B) u := by
      simpa using ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).mul_const B
    have hd2 : HasDerivAt D (A - B) u := by rw [sub_eq_add_neg]; exact hd1.add ha
    exact (hd1.div hd2 (hD_pos u (Set.Ioo_subset_Icc_self hu)).ne').congr_deriv
      (by dsimp only [D, f']; congr 1; ring)
  have hf'_nonneg : ∀ u ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), 0 ≤ f' u := fun u _ ↦
    div_nonneg (mul_pos hA hB).le (sq_nonneg _)
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := fun s : ℝ ↦ s ^ lam * (1 - s) ^ (σ - 1)) hf_cont hf_deriv hf'_nonneg
  rw [show f 0 = 0 by simp [f, D], show f 1 = 1 by simp [f, D, hA.ne'],
    intervalIntegral_rpow_one_sub_rpow (by linarith) (by linarith)] at hsub
  dsimp only [Function.comp_apply] at hsub
  have hcongr : ∫ u in (0 : ℝ)..1, (f u ^ lam * (1 - f u) ^ (σ - 1)) * f' u =
      A ^ (lam + 1) * B ^ σ *
        ∫ u in (0 : ℝ)..1, D u ^ (-(lam + σ + 1)) * u ^ lam * (1 - u) ^ (σ - 1) := by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ u ∂volume, u ≠ (1 : ℝ) by rw [ae_iff]; simp] with u hu1 hu
    rw [Set.uIoc_of_le zero_le_one] at hu
    have hu0 : 0 < u := hu.1
    have hu1' : 0 < 1 - u := sub_pos.mpr (lt_of_le_of_ne hu.2 hu1)
    have hDu : 0 < D u := hD_pos u ⟨hu0.le, hu.2⟩
    have h1f : 1 - f u = (1 - u) * B / D u := by
      dsimp only [f, D]; rw [one_sub_div hDu.ne']; congr 1; ring
    rw [h1f]; dsimp only [f, f']
    rw [Real.div_rpow (mul_pos hu0 hA).le hDu.le, Real.div_rpow (mul_pos hu1' hB).le hDu.le,
      Real.mul_rpow hu0.le hA.le, Real.mul_rpow hu1'.le hB.le,
      show A ^ (lam + 1) = A ^ lam * A by rw [Real.rpow_add hA, Real.rpow_one],
      show B ^ σ = B ^ (σ - 1) * B by
        conv_rhs => rhs; rw [← Real.rpow_one B]
        rw [← Real.rpow_add hB, sub_add_cancel],
      show D u ^ (-(lam + σ + 1)) = (D u ^ lam * D u ^ (σ - 1) * D u ^ 2)⁻¹ by
        rw [← Real.rpow_natCast (D u) 2, ← Real.rpow_add hDu, ← Real.rpow_add hDu,
          ← Real.rpow_neg hDu.le]; congr 1; push_cast; ring]
    field_simp [(Real.rpow_pos_of_pos hDu lam).ne', (Real.rpow_pos_of_pos hDu (σ - 1)).ne',
      hDu.ne']
  rw [hcongr] at hsub
  have hAB_pos : 0 < A ^ (lam + 1) * B ^ σ :=
    mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hB _)
  have hbc := (jacobiBetaConst_pos (α := lam) (β := σ - 1) (by linarith) (by linarith)).ne'
  rw [show A ^ (-(lam + 1)) * B ^ (-σ) = (A ^ (lam + 1) * B ^ σ)⁻¹ by
    rw [mul_inv, ← Real.rpow_neg hA.le, ← Real.rpow_neg hB.le]]
  apply mul_left_cancel₀ hAB_pos.ne'
  set J := ∫ u in (0 : ℝ)..1, D u ^ (-(lam + σ + 1)) * u ^ lam * (1 - u) ^ (σ - 1)
  have hmul : A ^ (lam + 1) * B ^ σ * (jacobiBetaConst lam (σ - 1) * J) =
      jacobiBetaConst lam (σ - 1) * (A ^ (lam + 1) * B ^ σ * J) := by ring
  rw [hmul, hsub, mul_inv_cancel₀ hbc, mul_inv_cancel₀ hAB_pos.ne']

private lemma eq_zero_of_hasSum_pow_zero {d : ℕ → ℝ}
    (hsum : Summable (fun k : ℕ ↦ |d k| * (1 / 2 : ℝ) ^ k))
    (hzero : ∀ r : ℝ, |r| < 1 → HasSum (fun k : ℕ ↦ d k * r ^ k) 0) (m : ℕ) : d m = 0 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_contra hdm
    have htail_sum : Summable (fun j : ℕ ↦ |d (m + 1 + j)| * (1 / 2 : ℝ) ^ j) := by
      have hs := (summable_nat_add_iff (m + 1)).mpr hsum
      set c2 := (1 / 2 : ℝ) ^ (m + 1); have hc2 : c2 ≠ 0 := by positivity
      exact (hs.mul_left c2⁻¹).congr fun j ↦ by
        rw [add_comm j (m + 1), pow_add]; change c2⁻¹ * (|d (m + 1 + j)| * (c2 * _)) = _
        field_simp [hc2]
    set M := ∑' j : ℕ, |d (m + 1 + j)| * (1 / 2 : ℝ) ^ j
    have hM_nonneg : 0 ≤ M := tsum_nonneg fun j ↦ by positivity
    set r := min (1 / 2 : ℝ) (|d m| / (2 * (M + 1)))
    have hr_pos : 0 < r := lt_min (by norm_num) (div_pos (abs_pos.mpr hdm) (by positivity))
    have hr_half : r ≤ 1 / 2 := min_le_left _ _
    have hs1 := (hasSum_nat_add_iff' (m + 1)).mpr (hzero r (by rw [abs_of_pos hr_pos]; linarith))
    rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi ↦ by
      rw [ih i (Finset.mem_range.mp hi), zero_mul]), zero_add, zero_sub] at hs1
    have hrm_ne : r ^ m ≠ 0 := pow_ne_zero m hr_pos.ne'
    have hs2 : HasSum (fun j : ℕ ↦ r * (d (m + 1 + j) * r ^ j)) (-d m) := by
      refine (hs1.mul_left (r ^ m)⁻¹).congr_fun (fun j ↦ ?_) |>.trans_eq (by field_simp [hrm_ne])
      rw [add_comm j (m + 1), show m + 1 + j = m + (1 + j) by omega, pow_add, pow_add, pow_one,
        show m + (1 + j) = m + 1 + j by omega]; field_simp [hrm_ne]
    have hpt_le (j : ℕ) : ‖d (m + 1 + j) * r ^ j‖ ≤ |d (m + 1 + j)| * (1 / 2 : ℝ) ^ j := by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hr_pos]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_pos.le hr_half j) (abs_nonneg _)
    have htail_r := Summable.of_norm_bounded htail_sum hpt_le
    have hdm_eq := congrArg abs (hs2.unique (htail_r.hasSum.mul_left r))
    rw [abs_neg, abs_mul, abs_of_pos hr_pos] at hdm_eq
    have hbound_tsum : |∑' j : ℕ, d (m + 1 + j) * r ^ j| ≤ M := by
      rw [← Real.norm_eq_abs]
      exact (norm_tsum_le_tsum_norm htail_r.norm).trans
        (Summable.tsum_le_tsum hpt_le htail_r.norm htail_sum)
    have habs_dm : |d m| ≤ r * M := hdm_eq ▸ mul_le_mul_of_nonneg_left hbound_tsum hr_pos.le
    have hlt : r * M < |d m| := calc
      r * M ≤ (|d m| / (2 * (M + 1))) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM_nonneg
      _ < (|d m| / (2 * (M + 1))) * (2 * (M + 1)) :=
        mul_lt_mul_of_pos_left (by linarith) (div_pos (abs_pos.mpr hdm) (by positivity))
      _ = |d m| := div_mul_cancel₀ _ (by positivity)
    linarith

private lemma zonalGegenbauerPoly_eq_double_integral_of_mem_Icc {lam σ : ℝ} (hlam : 0 ≤ lam)
    (hσ : 0 < σ) (m : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (zonalGegenbauerPoly lam m).eval t =
      jacobiWeightNormConst lam (σ - 1) * gegenbauerWeightConst σ *
        ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
          (zonalGegenbauerPoly (lam + σ) m).eval ((1 - z₁) / 2 * t + (1 + z₁) / 2 * z₂) *
            (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) * (1 - z₂ ^ 2) ^ (σ - 1 / 2) := by
  set C₁ := jacobiWeightNormConst lam (σ - 1)
  set C₂ := gegenbauerWeightConst σ
  let μI : Measure ℝ := volume.restrict (Set.Ioc (-1 : ℝ) 1)
  let μP : Measure (ℝ × ℝ) := μI.prod μI
  let w₁ : ℝ → ℝ := fun z₁ ↦ (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1)
  let w₂ : ℝ → ℝ := fun z₂ ↦ (1 - z₂ ^ 2) ^ (σ - 1 / 2)
  let Y : ℝ × ℝ → ℝ := fun p ↦ (1 - p.1) / 2 * t + (1 + p.1) / 2 * p.2
  have hw₁_int : Integrable w₁ μI :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
      ((intervalIntegrable_jacobiWeight_mul (α := lam) (β := σ - 1) (by linarith) (by linarith)
        (f := fun _ ↦ 1) continuousOn_const).congr fun x _ ↦ by ring)
  have hw₂_int : Integrable w₂ μI :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
      ((intervalIntegrable_jacobiWeight_mul (α := σ - 1 / 2) (β := σ - 1 / 2)
        (by linarith) (by linarith) (f := fun _ ↦ 1) continuousOn_const).congr fun x hx ↦ by
          rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx; dsimp only [w₂]
          rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring,
            Real.mul_rpow (sub_nonneg.mpr hx.2) (by linarith [hx.1]), mul_one])
  have hw_prod_int : Integrable (fun p : ℝ × ℝ ↦ w₁ p.1 * w₂ p.2) μP := hw₁_int.mul_prod hw₂_int
  have hw₁_nonneg : ∀ z₁ ∈ Set.Ioc (-1 : ℝ) 1, 0 ≤ w₁ z₁ := fun z₁ hz₁ ↦
    mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hz₁.2) _)
      (Real.rpow_nonneg (by linarith [hz₁.1]) _)
  have hw₂_nonneg : ∀ z₂ ∈ Set.Ioc (-1 : ℝ) 1, 0 ≤ w₂ z₂ := fun z₂ hz₂ ↦
    Real.rpow_nonneg (by nlinarith [hz₂.1, hz₂.2]) _
  have hw_conv : ∀ z₁ ∈ Set.Icc (-1 : ℝ) 1, ∀ z₂ ∈ Set.Icc (-1 : ℝ) 1,
      Y (z₁, z₂) ∈ Set.Icc (-1 : ℝ) 1 := fun z₁ hz₁ z₂ hz₂ ↦
    ⟨by dsimp only [Y]; nlinarith [hz₁.1, hz₁.2, hz₂.1, ht.1],
      by dsimp only [Y]; nlinarith [hz₁.1, hz₁.2, hz₂.2, ht.2]⟩
  have hmem_P : ∀ᵐ p : ℝ × ℝ ∂μP, p.1 ∈ Set.Ioc (-1 : ℝ) 1 ∧ p.2 ∈ Set.Ioc (-1 : ℝ) 1 := by
    dsimp only [μP, μI]; rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have hint_on_P {H : ℝ × ℝ → ℝ}
      (hH : ContinuousOn H (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)) {B : ℝ}
      (hB : ∀ p ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1, |H p| ≤ B) (hB0 : 0 ≤ B) :
      Integrable (fun p : ℝ × ℝ ↦ H p * w₁ p.1 * w₂ p.2) μP := by
    have haesm_H : AEStronglyMeasurable H μP := by
      dsimp only [μP, μI]; rw [Measure.prod_restrict]
      exact (hH.mono (Set.prod_mono Set.Ioc_subset_Icc_self
        Set.Ioc_subset_Icc_self)).aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc)
    refine Integrable.mono' (hw_prod_int.const_mul B)
      ((haesm_H.mul hw_prod_int.aestronglyMeasurable).congr
        (Filter.Eventually.of_forall fun _ ↦ (mul_assoc _ _ _).symm)) ?_
    filter_upwards [hmem_P] with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hw₁_nonneg p.1 hp.1),
      abs_of_nonneg (hw₂_nonneg p.2 hp.2), mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (hB p ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩)
      (mul_nonneg (hw₁_nonneg p.1 hp.1) (hw₂_nonneg p.2 hp.2))
  have hW_prod_val : ∫ p, w₁ p.1 * w₂ p.2 ∂μP = C₁⁻¹ * C₂⁻¹ := by
    rw [MeasureTheory.integral_prod _ hw_prod_int]
    have h2 : ∫ z₂, w₂ z₂ ∂μI = C₂⁻¹ := by
      dsimp only [C₂]; rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        ← intervalIntegral_one_sub_sq_rpow (by linarith)]
    have h1 : ∫ z₁, w₁ z₁ ∂μI = C₁⁻¹ := by
      dsimp only [C₁]; rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        ← intervalIntegral_jacobiWeight (by linarith) (by linarith)]
      exact intervalIntegral.integral_congr fun z₁ _ ↦ by rw [jacobiWeight_def]
    simp_rw [integral_const_mul, h2, integral_mul_const, h1]
  let c : ℕ → ℝ := fun k ↦ C₁ * C₂ * ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
    (zonalGegenbauerPoly (lam + σ) k).eval (Y (z₁, z₂)) * w₁ z₁ * w₂ z₂
  let d : ℕ → ℝ := fun k ↦ (zonalGegenbauerPoly lam k).eval t - c k
  have hc_prod (k : ℕ) :
      c k = C₁ * C₂ * ∫ p, (zonalGegenbauerPoly (lam + σ) k).eval (Y p) * w₁ p.1 * w₂ p.2 ∂μP := by
    have hcont : Continuous fun p : ℝ × ℝ ↦ (zonalGegenbauerPoly (lam + σ) k).eval (Y p) := by
      fun_prop
    have hint := hint_on_P hcont.continuousOn (B := 2 * (gegenbauerPoly ℝ (lam + σ + 1) k).eval 1)
      (fun p hp ↦ abs_zonalGegenbauerPoly_eval_le (ν := lam + σ) (by linarith) k
        (hw_conv p.1 hp.1 p.2 hp.2))
      (mul_nonneg two_pos.le (eval_one_gegenbauerPoly_pos (by linarith) k).le)
    dsimp only [c]; simp only [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    rw [MeasureTheory.integral_prod _ hint]
  have hc_bound (k : ℕ) : |c k| ≤ 2 * (gegenbauerPoly ℝ (lam + σ + 1) k).eval 1 := by
    have hC1 : 0 < C₁ := jacobiWeightNormConst_pos (by linarith) (by linarith)
    have hC2 : 0 < C₂ := gegenbauerWeightConst_pos (by linarith)
    set B := 2 * (gegenbauerPoly ℝ (lam + σ + 1) k).eval 1
    have hb : ∀ᵐ p : ℝ × ℝ ∂μP,
        ‖(zonalGegenbauerPoly (lam + σ) k).eval (Y p) * w₁ p.1 * w₂ p.2‖ ≤
          B * (w₁ p.1 * w₂ p.2) := by
      filter_upwards [hmem_P] with p hp
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hw₁_nonneg p.1 hp.1),
        abs_of_nonneg (hw₂_nonneg p.2 hp.2), mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (abs_zonalGegenbauerPoly_eval_le (ν := lam + σ) (by linarith) k
          (hw_conv p.1 (Set.Ioc_subset_Icc_self hp.1) p.2 (Set.Ioc_subset_Icc_self hp.2)))
        (mul_nonneg (hw₁_nonneg p.1 hp.1) (hw₂_nonneg p.2 hp.2))
    rw [hc_prod k, abs_mul, abs_of_pos (mul_pos hC1 hC2), ← Real.norm_eq_abs]
    calc
      C₁ * C₂ * ‖∫ p, _ ∂μP‖ ≤ C₁ * C₂ * ∫ p, B * (w₁ p.1 * w₂ p.2) ∂μP :=
        mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (hw_prod_int.const_mul B) hb)
          (mul_pos hC1 hC2).le
      _ = B := by rw [integral_const_mul, hW_prod_val]; field_simp [hC1.ne', hC2.ne']
  have hd_sum : Summable (fun k : ℕ ↦ |d k| * (1 / 2 : ℝ) ^ k) := by
    have hs1 := (hasSum_gegenbauerPoly_mul_pow (lam := lam + 1) (x := 1) (t := 1 / 2)
      (by linarith) ⟨by norm_num, le_rfl⟩ (by norm_num)).summable.mul_left 2
    have hs2 := (hasSum_gegenbauerPoly_mul_pow (lam := lam + σ + 1) (x := 1) (t := 1 / 2)
      (by linarith) ⟨by norm_num, le_rfl⟩ (by norm_num)).summable.mul_left 2
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) (hs1.add hs2)
    have hd_le := (abs_sub ((zonalGegenbauerPoly lam k).eval t) (c k)).trans
      (add_le_add (abs_zonalGegenbauerPoly_eval_le hlam k ht) (hc_bound k))
    calc
      |d k| * (1 / 2 : ℝ) ^ k ≤
          (2 * (gegenbauerPoly ℝ (lam + 1) k).eval 1 +
            2 * (gegenbauerPoly ℝ (lam + σ + 1) k).eval 1) * (1 / 2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right hd_le (by positivity)
      _ = 2 * ((gegenbauerPoly ℝ (lam + 1) k).eval 1 * (1 / 2 : ℝ) ^ k) +
          2 * ((gegenbauerPoly ℝ (lam + σ + 1) k).eval 1 * (1 / 2 : ℝ) ^ k) := by ring
  have hd_zero : ∀ r : ℝ, |r| < 1 → HasSum (fun k : ℕ ↦ d k * r ^ k) 0 := by
    intro r hr
    have hquad_pos : ∀ y ∈ Set.Icc (-1 : ℝ) 1, 0 < 1 - 2 * y * r + r ^ 2 := fun y hy ↦ by
      have h1 : |y * r| ≤ |r| := by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg r) (abs_le.mpr hy)
      exact lt_of_lt_of_le (sq_pos_of_pos (sub_pos.mpr hr))
        (by nlinarith [sq_abs r, le_abs_self (y * r), h1])
    have hmaj_sum : Summable (fun k : ℕ ↦
        2 * (gegenbauerPoly ℝ (lam + σ + 1) k).eval 1 * |r| ^ k) :=
      ((hasSum_gegenbauerPoly_mul_pow (lam := lam + σ + 1) (x := 1) (t := |r|)
        (by linarith) ⟨by norm_num, le_rfl⟩ (by rwa [abs_abs])).summable.mul_left 2).congr
        fun k ↦ by ring
    let K : ℝ × ℝ → ℝ := fun p ↦ (1 - r ^ 2) * (1 - 2 * Y p * r + r ^ 2) ^ (-(lam + σ + 1))
    have hc_hasSum : HasSum (fun k : ℕ ↦ c k * r ^ k)
        (C₁ * C₂ * ∫ p, K p * w₁ p.1 * w₂ p.2 ∂μP) := by
      have hP_sum : HasSum (fun k : ℕ ↦
          ∫ p, (zonalGegenbauerPoly (lam + σ) k).eval (Y p) * r ^ k * w₁ p.1 * w₂ p.2 ∂μP)
          (∫ p, K p * w₁ p.1 * w₂ p.2 ∂μP) := by
        refine hasSum_integral_of_dominated_convergence
          (fun k p ↦ (2 * (gegenbauerPoly ℝ (lam + σ + 1) k).eval 1 * |r| ^ k) *
            (w₁ p.1 * w₂ p.2))
          (fun k ↦ ?_) (fun k ↦ ?_)
          (Filter.Eventually.of_forall fun _ ↦ hmaj_sum.mul_right _) ?_ ?_
        · have hcont : Continuous fun p : ℝ × ℝ ↦
              (zonalGegenbauerPoly (lam + σ) k).eval (Y p) * r ^ k := by fun_prop
          exact (hcont.aestronglyMeasurable.mul hw_prod_int.aestronglyMeasurable).congr
            (Filter.Eventually.of_forall fun _ ↦ (mul_assoc _ _ _).symm)
        · filter_upwards [hmem_P] with p hp
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow,
            abs_of_nonneg (hw₁_nonneg p.1 hp.1), abs_of_nonneg (hw₂_nonneg p.2 hp.2), mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (abs_zonalGegenbauerPoly_eval_le (ν := lam + σ) (by linarith) k
                (hw_conv p.1 (Set.Ioc_subset_Icc_self hp.1) p.2 (Set.Ioc_subset_Icc_self hp.2)))
              (by positivity))
            (mul_nonneg (hw₁_nonneg p.1 hp.1) (hw₂_nonneg p.2 hp.2))
        · have hts : (fun p : ℝ × ℝ ↦ ∑' k : ℕ,
              (2 * (gegenbauerPoly ℝ (lam + σ + 1) k).eval 1 * |r| ^ k) * (w₁ p.1 * w₂ p.2)) =
              fun p ↦ (∑' k : ℕ, 2 * (gegenbauerPoly ℝ (lam + σ + 1) k).eval 1 * |r| ^ k) *
                (w₁ p.1 * w₂ p.2) := by ext p; exact tsum_mul_right
          rw [hts]; exact hw_prod_int.const_mul _
        · filter_upwards [hmem_P] with p hp
          exact (((hasSum_zonalGegenbauerPoly_mul_pow (ν := lam + σ) (by linarith)
            (hw_conv p.1 (Set.Ioc_subset_Icc_self hp.1) p.2 (Set.Ioc_subset_Icc_self hp.2)) hr
            ).mul_right (w₁ p.1 * w₂ p.2)).congr_fun fun k ↦ by ring).trans_eq
            (by dsimp only [K]; ring_nf)
      refine (hP_sum.mul_left (C₁ * C₂)).congr_fun fun k ↦ ?_
      rw [hc_prod k]
      have hpull : ∫ p, (zonalGegenbauerPoly (lam + σ) k).eval (Y p) * r ^ k * w₁ p.1 * w₂ p.2 ∂μP =
          r ^ k * ∫ p, (zonalGegenbauerPoly (lam + σ) k).eval (Y p) * w₁ p.1 * w₂ p.2 ∂μP := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
      rw [hpull]; ring
    have hK_eval : C₁ * C₂ * ∫ p, K p * w₁ p.1 * w₂ p.2 ∂μP =
        (1 - r ^ 2) * (1 - 2 * t * r + r ^ 2) ^ (-(lam + 1)) := by
      have hK_cont : ContinuousOn K (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) := by
        have hbase : Continuous fun p : ℝ × ℝ ↦ 1 - 2 * Y p * r + r ^ 2 := by fun_prop
        exact continuousOn_const.mul (hbase.continuousOn.rpow_const fun p hp ↦
          Or.inl (hquad_pos _ (hw_conv p.1 hp.1 p.2 hp.2)).ne')
      obtain ⟨MK, hMK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK_cont
      have hprod_K := hint_on_P hK_cont (B := max MK 0)
        (fun p hp ↦ (Real.norm_eq_abs (K p) ▸ hMK p hp).trans (le_max_left MK 0))
        (le_max_right MK 0)
      rw [MeasureTheory.integral_prod _ hprod_K, MeasureTheory.integral_integral_swap hprod_K]
      have hz₁_eval : ∀ z₂ ∈ Set.Ioc (-1 : ℝ) 1,
          C₁ * ∫ z₁, K (z₁, z₂) * w₁ z₁ * w₂ z₂ ∂μI =
            (1 - r ^ 2) * (1 - 2 * t * r + r ^ 2) ^ (-(lam + 1)) *
              (1 - 2 * z₂ * r + r ^ 2) ^ (-σ) * w₂ z₂ := by
        intro z₂ hz₂; have hz₂_Icc := Set.Ioc_subset_Icc_self hz₂
        set A := 1 - 2 * t * r + r ^ 2; set B := 1 - 2 * z₂ * r + r ^ 2
        set J := ∫ z₁ in (-1 : ℝ)..1,
          (((1 - z₁) / 2) * A + ((1 + z₁) / 2) * B) ^ (-(lam + σ + 1)) * jacobiWeight lam (σ - 1) z₁
        have hpull : ∫ z₁, K (z₁, z₂) * w₁ z₁ * w₂ z₂ ∂μI = ((1 - r ^ 2) * w₂ z₂) * J := by
          dsimp only [J]
          rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun z₁ ↦ ?_)
          dsimp only [K, Y, w₁, A, B]; rw [jacobiWeight_def,
            show 1 - 2 * ((1 - z₁) / 2 * t + (1 + z₁) / 2 * z₂) * r + r ^ 2 =
              (1 - z₁) / 2 * (1 - 2 * t * r + r ^ 2) +
                (1 + z₁) / 2 * (1 - 2 * z₂ * r + r ^ 2) by ring]; ring
        have hg_cont : ContinuousOn
            (fun z₁ : ℝ ↦ (((1 - z₁) / 2) * A + ((1 + z₁) / 2) * B) ^ (-(lam + σ + 1)))
            (Set.Icc (-1 : ℝ) 1) := by
          have hlin : Continuous fun z₁ : ℝ ↦ ((1 - z₁) / 2) * A + ((1 + z₁) / 2) * B := by fun_prop
          refine hlin.continuousOn.rpow_const fun z₁ hz₁ ↦ Or.inl ?_
          rw [show ((1 - z₁) / 2) * A + ((1 + z₁) / 2) * B = 1 - 2 * Y (z₁, z₂) * r + r ^ 2 by
            dsimp [Y, A, B]; ring]
          exact (hquad_pos _ (hw_conv z₁ hz₁ z₂ hz₂_Icc)).ne'
        have hchg := intervalIntegral_comp_one_sub_two_mul_jacobiWeight
          (α := lam) (β := σ - 1) (by linarith) (by linarith) hg_cont
        have hfeyn := feynman_beta_integral hlam hσ (hquad_pos t ht) (hquad_pos z₂ hz₂_Icc)
        have hJ_val : C₁ * J = A ^ (-(lam + 1)) * B ^ (-σ) := by
          dsimp only [C₁, J]; rw [← hchg, ← hfeyn]; congr 1
          refine intervalIntegral.integral_congr fun u _ ↦ ?_
          rw [show (1 - (1 - 2 * u)) / 2 = u by ring, show (1 + (1 - 2 * u)) / 2 = 1 - u by ring]
        rw [hpull, show C₁ * (((1 - r ^ 2) * w₂ z₂) * J) = ((1 - r ^ 2) * w₂ z₂) * (C₁ * J) by ring,
          hJ_val]; ring
      have h1 : C₁ * ∫ z₂, (∫ z₁, K (z₁, z₂) * w₁ z₁ * w₂ z₂ ∂μI) ∂μI =
          (1 - r ^ 2) * (1 - 2 * t * r + r ^ 2) ^ (-(lam + 1)) *
            ∫ z₂ in (-1 : ℝ)..1, (1 - 2 * r * z₂ + r ^ 2) ^ (-σ) *
              (gegenbauerPoly ℝ σ 0).eval z₂ * (1 - z₂ ^ 2) ^ (σ - 1 / 2) := by
        rw [← integral_const_mul,
          intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with z₂ hz₂
        rw [hz₁_eval z₂ hz₂, gegenbauerPoly_zero, eval_one,
          show 1 - 2 * r * z₂ + r ^ 2 = 1 - 2 * z₂ * r + r ^ 2 by ring]; dsimp only [w₂]; ring
      have hz₂_gen := integral_gegenbauer_generating_mul_gegenbauerPoly hσ hσ 0 hr
      have hz₂_tsum : ∑' k : ℕ, r ^ k *
            ∫ z₂ in (-1 : ℝ)..1, (gegenbauerPoly ℝ σ k).eval z₂ *
              (gegenbauerPoly ℝ σ 0).eval z₂ * (1 - z₂ ^ 2) ^ (σ - 1 / 2) = C₂⁻¹ := by
        rw [tsum_eq_single 0]
        · simp only [pow_zero, one_mul, gegenbauerPoly_zero, eval_one]; dsimp only [C₂]
          exact intervalIntegral_one_sub_sq_rpow (by linarith : -1 / 2 < σ)
        · intro k hk
          have horth := integral_gegenbauerPoly_mul_eq_zero hσ hk
          have hzero : ∫ z₂ in (-1 : ℝ)..1, (gegenbauerPoly ℝ σ k).eval z₂ *
              (gegenbauerPoly ℝ σ 0).eval z₂ * (1 - z₂ ^ 2) ^ (σ - 1 / 2) = 0 := by
            rw [← horth]; exact intervalIntegral.integral_congr fun z₂ _ ↦ by ring
          rw [hzero, mul_zero]
      set I_swap := ∫ z₂, (∫ z₁, K (z₁, z₂) * w₁ z₁ * w₂ z₂ ∂μI) ∂μI
      have hC2_ne : C₂ ≠ 0 := (gegenbauerWeightConst_pos (by linarith)).ne'
      rw [show C₁ * C₂ * I_swap = C₂ * (C₁ * I_swap) by ring, h1, hz₂_gen, hz₂_tsum]
      field_simp [hC2_ne]
    rw [hK_eval] at hc_hasSum
    simpa [d, sub_mul, sub_self] using
      (hasSum_zonalGegenbauerPoly_mul_pow hlam ht hr).sub hc_hasSum
  have hdm : d m = 0 := eq_zero_of_hasSum_pow_zero hd_sum hd_zero m
  dsimp only [d, c, Y, w₁, w₂] at hdm; simp only [← mul_assoc] at hdm; exact sub_eq_zero.mp hdm

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume (-1) 1) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume (-1) 1 :=
  (IntervalIntegrable.sum s hf).congr fun x _ ↦ Finset.sum_apply x s f

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume (-1) 1) :
    ∫ x in (-1 : ℝ)..1, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in (-1 : ℝ)..1, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [intervalIntegral.integral_add (hf a (Finset.mem_insert_self a s))
      (intervalIntegrable_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Index-raising double-integral representation of zonal ultraspherical polynomials**:
for `0 ≤ lam`, `0 < σ`, `m : ℕ`, and every `t : ℝ`, `(zonalGegenbauerPoly lam m).eval t` equals the
normalized Jacobi–Gegenbauer integral of `(zonalGegenbauerPoly (lam + σ) m).eval ((1 - z₁)/2 * t +
(1 + z₁)/2 * z₂)` over `(z₁, z₂) ∈ [-1, 1] × [-1, 1]`. -/
theorem zonalGegenbauerPoly_eq_double_integral {lam σ : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ)
    (m : ℕ) (t : ℝ) :
    (zonalGegenbauerPoly lam m).eval t =
      jacobiWeightNormConst lam (σ - 1) * gegenbauerWeightConst σ *
        ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
          (zonalGegenbauerPoly (lam + σ) m).eval ((1 - z₁) / 2 * t + (1 + z₁) / 2 * z₂) *
            (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) * (1 - z₂ ^ 2) ^ (σ - 1 / 2) := by
  set P := zonalGegenbauerPoly (lam + σ) m
  set C₁₂ := jacobiWeightNormConst lam (σ - 1) * gegenbauerWeightConst σ
  let a : ℕ → ℕ → ℝ := fun k j ↦ P.coeff k * (k.choose j : ℝ) * ∫ z₁ in (-1 : ℝ)..1,
    (∫ z₂ in (-1 : ℝ)..1, ((1 + z₁) / 2 * z₂) ^ (k - j) * (1 - z₂ ^ 2) ^ (σ - 1 / 2)) *
      ((1 - z₁) / 2) ^ j * (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1)
  let Q : ℝ[X] := C C₁₂ * ∑ k ∈ range (P.natDegree + 1), ∑ j ∈ range (k + 1), C (a k j) * X ^ j
  have hQ_eval : ∀ x : ℝ, Q.eval x = C₁₂ * ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
      P.eval ((1 - z₁) / 2 * x + (1 + z₁) / 2 * z₂) *
        (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) * (1 - z₂ ^ 2) ^ (σ - 1 / 2) := by
    intro x; dsimp only [Q]; rw [eval_mul, eval_C, ← coe_evalRingHom, map_sum]; congr 1
    let term (k j : ℕ) (z₁ z₂ : ℝ) : ℝ :=
      P.coeff k * ((k.choose j : ℝ) * (((1 - z₁) / 2 * x) ^ j * ((1 + z₁) / 2 * z₂) ^ (k - j))) *
        (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) * (1 - z₂ ^ 2) ^ (σ - 1 / 2)
    have hint_z₂ (k j : ℕ) (z₁ : ℝ) : IntervalIntegrable (term k j z₁) volume (-1) 1 := by
      have hc : Continuous fun z₂ : ℝ ↦ P.coeff k * ((k.choose j : ℝ) * (((1 - z₁) / 2 * x) ^ j *
        ((1 + z₁) / 2 * z₂) ^ (k - j))) * (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) := by fun_prop
      exact (intervalIntegrable_jacobiWeight_mul (α := σ - 1 / 2) (β := σ - 1 / 2)
        (by linarith) (by linarith) hc.continuousOn).congr fun z₂ hz₂ ↦ by
          rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz₂; dsimp only [term]
          rw [show 1 - z₂ ^ 2 = (1 - z₂) * (1 + z₂) by ring,
            Real.mul_rpow (sub_nonneg.mpr hz₂.2) (by linarith [hz₂.1])]; ring
    have hint_z₁ (k j : ℕ) :
        IntervalIntegrable (fun z₁ : ℝ ↦ ∫ z₂ in (-1 : ℝ)..1, term k j z₁ z₂) volume (-1) 1 := by
      set I₂ := ∫ z₂ in (-1 : ℝ)..1, z₂ ^ (k - j) * (1 - z₂ ^ 2) ^ (σ - 1 / 2)
      have hc : Continuous fun z₁ : ℝ ↦ P.coeff k * (k.choose j : ℝ) *
          (((1 - z₁) / 2 * x) ^ j * ((1 + z₁) / 2) ^ (k - j) * I₂) := by fun_prop
      refine (intervalIntegrable_jacobiWeight_mul (α := lam) (β := σ - 1)
        (by linarith) (by linarith) hc.continuousOn).congr fun z₁ _ ↦ ?_
      have hp : ∫ z₂ in (-1 : ℝ)..1, term k j z₁ z₂ =
          (P.coeff k * (k.choose j : ℝ) * ((1 - z₁) / 2 * x) ^ j *
            ((1 + z₁) / 2) ^ (k - j) * (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1)) * I₂ := by
        dsimp only [term, I₂]; rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun z₂ _ ↦ by
          rw [mul_pow ((1 + z₁) / 2) z₂ (k - j)]; ring
      rw [hp]; ring
    have hexpand (z₁ z₂ : ℝ) :
        P.eval ((1 - z₁) / 2 * x + (1 + z₁) / 2 * z₂) *
            (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) * (1 - z₂ ^ 2) ^ (σ - 1 / 2) =
          ∑ k ∈ range (P.natDegree + 1), ∑ j ∈ range (k + 1), term k j z₁ z₂ := by
      rw [eval_eq_sum_range, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [add_pow, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [term]; ring
    have hinner_sum (z₁ : ℝ) :
        ∫ z₂ in (-1 : ℝ)..1, P.eval ((1 - z₁) / 2 * x + (1 + z₁) / 2 * z₂) *
            (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) * (1 - z₂ ^ 2) ^ (σ - 1 / 2) =
          ∑ k ∈ range (P.natDegree + 1), ∑ j ∈ range (k + 1),
            ∫ z₂ in (-1 : ℝ)..1, term k j z₁ z₂ := by
      simp_rw [hexpand z₁]
      rw [intervalIntegral_finset_sum _ fun k _ ↦
        intervalIntegrable_finset_sum _ fun j _ ↦ hint_z₂ k j z₁]
      exact Finset.sum_congr rfl fun k _ ↦
        intervalIntegral_finset_sum _ fun j _ ↦ hint_z₂ k j z₁
    simp_rw [hinner_sum]
    rw [intervalIntegral_finset_sum _ fun k _ ↦
      intervalIntegrable_finset_sum _ fun j _ ↦ hint_z₁ k j]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_sum, intervalIntegral_finset_sum _ fun j _ ↦ hint_z₁ k j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [coe_evalRingHom, eval_mul, eval_pow, eval_C, eval_X, a]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun z₁ _ ↦ ?_
    set I_z₂ := ∫ z₂ in (-1 : ℝ)..1, ((1 + z₁) / 2 * z₂) ^ (k - j) * (1 - z₂ ^ 2) ^ (σ - 1 / 2)
    have hmul : P.coeff k * (k.choose j : ℝ) *
          (I_z₂ * ((1 - z₁) / 2) ^ j * (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1)) * x ^ j =
        (P.coeff k * (k.choose j : ℝ) * ((1 - z₁) / 2 * x) ^ j *
          (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1)) * I_z₂ := by rw [mul_pow]; ring
    rw [hmul]; dsimp only [I_z₂, term]; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun z₂ _ ↦ by ring
  have hpoly_eq : zonalGegenbauerPoly lam m = Q := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      ((Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun x hx ↦ ?_)
    rw [Set.mem_ofPred_eq, hQ_eval x]
    exact zonalGegenbauerPoly_eq_double_integral_of_mem_Icc hlam hσ m hx
  rw [hpoly_eq, hQ_eval t]

end DoubleIntegralIdentity

section SingularBoundaryLimit

private lemma tendsto_gegenbauerWeightConst_sub_half_zero :
    Filter.Tendsto (fun μ : ℝ ↦ gegenbauerWeightConst (μ - 1 / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have heq : (fun μ : ℝ ↦ gegenbauerWeightConst (μ - 1 / 2)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun μ : ℝ ↦ μ * Real.Gamma (μ + 1 / 2) / (Real.Gamma (1 / 2) * Real.Gamma (μ + 1)) := by
    filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
    rw [gegenbauerWeightConst_def, show μ - 1 / 2 + 1 = μ + 1 / 2 by ring,
      show μ - 1 / 2 + 1 / 2 = μ by ring, Real.Gamma_add_one hμ.ne']
    field_simp [(Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne',
      (Real.Gamma_pos_of_pos hμ).ne', hμ.ne']
  refine Filter.Tendsto.congr' heq.symm ?_
  have hΓ (c : ℝ) (hc : 0 < c) : ContinuousAt Real.Gamma (0 + c) :=
    (Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
  have hnum := (continuous_id.tendsto 0).mul
    ((hΓ (1 / 2) (by norm_num)).tendsto.comp (continuous_id.add continuous_const).continuousAt)
  have hden := (tendsto_const_nhds (x := Real.Gamma (1 / 2))).mul
    ((hΓ 1 zero_lt_one).tendsto.comp (continuous_id.add continuous_const).continuousAt)
  have hden_ne : Real.Gamma (1 / 2) * Real.Gamma (0 + 1) ≠ 0 :=
    mul_ne_zero (Real.Gamma_pos_of_pos (by norm_num)).ne' (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hdiv := (hnum.div hden hden_ne).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  dsimp only [id_eq] at hdiv; rw [zero_mul, zero_div] at hdiv; exact hdiv.congr fun _ ↦ rfl

private lemma intervalIntegrable_one_sub_sq_rpow_mul {μ : ℝ} (hμ : 0 < μ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    IntervalIntegrable (fun t : ℝ ↦ f t * (1 - t ^ 2) ^ (μ - 1)) volume (-1) 1 := by
  refine (intervalIntegrable_jacobiWeight_mul (α := μ - 1) (β := μ - 1)
    (by linarith) (by linarith) hf).congr fun t ht ↦ ?_
  rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
  rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring,
    Real.mul_rpow (sub_nonneg.mpr ht.2) (by linarith [ht.1]), mul_comm]

/-- Singular boundary limit of normalized ultraspherical integrals as `μ → 0⁺`. -/
theorem tendsto_gegenbauerWeightConst_integral_zero {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    Filter.Tendsto (fun μ : ℝ ↦ gegenbauerWeightConst (μ - 1 / 2) *
      ∫ t in (-1 : ℝ)..1, f t * (1 - t ^ 2) ^ (μ - 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((f 1 + f (-1)) / 2)) := by
  let L : ℝ → ℝ := fun t ↦ (f 1 + f (-1)) / 2 + (f 1 - f (-1)) / 2 * t
  let g : ℝ → ℝ := fun t ↦ f t - L t
  have hL_cont : Continuous L := by fun_prop
  have hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1) := hf.sub hL_cont.continuousOn
  have hg_end : g 1 = 0 ∧ g (-1) = 0 := ⟨by dsimp [g, L]; ring, by dsimp [g, L]; ring⟩
  have hL_int {μ : ℝ} (hμ : 0 < μ) :
      gegenbauerWeightConst (μ - 1 / 2) * ∫ t in (-1 : ℝ)..1, L t * (1 - t ^ 2) ^ (μ - 1) =
        (f 1 + f (-1)) / 2 := by
    have hodd : ∫ t in (-1 : ℝ)..1, t * (1 - t ^ 2) ^ (μ - 1) = 0 := by
      have hneg := intervalIntegral.integral_comp_neg
        (a := (-1 : ℝ)) (b := 1) (fun t : ℝ ↦ t * (1 - t ^ 2) ^ (μ - 1))
      simp only [neg_neg, even_two.neg_pow] at hneg
      have hneg2 : ∫ x in (-1 : ℝ)..1, -x * (1 - x ^ 2) ^ (μ - 1) =
          -(∫ x in (-1 : ℝ)..1, x * (1 - x ^ 2) ^ (μ - 1)) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      linarith
    have hsplit : ∫ t in (-1 : ℝ)..1, L t * (1 - t ^ 2) ^ (μ - 1) =
        ((f 1 + f (-1)) / 2) * (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (μ - 1)) +
          ((f 1 - f (-1)) / 2) * (∫ t in (-1 : ℝ)..1, t * (1 - t ^ 2) ^ (μ - 1)) := by
      have hi1 := (intervalIntegrable_one_sub_sq_rpow_mul hμ
        (f := fun _ : ℝ ↦ (1 : ℝ)) continuousOn_const).const_mul ((f 1 + f (-1)) / 2)
      have hi2 := (intervalIntegrable_one_sub_sq_rpow_mul hμ
        (f := fun t : ℝ ↦ t) continuous_id.continuousOn).const_mul ((f 1 - f (-1)) / 2)
      simp only [one_mul] at hi1
      have hcongr : (fun t : ℝ ↦ L t * (1 - t ^ 2) ^ (μ - 1)) =
          fun t : ℝ ↦ ((f 1 + f (-1)) / 2) * (1 - t ^ 2) ^ (μ - 1) +
            ((f 1 - f (-1)) / 2) * (t * (1 - t ^ 2) ^ (μ - 1)) := by ext t; dsimp only [L]; ring
      rw [hcongr, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have h1 := intervalIntegral_one_sub_sq_rpow (lam := μ - 1 / 2) (by linarith)
    rw [show μ - 1 / 2 - 1 / 2 = μ - 1 by ring] at h1
    set Cμ := gegenbauerWeightConst (μ - 1 / 2)
    have hCμ : Cμ ≠ 0 := (gegenbauerWeightConst_pos (lam := μ - 1 / 2) (by linarith)).ne'
    rw [hsplit, hodd, mul_zero, add_zero, h1]; field_simp [hCμ]
  suffices hg_lim : Filter.Tendsto (fun μ : ℝ ↦ gegenbauerWeightConst (μ - 1 / 2) *
      ∫ t in (-1 : ℝ)..1, g t * (1 - t ^ 2) ^ (μ - 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) by
    have hsum := hg_lim.add_const ((f 1 + f (-1)) / 2)
    rw [zero_add] at hsum; refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
    rw [← hL_int hμ, ← mul_add, ← intervalIntegral.integral_add
      (intervalIntegrable_one_sub_sq_rpow_mul hμ hg_cont)
      (intervalIntegrable_one_sub_sq_rpow_mul hμ hL_cont.continuousOn)]
    congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [g]; ring
  rw [Metric.tendsto_nhds]; intro ε hε; have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousWithinAt_iff.mp (hg_cont 1 ⟨by norm_num, le_rfl⟩) (ε / 2) hε2
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.continuousWithinAt_iff.mp (hg_cont (-1) ⟨le_rfl, by norm_num⟩) (ε / 2) hε2
  set δ := min (1 / 2 : ℝ) (min (δ₁ / 2) (δ₂ / 2))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos))
  have hδ_lt : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_sub : δ ≤ min (δ₁ / 2) (δ₂ / 2) := min_le_right _ _
  have hδ_lt_1 : δ < δ₁ := lt_of_le_of_lt (hδ_sub.trans (min_le_left _ _)) (by linarith)
  have hδ_lt_2 : δ < δ₂ := lt_of_le_of_lt (hδ_sub.trans (min_le_right _ _)) (by linarith)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  set M' := max M 0; have hM'_nonneg : 0 ≤ M' := le_max_right M 0
  set c := 1 - (1 - δ) ^ 2; have hc_pos : 0 < c := by dsimp only [c]; nlinarith
  have hc_le_one : c ≤ 1 := by dsimp only [c]; nlinarith [sq_nonneg (1 - δ)]
  have hC_ev : ∀ᶠ μ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      gegenbauerWeightConst (μ - 1 / 2) * (2 * (M' / c)) < ε / 2 := by
    have hlim := tendsto_gegenbauerWeightConst_sub_half_zero.mul_const (2 * (M' / c))
    rw [zero_mul] at hlim; exact (tendsto_order.mp hlim).2 (ε / 2) hε2
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)), hC_ev]
    with μ (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) hμC
  set Cμ := gegenbauerWeightConst (μ - 1 / 2)
  have hC_pos : 0 < Cμ := gegenbauerWeightConst_pos (by linarith)
  have hpt : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      ‖g t * (1 - t ^ 2) ^ (μ - 1)‖ ≤ (ε / 2) * (1 - t ^ 2) ^ (μ - 1) + M' / c := by
    intro t ht; have ht_Icc : t ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
    have hw_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hw_pos _)]
    by_cases hmid : |t| < 1 - δ
    · have hgt : |g t| ≤ M' := (Real.norm_eq_abs (g t) ▸ hM t ht_Icc).trans (le_max_left M 0)
      have hc_le : c ≤ 1 - t ^ 2 := by have habs := abs_lt.mp hmid; dsimp only [c]; nlinarith
      have hrpow_le : (1 - t ^ 2) ^ (μ - 1) ≤ c⁻¹ := by
        have h1 := Real.rpow_le_rpow_of_exponent_ge hc_pos hc_le_one (show 1 - μ ≤ 1 by linarith)
        have h2 := Real.rpow_le_rpow hc_pos.le hc_le (show 0 ≤ 1 - μ by linarith)
        rw [Real.rpow_one] at h1; rw [show (1 - t ^ 2) ^ (μ - 1) = ((1 - t ^ 2) ^ (1 - μ))⁻¹ by
          rw [← Real.rpow_neg hw_pos.le, show -(1 - μ) = μ - 1 by ring]]
        exact inv_anti₀ hc_pos (h1.trans h2)
      exact ((mul_le_mul hgt hrpow_le (by positivity) hM'_nonneg).trans_eq
        (div_eq_mul_inv M' c).symm).trans (le_add_of_nonneg_left (by positivity))
    · push Not at hmid
      have hgt : |g t| ≤ ε / 2 := by
        rcases le_or_gt 0 t with ht0 | ht0
        · rw [abs_of_nonneg ht0] at hmid
          have h := hδ₁ ht_Icc (by
            rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2, hδ_lt_1])
          rw [hg_end.1, Real.dist_eq, sub_zero] at h; exact h.le
        · rw [abs_of_neg ht0] at hmid
          have h := hδ₂ ht_Icc (by
            rw [Real.dist_eq, sub_neg_eq_add, abs_of_nonneg (by linarith [ht.1])]
            linarith [ht.1, hδ_lt_2])
          rw [hg_end.2, Real.dist_eq, sub_zero] at h; exact h.le
      exact (mul_le_mul_of_nonneg_right hgt (by positivity)).trans
        (le_add_of_nonneg_right (div_nonneg hM'_nonneg hc_pos.le))
  have hi_base := (intervalIntegrable_one_sub_sq_rpow_mul hμ0
    (f := fun _ : ℝ ↦ (1 : ℝ)) continuousOn_const).const_mul (ε / 2)
  simp only [one_mul] at hi_base
  have hae : ∀ᵐ t ∂volume, t ∈ Set.Ioc (-1 : ℝ) 1 →
      ‖g t * (1 - t ^ 2) ^ (μ - 1)‖ ≤ (ε / 2) * (1 - t ^ 2) ^ (μ - 1) + M' / c := by
    filter_upwards [show ∀ᵐ t ∂volume, t ≠ (1 : ℝ) by rw [ae_iff]; simp] with t ht1 ht
    exact hpt t ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
  have hint_bound := intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (-1 : ℝ) ≤ 1)
    hae (hi_base.add intervalIntegrable_const)
  have hrhs_val : ∫ t in (-1 : ℝ)..1, ((ε / 2) * (1 - t ^ 2) ^ (μ - 1) + M' / c) =
      (ε / 2) * Cμ⁻¹ + 2 * (M' / c) := by
    rw [intervalIntegral.integral_add hi_base intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    have h1 := intervalIntegral_one_sub_sq_rpow (lam := μ - 1 / 2) (by linarith)
    rw [show μ - 1 / 2 - 1 / 2 = μ - 1 by ring] at h1; dsimp only [Cμ]; rw [h1]; norm_num
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hC_pos, ← Real.norm_eq_abs]
  calc
    Cμ * ‖∫ t in (-1 : ℝ)..1, g t * (1 - t ^ 2) ^ (μ - 1)‖ ≤ Cμ * ((ε / 2) * Cμ⁻¹ + 2 * (M' / c)) :=
      mul_le_mul_of_nonneg_left (hrhs_val ▸ hint_bound) hC_pos.le
    _ = ε / 2 + Cμ * (2 * (M' / c)) := by
      rw [mul_add, ← mul_assoc, mul_comm _ (ε / 2), mul_assoc, mul_inv_cancel₀ hC_pos.ne', mul_one]
    _ < ε := by linarith

end SingularBoundaryLimit

section CesaroKernel

/-- One-dimensional Jacobi Cesàro $(C, \delta)$ summability kernel of order $\delta$ and degree $n$
with respect to `normalizedJacobiNormSq α β k`. -/
noncomputable def jacobiCesaroKernel (α β δ : ℝ) (n : ℕ) (s t : ℝ) : ℝ :=
  (Ring.choose (δ + (n : ℝ)) n)⁻¹ * ∑ k ∈ Finset.range (n + 1),
    Ring.choose (δ + ((n - k : ℕ) : ℝ)) (n - k) *
      ((jacobiPoly ℝ α β k).eval s * (jacobiPoly ℝ α β k).eval t / normalizedJacobiNormSq α β k)

/-- Definitional unfolding of `jacobiCesaroKernel`. -/
theorem jacobiCesaroKernel_def (α β δ : ℝ) (n : ℕ) (s t : ℝ) :
    jacobiCesaroKernel α β δ n s t = (Ring.choose (δ + (n : ℝ)) n)⁻¹ * ∑ k ∈ Finset.range (n + 1),
      Ring.choose (δ + ((n - k : ℕ) : ℝ)) (n - k) * ((jacobiPoly ℝ α β k).eval s *
        (jacobiPoly ℝ α β k).eval t / normalizedJacobiNormSq α β k) := (rfl)

/-- Symmetry `jacobiCesaroKernel α β δ n s t = jacobiCesaroKernel α β δ n t s`. -/
theorem jacobiCesaroKernel_symm (α β δ : ℝ) (n : ℕ) (s t : ℝ) :
    jacobiCesaroKernel α β δ n s t = jacobiCesaroKernel α β δ n t s := by
  rw [jacobiCesaroKernel_def, jacobiCesaroKernel_def]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm ((jacobiPoly ℝ α β k).eval s)]

/-- Degree-zero specialization `jacobiCesaroKernel α β δ 0 s t = 1` for `-1 < α` and `-1 < β`. -/
@[simp] theorem jacobiCesaroKernel_zero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (δ s t : ℝ) :
    jacobiCesaroKernel α β δ 0 s t = 1 := by
  rw [jacobiCesaroKernel_def, Finset.sum_range_one]
  simp [jacobiPoly_zero, normalizedJacobiNormSq_zero hα hβ]

/-- Nonnegativity of the degree-zero Jacobi Cesàro kernel for `-1 < α` and `-1 < β`. -/
theorem jacobiCesaroKernel_zero_nonneg {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (δ s t : ℝ) :
    0 ≤ jacobiCesaroKernel α β δ 0 s t := by
  rw [jacobiCesaroKernel_zero hα hβ]; exact zero_le_one

/-- Nonnegativity of `jacobiCesaroKernel α β δ 1 s t` on `[-1, 1] × [-1, 1]` under Gasper's sharp
parameter conditions `-1 / 2 ≤ β`, `β ≤ α`, and `α + β + 2 ≤ δ`. -/
theorem jacobiCesaroKernel_one_nonneg {α β δ s t : ℝ} (hβ : -1 / 2 ≤ β) (hβα : β ≤ α)
    (hδ : α + β + 2 ≤ δ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ jacobiCesaroKernel α β δ 1 s t := by
  have hβ1 : 0 < β + 1 := by linarith
  have hα1 : 0 < α + 1 := by linarith
  have hab2 : 0 < α + β + 2 := by linarith
  have hab3 : 0 < α + β + 3 := by linarith
  have hh0 := normalizedJacobiNormSq_zero (α := α) (β := β) (by linarith) (by linarith)
  have hh1 : normalizedJacobiNormSq α β 1 = (α + 1) * (β + 1) / (α + β + 3) := by
    rw [normalizedJacobiNormSq_eq_pochhammer (by linarith) (by linarith) 1 (Or.inl one_ne_zero)]
    simp only [Nat.cast_one, Nat.factorial_one, ascPochhammer_one, eval_X, one_mul]
    field_simp [hab2.ne', hab3.ne']; ring
  rw [jacobiCesaroKernel_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, Nat.cast_one, Nat.cast_zero, add_zero,
    Ring.choose_one_right, Ring.choose_zero_right, jacobiPoly_zero, eval_one, hh0, hh1, mul_one,
    one_mul, div_one]
  have hsos : ((jacobiPoly ℝ α β 1).eval s) * ((jacobiPoly ℝ α β 1).eval t) + (α + 1) * (β + 1) =
      (α + β + 2) * (((1 + s) / 2) * ((1 + t) / 2) * (α + 1) +
        ((1 - s) / 2) * ((1 - t) / 2) * (β + 1)) := by
    simp only [jacobiPoly_one, eval_add, eval_mul, eval_C, eval_X]; ring
  have hnonneg : 0 ≤ (α + β + 2) * (((1 + s) / 2) * ((1 + t) / 2) * (α + 1) +
      ((1 - s) / 2) * ((1 - t) / 2) * (β + 1)) :=
    mul_nonneg hab2.le (add_nonneg
      (mul_nonneg (mul_nonneg (by linarith [hs.1]) (by linarith [ht.1])) hα1.le)
      (mul_nonneg (mul_nonneg (by linarith [hs.2]) (by linarith [ht.2])) hβ1.le))
  have hquot_ge : -(α + β + 3) ≤ (jacobiPoly ℝ α β 1).eval s * (jacobiPoly ℝ α β 1).eval t /
      ((α + 1) * (β + 1) / (α + β + 3)) := by
    rw [le_div_iff₀ (div_pos (mul_pos hα1 hβ1) hab3)]
    have heq : -(α + β + 3) * ((α + 1) * (β + 1) / (α + β + 3)) = -((α + 1) * (β + 1)) := by
      field_simp [hab3.ne']
    linarith [hsos, hnonneg]
  exact mul_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ δ + 1)) (by linarith)

/-- Sharpness of `α + β + 2 ≤ δ`: `jacobiCesaroKernel 0 0 1 1 1 (-1) = -1 / 2 < 0`. -/
theorem exists_jacobiCesaroKernel_neg_of_lt_threshold :
    jacobiCesaroKernel 0 0 1 1 1 (-1) < 0 := by
  have hh0 := normalizedJacobiNormSq_zero (α := 0) (β := 0) (by norm_num) (by norm_num)
  have hh1 : normalizedJacobiNormSq 0 0 1 = 1 / 3 := by
    rw [normalizedJacobiNormSq_eq_pochhammer (by norm_num) (by norm_num) 1 (Or.inl one_ne_zero)]
    simp only [ascPochhammer_one, eval_X]; norm_num
  rw [jacobiCesaroKernel_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, Nat.cast_one, Nat.cast_zero, add_zero,
    Ring.choose_one_right, Ring.choose_zero_right, jacobiPoly_zero, jacobiPoly_one,
    eval_one, eval_add, eval_mul, eval_C, eval_X, hh0, hh1]; norm_num

/-- Sharpness of `-1 / 2 ≤ β`: `jacobiCesaroKernel (-3 / 4) (-3 / 4) (1 / 2) 2 1 (-1 / 2) < 0`. -/
theorem exists_jacobiCesaroKernel_neg_of_beta_lt_neg_half :
    jacobiCesaroKernel (-3 / 4) (-3 / 4) (1 / 2) 2 1 (-1 / 2) < 0 := by
  have hcho2 (r : ℝ) : Ring.choose r 2 = r * (r - 1) / 2 := by
    have h := Ring.choose_smul_choose r (show 1 ≤ 2 by omega)
    simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.cast_ofNat,
      Nat.cast_one, show (2 : ℕ) - 1 = 1 from rfl] at h; linarith
  have hp2 (x : ℝ) : (ascPochhammer ℝ 2).eval x = x * (x + 1) := by
    simpa [ascPochhammer_one, eval_mul, eval_add, eval_X, eval_one] using
      congrArg (eval x) (ascPochhammer_succ_right ℝ 1)
  have hh0 := normalizedJacobiNormSq_zero (α := -3 / 4) (β := -3 / 4) (by norm_num) (by norm_num)
  have hh1 : normalizedJacobiNormSq (-3 / 4) (-3 / 4) 1 = 1 / 24 := by
    rw [normalizedJacobiNormSq_eq_pochhammer (by norm_num) (by norm_num) 1 (Or.inl one_ne_zero)]
    simp only [ascPochhammer_one, eval_X]; norm_num
  have hh2 : normalizedJacobiNormSq (-3 / 4) (-3 / 4) 2 = 25 / 896 := by
    rw [normalizedJacobiNormSq_eq_pochhammer (by norm_num) (by norm_num) 2
      (Or.inl (Nat.succ_ne_zero 1))]; simp only [hp2, Nat.factorial_two]; push_cast; norm_num
  have hp2_1 : (jacobiPoly ℝ (-3 / 4) (-3 / 4) 2).eval 1 = 5 / 32 := by
    rw [eval_one_jacobiPoly, hcho2]; norm_num
  have hp2_m : (jacobiPoly ℝ (-3 / 4) (-3 / 4) 2).eval (-1 / 2) = -25 / 128 := by
    rw [jacobiPoly_eq_sum_sub_one, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, show (2 : ℕ) - 1 = 1 from rfl,
      Ring.choose_zero_right, Ring.choose_one_right, hcho2, eval_add, eval_mul, eval_pow, eval_sub,
      eval_C, eval_X, eval_one]; norm_num
  rw [jacobiCesaroKernel_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, show (2 : ℕ) - 1 = 1 from rfl,
    Ring.choose_zero_right, Ring.choose_one_right, hcho2, jacobiPoly_zero, jacobiPoly_one,
    eval_one, eval_add, eval_mul, eval_C, eval_X, hh0, hh1, hh2, hp2_1, hp2_m]; norm_num

end CesaroKernel

end Polynomial

namespace MvPolynomial

open InnerProductSpace Polynomial

/-- Unified spherical addition formula across all ambient dimensions `2 ≤ d`. -/
theorem zonalHarmonic_apply_eq_zonalGegenbauerPoly {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    (ξ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (zonalHarmonic n ξ : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) η =
      (zonalGegenbauerPoly (((d : ℝ) - 2) / 2) n).eval
        (@inner ℝ _ _ (η : EuclideanSpace ℝ (Fin d)) (ξ : EuclideanSpace ℝ (Fin d))) := by
  rw [zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly hd n ξ η]
  rcases eq_or_lt_of_le hd with rfl | hd3
  · rw [show (((2 : ℕ) : ℝ) - 2) / 2 = 0 by norm_num]
    rcases n with _ | k
    · rw [finrank_harmonicSubmodule_of_le_one (Nat.zero_le 1), Fintype.card_fin]
      simp [sphericalGegenbauerPoly_zero, zonalGegenbauerPoly_zero]
    · have hfr : Module.finrank ℝ (harmonicSubmodule (Fin 2) ℝ (k + 1)) = 2 := by
        rcases k with _ | e
        · rw [finrank_harmonicSubmodule_of_le_one le_rfl, Fintype.card_fin,
            Nat.multichoose_one_right]
        · rw [finrank_harmonicSubmodule_add_two e, Fintype.card_fin, Nat.multichoose_eq,
            Nat.multichoose_eq, show 2 + (e + 2) - 1 = (e + 2) + 1 by omega,
            show 2 + e - 1 = e + 1 by omega, Nat.choose_succ_self_right,
            Nat.choose_succ_self_right]; omega
      rw [hfr, sphericalGegenbauerPoly_two_dim_eq_chebyshevT, zonalGegenbauerPoly_zero_param_succ]
      simp
  · obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    have hm : 2 ≤ m := by omega
    set b : ℝ := (((m + 1 : ℕ) : ℝ) - 2) / 2
    have hb_eq : ((m : ℝ) - 1) / 2 = b := by dsimp only [b]; push_cast; ring
    have hb_pos : 0 < b := by rw [← hb_eq]; linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
    rw [finrank_harmonicSubmodule_fin_succ_eq_eval_one_gegenbauerPoly hm n,
      sphericalGegenbauerPoly_eq_C_mul_gegenbauerPoly ℝ (by omega : 3 ≤ m + 1) n,
      show (((m + 1 : ℕ) : ℝ) - 2) / 2 = b from rfl, hb_eq,
      zonalGegenbauerPoly_eq_gegenbauerPoly hb_pos n,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C]
    set G1 := (gegenbauerPoly ℝ b n).eval 1
    have hev_ne : G1 ≠ 0 := (eval_one_gegenbauerPoly_pos hb_pos n).ne'
    have hm1_ne : (m : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
    have hcoeff : ((2 * (n : ℝ) + (m : ℝ) - 1) / ((m : ℝ) - 1) * G1) * (1 / G1) =
        ((n : ℝ) + b) / b := by rw [← hb_eq]; field_simp [hev_ne, hm1_ne]; ring
    linear_combination (gegenbauerPoly ℝ b n).eval
      (@inner ℝ _ _ (η : EuclideanSpace ℝ (Fin (m + 1))) (ξ : EuclideanSpace ℝ (Fin (m + 1)))) *
      hcoeff

end MvPolynomial

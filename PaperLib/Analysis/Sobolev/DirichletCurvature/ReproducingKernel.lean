module

public import PaperLib.Analysis.Sobolev.DirichletCurvature.GreenIsometry

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Reproducing Kernel Structure and Explicit Cubic Green Kernel

This module establishes the explicit piecewise cubic reproducing kernel $G_{a,b}$ of the
homogeneous Dirichlet curvature Hilbert space `DirichletCurvature.DirichletCurvatureSpace a b hab`
($W([a, b])$ for $a < b$), identifies Mathlib's `RKHS.eval` and `RKHS.kerFun` with
`reproducingElem`, and derives the diagonal norm formula.

## Main declarations

* Reproducing kernel Hilbert space:
  `DirichletCurvature.reproducingKernel`, `DirichletCurvature.reproducingKernel_def`,
  `DirichletCurvature.reproducingKernel_symm`,
  `DirichletCurvature.DirichletCurvatureSpace.reproducingElem`,
  `DirichletCurvature.DirichletCurvatureSpace.inner_reproducingElem`,
  `DirichletCurvature.DirichletCurvatureSpace.evalCLM_eq_innerSL`,
  `DirichletCurvature.DirichletCurvatureSpace.rkhs_eval_eq_evalCLM`,
  `DirichletCurvature.DirichletCurvatureSpace.kerFun_apply_one`,
  `DirichletCurvature.DirichletCurvatureSpace.reproducingKernel_eq_integral`,
  `DirichletCurvature.DirichletCurvatureSpace.reproducingElem_apply`,
  `DirichletCurvature.DirichletCurvatureSpace.reproducingKernel_diag`,
  `DirichletCurvature.DirichletCurvatureSpace.norm_reproducingElem_sq`,
  `DirichletCurvature.DirichletCurvatureSpace.norm_eval_sq`.

## References

* Patricia Díaz de Alba, Luisa Fermo, Federica Pes, Giuseppe Rodriguez, *Regularized
  minimal-norm solution of an overdetermined system of first kind integral equations*,
  arXiv:2201.12054 (2022) (source licensed under CC BY 4.0).
-/

public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace DirichletCurvature

/-! ### Reproducing kernel Hilbert space structure and explicit cubic Green kernel -/

section RKHS

/-- Explicit piecewise cubic reproducing kernel $G_{a,b}(y, t)$ of $W([a, b])$ on $[a, b]^2$. -/
@[expose]
def reproducingKernel (a b y t : ℝ) : ℝ :=
  if a ≤ y ∧ y ≤ b ∧ a ≤ t ∧ t ≤ b then
    if t ≤ y then
      (a - t) * (b - y) / (6 * (b - a)) * ((t - a) ^ 2 + (y - b) ^ 2 - (b - a) ^ 2)
    else
      (a - y) * (b - t) / (6 * (b - a)) * ((y - a) ^ 2 + (t - b) ^ 2 - (b - a) ^ 2)
  else 0

/-- Definitional unfolding of `reproducingKernel`. -/
theorem reproducingKernel_def (a b y t : ℝ) :
    reproducingKernel a b y t =
      if a ≤ y ∧ y ≤ b ∧ a ≤ t ∧ t ≤ b then
        if t ≤ y then
          (a - t) * (b - y) / (6 * (b - a)) * ((t - a) ^ 2 + (y - b) ^ 2 - (b - a) ^ 2)
        else
          (a - y) * (b - t) / (6 * (b - a)) * ((y - a) ^ 2 + (t - b) ^ 2 - (b - a) ^ 2)
      else 0 := rfl

/-- Symmetry `reproducingKernel a b y t = reproducingKernel a b t y`. -/
theorem reproducingKernel_symm (a b y t : ℝ) :
    reproducingKernel a b y t = reproducingKernel a b t y := by
  simp only [reproducingKernel]
  by_cases hy : a ≤ y ∧ y ≤ b <;> by_cases ht : a ≤ t ∧ t ≤ b
  · simp only [hy, ht, and_self, ↓reduceIte]
    rcases lt_trichotomy t y with hlt | rfl | hgt
    · simp [hlt.le, not_le.mpr hlt]
    · simp
    · simp [not_le.mpr hgt, hgt.le]
  · simp [show ¬(a ≤ y ∧ y ≤ b ∧ a ≤ t ∧ t ≤ b) from fun h ↦ ht ⟨h.2.2.1, h.2.2.2⟩,
      show ¬(a ≤ t ∧ t ≤ b ∧ a ≤ y ∧ y ≤ b) from fun h ↦ ht ⟨h.1, h.2.1⟩]
  · simp [show ¬(a ≤ y ∧ y ≤ b ∧ a ≤ t ∧ t ≤ b) from fun h ↦ hy ⟨h.1, h.2.1⟩,
      show ¬(a ≤ t ∧ t ≤ b ∧ a ≤ y ∧ y ≤ b) from fun h ↦ hy ⟨h.2.2.1, h.2.2.2⟩]
  · simp [show ¬(a ≤ y ∧ y ≤ b ∧ a ≤ t ∧ t ≤ b) from fun h ↦ hy ⟨h.1, h.2.1⟩,
      show ¬(a ≤ t ∧ t ≤ b ∧ a ≤ y ∧ y ≤ b) from fun h ↦ hy ⟨h.2.2.1, h.2.2.2⟩]

private lemma integral_quad_poly (c0 c1 c2 u v : ℝ) :
    ∫ z in u..v, (c0 + c1 * z + c2 * z ^ 2) =
      c0 * (v - u) + c1 * (v ^ 2 - u ^ 2) / 2 + c2 * (v ^ 3 - u ^ 3) / 3 := by
  have h0 : IntervalIntegrable (fun _ : ℝ ↦ c0) volume u v := intervalIntegrable_const
  have h1 : IntervalIntegrable (fun z : ℝ ↦ c1 * z) volume u v :=
    (continuous_const.mul continuous_id).intervalIntegrable u v
  have h2 : IntervalIntegrable (fun z : ℝ ↦ c2 * z ^ 2) volume u v :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable u v
  rw [intervalIntegral.integral_add (h0.add h1) h2, intervalIntegral.integral_add h0 h1,
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

private lemma integral_greenSecondKernel_mul_of_le {a b t y : ℝ} (hab : a < b)
    (ht : t ∈ Icc a b) (hy : y ∈ Icc a b) (hty : t ≤ y) :
    (∫ z in a..b, greenSecondKernel a b y z * greenSecondKernel a b t z) =
      (a - t) * (b - y) / (6 * (b - a)) * ((t - a) ^ 2 + (y - b) ^ 2 - (b - a) ^ 2) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hint_full : IntervalIntegrable
      (fun z ↦ greenSecondKernel a b y z * greenSecondKernel a b t z) volume a b :=
    ((continuousOn_greenSecondKernel_snd a b y).mul
      (continuousOn_greenSecondKernel_snd a b t)).intervalIntegrable_of_Icc hab.le
  have hint_at := hint_full.mono_set
    (by rw [uIcc_of_le ht.1, uIcc_of_le hab.le]; exact Icc_subset_Icc le_rfl ht.2)
  have hint_ty := hint_full.mono_set
    (by rw [uIcc_of_le hty, uIcc_of_le hab.le]; exact Icc_subset_Icc ht.1 hy.2)
  have hint_yb := hint_full.mono_set
    (by rw [uIcc_of_le hy.2, uIcc_of_le hab.le]; exact Icc_subset_Icc hy.1 le_rfl)
  have hint_ay := hint_full.mono_set
    (by rw [uIcc_of_le hy.1, uIcc_of_le hab.le]; exact Icc_subset_Icc le_rfl hy.2)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_ay hint_yb,
    ← intervalIntegral.integral_add_adjacent_intervals hint_at hint_ty]
  have hI1 : (∫ z in a..t, greenSecondKernel a b y z * greenSecondKernel a b t z) =
      (b - y) * (b - t) / (b - a) ^ 2 * ((t - a) ^ 3 / 3) := by
    have hc : EqOn (fun z ↦ greenSecondKernel a b y z * greenSecondKernel a b t z)
        (fun z ↦ (b - y) * (b - t) / (b - a) ^ 2 *
          (a ^ 2 + (-2 * a) * z + 1 * z ^ 2)) (uIcc a t) := fun z hz ↦ by
      rw [uIcc_of_le ht.1] at hz
      have hz_ab : z ∈ Icc a b := ⟨hz.1, hz.2.trans ht.2⟩
      dsimp only
      rw [greenSecondKernel_eq_of_ge hy hz_ab (hz.2.trans hty),
        greenSecondKernel_eq_of_ge ht hz_ab hz.2]
      field_simp [hba]; ring
    rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const_mul, integral_quad_poly]
    ring
  have hI2 : (∫ z in t..y, greenSecondKernel a b y z * greenSecondKernel a b t z) =
      (b - y) * (t - a) / (b - a) ^ 2 *
        (-a * b * (y - t) + (a + b) * (y ^ 2 - t ^ 2) / 2 - (y ^ 3 - t ^ 3) / 3) := by
    have hc : EqOn (fun z ↦ greenSecondKernel a b y z * greenSecondKernel a b t z)
        (fun z ↦ (b - y) * (t - a) / (b - a) ^ 2 *
          ((-a * b) + (a + b) * z + (-1) * z ^ 2)) (uIcc t y) := fun z hz ↦ by
      rw [uIcc_of_le hty] at hz
      have hz_ab : z ∈ Icc a b := ⟨ht.1.trans hz.1, hz.2.trans hy.2⟩
      dsimp only
      rw [greenSecondKernel_eq_of_ge hy hz_ab hz.2,
        greenSecondKernel_eq_of_le ht hz_ab hz.1]
      field_simp [hba]; ring
    rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const_mul, integral_quad_poly]
    ring
  have hI3 : (∫ z in y..b, greenSecondKernel a b y z * greenSecondKernel a b t z) =
      (y - a) * (t - a) / (b - a) ^ 2 * ((b - y) ^ 3 / 3) := by
    have hc : EqOn (fun z ↦ greenSecondKernel a b y z * greenSecondKernel a b t z)
        (fun z ↦ (y - a) * (t - a) / (b - a) ^ 2 *
          (b ^ 2 + (-2 * b) * z + 1 * z ^ 2)) (uIcc y b) := fun z hz ↦ by
      rw [uIcc_of_le hy.2] at hz
      have hz_ab : z ∈ Icc a b := ⟨hy.1.trans hz.1, hz.2⟩
      dsimp only
      rw [greenSecondKernel_eq_of_le hy hz_ab hz.1,
        greenSecondKernel_eq_of_le ht hz_ab (hty.trans hz.1)]
      field_simp [hba]; ring
    rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const_mul, integral_quad_poly]
    ring
  rw [hI1, hI2, hI3]
  field_simp [hba]
  ring

namespace DirichletCurvatureSpace

variable {a b : ℝ} {hab : a < b}

/-- The reproducing kernel element $G_{a,b}(y, \cdot) = S_{a,b}(K_{a,b}(y, \cdot)) \in W([a, b])$
representing point evaluation at $y \in [a, b]$. -/
@[expose]
def reproducingElem (a b : ℝ) (hab : a < b) (y : Icc a b) : DirichletCurvatureSpace a b hab :=
  greenSolve a b hab (greenSecondKernelLp a b hab y)

/-- Definitional unfolding of `reproducingElem`. -/
theorem reproducingElem_def (a b : ℝ) (hab : a < b) (y : Icc a b) :
    reproducingElem a b hab y = greenSolve a b hab (greenSecondKernelLp a b hab y) := rfl

@[simp]
theorem secondDerivLp_reproducingElem (y : Icc a b) :
    (reproducingElem a b hab y).secondDerivLp = greenSecondKernelLp a b hab y :=
  secondDerivLp_greenSolve _

/-- **Reproducing property**: `⟪reproducingElem a b hab y, f⟫_ℝ = f y` for all
`f : DirichletCurvatureSpace a b hab` and `y : Icc a b`. -/
@[simp]
theorem inner_reproducingElem (y : Icc a b) (f : DirichletCurvatureSpace a b hab) :
    ⟪reproducingElem a b hab y, f⟫_ℝ = f y := by
  change ⟪(reproducingElem a b hab y).secondDerivLp, f.secondDerivLp⟫_ℝ = f y
  rw [secondDerivLp_reproducingElem, ← apply_eq_inner_greenSecondKernelLp]

/-- Identification `evalCLM a b hab y = innerSL ℝ (reproducingElem a b hab y)`. -/
theorem evalCLM_eq_innerSL (y : Icc a b) :
    evalCLM a b hab y = innerSL ℝ (reproducingElem a b hab y) := by
  ext f
  rw [evalCLM_apply, innerSL_apply_apply, inner_reproducingElem]

/-- Point evaluation `RKHS.eval` on `DirichletCurvatureSpace a b hab` agrees with `evalCLM`. -/
@[simp]
theorem rkhs_eval_eq_evalCLM (y : Icc a b) :
    RKHS.eval (DirichletCurvatureSpace a b hab) y = evalCLM a b hab y := by
  ext f
  rw [RKHS.eval_def, ContinuousLinearMap.comp_apply]
  exact ContinuousLinearMap.pi_apply (evalCLM a b hab) f y

/-- Identification of `RKHS.kerFun (DirichletCurvatureSpace a b hab) y 1` with
`reproducingElem a b hab y`. -/
@[simp]
theorem kerFun_apply_one (y : Icc a b) :
    RKHS.kerFun (DirichletCurvatureSpace a b hab) y 1 = reproducingElem a b hab y := by
  refine ext_inner_right ℝ fun f ↦ ?_
  rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one,
    ← RKHS.eval_apply, rkhs_eval_eq_evalCLM, evalCLM_apply, inner_reproducingElem]

/-- Integral representation of `reproducingKernel` on `[a, b] × [a, b]`. -/
theorem reproducingKernel_eq_integral (hab : a < b) (y t : Icc a b) :
    reproducingKernel a b y t =
      ∫ z in a..b, greenSecondKernel a b y z * greenSecondKernel a b t z := by
  by_cases hty : (t : ℝ) ≤ y
  · rw [integral_greenSecondKernel_mul_of_le hab t.property y.property hty]
    simp [reproducingKernel, y.property.1, y.property.2, t.property.1, t.property.2, hty]
  · have hyt : (y : ℝ) ≤ t := le_of_not_ge hty
    have hcomm : (fun z ↦ greenSecondKernel a b (y : ℝ) z * greenSecondKernel a b (t : ℝ) z) =
        fun z ↦ greenSecondKernel a b (t : ℝ) z * greenSecondKernel a b (y : ℝ) z := by
      ext z; ring
    rw [hcomm, integral_greenSecondKernel_mul_of_le hab y.property t.property hyt]
    simp [reproducingKernel, y.property.1, y.property.2, t.property.1, t.property.2, hty]

/-- Closed-form evaluation `reproducingElem a b hab y t = reproducingKernel a b y t`. -/
@[simp]
theorem reproducingElem_apply (y t : Icc a b) :
    reproducingElem a b hab y t = reproducingKernel a b y t := by
  rw [← inner_reproducingElem t (reproducingElem a b hab y), reproducingKernel_eq_integral hab]
  change ⟪(reproducingElem a b hab t).secondDerivLp,
    (reproducingElem a b hab y).secondDerivLp⟫_ℝ = _
  rw [secondDerivLp_reproducingElem, secondDerivLp_reproducingElem, L2.inner_def]
  have hcongr :
      (fun z ↦ ⟪greenSecondKernelLp a b hab t z, greenSecondKernelLp a b hab y z⟫_ℝ)
        =ᵐ[volume.restrict (Icc a b)]
        fun z ↦ greenSecondKernel a b y z * greenSecondKernel a b t z := by
    filter_upwards [coeFn_greenSecondKernelLp a b hab t,
      coeFn_greenSecondKernelLp a b hab y] with z hzt hzy
    rw [RCLike.inner_apply, conj_trivial, hzt, hzy]
  rw [integral_congr_ae hcongr, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab.le]

/-- Diagonal evaluation `reproducingKernel a b y y = (y - a) ^ 2 * (b - y) ^ 2 / (3 * (b - a))`
for `y ∈ [a, b]` and `a < b`. -/
theorem reproducingKernel_diag (hab : a < b) {y : ℝ} (hy : y ∈ Icc a b) :
    reproducingKernel a b y y = (y - a) ^ 2 * (b - y) ^ 2 / (3 * (b - a)) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  simp only [reproducingKernel, hy.1, hy.2, and_self, le_rfl, ↓reduceIte]
  field_simp [hba]
  ring

/-- Squared norm of the reproducing kernel element `reproducingElem a b hab y`. -/
theorem norm_reproducingElem_sq (y : Icc a b) :
    ‖reproducingElem a b hab y‖ ^ 2 = ((y : ℝ) - a) ^ 2 * (b - y) ^ 2 / (3 * (b - a)) := by
  rw [← real_inner_self_eq_norm_sq, inner_reproducingElem, reproducingElem_apply,
    reproducingKernel_diag hab y.property]

/-- Squared operator norm of point evaluation `RKHS.eval (DirichletCurvatureSpace a b hab) y`. -/
theorem norm_eval_sq (y : Icc a b) :
    ‖RKHS.eval (DirichletCurvatureSpace a b hab) y‖ ^ 2 =
      ((y : ℝ) - a) ^ 2 * (b - y) ^ 2 / (3 * (b - a)) := by
  rw [rkhs_eval_eq_evalCLM, evalCLM_eq_innerSL, innerSL_apply_norm, norm_reproducingElem_sq]

end DirichletCurvatureSpace

end RKHS

end DirichletCurvature

module

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Data.Nat.DoubleFactorial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.Distributions.GaussianSign
import PaperLib.Probability.Malliavin.IsonormalChaos.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# ReLU Arc-Cosine Kernel and Gaussian Inner-Product Kernel

Develops the scalar first-order ReLU arc-cosine kernel `Real.reluArcKernel` on `[-1, 1]`, its
derivative, strict monotonicity, boundedness, and convergent nonnegative Taylor expansion with
coefficients `Real.reluKernelCoeff`, together with the Gaussian inner-product ReLU kernel
`ProbabilityTheory.reluGaussianKernel` on finite-dimensional real inner product spaces.

## Main declarations

* Scalar arc-cosine kernel (`Real`): `Real.reluArcKernel`, `Real.reluArcKernel_def`,
  `Real.reluArcKernel_one`, `Real.reluArcKernel_neg_one`, `Real.reluArcKernel_zero`,
  `Real.continuous_reluArcKernel`, `Real.hasDerivAt_reluArcKernel`,
  `Real.strictMonoOn_reluArcKernel`, `Real.reluArcKernel_nonneg_of_mem_Icc`,
  `Real.reluArcKernel_le_half_of_mem_Icc`, `Real.abs_reluArcKernel_le_half_of_mem_Icc`.
* Taylor coefficients and power series (`Real`): `Real.reluKernelCoeff`,
  `Real.reluKernelCoeff_def`, `Real.reluKernelCoeff_zero`, `Real.reluKernelCoeff_succ`,
  `Real.reluKernelCoeff_nonneg`, `Real.summable_reluKernelCoeff`,
  `Real.hasSum_reluArcKernel_Icc`, `Real.reluArcKernel_eq_tsum_of_mem_Icc`,
  `Real.tsum_reluKernelCoeff`.
* Gaussian ReLU kernel (`ProbabilityTheory`): `ProbabilityTheory.reluGaussianKernel`,
  `ProbabilityTheory.reluGaussianKernel_def`, `ProbabilityTheory.reluGaussianKernel_comm`,
  `ProbabilityTheory.memLp_relu_inner_stdGaussian`,
  `ProbabilityTheory.integrable_relu_inner_mul_relu_inner_stdGaussian`,
  `ProbabilityTheory.reluGaussianKernel_eq_reluArcKernel_of_norm_eq_one`,
  `ProbabilityTheory.reluGaussianKernel_eq_smul`,
  `ProbabilityTheory.posSemidef_reluGaussianKernel_matrix`,
  `ProbabilityTheory.dotProduct_eq_zero_of_reluGaussianKernel_mulVec_eq_zero`,
  `ProbabilityTheory.reluGaussianKernel_fin_two_collinear`,
  `ProbabilityTheory.reluGaussianKernel_fin_two_orth`.

## References

* Mohammad Hossein Amani, Simone Bombari, Marco Mondelli, Rattana Pukdee, Stefano Rini, *Sharp
  asymptotics on the compression of two-layer neural networks*, arXiv:2205.08199 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped InnerProductSpace Matrix Nat Polynomial Topology

namespace Real

/-- The first-order arc-cosine kernel associated with the ReLU activation:
`reluArcKernel α = (√(1 - α ^ 2) + α * (π - arccos α)) / (2 * π)`. -/
def reluArcKernel (α : ℝ) : ℝ :=
  (Real.sqrt (1 - α ^ 2) + α * (Real.pi - Real.arccos α)) / (2 * Real.pi)

/-- Definitional expansion of `Real.reluArcKernel`. -/
theorem reluArcKernel_def (α : ℝ) :
    reluArcKernel α = (Real.sqrt (1 - α ^ 2) + α * (Real.pi - Real.arccos α)) / (2 * Real.pi) := by
  rfl

/-- Endpoint value `Real.reluArcKernel 1 = 1 / 2`. -/
@[simp] theorem reluArcKernel_one : reluArcKernel 1 = 1 / 2 := by
  rw [reluArcKernel_def]
  simp only [one_pow, sub_self, Real.sqrt_zero, Real.arccos_one, sub_zero, one_mul, zero_add]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp

/-- Endpoint value `Real.reluArcKernel (-1) = 0`. -/
@[simp] theorem reluArcKernel_neg_one : reluArcKernel (-1) = 0 := by
  rw [reluArcKernel_def]; simp [Real.arccos_neg_one]

/-- Center value `Real.reluArcKernel 0 = (2 * Real.pi)⁻¹`. -/
@[simp] theorem reluArcKernel_zero : reluArcKernel 0 = (2 * Real.pi)⁻¹ := by
  rw [reluArcKernel_def]; simp

/-- Global continuity of `Real.reluArcKernel`. -/
theorem continuous_reluArcKernel : Continuous reluArcKernel := by
  rw [show reluArcKernel = fun α : ℝ ↦
      (Real.sqrt (1 - α ^ 2) + α * (Real.pi - Real.arccos α)) / (2 * Real.pi) from
    funext reluArcKernel_def]; fun_prop

/-- Exact derivative of `Real.reluArcKernel` on the open interval `(-1, 1)`. -/
theorem hasDerivAt_reluArcKernel {α : ℝ} (hα : α ∈ Set.Ioo (-1) 1) :
    HasDerivAt reluArcKernel ((Real.pi - Real.arccos α) / (2 * Real.pi)) α := by
  have hpos : 0 < 1 - α ^ 2 := by nlinarith [hα.1, hα.2]
  have hsqrt_ne : Real.sqrt (1 - α ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (0 - 2 * α) α :=
    (hasDerivAt_const α (1 : ℝ)).sub (by simpa using hasDerivAt_pow 2 α)
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2))
      ((1 / (2 * Real.sqrt (1 - α ^ 2))) * (0 - 2 * α)) α :=
    (Real.hasDerivAt_sqrt hpos.ne').comp α hsq
  have hpi_sub : HasDerivAt (fun x : ℝ ↦ Real.pi - Real.arccos x)
      (0 - -(1 / Real.sqrt (1 - α ^ 2))) α :=
    (hasDerivAt_const α Real.pi).sub (Real.hasDerivAt_arccos hα.1.ne' hα.2.ne)
  have hprod : HasDerivAt (fun x : ℝ ↦ x * (Real.pi - Real.arccos x))
      (1 * (Real.pi - Real.arccos α) + α * (0 - -(1 / Real.sqrt (1 - α ^ 2)))) α :=
    (hasDerivAt_id α).mul hpi_sub
  refine ((hsqrt.add hprod).div_const (2 * Real.pi)).congr_deriv ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring

/-- `Real.reluArcKernel` is strictly increasing on `[-1, 1]`. -/
theorem strictMonoOn_reluArcKernel : StrictMonoOn reluArcKernel (Set.Icc (-1) 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc (-1) 1)
    continuous_reluArcKernel.continuousOn
    (f' := fun α ↦ (Real.pi - Real.arccos α) / (2 * Real.pi)) ?_ ?_
  · intro α hα; rw [interior_Icc] at hα; exact (hasDerivAt_reluArcKernel hα).hasDerivWithinAt
  · intro α hα; rw [interior_Icc] at hα
    exact div_pos (sub_pos.mpr (Real.arccos_neg_one ▸
      Real.strictAntiOn_arccos ⟨le_rfl, by norm_num⟩ ⟨hα.1.le, hα.2.le⟩ hα.1)) Real.two_pi_pos

/-- Nonnegativity of `Real.reluArcKernel` on `[-1, 1]`. -/
theorem reluArcKernel_nonneg_of_mem_Icc {α : ℝ} (hα : α ∈ Set.Icc (-1) 1) :
    0 ≤ reluArcKernel α := by
  simpa only [reluArcKernel_neg_one] using
    strictMonoOn_reluArcKernel.monotoneOn ⟨le_rfl, by norm_num⟩ hα hα.1

/-- Upper bound `Real.reluArcKernel α ≤ 1 / 2` on `[-1, 1]`. -/
theorem reluArcKernel_le_half_of_mem_Icc {α : ℝ} (hα : α ∈ Set.Icc (-1) 1) :
    reluArcKernel α ≤ 1 / 2 := by
  simpa only [reluArcKernel_one] using
    strictMonoOn_reluArcKernel.monotoneOn hα ⟨by norm_num, le_rfl⟩ hα.2

/-- Absolute bound `|Real.reluArcKernel α| ≤ 1 / 2` on `[-1, 1]`. -/
theorem abs_reluArcKernel_le_half_of_mem_Icc {α : ℝ} (hα : α ∈ Set.Icc (-1) 1) :
    |reluArcKernel α| ≤ 1 / 2 := by
  rw [abs_of_nonneg (reluArcKernel_nonneg_of_mem_Icc hα)]; exact reluArcKernel_le_half_of_mem_Icc hα

/-- Taylor coefficients of `Real.reluArcKernel α - (1 / (2 * π) + (1 / 4) * α)` in powers of
`α ^ (2 * k)`: `reluKernelCoeff 0 = 0` and
`reluKernelCoeff k = ((2 * k - 3)‼ : ℝ) ^ 2 / (2 * π * (2 * k)!)` for `k ≥ 1`. -/
def reluKernelCoeff (k : ℕ) : ℝ :=
  if k = 0 then 0
  else ((Int.doubleFactorial (2 * (k : ℤ) - 3) : ℝ) ^ 2) / (2 * Real.pi * ((2 * k)! : ℝ))

/-- Definitional expansion of `Real.reluKernelCoeff`. -/
theorem reluKernelCoeff_def (k : ℕ) :
    reluKernelCoeff k =
      if k = 0 then 0
      else ((Int.doubleFactorial (2 * (k : ℤ) - 3) : ℝ) ^ 2) /
        (2 * Real.pi * ((2 * k)! : ℝ)) := by rfl

/-- Zero-index value `Real.reluKernelCoeff 0 = 0`. -/
@[simp] theorem reluKernelCoeff_zero : reluKernelCoeff 0 = 0 := by rfl

/-- Successor formula for `Real.reluKernelCoeff (m + 1)`. -/
theorem reluKernelCoeff_succ (m : ℕ) :
    reluKernelCoeff (m + 1) =
      ((Int.doubleFactorial (2 * (m : ℤ) - 1) : ℝ) ^ 2) /
        (2 * Real.pi * ((2 * (m + 1))! : ℝ)) := by
  rw [reluKernelCoeff_def, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m),
    show (2 * ((m + 1 : ℕ) : ℤ) - 3) = 2 * (m : ℤ) - 1 by push_cast; ring]

/-- Every Taylor coefficient `Real.reluKernelCoeff k` is nonnegative. -/
theorem reluKernelCoeff_nonneg (k : ℕ) : 0 ≤ reluKernelCoeff k := by
  rw [reluKernelCoeff_def]; split_ifs <;> positivity

private lemma multichoose_half_eq (m : ℕ) :
    Ring.multichoose (1 / 2 : ℝ) m =
      (Int.doubleFactorial (2 * (m : ℤ) - 1) : ℝ) / (2 ^ m * (m ! : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm0_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    have hpoch := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℝ) (m + 1)
    have hpoch_m := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℝ) m
    rw [nsmul_eq_mul] at hpoch hpoch_m
    rw [ascPochhammer_succ_right, Polynomial.smeval_mul, ← hpoch_m] at hpoch
    have hsm : (Polynomial.X + (m : ℕ[X])).smeval (1 / 2 : ℝ) = (2 * (m : ℝ) + 1) / 2 := by
      rw [← Polynomial.C_eq_natCast, Polynomial.smeval_add, Polynomial.smeval_X,
        Polynomial.smeval_C, pow_one, pow_zero, nsmul_eq_mul, mul_one]; push_cast; ring
    rw [hsm,
      show (((m + 1)! : ℕ) : ℝ) = ((m : ℝ) + 1) * (m ! : ℝ) by
        rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring] at hpoch
    have hstep : Ring.multichoose (1 / 2 : ℝ) (m + 1) =
        ((2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1))) * Ring.multichoose (1 / 2 : ℝ) m := by
      have h1 : (((m : ℝ) + 1) * (m ! : ℝ)) * (Ring.multichoose (1 / 2 : ℝ) (m + 1) -
          ((2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1))) * Ring.multichoose (1 / 2 : ℝ) m) = 0 := by
        rw [show (((m : ℝ) + 1) * (m ! : ℝ)) * (Ring.multichoose (1 / 2 : ℝ) (m + 1) -
            ((2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1))) * Ring.multichoose (1 / 2 : ℝ) m) =
            (((m : ℝ) + 1) * (m ! : ℝ)) * Ring.multichoose (1 / 2 : ℝ) (m + 1) -
              ((m ! : ℝ) * Ring.multichoose (1 / 2 : ℝ) m) * ((2 * (m : ℝ) + 1) / 2) by
          field_simp [hm1_ne]]
        exact sub_eq_zero.mpr hpoch
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero hm1_ne hm0_ne))
    rw [hstep, ih, show 2 * ((m + 1 : ℕ) : ℤ) - 1 = (2 * (m : ℤ) - 1) + 2 by push_cast; ring,
      Int.cast_doubleFactorial_add_two (R := ℝ) (n := 2 * (m : ℤ) - 1) (by omega),
      show ((2 * (m : ℤ) - 1 : ℤ) : ℝ) + 2 = 2 * (m : ℝ) + 1 by push_cast; ring,
      Nat.factorial_succ, Nat.cast_mul, pow_succ]
    push_cast; field_simp [hm0_ne]

private lemma reluKernelCoeff_succ_eq_multichoose (m : ℕ) :
    reluKernelCoeff (m + 1) =
      (2 * Real.pi)⁻¹ * Ring.multichoose (1 / 2 : ℝ) m /
        ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2)) := by
  rw [reluKernelCoeff_succ, multichoose_half_eq,
    show ((2 * (m + 1))! : ℝ) = ((2 * m)! : ℝ) * ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2)) by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring,
    Nat.cast_factorial_two_mul_eq_intDoubleFactorial (R := ℝ) m]
  have hdf_ne : (Int.doubleFactorial (2 * (m : ℤ) - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Int.doubleFactorial_ne_zero _)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hdf_ne, hpi, hm_ne, h1, h2]

private lemma hasSum_inv_sqrt_one_sub_sq {t : ℝ} (ht : |t| < 1) :
    HasSum (fun m : ℕ ↦ (2 * Real.pi)⁻¹ * Ring.multichoose (1 / 2 : ℝ) m * t ^ (2 * m))
      ((2 * Real.pi)⁻¹ / Real.sqrt (1 - t ^ 2)) := by
  have ht2 : |t ^ 2| < 1 := by rw [abs_pow]; nlinarith [abs_nonneg t]
  have hs := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := 1 / 2) ht2).mul_left
    (2 * Real.pi)⁻¹
  have hpow : ∀ m : ℕ, (2 * Real.pi)⁻¹ * (Ring.multichoose (1 / 2 : ℝ) m * (t ^ 2) ^ m) =
      (2 * Real.pi)⁻¹ * Ring.multichoose (1 / 2 : ℝ) m * t ^ (2 * m) := fun m ↦ by
    rw [← pow_mul, mul_assoc]
  simpa only [hpow, show (2 * Real.pi)⁻¹ * (1 / (1 - t ^ 2) ^ (1 / 2 : ℝ)) =
      (2 * Real.pi)⁻¹ / Real.sqrt (1 - t ^ 2) by rw [← Real.sqrt_eq_rpow]; ring] using hs

private lemma hasSum_arcsin_div_two_pi {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    HasSum
      (fun m : ℕ ↦
        (2 * Real.pi)⁻¹ * Ring.multichoose (1 / 2 : ℝ) m / (2 * (m : ℝ) + 1) * s ^ (2 * m + 1))
      ((2 * Real.pi)⁻¹ * Real.arcsin s) := by
  let c : ℕ → ℝ := fun m ↦ (2 * Real.pi)⁻¹ * Ring.multichoose (1 / 2 : ℝ) m
  have hc0 : ∀ m, 0 ≤ c m := fun m ↦ by dsimp only [c]; rw [multichoose_half_eq]; positivity
  have hsum_top := (hasSum_inv_sqrt_one_sub_sq (abs_lt.mpr ⟨by linarith, hs1⟩)).summable
  let F : ℕ → ℝ → ℝ := fun m t ↦ c m * t ^ (2 * m)
  have hF_int : ∀ m : ℕ, Integrable (F m) (volume.restrict (Set.Ioc 0 s)) := fun m ↦
    ((continuous_const.mul (continuous_pow (2 * m))).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hF_val : ∀ m : ℕ, ∫ t in Set.Ioc 0 s, F m t =
      c m / (2 * (m : ℝ) + 1) * s ^ (2 * m + 1) := fun m ↦ by
    rw [← intervalIntegral.integral_of_le hs0]
    have hd : ∀ t ∈ Set.uIcc 0 s,
        HasDerivAt (fun x : ℝ ↦ c m / (2 * (m : ℝ) + 1) * x ^ (2 * m + 1)) (F m t) t :=
      fun t _ ↦ by
        refine ((hasDerivAt_pow (2 * m + 1) t).const_mul
          (c m / (2 * (m : ℝ) + 1))).congr_deriv ?_
        have hden : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
        dsimp only [F]; push_cast; field_simp [hden]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul (continuous_pow (2 * m))).intervalIntegrable 0 s)]; simp
  have hF_norm : ∀ m : ℕ, ∫ t in Set.Ioc 0 s, ‖F m t‖ = ∫ t in Set.Ioc 0 s, F m t := fun m ↦
    setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
      Real.norm_of_nonneg (mul_nonneg (hc0 m) (pow_nonneg ht.1.le _))
  have hsum_norm : Summable (fun m ↦ ∫ t in Set.Ioc 0 s, ‖F m t‖) := by
    refine hsum_top.of_nonneg_of_le
      (fun m ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _) fun m ↦ ?_
    rw [hF_norm m, hF_val m]
    have h1 : c m / (2 * (m : ℝ) + 1) ≤ c m :=
      div_le_self (hc0 m) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have h2 : s ^ (2 * m + 1) ≤ s ^ (2 * m) := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hs0 _) hs1.le
    exact (mul_le_mul_of_nonneg_right h1 (pow_nonneg hs0 _)).trans
      (mul_le_mul_of_nonneg_left h2 (hc0 m))
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hsum_norm
  have hsum_terms : Summable (fun m : ℕ ↦ c m / (2 * (m : ℝ) + 1) * s ^ (2 * m + 1)) := by
    simpa only [hF_norm, hF_val] using hsum_norm
  have hval_tsum : (∑' m : ℕ, c m / (2 * (m : ℝ) + 1) * s ^ (2 * m + 1)) =
      (2 * Real.pi)⁻¹ * Real.arcsin s := by
    simp_rw [hF_val] at htsum; rw [htsum]
    have hcongr : (fun t : ℝ ↦ ∑' m : ℕ, F m t) =ᵐ[volume.restrict (Set.Ioc 0 s)]
        fun t : ℝ ↦ (2 * Real.pi)⁻¹ / Real.sqrt (1 - t ^ 2) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (hasSum_inv_sqrt_one_sub_sq
        (abs_lt.mpr ⟨by linarith [ht.1], ht.2.trans_lt hs1⟩)).tsum_eq
    rw [integral_congr_ae hcongr, ← intervalIntegral.integral_of_le hs0]
    have hcont : ContinuousOn (fun t : ℝ ↦ (2 * Real.pi)⁻¹ / Real.sqrt (1 - t ^ 2))
        (Set.uIcc 0 s) := by
      refine ContinuousOn.div continuousOn_const
        (continuousOn_const.sub (continuousOn_pow 2)).sqrt fun t ht ↦ ?_
      rw [Set.uIcc_of_le hs0] at ht
      exact (Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2, hs1])).ne'
    have hd : ∀ t ∈ Set.uIcc 0 s,
        HasDerivAt (fun x : ℝ ↦ (2 * Real.pi)⁻¹ * Real.arcsin x)
          ((2 * Real.pi)⁻¹ / Real.sqrt (1 - t ^ 2)) t := fun t ht ↦ by
      rw [Set.uIcc_of_le hs0] at ht
      exact ((Real.hasDerivAt_arcsin (by linarith [ht.1]) (by linarith [ht.2, hs1])).const_mul
        (2 * Real.pi)⁻¹).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]; simp
  exact hval_tsum ▸ hsum_terms.hasSum

private lemma hasSum_reluArcKernel_Ico {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    HasSum (fun k : ℕ ↦ reluKernelCoeff (k + 1) * α ^ (2 * (k + 1)))
      (reluArcKernel α - (1 / (2 * Real.pi) + (1 / 4) * α)) := by
  let c : ℕ → ℝ := fun m ↦ (2 * Real.pi)⁻¹ * Ring.multichoose (1 / 2 : ℝ) m
  have hc0 : ∀ m, 0 ≤ c m := fun m ↦ by dsimp only [c]; rw [multichoose_half_eq]; positivity
  have hsum_top := (hasSum_inv_sqrt_one_sub_sq (abs_lt.mpr ⟨by linarith, hα1⟩)).summable
  let G : ℕ → ℝ → ℝ := fun m s ↦ c m / (2 * (m : ℝ) + 1) * s ^ (2 * m + 1)
  have hG_int : ∀ m : ℕ, Integrable (G m) (volume.restrict (Set.Ioc 0 α)) := fun m ↦
    ((continuous_const.mul (continuous_pow (2 * m + 1))).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hG_val : ∀ m : ℕ, ∫ s in Set.Ioc 0 α, G m s =
      reluKernelCoeff (m + 1) * α ^ (2 * (m + 1)) := fun m ↦ by
    rw [← intervalIntegral.integral_of_le hα0]
    have hd : ∀ s ∈ Set.uIcc 0 α,
        HasDerivAt (fun x : ℝ ↦ reluKernelCoeff (m + 1) * x ^ (2 * (m + 1))) (G m s) s :=
      fun s _ ↦ by
        refine ((hasDerivAt_pow (2 * (m + 1)) s).const_mul
          (reluKernelCoeff (m + 1))).congr_deriv ?_
        rw [reluKernelCoeff_succ_eq_multichoose]
        have h1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
        have h2 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
        dsimp only [G, c]; rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
        push_cast; field_simp [h1, h2]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul (continuous_pow (2 * m + 1))).intervalIntegrable 0 α)]; simp
  have hG_norm : ∀ m : ℕ, ∫ s in Set.Ioc 0 α, ‖G m s‖ = ∫ s in Set.Ioc 0 α, G m s := fun m ↦
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
      Real.norm_of_nonneg (mul_nonneg (div_nonneg (hc0 m) (by positivity)) (pow_nonneg hs.1.le _))
  have hsum_norm : Summable (fun m ↦ ∫ s in Set.Ioc 0 α, ‖G m s‖) := by
    refine hsum_top.of_nonneg_of_le
      (fun m ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _) fun m ↦ ?_
    rw [hG_norm m, hG_val m, reluKernelCoeff_succ_eq_multichoose]
    have h1 : c m / ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2)) ≤ c m :=
      div_le_self (hc0 m) (by have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m; nlinarith)
    have h2 : α ^ (2 * (m + 1)) ≤ α ^ (2 * m) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hα0 _) (by nlinarith)
    exact (mul_le_mul_of_nonneg_right h1 (pow_nonneg hα0 _)).trans
      (mul_le_mul_of_nonneg_left h2 (hc0 m))
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hsum_norm
  have hsum_terms : Summable (fun m : ℕ ↦ reluKernelCoeff (m + 1) * α ^ (2 * (m + 1))) := by
    simpa only [hG_norm, hG_val] using hsum_norm
  have hval_tsum : (∑' m : ℕ, reluKernelCoeff (m + 1) * α ^ (2 * (m + 1))) =
      reluArcKernel α - (1 / (2 * Real.pi) + (1 / 4) * α) := by
    simp_rw [hG_val] at htsum; rw [htsum]
    have hcongr : (fun s : ℝ ↦ ∑' m : ℕ, G m s) =ᵐ[volume.restrict (Set.Ioc 0 α)]
        fun s : ℝ ↦ (2 * Real.pi)⁻¹ * Real.arcsin s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (hasSum_arcsin_div_two_pi hs.1.le (hs.2.trans_lt hα1)).tsum_eq
    rw [integral_congr_ae hcongr, ← intervalIntegral.integral_of_le hα0]
    let f : ℝ → ℝ := fun s ↦ reluArcKernel s - (1 / (2 * Real.pi) + (1 / 4) * s)
    have hd : ∀ s ∈ Set.uIcc 0 α, HasDerivAt f ((2 * Real.pi)⁻¹ * Real.arcsin s) s :=
      fun s hs ↦ by
        rw [Set.uIcc_of_le hα0] at hs
        have haff := (hasDerivAt_const s (1 / (2 * Real.pi))).add
          ((hasDerivAt_id s).const_mul (1 / 4))
        refine ((hasDerivAt_reluArcKernel ⟨by linarith [hs.1], hs.2.trans_lt hα1⟩).sub
          haff).congr_deriv ?_
        rw [Real.arccos_eq_pi_div_two_sub_arcsin]
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring
    have hf0 : f 0 = 0 := by simp [f]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul Real.continuous_arcsin).continuousOn.intervalIntegrable),
      hf0, sub_zero]
  exact hval_tsum ▸ hsum_terms.hasSum

private lemma hasSum_reluArcKernel_Ioo {α : ℝ} (hα : α ∈ Set.Ioo (-1) 1) :
    HasSum (fun k : ℕ ↦ reluKernelCoeff (k + 1) * α ^ (2 * (k + 1)))
      (reluArcKernel α - (1 / (2 * Real.pi) + (1 / 4) * α)) := by
  rcases le_total 0 α with h0 | h0
  · exact hasSum_reluArcKernel_Ico h0 hα.2
  · have heven : reluArcKernel (-α) - (1 / (2 * Real.pi) + (1 / 4) * (-α)) =
        reluArcKernel α - (1 / (2 * Real.pi) + (1 / 4) * α) := by
      rw [reluArcKernel_def, reluArcKernel_def, Real.arccos_neg, neg_sq]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring
    rw [← heven]
    refine (hasSum_reluArcKernel_Ico (neg_nonneg.mpr h0) (by linarith [hα.1])).congr_fun fun k ↦ ?_
    rw [pow_mul, pow_mul, neg_sq]

private lemma tendsto_one_sub_inv_add_two :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ) + 2)⁻¹) atTop (𝓝 (1 : ℝ)) := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  simpa using tendsto_const_nhds.sub hinv

private lemma one_sub_inv_add_two_mem_Ioo (n : ℕ) :
    1 - ((n : ℝ) + 2)⁻¹ ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact ⟨by linarith [inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2)],
    by linarith [inv_pos.mpr (by linarith : (0 : ℝ) < (n : ℝ) + 2)]⟩

/-- The sequence `k ↦ reluKernelCoeff (k + 1)` is summable. -/
theorem summable_reluKernelCoeff : Summable (fun k : ℕ ↦ reluKernelCoeff (k + 1)) := by
  refine summable_of_sum_range_le (c := 1 / 4 - 1 / (2 * Real.pi))
    (fun k ↦ reluKernelCoeff_nonneg (k + 1)) fun N ↦ ?_
  let r : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
  have hle : ∀ n : ℕ,
      (∑ k ∈ Finset.range N, reluKernelCoeff (k + 1) * (r n) ^ (2 * (k + 1))) ≤
        reluArcKernel (r n) - (1 / (2 * Real.pi) + (1 / 4) * r n) := fun n ↦ by
    have hs := hasSum_reluArcKernel_Ioo (one_sub_inv_add_two_mem_Ioo n)
    refine (hs.summable.sum_le_tsum (Finset.range N) fun k _ ↦ ?_).trans_eq hs.tsum_eq
    rw [pow_mul]; exact mul_nonneg (reluKernelCoeff_nonneg (k + 1)) (pow_nonneg (sq_nonneg _) _)
  let P : ℝ → ℝ := fun x ↦ ∑ k ∈ Finset.range N, reluKernelCoeff (k + 1) * x ^ (2 * (k + 1))
  have hP_cont : Continuous P := by dsimp only [P]; fun_prop
  have hleft := hP_cont.continuousAt.tendsto.comp tendsto_one_sub_inv_add_two
  rw [show P 1 = ∑ k ∈ Finset.range N, reluKernelCoeff (k + 1) by simp [P]] at hleft
  have hcont : Continuous (fun x : ℝ ↦ reluArcKernel x - (1 / (2 * Real.pi) + (1 / 4) * x)) :=
    continuous_reluArcKernel.sub (continuous_const.add (continuous_const.mul continuous_id))
  have hright : Tendsto (fun n : ℕ ↦ reluArcKernel (r n) - (1 / (2 * Real.pi) + (1 / 4) * r n))
      atTop (𝓝 (1 / 4 - 1 / (2 * Real.pi))) := by
    rw [← show reluArcKernel 1 - (1 / (2 * Real.pi) + (1 / 4) * 1) =
        1 / 4 - 1 / (2 * Real.pi) by rw [reluArcKernel_one]; ring]
    exact hcont.continuousAt.tendsto.comp tendsto_one_sub_inv_add_two
  exact le_of_tendsto_of_tendsto hleft hright (Eventually.of_forall hle)

/-- Power series convergence of `Real.reluArcKernel` on the closed interval `[-1, 1]`. -/
theorem hasSum_reluArcKernel_Icc {α : ℝ} (hα : α ∈ Set.Icc (-1) 1) :
    HasSum (fun k : ℕ ↦ reluKernelCoeff (k + 1) * α ^ (2 * (k + 1)))
      (reluArcKernel α - (1 / (2 * Real.pi) + (1 / 4) * α)) := by
  have hbd : ∀ (k : ℕ) {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
      ‖reluKernelCoeff (k + 1) * x ^ (2 * (k + 1))‖ ≤ reluKernelCoeff (k + 1) := fun k {x} hx ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (reluKernelCoeff_nonneg (k + 1)), abs_pow]
    exact mul_le_of_le_one_right (reluKernelCoeff_nonneg (k + 1))
      (pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx))
  have hsumm : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      Summable (fun k : ℕ ↦ reluKernelCoeff (k + 1) * x ^ (2 * (k + 1))) := fun x hx ↦
    summable_reluKernelCoeff.of_norm_bounded fun k ↦ hbd k hx
  have hcont_tsum : Continuous (fun x : Set.Icc (-1 : ℝ) 1 ↦
      ∑' k : ℕ, reluKernelCoeff (k + 1) * (x : ℝ) ^ (2 * (k + 1))) :=
    continuous_tsum (fun k ↦ by fun_prop) summable_reluKernelCoeff fun k x ↦ hbd k x.property
  have h_one : ∑' k : ℕ, reluKernelCoeff (k + 1) * (1 : ℝ) ^ (2 * (k + 1)) =
      reluArcKernel 1 - (1 / (2 * Real.pi) + (1 / 4) * 1) := by
    let r : ℕ → Set.Icc (-1 : ℝ) 1 := fun n ↦
      ⟨1 - ((n : ℝ) + 2)⁻¹, Ioo_subset_Icc_self (one_sub_inv_add_two_mem_Ioo n)⟩
    have hL := hcont_tsum.continuousAt.tendsto.comp
      (tendsto_subtype_rng.mpr tendsto_one_sub_inv_add_two :
        Tendsto r atTop (𝓝 ⟨1, by norm_num, le_rfl⟩))
    have hcont_f : Continuous (fun x : ℝ ↦
        reluArcKernel x - (1 / (2 * Real.pi) + (1 / 4) * x)) :=
      continuous_reluArcKernel.sub (continuous_const.add (continuous_const.mul continuous_id))
    have hR := hcont_f.continuousAt.tendsto.comp tendsto_one_sub_inv_add_two
    exact tendsto_nhds_unique (hL.congr fun n ↦
      (hasSum_reluArcKernel_Ioo (one_sub_inv_add_two_mem_Ioo n)).tsum_eq) hR
  rcases hα.1.eq_or_lt with h_neg | h_gt
  · rw [← h_neg]
    have hval : ∑' k : ℕ, reluKernelCoeff (k + 1) * (-1 : ℝ) ^ (2 * (k + 1)) =
        reluArcKernel (-1) - (1 / (2 * Real.pi) + (1 / 4) * (-1)) := by
      have hpow : (∑' k : ℕ, reluKernelCoeff (k + 1) * (-1 : ℝ) ^ (2 * (k + 1))) =
          ∑' k : ℕ, reluKernelCoeff (k + 1) * (1 : ℝ) ^ (2 * (k + 1)) :=
        tsum_congr fun k ↦ by rw [pow_mul, pow_mul, neg_sq, one_pow]
      rw [hpow, h_one, reluArcKernel_one, reluArcKernel_neg_one]; ring
    exact hval ▸ (hsumm (-1) ⟨le_rfl, by norm_num⟩).hasSum
  · rcases hα.2.eq_or_lt with h_pos | h_lt
    · rw [h_pos]; exact h_one ▸ (hsumm 1 ⟨by norm_num, le_rfl⟩).hasSum
    · exact hasSum_reluArcKernel_Ioo ⟨h_gt, h_lt⟩

/-- Closed-form Taylor series representation of `Real.reluArcKernel` on `[-1, 1]`. -/
theorem reluArcKernel_eq_tsum_of_mem_Icc {α : ℝ} (hα : α ∈ Set.Icc (-1) 1) :
    reluArcKernel α = 1 / (2 * Real.pi) + (1 / 4) * α +
      ∑' k : ℕ, reluKernelCoeff (k + 1) * α ^ (2 * (k + 1)) := by
  linarith [(hasSum_reluArcKernel_Icc hα).tsum_eq]

/-- Total sum of the higher-order Taylor coefficients:
`∑' k : ℕ, reluKernelCoeff (k + 1) = 1 / 4 - 1 / (2 * Real.pi)`. -/
theorem tsum_reluKernelCoeff :
    ∑' k : ℕ, reluKernelCoeff (k + 1) = 1 / 4 - 1 / (2 * Real.pi) := by
  have h := reluArcKernel_eq_tsum_of_mem_Icc (α := 1) ⟨by norm_num, le_rfl⟩
  simp only [one_pow, mul_one, reluArcKernel_one] at h; linarith

end Real

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- The Gaussian inner-product ReLU kernel on a finite-dimensional real inner product space `E`:
`reluGaussianKernel u v = ∫ x : E, Real.relu ⟪u, x⟫_ℝ * Real.relu ⟪v, x⟫_ℝ ∂stdGaussian E`. -/
def reluGaussianKernel (u v : E) : ℝ :=
  ∫ x : E, Real.relu ⟪u, x⟫_ℝ * Real.relu ⟪v, x⟫_ℝ ∂stdGaussian E

/-- Definitional expansion of `ProbabilityTheory.reluGaussianKernel`. -/
theorem reluGaussianKernel_def (u v : E) :
    reluGaussianKernel u v =
      ∫ x : E, Real.relu ⟪u, x⟫_ℝ * Real.relu ⟪v, x⟫_ℝ ∂stdGaussian E := by rfl

/-- Symmetry of `ProbabilityTheory.reluGaussianKernel`. -/
theorem reluGaussianKernel_comm (u v : E) :
    reluGaussianKernel u v = reluGaussianKernel v u := by
  simp only [reluGaussianKernel_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)

section Borel

variable [BorelSpace E]

/-- For every `u : E`, `x ↦ Real.relu ⟪u, x⟫_ℝ` lies in `L²(stdGaussian E)`. -/
theorem memLp_relu_inner_stdGaussian (u : E) :
    MemLp (fun x : E ↦ Real.relu ⟪u, x⟫_ℝ) 2 (stdGaussian E) := by
  refine ((isIsonormalProcess_stdGaussian E).memLp u ENNReal.ofNat_ne_top).mono
    ((Real.continuous_relu.comp
      (continuous_const.inner continuous_id)).measurable.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [stdGaussianLinearObservable_apply, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.relu_nonneg _)]; exact Real.relu_le_abs ⟪u, x⟫_ℝ

/-- For all `u, v : E`, `x ↦ Real.relu ⟪u, x⟫_ℝ * Real.relu ⟪v, x⟫_ℝ` is integrable under
`stdGaussian E`. -/
theorem integrable_relu_inner_mul_relu_inner_stdGaussian (u v : E) :
    Integrable (fun x : E ↦ Real.relu ⟪u, x⟫_ℝ * Real.relu ⟪v, x⟫_ℝ) (stdGaussian E) :=
  (memLp_relu_inner_stdGaussian u).integrable_mul (memLp_relu_inner_stdGaussian v)

private lemma intervalIntegral_eq_zero_of_Ioo {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ∀ θ ∈ Set.Ioo a b, f θ = 0) : ∫ θ in a..b, f θ = 0 := by
  rw [intervalIntegral.integral_of_le hab, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    setIntegral_congr_fun measurableSet_Ioo hf]; simp

private lemma integral_sq_chiMeasure_finTwo :
    ∫ r : ℝ, r ^ 2 ∂TauCeti.Probability.chiMeasure
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) 1 = 2 := by
  rw [← TauCeti.Probability.stdGaussian_map_norm (EuclideanSpace ℝ (Fin 2)),
    integral_map continuous_norm.measurable.aemeasurable (continuous_pow 2).aestronglyMeasurable]
  let b₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let b₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hint : ∀ b : EuclideanSpace ℝ (Fin 2),
      Integrable (fun z ↦ ⟪b, z⟫_ℝ ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin 2))) := fun b ↦
    ((isIsonormalProcess_stdGaussian _).memLp b ENNReal.ofNat_ne_top).integrable_sq
  have hval : ∀ b : EuclideanSpace ℝ (Fin 2),
      ∫ z, ⟪b, z⟫_ℝ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) = ‖b‖ ^ 2 :=
    (isIsonormalProcess_stdGaussian _).integral_sq
  rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) = fun z ↦ ⟪b₀, z⟫_ℝ ^ 2 + ⟪b₁, z⟫_ℝ ^ 2 by
    ext z; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [b₀, b₁, EuclideanSpace.inner_single_left],
    integral_add (hint b₀) (hint b₁), hval b₀, hval b₁]
  simp [b₀, b₁, PiLp.norm_single]; norm_num

private lemma integral_relu_fin_two_stdGaussian (β : ℝ) (hβ₁ : -(Real.pi / 2) < β)
    (hβ₂ : β < Real.pi / 2) :
    ∫ z : EuclideanSpace ℝ (Fin 2),
        Real.relu (z 0) * Real.relu (Real.sin β * z 0 + Real.cos β * z 1)
        ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) =
      (Real.cos β + Real.sin β * (Real.pi / 2 + β)) / (2 * Real.pi) := by
  let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp [PiLp.norm_single]⟩
  have hnz : ∀ᵐ z ∂stdGaussian (EuclideanSpace ℝ (Fin 2)), z ≠ 0 := by
    have hsingle : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≠ 0 := fun h ↦ by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    filter_upwards [ae_inner_ne_zero_stdGaussian hsingle] with z hz h0; subst h0; simp at hz
  let g₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ := fun u ↦
    Real.relu ((u : EuclideanSpace ℝ (Fin 2)) 0) *
      Real.relu (Real.sin β * (u : EuclideanSpace ℝ (Fin 2)) 0 +
        Real.cos β * (u : EuclideanSpace ℝ (Fin 2)) 1)
  have hfactor : (fun z : EuclideanSpace ℝ (Fin 2) ↦
      Real.relu (z 0) * Real.relu (Real.sin β * z 0 + Real.cos β * z 1)) =ᵐ[
        stdGaussian (EuclideanSpace ℝ (Fin 2))]
      fun z ↦ g₁ (TauCeti.sphereDirection e₀ z) * ‖z‖ ^ 2 := by
    filter_upwards [hnz] with z hz
    have hdir : (TauCeti.sphereDirection e₀ z : EuclideanSpace ℝ (Fin 2)) = ‖z‖⁻¹ • z := by
      rw [TauCeti.coe_sphereDirection_of_ne_zero e₀ hz]; rfl
    have hz_eq : z = ‖z‖ • (TauCeti.sphereDirection e₀ z : EuclideanSpace ℝ (Fin 2)) := by
      rw [hdir, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]
    dsimp only [g₁]
    rw [congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hz_eq,
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hz_eq, PiLp.smul_apply, PiLp.smul_apply,
      smul_eq_mul, smul_eq_mul,
      Real.relu_smul_of_nonneg (norm_nonneg z), show
      Real.sin β * (‖z‖ * (TauCeti.sphereDirection e₀ z : EuclideanSpace ℝ (Fin 2)) 0) +
        Real.cos β * (‖z‖ * (TauCeti.sphereDirection e₀ z : EuclideanSpace ℝ (Fin 2)) 1) =
        ‖z‖ * (Real.sin β * (TauCeti.sphereDirection e₀ z : EuclideanSpace ℝ (Fin 2)) 0 +
          Real.cos β * (TauCeti.sphereDirection e₀ z : EuclideanSpace ℝ (Fin 2)) 1) by ring,
      Real.relu_smul_of_nonneg (norm_nonneg z)]; ring
  have hg₁_meas : Measurable g₁ := by
    have hm : ∀ i : Fin 2, Measurable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        (u : EuclideanSpace ℝ (Fin 2)) i) := fun i ↦
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable.comp
        continuous_subtypeVal.measurable
    exact (Real.continuous_relu.measurable.comp (hm 0)).mul
      (Real.continuous_relu.measurable.comp
        (((hm 0).const_mul (Real.sin β)).add ((hm 1).const_mul (Real.cos β))))
  have hp_meas : Measurable
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦ g₁ p.1 * p.2 ^ 2) :=
    (hg₁_meas.comp measurable_fst).mul ((continuous_pow 2).measurable.comp measurable_snd)
  have hprob_chi : IsProbabilityMeasure
      (TauCeti.Probability.chiMeasure (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _) zero_lt_one
  have hmap_sph : ∫ z, g₁ (TauCeti.sphereDirection e₀ z) * ‖z‖ ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) =
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, g₁ u
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) *
      (∫ r : ℝ, r ^ 2 ∂TauCeti.Probability.chiMeasure
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) 1) := by
    have him := integral_map (μ := stdGaussian (EuclideanSpace ℝ (Fin 2)))
      ((TauCeti.measurable_sphereDirection e₀).prodMk continuous_norm.measurable).aemeasurable
      hp_meas.aestronglyMeasurable
    rw [TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm e₀,
      integral_prod_mul g₁ (fun r : ℝ ↦ r ^ 2)] at him
    exact him.symm
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hmap_circ : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, g₁ u
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) =
      ∫ θ : AddCircle (2 * Real.pi), g₁ (TauCeti.circleSphereHomeomorph θ)
        ∂AddCircle.haarAddCircle := by
    rw [← TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle,
      integral_map TauCeti.circleSphereHomeomorph.continuous.measurable.aemeasurable
        hg₁_meas.aestronglyMeasurable]
  rw [integral_congr_ae hfactor, hmap_sph, integral_sq_chiMeasure_finTwo, hmap_circ,
    AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-(Real.pi / 2)),
    show -(Real.pi / 2) + 2 * Real.pi = 3 * Real.pi / 2 by ring]
  let g₂ : ℝ → ℝ := fun θ ↦ Real.relu (Real.cos θ) * Real.relu (Real.sin (θ + β))
  have hg₂_congr : ∀ θ : ℝ,
      g₁ (TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi))) = g₂ θ := fun θ ↦ by
    dsimp only [g₁, g₂]; rw [TauCeti.circleSphereHomeomorph_coe]
    change Real.relu (Real.cos θ) *
      Real.relu (Real.sin β * Real.cos θ + Real.cos β * Real.sin θ) =
        Real.relu (Real.cos θ) * Real.relu (Real.sin (θ + β))
    rw [show Real.sin β * Real.cos θ + Real.cos β * Real.sin θ = Real.sin (θ + β) by
      rw [Real.sin_add]; ring]
  simp_rw [hg₂_congr]
  have hg₂_int : ∀ a b : ℝ, IntervalIntegrable g₂ volume a b := fun a b ↦
    ((Real.continuous_relu.comp Real.continuous_cos).mul
      (Real.continuous_relu.comp (Real.continuous_sin.comp
        (continuous_id.add continuous_const)))).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg₂_int (-(Real.pi / 2)) (Real.pi / 2))
    (hg₂_int (Real.pi / 2) (3 * Real.pi / 2))]
  have htail : ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), g₂ θ = 0 := by
    refine intervalIntegral_eq_zero_of_Ioo (by linarith [Real.pi_pos]) fun θ hθ ↦ ?_
    have hpos : 0 < Real.sin (θ - Real.pi / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
    rw [Real.sin_sub_pi_div_two] at hpos
    simp [g₂, Real.relu_of_nonpos (by linarith : Real.cos θ ≤ 0)]
  rw [htail, add_zero,
    ← intervalIntegral.integral_add_adjacent_intervals (hg₂_int (-(Real.pi / 2)) (-β))
      (hg₂_int (-β) (Real.pi / 2))]
  have hleft : ∫ θ in (-(Real.pi / 2))..(-β), g₂ θ = 0 := by
    refine intervalIntegral_eq_zero_of_Ioo (by linarith) fun θ hθ ↦ ?_
    have hsin_neg : Real.sin (θ + β) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hθ.2]) (by linarith [hθ.1, hβ₁])
    simp [g₂, Real.relu_of_nonpos hsin_neg.le]
  have hright : ∫ θ in (-β)..(Real.pi / 2), g₂ θ =
      ((Real.pi / 2 + β) * Real.sin β + Real.cos β) / 2 := by
    let ψ : ℝ → ℝ := fun θ ↦ (Real.sin β + Real.sin (2 * θ + β)) / 2
    have hcongr_uIcc : Set.EqOn g₂ ψ (Set.uIcc (-β) (Real.pi / 2)) := fun θ hθ ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hθ
      dsimp only [g₂, ψ]
      rw [Real.relu_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, hβ₂], hθ.2⟩),
        Real.relu_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1])
          (by linarith [hθ.2, hβ₂])),
        Real.sin_add θ β, Real.sin_add (2 * θ) β, Real.sin_two_mul, Real.cos_two_mul]; ring
    rw [intervalIntegral.integral_congr hcongr_uIcc]
    let F : ℝ → ℝ := fun θ ↦ (θ * Real.sin β - Real.cos (2 * θ + β) / 2) / 2
    have hd : ∀ θ ∈ Set.uIcc (-β) (Real.pi / 2), HasDerivAt F (ψ θ) θ := fun θ _ ↦ by
      have haff : HasDerivAt (fun x : ℝ ↦ 2 * x + β) 2 θ := by
        simpa using ((hasDerivAt_id θ).const_mul 2).add_const β
      refine ((((hasDerivAt_id θ).mul_const (Real.sin β)).sub
        (haff.cos.div_const 2)).div_const 2).congr_deriv (by dsimp only [ψ]; ring)
    have hcont_ψ : Continuous ψ := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont_ψ.intervalIntegrable _ _)]
    dsimp only [F]
    rw [show 2 * (Real.pi / 2) + β = β + Real.pi by ring,
      show 2 * (-β) + β = -β by ring, Real.cos_add_pi, Real.cos_neg]; ring
  rw [hleft, zero_add, hright, smul_eq_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring

/-- **Arc-cosine kernel formula for unit vectors**: for `‖u‖ = 1` and `‖v‖ = 1`,
`reluGaussianKernel u v = Real.reluArcKernel ⟪u, v⟫_ℝ`. -/
theorem reluGaussianKernel_eq_reluArcKernel_of_norm_eq_one {u v : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    reluGaussianKernel u v = Real.reluArcKernel ⟪u, v⟫_ℝ := by
  have hcs : |⟪u, v⟫_ℝ| ≤ 1 := by simpa only [hu, hv, mul_one] using abs_real_inner_le_norm u v
  have hc_ge : -1 ≤ ⟪u, v⟫_ℝ := (abs_le.mp hcs).1
  have hc_le : ⟪u, v⟫_ℝ ≤ 1 := (abs_le.mp hcs).2
  rcases hc_le.eq_or_lt with h1 | hlt1
  · have hdiff : ‖u - v‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hu, hv, h1]; ring
    have heq : v = u := (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))).symm
    rw [reluGaussianKernel_def, h1, heq, Real.reluArcKernel_one]
    have hneg_map : (stdGaussian E).map (fun x : E ↦ -x) = stdGaussian E := by
      simpa using stdGaussian_map (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E)
    let g : E → ℝ := fun x ↦ Real.relu ⟪u, x⟫_ℝ * Real.relu ⟪u, x⟫_ℝ
    have hg_cont : Continuous g := by dsimp only [g]; fun_prop
    have hsym : ∫ x : E, Real.relu ⟪u, x⟫_ℝ * Real.relu ⟪u, x⟫_ℝ ∂stdGaussian E =
        ∫ x : E, Real.relu (-⟪u, x⟫_ℝ) * Real.relu (-⟪u, x⟫_ℝ) ∂stdGaussian E := by
      have hm : ∫ y : E, g y ∂(stdGaussian E).map (fun x : E ↦ -x) =
          ∫ x : E, g (-x) ∂stdGaussian E :=
        integral_map (continuous_neg (G := E)).measurable.aemeasurable hg_cont.aestronglyMeasurable
      rw [hneg_map] at hm; simpa only [g, inner_neg_right] using hm
    have hsum_sq : 2 * ∫ x : E, Real.relu ⟪u, x⟫_ℝ * Real.relu ⟪u, x⟫_ℝ ∂stdGaussian E =
        ∫ x : E, ⟪u, x⟫_ℝ ^ 2 ∂stdGaussian E := by
      have hint_pos := integrable_relu_inner_mul_relu_inner_stdGaussian u u
      have hint_neg : Integrable (fun x : E ↦ Real.relu (-⟪u, x⟫_ℝ) * Real.relu (-⟪u, x⟫_ℝ))
          (stdGaussian E) := by
        simpa only [inner_neg_left] using
          integrable_relu_inner_mul_relu_inner_stdGaussian (-u) (-u)
      rw [two_mul]; nth_rw 2 [hsym]; rw [← integral_add hint_pos hint_neg]
      congr 1; ext x; rcases le_total 0 ⟪u, x⟫_ℝ with hx | hx
      · rw [Real.relu_of_nonneg hx, Real.relu_of_nonpos (by linarith)]; ring
      · rw [Real.relu_of_nonpos hx, Real.relu_of_nonneg (by linarith)]; ring
    have hvar : ∫ x : E, ⟪u, x⟫_ℝ ^ 2 ∂stdGaussian E = 1 := by
      simpa [hu] using (isIsonormalProcess_stdGaussian E).integral_sq u
    linarith
  rcases hc_ge.eq_or_lt with hm1 | hgt1
  · have hsum : ‖u + v‖ ^ 2 = 0 := by rw [norm_add_sq_real, hu, hv, ← hm1]; ring
    have heq : v = -u := eq_neg_of_add_eq_zero_right (norm_eq_zero.mp (sq_eq_zero_iff.mp hsum))
    rw [reluGaussianKernel_def, ← hm1, heq, Real.reluArcKernel_neg_one]
    have hzero : (fun x : E ↦ Real.relu ⟪u, x⟫_ℝ * Real.relu ⟪-u, x⟫_ℝ) = fun _ ↦ 0 := by
      ext x; rw [inner_neg_left]; rcases le_total 0 ⟪u, x⟫_ℝ with hx | hx
      · rw [Real.relu_of_nonpos (neg_nonpos.mpr hx), mul_zero]
      · rw [Real.relu_of_nonpos hx, zero_mul]
    rw [hzero, integral_zero]
  · set ρ : ℝ := ⟪u, v⟫_ℝ
    set β : ℝ := Real.arcsin ρ
    have hβ₁ : -(Real.pi / 2) < β := by
      simpa only [Real.arcsin_neg_one] using Real.arcsin_lt_arcsin le_rfl hgt1 hlt1.le
    have hβ₂ : β < Real.pi / 2 := by
      simpa only [Real.arcsin_one] using Real.arcsin_lt_arcsin hgt1.le hlt1 le_rfl
    have hsin : Real.sin β = ρ := Real.sin_arcsin hc_ge hc_le
    have hcos : Real.cos β = Real.sqrt (1 - ρ ^ 2) := by
      have hns := congrArg Real.sqrt (show Real.cos β ^ 2 = 1 - ρ ^ 2 by rw [← hsin, Real.cos_sq'])
      rwa [Real.sqrt_sq (Real.cos_pos_of_mem_Ioo ⟨hβ₁, hβ₂⟩).le] at hns
    have hpi_map : (stdGaussian (EuclideanSpace ℝ (Fin 2))).map (fun z ↦ (z 0, z 1)) =
        (gaussianReal 0 1).prod (gaussianReal 0 1) := by
      rw [← map_pi_eq_stdGaussian (ι := Fin 2),
        Measure.map_map (by fun_prop) (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable]
      exact (measurePreserving_piFinTwo
        (fun _ : Fin 2 ↦ (gaussianReal 0 1 : Measure ℝ))).map_eq
    let f : ℝ × ℝ → ℝ := fun q ↦ Real.relu q.1 * Real.relu q.2
    let T : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2)
    have hf_cont : Continuous f := by dsimp only [f]; fun_prop
    have hlaw := hasLaw_pair_inner_stdGaussian hu hv
    have hint1 : reluGaussianKernel u v =
        ∫ p : ℝ × ℝ, Real.relu p.1 * Real.relu (Real.sin β * p.1 + Real.cos β * p.2)
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
      rw [reluGaussianKernel_def]
      calc ∫ x : E, f (⟪u, x⟫_ℝ, ⟪v, x⟫_ℝ) ∂stdGaussian E
          = ∫ q : ℝ × ℝ, f q ∂((stdGaussian E).map (fun x ↦ (⟪u, x⟫_ℝ, ⟪v, x⟫_ℝ))) :=
            (integral_map (by fun_prop) hf_cont.aestronglyMeasurable).symm
        _ = ∫ q : ℝ × ℝ, f q ∂(((gaussianReal 0 1).prod (gaussianReal 0 1)).map T) := by
            rw [hlaw.map_eq]
        _ = ∫ p : ℝ × ℝ, f (T p) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
            integral_map (by fun_prop) (by fun_prop)
        _ = _ := by simp only [f, T, hsin, hcos]
    have hint2 : ∫ z : EuclideanSpace ℝ (Fin 2),
          Real.relu (z 0) * Real.relu (Real.sin β * z 0 + Real.cos β * z 1)
          ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) =
        ∫ p : ℝ × ℝ, Real.relu p.1 * Real.relu (Real.sin β * p.1 + Real.cos β * p.2)
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
      rw [← hpi_map, integral_map (by fun_prop) (by fun_prop)]
    rw [hint1, ← hint2, integral_relu_fin_two_stdGaussian β hβ₁ hβ₂, Real.reluArcKernel_def,
      ← hcos, hsin, show Real.pi - Real.arccos ρ = Real.pi / 2 + β by
        rw [Real.arccos_eq_pi_div_two_sub_arcsin]; dsimp only [β]; ring]

/-- **Positive-homogeneity scaling formula**: for nonzero `u, v : E`,
`reluGaussianKernel u v = ‖u‖ * ‖v‖ * Real.reluArcKernel (⟪u, v⟫_ℝ / (‖u‖ * ‖v‖))`. -/
theorem reluGaussianKernel_eq_smul {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    reluGaussianKernel u v =
      ‖u‖ * ‖v‖ * Real.reluArcKernel (⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)) := by
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u' : E := ‖u‖⁻¹ • u
  let v' : E := ‖v‖⁻¹ • v
  have hu' : ‖u'‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnu), inv_mul_cancel₀ hnu.ne']
  have hv' : ‖v'‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnv), inv_mul_cancel₀ hnv.ne']
  have hpt : (fun x : E ↦ Real.relu ⟪u, x⟫_ℝ * Real.relu ⟪v, x⟫_ℝ) =
      fun x : E ↦ (‖u‖ * ‖v‖) * (Real.relu ⟪u', x⟫_ℝ * Real.relu ⟪v', x⟫_ℝ) := by
    ext x
    rw [show ⟪u, x⟫_ℝ = ‖u‖ * ⟪u', x⟫_ℝ by
      dsimp only [u']; rw [real_inner_smul_left, mul_inv_cancel_left₀ hnu.ne'],
      show ⟪v, x⟫_ℝ = ‖v‖ * ⟪v', x⟫_ℝ by
      dsimp only [v']; rw [real_inner_smul_left, mul_inv_cancel_left₀ hnv.ne'],
      Real.relu_smul_of_nonneg hnu.le, Real.relu_smul_of_nonneg hnv.le]; ring
  rw [reluGaussianKernel_def, hpt, integral_const_mul, ← reluGaussianKernel_def,
    reluGaussianKernel_eq_reluArcKernel_of_norm_eq_one hu' hv',
    show ⟪u', v'⟫_ℝ = ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖) by
      dsimp only [u', v']; rw [real_inner_smul_left, real_inner_smul_right]; ring]

private lemma dotProduct_reluGaussianKernel_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → E) (w : κ → E) (c : ι → ℝ) (d : κ → ℝ) :
    c ⬝ᵥ ((Matrix.of fun i j ↦ reluGaussianKernel (v i) (w j)) *ᵥ d) =
      ∫ x : E, (∑ i : ι, c i * Real.relu ⟪v i, x⟫_ℝ) *
        (∑ j : κ, d j * Real.relu ⟪w j, x⟫_ℝ) ∂stdGaussian E := by
  have hint_ij : ∀ (i : ι) (j : κ),
      Integrable (fun x : E ↦ (c i * Real.relu ⟪v i, x⟫_ℝ) * (d j * Real.relu ⟪w j, x⟫_ℝ))
        (stdGaussian E) := fun i j ↦ by
    rw [show (fun x : E ↦ (c i * Real.relu ⟪v i, x⟫_ℝ) * (d j * Real.relu ⟪w j, x⟫_ℝ)) =
        fun x : E ↦ (c i * d j) * (Real.relu ⟪v i, x⟫_ℝ * Real.relu ⟪w j, x⟫_ℝ) by ext x; ring]
    exact (integrable_relu_inner_mul_relu_inner_stdGaussian (v i) (w j)).const_mul (c i * d j)
  have hint_i : ∀ i : ι,
      Integrable (fun x : E ↦ ∑ j : κ, (c i * Real.relu ⟪v i, x⟫_ℝ) *
        (d j * Real.relu ⟪w j, x⟫_ℝ)) (stdGaussian E) := fun i ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j
  calc c ⬝ᵥ ((Matrix.of fun i j ↦ reluGaussianKernel (v i) (w j)) *ᵥ d)
      = ∑ i : ι, ∑ j : κ, (c i * d j) * reluGaussianKernel (v i) (w j) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i : ι, ∑ j : κ, ∫ x : E,
          (c i * Real.relu ⟪v i, x⟫_ℝ) * (d j * Real.relu ⟪w j, x⟫_ℝ) ∂stdGaussian E := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [reluGaussianKernel_def, ← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    _ = ∑ i : ι, ∫ x : E, ∑ j : κ,
          (c i * Real.relu ⟪v i, x⟫_ℝ) * (d j * Real.relu ⟪w j, x⟫_ℝ) ∂stdGaussian E :=
        Finset.sum_congr rfl fun i _ ↦
          (integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j).symm
    _ = ∫ x : E, ∑ i : ι, ∑ j : κ,
          (c i * Real.relu ⟪v i, x⟫_ℝ) * (d j * Real.relu ⟪w j, x⟫_ℝ) ∂stdGaussian E :=
        (integral_finsetSum Finset.univ fun i _ ↦ hint_i i).symm
    _ = ∫ x : E, (∑ i : ι, c i * Real.relu ⟪v i, x⟫_ℝ) *
          (∑ j : κ, d j * Real.relu ⟪w j, x⟫_ℝ) ∂stdGaussian E :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ (Finset.sum_mul_sum _ _ _ _).symm)

/-- Every Gram matrix of `ProbabilityTheory.reluGaussianKernel` is positive semidefinite. -/
theorem posSemidef_reluGaussianKernel_matrix {ι : Type*} (v : ι → E) :
    (Matrix.of fun i j ↦ reluGaussianKernel (v i) (v j)).PosSemidef := by
  refine ⟨?_, fun k ↦ ?_⟩
  · ext i j; simp [Matrix.conjTranspose_apply, reluGaussianKernel_comm]
  · classical
    let S := k.support
    let G : Matrix S S ℝ := Matrix.of fun i j ↦ reluGaussianKernel (v i.val) (v j.val)
    let c : S → ℝ := fun i ↦ k i.val
    have hsum : (k.sum fun i xi ↦ k.sum fun j xj ↦ star xi *
        (Matrix.of fun a b ↦ reluGaussianKernel (v a) (v b)) i j * xj) = c ⬝ᵥ (G *ᵥ c) := by
      simp only [Finsupp.sum, dotProduct, Matrix.mulVec, Matrix.of_apply, G, c, star_trivial,
        Finset.mul_sum]
      rw [← Finset.sum_coe_sort S]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_coe_sort S]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum, dotProduct_reluGaussianKernel_mulVec]
    exact integral_nonneg fun _ ↦ mul_self_nonneg _

/-- **Cross-Gram kernel-annihilation property**: if `k` lies in the kernel of the Gram matrix
`G(v, v)`, then `k` is orthogonal to every column combination `G(v, w) *ᵥ a`. -/
theorem dotProduct_eq_zero_of_reluGaussianKernel_mulVec_eq_zero {M N : ℕ}
    (v : Fin M → E) (w : Fin N → E) (a : Fin N → ℝ) (k : Fin M → ℝ)
    (hk : (Matrix.of fun i j ↦ reluGaussianKernel (v i) (v j)) *ᵥ k = 0) :
    k ⬝ᵥ ((Matrix.of fun i j ↦ reluGaussianKernel (v i) (w j)) *ᵥ a) = 0 := by
  let f : E → ℝ := fun x ↦ ∑ m : Fin M, k m * Real.relu ⟪v m, x⟫_ℝ
  have hf_sq_int : Integrable (fun x : E ↦ f x ^ 2) (stdGaussian E) :=
    (memLp_finsetSum Finset.univ fun m _ ↦
      (memLp_relu_inner_stdGaussian (v m)).const_mul (k m)).integrable_sq
  have hzero_int : ∫ x : E, f x ^ 2 ∂stdGaussian E = 0 := by
    have hdot : k ⬝ᵥ ((Matrix.of fun i j ↦ reluGaussianKernel (v i) (v j)) *ᵥ k) = 0 := by
      rw [hk, dotProduct_zero]
    rw [dotProduct_reluGaussianKernel_mulVec] at hdot; simpa only [f, sq] using hdot
  have hae : f =ᵐ[stdGaussian E] 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (f x))
      hf_sq_int).mp hzero_int] with x hx; exact sq_eq_zero_iff.mp hx
  rw [dotProduct_reluGaussianKernel_mulVec]
  have hae_prod : (fun x : E ↦ f x * ∑ j : Fin N, a j * Real.relu ⟪w j, x⟫_ℝ) =ᵐ[stdGaussian E]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hae] with x hx; have hx0 : f x = 0 := hx; rw [hx0, zero_mul]
  rw [integral_congr_ae hae_prod, integral_zero]

end Borel

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: collinear unit vectors have
`reluGaussianKernel e₀ e₀ = 1 / 2`. -/
theorem reluGaussianKernel_fin_two_collinear :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    ‖e₀‖ = 1 ∧ ⟪e₀, e₀⟫_ℝ = 1 ∧ reluGaussianKernel e₀ e₀ = 1 / 2 := by
  intro e₀
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hinner : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₀, one_pow]
  exact ⟨he₀, hinner, by
    rw [reluGaussianKernel_eq_reluArcKernel_of_norm_eq_one he₀ he₀, hinner, Real.reluArcKernel_one]⟩

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: orthogonal unit basis vectors `e₀, e₁` have
`reluGaussianKernel e₀ e₁ = (2 * Real.pi)⁻¹`. -/
theorem reluGaussianKernel_fin_two_orth :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    ‖e₀‖ = 1 ∧ ‖e₁‖ = 1 ∧ ⟪e₀, e₁⟫_ℝ = 0 ∧ reluGaussianKernel e₀ e₁ = (2 * Real.pi)⁻¹ := by
  intro e₀ e₁
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have horth : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  exact ⟨he₀, he₁, horth, by
    rw [reluGaussianKernel_eq_reluArcKernel_of_norm_eq_one he₀ he₁, horth, Real.reluArcKernel_zero]⟩

end ProbabilityTheory

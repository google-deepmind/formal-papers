module

public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Analysis.PDE.HeatKernel.Semigroup
import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
import TauCeti.MeasureTheory.Function.Lp.Convolution.Complexification
import TauCeti.MeasureTheory.Function.Lp.Convolution.Decay
import TauCeti.MeasureTheory.Function.Lp.Convolution.DilationAverage
import TauCeti.MeasureTheory.Function.Lp.Convolution.SelfAdjoint
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Heat-Kernel Laplacian Estimates and Truncated Parabolic Laplacian `L²` Bound

This module establishes the kernel calculus and `L²` Plancherel theory for the truncated parabolic
Laplacian operator:

1. **Heat-kernel Laplacian calculus**: explicit `L¹`, spatial-tail, spatial-translation, and
   temporal-difference estimates for `Δ K_t`, the spatial Fourier transform
   `𝓕 (Δ K_t)(ξ) = -4π² ‖ξ‖² exp(-4π² t ‖ξ‖²)`, and the semigroup identity
   `Δ K_u ⋆ K_δ = Δ K_{u + δ}`.
2. **Truncated parabolic Laplacian operator `parabolicLapOp d ε T`**:
   Young `L^q` bounds, linearity/telescoping in `ε`, and the uniform `L²` bound
   `∫ |T_{Δ, ε, T} F|² ≤ 4 ∫ |F|²` via iterated 1D + `d`-D Plancherel.

## Main declarations

* `ProbabilityTheory.lapHeatL1Const`, `ProbabilityTheory.abs_laplacian_heatKernel_le`
* `ProbabilityTheory.setIntegral_abs_laplacian_heatKernel_le_of_norm_ge`
* `ProbabilityTheory.exists_integral_abs_laplacian_heatKernel_sub_time_le`
* `ProbabilityTheory.exists_integral_abs_laplacian_heatKernel_sub_space_le`
* `ProbabilityTheory.fourier_laplacian_heatKernel`
* `ProbabilityTheory.laplacian_heatKernel_convolution_heatKernel`
* `ProbabilityTheory.parabolicLapKernel`, `ProbabilityTheory.parabolicLapOp`
* `ProbabilityTheory.lintegral_sq_parabolicLapOp_le`
-/

@[expose] public section

open MeasureTheory Filter Set Topology TauCeti
open scoped Convolution ENNReal NNReal Real Laplacian FourierTransform RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Section 1: Heat-kernel Laplacian estimates and Fourier transform -/

section LaplacianHeatKernel

variable {d : ℕ}

private lemma mul_exp_neg_le_one (a : ℝ) : a * Real.exp (-a) ≤ 1 := by
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos a), one_mul]
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp a)

private lemma exp_neg_le_inv {a : ℝ} (ha : 0 < a) : Real.exp (-a) ≤ a⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ ha ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp a))

/-- Explicit constant in the `L¹` bound for `Δ K_t`. -/
noncomputable def lapHeatL1Const (d : ℕ) : ℝ :=
  (2 + (d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2)

theorem lapHeatL1Const_pos (d : ℕ) : 0 < lapHeatL1Const d := by
  unfold lapHeatL1Const
  positivity

/-- Explicit pointwise domination of `|Δ K_t(x)|` by a multiple of `t⁻¹ K_{2t}(x)`. -/
theorem abs_laplacian_heatKernel_le {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    |Δ (heatKernel t : EuclideanSpace ℝ (Fin d) → ℝ) x| ≤
      (lapHeatL1Const d / t) * heatKernel (2 * t) x := by
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = (d : ℝ) := by
    simp
  have hKs : 0 < heatKernel t x := heatKernel_pos ht x
  rw [laplacian_heatKernel, hfin, abs_mul, abs_of_pos hKs, heatKernel_apply, heatKernel_apply,
    hfin]
  have hexp_split :
      Real.exp (-‖x‖ ^ 2 / (4 * t)) =
        Real.exp (-‖x‖ ^ 2 / (8 * t)) * Real.exp (-‖x‖ ^ 2 / (8 * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : ‖x‖ ^ 2 / (4 * t ^ 2) * Real.exp (-‖x‖ ^ 2 / (8 * t)) ≤ 2 / t := by
    have hmul : ‖x‖ ^ 2 / (4 * t ^ 2) * Real.exp (-‖x‖ ^ 2 / (8 * t)) =
        (2 / t) * (‖x‖ ^ 2 / (8 * t) * Real.exp (-(‖x‖ ^ 2 / (8 * t)))) := by
      rw [neg_div]; ring
    rw [hmul]
    exact mul_le_of_le_one_right (by positivity) (mul_exp_neg_le_one _)
  have h2 : (d : ℝ) / (2 * t) * Real.exp (-‖x‖ ^ 2 / (8 * t)) ≤ (d : ℝ) / (2 * t) :=
    mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _))
        (by positivity)))
  have hcoeff :
      |‖x‖ ^ 2 / (4 * t ^ 2) - (d : ℝ) / (2 * t)| * Real.exp (-‖x‖ ^ 2 / (8 * t)) ≤
        (2 + (d : ℝ) / 2) / t := by
    have habs : |‖x‖ ^ 2 / (4 * t ^ 2) - (d : ℝ) / (2 * t)| ≤
        ‖x‖ ^ 2 / (4 * t ^ 2) + (d : ℝ) / (2 * t) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    calc |‖x‖ ^ 2 / (4 * t ^ 2) - (d : ℝ) / (2 * t)| * Real.exp (-‖x‖ ^ 2 / (8 * t))
        ≤ (‖x‖ ^ 2 / (4 * t ^ 2) + (d : ℝ) / (2 * t)) * Real.exp (-‖x‖ ^ 2 / (8 * t)) :=
          mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
      _ = ‖x‖ ^ 2 / (4 * t ^ 2) * Real.exp (-‖x‖ ^ 2 / (8 * t)) +
            (d : ℝ) / (2 * t) * Real.exp (-‖x‖ ^ 2 / (8 * t)) := add_mul _ _ _
      _ ≤ 2 / t + (d : ℝ) / (2 * t) := add_le_add h1 h2
      _ = (2 + (d : ℝ) / 2) / t := by ring
  have hpow : (4 * π * t) ^ (-(d : ℝ) / 2) =
      (2 : ℝ) ^ ((d : ℝ) / 2) * (4 * π * (2 * t)) ^ (-(d : ℝ) / 2) := by
    rw [show 4 * π * (2 * t) = 2 * (4 * π * t) by ring,
      Real.mul_rpow zero_le_two (by positivity), ← mul_assoc, ← Real.rpow_add two_pos,
      show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
  rw [hexp_split, hpow, show 4 * (2 * t) = 8 * t by ring]
  have hre : |‖x‖ ^ 2 / (4 * t ^ 2) - (d : ℝ) / (2 * t)| *
      ((2 : ℝ) ^ ((d : ℝ) / 2) * (4 * π * (2 * t)) ^ (-(d : ℝ) / 2) *
        (Real.exp (-‖x‖ ^ 2 / (8 * t)) * Real.exp (-‖x‖ ^ 2 / (8 * t)))) =
      (|‖x‖ ^ 2 / (4 * t ^ 2) - (d : ℝ) / (2 * t)| * Real.exp (-‖x‖ ^ 2 / (8 * t))) *
        ((2 : ℝ) ^ ((d : ℝ) / 2) *
          ((4 * π * (2 * t)) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (8 * t)))) := by ring
  rw [hre]
  calc (|‖x‖ ^ 2 / (4 * t ^ 2) - (d : ℝ) / (2 * t)| * Real.exp (-‖x‖ ^ 2 / (8 * t))) *
        ((2 : ℝ) ^ ((d : ℝ) / 2) *
          ((4 * π * (2 * t)) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (8 * t))))
      ≤ ((2 + (d : ℝ) / 2) / t) *
          ((2 : ℝ) ^ ((d : ℝ) / 2) *
            ((4 * π * (2 * t)) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (8 * t)))) :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = (lapHeatL1Const d / t) *
          ((4 * π * (2 * t)) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (8 * t))) := by
        unfold lapHeatL1Const; ring

/-- Spatial tail bound: for `2 r ≤ ‖x‖`, `|Δ K_t(x)| ≤ C_d r⁻² K_{4t}(x)` uniformly in `t > 0`. -/
theorem abs_laplacian_heatKernel_le_of_norm_ge {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin d)} (hx : 2 * r ≤ ‖x‖) :
    |Δ (heatKernel t : EuclideanSpace ℝ (Fin d) → ℝ) x| ≤
      (4 * (2 + (d : ℝ) / 2) * (4 : ℝ) ^ ((d : ℝ) / 2) / r ^ 2) * heatKernel (4 * t) x := by
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = (d : ℝ) := by
    simp
  have hbase := abs_laplacian_heatKernel_le ht x
  have htail : Real.exp (-‖x‖ ^ 2 / (16 * t)) ≤ 4 * t / r ^ 2 := by
    have h1 : r ^ 2 / (4 * t) ≤ ‖x‖ ^ 2 / (16 * t) := by
      have hsq : (2 * r) ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 : Real.exp (-‖x‖ ^ 2 / (16 * t)) ≤ Real.exp (-(r ^ 2 / (4 * t))) := by
      apply Real.exp_le_exp.2; rw [neg_div]; linarith
    exact h2.trans ((exp_neg_le_inv (by positivity)).trans_eq (by field_simp))
  have hK : heatKernel (2 * t) x ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * (4 * t / r ^ 2) * heatKernel (4 * t) x := by
    rw [heatKernel_apply, heatKernel_apply, hfin]
    have hexp : Real.exp (-‖x‖ ^ 2 / (4 * (2 * t))) =
        Real.exp (-‖x‖ ^ 2 / (16 * t)) * Real.exp (-‖x‖ ^ 2 / (4 * (4 * t))) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpow : (4 * π * (2 * t)) ^ (-(d : ℝ) / 2) =
        (2 : ℝ) ^ ((d : ℝ) / 2) * (4 * π * (4 * t)) ^ (-(d : ℝ) / 2) := by
      rw [show 4 * π * (4 * t) = 2 * (4 * π * (2 * t)) by ring,
        Real.mul_rpow zero_le_two (by positivity), ← mul_assoc ((2 : ℝ) ^ ((d : ℝ) / 2)),
        ← Real.rpow_add two_pos,
        show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
    rw [hexp, hpow]
    calc (2 : ℝ) ^ ((d : ℝ) / 2) * (4 * π * (4 * t)) ^ (-(d : ℝ) / 2) *
          (Real.exp (-‖x‖ ^ 2 / (16 * t)) * Real.exp (-‖x‖ ^ 2 / (4 * (4 * t))))
        = (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (16 * t)) *
            ((4 * π * (4 * t)) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * (4 * t)))) := by
          ring
      _ ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * (4 * t / r ^ 2) *
            ((4 * π * (4 * t)) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * (4 * t)))) := by
          gcongr
  have hpow4 : (2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2) = (4 : ℝ) ^ ((d : ℝ) / 2) := by
    rw [← Real.mul_rpow zero_le_two zero_le_two]; norm_num
  calc |Δ (heatKernel t : EuclideanSpace ℝ (Fin d) → ℝ) x|
      ≤ (lapHeatL1Const d / t) * heatKernel (2 * t) x := hbase
    _ ≤ (lapHeatL1Const d / t) *
          ((2 : ℝ) ^ ((d : ℝ) / 2) * (4 * t / r ^ 2) * heatKernel (4 * t) x) :=
        mul_le_mul_of_nonneg_left hK (by have := lapHeatL1Const_pos d; positivity)
    _ = (4 * (2 + (d : ℝ) / 2) * (4 : ℝ) ^ ((d : ℝ) / 2) / r ^ 2) * heatKernel (4 * t) x := by
        unfold lapHeatL1Const
        have htne : t ≠ 0 := ht.ne'
        have hrne : r ^ 2 ≠ 0 := (sq_pos_of_pos hr).ne'
        rw [← hpow4]
        field_simp

theorem integrable_laplacian_heatKernel {t : ℝ} (ht : 0 < t) :
    Integrable (Δ (heatKernel t : EuclideanSpace ℝ (Fin d) → ℝ)) volume := by
  have hcont : Continuous (Δ (heatKernel t : EuclideanSpace ℝ (Fin d) → ℝ)) :=
    (contDiff_heatKernel (E := EuclideanSpace ℝ (Fin d)) (k := 2) t).continuous_laplacian
  refine ((integrable_heatKernel (E := EuclideanSpace ℝ (Fin d))
    (by positivity : 0 < 2 * t)).const_mul (lapHeatL1Const d / t)).mono'
    hcont.aestronglyMeasurable (.of_forall fun x => ?_)
  simpa only [Real.norm_eq_abs] using abs_laplacian_heatKernel_le ht x

theorem integral_abs_laplacian_heatKernel_le {t : ℝ} (ht : 0 < t) :
    ∫ x : EuclideanSpace ℝ (Fin d), |Δ (heatKernel t : EuclideanSpace ℝ (Fin d) → ℝ) x| ≤
      lapHeatL1Const d / t := by
  have h2t : 0 < 2 * t := by positivity
  calc ∫ x : EuclideanSpace ℝ (Fin d), |Δ (heatKernel t : EuclideanSpace ℝ (Fin d) → ℝ) x|
      ≤ ∫ x : EuclideanSpace ℝ (Fin d), (lapHeatL1Const d / t) * heatKernel (2 * t) x :=
        integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
          ((integrable_heatKernel h2t).const_mul _) (.of_forall (abs_laplacian_heatKernel_le ht))
    _ = lapHeatL1Const d / t := by
        rw [integral_const_mul, integral_heatKernel h2t, mul_one]

theorem setIntegral_abs_laplacian_heatKernel_le_of_norm_ge {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    ∫ x in {x : EuclideanSpace ℝ (Fin d) | 2 * r ≤ ‖x‖},
        |Δ (heatKernel t : EuclideanSpace ℝ (Fin d) → ℝ) x| ≤
      4 * (2 + (d : ℝ) / 2) * (4 : ℝ) ^ ((d : ℝ) / 2) / r ^ 2 := by
  have h4t : 0 < 4 * t := by positivity
  set C : ℝ := 4 * (2 + (d : ℝ) / 2) * (4 : ℝ) ^ ((d : ℝ) / 2) / r ^ 2
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | 2 * r ≤ ‖x‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  calc ∫ x in {x : EuclideanSpace ℝ (Fin d) | 2 * r ≤ ‖x‖},
          |Δ (heatKernel t : EuclideanSpace ℝ (Fin d) → ℝ) x|
      ≤ ∫ x in {x : EuclideanSpace ℝ (Fin d) | 2 * r ≤ ‖x‖}, C * heatKernel (4 * t) x := by
        refine setIntegral_mono_on (integrable_laplacian_heatKernel ht).norm.integrableOn
          ((integrable_heatKernel h4t).const_mul C).integrableOn hmeas fun x hx => ?_
        exact abs_laplacian_heatKernel_le_of_norm_ge ht hr hx
    _ ≤ ∫ x : EuclideanSpace ℝ (Fin d), C * heatKernel (4 * t) x :=
        setIntegral_le_integral ((integrable_heatKernel h4t).const_mul C)
          (.of_forall fun x => mul_nonneg (by positivity) (heatKernel_pos h4t x).le)
    _ = C := by rw [integral_const_mul, integral_heatKernel h4t, mul_one]

private lemma norm_traceL_iteratedFDeriv_le (d : ℕ) :
    ‖(∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))),
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => EuclideanSpace ℝ (Fin d)) ℝ
        ![stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d)) i,
          stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d)) i])‖ ≤ (d : ℝ) := by
  calc ‖∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))),
          ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => EuclideanSpace ℝ (Fin d)) ℝ
            ![stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d)) i,
              stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d)) i]‖
      ≤ ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))),
          ‖ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => EuclideanSpace ℝ (Fin d)) ℝ
            ![stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d)) i,
              stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d)) i]‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))), (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ =>
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun m => ?_
        simp only [ContinuousMultilinearMap.apply_apply, one_mul]
        refine (m.le_opNorm _).trans ?_
        rw [Fin.prod_univ_two]
        simp [(stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))).norm_eq_one i]
    _ = (d : ℝ) := by simp

/-- Scale-invariant temporal difference `L¹` bound for `Δ K_t`. -/
theorem exists_integral_abs_laplacian_heatKernel_sub_time_le (d : ℕ) :
    ∃ C > 0, ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ 2 * a →
      ∫ x : EuclideanSpace ℝ (Fin d),
        |Δ (heatKernel b : EuclideanSpace ℝ (Fin d) → ℝ) x -
          Δ (heatKernel a : EuclideanSpace ℝ (Fin d) → ℝ) x| ≤
        C * (b - a) * a ^ (-2 : ℝ) := by
  obtain ⟨C₀, hC₀, hbound⟩ :=
    exists_integral_norm_iteratedFDeriv_heatKernel_sub_mul_rpow_le
      (E := EuclideanSpace ℝ (Fin d)) 2 le_rfl
  refine ⟨max ((d : ℝ) * C₀) 1, by positivity, fun a b ha hab hb2 => ?_⟩
  have hb : 0 < b := ha.trans_le hab
  set L : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => EuclideanSpace ℝ (Fin d)) ℝ →L[ℝ] ℝ :=
    ∑ i, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => EuclideanSpace ℝ (Fin d)) ℝ
      ![stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d)) i,
        stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d)) i]
  have hLnorm : ‖L‖ ≤ (d : ℝ) := norm_traceL_iteratedFDeriv_le d
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      |Δ (heatKernel b : EuclideanSpace ℝ (Fin d) → ℝ) x -
        Δ (heatKernel a : EuclideanSpace ℝ (Fin d) → ℝ) x| ≤
      (d : ℝ) * ‖iteratedFDeriv ℝ 2 (heatKernel b : EuclideanSpace ℝ (Fin d) → ℝ) x -
        iteratedFDeriv ℝ 2 (heatKernel a : EuclideanSpace ℝ (Fin d) → ℝ) x‖ := by
    intro x
    rw [laplacian_eq_traceL_iteratedFDeriv, laplacian_eq_traceL_iteratedFDeriv, ← map_sub,
      ← Real.norm_eq_abs]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hLnorm (norm_nonneg _))
  have hint_rhs : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      ‖iteratedFDeriv ℝ 2 (heatKernel b : EuclideanSpace ℝ (Fin d) → ℝ) x -
        iteratedFDeriv ℝ 2 (heatKernel a : EuclideanSpace ℝ (Fin d) → ℝ) x‖) volume := by
    have h1 := integrable_norm_iteratedFDeriv_heatKernel_mul_rpow
      (E := EuclideanSpace ℝ (Fin d)) hb 2 le_rfl
    have h2 := integrable_norm_iteratedFDeriv_heatKernel_mul_rpow
      (E := EuclideanSpace ℝ (Fin d)) ha 2 le_rfl
    simp only [Real.rpow_zero, mul_one] at h1 h2
    have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) =>
        ‖iteratedFDeriv ℝ 2 (heatKernel b : EuclideanSpace ℝ (Fin d) → ℝ) x -
          iteratedFDeriv ℝ 2 (heatKernel a : EuclideanSpace ℝ (Fin d) → ℝ) x‖) volume :=
      ((((contDiff_heatKernel (k := ⊤) b).continuous_iteratedFDeriv le_top).sub
        ((contDiff_heatKernel (k := ⊤) a).continuous_iteratedFDeriv le_top)).norm
        ).aestronglyMeasurable
    refine (h1.add h2).mono' hmeas (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_sub_le _ _
  have hbound' := hbound a b ha hab hb2
  simp only [Real.rpow_zero, mul_one, zero_sub] at hbound'
  have hexp : (-((2 : ℕ) : ℝ) - 2) / 2 = -2 := by norm_num
  rw [hexp] at hbound'
  calc ∫ x : EuclideanSpace ℝ (Fin d),
        |Δ (heatKernel b : EuclideanSpace ℝ (Fin d) → ℝ) x -
          Δ (heatKernel a : EuclideanSpace ℝ (Fin d) → ℝ) x|
      ≤ ∫ x : EuclideanSpace ℝ (Fin d), (d : ℝ) *
          ‖iteratedFDeriv ℝ 2 (heatKernel b : EuclideanSpace ℝ (Fin d) → ℝ) x -
            iteratedFDeriv ℝ 2 (heatKernel a : EuclideanSpace ℝ (Fin d) → ℝ) x‖ :=
        integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
          (hint_rhs.const_mul _) (.of_forall hpt)
    _ = (d : ℝ) * ∫ x : EuclideanSpace ℝ (Fin d),
          ‖iteratedFDeriv ℝ 2 (heatKernel b : EuclideanSpace ℝ (Fin d) → ℝ) x -
            iteratedFDeriv ℝ 2 (heatKernel a : EuclideanSpace ℝ (Fin d) → ℝ) x‖ :=
        integral_const_mul _ _
    _ ≤ (d : ℝ) * (C₀ * (b - a) * a ^ (-2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hbound' (Nat.cast_nonneg d)
    _ = ((d : ℝ) * C₀) * (b - a) * a ^ (-2 : ℝ) := by ring
    _ ≤ max ((d : ℝ) * C₀) 1 * (b - a) * a ^ (-2 : ℝ) := by
        have hba : 0 ≤ b - a := sub_nonneg.2 hab
        gcongr
        exact le_max_left _ _

/-- Scale-invariant spatial translation `L¹` bound for `Δ K_u`. -/
theorem exists_integral_abs_laplacian_heatKernel_sub_space_le (d : ℕ) :
    ∃ C > 0, ∀ u : ℝ, 0 < u → ∀ h : EuclideanSpace ℝ (Fin d),
      ∫ x : EuclideanSpace ℝ (Fin d),
        |Δ (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ) (x - h) -
          Δ (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ) x| ≤
        C * ‖h‖ * u ^ (-3 / 2 : ℝ) := by
  obtain ⟨C₀, hbound⟩ :=
    exists_integral_norm_iteratedFDeriv_heatKernel_le (E := EuclideanSpace ℝ (Fin d)) 3
  refine ⟨max ((d : ℝ) * max C₀ 1) 1, by positivity, fun u hu h => ?_⟩
  set L : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => EuclideanSpace ℝ (Fin d)) ℝ →L[ℝ] ℝ :=
    ∑ i, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => EuclideanSpace ℝ (Fin d)) ℝ
      ![stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d)) i,
        stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d)) i]
  have hLnorm : ‖L‖ ≤ (d : ℝ) := norm_traceL_iteratedFDeriv_le d
  have hΔ_eq : Δ (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ) =
      L ∘ iteratedFDeriv ℝ 2 (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ) :=
    funext (laplacian_eq_traceL_iteratedFDeriv _)
  have hfd_le : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ (Δ (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ)) x‖ ≤
        (d : ℝ) * ‖iteratedFDeriv ℝ 3 (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ) x‖ := by
    intro x
    have hdiff2 : DifferentiableAt ℝ
        (iteratedFDeriv ℝ 2 (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ)) x :=
      (contDiff_heatKernel (E := EuclideanSpace ℝ (Fin d)) (k := ⊤) u).differentiable_iteratedFDeriv
        (WithTop.coe_lt_top _) x
    rw [hΔ_eq, (L.hasFDerivAt.comp x hdiff2.hasFDerivAt).fderiv]
    calc ‖L.comp (fderiv ℝ (iteratedFDeriv ℝ 2 (heatKernel u)) x)‖
        ≤ ‖L‖ * ‖fderiv ℝ (iteratedFDeriv ℝ 2 (heatKernel u)) x‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖L‖ * ‖iteratedFDeriv ℝ 3 (heatKernel u) x‖ := by
          rw [norm_fderiv_iteratedFDeriv]
      _ ≤ (d : ℝ) * ‖iteratedFDeriv ℝ 3 (heatKernel u) x‖ :=
          mul_le_mul_of_nonneg_right hLnorm (norm_nonneg _)
  have hint3 : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      ‖iteratedFDeriv ℝ 3 (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ) x‖) volume := by
    simpa using integrable_norm_iteratedFDeriv_heatKernel_mul_rpow
      (E := EuclideanSpace ℝ (Fin d)) hu 3 le_rfl
  have hC1 : ContDiff ℝ 1 (Δ (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ)) :=
    (contDiff_heatKernel (E := EuclideanSpace ℝ (Fin d)) (k := ⊤) u).laplacian (by simp)
  have hint_fd : Integrable (fderiv ℝ (Δ (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ))) volume :=
    (hint3.const_mul (d : ℝ)).mono' (hC1.continuous_fderiv one_ne_zero).aestronglyMeasurable
      (.of_forall hfd_le)
  have htrans := hC1.eLpNorm_comp_add_sub_le_mul_eLpNorm_fderiv (mu := volume) le_rfl (-h)
  have hsub_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      Δ (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ) (x - h) -
        Δ (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ) x) volume :=
    ((integrable_laplacian_heatKernel hu).comp_sub_right h).sub (integrable_laplacian_heatKernel hu)
  have hsub_eq : (fun x : EuclideanSpace ℝ (Fin d) =>
      Δ (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ) (x + -h) -
        Δ (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ) x) =
      (fun x => Δ (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ) (x - h) -
        Δ (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ) x) := by
    ext x; simp [sub_eq_add_neg]
  rw [hsub_eq, eLpNorm_one_eq_lintegral_eNorm hsub_int.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm hint_fd.aestronglyMeasurable, eNorm_neg] at htrans
  have htoReal : ∫ x : EuclideanSpace ℝ (Fin d),
        |Δ (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ) (x - h) -
          Δ (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ) x| ≤
      ‖h‖ * ∫ x : EuclideanSpace ℝ (Fin d),
        ‖fderiv ℝ (Δ (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ)) x‖ := by
    have h1 : ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin d),
        |Δ (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ) (x - h) -
          Δ (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ) x|) =
        ∫⁻ x : EuclideanSpace ℝ (Fin d),
          ‖Δ (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ) (x - h) -
            Δ (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ) x‖ₑ := by
      simp_rw [← Real.norm_eq_abs]
      rw [ofReal_integral_eq_lintegral_ofReal hsub_int.norm (.of_forall fun _ => norm_nonneg _)]
      exact lintegral_congr fun x => by rw [ofReal_norm]
    have h2 : ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin d),
        ‖fderiv ℝ (Δ (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ)) x‖) =
        ∫⁻ x : EuclideanSpace ℝ (Fin d),
          ‖fderiv ℝ (Δ (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ)) x‖ₑ := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_fd.norm (.of_forall fun _ => norm_nonneg _)]
      exact lintegral_congr fun x => by rw [ofReal_norm]
    have hle : ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin d),
          |Δ (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ) (x - h) -
            Δ (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ) x|) ≤
        ENNReal.ofReal (‖h‖ * ∫ x : EuclideanSpace ℝ (Fin d),
          ‖fderiv ℝ (Δ (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ)) x‖) := by
      rw [h1, ENNReal.ofReal_mul (norm_nonneg h), ofReal_norm, h2]
      exact htrans
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg h)
      (integral_nonneg fun _ => norm_nonneg _))).1 hle
  have hfd_int : ∫ x : EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ (Δ (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ)) x‖ ≤
      ((d : ℝ) * max C₀ 1) * u ^ (-3 / 2 : ℝ) := by
    calc ∫ x : EuclideanSpace ℝ (Fin d),
          ‖fderiv ℝ (Δ (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ)) x‖
        ≤ ∫ x : EuclideanSpace ℝ (Fin d), (d : ℝ) *
            ‖iteratedFDeriv ℝ 3 (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ) x‖ :=
          integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
            (hint3.const_mul _) (.of_forall hfd_le)
      _ = (d : ℝ) * ∫ x : EuclideanSpace ℝ (Fin d),
            ‖iteratedFDeriv ℝ 3 (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ) x‖ :=
          integral_const_mul _ _
      _ ≤ (d : ℝ) * (C₀ * u ^ (-(3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (by simpa using hbound u hu) (Nat.cast_nonneg d)
      _ ≤ (d : ℝ) * (max C₀ 1 * u ^ (-3 / 2 : ℝ)) := by
          gcongr
          exact le_max_left _ _
      _ = ((d : ℝ) * max C₀ 1) * u ^ (-3 / 2 : ℝ) := by ring
  calc ∫ x : EuclideanSpace ℝ (Fin d),
        |Δ (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ) (x - h) -
          Δ (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ) x|
      ≤ ‖h‖ * (((d : ℝ) * max C₀ 1) * u ^ (-3 / 2 : ℝ)) :=
        htoReal.trans (mul_le_mul_of_nonneg_left hfd_int (norm_nonneg h))
    _ = ((d : ℝ) * max C₀ 1) * ‖h‖ * u ^ (-3 / 2 : ℝ) := by ring
    _ ≤ max ((d : ℝ) * max C₀ 1) 1 * ‖h‖ * u ^ (-3 / 2 : ℝ) := by
        gcongr
        exact le_max_left _ _

/-- **Spatial Fourier transform of `Δ K_t`**: `𝓕 (Δ K_t)(ξ) = -4π² ‖ξ‖² exp(-4π² t ‖ξ‖²)`. -/
theorem fourier_laplacian_heatKernel {t : ℝ} (ht : 0 < t) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin d) =>
        (Δ (heatKernel t : EuclideanSpace ℝ (Fin d) → ℝ) x : ℂ)) ξ =
      (-(4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (Real.exp (-(4 * π ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) := by
  let E := EuclideanSpace ℝ (Fin d)
  set F : ℝ → E → ℂ := fun s x => 𝐞 (-⟪x, ξ⟫) • (heatKernel s x : ℂ)
  set F' : ℝ → E → ℂ := fun s x =>
    𝐞 (-⟪x, ξ⟫) • (Δ (heatKernel s : E → ℝ) x : ℂ)
  set I : Set ℝ := Ioo (t / 2) (2 * t)
  have hI_nhds : I ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have hfin : (Module.finrank ℝ E : ℝ) = (d : ℝ) := by simp [E]
  set B : ℝ := (lapHeatL1Const d / (t / 2)) * (4 : ℝ) ^ ((d : ℝ) / 2)
  set bound : E → ℝ := fun x => B * heatKernel (4 * t) x
  have hbound_int : Integrable bound volume :=
    (integrable_heatKernel (E := E) (by positivity : 0 < 4 * t)).const_mul B
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume :=
    Filter.Eventually.of_forall fun s =>
      (((Real.continuous_fourierChar.comp (continuous_inner.comp
        (continuous_id.prodMk continuous_const)).neg).smul
        (Complex.continuous_ofReal.comp
          (contDiff_heatKernel (k := ⊤) s).continuous)).aestronglyMeasurable)
  have hF_int : Integrable (F t) volume := by
    refine (integrable_heatKernel (E := E) ht).mono' hF_meas.self_of_nhds (.of_forall fun x => ?_)
    simp [F, Circle.smul_def, abs_of_pos (heatKernel_pos ht x)]
  have hF'_meas : AEStronglyMeasurable (F' t) volume :=
    ((Real.continuous_fourierChar.comp (continuous_inner.comp
      (continuous_id.prodMk continuous_const)).neg).smul
      (Complex.continuous_ofReal.comp
        (contDiff_heatKernel (E := E) (k := 2) t).continuous_laplacian)).aestronglyMeasurable
  have h_bound : ∀ᵐ x : E ∂volume, ∀ s ∈ I, ‖F' s x‖ ≤ bound x := by
    refine .of_forall fun x s hs => ?_
    have hs0 : 0 < s := by linarith [hs.1]
    have h2s : 0 < 2 * s := by positivity
    have hK_le : heatKernel (2 * s) x ≤ (4 : ℝ) ^ ((d : ℝ) / 2) * heatKernel (4 * t) x := by
      rw [heatKernel_apply, heatKernel_apply, hfin]
      have hpow : (4 * π * (2 * s)) ^ (-(d : ℝ) / 2) ≤
          (4 : ℝ) ^ ((d : ℝ) / 2) * (4 * π * (4 * t)) ^ (-(d : ℝ) / 2) := by
        have h2 : (4 * π * (2 * s)) ^ (-(d : ℝ) / 2) ≤
            (4 * π * (4 * t) / 4) ^ (-(d : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity)
            (by rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]; nlinarith [Real.pi_pos, hs.1])
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg d)) zero_le_two)
        refine h2.trans_eq ?_
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
          Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4), mul_comm]
        congr 1
        rw [neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), inv_inv]
      have hexp : Real.exp (-‖x‖ ^ 2 / (4 * (2 * s))) ≤
          Real.exp (-‖x‖ ^ 2 / (4 * (4 * t))) := by
        apply Real.exp_le_exp.2
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [hs.2])
      calc (4 * π * (2 * s)) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * (2 * s)))
          ≤ ((4 : ℝ) ^ ((d : ℝ) / 2) * (4 * π * (4 * t)) ^ (-(d : ℝ) / 2)) *
              Real.exp (-‖x‖ ^ 2 / (4 * (4 * t))) :=
            mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
        _ = (4 : ℝ) ^ ((d : ℝ) / 2) *
              ((4 * π * (4 * t)) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * (4 * t)))) := by
            ring
    have hnormF' : ‖F' s x‖ = |Δ (heatKernel s : E → ℝ) x| := by
      simp [F', Circle.smul_def, Complex.norm_real, Real.norm_eq_abs]
    rw [hnormF']
    calc |Δ (heatKernel s : E → ℝ) x|
        ≤ (lapHeatL1Const d / s) * heatKernel (2 * s) x := abs_laplacian_heatKernel_le hs0 x
      _ ≤ (lapHeatL1Const d / (t / 2)) * ((4 : ℝ) ^ ((d : ℝ) / 2) * heatKernel (4 * t) x) :=
          mul_le_mul
            (div_le_div_of_nonneg_left (lapHeatL1Const_pos d).le (by positivity) hs.1.le)
            hK_le (heatKernel_pos h2s x).le (by have := lapHeatL1Const_pos d; positivity)
      _ = bound x := by simp [bound, B]; ring
  have h_diff : ∀ᵐ x : E ∂volume, ∀ s ∈ I, HasDerivAt (F · x) (F' s x) s := by
    refine .of_forall fun x s hs => ?_
    have hs0 : 0 < s := by linarith [hs.1]
    have hd := (hasDerivAt_heatKernel (E := E) hs0 x).ofReal_comp
    simpa [F, F', Circle.smul_def] using hd.const_mul (𝐞 (-⟪x, ξ⟫) : ℂ)
  have hderiv1 : HasDerivAt (fun s => ∫ x : E, F s x) (∫ x : E, F' t x) t :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hI_nhds hF_meas hF_int hF'_meas
      h_bound hbound_int h_diff).2
  have hfeq : (fun s => ∫ x : E, F s x) =ᶠ[𝓝 t]
      fun s => (Real.exp (-(4 * π ^ 2 * s * ‖ξ‖ ^ 2)) : ℂ) := by
    filter_upwards [hI_nhds] with s hs
    have hs0 : 0 < s := by linarith [hs.1]
    simpa [F, Real.fourier_eq] using fourier_heatKernel (E := E) hs0 ξ
  have hderiv2 : HasDerivAt (fun s => (Real.exp (-(4 * π ^ 2 * s * ‖ξ‖ ^ 2)) : ℂ))
      ((-(4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (Real.exp (-(4 * π ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ)) t := by
    have hreal : HasDerivAt (fun s : ℝ => Real.exp (-(4 * π ^ 2 * s * ‖ξ‖ ^ 2)))
        (-(4 * π ^ 2 * ‖ξ‖ ^ 2) * Real.exp (-(4 * π ^ 2 * t * ‖ξ‖ ^ 2))) t := by
      have hlin : HasDerivAt (fun s : ℝ => -(4 * π ^ 2 * s * ‖ξ‖ ^ 2))
          (-(4 * π ^ 2 * ‖ξ‖ ^ 2)) t := by
        have h1 := ((hasDerivAt_id t).const_mul (-(4 * π ^ 2 * ‖ξ‖ ^ 2)))
        simpa using h1.congr_of_eventuallyEq (.of_forall fun s => by dsimp; ring)
      simpa [mul_comm] using hlin.exp
    simpa [Complex.ofReal_mul] using hreal.ofReal_comp
  have huniq := (hderiv1.congr_of_eventuallyEq hfeq.symm).unique hderiv2
  simpa [F', Real.fourier_eq] using huniq

/-- Semigroup compatibility of the heat kernel Laplacian: `Δ K_u ⋆ K_δ = Δ K_{u + δ}`. -/
theorem laplacian_heatKernel_convolution_heatKernel {u δ : ℝ} (hu : 0 < u) (hδ : 0 < δ) :
    Δ (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ) ⋆ heatKernel δ =
      Δ (heatKernel (u + δ) : EuclideanSpace ℝ (Fin d) → ℝ) := by
  have hcont : AEStronglyMeasurable (heatKernel δ : EuclideanSpace ℝ (Fin d) → ℝ) volume :=
    (contDiff_heatKernel (k := ⊤) δ).continuous.aestronglyMeasurable
  have hbd : ∀ᵐ y : EuclideanSpace ℝ (Fin d),
      ‖heatKernel δ y‖ ≤
        (4 * π * δ) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) :=
    .of_forall fun y => by
      rw [Real.norm_of_nonneg (heatKernel_pos hδ y).le]
      exact heatKernel_le hδ y
  ext x
  rw [← laplacian_heatKernel_convolution hu hcont hbd, heatKernel_convolution_heatKernel hu hδ]

end LaplacianHeatKernel

/-! ### Section 2: Truncated parabolic Laplacian operator and `L²` Plancherel bound -/

section ParabolicLapOp

variable {d : ℕ}

private local instance (d : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- Space-time truncated parabolic Laplacian kernel `1_{[ε, T]}(u) Δ K_u(y)`. -/
noncomputable def parabolicLapKernel (d : ℕ) (ε T : ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  if ε ≤ z.1 ∧ z.1 ≤ T then
    Δ (heatKernel z.1 : EuclideanSpace ℝ (Fin d) → ℝ) z.2
  else 0

@[simp]
theorem parabolicLapKernel_of_not_mem {d : ℕ} {ε T : ℝ} {z : ℝ × EuclideanSpace ℝ (Fin d)}
    (hz : ¬ (ε ≤ z.1 ∧ z.1 ≤ T)) :
    parabolicLapKernel d ε T z = 0 := by
  simp [parabolicLapKernel, hz]

@[simp]
theorem parabolicLapKernel_of_mem {d : ℕ} {ε T : ℝ} {z : ℝ × EuclideanSpace ℝ (Fin d)}
    (hz : ε ≤ z.1 ∧ z.1 ≤ T) :
    parabolicLapKernel d ε T z = Δ (heatKernel z.1 : EuclideanSpace ℝ (Fin d) → ℝ) z.2 := by
  simp [parabolicLapKernel, hz]

theorem parabolicLapKernel_apply (d : ℕ) (ε T : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    parabolicLapKernel d ε T z =
      if ε ≤ z.1 ∧ z.1 ≤ T then
        Δ (heatKernel z.1 : EuclideanSpace ℝ (Fin d) → ℝ) z.2
      else 0 :=
  rfl

theorem measurable_heatKernel_uncurry (d : ℕ) :
    Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) => heatKernel z.1 z.2) := by
  have heq : (fun z : ℝ × EuclideanSpace ℝ (Fin d) => heatKernel z.1 z.2) =
      fun z => (4 * π * z.1) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) *
        Real.exp (-‖z.2‖ ^ 2 / (4 * z.1)) := by
    ext z; exact heatKernel_apply z.1 z.2
  rw [heq]
  exact ((measurable_const.mul measurable_fst).pow_const _).mul
    (Real.continuous_exp.measurable.comp
      ((((continuous_norm.measurable.comp measurable_snd).pow_const 2).neg).div
        (measurable_const.mul measurable_fst)))

theorem measurable_laplacian_heatKernel_uncurry (d : ℕ) :
    Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      Δ (heatKernel z.1 : EuclideanSpace ℝ (Fin d) → ℝ) z.2) := by
  have heq : (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
        Δ (heatKernel z.1 : EuclideanSpace ℝ (Fin d) → ℝ) z.2) =
      fun z => (‖z.2‖ ^ 2 / (4 * z.1 ^ 2) -
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / (2 * z.1)) *
        heatKernel z.1 z.2 := by
    ext z; exact laplacian_heatKernel z.1 z.2
  rw [heq]
  exact (((((continuous_norm.measurable.comp measurable_snd).pow_const 2).div
    (measurable_const.mul (measurable_fst.pow_const 2))).sub
    (measurable_const.div (measurable_const.mul measurable_fst)))).mul
    (measurable_heatKernel_uncurry d)

theorem measurable_parabolicLapKernel (d : ℕ) (ε T : ℝ) :
    Measurable (parabolicLapKernel d ε T) := by
  have hset : MeasurableSet {z : ℝ × EuclideanSpace ℝ (Fin d) | ε ≤ z.1 ∧ z.1 ≤ T} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  have heq : parabolicLapKernel d ε T =
      {z : ℝ × EuclideanSpace ℝ (Fin d) | ε ≤ z.1 ∧ z.1 ≤ T}.indicator
        (fun z => Δ (heatKernel z.1 : EuclideanSpace ℝ (Fin d) → ℝ) z.2) := by
    ext z; simp [parabolicLapKernel, Set.indicator]
  rw [heq]
  exact (measurable_laplacian_heatKernel_uncurry d).indicator hset

theorem integrable_parabolicLapKernel {ε T : ℝ} (hε : 0 < ε) (_hεT : ε ≤ T) :
    Integrable (parabolicLapKernel d ε T) volume := by
  refine ⟨(measurable_parabolicLapKernel d ε T).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hton : ∫⁻ z : ℝ × EuclideanSpace ℝ (Fin d), ‖parabolicLapKernel d ε T z‖ₑ ∂volume =
      ∫⁻ u : ℝ, ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖parabolicLapKernel d ε T (u, y)‖ₑ := by
    rw [Measure.volume_eq_prod, lintegral_prod _
      (measurable_parabolicLapKernel d ε T).eNorm.aemeasurable]
  rw [hton]
  have hinner : ∀ u : ℝ, ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖parabolicLapKernel d ε T (u, y)‖ₑ ≤
      (Icc ε T).indicator (fun _ => ENNReal.ofReal (lapHeatL1Const d / ε)) u := by
    intro u
    by_cases hu : u ∈ Icc ε T
    · rw [Set.indicator_of_mem hu]
      have hu0 : 0 < u := hε.trans_le hu.1
      have h1 : ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖parabolicLapKernel d ε T (u, y)‖ₑ =
          ENNReal.ofReal (∫ y : EuclideanSpace ℝ (Fin d),
            |Δ (heatKernel u : EuclideanSpace ℝ (Fin d) → ℝ) y|) := by
        simp_rw [← Real.norm_eq_abs]
        rw [ofReal_integral_eq_lintegral_ofReal (integrable_laplacian_heatKernel hu0).norm
          (.of_forall fun _ => norm_nonneg _)]
        refine lintegral_congr fun y => ?_
        simp only [parabolicLapKernel, hu.1, hu.2, and_self, ↓reduceIte]
        rw [← ofReal_norm, Real.norm_eq_abs]
      rw [h1]
      exact ENNReal.ofReal_le_ofReal ((integral_abs_laplacian_heatKernel_le hu0).trans
        (div_le_div_of_nonneg_left (lapHeatL1Const_pos d).le hε hu.1))
    · rw [Set.indicator_of_notMem hu]
      have h0 : ∀ y : EuclideanSpace ℝ (Fin d), parabolicLapKernel d ε T (u, y) = 0 := fun y => by
        simp [parabolicLapKernel, show ¬ (ε ≤ u ∧ u ≤ T) from hu]
      simp [h0]
  calc ∫⁻ u : ℝ, ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖parabolicLapKernel d ε T (u, y)‖ₑ
      ≤ ∫⁻ u : ℝ, (Icc ε T).indicator (fun _ => ENNReal.ofReal (lapHeatL1Const d / ε)) u :=
        lintegral_mono hinner
    _ = ENNReal.ofReal (lapHeatL1Const d / ε) * volume (Icc ε T) :=
        lintegral_indicator_const measurableSet_Icc _
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)

/-- Truncated parabolic Laplacian operator `T_{Δ, ε, T} F = (1_{[ε, T]} Δ K) ⋆ F`. -/
noncomputable def parabolicLapOp (d : ℕ) (ε T : ℝ)
    (F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
  parabolicLapKernel d ε T ⋆ F

@[simp]
theorem parabolicLapOp_zero (d : ℕ) (ε T : ℝ) :
    parabolicLapOp d ε T 0 = 0 := by
  ext z
  simp [parabolicLapOp, convolution_lsmul]

theorem parabolicLapOp_def (d : ℕ) (ε T : ℝ) (F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    parabolicLapOp d ε T F = parabolicLapKernel d ε T ⋆ F :=
  rfl

theorem aestronglyMeasurable_parabolicLapOp {ε T : ℝ} (hε : 0 < ε) (hεT : ε ≤ T)
    {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hF : AEStronglyMeasurable F volume) :
    AEStronglyMeasurable (parabolicLapOp d ε T F) volume :=
  (integrable_parabolicLapKernel hε hεT).aestronglyMeasurable.convolution
    (ContinuousLinearMap.lsmul ℝ ℝ) hF

theorem eLpNorm_parabolicLapOp_le_young {ε T : ℝ} (hε : 0 < ε) (hεT : ε ≤ T)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : AEStronglyMeasurable F volume) :
    eLpNorm (parabolicLapOp d ε T F) q volume ≤
      eLpNorm (parabolicLapKernel d ε T) 1 volume * eLpNorm F q volume := by
  have hL : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => by simp [norm_mul])
  refine (MeasureTheory.eLpNorm_convolution_le (ContinuousLinearMap.lsmul ℝ ℝ)
    (integrable_parabolicLapKernel hε hεT).aestronglyMeasurable hF hq).trans ?_
  gcongr
  exact mul_le_of_le_one_left' hL

theorem memLp_parabolicLapOp {ε T : ℝ} (hε : 0 < ε) (hεT : ε ≤ T)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : MemLp F q volume) :
    MemLp (parabolicLapOp d ε T F) q volume :=
  (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hq)).2 <|
    (eLpNorm_parabolicLapOp_le_young hε hεT hq hF.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top
        (memLp_one_iff_integrable.2 (integrable_parabolicLapKernel hε hεT)).eLpNorm_lt_top
        hF.eLpNorm_lt_top)

theorem parabolicLapOp_add_ae {ε T : ℝ} (hε : 0 < ε) (hεT : ε ≤ T)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hqtop : q ≠ ∞)
    {F₁ F₂ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF₁ : MemLp F₁ q volume) (hF₂ : MemLp F₂ q volume) :
    parabolicLapOp d ε T (F₁ + F₂) =ᵐ[volume]
      parabolicLapOp d ε T F₁ + parabolicLapOp d ε T F₂ := by
  have : Fact (1 ≤ q) := ⟨hq⟩
  have hk := integrable_parabolicLapKernel (d := d) hε hεT
  have h1 := convolutionLp_ae_eq_convolution hqtop hk hF₁
  have h2 := convolutionLp_ae_eq_convolution hqtop hk hF₂
  have h12 := convolutionLp_ae_eq_convolution hqtop hk (hF₁.add hF₂)
  have htoLp : (hF₁.add hF₂).toLp (F₁ + F₂) = hF₁.toLp F₁ + hF₂.toLp F₂ :=
    Lp.ext (by
      filter_upwards [(hF₁.add hF₂).coeFn_toLp, Lp.coeFn_add (hF₁.toLp F₁) (hF₂.toLp F₂),
        hF₁.coeFn_toLp, hF₂.coeFn_toLp] with z hz hadd h1z h2z
      rw [hz, hadd, Pi.add_apply, Pi.add_apply, h1z, h2z])
  have hmap : convolutionLp hqtop (parabolicLapKernel d ε T) volume ((hF₁.add hF₂).toLp (F₁ + F₂)) =
      convolutionLp hqtop (parabolicLapKernel d ε T) volume (hF₁.toLp F₁) +
        convolutionLp hqtop (parabolicLapKernel d ε T) volume (hF₂.toLp F₂) := by
    rw [htoLp, map_add]
  filter_upwards [h12, h1, h2, Lp.coeFn_add
    (convolutionLp hqtop (parabolicLapKernel d ε T) volume (hF₁.toLp F₁))
    (convolutionLp hqtop (parabolicLapKernel d ε T) volume (hF₂.toLp F₂))]
    with z hz12 hz1 hz2 hadd
  rw [hmap] at hz12
  simp only [Pi.add_apply, parabolicLapOp] at hz12 hz1 hz2 hadd ⊢
  rw [← hz12, hadd, hz1, hz2]

theorem parabolicLapOp_sub_ae {ε T : ℝ} (hε : 0 < ε) (hεT : ε ≤ T)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hqtop : q ≠ ∞)
    {F₁ F₂ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF₁ : MemLp F₁ q volume) (hF₂ : MemLp F₂ q volume) :
    parabolicLapOp d ε T (F₁ - F₂) =ᵐ[volume]
      parabolicLapOp d ε T F₁ - parabolicLapOp d ε T F₂ := by
  have : Fact (1 ≤ q) := ⟨hq⟩
  have hk := integrable_parabolicLapKernel (d := d) hε hεT
  have h1 := convolutionLp_ae_eq_convolution hqtop hk hF₁
  have h2 := convolutionLp_ae_eq_convolution hqtop hk hF₂
  have h12 := convolutionLp_ae_eq_convolution hqtop hk (hF₁.sub hF₂)
  have htoLp : (hF₁.sub hF₂).toLp (F₁ - F₂) = hF₁.toLp F₁ - hF₂.toLp F₂ :=
    Lp.ext (by
      filter_upwards [(hF₁.sub hF₂).coeFn_toLp, Lp.coeFn_sub (hF₁.toLp F₁) (hF₂.toLp F₂),
        hF₁.coeFn_toLp, hF₂.coeFn_toLp] with z hz hsub h1z h2z
      rw [hz, hsub, Pi.sub_apply, Pi.sub_apply, h1z, h2z])
  have hmap : convolutionLp hqtop (parabolicLapKernel d ε T) volume ((hF₁.sub hF₂).toLp (F₁ - F₂)) =
      convolutionLp hqtop (parabolicLapKernel d ε T) volume (hF₁.toLp F₁) -
        convolutionLp hqtop (parabolicLapKernel d ε T) volume (hF₂.toLp F₂) := by
    rw [htoLp, map_sub]
  filter_upwards [h12, h1, h2, Lp.coeFn_sub
    (convolutionLp hqtop (parabolicLapKernel d ε T) volume (hF₁.toLp F₁))
    (convolutionLp hqtop (parabolicLapKernel d ε T) volume (hF₂.toLp F₂))]
    with z hz12 hz1 hz2 hsub
  rw [hmap] at hz12
  simp only [Pi.sub_apply, parabolicLapOp] at hz12 hz1 hz2 hsub ⊢
  rw [← hz12, hsub, hz1, hz2]

theorem parabolicLapOp_sub_eps_ae {ε₁ ε₂ T : ℝ} (hε₁ : 0 < ε₁) (h12 : ε₁ ≤ ε₂) (h2T : ε₂ ≤ T)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hqtop : q ≠ ∞)
    {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hF : MemLp F q volume) :
    (fun z => parabolicLapOp d ε₁ T F z - parabolicLapOp d ε₂ T F z) =ᵐ[volume]
      parabolicLapOp d ε₁ ε₂ F := by
  have : Fact (1 ≤ q) := ⟨hq⟩
  have hk1 := integrable_parabolicLapKernel (d := d) hε₁ (h12.trans h2T)
  have hk2 := integrable_parabolicLapKernel (d := d) (hε₁.trans_le h12) h2T
  have hk12 := integrable_parabolicLapKernel (d := d) hε₁ h12
  have hker_ae : (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      parabolicLapKernel d ε₁ T z - parabolicLapKernel d ε₂ T z) =ᵐ[volume]
      parabolicLapKernel d ε₁ ε₂ := by
    have hnull : volume {z : ℝ × EuclideanSpace ℝ (Fin d) | z.1 = ε₂} = 0 := by
      have hset : {z : ℝ × EuclideanSpace ℝ (Fin d) | z.1 = ε₂} =
          {ε₂} ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))) := by ext z; simp
      rw [hset, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun z hz => ?_) hnull
    by_contra hne
    apply hz
    simp only [parabolicLapKernel]
    by_cases h1 : ε₁ ≤ z.1 ∧ z.1 ≤ T <;> by_cases h2 : ε₂ ≤ z.1 ∧ z.1 ≤ T <;>
      by_cases h3 : ε₁ ≤ z.1 ∧ z.1 ≤ ε₂ <;> simp_all <;> grind
  have hL_eq : convolutionLp hqtop (parabolicLapKernel d ε₁ T) volume (hF.toLp F) -
      convolutionLp hqtop (parabolicLapKernel d ε₂ T) volume (hF.toLp F) =
      convolutionLp hqtop (parabolicLapKernel d ε₁ ε₂) volume (hF.toLp F) := by
    rw [convolutionLp_apply hqtop hk1, convolutionLp_apply hqtop hk2,
      convolutionLp_apply hqtop hk12,
      ← integral_sub (integrable_smul_translateLp hqtop hk1 _)
        (integrable_smul_translateLp hqtop hk2 _)]
    refine integral_congr_ae (hker_ae.mono fun z hz => ?_)
    dsimp only at hz ⊢
    rw [← sub_smul, hz]
  filter_upwards [convolutionLp_ae_eq_convolution hqtop hk1 hF,
    convolutionLp_ae_eq_convolution hqtop hk2 hF,
    convolutionLp_ae_eq_convolution hqtop hk12 hF,
    Lp.coeFn_sub (convolutionLp hqtop (parabolicLapKernel d ε₁ T) volume (hF.toLp F))
      (convolutionLp hqtop (parabolicLapKernel d ε₂ T) volume (hF.toLp F))]
    with z hz1 hz2 hz12 hsub
  rw [hL_eq] at hsub
  simp only [Pi.sub_apply] at hsub
  simp only [parabolicLapOp] at hz1 hz2 hz12 ⊢
  rw [← hz1, ← hz2, ← hsub, hz12]

private lemma norm_fourier_timeSymbol_le {ε T lam : ℝ} (hε : 0 < ε) (hεT : ε ≤ T)
    (hlam : 0 ≤ lam) (τ : ℝ) :
    ‖𝓕 (fun u : ℝ => if ε ≤ u ∧ u ≤ T then
      (-(lam : ℂ) * (Real.exp (-(lam * u)) : ℂ)) else 0) τ‖ ≤ 2 := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · have hzero : (fun u : ℝ => if ε ≤ u ∧ u ≤ T then
        (-((0 : ℝ) : ℂ) * (Real.exp (-((0 : ℝ) * u)) : ℂ)) else (0 : ℂ)) = 0 := by
      ext u; simp
    rw [hzero, Real.fourier_eq]; simp
  set α : ℂ := (lam : ℂ) + (2 * π * τ : ℝ) * Complex.I
  have hα_re : α.re = lam := by simp [α]
  have hα_norm : lam ≤ ‖α‖ := hα_re ▸ Complex.re_le_norm α
  have hα_ne : α ≠ 0 := by
    intro h0
    have : (0 : ℝ) = lam := by rw [← hα_re, h0, Complex.zero_re]
    linarith
  have hft : 𝓕 (fun u : ℝ => if ε ≤ u ∧ u ≤ T then
        (-(lam : ℂ) * (Real.exp (-(lam * u)) : ℂ)) else 0) τ =
      ∫ u in ε..T, (-(lam : ℂ)) * Complex.exp (-α * (u : ℂ)) := by
    rw [Real.fourier_eq, intervalIntegral.integral_of_le hεT, ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (.of_forall fun u => ?_)
    by_cases hu : u ∈ Icc ε T
    · simp only [hu.1, hu.2, and_self, ↓reduceIte, Set.indicator_of_mem hu, Circle.smul_def,
        smul_eq_mul, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial, Complex.ofReal_exp]
      rw [← mul_assoc, mul_comm _ (-(lam : ℂ)), mul_assoc, ← Complex.exp_add]
      congr 2; simp only [α]; push_cast; ring
    · have hnu : ¬ (ε ≤ u ∧ u ≤ T) := hu
      simp only [hnu, ↓reduceIte, Set.indicator_of_notMem hu, smul_zero]
  rw [hft]
  have hd : ∀ u ∈ uIcc ε T,
      HasDerivAt (fun s : ℝ => ((lam : ℂ) / α) * Complex.exp (-α * (s : ℂ)))
        ((-(lam : ℂ)) * Complex.exp (-α * (u : ℂ))) u := by
    intro u _
    have h1 : HasDerivAt (fun s : ℝ => -α * (s : ℂ)) (-α) u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-α)
    refine ((h1.cexp).const_mul ((lam : ℂ) / α)).congr_deriv ?_
    field_simp [hα_ne]
  have hcont : ContinuousOn (fun u : ℝ => (-(lam : ℂ)) * Complex.exp (-α * (u : ℂ))) (uIcc ε T) :=
    (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  have hexp_le : ∀ s : ℝ, 0 ≤ s → ‖Complex.exp (-α * (s : ℂ))‖ ≤ 1 := by
    intro s hs
    rw [Complex.norm_exp, show (-α * (s : ℂ)).re = -(lam * s) by simp [α]]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hlam_pos.le hs))
  calc ‖((lam : ℂ) / α) * Complex.exp (-α * (T : ℂ)) -
          ((lam : ℂ) / α) * Complex.exp (-α * (ε : ℂ))‖
      = ‖(lam : ℂ) / α‖ * ‖Complex.exp (-α * (T : ℂ)) - Complex.exp (-α * (ε : ℂ))‖ := by
        rw [← mul_sub, norm_mul]
    _ ≤ 1 * (1 + 1) := by
        refine mul_le_mul ?_ ?_ (norm_nonneg _) zero_le_one
        · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le,
            div_le_one (hlam_pos.trans_le hα_norm)]
          exact hα_norm
        · exact (norm_sub_le _ _).trans
            (add_le_add (hexp_le T (hε.le.trans hεT)) (hexp_le ε hε.le))
    _ = 2 := by norm_num

private lemma lintegral_sq_eq_lintegral_sq_fourier
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : E → ℂ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    ∫⁻ x : E, ‖f x‖ₑ ^ (2 : ℝ) ∂volume = ∫⁻ ξ : E, ‖𝓕 f ξ‖ₑ ^ (2 : ℝ) ∂volume := by
  have hp := hf1.eLpNorm_fourier_two_eq hf2
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (hf1.memLp_fourier_two hf2).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf2.aestronglyMeasurable, ENNReal.toReal_ofNat] at hp
  have hsq := congrArg (fun a : ℝ≥0∞ => a ^ (2 : ℝ)) hp.symm
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero,
    ENNReal.rpow_one, ENNReal.rpow_one] at hsq

private noncomputable def spatialFourier (F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  𝓕 (fun x => (F (t, x) : ℂ)) ξ

private lemma aestronglyMeasurable_spatialFourier
    {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hF : AEStronglyMeasurable F volume) :
    AEStronglyMeasurable
      (Function.uncurry (spatialFourier F)) volume := by
  let E := EuclideanSpace ℝ (Fin d)
  have hFc : AEStronglyMeasurable (fun z : ℝ × E => (F z : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hF
  have hmap : QuasiMeasurePreserving (fun p : (ℝ × E) × E => (p.1.1, p.2)) volume volume :=
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
      (ν := (volume : Measure E))).prodMap
      (MeasurePreserving.id (volume : Measure E)).quasiMeasurePreserving
  have hint_m : AEStronglyMeasurable
      (fun p : (ℝ × E) × E => 𝐞 (-⟪p.2, p.1.2⟫) • (F (p.1.1, p.2) : ℂ)) volume :=
    (Real.continuous_fourierChar.comp
      ((continuous_inner.comp (continuous_snd.prodMk
        (continuous_snd.comp continuous_fst))).neg)).aestronglyMeasurable.smul
      (hFc.comp_quasiMeasurePreserving hmap)
  have heq : Function.uncurry (spatialFourier F) = fun z : ℝ × E =>
      ∫ x : E, 𝐞 (-⟪x, z.2⟫) • (F (z.1, x) : ℂ) := by
    ext z; simp only [Function.uncurry, spatialFourier, Real.fourier_eq]; rfl
  rw [heq]
  exact hint_m.integral_prod_right'

private lemma memLp_two_sections_ae
    {F : ℝ × EuclideanSpace ℝ (Fin d) → ℂ} (hF1 : Integrable F volume) (hF2 : MemLp F 2 volume) :
    ∀ᵐ t : ℝ ∂volume, MemLp (fun x : EuclideanSpace ℝ (Fin d) => F (t, x)) 2 volume := by
  let E := EuclideanSpace ℝ (Fin d)
  have hF1_sec : ∀ᵐ t : ℝ ∂volume, Integrable (fun x : E => F (t, x)) volume := by
    rw [Measure.volume_eq_prod] at hF1; exact hF1.prod_right_ae
  have hfin : ∫⁻ t : ℝ, ∫⁻ x : E, ‖F (t, x)‖ₑ ^ (2 : ℝ) < ∞ := by
    rw [← lintegral_prod _ (hF2.aestronglyMeasurable.eNorm.pow_const 2), ← Measure.volume_eq_prod]
    have h := hF2.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hF2.aestronglyMeasurable, ENNReal.toReal_ofNat] at h
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).1 h
  filter_upwards [ae_lt_top' (hF2.aestronglyMeasurable.eNorm.pow_const 2).lintegral_prod_right'
    hfin.ne, hF1_sec] with t ht h1t
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    h1t.aestronglyMeasurable, ENNReal.toReal_ofNat]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ht.ne

private lemma spatialFourier_parabolicLapOp_ae {ε T : ℝ} (hε : 0 < ε) (hεT : ε ≤ T)
    {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hF1 : Integrable F volume) :
    ∀ᵐ t : ℝ ∂volume, ∀ ξ : EuclideanSpace ℝ (Fin d),
      spatialFourier (parabolicLapOp d ε T F) t ξ =
        ((fun u => if ε ≤ u ∧ u ≤ T then
            (-(4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (Real.exp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) : ℂ)
          else 0) ⋆[ContinuousLinearMap.mul ℂ ℂ]
          (fun s => spatialFourier F s ξ)) t := by
  let E := EuclideanSpace ℝ (Fin d)
  set L : ℝ × E → ℝ := parabolicLapKernel d ε T
  have hL1 : Integrable L volume := integrable_parabolicLapKernel hε hεT
  have hconv_int : ∀ᵐ t : ℝ ∂volume,
      Integrable (fun p : (ℝ × E) × E => L p.1 * F (t - p.1.1, p.2 - p.1.2)) volume := by
    have hmap : MeasurePreserving
        (fun q : ℝ × (ℝ × E) × E => ((q.1, q.2.2), q.2.1)) volume volume := by
      have h1 : MeasurePreserving
          (fun q : ℝ × (ℝ × E) × E => (q.1, (q.2.2, q.2.1))) volume volume :=
        (MeasurePreserving.id volume).prod Measure.measurePreserving_swap
      exact (volume_preserving_prodAssoc.symm MeasurableEquiv.prodAssoc).comp h1
    have hconv_prod : Integrable
        (fun p : (ℝ × E) × (ℝ × E) => L p.2 * F (p.1 - p.2)) volume := by
      rw [Measure.volume_eq_prod]
      simpa [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
        (hL1.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hF1)
    have hprod_int : Integrable
        (fun q : ℝ × (ℝ × E) × E => L q.2.1 * F (q.1 - q.2.1.1, q.2.2 - q.2.1.2)) volume := by
      simpa [Function.comp_def, Prod.sub_def] using hmap.integrable_comp_of_integrable hconv_prod
    rw [Measure.volume_eq_prod] at hprod_int
    exact hprod_int.prod_right_ae
  filter_upwards [hconv_int] with t ht
  intro ξ
  simp only [spatialFourier]
  have hct : Integrable
      (fun p : (ℝ × E) × E =>
        𝐞 (-⟪p.2, ξ⟫) • ((L p.1 * F (t - p.1.1, p.2 - p.1.2) : ℝ) : ℂ)) volume := by
    refine ht.norm.mono' ?_ (.of_forall fun p => by simp [Circle.smul_def])
    exact (Real.continuous_fourierChar.comp
      ((continuous_inner.comp (continuous_snd.prodMk continuous_const)).neg)
      ).aestronglyMeasurable.smul ht.ofReal.aestronglyMeasurable
  have hstep1 : 𝓕 (fun x => (parabolicLapOp d ε T F (t, x) : ℂ)) ξ =
      ∫ x : E, ∫ w : ℝ × E,
        𝐞 (-⟪x, ξ⟫) • ((L w * F (t - w.1, x - w.2) : ℝ) : ℂ) := by
    simp only [Real.fourier_eq, parabolicLapOp, convolution_lsmul]
    have hx_ae : ∀ᵐ x : E ∂volume,
        Integrable (fun w : ℝ × E => L w * F (t - w.1, x - w.2)) volume := by
      rw [Measure.volume_eq_prod] at ht
      exact ht.prod_left_ae
    refine integral_congr_ae (hx_ae.mono fun x hx => ?_)
    dsimp only
    have hof := Complex.ofRealCLM.integral_comp_comm hx
    simp only [Complex.ofRealCLM_apply] at hof
    change 𝐞 (-⟪x, ξ⟫) • ((∫ w : ℝ × E, L w * F (t - w.1, x - w.2) : ℝ) : ℂ) = _
    simp only [Circle.smul_def, smul_eq_mul]
    rw [← hof, ← integral_const_mul]
  rw [hstep1, ← integral_integral_swap hct]
  have hinner : ∀ w : ℝ × E,
      (∫ x : E, 𝐞 (-⟪x, ξ⟫) • ((L w * F (t - w.1, x - w.2) : ℝ) : ℂ)) =
        (𝐞 (-⟪w.2, ξ⟫) • (L w : ℂ)) * 𝓕 (fun x => (F (t - w.1, x) : ℂ)) ξ := by
    intro w
    rw [← integral_add_right_eq_self _ w.2]
    have heq : (fun x : E => 𝐞 (-⟪x + w.2, ξ⟫) •
          ((L w * F (t - w.1, x + w.2 - w.2) : ℝ) : ℂ)) =
        fun x : E => (𝐞 (-⟪w.2, ξ⟫) • (L w : ℂ)) *
          (𝐞 (-⟪x, ξ⟫) • (F (t - w.1, x) : ℂ)) := by
      ext x
      rw [add_sub_cancel_right, inner_add_left, neg_add, AddChar.map_add_eq_mul, Complex.ofReal_mul]
      simp only [Circle.smul_def, Circle.coe_mul, smul_eq_mul]
      ring
    rw [heq, integral_const_mul, ← Real.fourier_eq]
  have hint_w : Integrable (fun w : ℝ × E =>
      (𝐞 (-⟪w.2, ξ⟫) • (L w : ℂ)) * 𝓕 (fun x => (F (t - w.1, x) : ℂ)) ξ) volume := by
    rw [Measure.volume_eq_prod] at hct
    exact hct.integral_prod_left.congr (.of_forall hinner)
  simp_rw [hinner]
  rw [Measure.volume_eq_prod] at hint_w
  rw [Measure.volume_eq_prod, integral_prod _ hint_w]
  simp_rw [integral_mul_const]
  rw [convolution_def]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [ContinuousLinearMap.mul_apply']
  congr 1
  by_cases hu : ε ≤ u ∧ u ≤ T
  · have hu0 : 0 < u := hε.trans_le hu.1
    have hfu := fourier_laplacian_heatKernel (d := d) hu0 ξ
    simp only [hu, and_self, ↓reduceIte, L, parabolicLapKernel]
    simpa [Real.fourier_eq] using hfu
  · simp only [L, parabolicLapKernel, hu, ↓reduceIte, Complex.ofReal_zero, smul_zero,
      integral_zero]

private lemma lintegral_sq_spatialFourier_eq {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF1 : Integrable F volume) (hF2 : MemLp F 2 volume) :
    ∫⁻ t : ℝ, ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ‖spatialFourier F t ξ‖ₑ ^ (2 : ℝ) =
      ∫⁻ z : ℝ × EuclideanSpace ℝ (Fin d), ‖F z‖ₑ ^ (2 : ℝ) := by
  let E := EuclideanSpace ℝ (Fin d)
  set Fc : ℝ × E → ℂ := fun z => (F z : ℂ)
  have hFc1 : Integrable Fc volume := hF1.ofReal
  have hFc2 : MemLp Fc 2 volume := Complex.ofRealCLM.comp_memLp' hF2
  have hFc1_sec : ∀ᵐ t : ℝ ∂volume, Integrable (fun x : E => Fc (t, x)) volume := by
    rw [Measure.volume_eq_prod] at hFc1; exact hFc1.prod_right_ae
  have hFc2_sec := memLp_two_sections_ae hFc1 hFc2
  rw [Measure.volume_eq_prod, lintegral_prod _ (hF2.aestronglyMeasurable.eNorm.pow_const 2)]
  refine lintegral_congr_ae (hFc1_sec.and hFc2_sec |>.mono fun t ⟨h1t, h2t⟩ => ?_)
  dsimp only [spatialFourier]
  rw [show (∫⁻ ξ : E, ‖𝓕 (fun x : E => Fc (t, x)) ξ‖ₑ ^ (2 : ℝ)) =
      ∫⁻ x : E, ‖Fc (t, x)‖ₑ ^ (2 : ℝ) from (lintegral_sq_eq_lintegral_sq_fourier h1t h2t).symm]
  exact lintegral_congr fun x => by simp only [Fc, ← ofReal_norm, Complex.norm_real]

private lemma lintegral_sq_timeConv_le {ε T : ℝ} (hε : 0 < ε) (hεT : ε ≤ T)
    (ξ : EuclideanSpace ℝ (Fin d)) {f g : ℝ → ℂ} (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume)
    (hfg : g =ᵐ[volume] ((fun u : ℝ => if ε ≤ u ∧ u ≤ T then
        (-(4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (Real.exp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) : ℂ)
      else 0) ⋆[ContinuousLinearMap.mul ℂ ℂ] f)) :
    ∫⁻ t : ℝ, ‖g t‖ₑ ^ (2 : ℝ) ≤ 4 * ∫⁻ t : ℝ, ‖f t‖ₑ ^ (2 : ℝ) := by
  set m : ℝ → ℂ := fun u => if ε ≤ u ∧ u ≤ T then
    (-(4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (Real.exp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) : ℂ) else 0
  have hm_int : Integrable m volume := by
    have hcont : ContinuousOn (fun u : ℝ =>
        (-(4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (Real.exp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) : ℂ))
        (Icc ε T) :=
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (by fun_prop)))).continuousOn
    have heq : m = (Icc ε T).indicator (fun u : ℝ =>
        (-(4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (Real.exp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) : ℂ)) := by
      ext u; simp [m, Set.indicator]
    rw [heq, integrable_indicator_iff measurableSet_Icc]
    exact hcont.integrableOn_Icc
  have hconv1 : Integrable (m ⋆[ContinuousLinearMap.mul ℂ ℂ] f) volume :=
    hm_int.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hf1
  have hconv2 : MemLp (m ⋆[ContinuousLinearMap.mul ℂ ℂ] f) 2 volume := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
    refine (MeasureTheory.eLpNorm_convolution_le (ContinuousLinearMap.mul ℂ ℂ)
      hm_int.aestronglyMeasurable hf2.aestronglyMeasurable one_le_two).trans_lt ?_
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_ne_top.lt_top
      (memLp_one_iff_integrable.2 hm_int).eLpNorm_lt_top) hf2.eLpNorm_lt_top
  calc ∫⁻ t : ℝ, ‖g t‖ₑ ^ (2 : ℝ)
      = ∫⁻ t : ℝ, ‖(m ⋆[ContinuousLinearMap.mul ℂ ℂ] f) t‖ₑ ^ (2 : ℝ) :=
        lintegral_congr_ae (hfg.mono fun t ht => by dsimp only; rw [ht])
    _ = ∫⁻ τ : ℝ, ‖𝓕 (m ⋆[ContinuousLinearMap.mul ℂ ℂ] f) τ‖ₑ ^ (2 : ℝ) :=
        lintegral_sq_eq_lintegral_sq_fourier hconv1 hconv2
    _ = ∫⁻ τ : ℝ, ‖𝓕 m τ * 𝓕 f τ‖ₑ ^ (2 : ℝ) := by
        refine lintegral_congr fun τ => ?_
        rw [Real.fourier_mul_convolution_eq hm_int hf1]
    _ ≤ ∫⁻ τ : ℝ, 4 * ‖𝓕 f τ‖ₑ ^ (2 : ℝ) := by
        refine lintegral_mono fun τ => ?_
        rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
        refine mul_le_mul_left ?_ _
        have hm2 : ‖𝓕 m τ‖ₑ ≤ 2 := by
          rw [← ofReal_norm, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
          exact ENNReal.ofReal_le_ofReal
            (by
              have h0 := norm_fourier_timeSymbol_le (lam := 4 * π ^ 2 * ‖ξ‖ ^ 2)
                hε hεT (by positivity) τ
              have hm_eq : m = (fun u : ℝ => if ε ≤ u ∧ u ≤ T then
                  (-(4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) *
                    (Real.exp (-(4 * π ^ 2 * ‖ξ‖ ^ 2 * u)) : ℂ) else 0) := by
                ext u; simp only [m]; congr 1; ring_nf
              rwa [hm_eq])
        calc ‖𝓕 m τ‖ₑ ^ (2 : ℝ) ≤ (2 : ℝ≥0∞) ^ (2 : ℝ) :=
              ENNReal.rpow_le_rpow hm2 zero_le_two
          _ = 4 := by norm_num
    _ = 4 * ∫⁻ τ : ℝ, ‖𝓕 f τ‖ₑ ^ (2 : ℝ) := lintegral_const_mul' _ _ (by simp)
    _ = 4 * ∫⁻ t : ℝ, ‖f t‖ₑ ^ (2 : ℝ) := by rw [← lintegral_sq_eq_lintegral_sq_fourier hf1 hf2]

private lemma spatialFourier_swap_aestronglyMeasurable
    {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hF : AEStronglyMeasurable F volume) :
    AEStronglyMeasurable (Function.uncurry fun ξ t => spatialFourier F t ξ)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume : Measure ℝ)) := by
  have h1 : AEStronglyMeasurable (Function.uncurry (spatialFourier F))
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
    rw [← Measure.volume_eq_prod]
    exact aestronglyMeasurable_spatialFourier hF
  have h2 := h1.comp_measurePreserving
    (Measure.measurePreserving_swap (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (ν := (volume : Measure ℝ)))
  exact h2.congr (.of_forall fun ⟨_, _⟩ => rfl)

private lemma spatialFourier_L2_xi_ae {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF1 : Integrable F volume) (hF2 : MemLp F 2 volume) :
    ∀ᵐ ξ : EuclideanSpace ℝ (Fin d) ∂volume,
      Integrable (fun t : ℝ => spatialFourier F t ξ) volume ∧
        MemLp (fun t : ℝ => spatialFourier F t ξ) 2 volume := by
  let E := EuclideanSpace ℝ (Fin d)
  have hFhat_swap := spatialFourier_swap_aestronglyMeasurable hF1.aestronglyMeasurable
  have hsw : AEMeasurable (Function.uncurry fun ξ t => ‖spatialFourier F t ξ‖ₑ ^ (2 : ℝ))
      ((volume : Measure E).prod (volume : Measure ℝ)) :=
    (hFhat_swap.eNorm.pow_const 2).congr (.of_forall fun ⟨_, _⟩ => rfl)
  have hfin : ∫⁻ ξ : E, ∫⁻ t : ℝ, ‖spatialFourier F t ξ‖ₑ ^ (2 : ℝ) < ∞ := by
    rw [lintegral_lintegral_swap hsw, lintegral_sq_spatialFourier_eq hF1 hF2]
    have h := hF2.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hF2.aestronglyMeasurable, ENNReal.toReal_ofNat] at h
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).1 h
  have hL1_bound : Integrable (fun t : ℝ => ∫ x : E, ‖F (t, x)‖) volume := by
    rw [Measure.volume_eq_prod] at hF1
    exact hF1.norm.integral_prod_left
  have hsec_m : ∀ᵐ ξ : E ∂volume, AEStronglyMeasurable (fun t : ℝ => spatialFourier F t ξ)
      volume :=
    hFhat_swap.prodMk_left
  filter_upwards [ae_lt_top' hsw.lintegral_prod_right' hfin.ne, hsec_m] with ξ hξ2 hξm
  refine ⟨?_, ?_⟩
  · refine hL1_bound.mono' hξm (.of_forall fun t => ?_)
    rw [spatialFourier, Real.fourier_eq]
    calc ‖∫ x : E, 𝐞 (-⟪x, ξ⟫) • (F (t, x) : ℂ)‖
        ≤ ∫ x : E, ‖𝐞 (-⟪x, ξ⟫) • (F (t, x) : ℂ)‖ := norm_integral_le_integral_norm _
      _ = ∫ x : E, ‖F (t, x)‖ :=
          integral_congr_ae (.of_forall fun x => by simp [Circle.smul_def])
  · rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hξm,
      ENNReal.toReal_ofNat]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hξ2.ne

/-- Iterated 1D + `d`-D Plancherel `L²` bound on `L¹ ∩ L²(ℝ × ℝ^d)`. -/
private lemma lintegral_sq_parabolicLapOp_le_of_integrable {ε T : ℝ} (hε : 0 < ε) (hεT : ε ≤ T)
    {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hF1 : Integrable F volume) (hF2 : MemLp F 2 volume) :
    ∫⁻ z : ℝ × EuclideanSpace ℝ (Fin d), ‖parabolicLapOp d ε T F z‖ₑ ^ (2 : ℝ) ∂volume ≤
      4 * ∫⁻ z : ℝ × EuclideanSpace ℝ (Fin d), ‖F z‖ₑ ^ (2 : ℝ) ∂volume := by
  let E := EuclideanSpace ℝ (Fin d)
  have hG1 : Integrable (parabolicLapOp d ε T F) volume :=
    (integrable_parabolicLapKernel hε hεT).integrable_convolution
      (ContinuousLinearMap.lsmul ℝ ℝ) hF1
  have hG2 : MemLp (parabolicLapOp d ε T F) 2 volume := memLp_parabolicLapOp hε hεT one_le_two hF2
  have hGhat_meas : AEStronglyMeasurable
      (Function.uncurry (spatialFourier (parabolicLapOp d ε T F)))
      ((volume : Measure ℝ).prod (volume : Measure E)) := by
    rw [← Measure.volume_eq_prod]
    exact aestronglyMeasurable_spatialFourier hG1.aestronglyMeasurable
  have hFhat_swap := spatialFourier_swap_aestronglyMeasurable hF1.aestronglyMeasurable
  have hGhat_eq := spatialFourier_parabolicLapOp_ae hε hεT hF1
  have h1d_bound : ∀ᵐ ξ : E ∂volume,
      ∫⁻ t : ℝ, ‖spatialFourier (parabolicLapOp d ε T F) t ξ‖ₑ ^ (2 : ℝ) ≤
        4 * ∫⁻ t : ℝ, ‖spatialFourier F t ξ‖ₑ ^ (2 : ℝ) := by
    filter_upwards [spatialFourier_L2_xi_ae hF1 hF2] with ξ ⟨hF1ξ, hF2ξ⟩
    exact lintegral_sq_timeConv_le hε hεT ξ hF1ξ hF2ξ (hGhat_eq.mono fun t ht => ht ξ)
  have hswG : AEMeasurable
      (Function.uncurry fun t ξ => ‖spatialFourier (parabolicLapOp d ε T F) t ξ‖ₑ ^ (2 : ℝ))
      ((volume : Measure ℝ).prod (volume : Measure E)) :=
    (hGhat_meas.eNorm.pow_const 2).congr (.of_forall fun ⟨_, _⟩ => rfl)
  have hswF : AEMeasurable (Function.uncurry fun ξ t => ‖spatialFourier F t ξ‖ₑ ^ (2 : ℝ))
      ((volume : Measure E).prod (volume : Measure ℝ)) :=
    (hFhat_swap.eNorm.pow_const 2).congr (.of_forall fun ⟨_, _⟩ => rfl)
  calc ∫⁻ z : ℝ × E, ‖parabolicLapOp d ε T F z‖ₑ ^ (2 : ℝ)
      = ∫⁻ t : ℝ, ∫⁻ ξ : E, ‖spatialFourier (parabolicLapOp d ε T F) t ξ‖ₑ ^ (2 : ℝ) :=
        (lintegral_sq_spatialFourier_eq hG1 hG2).symm
    _ = ∫⁻ ξ : E, ∫⁻ t : ℝ, ‖spatialFourier (parabolicLapOp d ε T F) t ξ‖ₑ ^ (2 : ℝ) :=
        lintegral_lintegral_swap hswG
    _ ≤ ∫⁻ ξ : E, 4 * ∫⁻ t : ℝ, ‖spatialFourier F t ξ‖ₑ ^ (2 : ℝ) := lintegral_mono_ae h1d_bound
    _ = 4 * ∫⁻ ξ : E, ∫⁻ t : ℝ, ‖spatialFourier F t ξ‖ₑ ^ (2 : ℝ) :=
        lintegral_const_mul' _ _ (by simp)
    _ = 4 * ∫⁻ t : ℝ, ∫⁻ ξ : E, ‖spatialFourier F t ξ‖ₑ ^ (2 : ℝ) := by
        rw [lintegral_lintegral_swap hswF]
    _ = 4 * ∫⁻ z : ℝ × E, ‖F z‖ₑ ^ (2 : ℝ) := by
        rw [lintegral_sq_spatialFourier_eq hF1 hF2]

/-- Uniform `L²` bound `∫ |T_{Δ, ε, T} F|² ≤ 4 ∫ |F|²` for ALL `F ∈ L²(ℝ × ℝ^d)`. -/
theorem lintegral_sq_parabolicLapOp_le {ε T : ℝ} (hε : 0 < ε) (hεT : ε ≤ T)
    {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hF2 : MemLp F 2 volume) :
    ∫⁻ z : ℝ × EuclideanSpace ℝ (Fin d), ‖parabolicLapOp d ε T F z‖ₑ ^ (2 : ℝ) ∂volume ≤
      4 * ∫⁻ z : ℝ × EuclideanSpace ℝ (Fin d), ‖F z‖ₑ ^ (2 : ℝ) ∂volume := by
  let E := EuclideanSpace ℝ (Fin d)
  set Fseq : ℕ → ℝ × E → ℝ := fun n => (Metric.ball (0 : ℝ × E) (n : ℝ)).indicator F
  have hFseq2 : ∀ n, MemLp (Fseq n) 2 volume := fun n =>
    hF2.indicator
      (measurableSet_ball : MeasurableSet (Metric.ball (0 : ℝ × E) (n : ℝ))).nullMeasurableSet
  have hFseq1 : ∀ n, Integrable (Fseq n) volume := by
    intro n
    have hfin : volume (Metric.ball (0 : ℝ × E) (n : ℝ)) < ∞ := MeasureTheory.measure_ball_lt_top
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℝ × E) (n : ℝ))) :=
      isFiniteMeasure_restrict.2 hfin.ne
    have hon : IntegrableOn F (Metric.ball (0 : ℝ × E) (n : ℝ)) volume :=
      (hF2.restrict _).integrable one_le_two
    exact (integrable_indicator_iff measurableSet_ball).2 hon
  have hdiff_tendsto : Tendsto (fun n => eLpNorm (F - Fseq n) 2 volume) atTop (𝓝 0) := by
    have hle : ∀ n, eLpNorm (F - Fseq n) 2 volume =
        (∫⁻ z, ‖F z - Fseq n z‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := fun n => by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (hF2.sub (hFseq2 n)).aestronglyMeasurable, ENNReal.toReal_ofNat]
      rfl
    simp_rw [hle]
    have hint_t : Tendsto (fun n => ∫⁻ z : ℝ × E, ‖F z - Fseq n z‖ₑ ^ (2 : ℝ)) atTop (𝓝 0) := by
      have hdom : ∫⁻ z : ℝ × E, ‖F z‖ₑ ^ (2 : ℝ) ≠ ∞ := by
        have h := hF2.eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          hF2.aestronglyMeasurable, ENNReal.toReal_ofNat] at h
        exact ((ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).1 h).ne
      have ht := tendsto_lintegral_of_dominated_convergence'
        (F := fun n z => ‖(F - Fseq n) z‖ₑ ^ (2 : ℝ)) (f := fun _ => (0 : ℝ≥0∞))
        (fun z : ℝ × E => ‖F z‖ₑ ^ (2 : ℝ))
        (fun n => ((hF2.sub (hFseq2 n)).aestronglyMeasurable.eNorm.pow_const 2))
        (fun n => .of_forall fun z => by
          by_cases hz : z ∈ Metric.ball (0 : ℝ × E) (n : ℝ)
          · simp [Fseq, Set.indicator_of_mem hz]
          · simp [Fseq, Set.indicator_of_notMem hz])
        hdom
        (.of_forall fun z => by
          refine tendsto_const_nhds.congr' ?_
          obtain ⟨N, hN⟩ := exists_nat_gt ‖z‖
          filter_upwards [eventually_ge_atTop N] with n hn
          have hz : z ∈ Metric.ball (0 : ℝ × E) (n : ℝ) := by
            rw [Metric.mem_ball, dist_zero_right]
            exact hN.trans_le (Nat.cast_le.2 hn)
          simp [Fseq, Set.indicator_of_mem hz])
      simpa using ht
    have hcomp :=
      (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).continuousAt.tendsto.comp hint_t
    simpa [Function.comp_def] using hcomp
  have hOp_tendsto :
      Tendsto (fun n => eLpNorm (parabolicLapOp d ε T F - parabolicLapOp d ε T (Fseq n)) 2 volume)
        atTop (𝓝 0) := by
    have hKfin : eLpNorm (parabolicLapKernel d ε T) 1 volume ≠ ∞ :=
      (memLp_one_iff_integrable.2 (integrable_parabolicLapKernel hε hεT)).eLpNorm_lt_top.ne
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (ENNReal.Tendsto.const_mul hdiff_tendsto (.inr hKfin)))
      (fun _ => bot_le) (fun n => ?_)
    rw [eLpNorm_congr_ae (parabolicLapOp_sub_ae hε hεT one_le_two ENNReal.ofNat_ne_top
      hF2 (hFseq2 n)).symm]
    exact eLpNorm_parabolicLapOp_le_young hε hεT one_le_two
      (hF2.sub (hFseq2 n)).aestronglyMeasurable
  have hT_le : ∀ n, eLpNorm (parabolicLapOp d ε T (Fseq n)) 2 volume ≤
      2 * eLpNorm F 2 volume := by
    intro n
    have hsq := lintegral_sq_parabolicLapOp_le_of_integrable hε hεT (hFseq1 n) (hFseq2 n)
    have hmono : ∫⁻ z, ‖Fseq n z‖ₑ ^ (2 : ℝ) ≤ ∫⁻ z, ‖F z‖ₑ ^ (2 : ℝ) :=
      lintegral_mono fun z => by
        by_cases hz : z ∈ Metric.ball (0 : ℝ × E) (n : ℝ)
        · simp [Fseq, Set.indicator_of_mem hz]
        · simp [Fseq, Set.indicator_of_notMem hz]
    have h2 : ∫⁻ z, ‖parabolicLapOp d ε T (Fseq n) z‖ₑ ^ (2 : ℝ) ≤
        4 * ∫⁻ z, ‖F z‖ₑ ^ (2 : ℝ) := hsq.trans (by gcongr)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (memLp_parabolicLapOp hε hεT one_le_two (hFseq2 n)).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hF2.aestronglyMeasurable, ENNReal.toReal_ofNat]
    calc (∫⁻ z, ‖parabolicLapOp d ε T (Fseq n) z‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
        ≤ (4 * ∫⁻ z, ‖F z‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
          ENNReal.rpow_le_rpow h2 (by positivity)
      _ = (4 : ℝ≥0∞) ^ (1 / (2 : ℝ)) * (∫⁻ z, ‖F z‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = 2 * (∫⁻ z, ‖F z‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
          congr 1
          rw [show (4 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (2 : ℝ) by norm_num, ← ENNReal.rpow_mul]
          norm_num
  have hnorm_le : eLpNorm (parabolicLapOp d ε T F) 2 volume ≤ 2 * eLpNorm F 2 volume := by
    have htri : ∀ n, eLpNorm (parabolicLapOp d ε T F) 2 volume ≤
        eLpNorm (parabolicLapOp d ε T F - parabolicLapOp d ε T (Fseq n)) 2 volume +
          2 * eLpNorm F 2 volume := fun n => by
      have heq : parabolicLapOp d ε T F =
          (parabolicLapOp d ε T F - parabolicLapOp d ε T (Fseq n)) +
            parabolicLapOp d ε T (Fseq n) := by ext z; simp
      calc eLpNorm (parabolicLapOp d ε T F) 2 volume
          ≤ eLpNorm (parabolicLapOp d ε T F - parabolicLapOp d ε T (Fseq n)) 2 volume +
              eLpNorm (parabolicLapOp d ε T (Fseq n)) 2 volume := by
            conv_lhs => rw [heq]
            exact eLpNorm_add_le one_le_two
        _ ≤ _ := add_le_add_right (hT_le n) _
    exact ge_of_tendsto (by simpa using hOp_tendsto.add tendsto_const_nhds) (.of_forall htri)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (memLp_parabolicLapOp hε hεT one_le_two hF2).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hF2.aestronglyMeasurable, ENNReal.toReal_ofNat] at hnorm_le
  have hsq := ENNReal.rpow_le_rpow hnorm_le zero_le_two
  rw [← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
    one_div_mul_cancel two_ne_zero, ENNReal.rpow_one] at hsq
  simpa [show (2 : ℝ≥0∞) ^ (2 : ℝ) = 4 by norm_num] using hsq

end ParabolicLapOp

end ProbabilityTheory

module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.Laplace.Basic

import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Multivariate Limit Sets, Gauge Functions, and Angular Dependence

This module develops shared foundations for the geometric representation of multivariate extremes on
$\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`):

- **Exponential–Laplace marginal transformation**: `ProbabilityTheory.expToLaplace` and
  `ProbabilityTheory.laplaceToExp` mapping the unit exponential law `expMeasure 1` to the
  standard Laplace law `TauCeti.Probability.laplaceMeasure 0 1` and back.
- **Limit sets and gauge convergence**: the $\ell^\infty$ sup-norm `ProbabilityTheory.linftyNorm`,
  the strictly positive unit sphere `ProbabilityTheory.positiveUnitSphere`, limit sets
  `ProbabilityTheory.limitSet` and unit-level sets `ProbabilityTheory.unitLevelSet`, and the
  Balkema–Nolde locally uniform gauge convergence predicate
  `ProbabilityTheory.HasGaugeConvergence`.
- **Angular dependence functions and the boundary link**: the Wadsworth–Tawn angular dependence
  model `ProbabilityTheory.HasAngularDependence` on $\mathcal{S}_+^{d-1}$, the orthant cone
  `ProbabilityTheory.orthantCone`, the ray-scaling coefficient `ProbabilityTheory.rayScaleCoeff`,
  and the geometric boundary identity
  `ProbabilityTheory.angularDependence_eq_linftyNorm_mul_inv_rayScale`
  (Nolde & Wadsworth 2022, Proposition 3.3).

## Main declarations

* `ProbabilityTheory.expToLaplace`, `ProbabilityTheory.laplaceToExp`,
  `ProbabilityTheory.map_expToLaplace_expMeasure`,
  `ProbabilityTheory.map_laplaceToExp_laplaceMeasure`,
  `ProbabilityTheory.hasLaw_expToLaplace`, `ProbabilityTheory.hasLaw_laplaceToExp`.
* `ProbabilityTheory.linftyNorm`, `ProbabilityTheory.positiveUnitSphere`,
  `ProbabilityTheory.limitSet`, `ProbabilityTheory.unitLevelSet`,
  `ProbabilityTheory.HasGaugeConvergence`, `ProbabilityTheory.HasPosGaugeConvergence`.
* `ProbabilityTheory.HasAngularDependence`, `ProbabilityTheory.orthantCone`,
  `ProbabilityTheory.rayScaleCoeff`, `ProbabilityTheory.rayScaleCoeff_inv_eq_csInf_of_pos`,
  `ProbabilityTheory.rayScaleCoeff_inv_eq_csInf`,
  `ProbabilityTheory.angularDependence_eq_linftyNorm_mul_inv_rayScale_of_pos`,
  `ProbabilityTheory.angularDependence_eq_linftyNorm_mul_inv_rayScale`.

## References

* Callum J. R. Murphy-Barltrop, Reetam Majumder, Jordan Richards, *Deep Learning of Multivariate
  Extremes via a Geometric Representation*, arXiv:2406.19936 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal Pointwise

namespace ProbabilityTheory

/-! ### 1. Exponential–Laplace Probability Integral Transform -/

section ExpLaplaceTransform

/-- Probability integral transform from the unit exponential law `Exp(1)` to the standard
Laplace law `Laplace(0, 1)`. -/
def expToLaplace (x : ℝ) : ℝ :=
  if x ≤ Real.log 2 then Real.log (1 - Real.exp (-x)) + Real.log 2 else x - Real.log 2

/-- Definitional unfolding of `ProbabilityTheory.expToLaplace`. -/
theorem expToLaplace_def (x : ℝ) :
    expToLaplace x =
      if x ≤ Real.log 2 then Real.log (1 - Real.exp (-x)) + Real.log 2 else x - Real.log 2 :=
  rfl

/-- Below or at the median `log 2`, `expToLaplace` takes the logarithmic branch. -/
@[simp]
theorem expToLaplace_of_le {x : ℝ} (hx : x ≤ Real.log 2) :
    expToLaplace x = Real.log (1 - Real.exp (-x)) + Real.log 2 := by
  simp [expToLaplace, hx]

/-- Strictly above the median `log 2`, `expToLaplace` is a shift by `-log 2`. -/
@[simp]
theorem expToLaplace_of_gt {x : ℝ} (hx : Real.log 2 < x) :
    expToLaplace x = x - Real.log 2 := by
  simp [expToLaplace, hx.not_ge]

/-- Inverse probability integral transform from the standard Laplace law `Laplace(0, 1)` to the
unit exponential law `Exp(1)`. -/
def laplaceToExp (y : ℝ) : ℝ :=
  if y ≤ 0 then -Real.log (1 - Real.exp y / 2) else y + Real.log 2

/-- Definitional unfolding of `ProbabilityTheory.laplaceToExp`. -/
theorem laplaceToExp_def (y : ℝ) :
    laplaceToExp y = if y ≤ 0 then -Real.log (1 - Real.exp y / 2) else y + Real.log 2 :=
  rfl

/-- On nonpositive values, `laplaceToExp` takes the logarithmic branch. -/
@[simp]
theorem laplaceToExp_of_nonpos {y : ℝ} (hy : y ≤ 0) :
    laplaceToExp y = -Real.log (1 - Real.exp y / 2) := by
  simp [laplaceToExp, hy]

/-- On positive values, `laplaceToExp` is a shift by `+log 2`. -/
@[simp]
theorem laplaceToExp_of_pos {y : ℝ} (hy : 0 < y) :
    laplaceToExp y = y + Real.log 2 := by
  simp [laplaceToExp, hy.not_ge]

/-- On `(0, ∞)`, `expToLaplace x ≤ 0` iff `x ≤ log 2`. -/
theorem expToLaplace_nonpos_iff {x : ℝ} (hx : 0 < x) :
    expToLaplace x ≤ 0 ↔ x ≤ Real.log 2 := by
  by_cases h : x ≤ Real.log 2
  · rw [expToLaplace_of_le h]
    have h1 : 0 < 1 - Real.exp (-x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
    have h2 : 1 - Real.exp (-x) ≤ 1 / 2 := by
      have hexp_ge : (1 : ℝ) / 2 ≤ Real.exp (-x) := by
        calc (1 : ℝ) / 2 = Real.exp (-Real.log 2) := by
              rw [Real.exp_neg, Real.exp_log two_pos]; norm_num
          _ ≤ Real.exp (-x) := Real.exp_le_exp.mpr (neg_le_neg h)
      linarith
    have hle : (1 - Real.exp (-x)) * 2 ≤ 1 := by linarith
    have hlog : Real.log ((1 - Real.exp (-x)) * 2) ≤ 0 := Real.log_nonpos (by positivity) hle
    rw [Real.log_mul h1.ne' (by norm_num)] at hlog
    exact ⟨fun _ ↦ h, fun _ ↦ hlog⟩
  · have hgt := lt_of_not_ge h
    rw [expToLaplace_of_gt hgt]
    exact ⟨fun hx0 ↦ by linarith, fun hx0 ↦ absurd hx0 h⟩

/-- On `(0, ∞)`, `expToLaplace` is strictly increasing. -/
theorem strictMonoOn_expToLaplace : StrictMonoOn expToLaplace (Set.Ioi 0) := by
  intro x hx y hy hxy
  by_cases hx_le : x ≤ Real.log 2 <;> by_cases hy_le : y ≤ Real.log 2
  · rw [expToLaplace_of_le hx_le, expToLaplace_of_le hy_le]
    have hx1 : 0 < 1 - Real.exp (-x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
    have hlt : 1 - Real.exp (-x) < 1 - Real.exp (-y) := by
      linarith [Real.exp_lt_exp.mpr (neg_lt_neg hxy)]
    linarith [Real.log_lt_log hx1 hlt]
  · have hy_gt : Real.log 2 < y := lt_of_not_ge hy_le
    calc expToLaplace x ≤ 0 := (expToLaplace_nonpos_iff hx).mpr hx_le
      _ < y - Real.log 2 := sub_pos.mpr hy_gt
      _ = expToLaplace y := (expToLaplace_of_gt hy_gt).symm
  · have hx_gt : Real.log 2 < x := lt_of_not_ge hx_le
    exact absurd (hxy.le.trans hy_le) (not_le_of_gt hx_gt)
  · have hx_gt : Real.log 2 < x := lt_of_not_ge hx_le
    have hy_gt : Real.log 2 < y := lt_of_not_ge hy_le
    rw [expToLaplace_of_gt hx_gt, expToLaplace_of_gt hy_gt]
    linarith

/-- On `(0, ∞)`, `laplaceToExp` is a left inverse to `expToLaplace`. -/
theorem leftInvOn_laplaceToExp : Set.LeftInvOn laplaceToExp expToLaplace (Set.Ioi 0) := by
  intro x hx
  by_cases h : x ≤ Real.log 2
  · have hy : expToLaplace x ≤ 0 := (expToLaplace_nonpos_iff hx).mpr h
    have h1 : 0 < 1 - Real.exp (-x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
    rw [laplaceToExp_of_nonpos hy, expToLaplace_of_le h, Real.exp_add, Real.exp_log h1,
      Real.exp_log two_pos]
    have hsimp : 1 - (1 - Real.exp (-x)) * 2 / 2 = Real.exp (-x) := by ring
    rw [hsimp, Real.log_exp, neg_neg]
  · have hgt : Real.log 2 < x := lt_of_not_ge h
    have hy : 0 < expToLaplace x := by rw [expToLaplace_of_gt hgt]; linarith
    rw [laplaceToExp_of_pos hy, expToLaplace_of_gt hgt]
    ring

/-- On `ℝ`, `laplaceToExp` is a right inverse to `expToLaplace`, and maps into `(0, ∞)`. -/
theorem rightInvOn_laplaceToExp : Set.RightInvOn laplaceToExp expToLaplace Set.univ := by
  intro y _
  by_cases hy : y ≤ 0
  · have hhalf : Real.exp y / 2 ≤ 1 / 2 := by linarith [Real.exp_le_one_iff.mpr hy]
    have hpos_arg : 0 < 1 - Real.exp y / 2 := by linarith
    have hx_le : laplaceToExp y ≤ Real.log 2 := by
      rw [laplaceToExp_of_nonpos hy, neg_le]
      calc -Real.log 2 = Real.log (2⁻¹ : ℝ) := (Real.log_inv 2).symm
        _ ≤ Real.log (1 - Real.exp y / 2) := Real.log_le_log (by norm_num) (by linarith)
    rw [expToLaplace_of_le hx_le, laplaceToExp_of_nonpos hy, neg_neg, Real.exp_log hpos_arg]
    have hsub : 1 - (1 - Real.exp y / 2) = Real.exp y / 2 := by ring
    rw [hsub, Real.log_div (Real.exp_pos y).ne' two_ne_zero, Real.log_exp]
    ring
  · have hy_pos : 0 < y := lt_of_not_ge hy
    have hx_gt : Real.log 2 < laplaceToExp y := by rw [laplaceToExp_of_pos hy_pos]; linarith
    rw [expToLaplace_of_gt hx_gt, laplaceToExp_of_pos hy_pos]
    ring

/-- For all `y : ℝ`, `0 < laplaceToExp y`. -/
theorem laplaceToExp_pos (y : ℝ) : 0 < laplaceToExp y := by
  by_cases hy : y ≤ 0
  · rw [laplaceToExp_of_nonpos hy, neg_pos]
    have hpos : 0 < 1 - Real.exp y / 2 := by linarith [Real.exp_le_one_iff.mpr hy]
    have hlt : 1 - Real.exp y / 2 < 1 := by linarith [Real.exp_pos y]
    exact Real.log_neg hpos hlt
  · have hy_pos : 0 < y := lt_of_not_ge hy
    rw [laplaceToExp_of_pos hy_pos]
    exact add_pos hy_pos (Real.log_pos one_lt_two)

/-- `expToLaplace` is Borel measurable. -/
@[fun_prop]
theorem measurable_expToLaplace : Measurable expToLaplace := by
  change Measurable fun x : ℝ ↦
    if x ≤ Real.log 2 then Real.log (1 - Real.exp (-x)) + Real.log 2 else x - Real.log 2
  refine Measurable.ite measurableSet_Iic ?_ ?_
  · fun_prop
  · fun_prop

/-- `laplaceToExp` is Borel measurable. -/
@[fun_prop]
theorem measurable_laplaceToExp : Measurable laplaceToExp := by
  change Measurable fun y : ℝ ↦
    if y ≤ 0 then -Real.log (1 - Real.exp y / 2) else y + Real.log 2
  refine Measurable.ite measurableSet_Iic ?_ ?_
  · fun_prop
  · fun_prop

/-- For any `y : ℝ` and `x > 0`, `expToLaplace x ≤ y ↔ x ≤ laplaceToExp y`. -/
theorem expToLaplace_le_iff {x y : ℝ} (hx : 0 < x) :
    expToLaplace x ≤ y ↔ x ≤ laplaceToExp y := by
  have hy_pos : 0 < laplaceToExp y := laplaceToExp_pos y
  have h1 := strictMonoOn_expToLaplace.le_iff_le hx hy_pos
  rw [rightInvOn_laplaceToExp (mem_univ y)] at h1
  exact h1

/-- Pushing the unit exponential law `expMeasure 1` forward by `expToLaplace` gives the standard
Laplace law `TauCeti.Probability.laplaceMeasure 0 1`. -/
theorem map_expToLaplace_expMeasure :
    Measure.map expToLaplace (expMeasure 1) = TauCeti.Probability.laplaceMeasure 0 1 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos 0
  have : IsProbabilityMeasure (Measure.map expToLaplace (expMeasure 1)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_expToLaplace.aemeasurable).mpr inferInstance
  refine Measure.ext_of_Iic _ _ fun y ↦ ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  change (Measure.map expToLaplace (expMeasure 1)).real (Iic y) =
    (TauCeti.Probability.laplaceMeasure 0 1).real (Iic y)
  rw [← cdf_eq_real, ← cdf_eq_real, TauCeti.Probability.cdf_laplaceMeasure_eq one_pos 0 y]
  rw [cdf_eq_real, measureReal_def, Measure.map_apply measurable_expToLaplace measurableSet_Iic]
  have hae : (expToLaplace ⁻¹' Iic y : Set ℝ) =ᵐ[expMeasure 1] Iic (laplaceToExp y) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
    exact expToLaplace_le_iff hx
  rw [measure_congr hae, ← measureReal_def, ← cdf_eq_real, cdf_expMeasure_eq one_pos]
  have hy_pos : 0 < laplaceToExp y := laplaceToExp_pos y
  simp only [hy_pos.le, ↓reduceIte, one_mul]
  by_cases hy0 : y < 0
  · simp only [hy0, ↓reduceIte, laplaceToExp_of_nonpos hy0.le, neg_neg]
    have hpos : 0 < 1 - Real.exp y / 2 := by linarith [Real.exp_le_one_iff.mpr hy0.le]
    rw [Real.exp_log hpos]
    simp
  · simp only [hy0, ↓reduceIte]
    rcases eq_or_lt_of_le (not_lt.mp hy0) with rfl | hy_gt
    · rw [laplaceToExp_of_nonpos le_rfl, neg_neg]
      have hpos : (0 : ℝ) < 1 - Real.exp 0 / 2 := by simp; norm_num
      rw [Real.exp_log hpos]
      simp; norm_num
    · rw [laplaceToExp_of_pos hy_gt, neg_add, Real.exp_add, Real.exp_neg (Real.log 2),
        Real.exp_log two_pos]
      simp [Real.exp_neg, sub_zero, div_one]
      ring

/-- Pushing the standard Laplace law `TauCeti.Probability.laplaceMeasure 0 1` forward by
`laplaceToExp` gives the unit exponential law `expMeasure 1`. -/
theorem map_laplaceToExp_laplaceMeasure :
    Measure.map laplaceToExp (TauCeti.Probability.laplaceMeasure 0 1) = expMeasure 1 := by
  rw [← map_expToLaplace_expMeasure,
    Measure.map_map measurable_laplaceToExp measurable_expToLaplace]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
  exact leftInvOn_laplaceToExp hx

/-- If `X` has unit exponential law, then `expToLaplace ∘ X` has standard Laplace law. -/
theorem hasLaw_expToLaplace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (expMeasure 1) P) :
    HasLaw (expToLaplace ∘ X) (TauCeti.Probability.laplaceMeasure 0 1) P where
  aemeasurable := measurable_expToLaplace.comp_aemeasurable hX.aemeasurable
  map_eq := by
    rw [← AEMeasurable.map_map_of_aemeasurable measurable_expToLaplace.aemeasurable hX.aemeasurable,
      hX.map_eq, map_expToLaplace_expMeasure]

/-- If `X` has standard Laplace law, then `laplaceToExp ∘ X` has unit exponential law. -/
theorem hasLaw_laplaceToExp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (TauCeti.Probability.laplaceMeasure 0 1) P) :
    HasLaw (laplaceToExp ∘ X) (expMeasure 1) P where
  aemeasurable := measurable_laplaceToExp.comp_aemeasurable hX.aemeasurable
  map_eq := by
    rw [← AEMeasurable.map_map_of_aemeasurable measurable_laplaceToExp.aemeasurable hX.aemeasurable,
      hX.map_eq, map_laplaceToExp_laplaceMeasure]

end ExpLaplaceTransform

/-! ### 2. Sup-Norm, Limit Sets, and Gauge Functions on `EuclideanSpace ℝ (Fin d)` -/

section GaugeAndLimitSet

/-- The $\ell^\infty$ norm $\max_{i} |x_i|$ on `EuclideanSpace ℝ (Fin d)`. -/
def linftyNorm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖x.ofLp‖

/-- Definitional unfolding of `ProbabilityTheory.linftyNorm`. -/
theorem linftyNorm_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    linftyNorm x = ‖x.ofLp‖ :=
  rfl

/-- Nonnegativity of `linftyNorm`. -/
theorem linftyNorm_nonneg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ linftyNorm x :=
  norm_nonneg x.ofLp

/-- Every coordinate satisfies `|x i| ≤ linftyNorm x`. -/
theorem abs_apply_le_linftyNorm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x i| ≤ linftyNorm x :=
  norm_le_pi_norm (x.ofLp) i

/-- Characterization of `linftyNorm x ≤ c` for `c ≥ 0`. -/
theorem linftyNorm_le_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hc : 0 ≤ c) :
    linftyNorm x ≤ c ↔ ∀ i : Fin d, |x i| ≤ c := by
  simp only [linftyNorm_def, pi_norm_le_iff_of_nonneg hc, Real.norm_eq_abs]

/-- Positive homogeneity of `linftyNorm` under scalar multiplication. -/
@[simp]
theorem linftyNorm_smul {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    linftyNorm (c • x) = |c| * linftyNorm x := by
  simpa [linftyNorm_def, Real.norm_eq_abs] using norm_smul c x.ofLp

/-- In nonempty dimension `[NeZero d]`, `linftyNorm x` is attained by some coordinate `|x i|`. -/
theorem exists_abs_eq_linftyNorm {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    ∃ i : Fin d, |x i| = linftyNorm x := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin d ↦ |x j|)
  refine ⟨i, le_antisymm (abs_apply_le_linftyNorm x i) ?_⟩
  rw [linftyNorm_le_iff (abs_nonneg (x i))]
  intro j
  rw [← hi]
  exact Finset.le_sup' (fun k : Fin d ↦ |x k|) (Finset.mem_univ j)

/-- The $\ell^\infty$ norm is bounded above by the Euclidean $L^2$ norm. -/
theorem linftyNorm_le_norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : linftyNorm x ≤ ‖x‖ :=
  (linftyNorm_le_iff (norm_nonneg x)).mpr fun i ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

/-- The Euclidean $L^2$ norm is bounded above by `√d * linftyNorm x`. -/
theorem norm_le_sqrt_mul_linftyNorm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ Real.sqrt d * linftyNorm x := by
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt d * linftyNorm x) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : (∑ i : Fin d, ‖x i‖ ^ 2) ≤ ∑ _i : Fin d, linftyNorm x ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ by
        rw [Real.norm_eq_abs, sq_le_sq, abs_abs, abs_of_nonneg (linftyNorm_nonneg x)]
        exact abs_apply_le_linftyNorm x i
    calc (∑ i : Fin d, ‖x i‖ ^ 2) ≤ (d : ℝ) * linftyNorm x ^ 2 := by simpa using hsum
      _ = (Real.sqrt d * linftyNorm x) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg d) (linftyNorm_nonneg x))

/-- On `ℝ^d`, `linftyNorm x > 0` whenever `x ≠ 0`. -/
theorem linftyNorm_pos_of_ne_zero {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    0 < linftyNorm x := by
  have h0 : ¬ linftyNorm x ≤ 0 := by
    intro hle
    apply hx
    ext i
    have hi := (linftyNorm_le_iff le_rfl).mp hle i
    exact abs_nonpos_iff.mp hi
  exact lt_of_not_ge h0

/-- For every point on the unit sphere in `[NeZero d]`, `linftyNorm w ≥ 1 / √d > 0`. -/
theorem inv_sqrt_le_linftyNorm_of_mem_sphere {d : ℕ} [NeZero d]
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    1 / Real.sqrt d ≤ linftyNorm w := by
  have hd : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  have hnorm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  have hle := norm_le_sqrt_mul_linftyNorm w
  rw [hnorm] at hle
  exact (div_le_iff₀' hd).mpr hle

/-- `linftyNorm` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem continuous_linftyNorm {d : ℕ} : Continuous (linftyNorm (d := d)) :=
  continuous_norm.comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))

/-- The strictly positive part $\mathcal{S}_+^{d-1} = \{w \in \mathcal{S}^{d-1} \mid
\forall i, 0 < w_i\}$ of the Euclidean unit sphere. -/
def positiveUnitSphere (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | ∀ i : Fin d, 0 < w i}

/-- Characterization of membership in `ProbabilityTheory.positiveUnitSphere`. -/
@[simp, grind =]
theorem mem_positiveUnitSphere_iff {d : ℕ} {w : EuclideanSpace ℝ (Fin d)} :
    w ∈ positiveUnitSphere d ↔
      w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ∧ ∀ i, 0 < w i :=
  Iff.rfl

/-- The deterministic limit set $\mathcal{G} = \{x \in \mathbb{R}^d \mid g(x) \le 1\}$ associated
with a gauge function `g`. -/
def limitSet {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | g x ≤ 1}

/-- Membership criterion for `ProbabilityTheory.limitSet`. -/
@[simp, grind =]
theorem mem_limitSet_iff {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ limitSet g ↔ g x ≤ 1 :=
  Iff.rfl

/-- The unit-level (boundary) set $\partial \mathcal{G} = \{x \in \mathbb{R}^d \mid g(x) = 1\}$
associated with a gauge function `g`. -/
def unitLevelSet {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | g x = 1}

/-- Membership criterion for `ProbabilityTheory.unitLevelSet`. -/
@[simp, grind =]
theorem mem_unitLevelSet_iff {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitLevelSet g ↔ g x = 1 :=
  Iff.rfl

/-- The unit-level set is contained in the limit set. -/
theorem unitLevelSet_subset_limitSet {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    unitLevelSet g ⊆ limitSet g :=
  fun _ hx ↦ le_of_eq hx

/-- Balkema–Nolde (2010) locally uniform gauge convergence: a density `f : ℝ^d → ℝ` converges to a
continuous, nonnegative, positively 1-homogeneous gauge function `g : ℝ^d → ℝ` if `f (t • w) > 0`
for all sufficiently large `t` and all `w ∈ sphere 0 1`, and `-log (f (t • w)) / t → g w` uniformly
on `sphere 0 1` as `t → ∞`. -/
structure HasGaugeConvergence {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- Continuity of the gauge function `g`. -/
  continuous_gauge : Continuous g
  /-- Nonnegativity of `g`. -/
  nonneg_gauge : ∀ x, 0 ≤ g x
  /-- Positive 1-homogeneity of `g`. -/
  smul_pos_gauge : ∀ ⦃c : ℝ⦄, 0 < c → ∀ x, g (c • x) = c * g x
  /-- Eventual strict positivity of `f` along large radii uniformly on the unit sphere. -/
  eventually_pos : ∀ᶠ t : ℝ in atTop, ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
    0 < f (t • w)
  /-- Uniform convergence of `-log (f (t • w)) / t` to `g w` on the unit sphere. -/
  tendstoUniformlyOn_sphere :
    TendstoUniformlyOn (fun (t : ℝ) (w : EuclideanSpace ℝ (Fin d)) ↦ -Real.log (f (t • w)) / t)
      g atTop (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)

namespace HasGaugeConvergence

/-- Positive 1-homogeneity at `0`: `g 0 = 0`. -/
theorem map_zero {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : HasGaugeConvergence f g) :
    g 0 = 0 := by
  have h := hg.smul_pos_gauge two_pos 0
  rw [smul_zero] at h
  linarith

/-- Nonnegative 1-homogeneity: `g (c • x) = c * g x` for all `c ≥ 0`. -/
theorem smul_nonneg_gauge {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : HasGaugeConvergence f g) {c : ℝ} (hc : 0 ≤ c) (x : EuclideanSpace ℝ (Fin d)) :
    g (c • x) = c * g x := by
  rcases hc.eq_or_lt with rfl | hpos
  · simp [hg.map_zero]
  · exact hg.smul_pos_gauge hpos x

/-- The limit set `limitSet g` of a gauge function is star-shaped at `0`. -/
theorem starConvex_limitSet {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : HasGaugeConvergence f g) : StarConvex ℝ 0 (limitSet g) := by
  rw [starConvex_zero_iff]
  intro x hx a ha0 ha1
  rw [mem_limitSet_iff, hg.smul_nonneg_gauge ha0]
  calc a * g x ≤ 1 * g x := mul_le_mul_of_nonneg_right ha1 (hg.nonneg_gauge x)
    _ = g x := one_mul _
    _ ≤ 1 := hx

/-- If `g` is strictly positive on the unit sphere, then the unit-level set equals
`{w / g w | w ∈ sphere 0 1}`. -/
theorem unitLevelSet_eq_image_sphere {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : HasGaugeConvergence f g)
    (hg_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < g w) :
    unitLevelSet g =
      (fun w : EuclideanSpace ℝ (Fin d) ↦ (g w)⁻¹ • w) ''
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  ext x
  constructor
  · intro hx
    have hx0 : x ≠ 0 := by
      intro h0
      rw [mem_unitLevelSet_iff, h0, hg.map_zero] at hx
      exact zero_ne_one hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    refine ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnx.ne']
    · have hgx : g (‖x‖⁻¹ • x) = ‖x‖⁻¹ := by
        rw [hg.smul_pos_gauge (inv_pos.mpr hnx), hx, mul_one]
      dsimp only
      rw [hgx, inv_inv, smul_smul, mul_inv_cancel₀ hnx.ne', one_smul]
  · rintro ⟨w, hw, rfl⟩
    rw [mem_unitLevelSet_iff, hg.smul_pos_gauge (inv_pos.mpr (hg_pos w hw)),
      inv_mul_cancel₀ (hg_pos w hw).ne']

/-- Containment of the limit set in `[-1, 1]^d` implies `‖w‖_∞ ≤ g w` on the unit sphere (and in
fact `‖x‖_∞ ≤ g x` on all of `ℝ^d`). -/
theorem linftyNorm_le_of_limitSet_subset {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : HasGaugeConvergence f g)
    (hsub : limitSet g ⊆ {x | linftyNorm x ≤ 1}) (x : EuclideanSpace ℝ (Fin d)) :
    linftyNorm x ≤ g x := by
  by_cases hx : x = 0
  · subst hx; simp [linftyNorm_def, hg.map_zero]
  · have hinfty : 0 < linftyNorm x := linftyNorm_pos_of_ne_zero hx
    by_contra hlt
    push Not at hlt
    rcases lt_or_ge (g x) 0 with hneg | _
    · exact absurd hneg (not_lt_of_ge (hg.nonneg_gauge x))
    · have hc_pos : 0 < (linftyNorm x + g x) / 2 := by linarith
      let t : ℝ := ((linftyNorm x + g x) / 2)⁻¹
      have ht_pos : 0 < t := inv_pos.mpr hc_pos
      have hmem : t • x ∈ limitSet g := by
        rw [mem_limitSet_iff, hg.smul_pos_gauge ht_pos]
        dsimp [t]
        rw [inv_mul_le_iff₀ hc_pos, mul_one]
        linarith
      have hle1 := hsub hmem
      change linftyNorm (t • x) ≤ 1 at hle1
      rw [linftyNorm_smul, abs_of_pos ht_pos] at hle1
      dsimp [t] at hle1
      rw [inv_mul_le_iff₀ hc_pos, mul_one] at hle1
      linarith

end HasGaugeConvergence

/-- Positive-orthant locally uniform gauge convergence (Nolde–Wadsworth 2022): a density
`f : ℝ^d → ℝ` converges on `positiveUnitSphere d` to a continuous, nonnegative, positively
1-homogeneous gauge function `g : ℝ^d → ℝ` if `f (t • w) > 0` for all sufficiently large `t` and
all `w ∈ positiveUnitSphere d`, and `-log (f (t • w)) / t → g w` uniformly on
`positiveUnitSphere d` as `t → ∞`. -/
structure HasPosGaugeConvergence {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- Continuity of the gauge function `g`. -/
  continuous_gauge : Continuous g
  /-- Nonnegativity of `g`. -/
  nonneg_gauge : ∀ x, 0 ≤ g x
  /-- Positive 1-homogeneity of `g`. -/
  smul_pos_gauge : ∀ ⦃c : ℝ⦄, 0 < c → ∀ x, g (c • x) = c * g x
  /-- Eventual strict positivity of `f` along large radii uniformly on `positiveUnitSphere d`. -/
  eventually_pos : ∀ᶠ t : ℝ in atTop, ∀ w ∈ positiveUnitSphere d, 0 < f (t • w)
  /-- Uniform convergence of `-log (f (t • w)) / t` to `g w` on `positiveUnitSphere d`. -/
  tendstoUniformlyOn_positiveUnitSphere :
    TendstoUniformlyOn (fun (t : ℝ) (w : EuclideanSpace ℝ (Fin d)) ↦ -Real.log (f (t • w)) / t)
      g atTop (positiveUnitSphere d)

/-- Full-sphere locally uniform gauge convergence implies positive-orthant gauge convergence. -/
theorem HasGaugeConvergence.to_hasPosGaugeConvergence {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : HasGaugeConvergence f g) :
    HasPosGaugeConvergence f g :=
  ⟨hg.continuous_gauge, hg.nonneg_gauge, hg.smul_pos_gauge,
    hg.eventually_pos.mono fun _ ht _ hw ↦ ht _ hw.1,
    hg.tendstoUniformlyOn_sphere.mono fun _ hw ↦ hw.1⟩

namespace HasPosGaugeConvergence

/-- Positive 1-homogeneity at `0`: `g 0 = 0`. -/
theorem map_zero {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : HasPosGaugeConvergence f g) :
    g 0 = 0 := by
  have h := hg.smul_pos_gauge two_pos 0
  rw [smul_zero] at h
  linarith

/-- Nonnegative 1-homogeneity: `g (c • x) = c * g x` for all `c ≥ 0`. -/
theorem smul_nonneg_gauge {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : HasPosGaugeConvergence f g) {c : ℝ} (hc : 0 ≤ c) (x : EuclideanSpace ℝ (Fin d)) :
    g (c • x) = c * g x := by
  rcases hc.eq_or_lt with rfl | hpos
  · simp [hg.map_zero]
  · exact hg.smul_pos_gauge hpos x

/-- Containment of the nonnegative limit set `{x ∈ limitSet g | ∀ i, 0 ≤ x i}` in `[-1, 1]^d`
implies `‖x‖_∞ ≤ g x` for every nonnegative vector `x ∈ [0, ∞)^d`. -/
theorem linftyNorm_le_of_pos_limitSet_subset {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : HasPosGaugeConvergence f g)
    (hsub : {x ∈ limitSet g | ∀ i : Fin d, 0 ≤ x i} ⊆ {x | linftyNorm x ≤ 1})
    {x : EuclideanSpace ℝ (Fin d)} (hx_nonneg : ∀ i : Fin d, 0 ≤ x i) :
    linftyNorm x ≤ g x := by
  by_cases hx : x = 0
  · subst hx; simp [linftyNorm_def, hg.map_zero]
  · have hinfty : 0 < linftyNorm x := linftyNorm_pos_of_ne_zero hx
    by_contra hlt; push Not at hlt
    have hc_pos : 0 < (linftyNorm x + g x) / 2 := by linarith [hg.nonneg_gauge x]
    let t : ℝ := ((linftyNorm x + g x) / 2)⁻¹
    have ht_pos : 0 < t := inv_pos.mpr hc_pos
    have hmem : t • x ∈ {y ∈ limitSet g | ∀ i : Fin d, 0 ≤ y i} := by
      refine ⟨?_, fun i ↦ mul_nonneg ht_pos.le (hx_nonneg i)⟩
      rw [mem_limitSet_iff, hg.smul_pos_gauge ht_pos, inv_mul_le_iff₀ hc_pos, mul_one]
      linarith
    have hle1 : linftyNorm (t • x) ≤ 1 := hsub hmem
    rw [linftyNorm_smul, abs_of_pos ht_pos, inv_mul_le_iff₀ hc_pos, mul_one] at hle1
    linarith

end HasPosGaugeConvergence

end GaugeAndLimitSet

/-! ### 3. Angular Dependence Function and Boundary Link (Nolde–Wadsworth 2022, Prop. 3.3) -/

section AngularDependence

private lemma ne_zero_of_mem_sphere_one {E : Type*} [NormedAddCommGroup E]
    {u : E} (hu : u ∈ Metric.sphere (0 : E) 1) : u ≠ 0 := by
  intro h0
  exact zero_ne_one (by simpa [h0] using mem_sphere_zero_iff_norm.mp hu : (0 : ℝ) = 1)

/-- Wadsworth–Tawn (2013) angular dependence representation on the strictly positive unit sphere
$\mathcal{S}_+^{d-1}$: for every $w \in \mathcal{S}_+^{d-1}$, $L(w, \cdot)$ is slowly varying at
$+\infty$ and $\Pr(\min_i X_i / w_i > u) \sim L(w, \mathrm{e}^u) \mathrm{e}^{-\lambda(w) u}$ as
$u \to +\infty$. -/
def HasAngularDependence {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) (L : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  ∀ w ∈ positiveUnitSphere d,
    Asymptotics.IsSlowlyVarying (L w) ∧
    Tendsto
      (fun u : ℝ ↦ P.real {ω | ∀ i : Fin d, u < X ω i / w i} /
        (L w (Real.exp u) * Real.exp (-lam w * u)))
      atTop (𝓝 1)

/-- Definitional unfolding of `ProbabilityTheory.HasAngularDependence`. -/
theorem hasAngularDependence_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) (L : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    HasAngularDependence P X lam L =
      ∀ w ∈ positiveUnitSphere d,
        Asymptotics.IsSlowlyVarying (L w) ∧
        Tendsto
          (fun u : ℝ ↦ P.real {ω | ∀ i : Fin d, u < X ω i / w i} /
            (L w (Real.exp u) * Real.exp (-lam w * u)))
          atTop (𝓝 1) :=
  rfl

/-- Exact-equality form of `HasAngularDependence`: `HasAngularDependence P X lam L` holds for some
slowly varying `L` iff there exists a slowly varying `L'` realizing
`P.real {ω | ∀ i, u < X ω i / w i} = L' w (exp u) * exp (-lam w * u)` for all `u : ℝ`. -/
theorem hasAngularDependence_iff_exists_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∃ L, HasAngularDependence P X lam L) ↔
      ∃ L' : EuclideanSpace ℝ (Fin d) → ℝ → ℝ, ∀ w ∈ positiveUnitSphere d,
        Asymptotics.IsSlowlyVarying (L' w) ∧
        ∀ u : ℝ, P.real {ω | ∀ i : Fin d, u < X ω i / w i} =
          L' w (Real.exp u) * Real.exp (-lam w * u) := by
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨fun w x ↦ x ^ (lam w) * P.real {ω | ∀ i : Fin d, Real.log x < X ω i / w i}, ?_⟩
    intro w hw
    obtain ⟨hLw, htend⟩ := hL w hw
    refine ⟨?_, fun u ↦ ?_⟩
    · refine hLw.of_isEquivalent ?_
      rw [Asymptotics.isEquivalent_iff_tendsto_one hLw.eventually_ne_zero]
      have hcomp := htend.comp tendsto_log_atTop
      refine hcomp.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ), hLw.eventually_ne_zero] with x hx hLne
      dsimp only [Function.comp_apply, Pi.div_apply]
      have hexp_rpow : Real.exp (-lam w * Real.log x) = (x ^ lam w)⁻¹ := by
        rw [neg_mul, Real.exp_neg, Real.rpow_def_of_pos hx, mul_comm]
      rw [Real.exp_log hx, hexp_rpow]
      field_simp [hLne, (Real.rpow_pos_of_pos hx _).ne']
    · dsimp only
      rw [Real.log_exp]
      have hexp : Real.exp u ^ lam w * Real.exp (-lam w * u) = 1 := by
        rw [Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp, ← Real.exp_add,
          show u * lam w + -lam w * u = 0 by ring, Real.exp_zero]
      calc P.real {ω | ∀ i : Fin d, u < X ω i / w i}
          = P.real {ω | ∀ i : Fin d, u < X ω i / w i} *
              (Real.exp u ^ lam w * Real.exp (-lam w * u)) := by rw [hexp, mul_one]
        _ = (Real.exp u ^ lam w * P.real {ω | ∀ i : Fin d, u < X ω i / w i}) *
              Real.exp (-lam w * u) := by ring
  · rintro ⟨L', hL'⟩
    refine ⟨L', fun w hw ↦ ⟨(hL' w hw).1, ?_⟩⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_exp_atTop.eventually (hL' w hw).1.eventually_pos] with u hu
    rw [(hL' w hw).2 u, div_self (mul_pos hu (Real.exp_pos _)).ne']

/-- The positive-orthant tail cone
$\mathcal{R}_w = \{y \in \mathbb{R}^d \mid \forall i, w_i / \|w\|_\infty \le y_i\}$
for $w \in \mathcal{S}_+^{d-1}$. -/
def orthantCone {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i : Fin d, w i / linftyNorm w ≤ y i}

/-- Membership criterion for `ProbabilityTheory.orthantCone`. -/
@[simp, grind =]
theorem mem_orthantCone_iff {d : ℕ} {w y : EuclideanSpace ℝ (Fin d)} :
    y ∈ orthantCone w ↔ ∀ i : Fin d, w i / linftyNorm w ≤ y i :=
  Iff.rfl

/-- The Nolde–Wadsworth ray-scaling coefficient
$\mathfrak{r}_w = \sup \{\mathfrak{r} \in [0, 1] \mid
(\mathfrak{r} \mathcal{R}_w \cap \partial\mathcal{G}) \ne \emptyset\}$
for $w \in \mathcal{S}_+^{d-1}$. -/
def rayScaleCoeff {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {r : ℝ | r ∈ Icc 0 1 ∧ ((r • orthantCone w) ∩ unitLevelSet g).Nonempty}

/-- Definitional unfolding of `ProbabilityTheory.rayScaleCoeff`. -/
theorem rayScaleCoeff_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    rayScaleCoeff g w =
      sSup {r : ℝ | r ∈ Icc 0 1 ∧ ((r • orthantCone w) ∩ unitLevelSet g).Nonempty} :=
  rfl

/-- Helper: for `[NeZero d]` and `w ∈ positiveUnitSphere d`, every `y ∈ orthantCone w` has
`1 ≤ linftyNorm y`. -/
private lemma one_le_linftyNorm_of_mem_orthantCone {d : ℕ} [NeZero d]
    {w y : EuclideanSpace ℝ (Fin d)} (hw : w ∈ positiveUnitSphere d) (hy : y ∈ orthantCone w) :
    1 ≤ linftyNorm y := by
  have hw0 : w ≠ 0 := ne_zero_of_mem_sphere_one hw.1
  have hwi : 0 < linftyNorm w := linftyNorm_pos_of_ne_zero hw0
  obtain ⟨i, hi⟩ := exists_abs_eq_linftyNorm w
  have hwi_pos : 0 < w i := hw.2 i
  rw [abs_of_pos hwi_pos] at hi
  have hyi : 1 ≤ y i := by
    calc (1 : ℝ) = w i / linftyNorm w := by rw [hi, div_self hwi.ne']
      _ ≤ y i := hy i
  exact hyi.trans ((le_abs_self (y i)).trans (abs_apply_le_linftyNorm y i))

/-- Under `HasPosGaugeConvergence f g` and `{x ∈ limitSet g | ∀ i, 0 ≤ x i} ⊆ [-1, 1]^d`, the
ray-scaling coefficient `rayScaleCoeff g w` on `positiveUnitSphere d` satisfies
`0 < rayScaleCoeff g w ≤ 1`, `(rayScaleCoeff g w)⁻¹ = sInf (g '' orthantCone w)`, and attains its
infimum on `orthantCone w`. -/
theorem rayScaleCoeff_inv_eq_csInf_of_pos {d : ℕ} [NeZero d]
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : HasPosGaugeConvergence f g)
    (hsub : {x ∈ limitSet g | ∀ i : Fin d, 0 ≤ x i} ⊆ {x | linftyNorm x ≤ 1})
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ positiveUnitSphere d) :
    0 < rayScaleCoeff g w ∧ rayScaleCoeff g w ≤ 1 ∧
      (rayScaleCoeff g w)⁻¹ = sInf (g '' orthantCone w) ∧
      ∃ yStar ∈ orthantCone w, g yStar = (rayScaleCoeff g w)⁻¹ := by
  have hw0 : w ≠ 0 := ne_zero_of_mem_sphere_one hw.1
  have hwi : 0 < linftyNorm w := linftyNorm_pos_of_ne_zero hw0
  let S : Set ℝ := {r : ℝ | r ∈ Icc 0 1 ∧ ((r • orthantCone w) ∩ unitLevelSet g).Nonempty}
  have hy0_mem : (linftyNorm w)⁻¹ • w ∈ orthantCone w := fun _ ↦ by simp [div_eq_inv_mul]
  have h_nonneg_cone (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ orthantCone w) (i : Fin d) :
      0 ≤ y i := (div_pos (hw.2 i) hwi).le.trans (hy i)
  have h_le_g (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ orthantCone w) : 1 ≤ g y :=
    (one_le_linftyNorm_of_mem_orthantCone hw hy).trans
      (hg.linftyNorm_le_of_pos_limitSet_subset hsub (h_nonneg_cone y hy))
  have hS_eq : S = {r : ℝ | 0 < r ∧ r ≤ 1 ∧ ∃ y ∈ orthantCone w, g y = r⁻¹} := by
    ext r
    constructor
    · rintro ⟨⟨hr0, hr1⟩, ⟨z, ⟨y, hy, rfl⟩, hz⟩⟩
      have hr_pos : 0 < r := by
        rcases hr0.eq_or_lt with rfl | hlt
        · change (0 : ℝ) • y ∈ unitLevelSet g at hz
          rw [zero_smul, mem_unitLevelSet_iff, hg.map_zero] at hz
          exact absurd hz zero_ne_one
        · exact hlt
      refine ⟨hr_pos, hr1, y, hy, ?_⟩
      rw [mem_unitLevelSet_iff, hg.smul_pos_gauge hr_pos] at hz
      field_simp [hr_pos.ne'] at hz ⊢
      linarith
    · rintro ⟨hr_pos, hr1, y, hy, hgy⟩
      refine ⟨⟨hr_pos.le, hr1⟩, ⟨r • y, mem_smul_set.mpr ⟨y, hy, rfl⟩, ?_⟩⟩
      rw [mem_unitLevelSet_iff, hg.smul_pos_gauge hr_pos, hgy, mul_inv_cancel₀ hr_pos.ne']
  have hS_bdd : BddAbove S := ⟨1, fun _ hr ↦ hr.1.2⟩
  let y0 := (linftyNorm w)⁻¹ • w
  have hgy0 : 1 ≤ g y0 := h_le_g y0 hy0_mem
  have hr0_mem : (g y0)⁻¹ ∈ S := by
    rw [hS_eq]
    refine ⟨inv_pos.mpr (lt_of_lt_of_le zero_lt_one hgy0),
      inv_le_one_of_one_le₀ hgy0, y0, hy0_mem, (inv_inv (g y0)).symm⟩
  have hS_ne : S.Nonempty := ⟨(g y0)⁻¹, hr0_mem⟩
  let K : Set (EuclideanSpace ℝ (Fin d)) := {y ∈ orthantCone w | g y ≤ g y0}
  have hK_ne : K.Nonempty := ⟨y0, hy0_mem, le_rfl⟩
  have hK_closed : IsClosed K := by
    have hcone : IsClosed (orthantCone w) := by
      rw [show orthantCone w = ⋂ i : Fin d, {y | w i / linftyNorm w ≤ y i} by
        ext; simp [orthantCone]]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)
    exact hcone.inter (isClosed_le hg.continuous_gauge continuous_const)
  have hK_bdd : Bornology.IsBounded K := by
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin d)))
        (r := Real.sqrt d * g y0)).subset ?_
    rintro y ⟨hy_cone, hgy⟩
    rw [mem_closedBall_zero_iff]
    exact (norm_le_sqrt_mul_linftyNorm y).trans
      (mul_le_mul_of_nonneg_left
        ((hg.linftyNorm_le_of_pos_limitSet_subset hsub (h_nonneg_cone y hy_cone)).trans hgy)
        (Real.sqrt_nonneg d))
  have hK_cpt : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  obtain ⟨yStar, hyStar_mem, hyStar_min⟩ :=
    hK_cpt.exists_isMinOn hK_ne hg.continuous_gauge.continuousOn
  have hyStar_cone : yStar ∈ orthantCone w := hyStar_mem.1
  have hyStar_all : ∀ y ∈ orthantCone w, g yStar ≤ g y := by
    intro y hy
    by_cases hgy : g y ≤ g y0
    · exact hyStar_min ⟨hy, hgy⟩
    · exact hyStar_mem.2.trans (le_of_not_ge hgy)
  have hgStar_ge1 : 1 ≤ g yStar := h_le_g yStar hyStar_cone
  have hrStar_mem : (g yStar)⁻¹ ∈ S := by
    rw [hS_eq]
    exact ⟨inv_pos.mpr (lt_of_lt_of_le zero_lt_one hgStar_ge1),
      inv_le_one_of_one_le₀ hgStar_ge1, yStar, hyStar_cone, (inv_inv _).symm⟩
  have hS_le : ∀ r ∈ S, r ≤ (g yStar)⁻¹ := by
    intro r hr
    rw [hS_eq] at hr
    rcases hr with ⟨_, _, y, hy, hgy⟩
    have h1 : g yStar ≤ r⁻¹ := hgy ▸ hyStar_all y hy
    calc r = r⁻¹⁻¹ := (inv_inv r).symm
      _ ≤ (g yStar)⁻¹ := inv_anti₀ (lt_of_lt_of_le zero_lt_one hgStar_ge1) h1
  have hr_eq : rayScaleCoeff g w = (g yStar)⁻¹ :=
    le_antisymm (csSup_le hS_ne hS_le) (le_csSup hS_bdd hrStar_mem)
  have hinf_eq : sInf (g '' orthantCone w) = g yStar := by
    refine le_antisymm (csInf_le ⟨1, by rintro _ ⟨y, hy, rfl⟩; exact h_le_g y hy⟩
      ⟨yStar, hyStar_cone, rfl⟩) (le_csInf ⟨g yStar, yStar, hyStar_cone, rfl⟩ ?_)
    rintro _ ⟨y, hy, rfl⟩
    exact hyStar_all y hy
  refine ⟨?_, ?_, ?_, yStar, hyStar_cone, ?_⟩
  · rw [hr_eq]; exact inv_pos.mpr (lt_of_lt_of_le zero_lt_one hgStar_ge1)
  · rw [hr_eq]; exact inv_le_one_of_one_le₀ hgStar_ge1
  · rw [hr_eq, inv_inv, hinf_eq]
  · rw [hr_eq, inv_inv]

/-- Under full-sphere `HasGaugeConvergence f g` and `limitSet g ⊆ [-1, 1]^d`, the ray-scaling
coefficient `rayScaleCoeff g w` on `positiveUnitSphere d` satisfies `0 < rayScaleCoeff g w ≤ 1`,
`(rayScaleCoeff g w)⁻¹ = sInf (g '' orthantCone w)`, and attains its infimum on `orthantCone w`. -/
theorem rayScaleCoeff_inv_eq_csInf {d : ℕ} [NeZero d]
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : HasGaugeConvergence f g)
    (hsub : limitSet g ⊆ {x | linftyNorm x ≤ 1})
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ positiveUnitSphere d) :
    0 < rayScaleCoeff g w ∧ rayScaleCoeff g w ≤ 1 ∧
      (rayScaleCoeff g w)⁻¹ = sInf (g '' orthantCone w) ∧
      ∃ yStar ∈ orthantCone w, g yStar = (rayScaleCoeff g w)⁻¹ :=
  rayScaleCoeff_inv_eq_csInf_of_pos hg.to_hasPosGaugeConvergence (fun _ hx ↦ hsub hx.1) hw

/-- Helper: `exp (-c * ‖x‖)` is integrable on `EuclideanSpace ℝ (Fin d)` for any `c > 0`. -/
private lemma integrable_exp_neg_mul_norm {d : ℕ} [NeZero d] {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-c * ‖x‖)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  let a : ℝ := c / d
  have ha : 0 < a := div_pos hc hd_pos
  have h1d : Integrable (fun t : ℝ ↦ Real.exp (-a * |t|)) := by
    have h_abs := TauCeti.MeasureTheory.integrable_comp_abs
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0)
    refine h_abs.congr' ?_ ?_
    · exact (Real.continuous_exp.comp
        ((continuous_const.mul continuous_abs).comp continuous_id)).aestronglyMeasurable
    · filter_upwards with t
      simp [Real.exp_neg]
  have hprod : Integrable (fun y : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-a * |y i|)) := by
    have hpi : Integrable (fun y : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-a * |y i|))
        (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) :=
      Integrable.fintype_prod (f := fun _ t ↦ Real.exp (-a * |t|)) fun _ ↦ h1d
    simpa [MeasureTheory.volume_pi] using hpi
  have hcomp := (PiLp.volume_preserving_ofLp (ι := Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding |>.mpr hprod
  refine hcomp.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hsum_le : (∑ i : Fin d, |x i|) ≤ d * ‖x‖ := by
    calc (∑ i : Fin d, |x i|) ≤ ∑ _i : Fin d, ‖x‖ :=
          Finset.sum_le_sum fun i _ ↦ (abs_apply_le_linftyNorm x i).trans (linftyNorm_le_norm x)
      _ = d * ‖x‖ := by simp
  have hexp_le : -c * ‖x‖ ≤ -a * ∑ i : Fin d, |x i| := by
    have h1 : a * ∑ i : Fin d, |x i| ≤ a * (d * ‖x‖) := mul_le_mul_of_nonneg_left hsum_le ha.le
    have had : a * d = c := div_mul_cancel₀ c hd_pos.ne'
    linarith [show a * (d * ‖x‖) = c * ‖x‖ by rw [← mul_assoc, had]]
  calc Real.exp (-c * ‖x‖) ≤ Real.exp (-a * ∑ i : Fin d, |x i|) := Real.exp_le_exp.mpr hexp_le
    _ = Real.exp (∑ i : Fin d, -a * |x i|) := by rw [Finset.mul_sum]
    _ = ∏ i : Fin d, Real.exp (-a * |x i|) := Real.exp_sum _ _

/-- For any `HasAngularDependence P X lam L` under a finite measure `P` and
`w ∈ positiveUnitSphere d`, the radial tail exponent `lam w` satisfies
`-log (P.real {ω | ∀ i, u < X ω i / w i}) / u → lam w` as `u → ∞`. -/
theorem HasAngularDependence.tendsto_neg_log_div {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)}
    {lam : EuclideanSpace ℝ (Fin d) → ℝ} {L : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hadf : HasAngularDependence P X lam L) {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ positiveUnitSphere d) :
    Tendsto (fun u : ℝ ↦ -Real.log (P.real {ω | ∀ i : Fin d, u < X ω i / w i}) / u)
      atTop (𝓝 (lam w)) := by
  let f : ℝ → ℝ := fun u ↦ P.real {ω | ∀ i : Fin d, u < X ω i / w i}
  have hf_anti : Antitone f := by
    intro u₁ u₂ hu
    exact measureReal_mono (fun ω hω i ↦ lt_of_le_of_lt hu (hω i)) (measure_ne_top P _)
  have hf_meas : Measurable f := hf_anti.measurable
  let Ltilde : ℝ → ℝ := fun x ↦ x ^ lam w * f (Real.log x)
  have hLtilde_meas : Measurable Ltilde :=
    (measurable_id.pow_const (lam w)).mul (hf_meas.comp Real.measurable_log)
  obtain ⟨hLw, htend⟩ := hadf w hw
  have hLtilde_sv : Asymptotics.IsSlowlyVarying Ltilde := by
    refine hLw.of_isEquivalent ?_
    rw [Asymptotics.isEquivalent_iff_tendsto_one hLw.eventually_ne_zero]
    have hcomp := htend.comp tendsto_log_atTop
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hLw.eventually_ne_zero] with x hx hLne
    dsimp only [Function.comp_apply, Pi.div_apply, Ltilde, f]
    have hexp_rpow : Real.exp (-lam w * Real.log x) = (x ^ lam w)⁻¹ := by
      rw [neg_mul, Real.exp_neg, Real.rpow_def_of_pos hx, mul_comm]
    rw [Real.exp_log hx, hexp_rpow]
    field_simp [hLne, (Real.rpow_pos_of_pos hx _).ne']
  have hlog_Ltilde : Tendsto (fun u : ℝ ↦ Real.log (Ltilde (Real.exp u)) / u) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hpos_top := (hLtilde_sv.tendsto_rpow_mul_atTop hLtilde_meas hε).comp tendsto_exp_atTop
    have hneg_zero :=
      (hLtilde_sv.tendsto_rpow_neg_mul_nhds_zero hLtilde_meas hε).comp tendsto_exp_atTop
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      tendsto_exp_atTop.eventually hLtilde_sv.eventually_pos,
      hpos_top.eventually_gt_atTop 1,
      hneg_zero.eventually_lt_const one_pos] with u hu hL_pos hgt1 hlt1
    dsimp only [Function.comp_apply] at hL_pos hgt1 hlt1
    have hexp_rpow (c : ℝ) : (Real.exp u) ^ c = Real.exp (c * u) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp, mul_comm]
    rw [hexp_rpow] at hgt1 hlt1
    have h1 : Real.exp (-ε * u) < Ltilde (Real.exp u) := by
      rw [neg_mul, Real.exp_neg]
      exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)).mpr (by linarith)
    have h2 : Ltilde (Real.exp u) < Real.exp (ε * u) := by
      calc Ltilde (Real.exp u)
          = Real.exp (ε * u) * (Real.exp (-ε * u) * Ltilde (Real.exp u)) := by
            rw [← mul_assoc, ← Real.exp_add, show ε * u + -ε * u = 0 by ring, Real.exp_zero,
              one_mul]
        _ < Real.exp (ε * u) * 1 := mul_lt_mul_of_pos_left hlt1 (Real.exp_pos _)
        _ = Real.exp (ε * u) := mul_one _
    have hlog1 : -ε * u < Real.log (Ltilde (Real.exp u)) := by
      simpa using Real.log_lt_log (Real.exp_pos _) h1
    have hlog2 : Real.log (Ltilde (Real.exp u)) < ε * u := by
      simpa using Real.log_lt_log hL_pos h2
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨(lt_div_iff₀ hu).mpr hlog1, (div_lt_iff₀ hu).mpr hlog2⟩
  have h_eq : ∀ᶠ u : ℝ in atTop,
      -Real.log (f u) / u = lam w - Real.log (Ltilde (Real.exp u)) / u := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      tendsto_exp_atTop.eventually hLtilde_sv.eventually_pos] with u hu hL_pos
    have hexp_lam : (Real.exp u) ^ lam w = Real.exp (lam w * u) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp, mul_comm]
    have hf_pos : 0 < f u := by
      dsimp only [Ltilde] at hL_pos
      rw [Real.log_exp] at hL_pos
      exact pos_of_mul_pos_right hL_pos (Real.rpow_nonneg (Real.exp_pos u).le _)
    have hLt_eq : Ltilde (Real.exp u) = Real.exp (lam w * u) * f u := by
      dsimp only [Ltilde]; rw [Real.log_exp, hexp_lam]
    rw [hLt_eq, Real.log_mul (Real.exp_pos _).ne' hf_pos.ne', Real.log_exp]
    field_simp [hu.ne']
    ring
  simpa using (tendsto_const_nhds.sub hlog_Ltilde).congr' (h_eq.mono fun _ h ↦ h.symm)

/-- Positive-orthant ray-scaling boundary link (Nolde–Wadsworth 2022): if a random vector
`X : Ω → ℝ^d` has density `f` satisfying `HasPosGaugeConvergence f g` with
`{x ∈ limitSet g | ∀ i, 0 ≤ x i} ⊆ [-1, 1]^d` and satisfies `HasAngularDependence P X lam L` on
$\mathcal{S}_+^{d-1}$, then for every $w \in \mathcal{S}_+^{d-1}$,
$$\lambda(w) = \|w\|_\infty \cdot \mathfrak{r}_w^{-1}.$$ -/
theorem angularDependence_eq_linftyNorm_mul_inv_rayScale_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} [NeZero d] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : EuclideanSpace ℝ (Fin d) → ℝ} {L : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hX : Measurable X) (hf_nonneg : ∀ x, 0 ≤ f x) (hf_meas : Measurable f)
    (hmap : P.map X = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hg : HasPosGaugeConvergence f g)
    (hsub : {x ∈ limitSet g | ∀ i : Fin d, 0 ≤ x i} ⊆ {x | linftyNorm x ≤ 1})
    (hadf : HasAngularDependence P X lam L)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ positiveUnitSphere d) :
    lam w = linftyNorm w * (rayScaleCoeff g w)⁻¹ := by
  have hw0 : w ≠ 0 := ne_zero_of_mem_sphere_one hw.1
  have hwi : 0 < linftyNorm w := linftyNorm_pos_of_ne_zero hw0
  obtain ⟨hr_pos, _, hinf_eq, yStar, hyStar_cone, hyStar_eq⟩ :=
    rayScaleCoeff_inv_eq_csInf_of_pos hg hsub hw
  let m : ℝ := (rayScaleCoeff g w)⁻¹
  have hm_pos : 0 < m := inv_pos.mpr hr_pos
  have hm_ge1 : 1 ≤ m := by
    have : 1 ≤ g yStar := (one_le_linftyNorm_of_mem_orthantCone hw hyStar_cone).trans
      (hg.linftyNorm_le_of_pos_limitSet_subset hsub
        (fun i ↦ (div_pos (hw.2 i) hwi).le.trans (hyStar_cone i)))
    linarith [hyStar_eq]
  let intCone : Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ i : Fin d, w i / linftyNorm w < y i}
  have hintCone_open : IsOpen intCone := by
    rw [show intCone = ⋂ i : Fin d, {y | w i / linftyNorm w < y i} by ext; simp [intCone]]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)
  have hprob_eq (s : ℝ) (hs : 0 < s) :
      P.real {ω | ∀ i : Fin d, s / linftyNorm w < X ω i / w i} =
        ∫ x in s • intCone, f x := by
    have hset : {ω | ∀ i : Fin d, s / linftyNorm w < X ω i / w i} = X ⁻¹' (s • intCone) := by
      ext ω
      simp only [Set.mem_ofPred_eq, mem_preimage, mem_smul_set, intCone]
      constructor
      · intro hω
        refine ⟨s⁻¹ • X ω, fun i ↦ ?_, by rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]⟩
        rw [PiLp.smul_apply, smul_eq_mul, inv_mul_eq_div]
        have hi := (lt_div_iff₀ (hw.2 i)).mp (hω i)
        rw [div_lt_div_iff₀ hwi hs]
        calc w i * s = s * w i := mul_comm _ _
          _ = (s / linftyNorm w * w i) * linftyNorm w := by
              rw [mul_right_comm, div_mul_cancel₀ s hwi.ne']
          _ < X ω i * linftyNorm w := mul_lt_mul_of_pos_right hi hwi
      · rintro ⟨y, hy, hyX⟩ i
        have hyi : X ω i = s * y i := by rw [← hyX]; rfl
        rw [hyi, lt_div_iff₀ (hw.2 i)]
        have hyi' := mul_lt_mul_of_pos_right (hy i) hwi
        rw [div_mul_cancel₀ _ hwi.ne'] at hyi'
        calc s / linftyNorm w * w i = s * (w i / linftyNorm w) := by ring
          _ < s * (y i * linftyNorm w / linftyNorm w) := by
              rw [mul_div_cancel_right₀ _ hwi.ne']
              exact mul_lt_mul_of_pos_left (hy i) hs
          _ = s * y i := by rw [mul_div_cancel_right₀ _ hwi.ne']
    have hms : MeasurableSet (s • intCone) := (hintCone_open.smul₀ hs.ne').measurableSet
    rw [hset, measureReal_def, ← Measure.map_apply hX hms, hmap, withDensity_apply _ hms]
    have h_int_lt : (∫⁻ x in s • intCone, ENNReal.ofReal (f x)) < ⊤ := by
      have hmap_prob : IsProbabilityMeasure (P.map X) :=
        (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
      rw [hmap] at hmap_prob
      calc (∫⁻ x in s • intCone, ENNReal.ofReal (f x))
          ≤ ∫⁻ x, ENNReal.ofReal (f x) := setLIntegral_le_lintegral _ _
        _ = (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) univ := by
            rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        _ = 1 := measure_univ
        _ < ⊤ := ENNReal.one_lt_top
    rw [← ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun _ ↦ hf_nonneg _)]
    · exact ENNReal.toReal_ofReal (setIntegral_nonneg hms fun _ _ ↦ hf_nonneg _)
    · refine ⟨hf_meas.aestronglyMeasurable.restrict, ?_⟩
      rw [hasFiniteIntegral_iff_norm]
      simpa [Real.norm_of_nonneg (hf_nonneg _)] using h_int_lt
  let G : ℝ → ℝ := fun s ↦ -Real.log (∫ x in s • intCone, f x) / s
  have h_int_fin (s : ℝ) (hs : 0 < s) : IntegrableOn f (s • intCone) := by
    have h_int_lt : (∫⁻ x in s • intCone, ENNReal.ofReal (f x)) < ⊤ := by
      have hmap_prob : IsProbabilityMeasure (P.map X) :=
        (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
      rw [hmap] at hmap_prob
      calc (∫⁻ x in s • intCone, ENNReal.ofReal (f x))
          ≤ ∫⁻ x, ENNReal.ofReal (f x) := setLIntegral_le_lintegral _ _
        _ = (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) univ := by
            rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        _ = 1 := measure_univ
        _ < ⊤ := ENNReal.one_lt_top
    refine ⟨hf_meas.aestronglyMeasurable.restrict, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa [Real.norm_of_nonneg (hf_nonneg _)] using h_int_lt
  have hG_upper_and_pos : ∀ ε > 0, ∀ᶠ s : ℝ in atTop,
      (0 < ∫ x in s • intCone, f x) ∧ G s ≤ m + ε := by
    intro ε hε
    have hε4 : 0 < ε / 4 := by positivity
    let ones : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
    have htend_ones :
        Tendsto (fun k : ℕ ↦ yStar + (((k : ℝ) + 1)⁻¹) • ones) atTop (𝓝 yStar) := by
      have hk_top : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa using tendsto_const_nhds.add ((tendsto_inv_atTop_zero.comp hk_top).smul_const ones)
    have hg_tend :
        Tendsto (fun k : ℕ ↦ g (yStar + (((k : ℝ) + 1)⁻¹) • ones)) atTop (𝓝 m) := by
      dsimp only [m]
      rw [← hyStar_eq]
      exact (hg.continuous_gauge.tendsto yStar).comp htend_ones
    obtain ⟨k, hk⟩ := (hg_tend.eventually (Iio_mem_nhds (by linarith : m < m + ε / 4))).exists
    let y₀ := yStar + (((k : ℝ) + 1)⁻¹) • ones
    have hy₀_cone : y₀ ∈ intCone := fun i ↦ by
      have hposk : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      calc w i / linftyNorm w ≤ yStar i := hyStar_cone i
        _ < yStar i + ((k : ℝ) + 1)⁻¹ := by linarith
        _ = y₀ i := by simp [y₀, ones]
    have hy₀_ne : y₀ ≠ 0 := by
      intro h0
      have h0i := hy₀_cone 0
      rw [h0] at h0i
      have hpos : 0 < w 0 / linftyNorm w := div_pos (hw.2 0) hwi
      simp at h0i
      linarith
    have hy₀_norm : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀_ne
    have hopen_sub : IsOpen (intCone ∩ {y | g y < m + ε / 2} ∩ Metric.ball y₀ 1) :=
      (hintCone_open.inter (isOpen_lt hg.continuous_gauge continuous_const)).inter
        Metric.isOpen_ball
    have hy₀_sub : y₀ ∈ intCone ∩ {y | g y < m + ε / 2} ∩ Metric.ball y₀ 1 :=
      ⟨⟨hy₀_cone, lt_trans hk (by linarith)⟩, Metric.mem_ball_self zero_lt_one⟩
    obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hopen_sub y₀ hy₀_sub
    let δ' : ℝ := min δ (‖y₀‖ / 2)
    have hδ'_pos : 0 < δ' := lt_min hδ_pos (half_pos hy₀_norm)
    let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball y₀ δ'
    have hB_sub : B ⊆ intCone :=
      fun y hy ↦ (hball_sub (Metric.ball_subset_ball (min_le_left _ _) hy)).1.1
    have hB_g : ∀ y ∈ B, g y < m + ε / 2 := fun y hy ↦
      (hball_sub (Metric.ball_subset_ball (min_le_left _ _) hy)).1.2
    have hB_norm_lo : ∀ y ∈ B, ‖y₀‖ / 2 ≤ ‖y‖ := by
      intro y hy
      have hdist : dist y₀ y < ‖y₀‖ / 2 :=
        lt_of_lt_of_le (Metric.mem_ball'.mp hy) (min_le_right _ _)
      linarith [norm_sub_norm_le y₀ y, show ‖y₀ - y‖ = dist y₀ y from rfl]
    have hB_norm_hi : ∀ y ∈ B, ‖y‖ ≤ ‖y₀‖ + 1 := by
      intro y hy
      have h1 := (hball_sub (Metric.ball_subset_ball (min_le_left _ _) hy)).2
      rw [Metric.mem_ball, dist_eq_norm] at h1
      linarith [norm_le_norm_sub_add y y₀, norm_sub_rev y y₀]
    let r_lo : ℝ := ‖y₀‖ / 2
    let r_hi : ℝ := ‖y₀‖ + 1
    have hr_lo_pos : 0 < r_lo := half_pos hy₀_norm
    have hr_hi_pos : 0 < r_hi := by positivity
    let η : ℝ := (ε / 4) / r_hi
    have hη_pos : 0 < η := div_pos hε4 hr_hi_pos
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hg.eventually_pos
    obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hg.tendstoUniformlyOn_positiveUnitSphere η hη_pos)
    let volB : ℝ := (volume B).toReal
    have hvolB_pos : 0 < volB := ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hδ'_pos)).ne'
      (Metric.isBounded_ball.measure_lt_top.ne)
    have hlog_vol_tend :
        Tendsto (fun s : ℝ ↦ ((d : ℝ) * Real.log s + Real.log volB) / s) atTop (𝓝 0) := by
      have hlog_div : Tendsto (fun s : ℝ ↦ Real.log s / s) atTop (𝓝 0) :=
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      have h1 : Tendsto (fun s : ℝ ↦ (d : ℝ) * (Real.log s / s)) atTop (𝓝 ((d : ℝ) * 0)) :=
        tendsto_const_nhds.mul hlog_div
      have h2 : Tendsto (fun s : ℝ ↦ Real.log volB / s) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa [add_div, mul_div_assoc] using h1.add h2
    let T : ℝ := max (max T₁ T₂) 1
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    filter_upwards [eventually_ge_atTop (max T (T / r_lo)),
      hlog_vol_tend.eventually (Ioi_mem_nhds (by linarith : -(ε / 4) < 0))] with s hs hlog_s
    have hs_pos : 0 < s := lt_of_lt_of_le hT_pos ((le_max_left _ _).trans hs)
    have hsr_ge : T ≤ s * r_lo := by
      have : T / r_lo ≤ s := (le_max_right _ _).trans hs
      exact (div_le_iff₀ hr_lo_pos).mp this
    have hf_lower : ∀ x ∈ s • B, Real.exp (-s * (m + 3 * ε / 4)) ≤ f x := by
      rintro x ⟨y, hyB, rfl⟩
      have hy_lo : r_lo ≤ ‖y‖ := hB_norm_lo y hyB
      have hy_hi : ‖y‖ ≤ r_hi := hB_norm_hi y hyB
      have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le hr_lo_pos hy_lo
      let r : ℝ := ‖y‖
      let u : EuclideanSpace ℝ (Fin d) := r⁻¹ • y
      have hu_sph : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy_pos.ne']
      have hu_pos_sph : u ∈ positiveUnitSphere d :=
        ⟨hu_sph, fun i ↦ mul_pos (inv_pos.mpr hy_pos) ((div_pos (hw.2 i) hwi).trans (hB_sub hyB i))⟩
      have hsr_pos : 0 < s * r := mul_pos hs_pos hy_pos
      have hsr_ge_T : T ≤ s * r := hsr_ge.trans (mul_le_mul_of_nonneg_left hy_lo hs_pos.le)
      have hsr_T₁ : T₁ ≤ s * r := (le_max_left _ _).trans ((le_max_left _ _).trans hsr_ge_T)
      have hsr_T₂ : T₂ ≤ s * r := (le_max_right _ _).trans ((le_max_left _ _).trans hsr_ge_T)
      have hf_pos_sr : 0 < f ((s * r) • u) := hT₁ (s * r) hsr_T₁ u hu_pos_sph
      have hdist_u := hT₂ (s * r) hsr_T₂ u hu_pos_sph
      rw [Real.dist_eq, abs_sub_lt_iff] at hdist_u
      have hg_u_lo : -Real.log (f ((s * r) • u)) / (s * r) < g u + η := by linarith [hdist_u.2]
      have h_log_gt : -(s * r) * (g u + η) < Real.log (f ((s * r) • u)) := by
        have h2 : -Real.log (f ((s * r) • u)) < (g u + η) * (s * r) :=
          (div_lt_iff₀ hsr_pos).mp hg_u_lo
        linarith
      have h_exp_ge : Real.exp (-(s * r) * (g u + η)) ≤ f ((s * r) • u) := by
        rw [← Real.exp_log hf_pos_sr]
        exact Real.exp_le_exp.mpr h_log_gt.le
      have h_pt : (s * r) • u = s • y := by
        dsimp [u, r]
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ hy_pos.ne', mul_one]
      rw [h_pt] at h_exp_ge
      have hg_u : r * g u = g y := by
        dsimp [u, r]
        rw [← hg.smul_pos_gauge hy_pos, smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul]
      have h_exp_arg : -s * (m + 3 * ε / 4) ≤ -(s * r) * (g u + η) := by
        have h1 : r * (g u + η) = g y + η * r := by linarith [hg_u]
        have h2 : η * r ≤ ε / 4 := by
          calc η * r ≤ η * r_hi := mul_le_mul_of_nonneg_left hy_hi hη_pos.le
            _ = ε / 4 := div_mul_cancel₀ (ε / 4) hr_hi_pos.ne'
        have h3 : g y + η * r ≤ m + 3 * ε / 4 := by linarith [hB_g y hyB]
        nlinarith [show -(s * r) * (g u + η) = -s * (r * (g u + η)) by ring]
      exact (Real.exp_le_exp.mpr h_exp_arg).trans h_exp_ge
    have hsB_meas : MeasurableSet (s • B) := (Metric.isOpen_ball.smul₀ hs_pos.ne').measurableSet
    have hint_mono :
        (s ^ d * volB) * Real.exp (-s * (m + 3 * ε / 4)) ≤ ∫ x in s • intCone, f x := by
      have hvol_sB_enn : volume (s • B) = ENNReal.ofReal (s ^ d) * volume B := by
        rw [Measure.addHaar_smul_of_nonneg volume hs_pos.le B, finrank_euclideanSpace_fin]
      have hvol_sB : (volume (s • B)).toReal = s ^ d * volB := by
        rw [hvol_sB_enn, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hs_pos.le d)]
      have hsB_lt_top : volume (s • B) < ⊤ := by
        rw [hvol_sB_enn]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top Metric.isBounded_ball.measure_lt_top
      have h1 : (volume (s • B)).toReal * Real.exp (-s * (m + 3 * ε / 4)) ≤
          ∫ x in s • B, f x := by
        rw [← measureReal_def, ← smul_eq_mul, ← setIntegral_const]
        exact setIntegral_mono_on
          (integrableOn_const (C := Real.exp (-s * (m + 3 * ε / 4))) (hs := hsB_lt_top.ne))
          ((h_int_fin s hs_pos).mono_set (smul_set_mono hB_sub)) hsB_meas hf_lower
      rw [hvol_sB] at h1
      have h2 : ∫ x in s • B, f x ≤ ∫ x in s • intCone, f x :=
        setIntegral_mono_set (h_int_fin s hs_pos) (ae_of_all _ hf_nonneg)
          (Eventually.of_forall (smul_set_mono hB_sub))
      exact h1.trans h2
    have h_int_pos : 0 < ∫ x in s • intCone, f x :=
      lt_of_lt_of_le (mul_pos (mul_pos (pow_pos hs_pos d) hvolB_pos) (Real.exp_pos _)) hint_mono
    have hlog_mono :
        Real.log ((s ^ d * volB) * Real.exp (-s * (m + 3 * ε / 4))) ≤
          Real.log (∫ x in s • intCone, f x) :=
      Real.log_le_log (mul_pos (mul_pos (pow_pos hs_pos d) hvolB_pos) (Real.exp_pos _)) hint_mono
    rw [Real.log_mul (mul_pos (pow_pos hs_pos d) hvolB_pos).ne' (Real.exp_pos _).ne',
      Real.log_mul (pow_pos hs_pos d).ne' hvolB_pos.ne', Real.log_pow, Real.log_exp] at hlog_mono
    have hG_le : G s ≤ m + 3 * ε / 4 - ((d : ℝ) * Real.log s + Real.log volB) / s := by
      dsimp only [G]
      rw [div_le_iff₀ hs_pos, sub_mul, div_mul_cancel₀ _ hs_pos.ne']
      linarith
    refine ⟨h_int_pos, ?_⟩
    linarith [show -(ε / 4) < ((d : ℝ) * Real.log s + Real.log volB) / s from hlog_s]
  have hG_upper : ∀ ε > 0, ∀ᶠ s : ℝ in atTop, G s ≤ m + ε :=
    fun ε hε ↦ (hG_upper_and_pos ε hε).mono fun _ hs ↦ hs.2
  have hG_lower : ∀ ε > 0, ∀ᶠ s : ℝ in atTop, m - ε ≤ G s := by
    intro ε hε
    let η : ℝ := min (ε / (4 * m)) (1 / 4)
    have hη_pos : 0 < η := lt_min (div_pos hε (by positivity)) (by norm_num)
    have hη_le : η ≤ 1 / 4 := min_le_right _ _
    have hη_m : 2 * η * m ≤ ε / 2 := by
      have : η ≤ ε / (4 * m) := min_le_left _ _
      calc 2 * η * m ≤ 2 * (ε / (4 * m)) * m := by nlinarith
        _ = ε / 2 := by field_simp [hm_pos.ne']; ring
    have hd_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
    let c₀ : ℝ := 1 / Real.sqrt d
    have hc₀_pos : 0 < c₀ := div_pos one_pos hd_pos
    have hg_sph_lo : ∀ u ∈ positiveUnitSphere d, c₀ ≤ g u :=
      fun u hu ↦ (inv_sqrt_le_linftyNorm_of_mem_sphere hu.1).trans
        (hg.linftyNorm_le_of_pos_limitSet_subset hsub (fun i ↦ (hu.2 i).le))
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hg.eventually_pos
    obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hg.tendstoUniformlyOn_positiveUnitSphere (η * c₀)
        (mul_pos hη_pos hc₀_pos))
    let C : ℝ := ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-(η * c₀) * ‖x‖)
    have hC_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(η * c₀) * ‖x‖)) :=
      integrable_exp_neg_mul_norm (mul_pos hη_pos hc₀_pos)
    have hC_pos : 0 < C := by
      have hfn_cont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(η * c₀) * ‖x‖) :=
        by fun_prop
      exact integral_pos_of_integrable_nonneg_ne_zero (x := (0 : EuclideanSpace ℝ (Fin d)))
        hfn_cont hC_int (fun x ↦ (Real.exp_pos _).le) (Real.exp_pos _).ne'
    have hlogC_tend : Tendsto (fun s : ℝ ↦ Real.log C / s) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    filter_upwards [eventually_ge_atTop (max (max T₁ T₂) 1),
      (hG_upper_and_pos 1 one_pos),
      hlogC_tend.eventually (Iio_mem_nhds (by linarith : 0 < ε / 2))] with s hs hpos_s hlogC
    have h_int_pos : 0 < ∫ x in s • intCone, f x := hpos_s.1
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hs)
    have hs_T₁ : T₁ ≤ s := (le_max_left _ _).trans ((le_max_left _ _).trans hs)
    have hs_T₂ : T₂ ≤ s := (le_max_right _ _).trans ((le_max_left _ _).trans hs)
    have hf_upper : ∀ x ∈ s • intCone,
        f x ≤ Real.exp (-(1 - 2 * η) * s * m) * Real.exp (-(η * c₀) * ‖x‖) := by
      rintro x ⟨y, hy_int, rfl⟩
      have hy_cone : y ∈ orthantCone w := fun i ↦ (hy_int i).le
      have hy_linfty : 1 ≤ linftyNorm y := one_le_linftyNorm_of_mem_orthantCone hw hy_cone
      have hy_norm : 1 ≤ ‖y‖ := hy_linfty.trans (linftyNorm_le_norm y)
      have hx_norm : s ≤ ‖s • y‖ := by
        rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
        exact le_mul_of_one_le_right hs_pos.le hy_norm
      let r : ℝ := ‖s • y‖
      let u : EuclideanSpace ℝ (Fin d) := r⁻¹ • (s • y)
      have hr_pos : 0 < r := lt_of_lt_of_le hs_pos hx_norm
      have hu_sph : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr_pos.ne']
      have hu_pos_sph : u ∈ positiveUnitSphere d :=
        ⟨hu_sph, fun i ↦ mul_pos (inv_pos.mpr hr_pos)
          (mul_pos hs_pos ((div_pos (hw.2 i) hwi).trans (hy_int i)))⟩
      have hr_T₁ : T₁ ≤ r := hs_T₁.trans hx_norm
      have hr_T₂ : T₂ ≤ r := hs_T₂.trans hx_norm
      have hf_pos_r : 0 < f (r • u) := hT₁ r hr_T₁ u hu_pos_sph
      have hdist_u := hT₂ r hr_T₂ u hu_pos_sph
      rw [Real.dist_eq, abs_sub_lt_iff] at hdist_u
      have hg_u_lo : c₀ ≤ g u := hg_sph_lo u hu_pos_sph
      have h_log_le : Real.log (f (r • u)) ≤ -r * (1 - η) * g u := by
        have h1 : g u - η * c₀ < -Real.log (f (r • u)) / r := by linarith [hdist_u.1]
        have h2 : (1 - η) * g u < -Real.log (f (r • u)) / r := by
          nlinarith [mul_le_mul_of_nonneg_left hg_u_lo hη_pos.le]
        have h3 : ((1 - η) * g u) * r < -Real.log (f (r • u)) := (lt_div_iff₀ hr_pos).mp h2
        linarith
      have h_pt : r • u = s • y := by
        dsimp [u, r]
        rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
      have h_exp_le : f (s • y) ≤ Real.exp (-r * (1 - η) * g u) := by
        rw [← h_pt, ← Real.exp_log hf_pos_r]
        exact Real.exp_le_exp.mpr h_log_le
      have h_rg : r * g u = s * g y := by
        have h1 : g (r • u) = r * g u := hg.smul_pos_gauge hr_pos u
        have h2 : g (s • y) = s * g y := hg.smul_pos_gauge hs_pos y
        rw [← h_pt, h1] at h2
        exact h2
      have hgy_ge_m : m ≤ g y := by
        dsimp only [m]
        rw [hinf_eq]
        exact csInf_le ⟨1, by
          rintro _ ⟨z, hz, rfl⟩
          exact (one_le_linftyNorm_of_mem_orthantCone hw hz).trans
            (hg.linftyNorm_le_of_pos_limitSet_subset hsub
              (fun i ↦ (div_pos (hw.2 i) hwi).le.trans (hz i)))⟩ ⟨y, hy_cone, rfl⟩
      have h_arg_le : -r * (1 - η) * g u ≤ -(1 - 2 * η) * s * m + -(η * c₀) * ‖s • y‖ := by
        have h12 : 0 ≤ 1 - 2 * η := by linarith
        have h_eq : -r * (1 - η) * g u = -(1 - 2 * η) * (r * g u) - η * (r * g u) := by ring
        have h_term1 : -(1 - 2 * η) * (r * g u) ≤ -(1 - 2 * η) * s * m := by
          rw [h_rg]
          nlinarith [mul_le_mul_of_nonneg_left hgy_ge_m hs_pos.le]
        have h_term2 : η * (r * c₀) ≤ η * (r * g u) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg_u_lo hr_pos.le) hη_pos.le
        change -r * (1 - η) * g u ≤ -(1 - 2 * η) * s * m + -(η * c₀) * r
        linarith
      calc f (s • y) ≤ Real.exp (-r * (1 - η) * g u) := h_exp_le
        _ ≤ Real.exp (-(1 - 2 * η) * s * m + -(η * c₀) * ‖s • y‖) := Real.exp_le_exp.mpr h_arg_le
        _ = Real.exp (-(1 - 2 * η) * s * m) * Real.exp (-(η * c₀) * ‖s • y‖) := Real.exp_add _ _
    have hsCone_meas : MeasurableSet (s • intCone) :=
      (hintCone_open.smul₀ hs_pos.ne').measurableSet
    have hint_upper :
        ∫ x in s • intCone, f x ≤ Real.exp (-(1 - 2 * η) * s * m) * C := by
      calc ∫ x in s • intCone, f x
          ≤ ∫ x in s • intCone,
              Real.exp (-(1 - 2 * η) * s * m) * Real.exp (-(η * c₀) * ‖x‖) := by
            refine setIntegral_mono_on (h_int_fin s hs_pos) ?_ hsCone_meas hf_upper
            exact (hC_int.const_mul _).integrableOn
        _ ≤ ∫ x : EuclideanSpace ℝ (Fin d),
              Real.exp (-(1 - 2 * η) * s * m) * Real.exp (-(η * c₀) * ‖x‖) := by
            refine setIntegral_le_integral (hC_int.const_mul _) ?_
            exact ae_of_all _ fun x ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (-(1 - 2 * η) * s * m) * C := integral_const_mul _ _
    have hlog_mono :
        Real.log (∫ x in s • intCone, f x) ≤
          Real.log (Real.exp (-(1 - 2 * η) * s * m) * C) :=
      Real.log_le_log h_int_pos hint_upper
    rw [Real.log_mul (Real.exp_pos _).ne' hC_pos.ne', Real.log_exp] at hlog_mono
    have hG_ge : (1 - 2 * η) * m - Real.log C / s ≤ G s := by
      dsimp only [G]
      rw [le_div_iff₀ hs_pos, sub_mul, div_mul_cancel₀ _ hs_pos.ne']
      linarith
    linarith [hlogC]
  have hG_tend : Tendsto G atTop (𝓝 m) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hG_upper (ε / 2) (half_pos hε),
      hG_lower (ε / 2) (half_pos hε)] with s hs_up hs_lo
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hadf_tend := hadf.tendsto_neg_log_div hw
  have h_comp_tend :
      Tendsto (fun u : ℝ ↦ linftyNorm w * G (u * linftyNorm w)) atTop (𝓝 (linftyNorm w * m)) :=
    tendsto_const_nhds.mul (hG_tend.comp (tendsto_id.atTop_mul_const hwi))
  have h_eq_fn : ∀ᶠ u : ℝ in atTop,
      -Real.log (P.real {ω | ∀ i : Fin d, u < X ω i / w i}) / u =
        linftyNorm w * G (u * linftyNorm w) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have huw : 0 < u * linftyNorm w := mul_pos hu hwi
    have hpeq := hprob_eq (u * linftyNorm w) huw
    rw [mul_div_cancel_right₀ u hwi.ne'] at hpeq
    dsimp only [G]
    rw [hpeq]
    field_simp [hu.ne', hwi.ne']
  exact tendsto_nhds_unique (hadf_tend.congr' h_eq_fn) h_comp_tend

/-- Full-sphere ray-scaling boundary link: if a random vector `X : Ω → ℝ^d` has density `f`
satisfying `HasGaugeConvergence f g` with `limitSet g ⊆ [-1, 1]^d` and satisfies
`HasAngularDependence P X lam L` on $\mathcal{S}_+^{d-1}$, then for every
$w \in \mathcal{S}_+^{d-1}$, $\lambda(w) = \|w\|_\infty \cdot \mathfrak{r}_w^{-1}$. -/
theorem angularDependence_eq_linftyNorm_mul_inv_rayScale {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    [NeZero d] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} {lam : EuclideanSpace ℝ (Fin d) → ℝ}
    {L : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hX : Measurable X) (hf_nonneg : ∀ x, 0 ≤ f x) (hf_meas : Measurable f)
    (hmap : P.map X = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hg : HasGaugeConvergence f g) (hsub : limitSet g ⊆ {x | linftyNorm x ≤ 1})
    (hadf : HasAngularDependence P X lam L)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ positiveUnitSphere d) :
    lam w = linftyNorm w * (rayScaleCoeff g w)⁻¹ :=
  angularDependence_eq_linftyNorm_mul_inv_rayScale_of_pos hX hf_nonneg hf_meas hmap
    hg.to_hasPosGaugeConvergence (fun _ hx ↦ hsub hx.1) hadf hw

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

/-- The $\ell^1$ gauge function $g(x) = \sum_i |x_i|$ on `EuclideanSpace ℝ (Fin d)`. -/
def l1Gauge {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, |x i|

/-- Definitional unfolding of `l1Gauge`. -/
theorem l1Gauge_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    l1Gauge x = ∑ i : Fin d, |x i| := rfl

/-- Standard product Laplace density $f(x) = 2^{-d} \exp(-\sum_i |x_i|)$ on
`EuclideanSpace ℝ (Fin d)`. -/
def productLaplaceDensity {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 : ℝ)⁻¹ ^ d * Real.exp (-l1Gauge x)

/-- Definitional unfolding of `productLaplaceDensity`. -/
theorem productLaplaceDensity_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    productLaplaceDensity x = (2 : ℝ)⁻¹ ^ d * Real.exp (-l1Gauge x) := rfl

/-- Non-vacuity witness: the product standard Laplace density satisfies `HasGaugeConvergence`
with the $\ell^1$ gauge function `l1Gauge`, and its limit set is contained in `[-1, 1]^d`. -/
theorem exists_hasGaugeConvergence_productLaplace (d : ℕ) :
    HasGaugeConvergence (productLaplaceDensity (d := d)) (l1Gauge (d := d)) ∧
      limitSet (l1Gauge (d := d)) ⊆ {x | linftyNorm x ≤ 1} := by
  have hcont : Continuous (l1Gauge (d := d)) := by
    change Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, |x i|
    fun_prop
  have hnonneg : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ l1Gauge x :=
    fun x ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)
  have hsmul : ∀ ⦃c : ℝ⦄, 0 < c → ∀ x : EuclideanSpace ℝ (Fin d),
      l1Gauge (c • x) = c * l1Gauge x := by
    intro c hc x
    simp only [l1Gauge, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc, ← Finset.mul_sum]
  have hpos : ∀ᶠ t : ℝ in atTop, ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      0 < productLaplaceDensity (t • w) :=
    Eventually.of_forall fun t w _ ↦ mul_pos (pow_pos (by norm_num) d) (Real.exp_pos _)
  have htend : TendstoUniformlyOn
      (fun (t : ℝ) (w : EuclideanSpace ℝ (Fin d)) ↦
        -Real.log (productLaplaceDensity (t • w)) / t)
      l1Gauge atTop (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let c : ℝ := |(d : ℝ) * Real.log (2⁻¹)|
    filter_upwards [eventually_gt_atTop (max (c / ε) 0)] with t ht w _
    have ht_pos : 0 < t := lt_of_le_of_lt (le_max_right _ _) ht
    have ht_c : c / ε < t := lt_of_le_of_lt (le_max_left _ _) ht
    have hlog : Real.log (productLaplaceDensity (t • w)) =
        (d : ℝ) * Real.log (2⁻¹) - t * l1Gauge w := by
      dsimp only [productLaplaceDensity]
      rw [Real.log_mul (pow_ne_zero d (by norm_num)) (Real.exp_pos _).ne', Real.log_pow,
        Real.log_exp, hsmul ht_pos w]
      ring
    rw [Real.dist_eq, hlog]
    have hdiff : l1Gauge w - -((d : ℝ) * Real.log 2⁻¹ - t * l1Gauge w) / t =
        ((d : ℝ) * Real.log 2⁻¹) / t := by
      field_simp [ht_pos.ne']
      ring
    rw [hdiff, abs_div, abs_of_pos ht_pos]
    exact (div_lt_iff₀ ht_pos).mpr (by
      have h1 : c < ε * t := by linarith [(div_lt_iff₀ hε).mp ht_c]
      simpa [c] using h1)
  refine ⟨⟨hcont, hnonneg, hsmul, hpos, htend⟩, fun x hx ↦ ?_⟩
  rw [mem_limitSet_iff, l1Gauge] at hx
  exact (linftyNorm_le_iff zero_le_one).mpr fun j ↦
    (Finset.single_le_sum (fun k _ ↦ abs_nonneg (x k)) (Finset.mem_univ j)).trans hx

/-- Sharpness witness: the zero density fails `HasGaugeConvergence` for every candidate gauge
`g`. -/
theorem not_hasGaugeConvergence_zero {d : ℕ} [NeZero d] (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ¬ HasGaugeConvergence (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) g := by
  intro hg
  obtain ⟨t, ht⟩ := hg.eventually_pos.exists
  have hw : EuclideanSpace.single (0 : Fin d) (1 : ℝ) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single]
    simp
  exact lt_irrefl (0 : ℝ) (ht _ hw)

end AngularDependence

end ProbabilityTheory


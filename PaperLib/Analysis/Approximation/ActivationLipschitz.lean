/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Approximation.BarronRidge
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Coordinatewise Euclidean Maps and Lipschitz Regularity of Scalar Activations

Develops coordinatewise Euclidean maps (`EuclideanSpace.compMap`) together with global
`1`-Lipschitz continuity, norm non-expansiveness, and counterexamples for standard neural network
activation functions (`Real.leakyRelu`, `Real.elu`, `Real.standardNormalCDF`, `Real.gelu`,
reusing `Real.relu` from `PaperLib.Analysis.Approximation.BarronRidge`).

## Main declarations

* Componentwise maps (`EuclideanSpace`): `EuclideanSpace.compMap`, `EuclideanSpace.compMap_def`,
  `EuclideanSpace.compMap_apply`, `EuclideanSpace.compMap_zero_of_map_zero`,
  `EuclideanSpace.lipschitzWith_compMap`, `EuclideanSpace.norm_compMap_le`,
  `EuclideanSpace.norm_compMap_relu_le`, `EuclideanSpace.norm_compMap_leakyRelu_le`,
  `EuclideanSpace.norm_compMap_elu_le`, `EuclideanSpace.norm_compMap_gelu_le`.
* Scalar activations (`Real`): `Real.leakyRelu`, `Real.leakyRelu_def`, `Real.leakyRelu_zero`,
  `Real.lipschitzWith_one_leakyRelu`, `Real.elu`, `Real.elu_def`, `Real.elu_zero`,
  `Real.elu_of_nonneg`, `Real.elu_of_neg`, `Real.lipschitzWith_one_elu`,
  `Real.not_lipschitzWith_one_max_exp`, `Real.standardNormalCDF`, `Real.standardNormalCDF_def`,
  `Real.standardNormalCDF_nonneg`, `Real.standardNormalCDF_le_one`, `Real.standardNormalCDF_zero`,
  `Real.hasDerivAt_standardNormalCDF`, `Real.gelu`, `Real.gelu_def`, `Real.gelu_zero`,
  `Real.abs_gelu_le`, `Real.hasDerivAt_gelu`, `Real.one_lt_deriv_gelu_one`,
  `Real.not_lipschitzWith_one_gelu`.

## References

* Maksym Shamrai, *Closed-Form Robustness Bounds for Second-Order Pruning of Neural Controller
  Policies*, arXiv:2507.02953 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped NNReal

/-! ### 1. Componentwise Maps on `EuclideanSpace` -/

namespace EuclideanSpace

/-- Applies a scalar function `φ : ℝ → ℝ` coordinatewise to a vector in `EuclideanSpace ℝ (Fin n)`.
-/
@[expose] def compMap {n : ℕ} (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ φ (x i))

/-- Definitional unfolding of `EuclideanSpace.compMap`. -/
theorem compMap_def {n : ℕ} (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    compMap φ x = WithLp.toLp 2 (fun i ↦ φ (x i)) :=
  rfl

/-- Coordinate evaluation of `EuclideanSpace.compMap`. -/
@[simp]
theorem compMap_apply {n : ℕ} (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    compMap φ x i = φ (x i) :=
  rfl

/-- A scalar map fixing `0` induces a coordinatewise map fixing `0` on `EuclideanSpace`. -/
@[simp]
theorem compMap_zero_of_map_zero {n : ℕ} {φ : ℝ → ℝ} (h0 : φ 0 = 0) :
    compMap φ (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext i
  simp [h0]

/-- Coordinatewise application of a `K`-Lipschitz scalar map is `K`-Lipschitz in the Euclidean
`ℓ²` norm. -/
theorem lipschitzWith_compMap {n : ℕ} {K : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith K φ) :
    LipschitzWith K
      (compMap φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg K.coe_nonneg (norm_nonneg _))).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.sub_apply, compMap_apply]
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg K.coe_nonneg (norm_nonneg _))).mpr
    (hφ.norm_sub_le (x i) (y i))

/-- Any `1`-Lipschitz scalar map fixing `0` is norm non-expansive when applied coordinatewise on
`EuclideanSpace`. -/
theorem norm_compMap_le {n : ℕ} {φ : ℝ → ℝ} (h0 : φ 0 = 0) (hφ : LipschitzWith 1 φ)
    (x : EuclideanSpace ℝ (Fin n)) : ‖compMap φ x‖ ≤ ‖x‖ := by
  calc
    ‖compMap φ x‖ = ‖compMap φ x - compMap φ 0‖ := by
      rw [compMap_zero_of_map_zero h0, sub_zero]
    _ ≤ (1 : ℝ≥0) * ‖x - 0‖ := (lipschitzWith_compMap hφ).norm_sub_le x 0
    _ = ‖x‖ := by simp

/-- Coordinatewise `Real.relu` is norm non-expansive on `EuclideanSpace`. -/
theorem norm_compMap_relu_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖compMap Real.relu x‖ ≤ ‖x‖ :=
  norm_compMap_le Real.relu_zero Real.lipschitzWith_relu x

end EuclideanSpace

/-! ### 2. Scalar Activation Functions: Leaky ReLU, ELU, and GELU -/

namespace Real

section LeakyReLU

/-- The leaky rectified linear unit (Leaky ReLU / PReLU) activation `x ↦ max x (α * x)` on `ℝ`. -/
@[expose] def leakyRelu (α x : ℝ) : ℝ := max x (α * x)

/-- Definitional unfolding of `Real.leakyRelu`. -/
theorem leakyRelu_def (α x : ℝ) : leakyRelu α x = max x (α * x) := rfl

/-- `Real.leakyRelu` vanishes at the origin for every slope `α`. -/
@[simp, grind =]
theorem leakyRelu_zero (α : ℝ) : leakyRelu α 0 = 0 := by
  simp [leakyRelu_def]

/-- For `0 ≤ α ≤ 1`, `Real.leakyRelu α` is globally `1`-Lipschitz. -/
theorem lipschitzWith_one_leakyRelu {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    LipschitzWith 1 (leakyRelu α) := by
  have hmul : LipschitzWith 1 (fun x : ℝ ↦ α * x) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_nonneg hα0]
    exact mul_le_of_le_one_left (abs_nonneg (x - y)) hα1
  have h : leakyRelu α = fun x ↦ max x (α * x) := rfl
  rw [h]
  simpa using LipschitzWith.id.max hmul

end LeakyReLU

section ELU

/-- The exponential linear unit (ELU) activation `x ↦ if 0 ≤ x then x else α * (exp x - 1)`. -/
@[expose] noncomputable def elu (α x : ℝ) : ℝ :=
  if 0 ≤ x then x else α * (Real.exp x - 1)

/-- Definitional unfolding of `Real.elu`. -/
theorem elu_def (α x : ℝ) :
    elu α x = if 0 ≤ x then x else α * (Real.exp x - 1) :=
  rfl

/-- `Real.elu` vanishes at the origin for every scale `α`. -/
@[grind =]
theorem elu_zero (α : ℝ) : elu α 0 = 0 := by
  simp [elu_def]

/-- Evaluation of `Real.elu` on nonnegative inputs. -/
@[simp]
theorem elu_of_nonneg {α x : ℝ} (hx : 0 ≤ x) : elu α x = x := by
  simp [elu_def, hx]

/-- Evaluation of `Real.elu` on negative inputs. -/
@[simp]
theorem elu_of_neg {α x : ℝ} (hx : x < 0) : elu α x = α * (Real.exp x - 1) := by
  simp [elu_def, not_le.mpr hx]

private lemma elu_le_of_le {α x y : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hxy : x ≤ y) :
    elu α x ≤ elu α y ∧ elu α y - elu α x ≤ y - x := by
  rcases le_or_gt 0 x with hx | hx
  · have hy : 0 ≤ y := hx.trans hxy
    rw [elu_of_nonneg hx, elu_of_nonneg hy]
    exact ⟨hxy, le_rfl⟩
  · rw [elu_of_neg hx]
    have hexp_x : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx.le
    have h1mx_nonneg : 0 ≤ 1 - Real.exp x := sub_nonneg.mpr hexp_x
    have h1mx_le : 1 - Real.exp x ≤ -x := by linarith [Real.add_one_le_exp x]
    rcases le_or_gt 0 y with hy | hy
    · rw [elu_of_nonneg hy]
      have hneg : α * (Real.exp x - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hα0 (sub_nonpos.mpr hexp_x)
      refine ⟨hneg.trans hy, ?_⟩
      have hmul_le : α * (1 - Real.exp x) ≤ 1 - Real.exp x :=
        mul_le_of_le_one_left h1mx_nonneg hα1
      linarith
    · rw [elu_of_neg hy]
      have hexp_xy : Real.exp x ≤ Real.exp y := Real.exp_le_exp.mpr hxy
      have hdiff_nonneg : 0 ≤ Real.exp y - Real.exp x := sub_nonneg.mpr hexp_xy
      refine ⟨mul_le_mul_of_nonneg_left (sub_le_sub_right hexp_xy 1) hα0, ?_⟩
      have hexp_sub_le : 1 - Real.exp (x - y) ≤ y - x := by
        linarith [Real.add_one_le_exp (x - y)]
      have hexp_sub_nonneg : 0 ≤ 1 - Real.exp (x - y) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hxy))
      have hexp_y_le : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr hy.le
      have hfactor : Real.exp y - Real.exp x = Real.exp y * (1 - Real.exp (x - y)) := by
        rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
      have hdiff_le : Real.exp y - Real.exp x ≤ y - x := by
        rw [hfactor]
        exact (mul_le_of_le_one_left hexp_sub_nonneg hexp_y_le).trans hexp_sub_le
      have hα_diff : α * (Real.exp y - Real.exp x) ≤ Real.exp y - Real.exp x :=
        mul_le_of_le_one_left hdiff_nonneg hα1
      linarith

/-- For `0 ≤ α ≤ 1`, `Real.elu α` is globally `1`-Lipschitz. -/
theorem lipschitzWith_one_elu {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    LipschitzWith 1 (elu α) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · obtain ⟨hle, hsub⟩ := elu_le_of_le hα0 hα1 hxy
    rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonpos (sub_nonpos.mpr hxy)]
    linarith
  · obtain ⟨hle, hsub⟩ := elu_le_of_le hα0 hα1 hyx
    rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hsub

/-- For any `α > 0`, the max-formula variant `x ↦ max x (α * (exp x - 1))` fails to be globally
`1`-Lipschitz because `exp x` grows superlinearly as `x → +∞`. -/
theorem not_lipschitzWith_one_max_exp {α : ℝ} (hα : 0 < α) :
    ¬ LipschitzWith 1 (fun x : ℝ ↦ max x (α * (Real.exp x - 1))) := by
  intro hlip
  set x : ℝ := max 1 (2 / α)
  have hx1 : 1 ≤ x := le_max_left 1 (2 / α)
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hxα : 2 ≤ α * x := (div_le_iff₀' hα).mp (le_max_right 1 (2 / α))
  have hsum : ∑ k ∈ Finset.range 3, x ^ k / (k.factorial : ℝ) ≤ Real.exp x :=
    Real.sum_le_exp_of_nonneg hxpos.le 3
  have hpoly : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    simpa [Finset.sum_range_succ, Nat.factorial] using hsum
  have hexp_sub : x ^ 2 / 2 < Real.exp x - 1 := by linarith
  have hquad : x ≤ α * (x ^ 2 / 2) := by
    have hmul : 2 * (x / 2) ≤ (α * x) * (x / 2) :=
      mul_le_mul_of_nonneg_right hxα (by positivity)
    linarith
  have hgt : x < α * (Real.exp x - 1) := by
    have hmul : α * (x ^ 2 / 2) < α * (Real.exp x - 1) :=
      mul_lt_mul_of_pos_left hexp_sub hα
    linarith
  have hdist := hlip.norm_sub_le x 0
  have hf0 : max (0 : ℝ) (α * (Real.exp 0 - 1)) = 0 := by simp
  have hfx : max x (α * (Real.exp x - 1)) = α * (Real.exp x - 1) := max_eq_right hgt.le
  rw [hf0, hfx, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (hxpos.trans hgt), abs_of_pos hxpos, NNReal.coe_one, one_mul] at hdist
  linarith

end ELU

section GELU

/-- The standard normal cumulative distribution function `Φ(x) = ∫_{-∞}^x φ(t) dt`. -/
@[expose] noncomputable def standardNormalCDF (x : ℝ) : ℝ :=
  ∫ t in Set.Iic x, ProbabilityTheory.gaussianPDFReal 0 1 t

/-- Definitional unfolding of `Real.standardNormalCDF`. -/
theorem standardNormalCDF_def (x : ℝ) :
    standardNormalCDF x = ∫ t in Set.Iic x, ProbabilityTheory.gaussianPDFReal 0 1 t :=
  rfl

/-- `Real.standardNormalCDF` takes nonnegative values everywhere. -/
theorem standardNormalCDF_nonneg (x : ℝ) : 0 ≤ standardNormalCDF x := by
  rw [standardNormalCDF_def]
  exact MeasureTheory.integral_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1)

/-- `Real.standardNormalCDF` is bounded above by `1`. -/
theorem standardNormalCDF_le_one (x : ℝ) : standardNormalCDF x ≤ 1 := by
  rw [standardNormalCDF_def]
  have hint : MeasureTheory.Integrable (ProbabilityTheory.gaussianPDFReal 0 1) :=
    ProbabilityTheory.integrable_gaussianPDFReal 0 1
  have hle : ∫ t in Set.Iic x, ProbabilityTheory.gaussianPDFReal 0 1 t ≤
      ∫ t, ProbabilityTheory.gaussianPDFReal 0 1 t :=
    MeasureTheory.setIntegral_le_integral hint
      (Filter.Eventually.of_forall (ProbabilityTheory.gaussianPDFReal_nonneg 0 1))
  exact hle.trans_eq (ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero)

/-- Symmetry of the standard normal density gives `Φ(0) = 1 / 2`. -/
theorem standardNormalCDF_zero : standardNormalCDF 0 = 1 / 2 := by
  let g : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal 0 1
  have hint : MeasureTheory.Integrable g := ProbabilityTheory.integrable_gaussianPDFReal 0 1
  have heven : ∀ t : ℝ, g (-t) = g t := fun t ↦ by
    simp [g, ProbabilityTheory.gaussianPDFReal]
  have hmp := (MeasureTheory.Measure.measurePreserving_neg
    (MeasureTheory.volume : MeasureTheory.Measure ℝ))
  have hpre : (fun t : ℝ ↦ -t) ⁻¹' Set.Ici (0 : ℝ) = Set.Iic (0 : ℝ) := by
    ext t
    simp
  have h1 := hmp.setIntegral_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding g (Set.Ici (0 : ℝ))
  have hsymm : ∫ t in Set.Iic (0 : ℝ), g t = ∫ t in Set.Ici (0 : ℝ), g t := by
    simpa [hpre, heven] using h1
  have hunion : (∫ t in Set.Iic (0 : ℝ), g t) + (∫ t in Set.Ici (0 : ℝ), g t) = ∫ t, g t := by
    have hIio : ∫ t in Set.Iio (0 : ℝ), g t = ∫ t in Set.Iic (0 : ℝ), g t := by
      have hu := MeasureTheory.setIntegral_union
        (Set.disjoint_singleton_right.mpr (Set.mem_Iio.not.mpr (lt_irrefl 0)))
        (measurableSet_singleton (0 : ℝ)) hint.integrableOn hint.integrableOn
      have hset : Set.Iio (0 : ℝ) ∪ {0} = Set.Iic 0 := by
        ext t
        simp [le_iff_lt_or_eq]
      rw [hset, MeasureTheory.setIntegral_measure_zero (f := g)
        (MeasureTheory.measure_singleton (0 : ℝ))] at hu
      linarith
    rw [← hIio, ← MeasureTheory.setIntegral_union (Set.Iio_disjoint_Ici le_rfl)
      measurableSet_Ici hint.integrableOn hint.integrableOn, Set.Iio_union_Ici,
      MeasureTheory.setIntegral_univ]
  have htot : ∫ t, g t = 1 := ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero
  rw [standardNormalCDF_def]
  linarith

private lemma standardNormalCDF_eq_add_intervalIntegral (x : ℝ) :
    standardNormalCDF x =
      standardNormalCDF 0 + ∫ t in (0 : ℝ)..x, ProbabilityTheory.gaussianPDFReal 0 1 t := by
  let g : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal 0 1
  have hint : MeasureTheory.Integrable g := ProbabilityTheory.integrable_gaussianPDFReal 0 1
  rw [standardNormalCDF_def, standardNormalCDF_def]
  rcases le_total 0 x with hx | hx
  · rw [intervalIntegral.integral_of_le hx]
    have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 x) := Set.Iic_disjoint_Ioc le_rfl
    have hunion : Set.Iic (0 : ℝ) ∪ Set.Ioc 0 x = Set.Iic x := Set.Iic_union_Ioc_eq_Iic hx
    rw [← hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioc
      hint.integrableOn hint.integrableOn]
  · rw [intervalIntegral.integral_of_ge hx]
    have hdisj : Disjoint (Set.Iic x) (Set.Ioc x 0) := Set.Iic_disjoint_Ioc le_rfl
    have hunion : Set.Iic x ∪ Set.Ioc x 0 = Set.Iic (0 : ℝ) := Set.Iic_union_Ioc_eq_Iic hx
    have hadd : (∫ t in Set.Iic x, g t) + (∫ t in Set.Ioc x 0, g t) =
        ∫ t in Set.Iic (0 : ℝ), g t := by
      rw [← hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioc
        hint.integrableOn hint.integrableOn]
    linarith

private lemma continuous_standardNormalPDF :
    Continuous (ProbabilityTheory.gaussianPDFReal 0 1) := by
  rw [ProbabilityTheory.gaussianPDFReal_def]
  fun_prop

/-- Fundamental theorem of calculus for `Real.standardNormalCDF`: `Φ'(x) = φ(x)`. -/
theorem hasDerivAt_standardNormalCDF (x : ℝ) :
    HasDerivAt standardNormalCDF (ProbabilityTheory.gaussianPDFReal 0 1 x) x := by
  have heq : standardNormalCDF =
      fun y ↦ standardNormalCDF 0 + ∫ t in (0 : ℝ)..y, ProbabilityTheory.gaussianPDFReal 0 1 t :=
    funext standardNormalCDF_eq_add_intervalIntegral
  rw [heq]
  have hint : ∀ y, IntervalIntegrable (ProbabilityTheory.gaussianPDFReal 0 1)
      MeasureTheory.volume 0 y := fun y ↦
    continuous_standardNormalPDF.intervalIntegrable 0 y
  have hd := intervalIntegral.integral_hasDerivAt_right (hint x)
    continuous_standardNormalPDF.stronglyMeasurable.stronglyMeasurableAtFilter
    continuous_standardNormalPDF.continuousAt
  simpa using hd.const_add (standardNormalCDF 0)

/-- The Gaussian Error Linear Unit (GELU) activation `x ↦ x * Φ(x)` on `ℝ`. -/
@[expose] noncomputable def gelu (x : ℝ) : ℝ := x * standardNormalCDF x

/-- Definitional unfolding of `Real.gelu`. -/
theorem gelu_def (x : ℝ) : gelu x = x * standardNormalCDF x := rfl

/-- `Real.gelu` vanishes at `0`. -/
@[simp, grind =]
theorem gelu_zero : gelu 0 = 0 := by
  simp [gelu_def]

/-- Pointwise magnitude bound `|gelu x| ≤ |x|` for all `x : ℝ`. -/
theorem abs_gelu_le (x : ℝ) : |gelu x| ≤ |x| := by
  rw [gelu_def, abs_mul, abs_of_nonneg (standardNormalCDF_nonneg x)]
  exact mul_le_of_le_one_right (abs_nonneg x) (standardNormalCDF_le_one x)

/-- Derivative of `Real.gelu`: `gelu'(x) = Φ(x) + x * φ(x)`. -/
theorem hasDerivAt_gelu (x : ℝ) :
    HasDerivAt gelu (standardNormalCDF x + x * ProbabilityTheory.gaussianPDFReal 0 1 x) x := by
  have heq : gelu = id * standardNormalCDF := rfl
  rw [heq]
  simpa using (hasDerivAt_id x).mul (hasDerivAt_standardNormalCDF x)

private lemma standardNormalPDF_antitoneOn_nonneg :
    AntitoneOn (ProbabilityTheory.gaussianPDFReal 0 1) (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [ProbabilityTheory.gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Real.exp_le_exp]
  have hsq : a ^ 2 ≤ b ^ 2 := sq_le_sq' (by linarith [Set.mem_Ici.mp ha]) hab
  linarith

private lemma exp_neg_one_eighth_gt : (221 : ℝ) / 256 ≤ Real.exp (-(1 / 8 : ℝ)) := by
  have hbd := Real.exp_bound (x := -(1 / 8 : ℝ)) (by norm_num) (n := 2) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 2, (-(1 / 8 : ℝ)) ^ m / (m.factorial : ℝ) = 7 / 8 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  rw [hsum] at hbd
  have herr : |(-(1 / 8 : ℝ))| ^ 2 * ((2 + 1 : ℕ) / ((2 : ℕ).factorial * (2 : ℕ) : ℝ)) =
      3 / 256 := by
    norm_num
  rw [herr] at hbd
  linarith [(abs_sub_le_iff.mp hbd).2]

private lemma exp_neg_half_gt : (43 : ℝ) / 72 ≤ Real.exp (-(1 / 2 : ℝ)) := by
  have hbd := Real.exp_bound (x := -(1 / 2 : ℝ)) (by norm_num) (n := 3) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 3, (-(1 / 2 : ℝ)) ^ m / (m.factorial : ℝ) = 5 / 8 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  rw [hsum] at hbd
  have herr : |(-(1 / 2 : ℝ))| ^ 3 * ((3 + 1 : ℕ) / ((3 : ℕ).factorial * (3 : ℕ) : ℝ)) =
      1 / 36 := by
    norm_num
  rw [herr] at hbd
  linarith [(abs_sub_le_iff.mp hbd).2]

private lemma inv_sqrt_two_pi_gt : (100 : ℝ) / 251 < (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ := by
  have hpi : π < 3.15 := Real.pi_lt_d2
  have h2pi : 2 * π * ((1 : ℝ≥0) : ℝ) < (251 / 100 : ℝ) ^ 2 := by
    norm_num
    linarith
  have hsqrt : √(2 * π * ((1 : ℝ≥0) : ℝ)) < 251 / 100 := by
    calc
      √(2 * π * ((1 : ℝ≥0) : ℝ)) < √((251 / 100 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by positivity) h2pi
      _ = 251 / 100 := Real.sqrt_sq (by norm_num)
  have hpos : 0 < √(2 * π * ((1 : ℝ≥0) : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  rw [show (100 : ℝ) / 251 = (251 / 100 : ℝ)⁻¹ by norm_num]
  exact inv_strictAnti₀ hpos hsqrt

/-- The derivative of `Real.gelu` at `x = 1` strictly exceeds `1`. -/
theorem one_lt_deriv_gelu_one : 1 < deriv gelu 1 := by
  rw [(hasDerivAt_gelu 1).deriv, one_mul]
  let g : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal 0 1
  have hcont : Continuous g := continuous_standardNormalPDF
  have hint01 : IntervalIntegrable g MeasureTheory.volume 0 (1 / 2 : ℝ) :=
    hcont.intervalIntegrable 0 (1 / 2)
  have hint12 : IntervalIntegrable g MeasureTheory.volume (1 / 2 : ℝ) 1 :=
    hcont.intervalIntegrable (1 / 2) 1
  have hsplit : ∫ t in (0 : ℝ)..1, g t =
      (∫ t in (0 : ℝ)..(1 / 2 : ℝ), g t) + ∫ t in (1 / 2 : ℝ)..1, g t :=
    (intervalIntegral.integral_add_adjacent_intervals hint01 hint12).symm
  have hlow1 : (1 / 2 : ℝ) * g (1 / 2) ≤ ∫ t in (0 : ℝ)..(1 / 2 : ℝ), g t := by
    have hconst : ∫ _ in (0 : ℝ)..(1 / 2 : ℝ), g (1 / 2) = (1 / 2 : ℝ) * g (1 / 2) := by
      simp [intervalIntegral.integral_const]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (intervalIntegrable_const) hint01 fun t ht ↦ ?_
    exact standardNormalPDF_antitoneOn_nonneg ht.1 (by norm_num) ht.2
  have hlow2 : (1 / 2 : ℝ) * g 1 ≤ ∫ t in (1 / 2 : ℝ)..1, g t := by
    have hconst : ∫ _ in (1 / 2 : ℝ)..1, g 1 = (1 / 2 : ℝ) * g 1 := by
      simp [intervalIntegral.integral_const]
      norm_num
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (intervalIntegrable_const) hint12 fun t ht ↦ ?_
    exact standardNormalPDF_antitoneOn_nonneg (show 0 ≤ t by linarith [ht.1]) (by norm_num) ht.2
  have hcdf1 : standardNormalCDF 1 =
      1 / 2 + ((∫ t in (0 : ℝ)..(1 / 2 : ℝ), g t) + ∫ t in (1 / 2 : ℝ)..1, g t) := by
    rw [standardNormalCDF_eq_add_intervalIntegral 1, standardNormalCDF_zero, hsplit]
  set c : ℝ := (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹
  have hc_gt : (100 : ℝ) / 251 < c := inv_sqrt_two_pi_gt
  have hc_pos : 0 < c := lt_trans (by norm_num) hc_gt
  have hg_half : c * (221 / 256 : ℝ) ≤ g (1 / 2) := by
    have heq : g (1 / 2) = c * Real.exp (-(1 / 8 : ℝ)) := by
      simp only [g, c, ProbabilityTheory.gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
      ring_nf
    rw [heq]
    exact mul_le_mul_of_nonneg_left exp_neg_one_eighth_gt hc_pos.le
  have hg_one : c * (43 / 72 : ℝ) ≤ g 1 := by
    have heq : g 1 = c * Real.exp (-(1 / 2 : ℝ)) := by
      simp only [g, c, ProbabilityTheory.gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
      ring_nf
    rw [heq]
    exact mul_le_mul_of_nonneg_left exp_neg_half_gt hc_pos.le
  have hcomb : c * (2039 / 1536 : ℝ) ≤ (1 / 2 : ℝ) * g (1 / 2) + (3 / 2 : ℝ) * g 1 := by
    nlinarith
  have hnum : (1 : ℝ) < 1 / 2 + c * (2039 / 1536 : ℝ) := by
    nlinarith
  change 1 < standardNormalCDF 1 + g 1
  linarith

/-- `Real.gelu` is not globally `1`-Lipschitz on `ℝ`. -/
theorem not_lipschitzWith_one_gelu : ¬ LipschitzWith 1 gelu := by
  intro hlip
  have hd : HasDerivAt gelu (deriv gelu 1) 1 :=
    (hasDerivAt_gelu 1).deriv ▸ hasDerivAt_gelu 1
  have htend := hd.tendsto_slope
  have hlt : 1 < deriv gelu 1 := one_lt_deriv_gelu_one
  have hmem : {y : ℝ | 1 < slope gelu 1 y} ∈ nhdsWithin (1 : ℝ) {(1 : ℝ)}ᶜ :=
    htend (Ioi_mem_nhds hlt)
  obtain ⟨y, hy_mem, hy1⟩ := Filter.nonempty_of_mem (Filter.inter_mem hmem self_mem_nhdsWithin)
  have hslope : 1 < (gelu y - gelu 1) / (y - 1) := by
    simpa [slope_def_field] using hy_mem
  have habs_pos : 0 < |y - 1| := abs_pos.mpr (sub_ne_zero.mpr hy1)
  have h1 : 1 < |gelu y - gelu 1| / |y - 1| := by
    rw [← abs_div]
    exact lt_of_lt_of_le hslope (le_abs_self _)
  have h2 : |y - 1| < |gelu y - gelu 1| := (one_lt_div habs_pos).mp h1
  have hdist := hlip.norm_sub_le y 1
  rw [NNReal.coe_one, one_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hdist
  linarith

end GELU

end Real

/-! ### 3. Norm Non-Expansiveness of Componentwise Activations -/

namespace EuclideanSpace

/-- Coordinatewise Leaky ReLU (`0 ≤ α ≤ 1`) is norm non-expansive on `EuclideanSpace`. -/
theorem norm_compMap_leakyRelu_le {n : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖compMap (Real.leakyRelu α) x‖ ≤ ‖x‖ :=
  norm_compMap_le (Real.leakyRelu_zero α) (Real.lipschitzWith_one_leakyRelu hα0 hα1) x

/-- Coordinatewise ELU (`0 ≤ α ≤ 1`) is norm non-expansive on `EuclideanSpace`. -/
theorem norm_compMap_elu_le {n : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖compMap (Real.elu α) x‖ ≤ ‖x‖ :=
  norm_compMap_le (Real.elu_zero α) (Real.lipschitzWith_one_elu hα0 hα1) x

/-- Coordinatewise GELU is norm non-expansive on `EuclideanSpace`, even though `Real.gelu` is not
globally `1`-Lipschitz. -/
theorem norm_compMap_gelu_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖compMap Real.gelu x‖ ≤ ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [compMap_apply, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (Real.abs_gelu_le (x i))

end EuclideanSpace

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.ArrangementOrder
public import PaperLib.Statistics.Dependence.Copula.Sklar
public import PaperLib.Statistics.Dependence.Quadrant.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-!
# Bivariate Dependence Orderings, Holland--Wang Criterion, and Dependence Hierarchy

This module develops planar positive dependence orderings beyond quadrant dependence, the
Holland--Wang mixed partial derivative criterion for total positivity of order 2 (`TP₂`), the
implication chain from `TP₂` densities and CDFs through left-corner-set decreasing (`LCSD`),
left-tail decreasing (`LTD`), and positive regression dependence (`PRD`) down to positive quadrant
dependence (`PQD`), and concrete continuous bivariate FGM exponential witnesses:

1. **Planar Dependence Orderings (`TP₂`, `LCSD`, `LTD`, `PRD`)**: `IsTP2Density` (bridged to
   `TauCeti.IsTP2On`), `IsTP2Cdf`, `IsLeftTailDecreasing`, `IsLeftCornerSetDecreasing`,
   conditional-probability division equivalences, product/swap closure laws, and
   `IsPosRegressionDepKernel`.
2. **Holland--Wang Criterion and Dependence Hierarchy**: `isTP2Density_of_nonneg_mixedDeriv_log`,
   `isTP2Cdf_of_withDensity`, and `TP₂ density → TP₂ CDF → LCSD → LTD → PQD` plus
   `PRD → LTD → PQD`.
3. **Concrete Continuous Witnesses**: Bivariate exponential FGM densities `fgmExpDensity` and
   probability measures `fgmExpMeasure` realizing the `TP₂ → LCSD → LTD → PQD` hierarchy.

## Main declarations

* `ProbabilityTheory.IsTP2Density`, `ProbabilityTheory.IsTP2Cdf`,
  `ProbabilityTheory.IsLeftTailDecreasing`, `ProbabilityTheory.IsLeftCornerSetDecreasing`,
  `ProbabilityTheory.IsPosRegressionDepKernel`: planar dependence orderings and kernels.
* `ProbabilityTheory.isTP2Density_iff_isTP2On`, `ProbabilityTheory.isTP2Cdf_iff_isTP2On`:
  equivalences with `TauCeti.IsTP2On` on `Set.univ × Set.univ`.
* `ProbabilityTheory.isLeftTailDecreasing_iff_div`,
  `ProbabilityTheory.isLeftCornerSetDecreasing_iff_div`: conditional probability ratio
  equivalences.
* `ProbabilityTheory.isTP2Density_of_nonneg_mixedDeriv_log`,
  `ProbabilityTheory.isTP2Cdf_of_withDensity`: Holland--Wang criterion and density-to-CDF theorem.
* `ProbabilityTheory.isLeftCornerSetDecreasing_of_isTP2Cdf`,
  `ProbabilityTheory.isLeftTailDecreasing_of_isLeftCornerSetDecreasing`,
  `ProbabilityTheory.isPosQuadrantDep_of_isLeftTailDecreasing`: planar dependence hierarchy.
* `ProbabilityTheory.isLeftTailDecreasing_of_isPosRegressionDepKernel`,
  `ProbabilityTheory.isPosQuadrantDep_of_isPosRegressionDepKernel`: PRD-to-LTD-to-PQD bridges.
* `ProbabilityTheory.fgmExpDensity`, `ProbabilityTheory.fgmExpMeasure`,
  `ProbabilityTheory.fgmExpMeasure_hierarchy`: concrete `TP₂ → LCSD → LTD → PQD` witnesses.

## References

* Ashok Kumar Pathak, Mohd. Arshad, Qazi J. Azhad, Mukti Khetan, Arvind Pandey, *A Novel
  Bivariate Generalized Weibull Distribution with Properties and Applications*, arXiv:2107.11998
  (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Planar Dependence Orderings: TP₂, LCSD, LTD, and PRD -/

section PlanarOrderings

/-- A bivariate function `f : ℝ × ℝ → ℝ` is **totally positive of order 2** (`TP₂`) if it is
nonnegative everywhere on `ℝ × ℝ` and satisfies `f (x₁, y₂) * f (x₂, y₁) ≤ f (x₁, y₁) * f (x₂, y₂)`
for all `x₁ ≤ x₂` and `y₁ ≤ y₂`, equivalently
`TauCeti.IsTP2On (Function.curry f) Set.univ Set.univ`. -/
def IsTP2Density (f : ℝ × ℝ → ℝ) : Prop :=
  TauCeti.IsTP2On (Function.curry f) Set.univ Set.univ

/-- Equivalence between `ProbabilityTheory.IsTP2Density` and `TauCeti.IsTP2On` on
`Set.univ × Set.univ`. -/
theorem isTP2Density_iff_isTP2On {f : ℝ × ℝ → ℝ} :
    IsTP2Density f ↔ TauCeti.IsTP2On (Function.curry f) Set.univ Set.univ := Iff.rfl

/-- Definitional unfolding of `ProbabilityTheory.IsTP2Density`. -/
theorem isTP2Density_def (f : ℝ × ℝ → ℝ) : IsTP2Density f ↔
    (∀ p : ℝ × ℝ, 0 ≤ f p) ∧
      ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, x₁ ≤ x₂ → y₁ ≤ y₂ →
        f (x₁, y₂) * f (x₂, y₁) ≤ f (x₁, y₁) * f (x₂, y₂) := by
  rw [isTP2Density_iff_isTP2On, TauCeti.isTP2On_iff]
  exact ⟨fun ⟨h0, hdet⟩ ↦ ⟨fun ⟨x, y⟩ ↦ h0 x trivial y trivial,
      fun _ _ _ _ hx hy ↦ hdet trivial trivial hx trivial trivial hy⟩,
    fun ⟨h0, hdet⟩ ↦ ⟨fun x _ y _ ↦ h0 (x, y), fun _ _ _ _ hx _ _ _ _ hy ↦ hdet hx hy⟩⟩

/-- Pointwise nonnegativity and determinant characterization of
`ProbabilityTheory.IsTP2Density`. -/
@[simp, grind =] theorem isTP2Density_iff {f : ℝ × ℝ → ℝ} : IsTP2Density f ↔
    (∀ p : ℝ × ℝ, 0 ≤ f p) ∧
      ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, x₁ ≤ x₂ → y₁ ≤ y₂ →
        f (x₁, y₂) * f (x₂, y₁) ≤ f (x₁, y₁) * f (x₂, y₂) :=
  isTP2Density_def f

/-- Every `TP₂` density is nonnegative everywhere on `ℝ × ℝ`. -/
theorem IsTP2Density.nonneg {f : ℝ × ℝ → ℝ} (hf : IsTP2Density f) (p : ℝ × ℝ) : 0 ≤ f p :=
  (isTP2Density_def f |>.mp hf).1 p

/-- Ordered `2 × 2` determinant inequality for `ProbabilityTheory.IsTP2Density`. -/
theorem IsTP2Density.mul_le_mul {f : ℝ × ℝ → ℝ} (hf : IsTP2Density f) {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    f (x₁, y₂) * f (x₂, y₁) ≤ f (x₁, y₁) * f (x₂, y₂) :=
  (isTP2Density_def f |>.mp hf).2 hx hy

/-- Coordinate swap preserves `ProbabilityTheory.IsTP2Density`. -/
theorem IsTP2Density.swap {f : ℝ × ℝ → ℝ} (hf : IsTP2Density f) :
    IsTP2Density (fun p ↦ f p.swap) :=
  isTP2Density_iff.mpr ⟨fun p ↦ hf.nonneg p.swap,
    fun _ _ _ _ hx hy ↦ by simpa only [Prod.swap_prod_mk, mul_comm] using hf.mul_le_mul hy hx⟩

/-- Coordinate-swap equivalence for `ProbabilityTheory.IsTP2Density`. -/
theorem isTP2Density_swap_iff {f : ℝ × ℝ → ℝ} :
    IsTP2Density (fun p ↦ f p.swap) ↔ IsTP2Density f :=
  ⟨fun h ↦ by simpa only [Prod.swap_swap] using h.swap, IsTP2Density.swap⟩

/-- Every nonnegative separable product `(x, y) ↦ g x * h y` is totally positive of order 2. -/
theorem isTP2Density_mul {g h : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x) (hh : ∀ y, 0 ≤ h y) :
    IsTP2Density (fun p ↦ g p.1 * h p.2) :=
  isTP2Density_iff.mpr ⟨fun p ↦ mul_nonneg (hg p.1) (hh p.2), fun x₁ x₂ y₁ y₂ _ _ ↦ by
    rw [show (g x₁ * h y₂) * (g x₂ * h y₁) = (g x₁ * h y₁) * (g x₂ * h y₂) by ring]⟩

/-- Scaling a `TP₂` density by a nonnegative real constant `c` preserves `IsTP2Density`. -/
theorem IsTP2Density.const_mul {f : ℝ × ℝ → ℝ} (hf : IsTP2Density f) {c : ℝ} (hc : 0 ≤ c) :
    IsTP2Density (fun p ↦ c * f p) :=
  isTP2Density_iff.mpr ⟨fun p ↦ mul_nonneg hc (hf.nonneg p),
    fun _ _ _ _ hx hy ↦ by nlinarith [hf.mul_le_mul hx hy, sq_nonneg c]⟩

/-- A measure `π` on `ℝ × ℝ` has a **totally positive of order 2 cumulative distribution
function** (`TP₂` CDF) if for all `x₁ ≤ x₂` and `y₁ ≤ y₂`,
`jointCdf π x₁ y₂ * jointCdf π x₂ y₁ ≤ jointCdf π x₁ y₁ * jointCdf π x₂ y₂`. -/
def IsTP2Cdf (π : Measure (ℝ × ℝ)) : Prop :=
  ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, x₁ ≤ x₂ → y₁ ≤ y₂ →
    jointCdf π x₁ y₂ * jointCdf π x₂ y₁ ≤ jointCdf π x₁ y₁ * jointCdf π x₂ y₂

/-- Definitional unfolding of `ProbabilityTheory.IsTP2Cdf`. -/
theorem isTP2Cdf_def (π : Measure (ℝ × ℝ)) : IsTP2Cdf π ↔ ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄,
    x₁ ≤ x₂ → y₁ ≤ y₂ →
      jointCdf π x₁ y₂ * jointCdf π x₂ y₁ ≤ jointCdf π x₁ y₁ * jointCdf π x₂ y₂ :=
  Iff.rfl

/-- Pointwise CDF determinant characterization of `ProbabilityTheory.IsTP2Cdf`. -/
@[simp, grind =] theorem isTP2Cdf_iff {π : Measure (ℝ × ℝ)} : IsTP2Cdf π ↔
    ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, x₁ ≤ x₂ → y₁ ≤ y₂ →
      jointCdf π x₁ y₂ * jointCdf π x₂ y₁ ≤ jointCdf π x₁ y₁ * jointCdf π x₂ y₂ :=
  Iff.rfl

/-- Equivalence between `IsTP2Cdf π` and `IsTP2Density` of the uncurried joint CDF. -/
theorem isTP2Cdf_iff_isTP2Density {π : Measure (ℝ × ℝ)} :
    IsTP2Cdf π ↔ IsTP2Density (Function.uncurry (jointCdf π)) :=
  ⟨fun h ↦ isTP2Density_iff.mpr ⟨fun p ↦ jointCdf_nonneg π p.1 p.2, h⟩,
    fun h _ _ _ _ hx hy ↦ h.mul_le_mul hx hy⟩

/-- Equivalence between `IsTP2Cdf π` and `TauCeti.IsTP2On (jointCdf π) Set.univ Set.univ`. -/
theorem isTP2Cdf_iff_isTP2On {π : Measure (ℝ × ℝ)} :
    IsTP2Cdf π ↔ TauCeti.IsTP2On (jointCdf π) Set.univ Set.univ :=
  isTP2Cdf_iff_isTP2Density.trans isTP2Density_iff_isTP2On

private lemma jointCdf_map_swap (π : Measure (ℝ × ℝ)) (x y : ℝ) :
    jointCdf (π.map Prod.swap) x y = jointCdf π y x := by
  rw [jointCdf_def, jointCdf_def,
    map_measureReal_apply measurable_swap (measurableSet_Iic.prod measurableSet_Iic)]
  congr 1; ext ⟨a, b⟩; simp [and_comm]

/-- Pushing a measure with `TP₂` CDF forward along `Prod.swap` preserves `IsTP2Cdf`. -/
theorem IsTP2Cdf.map_swap {π : Measure (ℝ × ℝ)} (h : IsTP2Cdf π) :
    IsTP2Cdf (π.map Prod.swap) :=
  fun _ _ _ _ hx hy ↦ by simp only [jointCdf_map_swap]; simpa only [mul_comm] using h hy hx

/-- Coordinate-swap equivalence for `ProbabilityTheory.IsTP2Cdf`. -/
theorem isTP2Cdf_map_swap_iff {π : Measure (ℝ × ℝ)} :
    IsTP2Cdf (π.map Prod.swap) ↔ IsTP2Cdf π :=
  ⟨fun h ↦ by
    have hs := h.map_swap
    rwa [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id] at hs,
   IsTP2Cdf.map_swap⟩

/-- Every product of two probability measures on `ℝ` has a `TP₂` CDF. -/
theorem isTP2Cdf_prod (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsTP2Cdf (μ.prod ν) :=
  fun _ _ _ _ _ _ ↦ by simp only [jointCdf_prod]; exact le_of_eq (by ring)

/-- A measure `π` on `ℝ × ℝ` is **left-tail decreasing** (`LTD`) if `x ↦ ℙ(Y ≤ y ∣ X ≤ x)` is
nonincreasing, expressed in division-free cross-multiplied form as
`jointCdf π x₂ y * cdf π.fst x₁ ≤ jointCdf π x₁ y * cdf π.fst x₂`. -/
def IsLeftTailDecreasing (π : Measure (ℝ × ℝ)) : Prop :=
  ∀ ⦃x₁ x₂ y : ℝ⦄, x₁ ≤ x₂ →
    jointCdf π x₂ y * cdf π.fst x₁ ≤ jointCdf π x₁ y * cdf π.fst x₂

/-- Definitional unfolding of `ProbabilityTheory.IsLeftTailDecreasing`. -/
theorem isLeftTailDecreasing_def (π : Measure (ℝ × ℝ)) : IsLeftTailDecreasing π ↔
    ∀ ⦃x₁ x₂ y : ℝ⦄, x₁ ≤ x₂ →
      jointCdf π x₂ y * cdf π.fst x₁ ≤ jointCdf π x₁ y * cdf π.fst x₂ :=
  Iff.rfl

/-- Pointwise cross-multiplied characterization of `ProbabilityTheory.IsLeftTailDecreasing`. -/
@[simp, grind =] theorem isLeftTailDecreasing_iff {π : Measure (ℝ × ℝ)} :
    IsLeftTailDecreasing π ↔ ∀ ⦃x₁ x₂ y : ℝ⦄, x₁ ≤ x₂ →
      jointCdf π x₂ y * cdf π.fst x₁ ≤ jointCdf π x₁ y * cdf π.fst x₂ :=
  Iff.rfl

/-- Pointwise division equivalence for left-tail decreasing conditional probabilities when
`x₁ ≤ x₂` and `0 < cdf π.fst x₁`. -/
theorem jointCdf_div_cdf_le_iff (π : Measure (ℝ × ℝ)) {x₁ x₂ y : ℝ} (hx : x₁ ≤ x₂)
    (hpos : 0 < cdf π.fst x₁) :
    jointCdf π x₂ y / cdf π.fst x₂ ≤ jointCdf π x₁ y / cdf π.fst x₁ ↔
      jointCdf π x₂ y * cdf π.fst x₁ ≤ jointCdf π x₁ y * cdf π.fst x₂ :=
  div_le_div_iff₀ (hpos.trans_le (monotone_cdf π.fst hx)) hpos

private lemma jointCdf_eq_zero_of_cdf_fst_eq_zero (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π]
    {x y : ℝ} (hx : cdf π.fst x = 0) : jointCdf π x y = 0 := by
  let ρ : Measure (Unit × ℝ) := (Measure.dirac Unit.unit).prod π.fst
  have hfst : ρ.fst = π.fst Set.univ • Measure.dirac Unit.unit := by
    ext s hs
    rw [Measure.fst_apply hs, ← Set.prod_univ, Measure.prod_prod, smul_apply,
      smul_eq_mul, mul_comm]
  have h := lintegral_condCDF ρ x
  rw [hfst, lintegral_smul_measure, lintegral_dirac,
    show condCDF ρ Unit.unit x = cdf π.fst x from rfl, hx, ENNReal.ofReal_zero, smul_zero,
    show ρ (Set.univ ×ˢ Set.Iic x) = π.fst (Set.Iic x) from by
      rw [Measure.prod_prod, measure_univ, one_mul]] at h
  refine le_antisymm ?_ (jointCdf_nonneg π x y)
  rw [jointCdf_def, measureReal_def]
  have hle : π (Set.Iic x ×ˢ Set.Iic y) ≤ 0 := by
    calc π (Set.Iic x ×ˢ Set.Iic y)
        ≤ π (Set.Iic x ×ˢ Set.univ) := measure_mono (Set.prod_mono_right (Set.subset_univ _))
      _ = π.fst (Set.Iic x) := by rw [Measure.fst_apply measurableSet_Iic, Set.prod_univ]
      _ = 0 := h.symm
  rw [nonpos_iff_eq_zero.mp hle, ENNReal.toReal_zero]

/-- Equivalence between `ProbabilityTheory.IsLeftTailDecreasing` and conditional probability
antitonicity `jointCdf π x₂ y / cdf π.fst x₂ ≤ jointCdf π x₁ y / cdf π.fst x₁` wherever
`0 < cdf π.fst x₁`. -/
theorem isLeftTailDecreasing_iff_div (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π] :
    IsLeftTailDecreasing π ↔ ∀ ⦃x₁ x₂ y : ℝ⦄, x₁ ≤ x₂ → 0 < cdf π.fst x₁ →
      jointCdf π x₂ y / cdf π.fst x₂ ≤ jointCdf π x₁ y / cdf π.fst x₁ := by
  refine ⟨fun h x₁ x₂ y hx hpos ↦ (jointCdf_div_cdf_le_iff π hx hpos).mpr (h hx),
    fun h x₁ x₂ y hx ↦ ?_⟩
  rcases eq_or_lt_of_le (cdf_nonneg π.fst x₁) with h0 | hpos
  · rw [← h0, jointCdf_eq_zero_of_cdf_fst_eq_zero π h0.symm, mul_zero, zero_mul]
  · exact (jointCdf_div_cdf_le_iff π hx hpos).mp (h hx hpos)

/-- Every product of two probability measures on `ℝ` is left-tail decreasing. -/
theorem isLeftTailDecreasing_prod (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : IsLeftTailDecreasing (μ.prod ν) :=
  fun _ _ _ _ ↦ by simp only [jointCdf_prod, Measure.fst_prod]; exact le_of_eq (by ring)

/-- A measure `π` on `ℝ × ℝ` is **left-corner-set decreasing** (`LCSD`) if the conditional
distribution function `(x', y') ↦ ℙ(X ≤ x, Y ≤ y ∣ X ≤ x', Y ≤ y')` is coordinatewise
nonincreasing, expressed in division-free cross-multiplied form. -/
def IsLeftCornerSetDecreasing (π : Measure (ℝ × ℝ)) : Prop :=
  ∀ ⦃x y x₁ x₂ y₁ y₂ : ℝ⦄, x₁ ≤ x₂ → y₁ ≤ y₂ →
    jointCdf π (min x x₂) (min y y₁) * jointCdf π x₁ y₁ ≤
      jointCdf π (min x x₁) (min y y₁) * jointCdf π x₂ y₁ ∧
    jointCdf π (min x x₁) (min y y₂) * jointCdf π x₁ y₁ ≤
      jointCdf π (min x x₁) (min y y₁) * jointCdf π x₁ y₂

/-- Definitional unfolding of `ProbabilityTheory.IsLeftCornerSetDecreasing`. -/
theorem isLeftCornerSetDecreasing_def (π : Measure (ℝ × ℝ)) : IsLeftCornerSetDecreasing π ↔
    ∀ ⦃x y x₁ x₂ y₁ y₂ : ℝ⦄, x₁ ≤ x₂ → y₁ ≤ y₂ →
      jointCdf π (min x x₂) (min y y₁) * jointCdf π x₁ y₁ ≤
        jointCdf π (min x x₁) (min y y₁) * jointCdf π x₂ y₁ ∧
      jointCdf π (min x x₁) (min y y₂) * jointCdf π x₁ y₁ ≤
        jointCdf π (min x x₁) (min y y₁) * jointCdf π x₁ y₂ := Iff.rfl

/-- Pointwise cross-multiplied characterization of
`ProbabilityTheory.IsLeftCornerSetDecreasing`. -/
@[simp, grind =] theorem isLeftCornerSetDecreasing_iff {π : Measure (ℝ × ℝ)} :
    IsLeftCornerSetDecreasing π ↔ ∀ ⦃x y x₁ x₂ y₁ y₂ : ℝ⦄, x₁ ≤ x₂ → y₁ ≤ y₂ →
      jointCdf π (min x x₂) (min y y₁) * jointCdf π x₁ y₁ ≤
        jointCdf π (min x x₁) (min y y₁) * jointCdf π x₂ y₁ ∧
      jointCdf π (min x x₁) (min y y₂) * jointCdf π x₁ y₁ ≤
        jointCdf π (min x x₁) (min y y₁) * jointCdf π x₁ y₂ := Iff.rfl

/-- Axiswise division equivalence for `ProbabilityTheory.IsLeftCornerSetDecreasing`. -/
theorem isLeftCornerSetDecreasing_iff_div_axes (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π] :
    IsLeftCornerSetDecreasing π ↔ ∀ ⦃x y x₁ x₂ y₁ y₂ : ℝ⦄,
      x₁ ≤ x₂ → y₁ ≤ y₂ → 0 < jointCdf π x₁ y₁ →
        jointCdf π (min x x₂) (min y y₁) / jointCdf π x₂ y₁ ≤
          jointCdf π (min x x₁) (min y y₁) / jointCdf π x₁ y₁ ∧
        jointCdf π (min x x₁) (min y y₂) / jointCdf π x₁ y₂ ≤
          jointCdf π (min x x₁) (min y y₁) / jointCdf π x₁ y₁ := by
  refine ⟨fun h x y x₁ x₂ y₁ y₂ hx hy hpos ↦
    ⟨(div_le_div_iff₀ (hpos.trans_le (jointCdf_mono π hx le_rfl)) hpos).mpr (h hx hy).1,
     (div_le_div_iff₀ (hpos.trans_le (jointCdf_mono π le_rfl hy)) hpos).mpr (h hx hy).2⟩,
    fun h x y x₁ x₂ y₁ y₂ hx hy ↦ ?_⟩
  rcases eq_or_lt_of_le (jointCdf_nonneg π x₁ y₁) with h0 | hpos
  · have hmin0 : jointCdf π (min x x₁) (min y y₁) = 0 := le_antisymm
      ((jointCdf_mono π (min_le_right x x₁) (min_le_right y y₁)).trans h0.symm.le)
      (jointCdf_nonneg π _ _)
    rw [← h0, hmin0, mul_zero, zero_mul, mul_zero, zero_mul]; exact ⟨le_rfl, le_rfl⟩
  · exact ⟨(div_le_div_iff₀ (hpos.trans_le (jointCdf_mono π hx le_rfl)) hpos).mp (h hx hy hpos).1,
      (div_le_div_iff₀ (hpos.trans_le (jointCdf_mono π le_rfl hy)) hpos).mp (h hx hy hpos).2⟩

/-- Equivalence between `ProbabilityTheory.IsLeftCornerSetDecreasing` and joint conditional
probability antitonicity
`ℙ(X ≤ x, Y ≤ y ∣ X ≤ x₂, Y ≤ y₂) ≤ ℙ(X ≤ x, Y ≤ y ∣ X ≤ x₁, Y ≤ y₁)`. -/
theorem isLeftCornerSetDecreasing_iff_div (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π] :
    IsLeftCornerSetDecreasing π ↔ ∀ ⦃x y x₁ x₂ y₁ y₂ : ℝ⦄,
      x₁ ≤ x₂ → y₁ ≤ y₂ → 0 < jointCdf π x₁ y₁ →
        jointCdf π (min x x₂) (min y y₂) / jointCdf π x₂ y₂ ≤
          jointCdf π (min x x₁) (min y y₁) / jointCdf π x₁ y₁ := by
  rw [isLeftCornerSetDecreasing_iff_div_axes]
  exact ⟨fun h x y x₁ x₂ y₁ y₂ hx hy hpos ↦
      (h le_rfl hy (hpos.trans_le (jointCdf_mono π hx le_rfl))).2.trans (h hx le_rfl hpos).1,
    fun h x y x₁ x₂ y₁ y₂ hx hy hpos ↦ ⟨h hx le_rfl hpos, h le_rfl hy hpos⟩⟩

/-- Pushing a left-corner-set decreasing measure forward along `Prod.swap` preserves
`IsLeftCornerSetDecreasing`. -/
theorem IsLeftCornerSetDecreasing.map_swap {π : Measure (ℝ × ℝ)}
    (h : IsLeftCornerSetDecreasing π) : IsLeftCornerSetDecreasing (π.map Prod.swap) :=
  fun _ _ _ _ _ _ hx hy ↦ by simp only [jointCdf_map_swap]; exact ⟨(h hy hx).2, (h hy hx).1⟩

/-- Coordinate-swap equivalence for `ProbabilityTheory.IsLeftCornerSetDecreasing`. -/
theorem isLeftCornerSetDecreasing_map_swap_iff {π : Measure (ℝ × ℝ)} :
    IsLeftCornerSetDecreasing (π.map Prod.swap) ↔ IsLeftCornerSetDecreasing π :=
  ⟨fun h ↦ by
    have hs := h.map_swap
    rwa [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id] at hs,
   IsLeftCornerSetDecreasing.map_swap⟩

/-- A conditional survival kernel `sCond : ℝ → ℝ → ℝ` (representing `x ↦ ℙ(Y > y ∣ X = x)`)
exhibits **positive regression dependence** (`PRD`, or stochastic increasingness on `(0, ∞)`) if
`x ↦ sCond x y` is monotone on `Set.Ioi 0` for every `y : ℝ`. -/
def IsPosRegressionDepKernel (sCond : ℝ → ℝ → ℝ) : Prop :=
  ∀ y : ℝ, MonotoneOn (fun x ↦ sCond x y) (Set.Ioi 0)

/-- Definitional unfolding of `ProbabilityTheory.IsPosRegressionDepKernel`. -/
theorem isPosRegressionDepKernel_def (sCond : ℝ → ℝ → ℝ) : IsPosRegressionDepKernel sCond ↔
    ∀ y : ℝ, MonotoneOn (fun x ↦ sCond x y) (Set.Ioi 0) := Iff.rfl

/-- Monotone-kernel characterization of `ProbabilityTheory.IsPosRegressionDepKernel`. -/
@[simp, grind =] theorem isPosRegressionDepKernel_iff {sCond : ℝ → ℝ → ℝ} :
    IsPosRegressionDepKernel sCond ↔ ∀ y : ℝ, MonotoneOn (fun x ↦ sCond x y) (Set.Ioi 0) :=
  Iff.rfl

/-- Pointwise inequality characterization of `ProbabilityTheory.IsPosRegressionDepKernel`. -/
theorem isPosRegressionDepKernel_iff_forall {sCond : ℝ → ℝ → ℝ} : IsPosRegressionDepKernel sCond ↔
    ∀ y : ℝ, ∀ ⦃x₁ : ℝ⦄, 0 < x₁ → ∀ ⦃x₂ : ℝ⦄, 0 < x₂ → x₁ ≤ x₂ → sCond x₁ y ≤ sCond x₂ y :=
  forall_congr' fun _ ↦ Iff.rfl

end PlanarOrderings

/-! ### 2. Holland--Wang Mixed Partial Derivative Criterion and Dependence Hierarchy -/

section HollandWangAndHierarchy

/-- **Holland--Wang mixed partial derivative criterion for `TP₂` densities**: if `f : ℝ × ℝ → ℝ`
vanishes whenever `x ≤ 0 ∨ y ≤ 0`, is strictly positive on `(0, ∞) × (0, ∞)`, and admits a
first partial derivative `g x y = ∂₁ (log f)(x, y)` and a nonnegative mixed partial derivative
`δ x y = ∂₂ g(x, y) ≥ 0` on `(0, ∞) × (0, ∞)`, then `IsTP2Density f` holds on all of `ℝ × ℝ`. -/
theorem isTP2Density_of_nonneg_mixedDeriv_log {f : ℝ × ℝ → ℝ} {g δ : ℝ → ℝ → ℝ}
    (hf0 : ∀ x y, x ≤ 0 ∨ y ≤ 0 → f (x, y) = 0)
    (hfpos : ∀ x y, 0 < x → 0 < y → 0 < f (x, y))
    (hg : ∀ x y, 0 < x → 0 < y → HasDerivAt (fun t ↦ Real.log (f (t, y))) (g x y) x)
    (hδ : ∀ x y, 0 < x → 0 < y → HasDerivAt (fun s ↦ g x s) (δ x y) y)
    (hnonneg : ∀ x y, 0 < x → 0 < y → 0 ≤ δ x y) :
    IsTP2Density f := by
  refine isTP2Density_iff.mpr ⟨fun ⟨x, y⟩ ↦ ?_, fun x₁ x₂ y₁ y₂ hx hy ↦ ?_⟩
  · by_cases hx : 0 < x <;> by_cases hy : 0 < y
    · exact (hfpos x y hx hy).le
    · rw [hf0 x y (Or.inr (not_lt.mp hy))]
    · rw [hf0 x y (Or.inl (not_lt.mp hx))]
    · rw [hf0 x y (Or.inl (not_lt.mp hx))]
  rcases le_or_gt x₁ 0 with hx1 | hx1
  · rw [hf0 x₁ y₂ (Or.inl hx1), hf0 x₁ y₁ (Or.inl hx1), zero_mul, zero_mul]
  rcases le_or_gt y₁ 0 with hy1 | hy1
  · rw [hf0 x₂ y₁ (Or.inr hy1), hf0 x₁ y₁ (Or.inr hy1), mul_zero, zero_mul]
  have hx2 := hx1.trans_le hx; have hy2 := hy1.trans_le hy
  rcases eq_or_lt_of_le hx with rfl | hx_lt; · rw [mul_comm]
  rcases eq_or_lt_of_le hy with rfl | hy_lt; · exact le_rfl
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope
    (fun t ↦ Real.log (f (t, y₂)) - Real.log (f (t, y₁))) (fun t ↦ g t y₂ - g t y₁) hx_lt
    (fun t ht ↦ ((hg t y₂ (hx1.trans_le ht.1) hy2).sub
      (hg t y₁ (hx1.trans_le ht.1) hy1)).continuousAt.continuousWithinAt)
    fun t ht ↦ (hg t y₂ (hx1.trans ht.1) hy2).sub (hg t y₁ (hx1.trans ht.1) hy1)
  obtain ⟨η, hη, hη_eq⟩ := exists_hasDerivAt_eq_slope (g ξ) (δ ξ) hy_lt
    (fun s hs ↦ (hδ ξ s (hx1.trans hξ.1) (hy1.trans_le hs.1)).continuousAt.continuousWithinAt)
    fun s hs ↦ hδ ξ s (hx1.trans hξ.1) (hy1.trans hs.1)
  have hg_nn : 0 ≤ g ξ y₂ - g ξ y₁ := by
    have := hnonneg ξ η (hx1.trans hξ.1) (hy1.trans hη.1)
    rwa [hη_eq, le_div_iff₀ (sub_pos.mpr hy_lt), zero_mul] at this
  have hlog_le : Real.log (f (x₁, y₂) * f (x₂, y₁)) ≤ Real.log (f (x₁, y₁) * f (x₂, y₂)) := by
    rw [hξ_eq, le_div_iff₀ (sub_pos.mpr hx_lt), zero_mul] at hg_nn
    rw [Real.log_mul (hfpos x₁ y₂ hx1 hy2).ne' (hfpos x₂ y₁ hx2 hy1).ne',
      Real.log_mul (hfpos x₁ y₁ hx1 hy1).ne' (hfpos x₂ y₂ hx2 hy2).ne']; linarith
  have hexp_le := Real.exp_le_exp.mpr hlog_le
  rwa [Real.exp_log (mul_pos (hfpos x₁ y₂ hx1 hy2) (hfpos x₂ y₁ hx2 hy1)),
    Real.exp_log (mul_pos (hfpos x₁ y₁ hx1 hy1) (hfpos x₂ y₂ hx2 hy2))] at hexp_le

private def swapSndRightEquiv : (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) where
  toFun z := ((z.1.1, z.2.2), (z.2.1, z.1.2))
  invFun z := ((z.1.1, z.2.2), (z.2.1, z.1.2))
  left_inv z := by ext <;> rfl
  right_inv z := by ext <;> rfl
  measurable_toFun :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)).prodMk
      ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst))
  measurable_invFun :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)).prodMk
      ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst))

private lemma measurePreserving_swap_snd_right :
    MeasurePreserving swapSndRightEquiv
      ((volume.prod volume).prod (volume.prod volume))
      ((volume.prod volume).prod (volume.prod volume)) := by
  let μ : Measure ℝ := volume
  have hm1 := measurePreserving_prodAssoc μ μ (μ.prod μ)
  have hm2 := (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc μ μ μ).symm
  have hm3 := (MeasurePreserving.id μ).prod
    (Measure.measurePreserving_swap (μ := μ.prod μ) (ν := μ))
  have hm4 := (MeasurePreserving.id μ).prod
    ((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := μ) (ν := μ)))
  have hm5 := (measurePreserving_prodAssoc μ μ (μ.prod μ)).symm
  refine ⟨swapSndRightEquiv.measurable, ?_⟩
  have hf : (⇑swapSndRightEquiv : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ)) =
      (MeasurableEquiv.prodAssoc.symm) ∘ (Prod.map id (Prod.map id Prod.swap)) ∘
        (Prod.map id Prod.swap) ∘ (Prod.map id (MeasurableEquiv.prodAssoc.symm)) ∘
        MeasurableEquiv.prodAssoc := by
    ext ⟨⟨a, b⟩, ⟨c, d⟩⟩ <;> rfl
  rw [hf, ← Measure.map_map hm5.measurable (hm4.measurable.comp (hm3.measurable.comp
    (hm2.measurable.comp hm1.measurable))), ← Measure.map_map hm4.measurable
    (hm3.measurable.comp (hm2.measurable.comp hm1.measurable)), ← Measure.map_map
    hm3.measurable (hm2.measurable.comp hm1.measurable), ← Measure.map_map hm2.measurable
    hm1.measurable, hm1.map_eq, hm2.map_eq, hm3.map_eq, hm4.map_eq, hm5.map_eq]

/-- **Planar `TP₂` density-to-CDF theorem**: if `π` has integrable `TP₂` density `f` with respect
to planar Lebesgue measure `volume.prod volume`, then `IsTP2Cdf π`. -/
theorem isTP2Cdf_of_withDensity {π : Measure (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hπ : π = (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (f p)))
    (hf_int : Integrable f (volume.prod volume)) (hf_tp2 : IsTP2Density f) :
    IsTP2Cdf π := by
  intro x₁ x₂ y₁ y₂ hx hy
  have hf_nn : ∀ p, 0 ≤ f p := hf_tp2.nonneg
  let μ : Measure (ℝ × ℝ) := volume.prod volume
  have hrect (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B) :
      π.real (A ×ˢ B) = ∫ p in A ×ˢ B, f p ∂μ := by
    rw [measureReal_def, hπ, withDensity_apply _ (hA.prod hB),
      ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (ae_of_all _ hf_nn),
      ENNReal.toReal_ofReal (setIntegral_nonneg (hA.prod hB) fun p _ ↦ hf_nn p)]
  have hsplitR (A B C : Set ℝ) (hA : MeasurableSet A) (hC : MeasurableSet C) (hd : Disjoint B C) :
      (∫ p in A ×ˢ (B ∪ C), f p ∂μ) = (∫ p in A ×ˢ B, f p ∂μ) + ∫ p in A ×ˢ C, f p ∂μ := by
    rw [Set.prod_union]
    exact setIntegral_union (Set.disjoint_prod.mpr (Or.inr hd)) (hA.prod hC)
      hf_int.integrableOn hf_int.integrableOn
  have hsplitL (A B C : Set ℝ) (hB : MeasurableSet B) (hC : MeasurableSet C) (hd : Disjoint A B) :
      (∫ p in (A ∪ B) ×ˢ C, f p ∂μ) = (∫ p in A ×ˢ C, f p ∂μ) + ∫ p in B ×ˢ C, f p ∂μ := by
    rw [Set.union_prod]
    exact setIntegral_union (Set.disjoint_prod.mpr (Or.inl hd)) (hB.prod hC)
      hf_int.integrableOn hf_int.integrableOn
  let A₁ := Set.Iic x₁; let Ad := Set.Ioc x₁ x₂; let B₁ := Set.Iic y₁; let Bd := Set.Ioc y₁ y₂
  have h11m : MeasurableSet (A₁ ×ˢ B₁) := measurableSet_Iic.prod measurableSet_Iic
  have h12m : MeasurableSet (A₁ ×ˢ Bd) := measurableSet_Iic.prod measurableSet_Ioc
  have h21m : MeasurableSet (Ad ×ˢ B₁) := measurableSet_Ioc.prod measurableSet_Iic
  have h22m : MeasurableSet (Ad ×ˢ Bd) := measurableSet_Ioc.prod measurableSet_Ioc
  have hd : ∀ a b : ℝ, Disjoint (Set.Iic a) (Set.Ioc a b) :=
    fun _ _ ↦ disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1
  have h12 : jointCdf π x₁ y₂ = (∫ p in A₁ ×ˢ B₁, f p ∂μ) + ∫ p in A₁ ×ˢ Bd, f p ∂μ := by
    rw [jointCdf_def, hrect A₁ _ measurableSet_Iic measurableSet_Iic, ← Iic_union_Ioc_eq_Iic hy]
    exact hsplitR A₁ B₁ Bd measurableSet_Iic measurableSet_Ioc (hd y₁ y₂)
  have h21 : jointCdf π x₂ y₁ = (∫ p in A₁ ×ˢ B₁, f p ∂μ) + ∫ p in Ad ×ˢ B₁, f p ∂μ := by
    rw [jointCdf_def, hrect _ B₁ measurableSet_Iic measurableSet_Iic, ← Iic_union_Ioc_eq_Iic hx]
    exact hsplitL A₁ Ad B₁ measurableSet_Ioc measurableSet_Iic (hd x₁ x₂)
  have h22 : jointCdf π x₂ y₂ = (∫ p in A₁ ×ˢ B₁, f p ∂μ) + (∫ p in A₁ ×ˢ Bd, f p ∂μ) +
      (∫ p in Ad ×ˢ B₁, f p ∂μ) + ∫ p in Ad ×ˢ Bd, f p ∂μ := by
    rw [jointCdf_def, hrect _ _ measurableSet_Iic measurableSet_Iic, ← Iic_union_Ioc_eq_Iic hx,
      hsplitL A₁ Ad _ measurableSet_Ioc measurableSet_Iic (hd x₁ x₂), ← Iic_union_Ioc_eq_Iic hy,
      hsplitR A₁ B₁ Bd measurableSet_Iic measurableSet_Ioc (hd y₁ y₂),
      hsplitR Ad B₁ Bd measurableSet_Ioc measurableSet_Ioc (hd y₁ y₂)]; ring
  have hcross : (∫ p in A₁ ×ˢ Bd, f p ∂μ) * (∫ q in Ad ×ˢ B₁, f q ∂μ) ≤
      (∫ p in A₁ ×ˢ B₁, f p ∂μ) * (∫ q in Ad ×ˢ Bd, f q ∂μ) := by
    let G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
      fun z ↦ (A₁ ×ˢ B₁).indicator f z.1 * (Ad ×ˢ Bd).indicator f z.2
    have hG_int : Integrable G (μ.prod μ) :=
      (hf_int.indicator h11m).mul_prod (hf_int.indicator h22m)
    have hG_comp : Integrable (fun z ↦ G (swapSndRightEquiv z)) (μ.prod μ) :=
      (measurePreserving_swap_snd_right.integrable_comp_emb
        swapSndRightEquiv.measurableEmbedding).mpr hG_int
    rw [← integral_indicator h12m, ← integral_indicator h21m,
      ← integral_indicator h11m, ← integral_indicator h22m,
      ← integral_prod_mul, ← integral_prod_mul,
      ← measurePreserving_swap_snd_right.integral_comp' (g := G)]
    refine integral_mono ((hf_int.indicator h12m).mul_prod (hf_int.indicator h21m)) hG_comp
      fun ⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩ ↦ ?_
    dsimp only [G, swapSndRightEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    by_cases hmem : (p₁, p₂) ∈ A₁ ×ˢ Bd ∧ (q₁, q₂) ∈ Ad ×ˢ B₁
    · rcases hmem with ⟨⟨hp1, hp2⟩, ⟨hq1, hq2⟩⟩
      rw [indicator_of_mem (mk_mem_prod hp1 hp2), indicator_of_mem (mk_mem_prod hq1 hq2),
        indicator_of_mem (mk_mem_prod hp1 hq2), indicator_of_mem (mk_mem_prod hq1 hp2)]
      exact hf_tp2.mul_le_mul (le_of_lt (lt_of_le_of_lt hp1 hq1.1))
        (le_of_lt (lt_of_le_of_lt hq2 hp2.1))
    · have hleft :
          (A₁ ×ˢ Bd).indicator f (p₁, p₂) * (Ad ×ˢ B₁).indicator f (q₁, q₂) = 0 := by
        rcases not_and_or.mp hmem with h | h
        · rw [indicator_of_notMem h, zero_mul]
        · rw [indicator_of_notMem h, mul_zero]
      rw [hleft]
      exact mul_nonneg (indicator_nonneg (fun z _ ↦ hf_nn z) _)
        (indicator_nonneg (fun z _ ↦ hf_nn z) _)
  rw [h12, h21, h22, jointCdf_def, hrect A₁ B₁ measurableSet_Iic measurableSet_Iic]; linarith

/-- For any finite measure `π` on `ℝ × ℝ`, `IsTP2Cdf π` implies `IsLeftCornerSetDecreasing π`. -/
theorem isLeftCornerSetDecreasing_of_isTP2Cdf {π : Measure (ℝ × ℝ)} [IsFiniteMeasure π]
    (h : IsTP2Cdf π) : IsLeftCornerSetDecreasing π := by
  intro x y x₁ x₂ y₁ y₂ hx hy; refine ⟨?_, ?_⟩
  · rcases le_or_gt x x₁ with hxx₁ | hx₁x
    · rw [min_eq_left (hxx₁.trans hx), min_eq_left hxx₁]
      exact mul_le_mul_of_nonneg_left (jointCdf_mono π hx le_rfl) (jointCdf_nonneg π _ _)
    · rw [min_eq_right hx₁x.le, mul_comm (jointCdf π (min x x₂) _)]
      exact (h (le_min hx₁x.le hx) (min_le_right y y₁)).trans
        (mul_le_mul_of_nonneg_left (jointCdf_mono π (min_le_right x x₂) le_rfl)
          (jointCdf_nonneg π _ _))
  · rcases le_or_gt y y₁ with hyy₁ | hy₁y
    · rw [min_eq_left (hyy₁.trans hy), min_eq_left hyy₁]
      exact mul_le_mul_of_nonneg_left (jointCdf_mono π le_rfl hy) (jointCdf_nonneg π _ _)
    · rw [min_eq_right hy₁y.le]
      exact (h (min_le_right x x₁) (le_min hy₁y.le hy)).trans
        (mul_le_mul_of_nonneg_left (jointCdf_mono π le_rfl (min_le_right y y₂))
          (jointCdf_nonneg π _ _))

private lemma tendsto_atTop_of_monotone_nat {g : ℝ → ℝ} (hg : Monotone g) {L : ℝ}
    (hnat : Tendsto (fun n : ℕ ↦ g n) atTop (𝓝 L)) : Tendsto g atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hnat ⊢
  intro ε hε; obtain ⟨N, hN⟩ := hnat ε hε
  refine ⟨N, fun y hy ↦ ?_⟩
  obtain ⟨M, hM⟩ := exists_nat_ge y
  rw [Real.dist_eq, abs_lt]
  have h1 := (abs_lt.mp (hN N le_rfl)).1
  have h2 := (abs_lt.mp (hN (max N M) (le_max_left N M))).2
  have hlo : g N ≤ g y := hg hy
  have hhi : g y ≤ g ((max N M : ℕ) : ℝ) := hg (hM.trans (Nat.cast_le.mpr (le_max_right N M)))
  exact ⟨by linarith, by linarith⟩

/-- Right-infinite marginal limit of `jointCdf`: as `y → +∞`, `jointCdf π x y → cdf π.fst x`. -/
theorem tendsto_jointCdf_atTop_right (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π] (x : ℝ) :
    Tendsto (fun y ↦ jointCdf π x y) atTop (𝓝 (cdf π.fst x)) := by
  refine tendsto_atTop_of_monotone_nat (fun _ _ hy ↦ jointCdf_mono π le_rfl hy) ?_
  let S : ℕ → Set (ℝ × ℝ) := fun n ↦ Set.Iic x ×ˢ Set.Iic (n : ℝ)
  have hS_union : (⋃ n : ℕ, S n) = Set.Iic x ×ˢ Set.univ := by
    ext ⟨a, b⟩; simp only [mem_iUnion, S, mem_prod, mem_Iic, mem_univ, and_true]
    exact ⟨fun ⟨_, ha, _⟩ ↦ ha, fun ha ↦ (exists_nat_ge b).imp fun n hn ↦ ⟨ha, hn⟩⟩
  have hS_mono : Monotone S := fun _ _ hmn ↦
    Set.prod_mono Subset.rfl (Iic_subset_Iic.mpr (Nat.cast_le.mpr hmn))
  have hmeas_lim := tendsto_measure_iUnion_atTop (μ := π) hS_mono
  rw [hS_union] at hmeas_lim
  have hreal_lim := (ENNReal.tendsto_toReal (measure_ne_top π _)).comp hmeas_lim
  have hlim_val : (π (Set.Iic x ×ˢ Set.univ)).toReal = cdf π.fst x := by
    rw [Set.prod_univ, ← Measure.fst_apply measurableSet_Iic, ← measureReal_def,
      ← cdf_eq_real π.fst x]
  rw [hlim_val] at hreal_lim
  refine hreal_lim.congr fun n ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, ← measureReal_def, ← jointCdf_def]

/-- Left-infinite marginal limit of `jointCdf`: as `x → +∞`, `jointCdf π x y → cdf π.snd y`. -/
theorem tendsto_jointCdf_atTop_left (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π] (y : ℝ) :
    Tendsto (fun x ↦ jointCdf π x y) atTop (𝓝 (cdf π.snd y)) := by
  have hlim := tendsto_jointCdf_atTop_right (π.map Prod.swap) y
  rw [show (π.map Prod.swap).fst = π.snd from by
    rw [Measure.fst, Measure.snd, Measure.map_map measurable_fst measurable_swap]; rfl] at hlim
  simpa only [jointCdf_map_swap] using hlim

/-- For any probability measure `π` on `ℝ × ℝ`, `IsLeftCornerSetDecreasing π` implies
`IsLeftTailDecreasing π`. -/
theorem isLeftTailDecreasing_of_isLeftCornerSetDecreasing {π : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π] (h : IsLeftCornerSetDecreasing π) : IsLeftTailDecreasing π := by
  intro x₁ x₂ y hx
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (tendsto_jointCdf_atTop_right π x₁))
    (tendsto_const_nhds.mul (tendsto_jointCdf_atTop_right π x₂)) ?_
  filter_upwards [eventually_ge_atTop y] with y₁ hy₁
  have h1 := (h (x := x₂) (y := y) (x₁ := x₁) (x₂ := x₂) (y₁ := y₁) (y₂ := y₁) hx le_rfl).1
  rwa [min_self, min_eq_right hx, min_eq_left hy₁] at h1

/-- For any probability measure `π` on `ℝ × ℝ`, `IsLeftTailDecreasing π` implies
`IsPosQuadrantDep π`. -/
theorem isPosQuadrantDep_of_isLeftTailDecreasing {π : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π] (h : IsLeftTailDecreasing π) : IsPosQuadrantDep π := by
  rw [isPosQuadrantDep_iff]; intro x y
  have hlim := le_of_tendsto_of_tendsto ((tendsto_jointCdf_atTop_left π y).mul tendsto_const_nhds)
    (tendsto_const_nhds.mul (tendsto_cdf_atTop π.fst))
    (eventually_ge_atTop x |>.mono fun x₂ hx₂ ↦ h hx₂)
  rw [mul_comm, mul_one] at hlim; exact hlim

/-- Combined corollary: a measure on `ℝ × ℝ` with integrable `TP₂` density satisfies
`IsLeftCornerSetDecreasing`. -/
theorem isLeftCornerSetDecreasing_of_withDensity {π : Measure (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hπ : π = (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (f p)))
    (hf_int : Integrable f (volume.prod volume)) (hf_tp2 : IsTP2Density f) :
    IsLeftCornerSetDecreasing π := by
  have : IsFiniteMeasure π := ⟨by
    rw [hπ, withDensity_apply _ MeasurableSet.univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (ae_of_all _ hf_tp2.nonneg)]
    exact ENNReal.ofReal_lt_top⟩
  exact isLeftCornerSetDecreasing_of_isTP2Cdf (isTP2Cdf_of_withDensity hπ hf_int hf_tp2)

/-- Combined corollary: a probability measure on `ℝ × ℝ` with integrable `TP₂` density satisfies
`IsLeftTailDecreasing`. -/
theorem isLeftTailDecreasing_of_withDensity {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]
    {f : ℝ × ℝ → ℝ} (hπ : π = (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (f p)))
    (hf_int : Integrable f (volume.prod volume)) (hf_tp2 : IsTP2Density f) :
    IsLeftTailDecreasing π :=
  isLeftTailDecreasing_of_isLeftCornerSetDecreasing
    (isLeftCornerSetDecreasing_of_withDensity hπ hf_int hf_tp2)

/-- Combined corollary: a probability measure on `ℝ × ℝ` with integrable `TP₂` density satisfies
`IsPosQuadrantDep`. -/
theorem isPosQuadrantDep_of_withDensity {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]
    {f : ℝ × ℝ → ℝ} (hπ : π = (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (f p)))
    (hf_int : Integrable f (volume.prod volume)) (hf_tp2 : IsTP2Density f) :
    IsPosQuadrantDep π :=
  isPosQuadrantDep_of_isLeftTailDecreasing
    (isLeftTailDecreasing_of_withDensity hπ hf_int hf_tp2)

/-- **Positive regression dependence implies left-tail decreasing**: if a probability measure `π` on
`ℝ × ℝ` supported on `(0, ∞) × ℝ` has nonnegative marginal density `fX` and conditional survival
kernel `sCond` satisfying `IsPosRegressionDepKernel sCond`, then `IsLeftTailDecreasing π`. -/
theorem isLeftTailDecreasing_of_isPosRegressionDepKernel {π : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π] {fX : ℝ → ℝ} {sCond : ℝ → ℝ → ℝ}
    (hfX_nn : ∀ x, 0 ≤ fX x) (hfX_int : Integrable fX volume)
    (hs_prd : IsPosRegressionDepKernel sCond)
    (hs_int : ∀ y, Integrable (fun x ↦ fX x * sCond x y) volume)
    (hnonpos : ∀ x ≤ 0, cdf π.fst x = 0)
    (hcdf : ∀ x, 0 < x → cdf π.fst x = ∫ t in Set.Ioc 0 x, fX t)
    (hsurv : ∀ x y, 0 < x →
      cdf π.fst x - jointCdf π x y = ∫ t in Set.Ioc 0 x, fX t * sCond t y) :
    IsLeftTailDecreasing π := by
  intro x₁ x₂ y hx
  rcases le_or_gt x₁ 0 with hx1 | hx1
  · rw [hnonpos x₁ hx1, jointCdf_eq_zero_of_cdf_fst_eq_zero π (y := y) (hnonpos x₁ hx1),
      mul_zero, zero_mul]
  have hx2 := hx1.trans_le hx
  have hdisj : Disjoint (Set.Ioc 0 x₁) (Set.Ioc x₁ x₂) :=
    disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1.2
  have hI₁ : (∫ t in Set.Ioc x₁ x₂, fX t) = cdf π.fst x₂ - cdf π.fst x₁ := by
    have h := setIntegral_union hdisj measurableSet_Ioc hfX_int.integrableOn hfX_int.integrableOn
    rw [Ioc_union_Ioc_eq_Ioc hx1.le hx, ← hcdf x₂ hx2, ← hcdf x₁ hx1] at h; linarith
  have hI₂ : (∫ t in Set.Ioc x₁ x₂, fX t * sCond t y) =
      (cdf π.fst x₂ - jointCdf π x₂ y) - (cdf π.fst x₁ - jointCdf π x₁ y) := by
    have h := setIntegral_union hdisj measurableSet_Ioc
      (hs_int y).integrableOn (hs_int y).integrableOn
    rw [Ioc_union_Ioc_eq_Ioc hx1.le hx, ← hsurv x₂ y hx2, ← hsurv x₁ y hx1] at h; linarith
  have hcheb : (∫ t in Set.Ioc 0 x₁, fX t * sCond t y) * (∫ r in Set.Ioc x₁ x₂, fX r) ≤
      (∫ t in Set.Ioc 0 x₁, fX t) * (∫ r in Set.Ioc x₁ x₂, fX r * sCond r y) := by
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
      ← integral_prod_mul, ← integral_prod_mul]
    refine integral_mono (((hs_int y).indicator measurableSet_Ioc).mul_prod
      (hfX_int.indicator measurableSet_Ioc)) ((hfX_int.indicator measurableSet_Ioc).mul_prod
      ((hs_int y).indicator measurableSet_Ioc)) fun ⟨t, r⟩ ↦ ?_
    by_cases ht : t ∈ Set.Ioc 0 x₁
    · by_cases hr : r ∈ Set.Ioc x₁ x₂
      · simp only [indicator_of_mem ht, indicator_of_mem hr]
        have hle := hs_prd y ht.1 (hx1.trans hr.1) (ht.2.trans hr.1.le)
        nlinarith [mul_nonneg (hfX_nn t) (hfX_nn r)]
      · simp [hr]
    · simp [ht]
  rw [← hcdf x₁ hx1, ← hsurv x₁ y hx1, hI₁, hI₂] at hcheb; linarith

/-- Positive regression dependence on `(0, ∞)` implies positive quadrant dependence. -/
theorem isPosQuadrantDep_of_isPosRegressionDepKernel {π : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π] {fX : ℝ → ℝ} {sCond : ℝ → ℝ → ℝ}
    (hfX_nn : ∀ x, 0 ≤ fX x) (hfX_int : Integrable fX volume)
    (hs_prd : IsPosRegressionDepKernel sCond)
    (hs_int : ∀ y, Integrable (fun x ↦ fX x * sCond x y) volume)
    (hnonpos : ∀ x ≤ 0, cdf π.fst x = 0)
    (hcdf : ∀ x, 0 < x → cdf π.fst x = ∫ t in Set.Ioc 0 x, fX t)
    (hsurv : ∀ x y, 0 < x →
      cdf π.fst x - jointCdf π x y = ∫ t in Set.Ioc 0 x, fX t * sCond t y) :
    IsPosQuadrantDep π :=
  isPosQuadrantDep_of_isLeftTailDecreasing
    (isLeftTailDecreasing_of_isPosRegressionDepKernel hfX_nn hfX_int hs_prd hs_int hnonpos hcdf
      hsurv)

end HollandWangAndHierarchy

/-! ### 3. Concrete Continuous Witnesses -/

section ConcreteWitnesses

/-- The bivariate Farlie--Gumbel--Morgenstern exponential density on `ℝ × ℝ`:
`f_θ(x, y) = (1 + θ (1 - 2 e^{-x})(1 - 2 e^{-y})) e^{-x - y}` for `x > 0, y > 0`, and `0`
otherwise. -/
def fgmExpDensity (θ : ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 < p.1 ∧ 0 < p.2 then
    (1 + θ * (1 - 2 * Real.exp (-p.1)) * (1 - 2 * Real.exp (-p.2))) * Real.exp (-p.1 - p.2)
  else 0

/-- Definitional unfolding of `ProbabilityTheory.fgmExpDensity`. -/
theorem fgmExpDensity_def (θ : ℝ) (p : ℝ × ℝ) : fgmExpDensity θ p =
    if 0 < p.1 ∧ 0 < p.2 then
      (1 + θ * (1 - 2 * Real.exp (-p.1)) * (1 - 2 * Real.exp (-p.2))) * Real.exp (-p.1 - p.2)
    else 0 := (rfl)

private lemma abs_one_sub_two_exp_neg_le_one {x : ℝ} (hx : 0 < x) :
    |1 - 2 * Real.exp (-x)| ≤ 1 :=
  abs_le.mpr
    ⟨by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.le)], by linarith [Real.exp_pos (-x)]⟩

/-- Nonnegativity of `fgmExpDensity θ` for `θ ∈ Set.Icc (-1) 1`. -/
theorem fgmExpDensity_nonneg {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (p : ℝ × ℝ) :
    0 ≤ fgmExpDensity θ p := by
  rw [fgmExpDensity_def]; split_ifs with hp
  · have habs : |θ * (1 - 2 * Real.exp (-p.1)) * (1 - 2 * Real.exp (-p.2))| ≤ 1 := by
      rw [abs_mul, abs_mul]
      calc |θ| * |1 - 2 * Real.exp (-p.1)| * |1 - 2 * Real.exp (-p.2)|
          ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul (abs_le.mpr hθ)
            (abs_one_sub_two_exp_neg_le_one hp.1) (abs_nonneg _) zero_le_one)
            (abs_one_sub_two_exp_neg_le_one hp.2) (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    exact mul_nonneg (by linarith [(abs_le.mp habs).1]) (Real.exp_pos _).le
  · exact le_rfl

/-- Strict positivity of `fgmExpDensity θ` on `(0, ∞) × (0, ∞)` for `θ ∈ Set.Ioo (-1) 1`. -/
theorem fgmExpDensity_pos {θ : ℝ} (hθ : θ ∈ Set.Ioo (-1 : ℝ) 1) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) : 0 < fgmExpDensity θ (x, y) := by
  rw [fgmExpDensity_def, ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn ⟨hx, hy⟩))]
  have habs : |θ * (1 - 2 * Real.exp (-x)) * (1 - 2 * Real.exp (-y))| < 1 := by
    rw [abs_mul, abs_mul]
    calc |θ| * |1 - 2 * Real.exp (-x)| * |1 - 2 * Real.exp (-y)|
        ≤ |θ| * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left (abs_one_sub_two_exp_neg_le_one hx)
          (abs_nonneg _)) (abs_one_sub_two_exp_neg_le_one hy) (abs_nonneg _) (by positivity)
      _ < 1 := by simpa using abs_lt.mpr hθ
  exact mul_pos (by linarith [(abs_lt.mp habs).1]) (Real.exp_pos _)

/-- **Holland--Wang mixed-derivative witness**: for `0 ≤ θ < 1`, `fgmExpDensity θ` satisfies
`IsTP2Density` via `isTP2Density_of_nonneg_mixedDeriv_log`. -/
theorem isTP2Density_fgmExpDensity {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    IsTP2Density (fgmExpDensity θ) := by
  let g : ℝ → ℝ → ℝ := fun x y ↦ -1 + (2 * θ * Real.exp (-x) * (1 - 2 * Real.exp (-y))) /
    (1 + θ * (1 - 2 * Real.exp (-x)) * (1 - 2 * Real.exp (-y)))
  let δ : ℝ → ℝ → ℝ := fun x y ↦ (4 * θ * Real.exp (-x - y)) /
    (1 + θ * (1 - 2 * Real.exp (-x)) * (1 - 2 * Real.exp (-y))) ^ 2
  have hfactor_pos : ∀ x y : ℝ, 0 < x → 0 < y →
      0 < 1 + θ * (1 - 2 * Real.exp (-x)) * (1 - 2 * Real.exp (-y)) := fun x y hx hy ↦ by
    have habs : |θ * (1 - 2 * Real.exp (-x)) * (1 - 2 * Real.exp (-y))| ≤ θ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hθ0]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (abs_one_sub_two_exp_neg_le_one hx) hθ0)
        (abs_one_sub_two_exp_neg_le_one hy) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    linarith [(abs_le.mp habs).1]
  refine isTP2Density_of_nonneg_mixedDeriv_log (f := fgmExpDensity θ) (g := g) (δ := δ)
    (fun x y hxy ↦ by
      rw [fgmExpDensity_def, ite_eq_right_iff.mpr fun ⟨hx, hy⟩ ↦ by
        rcases hxy with h | h <;> linarith])
    (fun x y hx hy ↦ fgmExpDensity_pos ⟨by linarith, hθ1⟩ hx hy) (fun x y hx hy ↦ ?_)
    (fun x y hx hy ↦ ?_) (fun x y _ _ ↦ div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hθ0)
      (Real.exp_pos _).le) (sq_nonneg _))
  · have hev : (fun t ↦ Real.log (fgmExpDensity θ (t, y))) =ᶠ[𝓝 x] fun t ↦
        Real.log (1 + θ * (1 - 2 * Real.exp (-t)) * (1 - 2 * Real.exp (-y))) + (-t - y) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      rw [fgmExpDensity_def, ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn ⟨ht, hy⟩)),
        Real.log_mul (hfactor_pos t y ht hy).ne' (Real.exp_pos _).ne', Real.log_exp]
    have h1t : HasDerivAt (fun t ↦ 1 - 2 * Real.exp (-t)) (2 * Real.exp (-x)) x := by
      simpa using (hasDerivAt_const x 1).fun_sub ((hasDerivAt_neg' x).exp.const_mul 2)
    have hden : HasDerivAt
        (fun t ↦ 1 + θ * (1 - 2 * Real.exp (-t)) * (1 - 2 * Real.exp (-y)))
        (2 * θ * Real.exp (-x) * (1 - 2 * Real.exp (-y))) x := by
      refine ((hasDerivAt_const x 1).fun_add
        ((h1t.const_mul θ).mul_const (1 - 2 * Real.exp (-y)))).congr_deriv ?_
      ring
    have hlog := (hden.log (hfactor_pos x y hx hy).ne').fun_add ((hasDerivAt_neg' x).sub_const y)
    refine (hlog.congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [g]; ring
  · have h1s : HasDerivAt (fun s ↦ 1 - 2 * Real.exp (-s)) (2 * Real.exp (-y)) y := by
      simpa using (hasDerivAt_const y 1).fun_sub ((hasDerivAt_neg' y).exp.const_mul 2)
    have hnum : HasDerivAt (fun s ↦ 2 * θ * Real.exp (-x) * (1 - 2 * Real.exp (-s)))
        (4 * θ * Real.exp (-x - y)) y := by
      refine (h1s.const_mul (2 * θ * Real.exp (-x))).congr_deriv ?_
      rw [show -x - y = -x + -y by ring, Real.exp_add]; ring
    have hden : HasDerivAt
        (fun s ↦ 1 + θ * (1 - 2 * Real.exp (-x)) * (1 - 2 * Real.exp (-s)))
        (2 * θ * (1 - 2 * Real.exp (-x)) * Real.exp (-y)) y := by
      refine ((hasDerivAt_const y 1).fun_add
        (h1s.const_mul (θ * (1 - 2 * Real.exp (-x))))).congr_deriv ?_
      ring
    have hq := (hasDerivAt_const y (-1 : ℝ)).fun_add
      (hnum.fun_div hden (hfactor_pos x y hx hy).ne')
    refine hq.congr_deriv ?_
    dsimp only [δ]; rw [show -x - y = -x + -y by ring, Real.exp_add]; ring

private noncomputable def expProdTerm (a b : ℝ) (p : ℝ × ℝ) : ℝ :=
  (Set.Ioi (0 : ℝ)).indicator (fun x ↦ Real.exp (-a * x)) p.1 *
    (Set.Ioi (0 : ℝ)).indicator (fun y ↦ Real.exp (-b * y)) p.2

private lemma integrable_expProdTerm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (expProdTerm a b) (volume.prod volume) :=
  ((integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_exp_mul_Ioi
    (neg_lt_zero.mpr ha) 0)).mul_prod ((integrable_indicator_iff measurableSet_Ioi).mpr
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0))

private lemma integral_const_expProdTerm (c a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫ p : ℝ × ℝ, c * expProdTerm a b p ∂(volume.prod volume)) = c * (a⁻¹ * b⁻¹) := by
  rw [integral_const_mul, show expProdTerm a b = fun p : ℝ × ℝ ↦ (Set.Ioi (0 : ℝ)).indicator
      (fun x ↦ Real.exp (-a * x)) p.1 * (Set.Ioi (0 : ℝ)).indicator
      (fun y ↦ Real.exp (-b * y)) p.2 from rfl, integral_prod_mul, integral_indicator
    measurableSet_Ioi, integral_indicator measurableSet_Ioi,
    integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 0, integral_exp_mul_Ioi (neg_lt_zero.mpr hb) 0]; simp

private lemma fgmExpDensity_eq_indicators (θ : ℝ) : fgmExpDensity θ = fun p : ℝ × ℝ ↦
    ((1 + θ) * expProdTerm 1 1 p - (2 * θ) * expProdTerm 2 1 p - (2 * θ) * expProdTerm 1 2 p) +
      (4 * θ) * expProdTerm 2 2 p := by
  ext ⟨x, y⟩; rw [fgmExpDensity_def]; split_ifs with hp
  · simp only [expProdTerm, indicator_of_mem (mem_Ioi.mpr hp.1),
      indicator_of_mem (mem_Ioi.mpr hp.2), show -x - y = -x + -y by ring,
      show (-2 : ℝ) * x = -x + -x by ring, show (-2 : ℝ) * y = -y + -y by ring,
      show (-1 : ℝ) * x = -x by ring, show (-1 : ℝ) * y = -y by ring, Real.exp_add]
    ring
  · rcases not_and_or.mp hp with h | h <;> simp [expProdTerm, h]

private lemma integrable_fgmExpDensity {θ : ℝ} :
    Integrable (fgmExpDensity θ) (volume.prod volume) := by
  rw [fgmExpDensity_eq_indicators θ]
  exact (((integrable_expProdTerm one_pos one_pos).const_mul _).sub
    ((integrable_expProdTerm (by norm_num) one_pos).const_mul _)).sub
    ((integrable_expProdTerm one_pos (by norm_num)).const_mul _) |>.add
    ((integrable_expProdTerm (by norm_num) (by norm_num)).const_mul _)

/-- The bivariate FGM exponential probability measure on `ℝ × ℝ` for `θ ∈ Set.Icc (-1) 1`. -/
def fgmExpMeasure (θ : ℝ) (_hθ : θ ∈ Set.Icc (-1 : ℝ) 1) : Measure (ℝ × ℝ) :=
  (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (fgmExpDensity θ p))

/-- Definitional unfolding of `ProbabilityTheory.fgmExpMeasure`. -/
theorem fgmExpMeasure_def (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) : fgmExpMeasure θ hθ =
    (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (fgmExpDensity θ p)) := (rfl)

/-- `fgmExpMeasure θ hθ` is a genuine Borel probability measure on `ℝ × ℝ`. -/
instance isProbabilityMeasure_fgmExpMeasure (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    IsProbabilityMeasure (fgmExpMeasure θ hθ) := by
  constructor
  rw [fgmExpMeasure_def, withDensity_apply _ MeasurableSet.univ,
    ← ofReal_integral_eq_lintegral_ofReal integrable_fgmExpDensity.integrableOn
      (ae_of_all _ (fgmExpDensity_nonneg hθ)), setIntegral_univ, fgmExpDensity_eq_indicators θ]
  have hint (c a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      Integrable (fun p ↦ c * expProdTerm a b p) (volume.prod volume) :=
    (integrable_expProdTerm ha hb).const_mul c
  rw [integral_add (f := fun p ↦ (1 + θ) * expProdTerm 1 1 p - 2 * θ * expProdTerm 2 1 p -
      2 * θ * expProdTerm 1 2 p) (g := fun p ↦ 4 * θ * expProdTerm 2 2 p)
      (((hint _ 1 1 one_pos one_pos).sub (hint _ 2 1 (by norm_num) one_pos)).sub
        (hint _ 1 2 one_pos (by norm_num))) (hint _ 2 2 (by norm_num) (by norm_num)),
    integral_sub (f := fun p ↦ (1 + θ) * expProdTerm 1 1 p - 2 * θ * expProdTerm 2 1 p)
      (g := fun p ↦ 2 * θ * expProdTerm 1 2 p) ((hint _ 1 1 one_pos one_pos).sub
        (hint _ 2 1 (by norm_num) one_pos)) (hint _ 1 2 one_pos (by norm_num)),
    integral_sub (f := fun p ↦ (1 + θ) * expProdTerm 1 1 p)
      (g := fun p ↦ 2 * θ * expProdTerm 2 1 p) (hint _ 1 1 one_pos one_pos)
      (hint _ 2 1 (by norm_num) one_pos), integral_const_expProdTerm _ 1 1 one_pos one_pos,
    integral_const_expProdTerm _ 2 1 (by norm_num) one_pos, integral_const_expProdTerm _ 1 2
      one_pos (by norm_num), integral_const_expProdTerm _ 2 2 (by norm_num) (by norm_num),
    show (1 + θ) * (1⁻¹ * 1⁻¹) - 2 * θ * ((2 : ℝ)⁻¹ * 1⁻¹) - 2 * θ * (1⁻¹ * (2 : ℝ)⁻¹) +
      4 * θ * ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹) = 1 from by norm_num; ring, ENNReal.ofReal_one]

/-- Non-vacuity witness for the entire `TP₂ → LCSD → LTD → PQD` hierarchy: `fgmExpMeasure θ hθ`
with `0 ≤ θ < 1` satisfies `IsTP2Cdf`, `IsLeftCornerSetDecreasing`, `IsLeftTailDecreasing`, and
`IsPosQuadrantDep`. -/
theorem fgmExpMeasure_hierarchy {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    let hθ : θ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hθ1.le⟩
    IsTP2Cdf (fgmExpMeasure θ hθ) ∧ IsLeftCornerSetDecreasing (fgmExpMeasure θ hθ) ∧
      IsLeftTailDecreasing (fgmExpMeasure θ hθ) ∧ IsPosQuadrantDep (fgmExpMeasure θ hθ) := by
  intro hθ
  have hdef := fgmExpMeasure_def θ hθ
  have hint := integrable_fgmExpDensity (θ := θ); have htp := isTP2Density_fgmExpDensity hθ0 hθ1
  exact ⟨isTP2Cdf_of_withDensity hdef hint htp, isLeftCornerSetDecreasing_of_withDensity
    hdef hint htp, isLeftTailDecreasing_of_withDensity hdef hint htp,
    isPosQuadrantDep_of_withDensity hdef hint htp⟩

/-- Negative functions do not satisfy `ProbabilityTheory.IsTP2Density`. -/
theorem not_isTP2Density_const_neg_one : ¬ IsTP2Density (fun _ : ℝ × ℝ ↦ (-1 : ℝ)) :=
  fun h ↦ by linarith [h.nonneg (0, 0)]

end ConcreteWitnesses
end ProbabilityTheory
end

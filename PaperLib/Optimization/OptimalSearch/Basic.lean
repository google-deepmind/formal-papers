module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Optimal Search Carriers, Regular Detection Functions, and Plan Classes

Foundational measure-theoretic and analytic theory for optimal search allocations and sequential
search plans over an ambient measurable space `(X, μ)` restricted to a possibility region `s`:
target densities (`IsTargetDensityOn`), allocations and effort cost (`IsAllocationOn`,
`effortCost`), Koopman–de Guenin regular detection functions (`IsDetectionFunctionOn`,
`detectionDeriv`, `IsRegularDetectionOn`, `IsHomogeneousDetectionOn`) with strict concavity,
strict `1 / y` marginal-return bound, and spatially varying Koopman exponential sensors
`(x, y) ↦ 1 - exp (-w x * y)`, substitution measurability and integrability, subjective detection
probability concavity, nonemptiness of `InPlanClass`, static-to-dynamic uniform optimality
reduction, and `Measure.count` countable/`Finset` bridges.

## Main declarations

- `Optimization.OptimalSearch.IsTargetDensityOn`, `Optimization.OptimalSearch.IsAllocationOn`,
  `Optimization.OptimalSearch.effortCost`.
- `Optimization.OptimalSearch.IsDetectionFunctionOn`, `Optimization.OptimalSearch.detectionDeriv`,
  `Optimization.OptimalSearch.IsRegularDetectionOn`,
  `Optimization.OptimalSearch.IsHomogeneousDetectionOn`,
  `Optimization.OptimalSearch.IsRegularDetectionOn.strictMonoOn`,
  `Optimization.OptimalSearch.IsRegularDetectionOn.strictConcaveOn`,
  `Optimization.OptimalSearch.IsRegularDetectionOn.sub_lt_detectionDeriv_mul`,
  `Optimization.OptimalSearch.IsRegularDetectionOn.sub_le_detectionDeriv_mul`,
  `Optimization.OptimalSearch.IsRegularDetectionOn.detectionDeriv_lt_one_div`,
  `Optimization.OptimalSearch.IsRegularDetectionOn.detectionDeriv_le_one_div`,
  `Optimization.OptimalSearch.IsRegularDetectionOn.tendsto_detectionDeriv_atTop`,
  `Optimization.OptimalSearch.IsRegularDetectionOn.measurable_indicator_detectionDeriv`,
  `Optimization.OptimalSearch.isRegularDetectionOn_one_sub_exp_mul`,
  `Optimization.OptimalSearch.isRegularDetectionOn_one_sub_exp`.
- `Optimization.OptimalSearch.subjectiveDetectionProb`,
  `Optimization.OptimalSearch.aestronglyMeasurable_detection_comp_mul`,
  `Optimization.OptimalSearch.integrableOn_detection_comp_mul`,
  `Optimization.OptimalSearch.subjectiveDetectionProb_concave_combo`,
  `Optimization.OptimalSearch.IsEffortSchedule`, `Optimization.OptimalSearch.IsSearchPlanOn`,
  `Optimization.OptimalSearch.InPlanClass`,
  `Optimization.OptimalSearch.inPlanClass_mul_targetDensity`,
  `Optimization.OptimalSearch.nonempty_inPlanClass`,
  `Optimization.OptimalSearch.IsUniformlyOptimalPlan`,
  `Optimization.OptimalSearch.isUniformlyOptimalPlan_iff_forall_allocation`.
- `Optimization.OptimalSearch.effortCost_count`,
  `Optimization.OptimalSearch.subjectiveDetectionProb_count`,
  `Optimization.OptimalSearch.effortCost_count_finset`,
  `Optimization.OptimalSearch.subjectiveDetectionProb_count_finset`.
- `Optimization.OptimalSearch.IsExhaustiveDetectionOn`,
  `Optimization.OptimalSearch.posteriorDenom`, `Optimization.OptimalSearch.posteriorDensity`,
  `Optimization.OptimalSearch.additionalEffort`.

## References

* Liang Hong, *The true detection probability versus the subjective detection probability of a
  uniformly optimal search plan*, arXiv:2601.00350 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Optimization.OptimalSearch

/-! ### Target densities -/

section TargetDensity

variable {X : Type*} [MeasurableSpace X]

/-- Target probability density on possibility region `s` under ambient measure `μ`: nonnegative on
`s`, zero outside `s`, `μ`-integrable on `s`, and normalized to `∫ x in s, π x ∂μ = 1`. -/
@[expose] def IsTargetDensityOn (μ : Measure X) (s : Set X) (π : X → ℝ) : Prop :=
  (∀ x ∈ s, 0 ≤ π x) ∧ (∀ x ∉ s, π x = 0) ∧ IntegrableOn π s μ ∧ ∫ x in s, π x ∂μ = 1

/-- Definitional unfolding of `IsTargetDensityOn`. -/
theorem isTargetDensityOn_def (μ : Measure X) (s : Set X) (π : X → ℝ) :
    IsTargetDensityOn μ s π =
      ((∀ x ∈ s, 0 ≤ π x) ∧ (∀ x ∉ s, π x = 0) ∧ IntegrableOn π s μ ∧ ∫ x in s, π x ∂μ = 1) := by
  rfl

variable {μ : Measure X} {s : Set X} {π π₁ π₂ : X → ℝ}

@[simp, grind =] lemma isTargetDensityOn_iff :
    IsTargetDensityOn μ s π ↔
      (∀ x ∈ s, 0 ≤ π x) ∧ (∀ x ∉ s, π x = 0) ∧ IntegrableOn π s μ ∧ ∫ x in s, π x ∂μ = 1 := by
  exact Iff.rfl

/-- Global nonnegativity `0 ≤ π x` of a target density across `X`. -/
theorem IsTargetDensityOn.nonneg (hπ : IsTargetDensityOn μ s π) (x : X) : 0 ≤ π x := by
  by_cases hx : x ∈ s; exacts [hπ.1 x hx, (hπ.2.1 x hx).symm.le]

/-- Integrability of a target density with respect to `μ.restrict s`. -/
theorem IsTargetDensityOn.integrable_restrict (hπ : IsTargetDensityOn μ s π) :
    Integrable π (μ.restrict s) := hπ.2.2.1

/-- Ambient `μ`-integrability of a target density on a measurable possibility region `s`. -/
theorem IsTargetDensityOn.integrable (hπ : IsTargetDensityOn μ s π) (hs : MeasurableSet s) :
    Integrable π μ := by
  have hind : s.indicator π = π := by ext x; by_cases hx : x ∈ s <;> simp [hx, hπ.2.1]
  exact hind ▸ (integrable_indicator_iff hs).mpr hπ.2.2.1

/-- Every target density on `s` takes a strictly positive value at some `x ∈ s`. -/
theorem IsTargetDensityOn.exists_pos (hπ : IsTargetDensityOn μ s π) : ∃ x ∈ s, 0 < π x := by
  by_contra! H
  have hzero : π = 0 := by
    ext x; by_cases hx : x ∈ s; exacts [le_antisymm (H x hx) (hπ.1 x hx), hπ.2.1 x hx]
  have h1 := hπ.2.2.2
  simp [hzero] at h1

/-- Almost-everywhere nonnegativity of a target density on `μ.restrict s`. -/
theorem IsTargetDensityOn.ae_nonneg (hπ : IsTargetDensityOn μ s π) :
    ∀ᵐ x ∂(μ.restrict s), 0 ≤ π x :=
  Eventually.of_forall hπ.nonneg

/-- The positivity locus `{x | 0 < π x}` of a target density has positive
`μ.restrict s`-measure. -/
theorem IsTargetDensityOn.measure_restrict_pos_of_pos (hπ : IsTargetDensityOn μ s π) :
    0 < (μ.restrict s) {x | 0 < π x} := by
  by_contra hnot
  have hzero : (μ.restrict s) {x | 0 < π x} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
  have hset : {a : X | ¬ π a ≤ 0} = {x : X | 0 < π x} := by ext x; exact not_le
  have hae : ∀ᵐ x ∂(μ.restrict s), π x ≤ 0 := ae_iff.mpr (hset ▸ hzero)
  have hint : ∫ x in s, π x ∂μ ≤ 0 := integral_nonpos_of_ae hae
  linarith [hπ.2.2.2]

/-- The positivity locus `{x ∈ s | 0 < π x}` of a target density has positive `μ`-measure. -/
theorem IsTargetDensityOn.measure_pos_of_pos (hπ : IsTargetDensityOn μ s π) :
    0 < μ {x ∈ s | 0 < π x} := by
  have hsub : {x : X | 0 < π x} ⊆ {x ∈ s | 0 < π x} := fun x hx ↦
    ⟨by by_contra hxs; exact hx.ne' (hπ.2.1 x hxs), hx⟩
  exact (hπ.measure_restrict_pos_of_pos.trans_le (measure_mono hsub)).trans_le
    (Measure.restrict_le_self _)

/-- Convex combinations of target densities on `(μ, s)` remain target densities on `(μ, s)`. -/
theorem IsTargetDensityOn.convex_combo (hπ₁ : IsTargetDensityOn μ s π₁)
    (hπ₂ : IsTargetDensityOn μ s π₂) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    IsTargetDensityOn μ s (w • π₁ + (1 - w) • π₂) := by
  refine ⟨fun x hx ↦ add_nonneg (mul_nonneg hw.1 (hπ₁.1 x hx))
      (mul_nonneg (sub_nonneg.mpr hw.2) (hπ₂.1 x hx)),
    fun x hx ↦ by simp [hπ₁.2.1 x hx, hπ₂.2.1 x hx],
    (hπ₁.2.2.1.smul w).add (hπ₂.2.2.1.smul (1 - w)), ?_⟩
  change ∫ x in s, (w * π₁ x + (1 - w) * π₂ x) ∂μ = 1
  rw [integral_add (hπ₁.integrable_restrict.const_mul w)
      (hπ₂.integrable_restrict.const_mul (1 - w)),
    integral_const_mul, integral_const_mul, hπ₁.2.2.2, hπ₂.2.2.2]
  ring

end TargetDensity

/-! ### Search allocations and effort cost -/

section Allocations

variable {X : Type*} [MeasurableSpace X]

/-- Search allocation on `(μ, s)`: nonnegative on `s`, zero outside `s`, and `μ`-integrable on
`s`. -/
@[expose] def IsAllocationOn (μ : Measure X) (s : Set X) (f : X → ℝ) : Prop :=
  (∀ x ∈ s, 0 ≤ f x) ∧ (∀ x ∉ s, f x = 0) ∧ IntegrableOn f s μ

/-- Definitional unfolding of `IsAllocationOn`. -/
theorem isAllocationOn_def (μ : Measure X) (s : Set X) (f : X → ℝ) :
    IsAllocationOn μ s f = ((∀ x ∈ s, 0 ≤ f x) ∧ (∀ x ∉ s, f x = 0) ∧ IntegrableOn f s μ) := by
  rfl

/-- Total search effort `∫ x in s, f x ∂μ` expended by allocation `f` over `s`. -/
@[expose] noncomputable def effortCost (μ : Measure X) (s : Set X) (f : X → ℝ) : ℝ :=
  ∫ x in s, f x ∂μ

/-- Definitional unfolding of `effortCost`. -/
theorem effortCost_def (μ : Measure X) (s : Set X) (f : X → ℝ) :
    effortCost μ s f = ∫ x in s, f x ∂μ := by rfl

@[simp, grind =] lemma effortCost_zero (μ : Measure X) (s : Set X) : effortCost μ s 0 = 0 := by
  simp [effortCost]

/-- The zero function is a search allocation on `(μ, s)`. -/
theorem IsAllocationOn.zero (μ : Measure X) (s : Set X) : IsAllocationOn μ s 0 :=
  ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ rfl, integrableOn_zero⟩

variable {μ : Measure X} {s : Set X} {f f₁ f₂ : X → ℝ}

@[simp, grind =] lemma isAllocationOn_iff :
    IsAllocationOn μ s f ↔
      (∀ x ∈ s, 0 ≤ f x) ∧ (∀ x ∉ s, f x = 0) ∧ IntegrableOn f s μ := by exact Iff.rfl

/-- Global nonnegativity `0 ≤ f x` of a search allocation across `X`. -/
theorem IsAllocationOn.nonneg (hf : IsAllocationOn μ s f) (x : X) : 0 ≤ f x := by
  by_cases hx : x ∈ s; exacts [hf.1 x hx, (hf.2.1 x hx).symm.le]

/-- Ambient `μ`-integrability of a search allocation on a measurable region `s`. -/
theorem IsAllocationOn.integrable (hf : IsAllocationOn μ s f) (hs : MeasurableSet s) :
    Integrable f μ := by
  have hind : s.indicator f = f := by ext x; by_cases hx : x ∈ s <;> simp [hx, hf.2.1]
  exact hind ▸ (integrable_indicator_iff hs).mpr hf.2.2

/-- Every target density on `(μ, s)` is a valid search allocation. -/
theorem IsTargetDensityOn.isAllocationOn {π : X → ℝ} (hπ : IsTargetDensityOn μ s π) :
    IsAllocationOn μ s π := ⟨hπ.1, hπ.2.1, hπ.2.2.1⟩

/-- Nonnegativity of `effortCost` for any search allocation on `(μ, s)`. -/
theorem effortCost_nonneg (hf : IsAllocationOn μ s f) : 0 ≤ effortCost μ s f :=
  integral_nonneg hf.nonneg

/-- Sum closure for search allocations on `(μ, s)`. -/
theorem IsAllocationOn.add (hf₁ : IsAllocationOn μ s f₁) (hf₂ : IsAllocationOn μ s f₂) :
    IsAllocationOn μ s (f₁ + f₂) :=
  ⟨fun x hx ↦ add_nonneg (hf₁.1 x hx) (hf₂.1 x hx),
    fun x hx ↦ by simp [hf₁.2.1 x hx, hf₂.2.1 x hx], hf₁.2.2.add hf₂.2.2⟩

/-- Nonnegative scalar-multiple closure for search allocations on `(μ, s)`. -/
theorem IsAllocationOn.smul {c : ℝ} (hc : 0 ≤ c) (hf : IsAllocationOn μ s f) :
    IsAllocationOn μ s (c • f) :=
  ⟨fun x hx ↦ mul_nonneg hc (hf.1 x hx), fun x hx ↦ by simp [hf.2.1 x hx], hf.2.2.smul c⟩

/-- Convex-combination closure for search allocations on `(μ, s)`. -/
theorem IsAllocationOn.convex_combo (hf₁ : IsAllocationOn μ s f₁) (hf₂ : IsAllocationOn μ s f₂)
    {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    IsAllocationOn μ s (w • f₁ + (1 - w) • f₂) :=
  (hf₁.smul hw.1).add (hf₂.smul (sub_nonneg.mpr hw.2))

/-- Affine preservation of `effortCost` under weighted combinations `w • f₁ + (1 - w) • f₂`. -/
theorem effortCost_convex_combo (hf₁ : IsAllocationOn μ s f₁) (hf₂ : IsAllocationOn μ s f₂)
    (w : ℝ) :
    effortCost μ s (w • f₁ + (1 - w) • f₂) =
      w * effortCost μ s f₁ + (1 - w) * effortCost μ s f₂ := by
  change ∫ x in s, (w * f₁ x + (1 - w) * f₂ x) ∂μ =
    w * effortCost μ s f₁ + (1 - w) * effortCost μ s f₂
  rw [integral_add (hf₁.2.2.const_mul w) (hf₂.2.2.const_mul (1 - w)),
    integral_const_mul, integral_const_mul]
  rfl

/-- Additivity of `effortCost` on search allocations. -/
theorem effortCost_add (hf₁ : IsAllocationOn μ s f₁) (hf₂ : IsAllocationOn μ s f₂) :
    effortCost μ s (f₁ + f₂) = effortCost μ s f₁ + effortCost μ s f₂ :=
  integral_add hf₁.2.2 hf₂.2.2

/-- Homogeneity of `effortCost` under scalar multiplication. -/
theorem effortCost_smul (c : ℝ) (f : X → ℝ) :
    effortCost μ s (c • f) = c * effortCost μ s f := by
  simp only [effortCost_def, Pi.smul_apply, smul_eq_mul]
  exact integral_const_mul c f

/-- Monotonicity of `effortCost` with respect to pointwise effort on `s`. -/
theorem effortCost_mono (hf₁ : IsAllocationOn μ s f₁) (hf₂ : IsAllocationOn μ s f₂)
    (hle : ∀ x ∈ s, f₁ x ≤ f₂ x) : effortCost μ s f₁ ≤ effortCost μ s f₂ :=
  integral_mono hf₁.2.2 hf₂.2.2 fun x ↦ by
    by_cases hx : x ∈ s
    · exact hle x hx
    · simp [hf₁.2.1 x hx, hf₂.2.1 x hx]

end Allocations

/-! ### Detection functions, regularity, concavity, and exponential benchmark -/

section DetectionFunctions

variable {X : Type*}

/-- Detection function on `s`: `d x y ∈ [0, 1]` for `x ∈ s`, `y ≥ 0`, with `d x 0 = 0` on `s`. -/
@[expose] def IsDetectionFunctionOn (s : Set X) (d : X → ℝ → ℝ) : Prop :=
  (∀ x ∈ s, ∀ y ≥ 0, d x y ∈ Icc (0 : ℝ) 1) ∧ ∀ x ∈ s, d x 0 = 0

/-- Definitional unfolding of `IsDetectionFunctionOn`. -/
theorem isDetectionFunctionOn_def (s : Set X) (d : X → ℝ → ℝ) :
    IsDetectionFunctionOn s d =
      ((∀ x ∈ s, ∀ y ≥ 0, d x y ∈ Icc (0 : ℝ) 1) ∧ ∀ x ∈ s, d x 0 = 0) := by rfl

@[simp, grind =] lemma isDetectionFunctionOn_iff {s : Set X} {d : X → ℝ → ℝ} :
    IsDetectionFunctionOn s d ↔
      (∀ x ∈ s, ∀ y ≥ 0, d x y ∈ Icc (0 : ℝ) 1) ∧ ∀ x ∈ s, d x 0 = 0 := by exact Iff.rfl

/-- Marginal detection effectiveness `derivWithin (d x) (Set.Ici 0) y` on `[0, ∞)`. -/
@[expose] noncomputable def detectionDeriv (d : X → ℝ → ℝ) (x : X) (y : ℝ) : ℝ :=
  derivWithin (d x) (Ici 0) y

/-- Definitional unfolding of `detectionDeriv`. -/
theorem detectionDeriv_def (d : X → ℝ → ℝ) (x : X) (y : ℝ) :
    detectionDeriv d x y = derivWithin (d x) (Ici 0) y := by rfl

/-- At strictly positive effort `y > 0`, `detectionDeriv d x y` agrees with `deriv (d x) y`. -/
theorem detectionDeriv_eq_deriv_of_pos (d : X → ℝ → ℝ) (x : X) {y : ℝ} (hy : 0 < y) :
    detectionDeriv d x y = deriv (d x) y :=
  derivWithin_of_mem_nhds (Ici_mem_nhds hy)

/-- Koopman–de Guenin regular detection function on `s`: differentiable on `[0, ∞)` with
continuous, strictly positive, strictly decreasing marginal detection derivative on `[0, ∞)`. -/
@[expose] def IsRegularDetectionOn (s : Set X) (d : X → ℝ → ℝ) : Prop :=
  IsDetectionFunctionOn s d ∧
    (∀ x ∈ s, DifferentiableOn ℝ (d x) (Ici 0)) ∧
    (∀ x ∈ s, ContinuousOn (detectionDeriv d x) (Ici 0)) ∧
    (∀ x ∈ s, ∀ y ≥ 0, 0 < detectionDeriv d x y) ∧
    (∀ x ∈ s, StrictAntiOn (detectionDeriv d x) (Ici 0))

/-- Definitional unfolding of `IsRegularDetectionOn`. -/
theorem isRegularDetectionOn_def (s : Set X) (d : X → ℝ → ℝ) :
    IsRegularDetectionOn s d =
      (IsDetectionFunctionOn s d ∧ (∀ x ∈ s, DifferentiableOn ℝ (d x) (Ici 0)) ∧
        (∀ x ∈ s, ContinuousOn (detectionDeriv d x) (Ici 0)) ∧
        (∀ x ∈ s, ∀ y ≥ 0, 0 < detectionDeriv d x y) ∧
        (∀ x ∈ s, StrictAntiOn (detectionDeriv d x) (Ici 0))) := by rfl

@[simp, grind =] lemma isRegularDetectionOn_iff {s : Set X} {d : X → ℝ → ℝ} :
    IsRegularDetectionOn s d ↔
      IsDetectionFunctionOn s d ∧ (∀ x ∈ s, DifferentiableOn ℝ (d x) (Ici 0)) ∧
        (∀ x ∈ s, ContinuousOn (detectionDeriv d x) (Ici 0)) ∧
        (∀ x ∈ s, ∀ y ≥ 0, 0 < detectionDeriv d x y) ∧
        (∀ x ∈ s, StrictAntiOn (detectionDeriv d x) (Ici 0)) := by exact Iff.rfl

/-- Spatial homogeneity of a detection function `d` on `s` with common profile `d₀ : ℝ → ℝ`. -/
@[expose] def IsHomogeneousDetectionOn (s : Set X) (d : X → ℝ → ℝ) (d₀ : ℝ → ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ≥ 0, d x y = d₀ y

/-- Definitional unfolding of `IsHomogeneousDetectionOn`. -/
theorem isHomogeneousDetectionOn_def (s : Set X) (d : X → ℝ → ℝ) (d₀ : ℝ → ℝ) :
    IsHomogeneousDetectionOn s d d₀ = (∀ x ∈ s, ∀ y ≥ 0, d x y = d₀ y) := by rfl

@[simp, grind =] lemma isHomogeneousDetectionOn_iff {s : Set X} {d : X → ℝ → ℝ} {d₀ : ℝ → ℝ} :
    IsHomogeneousDetectionOn s d d₀ ↔ ∀ x ∈ s, ∀ y ≥ 0, d x y = d₀ y := by exact Iff.rfl

section RegularProps

variable {s : Set X} {d : X → ℝ → ℝ} {x : X}

/-- Within-set derivative witness `HasDerivWithinAt (d x) (detectionDeriv d x y) (Set.Ici 0) y`. -/
theorem IsRegularDetectionOn.hasDerivWithinAt (hd : IsRegularDetectionOn s d) (hx : x ∈ s)
    {y : ℝ} (hy : 0 ≤ y) : HasDerivWithinAt (d x) (detectionDeriv d x y) (Ici 0) y :=
  (hd.2.1 x hx y hy).hasDerivWithinAt

/-- Two-sided `HasDerivAt` witness for a regular detection function at `y > 0`. -/
theorem IsRegularDetectionOn.hasDerivAt (hd : IsRegularDetectionOn s d) (hx : x ∈ s)
    {y : ℝ} (hy : 0 < y) : HasDerivAt (d x) (detectionDeriv d x y) y :=
  (hd.hasDerivWithinAt hx hy.le).hasDerivAt (Ici_mem_nhds hy)

/-- Continuity of `d x` on `[0, ∞)` for a regular detection function and `x ∈ s`. -/
theorem IsRegularDetectionOn.continuousOn (hd : IsRegularDetectionOn s d) (hx : x ∈ s) :
    ContinuousOn (d x) (Ici 0) := (hd.2.1 x hx).continuousOn

/-- Strict monotonicity of `d x` on `[0, ∞)` for a regular detection function and `x ∈ s`. -/
theorem IsRegularDetectionOn.strictMonoOn (hd : IsRegularDetectionOn s d) (hx : x ∈ s) :
    StrictMonoOn (d x) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (hd.continuousOn hx) fun y hy ↦ ?_
  rw [interior_Ici] at hy
  exact detectionDeriv_eq_deriv_of_pos d x hy ▸ hd.2.2.2.1 x hx y hy.le

/-- Monotonicity of `d x` on `[0, ∞)` for a regular detection function and `x ∈ s`. -/
theorem IsRegularDetectionOn.monotoneOn (hd : IsRegularDetectionOn s d) (hx : x ∈ s) :
    MonotoneOn (d x) (Ici 0) :=
  (hd.strictMonoOn hx).monotoneOn

/-- Strict concavity of `d x` on `[0, ∞)` for a regular detection function and `x ∈ s`. -/
theorem IsRegularDetectionOn.strictConcaveOn (hd : IsRegularDetectionOn s d) (hx : x ∈ s) :
    StrictConcaveOn ℝ (Ici 0) (d x) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) (hd.continuousOn hx) ?_
  rw [interior_Ici]
  intro y₁ hy₁ y₂ hy₂ hlt
  rw [← detectionDeriv_eq_deriv_of_pos d x hy₁, ← detectionDeriv_eq_deriv_of_pos d x hy₂]
  exact hd.2.2.2.2 x hx hy₁.le hy₂.le hlt

/-- Strict first-order concave upper bound: for `x ∈ s` and distinct `y, y₀ ≥ 0`,
`d x y - d x y₀ < detectionDeriv d x y₀ * (y - y₀)`. -/
theorem IsRegularDetectionOn.sub_lt_detectionDeriv_mul (hd : IsRegularDetectionOn s d) (hx : x ∈ s)
    {y y₀ : ℝ} (hy : 0 ≤ y) (hy₀ : 0 ≤ y₀) (hne : y ≠ y₀) :
    d x y - d x y₀ < detectionDeriv d x y₀ * (y - y₀) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : Icc y y₀ ⊆ Ici 0 := fun z hz ↦ hy.trans hz.1
    obtain ⟨ξ, ⟨hyξ, hξy₀⟩, hslope⟩ := exists_deriv_eq_slope (d x) hlt
      ((hd.continuousOn hx).mono hsub) ((hd.2.1 x hx).mono (Ioo_subset_Icc_self.trans hsub))
    have hξ0 : 0 < ξ := hy.trans_lt hyξ
    rw [← detectionDeriv_eq_deriv_of_pos d x hξ0, eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
    linarith [mul_lt_mul_of_pos_right (hd.2.2.2.2 x hx hξ0.le hy₀ hξy₀) (sub_pos.mpr hlt)]
  · have hsub : Icc y₀ y ⊆ Ici 0 := fun z hz ↦ hy₀.trans hz.1
    obtain ⟨ξ, ⟨hy₀ξ, _⟩, hslope⟩ := exists_deriv_eq_slope (d x) hgt
      ((hd.continuousOn hx).mono hsub) ((hd.2.1 x hx).mono (Ioo_subset_Icc_self.trans hsub))
    have hξ0 : 0 < ξ := hy₀.trans_lt hy₀ξ
    rw [← detectionDeriv_eq_deriv_of_pos d x hξ0, eq_div_iff (sub_pos.mpr hgt).ne'] at hslope
    linarith [mul_lt_mul_of_pos_right (hd.2.2.2.2 x hx hy₀ hξ0.le hy₀ξ) (sub_pos.mpr hgt)]

/-- First-order concave upper bound: for `x ∈ s` and `y, y₀ ≥ 0`,
`d x y - d x y₀ ≤ detectionDeriv d x y₀ * (y - y₀)`. -/
theorem IsRegularDetectionOn.sub_le_detectionDeriv_mul (hd : IsRegularDetectionOn s d) (hx : x ∈ s)
    {y y₀ : ℝ} (hy : 0 ≤ y) (hy₀ : 0 ≤ y₀) :
    d x y - d x y₀ ≤ detectionDeriv d x y₀ * (y - y₀) := by
  rcases eq_or_ne y y₀ with rfl | hne
  · simp
  · exact (hd.sub_lt_detectionDeriv_mul hx hy hy₀ hne).le

/-- Effort-derivative bound `y * detectionDeriv d x y ≤ d x y` for `x ∈ s` and `y ≥ 0`. -/
theorem IsRegularDetectionOn.mul_detectionDeriv_le (hd : IsRegularDetectionOn s d) (hx : x ∈ s)
    {y : ℝ} (hy : 0 ≤ y) : y * detectionDeriv d x y ≤ d x y := by
  have hbound := hd.sub_le_detectionDeriv_mul hx le_rfl hy
  rw [hd.1.2 x hx, zero_sub, zero_sub] at hbound
  linarith

/-- Effort-derivative bound `y * detectionDeriv d x y ≤ 1` for `x ∈ s` and `y ≥ 0`. -/
theorem IsRegularDetectionOn.mul_detectionDeriv_le_one (hd : IsRegularDetectionOn s d)
    (hx : x ∈ s) {y : ℝ} (hy : 0 ≤ y) : y * detectionDeriv d x y ≤ 1 :=
  (hd.mul_detectionDeriv_le hx hy).trans (hd.1.1 x hx y hy).2

/-- Strict upper bound `d x y < 1` for a regular detection function on `s` at `y ≥ 0`. -/
theorem IsRegularDetectionOn.lt_one (hd : IsRegularDetectionOn s d) (hx : x ∈ s)
    {y : ℝ} (hy : 0 ≤ y) : d x y < 1 := by
  have hlt := hd.sub_lt_detectionDeriv_mul hx hy (by linarith : 0 ≤ y + 1) (by linarith)
  have hpos := hd.2.2.2.1 x hx (y + 1) (by linarith)
  have hle := (hd.1.1 x hx (y + 1) (by linarith)).2
  linarith

/-- Strict marginal detection derivative decay bound: for `x ∈ s` and `y > 0`,
`detectionDeriv d x y < 1 / y`. -/
theorem IsRegularDetectionOn.detectionDeriv_lt_one_div (hd : IsRegularDetectionOn s d) (hx : x ∈ s)
    {y : ℝ} (hy : 0 < y) : detectionDeriv d x y < 1 / y := by
  have hbound := hd.sub_lt_detectionDeriv_mul hx le_rfl hy.le hy.ne
  rw [hd.1.2 x hx, zero_sub, mul_sub, mul_zero, zero_sub, neg_lt_neg_iff] at hbound
  exact (lt_div_iff₀ hy).mpr (hbound.trans_le (hd.1.1 x hx y hy.le).2)

/-- Marginal detection derivative decay bound: for `x ∈ s` and `y > 0`,
`detectionDeriv d x y ≤ 1 / y`. -/
theorem IsRegularDetectionOn.detectionDeriv_le_one_div (hd : IsRegularDetectionOn s d) (hx : x ∈ s)
    {y : ℝ} (hy : 0 < y) : detectionDeriv d x y ≤ 1 / y :=
  (hd.detectionDeriv_lt_one_div hx hy).le

/-- Asymptotic vanishing `lim_{y → ∞} detectionDeriv d x y = 0` for `x ∈ s`. -/
theorem IsRegularDetectionOn.tendsto_detectionDeriv_atTop (hd : IsRegularDetectionOn s d)
    (hx : x ∈ s) : Tendsto (detectionDeriv d x) atTop (𝓝 0) := by
  have hinv : Tendsto (fun y : ℝ ↦ 1 / y) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy using (hd.2.2.2.1 x hx y hy.le).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy using hd.detectionDeriv_le_one_div hx hy

/-- Pointwise measurability of `s.indicator (fun x ↦ detectionDeriv d x y)` at any `y ≥ 0` when `s`
is measurable and `x ↦ d x z` is measurable for every `z ≥ 0`. -/
theorem IsRegularDetectionOn.measurable_indicator_detectionDeriv [MeasurableSpace X]
    (hd : IsRegularDetectionOn s d) (hs : MeasurableSet s)
    (hmeas : ∀ z ≥ 0, Measurable (fun x ↦ d x z)) {y : ℝ} (hy : 0 ≤ y) :
    Measurable (s.indicator fun x ↦ detectionDeriv d x y) := by
  let g : ℕ → X → ℝ := fun k ↦
    s.indicator fun x ↦ (d x (y + 1 / ((k : ℝ) + 1)) - d x y) * ((k : ℝ) + 1)
  refine measurable_of_tendsto_metrizable (f := g) (fun k ↦ ?_) (tendsto_pi_nhds.mpr fun x ↦ ?_)
  · have hyk : 0 ≤ y + 1 / ((k : ℝ) + 1) := by positivity
    exact (((hmeas _ hyk).sub (hmeas y hy)).mul_const ((k : ℝ) + 1)).indicator hs
  · by_cases hx : x ∈ s
    · simp only [g, indicator_of_mem hx]
      have hderiv := hasDerivWithinAt_iff_tendsto_slope.mp (hd.hasDerivWithinAt hx hy)
      have hu_nhds : Tendsto (fun k : ℕ ↦ y + 1 / ((k : ℝ) + 1)) atTop (𝓝 y) := by
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hu_mem : ∀ᶠ k : ℕ in atTop, y + 1 / ((k : ℝ) + 1) ∈ Ici (0 : ℝ) \ {y} :=
        Eventually.of_forall fun k ↦ by
          have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          simp only [Set.mem_sdiff, mem_Ici, mem_singleton_iff]
          exact ⟨by linarith, by linarith⟩
      refine (hderiv.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hu_nhds hu_mem)).congr fun k ↦ ?_
      simp [Function.comp_apply, slope_def_field, mul_comm]
    · simp only [g, indicator_of_notMem hx]
      exact tendsto_const_nhds

end RegularProps

/-- Exhaustiveness of a detection function `d` on `s`: `lim_{y → ∞} d x y = 1` for `x ∈ s`. -/
@[expose] def IsExhaustiveDetectionOn (s : Set X) (d : X → ℝ → ℝ) : Prop :=
  ∀ x ∈ s, Tendsto (d x) atTop (𝓝 1)

/-- Definitional unfolding of `IsExhaustiveDetectionOn`. -/
theorem isExhaustiveDetectionOn_def (s : Set X) (d : X → ℝ → ℝ) :
    IsExhaustiveDetectionOn s d = (∀ x ∈ s, Tendsto (d x) atTop (𝓝 1)) := by rfl

@[simp, grind =] lemma isExhaustiveDetectionOn_iff {s : Set X} {d : X → ℝ → ℝ} :
    IsExhaustiveDetectionOn s d ↔ ∀ x ∈ s, Tendsto (d x) atTop (𝓝 1) := by exact Iff.rfl

/-- Asymptotic certainty of detection as effort tends to infinity at `x ∈ s`. -/
theorem IsExhaustiveDetectionOn.tendsto {s : Set X} {d : X → ℝ → ℝ}
    (hd : IsExhaustiveDetectionOn s d) {x : X} (hx : x ∈ s) :
    Tendsto (d x) atTop (𝓝 1) := hd x hx

private lemma hasDerivAt_one_sub_exp (c y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ 1 - Real.exp (-c * z)) (c * Real.exp (-c * y)) y := by
  have hexp : HasDerivAt (fun z : ℝ ↦ Real.exp (-c * z)) (Real.exp (-c * y) * (-c * 1)) y := by
    simpa only [id_eq] using ((hasDerivAt_id y).const_mul (-c)).exp
  convert hexp.const_sub (1 : ℝ) using 1
  ring

/-- Derivative of the spatially varying Koopman exponential detection function
`(x, y) ↦ 1 - exp (-w x * y)` on `[0, ∞)`. -/
theorem detectionDeriv_one_sub_exp_mul (w : X → ℝ) (x : X) {y : ℝ} (hy : 0 ≤ y) :
    detectionDeriv (fun x z ↦ 1 - Real.exp (-w x * z)) x y = w x * Real.exp (-w x * y) :=
  (hasDerivAt_one_sub_exp (w x) y).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 y hy)

/-- The spatially varying Koopman exponential detection family `(x, y) ↦ 1 - exp (-w x * y)` with
positive sweep rate `w x > 0` for `x ∈ s` satisfies `IsRegularDetectionOn s`. -/
theorem isRegularDetectionOn_one_sub_exp_mul (s : Set X) {w : X → ℝ}
    (hw : ∀ x ∈ s, 0 < w x) :
    IsRegularDetectionOn s (fun x y ↦ 1 - Real.exp (-w x * y)) := by
  refine ⟨⟨fun x hx y hy ↦ ⟨by
        linarith [Real.exp_le_one_iff.mpr (by nlinarith [hw x hx] : -w x * y ≤ 0)],
      by linarith [Real.exp_pos (-w x * y)]⟩, fun _ _ ↦ by simp⟩,
    fun x _ y _ ↦ (hasDerivAt_one_sub_exp (w x) y).differentiableAt.differentiableWithinAt,
    fun x _ ↦ (by fun_prop : Continuous fun y : ℝ ↦ w x * Real.exp (-w x * y)).continuousOn.congr
      fun y hy ↦ detectionDeriv_one_sub_exp_mul w x hy,
    fun x hx y hy ↦ detectionDeriv_one_sub_exp_mul w x hy ▸
      mul_pos (hw x hx) (Real.exp_pos (-w x * y)),
    fun x hx y₁ hy₁ y₂ hy₂ hlt ↦ ?_⟩
  rw [detectionDeriv_one_sub_exp_mul w x hy₁, detectionDeriv_one_sub_exp_mul w x hy₂]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith [hw x hx])) (hw x hx)

/-- Asymptotic exhaustiveness `lim_{y → ∞} (1 - exp (-c * y)) = 1` for rate `c > 0`. -/
theorem tendsto_one_sub_exp_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun y : ℝ ↦ 1 - Real.exp (-c * y)) atTop (𝓝 1) := by
  have hexp : Tendsto (fun y : ℝ ↦ Real.exp (-c * y)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
  simpa using tendsto_const_nhds.sub hexp

/-- Asymptotic exhaustiveness `lim_{y → ∞} (1 - exp (-w x * y)) = 1` at `x ∈ s` when
`∀ z ∈ s, 0 < w z`. -/
theorem tendsto_one_sub_exp_mul_atTop {s : Set X} {w : X → ℝ}
    (hw : ∀ x ∈ s, 0 < w x) {x : X} (hx : x ∈ s) :
    Tendsto (fun y : ℝ ↦ 1 - Real.exp (-w x * y)) atTop (𝓝 1) :=
  tendsto_one_sub_exp_atTop (hw x hx)

/-- Exhaustiveness of the spatially varying Koopman exponential detection family
`(x, y) ↦ 1 - exp (-w x * y)` when `w x > 0` on `s`. -/
theorem isExhaustiveDetectionOn_one_sub_exp_mul (s : Set X) {w : X → ℝ}
    (hw : ∀ x ∈ s, 0 < w x) :
    IsExhaustiveDetectionOn s (fun x y ↦ 1 - Real.exp (-w x * y)) :=
  fun _ hx ↦ tendsto_one_sub_exp_mul_atTop hw hx

/-- Derivative of the Koopman exponential detection function `y ↦ 1 - exp (-c * y)` on `[0, ∞)`. -/
theorem detectionDeriv_one_sub_exp (c : ℝ) (x : X) {y : ℝ} (hy : 0 ≤ y) :
    detectionDeriv (fun (_ : X) z ↦ 1 - Real.exp (-c * z)) x y = c * Real.exp (-c * y) :=
  detectionDeriv_one_sub_exp_mul (fun _ ↦ c) x hy

/-- The Koopman exponential detection family `(x, y) ↦ 1 - exp (-c * y)` with rate `c > 0`
satisfies `IsRegularDetectionOn s` on every possibility region `s`. -/
theorem isRegularDetectionOn_one_sub_exp (s : Set X) {c : ℝ} (hc : 0 < c) :
    IsRegularDetectionOn s (fun (_ : X) y ↦ 1 - Real.exp (-c * y)) :=
  isRegularDetectionOn_one_sub_exp_mul s fun _ _ ↦ hc

/-- Exhaustiveness of the homogeneous Koopman exponential detection family
`(x, y) ↦ 1 - exp (-c * y)` for rate `c > 0`. -/
theorem isExhaustiveDetectionOn_one_sub_exp (s : Set X) {c : ℝ} (hc : 0 < c) :
    IsExhaustiveDetectionOn s (fun (_ : X) y ↦ 1 - Real.exp (-c * y)) :=
  isExhaustiveDetectionOn_one_sub_exp_mul s fun _ _ ↦ hc

end DetectionFunctions

/-! ### Subjective detection probability, search plans, and uniform optimality -/

section SearchPlans

variable {X : Type*} [MeasurableSpace X]

/-- Subjective overall detection probability `∫ x in s, d x (f x) * π x ∂μ`. -/
@[expose] noncomputable def subjectiveDetectionProb (μ : Measure X) (s : Set X) (π : X → ℝ)
    (d : X → ℝ → ℝ) (f : X → ℝ) : ℝ := ∫ x in s, d x (f x) * π x ∂μ

/-- Definitional unfolding of `subjectiveDetectionProb`. -/
theorem subjectiveDetectionProb_def (μ : Measure X) (s : Set X) (π : X → ℝ)
    (d : X → ℝ → ℝ) (f : X → ℝ) :
    subjectiveDetectionProb μ s π d f = ∫ x in s, d x (f x) * π x ∂μ := by rfl

section ProbBounds

variable {μ : Measure X} {s : Set X} {π : X → ℝ} {d : X → ℝ → ℝ} {f : X → ℝ}

/-- Integrability of `x ↦ d x (f x) * π x` on `s` whenever `π` is a target density, `d` is a
detection function, `f ≥ 0` on `s`, and `x ↦ d x (f x)` is a.e. strongly measurable on
`μ.restrict s`. -/
theorem integrableOn_detection_mul (hπ : IsTargetDensityOn μ s π) (hd : IsDetectionFunctionOn s d)
    (hf : ∀ x ∈ s, 0 ≤ f x) (hm : AEStronglyMeasurable (fun x ↦ d x (f x)) (μ.restrict s)) :
    IntegrableOn (fun x ↦ d x (f x) * π x) s μ := by
  refine hπ.integrable_restrict.mono' (hm.mul hπ.integrable_restrict.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ s
  · obtain ⟨hd0, hd1⟩ := hd.1 x hx (f x) (hf x hx)
    rw [Real.norm_of_nonneg (mul_nonneg hd0 (hπ.1 x hx))]
    exact mul_le_of_le_one_left (hπ.1 x hx) hd1
  · simp [hπ.2.1 x hx]

/-- Nonnegativity `0 ≤ subjectiveDetectionProb μ s π d f`. -/
theorem subjectiveDetectionProb_nonneg (hπ : IsTargetDensityOn μ s π)
    (hd : IsDetectionFunctionOn s d) (hf : ∀ x ∈ s, 0 ≤ f x) :
    0 ≤ subjectiveDetectionProb μ s π d f :=
  integral_nonneg fun x ↦ by
    by_cases hx : x ∈ s; exacts [mul_nonneg (hd.1 x hx (f x) (hf x hx)).1 (hπ.1 x hx),
      by simp [hπ.2.1 x hx]]

/-- Upper bound `subjectiveDetectionProb μ s π d f ≤ 1`. -/
theorem subjectiveDetectionProb_le_one (hπ : IsTargetDensityOn μ s π)
    (hd : IsDetectionFunctionOn s d) (hf : ∀ x ∈ s, 0 ≤ f x) :
    subjectiveDetectionProb μ s π d f ≤ 1 := by
  by_cases hint : IntegrableOn (fun x ↦ d x (f x) * π x) s μ
  · rw [subjectiveDetectionProb, ← hπ.2.2.2]
    refine integral_mono hint hπ.integrable_restrict fun x ↦ ?_
    by_cases hx : x ∈ s
    · exact mul_le_of_le_one_left (hπ.1 x hx) (hd.1 x hx (f x) (hf x hx)).2
    · simp [hπ.2.1 x hx]
  · simp [subjectiveDetectionProb, integral_undef hint]

/-- Probability bounds `subjectiveDetectionProb μ s π d f ∈ [0, 1]`. -/
theorem subjectiveDetectionProb_mem_Icc (hπ : IsTargetDensityOn μ s π)
    (hd : IsDetectionFunctionOn s d) (hf : ∀ x ∈ s, 0 ≤ f x) :
    subjectiveDetectionProb μ s π d f ∈ Icc (0 : ℝ) 1 :=
  ⟨subjectiveDetectionProb_nonneg hπ hd hf, subjectiveDetectionProb_le_one hπ hd hf⟩

/-- Monotonicity of `subjectiveDetectionProb` with respect to pointwise effort on `s`. -/
theorem subjectiveDetectionProb_mono {f₁ f₂ : X → ℝ} (hπ : IsTargetDensityOn μ s π)
    (hd_mono : ∀ x ∈ s, MonotoneOn (d x) (Ici 0))
    (hf₁ : ∀ x ∈ s, 0 ≤ f₁ x) (hf₂ : ∀ x ∈ s, 0 ≤ f₂ x)
    (hint₁ : IntegrableOn (fun x ↦ d x (f₁ x) * π x) s μ)
    (hint₂ : IntegrableOn (fun x ↦ d x (f₂ x) * π x) s μ)
    (hle : ∀ x ∈ s, f₁ x ≤ f₂ x) :
    subjectiveDetectionProb μ s π d f₁ ≤ subjectiveDetectionProb μ s π d f₂ := by
  refine integral_mono hint₁ hint₂ fun x ↦ ?_
  by_cases hx : x ∈ s
  · exact mul_le_mul_of_nonneg_right
      (hd_mono x hx (hf₁ x hx) (hf₂ x hx) (hle x hx)) (hπ.1 x hx)
  · simp [hπ.2.1 x hx]

/-- Complement identity
`1 - subjectiveDetectionProb μ s π d f = ∫ x in s, (1 - d x (f x)) * π x ∂μ`. -/
theorem one_sub_subjectiveDetectionProb_eq (hπ : IsTargetDensityOn μ s π)
    (hint : IntegrableOn (fun x ↦ d x (f x) * π x) s μ) :
    1 - subjectiveDetectionProb μ s π d f = ∫ x in s, (1 - d x (f x)) * π x ∂μ := by
  conv_lhs =>
    rw [subjectiveDetectionProb_def, ← hπ.2.2.2, ← integral_sub hπ.integrable_restrict hint]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  ring

/-- Product measurability of `x ↦ d x y * π x` on `μ.restrict s` from `AEStronglyMeasurable` of
`x ↦ d x y` and target density `π`. -/
theorem aestronglyMeasurable_detection_mul_of_aestronglyMeasurable (hπ : IsTargetDensityOn μ s π)
    (hd : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y) (μ.restrict s)) :
    ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s) :=
  fun y hy ↦ (hd y hy).mul hπ.integrable_restrict.aestronglyMeasurable

/-- Product measurability of `x ↦ d x y * π x` on `μ.restrict s` for a spatially homogeneous
detection function `IsHomogeneousDetectionOn s d d₀`, without requiring `MeasurableSet s`. -/
theorem aestronglyMeasurable_detection_mul_of_homogeneous {d₀ : ℝ → ℝ}
    (hπ : IsTargetDensityOn μ s π) (hd_hom : IsHomogeneousDetectionOn s d d₀) :
    ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s) := by
  intro y hy
  have heq : (fun x ↦ d x y * π x) = fun x ↦ d₀ y * π x := by
    ext x; by_cases hx : x ∈ s
    · rw [isHomogeneousDetectionOn_iff.mp hd_hom x hx y hy]
    · simp [(isTargetDensityOn_iff.mp hπ).2.1 x hx]
  exact heq ▸ hπ.integrable_restrict.aestronglyMeasurable.const_mul (d₀ y)

/-- Automatic `AEStronglyMeasurable` of `x ↦ d x y * π x` on
`(Measure.count : Measure X).restrict s` over any countable discrete space. -/
theorem aestronglyMeasurable_detection_mul_count [MeasurableSingletonClass X] [Countable X]
    (s : Set X) (π : X → ℝ) (d : X → ℝ → ℝ) :
    ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) ((Measure.count : Measure X).restrict s) :=
  fun _ _ ↦ (measurable_of_countable _).aestronglyMeasurable

/-- Product measurability of `x ↦ (1 - exp (-w x * y)) * π x` on `μ.restrict s` for any sweep-rate
function `w` that is a.e. strongly measurable on `μ.restrict s`. -/
theorem aestronglyMeasurable_one_sub_exp_mul {w : X → ℝ} (hπ : IsTargetDensityOn μ s π)
    (hw : AEStronglyMeasurable w (μ.restrict s)) :
    ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ (1 - Real.exp (-w x * y)) * π x) (μ.restrict s) :=
  aestronglyMeasurable_detection_mul_of_aestronglyMeasurable hπ fun y _ ↦
    aestronglyMeasurable_const.sub
      (Real.continuous_exp.comp_aestronglyMeasurable (hw.neg.mul_const y))

/-- Right-continuous substitution measurability: if `d` is right-continuous in effort on `s` and
`x ↦ d x y * π x` is a.e. strongly measurable on `μ.restrict s` for every `y ≥ 0`, then
`x ↦ d x (f x) * π x` is a.e. strongly measurable on `μ.restrict s` for any allocation `f`. -/
theorem aestronglyMeasurable_detection_comp_mul (hπ : IsTargetDensityOn μ s π)
    (hd_rcont : ∀ x ∈ s, ∀ y ≥ 0, ContinuousWithinAt (d x) (Ici y) y)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    (hf : IsAllocationOn μ s f) :
    AEStronglyMeasurable (fun x ↦ d x (f x) * π x) (μ.restrict s) := by
  have hf_ae := (isAllocationOn_iff.mp hf).2.2.aestronglyMeasurable.aemeasurable
  let f₀ : X → ℝ := fun x ↦ max 0 (hf_ae.mk f x)
  have hf₀_meas : Measurable f₀ := measurable_const.max hf_ae.measurable_mk
  have hf₀_ae : f₀ =ᵐ[μ.restrict s] f :=
    hf_ae.ae_eq_mk.mono fun x hx ↦ by simp [f₀, ← hx, hf.nonneg x]
  have hidx_meas : ∀ k : ℕ, Measurable (fun x ↦ ⌊(2 : ℝ) ^ k * f₀ x⌋₊ + 1) := fun k ↦
    ((measurable_const.mul hf₀_meas).nat_floor).add_const 1
  have hval_nonneg : ∀ (k m : ℕ), (0 : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ k := fun _ _ ↦ by positivity
  have hmk : ∀ (k m : ℕ), ∃ g : X → ℝ, Measurable g ∧
      g =ᵐ[μ.restrict s] fun x ↦ d x ((m : ℝ) / (2 : ℝ) ^ k) * π x := fun k m ↦
    ⟨(hd_meas _ (hval_nonneg k m)).mk _, (hd_meas _ (hval_nonneg k m)).measurable_mk,
      (hd_meas _ (hval_nonneg k m)).ae_eq_mk.symm⟩
  choose gkm hgkm_meas hgkm_ae using hmk
  let gk : ℕ → X → ℝ := fun k x ↦ gkm k (⌊(2 : ℝ) ^ k * f₀ x⌋₊ + 1) x
  have hgk_meas : ∀ k, Measurable (gk k) := fun k ↦
    (measurable_from_prod_countable_left (f := fun p : X × ℕ ↦ gkm k p.2 p.1)
      fun m ↦ hgkm_meas k m).comp (measurable_id.prodMk (hidx_meas k))
  have hgk_ae : ∀ k, gk k =ᵐ[μ.restrict s]
      fun x ↦ d x (((⌊(2 : ℝ) ^ k * f x⌋₊ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) * π x := fun k ↦ by
    filter_upwards [ae_all_iff.mpr (hgkm_ae k), hf₀_ae] with x hx hfx
    change gkm k (⌊(2 : ℝ) ^ k * f₀ x⌋₊ + 1) x = _
    rw [hx (⌊(2 : ℝ) ^ k * f₀ x⌋₊ + 1), hfx]
  have htend : ∀ x : X, Tendsto (fun k : ℕ ↦
      d x (((⌊(2 : ℝ) ^ k * f x⌋₊ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) * π x) atTop
      (𝓝 (d x (f x) * π x)) := fun x ↦ by
    by_cases hx : x ∈ s
    · let yk : ℕ → ℝ := fun k ↦ ((⌊(2 : ℝ) ^ k * f x⌋₊ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k
      have hyk_ge : ∀ k, f x ≤ yk k := fun k ↦ by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        rw [le_div_iff₀ hpos, mul_comm]; push_cast [yk]
        exact (Nat.lt_floor_add_one _).le
      have hyk_le : ∀ k, yk k ≤ f x + 1 / (2 : ℝ) ^ k := fun k ↦ by
        have hfx0 : 0 ≤ f x := hf.nonneg x
        have hle : (⌊(2 : ℝ) ^ k * f x⌋₊ : ℝ) ≤ (2 : ℝ) ^ k * f x :=
          Nat.floor_le (by positivity)
        have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have hdiv : (⌊(2 : ℝ) ^ k * f x⌋₊ : ℝ) / (2 : ℝ) ^ k ≤ f x := by
          rw [div_le_iff₀ hpos]; linarith
        dsimp [yk]; push_cast; linarith [add_div (⌊(2 : ℝ) ^ k * f x⌋₊ : ℝ) 1 ((2 : ℝ) ^ k)]
      have hpow : Tendsto (fun k : ℕ ↦ 1 / (2 : ℝ) ^ k) atTop (𝓝 0) := by
        simpa [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
          (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
      have hyk_lim : Tendsto yk atTop (𝓝 (f x)) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using tendsto_const_nhds.add hpow) hyk_ge hyk_le
      have hyk_nhds : Tendsto yk atTop (𝓝[≥] f x) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hyk_lim
          (Eventually.of_forall hyk_ge)
      exact ((hd_rcont x hx (f x) (hf.nonneg x)).tendsto.comp hyk_nhds).mul_const (π x)
    · simp [(isTargetDensityOn_iff.mp hπ).2.1 x hx]
  refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
    (fun k ↦ (hgk_meas k).aestronglyMeasurable) ?_
  filter_upwards [ae_all_iff.mpr hgk_ae] with x hx using (htend x).congr fun k ↦ (hx k).symm

/-- Right-continuous substitution integrability: `x ↦ d x (f x) * π x` is `μ`-integrable on `s`
for every allocation `f` when `d` is a right-continuous detection function on `s`. -/
theorem integrableOn_detection_comp_mul (hπ : IsTargetDensityOn μ s π)
    (hd : IsDetectionFunctionOn s d)
    (hd_rcont : ∀ x ∈ s, ∀ y ≥ 0, ContinuousWithinAt (d x) (Ici y) y)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    (hf : IsAllocationOn μ s f) :
    IntegrableOn (fun x ↦ d x (f x) * π x) s μ := by
  refine hπ.integrable_restrict.mono'
    (aestronglyMeasurable_detection_comp_mul hπ hd_rcont hd_meas hf)
    (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ s
  · obtain ⟨hd0, hd1⟩ := (isDetectionFunctionOn_iff.mp hd).1 x hx (f x) (hf.nonneg x)
    rw [Real.norm_of_nonneg (mul_nonneg hd0 (hπ.nonneg x))]
    exact mul_le_of_le_one_left (hπ.nonneg x) hd1
  · simp [(isTargetDensityOn_iff.mp hπ).2.1 x hx]

/-- Concavity of `subjectiveDetectionProb` over the cone of search allocations whenever `d x` is
right-continuous and concave on `[0, ∞)` for every `x ∈ s`. -/
theorem subjectiveDetectionProb_concave_combo {f₁ f₂ : X → ℝ} (hπ : IsTargetDensityOn μ s π)
    (hd : IsDetectionFunctionOn s d) (hd_conc : ∀ x ∈ s, ConcaveOn ℝ (Ici 0) (d x))
    (hd_rcont : ∀ x ∈ s, ∀ y ≥ 0, ContinuousWithinAt (d x) (Ici y) y)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    (hf₁ : IsAllocationOn μ s f₁) (hf₂ : IsAllocationOn μ s f₂) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    w * subjectiveDetectionProb μ s π d f₁ + (1 - w) * subjectiveDetectionProb μ s π d f₂ ≤
      subjectiveDetectionProb μ s π d (w • f₁ + (1 - w) • f₂) := by
  have hint₁ := integrableOn_detection_comp_mul hπ hd hd_rcont hd_meas hf₁
  have hint₂ := integrableOn_detection_comp_mul hπ hd hd_rcont hd_meas hf₂
  have hint_c := integrableOn_detection_comp_mul hπ hd hd_rcont hd_meas (hf₁.convex_combo hf₂ hw)
  rw [subjectiveDetectionProb_def, subjectiveDetectionProb_def, subjectiveDetectionProb_def,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hint₁.const_mul w) (hint₂.const_mul (1 - w))]
  refine integral_mono ((hint₁.const_mul w).add (hint₂.const_mul (1 - w))) hint_c fun x ↦ ?_
  by_cases hx : x ∈ s
  · have hconc := (hd_conc x hx).2 (hf₁.1 x hx) (hf₂.1 x hx) hw.1 (sub_nonneg.mpr hw.2) (by ring)
    have hmul := mul_le_mul_of_nonneg_right hconc (hπ.1 x hx)
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hconc hmul ⊢
    linarith
  · simp [hπ.2.1 x hx]

end ProbBounds

/-- Cumulative effort schedule `E`: nonnegative and monotone on `[0, ∞)` and strictly positive on
`(0, ∞)`. -/
@[expose] def IsEffortSchedule (E : ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, 0 ≤ E t) ∧ MonotoneOn E (Ici 0) ∧ ∀ t > 0, 0 < E t

/-- Definitional unfolding of `IsEffortSchedule`. -/
theorem isEffortSchedule_def (E : ℝ → ℝ) :
    IsEffortSchedule E = ((∀ t ≥ 0, 0 ≤ E t) ∧ MonotoneOn E (Ici 0) ∧ ∀ t > 0, 0 < E t) := by
  rfl

@[simp, grind =] lemma isEffortSchedule_iff {E : ℝ → ℝ} :
    IsEffortSchedule E ↔ (∀ t ≥ 0, 0 ≤ E t) ∧ MonotoneOn E (Ici 0) ∧ ∀ t > 0, 0 < E t := by
  exact Iff.rfl

/-- Cumulative search plan `φ` on `(μ, s)`: valid allocation at each `t ≥ 0` and nondecreasing in
`t` at every `x ∈ s`. -/
@[expose] def IsSearchPlanOn (μ : Measure X) (s : Set X) (φ : X → ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, IsAllocationOn μ s (fun x ↦ φ x t)) ∧ ∀ x ∈ s, MonotoneOn (φ x) (Ici 0)

/-- Definitional unfolding of `IsSearchPlanOn`. -/
theorem isSearchPlanOn_def (μ : Measure X) (s : Set X) (φ : X → ℝ → ℝ) :
    IsSearchPlanOn μ s φ =
      ((∀ t ≥ 0, IsAllocationOn μ s (fun x ↦ φ x t)) ∧ ∀ x ∈ s, MonotoneOn (φ x) (Ici 0)) := by
  rfl

@[simp, grind =] lemma isSearchPlanOn_iff {μ : Measure X} {s : Set X} {φ : X → ℝ → ℝ} :
    IsSearchPlanOn μ s φ ↔
      (∀ t ≥ 0, IsAllocationOn μ s (fun x ↦ φ x t)) ∧ ∀ x ∈ s, MonotoneOn (φ x) (Ici 0) := by
  exact Iff.rfl

/-- Convex-combination closure for cumulative search plans on `(μ, s)`. -/
theorem IsSearchPlanOn.convex_combo {μ : Measure X} {s : Set X} {φ₁ φ₂ : X → ℝ → ℝ}
    (hφ₁ : IsSearchPlanOn μ s φ₁) (hφ₂ : IsSearchPlanOn μ s φ₂) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    IsSearchPlanOn μ s (w • φ₁ + (1 - w) • φ₂) :=
  ⟨fun t ht ↦ (hφ₁.1 t ht).convex_combo (hφ₂.1 t ht) hw,
    fun x hx _ ht₁ _ ht₂ hle ↦ add_le_add (mul_le_mul_of_nonneg_left (hφ₁.2 x hx ht₁ ht₂ hle) hw.1)
      (mul_le_mul_of_nonneg_left (hφ₂.2 x hx ht₁ ht₂ hle) (sub_nonneg.mpr hw.2))⟩

/-- Membership in the cumulative plan class `Φ(E)` matching effort budget `E t` at every `t ≥ 0`. -/
@[expose] def InPlanClass (μ : Measure X) (s : Set X) (E : ℝ → ℝ) (φ : X → ℝ → ℝ) : Prop :=
  IsSearchPlanOn μ s φ ∧ ∀ t ≥ 0, effortCost μ s (fun x ↦ φ x t) = E t

/-- Definitional unfolding of `InPlanClass`. -/
theorem inPlanClass_def (μ : Measure X) (s : Set X) (E : ℝ → ℝ) (φ : X → ℝ → ℝ) :
    InPlanClass μ s E φ =
      (IsSearchPlanOn μ s φ ∧ ∀ t ≥ 0, effortCost μ s (fun x ↦ φ x t) = E t) := by rfl

@[simp, grind =] lemma inPlanClass_iff {μ : Measure X} {s : Set X} {E : ℝ → ℝ} {φ : X → ℝ → ℝ} :
    InPlanClass μ s E φ ↔
      IsSearchPlanOn μ s φ ∧ ∀ t ≥ 0, effortCost μ s (fun x ↦ φ x t) = E t := by exact Iff.rfl

/-- Convex-combination closure for `InPlanClass μ s E`. -/
theorem InPlanClass.convex_combo {μ : Measure X} {s : Set X} {E : ℝ → ℝ} {φ₁ φ₂ : X → ℝ → ℝ}
    (hφ₁ : InPlanClass μ s E φ₁) (hφ₂ : InPlanClass μ s E φ₂) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    InPlanClass μ s E (w • φ₁ + (1 - w) • φ₂) := by
  refine ⟨hφ₁.1.convex_combo hφ₂.1 hw, fun t ht ↦ ?_⟩
  change effortCost μ s (w • (fun x ↦ φ₁ x t) + (1 - w) • (fun x ↦ φ₂ x t)) = E t
  rw [effortCost_convex_combo (hφ₁.1.1 t ht) (hφ₂.1.1 t ht) w, hφ₁.2 t ht, hφ₂.2 t ht]
  ring

/-- Prior-proportional cumulative search plan `(x, t) ↦ E t * π x` belongs to `InPlanClass μ s E`
whenever `π` is a target density and `E` is nonnegative and monotone on `[0, ∞)`. -/
theorem inPlanClass_mul_targetDensity {μ : Measure X} {s : Set X} {π : X → ℝ} {E : ℝ → ℝ}
    (hπ : IsTargetDensityOn μ s π) (hE_nn : ∀ t ≥ 0, 0 ≤ E t) (hE_mono : MonotoneOn E (Ici 0)) :
    InPlanClass μ s E (fun x t ↦ E t * π x) := by
  refine ⟨⟨fun t ht ↦ hπ.isAllocationOn.smul (hE_nn t ht),
    fun x hx _ ht₁ _ ht₂ hle ↦ mul_le_mul_of_nonneg_right (hE_mono ht₁ ht₂ hle) (hπ.1 x hx)⟩,
    fun t _ ↦ ?_⟩
  rw [effortCost_def, integral_const_mul, hπ.2.2.2, mul_one]

/-- Nonemptiness of `{φ | InPlanClass μ s E φ}` whenever `(μ, s)` admits a target density `π` and
`E` is nonnegative and monotone on `[0, ∞)`. -/
theorem nonempty_inPlanClass {μ : Measure X} {s : Set X} {π : X → ℝ} {E : ℝ → ℝ}
    (hπ : IsTargetDensityOn μ s π) (hE_nn : ∀ t ≥ 0, 0 ≤ E t) (hE_mono : MonotoneOn E (Ici 0)) :
    {φ | InPlanClass μ s E φ}.Nonempty :=
  ⟨fun x t ↦ E t * π x, inPlanClass_mul_targetDensity hπ hE_nn hE_mono⟩

/-- Uniformly optimal search plan in `InPlanClass μ s E`: maximizes `subjectiveDetectionProb` at
every horizon `t ≥ 0` simultaneously over `InPlanClass μ s E`. -/
@[expose] def IsUniformlyOptimalPlan (μ : Measure X) (s : Set X) (π : X → ℝ) (d : X → ℝ → ℝ)
    (E : ℝ → ℝ) (φStar : X → ℝ → ℝ) : Prop :=
  InPlanClass μ s E φStar ∧
    ∀ φ, InPlanClass μ s E φ →
      ∀ t ≥ 0, subjectiveDetectionProb μ s π d (fun x ↦ φ x t) ≤
        subjectiveDetectionProb μ s π d (fun x ↦ φStar x t)

/-- Definitional unfolding of `IsUniformlyOptimalPlan`. -/
theorem isUniformlyOptimalPlan_def (μ : Measure X) (s : Set X) (π : X → ℝ) (d : X → ℝ → ℝ)
    (E : ℝ → ℝ) (φStar : X → ℝ → ℝ) :
    IsUniformlyOptimalPlan μ s π d E φStar =
      (InPlanClass μ s E φStar ∧ ∀ φ, InPlanClass μ s E φ →
        ∀ t ≥ 0, subjectiveDetectionProb μ s π d (fun x ↦ φ x t) ≤
          subjectiveDetectionProb μ s π d (fun x ↦ φStar x t)) := by rfl

@[simp, grind =] lemma isUniformlyOptimalPlan_iff {μ : Measure X} {s : Set X} {π : X → ℝ}
    {d : X → ℝ → ℝ} {E : ℝ → ℝ} {φStar : X → ℝ → ℝ} :
    IsUniformlyOptimalPlan μ s π d E φStar ↔
      InPlanClass μ s E φStar ∧ ∀ φ, InPlanClass μ s E φ →
        ∀ t ≥ 0, subjectiveDetectionProb μ s π d (fun x ↦ φ x t) ≤
          subjectiveDetectionProb μ s π d (fun x ↦ φStar x t) := by exact Iff.rfl

/-- Static-to-dynamic reduction: when `d` is a nondecreasing, right-continuous detection function
with `AEStronglyMeasurable` slices against `π` and `E` is nonnegative and monotone on `[0, ∞)`, a
feasible plan `φStar ∈ InPlanClass μ s E` is uniformly optimal in `InPlanClass μ s E` if and only
if `φStar (·, t)` maximizes `subjectiveDetectionProb` over all static allocations `f` with
`effortCost μ s f ≤ E t` at every `t ≥ 0`. -/
theorem isUniformlyOptimalPlan_iff_forall_allocation {μ : Measure X} {s : Set X} {π : X → ℝ}
    {d : X → ℝ → ℝ} {E : ℝ → ℝ} {φStar : X → ℝ → ℝ} (hπ : IsTargetDensityOn μ s π)
    (hd : IsDetectionFunctionOn s d) (hd_mono : ∀ x ∈ s, MonotoneOn (d x) (Ici 0))
    (hd_rcont : ∀ x ∈ s, ∀ y ≥ 0, ContinuousWithinAt (d x) (Ici y) y)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    (hE_nn : ∀ t ≥ 0, 0 ≤ E t) (hE_mono : MonotoneOn E (Ici 0))
    (hφStar : InPlanClass μ s E φStar) :
    IsUniformlyOptimalPlan μ s π d E φStar ↔
      ∀ t ≥ 0, ∀ f, IsAllocationOn μ s f → effortCost μ s f ≤ E t →
        subjectiveDetectionProb μ s π d f ≤
          subjectiveDetectionProb μ s π d (fun x ↦ φStar x t) := by
  refine ⟨fun hopt t₀ ht₀ f hf hcost ↦ ?_,
    fun hstat ↦ ⟨hφStar, fun φ hφ t ht ↦ hstat t ht (fun x ↦ φ x t) (hφ.1.1 t ht) (hφ.2 t ht).le⟩⟩
  rcases (hE_nn t₀ ht₀).eq_or_lt with hE0 | hE_pos
  · have hc0 : effortCost μ s f = 0 := le_antisymm (hcost.trans_eq hE0.symm) (effortCost_nonneg hf)
    have hf_ae : f =ᵐ[μ.restrict s] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hf.nonneg) hf.2.2).mp hc0
    have hd_ae : (fun x ↦ d x (f x) * π x) =ᵐ[μ.restrict s] fun _ ↦ (0 : ℝ) :=
      hf_ae.mono fun x hx ↦ by
        by_cases hxs : x ∈ s
        · simp [hx, hd.2 x hxs]
        · simp [hπ.2.1 x hxs]
    rw [subjectiveDetectionProb_def, integral_congr_ae hd_ae]
    simpa using subjectiveDetectionProb_nonneg hπ hd (hopt.1.1.1 t₀ ht₀).1
  · let rem : ℝ := E t₀ - effortCost μ s f
    have hrem : 0 ≤ rem := sub_nonneg.mpr hcost
    let fTilde : X → ℝ := f + rem • π
    have hfT : IsAllocationOn μ s fTilde := hf.add (hπ.isAllocationOn.smul hrem)
    have hfT_cost : effortCost μ s fTilde = E t₀ := by
      change ∫ x in s, (f x + rem * π x) ∂μ = E t₀
      rw [integral_add hf.2.2 (hπ.integrable_restrict.const_mul rem), integral_const_mul, hπ.2.2.2]
      dsimp [rem]; linarith [effortCost_def μ s f]
    have hP_le : subjectiveDetectionProb μ s π d f ≤ subjectiveDetectionProb μ s π d fTilde := by
      refine integral_mono (integrableOn_detection_comp_mul hπ hd hd_rcont hd_meas hf)
        (integrableOn_detection_comp_mul hπ hd hd_rcont hd_meas hfT) fun x ↦ ?_
      by_cases hxs : x ∈ s
      · exact mul_le_mul_of_nonneg_right (hd_mono x hxs (hf.1 x hxs) (hfT.1 x hxs)
          (le_add_of_nonneg_right (mul_nonneg hrem (hπ.1 x hxs)))) (hπ.1 x hxs)
      · simp [hπ.2.1 x hxs]
    let φ : X → ℝ → ℝ := fun x t ↦ (E t / E t₀) * fTilde x
    have hφ_in : InPlanClass μ s E φ := by
      refine ⟨⟨fun t ht ↦ hfT.smul (div_nonneg (hE_nn t ht) hE_pos.le),
        fun x hx _ ht₁ _ ht₂ hle ↦ mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (hE_mono ht₁ ht₂ hle) hE_pos.le) (hfT.1 x hx)⟩,
        fun t _ ↦ ?_⟩
      change ∫ x in s, (E t / E t₀) * fTilde x ∂μ = E t
      rw [integral_const_mul, ← effortCost_def, hfT_cost, div_mul_cancel₀ _ hE_pos.ne']
    have hφ_t₀ : (fun x ↦ φ x t₀) = fTilde := by
      ext x; dsimp [φ]; rw [div_self hE_pos.ne', one_mul]
    exact hP_le.trans (hφ_t₀ ▸ hopt.2 φ hφ_in t₀ ht₀)

/-- Exact-budget variant of `isUniformlyOptimalPlan_iff_forall_allocation`: under the same
assumptions, uniform optimality is equivalent to static optimality over all allocations `f` with
`effortCost μ s f = E t` at every `t ≥ 0`. -/
theorem isUniformlyOptimalPlan_iff_forall_allocation_eq {μ : Measure X} {s : Set X} {π : X → ℝ}
    {d : X → ℝ → ℝ} {E : ℝ → ℝ} {φStar : X → ℝ → ℝ} (hπ : IsTargetDensityOn μ s π)
    (hd : IsDetectionFunctionOn s d) (hd_mono : ∀ x ∈ s, MonotoneOn (d x) (Ici 0))
    (hd_rcont : ∀ x ∈ s, ∀ y ≥ 0, ContinuousWithinAt (d x) (Ici y) y)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    (hE_nn : ∀ t ≥ 0, 0 ≤ E t) (hE_mono : MonotoneOn E (Ici 0))
    (hφStar : InPlanClass μ s E φStar) :
    IsUniformlyOptimalPlan μ s π d E φStar ↔
      ∀ t ≥ 0, ∀ f, IsAllocationOn μ s f → effortCost μ s f = E t →
        subjectiveDetectionProb μ s π d f ≤
          subjectiveDetectionProb μ s π d (fun x ↦ φStar x t) := by
  rw [isUniformlyOptimalPlan_iff_forall_allocation hπ hd hd_mono hd_rcont hd_meas hE_nn hE_mono
    hφStar]
  refine ⟨fun h t ht f hf heq ↦ h t ht f hf heq.le, fun h t ht f hf hle ↦ ?_⟩
  let rem : ℝ := E t - effortCost μ s f
  have hrem : 0 ≤ rem := sub_nonneg.mpr hle
  let fTilde : X → ℝ := f + rem • π
  have hfT : IsAllocationOn μ s fTilde := hf.add (hπ.isAllocationOn.smul hrem)
  have hfT_cost : effortCost μ s fTilde = E t := by
    change ∫ x in s, (f x + rem * π x) ∂μ = E t
    rw [integral_add hf.2.2 (hπ.integrable_restrict.const_mul rem), integral_const_mul, hπ.2.2.2]
    dsimp [rem]; linarith [effortCost_def μ s f]
  have hP_le : subjectiveDetectionProb μ s π d f ≤ subjectiveDetectionProb μ s π d fTilde := by
    refine integral_mono (integrableOn_detection_comp_mul hπ hd hd_rcont hd_meas hf)
      (integrableOn_detection_comp_mul hπ hd hd_rcont hd_meas hfT) fun x ↦ ?_
    by_cases hxs : x ∈ s
    · exact mul_le_mul_of_nonneg_right (hd_mono x hxs (hf.1 x hxs) (hfT.1 x hxs)
        (le_add_of_nonneg_right (mul_nonneg hrem (hπ.1 x hxs)))) (hπ.1 x hxs)
    · simp [hπ.2.1 x hxs]
  exact hP_le.trans (h t ht fTilde hfT hfT_cost)

end SearchPlans

/-! ### Bayesian posterior densities and additional effort -/

section Posterior

variable {X : Type*} [MeasurableSpace X]

/-- Non-detection probability denominator `Z_T := ∫ x in s, (1 - d x (φ x T)) * π x ∂μ` at
horizon `T`. -/
@[expose] noncomputable def posteriorDenom (μ : Measure X) (s : Set X) (π : X → ℝ)
    (d : X → ℝ → ℝ) (φ : X → ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ x in s, (1 - d x (φ x T)) * π x ∂μ

/-- Definitional unfolding of `posteriorDenom`. -/
theorem posteriorDenom_def (μ : Measure X) (s : Set X) (π : X → ℝ) (d : X → ℝ → ℝ)
    (φ : X → ℝ → ℝ) (T : ℝ) :
    posteriorDenom μ s π d φ T = ∫ x in s, (1 - d x (φ x T)) * π x ∂μ := by rfl

/-- Relation `posteriorDenom μ s π d φ T = 1 - subjectiveDetectionProb μ s π d (fun x ↦ φ x T)`.
-/
theorem posteriorDenom_eq_one_sub {μ : Measure X} {s : Set X} {π : X → ℝ}
    {d : X → ℝ → ℝ} {φ : X → ℝ → ℝ} {T : ℝ} (hπ : IsTargetDensityOn μ s π)
    (hint : IntegrableOn (fun x ↦ d x (φ x T) * π x) s μ) :
    posteriorDenom μ s π d φ T = 1 - subjectiveDetectionProb μ s π d (fun x ↦ φ x T) := by
  rw [posteriorDenom_def, one_sub_subjectiveDetectionProb_eq hπ hint]

/-- Nonnegativity of `posteriorDenom μ s π d φ T`. -/
theorem posteriorDenom_nonneg {μ : Measure X} {s : Set X} {π : X → ℝ} {d : X → ℝ → ℝ}
    {φ : X → ℝ → ℝ} {T : ℝ} (hπ : IsTargetDensityOn μ s π)
    (hd : IsDetectionFunctionOn s d) (hφ : ∀ x ∈ s, 0 ≤ φ x T)
    (hint : IntegrableOn (fun x ↦ d x (φ x T) * π x) s μ) :
    0 ≤ posteriorDenom μ s π d φ T := by
  rw [posteriorDenom_eq_one_sub hπ hint]
  exact sub_nonneg.mpr (subjectiveDetectionProb_le_one hπ hd hφ)

/-- Upper bound `posteriorDenom μ s π d φ T ≤ 1`. -/
theorem posteriorDenom_le_one {μ : Measure X} {s : Set X} {π : X → ℝ} {d : X → ℝ → ℝ}
    {φ : X → ℝ → ℝ} {T : ℝ} (hπ : IsTargetDensityOn μ s π)
    (hd : IsDetectionFunctionOn s d) (hφ : ∀ x ∈ s, 0 ≤ φ x T)
    (hint : IntegrableOn (fun x ↦ d x (φ x T) * π x) s μ) :
    posteriorDenom μ s π d φ T ≤ 1 := by
  rw [posteriorDenom_eq_one_sub hπ hint]
  exact sub_le_self 1 (subjectiveDetectionProb_nonneg hπ hd hφ)

/-- Bayesian posterior target density given non-detection by horizon `T`:
`((1 - d x (φ x T)) * π x) / posteriorDenom μ s π d φ T`. -/
@[expose] noncomputable def posteriorDensity (μ : Measure X) (s : Set X) (π : X → ℝ)
    (d : X → ℝ → ℝ) (φ : X → ℝ → ℝ) (T : ℝ) (x : X) : ℝ :=
  ((1 - d x (φ x T)) * π x) / posteriorDenom μ s π d φ T

/-- Definitional unfolding of `posteriorDensity`. -/
theorem posteriorDensity_def (μ : Measure X) (s : Set X) (π : X → ℝ) (d : X → ℝ → ℝ)
    (φ : X → ℝ → ℝ) (T : ℝ) (x : X) :
    posteriorDensity μ s π d φ T x =
      ((1 - d x (φ x T)) * π x) / posteriorDenom μ s π d φ T := by rfl

/-- Evaluation of `posteriorDensity`. -/
@[simp, grind =]
theorem posteriorDensity_apply (μ : Measure X) (s : Set X) (π : X → ℝ) (d : X → ℝ → ℝ)
    (φ : X → ℝ → ℝ) (T : ℝ) (x : X) :
    posteriorDensity μ s π d φ T x =
      ((1 - d x (φ x T)) * π x) / posteriorDenom μ s π d φ T := by rfl

/-- Nonnegativity of `posteriorDensity μ s π d φ T x`. -/
theorem posteriorDensity_nonneg {μ : Measure X} {s : Set X} {π : X → ℝ}
    {d : X → ℝ → ℝ} {φ : X → ℝ → ℝ} {T : ℝ} (hπ : IsTargetDensityOn μ s π)
    (hd : IsDetectionFunctionOn s d) (hφ : ∀ x ∈ s, 0 ≤ φ x T)
    (hint : IntegrableOn (fun x ↦ d x (φ x T) * π x) s μ) (x : X) :
    0 ≤ posteriorDensity μ s π d φ T x := by
  rw [posteriorDensity_apply]
  refine div_nonneg ?_ (posteriorDenom_nonneg hπ hd hφ hint)
  by_cases hx : x ∈ s
  · exact mul_nonneg (sub_nonneg.mpr (hd.1 x hx (φ x T) (hφ x hx)).2) (hπ.1 x hx)
  · simp [hπ.2.1 x hx]

omit [MeasurableSpace X] in
/-- Additional effort density `φ x (T + t) - φ x T` accumulated on `[T, T + t]`. -/
@[expose] def additionalEffort (φ : X → ℝ → ℝ) (T t : ℝ) (x : X) : ℝ :=
  φ x (T + t) - φ x T

omit [MeasurableSpace X] in
/-- Definitional unfolding of `additionalEffort`. -/
theorem additionalEffort_def (φ : X → ℝ → ℝ) (T t : ℝ) (x : X) :
    additionalEffort φ T t x = φ x (T + t) - φ x T := by rfl

omit [MeasurableSpace X] in
/-- Evaluation of `additionalEffort`. -/
@[simp, grind =]
theorem additionalEffort_apply (φ : X → ℝ → ℝ) (T t : ℝ) (x : X) :
    additionalEffort φ T t x = φ x (T + t) - φ x T := by rfl

omit [MeasurableSpace X] in
/-- Additional effort over a zero time increment vanishes. -/
theorem additionalEffort_zero (φ : X → ℝ → ℝ) (T : ℝ) (x : X) :
    additionalEffort φ T 0 x = 0 := by
  simp [additionalEffort_apply]

/-- Nonnegativity of additional effort for a search plan on `s` when `0 ≤ T` and `0 ≤ t`. -/
theorem additionalEffort_nonneg {μ : Measure X} {s : Set X} {φ : X → ℝ → ℝ}
    (hφ : IsSearchPlanOn μ s φ) {x : X} (hx : x ∈ s) {T t : ℝ} (hT : 0 ≤ T)
    (ht : 0 ≤ t) :
    0 ≤ additionalEffort φ T t x :=
  sub_nonneg.mpr (hφ.2 x hx hT (add_nonneg hT ht) (le_add_of_nonneg_right ht))

/-- Additional effort over `[T, T + t]` (`0 ≤ T`, `0 ≤ t`) of a search plan is a valid search
allocation on `(μ, s)`. -/
theorem isAllocationOn_additionalEffort {μ : Measure X} {s : Set X} {φ : X → ℝ → ℝ}
    (hφ : IsSearchPlanOn μ s φ) {T t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t) :
    IsAllocationOn μ s (additionalEffort φ T t) := by
  have h1 := hφ.1 (T + t) (add_nonneg hT ht)
  have h0 := hφ.1 T hT
  refine ⟨fun x hx ↦ additionalEffort_nonneg hφ hx hT ht,
    fun x hx ↦ by simp [additionalEffort_apply, h1.2.1 x hx, h0.2.1 x hx],
    h1.2.2.sub h0.2.2⟩

/-- Total effort cost of additional effort over `[T, T + t]` equals the difference of total
effort costs. -/
theorem effortCost_additionalEffort {μ : Measure X} {s : Set X} {φ : X → ℝ → ℝ}
    (hφ : IsSearchPlanOn μ s φ) {T t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t) :
    effortCost μ s (additionalEffort φ T t) =
      effortCost μ s (fun x ↦ φ x (T + t)) - effortCost μ s (fun x ↦ φ x T) :=
  integral_sub (hφ.1 (T + t) (add_nonneg hT ht)).2.2 (hφ.1 T hT).2.2

end Posterior

/-! ### Discrete (`Measure.count`) and finite-set bridges -/

section DiscreteCount

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

private lemma restrict_count_eq_sum_dirac {s : Set X} (hs : s.Countable) :
    (Measure.count : Measure X).restrict s =
      Measure.sum (fun i : s ↦ (1 : ℝ≥0∞) • Measure.dirac (i : X)) := by
  ext t ht
  have hts : MeasurableSet (t ∩ s) := ht.inter hs.measurableSet
  rw [Measure.restrict_apply ht, Measure.count, Measure.sum_apply _ hts, Measure.sum_apply _ ht]
  simp only [one_smul, Measure.dirac_apply' _ ht, Measure.dirac_apply' _ hts]
  rw [tsum_subtype s (t.indicator 1)]
  congr 1 with x
  by_cases hxs : x ∈ s <;> by_cases hxt : x ∈ t <;> simp [hxs, hxt]

private lemma integrableOn_count_iff_of_countable {s : Set X} (hs : s.Countable) {f : X → ℝ} :
    IntegrableOn f s Measure.count ↔ Summable (fun x : s ↦ f x) := by
  have : Countable s := hs.to_subtype
  rw [IntegrableOn, restrict_count_eq_sum_dirac hs,
    integrable_sum_dirac_iff (fun _ ↦ ENNReal.one_ne_top)]
  simpa using (summable_abs_iff (f := fun x : s ↦ f x))

private lemma integral_count_of_countable {s : Set X} (hs : s.Countable) (g : X → ℝ) :
    ∫ x in s, g x ∂Measure.count = ∑' x : s, g x := by
  have : Countable s := hs.to_subtype
  rw [restrict_count_eq_sum_dirac hs, integral_sum_dirac (fun _ ↦ ENNReal.one_ne_top)]
  simp

/-- In a countable discrete space, `IntegrableOn f s Measure.count` is equivalent to
`Summable (fun x : s ↦ f x)`. -/
theorem integrableOn_count_iff [Countable X] {s : Set X} {f : X → ℝ} :
    IntegrableOn f s Measure.count ↔ Summable (fun x : s ↦ f x) :=
  integrableOn_count_iff_of_countable s.to_countable

/-- In a countable discrete space (such as `ℕ`), `effortCost Measure.count s f = ∑' x : s, f x`. -/
theorem effortCost_count [Countable X] (s : Set X) (f : X → ℝ) :
    effortCost Measure.count s f = ∑' x : s, f x :=
  integral_count_of_countable s.to_countable f

/-- In a countable discrete space (such as `ℕ`),
`subjectiveDetectionProb Measure.count s π d f = ∑' x : s, d x (f x) * π x`. -/
theorem subjectiveDetectionProb_count [Countable X] (s : Set X) (π : X → ℝ)
    (d : X → ℝ → ℝ) (f : X → ℝ) :
    subjectiveDetectionProb Measure.count s π d f = ∑' x : s, d x (f x) * π x :=
  integral_count_of_countable s.to_countable (fun x ↦ d x (f x) * π x)

/-- Automatic `Measure.count` integrability on any finite set `F : Finset X`. -/
theorem integrableOn_count_finset (F : Finset X) (f : X → ℝ) :
    IntegrableOn f (F : Set X) Measure.count :=
  (integrableOn_count_iff_of_countable F.countable_toSet).mpr Summable.of_finite

@[simp, grind =] theorem effortCost_count_finset (F : Finset X) (f : X → ℝ) :
    effortCost Measure.count (F : Set X) f = ∑ x ∈ F, f x := by
  rw [effortCost, integral_count_of_countable F.countable_toSet f, Finset.tsum_subtype' F f]

@[simp, grind =] theorem subjectiveDetectionProb_count_finset (F : Finset X) (π : X → ℝ)
    (d : X → ℝ → ℝ) (f : X → ℝ) :
    subjectiveDetectionProb Measure.count (F : Set X) π d f = ∑ x ∈ F, d x (f x) * π x := by
  rw [subjectiveDetectionProb, integral_count_of_countable F.countable_toSet,
    Finset.tsum_subtype' F (fun x ↦ d x (f x) * π x)]

/-- Finite-set criterion for `IsAllocationOn` under `Measure.count`: integrability holds
automatically, leaving nonnegativity on `F` and vanishing outside `F`. -/
theorem isAllocationOn_count_finset_iff {F : Finset X} {f : X → ℝ} :
    IsAllocationOn Measure.count (F : Set X) f ↔
      (∀ x ∈ F, 0 ≤ f x) ∧ ∀ x ∉ F, f x = 0 := by
  simp [IsAllocationOn, integrableOn_count_finset F f]

/-- Finite-set criterion for `IsTargetDensityOn` under `Measure.count`: integrability holds
automatically and normalization reduces to `∑ x ∈ F, π x = 1`. -/
theorem isTargetDensityOn_count_finset_iff {F : Finset X} {π : X → ℝ} :
    IsTargetDensityOn Measure.count (F : Set X) π ↔
      (∀ x ∈ F, 0 ≤ π x) ∧ (∀ x ∉ F, π x = 0) ∧ ∑ x ∈ F, π x = 1 := by
  have hsum : ∫ x in (F : Set X), π x ∂Measure.count = ∑ x ∈ F, π x := effortCost_count_finset F π
  simp [IsTargetDensityOn, integrableOn_count_finset F π, hsum]

end DiscreteCount

end Optimization.OptimalSearch

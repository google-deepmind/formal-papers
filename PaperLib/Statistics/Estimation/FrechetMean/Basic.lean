module

public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.InformationTheory.Hamming

/-!
# Population and Empirical Fréchet Means and Medians in Metric Spaces

This module develops real-valued population and empirical $q$-Fréchet objective functions,
Fréchet medians ($q = 1$), and Fréchet means ($q = 2$) on pseudometric and metric spaces, together
with their global minimizer sets (`IsMinOn ... Set.univ`).

## Main declarations

- `PaperLib.ProbabilityTheory.frechetFunction`,
  `PaperLib.ProbabilityTheory.frechetMedianFunction`,
  `PaperLib.ProbabilityTheory.frechetMeanFunction`: population $q$-Fréchet, median ($q = 1$),
  and mean ($q = 2$) objective functions with respect to a measure $\mu$.
- `PaperLib.ProbabilityTheory.frechetSet`, `PaperLib.ProbabilityTheory.frechetMedianSet`,
  `PaperLib.ProbabilityTheory.frechetMeanSet`: sets of global minimizers of the population
  Fréchet objectives.
- `PaperLib.ProbabilityTheory.empiricalFrechetFunction`,
  `PaperLib.ProbabilityTheory.empiricalFrechetMedianFunction`,
  `PaperLib.ProbabilityTheory.empiricalFrechetMeanFunction`: finite-sample empirical $q$-Fréchet,
  median, and mean objective functions of an indexed family `x : ι → X`.
- `PaperLib.ProbabilityTheory.empiricalFrechetSet`,
  `PaperLib.ProbabilityTheory.empiricalFrechetMedianSet`,
  `PaperLib.ProbabilityTheory.empiricalFrechetMeanSet`: sets of global minimizers of the empirical
  Fréchet objectives.
- `PaperLib.ProbabilityTheory.frechetFunction_empiricalFiniteMeasure`,
  `PaperLib.ProbabilityTheory.frechetMedianSet_empiricalFiniteMeasure`,
  `PaperLib.ProbabilityTheory.frechetMeanSet_empiricalFiniteMeasure`: identification of the
  empirical Fréchet objectives and minimizer sets with the population ones evaluated at
  `TauCeti.Probability.empiricalFiniteMeasure`.
- `PaperLib.ProbabilityTheory.frechetSet_nonempty`,
  `PaperLib.ProbabilityTheory.empiricalFrechetSet_nonempty`: nonemptiness of population and
  empirical Fréchet minimizer sets on finite nonempty spaces.
- `PaperLib.ProbabilityTheory.frechetMedianSet_dirac`,
  `PaperLib.ProbabilityTheory.frechetMeanSet_dirac`: Dirac point-mass characterization in metric
  spaces.
- `PaperLib.ProbabilityTheory.frechetFunction_map_isometryEquiv`,
  `PaperLib.ProbabilityTheory.frechetMedianSet_map_isometryEquiv`,
  `PaperLib.ProbabilityTheory.frechetMeanSet_map_isometryEquiv`,
  `PaperLib.ProbabilityTheory.empiricalFrechetMeanSet_comp_isometryEquiv`: equivariance under
  isometric equivalences.
- `PaperLib.ProbabilityTheory.frechetMeanSet_rademacherMeasure`,
  `PaperLib.ProbabilityTheory.frechetMedianSet_rademacherMeasure`,
  `PaperLib.ProbabilityTheory.exists_metricSpace_fin_two_bool_empiricalFrechetMeanSet`: concrete
  witnesses separating mean and median on `ℝ` under `TauCeti.Probability.rademacherMeasure` and on
  the discrete binary cube `Fin 2 → Bool` equipped with the Hamming metric.

## References

* Francois G. Meyer, *Sharp Threshold for the Frechet Mean (or Median) of Inhomogeneous
  Erdos-Renyi Random Graphs*, arXiv:2201.11954 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set

namespace PaperLib.ProbabilityTheory

/-! ### Population Fréchet functions and minimizer sets -/

section Population

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]

/-- The population $q$-Fréchet objective function $x \mapsto \int d(x, y)^q \, d\mu(y)$ of a
measure `μ` on a pseudometric space `X`. -/
@[expose] def frechetFunction (μ : Measure X) (q : ℝ) (x : X) : ℝ := ∫ y, dist x y ^ q ∂μ

/-- Unfolding lemma for `PaperLib.ProbabilityTheory.frechetFunction`. -/
theorem frechetFunction_def (μ : Measure X) (q : ℝ) (x : X) :
    frechetFunction μ q x = ∫ y, dist x y ^ q ∂μ := rfl

/-- The population Fréchet median objective function $x \mapsto \int d(x, y) \, d\mu(y)$ of a
measure `μ` on a pseudometric space `X`. -/
@[expose] def frechetMedianFunction (μ : Measure X) (x : X) : ℝ := ∫ y, dist x y ∂μ

/-- Unfolding lemma for `PaperLib.ProbabilityTheory.frechetMedianFunction`. -/
theorem frechetMedianFunction_def (μ : Measure X) (x : X) :
    frechetMedianFunction μ x = ∫ y, dist x y ∂μ := rfl

/-- The population Fréchet mean objective function $x \mapsto \int d(x, y)^2 \, d\mu(y)$ of a
measure `μ` on a pseudometric space `X`. -/
@[expose] def frechetMeanFunction (μ : Measure X) (x : X) : ℝ := ∫ y, dist x y ^ 2 ∂μ

/-- Unfolding lemma for `PaperLib.ProbabilityTheory.frechetMeanFunction`. -/
theorem frechetMeanFunction_def (μ : Measure X) (x : X) :
    frechetMeanFunction μ x = ∫ y, dist x y ^ 2 ∂μ := rfl

/-- The population $q$-Fréchet set of global minimizers of `frechetFunction μ q`. -/
@[expose] def frechetSet (μ : Measure X) (q : ℝ) : Set X :=
  {x | IsMinOn (frechetFunction μ q) Set.univ x}

/-- Unfolding lemma for `PaperLib.ProbabilityTheory.frechetSet`. -/
theorem frechetSet_def (μ : Measure X) (q : ℝ) :
    frechetSet μ q = {x | IsMinOn (frechetFunction μ q) Set.univ x} := rfl

/-- The population Fréchet median set of global minimizers of `frechetMedianFunction μ`. -/
@[expose] def frechetMedianSet (μ : Measure X) : Set X :=
  {x | IsMinOn (frechetMedianFunction μ) Set.univ x}

/-- Unfolding lemma for `PaperLib.ProbabilityTheory.frechetMedianSet`. -/
theorem frechetMedianSet_def (μ : Measure X) :
    frechetMedianSet μ = {x | IsMinOn (frechetMedianFunction μ) Set.univ x} := rfl

/-- The population Fréchet mean set of global minimizers of `frechetMeanFunction μ`. -/
@[expose] def frechetMeanSet (μ : Measure X) : Set X :=
  {x | IsMinOn (frechetMeanFunction μ) Set.univ x}

/-- Unfolding lemma for `PaperLib.ProbabilityTheory.frechetMeanSet`. -/
theorem frechetMeanSet_def (μ : Measure X) :
    frechetMeanSet μ = {x | IsMinOn (frechetMeanFunction μ) Set.univ x} := rfl

/-- At exponent `q = 1`, `frechetFunction` agrees with `frechetMedianFunction`. -/
@[simp]
theorem frechetFunction_one (μ : Measure X) :
    frechetFunction μ 1 = frechetMedianFunction μ := by
  ext x; simp [frechetFunction_def, frechetMedianFunction_def]

/-- Pointwise form of `frechetFunction_one`. -/
theorem frechetFunction_one_apply (μ : Measure X) (x : X) :
    frechetFunction μ 1 x = frechetMedianFunction μ x := congrFun (frechetFunction_one μ) x

/-- At exponent `q = 2`, `frechetFunction` agrees with `frechetMeanFunction`. -/
@[simp]
theorem frechetFunction_two (μ : Measure X) :
    frechetFunction μ 2 = frechetMeanFunction μ := by
  ext x; simp [frechetFunction_def, frechetMeanFunction_def]

/-- Pointwise form of `frechetFunction_two`. -/
theorem frechetFunction_two_apply (μ : Measure X) (x : X) :
    frechetFunction μ 2 x = frechetMeanFunction μ x := congrFun (frechetFunction_two μ) x

/-- At exponent `q = 1`, `frechetSet` agrees with `frechetMedianSet`. -/
@[simp]
theorem frechetSet_one (μ : Measure X) : frechetSet μ 1 = frechetMedianSet μ := by
  simp [frechetSet_def, frechetMedianSet_def]

/-- At exponent `q = 2`, `frechetSet` agrees with `frechetMeanSet`. -/
@[simp]
theorem frechetSet_two (μ : Measure X) : frechetSet μ 2 = frechetMeanSet μ := by
  simp [frechetSet_def, frechetMeanSet_def]

/-- Membership characterization for `frechetSet`. -/
@[simp, grind =]
theorem mem_frechetSet_iff {μ : Measure X} {q : ℝ} {x : X} :
    x ∈ frechetSet μ q ↔ IsMinOn (frechetFunction μ q) Set.univ x := Iff.rfl

/-- Universal-inequality characterization of membership in `frechetSet`. -/
theorem mem_frechetSet_iff_forall_le {μ : Measure X} {q : ℝ} {x : X} :
    x ∈ frechetSet μ q ↔ ∀ z, frechetFunction μ q x ≤ frechetFunction μ q z := isMinOn_univ_iff

/-- Membership characterization for `frechetMedianSet`. -/
@[simp, grind =]
theorem mem_frechetMedianSet_iff {μ : Measure X} {x : X} :
    x ∈ frechetMedianSet μ ↔ IsMinOn (frechetMedianFunction μ) Set.univ x := Iff.rfl

/-- Universal-inequality characterization of membership in `frechetMedianSet`. -/
theorem mem_frechetMedianSet_iff_forall_le {μ : Measure X} {x : X} :
    x ∈ frechetMedianSet μ ↔ ∀ z, frechetMedianFunction μ x ≤ frechetMedianFunction μ z :=
  isMinOn_univ_iff

/-- Membership characterization for `frechetMeanSet`. -/
@[simp, grind =]
theorem mem_frechetMeanSet_iff {μ : Measure X} {x : X} :
    x ∈ frechetMeanSet μ ↔ IsMinOn (frechetMeanFunction μ) Set.univ x := Iff.rfl

/-- Universal-inequality characterization of membership in `frechetMeanSet`. -/
theorem mem_frechetMeanSet_iff_forall_le {μ : Measure X} {x : X} :
    x ∈ frechetMeanSet μ ↔ ∀ z, frechetMeanFunction μ x ≤ frechetMeanFunction μ z :=
  isMinOn_univ_iff

/-- Any two elements of `frechetSet μ q` achieve the same `frechetFunction` value. -/
theorem frechetFunction_eq_of_mem_frechetSet {μ : Measure X} {q : ℝ} {x y : X}
    (hx : x ∈ frechetSet μ q) (hy : y ∈ frechetSet μ q) :
    frechetFunction μ q x = frechetFunction μ q y :=
  le_antisymm (mem_frechetSet_iff_forall_le.mp hx y) (mem_frechetSet_iff_forall_le.mp hy x)

/-- The population $q$-Fréchet function is nonnegative everywhere. -/
theorem frechetFunction_nonneg (μ : Measure X) (q : ℝ) (x : X) : 0 ≤ frechetFunction μ q x :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg q

/-- The population Fréchet median function is nonnegative everywhere. -/
theorem frechetMedianFunction_nonneg (μ : Measure X) (x : X) : 0 ≤ frechetMedianFunction μ x :=
  integral_nonneg fun _ ↦ dist_nonneg

/-- The population Fréchet mean function is nonnegative everywhere. -/
theorem frechetMeanFunction_nonneg (μ : Measure X) (x : X) : 0 ≤ frechetMeanFunction μ x :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Under the zero measure, `frechetFunction` vanishes identically. -/
@[simp]
theorem frechetFunction_zero_measure (q : ℝ) (x : X) : frechetFunction (0 : Measure X) q x = 0 := by
  simp [frechetFunction_def]

/-- Under the zero measure, `frechetMedianFunction` vanishes identically. -/
@[simp]
theorem frechetMedianFunction_zero_measure (x : X) : frechetMedianFunction (0 : Measure X) x = 0 :=
  by simp [frechetMedianFunction_def]

/-- Under the zero measure, `frechetMeanFunction` vanishes identically. -/
@[simp]
theorem frechetMeanFunction_zero_measure (x : X) : frechetMeanFunction (0 : Measure X) x = 0 := by
  simp [frechetMeanFunction_def]

/-- Under the zero measure, every point belongs to `frechetSet`. -/
@[simp]
theorem frechetSet_zero_measure (q : ℝ) : frechetSet (0 : Measure X) q = Set.univ := by
  ext x; simp [isMinOn_univ_iff]

/-- Under the zero measure, every point belongs to `frechetMedianSet`. -/
@[simp]
theorem frechetMedianSet_zero_measure : frechetMedianSet (0 : Measure X) = Set.univ := by
  rw [← frechetSet_one, frechetSet_zero_measure]

/-- Under the zero measure, every point belongs to `frechetMeanSet`. -/
@[simp]
theorem frechetMeanSet_zero_measure : frechetMeanSet (0 : Measure X) = Set.univ := by
  rw [← frechetSet_two, frechetSet_zero_measure]
end Population

/-! ### Empirical Fréchet functions and minimizer sets -/

section Empirical

variable {ι ι' X : Type*} [Fintype ι] [Fintype ι'] [PseudoMetricSpace X]

/-- The empirical $q$-Fréchet objective function
$y \mapsto |\iota|^{-1} \sum_{k \in \iota} d(y, x_k)^q$ of a finite sample `x : ι → X`. -/
@[expose] def empiricalFrechetFunction (x : ι → X) (q : ℝ) (y : X) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, dist y (x k) ^ q

/-- Unfolding lemma for `PaperLib.ProbabilityTheory.empiricalFrechetFunction`. -/
theorem empiricalFrechetFunction_def (x : ι → X) (q : ℝ) (y : X) :
    empiricalFrechetFunction x q y = (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, dist y (x k) ^ q := rfl

/-- The empirical Fréchet median objective function
$y \mapsto |\iota|^{-1} \sum_{k \in \iota} d(y, x_k)$ of a finite sample `x : ι → X`. -/
@[expose] def empiricalFrechetMedianFunction (x : ι → X) (y : X) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, dist y (x k)

/-- Unfolding lemma for `PaperLib.ProbabilityTheory.empiricalFrechetMedianFunction`. -/
theorem empiricalFrechetMedianFunction_def (x : ι → X) (y : X) :
    empiricalFrechetMedianFunction x y = (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, dist y (x k) := rfl

/-- The empirical Fréchet mean objective function
$y \mapsto |\iota|^{-1} \sum_{k \in \iota} d(y, x_k)^2$ of a finite sample `x : ι → X`. -/
@[expose] def empiricalFrechetMeanFunction (x : ι → X) (y : X) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, dist y (x k) ^ 2

/-- Unfolding lemma for `PaperLib.ProbabilityTheory.empiricalFrechetMeanFunction`. -/
theorem empiricalFrechetMeanFunction_def (x : ι → X) (y : X) :
    empiricalFrechetMeanFunction x y = (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, dist y (x k) ^ 2 := rfl

/-- The empirical $q$-Fréchet set of global minimizers of `empiricalFrechetFunction x q`. -/
@[expose] def empiricalFrechetSet (x : ι → X) (q : ℝ) : Set X :=
  {y | IsMinOn (empiricalFrechetFunction x q) Set.univ y}

/-- Unfolding lemma for `PaperLib.ProbabilityTheory.empiricalFrechetSet`. -/
theorem empiricalFrechetSet_def (x : ι → X) (q : ℝ) :
    empiricalFrechetSet x q = {y | IsMinOn (empiricalFrechetFunction x q) Set.univ y} := rfl

/-- The empirical Fréchet median set of global minimizers of
`empiricalFrechetMedianFunction x`. -/
@[expose] def empiricalFrechetMedianSet (x : ι → X) : Set X :=
  {y | IsMinOn (empiricalFrechetMedianFunction x) Set.univ y}

/-- Unfolding lemma for `PaperLib.ProbabilityTheory.empiricalFrechetMedianSet`. -/
theorem empiricalFrechetMedianSet_def (x : ι → X) :
    empiricalFrechetMedianSet x = {y | IsMinOn (empiricalFrechetMedianFunction x) Set.univ y} := rfl

/-- The empirical Fréchet mean set of global minimizers of `empiricalFrechetMeanFunction x`. -/
@[expose] def empiricalFrechetMeanSet (x : ι → X) : Set X :=
  {y | IsMinOn (empiricalFrechetMeanFunction x) Set.univ y}

/-- Unfolding lemma for `PaperLib.ProbabilityTheory.empiricalFrechetMeanSet`. -/
theorem empiricalFrechetMeanSet_def (x : ι → X) :
    empiricalFrechetMeanSet x = {y | IsMinOn (empiricalFrechetMeanFunction x) Set.univ y} := rfl

/-- At exponent `q = 1`, `empiricalFrechetFunction` agrees with
`empiricalFrechetMedianFunction`. -/
@[simp]
theorem empiricalFrechetFunction_one (x : ι → X) :
    empiricalFrechetFunction x 1 = empiricalFrechetMedianFunction x := by
  ext y; simp [empiricalFrechetFunction_def, empiricalFrechetMedianFunction_def]

/-- Pointwise form of `empiricalFrechetFunction_one`. -/
theorem empiricalFrechetFunction_one_apply (x : ι → X) (y : X) :
    empiricalFrechetFunction x 1 y = empiricalFrechetMedianFunction x y :=
  congrFun (empiricalFrechetFunction_one x) y

/-- At exponent `q = 2`, `empiricalFrechetFunction` agrees with `empiricalFrechetMeanFunction`. -/
@[simp]
theorem empiricalFrechetFunction_two (x : ι → X) :
    empiricalFrechetFunction x 2 = empiricalFrechetMeanFunction x := by
  ext y; simp [empiricalFrechetFunction_def, empiricalFrechetMeanFunction_def]

/-- Pointwise form of `empiricalFrechetFunction_two`. -/
theorem empiricalFrechetFunction_two_apply (x : ι → X) (y : X) :
    empiricalFrechetFunction x 2 y = empiricalFrechetMeanFunction x y :=
  congrFun (empiricalFrechetFunction_two x) y

/-- At exponent `q = 1`, `empiricalFrechetSet` agrees with `empiricalFrechetMedianSet`. -/
@[simp]
theorem empiricalFrechetSet_one (x : ι → X) :
    empiricalFrechetSet x 1 = empiricalFrechetMedianSet x := by
  simp [empiricalFrechetSet_def, empiricalFrechetMedianSet_def]

/-- At exponent `q = 2`, `empiricalFrechetSet` agrees with `empiricalFrechetMeanSet`. -/
@[simp]
theorem empiricalFrechetSet_two (x : ι → X) :
    empiricalFrechetSet x 2 = empiricalFrechetMeanSet x := by
  simp [empiricalFrechetSet_def, empiricalFrechetMeanSet_def]

/-- Membership characterization for `empiricalFrechetSet`. -/
@[simp, grind =]
theorem mem_empiricalFrechetSet_iff {x : ι → X} {q : ℝ} {y : X} :
    y ∈ empiricalFrechetSet x q ↔ IsMinOn (empiricalFrechetFunction x q) Set.univ y :=
  Iff.rfl

/-- Universal-inequality characterization of membership in `empiricalFrechetSet`. -/
theorem mem_empiricalFrechetSet_iff_forall_le {x : ι → X} {q : ℝ} {y : X} :
    y ∈ empiricalFrechetSet x q ↔
      ∀ z, empiricalFrechetFunction x q y ≤ empiricalFrechetFunction x q z :=
  isMinOn_univ_iff

/-- Membership characterization for `empiricalFrechetMedianSet`. -/
@[simp, grind =]
theorem mem_empiricalFrechetMedianSet_iff {x : ι → X} {y : X} :
    y ∈ empiricalFrechetMedianSet x ↔ IsMinOn (empiricalFrechetMedianFunction x) Set.univ y :=
  Iff.rfl

/-- Universal-inequality characterization of membership in `empiricalFrechetMedianSet`. -/
theorem mem_empiricalFrechetMedianSet_iff_forall_le {x : ι → X} {y : X} :
    y ∈ empiricalFrechetMedianSet x ↔
      ∀ z, empiricalFrechetMedianFunction x y ≤ empiricalFrechetMedianFunction x z :=
  isMinOn_univ_iff

/-- Membership characterization for `empiricalFrechetMeanSet`. -/
@[simp, grind =]
theorem mem_empiricalFrechetMeanSet_iff {x : ι → X} {y : X} :
    y ∈ empiricalFrechetMeanSet x ↔ IsMinOn (empiricalFrechetMeanFunction x) Set.univ y :=
  Iff.rfl

/-- Universal-inequality characterization of membership in `empiricalFrechetMeanSet`. -/
theorem mem_empiricalFrechetMeanSet_iff_forall_le {x : ι → X} {y : X} :
    y ∈ empiricalFrechetMeanSet x ↔
      ∀ z, empiricalFrechetMeanFunction x y ≤ empiricalFrechetMeanFunction x z :=
  isMinOn_univ_iff

/-- For a nonempty index type, `empiricalFrechetSet` is characterized by minimizing the unnormalized
sum of $q$-th distance powers. -/
theorem mem_empiricalFrechetSet_iff_sum_le [Nonempty ι] {x : ι → X} {q : ℝ} {y : X} :
    y ∈ empiricalFrechetSet x q ↔
      ∀ z, ∑ k : ι, dist y (x k) ^ q ≤ ∑ k : ι, dist z (x k) ^ q := by
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  rw [mem_empiricalFrechetSet_iff_forall_le]
  refine forall_congr' fun z ↦ ?_
  rw [empiricalFrechetFunction_def, empiricalFrechetFunction_def, mul_le_mul_iff_right₀ hpos]

/-- For a nonempty index type, `empiricalFrechetMedianSet` is characterized by minimizing the
unnormalized sum of distances. -/
theorem mem_empiricalFrechetMedianSet_iff_sum_le [Nonempty ι] {x : ι → X} {y : X} :
    y ∈ empiricalFrechetMedianSet x ↔
      ∀ z, ∑ k : ι, dist y (x k) ≤ ∑ k : ι, dist z (x k) := by
  simpa [← empiricalFrechetSet_one] using mem_empiricalFrechetSet_iff_sum_le (x := x) (q := 1)

/-- For a nonempty index type, `empiricalFrechetMeanSet` is characterized by minimizing the
unnormalized sum of squared distances. -/
theorem mem_empiricalFrechetMeanSet_iff_sum_le [Nonempty ι] {x : ι → X} {y : X} :
    y ∈ empiricalFrechetMeanSet x ↔
      ∀ z, ∑ k : ι, dist y (x k) ^ 2 ≤ ∑ k : ι, dist z (x k) ^ 2 := by
  simpa [← empiricalFrechetSet_two, Real.rpow_two] using
    mem_empiricalFrechetSet_iff_sum_le (x := x) (q := 2)

/-- The empirical $q$-Fréchet function is nonnegative everywhere. -/
theorem empiricalFrechetFunction_nonneg (x : ι → X) (q : ℝ) (y : X) :
    0 ≤ empiricalFrechetFunction x q y := by
  rw [empiricalFrechetFunction_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg q)

/-- The empirical Fréchet median function is nonnegative everywhere. -/
theorem empiricalFrechetMedianFunction_nonneg (x : ι → X) (y : X) :
    0 ≤ empiricalFrechetMedianFunction x y := by
  rw [← empiricalFrechetFunction_one_apply]
  exact empiricalFrechetFunction_nonneg x 1 y

/-- The empirical Fréchet mean function is nonnegative everywhere. -/
theorem empiricalFrechetMeanFunction_nonneg (x : ι → X) (y : X) :
    0 ≤ empiricalFrechetMeanFunction x y := by
  rw [← empiricalFrechetFunction_two_apply]
  exact empiricalFrechetFunction_nonneg x 2 y

/-- Over an empty index type, `empiricalFrechetFunction` vanishes identically. -/
@[simp]
theorem empiricalFrechetFunction_of_isEmpty [IsEmpty ι] (x : ι → X) (q : ℝ) (y : X) :
    empiricalFrechetFunction x q y = 0 := by
  simp [empiricalFrechetFunction_def]

/-- Over an empty index type, `empiricalFrechetMedianFunction` vanishes identically. -/
@[simp]
theorem empiricalFrechetMedianFunction_of_isEmpty [IsEmpty ι] (x : ι → X) (y : X) :
    empiricalFrechetMedianFunction x y = 0 := by
  simp [empiricalFrechetMedianFunction_def]

/-- Over an empty index type, `empiricalFrechetMeanFunction` vanishes identically. -/
@[simp]
theorem empiricalFrechetMeanFunction_of_isEmpty [IsEmpty ι] (x : ι → X) (y : X) :
    empiricalFrechetMeanFunction x y = 0 := by
  simp [empiricalFrechetMeanFunction_def]

/-- Over an empty index type, `empiricalFrechetSet` is `Set.univ`. -/
@[simp]
theorem empiricalFrechetSet_of_isEmpty [IsEmpty ι] (x : ι → X) (q : ℝ) :
    empiricalFrechetSet x q = Set.univ := by
  ext y
  simp [isMinOn_univ_iff]

/-- Over an empty index type, `empiricalFrechetMedianSet` is `Set.univ`. -/
@[simp]
theorem empiricalFrechetMedianSet_of_isEmpty [IsEmpty ι] (x : ι → X) :
    empiricalFrechetMedianSet x = Set.univ := by
  rw [← empiricalFrechetSet_one, empiricalFrechetSet_of_isEmpty]

/-- Over an empty index type, `empiricalFrechetMeanSet` is `Set.univ`. -/
@[simp]
theorem empiricalFrechetMeanSet_of_isEmpty [IsEmpty ι] (x : ι → X) :
    empiricalFrechetMeanSet x = Set.univ := by
  rw [← empiricalFrechetSet_two, empiricalFrechetSet_of_isEmpty]

/-- Reindexing a finite sample by an equivalence preserves `empiricalFrechetFunction`. -/
@[simp]
theorem empiricalFrechetFunction_comp_equiv (e : ι' ≃ ι) (x : ι → X) (q : ℝ) (y : X) :
    empiricalFrechetFunction (x ∘ e) q y = empiricalFrechetFunction x q y := by
  simp only [empiricalFrechetFunction_def, Function.comp_apply, Fintype.card_congr e]
  rw [e.sum_comp fun k ↦ dist y (x k) ^ q]

/-- Reindexing a finite sample by an equivalence preserves `empiricalFrechetSet`. -/
@[simp]
theorem empiricalFrechetSet_comp_equiv (e : ι' ≃ ι) (x : ι → X) (q : ℝ) :
    empiricalFrechetSet (x ∘ e) q = empiricalFrechetSet x q := by
  ext y
  simp [isMinOn_univ_iff]

/-- Reindexing a finite sample by an equivalence preserves `empiricalFrechetMedianSet`. -/
@[simp]
theorem empiricalFrechetMedianSet_comp_equiv (e : ι' ≃ ι) (x : ι → X) :
    empiricalFrechetMedianSet (x ∘ e) = empiricalFrechetMedianSet x := by
  rw [← empiricalFrechetSet_one, ← empiricalFrechetSet_one, empiricalFrechetSet_comp_equiv]

/-- Reindexing a finite sample by an equivalence preserves `empiricalFrechetMeanSet`. -/
@[simp]
theorem empiricalFrechetMeanSet_comp_equiv (e : ι' ≃ ι) (x : ι → X) :
    empiricalFrechetMeanSet (x ∘ e) = empiricalFrechetMeanSet x := by
  rw [← empiricalFrechetSet_two, ← empiricalFrechetSet_two, empiricalFrechetSet_comp_equiv]
end Empirical

/-! ### Identification with `TauCeti.Probability.empiricalFiniteMeasure` -/

section EmpiricalMeasure

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] [PseudoMetricSpace X]

section OpensMeasurableSpace

variable [OpensMeasurableSpace X]

/-- On a space with measurable open sets, the population $q$-Fréchet function of
`TauCeti.Probability.empiricalFiniteMeasure x` coincides with `empiricalFrechetFunction x q`. -/
theorem frechetFunction_empiricalFiniteMeasure (x : ι → X) (q : ℝ) (y : X) :
    frechetFunction (TauCeti.Probability.empiricalFiniteMeasure x : Measure X) q y =
      empiricalFrechetFunction x q y := by
  have hm : StronglyMeasurable fun z : X ↦ dist y z ^ q :=
    ((continuous_const.dist continuous_id).measurable.pow_const q).stronglyMeasurable
  rw [frechetFunction_def, TauCeti.Probability.integral_empiricalFiniteMeasure hm, smul_eq_mul,
    empiricalFrechetFunction_def]

/-- On a space with measurable open sets, the population Fréchet median function of
`TauCeti.Probability.empiricalFiniteMeasure x` coincides with
`empiricalFrechetMedianFunction x`. -/
theorem frechetMedianFunction_empiricalFiniteMeasure (x : ι → X) (y : X) :
    frechetMedianFunction (TauCeti.Probability.empiricalFiniteMeasure x : Measure X) y =
      empiricalFrechetMedianFunction x y := by
  rw [← frechetFunction_one_apply, ← empiricalFrechetFunction_one_apply,
    frechetFunction_empiricalFiniteMeasure]

/-- On a space with measurable open sets, the population Fréchet mean function of
`TauCeti.Probability.empiricalFiniteMeasure x` coincides with
`empiricalFrechetMeanFunction x`. -/
theorem frechetMeanFunction_empiricalFiniteMeasure (x : ι → X) (y : X) :
    frechetMeanFunction (TauCeti.Probability.empiricalFiniteMeasure x : Measure X) y =
      empiricalFrechetMeanFunction x y := by
  rw [← frechetFunction_two_apply, ← empiricalFrechetFunction_two_apply,
    frechetFunction_empiricalFiniteMeasure]

/-- On a space with measurable open sets, the population $q$-Fréchet minimizer set of
`TauCeti.Probability.empiricalFiniteMeasure x` equals `empiricalFrechetSet x q`. -/
theorem frechetSet_empiricalFiniteMeasure (x : ι → X) (q : ℝ) :
    frechetSet (TauCeti.Probability.empiricalFiniteMeasure x : Measure X) q =
      empiricalFrechetSet x q := by
  ext y
  rw [mem_frechetSet_iff_forall_le, mem_empiricalFrechetSet_iff_forall_le]
  simp_rw [frechetFunction_empiricalFiniteMeasure]

/-- On a space with measurable open sets, the population Fréchet median set of
`TauCeti.Probability.empiricalFiniteMeasure x` equals `empiricalFrechetMedianSet x`. -/
theorem frechetMedianSet_empiricalFiniteMeasure (x : ι → X) :
    frechetMedianSet (TauCeti.Probability.empiricalFiniteMeasure x : Measure X) =
      empiricalFrechetMedianSet x := by
  rw [← frechetSet_one, ← empiricalFrechetSet_one, frechetSet_empiricalFiniteMeasure]

/-- On a space with measurable open sets, the population Fréchet mean set of
`TauCeti.Probability.empiricalFiniteMeasure x` equals `empiricalFrechetMeanSet x`. -/
theorem frechetMeanSet_empiricalFiniteMeasure (x : ι → X) :
    frechetMeanSet (TauCeti.Probability.empiricalFiniteMeasure x : Measure X) =
      empiricalFrechetMeanSet x := by
  rw [← frechetSet_two, ← empiricalFrechetSet_two, frechetSet_empiricalFiniteMeasure]
end OpensMeasurableSpace

section MeasurableSingletonClass
variable [MeasurableSingletonClass X]

/-- When singletons are measurable, the population $q$-Fréchet function of
`TauCeti.Probability.empiricalFiniteMeasure x` coincides with `empiricalFrechetFunction x q`
without any topological measurability assumption. -/
theorem frechetFunction_empiricalFiniteMeasure_of_measurableSingletonClass
    (x : ι → X) (q : ℝ) (y : X) :
    frechetFunction (TauCeti.Probability.empiricalFiniteMeasure x : Measure X) q y =
      empiricalFrechetFunction x q y := by
  rw [frechetFunction_def,
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass, smul_eq_mul,
    empiricalFrechetFunction_def]

/-- When singletons are measurable, the population $q$-Fréchet minimizer set of
`TauCeti.Probability.empiricalFiniteMeasure x` equals `empiricalFrechetSet x q`. -/
theorem frechetSet_empiricalFiniteMeasure_of_measurableSingletonClass (x : ι → X) (q : ℝ) :
    frechetSet (TauCeti.Probability.empiricalFiniteMeasure x : Measure X) q =
      empiricalFrechetSet x q := by
  ext y
  rw [mem_frechetSet_iff_forall_le, mem_empiricalFrechetSet_iff_forall_le]
  simp_rw [frechetFunction_empiricalFiniteMeasure_of_measurableSingletonClass]
end MeasurableSingletonClass
end EmpiricalMeasure

/-! ### Nonemptiness on finite nonempty spaces -/

section FiniteExistence

private lemma nonempty_minimizers_of_finite {α : Type*} [Finite α] [Nonempty α] (f : α → ℝ) :
    {x : α | IsMinOn f Set.univ x}.Nonempty := by
  obtain ⟨x₀, hx₀⟩ := Finite.exists_min f
  exact ⟨x₀, isMinOn_univ_iff.mpr hx₀⟩

section PopulationFinite

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [Finite X] [Nonempty X]

/-- On a finite nonempty pseudometric space, `frechetSet μ q` is nonempty. -/
theorem frechetSet_nonempty (μ : Measure X) (q : ℝ) : (frechetSet μ q).Nonempty :=
  nonempty_minimizers_of_finite (frechetFunction μ q)

/-- On a finite nonempty pseudometric space, `frechetMedianSet μ` is nonempty. -/
theorem frechetMedianSet_nonempty (μ : Measure X) : (frechetMedianSet μ).Nonempty :=
  nonempty_minimizers_of_finite (frechetMedianFunction μ)

/-- On a finite nonempty pseudometric space, `frechetMeanSet μ` is nonempty. -/
theorem frechetMeanSet_nonempty (μ : Measure X) : (frechetMeanSet μ).Nonempty :=
  nonempty_minimizers_of_finite (frechetMeanFunction μ)

end PopulationFinite

section EmpiricalFinite

variable {ι X : Type*} [Fintype ι] [PseudoMetricSpace X] [Finite X] [Nonempty X]

/-- On a finite nonempty pseudometric space, `empiricalFrechetSet x q` is nonempty. -/
theorem empiricalFrechetSet_nonempty (x : ι → X) (q : ℝ) :
    (empiricalFrechetSet x q).Nonempty :=
  nonempty_minimizers_of_finite (empiricalFrechetFunction x q)

/-- On a finite nonempty pseudometric space, `empiricalFrechetMedianSet x` is nonempty. -/
theorem empiricalFrechetMedianSet_nonempty (x : ι → X) :
    (empiricalFrechetMedianSet x).Nonempty :=
  nonempty_minimizers_of_finite (empiricalFrechetMedianFunction x)

/-- On a finite nonempty pseudometric space, `empiricalFrechetMeanSet x` is nonempty. -/
theorem empiricalFrechetMeanSet_nonempty (x : ι → X) :
    (empiricalFrechetMeanSet x).Nonempty :=
  nonempty_minimizers_of_finite (empiricalFrechetMeanFunction x)

end EmpiricalFinite

end FiniteExistence

/-! ### Dirac point-mass and constant-sample characterization -/

section Dirac

section PseudoMetricDirac

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [MeasurableSingletonClass X]

/-- Evaluation of `frechetFunction` at a Dirac point mass. -/
@[simp]
theorem frechetFunction_dirac (a : X) (q : ℝ) (x : X) :
    frechetFunction (Measure.dirac a) q x = dist x a ^ q := by
  rw [frechetFunction_def, integral_dirac]

/-- Evaluation of `frechetMedianFunction` at a Dirac point mass. -/
@[simp]
theorem frechetMedianFunction_dirac (a : X) (x : X) :
    frechetMedianFunction (Measure.dirac a) x = dist x a := by
  rw [frechetMedianFunction_def, integral_dirac]

/-- Evaluation of `frechetMeanFunction` at a Dirac point mass. -/
@[simp]
theorem frechetMeanFunction_dirac (a : X) (x : X) :
    frechetMeanFunction (Measure.dirac a) x = dist x a ^ 2 := by
  rw [frechetMeanFunction_def, integral_dirac]

end PseudoMetricDirac

section MetricDirac

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [MeasurableSingletonClass X]

/-- In a metric space with measurable singletons, the $q$-Fréchet minimizer set of `Measure.dirac a`
for `0 < q` is the singleton `{a}`. -/
theorem frechetSet_dirac (a : X) {q : ℝ} (hq : 0 < q) :
    frechetSet (Measure.dirac a) q = {a} := by
  ext x
  rw [mem_frechetSet_iff_forall_le, Set.mem_singleton_iff]
  simp only [frechetFunction_dirac]
  constructor
  · intro hx
    have hxa : dist x a ^ q ≤ 0 := by
      simpa [Real.zero_rpow hq.ne'] using hx a
    have h0 : dist x a ^ q = 0 :=
      le_antisymm hxa (Real.rpow_nonneg dist_nonneg q)
    exact dist_eq_zero.mp ((Real.rpow_eq_zero dist_nonneg hq.ne').mp h0)
  · rintro rfl z
    rw [dist_self, Real.zero_rpow hq.ne']
    exact Real.rpow_nonneg dist_nonneg q

/-- In a metric space with measurable singletons (in particular, any metric space with
`OpensMeasurableSpace`), the Fréchet median set of `Measure.dirac a` is `{a}`. -/
@[simp]
theorem frechetMedianSet_dirac (a : X) :
    frechetMedianSet (Measure.dirac a) = {a} := by
  rw [← frechetSet_one]
  exact frechetSet_dirac a zero_lt_one

/-- In a metric space with measurable singletons (in particular, any metric space with
`OpensMeasurableSpace`), the Fréchet mean set of `Measure.dirac a` is `{a}`. -/
@[simp]
theorem frechetMeanSet_dirac (a : X) :
    frechetMeanSet (Measure.dirac a) = {a} := by
  rw [← frechetSet_two]
  exact frechetSet_dirac a zero_lt_two

end MetricDirac

section ConstantSample
variable {ι X : Type*} [Fintype ι] [Nonempty ι] [MetricSpace X]

/-- For a nonempty constant sample `fun _ ↦ a` in a metric space and `0 < q`, the empirical
$q$-Fréchet set is `{a}`. -/
theorem empiricalFrechetSet_const (a : X) {q : ℝ} (hq : 0 < q) :
    empiricalFrechetSet (fun _ : ι ↦ a) q = {a} := by
  ext y
  rw [mem_empiricalFrechetSet_iff_sum_le, Set.mem_singleton_iff]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro hy
    have hya : dist y a ^ q ≤ 0 := by
      have hle := hy a
      rw [dist_self, Real.zero_rpow hq.ne', mul_zero] at hle
      exact nonpos_of_mul_nonpos_right hle hcard
    exact dist_eq_zero.mp ((Real.rpow_eq_zero dist_nonneg hq.ne').mp
      (le_antisymm hya (Real.rpow_nonneg dist_nonneg q)))
  · rintro rfl z
    rw [dist_self, Real.zero_rpow hq.ne', mul_zero]
    exact mul_nonneg hcard.le (Real.rpow_nonneg dist_nonneg q)

/-- For a nonempty constant sample `fun _ ↦ a` in a metric space, the empirical Fréchet median set
is `{a}`. -/
@[simp]
theorem empiricalFrechetMedianSet_const (a : X) :
    empiricalFrechetMedianSet (fun _ : ι ↦ a) = {a} := by
  rw [← empiricalFrechetSet_one]
  exact empiricalFrechetSet_const (ι := ι) a zero_lt_one

/-- For a nonempty constant sample `fun _ ↦ a` in a metric space, the empirical Fréchet mean set
is `{a}`. -/
@[simp]
theorem empiricalFrechetMeanSet_const (a : X) :
    empiricalFrechetMeanSet (fun _ : ι ↦ a) = {a} := by
  rw [← empiricalFrechetSet_two]
  exact empiricalFrechetSet_const (ι := ι) a zero_lt_two
end ConstantSample
end Dirac

/-! ### Equivariance under isometric equivalences -/

section IsometryEquiv

private lemma image_minimizers_equiv {X Y : Type*} (e : X ≃ Y) {f : X → ℝ} {g : Y → ℝ}
    (hfg : ∀ x, g (e x) = f x) :
    {y | IsMinOn g Set.univ y} = e '' {x | IsMinOn f Set.univ x} := by
  ext y
  simp only [Set.mem_ofPred_eq, isMinOn_univ_iff, Set.mem_image]
  constructor
  · intro hy
    refine ⟨e.symm y, fun z ↦ ?_, e.apply_symm_apply y⟩
    rw [← hfg, ← hfg, e.apply_symm_apply]
    exact hy (e z)
  · rintro ⟨x, hx, rfl⟩ w
    calc g (e x) = f x := hfg x
      _ ≤ f (e.symm w) := hx (e.symm w)
      _ = g (e (e.symm w)) := (hfg (e.symm w)).symm
      _ = g w := congrArg g (e.apply_symm_apply w)

section PopulationIsometry
variable {X Y : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
  [MeasurableSpace Y] [PseudoMetricSpace Y]

/-- Equivariance of `frechetFunction` along a bimeasurable isometric equivalence `e : X ≃ᵢ Y`. -/
theorem frechetFunction_map_isometryEquiv (e : X ≃ᵢ Y) (he : Measurable e)
    (hesymm : Measurable e.symm) (μ : Measure X) (q : ℝ) (x : X) :
    frechetFunction (μ.map e) q (e x) = frechetFunction μ q x := by
  let em : X ≃ᵐ Y := ⟨e.toEquiv, he, hesymm⟩
  have hcoe : (em : X → Y) = e := rfl
  rw [frechetFunction_def, ← hcoe, integral_map_equiv em]
  simp_rw [hcoe, e.dist_eq, ← frechetFunction_def]

/-- Pointwise evaluation of `frechetFunction (μ.map e) q` at an arbitrary target point `y : Y`. -/
theorem frechetFunction_map_isometryEquiv_symm (e : X ≃ᵢ Y) (he : Measurable e)
    (hesymm : Measurable e.symm) (μ : Measure X) (q : ℝ) (y : Y) :
    frechetFunction (μ.map e) q y = frechetFunction μ q (e.symm y) := by
  simpa using frechetFunction_map_isometryEquiv e he hesymm μ q (e.symm y)

/-- Equivariance of `frechetMedianFunction` along a bimeasurable isometric equivalence. -/
theorem frechetMedianFunction_map_isometryEquiv (e : X ≃ᵢ Y) (he : Measurable e)
    (hesymm : Measurable e.symm) (μ : Measure X) (x : X) :
    frechetMedianFunction (μ.map e) (e x) = frechetMedianFunction μ x := by
  simpa only [← frechetFunction_one_apply] using
    frechetFunction_map_isometryEquiv e he hesymm μ 1 x

/-- Equivariance of `frechetMeanFunction` along a bimeasurable isometric equivalence. -/
theorem frechetMeanFunction_map_isometryEquiv (e : X ≃ᵢ Y) (he : Measurable e)
    (hesymm : Measurable e.symm) (μ : Measure X) (x : X) :
    frechetMeanFunction (μ.map e) (e x) = frechetMeanFunction μ x := by
  simpa only [← frechetFunction_two_apply] using
    frechetFunction_map_isometryEquiv e he hesymm μ 2 x

/-- Equivariance of `frechetSet` along a bimeasurable isometric equivalence. -/
theorem frechetSet_map_isometryEquiv (e : X ≃ᵢ Y) (he : Measurable e)
    (hesymm : Measurable e.symm) (μ : Measure X) (q : ℝ) :
    frechetSet (μ.map e) q = e '' frechetSet μ q :=
  image_minimizers_equiv e.toEquiv (frechetFunction_map_isometryEquiv e he hesymm μ q)

/-- Equivariance of `frechetMedianSet` along a bimeasurable isometric equivalence. -/
theorem frechetMedianSet_map_isometryEquiv (e : X ≃ᵢ Y) (he : Measurable e)
    (hesymm : Measurable e.symm) (μ : Measure X) :
    frechetMedianSet (μ.map e) = e '' frechetMedianSet μ := by
  rw [← frechetSet_one, ← frechetSet_one, frechetSet_map_isometryEquiv e he hesymm]

/-- Equivariance of `frechetMeanSet` along a bimeasurable isometric equivalence. -/
theorem frechetMeanSet_map_isometryEquiv (e : X ≃ᵢ Y) (he : Measurable e)
    (hesymm : Measurable e.symm) (μ : Measure X) :
    frechetMeanSet (μ.map e) = e '' frechetMeanSet μ := by
  rw [← frechetSet_two, ← frechetSet_two, frechetSet_map_isometryEquiv e he hesymm]

end PopulationIsometry

section EmpiricalIsometry

variable {ι X Y : Type*} [Fintype ι] [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Equivariance of `empiricalFrechetFunction` along an isometric equivalence `e : X ≃ᵢ Y`. -/
theorem empiricalFrechetFunction_comp_isometryEquiv (e : X ≃ᵢ Y) (x : ι → X) (q : ℝ) (z : X) :
    empiricalFrechetFunction (e ∘ x) q (e z) = empiricalFrechetFunction x q z := by
  simp [empiricalFrechetFunction_def, Function.comp_apply, e.dist_eq]

/-- Equivariance of `empiricalFrechetMedianFunction` along an isometric equivalence. -/
theorem empiricalFrechetMedianFunction_comp_isometryEquiv (e : X ≃ᵢ Y) (x : ι → X) (z : X) :
    empiricalFrechetMedianFunction (e ∘ x) (e z) = empiricalFrechetMedianFunction x z := by
  simpa only [← empiricalFrechetFunction_one_apply] using
    empiricalFrechetFunction_comp_isometryEquiv e x 1 z

/-- Equivariance of `empiricalFrechetMeanFunction` along an isometric equivalence. -/
theorem empiricalFrechetMeanFunction_comp_isometryEquiv (e : X ≃ᵢ Y) (x : ι → X) (z : X) :
    empiricalFrechetMeanFunction (e ∘ x) (e z) = empiricalFrechetMeanFunction x z := by
  simpa only [← empiricalFrechetFunction_two_apply] using
    empiricalFrechetFunction_comp_isometryEquiv e x 2 z

/-- Equivariance of `empiricalFrechetSet` along an isometric equivalence. -/
theorem empiricalFrechetSet_comp_isometryEquiv (e : X ≃ᵢ Y) (x : ι → X) (q : ℝ) :
    empiricalFrechetSet (e ∘ x) q = e '' empiricalFrechetSet x q :=
  image_minimizers_equiv e.toEquiv (empiricalFrechetFunction_comp_isometryEquiv e x q)

/-- Equivariance of `empiricalFrechetMedianSet` along an isometric equivalence. -/
theorem empiricalFrechetMedianSet_comp_isometryEquiv (e : X ≃ᵢ Y) (x : ι → X) :
    empiricalFrechetMedianSet (e ∘ x) = e '' empiricalFrechetMedianSet x := by
  rw [← empiricalFrechetSet_one, ← empiricalFrechetSet_one,
    empiricalFrechetSet_comp_isometryEquiv]

/-- Equivariance of `empiricalFrechetMeanSet` along an isometric equivalence. -/
theorem empiricalFrechetMeanSet_comp_isometryEquiv (e : X ≃ᵢ Y) (x : ι → X) :
    empiricalFrechetMeanSet (e ∘ x) = e '' empiricalFrechetMeanSet x := by
  rw [← empiricalFrechetSet_two, ← empiricalFrechetSet_two,
    empiricalFrechetSet_comp_isometryEquiv]

end EmpiricalIsometry

end IsometryEquiv

/-! ### Concrete witnesses separating mean and median -/

section Witnesses

/-- Under `TauCeti.Probability.rademacherMeasure` on `ℝ`, the Fréchet mean function equals
$x^2 + 1$. -/
@[simp]
theorem frechetMeanFunction_rademacherMeasure (x : ℝ) :
    frechetMeanFunction TauCeti.Probability.rademacherMeasure x = x ^ 2 + 1 := by
  rw [frechetMeanFunction_def, TauCeti.Probability.integral_rademacherMeasure]
  simp only [Real.dist_eq, sq_abs, smul_eq_mul]
  ring

/-- Under `TauCeti.Probability.rademacherMeasure` on `ℝ`, the Fréchet median function equals
$(|x + 1| + |x - 1|) / 2$. -/
theorem frechetMedianFunction_rademacherMeasure (x : ℝ) :
    frechetMedianFunction TauCeti.Probability.rademacherMeasure x = (|x + 1| + |x - 1|) / 2 := by
  rw [frechetMedianFunction_def, TauCeti.Probability.integral_rademacherMeasure]
  simp only [Real.dist_eq, sub_neg_eq_add, smul_eq_mul]
  ring

/-- Under `TauCeti.Probability.rademacherMeasure` on `ℝ`, the unique Fréchet mean is `0`. -/
@[simp]
theorem frechetMeanSet_rademacherMeasure :
    frechetMeanSet TauCeti.Probability.rademacherMeasure = {0} := by
  ext x
  rw [mem_frechetMeanSet_iff_forall_le, Set.mem_singleton_iff]
  simp only [frechetMeanFunction_rademacherMeasure]
  constructor
  · intro hx
    have hx0 : x ^ 2 + 1 ≤ 0 ^ 2 + 1 := hx 0
    have hsq : x ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg x)
    exact sq_eq_zero_iff.mp hsq
  · rintro rfl z
    nlinarith [sq_nonneg z]

/-- Under `TauCeti.Probability.rademacherMeasure` on `ℝ`, the Fréchet median set is the entire
closed interval `Set.Icc (-1) 1`. -/
@[simp]
theorem frechetMedianSet_rademacherMeasure :
    frechetMedianSet TauCeti.Probability.rademacherMeasure = Set.Icc (-1 : ℝ) 1 := by
  ext x
  rw [mem_frechetMedianSet_iff_forall_le, Set.mem_Icc]
  simp only [frechetMedianFunction_rademacherMeasure]
  constructor
  · intro hx
    have hx0 : (|x + 1| + |x - 1|) / 2 ≤ (|(0 : ℝ) + 1| + |(0 : ℝ) - 1|) / 2 := hx 0
    have hpos : x + 1 + (x - 1) ≤ |x + 1| + |x - 1| := add_le_add (le_abs_self _) (le_abs_self _)
    have hneg : -(x + 1) + -(x - 1) ≤ |x + 1| + |x - 1| :=
      add_le_add (neg_le_abs _) (neg_le_abs _)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlo, hhi⟩ z
    have hxval : |x + 1| + |x - 1| = 2 := by
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      ring
    have hzval : 2 ≤ |z + 1| + |z - 1| := by
      have h1 : |z + 1 - z| + |z - (z - 1)| ≤ |z + 1| + |z - 1| := by
        cases abs_cases (z + 1) <;> cases abs_cases (z - 1) <;> norm_num <;> linarith
      norm_num at h1
      linarith
    linarith

/-- Strict separation of population Fréchet mean and median sets on `ℝ` for
`TauCeti.Probability.rademacherMeasure`. -/
theorem frechetMeanSet_rademacherMeasure_ne_frechetMedianSet :
    frechetMeanSet TauCeti.Probability.rademacherMeasure ≠
      frechetMedianSet TauCeti.Probability.rademacherMeasure := by
  intro h
  have hmem : (1 : ℝ) ∈ frechetMedianSet TauCeti.Probability.rademacherMeasure := by
    rw [frechetMedianSet_rademacherMeasure]
    exact ⟨by norm_num, le_rfl⟩
  rw [← h, frechetMeanSet_rademacherMeasure, Set.mem_singleton_iff] at hmem
  norm_num at hmem

private def hammingAntipodal : Fin 2 → Hamming (fun _ : Fin 2 ↦ Bool) :=
  ![Hamming.toHamming ![false, false], Hamming.toHamming ![true, true]]

private lemma hammingDist_pair (a b c d : Bool) :
    hammingDist ![a, b] ![c, d] = (if a = c then 0 else 1) + (if b = d then 0 else 1) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private lemma vec_pair_eq_iff (a b c d : Bool) : (![a, b] = ![c, d]) ↔ (a = c ∧ b = d) := by
  constructor
  · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma sum_dist_hammingAntipodal (y : Hamming (fun _ : Fin 2 ↦ Bool)) :
    ∑ k : Fin 2, dist y (hammingAntipodal k) = 2 := by
  have hy : Hamming.ofHamming y = ![Hamming.ofHamming y 0, Hamming.ofHamming y 1] := by
    ext i; fin_cases i <;> rfl
  rw [Fin.sum_univ_two]
  simp only [hammingAntipodal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Hamming.dist_eq_hammingDist, Hamming.ofHamming_toHamming]
  rw [hy, hammingDist_pair, hammingDist_pair]
  rcases Hamming.ofHamming y 0 <;> rcases Hamming.ofHamming y 1 <;> norm_num

private lemma sum_sq_dist_hammingAntipodal (y : Hamming (fun _ : Fin 2 ↦ Bool)) :
    ∑ k : Fin 2, dist y (hammingAntipodal k) ^ 2 =
      if y = Hamming.toHamming ![false, true] ∨ y = Hamming.toHamming ![true, false] then 2
      else 4 := by
  have hy : y = Hamming.toHamming ![Hamming.ofHamming y 0, Hamming.ofHamming y 1] := by
    apply Hamming.ofHamming.injective
    ext i; fin_cases i <;> rfl
  rw [Fin.sum_univ_two, hy]
  simp only [hammingAntipodal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Hamming.dist_eq_hammingDist, Hamming.ofHamming_toHamming, EmbeddingLike.apply_eq_iff_eq,
    hammingDist_pair, vec_pair_eq_iff]
  rcases Hamming.ofHamming y 0 <;> rcases Hamming.ofHamming y 1 <;> norm_num

/-- Explicit non-vacuity witness on the discrete finite binary cube `Fin 2 → Bool` (equipped with
its Hamming metric): for the antipodal sample `![![false, false], ![true, true]]`, the empirical
Fréchet median set is `Set.univ`, whereas the empirical Fréchet mean set is the two-element
equatorial set `{![false, true], ![true, false]}`, strictly separating mean and median and
containing neither sample point. -/
theorem exists_metricSpace_fin_two_bool_empiricalFrechetMeanSet :
    ∃ inst : MetricSpace (Fin 2 → Bool),
      let x : Fin 2 → (Fin 2 → Bool) := ![![false, false], ![true, true]]
      @dist _ inst.toDist (x 0) (x 1) = 2 ∧
        empiricalFrechetMedianSet x = Set.univ ∧
        empiricalFrechetMeanSet x = {![false, true], ![true, false]} ∧
        x 0 ∉ empiricalFrechetMeanSet x ∧ x 1 ∉ empiricalFrechetMeanSet x := by
  let m : MetricSpace (Fin 2 → Bool) :=
    MetricSpace.induced Hamming.toHamming Hamming.toHamming.injective
    (inferInstance : MetricSpace (Hamming (fun _ : Fin 2 ↦ Bool)))
  refine ⟨m, ?_⟩
  let e : (Fin 2 → Bool) ≃ᵢ Hamming (fun _ : Fin 2 ↦ Bool) :=
    { toEquiv := Hamming.toHamming
      isometry_toFun := fun _ _ ↦ rfl }
  let x : Fin 2 → (Fin 2 → Bool) := ![![false, false], ![true, true]]
  have hex : e ∘ x = hammingAntipodal := by ext k; fin_cases k <;> rfl
  have hdist : @dist _ m.toDist (x 0) (x 1) = 2 := by
    change dist (Hamming.toHamming ![false, false]) (Hamming.toHamming ![true, true]) = 2
    simp [hammingDist_pair]
  have hmed_H : empiricalFrechetMedianSet hammingAntipodal = Set.univ := by
    ext y
    rw [mem_empiricalFrechetMedianSet_iff_sum_le]
    simp_rw [sum_dist_hammingAntipodal]
    simp
  have hmean_H : empiricalFrechetMeanSet hammingAntipodal =
      {Hamming.toHamming ![false, true], Hamming.toHamming ![true, false]} := by
    ext y
    rw [mem_empiricalFrechetMeanSet_iff_sum_le]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hy
      have hle := hy (Hamming.toHamming ![false, true])
      rw [sum_sq_dist_hammingAntipodal, sum_sq_dist_hammingAntipodal] at hle
      simp only [true_or, ↓reduceIte] at hle
      by_contra hnot
      rw [ite_eq_right hnot] at hle
      norm_num at hle
    · intro hy z
      rw [sum_sq_dist_hammingAntipodal, ite_eq_left hy, sum_sq_dist_hammingAntipodal]
      split_ifs <;> norm_num
  have hmed_x : empiricalFrechetMedianSet x = Set.univ := by
    ext u
    have himg := Set.ext_iff.mp (empiricalFrechetMedianSet_comp_isometryEquiv e x) (e u)
    rw [e.injective.mem_set_image] at himg
    simp [← himg, hex, hmed_H]
  have hmean_x : empiricalFrechetMeanSet x = {![false, true], ![true, false]} := by
    ext u
    have himg := Set.ext_iff.mp (empiricalFrechetMeanSet_comp_isometryEquiv e x) (e u)
    rw [e.injective.mem_set_image] at himg
    rw [← himg, hex, hmean_H]
    have heu : e u = Hamming.toHamming u := rfl
    simp [heu]
  refine ⟨hdist, hmed_x, hmean_x, ?_, ?_⟩
  · rw [hmean_x]
    change ![false, false] ∉ ({![false, true], ![true, false]} : Set (Fin 2 → Bool))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h)
    · have := congrFun h 1; simp at this
    · have := congrFun h 0; simp at this
  · rw [hmean_x]
    change ![true, true] ∉ ({![false, true], ![true, false]} : Set (Fin 2 → Bool))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h)
    · have := congrFun h 0; simp at this
    · have := congrFun h 1; simp at this

end Witnesses
end PaperLib.ProbabilityTheory
end

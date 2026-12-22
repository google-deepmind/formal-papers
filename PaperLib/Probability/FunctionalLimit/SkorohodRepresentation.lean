module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Constructions.UnitInterval
import PaperLib.Probability.WeakConvergence.SkorokhodRepresentation

/-!
# Skorohod Representation Theorem on the Unit Interval

This module exposes the unit-interval `(0, 1)` and `[0, 1]` API for Skorohod's representation
theorem on complete separable metric Borel spaces, backed by the canonical universal
(Blackwell–Dubins) randomized-radius construction in
`PaperLib.Probability.WeakConvergence.SkorokhodRepresentation`:

1. **Canonical realization (`MeasureTheory.ProbabilityMeasure.skorohodRep`)**: for every Borel
   probability measure `μ` on a complete separable metric space `X`, the Borel measurable map
   `μ.skorohodRep : ℝ → X` pushes `volume.restrict (Set.Ioo 0 1)` forward to `(μ : Measure X)`.
2. **Almost-sure convergence
   (`MeasureTheory.ProbabilityMeasure.ae_tendsto_skorohodRep_of_tendsto`)**:
   whenever `μs n → μ` weakly in `ProbabilityMeasure X`, we have
   `(μs n).skorohodRep t → μ.skorohodRep t` for Lebesgue-almost every `t ∈ (0, 1)`.
3. **Closed unit-interval formulation
   (`MeasureTheory.exists_skorohodRepresentation_unitInterval`)**:
   every weakly convergent sequence `μs n → μ` in `ProbabilityMeasure X` admits Borel measurable
   representatives `ξ n, ξ₀ : ℝ → X` on `Set.Icc (0 : ℝ) 1` with laws `μs n` and `μ` under
   `volume.restrict (Set.Icc 0 1)` such that `ξ n t → ξ₀ t` almost everywhere on `[0, 1]`.
4. **Dirac witnesses**: for a point mass `⟨Measure.dirac c, Measure.dirac.isProbabilityMeasure⟩`,
   `skorohodRep` is identically equal to `c`, yielding an explicit witness for
   `dirac (1 / (n + 1 : ℝ))` converging to `dirac (0 : ℝ)` on `ℝ`.

## Main declarations

* `MeasureTheory.ProbabilityMeasure.skorohodRep`: canonical unit-interval Skorohod representative
  of a Borel probability measure on a Polish space.
* `MeasureTheory.ProbabilityMeasure.measurable_skorohodRep`: Borel measurability of `skorohodRep μ`.
* `MeasureTheory.ProbabilityMeasure.map_skorohodRep_volume_Ioo`: pushforward identity
  `(volume.restrict (Set.Ioo (0 : ℝ) 1)).map (skorohodRep μ) = (μ : Measure X)`.
* `MeasureTheory.ProbabilityMeasure.ae_tendsto_skorohodRep_of_tendsto`: almost-sure convergence
  `skorohodRep (μs n) t → skorohodRep μ t` on `(0, 1)` from weak convergence `μs n → μ`.
* `MeasureTheory.exists_skorohodRepresentation_unitInterval`: existential Skorohod representation
  on `Set.Icc (0 : ℝ) 1`.
* `MeasureTheory.ProbabilityMeasure.skorohodRep_dirac`,
  `MeasureTheory.ProbabilityMeasure.skorohodRep_dirac_ae_eq`,
  `MeasureTheory.ProbabilityMeasure.ae_tendsto_skorohodRep_dirac_inv_nat`: concrete Dirac
  witnesses on general Polish spaces and on `ℝ`.

## References

* A. V. Skorokhod, *Limit Theorems for Stochastic Processes*, Theory Probab. Appl. 1 (1956),
  261–290, DOI:10.1137/1101022.
* D. Blackwell and L. E. Dubins, *An Extension of Skorohod's Almost Sure Representation Theorem*,
  Proc. Amer. Math. Soc. 89 (1983), 691–692, DOI:10.1090/S0002-9939-1983-0718998-0.
* P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999,
  DOI:10.1002/9780470316962.
* Francesco Tornabene, Marco Veneroni, Giuseppe Savaré, *Generalized Wasserstein Barycenters*,
  arXiv:2411.06838 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-- Canonical Skorohod representation of a Borel probability measure `μ` on a Polish space `X`,
realized on the unit interval `(0, 1)` with Lebesgue measure.

Delegates to the canonical universal construction `PaperLib.Probability.skorokhodRep`. -/
noncomputable def ProbabilityMeasure.skorohodRep {X : Type*} [MetricSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) : ℝ → X :=
  PaperLib.Probability.skorokhodRep μ

/-- The canonical Skorohod representative `μ.skorohodRep : ℝ → X` is Borel measurable. -/
theorem ProbabilityMeasure.measurable_skorohodRep {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) :
    Measurable μ.skorohodRep :=
  PaperLib.Probability.measurable_skorokhodRep μ

/-- The pushforward of Lebesgue measure on `(0, 1)` under `μ.skorohodRep` equals
`(μ : Measure X)`. -/
theorem ProbabilityMeasure.map_skorohodRep_volume_Ioo {X : Type*} [MetricSpace X]
    [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure X) :
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).map μ.skorohodRep = (μ : Measure X) :=
  PaperLib.Probability.map_skorokhodRep_volume_Ioo μ

/-- Skorohod's almost-sure convergence theorem on `(0, 1)`: if `μs n → μ` weakly in
`ProbabilityMeasure X`, then `(μs n).skorohodRep t → μ.skorohodRep t` for Lebesgue-almost
every `t ∈ (0, 1)`. -/
theorem ProbabilityMeasure.ae_tendsto_skorohodRep_of_tendsto {X : Type*} [MetricSpace X]
    [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X} (hμs : Tendsto μs atTop (𝓝 μ)) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      Tendsto (fun n ↦ (μs n).skorohodRep t) atTop (𝓝 (μ.skorohodRep t)) :=
  PaperLib.Probability.ae_tendsto_skorokhodRep_of_tendsto hμs

/-- Skorohod's representation theorem on `[0, 1]`: every weakly convergent sequence of Borel
probability measures `μs n → μ` on a Polish space `X` admits Borel measurable random elements
`ξ n, ξ₀ : ℝ → X` defined on `[0, 1]` with laws `μs n` and `μ` under
`volume.restrict (Set.Icc (0 : ℝ) 1)` such that `ξ n t → ξ₀ t` for Lebesgue-almost every
`t ∈ [0, 1]`. -/
theorem exists_skorohodRepresentation_unitInterval {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] (μs : ℕ → ProbabilityMeasure X)
    (μ : ProbabilityMeasure X) (hμs : Tendsto μs atTop (𝓝 μ)) :
    ∃ (ξ : ℕ → ℝ → X) (ξ₀ : ℝ → X),
      (∀ n, Measurable (ξ n)) ∧
      Measurable ξ₀ ∧
      (∀ n, (volume.restrict (Set.Icc (0 : ℝ) 1)).map (ξ n) = (μs n : Measure X)) ∧
      (volume.restrict (Set.Icc (0 : ℝ) 1)).map ξ₀ = (μ : Measure X) ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), Tendsto (fun n ↦ ξ n t) atTop (𝓝 (ξ₀ t)) := by
  refine ⟨fun n ↦ (μs n).skorohodRep, μ.skorohodRep,
    fun n ↦ (μs n).measurable_skorohodRep, μ.measurable_skorohodRep,
    fun n ↦ ?_, ?_, ?_⟩
  · rw [← restrict_Ioo_eq_restrict_Icc]
    exact (μs n).map_skorohodRep_volume_Ioo
  · rw [← restrict_Ioo_eq_restrict_Icc]
    exact μ.map_skorohodRep_volume_Ioo
  · rw [← restrict_Ioo_eq_restrict_Icc]
    exact ProbabilityMeasure.ae_tendsto_skorohodRep_of_tendsto hμs

/-- The canonical Skorohod representative of a Dirac point mass `δ_c` is identically equal
to `c`. -/
theorem ProbabilityMeasure.skorohodRep_dirac {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] (c : X) :
    ProbabilityMeasure.skorohodRep ⟨Measure.dirac c, Measure.dirac.isProbabilityMeasure⟩ =
      fun _ ↦ c :=
  PaperLib.Probability.skorokhodRep_dirac c

/-- Almost-everywhere constant identity for `skorohodRep` at a Dirac point mass on `(0, 1)`. -/
theorem ProbabilityMeasure.skorohodRep_dirac_ae_eq {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] (c : X) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      ProbabilityMeasure.skorohodRep ⟨Measure.dirac c, Measure.dirac.isProbabilityMeasure⟩ t =
        c :=
  Filter.Eventually.of_forall fun t ↦ congrFun (ProbabilityMeasure.skorohodRep_dirac c) t

/-- Concrete witness on `ℝ`: the canonical Skorohod representatives of `δ_{1/(n+1)}` converge
pointwise (and hence almost everywhere on `(0, 1)`) to the representative of `δ_0`. -/
theorem ProbabilityMeasure.ae_tendsto_skorohodRep_dirac_inv_nat :
    ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      Tendsto
        (fun n : ℕ ↦
          ProbabilityMeasure.skorohodRep
            (⟨Measure.dirac ((1 : ℝ) / (n + 1)), Measure.dirac.isProbabilityMeasure⟩ :
              ProbabilityMeasure ℝ) t)
        atTop
        (𝓝 (ProbabilityMeasure.skorohodRep
          (⟨Measure.dirac (0 : ℝ), Measure.dirac.isProbabilityMeasure⟩ :
            ProbabilityMeasure ℝ) t)) := by
  refine Filter.Eventually.of_forall fun t ↦ ?_
  simp_rw [ProbabilityMeasure.skorohodRep_dirac]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

end MeasureTheory

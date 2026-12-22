module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Concentration.HartmanWintner.Bounds
import PaperLib.Probability.Concentration.HartmanWintner.FiniteDim
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Hartman–Wintner Upper Law of the Iterated Logarithm for $L^2$ I.I.D. Sequences

This module provides existential `∃ C > 0` Hartman–Wintner upper law of the iterated logarithm
bounds (under standard Lean axioms) for mutually independent, identically distributed, centered real
random variables and finite-dimensional real inner-product random vectors with finite second moment
(`MemLp (X 0) 2 μ`), factored directly through the canonical sharp upper bounds in
`PaperLib.Probability.Concentration.HartmanWintner.Bounds` and
`PaperLib.Probability.Concentration.HartmanWintner.FiniteDim`:

1. **Scalar upper LIL**:
   `ProbabilityTheory.iIndepFun.exists_ae_eventually_abs_sum_range_le_of_memLp_two` derives
   `|∑ i ∈ Finset.range n, X i ω| ≤ C * √(n * log (log n))` eventually almost surely
   with `C = 2 * √(2 * Var[X 0; μ]) + 1`.
2. **Finite-dimensional inner-product upper LIL**:
   `ProbabilityTheory.iIndepFun.exists_ae_eventually_norm_sum_range_le_of_memLp_two` and
   `ProbabilityTheory.iIndepFun.exists_ae_eventually_abs_inner_sum_range_le_of_memLp_two` derive
   norm and uniform linear-form bounds via `ae_eventually_norm_sum_range_le` and Cauchy–Schwarz.

## Main declarations

- `ProbabilityTheory.iIndepFun.exists_ae_eventually_abs_sum_range_le_of_memLp_two`: scalar
  Hartman–Wintner upper LIL for centered i.i.d. $L^2$ sequences.
- `ProbabilityTheory.iIndepFun.exists_ae_eventually_norm_sum_range_le_of_memLp_two`,
  `ProbabilityTheory.iIndepFun.exists_ae_eventually_abs_inner_sum_range_le_of_memLp_two`:
  finite-dimensional real inner-product norm and uniform linear-form upper LIL for centered
  i.i.d. $L^2$ random vectors.

## References

* Hien Duy Nguyen, Kei Hirose, *Consistency of the Bayesian Information Criterion for Model
  Selection in Exploratory Factor Analysis*, arXiv:2604.07998 (2026) (source licensed under CC
  BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace ENNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Scalar and finite-dimensional inner-product Hartman–Wintner upper LIL -/

section MainTheorems

namespace iIndepFun

/-- **Scalar Hartman–Wintner upper law of the iterated logarithm**: if `(X i)` is a mutually
independent, identically distributed sequence of centered real random variables with finite second
moment (`MemLp (X 0) 2 μ`), then there exists a deterministic constant `C > 0` such that almost
surely eventually `|∑ i ∈ Finset.range n, X i ω| ≤ C * √(n * log (log n))`. -/
theorem exists_ae_eventually_abs_sum_range_le_of_memLp_two
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hX0 : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0) :
    ∃ C > 0, ∀ᵐ ω ∂μ, ∀ᶠ n in Filter.atTop,
      |∑ i ∈ Finset.range n, X i ω| ≤
        C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let C : ℝ := 2 * Real.sqrt (2 * Var[X 0; μ]) + 1
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [hind.ae_eventually_abs_sum_range_le hident hX0 hmean zero_lt_one] with ω hω
  filter_upwards [hω] with n hn
  refine hn.trans ?_
  have hsq : Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ))) =
      Real.sqrt (2 * Var[X 0; μ]) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    rw [show 2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ)) =
        (2 * Var[X 0; μ]) * ((n : ℝ) * Real.log (Real.log (n : ℝ))) by ring,
      Real.sqrt_mul (mul_nonneg zero_le_two (variance_nonneg _ _))]
  rw [hsq]
  calc (1 + 1 : ℝ) * (Real.sqrt (2 * Var[X 0; μ]) *
          Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))))
      = (2 * Real.sqrt (2 * Var[X 0; μ])) *
          Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by ring
    _ ≤ C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (Real.sqrt_nonneg _)

/-- **Finite-dimensional inner-product norm upper law of the iterated logarithm**: if `(X i)` is a
mutually independent, identically distributed sequence of centered random vectors in a
finite-dimensional real inner-product space `E` with finite second moment (`MemLp (X 0) 2 μ`),
then there exists a deterministic constant `C > 0` such that almost surely eventually
`‖∑ i ∈ Finset.range n, X i ω‖ ≤ C * √(n * log (log n))`. Works uniformly even when
`Module.finrank ℝ E = 0`. -/
theorem exists_ae_eventually_norm_sum_range_le_of_memLp_two
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {X : ℕ → Ω → E}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hX0 : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0) :
    ∃ C > 0, ∀ᵐ ω ∂μ, ∀ᶠ n in Filter.atTop,
      ‖∑ i ∈ Finset.range n, X i ω‖ ≤
        C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let V : ℝ := ∫ ω', ‖X 0 ω'‖ ^ 2 ∂μ
  have hV_nn : 0 ≤ V := integral_nonneg fun _ ↦ sq_nonneg _
  let C : ℝ := 2 * Real.sqrt (2 * V) + 1
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [hind.ae_eventually_norm_sum_range_le hident hX0 hmean zero_lt_one] with ω hω
  filter_upwards [hω] with n hn
  refine hn.trans ?_
  have hsq : Real.sqrt (2 * V * (n : ℝ) * Real.log (Real.log (n : ℝ))) =
      Real.sqrt (2 * V) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    rw [show 2 * V * (n : ℝ) * Real.log (Real.log (n : ℝ)) =
        (2 * V) * ((n : ℝ) * Real.log (Real.log (n : ℝ))) by ring,
      Real.sqrt_mul (mul_nonneg zero_le_two hV_nn)]
  dsimp only [V] at hsq ⊢
  rw [hsq]
  calc (1 + 1 : ℝ) * (Real.sqrt (2 * ∫ ω', ‖X 0 ω'‖ ^ 2 ∂μ) *
          Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))))
      = (2 * Real.sqrt (2 * ∫ ω', ‖X 0 ω'‖ ^ 2 ∂μ)) *
          Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by ring
    _ ≤ C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (Real.sqrt_nonneg _)

/-- **Finite-dimensional uniform linear-form upper law of the iterated logarithm**: there exists
a deterministic constant `C > 0` such that almost surely there exists `N : ℕ` with
`∀ n ≥ N, ∀ v : E, |⟪v, ∑ i ∈ Finset.range n, X i ω⟫| ≤ C * ‖v‖ * √(n * log (log n))`. -/
theorem exists_ae_eventually_abs_inner_sum_range_le_of_memLp_two
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {X : ℕ → Ω → E}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hX0 : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0) :
    ∃ C > 0, ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N, ∀ v : E,
      |⟪v, ∑ i ∈ Finset.range n, X i ω⟫| ≤
        C * ‖v‖ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  obtain ⟨C, hC, hae⟩ := hind.exists_ae_eventually_norm_sum_range_le_of_memLp_two hident hX0 hmean
  refine ⟨C, hC, ?_⟩
  filter_upwards [hae] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.mp hω
  refine ⟨N, fun n hn v ↦ ?_⟩
  calc
    |⟪v, ∑ i ∈ Finset.range n, X i ω⟫|
      ≤ ‖v‖ * ‖∑ i ∈ Finset.range n, X i ω‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖v‖ * (C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left (hN n hn) (norm_nonneg v)
    _ = C * ‖v‖ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by ring

end iIndepFun

end MainTheorems

/-! ### 2. Concrete `[Nontrivial]` positive witness -/

section Witnesses

private lemma ae_abs_eval_eq_one_rademacher (k : ℕ) :
    ∀ᵐ ω : ℕ → ℝ ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure),
      |ω k| = 1 := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  have hev : MeasurePreserving (fun ω : ℕ → ℝ ↦ ω k) P TauCeti.Probability.rademacherMeasure :=
    measurePreserving_eval_infinitePi _ k
  filter_upwards [hev.quasiMeasurePreserving.ae
    (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (μ := TauCeti.Probability.rademacherMeasure) (ε := id) Measure.map_id)] with ω hω
  rcases hω with h | h <;> simp [show ω k = _ from h]

/-- **Positive `[Nontrivial]` integrable LIL witness**: on the infinite Rademacher product space
`(ℕ → ℝ, (rademacherMeasure)^ℕ)`, both the scalar coordinate sequence `X i ω = ω i` and the
planar vector sequence `Y i ω = ω i • (e₀ + 2 • e₁)` in `EuclideanSpace ℝ (Fin 2)` are mutually
independent, identically distributed, centered, and square-integrable (`MemLp _ 2`), and satisfy
the scalar and inner-product integrable upper LIL conclusions. -/
private theorem exists_nontrivial_integrable_lil_witness :
    ∃ (P : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ)
      (Y : ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 2)),
      Nontrivial (ℕ → ℝ) ∧ Nontrivial ℝ ∧ Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
        IsProbabilityMeasure P ∧
        iIndepFun X P ∧ (∀ i, IdentDistrib (X i) (X 0) P P) ∧
        MemLp (X 0) 2 P ∧ (∫ ω, X 0 ω ∂P = 0) ∧
        (∃ C > 0, ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
          |∑ i ∈ Finset.range n, X i ω| ≤
            C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) ∧
        iIndepFun Y P ∧ (∀ i, IdentDistrib (Y i) (Y 0) P P) ∧
        MemLp (Y 0) 2 P ∧ (∫ ω, Y 0 ω ∂P = 0) ∧
        (∃ C > 0, ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
          ‖∑ i ∈ Finset.range n, Y i ω‖ ≤
            C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  let v₀ : EuclideanSpace ℝ (Fin 2) :=
    EuclideanSpace.single 0 (1 : ℝ) + (2 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)
  let Y : ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ ω i • v₀
  have hev (i : ℕ) :
      MeasurePreserving (fun ω : ℕ → ℝ ↦ ω i) P TauCeti.Probability.rademacherMeasure :=
    measurePreserving_eval_infinitePi _ i
  have hmX (i : ℕ) : Measurable (X i) := measurable_pi_apply i
  have hindX : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
      (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hidentX (i : ℕ) : IdentDistrib (X i) (X 0) P P :=
    (hev i).hasLaw.identDistrib (hev 0).hasLaw
  have hX0 : MemLp (X 0) 2 P := by
    refine MemLp.of_bound (hmX 0).aestronglyMeasurable 1 ?_
    filter_upwards [ae_abs_eval_eq_one_rademacher 0] with ω hω
    simpa [X, Real.norm_eq_abs] using hω.le
  have hmeanX : ∫ ω, X 0 ω ∂P = 0 := by
    have hint : ∫ ω, ω 0 ∂P = ∫ x : ℝ, x ∂P.map (fun ω : ℕ → ℝ ↦ ω 0) :=
      (integral_map (hev 0).measurable.aemeasurable continuous_id.aestronglyMeasurable).symm
    rw [show ∫ ω, X 0 ω ∂P = ∫ ω, ω 0 ∂P from rfl, hint, (hev 0).map_eq,
      TauCeti.Probability.integral_id_rademacherMeasure]
  have hlilX := hindX.exists_ae_eventually_abs_sum_range_le_of_memLp_two hidentX hX0 hmeanX
  have hcontY : Continuous (fun r : ℝ ↦ r • v₀) := continuous_id.smul continuous_const
  have hmY (i : ℕ) : Measurable (Y i) := hcontY.measurable.comp (measurable_pi_apply i)
  have hindY : iIndepFun Y P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
      (X := fun _ r ↦ r • v₀) fun _ ↦ hcontY.measurable
  have hidentY (i : ℕ) : IdentDistrib (Y i) (Y 0) P P :=
    (hidentX i).comp hcontY.measurable
  have hY0 : MemLp (Y 0) 2 P := by
    refine MemLp.of_bound (hmY 0).aestronglyMeasurable ‖v₀‖ ?_
    filter_upwards [ae_abs_eval_eq_one_rademacher 0] with ω hω
    simp [Y, norm_smul, hω]
  have hmeanY : ∫ ω, Y 0 ω ∂P = 0 := by
    have hint : ∫ ω, ω 0 • v₀ ∂P = ∫ r : ℝ, r • v₀ ∂P.map (fun ω : ℕ → ℝ ↦ ω 0) :=
      (integral_map (hev 0).measurable.aemeasurable hcontY.aestronglyMeasurable).symm
    rw [show ∫ ω, Y 0 ω ∂P = ∫ ω, ω 0 • v₀ ∂P from rfl, hint, (hev 0).map_eq,
      TauCeti.Probability.integral_rademacherMeasure]
    simp
  have hlilY := hindY.exists_ae_eventually_norm_sum_range_le_of_memLp_two hidentY hY0 hmeanY
  exact ⟨P, X, Y, inferInstance, inferInstance, inferInstance, inferInstance,
    hindX, hidentX, hX0, hmeanX, hlilX, hindY, hidentY, hY0, hmeanY, hlilY⟩

end Witnesses

end ProbabilityTheory

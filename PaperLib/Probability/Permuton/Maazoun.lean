module

public import PaperLib.Probability.Permuton.BrownianSeparable
public import Mathlib.MeasureTheory.Measure.Support

import PaperLib.Probability.Combinatorics.Permuton.CatalanSelfSimilarity
import PaperLib.Probability.Combinatorics.Permuton.ExcursionBijection
import PaperLib.Probability.Combinatorics.Permuton.ExcursionSkeleton

/-!
# Maazoun's Bijection and Distributional Self-Similarity Theorems

This module proves Maazoun's two foundational theorems on the one-parameter family of biased
Brownian separable permuton laws `ProbabilityTheory.biasedBrownianSeparablePermutonLaw p`
(`p : unitInterval`) under standard Lean axioms, develops deterministic subsquare mass,
strip-restriction, topological-support localization, and innovation-marginal lemmas, and provides
corollaries for recursive subsquare decompositions:

1. **Deterministic subsquare mass, strip-restriction, support-localization, and innovation-marginal
   lemmas**:
   * `maazounSubsquare1`, `maazounSubsquare2`, `measure_maazounSubsquare1`,
     `measure_maazounSubsquare2`, `measure_strip_compl_maazounIntervalY1`,
     `measure_strip_compl_maazounIntervalY2`: exact interior subsquare masses `Δ 1` and `Δ 2` and
     vanishing vertical-strip complement masses.
   * `restrict_strip1_maazounRescalePermuton`, `restrict_strip2_maazounRescalePermuton`: exact
     identification of `(maazounRescalePermuton Δ z₀ β μ₀ μ₁ μ₂).toMeasure` restricted to the
     interior vertical strips with the rescaled pushforwards of `μ₁` and `μ₂`.
   * `mem_maazounIntervalY1_of_mem_support`, `mem_maazounIntervalY2_of_mem_support`,
     `ae_graphMeasure_mem_maazounIntervalY1`, `ae_graphMeasure_mem_maazounIntervalY2`: topological
     support and graph-function vertical localization over the interior subintervals.
   * `map_delta_fstSample_maazounSourceMeasure`: under `maazounSourceMeasure p P`, the pair
     `(Δ, X₀)` has product law `Dirichlet(1/2, 1/2, 1/2) ⊗ unitUniformMeasure`.
2. **Maazoun's graph-bijection and self-similarity theorems**:
   * `ae_exists_isAEMeasurePreservingBijection_biasedBrownianSeparable`: almost surely under
     `biasedBrownianSeparablePermutonLaw p`, the random permuton is induced via
     `Permuton.ofMeasurePreserving` by an almost-everywhere measure-preserving bijection on
     `[0, 1]`.
   * `maazoun_self_similar_biasedBrownianSeparable`: exact distributional invariance
     `maazounTransformLaw p (biasedBrownianSeparablePermutonLaw p) =
     biasedBrownianSeparablePermutonLaw p`.
3. **Recursive subsquare decomposition corollaries**:
   * `ae_graphMeasure_biasedBrownianSeparable`,
     `ae_measurePreserving_graphMeasure_biasedBrownianSeparable`,
     `hasLaw_maazounRescale_biasedBrownianSeparable`,
     `ae_maazounSource_of_ae_biasedBrownianSeparable`,
     `ae_maazounSource_bijection_and_subsquares`.

## Main definitions

* `ProbabilityTheory.maazounIntervalX1`, `ProbabilityTheory.maazounIntervalY1`,
  `ProbabilityTheory.maazounSubsquare1`, `ProbabilityTheory.maazounIntervalX2`,
  `ProbabilityTheory.maazounIntervalY2`, `ProbabilityTheory.maazounSubsquare2`.

## Main results

* `ProbabilityTheory.measure_maazounSubsquare1`, `ProbabilityTheory.measure_maazounSubsquare2`,
  `ProbabilityTheory.measure_strip_compl_maazounIntervalY1`,
  `ProbabilityTheory.measure_strip_compl_maazounIntervalY2`,
  `ProbabilityTheory.restrict_strip1_maazounRescalePermuton`,
  `ProbabilityTheory.restrict_strip2_maazounRescalePermuton`,
  `ProbabilityTheory.mem_maazounIntervalY1_of_mem_support`,
  `ProbabilityTheory.mem_maazounIntervalY2_of_mem_support`,
  `ProbabilityTheory.ae_graphMeasure_mem_maazounIntervalY1`,
  `ProbabilityTheory.ae_graphMeasure_mem_maazounIntervalY2`,
  `ProbabilityTheory.map_delta_fstSample_maazounSourceMeasure`.
* `ProbabilityTheory.ae_exists_isAEMeasurePreservingBijection_biasedBrownianSeparable`,
  `ProbabilityTheory.maazoun_self_similar_biasedBrownianSeparable`.
* `ProbabilityTheory.ae_graphMeasure_biasedBrownianSeparable`,
  `ProbabilityTheory.ae_measurePreserving_graphMeasure_biasedBrownianSeparable`,
  `ProbabilityTheory.hasLaw_maazounRescale_biasedBrownianSeparable`,
  `ProbabilityTheory.ae_maazounSource_of_ae_biasedBrownianSeparable`,
  `ProbabilityTheory.ae_maazounSource_bijection_and_subsquares`.
* `ProbabilityTheory.maazounRescalePermuton_id`, `ProbabilityTheory.maazounRescalePermuton_antiId`,
  `ProbabilityTheory.maazounTransformLaw_zero_id`,
  `ProbabilityTheory.maazounTransformLaw_one_antiId`,
  `ProbabilityTheory.biasedBrownianSeparable_extremal_base_cases`,
  `ProbabilityTheory.maazounTransformLaw_dirac_indep_ne`.

## References

* Mickaël Maazoun, *On the Brownian separable permuton*, Combinatorics, Probability and Computing
  29 (2020), no. 2, 241–266, doi:10.1017/S0963548319000300, Theorems 1.4 and 1.6.
* Balázs Maga, *On the approximation of permutons*, arXiv:2605.02298 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Interior Subsquares, Strip Restrictions, Support, and Innovation Marginals -/

/-- Horizontal projection `[Δ₀ X₀, Δ₀ X₀ + Δ₁]` of Maazoun's first interior subsquare. -/
def maazounIntervalX1 (Δ : Fin 3 → ℝ) (z₀ : ℝ × ℝ) : Set ℝ :=
  Set.Icc (Δ 0 * z₀.1) (Δ 0 * z₀.1 + Δ 1)

/-- Definitional unfolding of `maazounIntervalX1`. -/
theorem maazounIntervalX1_def (Δ : Fin 3 → ℝ) (z₀ : ℝ × ℝ) :
    maazounIntervalX1 Δ z₀ = Set.Icc (Δ 0 * z₀.1) (Δ 0 * z₀.1 + Δ 1) := by rfl

/-- Membership characterization for `maazounIntervalX1`. -/
@[simp, grind =]
theorem mem_maazounIntervalX1 (Δ : Fin 3 → ℝ) (z₀ : ℝ × ℝ) (x : ℝ) :
    x ∈ maazounIntervalX1 Δ z₀ ↔ Δ 0 * z₀.1 ≤ x ∧ x ≤ Δ 0 * z₀.1 + Δ 1 := by rfl

/-- Vertical projection of Maazoun's first interior subsquare. -/
def maazounIntervalY1 (Δ : Fin 3 → ℝ) (z₀ : ℝ × ℝ) (β : Bool) : Set ℝ :=
  Set.Icc (Δ 0 * z₀.2 + Δ 2 * (if β then 1 else 0))
    (Δ 0 * z₀.2 + Δ 2 * (if β then 1 else 0) + Δ 1)

/-- Definitional unfolding of `maazounIntervalY1`. -/
theorem maazounIntervalY1_def (Δ : Fin 3 → ℝ) (z₀ : ℝ × ℝ) (β : Bool) :
    maazounIntervalY1 Δ z₀ β =
      Set.Icc (Δ 0 * z₀.2 + Δ 2 * (if β then 1 else 0))
        (Δ 0 * z₀.2 + Δ 2 * (if β then 1 else 0) + Δ 1) := by rfl

/-- Membership characterization for `maazounIntervalY1`. -/
@[simp, grind =]
theorem mem_maazounIntervalY1 (Δ : Fin 3 → ℝ) (z₀ : ℝ × ℝ) (β : Bool) (y : ℝ) :
    y ∈ maazounIntervalY1 Δ z₀ β ↔
      Δ 0 * z₀.2 + Δ 2 * (if β then 1 else 0) ≤ y ∧
        y ≤ Δ 0 * z₀.2 + Δ 2 * (if β then 1 else 0) + Δ 1 := by rfl

/-- Maazoun's first interior subsquare `Q₁ = maazounIntervalX1 Δ z₀ ×ˢ maazounIntervalY1 Δ z₀ β`
of side length `Δ 1`. -/
def maazounSubsquare1 (Δ : Fin 3 → ℝ) (z₀ : ℝ × ℝ) (β : Bool) : Set (ℝ × ℝ) :=
  maazounIntervalX1 Δ z₀ ×ˢ maazounIntervalY1 Δ z₀ β

/-- Definitional unfolding of `maazounSubsquare1`. -/
theorem maazounSubsquare1_def (Δ : Fin 3 → ℝ) (z₀ : ℝ × ℝ) (β : Bool) :
    maazounSubsquare1 Δ z₀ β = maazounIntervalX1 Δ z₀ ×ˢ maazounIntervalY1 Δ z₀ β := by rfl

/-- Membership characterization for `maazounSubsquare1`. -/
@[simp, grind =]
theorem mem_maazounSubsquare1 (Δ : Fin 3 → ℝ) (z₀ : ℝ × ℝ) (β : Bool) (q : ℝ × ℝ) :
    q ∈ maazounSubsquare1 Δ z₀ β ↔
      q.1 ∈ maazounIntervalX1 Δ z₀ ∧ q.2 ∈ maazounIntervalY1 Δ z₀ β := by rfl

/-- Horizontal projection `[Δ₀ X₀ + Δ₁, Δ₀ X₀ + Δ₁ + Δ₂]` of Maazoun's second interior
subsquare. -/
def maazounIntervalX2 (Δ : Fin 3 → ℝ) (z₀ : ℝ × ℝ) : Set ℝ :=
  Set.Icc (Δ 0 * z₀.1 + Δ 1) (Δ 0 * z₀.1 + Δ 1 + Δ 2)

/-- Definitional unfolding of `maazounIntervalX2`. -/
theorem maazounIntervalX2_def (Δ : Fin 3 → ℝ) (z₀ : ℝ × ℝ) :
    maazounIntervalX2 Δ z₀ = Set.Icc (Δ 0 * z₀.1 + Δ 1) (Δ 0 * z₀.1 + Δ 1 + Δ 2) := by rfl

/-- Membership characterization for `maazounIntervalX2`. -/
@[simp, grind =]
theorem mem_maazounIntervalX2 (Δ : Fin 3 → ℝ) (z₀ : ℝ × ℝ) (x : ℝ) :
    x ∈ maazounIntervalX2 Δ z₀ ↔ Δ 0 * z₀.1 + Δ 1 ≤ x ∧ x ≤ Δ 0 * z₀.1 + Δ 1 + Δ 2 := by rfl

/-- Vertical projection of Maazoun's second interior subsquare. -/
def maazounIntervalY2 (Δ : Fin 3 → ℝ) (z₀ : ℝ × ℝ) (β : Bool) : Set ℝ :=
  Set.Icc (Δ 0 * z₀.2 + Δ 1 * (if β then 0 else 1))
    (Δ 0 * z₀.2 + Δ 1 * (if β then 0 else 1) + Δ 2)

/-- Definitional unfolding of `maazounIntervalY2`. -/
theorem maazounIntervalY2_def (Δ : Fin 3 → ℝ) (z₀ : ℝ × ℝ) (β : Bool) :
    maazounIntervalY2 Δ z₀ β =
      Set.Icc (Δ 0 * z₀.2 + Δ 1 * (if β then 0 else 1))
        (Δ 0 * z₀.2 + Δ 1 * (if β then 0 else 1) + Δ 2) := by rfl

/-- Membership characterization for `maazounIntervalY2`. -/
@[simp, grind =]
theorem mem_maazounIntervalY2 (Δ : Fin 3 → ℝ) (z₀ : ℝ × ℝ) (β : Bool) (y : ℝ) :
    y ∈ maazounIntervalY2 Δ z₀ β ↔
      Δ 0 * z₀.2 + Δ 1 * (if β then 0 else 1) ≤ y ∧
        y ≤ Δ 0 * z₀.2 + Δ 1 * (if β then 0 else 1) + Δ 2 := by rfl

/-- Maazoun's second interior subsquare `Q₂ = maazounIntervalX2 Δ z₀ ×ˢ maazounIntervalY2 Δ z₀ β`
of side length `Δ 2`. -/
def maazounSubsquare2 (Δ : Fin 3 → ℝ) (z₀ : ℝ × ℝ) (β : Bool) : Set (ℝ × ℝ) :=
  maazounIntervalX2 Δ z₀ ×ˢ maazounIntervalY2 Δ z₀ β

/-- Definitional unfolding of `maazounSubsquare2`. -/
theorem maazounSubsquare2_def (Δ : Fin 3 → ℝ) (z₀ : ℝ × ℝ) (β : Bool) :
    maazounSubsquare2 Δ z₀ β = maazounIntervalX2 Δ z₀ ×ˢ maazounIntervalY2 Δ z₀ β := by rfl

/-- Membership characterization for `maazounSubsquare2`. -/
@[simp, grind =]
theorem mem_maazounSubsquare2 (Δ : Fin 3 → ℝ) (z₀ : ℝ × ℝ) (β : Bool) (q : ℝ × ℝ) :
    q ∈ maazounSubsquare2 Δ z₀ β ↔
      q.1 ∈ maazounIntervalX2 Δ z₀ ∧ q.2 ∈ maazounIntervalY2 Δ z₀ β := by rfl

/-- `maazounSubsquare1` lies inside `[0, 1] × [0, 1]` for valid parameters. -/
theorem maazounSubsquare1_subset_unitSquare {Δ : Fin 3 → ℝ} {z₀ : ℝ × ℝ}
    (hΔ_nonneg : ∀ i, 0 ≤ Δ i) (hΔ_sum : ∑ i, Δ i = 1)
    (hz₀ : z₀ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (β : Bool) :
    maazounSubsquare1 Δ z₀ β ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  have hsum3 : Δ 0 + Δ 1 + Δ 2 = 1 := by simpa [Fin.sum_univ_three] using hΔ_sum
  have hd0 := hΔ_nonneg 0; have hd1 := hΔ_nonneg 1; have hd2 := hΔ_nonneg 2
  rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  cases β <;> simp only [↓reduceIte, Bool.false_eq_true, mul_zero, mul_one, add_zero] at hy1 hy2 <;>
    exact ⟨⟨by nlinarith [hz₀.1.1], by nlinarith [hz₀.1.2]⟩,
      ⟨by nlinarith [hz₀.2.1], by nlinarith [hz₀.2.2]⟩⟩

/-- `maazounSubsquare2` lies inside `[0, 1] × [0, 1]` for valid parameters. -/
theorem maazounSubsquare2_subset_unitSquare {Δ : Fin 3 → ℝ} {z₀ : ℝ × ℝ}
    (hΔ_nonneg : ∀ i, 0 ≤ Δ i) (hΔ_sum : ∑ i, Δ i = 1)
    (hz₀ : z₀ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (β : Bool) :
    maazounSubsquare2 Δ z₀ β ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  have hsum3 : Δ 0 + Δ 1 + Δ 2 = 1 := by simpa [Fin.sum_univ_three] using hΔ_sum
  have hd0 := hΔ_nonneg 0; have hd1 := hΔ_nonneg 1; have hd2 := hΔ_nonneg 2
  rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  cases β <;> simp only [↓reduceIte, Bool.false_eq_true, mul_zero, mul_one, add_zero] at hy1 hy2 <;>
    exact ⟨⟨by nlinarith [hz₀.1.1], by nlinarith [hz₀.1.2]⟩,
      ⟨by nlinarith [hz₀.2.1], by nlinarith [hz₀.2.2]⟩⟩

private lemma strip_mass_intervalX1 {Δ : Fin 3 → ℝ} {z₀ : ℝ × ℝ}
    (hΔ_nonneg : ∀ i, 0 ≤ Δ i) (hΔ_sum : ∑ i, Δ i = 1)
    (hz₀ : z₀ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (μ : Permuton) :
    μ.toMeasure (maazounIntervalX1 Δ z₀ ×ˢ Set.univ) = ENNReal.ofReal (Δ 1) := by
  have hsum3 : Δ 0 + Δ 1 + Δ 2 = 1 := by simpa [Fin.sum_univ_three] using hΔ_sum
  have hmeas : MeasurableSet (maazounIntervalX1 Δ z₀) := measurableSet_Icc
  rw [μ.isPermuton.isCoupling.measure_prod_univ hmeas, unitUniformMeasure_def,
    Measure.restrict_apply hmeas]
  have hsub : maazounIntervalX1 Δ z₀ ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦
    ⟨by nlinarith [hx.1, hz₀.1.1, hΔ_nonneg 0],
      by nlinarith [hx.2, hz₀.1.2, hΔ_nonneg 0, hΔ_nonneg 2]⟩
  rw [Set.inter_eq_left.mpr hsub, maazounIntervalX1_def, Real.volume_Icc, add_sub_cancel_left]

private lemma strip_mass_intervalX2 {Δ : Fin 3 → ℝ} {z₀ : ℝ × ℝ}
    (hΔ_nonneg : ∀ i, 0 ≤ Δ i) (hΔ_sum : ∑ i, Δ i = 1)
    (hz₀ : z₀ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (μ : Permuton) :
    μ.toMeasure (maazounIntervalX2 Δ z₀ ×ˢ Set.univ) = ENNReal.ofReal (Δ 2) := by
  have hsum3 : Δ 0 + Δ 1 + Δ 2 = 1 := by simpa [Fin.sum_univ_three] using hΔ_sum
  have hmeas : MeasurableSet (maazounIntervalX2 Δ z₀) := measurableSet_Icc
  rw [μ.isPermuton.isCoupling.measure_prod_univ hmeas, unitUniformMeasure_def,
    Measure.restrict_apply hmeas]
  have hsub : maazounIntervalX2 Δ z₀ ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦
    ⟨by nlinarith [hx.1, hz₀.1.1, hΔ_nonneg 0, hΔ_nonneg 1],
      by nlinarith [hx.2, hz₀.1.2, hΔ_nonneg 0]⟩
  rw [Set.inter_eq_left.mpr hsub, maazounIntervalX2_def, Real.volume_Icc, add_sub_cancel_left]

/-- **Exact mass of `maazounSubsquare1`**: for valid `(Δ, z₀)`,
`(maazounRescalePermuton Δ z₀ β μ₀ μ₁ μ₂).toMeasure (maazounSubsquare1 Δ z₀ β) =
ENNReal.ofReal (Δ 1)`. -/
theorem measure_maazounSubsquare1 {Δ : Fin 3 → ℝ} {z₀ : ℝ × ℝ}
    (hΔ_nonneg : ∀ i, 0 ≤ Δ i) (hΔ_sum : ∑ i, Δ i = 1)
    (hz₀ : z₀ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (β : Bool) (μ₀ μ₁ μ₂ : Permuton) :
    (maazounRescalePermuton Δ z₀ β μ₀ μ₁ μ₂).toMeasure (maazounSubsquare1 Δ z₀ β) =
      ENNReal.ofReal (Δ 1) := by
  let μ := maazounRescalePermuton Δ z₀ β μ₀ μ₁ μ₂
  have hd1 := hΔ_nonneg 1
  have hQ1_meas : MeasurableSet (maazounSubsquare1 Δ z₀ β) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hupper : μ.toMeasure (maazounSubsquare1 Δ z₀ β) ≤ ENNReal.ofReal (Δ 1) :=
    (measure_mono (Set.prod_mono_right (Set.subset_univ _))).trans_eq
      (strip_mass_intervalX1 hΔ_nonneg hΔ_sum hz₀ μ)
  have hlower : ENNReal.ofReal (Δ 1) ≤ μ.toMeasure (maazounSubsquare1 Δ z₀ β) := by
    change ENNReal.ofReal (Δ 1) ≤
      (maazounRescalePermuton Δ z₀ β μ₀ μ₁ μ₂).toMeasure (maazounSubsquare1 Δ z₀ β)
    rw [toMeasure_maazounRescalePermuton_of_valid hΔ_nonneg hΔ_sum hz₀]
    have hsub_θ1 : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ⊆
        maazounTheta1 Δ z₀ β ⁻¹' maazounSubsquare1 Δ z₀ β := by
      rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      simp only [Set.mem_preimage, maazounSubsquare1_def, maazounIntervalX1_def,
        maazounIntervalY1_def, maazounTheta1_apply, Set.mem_prod, Set.mem_Icc]
      exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
    have hfull : μ₁.toMeasure (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = 1 := by
      have htot := measure_add_measure_compl
        (s := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (measurableSet_Icc.prod measurableSet_Icc)
        (μ := μ₁.toMeasure)
      rw [μ₁.isPermuton.measure_compl_Icc_prod_Icc, add_zero, measure_univ] at htot
      exact htot
    have hmap1 : (μ₁.toMeasure.map (maazounTheta1 Δ z₀ β)) (maazounSubsquare1 Δ z₀ β) = 1 := by
      rw [Measure.map_apply (measurable_maazounTheta1 Δ z₀ β) hQ1_meas]
      exact le_antisymm prob_le_one (hfull ▸ measure_mono hsub_θ1)
    simp only [maazounRescaleMeasure_def, add_apply, smul_apply, smul_eq_mul, hmap1, mul_one]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left zero_le) zero_le
  exact le_antisymm hupper hlower

/-- **Vertical strip concentration of `maazounSubsquare1`**: outside `maazounIntervalY1 Δ z₀ β`,
the vertical strip `maazounIntervalX1 Δ z₀ ×ˢ ℝ` has `maazounRescalePermuton`-measure zero. -/
theorem measure_strip_compl_maazounIntervalY1 {Δ : Fin 3 → ℝ} {z₀ : ℝ × ℝ}
    (hΔ_nonneg : ∀ i, 0 ≤ Δ i) (hΔ_sum : ∑ i, Δ i = 1)
    (hz₀ : z₀ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (β : Bool) (μ₀ μ₁ μ₂ : Permuton) :
    (maazounRescalePermuton Δ z₀ β μ₀ μ₁ μ₂).toMeasure
      (maazounIntervalX1 Δ z₀ ×ˢ (maazounIntervalY1 Δ z₀ β)ᶜ) = 0 := by
  have hQ1_meas : MeasurableSet (maazounSubsquare1 Δ z₀ β) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hdiff : maazounIntervalX1 Δ z₀ ×ˢ (maazounIntervalY1 Δ z₀ β)ᶜ =
      (maazounIntervalX1 Δ z₀ ×ˢ Set.univ) \ maazounSubsquare1 Δ z₀ β := by
    ext ⟨x, y⟩
    simp only [maazounSubsquare1_def, Set.mem_prod, Set.mem_compl_iff, Set.mem_sdiff,
      Set.mem_univ, and_true, not_and]
    exact ⟨fun ⟨hx, hy⟩ ↦ ⟨hx, fun _ ↦ hy⟩, fun ⟨hx, h⟩ ↦ ⟨hx, h hx⟩⟩
  have hsub1 : maazounSubsquare1 Δ z₀ β ⊆ maazounIntervalX1 Δ z₀ ×ˢ Set.univ := by
    rw [maazounSubsquare1_def]; exact Set.prod_mono_right (Set.subset_univ _)
  rw [hdiff, measure_sdiff hsub1 hQ1_meas.nullMeasurableSet (measure_ne_top _ _),
    strip_mass_intervalX1 hΔ_nonneg hΔ_sum hz₀ _,
    measure_maazounSubsquare1 hΔ_nonneg hΔ_sum hz₀ β μ₀ μ₁ μ₂, tsub_self]

/-- **Exact mass of `maazounSubsquare2`**: for valid `(Δ, z₀)`,
`(maazounRescalePermuton Δ z₀ β μ₀ μ₁ μ₂).toMeasure (maazounSubsquare2 Δ z₀ β) =
ENNReal.ofReal (Δ 2)`. -/
theorem measure_maazounSubsquare2 {Δ : Fin 3 → ℝ} {z₀ : ℝ × ℝ}
    (hΔ_nonneg : ∀ i, 0 ≤ Δ i) (hΔ_sum : ∑ i, Δ i = 1)
    (hz₀ : z₀ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (β : Bool) (μ₀ μ₁ μ₂ : Permuton) :
    (maazounRescalePermuton Δ z₀ β μ₀ μ₁ μ₂).toMeasure (maazounSubsquare2 Δ z₀ β) =
      ENNReal.ofReal (Δ 2) := by
  let μ := maazounRescalePermuton Δ z₀ β μ₀ μ₁ μ₂
  have hd2 := hΔ_nonneg 2
  have hQ2_meas : MeasurableSet (maazounSubsquare2 Δ z₀ β) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hupper : μ.toMeasure (maazounSubsquare2 Δ z₀ β) ≤ ENNReal.ofReal (Δ 2) :=
    (measure_mono (Set.prod_mono_right (Set.subset_univ _))).trans_eq
      (strip_mass_intervalX2 hΔ_nonneg hΔ_sum hz₀ μ)
  have hlower : ENNReal.ofReal (Δ 2) ≤ μ.toMeasure (maazounSubsquare2 Δ z₀ β) := by
    change ENNReal.ofReal (Δ 2) ≤
      (maazounRescalePermuton Δ z₀ β μ₀ μ₁ μ₂).toMeasure (maazounSubsquare2 Δ z₀ β)
    rw [toMeasure_maazounRescalePermuton_of_valid hΔ_nonneg hΔ_sum hz₀]
    have hsub_θ2 : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ⊆
        maazounTheta2 Δ z₀ β ⁻¹' maazounSubsquare2 Δ z₀ β := by
      rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      simp only [Set.mem_preimage, maazounSubsquare2_def, maazounIntervalX2_def,
        maazounIntervalY2_def, maazounTheta2_apply, Set.mem_prod, Set.mem_Icc]
      exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
    have hfull : μ₂.toMeasure (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = 1 := by
      have htot := measure_add_measure_compl
        (s := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (measurableSet_Icc.prod measurableSet_Icc)
        (μ := μ₂.toMeasure)
      rw [μ₂.isPermuton.measure_compl_Icc_prod_Icc, add_zero, measure_univ] at htot
      exact htot
    have hmap2 : (μ₂.toMeasure.map (maazounTheta2 Δ z₀ β)) (maazounSubsquare2 Δ z₀ β) = 1 := by
      rw [Measure.map_apply (measurable_maazounTheta2 Δ z₀ β) hQ2_meas]
      exact le_antisymm prob_le_one (hfull ▸ measure_mono hsub_θ2)
    simp only [maazounRescaleMeasure_def, add_apply, smul_apply, smul_eq_mul, hmap2, mul_one]
    exact le_add_of_nonneg_left zero_le
  exact le_antisymm hupper hlower

/-- **Vertical strip concentration of `maazounSubsquare2`**: outside `maazounIntervalY2 Δ z₀ β`,
the vertical strip `maazounIntervalX2 Δ z₀ ×ˢ ℝ` has `maazounRescalePermuton`-measure zero. -/
theorem measure_strip_compl_maazounIntervalY2 {Δ : Fin 3 → ℝ} {z₀ : ℝ × ℝ}
    (hΔ_nonneg : ∀ i, 0 ≤ Δ i) (hΔ_sum : ∑ i, Δ i = 1)
    (hz₀ : z₀ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (β : Bool) (μ₀ μ₁ μ₂ : Permuton) :
    (maazounRescalePermuton Δ z₀ β μ₀ μ₁ μ₂).toMeasure
      (maazounIntervalX2 Δ z₀ ×ˢ (maazounIntervalY2 Δ z₀ β)ᶜ) = 0 := by
  have hQ2_meas : MeasurableSet (maazounSubsquare2 Δ z₀ β) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hdiff : maazounIntervalX2 Δ z₀ ×ˢ (maazounIntervalY2 Δ z₀ β)ᶜ =
      (maazounIntervalX2 Δ z₀ ×ˢ Set.univ) \ maazounSubsquare2 Δ z₀ β := by
    ext ⟨x, y⟩
    simp only [maazounSubsquare2_def, Set.mem_prod, Set.mem_compl_iff, Set.mem_sdiff,
      Set.mem_univ, and_true, not_and]
    exact ⟨fun ⟨hx, hy⟩ ↦ ⟨hx, fun _ ↦ hy⟩, fun ⟨hx, h⟩ ↦ ⟨hx, h hx⟩⟩
  have hsub2 : maazounSubsquare2 Δ z₀ β ⊆ maazounIntervalX2 Δ z₀ ×ˢ Set.univ := by
    rw [maazounSubsquare2_def]; exact Set.prod_mono_right (Set.subset_univ _)
  rw [hdiff, measure_sdiff hsub2 hQ2_meas.nullMeasurableSet (measure_ne_top _ _),
    strip_mass_intervalX2 hΔ_nonneg hΔ_sum hz₀ _,
    measure_maazounSubsquare2 hΔ_nonneg hΔ_sum hz₀ β μ₀ μ₁ μ₂, tsub_self]

private lemma measure_eq_of_le_of_univ_eq {α : Type*} [MeasurableSpace α]
    {ν₁ ν₂ : Measure α} [IsFiniteMeasure ν₂]
    (hle : ν₁ ≤ ν₂) (huniv : ν₁ Set.univ = ν₂ Set.univ) : ν₁ = ν₂ := by
  ext s hs
  have h1 : ν₁ s ≤ ν₂ s := hle s
  have h2 : ν₁ sᶜ ≤ ν₂ sᶜ := hle sᶜ
  have hsum1 : ν₁ s + ν₁ sᶜ = ν₁ Set.univ := measure_add_measure_compl hs
  have hsum2 : ν₂ s + ν₂ sᶜ = ν₂ Set.univ := measure_add_measure_compl hs
  have htop_s : ν₂ s ≠ ⊤ := measure_ne_top ν₂ s
  have htop_sc : ν₂ sᶜ ≠ ⊤ := measure_ne_top ν₂ sᶜ
  have htop1_s : ν₁ s ≠ ⊤ := ne_top_of_le_ne_top htop_s h1
  have htop1_sc : ν₁ sᶜ ≠ ⊤ := ne_top_of_le_ne_top htop_sc h2
  rw [← ENNReal.ofReal_toReal htop1_s, ← ENNReal.ofReal_toReal htop_s]
  congr 1
  have hr1 : (ν₁ s).toReal ≤ (ν₂ s).toReal := ENNReal.toReal_mono htop_s h1
  have hr2 : (ν₁ sᶜ).toReal ≤ (ν₂ sᶜ).toReal := ENNReal.toReal_mono htop_sc h2
  have h_eq : (ν₁ s).toReal + (ν₁ sᶜ).toReal = (ν₂ s).toReal + (ν₂ sᶜ).toReal := by
    rw [← ENNReal.toReal_add htop1_s htop1_sc, ← ENNReal.toReal_add htop_s htop_sc,
      hsum1, hsum2, huniv]
  linarith

/-- **Exact first interior strip restriction**: on `maazounIntervalX1 Δ z₀ ×ˢ Set.univ`,
`(maazounRescalePermuton Δ z₀ β μ₀ μ₁ μ₂).toMeasure` restricts to
`ENNReal.ofReal (Δ 1) • μ₁.toMeasure.map (maazounTheta1 Δ z₀ β)`. -/
theorem restrict_strip1_maazounRescalePermuton {Δ : Fin 3 → ℝ} {z₀ : ℝ × ℝ}
    (hΔ_nonneg : ∀ i, 0 ≤ Δ i) (hΔ_sum : ∑ i, Δ i = 1)
    (hz₀ : z₀ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (β : Bool) (μ₀ μ₁ μ₂ : Permuton) :
    (maazounRescalePermuton Δ z₀ β μ₀ μ₁ μ₂).toMeasure.restrict
        (maazounIntervalX1 Δ z₀ ×ˢ Set.univ) =
      ENNReal.ofReal (Δ 1) • μ₁.toMeasure.map (maazounTheta1 Δ z₀ β) := by
  let μ := maazounRescalePermuton Δ z₀ β μ₀ μ₁ μ₂
  let S₁ : Set (ℝ × ℝ) := maazounIntervalX1 Δ z₀ ×ˢ Set.univ
  have hS₁ : MeasurableSet S₁ := measurableSet_Icc.prod MeasurableSet.univ
  let m₁ := ENNReal.ofReal (Δ 1) • μ₁.toMeasure.map (maazounTheta1 Δ z₀ β)
  have hm₁_compl : m₁ S₁ᶜ = 0 := by
    simp only [m₁, smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_maazounTheta1 Δ z₀ β) hS₁.compl]
    have hsub : maazounTheta1 Δ z₀ β ⁻¹' S₁ᶜ ⊆ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ := by
      rintro ⟨x, y⟩ hx ⟨⟨hx0, hx1⟩, _⟩
      apply hx
      simp only [S₁, maazounIntervalX1_def, maazounTheta1_apply, Set.mem_prod, Set.mem_Icc,
        Set.mem_univ, and_true]
      exact ⟨by nlinarith [hΔ_nonneg 1], by nlinarith [hΔ_nonneg 1]⟩
    rw [measure_mono_null hsub μ₁.isPermuton.measure_compl_Icc_prod_Icc, mul_zero]
  have hm₁_rest : m₁.restrict S₁ = m₁ := by
    ext A hA
    rw [Measure.restrict_apply hA]
    conv_rhs => rw [← Set.inter_union_sdiff A S₁]
    rw [measure_union (disjoint_sdiff_self_right.mono_left Set.inter_subset_right) (hA.diff hS₁),
      measure_mono_null (fun _ (hx : _ ∈ A \ S₁) ↦ hx.2) hm₁_compl, add_zero]
  have hle_raw : m₁ ≤ μ.toMeasure := fun A ↦ by
    change m₁ A ≤ (maazounRescalePermuton Δ z₀ β μ₀ μ₁ μ₂).toMeasure A
    rw [toMeasure_maazounRescalePermuton_of_valid hΔ_nonneg hΔ_sum hz₀, maazounRescaleMeasure_def]
    simp only [add_apply]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left zero_le) zero_le
  have hle : m₁ ≤ μ.toMeasure.restrict S₁ := hm₁_rest ▸ Measure.restrict_mono subset_rfl hle_raw
  have hstrip : (μ.toMeasure.restrict S₁) Set.univ = ENNReal.ofReal (Δ 1) := by
    rw [Measure.restrict_apply_univ]
    exact strip_mass_intervalX1 hΔ_nonneg hΔ_sum hz₀ μ
  have hm₁_univ : m₁ Set.univ = ENNReal.ofReal (Δ 1) := by
    simp [m₁, Measure.map_apply (measurable_maazounTheta1 Δ z₀ β) MeasurableSet.univ]
  exact (measure_eq_of_le_of_univ_eq hle (hm₁_univ.trans hstrip.symm)).symm

/-- **Exact second interior strip restriction**: on `maazounIntervalX2 Δ z₀ ×ˢ Set.univ`,
`(maazounRescalePermuton Δ z₀ β μ₀ μ₁ μ₂).toMeasure` restricts to
`ENNReal.ofReal (Δ 2) • μ₂.toMeasure.map (maazounTheta2 Δ z₀ β)`. -/
theorem restrict_strip2_maazounRescalePermuton {Δ : Fin 3 → ℝ} {z₀ : ℝ × ℝ}
    (hΔ_nonneg : ∀ i, 0 ≤ Δ i) (hΔ_sum : ∑ i, Δ i = 1)
    (hz₀ : z₀ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (β : Bool) (μ₀ μ₁ μ₂ : Permuton) :
    (maazounRescalePermuton Δ z₀ β μ₀ μ₁ μ₂).toMeasure.restrict
        (maazounIntervalX2 Δ z₀ ×ˢ Set.univ) =
      ENNReal.ofReal (Δ 2) • μ₂.toMeasure.map (maazounTheta2 Δ z₀ β) := by
  let μ := maazounRescalePermuton Δ z₀ β μ₀ μ₁ μ₂
  let S₂ : Set (ℝ × ℝ) := maazounIntervalX2 Δ z₀ ×ˢ Set.univ
  have hS₂ : MeasurableSet S₂ := measurableSet_Icc.prod MeasurableSet.univ
  let m₂ := ENNReal.ofReal (Δ 2) • μ₂.toMeasure.map (maazounTheta2 Δ z₀ β)
  have hm₂_compl : m₂ S₂ᶜ = 0 := by
    simp only [m₂, smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_maazounTheta2 Δ z₀ β) hS₂.compl]
    have hsub : maazounTheta2 Δ z₀ β ⁻¹' S₂ᶜ ⊆ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ := by
      rintro ⟨x, y⟩ hx ⟨⟨hx0, hx1⟩, _⟩
      apply hx
      simp only [S₂, maazounIntervalX2_def, maazounTheta2_apply, Set.mem_prod, Set.mem_Icc,
        Set.mem_univ, and_true]
      exact ⟨by nlinarith [hΔ_nonneg 2], by nlinarith [hΔ_nonneg 2]⟩
    rw [measure_mono_null hsub μ₂.isPermuton.measure_compl_Icc_prod_Icc, mul_zero]
  have hm₂_rest : m₂.restrict S₂ = m₂ := by
    ext A hA
    rw [Measure.restrict_apply hA]
    conv_rhs => rw [← Set.inter_union_sdiff A S₂]
    rw [measure_union (disjoint_sdiff_self_right.mono_left Set.inter_subset_right) (hA.diff hS₂),
      measure_mono_null (fun _ (hx : _ ∈ A \ S₂) ↦ hx.2) hm₂_compl, add_zero]
  have hle_raw : m₂ ≤ μ.toMeasure := fun A ↦ by
    change m₂ A ≤ (maazounRescalePermuton Δ z₀ β μ₀ μ₁ μ₂).toMeasure A
    rw [toMeasure_maazounRescalePermuton_of_valid hΔ_nonneg hΔ_sum hz₀, maazounRescaleMeasure_def]
    simp only [add_apply]
    exact le_add_of_nonneg_left zero_le
  have hle : m₂ ≤ μ.toMeasure.restrict S₂ := hm₂_rest ▸ Measure.restrict_mono subset_rfl hle_raw
  have hstrip : (μ.toMeasure.restrict S₂) Set.univ = ENNReal.ofReal (Δ 2) := by
    rw [Measure.restrict_apply_univ]
    exact strip_mass_intervalX2 hΔ_nonneg hΔ_sum hz₀ μ
  have hm₂_univ : m₂ Set.univ = ENNReal.ofReal (Δ 2) := by
    simp [m₂, Measure.map_apply (measurable_maazounTheta2 Δ z₀ β) MeasurableSet.univ]
  exact (measure_eq_of_le_of_univ_eq hle (hm₂_univ.trans hstrip.symm)).symm

/-- **Topological support localization over the first open horizontal interval**: every point
`q ∈ (maazounRescalePermuton Δ z₀ β μ₀ μ₁ μ₂).toMeasure.support` with
`q.1 ∈ Set.Ioo (Δ 0 * z₀.1) (Δ 0 * z₀.1 + Δ 1)` satisfies `q.2 ∈ maazounIntervalY1 Δ z₀ β`. -/
theorem mem_maazounIntervalY1_of_mem_support {Δ : Fin 3 → ℝ} {z₀ : ℝ × ℝ}
    (hΔ_nonneg : ∀ i, 0 ≤ Δ i) (hΔ_sum : ∑ i, Δ i = 1)
    (hz₀ : z₀ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    {β : Bool} {μ₀ μ₁ μ₂ : Permuton} {q : ℝ × ℝ}
    (hq : q ∈ (maazounRescalePermuton Δ z₀ β μ₀ μ₁ μ₂).toMeasure.support)
    (hqx : q.1 ∈ Set.Ioo (Δ 0 * z₀.1) (Δ 0 * z₀.1 + Δ 1)) :
    q.2 ∈ maazounIntervalY1 Δ z₀ β := by
  by_contra hnot
  let U : Set (ℝ × ℝ) := Set.Ioo (Δ 0 * z₀.1) (Δ 0 * z₀.1 + Δ 1) ×ˢ (maazounIntervalY1 Δ z₀ β)ᶜ
  have hU_open : IsOpen U := isOpen_Ioo.prod isClosed_Icc.isOpen_compl
  have hpos : 0 < (maazounRescalePermuton Δ z₀ β μ₀ μ₁ μ₂).toMeasure U := by
    rw [Measure.support_eq_forall_isOpen] at hq
    exact hq U ⟨hqx, hnot⟩ hU_open
  have hsub : U ⊆ maazounIntervalX1 Δ z₀ ×ˢ (maazounIntervalY1 Δ z₀ β)ᶜ :=
    Set.prod_mono_left Set.Ioo_subset_Icc_self
  exact hpos.ne' (measure_mono_null hsub
    (measure_strip_compl_maazounIntervalY1 hΔ_nonneg hΔ_sum hz₀ β μ₀ μ₁ μ₂))

/-- **Topological support localization over the second open horizontal interval**: every point
`q ∈ (maazounRescalePermuton Δ z₀ β μ₀ μ₁ μ₂).toMeasure.support` with
`q.1 ∈ Set.Ioo (Δ 0 * z₀.1 + Δ 1) (Δ 0 * z₀.1 + Δ 1 + Δ 2)` satisfies
`q.2 ∈ maazounIntervalY2 Δ z₀ β`. -/
theorem mem_maazounIntervalY2_of_mem_support {Δ : Fin 3 → ℝ} {z₀ : ℝ × ℝ}
    (hΔ_nonneg : ∀ i, 0 ≤ Δ i) (hΔ_sum : ∑ i, Δ i = 1)
    (hz₀ : z₀ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    {β : Bool} {μ₀ μ₁ μ₂ : Permuton} {q : ℝ × ℝ}
    (hq : q ∈ (maazounRescalePermuton Δ z₀ β μ₀ μ₁ μ₂).toMeasure.support)
    (hqx : q.1 ∈ Set.Ioo (Δ 0 * z₀.1 + Δ 1) (Δ 0 * z₀.1 + Δ 1 + Δ 2)) :
    q.2 ∈ maazounIntervalY2 Δ z₀ β := by
  by_contra hnot
  let U : Set (ℝ × ℝ) :=
    Set.Ioo (Δ 0 * z₀.1 + Δ 1) (Δ 0 * z₀.1 + Δ 1 + Δ 2) ×ˢ (maazounIntervalY2 Δ z₀ β)ᶜ
  have hU_open : IsOpen U := isOpen_Ioo.prod isClosed_Icc.isOpen_compl
  have hpos : 0 < (maazounRescalePermuton Δ z₀ β μ₀ μ₁ μ₂).toMeasure U := by
    rw [Measure.support_eq_forall_isOpen] at hq
    exact hq U ⟨hqx, hnot⟩ hU_open
  have hsub : U ⊆ maazounIntervalX2 Δ z₀ ×ˢ (maazounIntervalY2 Δ z₀ β)ᶜ :=
    Set.prod_mono_left Set.Ioo_subset_Icc_self
  exact hpos.ne' (measure_mono_null hsub
    (measure_strip_compl_maazounIntervalY2 hΔ_nonneg hΔ_sum hz₀ β μ₀ μ₁ μ₂))

/-- If `(maazounRescalePermuton Δ z₀ β μ₀ μ₁ μ₂).toMeasure = graphMeasure f` for measurable `f`,
then `unitUniformMeasure`-a.e. `x ∈ maazounIntervalX1 Δ z₀` satisfies
`f x ∈ maazounIntervalY1 Δ z₀ β`. -/
theorem ae_graphMeasure_mem_maazounIntervalY1 {Δ : Fin 3 → ℝ} {z₀ : ℝ × ℝ}
    (hΔ_nonneg : ∀ i, 0 ≤ Δ i) (hΔ_sum : ∑ i, Δ i = 1)
    (hz₀ : z₀ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    {β : Bool} {μ₀ μ₁ μ₂ : Permuton} {f : ℝ → ℝ} (hf : Measurable f)
    (hgraph : (maazounRescalePermuton Δ z₀ β μ₀ μ₁ μ₂).toMeasure = graphMeasure f) :
    ∀ᵐ x ∂unitUniformMeasure, x ∈ maazounIntervalX1 Δ z₀ → f x ∈ maazounIntervalY1 Δ z₀ β := by
  have hzero := measure_strip_compl_maazounIntervalY1 hΔ_nonneg hΔ_sum hz₀ β μ₀ μ₁ μ₂
  have hm_pair : Measurable (fun x : ℝ ↦ (x, f x)) := Measurable.prodMk (by fun_prop) hf
  have hrect : MeasurableSet (maazounIntervalX1 Δ z₀ ×ˢ (maazounIntervalY1 Δ z₀ β)ᶜ) :=
    measurableSet_Icc.prod measurableSet_Icc.compl
  rw [hgraph, graphMeasure_def, Measure.map_apply hm_pair hrect] at hzero
  rw [ae_iff]
  have hset : {x : ℝ | ¬ (x ∈ maazounIntervalX1 Δ z₀ → f x ∈ maazounIntervalY1 Δ z₀ β)} =
      (fun x : ℝ ↦ (x, f x)) ⁻¹' (maazounIntervalX1 Δ z₀ ×ˢ (maazounIntervalY1 Δ z₀ β)ᶜ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_compl_iff, not_imp]
  rwa [hset]

/-- If `(maazounRescalePermuton Δ z₀ β μ₀ μ₁ μ₂).toMeasure = graphMeasure f` for measurable `f`,
then `unitUniformMeasure`-a.e. `x ∈ maazounIntervalX2 Δ z₀` satisfies
`f x ∈ maazounIntervalY2 Δ z₀ β`. -/
theorem ae_graphMeasure_mem_maazounIntervalY2 {Δ : Fin 3 → ℝ} {z₀ : ℝ × ℝ}
    (hΔ_nonneg : ∀ i, 0 ≤ Δ i) (hΔ_sum : ∑ i, Δ i = 1)
    (hz₀ : z₀ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    {β : Bool} {μ₀ μ₁ μ₂ : Permuton} {f : ℝ → ℝ} (hf : Measurable f)
    (hgraph : (maazounRescalePermuton Δ z₀ β μ₀ μ₁ μ₂).toMeasure = graphMeasure f) :
    ∀ᵐ x ∂unitUniformMeasure, x ∈ maazounIntervalX2 Δ z₀ → f x ∈ maazounIntervalY2 Δ z₀ β := by
  have hzero := measure_strip_compl_maazounIntervalY2 hΔ_nonneg hΔ_sum hz₀ β μ₀ μ₁ μ₂
  have hm_pair : Measurable (fun x : ℝ ↦ (x, f x)) := Measurable.prodMk (by fun_prop) hf
  have hrect : MeasurableSet (maazounIntervalX2 Δ z₀ ×ˢ (maazounIntervalY2 Δ z₀ β)ᶜ) :=
    measurableSet_Icc.prod measurableSet_Icc.compl
  rw [hgraph, graphMeasure_def, Measure.map_apply hm_pair hrect] at hzero
  rw [ae_iff]
  have hset : {x : ℝ | ¬ (x ∈ maazounIntervalX2 Δ z₀ → f x ∈ maazounIntervalY2 Δ z₀ β)} =
      (fun x : ℝ ↦ (x, f x)) ⁻¹' (maazounIntervalX2 Δ z₀ ×ˢ (maazounIntervalY2 Δ z₀ β)ᶜ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_compl_iff, not_imp]
  rwa [hset]

/-- Under `maazounSourceMeasure p P` for any probability measure `P` on `Permuton`, the pair
`(Δ, X₀)` of the Dirichlet split vector and first sampled coordinate has exact product law
`Dirichlet(1/2, 1/2, 1/2) ⊗ unitUniformMeasure`. -/
theorem map_delta_fstSample_maazounSourceMeasure (p : unitInterval) (P : Measure Permuton)
    [IsProbabilityMeasure P] :
    (maazounSourceMeasure p P).map (fun s ↦ (s.1, s.2.1.2.1)) =
      (TauCeti.Probability.dirichletMeasure (fun _ : Fin 3 ↦ (1 / 2 : ℝ))).prod
        unitUniformMeasure := by
  let _ : IsProbabilityMeasure
      (TauCeti.Probability.dirichletMeasure (fun _ : Fin 3 ↦ (1 / 2 : ℝ))) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure (fun _ ↦ by norm_num)
  have hm_proj : Measurable
      (fun r : (Permuton × (ℝ × ℝ)) × (Permuton × (Permuton × Bool)) ↦ r.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hcomp : (fun s : EuclideanSpace ℝ (Fin 3) ×
      ((Permuton × (ℝ × ℝ)) × (Permuton × (Permuton × Bool))) ↦ (s.1, s.2.1.2.1)) =
      Prod.map _root_.id (fun r ↦ r.1.2.1) := rfl
  rw [maazounSourceMeasure_def, hcomp, ← Measure.map_prod_map _ _ measurable_id hm_proj,
    Measure.map_id]
  congr 1
  have hcomp2 : (fun r : (Permuton × (ℝ × ℝ)) × (Permuton × (Permuton × Bool)) ↦ r.1.2.1) =
      (fun q : Permuton × (ℝ × ℝ) ↦ q.2.1) ∘ Prod.fst := rfl
  rw [hcomp2, ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul, Permuton.map_compProd_sampleKernel_fst]

/-! ### 2. Maazoun's Bijection and Self-Similarity Theorems -/

/-- **Maazoun's almost-sure graph-bijection theorem for the biased Brownian separable
permuton**: for every bias `p : unitInterval`, `biasedBrownianSeparablePermutonLaw p`-almost
every permuton `μ` is induced via `Permuton.ofMeasurePreserving` by an almost-everywhere
measure-preserving bijection on `[0, 1]`.

Reference: Mickaël Maazoun (2020), *On the Brownian separable permuton*, *Combinatorics,
Probability and Computing* 29, no. 2, pp. 241–266, Cambridge University Press,
doi:10.1017/S0963548319000300, Theorem 1.4. -/
theorem ae_exists_isAEMeasurePreservingBijection_biasedBrownianSeparable
    (p : unitInterval) :
    ∀ᵐ μ ∂(biasedBrownianSeparablePermutonLaw p),
      ∃ (f : ℝ → ℝ) (hf : IsAEMeasurePreservingBijection f),
        μ = Permuton.ofMeasurePreserving f hf.measurePreserving :=
  PaperLib.ProbabilityTheory.ae_graphBijection_biasedBrownianSeparable p

/-- **Maazoun's distributional self-similarity theorem for the biased Brownian separable
permuton**: for every bias `p : unitInterval`, `biasedBrownianSeparablePermutonLaw p` is an
exact fixed point of Maazoun's three-piece rescaling operator `maazounTransformLaw p`.

Reference: Mickaël Maazoun (2020), *On the Brownian separable permuton*, *Combinatorics,
Probability and Computing* 29, no. 2, pp. 241–266, Cambridge University Press,
doi:10.1017/S0963548319000300, Theorem 1.6. -/
theorem maazoun_self_similar_biasedBrownianSeparable (p : unitInterval) :
    maazounTransformLaw p (biasedBrownianSeparablePermutonLaw p) =
      biasedBrownianSeparablePermutonLaw p := by
  open PaperLib.ProbabilityTheory in
  exact maazounTransformLaw_eq_of_annealedSampledPermLaw_eq_catalanSignedTreePermLaw p
    (biasedBrownianSeparablePermutonLaw p)
    (annealedSampledPermLaw_biasedBrownianSeparablePermutonLaw p)

/-! ### 3. Recursive Subsquare Decomposition Corollaries -/

/-- Almost surely under `biasedBrownianSeparablePermutonLaw p`, `μ.toMeasure` is the graph measure
`graphMeasure f` of an almost-everywhere measure-preserving bijection `f`. -/
theorem ae_graphMeasure_biasedBrownianSeparable (p : unitInterval) :
    ∀ᵐ μ ∂(biasedBrownianSeparablePermutonLaw p),
      ∃ f : ℝ → ℝ, IsAEMeasurePreservingBijection f ∧ μ.toMeasure = graphMeasure f := by
  filter_upwards [ae_exists_isAEMeasurePreservingBijection_biasedBrownianSeparable p]
    with μ ⟨f, hf, hμ⟩
  exact ⟨f, hf, by rw [hμ, Permuton.toMeasure_ofMeasurePreserving]⟩

/-- Almost surely under `biasedBrownianSeparablePermutonLaw p`, `μ.toMeasure` is the graph measure
of a `unitUniformMeasure`-preserving Borel function `f : ℝ → ℝ`. -/
theorem ae_measurePreserving_graphMeasure_biasedBrownianSeparable (p : unitInterval) :
    ∀ᵐ μ ∂(biasedBrownianSeparablePermutonLaw p),
      ∃ f : ℝ → ℝ, MeasurePreserving f unitUniformMeasure unitUniformMeasure ∧
        μ.toMeasure = graphMeasure f := by
  filter_upwards [ae_graphMeasure_biasedBrownianSeparable p] with μ ⟨f, hf, hμ⟩
  exact ⟨f, hf.measurePreserving, hμ⟩

/-- `HasLaw` formulation of Maazoun's self-similarity: under
`maazounSourceMeasure p (biasedBrownianSeparablePermutonLaw p)`, the rescaled permuton has exact law
`biasedBrownianSeparablePermutonLaw p`. -/
theorem hasLaw_maazounRescale_biasedBrownianSeparable (p : unitInterval) :
    HasLaw
      (fun s : EuclideanSpace ℝ (Fin 3) ×
          ((Permuton × (ℝ × ℝ)) × (Permuton × (Permuton × Bool))) ↦
        maazounRescalePermuton s.1.ofLp s.2.1.2 s.2.2.2.2 s.2.1.1 s.2.2.1 s.2.2.2.1)
      (biasedBrownianSeparablePermutonLaw p)
      (maazounSourceMeasure p (biasedBrownianSeparablePermutonLaw p)) := by
  have hΔ : Measurable (fun s : EuclideanSpace ℝ (Fin 3) ×
      ((Permuton × (ℝ × ℝ)) × (Permuton × (Permuton × Bool))) ↦ s.1.ofLp) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).continuous.measurable.comp measurable_fst
  have hm : Measurable (fun s : EuclideanSpace ℝ (Fin 3) ×
      ((Permuton × (ℝ × ℝ)) × (Permuton × (Permuton × Bool))) ↦
      maazounRescalePermuton s.1.ofLp s.2.1.2 s.2.2.2.2 s.2.1.1 s.2.2.1 s.2.2.2.1) :=
    Measurable.maazounRescalePermuton hΔ
      (measurable_snd.comp (measurable_fst.comp measurable_snd))
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
      (measurable_fst.comp (measurable_fst.comp measurable_snd))
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  refine ⟨hm.aemeasurable, ?_⟩
  rw [maazounSourceMeasure_def, ← maazounTransformLaw_def]
  exact maazoun_self_similar_biasedBrownianSeparable p

/-- Any property holding almost everywhere under `biasedBrownianSeparablePermutonLaw p` holds
almost everywhere for the rescaled output of
`maazounSourceMeasure p (biasedBrownianSeparablePermutonLaw p)`. -/
theorem ae_maazounSource_of_ae_biasedBrownianSeparable (p : unitInterval) {Q : Permuton → Prop}
    (hQ : ∀ᵐ μ ∂(biasedBrownianSeparablePermutonLaw p), Q μ) :
    ∀ᵐ s ∂(maazounSourceMeasure p (biasedBrownianSeparablePermutonLaw p)),
      Q (maazounRescalePermuton s.1.ofLp s.2.1.2 s.2.2.2.2 s.2.1.1 s.2.2.1 s.2.2.2.1) := by
  have hlaw := (hasLaw_maazounRescale_biasedBrownianSeparable p).map_eq
  rw [← hlaw] at hQ
  exact ae_of_ae_map (hasLaw_maazounRescale_biasedBrownianSeparable p).aemeasurable hQ

/-- **Joint almost-sure Maazoun subsquare & graph-bijection decomposition**: almost surely under
`maazounSourceMeasure p (biasedBrownianSeparablePermutonLaw p)`:
1. `0 < Δ i` for all `i : Fin 3` and `∑ i, Δ i = 1`;
2. the sampled point `z₀` lies in `(0, 1) × (0, 1)`;
3. both child permutons `μ₁, μ₂` and the rescaled permuton
   `μ = maazounRescalePermuton Δ z₀ β μ₀ μ₁ μ₂` are graph measures of almost-everywhere
   measure-preserving bijections `f₁, f₂, f`;
4. `f` maps a.e. point of `maazounIntervalX1 Δ z₀` into `maazounIntervalY1 Δ z₀ β` and a.e. point
   of `maazounIntervalX2 Δ z₀` into `maazounIntervalY2 Δ z₀ β`. -/
theorem ae_maazounSource_bijection_and_subsquares (p : unitInterval) :
    ∀ᵐ s ∂(maazounSourceMeasure p (biasedBrownianSeparablePermutonLaw p)),
      (∀ i : Fin 3, 0 < s.1 i) ∧
      (∑ i : Fin 3, s.1 i = 1) ∧
      s.2.1.2 ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ∧
      (∃ f₁ : ℝ → ℝ, IsAEMeasurePreservingBijection f₁ ∧ s.2.2.1.toMeasure = graphMeasure f₁) ∧
      (∃ f₂ : ℝ → ℝ, IsAEMeasurePreservingBijection f₂ ∧
        s.2.2.2.1.toMeasure = graphMeasure f₂) ∧
      (∃ f : ℝ → ℝ, IsAEMeasurePreservingBijection f ∧
        (maazounRescalePermuton s.1.ofLp s.2.1.2 s.2.2.2.2 s.2.1.1 s.2.2.1 s.2.2.2.1).toMeasure =
          graphMeasure f ∧
        (∀ᵐ x ∂unitUniformMeasure,
          x ∈ maazounIntervalX1 s.1.ofLp s.2.1.2 →
            f x ∈ maazounIntervalY1 s.1.ofLp s.2.1.2 s.2.2.2.2) ∧
        (∀ᵐ x ∂unitUniformMeasure,
          x ∈ maazounIntervalX2 s.1.ofLp s.2.1.2 →
            f x ∈ maazounIntervalY2 s.1.ofLp s.2.1.2 s.2.2.2.2)) := by
  let P := biasedBrownianSeparablePermutonLaw p
  let _ : IsProbabilityMeasure
      (TauCeti.Probability.dirichletMeasure (fun _ : Fin 3 ↦ (1 / 2 : ℝ))) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure (fun _ ↦ by norm_num)
  have hz_ioo : ∀ᵐ q ∂(P ⊗ₘ Permuton.sampleKernel),
      q.2 ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
    refine Measure.ae_compProd_of_ae_ae
      ((measurableSet_Ioo.prod measurableSet_Ioo).preimage measurable_snd) ?_
    exact .of_forall fun μ ↦ by rw [Permuton.sampleKernel_apply]; exact μ.ae_mem_Ioo
  have hμ_out := ae_maazounSource_of_ae_biasedBrownianSeparable p
    (ae_graphMeasure_biasedBrownianSeparable p)
  rw [maazounSourceMeasure_def] at hμ_out ⊢
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae TauCeti.Probability.ae_pos_dirichletMeasure,
    Measure.quasiMeasurePreserving_fst.ae TauCeti.Probability.ae_sum_eq_one_dirichletMeasure,
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hz_ioo),
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_graphMeasure_biasedBrownianSeparable p))),
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae
        (Measure.quasiMeasurePreserving_fst.ae (ae_graphMeasure_biasedBrownianSeparable p)))),
    hμ_out] with s hs_pos hs_sum hsz hf1 hf2 ⟨f, hf, hgraph⟩
  have hΔ_nn : ∀ i, 0 ≤ s.1.ofLp i := fun i ↦ (hs_pos i).le
  have hsz_icc : s.2.1.2 ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
    ⟨Set.Ioo_subset_Icc_self hsz.1, Set.Ioo_subset_Icc_self hsz.2⟩
  refine ⟨hs_pos, hs_sum, hsz, hf1, hf2, ⟨f, hf, hgraph, ?_, ?_⟩⟩
  · exact ae_graphMeasure_mem_maazounIntervalY1 hΔ_nn hs_sum hsz_icc hf.measurable hgraph
  · exact ae_graphMeasure_mem_maazounIntervalY2 hΔ_nn hs_sum hsz_icc hf.measurable hgraph

/-! ### 4. Unconditional Extremal Base Cases (`p = 0`, `p = 1`) and Sharpness Counterexample -/

private lemma maazounRescalePermuton_of_curve {Δ : Fin 3 → ℝ} {x₀ : ℝ} {β : Bool}
    {μ : Permuton} {g : ℝ → ℝ × ℝ} (hg : Measurable g) (hμ : μ.toMeasure = unitUniformMeasure.map g)
    (hΔ_nonneg : ∀ i, 0 ≤ Δ i) (hΔ_sum : ∑ i, Δ i = 1) (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1)
    (hz : g x₀ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (hc0 : (maazounTheta0 Δ (g x₀) ∘ g) =ᵐ[unitUniformMeasure]
      (g ∘ fun u : ℝ ↦ Δ 0 * u + (1 - Δ 0) * (if x₀ < u then 1 else 0)))
    (hc1 : maazounTheta1 Δ (g x₀) β ∘ g = g ∘ fun u : ℝ ↦ Δ 1 * u + Δ 0 * x₀)
    (hc2 : maazounTheta2 Δ (g x₀) β ∘ g = g ∘ fun u : ℝ ↦ Δ 2 * u + (Δ 0 * x₀ + Δ 1)) :
    maazounRescalePermuton Δ (g x₀) β μ μ μ = μ := by
  have hm_eta0 : Measurable (fun u : ℝ ↦ Δ 0 * u + (1 - Δ 0) * (if x₀ < u then 1 else 0)) :=
    Measurable.add (by fun_prop)
      (measurable_const.mul (Measurable.ite measurableSet_Ioi measurable_const measurable_const))
  apply Permuton.ext
  rw [toMeasure_maazounRescalePermuton_of_valid hΔ_nonneg hΔ_sum hz, maazounRescaleMeasure_def, hμ,
    Measure.map_map (measurable_maazounTheta0 _ _) hg, Measure.map_congr hc0,
    ← Measure.map_map hg hm_eta0,
    Measure.map_map (measurable_maazounTheta1 _ _ _) hg, hc1, ← Measure.map_map hg (by fun_prop),
    Measure.map_map (measurable_maazounTheta2 _ _ _) hg, hc2, ← Measure.map_map hg (by fun_prop),
    show ∀ (a₀ a₁ a₂ : ℝ≥0∞) (ν₀ ν₁ ν₂ : Measure ℝ),
      a₀ • ν₀.map g + a₁ • ν₁.map g + a₂ • ν₂.map g = (a₀ • ν₀ + a₁ • ν₁ + a₂ • ν₂).map g from
      fun _ _ _ _ _ _ ↦ by ext s hs; simp [Measure.map_apply hg hs],
    maazoun_1d_marginal (hΔ_nonneg 0) (hΔ_nonneg 1) (hΔ_nonneg 2)
      (by simpa [Fin.sum_univ_three] using hΔ_sum) hx₀]

/-- Deterministic fixed-point evaluation on `(Permuton.id, false)` along `(x₀, x₀)`. -/
theorem maazounRescalePermuton_id {Δ : Fin 3 → ℝ} {x₀ : ℝ}
    (hΔ_nonneg : ∀ i, 0 ≤ Δ i) (hΔ_sum : ∑ i, Δ i = 1) (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) :
    maazounRescalePermuton Δ (x₀, x₀) false Permuton.id Permuton.id Permuton.id = Permuton.id :=
  maazounRescalePermuton_of_curve (β := false) (g := fun u ↦ (u, u)) (by fun_prop) Permuton.id_def
    hΔ_nonneg hΔ_sum hx₀ ⟨hx₀, hx₀⟩
    (.of_forall fun _ ↦ by simp [maazounTheta0_apply])
    (funext fun _ ↦ by simp [maazounTheta1_apply])
    (funext fun _ ↦ by simp [maazounTheta2_apply, add_assoc])

/-- Deterministic fixed-point evaluation on `(Permuton.antiId, true)` along `(x₀, 1 - x₀)`. -/
theorem maazounRescalePermuton_antiId {Δ : Fin 3 → ℝ} {x₀ : ℝ}
    (hΔ_nonneg : ∀ i, 0 ≤ Δ i) (hΔ_sum : ∑ i, Δ i = 1) (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) :
    maazounRescalePermuton Δ (x₀, 1 - x₀) true Permuton.antiId Permuton.antiId Permuton.antiId =
      Permuton.antiId := by
  have hsum3 : Δ 0 + Δ 1 + Δ 2 = 1 := by simpa [Fin.sum_univ_three] using hΔ_sum
  have hae_ne : ∀ᵐ u ∂unitUniformMeasure, u ≠ x₀ := by rw [ae_iff]; simp [measure_singleton]
  have hc1 : maazounTheta1 Δ (x₀, 1 - x₀) true ∘ (fun u : ℝ ↦ (u, 1 - u)) =
      (fun u : ℝ ↦ (u, 1 - u)) ∘ fun u : ℝ ↦ Δ 1 * u + Δ 0 * x₀ :=
    funext fun u ↦ Prod.ext (by simp [maazounTheta1_apply]) (by
      simp only [Function.comp_apply, maazounTheta1_apply, ↓reduceIte, mul_one]
      calc Δ 1 * (1 - u) + Δ 0 * (1 - x₀) + Δ 2
          = (Δ 0 + Δ 1 + Δ 2) - (Δ 1 * u + Δ 0 * x₀) := by ring
        _ = 1 - (Δ 1 * u + Δ 0 * x₀) := by rw [hsum3])
  have hc2 : maazounTheta2 Δ (x₀, 1 - x₀) true ∘ (fun u : ℝ ↦ (u, 1 - u)) =
      (fun u : ℝ ↦ (u, 1 - u)) ∘ fun u : ℝ ↦ Δ 2 * u + (Δ 0 * x₀ + Δ 1) :=
    funext fun u ↦ Prod.ext (by simp [maazounTheta2_apply, add_assoc]) (by
      simp only [Function.comp_apply, maazounTheta2_apply, ↓reduceIte, mul_zero, add_zero]
      calc Δ 2 * (1 - u) + Δ 0 * (1 - x₀)
          = (Δ 0 + Δ 1 + Δ 2) - (Δ 2 * u + (Δ 0 * x₀ + Δ 1)) := by ring
        _ = 1 - (Δ 2 * u + (Δ 0 * x₀ + Δ 1)) := by rw [hsum3])
  refine maazounRescalePermuton_of_curve (β := true) (g := fun u ↦ (u, 1 - u)) (by fun_prop)
    Permuton.antiId_def hΔ_nonneg hΔ_sum hx₀ ⟨hx₀, ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩⟩
    ?_ hc1 hc2
  filter_upwards [hae_ne] with u hu
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · have h2 : 1 - x₀ < 1 - u := by linarith
    simp only [Function.comp_apply, maazounTheta0_apply, hlt.not_gt, h2, ↓reduceIte, mul_zero,
      mul_one, add_zero]; exact Prod.ext rfl (by ring)
  · have h1 : ¬ (1 - x₀ < 1 - u) := by linarith
    simp only [Function.comp_apply, maazounTheta0_apply, hgt, h1, ↓reduceIte, mul_zero, mul_one,
      add_zero]; exact Prod.ext rfl (by ring)

private lemma ae_dirac_prod_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] (a : α) (ν : Measure β) [SigmaFinite ν] :
    ∀ᵐ p ∂((Measure.dirac a).prod ν), p.1 = a := by
  rw [ae_iff, show {p : α × β | ¬ p.1 = a} = ({a}ᶜ : Set α) ×ˢ Set.univ by ext; simp,
    Measure.prod_prod, Measure.dirac_apply' a (measurableSet_singleton a).compl]; simp

private lemma ae_maazounSourceMeasure_dirac (p : unitInterval) (μ : Permuton) :
    ∀ᵐ s ∂(maazounSourceMeasure p (Measure.dirac μ)),
      (∀ i : Fin 3, 0 < s.1 i) ∧ (∑ i : Fin 3, s.1 i = 1) ∧
        s.2.1.1 = μ ∧ s.2.1.2 ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧
        s.2.2.1 = μ ∧ s.2.2.2.1 = μ := by
  let _ : IsProbabilityMeasure
      (TauCeti.Probability.dirichletMeasure (fun _ : Fin 3 ↦ (1 / 2 : ℝ))) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure (fun _ ↦ by norm_num)
  have hz0 : ∀ᵐ q ∂(Measure.dirac μ ⊗ₘ Permuton.sampleKernel),
      q.1 = μ ∧ q.2 ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    rw [Permuton.dirac_compProd_sampleKernel]
    exact (ae_map_iff measurable_prodMk_left.aemeasurable
      (((measurableSet_singleton μ).preimage measurable_fst).inter
        ((measurableSet_Icc.prod measurableSet_Icc).preimage measurable_snd))).mpr
      (μ.ae_mem_Icc.mono fun _ hz ↦ ⟨rfl, hz⟩)
  rw [maazounSourceMeasure_def]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae TauCeti.Probability.ae_pos_dirichletMeasure,
    Measure.quasiMeasurePreserving_fst.ae TauCeti.Probability.ae_sum_eq_one_dirichletMeasure,
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hz0),
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      (ae_dirac_prod_left μ ((Measure.dirac μ).prod (bernoulliSignMeasure p)))),
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae (ae_dirac_prod_left μ (bernoulliSignMeasure p))))]
    with _ h1 h2 ⟨h3, h4⟩ h5 h6; exact ⟨h1, h2, h3, h4, h5, h6⟩

private lemma maazounTransformLaw_dirac_eq {p : unitInterval} {β : Bool} {μ : Permuton}
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hβ_eq : bernoulliSignMeasure p = Measure.dirac β)
    (hμ : μ.toMeasure = unitUniformMeasure.map (fun u ↦ (u, φ u)))
    (hfix : ∀ (Δ : Fin 3 → ℝ) (x₀ : ℝ), (∀ i, 0 ≤ Δ i) → ∑ i, Δ i = 1 →
      x₀ ∈ Set.Icc (0 : ℝ) 1 → maazounRescalePermuton Δ (x₀, φ x₀) β μ μ μ = μ) :
    maazounTransformLaw p (Measure.dirac μ) = Measure.dirac μ := by
  let _ : IsProbabilityMeasure
      (TauCeti.Probability.dirichletMeasure (fun _ : Fin 3 ↦ (1 / 2 : ℝ))) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure (fun _ ↦ by norm_num)
  have hm_gr : Measurable (fun u : ℝ ↦ (u, φ u)) := Measurable.prodMk (by fun_prop) hφ
  have hcurve : ∀ᵐ q ∂(Measure.dirac μ ⊗ₘ Permuton.sampleKernel), q.2.2 = φ q.2.1 := by
    rw [Permuton.dirac_compProd_sampleKernel, hμ, Measure.map_map measurable_prodMk_left hm_gr]
    exact (ae_map_iff (measurable_prodMk_left.comp hm_gr).aemeasurable
      ((isClosed_eq continuous_fst continuous_snd).measurableSet.preimage
        ((measurable_snd.comp measurable_snd).prodMk
          (hφ.comp (measurable_fst.comp measurable_snd))))).mpr (.of_forall fun _ ↦ rfl)
  have hβ_raw : ∀ᵐ r ∂((Measure.dirac μ).prod (bernoulliSignMeasure p)), r.2 = β := by
    rw [hβ_eq, ae_iff, show {r : Permuton × Bool | ¬ r.2 = β} = Set.univ ×ˢ ({β}ᶜ : Set Bool) by
      ext ⟨_, b⟩; cases b <;> cases β <;> simp,
      Measure.prod_prod, Measure.dirac_apply' β (measurableSet_singleton β).compl]; simp
  have hae_src := ae_maazounSourceMeasure_dirac p μ
  have hae : (fun s : EuclideanSpace ℝ (Fin 3) ×
      ((Permuton × (ℝ × ℝ)) × (Permuton × (Permuton × Bool))) ↦
      maazounRescalePermuton s.1.ofLp s.2.1.2 s.2.2.2.2 s.2.1.1 s.2.2.1 s.2.2.2.1)
      =ᵐ[maazounSourceMeasure p (Measure.dirac μ)] fun _ ↦ μ := by
    rw [maazounSourceMeasure_def] at hae_src ⊢
    filter_upwards [hae_src,
      Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hcurve),
      Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
        (Measure.quasiMeasurePreserving_snd.ae hβ_raw))] with s
      ⟨hs_pos, hs_sum, hμ0, hsz, hμ1, hμ2⟩ hy0 hβ
    have hpz : s.2.1.2 = (s.2.1.2.1, φ s.2.1.2.1) := Prod.ext rfl hy0
    rw [hpz, hβ, hμ0, hμ1, hμ2]
    exact hfix s.1.ofLp s.2.1.2.1 (fun i ↦ (hs_pos i).le) hs_sum hsz.1
  rw [maazounTransformLaw_def, ← maazounSourceMeasure_def, Measure.map_congr hae,
    Measure.map_const, measure_univ, one_smul]

/-- **Unconditional base case (`p = 0`)**: `Measure.dirac Permuton.id` is an exact fixed point of
`maazounTransformLaw 0`, proved under standard Lean axioms. -/
theorem maazounTransformLaw_zero_id :
    maazounTransformLaw 0 (Measure.dirac Permuton.id) = Measure.dirac Permuton.id :=
  maazounTransformLaw_dirac_eq measurable_id bernoulliSignMeasure_zero Permuton.id_def
    fun _ _ h1 h2 h3 ↦ maazounRescalePermuton_id h1 h2 h3

/-- **Unconditional base case (`p = 1`)**: `Measure.dirac Permuton.antiId` is an exact fixed point
of `maazounTransformLaw 1`, proved under standard Lean axioms. -/
theorem maazounTransformLaw_one_antiId :
    maazounTransformLaw 1 (Measure.dirac Permuton.antiId) = Measure.dirac Permuton.antiId :=
  maazounTransformLaw_dirac_eq (by fun_prop) bernoulliSignMeasure_one Permuton.antiId_def
    fun _ _ h1 h2 h3 ↦ maazounRescalePermuton_antiId h1 h2 h3

private lemma ae_dirac_of_holds {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {a : α} {P : α → Prop} (ha : P a) : ∀ᵐ x ∂(Measure.dirac a), P x := by
  rw [ae_iff]
  refine measure_mono_null (t := ({a}ᶜ : Set α)) (fun x hx ↦ ?_) ?_
  · rw [Set.mem_compl_iff, Set.mem_singleton_iff]; rintro rfl; exact hx ha
  · rw [Measure.dirac_apply' a (measurableSet_singleton a).compl]; simp

/-- **Direct extremal verification of both Maazoun theorems (`p = 0` and `p = 1`)**:
both `biasedBrownianSeparablePermutonLaw 0` and `biasedBrownianSeparablePermutonLaw 1` are
supported on permutons induced by almost-everywhere measure-preserving bijections (`id` and
`1 - ·`) and are exact fixed points of `maazounTransformLaw`. -/
theorem biasedBrownianSeparable_extremal_base_cases :
    ((∀ᵐ μ ∂(biasedBrownianSeparablePermutonLaw 0),
        ∃ (f : ℝ → ℝ) (hf : IsAEMeasurePreservingBijection f),
          μ = Permuton.ofMeasurePreserving f hf.measurePreserving) ∧
      maazounTransformLaw 0 (biasedBrownianSeparablePermutonLaw 0) =
        biasedBrownianSeparablePermutonLaw 0) ∧
    ((∀ᵐ μ ∂(biasedBrownianSeparablePermutonLaw 1),
        ∃ (f : ℝ → ℝ) (hf : IsAEMeasurePreservingBijection f),
          μ = Permuton.ofMeasurePreserving f hf.measurePreserving) ∧
      maazounTransformLaw 1 (biasedBrownianSeparablePermutonLaw 1) =
        biasedBrownianSeparablePermutonLaw 1) := by
  have hid : Permuton.id = Permuton.ofMeasurePreserving _root_.id
      isAEMeasurePreservingBijection_id.measurePreserving := by
    apply Permuton.ext
    rw [Permuton.id_def, Permuton.toMeasure_ofMeasurePreserving, graphMeasure_def]; rfl
  have hanti : Permuton.antiId = Permuton.ofMeasurePreserving (fun x : ℝ ↦ 1 - x)
      isAEMeasurePreservingBijection_one_sub.measurePreserving := by
    apply Permuton.ext
    rw [Permuton.antiId_def, Permuton.toMeasure_ofMeasurePreserving, graphMeasure_def]
  rw [biasedBrownianSeparablePermutonLaw_zero, biasedBrownianSeparablePermutonLaw_one]
  refine ⟨⟨ae_dirac_of_holds ⟨_root_.id, isAEMeasurePreservingBijection_id, hid⟩,
    maazounTransformLaw_zero_id⟩,
    ⟨ae_dirac_of_holds ⟨fun x ↦ 1 - x, isAEMeasurePreservingBijection_one_sub, hanti⟩,
    maazounTransformLaw_one_antiId⟩⟩

/-- **Sharpness counterexample**: for EVERY bias `p : unitInterval`, `Measure.dirac Permuton.indep`
is NOT invariant under `maazounTransformLaw p`, proved under standard Lean axioms. -/
theorem maazounTransformLaw_dirac_indep_ne (p : unitInterval) :
    maazounTransformLaw p (Measure.dirac Permuton.indep) ≠ Measure.dirac Permuton.indep := by
  intro heq
  have hm_sample : Measurable (fun s : EuclideanSpace ℝ (Fin 3) ×
        ((Permuton × (ℝ × ℝ)) × (Permuton × (Permuton × Bool))) ↦
      maazounRescalePermuton s.1.ofLp s.2.1.2 s.2.2.2.2 s.2.1.1 s.2.2.1 s.2.2.2.1) :=
    Measurable.maazounRescalePermuton
      ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.measurable.comp measurable_fst)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hae_ne : ∀ᵐ s ∂(maazounSourceMeasure p (Measure.dirac Permuton.indep)),
      maazounRescalePermuton s.1.ofLp s.2.1.2 s.2.2.2.2 s.2.1.1 s.2.2.1 s.2.2.2.1 ≠
        Permuton.indep := by
    filter_upwards [ae_maazounSourceMeasure_dirac p Permuton.indep] with s
      ⟨hs_pos, hs_sum, _, hsz, _, _⟩ h_ind
    let Δ := s.1.ofLp; have hΔ_nn : ∀ i, 0 ≤ Δ i := fun i ↦ (hs_pos i).le
    have hsum3 : Δ 0 + Δ 1 + Δ 2 = 1 := by simpa [Δ, Fin.sum_univ_three] using hs_sum
    have hd0_pos := hs_pos 0; have hd1_pos := hs_pos 1; have hd2_pos := hs_pos 2
    have hlow : ENNReal.ofReal (Δ 1) ≤
        Permuton.indep.toMeasure (maazounSubsquare1 Δ s.2.1.2 s.2.2.2.2) := by
      rw [← h_ind, measure_maazounSubsquare1 hΔ_nn hs_sum hsz]
    have hsubX : maazounIntervalX1 Δ s.2.1.2 ⊆ Set.Icc (0 : ℝ) 1 := fun _ hx ↦ by
      rw [maazounIntervalX1_def] at hx
      exact ⟨by nlinarith [hx.1, hsz.1.1], by nlinarith [hx.2, hsz.1.2]⟩
    have hsubY : maazounIntervalY1 Δ s.2.1.2 s.2.2.2.2 ⊆ Set.Icc (0 : ℝ) 1 := fun _ hy ↦ by
      rw [maazounIntervalY1_def] at hy
      cases hb : s.2.2.2.2 <;>
        simp only [hb, ↓reduceIte, Bool.false_eq_true, mul_zero, mul_one, add_zero] at hy <;>
        exact ⟨by nlinarith [hy.1, hsz.2.1], by nlinarith [hy.2, hsz.2.2]⟩
    rw [maazounSubsquare1_def, Permuton.indep_def, Measure.prod_prod, unitUniformMeasure_def,
      Measure.restrict_apply (by rw [maazounIntervalX1_def]; exact measurableSet_Icc),
      Measure.restrict_apply (by rw [maazounIntervalY1_def]; exact measurableSet_Icc),
      Set.inter_eq_left.mpr hsubX, Set.inter_eq_left.mpr hsubY,
      maazounIntervalX1_def, maazounIntervalY1_def, Real.volume_Icc, Real.volume_Icc,
      add_sub_cancel_left, add_sub_cancel_left, ← ENNReal.ofReal_mul hd1_pos.le] at hlow
    nlinarith [(ENNReal.ofReal_le_ofReal_iff (mul_nonneg hd1_pos.le hd1_pos.le)).mp hlow]
  have hval := congrArg (fun ν : Measure Permuton ↦ ν {Permuton.indep}) heq
  rw [Measure.dirac_apply_of_mem (Set.mem_singleton _), maazounTransformLaw_def,
    ← maazounSourceMeasure_def, Measure.map_apply hm_sample (measurableSet_singleton _),
    show ((fun s : EuclideanSpace ℝ (Fin 3) ×
      ((Permuton × (ℝ × ℝ)) × (Permuton × (Permuton × Bool))) ↦
      maazounRescalePermuton s.1.ofLp s.2.1.2 s.2.2.2.2 s.2.1.1 s.2.2.1 s.2.2.2.1) ⁻¹'
      {Permuton.indep}) =
      {s | ¬ maazounRescalePermuton s.1.ofLp s.2.1.2 s.2.2.2.2 s.2.1.1 s.2.2.1 s.2.2.2.1 ≠
        Permuton.indep} by ext; simp,
    ae_iff.mp hae_ne] at hval
  exact zero_ne_one hval

end ProbabilityTheory

module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Instances.NNReal.Lemmas

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Rational Difference-Quotient Criteria and Pathwise Differentiability Transfer

This module establishes countable rational difference-quotient characterizations of `C¹` and `C²`
regularity for real functions on open intervals `(a, b) ⊆ ℝ` and uses them to show that `C¹` and
`C²` sample-path regularity on `(0, ∞)` is a measurable path-space event transferred across
stochastic processes having the same law on `ℝ≥0 → ℝ`.

## Main declarations

* `ProbabilityTheory.hasRationalC1QuotientsOn`,
  `ProbabilityTheory.hasRationalC1QuotientsOn_def`,
  `ProbabilityTheory.hasRationalC1QuotientsOn_iff`: countable rational Cauchy difference-quotient
  predicate on `(a, b)` for first-order differentiability.
* `ProbabilityTheory.hasRationalC2QuotientsOn`,
  `ProbabilityTheory.hasRationalC2QuotientsOn_def`,
  `ProbabilityTheory.hasRationalC2QuotientsOn_iff`: countable rational forward-slope Cauchy
  predicate on `(a, b)` for second-order differentiability.
* `ProbabilityTheory.measurableSet_setOf_hasRationalC1QuotientsOn`,
  `ProbabilityTheory.measurableSet_setOf_hasRationalC2QuotientsOn`: measurability of the rational
  `C¹` and `C²` path events on `ℝ≥0 → ℝ`.
* `ProbabilityTheory.hasRationalC1QuotientsOn_of_contDiffOn`,
  `ProbabilityTheory.contDiffOn_one_of_hasRationalC1QuotientsOn`,
  `ProbabilityTheory.hasRationalC2QuotientsOn_of_contDiffOn`,
  `ProbabilityTheory.contDiffOn_two_of_hasRationalC2QuotientsOn`: equivalence between `C¹`/`C²`
  regularity on `(0, ∞)` (via compact subintervals) and the rational Cauchy criteria.
* `ProbabilityTheory.exists_measurable_indistinguishable_of_ae_continuousOn_Ioi`: construction of a
  coordinatewise measurable indistinguishable modification on `ℝ≥0` from a.e. measurability and
  a.s. continuity on `(0, ∞)`.
* `ProbabilityTheory.ae_contDiffOn_Ioi_one_of_map_eq`,
  `ProbabilityTheory.ae_contDiffOn_Ioi_two_of_map_eq`: transfer of `P`-a.s. `C¹` and `C²`
  sample-path regularity on `(0, ∞)` across processes sharing the same law on `ℝ≥0 → ℝ`.

## References

* Xiyue Han, *A Gladyshev theorem for trifractional Brownian motion and $n$-th order fractional
  Brownian motion*, arXiv:2105.02385 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped NNReal Topology

namespace ProbabilityTheory

/-! ### Rational Cauchy difference-quotient predicates -/

section RationalQuotients

/-- Countable rational Cauchy difference-quotient condition on `(a, b)`: for every `k : ℕ`, there
exists `N : ℕ` such that any two pairs of distinct rationals `(p₁, q₁)` and `(p₂, q₂)` in
`(a, b)` with `|p₁ - p₂| ≤ 1 / (N + 1)`, `|q₁ - p₁| ≤ 1 / (N + 1)`, and
`|q₂ - p₂| ≤ 1 / (N + 1)` have first difference quotients within `1 / (k + 1)`. -/
@[expose] def hasRationalC1QuotientsOn (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ p₁ q₁ p₂ q₂ : ℚ,
    a < (p₁ : ℝ) → (p₁ : ℝ) < b →
    a < (q₁ : ℝ) → (q₁ : ℝ) < b →
    a < (p₂ : ℝ) → (p₂ : ℝ) < b →
    a < (q₂ : ℝ) → (q₂ : ℝ) < b →
    p₁ ≠ q₁ → p₂ ≠ q₂ →
    |(p₁ : ℝ) - (p₂ : ℝ)| ≤ 1 / ((N : ℝ) + 1) →
    |(q₁ : ℝ) - (p₁ : ℝ)| ≤ 1 / ((N : ℝ) + 1) →
    |(q₂ : ℝ) - (p₂ : ℝ)| ≤ 1 / ((N : ℝ) + 1) →
    |(f q₁ - f p₁) / ((q₁ : ℝ) - p₁) - (f q₂ - f p₂) / ((q₂ : ℝ) - p₂)| ≤ 1 / ((k : ℝ) + 1)

/-- Definitional expansion of `hasRationalC1QuotientsOn`. -/
theorem hasRationalC1QuotientsOn_def (a b : ℝ) (f : ℝ → ℝ) :
    hasRationalC1QuotientsOn a b f =
      ∀ k : ℕ, ∃ N : ℕ, ∀ p₁ q₁ p₂ q₂ : ℚ,
        a < (p₁ : ℝ) → (p₁ : ℝ) < b →
        a < (q₁ : ℝ) → (q₁ : ℝ) < b →
        a < (p₂ : ℝ) → (p₂ : ℝ) < b →
        a < (q₂ : ℝ) → (q₂ : ℝ) < b →
        p₁ ≠ q₁ → p₂ ≠ q₂ →
        |(p₁ : ℝ) - (p₂ : ℝ)| ≤ 1 / ((N : ℝ) + 1) →
        |(q₁ : ℝ) - (p₁ : ℝ)| ≤ 1 / ((N : ℝ) + 1) →
        |(q₂ : ℝ) - (p₂ : ℝ)| ≤ 1 / ((N : ℝ) + 1) →
        |(f q₁ - f p₁) / ((q₁ : ℝ) - p₁) - (f q₂ - f p₂) / ((q₂ : ℝ) - p₂)| ≤
          1 / ((k : ℝ) + 1) :=
  rfl

/-- Equivalence characterization of `hasRationalC1QuotientsOn`. -/
@[simp, grind =]
theorem hasRationalC1QuotientsOn_iff {a b : ℝ} {f : ℝ → ℝ} :
    hasRationalC1QuotientsOn a b f ↔
      ∀ k : ℕ, ∃ N : ℕ, ∀ p₁ q₁ p₂ q₂ : ℚ,
        a < (p₁ : ℝ) → (p₁ : ℝ) < b →
        a < (q₁ : ℝ) → (q₁ : ℝ) < b →
        a < (p₂ : ℝ) → (p₂ : ℝ) < b →
        a < (q₂ : ℝ) → (q₂ : ℝ) < b →
        p₁ ≠ q₁ → p₂ ≠ q₂ →
        |(p₁ : ℝ) - (p₂ : ℝ)| ≤ 1 / ((N : ℝ) + 1) →
        |(q₁ : ℝ) - (p₁ : ℝ)| ≤ 1 / ((N : ℝ) + 1) →
        |(q₂ : ℝ) - (p₂ : ℝ)| ≤ 1 / ((N : ℝ) + 1) →
        |(f q₁ - f p₁) / ((q₁ : ℝ) - p₁) - (f q₂ - f p₂) / ((q₂ : ℝ) - p₂)| ≤
          1 / ((k : ℝ) + 1) :=
  Iff.rfl

private noncomputable def ratFwdSlope (f : ℝ → ℝ) (q : ℚ) (m : ℕ) : ℝ :=
  (f ((q : ℝ) + 1 / ((m : ℝ) + 1)) - f q) * ((m : ℝ) + 1)

/-- Second-order countable rational Cauchy difference-quotient condition on `(a, b)`: for every
`k : ℕ`, there exists `N : ℕ` such that for any nearby pairs of distinct rationals `(p₁, q₁)` and
`(p₂, q₂)` in `(a, b)` within scale `1 / (N + 1)`, the difference quotients of forward slopes
eventually lie within `1 / (k + 1)`. -/
@[expose] def hasRationalC2QuotientsOn (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ p₁ q₁ p₂ q₂ : ℚ,
    a < (p₁ : ℝ) → (p₁ : ℝ) < b →
    a < (q₁ : ℝ) → (q₁ : ℝ) < b →
    a < (p₂ : ℝ) → (p₂ : ℝ) < b →
    a < (q₂ : ℝ) → (q₂ : ℝ) < b →
    p₁ ≠ q₁ → p₂ ≠ q₂ →
    |(p₁ : ℝ) - (p₂ : ℝ)| ≤ 1 / ((N : ℝ) + 1) →
    |(q₁ : ℝ) - (p₁ : ℝ)| ≤ 1 / ((N : ℝ) + 1) →
    |(q₂ : ℝ) - (p₂ : ℝ)| ≤ 1 / ((N : ℝ) + 1) →
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      |((f ((q₁ : ℝ) + 1 / ((m : ℝ) + 1)) - f q₁) * ((m : ℝ) + 1) -
          (f ((p₁ : ℝ) + 1 / ((m : ℝ) + 1)) - f p₁) * ((m : ℝ) + 1)) / ((q₁ : ℝ) - p₁) -
        ((f ((q₂ : ℝ) + 1 / ((m : ℝ) + 1)) - f q₂) * ((m : ℝ) + 1) -
          (f ((p₂ : ℝ) + 1 / ((m : ℝ) + 1)) - f p₂) * ((m : ℝ) + 1)) / ((q₂ : ℝ) - p₂)| ≤
        1 / ((k : ℝ) + 1)

/-- Definitional expansion of `hasRationalC2QuotientsOn`. -/
theorem hasRationalC2QuotientsOn_def (a b : ℝ) (f : ℝ → ℝ) :
    hasRationalC2QuotientsOn a b f =
      ∀ k : ℕ, ∃ N : ℕ, ∀ p₁ q₁ p₂ q₂ : ℚ,
        a < (p₁ : ℝ) → (p₁ : ℝ) < b →
        a < (q₁ : ℝ) → (q₁ : ℝ) < b →
        a < (p₂ : ℝ) → (p₂ : ℝ) < b →
        a < (q₂ : ℝ) → (q₂ : ℝ) < b →
        p₁ ≠ q₁ → p₂ ≠ q₂ →
        |(p₁ : ℝ) - (p₂ : ℝ)| ≤ 1 / ((N : ℝ) + 1) →
        |(q₁ : ℝ) - (p₁ : ℝ)| ≤ 1 / ((N : ℝ) + 1) →
        |(q₂ : ℝ) - (p₂ : ℝ)| ≤ 1 / ((N : ℝ) + 1) →
        ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
          |((f ((q₁ : ℝ) + 1 / ((m : ℝ) + 1)) - f q₁) * ((m : ℝ) + 1) -
              (f ((p₁ : ℝ) + 1 / ((m : ℝ) + 1)) - f p₁) * ((m : ℝ) + 1)) / ((q₁ : ℝ) - p₁) -
            ((f ((q₂ : ℝ) + 1 / ((m : ℝ) + 1)) - f q₂) * ((m : ℝ) + 1) -
              (f ((p₂ : ℝ) + 1 / ((m : ℝ) + 1)) - f p₂) * ((m : ℝ) + 1)) / ((q₂ : ℝ) - p₂)| ≤
            1 / ((k : ℝ) + 1) :=
  rfl

/-- Equivalence characterization of `hasRationalC2QuotientsOn`. -/
@[simp, grind =]
theorem hasRationalC2QuotientsOn_iff {a b : ℝ} {f : ℝ → ℝ} :
    hasRationalC2QuotientsOn a b f ↔
      ∀ k : ℕ, ∃ N : ℕ, ∀ p₁ q₁ p₂ q₂ : ℚ,
        a < (p₁ : ℝ) → (p₁ : ℝ) < b →
        a < (q₁ : ℝ) → (q₁ : ℝ) < b →
        a < (p₂ : ℝ) → (p₂ : ℝ) < b →
        a < (q₂ : ℝ) → (q₂ : ℝ) < b →
        p₁ ≠ q₁ → p₂ ≠ q₂ →
        |(p₁ : ℝ) - (p₂ : ℝ)| ≤ 1 / ((N : ℝ) + 1) →
        |(q₁ : ℝ) - (p₁ : ℝ)| ≤ 1 / ((N : ℝ) + 1) →
        |(q₂ : ℝ) - (p₂ : ℝ)| ≤ 1 / ((N : ℝ) + 1) →
        ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
          |((f ((q₁ : ℝ) + 1 / ((m : ℝ) + 1)) - f q₁) * ((m : ℝ) + 1) -
              (f ((p₁ : ℝ) + 1 / ((m : ℝ) + 1)) - f p₁) * ((m : ℝ) + 1)) / ((q₁ : ℝ) - p₁) -
            ((f ((q₂ : ℝ) + 1 / ((m : ℝ) + 1)) - f q₂) * ((m : ℝ) + 1) -
              (f ((p₂ : ℝ) + 1 / ((m : ℝ) + 1)) - f p₂) * ((m : ℝ) + 1)) / ((q₂ : ℝ) - p₂)| ≤
            1 / ((k : ℝ) + 1) :=
  Iff.rfl

private noncomputable def evalNNReal (f : ℝ≥0 → ℝ) (t : ℝ) : ℝ :=
  f (Real.toNNReal t)

private lemma measurable_evalNNReal (t : ℝ) :
    Measurable (fun f : ℝ≥0 → ℝ ↦ evalNNReal f t) :=
  measurable_pi_apply (Real.toNNReal t)

/-- The event on `ℝ≥0 → ℝ` that `t ↦ f (Real.toNNReal t)` satisfies `hasRationalC1QuotientsOn` on
`(a, b)` is measurable in the product `σ`-algebra. -/
theorem measurableSet_setOf_hasRationalC1QuotientsOn (a b : ℝ) :
    MeasurableSet {f : ℝ≥0 → ℝ | hasRationalC1QuotientsOn a b (fun t ↦ f (Real.toNNReal t))} := by
  have heq :
      {f : ℝ≥0 → ℝ | hasRationalC1QuotientsOn a b (fun t ↦ f (Real.toNNReal t))} =
        ⋂ k : ℕ, ⋃ N : ℕ, ⋂ p₁ : ℚ, ⋂ q₁ : ℚ, ⋂ p₂ : ℚ, ⋂ q₂ : ℚ,
          if a < (p₁ : ℝ) ∧ (p₁ : ℝ) < b ∧ a < (q₁ : ℝ) ∧ (q₁ : ℝ) < b ∧
              a < (p₂ : ℝ) ∧ (p₂ : ℝ) < b ∧ a < (q₂ : ℝ) ∧ (q₂ : ℝ) < b ∧
              p₁ ≠ q₁ ∧ p₂ ≠ q₂ ∧
              |(p₁ : ℝ) - (p₂ : ℝ)| ≤ 1 / ((N : ℝ) + 1) ∧
              |(q₁ : ℝ) - (p₁ : ℝ)| ≤ 1 / ((N : ℝ) + 1) ∧
              |(q₂ : ℝ) - (p₂ : ℝ)| ≤ 1 / ((N : ℝ) + 1) then
            {f : ℝ≥0 → ℝ |
              |(evalNNReal f q₁ - evalNNReal f p₁) / ((q₁ : ℝ) - p₁) -
                (evalNNReal f q₂ - evalNNReal f p₂) / ((q₂ : ℝ) - p₂)| ≤ 1 / ((k : ℝ) + 1)}
          else Set.univ := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, hasRationalC1QuotientsOn_iff]
    constructor
    · intro h k
      obtain ⟨N, hN⟩ := h k
      refine ⟨N, fun p₁ q₁ p₂ q₂ ↦ ?_⟩
      split_ifs with hp
      · rcases hp with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
        exact hN p₁ q₁ p₂ q₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
      · trivial
    · intro h k
      obtain ⟨N, hN⟩ := h k
      refine ⟨N, fun p₁ q₁ p₂ q₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 ↦ ?_⟩
      have hspec := hN p₁ q₁ p₂ q₂
      have hp : a < (p₁ : ℝ) ∧ (p₁ : ℝ) < b ∧ a < (q₁ : ℝ) ∧ (q₁ : ℝ) < b ∧
          a < (p₂ : ℝ) ∧ (p₂ : ℝ) < b ∧ a < (q₂ : ℝ) ∧ (q₂ : ℝ) < b ∧
          p₁ ≠ q₁ ∧ p₂ ≠ q₂ ∧
          |(p₁ : ℝ) - (p₂ : ℝ)| ≤ 1 / ((N : ℝ) + 1) ∧
          |(q₁ : ℝ) - (p₁ : ℝ)| ≤ 1 / ((N : ℝ) + 1) ∧
          |(q₂ : ℝ) - (p₂ : ℝ)| ≤ 1 / ((N : ℝ) + 1) :=
        ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      rw [ite_eq_left hp] at hspec
      simpa only [Set.mem_ofPred_eq, evalNNReal] using hspec
  rw [heq]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun p₁ ↦ MeasurableSet.iInter fun q₁ ↦
      MeasurableSet.iInter fun p₂ ↦ MeasurableSet.iInter fun q₂ ↦ ?_
  split_ifs
  · refine measurableSet_le (continuous_abs.measurable.comp ?_) measurable_const
    exact ((((measurable_evalNNReal q₁).sub (measurable_evalNNReal p₁)).div_const _).sub
      (((measurable_evalNNReal q₂).sub (measurable_evalNNReal p₂)).div_const _))
  · exact MeasurableSet.univ

/-- The event on `ℝ≥0 → ℝ` that `t ↦ f (Real.toNNReal t)` satisfies `hasRationalC2QuotientsOn` on
`(a, b)` is measurable in the product `σ`-algebra. -/
theorem measurableSet_setOf_hasRationalC2QuotientsOn (a b : ℝ) :
    MeasurableSet {f : ℝ≥0 → ℝ | hasRationalC2QuotientsOn a b (fun t ↦ f (Real.toNNReal t))} := by
  have heq :
      {f : ℝ≥0 → ℝ | hasRationalC2QuotientsOn a b (fun t ↦ f (Real.toNNReal t))} =
        ⋂ k : ℕ, ⋃ N : ℕ, ⋂ p₁ : ℚ, ⋂ q₁ : ℚ, ⋂ p₂ : ℚ, ⋂ q₂ : ℚ,
          if a < (p₁ : ℝ) ∧ (p₁ : ℝ) < b ∧ a < (q₁ : ℝ) ∧ (q₁ : ℝ) < b ∧
              a < (p₂ : ℝ) ∧ (p₂ : ℝ) < b ∧ a < (q₂ : ℝ) ∧ (q₂ : ℝ) < b ∧
              p₁ ≠ q₁ ∧ p₂ ≠ q₂ ∧
              |(p₁ : ℝ) - (p₂ : ℝ)| ≤ 1 / ((N : ℝ) + 1) ∧
              |(q₁ : ℝ) - (p₁ : ℝ)| ≤ 1 / ((N : ℝ) + 1) ∧
              |(q₂ : ℝ) - (p₂ : ℝ)| ≤ 1 / ((N : ℝ) + 1) then
            ⋃ M : ℕ, ⋂ m : ℕ,
              if M ≤ m then
                {f : ℝ≥0 → ℝ |
                  |(ratFwdSlope (evalNNReal f) q₁ m - ratFwdSlope (evalNNReal f) p₁ m) /
                      ((q₁ : ℝ) - p₁) -
                    (ratFwdSlope (evalNNReal f) q₂ m - ratFwdSlope (evalNNReal f) p₂ m) /
                      ((q₂ : ℝ) - p₂)| ≤ 1 / ((k : ℝ) + 1)}
              else Set.univ
          else Set.univ := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, hasRationalC2QuotientsOn_iff]
    constructor
    · intro h k
      obtain ⟨N, hN⟩ := h k
      refine ⟨N, fun p₁ q₁ p₂ q₂ ↦ ?_⟩
      split_ifs with hp
      · rcases hp with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
        obtain ⟨M, hM⟩ := hN p₁ q₁ p₂ q₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
        simp only [Set.mem_iUnion, Set.mem_iInter, ratFwdSlope]
        refine ⟨M, fun m ↦ ?_⟩
        split_ifs with hm
        · simpa only [Set.mem_ofPred_eq, evalNNReal] using hM m hm
        · trivial
      · trivial
    · intro h k
      obtain ⟨N, hN⟩ := h k
      refine ⟨N, fun p₁ q₁ p₂ q₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 ↦ ?_⟩
      have hspec := hN p₁ q₁ p₂ q₂
      have hp : a < (p₁ : ℝ) ∧ (p₁ : ℝ) < b ∧ a < (q₁ : ℝ) ∧ (q₁ : ℝ) < b ∧
          a < (p₂ : ℝ) ∧ (p₂ : ℝ) < b ∧ a < (q₂ : ℝ) ∧ (q₂ : ℝ) < b ∧
          p₁ ≠ q₁ ∧ p₂ ≠ q₂ ∧
          |(p₁ : ℝ) - (p₂ : ℝ)| ≤ 1 / ((N : ℝ) + 1) ∧
          |(q₁ : ℝ) - (p₁ : ℝ)| ≤ 1 / ((N : ℝ) + 1) ∧
          |(q₂ : ℝ) - (p₂ : ℝ)| ≤ 1 / ((N : ℝ) + 1) :=
        ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      rw [ite_eq_left hp] at hspec
      simp only [Set.mem_iUnion, Set.mem_iInter] at hspec
      obtain ⟨M, hM⟩ := hspec
      refine ⟨M, fun m hm ↦ ?_⟩
      have hm' := hM m
      rw [ite_eq_left hm] at hm'
      simpa only [Set.mem_ofPred_eq, ratFwdSlope, evalNNReal] using hm'
  rw [heq]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun p₁ ↦ MeasurableSet.iInter fun q₁ ↦
      MeasurableSet.iInter fun p₂ ↦ MeasurableSet.iInter fun q₂ ↦ ?_
  split_ifs
  · refine MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun m ↦ ?_
    split_ifs
    · refine measurableSet_le (continuous_abs.measurable.comp ?_) measurable_const
      have hms (q : ℚ) : Measurable (fun f : ℝ≥0 → ℝ ↦ ratFwdSlope (evalNNReal f) q m) :=
        (((measurable_evalNNReal _).sub (measurable_evalNNReal _)).mul_const _)
      exact ((((hms q₁).sub (hms p₁)).div_const _).sub
        (((hms q₂).sub (hms p₂)).div_const _))
    · exact MeasurableSet.univ
  · exact MeasurableSet.univ

end RationalQuotients

/-! ### Equivalence with `ContDiffOn` on open intervals -/

section ContDiffEquiv

private lemma mvt_slope_Ioo {f : ℝ → ℝ} {a b : ℝ} (hf : ContDiffOn ℝ 1 f (Ioo a b))
    {p q : ℝ} (hp : p ∈ Ioo a b) (hq : q ∈ Ioo a b) (hpq : p ≠ q) :
    ∃ ξ ∈ Ioo (min p q) (max p q), (f q - f p) / (q - p) = deriv f ξ := by
  have hdiff : ∀ x ∈ Ioo a b, HasDerivAt f (deriv f x) x := fun x hx ↦
    ((hf.differentiableOn (by simp) x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  rcases lt_or_gt_of_ne hpq with hlt | hlt
  · have hsub : Icc p q ⊆ Ioo a b := fun x hx ↦ ⟨hp.1.trans_le hx.1, hx.2.trans_lt hq.2⟩
    have hcont : ContinuousOn f (Icc p q) := (hf.continuousOn).mono hsub
    have hderiv : ∀ x ∈ Ioo p q, HasDerivAt f (deriv f x) x :=
      fun x hx ↦ hdiff x (hsub (Ioo_subset_Icc_self hx))
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) hlt hcont hderiv
    rw [min_eq_left hlt.le, max_eq_right hlt.le]
    exact ⟨ξ, hξ, hslope.symm⟩
  · have hsub : Icc q p ⊆ Ioo a b := fun x hx ↦ ⟨hq.1.trans_le hx.1, hx.2.trans_lt hp.2⟩
    have hcont : ContinuousOn f (Icc q p) := (hf.continuousOn).mono hsub
    have hderiv : ∀ x ∈ Ioo q p, HasDerivAt f (deriv f x) x :=
      fun x hx ↦ hdiff x (hsub (Ioo_subset_Icc_self hx))
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) hlt hcont hderiv
    rw [min_eq_right hlt.le, max_eq_left hlt.le]
    refine ⟨ξ, hξ, ?_⟩
    have hfrac : (f q - f p) / (q - p) = (f p - f q) / (p - q) := by
      have h1 : q - p ≠ 0 := sub_ne_zero.mpr hlt.ne
      have h2 : p - q ≠ 0 := sub_ne_zero.mpr hlt.ne'
      field_simp [h1, h2]
      ring
    rw [hfrac, hslope]

/-- Any function `f : ℝ → ℝ` that is `C¹` on a closed interval `[a, b]` satisfies
`hasRationalC1QuotientsOn a b f`. -/
theorem hasRationalC1QuotientsOn_of_contDiffOn {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) : hasRationalC1QuotientsOn a b f := by
  rcases le_or_gt b a with hba | hab
  · intro k; refine ⟨0, fun p₁ q₁ p₂ q₂ hp₁a hp₁b ↦ ?_⟩
    exact absurd (hp₁a.trans hp₁b) hba.not_gt
  · have hud := uniqueDiffOn_Icc hab
    have hdw_cont : ContinuousOn (derivWithin f (Icc a b)) (Icc a b) :=
      ((contDiffOn_one_iff_derivWithin hud).mp hf).2
    have huc : UniformContinuousOn (derivWithin f (Icc a b)) (Icc a b) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hdw_cont
    have hderiv_eq : ∀ x ∈ Ioo a b, derivWithin f (Icc a b) x = deriv f x := fun x hx ↦
      derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
    intro k
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp huc (1 / ((k : ℝ) + 1)) hε
    obtain ⟨N, hN⟩ := exists_nat_gt (3 / δ)
    refine ⟨N, fun p₁ q₁ p₂ q₂ hp₁a hp₁b hq₁a hq₁b hp₂a hp₂b hq₂a hq₂b hpq₁ hpq₂
      h12 hq1 hq2 ↦ ?_⟩
    have hf_Ioo : ContDiffOn ℝ 1 f (Ioo a b) := hf.mono Ioo_subset_Icc_self
    obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ :=
      mvt_slope_Ioo hf_Ioo ⟨hp₁a, hp₁b⟩ ⟨hq₁a, hq₁b⟩ (Rat.cast_injective.ne hpq₁)
    obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ :=
      mvt_slope_Ioo hf_Ioo ⟨hp₂a, hp₂b⟩ ⟨hq₂a, hq₂b⟩ (Rat.cast_injective.ne hpq₂)
    have hξ₁_Ioo : ξ₁ ∈ Ioo a b :=
      ⟨(lt_min hp₁a hq₁a).trans hξ₁_mem.1, hξ₁_mem.2.trans (max_lt hp₁b hq₁b)⟩
    have hξ₂_Ioo : ξ₂ ∈ Ioo a b :=
      ⟨(lt_min hp₂a hq₂a).trans hξ₂_mem.1, hξ₂_mem.2.trans (max_lt hp₂b hq₂b)⟩
    have hξ₁_dist : |ξ₁ - (p₁ : ℝ)| ≤ |(q₁ : ℝ) - p₁| := by
      rcases le_or_gt (p₁ : ℝ) (q₁ : ℝ) with h | h
      · rw [min_eq_left h, max_eq_right h] at hξ₁_mem
        rw [abs_of_nonneg (sub_nonneg.mpr hξ₁_mem.1.le), abs_of_nonneg (sub_nonneg.mpr h)]
        linarith [hξ₁_mem.2]
      · rw [min_eq_right h.le, max_eq_left h.le] at hξ₁_mem
        rw [abs_of_nonpos (sub_nonpos.mpr hξ₁_mem.2.le), abs_of_nonpos (sub_nonpos.mpr h.le)]
        linarith [hξ₁_mem.1]
    have hξ₂_dist : |ξ₂ - (p₂ : ℝ)| ≤ |(q₂ : ℝ) - p₂| := by
      rcases le_or_gt (p₂ : ℝ) (q₂ : ℝ) with h | h
      · rw [min_eq_left h, max_eq_right h] at hξ₂_mem
        rw [abs_of_nonneg (sub_nonneg.mpr hξ₂_mem.1.le), abs_of_nonneg (sub_nonneg.mpr h)]
        linarith [hξ₂_mem.2]
      · rw [min_eq_right h.le, max_eq_left h.le] at hξ₂_mem
        rw [abs_of_nonpos (sub_nonpos.mpr hξ₂_mem.2.le), abs_of_nonpos (sub_nonpos.mpr h.le)]
        linarith [hξ₂_mem.1]
    have hdist : dist ξ₁ ξ₂ < δ := by
      rw [Real.dist_eq]
      have htri : |ξ₁ - ξ₂| ≤ |ξ₁ - p₁| + |(p₁ : ℝ) - p₂| + |ξ₂ - p₂| := by
        have h1 := abs_sub_le ξ₁ (p₂ : ℝ) ξ₂
        have h2 := abs_sub_le ξ₁ (p₁ : ℝ) (p₂ : ℝ)
        rw [abs_sub_comm (p₂ : ℝ) ξ₂] at h1
        linarith
      have h3sum : (1 : ℝ) / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) =
          3 / ((N : ℝ) + 1) := by ring
      have hle3 : |ξ₁ - ξ₂| ≤ 3 / ((N : ℝ) + 1) := by
        linarith [hξ₁_dist, hξ₂_dist, h12, hq1, hq2, htri, h3sum]
      have hN_lt : 3 / ((N : ℝ) + 1) < δ := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
        have h3 : 3 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
        nlinarith
      exact hle3.trans_lt hN_lt
    have hdiff_le := (hδ_unif ξ₁ (Ioo_subset_Icc_self hξ₁_Ioo) ξ₂
      (Ioo_subset_Icc_self hξ₂_Ioo) hdist).le
    rw [hξ₁_eq, hξ₂_eq, ← hderiv_eq ξ₁ hξ₁_Ioo, ← hderiv_eq ξ₂ hξ₂_Ioo]
    simpa [Real.dist_eq] using hdiff_le

private lemma exists_rat_mem_Ioo_dist_lt {a b x r : ℝ} (hx : x ∈ Ioo a b) (hr : 0 < r) :
    ∃ q : ℚ, (q : ℝ) ∈ Ioo a b ∧ |(q : ℝ) - x| < r := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hx.1 (sub_lt_self x hr) : max a (x - r) < x)
  refine ⟨q, ⟨(le_max_left a (x - r)).trans_lt hq1, hq2.trans hx.2⟩, ?_⟩
  rw [abs_lt]
  exact ⟨by linarith [le_max_right a (x - r)], by linarith⟩

private lemma exists_rat_pair_near {a b x : ℝ} (hx : x ∈ Ioo a b) {r : ℝ} (hr : 0 < r) :
    ∃ p q : ℚ, a < (p : ℝ) ∧ (p : ℝ) < b ∧ a < (q : ℝ) ∧ (q : ℝ) < b ∧ p ≠ q ∧
      |(p : ℝ) - x| < r ∧ |(q : ℝ) - (p : ℝ)| < r := by
  obtain ⟨p, hp, hpx⟩ := exists_rat_mem_Ioo_dist_lt hx hr
  have hright : (p : ℝ) < min ((p : ℝ) + r / 2) b := lt_min (by linarith) hp.2
  obtain ⟨q', hq'1, hq'2⟩ := exists_rat_btwn hright
  refine ⟨p, q', hp.1, hp.2, hp.1.trans hq'1, hq'2.trans_le (min_le_right _ _), ?_, hpx, ?_⟩
  · exact_mod_cast hq'1.ne
  · have hlt : (q' : ℝ) < (p : ℝ) + r / 2 := hq'2.trans_le (min_le_left _ _)
    rw [abs_of_pos (sub_pos.mpr hq'1)]
    linarith

/-- If `f : ℝ → ℝ` is continuous on `(a, b)` and satisfies `hasRationalC1QuotientsOn a b f`, then
`f` is `C¹` on `(a, b)`. -/
theorem contDiffOn_one_of_hasRationalC1QuotientsOn {a b : ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Ioo a b)) (hrat : hasRationalC1QuotientsOn a b f) :
    ContDiffOn ℝ 1 f (Ioo a b) := by
  classical
  have happrox (x : ℝ) (hx : x ∈ Ioo a b) (n : ℕ) :
      ∃ pq : ℚ × ℚ, a < (pq.1 : ℝ) ∧ (pq.1 : ℝ) < b ∧ a < (pq.2 : ℝ) ∧ (pq.2 : ℝ) < b ∧
        pq.1 ≠ pq.2 ∧ |(pq.1 : ℝ) - x| < 1 / ((n : ℝ) + 2) ∧
        |(pq.2 : ℝ) - (pq.1 : ℝ)| < 1 / ((n : ℝ) + 2) := by
    obtain ⟨p, q, h1, h2, h3, h4, h5, h6, h7⟩ :=
      exists_rat_pair_near hx (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 2))
    exact ⟨(p, q), h1, h2, h3, h4, h5, h6, h7⟩
  let seq (x : ℝ) (hx : x ∈ Ioo a b) (n : ℕ) : ℝ :=
    let pq := (happrox x hx n).choose
    (f pq.2 - f pq.1) / ((pq.2 : ℝ) - pq.1)
  have hseq_cauchy (x : ℝ) (hx : x ∈ Ioo a b) : CauchySeq (seq x hx) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := hrat k
    refine ⟨2 * N + 2, fun m hm n hn ↦ ?_⟩
    set pqm := (happrox x hx m).choose
    set pqn := (happrox x hx n).choose
    obtain ⟨hm1, hm2, hm3, hm4, hm5, hm6, hm7⟩ := (happrox x hx m).choose_spec
    obtain ⟨hn1, hn2, hn3, hn4, hn5, hn6, hn7⟩ := (happrox x hx n).choose_spec
    have hinv_m : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / (2 * ((N : ℝ) + 1)) :=
      one_div_le_one_div_of_le (by positivity) (by norm_cast; omega)
    have hinv_n : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / (2 * ((N : ℝ) + 1)) :=
      one_div_le_one_div_of_le (by positivity) (by norm_cast; omega)
    have hsum_N : (1 : ℝ) / (2 * ((N : ℝ) + 1)) + 1 / (2 * ((N : ℝ) + 1)) =
        1 / ((N : ℝ) + 1) := by field_simp; ring
    have hhalf_N : (1 : ℝ) / (2 * ((N : ℝ) + 1)) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hpmn : |(pqm.1 : ℝ) - pqn.1| ≤ 1 / ((N : ℝ) + 1) := by
      have htri : |(pqm.1 : ℝ) - pqn.1| ≤ |(pqm.1 : ℝ) - x| + |x - pqn.1| :=
        abs_sub_le (pqm.1 : ℝ) x (pqn.1 : ℝ)
      rw [abs_sub_comm x (pqn.1 : ℝ)] at htri
      linarith
    have hqm : |(pqm.2 : ℝ) - pqm.1| ≤ 1 / ((N : ℝ) + 1) := by linarith
    have hqn : |(pqn.2 : ℝ) - pqn.1| ≤ 1 / ((N : ℝ) + 1) := by linarith
    have hbd := hN pqm.1 pqm.2 pqn.1 pqn.2 hm1 hm2 hm3 hm4 hn1 hn2 hn3 hn4 hm5 hn5
      hpmn hqm hqn
    rw [Real.dist_eq]
    exact hbd.trans_lt hk
  let g (x : ℝ) : ℝ := if hx : x ∈ Ioo a b then limUnder atTop (seq x hx) else 0
  have hg_lim (x : ℝ) (hx : x ∈ Ioo a b) : Tendsto (seq x hx) atTop (𝓝 (g x)) := by
    simp only [g, hx, ↓reduceDIte]
    exact (hseq_cauchy x hx).tendsto_limUnder
  have hg_pair_diff (x y : ℝ) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (k N : ℕ)
      (hN : ∀ p₁ q₁ p₂ q₂ : ℚ,
        a < (p₁ : ℝ) → (p₁ : ℝ) < b → a < (q₁ : ℝ) → (q₁ : ℝ) < b →
        a < (p₂ : ℝ) → (p₂ : ℝ) < b → a < (q₂ : ℝ) → (q₂ : ℝ) < b →
        p₁ ≠ q₁ → p₂ ≠ q₂ →
        |(p₁ : ℝ) - (p₂ : ℝ)| ≤ 1 / ((N : ℝ) + 1) →
        |(q₁ : ℝ) - (p₁ : ℝ)| ≤ 1 / ((N : ℝ) + 1) →
        |(q₂ : ℝ) - (p₂ : ℝ)| ≤ 1 / ((N : ℝ) + 1) →
        |(f q₁ - f p₁) / ((q₁ : ℝ) - p₁) - (f q₂ - f p₂) / ((q₂ : ℝ) - p₂)| ≤ 1 / ((k : ℝ) + 1))
      (hxy : |x - y| < 1 / ((N : ℝ) + 1)) : |g x - g y| ≤ 1 / ((k : ℝ) + 1) := by
    let δ := 1 / ((N : ℝ) + 1) - |x - y|
    have hδ : 0 < δ := sub_pos.mpr hxy
    obtain ⟨M₁, hM₁⟩ := exists_nat_one_div_lt (half_pos hδ)
    let M := max M₁ N
    have hev : ∀ᶠ n in atTop, |seq x hx n - seq y hy n| ≤ 1 / ((k : ℝ) + 1) := by
      rw [eventually_atTop]
      refine ⟨M + 1, fun n hn ↦ ?_⟩
      set pqx := (happrox x hx n).choose
      set pqy := (happrox y hy n).choose
      obtain ⟨hx1, hx2, hx3, hx4, hx5, hx6, hx7⟩ := (happrox x hx n).choose_spec
      obtain ⟨hy1, hy2, hy3, hy4, hy5, hy6, hy7⟩ := (happrox y hy n).choose_spec
      have hM₁_le : M₁ + 1 ≤ n + 2 := by have := le_max_left M₁ N; omega
      have hn_lt1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((M₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hM₁_le)
      have hN_le : N + 1 ≤ n + 2 := by have := le_max_right M₁ N; omega
      have hn_ltN : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hN_le)
      have hpxy : |(pqx.1 : ℝ) - pqy.1| ≤ 1 / ((N : ℝ) + 1) := by
        have htri : |(pqx.1 : ℝ) - pqy.1| ≤ |(pqx.1 : ℝ) - x| + |x - y| + |y - pqy.1| := by
          have h1 := abs_sub_le (pqx.1 : ℝ) y (pqy.1 : ℝ)
          have h2 := abs_sub_le (pqx.1 : ℝ) x y
          linarith
        rw [abs_sub_comm y (pqy.1 : ℝ)] at htri
        have hsum_M : (1 : ℝ) / ((M₁ : ℝ) + 1) + 1 / ((M₁ : ℝ) + 1) < δ := by linarith
        linarith
      exact hN pqx.1 pqx.2 pqy.1 pqy.2 hx1 hx2 hx3 hx4 hy1 hy2 hy3 hy4 hx5 hy5
        hpxy (hx7.le.trans hn_ltN) (hy7.le.trans hn_ltN)
    exact le_of_tendsto ((hg_lim x hx).sub (hg_lim y hy)).abs hev
  have hg_cont : ContinuousOn g (Ioo a b) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := hrat k
    refine ⟨1 / ((N : ℝ) + 1), by positivity, fun y hy hxy ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm] at hxy
    rw [Real.dist_eq, abs_sub_comm]
    exact (hg_pair_diff x y hx hy k N hN hxy).trans_lt hk
  have hderiv (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt f (g x) x := by
    rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := hrat k
    let δ := min (1 / (2 * ((N : ℝ) + 1))) (min (x - a) (b - x))
    have hδ : 0 < δ := lt_min (by positivity) (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
    refine ⟨δ, hδ, fun y hy_ne hy_dist ↦ ?_⟩
    rw [Real.dist_eq] at hy_dist
    have hy_Ioo : y ∈ Ioo a b := by
      have h1 : |y - x| < x - a := hy_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : |y - x| < b - x := hy_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      rw [abs_lt] at h1 h2
      exact ⟨by linarith, by linarith⟩
    have hpxy_lt : |y - x| < 1 / (2 * ((N : ℝ) + 1)) :=
      hy_dist.trans_le (min_le_left _ _)
    have hyx_pos : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hy_ne)
    let pSeq (m : ℕ) : ℚ :=
      (exists_rat_mem_Ioo_dist_lt hx (by positivity : (0 : ℝ) < |y - x| / ((m : ℝ) + 4))).choose
    let qSeq (m : ℕ) : ℚ :=
      (exists_rat_mem_Ioo_dist_lt hy_Ioo
        (by positivity : (0 : ℝ) < |y - x| / ((m : ℝ) + 4))).choose
    have hp_mem (m : ℕ) :
        (pSeq m : ℝ) ∈ Ioo a b ∧ |(pSeq m : ℝ) - x| < |y - x| / ((m : ℝ) + 4) :=
      (exists_rat_mem_Ioo_dist_lt hx (div_pos hyx_pos (by positivity))).choose_spec
    have hq_mem (m : ℕ) :
        (qSeq m : ℝ) ∈ Ioo a b ∧ |(qSeq m : ℝ) - y| < |y - x| / ((m : ℝ) + 4) :=
      (exists_rat_mem_Ioo_dist_lt hy_Ioo (div_pos hyx_pos (by positivity))).choose_spec
    have hp_tendsto : Tendsto (fun m : ℕ ↦ (pSeq m : ℝ)) atTop (𝓝 x) := by
      rw [Metric.tendsto_atTop]
      intro r hr
      obtain ⟨M, hM⟩ := exists_nat_gt (|y - x| / r)
      refine ⟨M, fun m hm ↦ ?_⟩
      rw [Real.dist_eq]
      have h1 := (hp_mem m).2
      have h2 : |y - x| / ((m : ℝ) + 4) < r := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 4)]
        have h3 : |y - x| < (M : ℝ) * r := (div_lt_iff₀ hr).mp hM
        nlinarith [show (M : ℝ) ≤ m by exact_mod_cast hm]
      exact h1.trans h2
    have hq_tendsto : Tendsto (fun m : ℕ ↦ (qSeq m : ℝ)) atTop (𝓝 y) := by
      rw [Metric.tendsto_atTop]
      intro r hr
      obtain ⟨M, hM⟩ := exists_nat_gt (|y - x| / r)
      refine ⟨M, fun m hm ↦ ?_⟩
      rw [Real.dist_eq]
      have h1 := (hq_mem m).2
      have h2 : |y - x| / ((m : ℝ) + 4) < r := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 4)]
        have h3 : |y - x| < (M : ℝ) * r := (div_lt_iff₀ hr).mp hM
        nlinarith [show (M : ℝ) ≤ m by exact_mod_cast hm]
      exact h1.trans h2
    have hfx : ContinuousAt f x :=
      (hcont.continuousWithinAt hx).continuousAt (isOpen_Ioo.mem_nhds hx)
    have hfy : ContinuousAt f y :=
      (hcont.continuousWithinAt hy_Ioo).continuousAt (isOpen_Ioo.mem_nhds hy_Ioo)
    have hslope_tendsto :
        Tendsto (fun m : ℕ ↦ (f (qSeq m) - f (pSeq m)) / ((qSeq m : ℝ) - pSeq m)) atTop
          (𝓝 ((f y - f x) / (y - x))) :=
      ((hfy.tendsto.comp hq_tendsto).sub (hfx.tendsto.comp hp_tendsto)).div
        (hq_tendsto.sub hp_tendsto) (sub_ne_zero.mpr hy_ne)
    have hgap : 0 < 1 / ((N : ℝ) + 1) - |y - x| := by
      have hhalf : (1 : ℝ) / (2 * ((N : ℝ) + 1)) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    obtain ⟨M₁, hM₁⟩ := exists_nat_one_div_lt (half_pos hgap)
    let M := max M₁ (2 * N + 2)
    have hev : ∀ᶠ m in atTop,
        |(f (qSeq m) - f (pSeq m)) / ((qSeq m : ℝ) - pSeq m) - seq x hx m| ≤
          1 / ((k : ℝ) + 1) := by
      rw [eventually_atTop]
      refine ⟨M, fun m hm ↦ ?_⟩
      set pqx := (happrox x hx m).choose
      obtain ⟨hx1, hx2, hx3, hx4, hx5, hx6, hx7⟩ := (happrox x hx m).choose_spec
      have hm_ge_N : 2 * N + 2 ≤ m := (le_max_right M₁ (2 * N + 2)).trans hm
      have hm_ge_M₁ : M₁ ≤ m := (le_max_left M₁ (2 * N + 2)).trans hm
      have hpx_le : |(pSeq m : ℝ) - x| ≤ |y - x| / 4 := by
        refine (hp_mem m).2.le.trans ?_
        exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by linarith)
      have hqy_le : |(qSeq m : ℝ) - y| ≤ |y - x| / 4 := by
        refine (hq_mem m).2.le.trans ?_
        exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by linarith)
      have hne : pSeq m ≠ qSeq m := by
        intro hEq
        have htri : |y - x| ≤ |y - (qSeq m : ℝ)| + |(qSeq m : ℝ) - (pSeq m : ℝ)| +
            |(pSeq m : ℝ) - x| := by
          have h1 := abs_sub_le y (pSeq m : ℝ) x
          have h2 := abs_sub_le y (qSeq m : ℝ) (pSeq m : ℝ)
          linarith
        rw [hEq, sub_self, abs_zero, abs_sub_comm y (qSeq m : ℝ)] at htri
        rw [hEq] at hpx_le
        linarith
      have hinv_m : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / (2 * ((N : ℝ) + 1)) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        norm_cast; omega
      have hsum_N : (1 : ℝ) / (2 * ((N : ℝ) + 1)) + 1 / (2 * ((N : ℝ) + 1)) =
          1 / ((N : ℝ) + 1) := by field_simp; ring
      have hp_pq : |(pSeq m : ℝ) - pqx.1| ≤ 1 / ((N : ℝ) + 1) := by
        have htri : |(pSeq m : ℝ) - pqx.1| ≤ |(pSeq m : ℝ) - x| + |x - pqx.1| :=
          abs_sub_le (pSeq m : ℝ) x (pqx.1 : ℝ)
        rw [abs_sub_comm x (pqx.1 : ℝ)] at htri
        have h14 : |y - x| / 4 ≤ 1 / (2 * ((N : ℝ) + 1)) := by linarith
        linarith
      have hqp_le : |(qSeq m : ℝ) - pSeq m| ≤ 1 / ((N : ℝ) + 1) := by
        have htri : |(qSeq m : ℝ) - pSeq m| ≤
            |(qSeq m : ℝ) - y| + |y - x| + |x - pSeq m| := by
          have h1 := abs_sub_le (qSeq m : ℝ) x (pSeq m : ℝ)
          have h2 := abs_sub_le (qSeq m : ℝ) y x
          linarith
        rw [abs_sub_comm x (pSeq m : ℝ)] at htri
        linarith
      have hqx_le : |(pqx.2 : ℝ) - pqx.1| ≤ 1 / ((N : ℝ) + 1) := by
        have hhalf : (1 : ℝ) / (2 * ((N : ℝ) + 1)) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
      exact hN (pSeq m) (qSeq m) pqx.1 pqx.2 (hp_mem m).1.1 (hp_mem m).1.2 (hq_mem m).1.1
        (hq_mem m).1.2 hx1 hx2 hx3 hx4 hne hx5 hp_pq hqp_le hqx_le
    have hlim_le : |(f y - f x) / (y - x) - g x| ≤ 1 / ((k : ℝ) + 1) :=
      le_of_tendsto (hslope_tendsto.sub (hg_lim x hx)).abs hev
    rw [Real.dist_eq, slope_def_field]
    exact hlim_le.trans_lt hk
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h (by simp), ?_⟩
  rw [contDiffOn_zero]
  refine ContinuousOn.congr hg_cont fun x hx ↦ ?_
  exact (hderiv x hx).deriv

/-- Any function `f : ℝ → ℝ` that is `C²` on a closed interval `[a, b]` satisfies
`hasRationalC2QuotientsOn a b f`. -/
theorem hasRationalC2QuotientsOn_of_contDiffOn {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b)) : hasRationalC2QuotientsOn a b f := by
  rcases le_or_gt b a with hba | hab
  · intro k; refine ⟨0, fun p₁ q₁ p₂ q₂ hp₁a hp₁b ↦ ?_⟩
    exact absurd (hp₁a.trans hp₁b) hba.not_gt
  · have hud := uniqueDiffOn_Icc hab
    have hf1 : ContDiffOn ℝ 1 f (Icc a b) := hf.of_le (by norm_num)
    have hdw_c1 : ContDiffOn ℝ 1 (derivWithin f (Icc a b)) (Icc a b) :=
      hf.derivWithin hud (by norm_num)
    have hrat_dw : hasRationalC1QuotientsOn a b (derivWithin f (Icc a b)) :=
      hasRationalC1QuotientsOn_of_contDiffOn hdw_c1
    have hderiv_eq : ∀ q : ℚ, a < (q : ℝ) → (q : ℝ) < b →
        derivWithin f (Icc a b) q = deriv f q := fun q hqa hqb ↦
      derivWithin_of_mem_nhds (Icc_mem_nhds hqa hqb)
    have hfwd_tendsto : ∀ q : ℚ, a < (q : ℝ) → (q : ℝ) < b →
        Tendsto (ratFwdSlope f q) atTop (𝓝 (deriv f q)) := by
      intro q hqa hqb
      have hd : HasDerivAt f (deriv f q) q :=
        (((hf1.differentiableOn (by simp) q (Ioo_subset_Icc_self ⟨hqa, hqb⟩)).differentiableAt
          (Icc_mem_nhds hqa hqb))).hasDerivAt
      rw [hasDerivAt_iff_tendsto_slope] at hd
      have ht : Tendsto (fun m : ℕ ↦ (q : ℝ) + 1 / ((m : ℝ) + 1)) atTop (𝓝 (q : ℝ)) := by
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hseq : Tendsto (fun m : ℕ ↦ (q : ℝ) + 1 / ((m : ℝ) + 1)) atTop (𝓝[≠] (q : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨ht, .of_forall fun m ↦ ?_⟩
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left, one_div]
        exact inv_ne_zero (by positivity)
      have hlim := hd.comp hseq
      refine hlim.congr fun m ↦ ?_
      simp only [Function.comp_apply, slope_def_field, ratFwdSlope]
      have hsub : (q : ℝ) + 1 / ((m : ℝ) + 1) - q = 1 / ((m : ℝ) + 1) := by ring
      rw [hsub, div_div_eq_mul_div, div_one]
    intro k
    obtain ⟨N, hN⟩ := hrat_dw (2 * k + 1)
    refine ⟨N, fun p₁ q₁ p₂ q₂ hp₁a hp₁b hq₁a hq₁b hp₂a hp₂b hq₂a hq₂b hpq₁ hpq₂
      h12 hq1 hq2 ↦ ?_⟩
    have hbase := hN p₁ q₁ p₂ q₂ hp₁a hp₁b hq₁a hq₁b hp₂a hp₂b hq₂a hq₂b hpq₁ hpq₂ h12 hq1 hq2
    rw [hderiv_eq q₁ hq₁a hq₁b, hderiv_eq p₁ hp₁a hp₁b,
      hderiv_eq q₂ hq₂a hq₂b, hderiv_eq p₂ hp₂a hp₂b] at hbase
    have htend :
        Tendsto
          (fun m : ℕ ↦
            |(ratFwdSlope f q₁ m - ratFwdSlope f p₁ m) / ((q₁ : ℝ) - p₁) -
              (ratFwdSlope f q₂ m - ratFwdSlope f p₂ m) / ((q₂ : ℝ) - p₂)|)
          atTop
          (𝓝 |(deriv f q₁ - deriv f p₁) / ((q₁ : ℝ) - p₁) -
              (deriv f q₂ - deriv f p₂) / ((q₂ : ℝ) - p₂)|) :=
      ((((hfwd_tendsto q₁ hq₁a hq₁b).sub (hfwd_tendsto p₁ hp₁a hp₁b)).div_const _).sub
        (((hfwd_tendsto q₂ hq₂a hq₂b).sub (hfwd_tendsto p₂ hp₂a hp₂b)).div_const _)).abs
    have hhalf_lt : (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1) < 1 / ((k : ℝ) + 1) := by
      refine one_div_lt_one_div_of_lt (by positivity) ?_
      push_cast; linarith
    have hev : ∀ᶠ m : ℕ in atTop,
        |((f ((q₁ : ℝ) + 1 / ((m : ℝ) + 1)) - f q₁) * ((m : ℝ) + 1) -
            (f ((p₁ : ℝ) + 1 / ((m : ℝ) + 1)) - f p₁) * ((m : ℝ) + 1)) / ((q₁ : ℝ) - p₁) -
          ((f ((q₂ : ℝ) + 1 / ((m : ℝ) + 1)) - f q₂) * ((m : ℝ) + 1) -
            (f ((p₂ : ℝ) + 1 / ((m : ℝ) + 1)) - f p₂) * ((m : ℝ) + 1)) / ((q₂ : ℝ) - p₂)| ≤
          1 / ((k : ℝ) + 1) := by
      have hlt :
          |(deriv f q₁ - deriv f p₁) / ((q₁ : ℝ) - p₁) -
            (deriv f q₂ - deriv f p₂) / ((q₂ : ℝ) - p₂)| < 1 / ((k : ℝ) + 1) :=
        hbase.trans_lt hhalf_lt
      exact (htend.eventually (gt_mem_nhds hlt)).mono fun m hm ↦ by
        simpa only [ratFwdSlope] using hm.le
    exact eventually_atTop.mp hev

/-- If `f : ℝ → ℝ` is continuous on `(a, b)` and satisfies both `hasRationalC1QuotientsOn a b f`
and `hasRationalC2QuotientsOn a b f`, then `f` is `C²` on `(a, b)`. -/
theorem contDiffOn_two_of_hasRationalC2QuotientsOn {a b : ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Ioo a b))
    (hrat1 : hasRationalC1QuotientsOn a b f)
    (hrat2 : hasRationalC2QuotientsOn a b f) :
    ContDiffOn ℝ 2 f (Ioo a b) := by
  have hf1 : ContDiffOn ℝ 1 f (Ioo a b) := contDiffOn_one_of_hasRationalC1QuotientsOn hcont hrat1
  have hcont_deriv : ContinuousOn (deriv f) (Ioo a b) :=
    hf1.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)
  have hrat_deriv : hasRationalC1QuotientsOn a b (deriv f) := by
    intro k
    obtain ⟨N, hN⟩ := hrat2 k
    refine ⟨N, fun p₁ q₁ p₂ q₂ hp₁a hp₁b hq₁a hq₁b hp₂a hp₂b hq₂a hq₂b hpq₁ hpq₂
      h12 hq1 hq2 ↦ ?_⟩
    obtain ⟨M, hM⟩ := hN p₁ q₁ p₂ q₂ hp₁a hp₁b hq₁a hq₁b hp₂a hp₂b hq₂a hq₂b hpq₁ hpq₂ h12 hq1 hq2
    have hfwd_tendsto : ∀ q : ℚ, a < (q : ℝ) → (q : ℝ) < b →
        Tendsto (ratFwdSlope f q) atTop (𝓝 (deriv f q)) := by
      intro q hqa hqb
      have hd : HasDerivAt f (deriv f q) q :=
        (((hf1.differentiableOn (by simp) q ⟨hqa, hqb⟩).differentiableAt
          (isOpen_Ioo.mem_nhds ⟨hqa, hqb⟩))).hasDerivAt
      rw [hasDerivAt_iff_tendsto_slope] at hd
      have ht : Tendsto (fun m : ℕ ↦ (q : ℝ) + 1 / ((m : ℝ) + 1)) atTop (𝓝 (q : ℝ)) := by
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hseq : Tendsto (fun m : ℕ ↦ (q : ℝ) + 1 / ((m : ℝ) + 1)) atTop (𝓝[≠] (q : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨ht, .of_forall fun m ↦ ?_⟩
        simp only [mem_compl_iff, mem_singleton_iff, add_eq_left, one_div]
        exact inv_ne_zero (by positivity)
      refine (hd.comp hseq).congr fun m ↦ ?_
      simp only [Function.comp_apply, slope_def_field, ratFwdSlope]
      have hsub : (q : ℝ) + 1 / ((m : ℝ) + 1) - q = 1 / ((m : ℝ) + 1) := by ring
      rw [hsub, div_div_eq_mul_div, div_one]
    have htend :
        Tendsto
          (fun m : ℕ ↦
            |(ratFwdSlope f q₁ m - ratFwdSlope f p₁ m) / ((q₁ : ℝ) - p₁) -
              (ratFwdSlope f q₂ m - ratFwdSlope f p₂ m) / ((q₂ : ℝ) - p₂)|)
          atTop
          (𝓝 |(deriv f q₁ - deriv f p₁) / ((q₁ : ℝ) - p₁) -
              (deriv f q₂ - deriv f p₂) / ((q₂ : ℝ) - p₂)|) :=
      ((((hfwd_tendsto q₁ hq₁a hq₁b).sub (hfwd_tendsto p₁ hp₁a hp₁b)).div_const _).sub
        (((hfwd_tendsto q₂ hq₂a hq₂b).sub (hfwd_tendsto p₂ hp₂a hp₂b)).div_const _)).abs
    exact le_of_tendsto htend (eventually_atTop.mpr ⟨M, fun m hm ↦ by
      simpa only [ratFwdSlope] using hM m hm⟩)
  have hderiv_c1 : ContDiffOn ℝ 1 (deriv f) (Ioo a b) :=
    contDiffOn_one_of_hasRationalC1QuotientsOn hcont_deriv hrat_deriv
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  exact ⟨hf1.differentiableOn (by simp), fun h ↦ absurd h (by simp), hderiv_c1⟩

end ContDiffEquiv

/-! ### Pathwise `C¹` and `C²` regularity transfer across processes with equal law -/

section LawTransfer

private lemma contDiffOn_Ioi_of_forall_nat {n : WithTop ℕ∞} {f : ℝ → ℝ}
    (h : ∀ m : ℕ, ContDiffOn ℝ n f (Ioo (1 / ((m : ℝ) + 1)) ((m : ℝ) + 2))) :
    ContDiffOn ℝ n f (Ioi 0) := by
  intro x hx
  have hx_pos : (0 : ℝ) < x := hx
  obtain ⟨m₁, hm₁⟩ := exists_nat_one_div_lt hx_pos
  obtain ⟨m₂, hm₂⟩ := exists_nat_gt x
  let m := max m₁ m₂
  have hx_mem : x ∈ Ioo (1 / ((m : ℝ) + 1)) ((m : ℝ) + 2) := by
    refine ⟨?_, ?_⟩
    · refine lt_of_le_of_lt ?_ hm₁
      exact one_div_le_one_div_of_le (by positivity) (by gcongr; exact le_max_left _ _)
    · have : x < (m : ℝ) := hm₂.trans_le (by exact_mod_cast le_max_right m₁ m₂)
      linarith
  exact ((h m).contDiffAt (isOpen_Ioo.mem_nhds hx_mem)).contDiffWithinAt

/-- Any coordinatewise `P`-a.e. measurable process `Z : ℝ≥0 → Ω → ℝ` whose sample paths
`t ↦ Z (Real.toNNReal t) ω` are `P`-almost surely continuous on `(0, ∞)` admits a coordinatewise
measurable indistinguishable modification `Z' : ℝ≥0 → Ω → ℝ`. -/
theorem exists_measurable_indistinguishable_of_ae_continuousOn_Ioi
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Z : ℝ≥0 → Ω → ℝ}
    (hZ_meas : ∀ t, AEMeasurable (Z t) P)
    (hZ_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ ↦ Z (Real.toNNReal t) ω) (Ioi 0)) :
    ∃ Z' : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Z' t)) ∧ ∀ᵐ ω ∂P, ∀ t, Z' t ω = Z t ω := by
  classical
  have hrat (t : ℝ≥0) (n : ℕ) :
      ∃ q : ℚ, (t : ℝ) < (q : ℝ) ∧ (q : ℝ) < (t : ℝ) + 1 / ((n : ℝ) + 1) :=
    exists_rat_btwn (lt_add_of_pos_right (t : ℝ) (by positivity))
  let qSeq (t : ℝ≥0) (n : ℕ) : ℚ := (hrat t n).choose
  let Zq (q : ℚ) : Ω → ℝ := (hZ_meas (Real.toNNReal (q : ℝ))).mk (Z (Real.toNNReal (q : ℝ)))
  let Z0 : Ω → ℝ := (hZ_meas 0).mk (Z 0)
  let Z' : ℝ≥0 → Ω → ℝ := fun t ω ↦
    if t = 0 then Z0 ω
    else EReal.toReal (Filter.limsup (fun n : ℕ ↦ ((Zq (qSeq t n) ω : ℝ) : EReal)) atTop)
  refine ⟨Z', fun t ↦ ?_, ?_⟩
  · by_cases ht : t = 0
    · simp only [Z', ite_eq_left ht]
      exact (hZ_meas 0).measurable_mk
    · simp only [Z', ite_eq_right ht]
      refine Measurable.ereal_toReal (Measurable.limsup fun n ↦ ?_)
      exact measurable_coe_real_ereal.comp (hZ_meas (Real.toNNReal (qSeq t n : ℝ))).measurable_mk
  · have hae0 : Z 0 =ᵐ[P] Z0 := (hZ_meas 0).ae_eq_mk
    have haeq : ∀ᵐ ω ∂P, ∀ q : ℚ, Z (Real.toNNReal (q : ℝ)) ω = Zq q ω :=
      ae_all_iff.mpr fun q ↦ (hZ_meas (Real.toNNReal (q : ℝ))).ae_eq_mk
    filter_upwards [hZ_cont, hae0, haeq] with ω hcont h0 hq t
    by_cases ht : t = 0
    · subst ht
      simp only [Z', ↓reduceIte]
      exact h0.symm
    · simp only [Z', ite_eq_right ht]
      have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
      have hca : ContinuousAt (fun x : ℝ ↦ Z (Real.toNNReal x) ω) (t : ℝ) :=
        (hcont.continuousWithinAt ht_pos).continuousAt (isOpen_Ioi.mem_nhds ht_pos)
      have hqt : Tendsto (fun n : ℕ ↦ (qSeq t n : ℝ)) atTop (𝓝 (t : ℝ)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun n hn ↦ ?_⟩
        have hspec := (hrat t n).choose_spec
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hspec.1)]
        have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
        linarith [hspec.2]
      have hZ_lim : Tendsto (fun n : ℕ ↦ Zq (qSeq t n) ω) atTop (𝓝 (Z t ω)) := by
        have hcomp : Tendsto (fun n : ℕ ↦ Z (Real.toNNReal (qSeq t n : ℝ)) ω) atTop
            (𝓝 (Z (Real.toNNReal (t : ℝ)) ω)) :=
          hca.tendsto.comp hqt
        rw [Real.toNNReal_coe] at hcomp
        exact hcomp.congr fun n ↦ hq (qSeq t n)
      have hlim_ereal :
          Tendsto (fun n : ℕ ↦ ((Zq (qSeq t n) ω : ℝ) : EReal)) atTop (𝓝 ((Z t ω : ℝ) : EReal)) :=
        continuous_coe_real_ereal.continuousAt.tendsto.comp hZ_lim
      rw [hlim_ereal.limsup_eq, EReal.toReal_coe]

private lemma aemeasurable_pi_nnreal_of_ae_continuousOn_Ioi
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Z : ℝ≥0 → Ω → ℝ}
    (hZ_meas : ∀ t, AEMeasurable (Z t) P)
    (hZ_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ ↦ Z (Real.toNNReal t) ω) (Ioi 0)) :
    AEMeasurable (fun ω (t : ℝ≥0) ↦ Z t ω) P := by
  obtain ⟨Z', hZ'_meas, hZ'_ae⟩ :=
    exists_measurable_indistinguishable_of_ae_continuousOn_Ioi hZ_meas hZ_cont
  refine (measurable_pi_iff.mpr hZ'_meas).aemeasurable.congr ?_
  filter_upwards [hZ'_ae] with ω hω
  ext t
  exact hω t

/-- If `X : ℝ≥0 → Ω₁ → ℝ` and `Y : ℝ≥0 → Ω₂ → ℝ` share the same path-space law on `ℝ≥0 → ℝ`,
`X` has `P`-almost surely continuous paths, and `Y` has `Q`-almost surely `C¹` paths on `(0, ∞)`,
then `X` also has `P`-almost surely `C¹` paths on `(0, ∞)`. -/
theorem ae_contDiffOn_Ioi_one_of_map_eq
    {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P : Measure Ω₁} {Q : Measure Ω₂}
    {X : ℝ≥0 → Ω₁ → ℝ} {Y : ℝ≥0 → Ω₂ → ℝ}
    (hX_meas : ∀ t, AEMeasurable (X t) P)
    (hY_meas : ∀ t, AEMeasurable (Y t) Q)
    (hmap : P.map (fun ω t ↦ X t ω) = Q.map (fun ω t ↦ Y t ω))
    (hX_cont : ∀ᵐ ω ∂P, Continuous (X · ω))
    (hY_c1 : ∀ᵐ ω ∂Q, ContDiffOn ℝ 1 (fun t : ℝ ↦ Y (Real.toNNReal t) ω) (Ioi 0)) :
    ∀ᵐ ω ∂P, ContDiffOn ℝ 1 (fun t : ℝ ↦ X (Real.toNNReal t) ω) (Ioi 0) := by
  have hX_path : AEMeasurable (fun ω (t : ℝ≥0) ↦ X t ω) P :=
    aemeasurable_pi_nnreal_of_ae_continuousOn_Ioi hX_meas
      (hX_cont.mono fun _ h ↦ (h.comp continuous_real_toNNReal).continuousOn)
  have hY_path : AEMeasurable (fun ω (t : ℝ≥0) ↦ Y t ω) Q :=
    aemeasurable_pi_nnreal_of_ae_continuousOn_Ioi hY_meas (hY_c1.mono fun _ h ↦ h.continuousOn)
  let E : ℕ → Set (ℝ≥0 → ℝ) := fun m ↦
    {f : ℝ≥0 → ℝ | hasRationalC1QuotientsOn (1 / ((m : ℝ) + 1)) ((m : ℝ) + 2)
      (fun t ↦ f (Real.toNNReal t))}
  have hE_meas (m : ℕ) : MeasurableSet (E m) :=
    measurableSet_setOf_hasRationalC1QuotientsOn _ _
  have hY_E (m : ℕ) : ∀ᵐ ω ∂Q, (fun t ↦ Y t ω) ∈ E m := by
    filter_upwards [hY_c1] with ω hω
    refine hasRationalC1QuotientsOn_of_contDiffOn (hω.mono fun t ht ↦ ?_)
    exact lt_of_lt_of_le (by positivity) ht.1
  have hX_E (m : ℕ) : ∀ᵐ ω ∂P, (fun t ↦ X t ω) ∈ E m := by
    have hQ0 : Q.map (fun ω t ↦ Y t ω) (E m)ᶜ = 0 := by
      rw [Measure.map_apply_of_aemeasurable hY_path (hE_meas m).compl]
      exact ae_iff.mp (hY_E m)
    have hP0 : P.map (fun ω t ↦ X t ω) (E m)ᶜ = 0 := by rwa [hmap]
    rw [Measure.map_apply_of_aemeasurable hX_path (hE_meas m).compl] at hP0
    exact ae_iff.mpr hP0
  filter_upwards [hX_cont, ae_all_iff.mpr hX_E] with ω hω_cont hω_E
  refine contDiffOn_Ioi_of_forall_nat fun m ↦ ?_
  have hcont_m : ContinuousOn (fun t : ℝ ↦ X (Real.toNNReal t) ω)
      (Ioo (1 / ((m : ℝ) + 1)) ((m : ℝ) + 2)) :=
    (hω_cont.comp continuous_real_toNNReal).continuousOn
  exact contDiffOn_one_of_hasRationalC1QuotientsOn hcont_m (hω_E m)

/-- If `X : ℝ≥0 → Ω₁ → ℝ` and `Y : ℝ≥0 → Ω₂ → ℝ` share the same path-space law on `ℝ≥0 → ℝ`,
`X` has `P`-almost surely continuous paths, and `Y` has `Q`-almost surely `C²` paths on `(0, ∞)`,
then `X` also has `P`-almost surely `C²` paths on `(0, ∞)`. -/
theorem ae_contDiffOn_Ioi_two_of_map_eq
    {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P : Measure Ω₁} {Q : Measure Ω₂}
    {X : ℝ≥0 → Ω₁ → ℝ} {Y : ℝ≥0 → Ω₂ → ℝ}
    (hX_meas : ∀ t, AEMeasurable (X t) P)
    (hY_meas : ∀ t, AEMeasurable (Y t) Q)
    (hmap : P.map (fun ω t ↦ X t ω) = Q.map (fun ω t ↦ Y t ω))
    (hX_cont : ∀ᵐ ω ∂P, Continuous (X · ω))
    (hY_c2 : ∀ᵐ ω ∂Q, ContDiffOn ℝ 2 (fun t : ℝ ↦ Y (Real.toNNReal t) ω) (Ioi 0)) :
    ∀ᵐ ω ∂P, ContDiffOn ℝ 2 (fun t : ℝ ↦ X (Real.toNNReal t) ω) (Ioi 0) := by
  have hX_path : AEMeasurable (fun ω (t : ℝ≥0) ↦ X t ω) P :=
    aemeasurable_pi_nnreal_of_ae_continuousOn_Ioi hX_meas
      (hX_cont.mono fun _ h ↦ (h.comp continuous_real_toNNReal).continuousOn)
  have hY_path : AEMeasurable (fun ω (t : ℝ≥0) ↦ Y t ω) Q :=
    aemeasurable_pi_nnreal_of_ae_continuousOn_Ioi hY_meas (hY_c2.mono fun _ h ↦ h.continuousOn)
  let E₁ : ℕ → Set (ℝ≥0 → ℝ) := fun m ↦
    {f : ℝ≥0 → ℝ | hasRationalC1QuotientsOn (1 / ((m : ℝ) + 1)) ((m : ℝ) + 2)
      (fun t ↦ f (Real.toNNReal t))}
  let E₂ : ℕ → Set (ℝ≥0 → ℝ) := fun m ↦
    {f : ℝ≥0 → ℝ | hasRationalC2QuotientsOn (1 / ((m : ℝ) + 1)) ((m : ℝ) + 2)
      (fun t ↦ f (Real.toNNReal t))}
  have hE₁_meas (m : ℕ) : MeasurableSet (E₁ m) :=
    measurableSet_setOf_hasRationalC1QuotientsOn _ _
  have hE₂_meas (m : ℕ) : MeasurableSet (E₂ m) :=
    measurableSet_setOf_hasRationalC2QuotientsOn _ _
  have hY_E₁ (m : ℕ) : ∀ᵐ ω ∂Q, (fun t ↦ Y t ω) ∈ E₁ m := by
    filter_upwards [hY_c2] with ω hω
    refine hasRationalC1QuotientsOn_of_contDiffOn ((hω.of_le (by norm_num)).mono fun t ht ↦ ?_)
    exact lt_of_lt_of_le (by positivity) ht.1
  have hY_E₂ (m : ℕ) : ∀ᵐ ω ∂Q, (fun t ↦ Y t ω) ∈ E₂ m := by
    filter_upwards [hY_c2] with ω hω
    refine hasRationalC2QuotientsOn_of_contDiffOn (hω.mono fun t ht ↦ ?_)
    exact lt_of_lt_of_le (by positivity) ht.1
  have hX_E₁ (m : ℕ) : ∀ᵐ ω ∂P, (fun t ↦ X t ω) ∈ E₁ m := by
    have hQ0 : Q.map (fun ω t ↦ Y t ω) (E₁ m)ᶜ = 0 := by
      rw [Measure.map_apply_of_aemeasurable hY_path (hE₁_meas m).compl]
      exact ae_iff.mp (hY_E₁ m)
    have hP0 : P.map (fun ω t ↦ X t ω) (E₁ m)ᶜ = 0 := by rwa [hmap]
    rw [Measure.map_apply_of_aemeasurable hX_path (hE₁_meas m).compl] at hP0
    exact ae_iff.mpr hP0
  have hX_E₂ (m : ℕ) : ∀ᵐ ω ∂P, (fun t ↦ X t ω) ∈ E₂ m := by
    have hQ0 : Q.map (fun ω t ↦ Y t ω) (E₂ m)ᶜ = 0 := by
      rw [Measure.map_apply_of_aemeasurable hY_path (hE₂_meas m).compl]
      exact ae_iff.mp (hY_E₂ m)
    have hP0 : P.map (fun ω t ↦ X t ω) (E₂ m)ᶜ = 0 := by rwa [hmap]
    rw [Measure.map_apply_of_aemeasurable hX_path (hE₂_meas m).compl] at hP0
    exact ae_iff.mpr hP0
  filter_upwards [hX_cont, ae_all_iff.mpr hX_E₁, ae_all_iff.mpr hX_E₂] with ω hω_cont hω_E₁ hω_E₂
  refine contDiffOn_Ioi_of_forall_nat fun m ↦ ?_
  have hcont_m : ContinuousOn (fun t : ℝ ↦ X (Real.toNNReal t) ω)
      (Ioo (1 / ((m : ℝ) + 1)) ((m : ℝ) + 2)) :=
    (hω_cont.comp continuous_real_toNNReal).continuousOn
  exact contDiffOn_two_of_hasRationalC2QuotientsOn hcont_m (hω_E₁ m) (hω_E₂ m)

end LawTransfer

end ProbabilityTheory


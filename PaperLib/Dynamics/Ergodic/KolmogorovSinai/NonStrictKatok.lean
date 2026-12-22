/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.KatokCoverEntropy

/-!
# Non-Strict Katok Covering Entropy and Kolmogorov–Sinai Bridge

This module develops the non-strict (`1 - δ ≤ μ(...)`) variant of Katok's open Bowen-ball
covering cardinality `MeasureTheory.katokNonStrictBallMincard` and upper scale entropy
`MeasureTheory.katokNonStrictUpperScaleEntropy`, proves their monotonicity, boundary vanishing at
`δ ≥ 1`, and sharp comparison inequalities against the strict-threshold Katok quantities
`MeasureTheory.katokBallMincard` and `MeasureTheory.katokUpperScaleEntropy`, gives a two-point
boundary witness separating the strict and non-strict covering numbers at exact measure-threshold
equality, and deduces Katok's entropy formula for `katokNonStrictUpperScaleEntropy`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `MeasureTheory.katokNonStrictBallMincard`: minimum cardinality in `ℕ∞` of a finite set of
  centers whose open `(n, ε)`-Bowen balls cover a set of `μ`-measure at least `1 - δ`.
- `MeasureTheory.katokNonStrictUpperScaleEntropy`: non-strict Katok upper scale entropy
  $\overline{h}_\mu^{\le}(f, \varepsilon, \delta)$ in `ℝ≥0∞`.

## Main results

- `MeasureTheory.katokNonStrictBallMincard_le_card`,
  `MeasureTheory.katokNonStrictBallMincard_mono_time`,
  `MeasureTheory.katokNonStrictBallMincard_anti_radius`,
  `MeasureTheory.katokNonStrictBallMincard_anti_delta`,
  `MeasureTheory.katokNonStrictUpperScaleEntropy_anti_radius`,
  `MeasureTheory.katokNonStrictUpperScaleEntropy_anti_delta`,
  `MeasureTheory.katokNonStrictBallMincard_eq_zero_of_one_le`,
  `MeasureTheory.katokNonStrictBallMincard_one`,
  `MeasureTheory.katokNonStrictUpperScaleEntropy_eq_zero_of_one_le`,
  `MeasureTheory.katokNonStrictBallMincard_le_metricSpanMincard`,
  `MeasureTheory.katokNonStrictUpperScaleEntropy_le_scaleEntropySpan`:
  basic monotonicity, `δ ≥ 1` vanishing, and spanning bounds.
- `MeasureTheory.katokNonStrictBallMincard_le_katokBallMincard`,
  `MeasureTheory.katokBallMincard_le_katokNonStrictBallMincard_of_lt`,
  `MeasureTheory.katokNonStrictUpperScaleEntropy_le_katokUpperScaleEntropy`,
  `MeasureTheory.katokUpperScaleEntropy_le_katokNonStrictUpperScaleEntropy_of_lt`,
  `MeasureTheory.katokNonStrictUpperScaleEntropy_le_kolmogorovSinaiEntropy`,
  `MeasureTheory.exists_katokNonStrictBallMincard_lt_katokBallMincard`:
  comparison with strict Katok covering numbers and scale entropies, upper bound by
  `kolmogorovSinaiEntropy`, and two-point boundary separation at `δ = 1 / 2`.
- `MeasureTheory.tendsto_katokNonStrictUpperScaleEntropy_eq_kolmogorovSinaiEntropy`:
  Katok's entropy formula $\lim_{\varepsilon \to 0^+} \overline{h}_\mu^{\le}(f, \varepsilon, \delta)
  = h_\mu(f)$ for ergodic systems on compact metric Borel probability spaces when `0 < δ < 1`.

## References

* A. Katok, *Lyapunov exponents, entropy and periodic orbits for diffeomorphisms* (1980),
  Publications Mathématiques de l'IHÉS 51, 137-173, Theorem I.1, doi:10.1007/bf02684777.
* P. Walters, *An Introduction to Ergodic Theory* (1982), Graduate Texts in Mathematics 79, Chapters
  4 and 7, ISBN 0-387-90599-5.
* C. A. Morales, *A measure-theoretic expansion exponent*, arXiv:2504.16456 (2025) (source
  licensed under CC BY 4.0).

## Tags

ergodic theory, Kolmogorov-Sinai entropy, Katok entropy formula, Bowen ball, covering entropy
-/

public section

open Dynamics ExpGrowth Filter
open scoped ENNReal MeasureTheory Topology

namespace MeasureTheory

/-! ### 1. Non-strict Katok covering cardinality and upper scale entropy -/

section Defs

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Minimum cardinality in `ℕ∞` of a finite set of centers `S : Finset X` whose open `(n, ε)`-Bowen
balls cover a set of `μ`-measure at least `1 - δ`. -/
@[expose] noncomputable def katokNonStrictBallMincard (μ : Measure X) (f : X → X) (n : ℕ) (ε : ℝ)
    (δ : ℝ≥0∞) : ℕ∞ :=
  ⨅ (S : Finset X) (_ : 1 - δ ≤ μ (⋃ x ∈ S, bowenBall f n x ε)), (S.card : ℕ∞)

/-- Definitional unfolding of `MeasureTheory.katokNonStrictBallMincard`. -/
lemma katokNonStrictBallMincard_def (μ : Measure X) (f : X → X) (n : ℕ) (ε : ℝ)
    (δ : ℝ≥0∞) :
    katokNonStrictBallMincard μ f n ε δ =
      ⨅ (S : Finset X) (_ : 1 - δ ≤ μ (⋃ x ∈ S, bowenBall f n x ε)), (S.card : ℕ∞) := rfl

/-- Non-strict Katok upper scale entropy
$\limsup_{n \to \infty} \frac{1}{n} \log N_\mu^{\delta, \le}(n, \varepsilon)$ in `ℝ≥0∞`. -/
@[expose] noncomputable def katokNonStrictUpperScaleEntropy (μ : Measure X) (f : X → X) (ε : ℝ)
    (δ : ℝ≥0∞) : ℝ≥0∞ :=
  (expGrowthSup fun n ↦ (katokNonStrictBallMincard μ f n ε δ : ℝ≥0∞)).toENNReal

/-- Definitional unfolding of `MeasureTheory.katokNonStrictUpperScaleEntropy`. -/
lemma katokNonStrictUpperScaleEntropy_def (μ : Measure X) (f : X → X) (ε : ℝ) (δ : ℝ≥0∞) :
    katokNonStrictUpperScaleEntropy μ f ε δ =
      (expGrowthSup fun n ↦ (katokNonStrictBallMincard μ f n ε δ : ℝ≥0∞)).toENNReal := rfl

end Defs

/-! ### 2. Basic monotonicity, boundary vanishing, and spanning bounds -/

section BasicProperties

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Any finite cover of `μ`-measure at least `1 - δ` by `(n, ε)`-Bowen balls witnesses the upper
bound `katokNonStrictBallMincard μ f n ε δ ≤ S.card`. -/
lemma katokNonStrictBallMincard_le_card {μ : Measure X} {f : X → X} {n : ℕ} {ε : ℝ}
    {δ : ℝ≥0∞} {S : Finset X} (hcov : 1 - δ ≤ μ (⋃ x ∈ S, bowenBall f n x ε)) :
    katokNonStrictBallMincard μ f n ε δ ≤ S.card :=
  iInf₂_le S hcov

/-- `katokNonStrictBallMincard` is monotone in horizon `n`. -/
theorem katokNonStrictBallMincard_mono_time (μ : Measure X) (f : X → X) {m n : ℕ} (hmn : m ≤ n)
    (ε : ℝ) (δ : ℝ≥0∞) :
    katokNonStrictBallMincard μ f m ε δ ≤ katokNonStrictBallMincard μ f n ε δ := by
  refine le_iInf₂ fun _ hcov ↦ katokNonStrictBallMincard_le_card (hcov.trans (measure_mono ?_))
  exact Set.iUnion₂_mono fun _ _ _ hy k hk ↦ hy k (lt_of_lt_of_le hk hmn)

/-- `katokNonStrictBallMincard` is antitone in radius `ε`. -/
theorem katokNonStrictBallMincard_anti_radius (μ : Measure X) (f : X → X) (n : ℕ) {ε₁ ε₂ : ℝ}
    (hε : ε₁ ≤ ε₂) (δ : ℝ≥0∞) :
    katokNonStrictBallMincard μ f n ε₂ δ ≤ katokNonStrictBallMincard μ f n ε₁ δ := by
  refine le_iInf₂ fun _ hcov ↦ katokNonStrictBallMincard_le_card (hcov.trans (measure_mono ?_))
  exact Set.iUnion₂_mono fun _ _ _ hy k hk ↦ lt_of_lt_of_le (hy k hk) hε

/-- `katokNonStrictBallMincard` is antitone in tolerance `δ`. -/
theorem katokNonStrictBallMincard_anti_delta (μ : Measure X) (f : X → X) (n : ℕ) (ε : ℝ)
    {δ₁ δ₂ : ℝ≥0∞} (hδ : δ₁ ≤ δ₂) :
    katokNonStrictBallMincard μ f n ε δ₂ ≤ katokNonStrictBallMincard μ f n ε δ₁ :=
  le_iInf₂ fun _ hcov ↦ katokNonStrictBallMincard_le_card ((tsub_le_tsub_left hδ 1).trans hcov)

/-- `katokNonStrictUpperScaleEntropy` is antitone in radius `ε`. -/
theorem katokNonStrictUpperScaleEntropy_anti_radius (μ : Measure X) (f : X → X) {ε₁ ε₂ : ℝ}
    (hε : ε₁ ≤ ε₂) (δ : ℝ≥0∞) :
    katokNonStrictUpperScaleEntropy μ f ε₂ δ ≤ katokNonStrictUpperScaleEntropy μ f ε₁ δ :=
  EReal.toENNReal_le_toENNReal <| expGrowthSup_monotone fun n ↦
    ENat.toENNReal_mono (katokNonStrictBallMincard_anti_radius μ f n hε δ)

/-- `katokNonStrictUpperScaleEntropy` is antitone in tolerance `δ`. -/
theorem katokNonStrictUpperScaleEntropy_anti_delta (μ : Measure X) (f : X → X) (ε : ℝ)
    {δ₁ δ₂ : ℝ≥0∞} (hδ : δ₁ ≤ δ₂) :
    katokNonStrictUpperScaleEntropy μ f ε δ₂ ≤ katokNonStrictUpperScaleEntropy μ f ε δ₁ :=
  EReal.toENNReal_le_toENNReal <| expGrowthSup_monotone fun n ↦
    ENat.toENNReal_mono (katokNonStrictBallMincard_anti_delta μ f n ε hδ)

/-- Whenever `1 ≤ δ`, `1 - δ = 0`, so the empty center finset witnesses
`katokNonStrictBallMincard μ f n ε δ = 0`. -/
theorem katokNonStrictBallMincard_eq_zero_of_one_le (μ : Measure X) (f : X → X) (n : ℕ)
    (ε : ℝ) {δ : ℝ≥0∞} (hδ : 1 ≤ δ) :
    katokNonStrictBallMincard μ f n ε δ = 0 :=
  nonpos_iff_eq_zero.mp <|
    (katokNonStrictBallMincard_le_card (S := ∅)
      (by rw [tsub_eq_zero_of_le hδ]; exact zero_le)).trans (by simp)

/-- At `δ = 1`, `katokNonStrictBallMincard μ f n ε 1 = 0`. -/
@[simp]
theorem katokNonStrictBallMincard_one (μ : Measure X) (f : X → X) (n : ℕ) (ε : ℝ) :
    katokNonStrictBallMincard μ f n ε 1 = 0 :=
  katokNonStrictBallMincard_eq_zero_of_one_le μ f n ε le_rfl

/-- Whenever `1 ≤ δ`, `katokNonStrictUpperScaleEntropy μ f ε δ = 0`. -/
theorem katokNonStrictUpperScaleEntropy_eq_zero_of_one_le (μ : Measure X) (f : X → X) (ε : ℝ)
    {δ : ℝ≥0∞} (hδ : 1 ≤ δ) :
    katokNonStrictUpperScaleEntropy μ f ε δ = 0 := by
  have h0 : (fun n : ℕ ↦ (katokNonStrictBallMincard μ f n ε δ : ℝ≥0∞)) = 0 := by
    ext n
    simp [katokNonStrictBallMincard_eq_zero_of_one_le μ f n ε hδ]
  rw [katokNonStrictUpperScaleEntropy_def, h0, expGrowthSup_zero]
  simp

/-- For any probability measure `μ` and any tolerance `δ : ℝ≥0∞`, `katokNonStrictBallMincard` is
bounded above by the full-space Bowen spanning cardinality `metricSpanMincard f Set.univ n ε`. -/
theorem katokNonStrictBallMincard_le_metricSpanMincard (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → X) (n : ℕ) (ε : ℝ) (δ : ℝ≥0∞) :
    katokNonStrictBallMincard μ f n ε δ ≤ metricSpanMincard f Set.univ n ε := by
  refine le_iInf₂ fun S hS ↦ katokNonStrictBallMincard_le_card ?_
  have huniv : (⋃ x ∈ S, bowenBall f n x ε) = Set.univ := by
    refine Set.eq_univ_of_forall fun y ↦ ?_
    obtain ⟨x, hxS, hyx⟩ := hS y (Set.mem_univ y)
    exact Set.mem_iUnion₂.mpr ⟨x, hxS, hyx⟩
  rw [huniv, measure_univ]
  exact tsub_le_self

/-- For any probability measure `μ` and any tolerance `δ : ℝ≥0∞`,
`katokNonStrictUpperScaleEntropy μ f ε δ ≤ scaleEntropySpan f Set.univ ε`. -/
theorem katokNonStrictUpperScaleEntropy_le_scaleEntropySpan (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → X) (ε : ℝ) (δ : ℝ≥0∞) :
    katokNonStrictUpperScaleEntropy μ f ε δ ≤ scaleEntropySpan f Set.univ ε :=
  EReal.toENNReal_le_toENNReal <| expGrowthSup_monotone fun n ↦
    ENat.toENNReal_mono (katokNonStrictBallMincard_le_metricSpanMincard μ f n ε δ)

end BasicProperties

/-! ### 3. Comparison with strict Katok covering numbers and boundary separation -/

section StrictComparison

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The non-strict Katok covering cardinality is bounded above by the strict-threshold
cardinality `katokBallMincard`. -/
theorem katokNonStrictBallMincard_le_katokBallMincard (μ : Measure X) (f : X → X) (n : ℕ)
    (ε : ℝ) (δ : ℝ≥0∞) :
    katokNonStrictBallMincard μ f n ε δ ≤ katokBallMincard μ f n ε δ :=
  le_iInf₂ fun _ hcov ↦ katokNonStrictBallMincard_le_card hcov.le

/-- Whenever `δ < δ'` and `δ < 1`, the strict Katok covering cardinality at `δ'` is bounded above
by the non-strict covering cardinality at `δ`. -/
theorem katokBallMincard_le_katokNonStrictBallMincard_of_lt (μ : Measure X) (f : X → X) (n : ℕ)
    (ε : ℝ) {δ δ' : ℝ≥0∞} (hδ : δ < δ') (hδ1 : δ < 1) :
    katokBallMincard μ f n ε δ' ≤ katokNonStrictBallMincard μ f n ε δ := by
  refine le_iInf₂ fun _ hcov ↦ katokBallMincard_le_card ?_
  have hlt : 1 - δ' < 1 - δ := by
    rcases le_or_gt 1 δ' with h1 | h1
    · rw [tsub_eq_zero_of_le h1]; exact tsub_pos_of_lt hδ1
    · exact ENNReal.sub_lt_of_lt_add h1.le <| by
        calc (1 : ℝ≥0∞) = (1 - δ) + δ := (tsub_add_cancel_of_le hδ1.le).symm
          _ < (1 - δ) + δ' :=
              ENNReal.add_lt_add_left (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) hδ
  exact lt_of_lt_of_le hlt hcov

/-- The non-strict Katok upper scale entropy is bounded above by the strict upper scale entropy
`katokUpperScaleEntropy`. -/
theorem katokNonStrictUpperScaleEntropy_le_katokUpperScaleEntropy (μ : Measure X) (f : X → X)
    (ε : ℝ) (δ : ℝ≥0∞) :
    katokNonStrictUpperScaleEntropy μ f ε δ ≤ katokUpperScaleEntropy μ f ε δ :=
  EReal.toENNReal_le_toENNReal <| expGrowthSup_monotone fun n ↦
    ENat.toENNReal_mono (katokNonStrictBallMincard_le_katokBallMincard μ f n ε δ)

/-- Whenever `δ < δ'` and `δ < 1`, the strict Katok upper scale entropy at `δ'` is bounded above
by the non-strict upper scale entropy at `δ`. -/
theorem katokUpperScaleEntropy_le_katokNonStrictUpperScaleEntropy_of_lt (μ : Measure X) (f : X → X)
    (ε : ℝ) {δ δ' : ℝ≥0∞} (hδ : δ < δ') (hδ1 : δ < 1) :
    katokUpperScaleEntropy μ f ε δ' ≤ katokNonStrictUpperScaleEntropy μ f ε δ :=
  EReal.toENNReal_le_toENNReal <| expGrowthSup_monotone fun n ↦
    ENat.toENNReal_mono (katokBallMincard_le_katokNonStrictBallMincard_of_lt μ f n ε hδ hδ1)

/-- On a compact pseudometric space with its Borel `σ`-algebra, for any ergodic probability system
`(f, μ)`, any `ε > 0`, and any `δ > 0`,
`katokNonStrictUpperScaleEntropy μ f ε δ ≤ kolmogorovSinaiEntropy f μ`. -/
theorem katokNonStrictUpperScaleEntropy_le_kolmogorovSinaiEntropy [CompactSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hErg : Ergodic f μ)
    {ε : ℝ} (hε : 0 < ε) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    katokNonStrictUpperScaleEntropy μ f ε δ ≤ kolmogorovSinaiEntropy f μ :=
  (katokNonStrictUpperScaleEntropy_le_katokUpperScaleEntropy μ f ε δ).trans
    (katokUpperScaleEntropy_le_kolmogorovSinaiEntropy hErg hε hδ)

end StrictComparison

section BoundaryWitness

private def twoPtSet : Set ℝ := {(0 : ℝ), 1}

private noncomputable def twoPtUniform : Measure twoPtSet :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac ⟨0, Or.inl rfl⟩ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac ⟨1, Or.inr rfl⟩

private lemma twoPtSet_finite : twoPtSet.Finite := (Set.finite_singleton _).insert _

private lemma twoPtUniform_prob : IsProbabilityMeasure twoPtUniform := ⟨by
  simp only [twoPtUniform, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩

private lemma twoPtUniform_singleton (a : twoPtSet) : twoPtUniform {a} = (2 : ℝ≥0∞)⁻¹ := by
  have hx01 : (⟨0, Or.inl rfl⟩ : twoPtSet) ≠ ⟨1, Or.inr rfl⟩ := fun h ↦ by
    have := congrArg Subtype.val h
    norm_num at this
  rcases a.property with ha | ha
  · have ha0 : a = ⟨0, Or.inl rfl⟩ := Subtype.ext ha
    subst ha0
    simp [twoPtUniform, Measure.dirac_apply' _ (measurableSet_singleton _), hx01.symm]
  · have ha1 : a = ⟨1, Or.inr rfl⟩ := Subtype.ext (Set.mem_singleton_iff.mp ha)
    subst ha1
    simp [twoPtUniform, Measure.dirac_apply' _ (measurableSet_singleton _), hx01]

/-- Sharpness witness separating non-strict and strict Katok ball covering cardinalities at
exact measure-threshold equality (`δ = 1 / 2`): on `{0, 1} ⊆ ℝ` with the uniform probability
measure and `f = id`, at `n = 1` and `ε = 1 / 2`, a single open ball has measure `1 / 2 ≥ 1 - δ`,
so `katokNonStrictBallMincard = 1 < 2 = katokBallMincard`. -/
theorem exists_katokNonStrictBallMincard_lt_katokBallMincard :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ) (f : X → X)
      (n : ℕ) (ε : ℝ) (δ : ℝ≥0∞),
      0 < ε ∧ 0 < δ ∧ δ < 1 ∧
        katokNonStrictBallMincard μ f n ε δ < katokBallMincard μ f n ε δ := by
  have hδ0 : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.mpr (by norm_num)
  have hδ1 : (2 : ℝ≥0∞)⁻¹ < 1 := by rw [ENNReal.inv_lt_one]; norm_num
  have h1sub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.sub_eq_of_eq_add (by norm_num)]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  let x0 : twoPtSet := ⟨0, Or.inl rfl⟩
  have : Nonempty twoPtSet := ⟨x0⟩
  refine ⟨twoPtSet, inferInstance, isCompact_iff_compactSpace.mp twoPtSet_finite.isCompact,
    inferInstance, inferInstance, twoPtUniform, twoPtUniform_prob, id, 1, 1 / 2, (2 : ℝ≥0∞)⁻¹,
    by norm_num, hδ0, hδ1, ?_⟩
  have hnonstrict_le : katokNonStrictBallMincard twoPtUniform id 1 (1 / 2) (2 : ℝ≥0∞)⁻¹ ≤ 1 := by
    refine (katokNonStrictBallMincard_le_card (S := {x0}) ?_).trans (by simp)
    have hx0_sub : ({x0} : Set twoPtSet) ⊆ ⋃ x ∈ ({x0} : Finset twoPtSet),
        bowenBall id 1 x (1 / 2) := by
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact Set.mem_iUnion₂.mpr ⟨x0, Finset.mem_singleton_self x0,
        fun _ _ ↦ by rw [dist_self]; norm_num⟩
    rw [h1sub, ← twoPtUniform_singleton x0]
    exact measure_mono hx0_sub
  have hstrict_ge : (2 : ℕ∞) ≤ katokBallMincard twoPtUniform id 1 (1 / 2) (2 : ℝ≥0∞)⁻¹ := by
    refine le_iInf₂ fun S hcov ↦ ?_
    have hcard : 2 ≤ S.card := by
      by_contra hlt
      obtain ⟨a, ha⟩ := Finset.card_le_one_iff_subset_singleton.mp (by omega : S.card ≤ 1)
      have hsub : (⋃ x ∈ S, bowenBall id 1 x (1 / 2)) ⊆ {a} := by
        intro y hy
        obtain ⟨x, hxS, hyx⟩ := Set.mem_iUnion₂.mp hy
        have hxa : x = a := Finset.mem_singleton.mp (ha hxS)
        subst hxa
        have hd : dist y x < 1 / 2 := by
          simpa only [Function.iterate_zero, id_eq] using
            (mem_bowenBall_iff.mp hyx) 0 Nat.zero_lt_one
        rw [Subtype.dist_eq, Real.dist_eq] at hd
        refine Set.mem_singleton_iff.mpr (Subtype.ext ?_)
        rcases y.property with hy' | hy' <;> rcases x.property with hx' | hx'
        · rw [hy', hx']
        · rw [hy', Set.mem_singleton_iff.mp hx'] at hd; norm_num at hd
        · rw [Set.mem_singleton_iff.mp hy', hx'] at hd; norm_num at hd
        · rw [Set.mem_singleton_iff.mp hy', Set.mem_singleton_iff.mp hx']
      have hle_half : twoPtUniform (⋃ x ∈ S, bowenBall id 1 x (1 / 2)) ≤ (2 : ℝ≥0∞)⁻¹ :=
        (measure_mono hsub).trans_eq (twoPtUniform_singleton a)
      rw [h1sub] at hcov
      exact not_lt_of_ge hle_half hcov
    exact Nat.cast_le.mpr hcard
  exact lt_of_le_of_lt hnonstrict_le (lt_of_lt_of_le (by norm_num : (1 : ℕ∞) < 2) hstrict_ge)

end BoundaryWitness

/-! ### 4. Katok's entropy formula for non-strict upper scale entropy -/

section KatokNonStrictFormula

/-- **Katok's Entropy Formula (non-strict upper scale entropy)**: on a compact metric space with its
Borel `σ`-algebra, for any ergodic probability system `(f, μ)` and any `0 < δ < 1`,
$\lim_{\varepsilon \to 0^+} \overline{h}_\mu^{\le}(f, \varepsilon, \delta) = h_\mu(f)$ in
`ℝ≥0∞`. -/
theorem tendsto_katokNonStrictUpperScaleEntropy_eq_kolmogorovSinaiEntropy
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {f : Y → Y} (hErg : Ergodic f μ)
    {δ : ℝ≥0∞} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (fun ε : ℝ ↦ katokNonStrictUpperScaleEntropy μ f ε δ) (𝓝[>] 0)
      (𝓝 (kolmogorovSinaiEntropy f μ)) := by
  let δ' : ℝ≥0∞ := (δ + 1) / 2
  have hδ_lt_δ' : δ < δ' := by
    rw [ENNReal.lt_div_iff_mul_lt (by norm_num) (by norm_num), mul_two]
    exact ENNReal.add_lt_add_left (ne_top_of_lt hδ1) hδ1
  have hδ'_lt1 : δ' < 1 := by
    rw [ENNReal.div_lt_iff (by norm_num) (by norm_num), one_mul,
      show (2 : ℝ≥0∞) = 1 + 1 by norm_num]
    exact ENNReal.add_lt_add_right ENNReal.one_ne_top hδ1
  have hδ'_pos : 0 < δ' := hδ0.trans hδ_lt_δ'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_katokUpperScaleEntropy_eq_kolmogorovSinaiEntropy hErg hδ'_pos hδ'_lt1)
    (tendsto_katokUpperScaleEntropy_eq_kolmogorovSinaiEntropy hErg hδ0 hδ1)
    (fun ε ↦ katokUpperScaleEntropy_le_katokNonStrictUpperScaleEntropy_of_lt μ f ε hδ_lt_δ' hδ1)
    (fun ε ↦ katokNonStrictUpperScaleEntropy_le_katokUpperScaleEntropy μ f ε δ)

end KatokNonStrictFormula

end MeasureTheory

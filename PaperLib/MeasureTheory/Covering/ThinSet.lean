module

public import PaperLib.Analysis.MetricMeasure.DoublingMeasure
public import PaperLib.MeasureTheory.Covering.DoublingMetricMeasure
public import PaperLib.Topology.MetricSpace.UniformPorosity
public import PaperLib.Topology.UniformSpace.ExtendedRealCompression

import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Thin and Fat Sets for Doubling Measures, Offset-Ball Vitali Nullity, and Porosity

This module develops the measure-theoretic and geometric theory of thin and fat subsets for
globally doubling metric measures (`MeasureTheory.IsThinForDoublingMeasures` and
`MeasureTheory.IsFatForDoublingMeasures`) on pseudometric spaces, establishes the offset-ball
Vitali nullity theorem for arbitrary locally finite globally doubling measures, and deduces
universal doubling-measure nullity and thinness for uniformly porous sets, proper linear subspaces,
and Euclidean graphs of Lipschitz functions.

We organize the development into five components:
1. **Doubling measure bridges and half-radius scaling**: bridging globally closed-ball doubling
   metric measures (`MeasureTheory.IsDoublingMetricMeasureWith` and
   `MeasureTheory.IsDoublingMetricMeasure`) to general globally doubling measures
   (`MeasureTheory.IsDoublingMeasureWith` and `MeasureTheory.IsDoublingMeasure`), together with the
   symmetric half-radius characterizations `isDoublingMetricMeasureWith_iff_closedBall_half` and
   `isDoublingMetricMeasure_iff_closedBall_half`.
2. **Thin and fat sets for doubling measures**: defining `IsThinForDoublingMeasures` ($\mu(E) = 0$
   for every globally doubling metric measure $\mu$) and `IsFatForDoublingMeasures` ($\mu(E) > 0$
   for every globally doubling metric measure $\mu$), and proving their $\sigma$-ideal and
   upward-filter calculus (empty-set thinness, monotonicity, finite and countable union stability,
   thin-set removal from fat sets, fatness of nonempty open sets and sets with nonempty interior,
   and mutual exclusion when a globally doubling metric measure exists).
3. **Offset-ball Vitali nullity theorem**: proving `measure_eq_zero_of_isClosed_of_offset_balls` and
   `measure_eq_zero_of_isClosed_of_offset_balls_thickening` on second-countable opens-measurable
   pseudometric spaces for any locally finite globally doubling measure $\mu$, and deducing
   `isThinForDoublingMeasures_of_isClosed_of_offset_balls` and
   `isThinForDoublingMeasures_of_isClosed_of_offset_balls_thickening` with no *a priori*
   separability assumptions via `IsDoublingMetricMeasure.toSecondCountableTopology`.
4. **Uniform porosity and Euclidean Lipschitz graphs**: proving that uniformly porous sets satisfy
   `Metric.IsUniformlyPorous.measure_eq_zero_of_isDoublingMeasure` and
   `Metric.IsUniformlyPorous.isThinForDoublingMeasures`, that proper linear subspaces of
   finite-dimensional real inner product spaces are thin for doubling measures, and that the
   Euclidean graph `Set.range (fun x ↦ EuclideanSpace.snocHomeomorph d (x, f x))` of any
   $K$-Lipschitz map $f : \mathbb{R}^d \to \mathbb{R}$ is closed, uniformly porous, null for every
   locally finite doubling Borel measure, and thin for doubling measures.
5. **Concrete benchmark witnesses**: establishing thinness of finite subsets, singletons, and
   $\mathbb{Q} \subseteq \mathbb{R}$ (contrasting with `not_isUniformlyPorous_range_rat`), fatness
   and non-thinness of $(0, 1)$ and $[0, 1]$ in $\mathbb{R}$, and thinness of Euclidean norm cones
   versus fatness of unit balls in $\mathbb{R}^{d+1}$.

## Main declarations

- `MeasureTheory.IsDoublingMetricMeasureWith.isDoublingMeasureWith`,
  `MeasureTheory.IsDoublingMetricMeasure.toIsDoublingMeasure`,
  `MeasureTheory.isDoublingMetricMeasureWith_iff_closedBall_half`,
  `MeasureTheory.isDoublingMetricMeasure_iff_closedBall_half`.
- `MeasureTheory.IsThinForDoublingMeasures`, `MeasureTheory.isThinForDoublingMeasures_def`,
  `MeasureTheory.isThinForDoublingMeasures_iff`, `MeasureTheory.isThinForDoublingMeasures_empty`,
  `MeasureTheory.IsThinForDoublingMeasures.mono`, `MeasureTheory.IsThinForDoublingMeasures.union`,
  `MeasureTheory.isThinForDoublingMeasures_union`, `MeasureTheory.IsThinForDoublingMeasures.iUnion`,
  `Set.Countable.isThinForDoublingMeasures_biUnion`.
- `MeasureTheory.IsFatForDoublingMeasures`, `MeasureTheory.isFatForDoublingMeasures_def`,
  `MeasureTheory.isFatForDoublingMeasures_iff`, `MeasureTheory.IsFatForDoublingMeasures.mono`,
  `MeasureTheory.IsFatForDoublingMeasures.diff_of_isThinForDoublingMeasures`,
  `MeasureTheory.isFatForDoublingMeasures_of_isOpen_nonempty`,
  `MeasureTheory.isFatForDoublingMeasures_of_interior_nonempty`,
  `MeasureTheory.isFatForDoublingMeasures_univ`,
  `MeasureTheory.IsFatForDoublingMeasures.not_isThinForDoublingMeasures`,
  `MeasureTheory.not_isThinForDoublingMeasures_univ`.
- `MeasureTheory.IsDoublingMeasureWith.measure_ball_two_pow_mul_le`,
  `MeasureTheory.measure_eq_zero_of_isClosed_of_offset_balls`,
  `MeasureTheory.measure_eq_zero_of_isClosed_of_offset_balls_thickening`,
  `MeasureTheory.isThinForDoublingMeasures_of_isClosed_of_offset_balls`,
  `MeasureTheory.isThinForDoublingMeasures_of_isClosed_of_offset_balls_thickening`.
- `Metric.IsUniformlyPorous.measure_eq_zero_of_isDoublingMeasure`,
  `Metric.IsUniformlyPorous.isThinForDoublingMeasures`,
  `Submodule.isThinForDoublingMeasures_of_lt_top`,
  `LipschitzWith.isClosed_euclideanGraph`,
  `LipschitzWith.isUniformlyPorous_euclideanGraph`,
  `LipschitzWith.measure_euclideanGraph_eq_zero_of_isDoublingMeasure`,
  `LipschitzWith.volume_euclideanGraph_eq_zero`,
  `LipschitzWith.isThinForDoublingMeasures_euclideanGraph`.
- `Set.Finite.isThinForDoublingMeasures`, `MeasureTheory.isThinForDoublingMeasures_singleton`,
  `MeasureTheory.isThinForDoublingMeasures_singleton_real`,
  `MeasureTheory.isThinForDoublingMeasures_range_rat`, `Metric.not_isUniformlyPorous_range_rat`,
  `MeasureTheory.isFatForDoublingMeasures_Ioo_zero_one`,
  `MeasureTheory.isFatForDoublingMeasures_Icc_zero_one`,
  `MeasureTheory.not_isThinForDoublingMeasures_Ioo_zero_one`,
  `MeasureTheory.not_isThinForDoublingMeasures_Icc_zero_one`,
  `MeasureTheory.isThinForDoublingMeasures_euclideanNormCone`,
  `MeasureTheory.isFatForDoublingMeasures_euclideanUnitBall`,
  `MeasureTheory.not_isThinForDoublingMeasures_euclideanUnitBall`.

## References

* Claudio A. DiMarco, *Zygmund graphs are thin for doubling measures*, arXiv:2306.12852 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Doubling Measure Bridges and Half-Radius Characterization -/

section DoublingBridges

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Every globally closed-ball doubling metric measure `μ` with constant `γ` satisfies
`IsDoublingMeasureWith (Real.toNNReal γ) μ`. -/
theorem IsDoublingMetricMeasureWith.isDoublingMeasureWith {γ : ℝ} {μ : Measure X}
    (h : IsDoublingMetricMeasureWith γ μ) :
    IsDoublingMeasureWith (Real.toNNReal γ) μ :=
  isDoublingMeasureWith_iff.mpr fun x {_} hr ↦ h.measure_closedBall_two_mul_le x hr

/-- Every globally doubling metric measure `μ` on a pseudometric space is a globally doubling
measure (`MeasureTheory.IsDoublingMeasure μ`). -/
instance IsDoublingMetricMeasure.toIsDoublingMeasure (μ : Measure X)
    [IsDoublingMetricMeasure μ] : IsDoublingMeasure μ := by
  obtain ⟨_, h⟩ := IsDoublingMetricMeasure.exists_isDoublingMetricMeasureWith (μ := μ)
  exact h.isDoublingMeasureWith.isDoublingMeasure

/-- Symmetric half-radius characterization of `MeasureTheory.IsDoublingMetricMeasureWith`:
`IsDoublingMetricMeasureWith γ μ` holds if and only if `1 ≤ γ` and for every `x : X` and `0 < r`,
`0 < μ (closedBall x r)`, `μ (closedBall x r) ≤ ENNReal.ofReal γ * μ (closedBall x (r / 2))`, and
`μ (closedBall x r) < ∞`. -/
theorem isDoublingMetricMeasureWith_iff_closedBall_half {γ : ℝ} {μ : Measure X} :
    IsDoublingMetricMeasureWith γ μ ↔
      1 ≤ γ ∧ ∀ (x : X) {r : ℝ}, 0 < r →
        0 < μ (Metric.closedBall x r) ∧
        μ (Metric.closedBall x r) ≤ ENNReal.ofReal γ * μ (Metric.closedBall x (r / 2)) ∧
        μ (Metric.closedBall x r) < ∞ := by
  constructor
  · intro h
    refine ⟨h.one_le, fun x {r} hr ↦ ⟨h.measure_closedBall_pos x hr, ?_,
      h.measure_closedBall_lt_top x hr⟩⟩
    have htwo := h.measure_closedBall_two_mul_le x (half_pos hr)
    rwa [mul_div_cancel₀ r two_ne_zero] at htwo
  · rintro ⟨hγ, h⟩
    refine isDoublingMetricMeasureWith_iff.mpr ⟨hγ, fun x {r} hr ↦ ?_⟩
    have h2r : 0 < 2 * r := by positivity
    obtain ⟨hpos2, hle2, -⟩ := h x h2r
    rw [mul_div_cancel_left₀ r two_ne_zero] at hle2
    exact ⟨hpos2, hle2, (h x hr).2.2⟩

/-- Half-radius characterization of `MeasureTheory.IsDoublingMetricMeasure`: `μ` is a globally
doubling metric measure if and only if there exists `C ≥ 1` such that for all `x : X` and `0 < r`,
`0 < μ (closedBall x r)`, `μ (closedBall x r) ≤ ENNReal.ofReal C * μ (closedBall x (r / 2))`, and
`μ (closedBall x r) < ∞`. -/
theorem isDoublingMetricMeasure_iff_closedBall_half {μ : Measure X} :
    IsDoublingMetricMeasure μ ↔
      ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : X) {r : ℝ}, 0 < r →
        0 < μ (Metric.closedBall x r) ∧
        μ (Metric.closedBall x r) ≤ ENNReal.ofReal C * μ (Metric.closedBall x (r / 2)) ∧
        μ (Metric.closedBall x r) < ∞ := by
  rw [isDoublingMetricMeasure_iff]
  exact exists_congr fun _ ↦ isDoublingMetricMeasureWith_iff_closedBall_half

end DoublingBridges

/-! ### 2. Thin and Fat Sets for Globally Doubling Metric Measures -/

section ThinAndFatSets

/-- A subset `E` of a pseudometric measurable space `X` is *thin for doubling measures* if
`μ E = 0` for every globally doubling metric measure `μ` on `X`. -/
def IsThinForDoublingMeasures {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (E : Set X) : Prop :=
  ∀ (μ : Measure X) [IsDoublingMetricMeasure μ], μ E = 0

/-- Definitional unfolding of `MeasureTheory.IsThinForDoublingMeasures`. -/
theorem isThinForDoublingMeasures_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (E : Set X) :
    IsThinForDoublingMeasures E = (∀ (μ : Measure X) [IsDoublingMetricMeasure μ], μ E = 0) :=
  rfl

/-- Unpacking characterization of `MeasureTheory.IsThinForDoublingMeasures`. -/
@[simp, grind =]
theorem isThinForDoublingMeasures_iff {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {E : Set X} :
    IsThinForDoublingMeasures E ↔ ∀ (μ : Measure X) [IsDoublingMetricMeasure μ], μ E = 0 :=
  Iff.rfl

/-- A subset `E` of a pseudometric measurable space `X` is *fat for doubling measures* if
`0 < μ E` for every globally doubling metric measure `μ` on `X`. -/
def IsFatForDoublingMeasures {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (E : Set X) : Prop :=
  ∀ (μ : Measure X) [IsDoublingMetricMeasure μ], 0 < μ E

/-- Definitional unfolding of `MeasureTheory.IsFatForDoublingMeasures`. -/
theorem isFatForDoublingMeasures_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (E : Set X) :
    IsFatForDoublingMeasures E = (∀ (μ : Measure X) [IsDoublingMetricMeasure μ], 0 < μ E) :=
  rfl

/-- Unpacking characterization of `MeasureTheory.IsFatForDoublingMeasures`. -/
@[simp, grind =]
theorem isFatForDoublingMeasures_iff {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {E : Set X} :
    IsFatForDoublingMeasures E ↔ ∀ (μ : Measure X) [IsDoublingMetricMeasure μ], 0 < μ E :=
  Iff.rfl

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Every globally doubling metric measure assigns zero outer measure to a set that is thin for
doubling measures. -/
theorem IsThinForDoublingMeasures.measure_eq_zero {E : Set X} (hE : IsThinForDoublingMeasures E)
    (μ : Measure X) [IsDoublingMetricMeasure μ] : μ E = 0 :=
  hE μ

/-- Every globally doubling metric measure assigns zero real-valued measure `μ.real` to a set that
is thin for doubling measures. -/
theorem IsThinForDoublingMeasures.measureReal_eq_zero {E : Set X}
    (hE : IsThinForDoublingMeasures E) (μ : Measure X) [IsDoublingMetricMeasure μ] :
    μ.real E = 0 := by
  simp [Measure.real, hE.measure_eq_zero μ]

/-- Every globally doubling metric measure assigns strictly positive measure to a set that is fat
for doubling measures. -/
theorem IsFatForDoublingMeasures.measure_pos {E : Set X} (hE : IsFatForDoublingMeasures E)
    (μ : Measure X) [IsDoublingMetricMeasure μ] : 0 < μ E :=
  hE μ

/-- Every globally doubling metric measure assigns nonzero measure to a set that is fat for
doubling measures. -/
theorem IsFatForDoublingMeasures.measure_ne_zero {E : Set X} (hE : IsFatForDoublingMeasures E)
    (μ : Measure X) [IsDoublingMetricMeasure μ] : μ E ≠ 0 :=
  (hE.measure_pos μ).ne'

/-- The empty subset of any pseudometric measurable space is thin for doubling measures. -/
theorem isThinForDoublingMeasures_empty : IsThinForDoublingMeasures (∅ : Set X) :=
  fun _ _ ↦ measure_empty

/-- Downward heredity of `IsThinForDoublingMeasures`: any subset of a thin set is thin. -/
theorem IsThinForDoublingMeasures.mono {E F : Set X} (hF : IsThinForDoublingMeasures F)
    (hEF : E ⊆ F) : IsThinForDoublingMeasures E :=
  fun μ _ ↦ measure_mono_null hEF (hF μ)

/-- Finite union stability of `IsThinForDoublingMeasures`: the union of two thin sets is thin. -/
theorem IsThinForDoublingMeasures.union {E F : Set X} (hE : IsThinForDoublingMeasures E)
    (hF : IsThinForDoublingMeasures F) : IsThinForDoublingMeasures (E ∪ F) :=
  fun μ _ ↦ measure_union_null (hE μ) (hF μ)

/-- A binary union `E ∪ F` is thin for doubling measures if and only if both `E` and `F` are thin
for doubling measures. -/
theorem isThinForDoublingMeasures_union {E F : Set X} :
    IsThinForDoublingMeasures (E ∪ F) ↔
      IsThinForDoublingMeasures E ∧ IsThinForDoublingMeasures F :=
  ⟨fun h ↦ ⟨h.mono subset_union_left, h.mono subset_union_right⟩, fun ⟨hE, hF⟩ ↦ hE.union hF⟩

/-- Countable union stability of `IsThinForDoublingMeasures`: a countable indexed union of thin
sets is thin for doubling measures. -/
theorem IsThinForDoublingMeasures.iUnion {ι : Sort*} [Countable ι] {E : ι → Set X}
    (hE : ∀ i, IsThinForDoublingMeasures (E i)) :
    IsThinForDoublingMeasures (⋃ i, E i) :=
  fun μ _ ↦ measure_iUnion_null fun i ↦ hE i μ

/-- Bounded union over a countable index set `s` preserves `IsThinForDoublingMeasures`. -/
theorem _root_.Set.Countable.isThinForDoublingMeasures_biUnion {ι : Type*} {s : Set ι}
    (hs : s.Countable) {E : ι → Set X} (hE : ∀ i ∈ s, IsThinForDoublingMeasures (E i)) :
    IsThinForDoublingMeasures (⋃ i ∈ s, E i) :=
  fun μ _ ↦ (measure_biUnion_null_iff hs).mpr fun i hi ↦ hE i hi μ

/-- Upward heredity of `IsFatForDoublingMeasures`: any superset of a fat set is fat. -/
theorem IsFatForDoublingMeasures.mono {E F : Set X} (hE : IsFatForDoublingMeasures E)
    (hEF : E ⊆ F) : IsFatForDoublingMeasures F :=
  fun μ _ ↦ (hE μ).trans_le (measure_mono hEF)

/-- Removing a thin set from a fat set preserves fatness for doubling measures. -/
theorem IsFatForDoublingMeasures.diff_of_isThinForDoublingMeasures {E N : Set X}
    (hE : IsFatForDoublingMeasures E) (hN : IsThinForDoublingMeasures N) :
    IsFatForDoublingMeasures (E \ N) := by
  intro μ _
  have hle : μ E ≤ μ (E \ N) + μ N :=
    (measure_mono (Set.subset_sdiff_union E N)).trans (measure_union_le (E \ N) N)
  rw [hN μ, add_zero] at hle
  exact (hE μ).trans_le hle

/-- Every nonempty open subset of a pseudometric measurable space is fat for doubling measures. -/
theorem isFatForDoublingMeasures_of_isOpen_nonempty {U : Set X} (hU : IsOpen U)
    (hne : U.Nonempty) : IsFatForDoublingMeasures U :=
  fun μ _ ↦ hU.measure_pos μ hne

/-- Every subset with nonempty topological interior is fat for doubling measures. -/
theorem isFatForDoublingMeasures_of_interior_nonempty {E : Set X} (hne : (interior E).Nonempty) :
    IsFatForDoublingMeasures E :=
  (isFatForDoublingMeasures_of_isOpen_nonempty isOpen_interior hne).mono interior_subset

/-- On a nonempty pseudometric measurable space, the whole space `Set.univ` is fat for doubling
measures. -/
theorem isFatForDoublingMeasures_univ [Nonempty X] : IsFatForDoublingMeasures (Set.univ : Set X) :=
  isFatForDoublingMeasures_of_isOpen_nonempty isOpen_univ Set.univ_nonempty

/-- Mutual exclusion of fatness and thinness: whenever `X` carries at least one globally doubling
metric measure, no fat set is thin for doubling measures. -/
theorem IsFatForDoublingMeasures.not_isThinForDoublingMeasures {E : Set X}
    (hfat : IsFatForDoublingMeasures E) (hex : ∃ μ : Measure X, IsDoublingMetricMeasure μ) :
    ¬ IsThinForDoublingMeasures E := by
  rintro hthin
  obtain ⟨μ, hμ⟩ := hex
  exact (hfat μ).ne' (hthin μ)

/-- On a nonempty pseudometric measurable space carrying at least one globally doubling metric
measure, `Set.univ` is not thin for doubling measures. -/
theorem not_isThinForDoublingMeasures_univ [Nonempty X]
    (hex : ∃ μ : Measure X, IsDoublingMetricMeasure μ) :
    ¬ IsThinForDoublingMeasures (Set.univ : Set X) :=
  isFatForDoublingMeasures_univ.not_isThinForDoublingMeasures hex

end ThinAndFatSets

/-! ### 3. Offset-Ball Vitali Nullity for Locally Finite Doubling Measures -/

section OffsetBallVitali

/-- Iterated `p`-fold dyadic open-ball doubling bound: if `IsDoublingMeasureWith C μ`, then
`μ (ball x (2 ^ p * r)) ≤ ((C : ℝ≥0∞) ^ 2) ^ p * μ (ball x r)` for every `x : X` and `0 < r`. -/
theorem IsDoublingMeasureWith.measure_ball_two_pow_mul_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {C : ℝ≥0} {μ : Measure X} (h : IsDoublingMeasureWith C μ) (p : ℕ)
    (x : X) {r : ℝ} (hr : 0 < r) :
    μ (Metric.ball x ((2 : ℝ) ^ p * r)) ≤ ((C : ℝ≥0∞) ^ 2) ^ p * μ (Metric.ball x r) := by
  induction p with
  | zero => simp
  | succ p ih =>
    calc μ (Metric.ball x ((2 : ℝ) ^ (p + 1) * r))
      _ = μ (Metric.ball x (2 * ((2 : ℝ) ^ p * r))) := by rw [pow_succ', mul_assoc]
      _ ≤ (C : ℝ≥0∞) ^ 2 * μ (Metric.ball x ((2 : ℝ) ^ p * r)) :=
          h.measure_ball_two_mul_le x (by positivity)
      _ ≤ (C : ℝ≥0∞) ^ 2 * (((C : ℝ≥0∞) ^ 2) ^ p * μ (Metric.ball x r)) :=
          mul_le_mul_right ih _
      _ = ((C : ℝ≥0∞) ^ 2) ^ (p + 1) * μ (Metric.ball x r) := by ring

/-- Bounded-ball localization of the offset-ball Vitali nullity theorem: if `μ` is globally
doubling on a second-countable opens-measurable pseudometric space `X`, `E` is closed and satisfies
the offset-ball hypothesis with constant `K ≥ 0`, and `μ (ball x₀ (2 * R)) < ∞` with `0 < R`, then
`μ (E ∩ ball x₀ R) = 0`. -/
private lemma measure_inter_ball_eq_zero_of_isClosed_of_offset_balls {X : Type*}
    [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsDoublingMeasure μ] {E : Set X} (hE : IsClosed E) {K : ℝ} (hK : 0 ≤ K)
    (hoff : ∀ z₀ ∈ E, ∀ δ > 0, ∃ z : X, ∃ r : ℝ,
      0 < r ∧ r ≤ 1 ∧ Metric.ball z r ⊆ Metric.ball z₀ δ \ E ∧ dist z z₀ ≤ K * r)
    {x₀ : X} {R : ℝ} (hR : 0 < R) (hμ2R : μ (Metric.ball x₀ (2 * R)) < ∞) :
    μ (E ∩ Metric.ball x₀ R) = 0 := by
  classical
  let F : Set X := E ∩ Metric.ball x₀ R
  let δ : ℕ → ℝ := fun k ↦ min R (1 / ((k : ℝ) + 1))
  let U : ℕ → Set X := fun k ↦ Metric.thickening (δ k) F \ E
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ lt_min hR (by positivity)
  have hδ_anti : Antitone δ := fun m n hmn ↦
    min_le_min_left R
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1))
  have hU_meas : ∀ k : ℕ, MeasurableSet (U k) := fun k ↦
    Metric.isOpen_thickening.measurableSet.diff hE.measurableSet
  have hU_anti : Antitone U := fun m n hmn ↦
    sdiff_le_sdiff_right (Metric.thickening_mono (hδ_anti hmn) F)
  have hU0_sub : U 0 ⊆ Metric.ball x₀ (2 * R) := by
    rintro w ⟨hw_th, -⟩
    obtain ⟨y, ⟨-, hy_ball⟩, hwy⟩ := Metric.mem_thickening_iff.mp hw_th
    rw [Metric.mem_ball] at hy_ball ⊢
    have hδ0 : δ 0 ≤ R := min_le_left R _
    linarith [dist_triangle w y x₀]
  have hU0_ne_top : μ (U 0) ≠ ∞ := ((measure_mono hU0_sub).trans_lt hμ2R).ne
  have hU_inter : (⋂ k : ℕ, U k) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_
    have hw_notE : w ∉ E := (Set.mem_iInter.mp hw 0).2
    have hw_memE : w ∈ E := by
      rw [← hE.closure_eq, Metric.mem_closure_iff]
      intro η hη
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hη
      obtain ⟨y, hyF, hwy⟩ := Metric.mem_thickening_iff.mp (Set.mem_iInter.mp hw k).1
      exact ⟨y, hyF.1, lt_trans hwy (lt_of_le_of_lt (min_le_right R _) hk)⟩
    exact hw_notE hw_memE
  have htend : Tendsto (fun k ↦ μ (U k)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (fun k ↦ (hU_meas k).nullMeasurableSet) hU_anti
      ⟨0, hU0_ne_top⟩
    rwa [hU_inter, measure_empty] at ht
  let C : ℝ≥0 := doublingMeasureConstant μ
  have hC : IsDoublingMeasureWith C μ := isDoublingMeasureWith_doublingMeasureConstant μ
  let M : ℝ := K + 1
  have hM1 : 1 ≤ M := by dsimp [M]; linarith
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  obtain ⟨p, hp⟩ := pow_unbounded_of_one_lt (5 * M) one_lt_two
  let D : ℝ≥0 := (C ^ 2) ^ p
  have hD_coe : (D : ℝ≥0∞) = ((C : ℝ≥0∞) ^ 2) ^ p := by simp [D]
  have htendD : Tendsto (fun k ↦ (D : ℝ≥0∞) * μ (U k)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul htend (Or.inr ENNReal.coe_ne_top)
  have hF_le : ∀ k : ℕ, μ F ≤ (D : ℝ≥0∞) * μ (U k) := fun k ↦ by
    have hex : ∀ a : F, ∃ z : X, ∃ r : ℝ,
        0 < r ∧ r ≤ 1 ∧ Metric.ball z r ⊆ Metric.ball (a : X) (δ k) \ E ∧ dist z (a : X) ≤ K * r :=
      fun a ↦ hoff a.val a.property.1 (δ k) (hδ_pos k)
    choose z r hr_pos hr_le hball_sub hdist using hex
    have hrM_le : ∀ a ∈ (Set.univ : Set F), M * r a ≤ M :=
      fun a _ ↦ mul_le_of_le_one_right hM_pos.le (hr_le a)
    obtain ⟨u, -, hu_disjM, hu_cov⟩ :=
      Vitali.exists_disjoint_subfamily_covering_enlargement_ball (Set.univ : Set F) z
        (fun a ↦ M * r a) M hrM_le 5 (by norm_num)
    have hu_disj : u.PairwiseDisjoint (fun b ↦ Metric.ball (z b) (r b)) :=
      hu_disjM.mono fun b ↦ Metric.ball_subset_ball (le_mul_of_one_le_left (hr_pos b).le hM1)
    have hu_count : u.Countable :=
      hu_disj.countable_of_isOpen (fun _ _ ↦ Metric.isOpen_ball)
        (fun b _ ↦ Metric.nonempty_ball.mpr (hr_pos b))
    have hF_cov : F ⊆ ⋃ b ∈ u, Metric.ball (z b) (5 * (M * r b)) := by
      intro x hx
      let a : F := ⟨x, hx⟩
      obtain ⟨b, hbu, hsub_b⟩ := hu_cov a (Set.mem_univ a)
      have ha_mem : x ∈ Metric.ball (z a) (M * r a) := by
        rw [Metric.mem_ball, dist_comm]
        exact (hdist a).trans_lt (mul_lt_mul_of_pos_right (by dsimp [M]; linarith) (hr_pos a))
      exact Set.mem_iUnion₂.mpr ⟨b, hbu, hsub_b ha_mem⟩
    have hu_sub_Uk : (⋃ b ∈ u, Metric.ball (z b) (r b)) ⊆ U k := by
      refine Set.iUnion₂_subset fun b _ w hw ↦ ?_
      obtain ⟨hwa, hwE⟩ := hball_sub b hw
      exact ⟨Metric.mem_thickening_iff.mpr ⟨b.val, b.property, hwa⟩, hwE⟩
    have hterm : ∀ b : u,
        μ (Metric.ball (z b.val) (5 * (M * r b.val))) ≤
          (D : ℝ≥0∞) * μ (Metric.ball (z b.val) (r b.val)) := fun b ↦ by
      have hrad : 5 * (M * r b.val) ≤ (2 : ℝ) ^ p * r b.val := by
        have h1 : 5 * (M * r b.val) = (5 * M) * r b.val := by ring
        rw [h1]
        exact mul_le_mul_of_nonneg_right hp.le (hr_pos b.val).le
      rw [hD_coe]
      exact (measure_mono (Metric.ball_subset_ball hrad)).trans
        (hC.measure_ball_two_pow_mul_le p (z b.val) (hr_pos b.val))
    calc μ F
      _ ≤ μ (⋃ b ∈ u, Metric.ball (z b) (5 * (M * r b))) := measure_mono hF_cov
      _ ≤ ∑' b : u, μ (Metric.ball (z b.val) (5 * (M * r b.val))) :=
          measure_biUnion_le μ hu_count (fun b ↦ Metric.ball (z b) (5 * (M * r b)))
      _ ≤ ∑' b : u, (D : ℝ≥0∞) * μ (Metric.ball (z b.val) (r b.val)) := tsum_le_tsum hterm
      _ = (D : ℝ≥0∞) * ∑' b : u, μ (Metric.ball (z b.val) (r b.val)) := ENNReal.tsum_mul_left
      _ = (D : ℝ≥0∞) * μ (⋃ b ∈ u, Metric.ball (z b) (r b)) := by
          rw [measure_biUnion hu_count hu_disj (fun _ _ ↦ Metric.isOpen_ball.measurableSet)]
      _ ≤ (D : ℝ≥0∞) * μ (U k) := mul_le_mul_right (measure_mono hu_sub_Uk) _
  exact nonpos_iff_eq_zero.mp
    (le_of_tendsto_of_tendsto tendsto_const_nhds htendD (Eventually.of_forall hF_le))

/-- **Offset-ball Vitali nullity theorem**: on a second-countable opens-measurable pseudometric
space `X`, let `μ` be any locally finite globally doubling measure and let `E : Set X` be closed.
If there exists `K ≥ 0` such that for every `z₀ ∈ E` and `δ > 0`, there exist `z : X` and
`r ∈ (0, 1]` with `ball z r ⊆ ball z₀ δ \ E` and `dist z z₀ ≤ K * r`, then `μ E = 0`. -/
theorem measure_eq_zero_of_isClosed_of_offset_balls {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsDoublingMeasure μ] [IsLocallyFiniteMeasure μ] {E : Set X}
    (hE : IsClosed E) {K : ℝ} (hK : 0 ≤ K)
    (hoff : ∀ z₀ ∈ E, ∀ δ > 0, ∃ z : X, ∃ r : ℝ,
      0 < r ∧ r ≤ 1 ∧ Metric.ball z r ⊆ Metric.ball z₀ δ \ E ∧ dist z z₀ ≤ K * r) :
    μ E = 0 := by
  refine measure_null_of_locally_null E fun x₀ _ ↦ ?_
  obtain ⟨V, hx₀V, hV_open, hμV⟩ := μ.exists_isOpen_measure_lt_top x₀
  obtain ⟨ε, hε, hball_sub⟩ := Metric.isOpen_iff.mp hV_open x₀ hx₀V
  have h2R_eq : 2 * (ε / 2) = ε := mul_div_cancel₀ ε two_ne_zero
  have hμ2R : μ (Metric.ball x₀ (2 * (ε / 2))) < ∞ := by
    rw [h2R_eq]
    exact (measure_mono hball_sub).trans_lt hμV
  exact ⟨E ∩ Metric.ball x₀ (ε / 2), inter_mem_nhdsWithin E (Metric.ball_mem_nhds x₀ (half_pos hε)),
    measure_inter_ball_eq_zero_of_isClosed_of_offset_balls μ hE hK hoff (half_pos hε) hμ2R⟩

/-- Thickening form of the offset-ball Vitali nullity theorem: if `E` is closed and there exists
`K ≥ 0` such that for all `z₀ ∈ E`, `δ > 0`, and `r_max > 0`, some open ball `ball z r` with
`0 < r < r_max` satisfies `ball z r ⊆ thickening δ E \ E` and `dist z z₀ ≤ K * r`, then `μ E = 0`
for every locally finite globally doubling measure `μ` on a second-countable opens-measurable
pseudometric space `X`. -/
theorem measure_eq_zero_of_isClosed_of_offset_balls_thickening {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsDoublingMeasure μ] [IsLocallyFiniteMeasure μ] {E : Set X}
    (hE : IsClosed E) {K : ℝ} (hK : 0 ≤ K)
    (hoff : ∀ z₀ ∈ E, ∀ δ > 0, ∀ r_max > 0, ∃ z : X, ∃ r : ℝ,
      0 < r ∧ r < r_max ∧ Metric.ball z r ⊆ Metric.thickening δ E \ E ∧ dist z z₀ ≤ K * r) :
    μ E = 0 := by
  refine measure_eq_zero_of_isClosed_of_offset_balls μ hE hK fun z₀ hz₀ δ hδ ↦ ?_
  have hK2 : 0 < K + 2 := by linarith
  let r_max : ℝ := min 1 (δ / (K + 2))
  have hrmax_pos : 0 < r_max := lt_min zero_lt_one (div_pos hδ hK2)
  obtain ⟨z, r, hr_pos, hr_lt, hsub_th, hdist⟩ := hoff z₀ hz₀ δ hδ r_max hrmax_pos
  refine ⟨z, r, hr_pos, (hr_lt.trans_le (min_le_left 1 _)).le, fun w hw ↦ ⟨?_, (hsub_th hw).2⟩,
    hdist⟩
  rw [Metric.mem_ball] at hw ⊢
  have hr_div : r < δ / (K + 2) := hr_lt.trans_le (min_le_right 1 _)
  have hmul : (K + 2) * r < δ := (lt_div_iff₀' hK2).mp hr_div
  calc dist w z₀
    _ ≤ dist w z + dist z z₀ := dist_triangle w z z₀
    _ < r + K * r := add_lt_add_of_lt_of_le hw hdist
    _ < (K + 2) * r := by linarith
    _ < δ := hmul

/-- On any opens-measurable pseudometric space `X` (with no *a priori* separability assumption), a
closed set `E` satisfying the local offset-ball condition is thin for doubling measures. -/
theorem isThinForDoublingMeasures_of_isClosed_of_offset_balls {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {E : Set X} (hE : IsClosed E) {K : ℝ}
    (hK : 0 ≤ K)
    (hoff : ∀ z₀ ∈ E, ∀ δ > 0, ∃ z : X, ∃ r : ℝ,
      0 < r ∧ r ≤ 1 ∧ Metric.ball z r ⊆ Metric.ball z₀ δ \ E ∧ dist z z₀ ≤ K * r) :
    IsThinForDoublingMeasures E := by
  intro μ _
  have : SecondCountableTopology X := IsDoublingMetricMeasure.toSecondCountableTopology μ
  exact measure_eq_zero_of_isClosed_of_offset_balls μ hE hK hoff

/-- On any opens-measurable pseudometric space `X` (with no *a priori* separability assumption), a
closed set `E` satisfying the thickening offset-ball condition is thin for doubling measures. -/
theorem isThinForDoublingMeasures_of_isClosed_of_offset_balls_thickening {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {E : Set X}
    (hE : IsClosed E) {K : ℝ} (hK : 0 ≤ K)
    (hoff : ∀ z₀ ∈ E, ∀ δ > 0, ∀ r_max > 0, ∃ z : X, ∃ r : ℝ,
      0 < r ∧ r < r_max ∧ Metric.ball z r ⊆ Metric.thickening δ E \ E ∧ dist z z₀ ≤ K * r) :
    IsThinForDoublingMeasures E := by
  intro μ _
  have : SecondCountableTopology X := IsDoublingMetricMeasure.toSecondCountableTopology μ
  exact measure_eq_zero_of_isClosed_of_offset_balls_thickening μ hE hK hoff

end OffsetBallVitali

end MeasureTheory

/-! ### 4. Uniform Porosity, Doubling-Measure Nullity, and Euclidean Lipschitz Graphs -/

namespace Metric

/-- Every uniformly porous subset `A` of a second-countable opens-measurable pseudometric space `X`
has outer measure zero under every locally finite globally doubling measure `μ` on `X`. -/
theorem IsUniformlyPorous.measure_eq_zero_of_isDoublingMeasure {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsDoublingMeasure μ] [MeasureTheory.IsLocallyFiniteMeasure μ] {A : Set X}
    (hA : IsUniformlyPorous A) :
    μ A = 0 := by
  refine MeasureTheory.measure_mono_null subset_closure ?_
  obtain ⟨α, ⟨hα0, hα1⟩, hpor⟩ := isUniformlyPorous_iff.mp (isUniformlyPorous_closure_iff.mpr hA)
  refine MeasureTheory.measure_eq_zero_of_isClosed_of_offset_balls μ isClosed_closure
    (K := 1 / α) (by positivity) fun z₀ hz₀ δ hδ ↦ ?_
  let R : ℝ := min (δ / 2) 1
  have hR_pos : 0 < R := lt_min (half_pos hδ) zero_lt_one
  obtain ⟨z, hz_ball, hdisj⟩ := hpor z₀ hz₀ R hR_pos
  have hR_le1 : R ≤ 1 := min_le_right _ 1
  have hR_le_half : R ≤ δ / 2 := min_le_left _ 1
  refine ⟨z, α * R, mul_pos hα0 hR_pos, ?_, ?_, ?_⟩
  · nlinarith
  · intro w hw
    refine ⟨?_, Set.disjoint_left.mp hdisj hw⟩
    rw [mem_ball] at hz_ball hw ⊢
    calc dist w z₀
      _ ≤ dist w z + dist z z₀ := dist_triangle w z z₀
      _ < α * R + R := add_lt_add hw hz_ball
      _ < 1 * R + R := by nlinarith
      _ ≤ δ := by linarith
  · rw [mem_ball] at hz_ball
    have hmul : 1 / α * (α * R) = R := by field_simp [hα0.ne']
    rw [hmul]
    exact hz_ball.le

/-- Every uniformly porous subset `A` of an opens-measurable pseudometric space `X` is thin for
doubling measures. -/
theorem IsUniformlyPorous.isThinForDoublingMeasures {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {A : Set X} (hA : IsUniformlyPorous A) :
    MeasureTheory.IsThinForDoublingMeasures A := by
  intro μ _
  have : SecondCountableTopology X :=
    MeasureTheory.IsDoublingMetricMeasure.toSecondCountableTopology μ
  exact hA.measure_eq_zero_of_isDoublingMeasure μ

end Metric

section SubspacesAndGraphs

/-- Every proper linear subspace `V < ⊤` of a finite-dimensional real inner product space `E`
(equipped with an opens-measurable σ-algebra) is thin for doubling measures. -/
theorem _root_.Submodule.isThinForDoublingMeasures_of_lt_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {V : Submodule ℝ E} (hV : V < ⊤) :
    MeasureTheory.IsThinForDoublingMeasures (V : Set E) :=
  (Submodule.isUniformlyPorous_iff V |>.mpr hV).isThinForDoublingMeasures

/-- Squared Euclidean distance identity for `EuclideanSpace.snocHomeomorph`: concatenating a vector
in `EuclideanSpace ℝ (Fin d)` with a real coordinate is an `ℓ²` product isometry. -/
private lemma dist_snocHomeomorph_sq (d : ℕ) (p q : EuclideanSpace ℝ (Fin d) × ℝ) :
    dist (EuclideanSpace.snocHomeomorph d p) (EuclideanSpace.snocHomeomorph d q) ^ 2 =
      dist p.1 q.1 ^ 2 + dist p.2 q.2 ^ 2 := by
  rw [snocHomeomorph_eq_snocLinearIsometryEquiv, snocHomeomorph_eq_snocLinearIsometryEquiv,
    (EuclideanSpace.snocLinearIsometryEquiv d).isometry.dist_eq, dist_eq_norm,
    WithLp.prod_norm_sq_eq_of_L2]
  simp [dist_eq_norm]

/-- For every `K`-Lipschitz function `f : EuclideanSpace ℝ (Fin d) → ℝ`, its Euclidean graph
`Set.range (fun x ↦ EuclideanSpace.snocHomeomorph d (x, f x))` is closed in
`EuclideanSpace ℝ (Fin (d + 1))`. -/
theorem _root_.LipschitzWith.isClosed_euclideanGraph {d : ℕ} {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith K f) :
    IsClosed (Set.range fun x ↦ EuclideanSpace.snocHomeomorph d (x, f x)) := by
  have heq : (Set.range fun x ↦ EuclideanSpace.snocHomeomorph d (x, f x)) =
      EuclideanSpace.snocHomeomorph d '' {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 = p.2} := by
    ext q
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(x, f x), rfl, rfl⟩
    · rintro ⟨⟨x, y⟩, hxy : f x = y, rfl⟩
      exact ⟨x, congrArg (fun t ↦ EuclideanSpace.snocHomeomorph d (x, t)) hxy⟩
  rw [heq]
  exact (EuclideanSpace.snocHomeomorph d).isClosed_image.mpr
    (isClosed_eq (hf.continuous.comp continuous_fst) continuous_snd)

/-- For every `d : ℕ`, `K : ℝ≥0`, and `K`-Lipschitz map `f : EuclideanSpace ℝ (Fin d) → ℝ`, its
Euclidean graph `Set.range (fun x ↦ EuclideanSpace.snocHomeomorph d (x, f x))` is uniformly porous
in `EuclideanSpace ℝ (Fin (d + 1))`. -/
theorem _root_.LipschitzWith.isUniformlyPorous_euclideanGraph {d : ℕ} {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith K f) :
    Metric.IsUniformlyPorous (Set.range fun x ↦ EuclideanSpace.snocHomeomorph d (x, f x)) := by
  let α : ℝ := 1 / (2 * ((K : ℝ) + 2))
  have hK_nonneg : (0 : ℝ) ≤ K := K.coe_nonneg
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_lt : α < 1 / 2 := by
    dsimp [α]
    rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
    linarith
  refine Metric.isUniformlyPorous_iff.mpr ⟨α, ⟨hα_pos, hα_lt⟩, ?_⟩
  rintro _ ⟨x₀, rfl⟩ r hr
  let y : EuclideanSpace ℝ (Fin (d + 1)) :=
    EuclideanSpace.snocHomeomorph d (x₀, f x₀ + r / 2)
  refine ⟨y, ?_, ?_⟩
  · rw [Metric.mem_ball]
    have hsq := dist_snocHomeomorph_sq d (x₀, f x₀ + r / 2) (x₀, f x₀)
    have hdist_snd : dist (f x₀ + r / 2) (f x₀) = r / 2 := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
    rw [dist_self, zero_pow two_ne_zero, zero_add, hdist_snd] at hsq
    have hdist_eq : dist y (EuclideanSpace.snocHomeomorph d (x₀, f x₀)) = r / 2 := by
      nlinarith [dist_nonneg (x := y) (y := EuclideanSpace.snocHomeomorph d (x₀, f x₀)),
        half_pos hr]
    linarith
  · rw [Set.disjoint_left]
    rintro _ hpy ⟨x, rfl⟩
    rw [Metric.mem_ball] at hpy
    have hαr_pos : 0 < α * r := mul_pos hα_pos hr
    have hsq := dist_snocHomeomorph_sq d (x, f x) (x₀, f x₀ + r / 2)
    have hpy_sq :
        dist (EuclideanSpace.snocHomeomorph d (x, f x)) y ^ 2 < (α * r) ^ 2 :=
      pow_lt_pow_left₀ hpy dist_nonneg two_ne_zero
    have hdx_lt : dist x x₀ < α * r := by
      have hdx_sq : dist x x₀ ^ 2 < (α * r) ^ 2 := by
        nlinarith [sq_nonneg (dist (f x) (f x₀ + r / 2))]
      nlinarith [dist_nonneg (x := x) (y := x₀)]
    have hdy_lt : |f x - (f x₀ + r / 2)| < α * r := by
      have hdy_sq : dist (f x) (f x₀ + r / 2) ^ 2 < (α * r) ^ 2 := by
        nlinarith [sq_nonneg (dist x x₀)]
      rw [← Real.dist_eq]
      nlinarith [dist_nonneg (x := f x) (y := f x₀ + r / 2)]
    have hlip : |f x - f x₀| ≤ (K : ℝ) * (α * r) := by
      rw [← Real.dist_eq]
      exact (hf.dist_le_mul x x₀).trans (mul_le_mul_of_nonneg_left hdx_lt.le hK_nonneg)
    have htri : r / 2 ≤ |f x - f x₀| + |f x - (f x₀ + r / 2)| := by
      have hid : r / 2 = (f x - f x₀) - (f x - (f x₀ + r / 2)) := by ring
      calc r / 2
        _ = |(f x - f x₀) - (f x - (f x₀ + r / 2))| := by rw [← hid, abs_of_pos (half_pos hr)]
        _ ≤ |f x - f x₀| + |f x - (f x₀ + r / 2)| := abs_sub _ _
    have hsum_lt : (K : ℝ) * (α * r) + α * r < r / 2 := by
      have hden : (0 : ℝ) < 2 * ((K : ℝ) + 2) := by positivity
      have heq : (K : ℝ) * (α * r) + α * r = (((K : ℝ) + 1) / (2 * ((K : ℝ) + 2))) * r := by
        dsimp [α]
        ring
      rw [heq]
      have hfrac : ((K : ℝ) + 1) / (2 * ((K : ℝ) + 2)) < 1 / 2 := by
        rw [div_lt_div_iff₀ hden zero_lt_two]
        linarith
      nlinarith
    linarith

/-- For every `K`-Lipschitz map `f : EuclideanSpace ℝ (Fin d) → ℝ` and every locally finite
globally doubling Borel measure `μ` on `EuclideanSpace ℝ (Fin (d + 1))`, the Euclidean graph of `f`
has `μ`-measure zero. -/
theorem _root_.LipschitzWith.measure_euclideanGraph_eq_zero_of_isDoublingMeasure {d : ℕ} {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith K f)
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (d + 1))))
    [MeasureTheory.IsDoublingMeasure μ] [MeasureTheory.IsLocallyFiniteMeasure μ] :
    μ (Set.range fun x ↦ EuclideanSpace.snocHomeomorph d (x, f x)) = 0 :=
  hf.isUniformlyPorous_euclideanGraph.measure_eq_zero_of_isDoublingMeasure μ

/-- For every `K`-Lipschitz map `f : EuclideanSpace ℝ (Fin d) → ℝ`, its Euclidean graph has
`(d + 1)`-dimensional Lebesgue measure zero. -/
theorem _root_.LipschitzWith.volume_euclideanGraph_eq_zero {d : ℕ} {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith K f) :
    MeasureTheory.volume (Set.range fun x ↦ EuclideanSpace.snocHomeomorph d (x, f x)) = 0 := by
  have : MeasureTheory.IsDoublingMetricMeasure
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    MeasureTheory.isDoublingMetricMeasure_euclidean_volume (d + 1)
  exact hf.measure_euclideanGraph_eq_zero_of_isDoublingMeasure MeasureTheory.volume

/-- For every `d : ℕ`, `K : ℝ≥0`, and `K`-Lipschitz map `f : EuclideanSpace ℝ (Fin d) → ℝ`, its
Euclidean graph `Set.range (fun x ↦ EuclideanSpace.snocHomeomorph d (x, f x))` is thin for doubling
measures on `EuclideanSpace ℝ (Fin (d + 1))`. -/
theorem _root_.LipschitzWith.isThinForDoublingMeasures_euclideanGraph {d : ℕ} {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith K f) :
    MeasureTheory.IsThinForDoublingMeasures
      (Set.range fun x ↦ EuclideanSpace.snocHomeomorph d (x, f x)) :=
  hf.isUniformlyPorous_euclideanGraph.isThinForDoublingMeasures

end SubspacesAndGraphs

/-! ### 5. Concrete Positive, Negative, and Sharpness Witnesses -/

/-- Every finite subset of a nontrivial real normed space (equipped with an opens-measurable
σ-algebra) is thin for doubling measures. -/
theorem Set.Finite.isThinForDoublingMeasures {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] [MeasurableSpace E] [OpensMeasurableSpace E] {s : Set E} (hs : s.Finite) :
    MeasureTheory.IsThinForDoublingMeasures s :=
  hs.isUniformlyPorous.isThinForDoublingMeasures

namespace Metric

/-- The dense countable subset `Set.range ((↑) : ℚ → ℝ)` of rational numbers in `ℝ` is not
uniformly porous, witnessing that `IsUniformlyPorous.isThinForDoublingMeasures` is not reversible.
-/
theorem not_isUniformlyPorous_range_rat : ¬ IsUniformlyPorous (Set.range ((↑) : ℚ → ℝ)) := by
  rw [← isUniformlyPorous_closure_iff, Rat.denseRange_cast.closure_eq]
  exact not_isUniformlyPorous_univ

end Metric

namespace MeasureTheory

/-- Every singleton in a nontrivial real normed space (with an opens-measurable σ-algebra) is thin
for doubling measures. -/
theorem isThinForDoublingMeasures_singleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] [MeasurableSpace E] [OpensMeasurableSpace E] (x : E) :
    IsThinForDoublingMeasures ({x} : Set E) :=
  (Set.finite_singleton x).isThinForDoublingMeasures

/-- Every singleton `{x}` in `ℝ` is thin for doubling measures. -/
theorem isThinForDoublingMeasures_singleton_real (x : ℝ) :
    IsThinForDoublingMeasures ({x} : Set ℝ) :=
  isThinForDoublingMeasures_singleton x

/-- The set `Set.range ((↑) : ℚ → ℝ)` of rational numbers in `ℝ` is thin for doubling measures,
even though its closure is `Set.univ` and it is not uniformly porous. -/
theorem isThinForDoublingMeasures_range_rat :
    IsThinForDoublingMeasures (Set.range ((↑) : ℚ → ℝ)) := by
  have heq : Set.range ((↑) : ℚ → ℝ) = ⋃ q : ℚ, {(q : ℝ)} := by
    ext x
    simp [eq_comm]
  rw [heq]
  exact IsThinForDoublingMeasures.iUnion fun q ↦ isThinForDoublingMeasures_singleton_real (q : ℝ)

/-- The open unit interval `(0, 1)` in `ℝ` is fat for doubling measures. -/
theorem isFatForDoublingMeasures_Ioo_zero_one :
    IsFatForDoublingMeasures (Set.Ioo (0 : ℝ) 1) :=
  isFatForDoublingMeasures_of_isOpen_nonempty isOpen_Ioo (Set.nonempty_Ioo.mpr zero_lt_one)

/-- The closed unit interval `[0, 1]` in `ℝ` is fat for doubling measures. -/
theorem isFatForDoublingMeasures_Icc_zero_one :
    IsFatForDoublingMeasures (Set.Icc (0 : ℝ) 1) :=
  isFatForDoublingMeasures_Ioo_zero_one.mono Set.Ioo_subset_Icc_self

/-- The open unit interval `(0, 1)` in `ℝ` is not thin for doubling measures. -/
theorem not_isThinForDoublingMeasures_Ioo_zero_one :
    ¬ IsThinForDoublingMeasures (Set.Ioo (0 : ℝ) 1) :=
  isFatForDoublingMeasures_Ioo_zero_one.not_isThinForDoublingMeasures
    ⟨volume, isDoublingMetricMeasure_real_volume⟩

/-- The closed unit interval `[0, 1]` in `ℝ` is not thin for doubling measures. -/
theorem not_isThinForDoublingMeasures_Icc_zero_one :
    ¬ IsThinForDoublingMeasures (Set.Icc (0 : ℝ) 1) :=
  isFatForDoublingMeasures_Icc_zero_one.not_isThinForDoublingMeasures
    ⟨volume, isDoublingMetricMeasure_real_volume⟩

/-- Higher-dimensional witness: for every `d : ℕ`, the Euclidean norm cone
`Set.range (fun x ↦ EuclideanSpace.snocHomeomorph d (x, ‖x‖))` in `EuclideanSpace ℝ (Fin (d + 1))`
is thin for doubling measures. -/
theorem isThinForDoublingMeasures_euclideanNormCone (d : ℕ) :
    IsThinForDoublingMeasures
      (Set.range fun x : EuclideanSpace ℝ (Fin d) ↦ EuclideanSpace.snocHomeomorph d (x, ‖x‖)) :=
  (lipschitzWith_one_norm (E := EuclideanSpace ℝ (Fin d))).isThinForDoublingMeasures_euclideanGraph

/-- Higher-dimensional witness: for every `n : ℕ`, the open unit ball `ball 0 1` in
`EuclideanSpace ℝ (Fin n)` is fat for doubling measures. -/
theorem isFatForDoublingMeasures_euclideanUnitBall (n : ℕ) :
    IsFatForDoublingMeasures (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  isFatForDoublingMeasures_of_isOpen_nonempty Metric.isOpen_ball
    (Metric.nonempty_ball.mpr zero_lt_one)

/-- Higher-dimensional witness: for every `n : ℕ`, the open unit ball `ball 0 1` in
`EuclideanSpace ℝ (Fin n)` is not thin for doubling measures. -/
theorem not_isThinForDoublingMeasures_euclideanUnitBall (n : ℕ) :
    ¬ IsThinForDoublingMeasures (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  (isFatForDoublingMeasures_euclideanUnitBall n).not_isThinForDoublingMeasures
    ⟨volume, isDoublingMetricMeasure_euclidean_volume n⟩

end MeasureTheory

end

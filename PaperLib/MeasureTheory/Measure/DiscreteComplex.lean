module

public import PaperLib.Analysis.Fourier.BohrAlmostPeriodic
public import Mathlib.Analysis.Distribution.TemperedDistribution

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Fourier.Poisson.Lattice
import Mathlib.Analysis.Fourier.PoissonSummation

/-!
# Locally Finite Discrete Complex Measures and Almost-Periodic Convolutions

This module develops the general theory of **locally finite discrete complex measures** on
metric and finite-dimensional real inner product spaces $E$, represented canonically by their atomic
mass function $a : E \to \mathbb{C}$ with locally finite support $\mathrm{supp}(a)$:

1. **Locally finite discrete support** (`MeasureTheory.HasDiscreteSupport`):
   characterization on proper spaces via finiteness of $\mathrm{supp}(a) \cap K$ for every compact
   set $K$, countability of $\mathrm{supp}(a)$ on arbitrary pseudometric spaces, finiteness
   on bounded sets, point separation in metric spaces, and complex vector-space closure.
2. **Canonical total variation measure** (`MeasureTheory.discreteVariationMeasure`):
   the weighted sum of Dirac masses $\sum_{x \in \mathrm{supp}(a)} \|a(x)\| \, \delta_x$, with exact
   evaluation on measurable sets, singletons, and bounded sets, local finiteness, Lebesgue and
   Bochner integration formulas, the exact characterization of temperate growth
   (`MeasureTheory.hasTemperateGrowth_discreteVariationMeasure_iff`), automatic countability of the
   support under temperate growth, and absolute summability against Schwartz test functions.
3. **Canonical tempered distribution** (`MeasureTheory.discreteToTemperedDistribution`):
   the continuous linear functional $\varphi \mapsto \sum_{x \in \mathrm{supp}(a)} a(x)\,\varphi(x)$
   in $\mathcal{S}'(E, \mathbb{C})$ whenever the variation measure has temperate growth, coinciding
   with `MeasureTheory.Measure.toTemperedDistribution` for nonnegative real masses, linear in $a$,
   and injective on locally finite discrete mass functions in finite dimensions.
4. **Discrete convolution and Fourier-series almost periodicity** (`MeasureTheory.discreteConv`):
   the atomic convolution $(a * \varphi)(x) = \sum_{y \in \mathrm{supp}(a)} a(y)\,\varphi(x - y)$,
   finite-sum reduction for compactly supported test functions, the Fourier inversion identity
   $(a * \varphi)(x) = \sum_{\xi \in \mathrm{supp}(b)} b(\xi)\,\widehat{\varphi}(\xi)\,
   e^{2\pi i \langle x, \xi \rangle}$ whenever $\widehat{\mu_a} = \mu_b$ in
   $\mathcal{S}'(E, \mathbb{C})$, Meyer--Favorov Bohr almost periodicity for Schwartz test
   functions (`MeasureTheory.isBohrAlmostPeriodic_discreteConv_schwartz`), uniform mollification
   extension to continuous compactly supported test functions under translation-bounded variation
   (`MeasureTheory.isBohrAlmostPeriodic_discreteConv_of_hasCompactSupport`), and automatic
   translation-bounded variation for nonnegative discrete measures with discrete temperate Fourier
   transform.
5. **Concrete nontrivial positive and negative witnesses**:
   the standard integer-lattice Dirac comb `MeasureTheory.intLatticeMass` on
   `EuclideanSpace ℝ (Fin d)` satisfying discrete support, temperate growth, self-duality under the
   distributional Fourier transform via Poisson summation, and Bohr almost periodicity of its
   compactly supported convolutions, separated from the constant mass $1$ in dimension $d \ge 1$.

## Main declarations

* `MeasureTheory.HasDiscreteSupport`, `MeasureTheory.hasDiscreteSupport_def`,
  `MeasureTheory.hasDiscreteSupport_iff`,
  `MeasureTheory.hasDiscreteSupport_iff_isCompact_inter_finite`,
  `MeasureTheory.HasDiscreteSupport.inter_finite_of_isBounded`,
  `MeasureTheory.HasDiscreteSupport.countable`,
  `MeasureTheory.HasDiscreteSupport.exists_ball_inter_subset_singleton`,
  `MeasureTheory.hasDiscreteSupport_zero`, `MeasureTheory.HasDiscreteSupport.add`,
  `MeasureTheory.HasDiscreteSupport.neg`, `MeasureTheory.HasDiscreteSupport.sub`,
  `MeasureTheory.HasDiscreteSupport.smul`.
* `MeasureTheory.discreteVariationMeasure`, `MeasureTheory.discreteVariationMeasure_def`,
  `MeasureTheory.discreteVariationMeasure_apply`,
  `MeasureTheory.discreteVariationMeasure_singleton`,
  `MeasureTheory.discreteVariationMeasure_zero`,
  `MeasureTheory.discreteVariationMeasure_eq_sum_of_isBounded`,
  `MeasureTheory.discreteVariationMeasure_lt_top_of_isBounded`,
  `MeasureTheory.toReal_discreteVariationMeasure_eq_sum_of_isBounded`,
  `MeasureTheory.isLocallyFiniteMeasure_discreteVariationMeasure`,
  `MeasureTheory.lintegral_discreteVariationMeasure`,
  `MeasureTheory.integrable_discreteVariationMeasure_iff`,
  `MeasureTheory.integral_discreteVariationMeasure`,
  `MeasureTheory.hasTemperateGrowth_discreteVariationMeasure_iff`,
  `MeasureTheory.countable_support_of_hasTemperateGrowth`,
  `MeasureTheory.summable_norm_mul_schwartz_of_hasTemperateGrowth`,
  `MeasureTheory.summable_mul_schwartz_of_hasTemperateGrowth`.
* `MeasureTheory.discreteToTemperedDistribution`,
  `MeasureTheory.discreteToTemperedDistribution_apply`,
  `MeasureTheory.discreteToTemperedDistribution_zero`,
  `MeasureTheory.discreteToTemperedDistribution_add`,
  `MeasureTheory.discreteToTemperedDistribution_smul`,
  `MeasureTheory.discreteToTemperedDistribution_eq_measure_toTemperedDistribution_of_nonneg`,
  `MeasureTheory.discreteToTemperedDistribution_injective`.
* `MeasureTheory.discreteConv`, `MeasureTheory.discreteConv_def`,
  `MeasureTheory.discreteConv_apply`, `MeasureTheory.discreteConv_zero_left`,
  `MeasureTheory.discreteConv_zero_right`, `MeasureTheory.discreteConv_add_right`,
  `MeasureTheory.discreteConv_smul_right`,
  `MeasureTheory.discreteConv_eq_sum_of_hasCompactSupport`,
  `MeasureTheory.discreteConv_eq_tsum_fourierChar`,
  `MeasureTheory.isBohrAlmostPeriodic_discreteConv_schwartz`,
  `MeasureTheory.isBohrAlmostPeriodic_discreteConv_of_hasCompactSupport`,
  `MeasureTheory.exists_bound_discreteVariationMeasure_ball_of_nonneg`,
  `MeasureTheory.isBohrAlmostPeriodic_discreteConv_of_hasCompactSupport_of_nonneg`.
* `MeasureTheory.intLatticeMass`, `MeasureTheory.intLatticeMass_def`,
  `MeasureTheory.support_intLatticeMass`, `MeasureTheory.hasDiscreteSupport_intLatticeMass`,
  `MeasureTheory.instHasTemperateGrowthDiscreteVariationMeasureIntLatticeMass`,
  `MeasureTheory.fourier_discreteToTemperedDistribution_intLatticeMass`,
  `MeasureTheory.isBohrAlmostPeriodic_discreteConv_intLatticeMass_of_hasCompactSupport`,
  `MeasureTheory.not_hasDiscreteSupport_const_one`.

## References

* A. Dudko, S. Favorov, *A new description of uniformly spread discrete sets*, arXiv:2510.11061
  (2025) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped BigOperators ContDiff Convolution ENNReal FourierTransform RealInnerProductSpace
  SchwartzMap

namespace MeasureTheory

/-! ### 1. Locally finite discrete support -/

section DiscreteSupport

variable {E : Type*}

/-- An atomic mass function `a : E → ℂ` on a pseudometric space `E` has *discrete support* (i.e.,
locally finite support on bounded sets) if `Function.support a ∩ Metric.ball x r` is finite for
every center `x : E` and radius `r : ℝ`. -/
def HasDiscreteSupport [PseudoMetricSpace E] (a : E → ℂ) : Prop :=
  ∀ (x : E) (r : ℝ), (Function.support a ∩ Metric.ball x r).Finite

/-- Definitional unfolding of `MeasureTheory.HasDiscreteSupport`. -/
theorem hasDiscreteSupport_def [PseudoMetricSpace E] (a : E → ℂ) :
    HasDiscreteSupport a =
      ∀ (x : E) (r : ℝ), (Function.support a ∩ Metric.ball x r).Finite := rfl

/-- Characterization of `MeasureTheory.HasDiscreteSupport`. -/
@[grind =]
theorem hasDiscreteSupport_iff [PseudoMetricSpace E] {a : E → ℂ} :
    HasDiscreteSupport a ↔ ∀ (x : E) (r : ℝ), (Function.support a ∩ Metric.ball x r).Finite :=
  Iff.rfl

/-- An atomic mass with discrete support meets every bounded set in finitely many points. -/
theorem HasDiscreteSupport.inter_finite_of_isBounded [PseudoMetricSpace E] {a : E → ℂ}
    (ha : HasDiscreteSupport a) {s : Set E} (hs : Bornology.IsBounded s) :
    (Function.support a ∩ s).Finite := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · simp
  · obtain ⟨r, hr⟩ := hs.subset_ball x₀
    exact (ha x₀ r).subset (inter_subset_inter_right _ hr)

/-- On a proper metric space, having discrete support is equivalent to meeting every compact set
in finitely many points. -/
theorem hasDiscreteSupport_iff_isCompact_inter_finite [PseudoMetricSpace E] [ProperSpace E]
    {a : E → ℂ} :
    HasDiscreteSupport a ↔ ∀ K : Set E, IsCompact K → (Function.support a ∩ K).Finite :=
  ⟨fun ha _ hK ↦ ha.inter_finite_of_isBounded hK.isBounded,
   fun h x r ↦ (h (Metric.closedBall x r) (isCompact_closedBall x r)).subset
     (inter_subset_inter_right _ Metric.ball_subset_closedBall)⟩

/-- Every atomic mass function with discrete support on a pseudometric space has countable
support. -/
theorem HasDiscreteSupport.countable [PseudoMetricSpace E] {a : E → ℂ}
    (ha : HasDiscreteSupport a) : (Function.support a).Countable := by
  rcases isEmpty_or_nonempty E with _ | ⟨⟨x₀⟩⟩
  · exact Set.to_countable _
  · have hsub : Function.support a ⊆ ⋃ n : ℕ, Function.support a ∩ Metric.ball x₀ (n : ℝ) := by
      intro y hy
      obtain ⟨n, hn⟩ := exists_nat_gt (dist y x₀)
      exact mem_iUnion.mpr ⟨n, hy, Metric.mem_ball.mpr hn⟩
    exact (countable_iUnion fun n : ℕ ↦ (ha x₀ (n : ℝ)).countable).mono hsub

/-- Passing to a subset of the support preserves `HasDiscreteSupport`. -/
theorem HasDiscreteSupport.of_support_subset [PseudoMetricSpace E] {a b : E → ℂ}
    (ha : HasDiscreteSupport a) (hsub : Function.support b ⊆ Function.support a) :
    HasDiscreteSupport b :=
  fun x r ↦ (ha x r).subset (inter_subset_inter_left _ hsub)

/-- The zero mass function has discrete support. -/
@[simp]
theorem hasDiscreteSupport_zero [PseudoMetricSpace E] :
    HasDiscreteSupport (0 : E → ℂ) := by
  intro x r
  simp

/-- Pointwise addition preserves discrete support. -/
theorem HasDiscreteSupport.add [PseudoMetricSpace E] {a b : E → ℂ}
    (ha : HasDiscreteSupport a) (hb : HasDiscreteSupport b) :
    HasDiscreteSupport (a + b) := by
  intro x r
  refine ((ha x r).union (hb x r)).subset ?_
  intro y hy
  rw [← union_inter_distrib_right]
  exact ⟨Function.support_add a b hy.1, hy.2⟩

/-- Pointwise negation preserves discrete support. -/
theorem HasDiscreteSupport.neg [PseudoMetricSpace E] {a : E → ℂ}
    (ha : HasDiscreteSupport a) : HasDiscreteSupport (-a) :=
  ha.of_support_subset (by simp)

/-- Pointwise subtraction preserves discrete support. -/
theorem HasDiscreteSupport.sub [PseudoMetricSpace E] {a b : E → ℂ}
    (ha : HasDiscreteSupport a) (hb : HasDiscreteSupport b) :
    HasDiscreteSupport (a - b) := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

/-- Scalar multiplication preserves discrete support. -/
theorem HasDiscreteSupport.smul [PseudoMetricSpace E] {a : E → ℂ}
    (ha : HasDiscreteSupport a) (c : ℂ) :
    HasDiscreteSupport (c • a) :=
  ha.of_support_subset (Function.support_const_smul_subset c a)

/-- In a metric space, every point `x₀` admits a positive radius separating it from all other
points in a discrete support. -/
theorem HasDiscreteSupport.exists_ball_inter_subset_singleton [MetricSpace E] {a : E → ℂ}
    (ha : HasDiscreteSupport a) (x₀ : E) :
    ∃ r > 0, Function.support a ∩ Metric.ball x₀ r ⊆ {x₀} := by
  classical
  have hfin : ((Function.support a ∩ Metric.ball x₀ 1) \ {x₀}).Finite := (ha x₀ 1).sdiff
  let S : Finset E := hfin.toFinset
  by_cases hS : S.Nonempty
  · refine ⟨min 1 (S.inf' hS fun y ↦ dist y x₀), ?_, ?_⟩
    · refine lt_min zero_lt_one ?_
      rw [Finset.lt_inf'_iff]
      intro y hy
      have hy' : y ∈ (Function.support a ∩ Metric.ball x₀ 1) \ {x₀} := hfin.mem_toFinset.mp hy
      exact dist_pos.mpr hy'.2
    · intro y ⟨hya, hyr⟩
      by_contra hne
      have hy1 : y ∈ Metric.ball x₀ 1 :=
        Metric.ball_subset_ball (min_le_left _ _) hyr
      have hyS : y ∈ S := hfin.mem_toFinset.mpr ⟨⟨hya, hy1⟩, hne⟩
      have hle : min 1 (S.inf' hS fun z ↦ dist z x₀) ≤ dist y x₀ :=
        (min_le_right _ _).trans (Finset.inf'_le (fun z ↦ dist z x₀) hyS)
      exact not_lt_of_ge hle (Metric.mem_ball.mp hyr)
  · refine ⟨1, zero_lt_one, fun y hy ↦ ?_⟩
    by_contra hne
    have hyS : y ∈ S := hfin.mem_toFinset.mpr ⟨hy, hne⟩
    exact hS ⟨y, hyS⟩

/-- For a compactly supported test function `φ` and a discrete mass `a`, only finitely many atoms
`y ∈ Function.support a` satisfy `x - y ∈ tsupport φ`. -/
theorem HasDiscreteSupport.finite_inter_preimage_tsupport [AddCommGroup E] [PseudoMetricSpace E]
    [ContinuousSub E] {a : E → ℂ} (ha : HasDiscreteSupport a) {φ : E → ℂ}
    (hφ : HasCompactSupport φ) (x : E) :
    (Function.support a ∩ (fun y ↦ x - y) ⁻¹' tsupport φ).Finite := by
  have hpre : (fun y : E ↦ x - y) ⁻¹' tsupport φ = (fun z : E ↦ x - z) '' tsupport φ := by
    ext y
    constructor
    · intro hy
      exact ⟨x - y, hy, sub_sub_cancel x y⟩
    · rintro ⟨z, hz, rfl⟩
      simpa only [mem_preimage, sub_sub_cancel] using hz
  rw [hpre]
  exact ha.inter_finite_of_isBounded
    (hφ.isCompact.image (continuous_const.sub continuous_id)).isBounded

end DiscreteSupport

/-! ### 2. Canonical total variation measure -/

section VariationMeasure

private lemma tsum_subtype_support_mul {E : Type*} (a φ : E → ℂ) :
    (∑' x : Function.support a, a x * φ x) = ∑' x : E, a x * φ x := by
  rw [tsum_subtype (Function.support a) (fun x ↦ a x * φ x)]
  congr 1 with x
  by_cases hx : x ∈ Function.support a
  · simp [Set.indicator_of_mem hx]
  · simp [Function.notMem_support.mp hx]

private lemma summable_subtype_support_mul_iff {E : Type*} (a φ : E → ℂ) :
    Summable (fun x : Function.support a ↦ a x * φ x) ↔ Summable (fun x : E ↦ a x * φ x) := by
  change Summable ((fun x : E ↦ a x * φ x) ∘ Subtype.val) ↔ _
  rw [summable_subtype_iff_indicator]
  have hind : (Function.support a).indicator (fun x ↦ a x * φ x) = fun x ↦ a x * φ x := by
    ext x
    by_cases hx : x ∈ Function.support a
    · simp [Set.indicator_of_mem hx]
    · simp [Function.notMem_support.mp hx]
  rw [hind]

private lemma summable_subtype_support_norm_mul_iff {E : Type*} (a : E → ℂ) (f : E → ℝ) :
    Summable (fun x : Function.support a ↦ ‖a x‖ * f x) ↔ Summable (fun x : E ↦ ‖a x‖ * f x) := by
  change Summable ((fun x : E ↦ ‖a x‖ * f x) ∘ Subtype.val) ↔ _
  rw [summable_subtype_iff_indicator]
  have hind : (Function.support a).indicator (fun x ↦ ‖a x‖ * f x) = fun x ↦ ‖a x‖ * f x := by
    ext x
    by_cases hx : x ∈ Function.support a
    · simp [Set.indicator_of_mem hx]
    · simp [Function.notMem_support.mp hx]
  rw [hind]

/-- The canonical total variation measure associated to an atomic mass function `a : E → ℂ`,
defined as the sum of weighted Dirac masses `∑_{x ∈ supp a} ‖a x‖ • δ_x`. -/
def discreteVariationMeasure {E : Type*} [MeasurableSpace E] (a : E → ℂ) : Measure E :=
  Measure.sum (fun x : Function.support a ↦ ENNReal.ofReal ‖a x‖ • Measure.dirac (x : E))

/-- Definitional unfolding of `MeasureTheory.discreteVariationMeasure`. -/
theorem discreteVariationMeasure_def {E : Type*} [MeasurableSpace E] (a : E → ℂ) :
    discreteVariationMeasure a =
      Measure.sum (fun x : Function.support a ↦ ENNReal.ofReal ‖a x‖ • Measure.dirac (x : E)) :=
  rfl

/-- Evaluation of `discreteVariationMeasure a` on a measurable set `s`. -/
theorem discreteVariationMeasure_apply {E : Type*} [MeasurableSpace E] (a : E → ℂ)
    {s : Set E} (hs : MeasurableSet s) :
    discreteVariationMeasure a s =
      ∑' x : Function.support a, s.indicator (fun y ↦ ENNReal.ofReal ‖a y‖) (x : E) := by
  rw [discreteVariationMeasure_def, Measure.sum_apply _ hs]
  congr 1 with x
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  by_cases hxs : (x : E) ∈ s
  · simp [Set.indicator_of_mem hxs]
  · simp [Set.indicator_of_notMem hxs]

/-- Evaluation of `discreteVariationMeasure a` on an arbitrary set `s` when `Function.support a` is
countable and singletons are measurable. -/
theorem discreteVariationMeasure_apply_of_countable {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] {a : E → ℂ} (ha : (Function.support a).Countable) (s : Set E) :
    discreteVariationMeasure a s =
      ∑' x : Function.support a, s.indicator (fun y ↦ ENNReal.ofReal ‖a y‖) (x : E) := by
  have : Countable (Function.support a) := ha.to_subtype
  rw [discreteVariationMeasure_def, Measure.sum_apply_of_countable]
  congr 1 with x
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply]
  by_cases hxs : (x : E) ∈ s
  · simp [Set.indicator_of_mem hxs]
  · simp [Set.indicator_of_notMem hxs]

/-- The total variation measure of a singleton `{x}` equals `ENNReal.ofReal ‖a x‖`. -/
@[simp]
theorem discreteVariationMeasure_singleton {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] (a : E → ℂ) (x : E) :
    discreteVariationMeasure a {x} = ENNReal.ofReal ‖a x‖ := by
  rw [discreteVariationMeasure_apply a (measurableSet_singleton x)]
  by_cases hx : x ∈ Function.support a
  · rw [tsum_eq_single (⟨x, hx⟩ : Function.support a)]
    · simp
    · intro y hy
      have hne : (y : E) ≠ x := fun h ↦ hy (Subtype.ext h)
      exact Set.indicator_of_notMem (by simpa using hne) _
  · rw [Function.notMem_support.mp hx, norm_zero, ENNReal.ofReal_zero]
    convert tsum_zero with y
    have hne : (y : E) ≠ x := fun h ↦ hx (h ▸ y.property)
    exact Set.indicator_of_notMem (by simpa using hne) _

/-- The total variation measure of the zero mass function is the zero measure. -/
@[simp]
theorem discreteVariationMeasure_zero {E : Type*} [MeasurableSpace E] :
    discreteVariationMeasure (0 : E → ℂ) = 0 := by
  rw [discreteVariationMeasure_def]
  have : IsEmpty (Function.support (0 : E → ℂ)) := by
    rw [Function.support_zero]
    infer_instance
  exact Measure.sum_of_isEmpty _

/-- On any bounded set `s`, the total variation measure of a discrete mass `a` is a finite sum over
`Function.support a ∩ s`. -/
theorem discreteVariationMeasure_eq_sum_of_isBounded {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [MeasurableSingletonClass E] {a : E → ℂ} (ha : HasDiscreteSupport a)
    {s : Set E} (hs : Bornology.IsBounded s) :
    discreteVariationMeasure a s =
      ∑ x ∈ (ha.inter_finite_of_isBounded hs).toFinset, ENNReal.ofReal ‖a x‖ := by
  classical
  rw [discreteVariationMeasure_apply_of_countable ha.countable s]
  rw [tsum_subtype (Function.support a) (s.indicator (fun y ↦ ENNReal.ofReal ‖a y‖))]
  rw [tsum_eq_sum (s := (ha.inter_finite_of_isBounded hs).toFinset)]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    obtain ⟨hxa, hxs⟩ := (ha.inter_finite_of_isBounded hs).mem_toFinset.mp hx
    simp [Set.indicator_of_mem hxa, Set.indicator_of_mem hxs]
  · intro x hx
    rw [(ha.inter_finite_of_isBounded hs).mem_toFinset, mem_inter_iff, not_and] at hx
    by_cases hxa : x ∈ Function.support a
    · simp [Set.indicator_of_mem hxa, Set.indicator_of_notMem (hx hxa)]
    · simp [Set.indicator_of_notMem hxa]

/-- Every bounded set has finite total variation measure for a discrete mass `a`. -/
theorem discreteVariationMeasure_lt_top_of_isBounded {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [MeasurableSingletonClass E] {a : E → ℂ} (ha : HasDiscreteSupport a)
    {s : Set E} (hs : Bornology.IsBounded s) :
    discreteVariationMeasure a s < ⊤ := by
  rw [discreteVariationMeasure_eq_sum_of_isBounded ha hs]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top

/-- On any bounded set `s`, the real total variation equals the finite sum of `‖a x‖` over
`Function.support a ∩ s`. -/
theorem toReal_discreteVariationMeasure_eq_sum_of_isBounded {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [MeasurableSingletonClass E] {a : E → ℂ} (ha : HasDiscreteSupport a)
    {s : Set E} (hs : Bornology.IsBounded s) :
    (discreteVariationMeasure a s).toReal =
      ∑ x ∈ (ha.inter_finite_of_isBounded hs).toFinset, ‖a x‖ := by
  rw [discreteVariationMeasure_eq_sum_of_isBounded ha hs,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_ofReal (norm_nonneg _)

/-- The total variation measure of an atomic mass with discrete support is locally finite. -/
theorem isLocallyFiniteMeasure_discreteVariationMeasure {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [MeasurableSingletonClass E] {a : E → ℂ} (ha : HasDiscreteSupport a) :
    IsLocallyFiniteMeasure (discreteVariationMeasure a) :=
  ⟨fun x ↦ ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one,
    discreteVariationMeasure_lt_top_of_isBounded ha Metric.isBounded_ball⟩⟩

/-- Lebesgue integral with respect to `discreteVariationMeasure a` for measurable `f : E → ℝ≥0∞`. -/
theorem lintegral_discreteVariationMeasure {E : Type*} [MeasurableSpace E] (a : E → ℂ)
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(discreteVariationMeasure a) =
      ∑' x : Function.support a, ENNReal.ofReal ‖a x‖ * f x := by
  rw [discreteVariationMeasure_def, lintegral_sum_measure]
  congr 1 with x
  rw [lintegral_smul_measure, lintegral_dirac' _ hf, smul_eq_mul]

/-- Bochner integrability with respect to `discreteVariationMeasure a` when `Function.support a` is
countable. -/
theorem integrable_discreteVariationMeasure_iff {E F : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [NormedAddCommGroup F] {a : E → ℂ}
    (ha : (Function.support a).Countable) {f : E → F} :
    Integrable f (discreteVariationMeasure a) ↔
      Summable (fun x : Function.support a ↦ ‖a x‖ * ‖f x‖) := by
  have : Countable (Function.support a) := ha.to_subtype
  rw [discreteVariationMeasure_def,
    integrable_sum_dirac_iff (fun _ ↦ ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (norm_nonneg _)]

/-- Bochner integral with respect to `discreteVariationMeasure a`. -/
theorem integral_discreteVariationMeasure {E F : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a : E → ℂ} {f : E → F} (hf : Integrable f (discreteVariationMeasure a)) :
    ∫ x, f x ∂(discreteVariationMeasure a) =
      ∑' x : Function.support a, ‖a x‖ • f x := by
  rw [discreteVariationMeasure_def, integral_sum_measure hf]
  congr 1 with x
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (norm_nonneg _)]

/-- Exact characterization of `Measure.HasTemperateGrowth` for `discreteVariationMeasure a`:
it holds if and only if `‖a x‖ * (1 + ‖x‖) ^ (-n)` is summable over `Function.support a` for some
natural number `n`. -/
theorem hasTemperateGrowth_discreteVariationMeasure_iff {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [MeasurableSingletonClass E] (a : E → ℂ) :
    (discreteVariationMeasure a).HasTemperateGrowth ↔
      ∃ n : ℕ, Summable (fun x : Function.support a ↦ ‖a x‖ * (1 + ‖(x : E)‖) ^ (-(n : ℝ))) := by
  constructor
  · rintro ⟨⟨n, hn⟩⟩
    refine ⟨n, ?_⟩
    rw [discreteVariationMeasure_def] at hn
    refine hn.summable_of_dirac.congr fun x ↦ ?_
    rw [ENNReal.toReal_ofReal (norm_nonneg _), Real.norm_of_nonneg (by positivity)]
  · rintro ⟨n, hn⟩
    have hsupp : Function.support
        (fun x : Function.support a ↦ ‖a x‖ * (1 + ‖(x : E)‖) ^ (-(n : ℝ))) = Set.univ := by
      ext x
      simp only [Function.mem_support, mem_univ, iff_true]
      exact (mul_pos (norm_pos_iff.mpr x.property) (by positivity)).ne'
    have hcount : Countable (Function.support a) := by
      have hc := hn.countable_support
      rw [hsupp] at hc
      exact Set.countable_univ_iff.mp hc
    refine ⟨⟨n, ?_⟩⟩
    rw [discreteVariationMeasure_def]
    refine integrable_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top) ?_
    refine hn.congr fun x ↦ ?_
    rw [ENNReal.toReal_ofReal (norm_nonneg _), Real.norm_of_nonneg (by positivity)]

/-- Any atomic mass function whose total variation measure has temperate growth automatically has
countable support. -/
theorem countable_support_of_hasTemperateGrowth {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [MeasurableSingletonClass E] (a : E → ℂ)
    [h : (discreteVariationMeasure a).HasTemperateGrowth] :
    (Function.support a).Countable := by
  obtain ⟨n, hn⟩ := (hasTemperateGrowth_discreteVariationMeasure_iff a).mp h
  have hsupp : Function.support
      (fun x : Function.support a ↦ ‖a x‖ * (1 + ‖(x : E)‖) ^ (-(n : ℝ))) = Set.univ := by
    ext x
    simp only [Function.mem_support, mem_univ, iff_true]
    exact (mul_pos (norm_pos_iff.mpr x.property) (by positivity)).ne'
  have hc := hn.countable_support
  rw [hsupp] at hc
  exact Set.countable_coe_iff.mp (Set.countable_univ_iff.mp hc)

/-- The zero discrete variation measure has temperate growth. -/
instance instHasTemperateGrowthDiscreteVariationMeasureZero {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] :
    (discreteVariationMeasure (0 : E → ℂ)).HasTemperateGrowth := by
  rw [discreteVariationMeasure_zero]
  infer_instance

/-- Pointwise sum preserves temperate growth of `discreteVariationMeasure`. -/
theorem hasTemperateGrowth_discreteVariationMeasure_add {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [MeasurableSingletonClass E] {a b : E → ℂ}
    [ha : (discreteVariationMeasure a).HasTemperateGrowth]
    [hb : (discreteVariationMeasure b).HasTemperateGrowth] :
    (discreteVariationMeasure (a + b)).HasTemperateGrowth := by
  rw [hasTemperateGrowth_discreteVariationMeasure_iff] at ha hb ⊢
  obtain ⟨n₁, hn₁⟩ := ha
  obtain ⟨n₂, hn₂⟩ := hb
  let n : ℕ := max n₁ n₂
  have h1 : Summable (fun x : E ↦ ‖a x‖ * (1 + ‖x‖) ^ (-(n : ℝ))) := by
    rw [← summable_subtype_support_norm_mul_iff]
    refine hn₁.of_nonneg_of_le (fun _ ↦ by positivity) fun x ↦ ?_
    gcongr
    · linarith [norm_nonneg (x : E)]
    · exact Nat.cast_le.mpr (le_max_left n₁ n₂)
  have h2 : Summable (fun x : E ↦ ‖b x‖ * (1 + ‖x‖) ^ (-(n : ℝ))) := by
    rw [← summable_subtype_support_norm_mul_iff]
    refine hn₂.of_nonneg_of_le (fun _ ↦ by positivity) fun x ↦ ?_
    gcongr
    · linarith [norm_nonneg (x : E)]
    · exact Nat.cast_le.mpr (le_max_right n₁ n₂)
  refine ⟨n, (summable_subtype_support_norm_mul_iff (a + b)
    (fun x : E ↦ (1 + ‖x‖) ^ (-(n : ℝ)))).mpr ?_⟩
  refine (h1.add h2).of_nonneg_of_le (fun _ ↦ by positivity) fun x ↦ ?_
  calc ‖(a + b) x‖ * (1 + ‖x‖) ^ (-(n : ℝ))
      ≤ (‖a x‖ + ‖b x‖) * (1 + ‖x‖) ^ (-(n : ℝ)) := by
        gcongr; exact norm_add_le (a x) (b x)
    _ = ‖a x‖ * (1 + ‖x‖) ^ (-(n : ℝ)) + ‖b x‖ * (1 + ‖x‖) ^ (-(n : ℝ)) := add_mul _ _ _

/-- Pointwise negation preserves temperate growth of `discreteVariationMeasure`. -/
theorem hasTemperateGrowth_discreteVariationMeasure_neg {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [MeasurableSingletonClass E] {a : E → ℂ}
    [ha : (discreteVariationMeasure a).HasTemperateGrowth] :
    (discreteVariationMeasure (-a)).HasTemperateGrowth := by
  rw [hasTemperateGrowth_discreteVariationMeasure_iff] at ha ⊢
  obtain ⟨n, hn⟩ := ha
  refine ⟨n, (summable_subtype_support_norm_mul_iff (-a)
    (fun x : E ↦ (1 + ‖x‖) ^ (-(n : ℝ)))).mpr ?_⟩
  simpa only [Pi.neg_apply, norm_neg] using
    (summable_subtype_support_norm_mul_iff a (fun x : E ↦ (1 + ‖x‖) ^ (-(n : ℝ)))).mp hn

/-- Scalar multiplication preserves temperate growth of `discreteVariationMeasure`. -/
theorem hasTemperateGrowth_discreteVariationMeasure_smul {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [MeasurableSingletonClass E] {a : E → ℂ}
    [ha : (discreteVariationMeasure a).HasTemperateGrowth] (c : ℂ) :
    (discreteVariationMeasure (c • a)).HasTemperateGrowth := by
  rw [hasTemperateGrowth_discreteVariationMeasure_iff] at ha ⊢
  obtain ⟨n, hn⟩ := ha
  refine ⟨n, (summable_subtype_support_norm_mul_iff (c • a)
    (fun x : E ↦ (1 + ‖x‖) ^ (-(n : ℝ)))).mpr ?_⟩
  have h := ((summable_subtype_support_norm_mul_iff a
    (fun x : E ↦ (1 + ‖x‖) ^ (-(n : ℝ)))).mp hn).mul_left ‖c‖
  simpa only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc] using h

private lemma schwartz_norm_le_one_add_rpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (φ : 𝓢(E, ℂ)) (x : E) :
    ‖φ x‖ ≤ (1 + ‖x‖) ^ (-(n : ℝ)) *
      (2 ^ n * ((Finset.Iic (n, 0)).sup (schwartzSeminormFamily ℂ E ℂ) φ)) := by
  have hpos : 0 < (1 + ‖x‖) ^ (n : ℝ) := by positivity
  rw [Real.rpow_neg (by positivity), ← div_eq_inv_mul, le_div_iff₀' hpos, Real.rpow_natCast]
  have hsup : (Finset.Iic (n, 0)).sup (schwartzSeminormFamily ℂ E ℂ) φ =
      (Finset.Iic (n, 0)).sup (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) φ := rfl
  rw [hsup]
  simpa only [norm_iteratedFDeriv_zero] using
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (n, 0)) (k := n) (n := 0)
      le_rfl le_rfl φ x

/-- If `discreteVariationMeasure a` has temperate growth, then `x ↦ ‖a x * φ x‖` is summable over
`Function.support a` for every Schwartz function `φ : 𝓢(E, ℂ)`. -/
theorem summable_norm_mul_schwartz_of_hasTemperateGrowth {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [MeasurableSingletonClass E] (a : E → ℂ)
    [h : (discreteVariationMeasure a).HasTemperateGrowth] (φ : 𝓢(E, ℂ)) :
    Summable (fun x : Function.support a ↦ ‖a x * φ x‖) := by
  obtain ⟨n, hn⟩ := (hasTemperateGrowth_discreteVariationMeasure_iff a).mp h
  let M : ℝ := 2 ^ n * ((Finset.Iic (n, 0)).sup (schwartzSeminormFamily ℂ E ℂ) φ)
  refine (hn.mul_right M).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun x ↦ ?_
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (schwartz_norm_le_one_add_rpow n φ x) (norm_nonneg _)

/-- If `discreteVariationMeasure a` has temperate growth, then `x ↦ a x * φ x` is summable over
`Function.support a` for every Schwartz function `φ : 𝓢(E, ℂ)`. -/
theorem summable_mul_schwartz_of_hasTemperateGrowth {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [MeasurableSingletonClass E] (a : E → ℂ)
    [h : (discreteVariationMeasure a).HasTemperateGrowth] (φ : 𝓢(E, ℂ)) :
    Summable (fun x : Function.support a ↦ a x * φ x) :=
  (summable_norm_mul_schwartz_of_hasTemperateGrowth a φ).of_norm

end VariationMeasure

/-! ### 3. Canonical tempered distribution -/

section TemperedDistributionSection

/-- The canonical tempered distribution `𝓢'(E, ℂ)` associated to an atomic mass function `a : E → ℂ`
whose total variation measure has temperate growth, acting on `φ : 𝓢(E, ℂ)` by
`∑' x : Function.support a, a x * φ x`. -/
def discreteToTemperedDistribution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSingletonClass E] (a : E → ℂ)
    [h : (discreteVariationMeasure a).HasTemperateGrowth] : 𝓢'(E, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _ <|
    SchwartzMap.mkCLMtoNormedSpace (𝕜 := ℂ) (fun φ : 𝓢(E, ℂ) ↦ ∑' x : Function.support a, a x * φ x)
      (fun φ ψ ↦ by
        simp only [add_apply, mul_add]
        exact (summable_mul_schwartz_of_hasTemperateGrowth a φ).tsum_add
          (summable_mul_schwartz_of_hasTemperateGrowth a ψ))
      (fun c φ ↦ by
        simp only [smul_apply, smul_eq_mul]
        calc ∑' x : Function.support a, a x * (c * φ x)
            = ∑' x : Function.support a, c * (a x * φ x) := by congr 1 with x; ring
          _ = c * ∑' x : Function.support a, a x * φ x := tsum_mul_left)
      (by
        obtain ⟨n, hn⟩ := (hasTemperateGrowth_discreteVariationMeasure_iff a).mp h
        refine ⟨Finset.Iic (n, 0),
          2 ^ n * ∑' x : Function.support a, ‖a x‖ * (1 + ‖(x : E)‖) ^ (-(n : ℝ)),
          mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity), fun φ ↦ ?_⟩
        let S : ℝ := (Finset.Iic (n, 0)).sup (schwartzSeminormFamily ℂ E ℂ) φ
        calc ‖∑' x : Function.support a, a x * φ x‖
            ≤ ∑' x : Function.support a, ‖a x * φ x‖ :=
              norm_tsum_le_tsum_norm (summable_norm_mul_schwartz_of_hasTemperateGrowth a φ)
          _ ≤ ∑' x : Function.support a,
                (‖a x‖ * (1 + ‖(x : E)‖) ^ (-(n : ℝ))) * (2 ^ n * S) := by
              refine (summable_norm_mul_schwartz_of_hasTemperateGrowth a φ).tsum_le_tsum
                (fun x ↦ ?_) (hn.mul_right (2 ^ n * S))
              rw [norm_mul, mul_assoc]
              exact mul_le_mul_of_nonneg_left (schwartz_norm_le_one_add_rpow n φ x) (norm_nonneg _)
          _ = (∑' x : Function.support a, ‖a x‖ * (1 + ‖(x : E)‖) ^ (-(n : ℝ))) * (2 ^ n * S) :=
              tsum_mul_right
          _ = 2 ^ n * (∑' x : Function.support a, ‖a x‖ * (1 + ‖(x : E)‖) ^ (-(n : ℝ))) * S := by
              ring)

/-- Evaluation of `discreteToTemperedDistribution a` on a Schwartz test function `φ`. -/
@[simp]
theorem discreteToTemperedDistribution_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSingletonClass E] (a : E → ℂ)
    [(discreteVariationMeasure a).HasTemperateGrowth] (φ : 𝓢(E, ℂ)) :
    discreteToTemperedDistribution a φ = ∑' x : Function.support a, a x * φ x :=
  rfl

/-- The tempered distribution of the zero mass function is `0`. -/
@[simp]
theorem discreteToTemperedDistribution_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSingletonClass E] :
    discreteToTemperedDistribution (0 : E → ℂ) = 0 := by
  ext φ
  simp

/-- Additivity of `discreteToTemperedDistribution`. -/
theorem discreteToTemperedDistribution_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSingletonClass E] {a b : E → ℂ}
    [(discreteVariationMeasure a).HasTemperateGrowth]
    [(discreteVariationMeasure b).HasTemperateGrowth]
    [(discreteVariationMeasure (a + b)).HasTemperateGrowth] :
    discreteToTemperedDistribution (a + b) =
      discreteToTemperedDistribution a + discreteToTemperedDistribution b := by
  ext φ
  rw [add_apply, discreteToTemperedDistribution_apply, discreteToTemperedDistribution_apply,
    discreteToTemperedDistribution_apply, tsum_subtype_support_mul, tsum_subtype_support_mul,
    tsum_subtype_support_mul]
  simp only [Pi.add_apply, add_mul]
  exact ((summable_subtype_support_mul_iff a φ).mp
    (summable_mul_schwartz_of_hasTemperateGrowth a φ)).tsum_add
    ((summable_subtype_support_mul_iff b φ).mp
      (summable_mul_schwartz_of_hasTemperateGrowth b φ))

/-- Homogeneity of `discreteToTemperedDistribution`. -/
theorem discreteToTemperedDistribution_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSingletonClass E] {a : E → ℂ}
    [(discreteVariationMeasure a).HasTemperateGrowth] (c : ℂ)
    [(discreteVariationMeasure (c • a)).HasTemperateGrowth] :
    discreteToTemperedDistribution (c • a) = c • discreteToTemperedDistribution a := by
  ext φ
  rw [smul_apply, smul_eq_mul, discreteToTemperedDistribution_apply,
    discreteToTemperedDistribution_apply, tsum_subtype_support_mul, tsum_subtype_support_mul]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact tsum_mul_left

/-- For a nonnegative real mass function `a`, `discreteToTemperedDistribution a` coincides with
`(discreteVariationMeasure a).toTemperedDistribution`. -/
theorem discreteToTemperedDistribution_eq_measure_toTemperedDistribution_of_nonneg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {a : E → ℂ} [(discreteVariationMeasure a).HasTemperateGrowth]
    (ha_nonneg : ∀ x : E, 0 ≤ (a x).re ∧ (a x).im = 0) :
    discreteToTemperedDistribution a = (discreteVariationMeasure a).toTemperedDistribution := by
  ext φ
  rw [discreteToTemperedDistribution_apply]
  change (∑' x : Function.support a, a x * φ x) = ∫ x, φ x ∂(discreteVariationMeasure a)
  rw [integral_discreteVariationMeasure (φ.integrable (μ := discreteVariationMeasure a))]
  congr 1 with x
  have hx : a x = (‖a x‖ : ℂ) := by
    have hre := (ha_nonneg x).1
    have him := (ha_nonneg x).2
    have hax : a x = ((a x).re : ℂ) := Complex.ext rfl (by simpa using him)
    rw [hax, Complex.norm_real, Real.norm_of_nonneg hre]
  rw [Complex.real_smul, ← hx]

/-- On a finite-dimensional real normed space, `discreteToTemperedDistribution` is injective on
mass functions with discrete support. -/
theorem discreteToTemperedDistribution_injective {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [MeasurableSingletonClass E]
    {a b : E → ℂ} (ha : HasDiscreteSupport a) (hb : HasDiscreteSupport b)
    [(discreteVariationMeasure a).HasTemperateGrowth]
    [(discreteVariationMeasure b).HasTemperateGrowth]
    (heq : discreteToTemperedDistribution a = discreteToTemperedDistribution b) :
    a = b := by
  ext x₀
  obtain ⟨r₁, hr₁, hsep₁⟩ := ha.exists_ball_inter_subset_singleton x₀
  obtain ⟨r₂, hr₂, hsep₂⟩ := hb.exists_ball_inter_subset_singleton x₀
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  obtain ⟨f, htsupp, hcpt, hsmooth, -, hfx₀⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (Metric.ball_mem_nhds x₀ hr)
  let g : E → ℂ := Complex.ofRealCLM ∘ f
  have hgcpt : HasCompactSupport g := hcpt.comp_left rfl
  have hgsmooth : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp (by simpa using hsmooth)
  let φ : 𝓢(E, ℂ) := hgcpt.toSchwartzMap hgsmooth
  have hφx₀ : φ x₀ = 1 := by simp [φ, g, hfx₀]
  have hφzero : ∀ y : E, y ∉ Metric.ball x₀ r → φ y = 0 := fun y hy ↦ by
    have hy' : y ∉ Function.support f := fun h ↦ hy (htsupp (subset_tsupport f h))
    simp [φ, g, Function.notMem_support.mp hy']
  have eval_eq : ∀ (c : E → ℂ) (_ : (discreteVariationMeasure c).HasTemperateGrowth),
      (Function.support c ∩ Metric.ball x₀ r ⊆ {x₀}) →
      discreteToTemperedDistribution c φ = c x₀ := fun c _ hsep ↦ by
    rw [discreteToTemperedDistribution_apply, tsum_subtype_support_mul, tsum_eq_single x₀]
    · rw [hφx₀, mul_one]
    · intro y hy
      by_cases hyc : y ∈ Function.support c
      · have hyball : y ∉ Metric.ball x₀ r := fun hmem ↦ hy (hsep ⟨hyc, hmem⟩)
        rw [hφzero y hyball, mul_zero]
      · rw [Function.notMem_support.mp hyc, zero_mul]
  have h1 := eval_eq a inferInstance (fun y ⟨hyc, hyr⟩ ↦
    hsep₁ ⟨hyc, Metric.ball_subset_ball (min_le_left _ _) hyr⟩)
  have h2 := eval_eq b inferInstance (fun y ⟨hyc, hyr⟩ ↦
    hsep₂ ⟨hyc, Metric.ball_subset_ball (min_le_right _ _) hyr⟩)
  have hpair := DFunLike.congr_fun heq φ
  rw [h1, h2] at hpair
  exact congrArg (fun z ↦ z) hpair

end TemperedDistributionSection

/-! ### 4. Discrete convolution and Fourier-series almost periodicity -/

section DiscreteConvolution

/-- Discrete convolution of an atomic mass function `a : E → ℂ` with a test function `φ : E → ℂ`,
defined by `(a * φ)(x) = ∑' y : Function.support a, a y * φ (x - y)`. -/
def discreteConv {E : Type*} [AddGroup E] (a : E → ℂ) (φ : E → ℂ) (x : E) : ℂ :=
  ∑' y : Function.support a, a y * φ (x - y)

/-- Definitional unfolding of `MeasureTheory.discreteConv`. -/
theorem discreteConv_def {E : Type*} [AddGroup E] (a φ : E → ℂ) :
    discreteConv a φ = fun x ↦ ∑' y : Function.support a, a y * φ (x - y) := rfl

/-- Pointwise evaluation formula for `MeasureTheory.discreteConv`. -/
@[grind =]
theorem discreteConv_apply {E : Type*} [AddGroup E] (a φ : E → ℂ) (x : E) :
    discreteConv a φ x = ∑' y : Function.support a, a y * φ (x - y) := rfl

/-- Convolution with the zero mass function vanishes identically. -/
@[simp]
theorem discreteConv_zero_left {E : Type*} [AddGroup E] (φ : E → ℂ) :
    discreteConv (0 : E → ℂ) φ = 0 := by
  ext x
  rw [discreteConv_apply]
  have : IsEmpty (Function.support (0 : E → ℂ)) := by
    rw [Function.support_zero]
    infer_instance
  simp

/-- Convolution with the zero test function vanishes identically. -/
@[simp]
theorem discreteConv_zero_right {E : Type*} [AddGroup E] (a : E → ℂ) :
    discreteConv a (0 : E → ℂ) = 0 := by
  ext x
  simp [discreteConv_apply]

/-- Right-additivity of `discreteConv` under summability of the two convolution series at `x`. -/
theorem discreteConv_add_right {E : Type*} [AddGroup E] (a φ ψ : E → ℂ) (x : E)
    (hφ : Summable (fun y : Function.support a ↦ a y * φ (x - y)))
    (hψ : Summable (fun y : Function.support a ↦ a y * ψ (x - y))) :
    discreteConv a (φ + ψ) x = discreteConv a φ x + discreteConv a ψ x := by
  simp only [discreteConv_apply, Pi.add_apply, mul_add]
  exact hφ.tsum_add hψ

/-- Right-subtraction of `discreteConv` under summability of the two convolution series at `x`. -/
theorem discreteConv_sub_right {E : Type*} [AddGroup E] (a φ ψ : E → ℂ) (x : E)
    (hφ : Summable (fun y : Function.support a ↦ a y * φ (x - y)))
    (hψ : Summable (fun y : Function.support a ↦ a y * ψ (x - y))) :
    discreteConv a (φ - ψ) x = discreteConv a φ x - discreteConv a ψ x := by
  simp only [discreteConv_apply, Pi.sub_apply, mul_sub]
  exact hφ.tsum_sub hψ

/-- Right-homogeneity of `discreteConv`. -/
theorem discreteConv_smul_right {E : Type*} [AddGroup E] (a φ : E → ℂ) (c : ℂ) (x : E) :
    discreteConv a (c • φ) x = c * discreteConv a φ x := by
  simp only [discreteConv_apply, Pi.smul_apply, smul_eq_mul]
  calc ∑' y : Function.support a, a y * (c * φ (x - y))
      = ∑' y : Function.support a, c * (a y * φ (x - y)) := by congr 1 with y; ring
    _ = c * ∑' y : Function.support a, a y * φ (x - y) := tsum_mul_left

/-- For a discrete mass `a` and compactly supported `φ`, `discreteConv a φ x` reduces to a finite
sum over `Function.support a ∩ (fun y ↦ x - y) ⁻¹' tsupport φ`. -/
theorem discreteConv_eq_sum_of_hasCompactSupport {E : Type*} [AddCommGroup E] [PseudoMetricSpace E]
    [ContinuousSub E] {a φ : E → ℂ} (ha : HasDiscreteSupport a) (hφ : HasCompactSupport φ)
    (x : E) :
    discreteConv a φ x =
      ∑ y ∈ (ha.finite_inter_preimage_tsupport hφ x).toFinset, a y * φ (x - y) := by
  classical
  rw [discreteConv_apply, tsum_subtype_support_mul (φ := fun y ↦ φ (x - y))]
  rw [tsum_eq_sum (s := (ha.finite_inter_preimage_tsupport hφ x).toFinset)]
  intro y hy
  rw [(ha.finite_inter_preimage_tsupport hφ x).mem_toFinset, mem_inter_iff, mem_preimage,
    not_and] at hy
  by_cases hya : y ∈ Function.support a
  · have hnot : x - y ∉ Function.support φ := fun h ↦ hy hya (subset_tsupport φ h)
    rw [Function.notMem_support.mp hnot, mul_zero]
  · rw [Function.notMem_support.mp hya, zero_mul]

/-- For a discrete mass `a` and compactly supported `φ`, the convolution summand at every `x` is
summable (having finite support). -/
theorem summable_discreteConv_of_hasCompactSupport {E : Type*} [AddCommGroup E]
    [PseudoMetricSpace E] [ContinuousSub E] {a φ : E → ℂ} (ha : HasDiscreteSupport a)
    (hφ : HasCompactSupport φ) (x : E) :
    Summable (fun y : Function.support a ↦ a y * φ (x - y)) := by
  refine summable_of_ne_finset_zero (s := (ha.finite_inter_preimage_tsupport hφ x).toFinset.preimage
    Subtype.val (Set.injOn_of_injective Subtype.val_injective)) fun y hy ↦ ?_
  rw [Finset.mem_preimage, (ha.finite_inter_preimage_tsupport hφ x).mem_toFinset, mem_inter_iff,
    mem_preimage, not_and] at hy
  have hnot : x - (y : E) ∉ Function.support φ := fun h ↦ hy y.property (subset_tsupport φ h)
  rw [Function.notMem_support.mp hnot, mul_zero]

private lemma norm_discreteConv_le_of_support_subset_ball {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [MeasurableSingletonClass E] {a φ : E → ℂ} (ha : HasDiscreteSupport a)
    {R C : ℝ} (hsupp : Function.support φ ⊆ Metric.ball (0 : E) R)
    (hbound : ∀ z : E, ‖φ z‖ ≤ C) (x : E) :
    ‖discreteConv a φ x‖ ≤ ((discreteVariationMeasure a) (Metric.ball x R)).toReal * C := by
  classical
  have hfin : (Function.support a ∩ Metric.ball x R).Finite := ha x R
  have heq : discreteConv a φ x = ∑ y ∈ hfin.toFinset, a y * φ (x - y) := by
    rw [discreteConv_apply, tsum_subtype_support_mul (φ := fun y ↦ φ (x - y))]
    rw [tsum_eq_sum (s := hfin.toFinset)]
    intro y hy
    rw [hfin.mem_toFinset, mem_inter_iff, not_and] at hy
    by_cases hya : y ∈ Function.support a
    · have hnot : x - y ∉ Function.support φ := fun h ↦ by
        have hball := hsupp h
        rw [Metric.mem_ball, dist_zero_right] at hball
        refine hy hya ?_
        rw [Metric.mem_ball, dist_eq_norm, ← norm_neg, neg_sub]
        exact hball
      rw [Function.notMem_support.mp hnot, mul_zero]
    · rw [Function.notMem_support.mp hya, zero_mul]
  rw [heq, toReal_discreteVariationMeasure_eq_sum_of_isBounded ha Metric.isBounded_ball,
    Finset.sum_mul]
  calc ‖∑ y ∈ hfin.toFinset, a y * φ (x - y)‖
      ≤ ∑ y ∈ hfin.toFinset, ‖a y * φ (x - y)‖ := norm_sum_le _ _
    _ ≤ ∑ y ∈ hfin.toFinset, ‖a y‖ * C := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hbound (x - y)) (norm_nonneg _)

private def reflectTranslateSchwartz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (φ : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (K := 1) (g := fun y : E ↦ x - y)
    ((Function.HasTemperateGrowth.const x).sub Function.HasTemperateGrowth.id')
    (fun y₁ y₂ ↦ by
      simp only [ENNReal.coe_one, one_mul, edist_dist, dist_eq_norm]
      have hsub : x - y₁ - (x - y₂) = -(y₁ - y₂) := by abel
      rw [hsub, norm_neg])
    φ

private lemma reflectTranslateSchwartz_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (φ : 𝓢(E, ℂ)) (y : E) :
    reflectTranslateSchwartz x φ y = φ (x - y) := rfl

private lemma fourierInv_reflectTranslateSchwartz {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (x : E) (φ : 𝓢(E, ℂ)) (ξ : E) :
    (𝓕⁻ (reflectTranslateSchwartz x φ)) ξ =
      (Real.fourierChar ⟪x, ξ⟫ : ℂ) * (𝓕 φ) ξ := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, SchwartzMap.fourier_coe, Real.fourier_eq]
  have hmp : MeasurePreserving (MeasurableEquiv.subLeft x) volume volume :=
    Measure.measurePreserving_sub_left volume x
  have hchg :
      ∫ y : E, (Real.fourierChar ⟪y, ξ⟫ : Circle) • (reflectTranslateSchwartz x φ) y =
        ∫ u : E, (Real.fourierChar ⟪x - u, ξ⟫ : Circle) • φ u := by
    have h1 := (hmp.integral_comp (MeasurableEquiv.subLeft x).measurableEmbedding
      (fun y : E ↦ (Real.fourierChar ⟪y, ξ⟫ : Circle) • (reflectTranslateSchwartz x φ) y)).symm
    refine h1.trans (integral_congr_ae (Eventually.of_forall fun u ↦ ?_))
    change (Real.fourierChar ⟪x - u, ξ⟫ : Circle) • φ (x - (x - u)) =
      (Real.fourierChar ⟪x - u, ξ⟫ : Circle) • φ u
    rw [sub_sub_cancel]
  rw [hchg, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  change ((Real.fourierChar ⟪x - u, ξ⟫ : ℂ) * φ u) =
    (Real.fourierChar ⟪x, ξ⟫ : ℂ) * ((Real.fourierChar (-⟪u, ξ⟫) : ℂ) * φ u)
  rw [inner_sub_left, sub_eq_add_neg, AddChar.map_add_eq_mul, Circle.coe_mul, mul_assoc]

/-- If `discreteVariationMeasure b` has temperate growth, then `ξ ↦ ‖b ξ * 𝓕 φ ξ‖` is summable
over `Function.support b` for every Schwartz function `φ : 𝓢(E, ℂ)`. -/
theorem summable_norm_mul_fourier_schwartz {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (b : E → ℂ) [(discreteVariationMeasure b).HasTemperateGrowth] (φ : 𝓢(E, ℂ)) :
    Summable (fun ξ : Function.support b ↦ ‖b ξ * (𝓕 φ) ξ‖) :=
  summable_norm_mul_schwartz_of_hasTemperateGrowth b (𝓕 φ)

/-- If `discreteVariationMeasure b` has temperate growth, then `ξ ↦ b ξ * 𝓕 φ ξ` is summable over
`Function.support b` for every Schwartz function `φ : 𝓢(E, ℂ)`. -/
theorem summable_mul_fourier_schwartz {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (b : E → ℂ) [(discreteVariationMeasure b).HasTemperateGrowth] (φ : 𝓢(E, ℂ)) :
    Summable (fun ξ : Function.support b ↦ b ξ * (𝓕 φ) ξ) :=
  summable_mul_schwartz_of_hasTemperateGrowth b (𝓕 φ)

/-- **Fourier inversion for discrete convolutions.** If `discreteToTemperedDistribution a` has
distributional Fourier transform `discreteToTemperedDistribution b`, then for every Schwartz test
function `φ : 𝓢(E, ℂ)` and every `x : E`, `discreteConv a φ x` expands as the absolutely
convergent Fourier series
`∑' ξ : Function.support b, (b ξ * 𝓕 φ ξ) * Real.fourierChar ⟪x, ξ⟫`. -/
theorem discreteConv_eq_tsum_fourierChar {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {a b : E → ℂ} [(discreteVariationMeasure a).HasTemperateGrowth]
    [(discreteVariationMeasure b).HasTemperateGrowth]
    (hF : 𝓕 (discreteToTemperedDistribution a) = discreteToTemperedDistribution b)
    (φ : 𝓢(E, ℂ)) (x : E) :
    discreteConv a φ x =
      ∑' ξ : Function.support b,
        (b ξ * (𝓕 φ) ξ) * (Real.fourierChar ⟪x, (ξ : E)⟫ : ℂ) := by
  let ψ : 𝓢(E, ℂ) := reflectTranslateSchwartz x φ
  have h1 : discreteConv a φ x = discreteToTemperedDistribution b (𝓕⁻ ψ) := by
    calc discreteConv a φ x
        = discreteToTemperedDistribution a ψ := rfl
      _ = discreteToTemperedDistribution a (𝓕 (𝓕⁻ ψ)) := by
          rw [FourierTransform.fourier_fourierInv_eq ψ]
      _ = (𝓕 (discreteToTemperedDistribution a)) (𝓕⁻ ψ) := rfl
      _ = discreteToTemperedDistribution b (𝓕⁻ ψ) := by rw [hF]
  rw [h1, discreteToTemperedDistribution_apply]
  refine tsum_congr fun ξ ↦ ?_
  rw [fourierInv_reflectTranslateSchwartz x φ ξ]
  ring

/-- **Meyer--Favorov Schwartz almost-periodicity theorem.** If `discreteToTemperedDistribution a`
has distributional Fourier transform `discreteToTemperedDistribution b`, then `discreteConv a φ`
is Bohr almost periodic for every Schwartz function `φ : 𝓢(E, ℂ)`. -/
theorem isBohrAlmostPeriodic_discreteConv_schwartz {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {a b : E → ℂ} [(discreteVariationMeasure a).HasTemperateGrowth]
    [(discreteVariationMeasure b).HasTemperateGrowth]
    (hF : 𝓕 (discreteToTemperedDistribution a) = discreteToTemperedDistribution b)
    (φ : 𝓢(E, ℂ)) :
    Fourier.IsBohrAlmostPeriodic (discreteConv a φ) := by
  have heq : discreteConv a φ =
      fun x ↦ ∑' ξ : Function.support b,
        (b ξ * (𝓕 φ) ξ) * (Real.fourierChar ⟪x, (ξ : E)⟫ : ℂ) :=
    funext (discreteConv_eq_tsum_fourierChar hF φ)
  rw [heq]
  exact Fourier.isBohrAlmostPeriodic_tsum_fourierChar
    (summable_norm_mul_fourier_schwartz b φ) (fun ξ : Function.support b ↦ (ξ : E))

/-- **Compactly supported continuous extension of Bohr almost periodicity.** If `a` has discrete
support, temperate variation, discrete temperate Fourier transform `b`, and translation-bounded
variation on balls, then `discreteConv a ψ` is Bohr almost periodic for every continuous compactly
supported function `ψ : E → ℂ`. -/
theorem isBohrAlmostPeriodic_discreteConv_of_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {a b : E → ℂ} (ha : HasDiscreteSupport a)
    [(discreteVariationMeasure a).HasTemperateGrowth]
    [(discreteVariationMeasure b).HasTemperateGrowth]
    (hF : 𝓕 (discreteToTemperedDistribution a) = discreteToTemperedDistribution b)
    (htbv : ∀ R : ℝ, ∃ M : ℝ, ∀ x : E,
      ((discreteVariationMeasure a) (Metric.ball x R)).toReal ≤ M)
    {ψ : E → ℂ} (hψ_cont : Continuous ψ) (hψ_cpt : HasCompactSupport ψ) :
    Fourier.IsBohrAlmostPeriodic (discreteConv a ψ) := by
  obtain ⟨R₀, hR₀⟩ := hψ_cpt.isCompact.isBounded.subset_ball (0 : E)
  let R : ℝ := max R₀ 0 + 1
  have hR_sub : tsupport ψ ⊆ Metric.ball (0 : E) R :=
    hR₀.trans (Metric.ball_subset_ball (by linarith [le_max_left R₀ 0]))
  let ρ : ℕ → ContDiffBump (0 : E) := fun n ↦
    { rIn := 1 / (2 * (n + 1 : ℝ))
      rOut := 1 / (n + 1 : ℝ)
      rIn_pos := by positivity
      rIn_lt_rOut := by
        have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        rw [div_lt_div_iff₀ (by positivity) hpos]
        linarith }
  let g : ℕ → E → ℂ := fun n ↦
    (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ
  have hg_smooth : ∀ n : ℕ, ContDiff ℝ ∞ (g n) := fun n ↦
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ n).contDiff_normed hψ_cont.locallyIntegrable
  have hg_cpt : ∀ n : ℕ, HasCompactSupport (g n) := fun n ↦
    (ρ n).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hψ_cpt
  let φ : ℕ → 𝓢(E, ℂ) := fun n ↦ (hg_cpt n).toSchwartzMap (hg_smooth n)
  have hφ_supp : ∀ n : ℕ, Function.support (g n - ψ) ⊆ Metric.ball (0 : E) (R + 1) := by
    intro n z hz
    have hmem : z ∈ Function.support (g n) ∪ Function.support ψ :=
      Function.support_sub (g n) ψ hz
    rcases hmem with hgn | hψz
    · have hconv := support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) hgn
      rw [Set.mem_add] at hconv
      obtain ⟨u, hu, v, hv, rfl⟩ := hconv
      rw [(ρ n).support_normed_eq, Metric.mem_ball, dist_zero_right] at hu
      have hv' : ‖v‖ < R := by
        simpa [Metric.mem_ball, dist_zero_right] using hR_sub (subset_tsupport ψ hv)
      have hrOut_le : (ρ n).rOut ≤ 1 := by
        change 1 / (n + 1 : ℝ) ≤ 1
        exact div_le_one_of_le₀ (by linarith) (by positivity)
      rw [Metric.mem_ball, dist_zero_right]
      exact (norm_add_le u v).trans_lt (by linarith)
    · exact Metric.ball_subset_ball (by linarith) (hR_sub (subset_tsupport ψ hψz))
  have huc : UniformContinuous ψ := hψ_cpt.uniformContinuous_of_continuous hψ_cont
  obtain ⟨M, hM⟩ := htbv (R + 1)
  let M' : ℝ := max M 0 + 1
  have hM'pos : 0 < M' := by positivity
  have hlim : TendstoUniformly (fun n ↦ discreteConv a (φ n)) (discreteConv a ψ) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    let ε' : ℝ := ε / (2 * M')
    have hε' : 0 < ε' := by positivity
    obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp huc ε' hε'
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδpos
    filter_upwards [Filter.eventually_ge_atTop N] with n hn x
    have hrOut_lt : (ρ n).rOut < δ := by
      change 1 / (n + 1 : ℝ) < δ
      exact lt_of_le_of_lt
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)) hN
    have hgn_dist : ∀ z : E, ‖(g n - ψ) z‖ ≤ ε' := fun z ↦ by
      rw [Pi.sub_apply, ← dist_eq_norm]
      refine (ρ n).dist_normed_convolution_le hψ_cont.aestronglyMeasurable fun y hy ↦ ?_
      exact (hδ ((Metric.mem_ball.mp hy).trans hrOut_lt)).le
    have hsub : discreteConv a (φ n) x - discreteConv a ψ x = discreteConv a (g n - ψ) x := by
      have hcoe : (φ n : E → ℂ) = g n := rfl
      rw [hcoe]
      exact (discreteConv_sub_right a (g n) ψ x
        (summable_discreteConv_of_hasCompactSupport ha (hg_cpt n) x)
        (summable_discreteConv_of_hasCompactSupport ha hψ_cpt x)).symm
    rw [dist_comm, dist_eq_norm, hsub]
    calc ‖discreteConv a (g n - ψ) x‖
        ≤ ((discreteVariationMeasure a) (Metric.ball x (R + 1))).toReal * ε' :=
          norm_discreteConv_le_of_support_subset_ball ha (hφ_supp n) hgn_dist x
      _ ≤ M' * ε' := by
          gcongr
          exact (hM x).trans ((le_max_left M 0).trans (by linarith))
      _ = ε / 2 := by
          dsimp only [ε']
          field_simp [hM'pos.ne']
      _ < ε := half_lt_self hε
  exact Fourier.isBohrAlmostPeriodic_of_tendstoUniformly hlim
    (Eventually.of_forall fun n ↦ isBohrAlmostPeriodic_discreteConv_schwartz hF (φ n))

/-- **Automatic translation-bounded variation for nonnegative discrete measures.** If `a` is
nonnegative real with discrete support and temperate variation, and its distributional Fourier
transform is also a discrete temperate measure `b`, then the total variation of `a` on balls
`Metric.ball x R` is uniformly bounded in `x` for every `R : ℝ`. -/
theorem exists_bound_discreteVariationMeasure_ball_of_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {a b : E → ℂ} (ha : HasDiscreteSupport a)
    [(discreteVariationMeasure a).HasTemperateGrowth]
    [(discreteVariationMeasure b).HasTemperateGrowth]
    (hF : 𝓕 (discreteToTemperedDistribution a) = discreteToTemperedDistribution b)
    (ha_nonneg : ∀ x : E, 0 ≤ (a x).re ∧ (a x).im = 0) (R : ℝ) :
    ∃ M : ℝ, ∀ x : E, ((discreteVariationMeasure a) (Metric.ball x R)).toReal ≤ M := by
  classical
  let R' : ℝ := max R 1
  have hR'pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  let ρ : ContDiffBump (0 : E) :=
    { rIn := R'
      rOut := R' + 1
      rIn_pos := hR'pos
      rIn_lt_rOut := by linarith }
  let g : E → ℂ := Complex.ofRealCLM ∘ ρ
  have hgcpt : HasCompactSupport g := ρ.hasCompactSupport.comp_left rfl
  have hgsmooth : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp ρ.contDiff
  let φ : 𝓢(E, ℂ) := hgcpt.toSchwartzMap hgsmooth
  have hbap : Fourier.IsBohrAlmostPeriodic (discreteConv a φ) :=
    isBohrAlmostPeriodic_discreteConv_schwartz hF φ
  obtain ⟨M, -, hM⟩ := hbap.exists_bound
  refine ⟨M, fun x ↦ ?_⟩
  have hfin_ball : (Function.support a ∩ Metric.ball x R).Finite := ha x R
  have hfin_supp : (Function.support a ∩ (fun y ↦ x - y) ⁻¹' tsupport (φ : E → ℂ)).Finite :=
    ha.finite_inter_preimage_tsupport hgcpt x
  have hsub : hfin_ball.toFinset ⊆ hfin_supp.toFinset := by
    intro y hy
    rw [hfin_ball.mem_toFinset] at hy
    rw [hfin_supp.mem_toFinset]
    refine ⟨hy.1, subset_tsupport (φ : E → ℂ) ?_⟩
    have hxy : x - y ∈ Metric.closedBall (0 : E) R' := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hdist : ‖x - y‖ < R := by
        have := Metric.mem_ball.mp hy.2
        rwa [dist_eq_norm, ← norm_neg, neg_sub] at this
      exact hdist.le.trans (le_max_left R 1)
    have hρ1 : ρ (x - y) = 1 := ρ.one_of_mem_closedBall hxy
    simp [Function.mem_support, φ, g, hρ1]
  have hre_term : ∀ y : E, (a y * φ (x - y)).re = ‖a y‖ * ρ (x - y) := fun y ↦ by
    have hre := (ha_nonneg y).1
    have him := (ha_nonneg y).2
    have hnorm : ‖a y‖ = (a y).re := by
      have hay : a y = ((a y).re : ℂ) := Complex.ext rfl (by simpa using him)
      rw [hay, Complex.norm_real, Real.norm_of_nonneg hre, Complex.ofReal_re]
    change (a y * (ρ (x - y) : ℂ)).re = ‖a y‖ * ρ (x - y)
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hnorm]
  have hφ_cpt : HasCompactSupport (φ : E → ℂ) := hgcpt
  have hle_re : ((discreteVariationMeasure a) (Metric.ball x R)).toReal ≤
      (discreteConv a φ x).re := by
    rw [toReal_discreteVariationMeasure_eq_sum_of_isBounded ha Metric.isBounded_ball,
      discreteConv_eq_sum_of_hasCompactSupport ha hφ_cpt x, Complex.re_sum]
    calc ∑ y ∈ hfin_ball.toFinset, ‖a y‖
        = ∑ y ∈ hfin_ball.toFinset, (a y * φ (x - y)).re := by
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          rw [hre_term y]
          have hxy : x - y ∈ Metric.closedBall (0 : E) R' := by
            rw [Metric.mem_closedBall, dist_zero_right]
            have hdist : ‖x - y‖ < R := by
              have := Metric.mem_ball.mp (hfin_ball.mem_toFinset.mp hy).2
              rwa [dist_eq_norm, ← norm_neg, neg_sub] at this
            exact hdist.le.trans (le_max_left R 1)
          rw [ρ.one_of_mem_closedBall hxy, mul_one]
      _ ≤ ∑ y ∈ hfin_supp.toFinset, (a y * φ (x - y)).re :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ ↦ by
            rw [hre_term y]
            exact mul_nonneg (norm_nonneg _) (ρ.nonneg' (x - y))
  exact hle_re.trans ((Complex.re_le_norm (discreteConv a φ x)).trans (hM x))

/-- For a nonnegative real discrete mass `a` with discrete temperate Fourier transform `b`,
`discreteConv a ψ` is Bohr almost periodic for every continuous compactly supported `ψ : E → ℂ`. -/
theorem isBohrAlmostPeriodic_discreteConv_of_hasCompactSupport_of_nonneg {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {a b : E → ℂ} (ha : HasDiscreteSupport a)
    [(discreteVariationMeasure a).HasTemperateGrowth]
    [(discreteVariationMeasure b).HasTemperateGrowth]
    (hF : 𝓕 (discreteToTemperedDistribution a) = discreteToTemperedDistribution b)
    (ha_nonneg : ∀ x : E, 0 ≤ (a x).re ∧ (a x).im = 0)
    {ψ : E → ℂ} (hψ_cont : Continuous ψ) (hψ_cpt : HasCompactSupport ψ) :
    Fourier.IsBohrAlmostPeriodic (discreteConv a ψ) :=
  isBohrAlmostPeriodic_discreteConv_of_hasCompactSupport ha hF
    (exists_bound_discreteVariationMeasure_ball_of_nonneg ha hF ha_nonneg) hψ_cont hψ_cpt

end DiscreteConvolution

/-! ### 5. Concrete nontrivial positive and negative witnesses -/

section Witnesses

/-- The canonical atomic mass function of the standard integer lattice `ℤ^d` inside
`EuclideanSpace ℝ (Fin d)`, assigning mass `1` to integer-coordinate points and `0` elsewhere. -/
def intLatticeMass (d : ℕ) : EuclideanSpace ℝ (Fin d) → ℂ :=
  (Set.range (fun z : Fin d → ℤ ↦ WithLp.toLp 2 (fun j ↦ (z j : ℝ)))).indicator (fun _ ↦ (1 : ℂ))

/-- Definitional unfolding of `MeasureTheory.intLatticeMass`. -/
theorem intLatticeMass_def (d : ℕ) :
    intLatticeMass d =
      (Set.range (fun z : Fin d → ℤ ↦ WithLp.toLp 2 (fun j ↦ (z j : ℝ)))).indicator
        (fun _ ↦ (1 : ℂ)) :=
  rfl

/-- The support of `intLatticeMass d` is precisely the embedded integer lattice `ℤ^d`. -/
theorem support_intLatticeMass (d : ℕ) :
    Function.support (intLatticeMass d) =
      Set.range (fun z : Fin d → ℤ ↦ WithLp.toLp 2 (fun j ↦ (z j : ℝ))) := by
  ext x
  rw [intLatticeMass_def, Function.mem_support]
  by_cases hx : x ∈ Set.range (fun z : Fin d → ℤ ↦ WithLp.toLp 2 (fun j ↦ (z j : ℝ)))
  · simp [hx]
  · simp [hx]

private lemma support_intLatticeMass_eq_span_basisFun (d : ℕ) :
    Function.support (intLatticeMass d) =
      (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ).toBasis) :
        Set (EuclideanSpace ℝ (Fin d))) := by
  rw [support_intLatticeMass]
  ext x
  simp only [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun, Set.mem_range]
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    ext i
    simp [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, Pi.single_apply]
  · rintro ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    ext i
    simp [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, Pi.single_apply]

/-- The integer-lattice Dirac comb `intLatticeMass d` has discrete support. -/
theorem hasDiscreteSupport_intLatticeMass (d : ℕ) :
    HasDiscreteSupport (intLatticeMass d) := by
  intro x r
  let emb : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ WithLp.toLp 2 (fun j ↦ (z j : ℝ))
  let B : Set (Fin d → ℤ) := {z : Fin d → ℤ | ∀ j, z j ∈ Set.Icc ⌊x j - r⌋ ⌈x j + r⌉}
  have hB : B.Finite := Set.Finite.pi' fun j ↦ Set.finite_Icc ⌊x j - r⌋ ⌈x j + r⌉
  refine (hB.image emb).subset ?_
  rintro y ⟨hy, hyball⟩
  rw [support_intLatticeMass] at hy
  obtain ⟨z, rfl⟩ := hy
  refine ⟨z, fun j ↦ ?_, rfl⟩
  have hcoord : |(z j : ℝ) - x j| < r := by
    have hnorm : ‖(emb z - x) j‖ ≤ ‖emb z - x‖ := PiLp.norm_apply_le (emb z - x) j
    have hlt : ‖emb z - x‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hyball
    simpa only [PiLp.sub_apply, Real.norm_eq_abs, emb] using hnorm.trans_lt hlt
  rw [abs_lt] at hcoord
  exact ⟨Int.floor_le_iff.mpr (by linarith), Int.le_ceil_iff.mpr (by linarith)⟩

/-- The total variation measure of the integer-lattice Dirac comb `intLatticeMass d` has temperate
growth. -/
instance instHasTemperateGrowthDiscreteVariationMeasureIntLatticeMass (d : ℕ) :
    (discreteVariationMeasure (intLatticeMass d)).HasTemperateGrowth := by
  let L := Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ).toBasis)
  have hrank : Module.finrank ℤ L = d := by
    rw [ZLattice.rank ℝ L, finrank_euclideanSpace_fin]
  have hsum : Summable (fun ℓ : L ↦ ((1 + ‖(ℓ : EuclideanSpace ℝ (Fin d))‖) ^ (d + 1))⁻¹) :=
    ZLattice.summable_one_add_norm_pow_inv L (r := d + 1) (by omega)
  have hsupp := support_intLatticeMass_eq_span_basisFun d
  let e : Function.support (intLatticeMass d) ≃ L :=
    Equiv.subtypeEquivRight fun x ↦ by rw [← SetLike.mem_coe, ← hsupp]
  rw [hasTemperateGrowth_discreteVariationMeasure_iff]
  refine ⟨d + 1, (e.summable_iff.mpr hsum).congr fun x ↦ ?_⟩
  have hx : intLatticeMass d x = 1 := by
    have hmem : (x : EuclideanSpace ℝ (Fin d)) ∈
        Set.range (fun z : Fin d → ℤ ↦ WithLp.toLp 2 (fun j ↦ (z j : ℝ))) := by
      simpa only [support_intLatticeMass] using x.property
    simp only [intLatticeMass_def, Set.indicator_of_mem hmem]
  change ((1 + ‖((e x : L) : EuclideanSpace ℝ (Fin d))‖) ^ (d + 1))⁻¹ =
    ‖intLatticeMass d x‖ * (1 + ‖(x : EuclideanSpace ℝ (Fin d))‖) ^ (-((d + 1 : ℕ) : ℝ))
  have hcoe : ((e x : L) : EuclideanSpace ℝ (Fin d)) = (x : EuclideanSpace ℝ (Fin d)) := rfl
  rw [hx, norm_one, one_mul, hcoe, Real.rpow_neg (by positivity), Real.rpow_natCast]

/-- **Poisson summation in tempered distributions.** The integer-lattice Dirac comb
`intLatticeMass d` is its own distributional Fourier transform. -/
theorem fourier_discreteToTemperedDistribution_intLatticeMass (d : ℕ) :
    𝓕 (discreteToTemperedDistribution (intLatticeMass d)) =
      discreteToTemperedDistribution (intLatticeMass d) := by
  let o := EuclideanSpace.basisFun (Fin d) ℝ
  let L := Submodule.span ℤ (Set.range o)
  have hsupp : Function.support (intLatticeMass d) = (L : Set (EuclideanSpace ℝ (Fin d))) := by
    simpa only [L, o, OrthonormalBasis.coe_toBasis] using
      support_intLatticeMass_eq_span_basisFun d
  let e : Function.support (intLatticeMass d) ≃ L :=
    Equiv.subtypeEquivRight fun x ↦ by rw [← SetLike.mem_coe, ← hsupp]
  have eval_comb : ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      discreteToTemperedDistribution (intLatticeMass d) ψ = ∑' ℓ : L, ψ ℓ := fun ψ ↦ by
    rw [discreteToTemperedDistribution_apply, ← e.tsum_eq]
    congr 1 with x
    have hmem : (x : EuclideanSpace ℝ (Fin d)) ∈
        Set.range (fun z : Fin d → ℤ ↦ WithLp.toLp 2 (fun j ↦ (z j : ℝ))) := by
      simpa only [support_intLatticeMass] using x.property
    have hx : intLatticeMass d x = 1 := by simp only [intLatticeMass_def, Set.indicator_of_mem hmem]
    have hcoe : ((e x : L) : EuclideanSpace ℝ (Fin d)) = (x : EuclideanSpace ℝ (Fin d)) := rfl
    rw [hcoe, hx, one_mul]
  ext φ
  rw [TemperedDistribution.fourier_apply, eval_comb (𝓕 φ), eval_comb φ]
  have hpois := SchwartzMap.tsum_eq_tsum_fourier_span_orthonormalBasis φ o 0
  simp only [zero_add, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one] at hpois
  exact hpois.symm

/-- Joint positive witness: convolving the `ℤ^d` Dirac comb with any continuous compactly supported
function produces a Bohr almost periodic function on `EuclideanSpace ℝ (Fin d)`. -/
theorem isBohrAlmostPeriodic_discreteConv_intLatticeMass_of_hasCompactSupport (d : ℕ)
    {ψ : EuclideanSpace ℝ (Fin d) → ℂ} (hψ_cont : Continuous ψ) (hψ_cpt : HasCompactSupport ψ) :
    Fourier.IsBohrAlmostPeriodic (discreteConv (intLatticeMass d) ψ) := by
  refine isBohrAlmostPeriodic_discreteConv_of_hasCompactSupport_of_nonneg
    (hasDiscreteSupport_intLatticeMass d)
    (fourier_discreteToTemperedDistribution_intLatticeMass d)
    (fun x ↦ ?_) hψ_cont hψ_cpt
  rw [intLatticeMass_def]
  by_cases hx : x ∈ Set.range (fun z : Fin d → ℤ ↦ WithLp.toLp 2 (fun j ↦ (z j : ℝ)))
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

/-- Negative witness: for `d ≥ 1`, the constant atomic mass function `1` on
`EuclideanSpace ℝ (Fin d)` does not have discrete support. -/
theorem not_hasDiscreteSupport_const_one (d : ℕ) (hd : 1 ≤ d) :
    ¬ HasDiscreteSupport (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℂ)) := by
  intro h
  have hfin : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1).Finite := by
    simpa [Function.support_const one_ne_zero] using h 0 1
  let i₀ : Fin d := ⟨0, hd⟩
  let f : ℕ → EuclideanSpace ℝ (Fin d) :=
    fun n ↦ ((1 / (n + 2 : ℝ)) : ℝ) • EuclideanSpace.single i₀ (1 : ℝ)
  have hinj : Function.Injective f := fun m n hmn ↦ by
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i₀) hmn
    simp only [f, PiLp.smul_apply, smul_eq_mul] at hcoord
    have h1 : (EuclideanSpace.single i₀ (1 : ℝ)) i₀ = 1 := by simp [EuclideanSpace.single]
    rw [h1, mul_one, mul_one] at hcoord
    have heq : (m + 2 : ℝ) = (n + 2 : ℝ) := by
      have hm : (m + 2 : ℝ) ≠ 0 := by positivity
      have hn : (n + 2 : ℝ) ≠ 0 := by positivity
      field_simp at hcoord
      linarith
    exact_mod_cast add_right_cancel heq
  have hsub : Set.range f ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_ball, dist_zero_right]
    simp only [f, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n + 2 : ℝ)),
      PiLp.norm_single, norm_one, mul_one]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  exact (Set.infinite_range_of_injective hinj) (hfin.subset hsub)

end Witnesses

end MeasureTheory

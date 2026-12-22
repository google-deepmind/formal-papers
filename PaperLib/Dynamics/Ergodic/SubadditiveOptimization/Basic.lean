module

public import PaperLib.Analysis.ErgodicDualityPrinciple.MeasureDuality
public import PaperLib.Topology.FixedPoint.ProbabilityMeasure
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

import Mathlib.Dynamics.Ergodic.Extreme
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral

/-!
# Foundations of Subadditive Ergodic Optimization on Compact Metric Spaces

Reusable foundational definitions and lemmas for subadditive ergodic optimization on a compact
metric Borel space `(X, T)`:

1. **Invariant and ergodic probability measures**: `Dynamics.invariantProbMeasures` and
   `Dynamics.ergodicProbMeasures`, pushforward and integral characterizations, weak-$*$ closedness
   and compactness, Prokhorov compactness and Lévy–Prokhorov metrizability/sequential compactness,
   Krylov–Bogoliubov nonemptiness, `ℝ≥0` and weak-$*$ convexity, and extreme-point identification.
2. **Subadditive sequences and extended integrals**: `Dynamics.IsSubadditiveSeq` and
   `Dynamics.uscIntegral`, Bochner coincidence on `C(X, ℝ)`, boundedness above, monotonicity,
   additivity, nonnegative scaling, `T`-invariance, affinity, and weak-$*$ upper semicontinuity.
3. **Subadditive limits and maximizing sets**: `Dynamics.tendsto_div_posSubadditive_ereal`
   (Fekete convergence in `EReal`), `Dynamics.subadditiveLimit`, weak-$*$ upper semicontinuity and
   affinity on invariant measures, `Dynamics.maxErgodicAvgOn`, `Dynamics.maximizingMeasuresOn`,
   `Dynamics.maxErgodicAvg`, `Dynamics.maximizingMeasures`, `Dynamics.uscMaximizingMeasuresOn`,
   and real-valued counterparts with `EReal` bridges.

## Main declarations

* `Dynamics.invariantProbMeasures`, `Dynamics.ergodicProbMeasures`,
  `Dynamics.isClosed_invariantProbMeasures`, `Dynamics.isCompact_invariantProbMeasures`,
  `Dynamics.nonempty_invariantProbMeasures`, `Dynamics.nonempty_ergodicProbMeasures`,
  `Dynamics.isCompact_probabilityMeasure_univ`,
  `Dynamics.isSeqCompact_of_isCompact_probabilityMeasure`,
  `Dynamics.convex_toMeasure_image_invariantProbMeasures`,
  `Dynamics.convex_toWeakDualBCF_image_invariantProbMeasures`,
  `Dynamics.mem_ergodicProbMeasures_iff_mem_extremePoints`.
* `Dynamics.IsSubadditiveSeq`, `Dynamics.uscIntegral`, `Dynamics.uscIntegral_coe_of_integrable`,
  `Dynamics.uscIntegral_coe_continuousMap`, `Dynamics.upperSemicontinuous_uscIntegral`.
* `Dynamics.tendsto_div_posSubadditive_ereal`, `Dynamics.subadditiveLimit`,
  `Dynamics.tendsto_subadditiveLimit`, `Dynamics.upperSemicontinuous_subadditiveLimit`,
  `Dynamics.subadditiveLimit_convex_combination`, `Dynamics.maxErgodicAvgOn`,
  `Dynamics.maximizingMeasuresOn`, `Dynamics.maxErgodicAvg`, `Dynamics.maximizingMeasures`,
  `Dynamics.uscMaximizingMeasuresOn`, `Dynamics.subadditiveLimitReal`,
  `Dynamics.maxErgodicAvgOnReal`, `Dynamics.maximizingMeasuresOnReal`,
  `Dynamics.maxErgodicAvgReal`, `Dynamics.maximizingMeasuresReal`.

## References

* Oliver Jenkinson, Yiwei Zhang, Hang Zhao, *The convergence-divergence criterion for the Mañé
  cohomology lemma and Livšic theorem*, arXiv:2610.32484 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Dynamics

/-! ### 1. Invariant and Ergodic Probability Measure Sets -/

section InvariantAndErgodic

variable {X : Type*} [MeasurableSpace X]

/-- The set of `T`-invariant Borel probability measures on `X`. -/
def invariantProbMeasures (T : X → X) : Set (ProbabilityMeasure X) :=
  {μ : ProbabilityMeasure X | MeasurePreserving T (μ : Measure X) (μ : Measure X)}

lemma invariantProbMeasures_def (T : X → X) :
    invariantProbMeasures T =
      {μ : ProbabilityMeasure X | MeasurePreserving T (μ : Measure X) (μ : Measure X)} :=
  rfl

@[simp, grind =]
lemma mem_invariantProbMeasures_iff {T : X → X} {μ : ProbabilityMeasure X} :
    μ ∈ invariantProbMeasures T ↔ MeasurePreserving T (μ : Measure X) (μ : Measure X) :=
  Iff.rfl

/-- For measurable `T`, `μ ∈ invariantProbMeasures T` iff `μ.map T = μ`. -/
theorem mem_invariantProbMeasures_iff_map_eq {T : X → X} (hT : Measurable T)
    {μ : ProbabilityMeasure X} : μ ∈ invariantProbMeasures T ↔ μ.map T = μ :=
  ⟨fun h ↦ ProbabilityMeasure.toMeasure_injective (by
    simpa only [ProbabilityMeasure.toMeasure_map] using h.map_eq),
    fun h ↦ ⟨hT, congrArg ProbabilityMeasure.toMeasure h⟩⟩

/-- The set of `T`-ergodic Borel probability measures on `X`. -/
def ergodicProbMeasures (T : X → X) : Set (ProbabilityMeasure X) :=
  {μ : ProbabilityMeasure X | Ergodic T (μ : Measure X)}

lemma ergodicProbMeasures_def (T : X → X) :
    ergodicProbMeasures T = {μ : ProbabilityMeasure X | Ergodic T (μ : Measure X)} :=
  rfl

@[simp, grind =]
lemma mem_ergodicProbMeasures_iff {T : X → X} {μ : ProbabilityMeasure X} :
    μ ∈ ergodicProbMeasures T ↔ Ergodic T (μ : Measure X) :=
  Iff.rfl

/-- Every ergodic probability measure is invariant. -/
theorem ergodicProbMeasures_subset_invariantProbMeasures (T : X → X) :
    ergodicProbMeasures T ⊆ invariantProbMeasures T :=
  fun _ h ↦ h.toMeasurePreserving

/-- `ℝ≥0`-convexity of the underlying measure image of `Dynamics.invariantProbMeasures`. -/
theorem convex_toMeasure_image_invariantProbMeasures (T : X → X) :
    Convex ℝ≥0 (((↑) : ProbabilityMeasure X → Measure X) '' invariantProbMeasures T) := by
  rintro _ ⟨μ₁, hμ₁, rfl⟩ _ ⟨μ₂, hμ₂, rfl⟩ a b _ _ hab
  let ν : ProbabilityMeasure X := ⟨a • (μ₁ : Measure X) + b • (μ₂ : Measure X), ⟨by
    simp only [Measure.coe_nnreal_smul_apply, add_apply, measure_univ, mul_one,
      ← ENNReal.coe_add, hab, ENNReal.coe_one]⟩⟩
  refine ⟨ν, ⟨hμ₁.measurable, ?_⟩, rfl⟩
  change (a • (μ₁ : Measure X) + b • (μ₂ : Measure X)).map T =
    a • (μ₁ : Measure X) + b • (μ₂ : Measure X)
  ext s hs
  simp [Measure.map_apply hμ₁.measurable hs, add_apply,
    hμ₁.measure_preimage hs.nullMeasurableSet, hμ₂.measure_preimage hs.nullMeasurableSet]

section Topological

variable [TopologicalSpace X]

/-- Weak-$*$ `ℝ`-convexity of `Dynamics.invariantProbMeasures` under `toWeakDualBCF`. -/
theorem convex_toWeakDualBCF_image_invariantProbMeasures [OpensMeasurableSpace X] (T : X → X) :
    Convex ℝ (ProbabilityMeasure.toWeakDualBCF '' invariantProbMeasures T) :=
  convex_image_toWeakDualBCF_of_convex_toMeasure (convex_toMeasure_image_invariantProbMeasures T)

/-- Integral characterization of `Dynamics.invariantProbMeasures` against all `g : X →ᵇ ℝ`. -/
theorem mem_invariantProbMeasures_iff_forall_integral_eq [HasOuterApproxClosed X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) {μ : ProbabilityMeasure X} :
    μ ∈ invariantProbMeasures T ↔
      ∀ g : X →ᵇ ℝ, ∫ x, g (T x) ∂(μ : Measure X) = ∫ x, g x ∂(μ : Measure X) := by
  refine ⟨fun hμ g ↦ ?_, fun hint ↦ ?_⟩
  · have h := integral_map hμ.measurable.aemeasurable
      (g.continuous.aestronglyMeasurable : AEStronglyMeasurable g ((μ : Measure X).map T))
    rw [hμ.map_eq] at h
    exact h.symm
  · refine ⟨hT.measurable, ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_⟩
    rw [integral_map hT.measurable.aemeasurable g.continuous.aestronglyMeasurable]
    exact hint g

/-- For continuous `T`, `Dynamics.invariantProbMeasures T` is weak-$*$ closed. -/
theorem isClosed_invariantProbMeasures [HasOuterApproxClosed X] [BorelSpace X] {T : X → X}
    (hT : Continuous T) : IsClosed (invariantProbMeasures T) := by
  rw [show invariantProbMeasures T = {μ : ProbabilityMeasure X | μ.map T = μ} by
    ext μ; exact mem_invariantProbMeasures_iff_map_eq hT.measurable]
  exact isClosed_eq (ProbabilityMeasure.continuous_map hT) continuous_id

/-- Weak-$*$ compactness of `Set.univ : Set (ProbabilityMeasure X)` via Prokhorov's theorem on a
compact Hausdorff Borel space. -/
theorem isCompact_probabilityMeasure_univ [CompactSpace X] [T2Space X] [BorelSpace X] :
    IsCompact (Set.univ : Set (ProbabilityMeasure X)) := by
  rw [(ProbabilityMeasure.toFiniteMeasure_isEmbedding X).isCompact_iff, Set.image_univ,
    ProbabilityMeasure.range_toFiniteMeasure]
  have hsub : {μ : FiniteMeasure X | μ.mass = 1} =
      {μ : FiniteMeasure X | μ.mass ≤ 1} ∩ {μ : FiniteMeasure X | μ.mass = 1} := by
    ext μ; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; exact ⟨fun h ↦ ⟨h.le, h⟩, And.right⟩
  rw [hsub]
  exact (isCompact_setOfPred_finiteMeasure_le_of_compactSpace X 1).inter_right
    (isClosed_eq (by fun_prop) continuous_const)

/-- Weak-$*$ compactness of `Dynamics.invariantProbMeasures T` on a compact Hausdorff Borel
space. -/
theorem isCompact_invariantProbMeasures [CompactSpace X] [T2Space X] [HasOuterApproxClosed X]
    [BorelSpace X] {T : X → X} (hT : Continuous T) :
    IsCompact (invariantProbMeasures T) :=
  isCompact_probabilityMeasure_univ.of_isClosed_subset (isClosed_invariantProbMeasures hT)
    (Set.subset_univ _)

/-- Krylov–Bogoliubov existence of an invariant probability measure on a nonempty compact
Hausdorff Borel space. -/
theorem nonempty_invariantProbMeasures [CompactSpace X] [T2Space X] [Nonempty X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) : (invariantProbMeasures T).Nonempty := by
  obtain ⟨μ, hμ_erg, -, hμ_prob⟩ :=
    MeasureTheory.exists_ergodic_regular_isProbabilityMeasure ⟨T, hT⟩
  exact ⟨⟨μ, hμ_prob⟩, hμ_erg.toMeasurePreserving⟩

/-- Krylov–Bogoliubov existence of an ergodic probability measure on a nonempty compact Hausdorff
Borel space. -/
theorem nonempty_ergodicProbMeasures [CompactSpace X] [T2Space X] [Nonempty X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) : (ergodicProbMeasures T).Nonempty := by
  obtain ⟨μ, hμ_erg, -, hμ_prob⟩ :=
    MeasureTheory.exists_ergodic_regular_isProbabilityMeasure ⟨T, hT⟩
  exact ⟨⟨μ, hμ_prob⟩, hμ_erg⟩

/-- Ergodic probability measures are precisely the extreme points of the weak-$*$ image of
`Dynamics.invariantProbMeasures T` in `WeakDual ℝ (X →ᵇ ℝ)`. -/
theorem mem_ergodicProbMeasures_iff_mem_extremePoints [HasOuterApproxClosed X] [BorelSpace X]
    {T : X → X} {μ : ProbabilityMeasure X} :
    μ ∈ ergodicProbMeasures T ↔
      μ.toWeakDualBCF ∈ Set.extremePoints ℝ
        (ProbabilityMeasure.toWeakDualBCF '' invariantProbMeasures T) := by
  rw [mem_ergodicProbMeasures_iff, Ergodic.iff_mem_extremePoints, mem_extremePoints_iff_left,
    mem_extremePoints_iff_left]
  refine ⟨fun ⟨⟨hmp, _⟩, hext⟩ ↦ ⟨⟨μ, hmp, rfl⟩, ?_⟩, fun ⟨⟨ν, hν, hνeq⟩, hext⟩ ↦ ?_⟩
  · rintro _ ⟨ν₁, hν₁, rfl⟩ _ ⟨ν₂, hν₂, rfl⟩ ⟨a, b, ha, hb, hab, hcomb⟩
    have hmeas : (ENNReal.ofReal a) • (ν₁ : Measure X) + (ENNReal.ofReal b) • (ν₂ : Measure X) =
        (μ : Measure X) := by
      have : IsFiniteMeasure (ENNReal.ofReal a • (ν₁ : Measure X) +
          ENNReal.ofReal b • (ν₂ : Measure X)) :=
        ⟨by simp [ENNReal.ofReal_lt_top]⟩
      apply ext_of_forall_integral_eq_of_IsFiniteMeasure
      intro f
      have h1 : Integrable f (ENNReal.ofReal a • (ν₁ : Measure X)) :=
        (BoundedContinuousFunction.integrable (ν₁ : Measure X) f).smul_measure ENNReal.ofReal_ne_top
      have h2 : Integrable f (ENNReal.ofReal b • (ν₂ : Measure X)) :=
        (BoundedContinuousFunction.integrable (ν₂ : Measure X) f).smul_measure ENNReal.ofReal_ne_top
      have hcf := DFunLike.congr_fun hcomb f
      change a * ∫ x, f x ∂(ν₁ : Measure X) + b * ∫ x, f x ∂(ν₂ : Measure X) =
        ∫ x, f x ∂(μ : Measure X) at hcf
      rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
        ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal hb.le, smul_eq_mul, smul_eq_mul, hcf]
    have hseg : (μ : Measure X) ∈ openSegment ℝ≥0∞ (ν₁ : Measure X) (ν₂ : Measure X) := by
      refine ⟨ENNReal.ofReal a, ENNReal.ofReal b, ENNReal.ofReal_pos.mpr ha,
        ENNReal.ofReal_pos.mpr hb, ?_, hmeas⟩
      rw [← ENNReal.ofReal_add ha.le hb.le, hab, ENNReal.ofReal_one]
    exact congrArg ProbabilityMeasure.toWeakDualBCF (ProbabilityMeasure.toMeasure_injective
      (hext (ν₁ : Measure X) ⟨hν₁, inferInstance⟩ (ν₂ : Measure X) ⟨hν₂, inferInstance⟩ hseg))
  · have hμeq : μ = ν := injective_toWeakDualBCF hνeq.symm
    subst hμeq
    refine ⟨⟨hν, inferInstance⟩, ?_⟩
    rintro m₁ ⟨hm₁, hm₁p⟩ m₂ ⟨hm₂, hm₂p⟩ ⟨a, b, ha, hb, hab, hcomb⟩
    have ha_top : a ≠ ⊤ := fun htop ↦ by simp [htop] at hab
    have hb_top : b ≠ ⊤ := fun htop ↦ by simp [htop] at hab
    let ν₁ : ProbabilityMeasure X := ⟨m₁, hm₁p⟩
    let ν₂ : ProbabilityMeasure X := ⟨m₂, hm₂p⟩
    have hseg : μ.toWeakDualBCF ∈ openSegment ℝ ν₁.toWeakDualBCF ν₂.toWeakDualBCF := by
      refine ⟨a.toReal, b.toReal, ENNReal.toReal_pos ha.ne' ha_top,
        ENNReal.toReal_pos hb.ne' hb_top, ?_, WeakDual.toStrongDual.injective ?_⟩
      · rw [← ENNReal.toReal_add ha_top hb_top, hab, ENNReal.toReal_one]
      · refine DFunLike.ext _ _ fun f ↦ ?_
        have h1 : Integrable f (a • m₁) :=
          (BoundedContinuousFunction.integrable m₁ f).smul_measure ha_top
        have h2 : Integrable f (b • m₂) :=
          (BoundedContinuousFunction.integrable m₂ f).smul_measure hb_top
        change a.toReal * (ν₁.toWeakDualBCF f) + b.toReal * (ν₂.toWeakDualBCF f) =
          μ.toWeakDualBCF f
        simp only [ProbabilityMeasure.toWeakDualBCF_apply]
        rw [← hcomb, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure]
        rfl
    have heq := injective_toWeakDualBCF
      (hext ν₁.toWeakDualBCF ⟨ν₁, hm₁, rfl⟩ ν₂.toWeakDualBCF ⟨ν₂, hm₂, rfl⟩ hseg)
    exact congrArg ProbabilityMeasure.toMeasure heq

end Topological

section MetricCompact

/-- Sequential compactness of any compact subset of `ProbabilityMeasure X` via the
Lévy–Prokhorov metrization homeomorphism `LevyProkhorov.probabilityMeasureHomeomorph`. -/
theorem isSeqCompact_of_isCompact_probabilityMeasure [MetricSpace X] [CompactSpace X]
    [BorelSpace X] {S : Set (ProbabilityMeasure X)} (hS : IsCompact S) :
    IsSeqCompact S := by
  let _ : TopologicalSpace.MetrizableSpace (ProbabilityMeasure X) :=
    LevyProkhorov.probabilityMeasureHomeomorph.isEmbedding.metrizableSpace
  exact hS.isSeqCompact

end MetricCompact

end InvariantAndErgodic

/-! ### 2. Subadditive Sequences and Extended Integrals of USC Functions -/

section SubadditiveAndUSCIntegral

/-- A sequence `f : ℕ → X → EReal` is subadditive under `T : X → X` if
`f (m + n) x ≤ f m (T^[n] x) + f n x` for all `m ≥ 1`, `n ≥ 1`, and `x : X`. -/
def IsSubadditiveSeq {X : Type*} (T : X → X) (f : ℕ → X → EReal) : Prop :=
  ∀ m n, 1 ≤ m → 1 ≤ n → ∀ x, f (m + n) x ≤ f m (T^[n] x) + f n x

lemma isSubadditiveSeq_def {X : Type*} (T : X → X) (f : ℕ → X → EReal) :
    IsSubadditiveSeq T f =
      (∀ m n, 1 ≤ m → 1 ≤ n → ∀ x, f (m + n) x ≤ f m (T^[n] x) + f n x) :=
  rfl

@[simp, grind =]
lemma isSubadditiveSeq_iff {X : Type*} {T : X → X} {f : ℕ → X → EReal} :
    IsSubadditiveSeq T f ↔
      ∀ m n, 1 ≤ m → 1 ≤ n → ∀ x, f (m + n) x ≤ f m (T^[n] x) + f n x :=
  Iff.rfl

section USCIntegral

variable {X : Type*} [MeasurableSpace X]

/-- Extended real integral of a function `f : X → EReal` against a probability measure `μ`,
defined as `∫⁺ f⁺ dμ - ∫⁺ f⁻ dμ`. When `f` is bounded above by a real constant (in particular
for upper semicontinuous functions on compact spaces with values in `ℝ ∪ {-∞}`), the positive
part is finite so no `⊤ - ⊤` indeterminacy occurs. -/
noncomputable def uscIntegral (μ : ProbabilityMeasure X) (f : X → EReal) : EReal :=
  ((∫⁻ x, (f x).toENNReal ∂(μ : Measure X) : ℝ≥0∞) : EReal) -
    ((∫⁻ x, (-f x).toENNReal ∂(μ : Measure X) : ℝ≥0∞) : EReal)

lemma uscIntegral_def (μ : ProbabilityMeasure X) (f : X → EReal) :
    uscIntegral μ f =
      ((∫⁻ x, (f x).toENNReal ∂(μ : Measure X) : ℝ≥0∞) : EReal) -
        ((∫⁻ x, (-f x).toENNReal ∂(μ : Measure X) : ℝ≥0∞) : EReal) :=
  rfl

/-- On any integrable real-valued function `g : X → ℝ`, `uscIntegral` coincides with the Bochner
integral `(∫ x, g x ∂μ : EReal)`. -/
theorem uscIntegral_coe_of_integrable (μ : ProbabilityMeasure X) {g : X → ℝ}
    (hg : Integrable g (μ : Measure X)) :
    uscIntegral μ (fun x ↦ (g x : EReal)) = ((∫ x, g x ∂(μ : Measure X) : ℝ) : EReal) := by
  have hle_enorm : ∀ x : X, ENNReal.ofReal (g x) ≤ ‖g x‖ₑ := fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hpos_ne : ∫⁻ x, ENNReal.ofReal (g x) ∂(μ : Measure X) ≠ ⊤ :=
    ((lintegral_mono hle_enorm).trans_lt hg.2).ne
  have hneg_ne : ∫⁻ x, ENNReal.ofReal (-g x) ∂(μ : Measure X) ≠ ⊤ :=
    ((lintegral_mono fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal ((neg_le_abs (g x)).trans_eq (abs_neg (g x)).symm)).trans_lt
      hg.neg.2).ne
  rw [uscIntegral_def]
  simp only [EReal.real_coe_toENNReal, ← EReal.coe_neg]
  rw [← EReal.coe_ennreal_toReal hpos_ne, ← EReal.coe_ennreal_toReal hneg_ne, ← EReal.coe_sub,
    ← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg]

/-- On a compact Borel space, `uscIntegral` of a continuous function `g : C(X, ℝ)` coincides with
its Bochner integral `(∫ x, g x ∂μ : EReal)`. -/
@[simp]
theorem uscIntegral_coe_continuousMap [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure X) (g : C(X, ℝ)) :
    uscIntegral μ (fun x ↦ (g x : EReal)) = ((∫ x, g x ∂(μ : Measure X) : ℝ) : EReal) :=
  uscIntegral_coe_of_integrable μ (MeasureTheory.integrable_continuousMap g)

omit [MeasurableSpace X] in
/-- Every upper semicontinuous function `f : X → EReal` with `∀ x, f x ≠ ⊤` on a compact space
is bounded above by a nonnegative real constant `M`. -/
theorem exists_nonneg_bound_of_upperSemicontinuous [TopologicalSpace X] [CompactSpace X]
    {f : X → EReal} (hf : UpperSemicontinuous f) (hntop : ∀ x, f x ≠ ⊤) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, f x ≤ (M : EReal) := by
  rcases isEmpty_or_nonempty X with hEmpty | _
  · exact ⟨0, le_rfl, fun x ↦ hEmpty.elim x⟩
  · obtain ⟨x₀, -, hmax⟩ :=
      (hf.upperSemicontinuousOn Set.univ).exists_isMaxOn Set.univ_nonempty isCompact_univ
    by_cases hbot : f x₀ = ⊥
    · refine ⟨0, le_rfl, fun x ↦ ?_⟩
      exact ((hmax (Set.mem_univ x)).trans_eq hbot).trans bot_le
    · refine ⟨max (f x₀).toReal 0, le_max_right _ _, fun x ↦ ?_⟩
      have h1 : f x ≤ f x₀ := hmax (Set.mem_univ x)
      have h2 : f x₀ = ((f x₀).toReal : EReal) := (EReal.coe_toReal (hntop x₀) hbot).symm
      exact h1.trans (h2 ▸ EReal.coe_le_coe_iff.mpr (le_max_left _ _))

private lemma lintegral_toENNReal_le_ofReal (μ : ProbabilityMeasure X) {f : X → EReal} {M : ℝ}
    (hbd : ∀ x, f x ≤ (M : EReal)) :
    ∫⁻ x, (f x).toENNReal ∂(μ : Measure X) ≤ ENNReal.ofReal (max M 0) := by
  calc ∫⁻ x, (f x).toENNReal ∂(μ : Measure X)
      ≤ ∫⁻ _ : X, ENNReal.ofReal (max M 0) ∂(μ : Measure X) := by
        refine lintegral_mono fun x ↦ ?_
        have h1 := EReal.toENNReal_le_toENNReal
          ((hbd x).trans (EReal.coe_le_coe_iff.mpr (le_max_left M 0)))
        simpa only [EReal.real_coe_toENNReal] using h1
    _ = ENNReal.ofReal (max M 0) := by simp

private lemma lintegral_toENNReal_ne_top (μ : ProbabilityMeasure X) {f : X → EReal} {M : ℝ}
    (hbd : ∀ x, f x ≤ (M : EReal)) : ∫⁻ x, (f x).toENNReal ∂(μ : Measure X) ≠ ⊤ :=
  ((lintegral_toENNReal_le_ofReal μ hbd).trans_lt ENNReal.ofReal_lt_top).ne

private lemma toENNReal_sub_add_toENNReal {M : ℝ} (hM : 0 ≤ M) {y : EReal}
    (hy : y ≤ (M : EReal)) :
    ((M : EReal) - y).toENNReal + y.toENNReal = ENNReal.ofReal M + (-y).toENNReal := by
  induction y with
  | bot => simp
  | top => exact absurd (top_le_iff.mp hy) (EReal.coe_ne_top M)
  | coe r =>
    have hr : r ≤ M := EReal.coe_le_coe_iff.mp hy
    rw [← EReal.coe_sub, ← EReal.coe_neg]
    simp only [EReal.real_coe_toENNReal]
    by_cases hr0 : 0 ≤ r
    · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hr0), add_zero,
        ← ENNReal.ofReal_add (sub_nonneg.mpr hr) hr0]
      simp
    · push Not at hr0
      rw [ENNReal.ofReal_of_nonpos hr0.le, add_zero,
        ← ENNReal.ofReal_add hM (neg_nonneg.mpr hr0.le), sub_eq_add_neg]

private lemma ereal_sub_ennreal_eq_sub {M : ℝ} (hM : 0 ≤ M) (I J R : ℝ≥0∞) (hI : I ≠ ⊤)
    (hsum : R + I = ENNReal.ofReal M + J) :
    (I : EReal) - (J : EReal) = (M : EReal) - (R : EReal) := by
  rcases eq_or_ne J ⊤ with rfl | hJ
  · have hR : R = ⊤ := by
      have : R + I = ⊤ := by rw [hsum]; simp
      rcases ENNReal.add_eq_top.mp this with rfl | hItop
      · rfl
      · exact absurd hItop hI
    subst hR
    simp [EReal.sub_top]
  · have hR : R ≠ ⊤ := by
      intro hRtop
      have : ENNReal.ofReal M + J = ⊤ := by rw [← hsum, hRtop]; simp
      rcases ENNReal.add_eq_top.mp this with hMtop | hJtop
      · exact ENNReal.ofReal_ne_top hMtop
      · exact hJ hJtop
    rw [← EReal.coe_ennreal_toReal hI, ← EReal.coe_ennreal_toReal hJ,
      ← EReal.coe_ennreal_toReal hR, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    have hreal := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add hR hI, ENNReal.toReal_add ENNReal.ofReal_ne_top hJ,
      ENNReal.toReal_ofReal hM] at hreal
    linarith

/-- Shifted nonnegative-residual representation of `Dynamics.uscIntegral` for any measurable
function bounded above by `M ≥ 0`. -/
theorem uscIntegral_eq_sub_lintegral {μ : ProbabilityMeasure X} {f : X → EReal}
    (hf : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ x, f x ≤ (M : EReal)) :
    uscIntegral μ f =
      (M : EReal) - ((∫⁻ x, ((M : EReal) - f x).toENNReal ∂(μ : Measure X) : ℝ≥0∞) : EReal) := by
  have hm1 : Measurable (fun x ↦ ((M : EReal) - f x).toENNReal) :=
    (measurable_const.sub hf).ereal_toENNReal
  have hsum : ∫⁻ x, ((M : EReal) - f x).toENNReal ∂(μ : Measure X) +
      ∫⁻ x, (f x).toENNReal ∂(μ : Measure X) =
      ENNReal.ofReal M + ∫⁻ x, (-f x).toENNReal ∂(μ : Measure X) := by
    rw [← lintegral_add_left hm1]
    simp_rw [toENNReal_sub_add_toENNReal hM (hbd _)]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  exact ereal_sub_ennreal_eq_sub hM _ _ _ (lintegral_toENNReal_ne_top μ hbd) hsum

/-- If `f ≤ M` everywhere for `M : ℝ`, then `uscIntegral μ f ≤ (M : EReal)`. -/
theorem uscIntegral_le_of_forall_le (μ : ProbabilityMeasure X) {f : X → EReal} {M : ℝ}
    (hbd : ∀ x, f x ≤ (M : EReal)) : uscIntegral μ f ≤ (M : EReal) := by
  have hpos_le : ((∫⁻ x, (f x).toENNReal ∂(μ : Measure X) : ℝ≥0∞) : EReal) ≤
      ((max M 0 : ℝ) : EReal) := by
    have h1 := EReal.coe_ennreal_le_coe_ennreal_iff.mpr (lintegral_toENNReal_le_ofReal μ hbd)
    simpa [EReal.coe_ennreal_ofReal] using h1
  have hneg_nonneg : (0 : EReal) ≤ ((∫⁻ x, (-f x).toENNReal ∂(μ : Measure X) : ℝ≥0∞) : EReal) :=
    EReal.coe_ennreal_nonneg _
  by_cases hM : 0 ≤ M
  · rw [max_eq_left hM] at hpos_le
    rw [uscIntegral_def]
    exact (EReal.sub_le_sub hpos_le hneg_nonneg).trans (by simp)
  · push Not at hM
    have hneg_ge : ENNReal.ofReal (-M) ≤ ∫⁻ x, (-f x).toENNReal ∂(μ : Measure X) := by
      calc ENNReal.ofReal (-M) = ∫⁻ _ : X, ENNReal.ofReal (-M) ∂(μ : Measure X) := by simp
        _ ≤ ∫⁻ x, (-f x).toENNReal ∂(μ : Measure X) :=
          lintegral_mono fun x ↦ by
            have hx : ((-M : ℝ) : EReal) ≤ -f x := by
              rw [EReal.coe_neg]; exact EReal.neg_le_neg_iff.mpr (hbd x)
            simpa only [EReal.real_coe_toENNReal] using EReal.toENNReal_le_toENNReal hx
    have h0 : ∫⁻ x, (f x).toENNReal ∂(μ : Measure X) = 0 := by
      rw [← nonpos_iff_eq_zero]
      calc ∫⁻ x, (f x).toENNReal ∂(μ : Measure X)
          ≤ ∫⁻ _ : X, (0 : ℝ≥0∞) ∂(μ : Measure X) :=
            lintegral_mono fun x ↦ (EReal.toENNReal_of_nonpos
              ((hbd x).trans (EReal.coe_le_coe_iff.mpr hM.le))).le
        _ = 0 := by simp
    rw [uscIntegral_def, h0, EReal.coe_ennreal_zero, zero_sub]
    have hle : ((ENNReal.ofReal (-M) : ℝ≥0∞) : EReal) ≤
        ((∫⁻ x, (-f x).toENNReal ∂(μ : Measure X) : ℝ≥0∞) : EReal) :=
      EReal.coe_ennreal_le_coe_ennreal_iff.mpr hneg_ge
    calc -((∫⁻ x, (-f x).toENNReal ∂(μ : Measure X) : ℝ≥0∞) : EReal)
        ≤ -((ENNReal.ofReal (-M) : ℝ≥0∞) : EReal) := EReal.neg_le_neg_iff.mpr hle
      _ = (M : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left (neg_nonneg.mpr hM.le), EReal.coe_neg, neg_neg]

/-- `uscIntegral μ f ≠ ⊤` whenever `f` is bounded above by a real constant. -/
theorem uscIntegral_ne_top (μ : ProbabilityMeasure X) {f : X → EReal} {M : ℝ}
    (hbd : ∀ x, f x ≤ (M : EReal)) : uscIntegral μ f ≠ ⊤ :=
  ((uscIntegral_le_of_forall_le μ hbd).trans_lt (EReal.coe_lt_top M)).ne

/-- Monotonicity of `uscIntegral` when the upper function is bounded above by a real constant. -/
theorem uscIntegral_mono (μ : ProbabilityMeasure X) {f g : X → EReal} {M : ℝ}
    (hbd : ∀ x, g x ≤ (M : EReal)) (hfg : ∀ x, f x ≤ g x) :
    uscIntegral μ f ≤ uscIntegral μ g := by
  have _ := lintegral_toENNReal_ne_top μ hbd
  rw [uscIntegral_def, uscIntegral_def]
  exact EReal.sub_le_sub
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (lintegral_mono fun x ↦ EReal.toENNReal_le_toENNReal (hfg x)))
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (lintegral_mono fun x ↦ EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (hfg x))))

private lemma ereal_add_sub_comm {M₁ M₂ : ℝ} {A B : EReal} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ((M₁ + M₂ : ℝ) : EReal) - (A + B) = ((M₁ : EReal) - A) + ((M₂ : EReal) - B) := by
  induction A with
  | bot => exact absurd hA (by simp)
  | top =>
    have hB_bot : B ≠ ⊥ := fun h ↦ by simp [h] at hB
    rw [EReal.top_add_of_ne_bot hB_bot, EReal.sub_top, EReal.sub_top, EReal.bot_add]
  | coe a =>
    induction B with
    | bot => exact absurd hB (by simp)
    | top =>
      rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot a), EReal.sub_top, EReal.sub_top,
        EReal.add_bot]
    | coe b => norm_cast; ring

/-- Additivity of `uscIntegral` on measurable functions bounded above by real constants. -/
theorem uscIntegral_add (μ : ProbabilityMeasure X) {f g : X → EReal}
    (hf : Measurable f) (hg : Measurable g) {M₁ M₂ : ℝ}
    (hM₁ : ∀ x, f x ≤ (M₁ : EReal)) (hM₂ : ∀ x, g x ≤ (M₂ : EReal)) :
    uscIntegral μ (fun x ↦ f x + g x) = uscIntegral μ f + uscIntegral μ g := by
  let M₁' := max M₁ 0
  let M₂' := max M₂ 0
  have h1 : ∀ x, f x ≤ (M₁' : EReal) := fun x ↦
    (hM₁ x).trans (EReal.coe_le_coe_iff.mpr (le_max_left _ _))
  have h2 : ∀ x, g x ≤ (M₂' : EReal) := fun x ↦
    (hM₂ x).trans (EReal.coe_le_coe_iff.mpr (le_max_left _ _))
  have h12 : ∀ x, (fun y ↦ f y + g y) x ≤ ((M₁' + M₂' : ℝ) : EReal) := fun x ↦ by
    rw [EReal.coe_add]; exact add_le_add (h1 x) (h2 x)
  have hfg : Measurable (fun x ↦ f x + g x) := hf.add hg
  rw [uscIntegral_eq_sub_lintegral hfg (by positivity) h12,
    uscIntegral_eq_sub_lintegral hf (le_max_right _ _) h1,
    uscIntegral_eq_sub_lintegral hg (le_max_right _ _) h2]
  have hnonneg_sub : ∀ {M : ℝ} {y : EReal}, y ≤ (M : EReal) → 0 ≤ (M : EReal) - y := by
    intro M y hy
    induction y with
    | bot => simp
    | top => exact absurd (top_le_iff.mp hy) (EReal.coe_ne_top M)
    | coe r => norm_cast; exact sub_nonneg.mpr (EReal.coe_le_coe_iff.mp hy)
  have hres : ∀ x, ((M₁' + M₂' : ℝ) : EReal) - (f x + g x) =
      ((M₁' : EReal) - f x) + ((M₂' : EReal) - g x) := fun x ↦ by
    have hfx_top : f x ≠ ⊤ := ((h1 x).trans_lt (EReal.coe_lt_top _)).ne
    have hgx_top : g x ≠ ⊤ := ((h2 x).trans_lt (EReal.coe_lt_top _)).ne
    rcases eq_or_ne (f x) ⊥ with hfb | hfb
    · have hnb : (M₂' : EReal) - g x ≠ ⊥ := fun hb ↦ by
        have := (hnonneg_sub (h2 x)).trans_eq hb
        simp at this
      simp [hfb, EReal.bot_add, EReal.top_add_of_ne_bot hnb]
    · rcases eq_or_ne (g x) ⊥ with hgb | hgb
      · have hnb : (M₁' : EReal) - f x ≠ ⊥ := fun hb ↦ by
          have := (hnonneg_sub (h1 x)).trans_eq hb
          simp at this
        simp [hgb, EReal.add_bot, EReal.add_top_of_ne_bot hnb]
      · rw [← EReal.coe_toReal hfx_top hfb, ← EReal.coe_toReal hgx_top hgb]
        norm_cast; ring
  have hres_enn : ∀ x, (((M₁' + M₂' : ℝ) : EReal) - (f x + g x)).toENNReal =
      ((M₁' : EReal) - f x).toENNReal + ((M₂' : EReal) - g x).toENNReal := fun x ↦ by
    rw [hres x]
    exact EReal.toENNReal_add (hnonneg_sub (h1 x)) (hnonneg_sub (h2 x))
  simp_rw [hres_enn]
  have hm1 : Measurable (fun x ↦ ((M₁' : EReal) - f x).toENNReal) :=
    (measurable_const.sub hf).ereal_toENNReal
  rw [lintegral_add_left hm1, EReal.coe_ennreal_add]
  exact ereal_add_sub_comm (EReal.coe_ennreal_nonneg _) (EReal.coe_ennreal_nonneg _)

/-- Scaling of `uscIntegral` by a nonnegative real scalar `c`. -/
theorem uscIntegral_const_mul (μ : ProbabilityMeasure X) {c : ℝ} (hc : 0 ≤ c) {f : X → EReal}
    {M : ℝ} (hbd : ∀ x, f x ≤ (M : EReal)) :
    uscIntegral μ (fun x ↦ (c : EReal) * f x) = (c : EReal) * uscIntegral μ f := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp [uscIntegral_def]
  · have hpos : ∀ x, ((c : EReal) * f x).toENNReal = ENNReal.ofReal c * (f x).toENNReal :=
      fun x ↦ by rw [EReal.toENNReal_mul (EReal.coe_nonneg.mpr hc), EReal.real_coe_toENNReal]
    have hneg : ∀ x, (-((c : EReal) * f x)).toENNReal = ENNReal.ofReal c * (-f x).toENNReal :=
      fun x ↦ by
        rw [← mul_neg, EReal.toENNReal_mul (EReal.coe_nonneg.mpr hc), EReal.real_coe_toENNReal]
    have hI : ∫⁻ x, (f x).toENNReal ∂(μ : Measure X) ≠ ⊤ := lintegral_toENNReal_ne_top μ hbd
    rw [uscIntegral_def, uscIntegral_def]
    simp_rw [hpos, hneg]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, EReal.coe_ennreal_mul,
      EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left hc]
    set I := ((∫⁻ x, (f x).toENNReal ∂(μ : Measure X) : ℝ≥0∞) : EReal)
    set J := ((∫⁻ x, (-f x).toENNReal ∂(μ : Measure X) : ℝ≥0∞) : EReal)
    have hI_top : I ≠ ⊤ := EReal.coe_ennreal_eq_top_iff.not.mpr hI
    have hI_bot : I ≠ ⊥ := EReal.coe_ennreal_ne_bot _
    have hJ_bot : J ≠ ⊥ := EReal.coe_ennreal_ne_bot _
    rcases eq_or_ne J ⊤ with hJ | hJ
    · simp [hJ, EReal.sub_top, EReal.coe_mul_top_of_pos hcpos, EReal.coe_mul_bot_of_pos hcpos]
    · rw [← EReal.coe_toReal hI_top hI_bot, ← EReal.coe_toReal hJ hJ_bot]
      norm_cast; ring

/-- Composition invariance of `uscIntegral` for any `μ ∈ invariantProbMeasures T`. -/
theorem uscIntegral_comp_of_mem_invariantProbMeasures {T : X → X} {μ : ProbabilityMeasure X}
    (hμ : μ ∈ invariantProbMeasures T) {f : X → EReal} (hf : Measurable f) :
    uscIntegral μ (fun x ↦ f (T x)) = uscIntegral μ f := by
  rw [uscIntegral_def, uscIntegral_def]
  have h1 : ∫⁻ x, (f (T x)).toENNReal ∂(μ : Measure X) =
      ∫⁻ x, (f x).toENNReal ∂(μ : Measure X) := by
    rw [← lintegral_map hf.ereal_toENNReal hμ.measurable, hμ.map_eq]
  have h2 : ∫⁻ x, (-f (T x)).toENNReal ∂(μ : Measure X) =
      ∫⁻ x, (-f x).toENNReal ∂(μ : Measure X) := by
    change ∫⁻ x, ((-f) (T x)).toENNReal ∂(μ : Measure X) =
      ∫⁻ x, ((-f) x).toENNReal ∂(μ : Measure X)
    rw [← lintegral_map hf.neg.ereal_toENNReal hμ.measurable, hμ.map_eq]
  rw [h1, h2]

/-- Affinity of `uscIntegral` under convex combinations of probability measures. -/
theorem uscIntegral_convex_combination {μ μ₁ μ₂ : ProbabilityMeasure X} {a b : ℝ≥0}
    (hab : a + b = 1) (hcomb : (μ : Measure X) = a • (μ₁ : Measure X) + b • (μ₂ : Measure X))
    {f : X → EReal} (hf : Measurable f) {M : ℝ} (hbd : ∀ x, f x ≤ (M : EReal)) :
    uscIntegral μ f = (a : EReal) * uscIntegral μ₁ f + (b : EReal) * uscIntegral μ₂ f := by
  let M' := max M 0
  have hM' : 0 ≤ M' := le_max_right _ _
  have hbd' : ∀ x, f x ≤ (M' : EReal) := fun x ↦
    (hbd x).trans (EReal.coe_le_coe_iff.mpr (le_max_left _ _))
  rw [uscIntegral_eq_sub_lintegral hf hM' hbd', uscIntegral_eq_sub_lintegral hf hM' hbd',
    uscIntegral_eq_sub_lintegral hf hM' hbd', hcomb]
  simp only [lintegral_add_measure, lintegral_smul_measure, ENNReal.smul_def]
  set R₁ := ∫⁻ x, ((M' : EReal) - f x).toENNReal ∂(μ₁ : Measure X)
  set R₂ := ∫⁻ x, ((M' : EReal) - f x).toENNReal ∂(μ₂ : Measure X)
  rcases eq_or_lt_of_le a.coe_nonneg with ha_zero | ha_pos
  · have ha' : a = 0 := NNReal.eq ha_zero.symm
    have hb' : b = 1 := by simpa [ha'] using hab
    simp [ha', hb']
  · rcases eq_or_lt_of_le b.coe_nonneg with hb_zero | hb_pos
    · have hb' : b = 0 := NNReal.eq hb_zero.symm
      have ha' : a = 1 := by simpa [hb'] using hab
      simp [ha', hb']
    · have ha_enn : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha_pos.ne'
      have hb_enn : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb_pos.ne'
      rcases eq_or_ne R₁ ⊤ with hR₁ | hR₁
      · rw [hR₁, smul_eq_mul, ENNReal.mul_top ha_enn, top_add, EReal.coe_ennreal_top,
          EReal.sub_top]
        change ⊥ = ((a : ℝ) : EReal) * ⊥ + ((b : ℝ) : EReal) * ((M' : EReal) - (R₂ : EReal))
        rw [EReal.coe_mul_bot_of_pos ha_pos, EReal.bot_add]
      · rcases eq_or_ne R₂ ⊤ with hR₂ | hR₂
        · simp only [smul_eq_mul]
          rw [hR₂, ENNReal.mul_top hb_enn, add_top, EReal.coe_ennreal_top, EReal.sub_top]
          change ⊥ = ((a : ℝ) : EReal) * ((M' : EReal) - (R₁ : EReal)) + ((b : ℝ) : EReal) * ⊥
          rw [EReal.coe_mul_bot_of_pos hb_pos, EReal.add_bot]
        · have hR_top : (a : ℝ≥0∞) • R₁ + (b : ℝ≥0∞) • R₂ ≠ ⊤ :=
            ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hR₁,
              ENNReal.mul_ne_top ENNReal.coe_ne_top hR₂⟩
          simp only [smul_eq_mul] at hR_top ⊢
          rw [← EReal.coe_ennreal_toReal hR₁, ← EReal.coe_ennreal_toReal hR₂,
            ← EReal.coe_ennreal_toReal hR_top,
            ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hR₁)
              (ENNReal.mul_ne_top ENNReal.coe_ne_top hR₂),
            ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
          have habR : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
          change ((M' - ((a : ℝ) * R₁.toReal + (b : ℝ) * R₂.toReal) : ℝ) : EReal) =
            ((a : ℝ) : EReal) * ((M' - R₁.toReal : ℝ) : EReal) +
              ((b : ℝ) : EReal) * ((M' - R₂.toReal : ℝ) : EReal)
          rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
          linear_combination -M' * habR

/-- Weak-$*$ upper semicontinuity of `μ ↦ uscIntegral μ f` for any upper semicontinuous
function `f : X → EReal` with values in `ℝ ∪ {-∞}` on a compact pseudometric Borel space. -/
theorem upperSemicontinuous_uscIntegral [PseudoMetricSpace X] [CompactSpace X] [BorelSpace X]
    {f : X → EReal} (hf : UpperSemicontinuous f) (hntop : ∀ x, f x ≠ ⊤) :
    UpperSemicontinuous (fun μ : ProbabilityMeasure X ↦ uscIntegral μ f) := by
  obtain ⟨M, hM, hbd⟩ := exists_nonneg_bound_of_upperSemicontinuous hf hntop
  let r : X → ℝ≥0∞ := fun x ↦ ((M : EReal) - f x).toENNReal
  have hr_lsc : LowerSemicontinuous r := by
    have hneg : LowerSemicontinuous (fun x ↦ -f x) :=
      continuous_neg.comp_upperSemicontinuous_antitone hf
        fun _ _ h ↦ EReal.neg_le_neg_iff.mpr h
    have hsub : LowerSemicontinuous (fun x ↦ (M : EReal) - f x) := by
      simpa only [sub_eq_add_neg] using
        lowerSemicontinuous_const.add' hneg fun _ ↦ EReal.continuousAt_add (.inl (by simp))
          (.inl (by simp))
    exact EReal.continuous_toENNReal.comp_lowerSemicontinuous hsub
      fun _ _ h ↦ EReal.toENNReal_le_toENNReal h
  have hI_lsc : LowerSemicontinuous (fun μ : ProbabilityMeasure X ↦ ∫⁻ x, r x ∂(μ : Measure X)) :=
    TauCeti.lowerSemicontinuous_lintegral_probabilityMeasure hr_lsc
  have heq : (fun μ : ProbabilityMeasure X ↦ uscIntegral μ f) =
      fun μ : ProbabilityMeasure X ↦ (M : EReal) - ((∫⁻ x, r x ∂(μ : Measure X) : ℝ≥0∞) : EReal) :=
    funext fun μ ↦ uscIntegral_eq_sub_lintegral hf.measurable hM hbd
  rw [heq, upperSemicontinuous_iff_isOpen_preimage]
  intro c
  induction c with
  | bot =>
    have hpre : (fun μ : ProbabilityMeasure X ↦
        (M : EReal) - ((∫⁻ x, r x ∂(μ : Measure X) : ℝ≥0∞) : EReal)) ⁻¹' Set.Iio ⊥ = ∅ := by
      ext μ; simp
    rw [hpre]; exact isOpen_empty
  | top =>
    have hpre : (fun μ : ProbabilityMeasure X ↦
        (M : EReal) - ((∫⁻ x, r x ∂(μ : Measure X) : ℝ≥0∞) : EReal)) ⁻¹' Set.Iio ⊤ = Set.univ := by
      ext μ
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_univ, iff_true]
      exact (EReal.sub_le_sub le_rfl (EReal.coe_ennreal_nonneg _)).trans_lt (by simp)
    rw [hpre]; exact isOpen_univ
  | coe y =>
    by_cases hMy : M < y
    · have hpre : (fun μ : ProbabilityMeasure X ↦
          (M : EReal) - ((∫⁻ x, r x ∂(μ : Measure X) : ℝ≥0∞) : EReal)) ⁻¹'
          Set.Iio (y : EReal) = Set.univ := by
        ext μ
        simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_univ, iff_true]
        exact (EReal.sub_le_sub le_rfl (EReal.coe_ennreal_nonneg _)).trans_lt
          (by simpa using EReal.coe_lt_coe_iff.mpr hMy)
      rw [hpre]; exact isOpen_univ
    · push Not at hMy
      have hpre : (fun μ : ProbabilityMeasure X ↦
          (M : EReal) - ((∫⁻ x, r x ∂(μ : Measure X) : ℝ≥0∞) : EReal)) ⁻¹' Set.Iio (y : EReal) =
          (fun μ : ProbabilityMeasure X ↦ ∫⁻ x, r x ∂(μ : Measure X)) ⁻¹'
            Set.Ioi (ENNReal.ofReal (M - y)) := by
        ext μ
        simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi]
        set I := ∫⁻ x, r x ∂(μ : Measure X)
        rcases eq_or_ne I ⊤ with hI | hI
        · simp [hI, EReal.sub_top, ENNReal.ofReal_lt_top]
        · rw [← EReal.coe_ennreal_toReal hI, ← EReal.coe_sub, EReal.coe_lt_coe_iff,
            sub_lt_comm, ← ENNReal.ofReal_lt_iff_lt_toReal (sub_nonneg.mpr hMy) hI]
      rw [hpre]
      exact hI_lsc.isOpen_preimage (ENNReal.ofReal (M - y))

end USCIntegral
end SubadditiveAndUSCIntegral

/-! ### 3. Subadditive Limit, Maximum Ergodic Average, and Maximizing Measures -/

section SubadditiveLimitAndMax

private noncomputable def posMulOrderIso (c : ℝ) (hc : 0 < c) : EReal ≃o EReal where
  toFun y := (c : EReal) * y
  invFun y := ((c⁻¹ : ℝ) : EReal) * y
  left_inv y := by
    dsimp only
    induction y with
    | bot => simp [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_bot_of_pos (inv_pos.mpr hc)]
    | top => simp [EReal.coe_mul_top_of_pos hc, EReal.coe_mul_top_of_pos (inv_pos.mpr hc)]
    | coe r => norm_cast; rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  right_inv y := by
    dsimp only
    induction y with
    | bot => simp [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_bot_of_pos (inv_pos.mpr hc)]
    | top => simp [EReal.coe_mul_top_of_pos hc, EReal.coe_mul_top_of_pos (inv_pos.mpr hc)]
    | coe r => norm_cast; rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  map_rel_iff' {y z} := by
    refine ⟨fun h ↦ ?_, fun h ↦ mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr hc.le)⟩
    have h1 := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (inv_nonneg.mpr hc.le))
    have hleft : ∀ w : EReal, ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * w) = w := fun w ↦ by
      induction w with
      | bot => simp [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_bot_of_pos (inv_pos.mpr hc)]
      | top => simp [EReal.coe_mul_top_of_pos hc, EReal.coe_mul_top_of_pos (inv_pos.mpr hc)]
      | coe r => norm_cast; rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    exact (hleft y).symm ▸ (hleft z).symm ▸ h1

private lemma ereal_pos_mul_add {c : ℝ} (hc : 0 < c) (x y : EReal) :
    (c : EReal) * (x + y) = (c : EReal) * x + (c : EReal) * y := by
  induction x with
  | bot => simp [EReal.coe_mul_bot_of_pos hc]
  | top =>
    induction y with
    | bot => simp [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_top_of_pos hc]
    | top => simp [EReal.coe_mul_top_of_pos hc]
    | coe r => simp [EReal.coe_mul_top_of_pos hc, ← EReal.coe_mul]
  | coe a =>
    induction y with
    | bot => simp [EReal.coe_mul_bot_of_pos hc]
    | top => simp [EReal.coe_mul_top_of_pos hc, ← EReal.coe_mul]
    | coe b => norm_cast; ring

private lemma ereal_nonneg_mul_ne_top {a : ℝ} (ha : 0 ≤ a) {x : EReal} (hx : x ≠ ⊤) :
    (a : EReal) * x ≠ ⊤ := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp
  · rcases eq_or_ne x ⊥ with rfl | hxb
    · rw [EReal.coe_mul_bot_of_pos ha_pos]; exact bot_ne_top
    · rw [← EReal.coe_toReal hx hxb, ← EReal.coe_mul]; exact EReal.coe_ne_top _

/-- Continuity of left multiplication by a nonnegative real constant in `EReal` along filters. -/
theorem tendsto_ereal_const_mul {α : Type*} {L : Filter α} {u : α → EReal} {x : EReal}
    (c : ℝ) (hc : 0 ≤ c) (hu : Tendsto u L (𝓝 x)) :
    Tendsto (fun a ↦ (c : EReal) * u a) L (𝓝 ((c : EReal) * x)) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp [tendsto_const_nhds]
  · exact ((posMulOrderIso c hc_pos).toHomeomorph.continuous.tendsto x).comp hu

/-- Positive-index Fekete convergence in `EReal`: if `a : ℕ → EReal` satisfies
`a (m + n) ≤ a m + a n` and `a n ≠ ⊤` for all `m, n ≥ 1`, then
`(n : ℝ)⁻¹ * a n → ⨅ n : ℕ+, (n : ℝ)⁻¹ * a n`. -/
theorem tendsto_div_posSubadditive_ereal {a : ℕ → EReal}
    (ha_sub : ∀ m n, 1 ≤ m → 1 ≤ n → a (m + n) ≤ a m + a n)
    (ha_top : ∀ n, 1 ≤ n → a n ≠ ⊤) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) : EReal)⁻¹ * a n) atTop
      (𝓝 (⨅ n : ℕ+, (((n : ℕ) : ℝ) : EReal)⁻¹ * a n)) := by
  refine tendsto_order.mpr ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
  · refine (eventually_ge_atTop 1).mono fun n hn ↦ ?_
    exact hl.trans_le (iInf_le (fun p : ℕ+ ↦ (((p : ℕ) : ℝ) : EReal)⁻¹ * a p) ⟨n, hn⟩)
  · induction u with
    | bot => exact absurd (bot_le.trans_lt hu) (lt_irrefl ⊥)
    | top =>
      refine (eventually_ge_atTop 1).mono fun n hn ↦ ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hne : ((n : ℝ) : EReal)⁻¹ * a n ≠ ⊤ := by
        rw [← EReal.coe_inv]
        exact ereal_nonneg_mul_ne_top (inv_nonneg.mpr hn_pos.le) (ha_top n hn)
      exact lt_top_iff_ne_top.mpr hne
    | coe u =>
      by_cases hex : ∃ k, 1 ≤ k ∧ a k = ⊥
      · obtain ⟨k, hk, hbot⟩ := hex
        refine (eventually_ge_atTop (k + 1)).mono fun n hn ↦ ?_
        have hnk : 1 ≤ n - k := by omega
        have ha_bot : a n = ⊥ := by
          have hle := ha_sub k (n - k) hk hnk
          rw [Nat.add_sub_cancel' (by omega), hbot, EReal.bot_add] at hle
          exact le_bot_iff.mp hle
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hinv_pos : (0 : EReal) < ((n : ℝ) : EReal)⁻¹ := by
          rw [← EReal.coe_inv]; exact EReal.coe_pos.mpr (inv_pos.mpr hn_pos)
        rw [ha_bot, EReal.mul_bot_of_pos hinv_pos]
        exact EReal.bot_lt_coe u
      · push Not at hex
        have hreal_eq : ∀ k, 1 ≤ k → a k = ((a k).toReal : EReal) := fun k hk ↦
          (EReal.coe_toReal (ha_top k hk) (hex k hk)).symm
        let r : ℕ → ℝ := fun k ↦ (a k).toReal
        have hr_sub : ∀ m n, 1 ≤ m → 1 ≤ n → r (m + n) ≤ r m + r n := fun m n hm hn ↦ by
          have h := ha_sub m n hm hn
          rw [hreal_eq (m + n) (le_add_right hm), hreal_eq m hm, hreal_eq n hn, ← EReal.coe_add,
            EReal.coe_le_coe_iff] at h
          exact h
        have hr_mul : ∀ q m, 1 ≤ q → 1 ≤ m → r (q * m) ≤ (q : ℝ) * r m := fun q m hq hm ↦ by
          induction q, hq using Nat.le_induction with
          | base => simp
          | succ k hk ih =>
            calc r ((k + 1) * m) = r (k * m + m) := by rw [Nat.add_one_mul]
              _ ≤ r (k * m) + r m := hr_sub (k * m) m (Nat.mul_pos hk hm) hm
              _ ≤ (k : ℝ) * r m + r m := by linarith
              _ = ((k + 1 : ℕ) : ℝ) * r m := by push_cast; ring
        obtain ⟨m, hm_lt⟩ := iInf_lt_iff.mp hu
        have hm_pos : 1 ≤ (m : ℕ) := m.pos
        have hm_real_lt : (((m : ℕ) : ℝ)⁻¹ * r m) < u := by
          have hm_eq := hreal_eq (m : ℕ) hm_pos
          rw [hm_eq, ← EReal.coe_inv, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hm_lt
          exact hm_lt
        let Msum : ℝ := ∑ s ∈ Finset.range m, |r s|
        have hMsum : 0 ≤ Msum := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        let C : ℝ := |r m| + Msum
        have hgap : 0 < u - (((m : ℕ) : ℝ)⁻¹ * r m) := sub_pos.mpr hm_real_lt
        obtain ⟨N, hN⟩ := exists_nat_gt (C / (u - (((m : ℕ) : ℝ)⁻¹ * r m)))
        refine (eventually_ge_atTop (max (m : ℕ) (max N 1))).mono fun n hn ↦ ?_
        have hnm : (m : ℕ) ≤ n := (le_max_left _ _).trans hn
        have hnN : N ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
        have hn1 : 1 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        have hm_rpos : (0 : ℝ) < ((m : ℕ) : ℝ) := Nat.cast_pos.mpr hm_pos
        let q := n / (m : ℕ)
        let s := n % (m : ℕ)
        have hq : 1 ≤ q := Nat.div_pos hnm hm_pos
        have hs : s < (m : ℕ) := Nat.mod_lt n hm_pos
        have hqm_eq : q * (m : ℕ) + s = n := Nat.div_add_mod' n m
        have hrn_le : r n ≤ (q : ℝ) * r m + (if s = 0 then 0 else r s) := by
          by_cases hs0 : s = 0
          · simp only [hs0, ↓reduceIte, add_zero]
            rw [← hqm_eq, hs0, add_zero]
            exact hr_mul q m hq hm_pos
          · simp only [hs0, ↓reduceIte]
            rw [← hqm_eq]
            exact (hr_sub (q * m) s (Nat.mul_pos hq hm_pos) (Nat.pos_of_ne_zero hs0)).trans
              (add_le_add (hr_mul q m hq hm_pos) le_rfl)
        have hqm_real : (q : ℝ) * ((m : ℕ) : ℝ) + (s : ℝ) = (n : ℝ) := by exact_mod_cast hqm_eq
        have hq_term : (q : ℝ) * r m =
            (n : ℝ) * (((m : ℕ) : ℝ)⁻¹ * r m) - (s : ℝ) * (((m : ℕ) : ℝ)⁻¹ * r m) := by
          have : (q : ℝ) = ((n : ℝ) - (s : ℝ)) * ((m : ℕ) : ℝ)⁻¹ := by
            rw [← hqm_real]; field_simp [hm_rpos.ne']; ring
          rw [this]; ring
        have hs_le : (s : ℝ) / ((m : ℕ) : ℝ) ≤ 1 :=
          (div_le_one hm_rpos).mpr (by exact_mod_cast hs.le)
        have hrem_le : -(s : ℝ) * (((m : ℕ) : ℝ)⁻¹ * r m) + (if s = 0 then 0 else r s) ≤ C := by
          have h1 : -(s : ℝ) * (((m : ℕ) : ℝ)⁻¹ * r m) ≤ |r m| := by
            have h1a : -(s : ℝ) * (((m : ℕ) : ℝ)⁻¹ * r m) =
                ((s : ℝ) / ((m : ℕ) : ℝ)) * (-r m) := by ring
            rw [h1a]
            calc ((s : ℝ) / ((m : ℕ) : ℝ)) * (-r m)
                ≤ ((s : ℝ) / ((m : ℕ) : ℝ)) * |r m| :=
                  mul_le_mul_of_nonneg_left (neg_le_abs _) (by positivity)
              _ ≤ 1 * |r m| := mul_le_mul_of_nonneg_right hs_le (abs_nonneg _)
              _ = |r m| := one_mul _
          have h2 : (if s = 0 then 0 else r s) ≤ Msum := by
            by_cases hs0 : s = 0
            · simp only [hs0, ↓reduceIte]; exact hMsum
            · simp only [hs0, ↓reduceIte]
              exact (le_abs_self _).trans
                (Finset.single_le_sum (fun i _ ↦ abs_nonneg (r i)) (Finset.mem_range.mpr hs))
          dsimp only [C]; linarith
        have hr_div_le : (n : ℝ)⁻¹ * r n ≤ (((m : ℕ) : ℝ)⁻¹ * r m) + C / (n : ℝ) := by
          calc (n : ℝ)⁻¹ * r n
              ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (((m : ℕ) : ℝ)⁻¹ * r m) + C) := by
                refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
                linarith [hrn_le, hq_term, hrem_le]
            _ = (((m : ℕ) : ℝ)⁻¹ * r m) + C / (n : ℝ) := by field_simp [hn_pos.ne']
        have hCN : C / (n : ℝ) < u - (((m : ℕ) : ℝ)⁻¹ * r m) := by
          have hN_lt : C / (u - (((m : ℕ) : ℝ)⁻¹ * r m)) < (n : ℝ) :=
            hN.trans_le (Nat.cast_le.mpr hnN)
          exact (div_lt_iff₀ hn_pos).mpr ((div_lt_iff₀ hgap).mp hN_lt |>.trans_eq (mul_comm _ _))
        rw [hreal_eq n hn1, ← EReal.coe_inv, ← EReal.coe_mul, EReal.coe_lt_coe_iff]
        linarith

section Definitions

variable {X : Type*} [MeasurableSpace X]

/-- Subadditive ergodic limit `⨅ n ≥ 1, n⁻¹ * ∫ f_n dμ` of a sequence `f : ℕ → X → EReal`
with respect to a probability measure `μ`. -/
noncomputable def subadditiveLimit (μ : ProbabilityMeasure X) (f : ℕ → X → EReal) : EReal :=
  ⨅ n : ℕ+, (((n : ℕ) : ℝ) : EReal)⁻¹ * uscIntegral μ (f n)

lemma subadditiveLimit_def (μ : ProbabilityMeasure X) (f : ℕ → X → EReal) :
    subadditiveLimit μ f = ⨅ n : ℕ+, (((n : ℕ) : ℝ) : EReal)⁻¹ * uscIntegral μ (f n) :=
  rfl

/-- Maximum ergodic average `sup_{μ ∈ Λ} subadditiveLimit μ f` over a set `Λ` of probability
measures. -/
noncomputable def maxErgodicAvgOn (Λ : Set (ProbabilityMeasure X)) (f : ℕ → X → EReal) : EReal :=
  ⨆ μ ∈ Λ, subadditiveLimit μ f

lemma maxErgodicAvgOn_def (Λ : Set (ProbabilityMeasure X)) (f : ℕ → X → EReal) :
    maxErgodicAvgOn Λ f = ⨆ μ ∈ Λ, subadditiveLimit μ f :=
  rfl

/-- Set of maximizing measures in `Λ` attaining `Dynamics.maxErgodicAvgOn Λ f`. -/
def maximizingMeasuresOn (Λ : Set (ProbabilityMeasure X)) (f : ℕ → X → EReal) :
    Set (ProbabilityMeasure X) :=
  {μ ∈ Λ | subadditiveLimit μ f = maxErgodicAvgOn Λ f}

lemma maximizingMeasuresOn_def (Λ : Set (ProbabilityMeasure X)) (f : ℕ → X → EReal) :
    maximizingMeasuresOn Λ f = {μ ∈ Λ | subadditiveLimit μ f = maxErgodicAvgOn Λ f} :=
  rfl

@[simp, grind =]
lemma mem_maximizingMeasuresOn_iff {Λ : Set (ProbabilityMeasure X)} {f : ℕ → X → EReal}
    {μ : ProbabilityMeasure X} :
    μ ∈ maximizingMeasuresOn Λ f ↔ μ ∈ Λ ∧ subadditiveLimit μ f = maxErgodicAvgOn Λ f :=
  Iff.rfl

/-- Maximum ergodic average of `f` over all `T`-invariant probability measures. -/
noncomputable def maxErgodicAvg (T : X → X) (f : ℕ → X → EReal) : EReal :=
  maxErgodicAvgOn (invariantProbMeasures T) f

lemma maxErgodicAvg_def (T : X → X) (f : ℕ → X → EReal) :
    maxErgodicAvg T f = maxErgodicAvgOn (invariantProbMeasures T) f :=
  rfl

/-- Set of `T`-invariant probability measures maximizing `subadditiveLimit μ f`. -/
def maximizingMeasures (T : X → X) (f : ℕ → X → EReal) : Set (ProbabilityMeasure X) :=
  maximizingMeasuresOn (invariantProbMeasures T) f

lemma maximizingMeasures_def (T : X → X) (f : ℕ → X → EReal) :
    maximizingMeasures T f = maximizingMeasuresOn (invariantProbMeasures T) f :=
  rfl

@[simp, grind =]
lemma mem_maximizingMeasures_iff {T : X → X} {f : ℕ → X → EReal} {μ : ProbabilityMeasure X} :
    μ ∈ maximizingMeasures T f ↔
      μ ∈ invariantProbMeasures T ∧ subadditiveLimit μ f = maxErgodicAvg T f :=
  Iff.rfl

/-- Set of probability measures in `Λ` maximizing `uscIntegral μ g` for a single extended-real
function `g : X → EReal`. -/
def uscMaximizingMeasuresOn (Λ : Set (ProbabilityMeasure X)) (g : X → EReal) :
    Set (ProbabilityMeasure X) :=
  {μ ∈ Λ | uscIntegral μ g = ⨆ ν ∈ Λ, uscIntegral ν g}

lemma uscMaximizingMeasuresOn_def (Λ : Set (ProbabilityMeasure X)) (g : X → EReal) :
    uscMaximizingMeasuresOn Λ g = {μ ∈ Λ | uscIntegral μ g = ⨆ ν ∈ Λ, uscIntegral ν g} :=
  rfl

@[simp, grind =]
lemma mem_uscMaximizingMeasuresOn_iff {Λ : Set (ProbabilityMeasure X)} {g : X → EReal}
    {μ : ProbabilityMeasure X} :
    μ ∈ uscMaximizingMeasuresOn Λ g ↔ μ ∈ Λ ∧ uscIntegral μ g = ⨆ ν ∈ Λ, uscIntegral ν g :=
  Iff.rfl

section RealVersions

variable [TopologicalSpace X]

/-- Real-valued subadditive limit `⨅ n ≥ 1, n⁻¹ * ∫ f_n dμ` for continuous functions
`f : ℕ → C(X, ℝ)`. Guarded against totalized `Real.sInf` when the sequence is bounded below
linearly; see `Dynamics.coe_subadditiveLimitReal_eq_subadditiveLimit`. -/
noncomputable def subadditiveLimitReal (μ : ProbabilityMeasure X) (f : ℕ → C(X, ℝ)) : ℝ :=
  ⨅ n : ℕ+, ((n : ℕ) : ℝ)⁻¹ * ∫ x, f n x ∂(μ : Measure X)

lemma subadditiveLimitReal_def (μ : ProbabilityMeasure X) (f : ℕ → C(X, ℝ)) :
    subadditiveLimitReal μ f = ⨅ n : ℕ+, ((n : ℕ) : ℝ)⁻¹ * ∫ x, f n x ∂(μ : Measure X) :=
  rfl

/-- Real-valued maximum ergodic average `sSup ((fun μ ↦ subadditiveLimitReal μ f) '' Λ)` over
`Λ`. -/
noncomputable def maxErgodicAvgOnReal (Λ : Set (ProbabilityMeasure X)) (f : ℕ → C(X, ℝ)) : ℝ :=
  sSup ((fun μ : ProbabilityMeasure X ↦ subadditiveLimitReal μ f) '' Λ)

lemma maxErgodicAvgOnReal_def (Λ : Set (ProbabilityMeasure X)) (f : ℕ → C(X, ℝ)) :
    maxErgodicAvgOnReal Λ f =
      sSup ((fun μ : ProbabilityMeasure X ↦ subadditiveLimitReal μ f) '' Λ) :=
  rfl

/-- Set of measures in `Λ` attaining `Dynamics.maxErgodicAvgOnReal Λ f`. -/
def maximizingMeasuresOnReal (Λ : Set (ProbabilityMeasure X)) (f : ℕ → C(X, ℝ)) :
    Set (ProbabilityMeasure X) :=
  {μ ∈ Λ | subadditiveLimitReal μ f = maxErgodicAvgOnReal Λ f}

lemma maximizingMeasuresOnReal_def (Λ : Set (ProbabilityMeasure X)) (f : ℕ → C(X, ℝ)) :
    maximizingMeasuresOnReal Λ f = {μ ∈ Λ | subadditiveLimitReal μ f = maxErgodicAvgOnReal Λ f} :=
  rfl

@[simp, grind =]
lemma mem_maximizingMeasuresOnReal_iff {Λ : Set (ProbabilityMeasure X)} {f : ℕ → C(X, ℝ)}
    {μ : ProbabilityMeasure X} :
    μ ∈ maximizingMeasuresOnReal Λ f ↔
      μ ∈ Λ ∧ subadditiveLimitReal μ f = maxErgodicAvgOnReal Λ f :=
  Iff.rfl

/-- Real-valued maximum ergodic average over all `T`-invariant probability measures. -/
noncomputable def maxErgodicAvgReal (T : X → X) (f : ℕ → C(X, ℝ)) : ℝ :=
  maxErgodicAvgOnReal (invariantProbMeasures T) f

lemma maxErgodicAvgReal_def (T : X → X) (f : ℕ → C(X, ℝ)) :
    maxErgodicAvgReal T f = maxErgodicAvgOnReal (invariantProbMeasures T) f :=
  rfl

/-- Set of `T`-invariant probability measures attaining `Dynamics.maxErgodicAvgReal T f`. -/
def maximizingMeasuresReal (T : X → X) (f : ℕ → C(X, ℝ)) : Set (ProbabilityMeasure X) :=
  maximizingMeasuresOnReal (invariantProbMeasures T) f

lemma maximizingMeasuresReal_def (T : X → X) (f : ℕ → C(X, ℝ)) :
    maximizingMeasuresReal T f = maximizingMeasuresOnReal (invariantProbMeasures T) f :=
  rfl

@[simp, grind =]
lemma mem_maximizingMeasuresReal_iff {T : X → X} {f : ℕ → C(X, ℝ)} {μ : ProbabilityMeasure X} :
    μ ∈ maximizingMeasuresReal T f ↔
      μ ∈ invariantProbMeasures T ∧ subadditiveLimitReal μ f = maxErgodicAvgReal T f :=
  Iff.rfl

/-- Commutativity of real-to-`EReal` coercion with nonempty bounded-below infima. -/
theorem coe_iInf_ereal {ι : Type*} [Nonempty ι] {g : ι → ℝ} (hbdd : BddBelow (Set.range g)) :
    ((⨅ i, g i : ℝ) : EReal) = ⨅ i, (g i : EReal) := by
  refine le_antisymm (le_iInf fun i ↦ EReal.coe_le_coe_iff.mpr (ciInf_le hbdd i)) ?_
  rcases hbdd with ⟨b, hb⟩
  have hge : (b : EReal) ≤ ⨅ i, (g i : EReal) :=
    le_iInf fun i ↦ EReal.coe_le_coe_iff.mpr (hb ⟨i, rfl⟩)
  have hle : (⨅ i, (g i : EReal)) ≤ (g (Classical.arbitrary ι) : EReal) :=
    iInf_le (fun i ↦ (g i : EReal)) _
  have hne_bot : (⨅ i, (g i : EReal)) ≠ ⊥ := (EReal.bot_lt_coe b |>.trans_le hge).ne'
  have hne_top : (⨅ i, (g i : EReal)) ≠ ⊤ := (hle.trans_lt (EReal.coe_lt_top _)).ne
  rw [← EReal.coe_toReal hne_top hne_bot, EReal.coe_le_coe_iff]
  refine le_ciInf fun i ↦ EReal.coe_le_coe_iff.mp ?_
  exact (EReal.coe_toReal hne_top hne_bot).symm ▸ iInf_le (fun j ↦ (g j : EReal)) i

private lemma coe_sSup_ereal {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddAbove S) :
    ((sSup S : ℝ) : EReal) = sSup (((↑) : ℝ → EReal) '' S) := by
  refine le_antisymm ?_ (sSup_le ?_)
  · rcases hne with ⟨x₀, hx₀⟩
    rcases hbdd with ⟨M, hM⟩
    have hge : (x₀ : EReal) ≤ sSup (((↑) : ℝ → EReal) '' S) := le_sSup ⟨x₀, hx₀, rfl⟩
    have hle : sSup (((↑) : ℝ → EReal) '' S) ≤ (M : EReal) :=
      sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact EReal.coe_le_coe_iff.mpr (hM hx))
    have hne_bot : sSup (((↑) : ℝ → EReal) '' S) ≠ ⊥ := (EReal.bot_lt_coe x₀ |>.trans_le hge).ne'
    have hne_top : sSup (((↑) : ℝ → EReal) '' S) ≠ ⊤ := (hle.trans_lt (EReal.coe_lt_top M)).ne
    rw [← EReal.coe_toReal hne_top hne_bot, EReal.coe_le_coe_iff]
    refine csSup_le ⟨x₀, hx₀⟩ fun x hx ↦ EReal.coe_le_coe_iff.mp ?_
    exact (EReal.coe_toReal hne_top hne_bot).symm ▸ le_sSup ⟨x, hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (le_csSup hbdd hx)

/-- Bridge between `Dynamics.subadditiveLimitReal` and `Dynamics.subadditiveLimit` whenever
the normalized integrals are bounded below. -/
theorem coe_subadditiveLimitReal_eq_subadditiveLimit [CompactSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure X) (f : ℕ → C(X, ℝ))
    (hbdd : BddBelow (Set.range fun n : ℕ+ ↦ ((n : ℕ) : ℝ)⁻¹ * ∫ x, f n x ∂(μ : Measure X))) :
    (subadditiveLimitReal μ f : EReal) = subadditiveLimit μ (fun n x ↦ (f n x : EReal)) := by
  rw [subadditiveLimitReal_def, subadditiveLimit_def]
  simp_rw [uscIntegral_coe_continuousMap]
  have h1 : ∀ n : ℕ+, (((n : ℕ) : ℝ) : EReal)⁻¹ * ((∫ x, f n x ∂(μ : Measure X) : ℝ) : EReal) =
      ((((n : ℕ) : ℝ)⁻¹ * ∫ x, f n x ∂(μ : Measure X) : ℝ) : EReal) := fun n ↦ by
    rw [← EReal.coe_inv, ← EReal.coe_mul]
  simp_rw [h1]
  exact coe_iInf_ereal hbdd

/-- Bridge between `Dynamics.maxErgodicAvgOnReal` and `Dynamics.maxErgodicAvgOn` under a
uniform linear lower bound `c * n ≤ f n x`. -/
theorem coe_maxErgodicAvgOnReal_eq_maxErgodicAvgOn [CompactSpace X] [BorelSpace X]
    {Λ : Set (ProbabilityMeasure X)} (hne : Λ.Nonempty) (f : ℕ → C(X, ℝ)) {c : ℝ}
    (hlb : ∀ n : ℕ, 1 ≤ n → ∀ x : X, c * (n : ℝ) ≤ f n x) :
    (maxErgodicAvgOnReal Λ f : EReal) = maxErgodicAvgOn Λ (fun n x ↦ (f n x : EReal)) := by
  have hbdd_μ : ∀ μ : ProbabilityMeasure X,
      BddBelow (Set.range fun n : ℕ+ ↦ ((n : ℕ) : ℝ)⁻¹ * ∫ x, f n x ∂(μ : Measure X)) := by
    refine fun μ ↦ ⟨c, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hn : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
    have hi := integral_mono (μ := (μ : Measure X)) (integrable_const (c * ((n : ℕ) : ℝ)))
      (MeasureTheory.integrable_continuousMap (f n)) (hlb (n : ℕ) n.pos)
    simp only [integral_const, probReal_univ, one_smul] at hi
    calc c = ((n : ℕ) : ℝ)⁻¹ * (c * ((n : ℕ) : ℝ)) := by field_simp [hn.ne']
      _ ≤ ((n : ℕ) : ℝ)⁻¹ * ∫ x, f n x ∂(μ : Measure X) :=
        mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hn.le)
  have hsub_le : ∀ μ : ProbabilityMeasure X,
      subadditiveLimitReal μ f ≤ ∫ x, f 1 x ∂(μ : Measure X) := fun μ ↦ by
    simpa [subadditiveLimitReal_def] using ciInf_le (hbdd_μ μ) 1
  have hbdd_top : BddAbove ((fun μ : ProbabilityMeasure X ↦ subadditiveLimitReal μ f) '' Λ) := by
    rcases isEmpty_or_nonempty X with hEmpty | _
    · exfalso
      obtain ⟨μ, _⟩ := hne
      have h1 : (μ : Measure X) Set.univ = 1 := measure_univ
      rw [Set.univ_eq_empty_iff.mpr hEmpty, measure_empty] at h1
      exact zero_ne_one h1
    · obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image (f 1).continuous.continuousOn
      refine ⟨M, ?_⟩
      rintro _ ⟨μ, _, rfl⟩
      have hi : ∫ x, f 1 x ∂(μ : Measure X) ≤ M := by
        have h1 := integral_mono (μ := (μ : Measure X))
          (MeasureTheory.integrable_continuousMap (f 1)) (integrable_const M)
          fun x ↦ hM ⟨x, Set.mem_univ x, rfl⟩
        simpa using h1
      exact (hsub_le μ).trans hi
  rw [maxErgodicAvgOnReal_def, coe_sSup_ereal (hne.image _) hbdd_top, maxErgodicAvgOn_def]
  refine le_antisymm (sSup_le ?_) (iSup₂_le ?_)
  · rintro _ ⟨_, ⟨μ, hμ, rfl⟩, rfl⟩
    rw [coe_subadditiveLimitReal_eq_subadditiveLimit μ f (hbdd_μ μ)]
    exact le_iSup₂ (f := fun ν _ ↦ subadditiveLimit ν (fun n x ↦ (f n x : EReal))) μ hμ
  · intro μ hμ
    rw [← coe_subadditiveLimitReal_eq_subadditiveLimit μ f (hbdd_μ μ)]
    exact le_sSup ⟨subadditiveLimitReal μ f, ⟨μ, hμ, rfl⟩, rfl⟩

/-- Equality of real and extended-real maximizing measure sets under a uniform linear lower
bound. -/
theorem maximizingMeasuresOnReal_eq_maximizingMeasuresOn [CompactSpace X] [BorelSpace X]
    {Λ : Set (ProbabilityMeasure X)} (hne : Λ.Nonempty) (f : ℕ → C(X, ℝ)) {c : ℝ}
    (hlb : ∀ n : ℕ, 1 ≤ n → ∀ x : X, c * (n : ℝ) ≤ f n x) :
    maximizingMeasuresOnReal Λ f = maximizingMeasuresOn Λ (fun n x ↦ (f n x : EReal)) := by
  ext μ
  simp only [mem_maximizingMeasuresOnReal_iff, mem_maximizingMeasuresOn_iff]
  refine and_congr_right fun _ ↦ ?_
  have hbdd : BddBelow (Set.range fun n : ℕ+ ↦ ((n : ℕ) : ℝ)⁻¹ * ∫ x, f n x ∂(μ : Measure X)) := by
    refine ⟨c, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hn : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
    have hi := integral_mono (μ := (μ : Measure X)) (integrable_const (c * ((n : ℕ) : ℝ)))
      (MeasureTheory.integrable_continuousMap (f n)) (hlb (n : ℕ) n.pos)
    simp only [integral_const, probReal_univ, one_smul] at hi
    calc c = ((n : ℕ) : ℝ)⁻¹ * (c * ((n : ℕ) : ℝ)) := by field_simp [hn.ne']
      _ ≤ ((n : ℕ) : ℝ)⁻¹ * ∫ x, f n x ∂(μ : Measure X) :=
        mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hn.le)
  rw [← EReal.coe_eq_coe_iff, coe_subadditiveLimitReal_eq_subadditiveLimit μ f hbdd,
    coe_maxErgodicAvgOnReal_eq_maxErgodicAvgOn hne f hlb]

end RealVersions
end Definitions

section SubadditiveLimitProperties

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

omit [BorelSpace X] in
/-- If `f n` is upper semicontinuous and `≠ ⊤` for all `n ≥ 1`, then `subadditiveLimit μ f ≠ ⊤`. -/
theorem subadditiveLimit_ne_top (μ : ProbabilityMeasure X) {f : ℕ → X → EReal}
    (hf : ∀ n, 1 ≤ n → UpperSemicontinuous (f n) ∧ ∀ x, f n x ≠ ⊤) :
    subadditiveLimit μ f ≠ ⊤ := by
  obtain ⟨M, _, hbd⟩ := exists_nonneg_bound_of_upperSemicontinuous (hf 1 le_rfl).1 (hf 1 le_rfl).2
  have hle : subadditiveLimit μ f ≤ uscIntegral μ (f 1) := by
    simpa [subadditiveLimit_def] using
      iInf_le (fun n : ℕ+ ↦ (((n : ℕ) : ℝ) : EReal)⁻¹ * uscIntegral μ (f n)) 1
  exact (hle.trans_lt ((uscIntegral_le_of_forall_le μ hbd).trans_lt (EReal.coe_lt_top M))).ne

/-- **Subadditive Fekete convergence in `EReal`**: for any invariant probability measure `μ` and
any subadditive upper semicontinuous sequence `f : ℕ → X → EReal` with values in `ℝ ∪ {-∞}`,
`(n : ℝ)⁻¹ * uscIntegral μ (f n)` converges to `subadditiveLimit μ f` as `n → ∞`. -/
theorem tendsto_subadditiveLimit {T : X → X} {μ : ProbabilityMeasure X}
    (hμ : μ ∈ invariantProbMeasures T) {f : ℕ → X → EReal} (hf_sub : IsSubadditiveSeq T f)
    (hf_usc : ∀ n, 1 ≤ n → UpperSemicontinuous (f n) ∧ ∀ x, f n x ≠ ⊤) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) : EReal)⁻¹ * uscIntegral μ (f n)) atTop
      (𝓝 (subadditiveLimit μ f)) := by
  have hsub : ∀ m n, 1 ≤ m → 1 ≤ n →
      uscIntegral μ (f (m + n)) ≤ uscIntegral μ (f m) + uscIntegral μ (f n) := by
    intro m n hm hn
    obtain ⟨M₁, _, hbd₁⟩ := exists_nonneg_bound_of_upperSemicontinuous
      (hf_usc m hm).1 (hf_usc m hm).2
    obtain ⟨M₂, _, hbd₂⟩ := exists_nonneg_bound_of_upperSemicontinuous
      (hf_usc n hn).1 (hf_usc n hn).2
    have hmpn : MeasurePreserving T^[n] (μ : Measure X) (μ : Measure X) := hμ.iterate n
    have hcomp_meas : Measurable (fun x ↦ f m (T^[n] x)) :=
      (hf_usc m hm).1.measurable.comp (hμ.measurable.iterate n)
    have hcomp_eq : uscIntegral μ (fun x ↦ f m (T^[n] x)) = uscIntegral μ (f m) := by
      have h1 : ∫⁻ x, (f m (T^[n] x)).toENNReal ∂(μ : Measure X) =
          ∫⁻ x, (f m x).toENNReal ∂(μ : Measure X) := by
        rw [← lintegral_map (hf_usc m hm).1.measurable.ereal_toENNReal (hμ.measurable.iterate n),
          hmpn.map_eq]
      have h2 : ∫⁻ x, (-f m (T^[n] x)).toENNReal ∂(μ : Measure X) =
          ∫⁻ x, (-f m x).toENNReal ∂(μ : Measure X) := by
        change ∫⁻ x, ((-f m) (T^[n] x)).toENNReal ∂(μ : Measure X) =
          ∫⁻ x, ((-f m) x).toENNReal ∂(μ : Measure X)
        rw [← lintegral_map (hf_usc m hm).1.measurable.neg.ereal_toENNReal
          (hμ.measurable.iterate n), hmpn.map_eq]
      rw [uscIntegral_def, uscIntegral_def, h1, h2]
    calc uscIntegral μ (f (m + n))
        ≤ uscIntegral μ (fun x ↦ f m (T^[n] x) + f n x) :=
          uscIntegral_mono μ (fun x ↦ by
            rw [EReal.coe_add M₁ M₂]
            exact add_le_add (hbd₁ _) (hbd₂ _)) (hf_sub m n hm hn)
      _ = uscIntegral μ (fun x ↦ f m (T^[n] x)) + uscIntegral μ (f n) :=
          uscIntegral_add μ hcomp_meas (hf_usc n hn).1.measurable (fun x ↦ hbd₁ _) hbd₂
      _ = uscIntegral μ (f m) + uscIntegral μ (f n) := by rw [hcomp_eq]
  have htop : ∀ n, 1 ≤ n → uscIntegral μ (f n) ≠ ⊤ := fun n hn ↦ by
    obtain ⟨M, _, hbd⟩ := exists_nonneg_bound_of_upperSemicontinuous
      (hf_usc n hn).1 (hf_usc n hn).2
    exact uscIntegral_ne_top μ hbd
  simpa only [subadditiveLimit_def] using tendsto_div_posSubadditive_ereal hsub htop

/-- Weak-$*$ upper semicontinuity of `μ ↦ subadditiveLimit μ f` on `ProbabilityMeasure X`. -/
theorem upperSemicontinuous_subadditiveLimit {f : ℕ → X → EReal}
    (hf_usc : ∀ n, 1 ≤ n → UpperSemicontinuous (f n) ∧ ∀ x, f n x ≠ ⊤) :
    UpperSemicontinuous (fun μ : ProbabilityMeasure X ↦ subadditiveLimit μ f) := by
  rw [show (fun μ : ProbabilityMeasure X ↦ subadditiveLimit μ f) =
      fun μ ↦ ⨅ n : ℕ+, (((((n : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * uscIntegral μ (f n)) by
        ext μ; simp [subadditiveLimit_def, EReal.coe_inv]]
  refine upperSemicontinuous_iInf fun n ↦ ?_
  have hn_pos : (0 : ℝ) < ((n : ℕ) : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr n.pos)
  exact (posMulOrderIso _ hn_pos).toHomeomorph.continuous.comp_upperSemicontinuous
    (upperSemicontinuous_uscIntegral (hf_usc n n.pos).1 (hf_usc n n.pos).2)
    (posMulOrderIso _ hn_pos).monotone

/-- Affinity of `subadditiveLimit` on convex combinations of `T`-invariant probability
measures. -/
theorem subadditiveLimit_convex_combination {T : X → X} {μ μ₁ μ₂ : ProbabilityMeasure X}
    (hμ₁ : μ₁ ∈ invariantProbMeasures T) (hμ₂ : μ₂ ∈ invariantProbMeasures T)
    {a b : ℝ≥0} (hab : a + b = 1)
    (hcomb : (μ : Measure X) = a • (μ₁ : Measure X) + b • (μ₂ : Measure X))
    {f : ℕ → X → EReal} (hf_sub : IsSubadditiveSeq T f)
    (hf_usc : ∀ n, 1 ≤ n → UpperSemicontinuous (f n) ∧ ∀ x, f n x ≠ ⊤) :
    subadditiveLimit μ f =
      (a : EReal) * subadditiveLimit μ₁ f + (b : EReal) * subadditiveLimit μ₂ f := by
  have hμ : μ ∈ invariantProbMeasures T := by
    obtain ⟨ν, hν, hνeq⟩ := convex_toMeasure_image_invariantProbMeasures T
      ⟨μ₁, hμ₁, rfl⟩ ⟨μ₂, hμ₂, rfl⟩ a.coe_nonneg b.coe_nonneg hab
    have hmeq : (ν : Measure X) = (μ : Measure X) := by simpa [hcomb] using hνeq
    exact ProbabilityMeasure.toMeasure_injective hmeq ▸ hν
  have ht := tendsto_subadditiveLimit hμ hf_sub hf_usc
  have ht₁ := tendsto_subadditiveLimit hμ₁ hf_sub hf_usc
  have ht₂ := tendsto_subadditiveLimit hμ₂ hf_sub hf_usc
  have hsum_ev : (fun n : ℕ ↦ ((n : ℝ) : EReal)⁻¹ * uscIntegral μ (f n)) =ᶠ[atTop]
      fun n : ℕ ↦ (a : EReal) * (((n : ℝ) : EReal)⁻¹ * uscIntegral μ₁ (f n)) +
        (b : EReal) * (((n : ℝ) : EReal)⁻¹ * uscIntegral μ₂ (f n)) := by
    refine (eventually_ge_atTop 1).mono fun n hn ↦ ?_
    obtain ⟨M, _, hbd⟩ := exists_nonneg_bound_of_upperSemicontinuous
      (hf_usc n hn).1 (hf_usc n hn).2
    dsimp only
    rw [uscIntegral_convex_combination hab hcomb (hf_usc n hn).1.measurable hbd]
    have hn_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
    rw [← EReal.coe_inv, ereal_pos_mul_add hn_pos]
    have hswap : ∀ (c : ℝ≥0) (y : EReal),
        (((n : ℝ)⁻¹ : ℝ) : EReal) * (((c : ℝ) : EReal) * y) =
          ((c : ℝ) : EReal) * ((((n : ℝ)⁻¹ : ℝ) : EReal) * y) := fun c y ↦ by
      rw [← mul_assoc, ← mul_assoc, mul_comm (((n : ℝ)⁻¹ : ℝ) : EReal) ((c : ℝ) : EReal)]
    exact congrArg₂ (· + ·) (hswap a _) (hswap b _)
  have hcont : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2)
      ((a : EReal) * subadditiveLimit μ₁ f, (b : EReal) * subadditiveLimit μ₂ f) := by
    refine EReal.continuousAt_add ?_ ?_
    · left; exact ereal_nonneg_mul_ne_top a.coe_nonneg (subadditiveLimit_ne_top μ₁ hf_usc)
    · right; exact ereal_nonneg_mul_ne_top b.coe_nonneg (subadditiveLimit_ne_top μ₂ hf_usc)
  have hprod := (tendsto_ereal_const_mul (a : ℝ) a.coe_nonneg ht₁).prodMk_nhds
    (tendsto_ereal_const_mul (b : ℝ) b.coe_nonneg ht₂)
  exact tendsto_nhds_unique (ht.congr' hsum_ev) (hcont.tendsto.comp hprod)

end SubadditiveLimitProperties
end SubadditiveLimitAndMax

end Dynamics

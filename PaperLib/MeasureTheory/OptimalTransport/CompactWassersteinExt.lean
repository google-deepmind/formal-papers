module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Probability.HasLaw
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence
public import TauCeti.Probability.Process.EmpiricalMeasure
public import TauCeti.Topology.MetricSpace.Length

import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Measurable

/-!
# Compactness, Geodesic Convex Subsets, and Empirical Wasserstein Bounds

Geodesic geometry on convex subsets, compactness and weak-star homeomorphism of
`WassersteinSpace`, empirical coupling bounds, uniform empirical $W_1$ convergence on compact
metric spaces, and non-vacuity/sharpness witnesses under standard Lean axioms.

## Main declarations
`isGeodesicSpace_subtype_of_convex`, `compactSpace_and_isGeodesicSpace_closedBall_euclidean`,
`compactSpace_wassersteinSpace`, `homeomorphProbabilityMeasureOfCompact`,
`tendsto_wassersteinSpace_iff_tendsto_probabilityMeasure`, `empiricalWasserstein`,
`wassersteinEDist_empiricalMeasureOfFintype_rpow_le`, `dist_empiricalWasserstein_le`,
`tendsto_uniform_integral_wassersteinOne_empiricalMeasure`.

## References

* Andrew Warren, Anton Afanassiev, Forest Kobayashi, Young-Heon Kim, Geoffrey Schiebinger,
  *Principal Curves In Metric Spaces And The Space Of Probability Measures*, arXiv:2505.04168
  (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory.WassersteinCompact
open TauCeti (HasFiniteMoment IsCoupling IsGeodesicSegment IsGeodesicSpace WassersteinSpace
  wassersteinEDist)
open TauCeti.Probability (empiricalMeasureOfFintype)

/-! ### 1. Geodesic geometry on convex subsets -/
section ConvexGeodesic
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Affine segments restricted via `Set.projIcc` form geodesic segments in convex subsets. -/
theorem isGeodesicSegment_lineMap_subtype {s : Set E} (hs : Convex ℝ s) (x y : s) :
    IsGeodesicSegment (fun t : ℝ ↦
      (⟨AffineMap.lineMap (x : E) (y : E) (Set.projIcc 0 1 zero_le_one t : ℝ),
        hs.lineMap_mem x.property y.property (Set.projIcc (0 : ℝ) 1 zero_le_one t).property⟩
          : s)) x y where
  source := Subtype.ext <| by simp only [Set.projIcc_left, AffineMap.lineMap_apply_zero]
  target := Subtype.ext <| by simp only [Set.projIcc_right, AffineMap.lineMap_apply_one]
  dist_eq a ha b hb := by simp [Subtype.dist_eq, Set.projIcc_of_mem zero_le_one ha,
    Set.projIcc_of_mem zero_le_one hb, dist_lineMap_lineMap, Real.dist_eq]

/-- Every convex subset of a real seminormed space is a geodesic space. -/
theorem isGeodesicSpace_subtype_of_convex {s : Set E} (hs : Convex ℝ s) : IsGeodesicSpace s :=
  ⟨fun x y ↦ ⟨_, isGeodesicSegment_lineMap_subtype hs x y⟩⟩

/-- Every closed ball in a real seminormed space is a geodesic space. -/
theorem isGeodesicSpace_closedBall (x : E) (r : ℝ) : IsGeodesicSpace (Metric.closedBall x r) :=
  isGeodesicSpace_subtype_of_convex (convex_closedBall x r)

/-- Any compact convex subset `s` of a real normed space is compact and geodesic. -/
theorem compactSpace_and_isGeodesicSpace_of_isCompact_convex {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {s : Set F} (hc : IsCompact s) (hv : Convex ℝ s) :
    CompactSpace s ∧ IsGeodesicSpace s :=
  ⟨isCompact_iff_compactSpace.1 hc, isGeodesicSpace_subtype_of_convex hv⟩

/-- Any closed ball in `EuclideanSpace ℝ (Fin d)` is a compact geodesic metric space. -/
theorem compactSpace_and_isGeodesicSpace_closedBall_euclidean (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    CompactSpace (Metric.closedBall x r) ∧ IsGeodesicSpace (Metric.closedBall x r) :=
  compactSpace_and_isGeodesicSpace_of_isCompact_convex (isCompact_closedBall x r)
    (convex_closedBall x r)
end ConvexGeodesic

/-! ### 2. Compactness and weak-star homeomorphism of `WassersteinSpace p X` -/
section CompactWasserstein
/-- On a compact pseudometric space, every probability measure has finite `p`-moment. -/
theorem hasFiniteMoment_of_compactSpace {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (p : ℝ≥0∞) (μ : ProbabilityMeasure X) :
    HasFiniteMoment p (μ : Measure X) :=
  have : Nonempty X := μ.nonempty; TauCeti.hasFiniteMoment_of_boundedSpace (μ : Measure X)

/-- Equivalence identifying `WassersteinSpace p X` with `ProbabilityMeasure X` for compact `X`. -/
def equivProbabilityMeasureOfCompact (p : ℝ≥0∞) (X : Type*) [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] :
    WassersteinSpace p X ≃ ProbabilityMeasure X where
  toFun μ := (μ : ProbabilityMeasure X)
  invFun μ := WassersteinSpace.mk μ (hasFiniteMoment_of_compactSpace p μ)
  left_inv := WassersteinSpace.mk_coe; right_inv μ := WassersteinSpace.coe_mk μ _

/-- Definitional equation for `equivProbabilityMeasureOfCompact`. -/
theorem equivProbabilityMeasureOfCompact_def (p : ℝ≥0∞) (X : Type*) [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] :
    equivProbabilityMeasureOfCompact p X = ⟨fun μ ↦ (μ : ProbabilityMeasure X),
      fun μ ↦ WassersteinSpace.mk μ (hasFiniteMoment_of_compactSpace p μ),
      WassersteinSpace.mk_coe, fun μ ↦ WassersteinSpace.coe_mk μ _⟩ := by rfl

section PseudoCompact
variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

@[simp, grind =]
theorem equivProbabilityMeasureOfCompact_apply {p : ℝ≥0∞} (μ : WassersteinSpace p X) :
    equivProbabilityMeasureOfCompact p X μ = (μ : ProbabilityMeasure X) := by rfl

@[simp, grind =]
theorem equivProbabilityMeasureOfCompact_symm_apply {p : ℝ≥0∞} (μ : ProbabilityMeasure X) :
    (equivProbabilityMeasureOfCompact p X).symm μ =
      WassersteinSpace.mk μ (hasFiniteMoment_of_compactSpace p μ) := by rfl
end PseudoCompact

section MetricCompact
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- On a compact metric Borel space, `WassersteinSpace p X` has compact `univ` for `1 ≤ p < ∞`. -/
theorem isCompact_univ_wassersteinSpace {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    IsCompact (Set.univ : Set (WassersteinSpace p X)) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · rw [univ_eq_empty_iff.2 WassersteinSpace.isEmpty_of_isEmpty]; exact isCompact_empty
  · rw [← closure_univ]; refine
      WassersteinSpace.isCompact_closure_of_isTightMeasureSet_of_exists_setLIntegral_edist_rpow_le
        hp x₀ IsTightMeasureSet.of_compactSpace fun ε _ ↦ ?_
    let R : ℝ≥0 := ⟨Metric.diam (Set.univ : Set X) + 1, add_nonneg Metric.diam_nonneg zero_le_one⟩
    refine ⟨R, fun μ _ ↦ ?_⟩
    suffices h : {y : X | R ≤ nnDist x₀ y} = ∅ by simp [h]
    ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le, ← NNReal.coe_lt_coe]
    exact (Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace (mem_univ x₀)
      (mem_univ y)).trans_lt (lt_add_one _)

/-- Compactness of `WassersteinSpace p X` for compact `X` (`1 ≤ p < ∞`, not a global instance). -/
theorem compactSpace_wassersteinSpace {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    CompactSpace (WassersteinSpace p X) := ⟨isCompact_univ_wassersteinSpace hp⟩
end MetricCompact

/-- The canonical map `equivProbabilityMeasureOfCompact p X` is continuous. -/
theorem continuous_equivProbabilityMeasureOfCompact (p : ℝ≥0∞) (X : Type*) [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [Fact (1 ≤ p)] :
    Continuous (equivProbabilityMeasureOfCompact p X) :=
  WassersteinSpace.continuous_toProbabilityMeasure

/-- Homeomorphism between `WassersteinSpace p X` and `ProbabilityMeasure X` for `1 ≤ p < ∞`. -/
def homeomorphProbabilityMeasureOfCompact (p : ℝ≥0∞) (X : Type*) [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    WassersteinSpace p X ≃ₜ ProbabilityMeasure X :=
  @Continuous.homeoOfEquivCompactToT2 _ _ _ _ (compactSpace_wassersteinSpace hp) _
    (equivProbabilityMeasureOfCompact p X) (continuous_equivProbabilityMeasureOfCompact p X)

/-- Definitional equation for `homeomorphProbabilityMeasureOfCompact`. -/
theorem homeomorphProbabilityMeasureOfCompact_def (p : ℝ≥0∞) (X : Type*) [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    homeomorphProbabilityMeasureOfCompact p X hp = @Continuous.homeoOfEquivCompactToT2 _ _ _ _
      (compactSpace_wassersteinSpace hp) _ (equivProbabilityMeasureOfCompact p X)
      (continuous_equivProbabilityMeasureOfCompact p X) := by rfl

section MetricCompactSimp
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

@[simp, grind =]
theorem homeomorphProbabilityMeasureOfCompact_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (μ : WassersteinSpace p X) :
    homeomorphProbabilityMeasureOfCompact p X hp μ = (μ : ProbabilityMeasure X) :=
  let _ := compactSpace_wassersteinSpace (X := X) hp
  by rw [homeomorphProbabilityMeasureOfCompact_def, ← Homeomorph.coe_toEquiv,
    Continuous.toEquiv_homeoOfEquivCompactToT2, equivProbabilityMeasureOfCompact_apply]

@[simp, grind =]
theorem homeomorphProbabilityMeasureOfCompact_symm_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (μ : ProbabilityMeasure X) :
    (homeomorphProbabilityMeasureOfCompact p X hp).symm μ =
      WassersteinSpace.mk μ (hasFiniteMoment_of_compactSpace p μ) :=
  let _ := compactSpace_wassersteinSpace (X := X) hp
  by rw [homeomorphProbabilityMeasureOfCompact_def, ← Homeomorph.coe_symm_toEquiv,
    Continuous.toEquiv_homeoOfEquivCompactToT2, equivProbabilityMeasureOfCompact_symm_apply]

/-- Convergence in `WassersteinSpace p X` (`1 ≤ p < ∞`) equals weak convergence on compact `X`. -/
theorem tendsto_wassersteinSpace_iff_tendsto_probabilityMeasure {ι : Type*} {l : Filter ι}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {μs : ι → WassersteinSpace p X} {μ : WassersteinSpace p X} :
    Tendsto μs l (𝓝 μ) ↔
      Tendsto (fun i ↦ (μs i : ProbabilityMeasure X)) l (𝓝 (μ : ProbabilityMeasure X)) := by
  simpa only [Function.comp_def, homeomorphProbabilityMeasureOfCompact_apply] using
    (homeomorphProbabilityMeasureOfCompact p X hp).isEmbedding.tendsto_nhds_iff (f := μs)
end MetricCompactSimp
end CompactWasserstein

/-! ### 3. Empirical coupling bounds -/
section EmpiricalCoupling
private lemma aemeasurable_sum_dirac {κ Y β : Type*} [Fintype κ] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace β] (z : κ → Y) (c : ℝ≥0∞) (f : Y → β) :
    AEMeasurable f (∑ k : κ, c • Measure.dirac (z k)) := by
  classical
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp [aemeasurable_zero_measure]
  | @insert k s hk ih =>
      rw [Finset.sum_insert hk, aemeasurable_add_measure_iff]
      exact (eq_or_ne c 0).elim (fun h ↦ by simp [h, aemeasurable_zero_measure]) fun hc ↦
        ⟨(aemeasurable_smul_measure_iff hc).2 aemeasurable_dirac, ih⟩

variable {κ X : Type*} [Fintype κ] [Nonempty κ]

private lemma isCoupling_empiricalDiag [MeasurableSpace X] (x y : κ → X) :
    IsCoupling (∑ k : κ, ((Fintype.card κ : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (x k, y k))
      (empiricalMeasureOfFintype x : Measure X) (empiricalMeasureOfFintype y : Measure X) := by
  refine ⟨?_, ?_⟩ <;> [rw [Measure.fst, Measure.map_finset_sum' measurable_fst.aemeasurable];
    rw [Measure.snd, Measure.map_finset_sum' measurable_snd.aemeasurable]] <;>
  · rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure]; exact Finset.sum_congr rfl
      fun _ _ ↦ by rw [Measure.map_smul _ (by fun_prop), Measure.map_dirac' (by fun_prop)]

section PseudoEMetric
variable [PseudoEMetricSpace X] [MeasurableSpace X]

private lemma wassersteinEDist_empiricalMeasureOfFintype_rpow_le_aux {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp : p ≠ ∞) (x y : κ → X) (hae : AEMeasurable (fun z : X × X ↦ edist z.1 z.2)
      (∑ k : κ, ((Fintype.card κ : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (x k, y k)))
    (hdir : ∀ k : κ, ∫⁻ z : X × X, edist z.1 z.2 ^ p.toReal ∂Measure.dirac (x k, y k) =
      edist (x k) (y k) ^ p.toReal) :
    wassersteinEDist p (empiricalMeasureOfFintype x : Measure X)
      (empiricalMeasureOfFintype y : Measure X) ≤ (((Fintype.card κ : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ k : κ, edist (x k) (y k) ^ p.toReal) ^ (1 / p.toReal) := by
  refine (TauCeti.wassersteinEDist_le (isCoupling_empiricalDiag x y) p).trans_eq ?_
  rw [TauCeti.eLpNorm_eq_lintegral_rpow hp0 hp hae, lintegral_finsetSum_measure]
  simp_rw [lintegral_smul_measure, hdir, smul_eq_mul, ← Finset.mul_sum]

/-- General-`p` empirical coupling bound (`0 < p < ∞`) with measurable singletons. -/
theorem wassersteinEDist_empiricalMeasureOfFintype_rpow_le [MeasurableSingletonClass X]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (x y : κ → X) :
    wassersteinEDist p (empiricalMeasureOfFintype x : Measure X)
      (empiricalMeasureOfFintype y : Measure X) ≤ (((Fintype.card κ : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ k : κ, edist (x k) (y k) ^ p.toReal) ^ (1 / p.toReal) :=
  wassersteinEDist_empiricalMeasureOfFintype_rpow_le_aux hp0 hp x y
    (aemeasurable_sum_dirac (fun k ↦ (x k, y k)) _ _) fun _ ↦ lintegral_dirac _ _

/-- General-`p` empirical coupling bound (`0 < p < ∞`) under joint measurability of `edist`. -/
theorem wassersteinEDist_empiricalMeasureOfFintype_rpow_le_of_measurable_edist
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (x y : κ → X) : wassersteinEDist p (empiricalMeasureOfFintype x : Measure X)
      (empiricalMeasureOfFintype y : Measure X) ≤ (((Fintype.card κ : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ k : κ, edist (x k) (y k) ^ p.toReal) ^ (1 / p.toReal) :=
  wassersteinEDist_empiricalMeasureOfFintype_rpow_le_aux hp0 hp x y hd.aemeasurable
    fun _ ↦ lintegral_dirac' _ (hd.pow_const p.toReal)

/-- `W₁` empirical coupling bound with measurable singletons. -/
theorem wassersteinEDist_one_empiricalMeasureOfFintype_le [MeasurableSingletonClass X]
    (x y : κ → X) : wassersteinEDist 1 (empiricalMeasureOfFintype x : Measure X)
      (empiricalMeasureOfFintype y : Measure X) ≤
      ((Fintype.card κ : ℕ) : ℝ≥0∞)⁻¹ * ∑ k : κ, edist (x k) (y k) := by
  simpa only [ENNReal.toReal_one, ENNReal.rpow_one, div_one] using
    wassersteinEDist_empiricalMeasureOfFintype_rpow_le one_ne_zero ENNReal.one_ne_top x y

/-- `W₁` empirical coupling bound under joint measurability of `edist`. -/
theorem wassersteinEDist_one_empiricalMeasureOfFintype_le_of_measurable_edist
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (x y : κ → X) :
    wassersteinEDist 1 (empiricalMeasureOfFintype x : Measure X)
      (empiricalMeasureOfFintype y : Measure X) ≤
      ((Fintype.card κ : ℕ) : ℝ≥0∞)⁻¹ * ∑ k : κ, edist (x k) (y k) := by
  simpa only [ENNReal.toReal_one, ENNReal.rpow_one, div_one] using
    wassersteinEDist_empiricalMeasureOfFintype_rpow_le_of_measurable_edist hd one_ne_zero
      ENNReal.one_ne_top x y
end PseudoEMetric

section PseudoMetric
variable [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Every finite empirical distribution on a pseudometric space has finite `p`-moment. -/
theorem hasFiniteMoment_empiricalMeasureOfFintype (p : ℝ≥0∞) (x : κ → X) :
    HasFiniteMoment p (empiricalMeasureOfFintype x : Measure X) := by
  obtain ⟨k₀⟩ := ‹Nonempty κ›; let r : ℝ := ∑ k : κ, dist (x k₀) (x k)
  refine TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (s := Metric.closedBall (x k₀) r)
    (x k₀) Metric.isBounded_closedBall ?_
  have hm : MeasurableSet {a : X | a ∉ Metric.closedBall (x k₀) r} :=
    Metric.isClosed_closedBall.measurableSet.compl
  rw [ae_iff, TauCeti.Probability.empiricalMeasureOfFintype_apply hm, mul_eq_zero]
  refine Or.inr (Finset.sum_eq_zero fun k _ ↦ ?_); rw [Set.indicator_of_notMem]
  simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, not_not, dist_comm (x k) (x k₀)]
  exact Finset.single_le_sum (fun _ _ ↦ dist_nonneg) (Finset.mem_univ k)

/-- The finite empirical distribution `empiricalMeasureOfFintype x` in `WassersteinSpace p X`. -/
def empiricalWasserstein (p : ℝ≥0∞) (x : κ → X) : WassersteinSpace p X :=
  WassersteinSpace.mk (empiricalMeasureOfFintype x)
    (hasFiniteMoment_empiricalMeasureOfFintype p x)

/-- Definitional equation for `empiricalWasserstein`. -/
theorem empiricalWasserstein_def (p : ℝ≥0∞) (x : κ → X) :
    empiricalWasserstein p x = WassersteinSpace.mk (empiricalMeasureOfFintype x)
      (hasFiniteMoment_empiricalMeasureOfFintype p x) := by rfl

@[simp, grind =]
theorem coe_empiricalWasserstein (p : ℝ≥0∞) (x : κ → X) :
    (empiricalWasserstein p x : ProbabilityMeasure X) = empiricalMeasureOfFintype x :=
  WassersteinSpace.coe_mk _ _

/-- Any `mk` of `empiricalMeasureOfFintype x` equals `empiricalWasserstein p x`. -/
theorem mk_empiricalMeasureOfFintype_eq (p : ℝ≥0∞) (x : κ → X)
    (hx : HasFiniteMoment p (empiricalMeasureOfFintype x : Measure X)) :
    WassersteinSpace.mk (empiricalMeasureOfFintype x) hx = empiricalWasserstein p x :=
  WassersteinSpace.ext rfl
end PseudoMetric

section StandardBorel
variable [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [StandardBorelSpace X]

/-- General-`p` empirical coupling bound in `WassersteinSpace p X` for `1 ≤ p < ∞`. -/
theorem dist_empiricalWasserstein_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (x y : κ → X) :
    dist (empiricalWasserstein p x) (empiricalWasserstein p y) ≤
      ((Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, dist (x k) (y k) ^ p.toReal) ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hnn : 0 ≤ (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, dist (x k) (y k) ^ p.toReal :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg _)
  rw [WassersteinSpace.dist_def, coe_empiricalWasserstein, coe_empiricalWasserstein]
  refine ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg hnn _) <|
    (wassersteinEDist_empiricalMeasureOfFintype_rpow_le_of_measurable_edist
      measurable_edist hp0 hp x y).trans_eq ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg hnn (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg _]
  simp_rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp_pos.le]

/-- `W₁` empirical coupling bound in `WassersteinSpace 1 X`. -/
theorem dist_empiricalWasserstein_one_le (x y : κ → X) :
    dist (empiricalWasserstein 1 x) (empiricalWasserstein 1 y) ≤
      (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, dist (x k) (y k) := by
  simpa only [ENNReal.toReal_one, Real.rpow_one, div_one] using
    dist_empiricalWasserstein_le (p := 1) ENNReal.one_ne_top x y

/-- Uniform pointwise closeness implies empirical Wasserstein closeness. -/
theorem dist_empiricalWasserstein_lt {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {x y : κ → X} {ε : ℝ}
    (hxy : ∀ k, dist (x k) (y k) < ε) :
    dist (empiricalWasserstein p x) (empiricalWasserstein p y) < ε := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hcard : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have hlt : (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, dist (x k) (y k) ^ p.toReal < ε ^ p.toReal :=
    (mul_lt_mul_of_pos_left (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦
      Real.rpow_lt_rpow dist_nonneg (hxy k) hp_pos) (inv_pos.2 hcard)).trans_eq <| by
      simp [hcard.ne']
  exact (dist_empiricalWasserstein_le hp x y).trans_lt <| (Real.rpow_lt_rpow (mul_nonneg
    (by positivity) (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg _)) hlt
    (one_div_pos.2 hp_pos)).trans_eq <| by
    rw [← Real.rpow_mul (dist_nonneg.trans_lt (hxy ‹Nonempty κ›.some)).le,
      mul_one_div_cancel hp_pos.ne', Real.rpow_one]
end StandardBorel
end EmpiricalCoupling

/-! ### 4. Uniform empirical `W₁` rate on compact metric spaces -/
section UniformEmpiricalW1
private lemma integral_abs_iid_indicator_sub_le {Ω V : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [MeasurableSpace V] {M : ℕ} [NeZero M]
    {μ : Measure V} {X : Fin M → Ω → V} (h_indep : ProbabilityTheory.iIndepFun X P)
    (h_law : ∀ m : Fin M, ProbabilityTheory.HasLaw (X m) μ P) {S : Set V} (hS : MeasurableSet S) :
    ∫ ω, |((M : ℝ)⁻¹ * ∑ m : Fin M, S.indicator (1 : V → ℝ) (X m ω)) - μ.real S| ∂P ≤
      1 / (2 * Real.sqrt M) := by
  let φ : V → ℝ := S.indicator 1; have hφ_m : Measurable φ := measurable_const.indicator hS
  let Y : Fin M → Ω → ℝ := fun m ↦ φ ∘ X m; let Z : Ω → ℝ := fun ω ↦ (M : ℝ)⁻¹ * ∑ m, Y m ω
  have hY_mem (m) : MemLp (Y m) 2 P := MemLp.of_bound
    (hφ_m.comp_aemeasurable (h_law m).aemeasurable).aestronglyMeasurable 1 <|
    ae_of_all _ fun ω ↦ by by_cases h : X m ω ∈ S <;> simp [Y, φ, h]
  have hZ_mem : MemLp Z 2 P := (memLp_finsetSum _ fun m _ ↦ hY_mem m).const_mul _
  have hn : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have hZ_mean : ∫ ω, Z ω ∂P = μ.real S := by
    have hY_mean (m) : ∫ ω, Y m ω ∂P = μ.real S := by
      rw [(h_law m).integral_comp hφ_m.aestronglyMeasurable]; simp [φ, integral_indicator_one hS]
    simp only [Z, integral_const_mul, integral_finsetSum _ fun m _ ↦
      (hY_mem m).integrable one_le_two, hY_mean, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]
  have hZ_var : ProbabilityTheory.variance Z P ≤ (M : ℝ)⁻¹ * (1 / 4) := by
    have h2 : ∑ m : Fin M, ProbabilityTheory.variance (Y m) P ≤ (M : ℝ) * (1 / 4) :=
      (Finset.sum_le_card_nsmul _ _ (1 / 4 : ℝ) fun m _ ↦
        (ProbabilityTheory.variance_le_sq_of_bounded (a := 0) (b := 1) (ae_of_all _ fun ω ↦ by
          by_cases h : X m ω ∈ S <;> simp [Y, φ, h])
          (hY_mem m).aestronglyMeasurable.aemeasurable).trans_eq (by norm_num)).trans_eq (by simp)
    rw [show Z = fun ω ↦ (M : ℝ)⁻¹ * (∑ m : Fin M, Y m) ω from by ext ω; simp [Z],
      ProbabilityTheory.variance_const_mul, ProbabilityTheory.IndepFun.variance_sum
        (s := Finset.univ) (fun m _ ↦ hY_mem m) fun i _ j _ hij ↦
          (h_indep.indepFun hij).comp hφ_m hφ_m]
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq <| by
      rw [sq, mul_assoc, ← mul_assoc (M : ℝ)⁻¹ (M : ℝ), inv_mul_cancel₀ hn.ne', one_mul]
  let g : Ω → ℝ := fun ω ↦ Z ω - μ.real S; have hg_mem : MemLp g 2 P := hZ_mem.sub (memLp_const _)
  have hg_m := hg_mem.aestronglyMeasurable
  refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 <| calc
    ENNReal.ofReal (∫ ω, |g ω| ∂P) = eLpNorm g 1 P := by
      simp_rw [← Real.norm_eq_abs]; rw [ofReal_integral_norm_eq_lintegral_eNorm
        (hg_mem.integrable one_le_two), ← eLpNorm_one_eq_lintegral_eNorm hg_m]
    _ ≤ eLpNorm g 2 P := eLpNorm_le_eLpNorm_of_exponent_le one_le_two
    _ = (ProbabilityTheory.evariance Z P) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg_m,
        ProbabilityTheory.evariance, hZ_mean]; simp [g]
    _ ≤ ENNReal.ofReal (((M : ℝ)⁻¹ * (1 / 4)) ^ (1 / 2 : ℝ)) := by
      rw [← ProbabilityTheory.ofReal_variance hZ_mem, ← ENNReal.ofReal_rpow_of_nonneg
        (show (0 : ℝ) ≤ (M : ℝ)⁻¹ * (1 / 4) by positivity) (by norm_num)]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hZ_var) (by norm_num)).trans_eq ?_
  rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (inv_nonneg.2 hn.le), Real.sqrt_inv,
    show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; field_simp

private lemma exists_measurablePartition_compact {V : Type*} [MetricSpace V] [CompactSpace V]
    [MeasurableSpace V] [OpensMeasurableSpace V] {r : ℝ} (hr : 0 < r) :
    ∃ (K : ℕ) (A : Fin K → Set V) (c : Fin K → V), (∀ k, MeasurableSet (A k)) ∧
      (Pairwise fun i j ↦ Disjoint (A i) (A j)) ∧ (⋃ k, A k) = Set.univ ∧
        (∀ k, A k ⊆ Metric.ball (c k) r) := by
  classical
  obtain ⟨S, hS⟩ := (isCompact_univ : IsCompact (univ : Set V)).elim_finite_subcover
    (fun y : V ↦ Metric.ball y r) (fun _ ↦ Metric.isOpen_ball)
    fun x _ ↦ mem_iUnion.2 ⟨x, Metric.mem_ball_self hr⟩
  let e := S.equivFin.symm; let U : Fin S.card → Set V := fun k ↦ Metric.ball (e k : V) r
  refine ⟨S.card, fun k ↦ U k \ ⋃ (j : Fin S.card) (_ : j < k), U j, fun k ↦ (e k : V),
    fun _ ↦ measurableSet_ball.diff (.iUnion fun _ ↦ .iUnion fun _ ↦ measurableSet_ball),
    fun i j hij ↦ disjoint_left.2 fun x hxi hxj ↦ hij.lt_or_gt.elim (fun h ↦
      hxj.2 (mem_iUnion₂.2 ⟨i, h, hxi.1⟩)) fun h ↦ hxi.2 (mem_iUnion₂.2 ⟨j, h, hxj.1⟩),
    ?_, fun _ ↦ sdiff_subset⟩
  ext x; simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨y, hyS, hyx⟩ := mem_iUnion₂.1 (hS (mem_univ x))
  let Sx := Finset.univ.filter (x ∈ U ·)
  have hSx : Sx.Nonempty := ⟨e.symm ⟨y, hyS⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
    simpa only [U, congrArg Subtype.val (e.apply_symm_apply ⟨y, hyS⟩)] using hyx⟩⟩
  exact ⟨Sx.min' hSx, (Finset.mem_filter.1 (Finset.min'_mem Sx hSx)).2, fun hmem ↦
    (mem_iUnion₂.1 hmem).elim fun j ⟨hj, hxj⟩ ↦
      (Finset.min'_le Sx j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hxj⟩)).not_gt hj⟩

private lemma wassersteinOne_toReal_le_of_partition {V : Type*} [MetricSpace V] [CompactSpace V]
    [MeasurableSpace V] [BorelSpace V] {K : ℕ} {A : Fin K → Set V} {c : Fin K → V}
    (hA_meas : ∀ k, MeasurableSet (A k)) (hA_disj : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (hA_cov : (⋃ k, A k) = Set.univ) {r : ℝ} (hr : 0 < r)
    (hA_ball : ∀ k, A k ⊆ Metric.ball (c k) r) (μ ν : ProbabilityMeasure V) :
    (wassersteinEDist 1 (μ : Measure V) (ν : Measure V)).toReal ≤ 2 * r +
      Metric.diam (Set.univ : Set V) *
        ∑ k : Fin K, |(μ : Measure V).real (A k) - (ν : Measure V).real (A k)| := by
  classical
  obtain ⟨v₀⟩ := μ.nonempty; let D := Metric.diam (univ : Set V)
  have hU : (⋃ k ∈ (Finset.univ : Finset (Fin K)), A k) = univ := by simpa using hA_cov
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg (by positivity)
    (mul_nonneg Metric.diam_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))) ?_
  rw [TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero
    (hasFiniteMoment_of_compactSpace 1 μ) (hasFiniteMoment_of_compactSpace 1 ν) v₀]
  refine iSup₂_le fun f hf ↦ iSup_le fun hf0 ↦ ENNReal.ofReal_le_ofReal ?_
  have hfi (ρ : ProbabilityMeasure V) : Integrable f (ρ : Measure V) :=
    hf.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsplit (ρ : ProbabilityMeasure V) :
      ∫ x, f x ∂(ρ : Measure V) = ∑ k : Fin K, ∫ x in A k, f x ∂(ρ : Measure V) := by
    rw [← setIntegral_univ (μ := (ρ : Measure V)), ← hU, integral_biUnion_finset Finset.univ
      (fun k _ ↦ hA_meas k) (fun i _ j _ hij ↦ hA_disj hij) (fun k _ ↦ (hfi ρ).integrableOn)]
  have h_osc (ρ : ProbabilityMeasure V) (k : Fin K) : |∫ x in A k, f x ∂(ρ : Measure V) -
      (ρ : Measure V).real (A k) * f (c k)| ≤ r * (ρ : Measure V).real (A k) := by
    rw [← smul_eq_mul, ← setIntegral_const (c := f (c k)), ← integral_sub (hfi ρ).integrableOn
      (integrableOn_const (hs := measure_ne_top _ _)), ← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun x hx ↦ ?_
    have hd := hf.dist_le_mul x (c k); simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hd
    exact hd.trans (Metric.mem_ball.1 (hA_ball k hx)).le
  have hsum_real (ρ : ProbabilityMeasure V) : ∑ k : Fin K, (ρ : Measure V).real (A k) = 1 := by
    simp only [Measure.real_def]; rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _),
      ← measure_biUnion_finset (fun i _ j _ hij ↦ hA_disj hij) (fun k _ ↦ hA_meas k), hU,
      measure_univ, ENNReal.toReal_one]
  calc ∫ x, f x ∂(μ : Measure V) - ∫ x, f x ∂(ν : Measure V)
      ≤ |∑ k : Fin K, (∫ x in A k, f x ∂(μ : Measure V) - ∫ x in A k, f x ∂(ν : Measure V))| :=
        by rw [hsplit μ, hsplit ν, Finset.sum_sub_distrib]; exact le_abs_self _
    _ ≤ ∑ k : Fin K, |∫ x in A k, f x ∂(μ : Measure V) - ∫ x in A k, f x ∂(ν : Measure V)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin K, (r * (μ : Measure V).real (A k) + r * (ν : Measure V).real (A k) +
          D * |(μ : Measure V).real (A k) - (ν : Measure V).real (A k)|) :=
        Finset.sum_le_sum fun k _ ↦ by
          have h1 := hf.dist_le_mul (c k) v₀
          simp only [Real.dist_eq, hf0, sub_zero, NNReal.coe_one, one_mul] at h1
          have h3 := (abs_mul ((μ : Measure V).real (A k) - (ν : Measure V).real (A k))
            (f (c k))).trans_le <| (mul_le_mul_of_nonneg_left (h1.trans <|
              Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace (mem_univ _)
                (mem_univ _)) (abs_nonneg _)).trans_eq (mul_comm _ D)
          rw [sub_mul] at h3; have hμ := h_osc μ k; have hν := h_osc ν k
          rw [abs_le] at hμ hν h3 ⊢; constructor <;> linarith
    _ = 2 * r + D * ∑ k : Fin K, |(μ : Measure V).real (A k) - (ν : Measure V).real (A k)| := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hsum_real μ, hsum_real ν]; ring

/-- **Uniform empirical $W_1$ convergence rate on compact metric spaces.** -/
theorem tendsto_uniform_integral_wassersteinOne_empiricalMeasure
    {V : Type*} [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (μ : ProbabilityMeasure V) (X : Fin M → Ω → V), ProbabilityTheory.iIndepFun X P →
        (∀ m : Fin M, ProbabilityTheory.HasLaw (X m) (μ : Measure V) P) →
        ∫ ω, (wassersteinEDist 1 (μ : Measure V)
          (empiricalMeasureOfFintype (fun m ↦ X m ω) : Measure V)).toReal ∂P ≤ ε := by
  let r := ε / 4
  obtain ⟨K, A, c, hA_meas, hA_disj, hA_cov, hA_ball⟩ :=
    exists_measurablePartition_compact (V := V) (r := r) (by positivity)
  let D := Metric.diam (univ : Set V); let M₀ := Nat.ceil ((D * K / ε) ^ 2) + 1
  refine ⟨M₀, Nat.succ_pos _, fun M hM hMM₀ Ω _ P _ μ X h_indep h_law ↦ ?_⟩
  let emp : Ω → ProbabilityMeasure V := fun ω ↦ empiricalMeasureOfFintype (fun m ↦ X m ω)
  have hw_aem : AEStronglyMeasurable (fun ω ↦ (wassersteinEDist 1 (μ : Measure V)
      (emp ω : Measure V)).toReal) P := (((TauCeti.measurable_wassersteinEDist (X := V) 1).comp
    (measurable_const.prodMk measurable_id)).ennreal_toReal.comp_aemeasurable <|
    TauCeti.Probability.measurable_empiricalMeasureOfFintype.comp_aemeasurable
      (aemeasurable_pi_iff.2 fun m ↦ (h_law m).aemeasurable)).aestronglyMeasurable
  have hemp_real (ω) (k) : (emp ω : Measure V).real (A k) =
      (M : ℝ)⁻¹ * ∑ m : Fin M, (A k).indicator (1 : V → ℝ) (X m ω) := by
    rw [Measure.real_def, TauCeti.Probability.empiricalMeasureOfFintype_apply (hA_meas k),
      Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sum fun m _ ↦ by by_cases hm : X m ω ∈ A k <;> simp [hm]]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ by by_cases hm : X m ω ∈ A k <;> simp [hm]
  have hcell_int (k : Fin K) : Integrable (fun ω ↦
      |(μ : Measure V).real (A k) - (emp ω : Measure V).real (A k)|) P :=
    ((integrable_const _).sub ((integrable_finsetSum Finset.univ fun m _ ↦
      (integrable_const (1 : ℝ)).mono' (((measurable_const (a := (1 : ℝ))).indicator
        (hA_meas k)).comp_aemeasurable (h_law m).aemeasurable).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by by_cases hm : X m ω ∈ A k <;> simp [hm])).const_mul
        _)).abs.congr (.of_forall fun ω ↦ by simp only [Pi.sub_apply, hemp_real ω k]; rfl)
  have hcell_sum_int : Integrable (fun ω ↦ D * ∑ k : Fin K,
      |(μ : Measure V).real (A k) - (emp ω : Measure V).real (A k)|) P :=
    (integrable_finsetSum _ fun k _ ↦ hcell_int k).const_mul D
  have hpt (ω) : (wassersteinEDist 1 (μ : Measure V) (emp ω : Measure V)).toReal ≤
      2 * r + D * ∑ k : Fin K, |(μ : Measure V).real (A k) - (emp ω : Measure V).real (A k)| :=
    wassersteinOne_toReal_le_of_partition hA_meas hA_disj hA_cov (by positivity) hA_ball μ (emp ω)
  have hrate : D * (K * (1 / (2 * Real.sqrt M))) ≤ ε / 2 := by
    have h1 : D * K ≤ ε * Real.sqrt M := ((div_le_iff₀ hε).1 <| Real.le_sqrt_of_sq_le <|
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hMM₀)).trans_eq
      (mul_comm _ ε)
    simpa [mul_div_mul_right _ _ (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 (NeZero.pos M)))] using
      (div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ 2 * Real.sqrt M)).trans_eq' (by ring)
  calc ∫ ω, (wassersteinEDist 1 (μ : Measure V) (emp ω : Measure V)).toReal ∂P
      ≤ ∫ ω, (2 * r + D * ∑ k : Fin K,
          |(μ : Measure V).real (A k) - (emp ω : Measure V).real (A k)|) ∂P :=
        integral_mono (((integrable_const _).add hcell_sum_int).mono' hw_aem (ae_of_all _ fun ω ↦
          by rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact hpt ω))
          ((integrable_const _).add hcell_sum_int) hpt
    _ = 2 * r + D * ∑ k : Fin K,
          ∫ ω, |(μ : Measure V).real (A k) - (emp ω : Measure V).real (A k)| ∂P := by
        rw [integral_add (integrable_const _) hcell_sum_int, integral_const, Measure.real_def,
          measure_univ, ENNReal.toReal_one, one_smul, integral_const_mul,
          integral_finsetSum _ fun k _ ↦ hcell_int k]
    _ ≤ 2 * r + D * ∑ _k : Fin K, (1 / (2 * Real.sqrt M)) := by
        gcongr with k _; simp_rw [hemp_real _ k, abs_sub_comm ((μ : Measure V).real (A k))]
        exact integral_abs_iid_indicator_sub_le P h_indep h_law (hA_meas k)
    _ ≤ ε / 2 + ε / 2 := by simpa [r, Finset.sum_const, nsmul_eq_mul, mul_assoc,
        show 2 * (ε / 4) = ε / 2 by ring] using add_le_add (le_refl (ε / 2)) hrate
    _ = ε := add_halves ε
end UniformEmpiricalW1

/-! ### 5. Non-vacuity and sharpness witnesses -/
section Witnesses
/-- Non-vacuity witness: the unit closed ball in `EuclideanSpace ℝ (Fin 2)` yields a compact
geodesic metric Borel space whose `2`-Wasserstein space is compact. -/
theorem exists_compact_convex_wasserstein_witness :
    ∃ (V : Type) (_ : MetricSpace V) (_ : CompactSpace V) (_ : MeasurableSpace V)
      (_ : BorelSpace V), IsGeodesicSpace V ∧ CompactSpace (WassersteinSpace 2 V) := by
  let _ : MeasurableSpace (EuclideanSpace ℝ (Fin 2)) := borel _
  have : BorelSpace (EuclideanSpace ℝ (Fin 2)) := ⟨rfl⟩
  have hV := compactSpace_and_isGeodesicSpace_closedBall_euclidean 2 0 1
  exact ⟨_, inferInstance, hV.1, inferInstance, inferInstance, hV.2,
    @compactSpace_wassersteinSpace _ _ hV.1 _ _ 2 ⟨by norm_num⟩ ENNReal.ofNat_ne_top⟩

/-- Sharpness witness for `p ≠ ∞` on `[0, 1]`. -/
theorem not_tendsto_wassersteinEDist_top_Icc :
    ∃ (μs : ℕ → ProbabilityMeasure (Set.Icc (0 : ℝ) 1))
      (μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)), Tendsto μs atTop (𝓝 μ) ∧
      ∀ n : ℕ, wassersteinEDist ∞
        (μs n : Measure (Set.Icc (0 : ℝ) 1)) (μ : Measure (Set.Icc (0 : ℝ) 1)) = 1 := by
  let V := Icc (0 : ℝ) 1; let x₀ : V := ⟨0, left_mem_Icc.2 zero_le_one⟩
  let x₁ : V := ⟨1, right_mem_Icc.2 zero_le_one⟩; let w : ℕ → ℝ≥0∞ := fun n ↦ ((n : ℝ≥0∞) + 1)⁻¹
  have hw_le (n) : w n ≤ 1 := ENNReal.inv_le_one.2 le_add_self
  let μs : ℕ → ProbabilityMeasure V := fun n ↦ ⟨(1 - w n) • Measure.dirac x₀ +
    w n • Measure.dirac x₁, ⟨by simp [tsub_add_cancel_of_le (hw_le n)]⟩⟩
  refine ⟨μs, diracProba x₀, ?_, fun n ↦ ?_⟩
  · rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro g
    have hinv : Tendsto (fun n : ℕ ↦ (w n).toReal) atTop (𝓝 0) := by
      simpa [w, ENNReal.toReal_add, Function.comp_def] using tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have hint (n) : ∫ x, g x ∂(μs n : Measure V) =
        (1 - (w n).toReal) * g x₀ + (w n).toReal * g x₁ := by
      rw [show (μs n : Measure V) = (1 - w n) • Measure.dirac x₀ + w n • Measure.dirac x₁
          from rfl, integral_add_measure ((g.integrable _).smul_measure (by simp))
          ((g.integrable _).smul_measure (by simp [w])), integral_smul_measure,
        integral_smul_measure, integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
        ENNReal.toReal_sub_of_le (hw_le n) ENNReal.one_ne_top, ENNReal.toReal_one]
    simp_rw [hint]; simpa [diracProba] using (((tendsto_const_nhds (x := (1 : ℝ))).sub
      hinv).mul_const (g x₀)).add (hinv.mul_const (g x₁))
  · rw [show (diracProba x₀ : Measure V) = Measure.dirac x₀ from rfl,
      TauCeti.wassersteinEDist_dirac_right measurable_edist, eLpNorm_exponent_top
        measurable_edist_left.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm]
    refine le_antisymm (essSup_le_of_ae_le _ (.of_forall fun x ↦ ?_)) ?_
    · dsimp only; rw [eNorm_eq_self, edist_dist]; exact ENNReal.ofReal_le_one.2 <| by
        rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg x.property.1]; exact x.property.2
    · by_contra! hlt
      have hae : ∀ᵐ x ∂(μs n : Measure V), edist x x₀ < 1 :=
        (ae_le_essSup (f := fun x : V ↦ ‖edist x x₀‖ₑ) (μ := (μs n : Measure V))).mono
          fun x hx ↦ lt_of_le_of_lt (by simpa using hx) hlt
      have hnull : (μs n : Measure V) {x₁} = 0 := measure_mono_null (fun x hx ↦ by
        simp [mem_singleton_iff.1 hx, edist_dist, Subtype.dist_eq, x₁, x₀]) (ae_iff.1 hae)
      exact absurd ((ENNReal.inv_pos.2 (by simp) : 0 < w n).trans_le ((by
        change w n ≤ ((1 - w n) • Measure.dirac x₀ + w n • Measure.dirac x₁) {x₁}
        simp : w n ≤ (μs n : Measure V) {x₁}).trans_eq hnull)) (lt_irrefl _)
end Witnesses

end MeasureTheory.WassersteinCompact

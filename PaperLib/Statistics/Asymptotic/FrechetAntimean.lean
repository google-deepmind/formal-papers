module

public import PaperLib.Statistics.Asymptotic.UniformSLLN
public import PaperLib.Statistics.Estimation.FrechetMean.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Fréchet Antimean Consistency and Extrinsic Focal Projections

This module develops the asymptotic consistency theory and extrinsic Hilbert-space geometry of
Fréchet means and Fréchet antimeans (maximizers of expected squared distance) on compact metric
spaces:

1. The Fréchet squared-distance criterion `frechetSqFun Q p = ∫ x, dist p x ^ 2 ∂Q`, its
   nonnegativity, evaluation on Dirac and finite weighted Dirac measures, and its bridge to
   `TauCeti.Probability.empiricalMeasure` and `ProbabilityTheory.sampleAvgCriterion`.
2. The Fréchet mean and Fréchet antimean predicates (`IsFrechetMean`, `IsFrechetAntimean`) and
   antimean solution set (`frechetAntimeanSet`), building on `ProbabilityTheory.frechetMeanSet`
   from `PaperLib.Statistics.Estimation.FrechetMean.Basic`.
3. Uniform Lipschitz continuity of `frechetSqFun Q` on compact metric spaces, nonemptiness and
   compactness of `frechetMeanSet Q` and `frechetAntimeanSet Q`, almost-sure uniform convergence of
   empirical Fréchet criteria (`ae_tendsto_sup_abs_frechetSqFun_empirical_zero`), and Ziezold /
   Patrangenaru–Guo–Yao strong consistency into `Metric.thickening` neighborhoods and unique
   population limits.
4. Extrinsic Hilbert-space geometry: nearest and farthest projection sets (`nearestProjSet`,
   `farthestProjSet`), nonfocal and $\alpha$-nonfocal loci (`IsNonfocal`, `IsAlphaNonfocal`),
   canonical projection selectors (`nearestProj`, `farthestProj`), the Hilbert-space variance–bias
   decomposition, identification of chordal Fréchet antimeans and means with farthest and nearest
   projections of the extrinsic mean, equivalence of $\alpha$-nonfocality of the extrinsic mean
   with uniqueness of the Fréchet antimean, and continuity of `farthestProj` on the
   $\alpha$-nonfocal locus.
5. Active non-vacuity witnesses on the unit circle in `EuclideanSpace ℝ (Fin 2)` contrasting a
   unique $\alpha$-nonfocal Fréchet antimean against a focal two-point distribution with multiple
   antimeans.

## Main declarations

* `ProbabilityTheory.frechetSqFun`, `ProbabilityTheory.frechetSqFun_def`,
  `ProbabilityTheory.frechetSqFun_nonneg`, `ProbabilityTheory.frechetSqFun_dirac`,
  `ProbabilityTheory.frechetSqFun_sum_smul_dirac`,
  `ProbabilityTheory.frechetSqFun_empiricalMeasure_eq_sampleAvgCriterion`: Fréchet squared-distance
  criterion and empirical-measure bridge.
* `ProbabilityTheory.IsFrechetMean`, `ProbabilityTheory.IsFrechetAntimean`,
  `ProbabilityTheory.frechetAntimeanSet`, `ProbabilityTheory.isFrechetMean_iff_mem_frechetMeanSet`:
  Fréchet mean and antimean predicates and antimean set.
* `ProbabilityTheory.abs_frechetSqFun_sub_le`, `ProbabilityTheory.continuous_frechetSqFun`,
  `ProbabilityTheory.nonempty_frechetMeanSet`, `ProbabilityTheory.isCompact_frechetMeanSet`,
  `ProbabilityTheory.nonempty_frechetAntimeanSet`, `ProbabilityTheory.isCompact_frechetAntimeanSet`:
  Lipschitz continuity and compact existence.
* `ProbabilityTheory.ae_tendsto_sup_abs_frechetSqFun_empirical_zero`,
  `ProbabilityTheory.ae_eventually_frechetAntimeanSet_subset_thickening`,
  `ProbabilityTheory.ae_tendsto_of_mem_frechetAntimeanSet`,
  `ProbabilityTheory.ae_eventually_frechetMeanSet_subset_thickening`,
  `ProbabilityTheory.ae_tendsto_of_mem_frechetMeanSet`: almost-sure uniform convergence and strong
  consistency.
* `ProbabilityTheory.nearestProjSet`, `ProbabilityTheory.farthestProjSet`,
  `ProbabilityTheory.IsNonfocal`, `ProbabilityTheory.IsAlphaNonfocal`,
  `ProbabilityTheory.nearestProj`, `ProbabilityTheory.farthestProj`,
  `ProbabilityTheory.integral_norm_sub_sq_eq_add_norm_sq`,
  `ProbabilityTheory.frechetAntimeanSet_eq_preimage_farthestProjSet`,
  `ProbabilityTheory.frechetMeanSet_eq_preimage_nearestProjSet`,
  `ProbabilityTheory.isAlphaNonfocal_mean_iff_unique_frechetAntimean`,
  `ProbabilityTheory.continuousOn_farthestProj`: extrinsic Hilbert-space projection theory.
* `ProbabilityTheory.exists_frechetAntimean_circle_witnesses`: active non-vacuity witnesses on the
  unit circle in `EuclideanSpace ℝ (Fin 2)`.

## References

* Aaid Algahtani, Vic Patrangenaru, *Two Sample Test for Extrinsic Antimeans on Planar Kendall
  Shape Spaces with an Application to Medical Imaging*, arXiv:2107.04230 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory

/-! ### 1. Fréchet Squared-Distance Criterion and Empirical-Measure Bridge -/

section Criterion

/-- The **Fréchet squared-distance criterion** `∫ x, dist p x ^ 2 ∂Q` of a measure `Q` at a point
`p` in a pseudometric space `M`. -/
noncomputable def frechetSqFun {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    (Q : Measure M) (p : M) : ℝ :=
  ∫ x, dist p x ^ 2 ∂Q

/-- Unfolding lemma for `frechetSqFun`. -/
theorem frechetSqFun_def {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    (Q : Measure M) (p : M) :
    frechetSqFun Q p = ∫ x, dist p x ^ 2 ∂Q :=
  rfl

/-- The Fréchet squared-distance criterion is everywhere nonnegative. -/
theorem frechetSqFun_nonneg {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    (Q : Measure M) (p : M) :
    0 ≤ frechetSqFun Q p := by
  rw [frechetSqFun_def]
  exact integral_nonneg fun x ↦ sq_nonneg (dist p x)

/-- Evaluation of `frechetSqFun` on a Dirac measure `Measure.dirac x₀`. -/
@[simp]
theorem frechetSqFun_dirac {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] (x₀ p : M) :
    frechetSqFun (Measure.dirac x₀) p = dist p x₀ ^ 2 := by
  rw [frechetSqFun_def]
  exact integral_dirac' (fun x ↦ dist p x ^ 2) x₀
    ((continuous_const.dist continuous_id).pow 2).stronglyMeasurable

/-- Integrability of a strongly measurable function against a finite weighted sum of Dirac
measures with finite weights. -/
private lemma integrable_sum_smul_dirac {ι M E : Type*} [MeasurableSpace M]
    [NormedAddCommGroup E] (s : Finset ι) (w : ι → ℝ≥0∞) (hw : ∀ i ∈ s, w i ≠ ⊤)
    (x : ι → M) {f : M → E} (hf : StronglyMeasurable f) :
    Integrable f (∑ i ∈ s, w i • Measure.dirac (x i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact integrable_zero_measure
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((integrable_dirac' hf (by simp)).smul_measure
      (hw a (Finset.mem_insert_self a s))).add_measure
      (ih fun i hi ↦ hw i (Finset.mem_insert_of_mem hi))

/-- Evaluation of `frechetSqFun` on a finite weighted sum of Dirac measures with finite weights. -/
theorem frechetSqFun_sum_smul_dirac {ι M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] (s : Finset ι) (w : ι → ℝ≥0∞) (hw : ∀ i ∈ s, w i ≠ ⊤)
    (x : ι → M) (p : M) :
    frechetSqFun (∑ i ∈ s, w i • Measure.dirac (x i)) p =
      ∑ i ∈ s, (w i).toReal * dist p (x i) ^ 2 := by
  classical
  have hf : StronglyMeasurable (fun y : M ↦ dist p y ^ 2) :=
    ((continuous_const.dist continuous_id).pow 2).stronglyMeasurable
  rw [frechetSqFun_def]
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, integral_zero_measure]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure
        ((integrable_dirac' hf (by simp)).smul_measure (hw a (Finset.mem_insert_self a s)))
        (integrable_sum_smul_dirac s w (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)) x hf),
      integral_smul_measure, integral_dirac' _ (x a) hf, smul_eq_mul,
      ih (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi))]

/-- Bridge between `frechetSqFun` evaluated at the empirical measure of `n + 1` observations and
`sampleAvgCriterion` of the squared-distance family. -/
theorem frechetSqFun_empiricalMeasure_eq_sampleAvgCriterion {Ω M : Type*}
    [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    (X : ℕ → Ω → M) (n : ℕ) (ω : Ω) (p : M) :
    frechetSqFun (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure M) p =
      sampleAvgCriterion (fun k ω' q ↦ dist q (X k ω') ^ 2) (n + 1) ω p := by
  have hf : StronglyMeasurable (fun y : M ↦ dist p y ^ 2) :=
    ((continuous_const.dist continuous_id).pow 2).stronglyMeasurable
  rw [frechetSqFun_def, TauCeti.Probability.integral_empiricalMeasure hf, smul_eq_mul,
    sampleAvgCriterion_def]

end Criterion

/-! ### 2. Fréchet Mean and Fréchet Antimean Sets -/

section Definitions

variable {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]

/-- `p : M` is a **Fréchet mean** of `Q` if it minimizes `frechetSqFun Q` globally over `M`. -/
def IsFrechetMean (Q : Measure M) (p : M) : Prop :=
  ∀ q : M, frechetSqFun Q p ≤ frechetSqFun Q q

/-- Unfolding lemma for `IsFrechetMean`. -/
theorem isFrechetMean_def (Q : Measure M) (p : M) :
    IsFrechetMean Q p = ∀ q : M, frechetSqFun Q p ≤ frechetSqFun Q q :=
  rfl

/-- Characterization of `IsFrechetMean`. -/
@[simp, grind =]
theorem isFrechetMean_iff {Q : Measure M} {p : M} :
    IsFrechetMean Q p ↔ ∀ q : M, frechetSqFun Q p ≤ frechetSqFun Q q :=
  Iff.rfl

/-- Equivalence between `IsFrechetMean Q p` and membership in `frechetMeanSet Q`. -/
theorem isFrechetMean_iff_mem_frechetMeanSet {Q : Measure M} {p : M} :
    IsFrechetMean Q p ↔ p ∈ frechetMeanSet Q := by
  rw [isFrechetMean_iff, mem_frechetMeanSet_iff_forall_le]
  rfl

/-- `p : M` is a **Fréchet antimean** of `Q` if it maximizes `frechetSqFun Q` globally over `M`. -/
def IsFrechetAntimean (Q : Measure M) (p : M) : Prop :=
  ∀ q : M, frechetSqFun Q q ≤ frechetSqFun Q p

/-- Unfolding lemma for `IsFrechetAntimean`. -/
theorem isFrechetAntimean_def (Q : Measure M) (p : M) :
    IsFrechetAntimean Q p = ∀ q : M, frechetSqFun Q q ≤ frechetSqFun Q p :=
  rfl

/-- Characterization of `IsFrechetAntimean`. -/
@[simp, grind =]
theorem isFrechetAntimean_iff {Q : Measure M} {p : M} :
    IsFrechetAntimean Q p ↔ ∀ q : M, frechetSqFun Q q ≤ frechetSqFun Q p :=
  Iff.rfl

/-- The **Fréchet antimean set** `{p : M | IsFrechetAntimean Q p}` of global maximizers of
`frechetSqFun Q`. -/
def frechetAntimeanSet (Q : Measure M) : Set M :=
  {p : M | IsFrechetAntimean Q p}

/-- Unfolding lemma for `frechetAntimeanSet`. -/
theorem frechetAntimeanSet_def (Q : Measure M) :
    frechetAntimeanSet Q = {p : M | IsFrechetAntimean Q p} :=
  rfl

/-- Membership characterization for `frechetAntimeanSet`. -/
@[simp, grind =]
theorem mem_frechetAntimeanSet_iff {Q : Measure M} {p : M} :
    p ∈ frechetAntimeanSet Q ↔ IsFrechetAntimean Q p :=
  Iff.rfl

end Definitions

/-! ### 3. Compact Metric Spaces and Strong Consistency -/

section CompactConsistency

/-- Pointwise Lipschitz bound for `x ↦ dist p x ^ 2` on a compact metric space. -/
private lemma abs_dist_sq_sub_le_diam {M : Type*} [MetricSpace M] [CompactSpace M] (p q x : M) :
    |dist p x ^ 2 - dist q x ^ 2| ≤ 2 * Metric.diam (Set.univ : Set M) * dist p q := by
  have hdiff : |dist p x - dist q x| ≤ dist p q := abs_dist_sub_le p q x
  have hsum_nonneg : 0 ≤ dist p x + dist q x := add_nonneg dist_nonneg dist_nonneg
  have hp_le : dist p x ≤ Metric.diam (Set.univ : Set M) :=
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ p) (Set.mem_univ x)
  have hq_le : dist q x ≤ Metric.diam (Set.univ : Set M) :=
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ q) (Set.mem_univ x)
  have hsq : dist p x ^ 2 - dist q x ^ 2 = (dist p x - dist q x) * (dist p x + dist q x) := by
    ring
  rw [hsq, abs_mul, abs_of_nonneg hsum_nonneg]
  calc
    |dist p x - dist q x| * (dist p x + dist q x)
      ≤ dist p q * (2 * Metric.diam (Set.univ : Set M)) :=
        mul_le_mul hdiff (by linarith) hsum_nonneg dist_nonneg
    _ = 2 * Metric.diam (Set.univ : Set M) * dist p q := by ring

/-- Every continuous real-valued function on a compact space is integrable under a finite
measure. -/
private lemma integrable_of_continuous_of_compactSpace {M : Type*} [TopologicalSpace M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M] (Q : Measure M) [IsFiniteMeasure Q]
    {f : M → ℝ} (hf : Continuous f) :
    Integrable f Q := by
  rcases isEmpty_or_nonempty M with h_empty | h_ne
  · have hQ : Q = 0 := Measure.eq_zero_of_isEmpty Q
    rw [hQ]
    exact integrable_zero_measure
  · obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.norm.continuousOn
    refine Integrable.of_bound hf.aestronglyMeasurable ‖f x₀‖
      (Filter.Eventually.of_forall fun x ↦ ?_)
    exact hx₀ (Set.mem_univ x)

/-- Uniform Lipschitz continuity of `frechetSqFun Q` on a compact metric space with Lipschitz
constant `2 * Metric.diam Set.univ`. -/
theorem abs_frechetSqFun_sub_le {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (Q : Measure M) [IsProbabilityMeasure Q] (p q : M) :
    |frechetSqFun Q p - frechetSqFun Q q| ≤ 2 * Metric.diam (Set.univ : Set M) * dist p q := by
  have hp_int : Integrable (fun x ↦ dist p x ^ 2) Q :=
    integrable_of_continuous_of_compactSpace Q ((continuous_const.dist continuous_id).pow 2)
  have hq_int : Integrable (fun x ↦ dist q x ^ 2) Q :=
    integrable_of_continuous_of_compactSpace Q ((continuous_const.dist continuous_id).pow 2)
  rw [frechetSqFun_def, frechetSqFun_def, ← integral_sub hp_int hq_int]
  calc
    |∫ x, (dist p x ^ 2 - dist q x ^ 2) ∂Q|
      ≤ ∫ x, |dist p x ^ 2 - dist q x ^ 2| ∂Q := abs_integral_le_integral_abs
    _ ≤ ∫ _x, 2 * Metric.diam (Set.univ : Set M) * dist p q ∂Q :=
        integral_mono (hp_int.sub hq_int).abs (integrable_const _) (abs_dist_sq_sub_le_diam p q)
    _ = 2 * Metric.diam (Set.univ : Set M) * dist p q := by
        simp only [integral_const, probReal_univ, one_smul]

/-- Continuity of `frechetSqFun Q` on a compact metric space. -/
theorem continuous_frechetSqFun {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (Q : Measure M) [IsProbabilityMeasure Q] :
    Continuous (frechetSqFun Q) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  let L : ℝ := max (2 * Metric.diam (Set.univ : Set M)) 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  refine ⟨ε / L, div_pos hε hL_pos, fun q hq ↦ ?_⟩
  rw [Real.dist_eq]
  calc
    |frechetSqFun Q q - frechetSqFun Q p|
      ≤ 2 * Metric.diam (Set.univ : Set M) * dist q p := abs_frechetSqFun_sub_le Q q p
    _ ≤ L * dist q p := mul_le_mul_of_nonneg_right (le_max_left _ 1) dist_nonneg
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hq hL_pos
    _ = ε := mul_div_cancel₀ ε hL_pos.ne'

/-- Nonemptiness of `frechetMeanSet Q` on a nonempty compact metric space. -/
theorem nonempty_frechetMeanSet {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M]
    [MeasurableSpace M] [BorelSpace M] (Q : Measure M) [IsProbabilityMeasure Q] :
    (frechetMeanSet Q).Nonempty := by
  obtain ⟨p₀, _, hp₀⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty (continuous_frechetSqFun Q).continuousOn
  exact ⟨p₀, mem_frechetMeanSet_iff_forall_le.mpr fun q ↦ hp₀ (Set.mem_univ q)⟩

/-- Compactness of `frechetMeanSet Q` on a compact metric space. -/
theorem isCompact_frechetMeanSet {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (Q : Measure M) [IsProbabilityMeasure Q] :
    IsCompact (frechetMeanSet Q) := by
  have heq : frechetMeanSet Q = ⋂ q : M, {p : M | frechetSqFun Q p ≤ frechetSqFun Q q} := by
    ext p
    simp only [mem_frechetMeanSet_iff_forall_le, frechetMeanFunction_def, frechetSqFun_def,
      Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  refine (isClosed_iInter fun q ↦
    isClosed_le (continuous_frechetSqFun Q) continuous_const).isCompact

/-- Nonemptiness of `frechetAntimeanSet Q` on a nonempty compact metric space. -/
theorem nonempty_frechetAntimeanSet {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M]
    [MeasurableSpace M] [BorelSpace M] (Q : Measure M) [IsProbabilityMeasure Q] :
    (frechetAntimeanSet Q).Nonempty := by
  obtain ⟨p₀, _, hp₀⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty (continuous_frechetSqFun Q).continuousOn
  exact ⟨p₀, fun q ↦ hp₀ (Set.mem_univ q)⟩

/-- Compactness of `frechetAntimeanSet Q` on a compact metric space. -/
theorem isCompact_frechetAntimeanSet {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (Q : Measure M) [IsProbabilityMeasure Q] :
    IsCompact (frechetAntimeanSet Q) := by
  have heq : frechetAntimeanSet Q = ⋂ q : M, {p : M | frechetSqFun Q q ≤ frechetSqFun Q p} := by
    ext p
    simp only [mem_frechetAntimeanSet_iff, isFrechetAntimean_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  refine (isClosed_iInter fun q ↦
    isClosed_le continuous_const (continuous_frechetSqFun Q)).isCompact

/-- Pathwise almost-sure uniform convergence of empirical `frechetSqFun` to `frechetSqFun Q` on a
compact metric space. -/
private lemma ae_uniform_tendsto_frechetSqFun_empirical {Ω M : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {Q : Measure M} [IsProbabilityMeasure Q] {X : ℕ → Ω → M}
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hlaw : P.map (X 0) = Q) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n in atTop, ∀ p : M,
      |frechetSqFun (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure M) p -
        frechetSqFun Q p| < ε := by
  let D : ℝ := 2 * Metric.diam (Set.univ : Set M)
  have hD_nonneg : 0 ≤ D := mul_nonneg zero_lt_two.le Metric.diam_nonneg
  have huslln := ae_uniform_tendsto_sampleAvgCriterion_of_iid (μ := P)
    (Θ := (Set.univ : Set M)) (Z := X)
    (f := fun x p ↦ dist p x ^ 2) (env := fun _ ↦ D)
    isCompact_univ hindep hident (fun _ ↦ hD_nonneg)
    (fun x p₁ _ p₂ _ ↦ abs_dist_sq_sub_le_diam p₁ p₂ x)
    (fun p _ ↦ ((continuous_const.dist continuous_id).pow 2).measurable)
    measurable_const
    (fun p _ ↦ by
      have hint_Q : Integrable (fun x ↦ dist p x ^ 2) (P.map (X 0)) := by
        rw [hlaw]
        exact integrable_of_continuous_of_compactSpace Q
          ((continuous_const.dist continuous_id).pow 2)
      exact (integrable_map_measure
        ((continuous_const.dist continuous_id).pow 2).aestronglyMeasurable
        (hident 0).aemeasurable_fst).mp hint_Q)
    (integrable_const D)
  filter_upwards [huslln] with ω hω ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hω ε hε)
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn p ↦ ?_⟩
  have h_eq_crit :
      frechetSqFun (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure M) p =
        sampleAvgCriterion (fun k ω' q ↦ dist q (X k ω') ^ 2) (n + 1) ω p :=
    frechetSqFun_empiricalMeasure_eq_sampleAvgCriterion X n ω p
  have hg : Continuous (fun x : M ↦ dist p x ^ 2) :=
    (continuous_const.dist continuous_id).pow 2
  have h_eq_Q : ∫ ω', dist p (X 0 ω') ^ 2 ∂P = frechetSqFun Q p := by
    rw [frechetSqFun_def, ← hlaw,
      integral_map (hident 0).aemeasurable_fst hg.aestronglyMeasurable]
  rw [h_eq_crit, ← h_eq_Q]
  exact hN (n + 1) (Nat.le_succ_of_le hn) p (Set.mem_univ p)

/-- **Almost-sure uniform convergence of empirical Fréchet squared-distance criteria**: on a
nonempty compact metric space `M`, for pairwise independent identically distributed `X` with law
`Q`, the supremum deviation `sup_p |frechetSqFun Q_n(ω) p - frechetSqFun Q p|` converges almost
surely to `0`. -/
theorem ae_tendsto_sup_abs_frechetSqFun_empirical_zero {Ω M : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    [MetricSpace M] [CompactSpace M] [Nonempty M]
    [MeasurableSpace M] [BorelSpace M] {Q : Measure M} [IsProbabilityMeasure Q]
    {X : ℕ → Ω → M}
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hlaw : P.map (X 0) = Q) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ sSup (Set.range fun p : M ↦
      |frechetSqFun (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure M) p -
        frechetSqFun Q p|)) atTop (𝓝 0) := by
  filter_upwards [ae_uniform_tendsto_frechetSqFun_empirical hindep hident hlaw] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hω (ε / 2) (half_pos hε))
  refine ⟨N, fun n hn ↦ ?_⟩
  let g : M → ℝ := fun p ↦
    |frechetSqFun (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure M) p -
      frechetSqFun Q p|
  have hg_cont : Continuous g :=
    ((continuous_frechetSqFun _).sub (continuous_frechetSqFun Q)).abs
  have h_nonneg : 0 ≤ sSup (Set.range g) := by
    obtain ⟨p₀⟩ := ‹Nonempty M›
    have hbdd : BddAbove (Set.range g) := (isCompact_range hg_cont).bddAbove
    exact le_trans (abs_nonneg _) (le_csSup hbdd ⟨p₀, rfl⟩)
  have h_le : sSup (Set.range g) ≤ ε / 2 := by
    refine csSup_le (Set.range_nonempty g) ?_
    rintro _ ⟨p, rfl⟩
    exact (hN n hn p).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h_nonneg]
  linarith

/-- Deterministic thickening inclusion for global maximizers of uniformly convergent continuous
functions on a nonempty compact metric space. -/
private lemma eventually_argmax_subset_thickening {M : Type*} [MetricSpace M] [CompactSpace M]
    [Nonempty M] {F_n : ℕ → M → ℝ} {F : M → ℝ} (hF : Continuous F)
    (hunif : ∀ δ > 0, ∀ᶠ n in atTop, ∀ p : M, |F_n n p - F p| < δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, {p : M | ∀ q : M, F_n n q ≤ F_n n p} ⊆
      Metric.thickening ε {p : M | ∀ q : M, F q ≤ F p} := by
  let A : Set M := {p : M | ∀ q : M, F q ≤ F p}
  let K : Set M := (Metric.thickening ε A)ᶜ
  obtain ⟨p₀, _, hp₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hF.continuousOn
  have hp₀A : p₀ ∈ A := fun q ↦ hp₀ (Set.mem_univ q)
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · refine Filter.Eventually.of_forall fun n p _ ↦ ?_
    by_contra hp
    have hpK : p ∈ K := hp
    rw [hK_empty] at hpK
    exact hpK
  · have hK_comp : IsCompact K := (isClosed_compl_iff.mpr Metric.isOpen_thickening).isCompact
    obtain ⟨pK, hpK_mem, hpK_max⟩ := hK_comp.exists_isMaxOn hK_ne hF.continuousOn
    have hpK_notA : pK ∉ A := fun hmem ↦
      hpK_mem (Metric.mem_thickening_iff.mpr ⟨pK, hmem, by simpa only [dist_self] using hε⟩)
    have hlt : F pK < F p₀ := by
      simp only [A, Set.mem_ofPred_eq, not_forall, not_le] at hpK_notA
      obtain ⟨q, hq⟩ := hpK_notA
      exact hq.trans_le (hp₀A q)
    let δ : ℝ := (F p₀ - F pK) / 3
    have hδ_pos : 0 < δ := by positivity
    filter_upwards [hunif δ hδ_pos] with n hn p hp_max
    by_contra hp_not
    have hpK_le : F p ≤ F pK := hpK_max hp_not
    have h1 : |F_n n p - F p| < δ := hn p
    have h2 : |F_n n p₀ - F p₀| < δ := hn p₀
    have h3 : F_n n p₀ ≤ F_n n p := hp_max p₀
    dsimp only [δ] at h1 h2
    linarith [(abs_lt.mp h1).2, (abs_lt.mp h2).1]

/-- Deterministic thickening inclusion for global minimizers of uniformly convergent continuous
functions on a nonempty compact metric space. -/
private lemma eventually_argmin_subset_thickening {M : Type*} [MetricSpace M] [CompactSpace M]
    [Nonempty M] {F_n : ℕ → M → ℝ} {F : M → ℝ} (hF : Continuous F)
    (hunif : ∀ δ > 0, ∀ᶠ n in atTop, ∀ p : M, |F_n n p - F p| < δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, {p : M | ∀ q : M, F_n n p ≤ F_n n q} ⊆
      Metric.thickening ε {p : M | ∀ q : M, F p ≤ F q} := by
  have hunif_neg : ∀ δ > 0, ∀ᶠ n in atTop, ∀ p : M, |(-F_n n p) - (-F p)| < δ := by
    intro δ hδ
    filter_upwards [hunif δ hδ] with n hn p
    have heq : |-F_n n p - -F p| = |F_n n p - F p| := by
      rw [← abs_neg]
      congr 1
      ring
    rw [heq]
    exact hn p
  have hmax := eventually_argmax_subset_thickening hF.neg hunif_neg hε
  filter_upwards [hmax] with n hn p hp
  have hp' : p ∈ {x : M | ∀ q : M, -F_n n q ≤ -F_n n x} := fun q ↦ neg_le_neg (hp q)
  have hmem := hn hp'
  have hset : {x : M | ∀ q : M, (-F) q ≤ (-F) x} = {x : M | ∀ q : M, F x ≤ F q} := by
    ext x
    simp only [Set.mem_ofPred_eq, Pi.neg_apply, neg_le_neg_iff]
  rwa [hset] at hmem

/-- **Ziezold / Patrangenaru–Guo–Yao setwise strong consistency for Fréchet antimeans**: on a
nonempty compact metric space `M`, for every `ε > 0`, the empirical Fréchet antimean set is almost
surely eventually contained in the `ε`-thickening of `frechetAntimeanSet Q`. -/
theorem ae_eventually_frechetAntimeanSet_subset_thickening {Ω M : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    [MetricSpace M] [CompactSpace M] [Nonempty M]
    [MeasurableSpace M] [BorelSpace M] {Q : Measure M} [IsProbabilityMeasure Q]
    {X : ℕ → Ω → M}
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hlaw : P.map (X 0) = Q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      frechetAntimeanSet
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure M) ⊆
        Metric.thickening ε (frechetAntimeanSet Q) := by
  filter_upwards [ae_uniform_tendsto_frechetSqFun_empirical hindep hident hlaw] with ω hω
  exact eventually_argmax_subset_thickening (continuous_frechetSqFun Q) hω hε

/-- **Strong consistency of unique Fréchet antimean estimators**: when
`frechetAntimeanSet Q = {αμ}`, any sequence of empirical Fréchet antimeans `a_hat n ω` converges
almost surely to `αμ`. -/
theorem ae_tendsto_of_mem_frechetAntimeanSet {Ω M : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    [MetricSpace M] [CompactSpace M] [Nonempty M]
    [MeasurableSpace M] [BorelSpace M] {Q : Measure M} [IsProbabilityMeasure Q]
    {X : ℕ → Ω → M} {a_hat : ℕ → Ω → M} {αμ : M}
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hlaw : P.map (X 0) = Q)
    (huniq : frechetAntimeanSet Q = {αμ})
    (hmem : ∀ n ω, a_hat n ω ∈
      frechetAntimeanSet (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure M)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ a_hat n ω) atTop (𝓝 αμ) := by
  filter_upwards [ae_uniform_tendsto_frechetSqFun_empirical hindep hident hlaw] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsub := eventually_argmax_subset_thickening (continuous_frechetSqFun Q) hω hε
  rw [show {p : M | ∀ q : M, frechetSqFun Q q ≤ frechetSqFun Q p} =
        frechetAntimeanSet Q from rfl,
    huniq, Metric.thickening_singleton] at hsub
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hsub
  exact ⟨N, fun n hn ↦ Metric.mem_ball.mp (hN n hn (hmem n ω))⟩

/-- **Ziezold setwise strong consistency for Fréchet means**: on a nonempty compact metric space
`M`, for every `ε > 0`, the empirical Fréchet mean set is almost surely eventually contained in the
`ε`-thickening of `frechetMeanSet Q`. -/
theorem ae_eventually_frechetMeanSet_subset_thickening {Ω M : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    [MetricSpace M] [CompactSpace M] [Nonempty M]
    [MeasurableSpace M] [BorelSpace M] {Q : Measure M} [IsProbabilityMeasure Q]
    {X : ℕ → Ω → M}
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hlaw : P.map (X 0) = Q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      frechetMeanSet
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure M) ⊆
        Metric.thickening ε (frechetMeanSet Q) := by
  have hset_eq (μ : Measure M) :
      frechetMeanSet μ = {p : M | ∀ q : M, frechetSqFun μ p ≤ frechetSqFun μ q} := by
    ext p
    simp only [mem_frechetMeanSet_iff_forall_le, frechetMeanFunction_def, frechetSqFun_def,
      Set.mem_ofPred_eq]
  filter_upwards [ae_uniform_tendsto_frechetSqFun_empirical hindep hident hlaw] with ω hω
  simp_rw [hset_eq]
  exact eventually_argmin_subset_thickening (continuous_frechetSqFun Q) hω hε

/-- **Strong consistency of unique Fréchet mean estimators**: when `frechetMeanSet Q = {μ₀}`, any
sequence of empirical Fréchet means `m_hat n ω` converges almost surely to `μ₀`. -/
theorem ae_tendsto_of_mem_frechetMeanSet {Ω M : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    [MetricSpace M] [CompactSpace M] [Nonempty M]
    [MeasurableSpace M] [BorelSpace M] {Q : Measure M} [IsProbabilityMeasure Q]
    {X : ℕ → Ω → M} {m_hat : ℕ → Ω → M} {μ₀ : M}
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hlaw : P.map (X 0) = Q)
    (huniq : frechetMeanSet Q = {μ₀})
    (hmem : ∀ n ω, m_hat n ω ∈
      frechetMeanSet (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure M)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ m_hat n ω) atTop (𝓝 μ₀) := by
  have hset_Q :
      {p : M | ∀ q : M, frechetSqFun Q p ≤ frechetSqFun Q q} = frechetMeanSet Q := by
    ext p
    simp only [mem_frechetMeanSet_iff_forall_le, frechetMeanFunction_def, frechetSqFun_def,
      Set.mem_ofPred_eq]
  filter_upwards [ae_uniform_tendsto_frechetSqFun_empirical hindep hident hlaw] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsub := eventually_argmin_subset_thickening (continuous_frechetSqFun Q) hω hε
  rw [hset_Q, huniq, Metric.thickening_singleton] at hsub
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hsub
  refine ⟨N, fun n hn ↦ Metric.mem_ball.mp (hN n hn ?_)⟩
  have hm := hmem n ω
  simp only [mem_frechetMeanSet_iff_forall_le, frechetMeanFunction_def, frechetSqFun_def,
    Set.mem_ofPred_eq] at hm ⊢
  exact hm

end CompactConsistency

/-! ### 4. Extrinsic Hilbert-Space Projections and Focal Loci -/

section ExtrinsicHilbert

/-- The **nearest projection set** `{z ∈ S | ∀ w ∈ S, ‖y - z‖ ≤ ‖y - w‖}` of `y` onto `S`. -/
def nearestProjSet {E : Type*} [NormedAddCommGroup E] (S : Set E) (y : E) : Set E :=
  {z ∈ S | ∀ w ∈ S, ‖y - z‖ ≤ ‖y - w‖}

/-- Unfolding lemma for `nearestProjSet`. -/
theorem nearestProjSet_def {E : Type*} [NormedAddCommGroup E] (S : Set E) (y : E) :
    nearestProjSet S y = {z ∈ S | ∀ w ∈ S, ‖y - z‖ ≤ ‖y - w‖} :=
  rfl

/-- Membership characterization for `nearestProjSet`. -/
@[simp, grind =]
theorem mem_nearestProjSet_iff {E : Type*} [NormedAddCommGroup E] {S : Set E} {y z : E} :
    z ∈ nearestProjSet S y ↔ z ∈ S ∧ ∀ w ∈ S, ‖y - z‖ ≤ ‖y - w‖ :=
  Iff.rfl

/-- The **farthest projection set** `{z ∈ S | ∀ w ∈ S, ‖y - w‖ ≤ ‖y - z‖}` of `y` onto `S`. -/
def farthestProjSet {E : Type*} [NormedAddCommGroup E] (S : Set E) (y : E) : Set E :=
  {z ∈ S | ∀ w ∈ S, ‖y - w‖ ≤ ‖y - z‖}

/-- Unfolding lemma for `farthestProjSet`. -/
theorem farthestProjSet_def {E : Type*} [NormedAddCommGroup E] (S : Set E) (y : E) :
    farthestProjSet S y = {z ∈ S | ∀ w ∈ S, ‖y - w‖ ≤ ‖y - z‖} :=
  rfl

/-- Membership characterization for `farthestProjSet`. -/
@[simp, grind =]
theorem mem_farthestProjSet_iff {E : Type*} [NormedAddCommGroup E] {S : Set E} {y z : E} :
    z ∈ farthestProjSet S y ↔ z ∈ S ∧ ∀ w ∈ S, ‖y - w‖ ≤ ‖y - z‖ :=
  Iff.rfl

/-- `y : E` is **nonfocal** with respect to `j : M → E` if `nearestProjSet (Set.range j) y` is a
singleton. -/
def IsNonfocal {M E : Type*} [NormedAddCommGroup E] (j : M → E) (y : E) : Prop :=
  ∃! z : E, z ∈ nearestProjSet (Set.range j) y

/-- Unfolding lemma for `IsNonfocal`. -/
theorem isNonfocal_def {M E : Type*} [NormedAddCommGroup E] (j : M → E) (y : E) :
    IsNonfocal j y = ∃! z : E, z ∈ nearestProjSet (Set.range j) y :=
  rfl

/-- Characterization of `IsNonfocal`. -/
@[simp, grind =]
theorem isNonfocal_iff {M E : Type*} [NormedAddCommGroup E] {j : M → E} {y : E} :
    IsNonfocal j y ↔ ∃! z : E, z ∈ nearestProjSet (Set.range j) y :=
  Iff.rfl

/-- `y : E` is **$\alpha$-nonfocal** (antifocal-regular) with respect to `j : M → E` if
`farthestProjSet (Set.range j) y` is a singleton. -/
def IsAlphaNonfocal {M E : Type*} [NormedAddCommGroup E] (j : M → E) (y : E) : Prop :=
  ∃! z : E, z ∈ farthestProjSet (Set.range j) y

/-- Unfolding lemma for `IsAlphaNonfocal`. -/
theorem isAlphaNonfocal_def {M E : Type*} [NormedAddCommGroup E] (j : M → E) (y : E) :
    IsAlphaNonfocal j y = ∃! z : E, z ∈ farthestProjSet (Set.range j) y :=
  rfl

/-- Characterization of `IsAlphaNonfocal`. -/
@[simp, grind =]
theorem isAlphaNonfocal_iff {M E : Type*} [NormedAddCommGroup E] {j : M → E} {y : E} :
    IsAlphaNonfocal j y ↔ ∃! z : E, z ∈ farthestProjSet (Set.range j) y :=
  Iff.rfl

/-- Canonical selector choosing a point in `nearestProjSet S y` whenever it is nonempty. -/
noncomputable def nearestProj {E : Type*} [NormedAddCommGroup E] (S : Set E) (y : E) : E := by
  classical
  exact if h : (nearestProjSet S y).Nonempty then h.choose else 0

/-- Unfolding lemma for `nearestProj`. -/
theorem nearestProj_def {E : Type*} [NormedAddCommGroup E] (S : Set E) (y : E) :
    nearestProj S y = by
      classical
      exact if h : (nearestProjSet S y).Nonempty then h.choose else 0 :=
  rfl

/-- Specification lemma for `nearestProj`: whenever `nearestProjSet S y` is nonempty,
`nearestProj S y ∈ nearestProjSet S y`. -/
theorem nearestProj_spec {E : Type*} [NormedAddCommGroup E] {S : Set E} {y : E}
    (hne : (nearestProjSet S y).Nonempty) :
    nearestProj S y ∈ nearestProjSet S y := by
  classical
  rw [nearestProj_def]
  split_ifs
  exact hne.choose_spec

/-- Canonical selector choosing a point in `farthestProjSet S y` whenever it is nonempty. -/
noncomputable def farthestProj {E : Type*} [NormedAddCommGroup E] (S : Set E) (y : E) : E := by
  classical
  exact if h : (farthestProjSet S y).Nonempty then h.choose else 0

/-- Unfolding lemma for `farthestProj`. -/
theorem farthestProj_def {E : Type*} [NormedAddCommGroup E] (S : Set E) (y : E) :
    farthestProj S y = by
      classical
      exact if h : (farthestProjSet S y).Nonempty then h.choose else 0 :=
  rfl

/-- Specification lemma for `farthestProj`: whenever `farthestProjSet S y` is nonempty,
`farthestProj S y ∈ farthestProjSet S y`. -/
theorem farthestProj_spec {E : Type*} [NormedAddCommGroup E] {S : Set E} {y : E}
    (hne : (farthestProjSet S y).Nonempty) :
    farthestProj S y ∈ farthestProjSet S y := by
  classical
  rw [farthestProj_def]
  split_ifs
  exact hne.choose_spec

/-- Nonemptiness of `nearestProjSet S y` for a nonempty compact set `S`. -/
theorem nonempty_nearestProjSet_of_isCompact {E : Type*} [NormedAddCommGroup E] {S : Set E}
    (hS : IsCompact S) (hne : S.Nonempty) (y : E) :
    (nearestProjSet S y).Nonempty := by
  obtain ⟨z₀, hz₀S, hz₀⟩ :=
    hS.exists_isMinOn hne (continuous_const.sub continuous_id).norm.continuousOn
  exact ⟨z₀, hz₀S, fun w hw ↦ hz₀ hw⟩

/-- Nonemptiness of `farthestProjSet S y` for a nonempty compact set `S`. -/
theorem nonempty_farthestProjSet_of_isCompact {E : Type*} [NormedAddCommGroup E] {S : Set E}
    (hS : IsCompact S) (hne : S.Nonempty) (y : E) :
    (farthestProjSet S y).Nonempty := by
  obtain ⟨z₀, hz₀S, hz₀⟩ :=
    hS.exists_isMaxOn hne (continuous_const.sub continuous_id).norm.continuousOn
  exact ⟨z₀, hz₀S, fun w hw ↦ hz₀ hw⟩

/-- **Hilbert-space variance–bias identity**: for a probability measure `Q` and a square-integrable
map `j : M → E` into a real Hilbert space `E` with Bochner mean `μ = ∫ x, j x ∂Q`,
`∫ x, ‖j x - v‖ ^ 2 ∂Q = (∫ x, ‖j x - μ‖ ^ 2 ∂Q) + ‖μ - v‖ ^ 2` for every `v : E`. -/
theorem integral_norm_sub_sq_eq_add_norm_sq {M E : Type*} [MeasurableSpace M]
    {Q : Measure M} [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {j : M → E} (hj_int : Integrable j Q) (hj_sq : Integrable (fun x ↦ ‖j x‖ ^ 2) Q) (v : E) :
    (∫ x, ‖j x - v‖ ^ 2 ∂Q) =
      (∫ x, ‖j x - ∫ y, j y ∂Q‖ ^ 2 ∂Q) + ‖(∫ y, j y ∂Q) - v‖ ^ 2 := by
  set μ : E := ∫ y, j y ∂Q
  have h_center_int : Integrable (fun x ↦ j x - μ) Q := hj_int.sub (integrable_const μ)
  have h_center_zero : ∫ x, (j x - μ) ∂Q = 0 := by
    rw [integral_sub hj_int (integrable_const μ), integral_const, probReal_univ,
      one_smul, sub_self]
  have h_var_meas : AEStronglyMeasurable (fun x ↦ ‖j x - μ‖ ^ 2) Q :=
    (continuous_norm.pow 2).comp_aestronglyMeasurable h_center_int.aestronglyMeasurable
  have h_var_int : Integrable (fun x ↦ ‖j x - μ‖ ^ 2) Q := by
    refine Integrable.mono' ((hj_sq.const_mul 2).add (integrable_const (2 * ‖μ‖ ^ 2)))
      h_var_meas (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖j x - μ‖ ≤ ‖j x‖ + ‖μ‖ := norm_sub_le (j x) μ
    nlinarith [sq_nonneg (‖j x‖ - ‖μ‖), norm_nonneg (j x - μ)]
  let L : E →L[ℝ] ℝ := (innerSL ℝ).flip (μ - v)
  have hL_apply : ∀ w : E, L w = inner ℝ w (μ - v) := fun w ↦ rfl
  have h_cross_int : Integrable (fun x ↦ 2 * inner ℝ (j x - μ) (μ - v)) Q := by
    have h1 : Integrable (fun x ↦ L (j x - μ)) Q := L.integrable_comp h_center_int
    simpa only [hL_apply] using h1.const_mul 2
  have h_cross_zero : ∫ x, 2 * inner ℝ (j x - μ) (μ - v) ∂Q = 0 := by
    have h1 : ∫ x, L (j x - μ) ∂Q = L (∫ x, (j x - μ) ∂Q) := L.integral_comp_comm h_center_int
    rw [integral_const_mul]
    simp only [hL_apply] at h1
    rw [h1, h_center_zero, inner_zero_left, mul_zero]
  have h_pw : ∀ x : M,
      ‖j x - v‖ ^ 2 = ‖j x - μ‖ ^ 2 + 2 * inner ℝ (j x - μ) (μ - v) + ‖μ - v‖ ^ 2 := by
    intro x
    have hsplit : j x - v = (j x - μ) + (μ - v) := by abel
    rw [hsplit, norm_add_sq_real]
  simp_rw [h_pw]
  rw [integral_add (f := fun x ↦ ‖j x - μ‖ ^ 2 + 2 * inner ℝ (j x - μ) (μ - v))
      (g := fun _ ↦ ‖μ - v‖ ^ 2) (h_var_int.add h_cross_int) (integrable_const _),
    integral_add (f := fun x ↦ ‖j x - μ‖ ^ 2)
      (g := fun x ↦ 2 * inner ℝ (j x - μ) (μ - v)) h_var_int h_cross_int,
    h_cross_zero, add_zero, integral_const, probReal_univ, one_smul]

/-- **Extrinsic characterization of chordal Fréchet antimeans**: when `dist p q = ‖j q - j p‖`,
`frechetAntimeanSet Q` coincides with the preimage under `j` of `farthestProjSet (Set.range j) μ`,
where `μ = ∫ y, j y ∂Q`. -/
theorem frechetAntimeanSet_eq_preimage_farthestProjSet {M E : Type*} [PseudoMetricSpace M]
    [MeasurableSpace M] {Q : Measure M} [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {j : M → E} (hm : ∀ p q : M, dist p q = ‖j q - j p‖)
    (hj_int : Integrable j Q) (hj_sq : Integrable (fun x ↦ ‖j x‖ ^ 2) Q) :
    frechetAntimeanSet Q = j ⁻¹' farthestProjSet (Set.range j) (∫ y, j y ∂Q) := by
  set μ : E := ∫ y, j y ∂Q
  ext p
  simp only [mem_frechetAntimeanSet_iff, isFrechetAntimean_iff, Set.mem_preimage,
    mem_farthestProjSet_iff, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  have hcrit : ∀ r : M, frechetSqFun Q r = (∫ x, ‖j x - μ‖ ^ 2 ∂Q) + ‖μ - j r‖ ^ 2 := by
    intro r
    rw [frechetSqFun_def]
    simp_rw [hm r]
    exact integral_norm_sub_sq_eq_add_norm_sq hj_int hj_sq (j r)
  simp_rw [hcrit]
  refine ⟨fun h ↦ ⟨⟨p, rfl⟩, fun q ↦ ?_⟩, fun ⟨_, h⟩ q ↦ ?_⟩
  · have hsq : ‖μ - j q‖ ^ 2 ≤ ‖μ - j p‖ ^ 2 := by linarith [h q]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  · have hsq : ‖μ - j q‖ ^ 2 ≤ ‖μ - j p‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (h q)
    linarith

/-- **Extrinsic characterization of chordal Fréchet means**: when `dist p q = ‖j q - j p‖`,
`frechetMeanSet Q` coincides with the preimage under `j` of `nearestProjSet (Set.range j) μ`,
where `μ = ∫ y, j y ∂Q`. -/
theorem frechetMeanSet_eq_preimage_nearestProjSet {M E : Type*} [PseudoMetricSpace M]
    [MeasurableSpace M] {Q : Measure M} [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {j : M → E} (hm : ∀ p q : M, dist p q = ‖j q - j p‖)
    (hj_int : Integrable j Q) (hj_sq : Integrable (fun x ↦ ‖j x‖ ^ 2) Q) :
    frechetMeanSet Q = j ⁻¹' nearestProjSet (Set.range j) (∫ y, j y ∂Q) := by
  set μ : E := ∫ y, j y ∂Q
  ext p
  simp only [mem_frechetMeanSet_iff_forall_le, frechetMeanFunction_def, Set.mem_preimage,
    mem_nearestProjSet_iff, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  have hcrit : ∀ r : M, frechetSqFun Q r = (∫ x, ‖j x - μ‖ ^ 2 ∂Q) + ‖μ - j r‖ ^ 2 := by
    intro r
    rw [frechetSqFun_def]
    simp_rw [hm r]
    exact integral_norm_sub_sq_eq_add_norm_sq hj_int hj_sq (j r)
  simp_rw [frechetSqFun_def] at hcrit
  simp_rw [hcrit]
  refine ⟨fun h ↦ ⟨⟨p, rfl⟩, fun q ↦ ?_⟩, fun ⟨_, h⟩ q ↦ ?_⟩
  · have hsq : ‖μ - j p‖ ^ 2 ≤ ‖μ - j q‖ ^ 2 := by linarith [h q]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  · have hsq : ‖μ - j p‖ ^ 2 ≤ ‖μ - j q‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (h q)
    linarith

/-- **Uniqueness of the chordal Fréchet antimean via $\alpha$-nonfocality**: for an injective
chordal embedding `j : M → E`, the extrinsic mean `μ = ∫ y, j y ∂Q` is $\alpha$-nonfocal with
respect to `j` if and only if `Q` has a unique Fréchet antimean. -/
theorem isAlphaNonfocal_mean_iff_unique_frechetAntimean {M E : Type*} [PseudoMetricSpace M]
    [MeasurableSpace M] {Q : Measure M} [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {j : M → E} (hinj : Function.Injective j) (hm : ∀ p q : M, dist p q = ‖j q - j p‖)
    (hj_int : Integrable j Q) (hj_sq : Integrable (fun x ↦ ‖j x‖ ^ 2) Q) :
    IsAlphaNonfocal j (∫ y, j y ∂Q) ↔ ∃! p : M, p ∈ frechetAntimeanSet Q := by
  have hset := frechetAntimeanSet_eq_preimage_farthestProjSet hm hj_int hj_sq
  rw [isAlphaNonfocal_iff]
  constructor
  · rintro ⟨z₀, hz₀, huniq⟩
    obtain ⟨p₀, rfl⟩ := hz₀.1
    refine ⟨p₀, ?_, fun p hp ↦ ?_⟩
    · dsimp only
      rw [hset, Set.mem_preimage]
      exact hz₀
    · dsimp only at hp
      rw [hset, Set.mem_preimage] at hp
      exact hinj (huniq (j p) hp)
  · rintro ⟨p₀, hp₀, huniq⟩
    rw [hset, Set.mem_preimage] at hp₀
    refine ⟨j p₀, hp₀, fun z hz ↦ ?_⟩
    obtain ⟨p, rfl⟩ := hz.1
    have hp : p ∈ frechetAntimeanSet Q := by
      rw [hset, Set.mem_preimage]
      exact hz
    rw [huniq p hp]

/-- **Continuity of the farthest projection on the $\alpha$-nonfocal locus**: when `M` is nonempty
and compact and `j : M → E` is continuous, `farthestProj (Set.range j)` is continuous on
`{y : E | IsAlphaNonfocal j y}`. -/
theorem continuousOn_farthestProj {M E : Type*} [TopologicalSpace M] [CompactSpace M] [Nonempty M]
    [NormedAddCommGroup E] {j : M → E} (hj : Continuous j) :
    ContinuousOn (farthestProj (Set.range j)) {y : E | IsAlphaNonfocal j y} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine SeqContinuous.continuous fun u y hlim ↦ ?_
  set S : Set E := Set.range j
  have hS_comp : IsCompact S := isCompact_range hj
  have hS_ne : S.Nonempty := Set.range_nonempty j
  have hy_spec : farthestProj S y.val ∈ farthestProjSet S y.val :=
    farthestProj_spec (nonempty_farthestProjSet_of_isCompact hS_comp hS_ne y.val)
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hfreq : ∃ᶠ n in atTop, ε ≤ dist (farthestProj S (u n).val) (farthestProj S y.val) :=
    Filter.frequently_atTop.mpr hnot
  obtain ⟨ψ, hψ_mono, hψ_dist⟩ := extraction_of_frequently_atTop hfreq
  have hmemS : ∀ k, farthestProj S (u (ψ k)).val ∈ S := fun k ↦
    (farthestProj_spec (nonempty_farthestProjSet_of_isCompact hS_comp hS_ne (u (ψ k)).val)).1
  obtain ⟨z₁, hz₁S, χ, hχ_mono, hχ_lim⟩ := hS_comp.tendsto_subseq hmemS
  let φ : ℕ → ℕ := ψ ∘ χ
  have hφ_mono : StrictMono φ := hψ_mono.comp hχ_mono
  have hdist_ge : ε ≤ dist z₁ (farthestProj S y.val) := by
    have hcont : Tendsto (fun k ↦ dist (farthestProj S (u (φ k)).val) (farthestProj S y.val))
        atTop (𝓝 (dist z₁ (farthestProj S y.val))) :=
      hχ_lim.dist tendsto_const_nhds
    exact ge_of_tendsto' hcont fun k ↦ hψ_dist (χ k)
  have hne : z₁ ≠ farthestProj S y.val := fun heq ↦ by
    rw [heq, dist_self] at hdist_ge
    linarith
  have h_le_k : ∀ k,
      ‖(u (φ k)).val - farthestProj S y.val‖ ≤ ‖(u (φ k)).val - farthestProj S (u (φ k)).val‖ :=
    fun k ↦
      (farthestProj_spec (nonempty_farthestProjSet_of_isCompact hS_comp hS_ne (u (φ k)).val)).2
        (farthestProj S y.val) hy_spec.1
  have hlim_val : Tendsto (fun n ↦ (u n).val) atTop (𝓝 y.val) :=
    continuous_subtypeVal.tendsto y |>.comp hlim
  have h_lim_lhs : Tendsto (fun k ↦ ‖(u (φ k)).val - farthestProj S y.val‖) atTop
      (𝓝 ‖y.val - farthestProj S y.val‖) :=
    ((hlim_val.comp hφ_mono.tendsto_atTop).sub tendsto_const_nhds).norm
  have h_lim_rhs : Tendsto (fun k ↦ ‖(u (φ k)).val - farthestProj S (u (φ k)).val‖) atTop
      (𝓝 ‖y.val - z₁‖) :=
    ((hlim_val.comp hφ_mono.tendsto_atTop).sub hχ_lim).norm
  have hnorm_ge : ‖y.val - farthestProj S y.val‖ ≤ ‖y.val - z₁‖ :=
    le_of_tendsto_of_tendsto' h_lim_lhs h_lim_rhs h_le_k
  have hz₁_far : z₁ ∈ farthestProjSet S y.val :=
    ⟨hz₁S, fun w hw ↦ (hy_spec.2 w hw).trans hnorm_ge⟩
  obtain ⟨_, _, huniq⟩ := y.property
  exact hne ((huniq z₁ hz₁_far).trans (huniq (farthestProj S y.val) hy_spec).symm)

end ExtrinsicHilbert

/-! ### 5. Active Non-Vacuity Witnesses on the Unit Circle in `ℝ²` -/

section Witnesses

private noncomputable def circleUnitVec : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

private lemma norm_circleUnitVec : ‖circleUnitVec‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [circleUnitVec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, abs_one, abs_zero, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, Real.sqrt_one]

private lemma norm_sub_circle_sq (y : EuclideanSpace ℝ (Fin 2))
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ‖y - z.val‖ ^ 2 = ‖y‖ ^ 2 - 2 * inner ℝ y z.val + 1 := by
  have hz1 : ‖z.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
  rw [norm_sub_sq_real, hz1, one_pow]

/-- **Active non-vacuity witnesses on the unit circle in `EuclideanSpace ℝ (Fin 2)`**:
1. For weights `(3/4, 1/4)` on antipodal points `p₁ = (1, 0)` and `p₂ = (-1, 0)`, the extrinsic
   mean `(1/2, 0)` is $\alpha$-nonfocal and `frechetAntimeanSet Q₁ = {p₂}` is a singleton.
2. For balanced weights `(1/2, 1/2)` on `p₁` and `p₂`, the extrinsic mean is `0` (focal),
   `¬ IsAlphaNonfocal Subtype.val 0`, and both `p₁` and `p₂` belong to `frechetAntimeanSet Q₂`
   with `p₁ ≠ p₂`. -/
theorem exists_frechetAntimean_circle_witnesses :
    ∃ (Q₁ Q₂ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (p₁ p₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      IsProbabilityMeasure Q₁ ∧
      IsProbabilityMeasure Q₂ ∧
      IsAlphaNonfocal (Subtype.val :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2))
        (∫ x, x.val ∂Q₁) ∧
      frechetAntimeanSet Q₁ = {p₂} ∧
      ¬ IsAlphaNonfocal (Subtype.val :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2))
        (∫ x, x.val ∂Q₂) ∧
      p₁ ∈ frechetAntimeanSet Q₂ ∧
      p₂ ∈ frechetAntimeanSet Q₂ ∧
      p₁ ≠ p₂ := by
  let S1 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  let j : S1 → EuclideanSpace ℝ (Fin 2) := Subtype.val
  let e₀ : EuclideanSpace ℝ (Fin 2) := circleUnitVec
  let p₁ : S1 := ⟨e₀, mem_sphere_zero_iff_norm.mpr norm_circleUnitVec⟩
  let p₂ : S1 := ⟨-e₀, by rw [mem_sphere_zero_iff_norm, norm_neg]; exact norm_circleUnitVec⟩
  have hp_ne : p₁ ≠ p₂ := by
    intro h
    have h0 := congr_arg (fun p : S1 ↦ p.val.ofLp 0) h
    simp only [p₁, p₂, e₀, circleUnitVec, PiLp.neg_apply, Matrix.cons_val_zero] at h0
    linarith
  have hm_chord : ∀ x y : S1, dist x y = ‖j y - j x‖ := fun x y ↦ by
    rw [Subtype.dist_eq, dist_eq_norm, norm_sub_rev]
  let Q₁ : Measure S1 :=
    ENNReal.ofReal (3 / 4) • Measure.dirac p₁ +
      ENNReal.ofReal (1 / 4) • Measure.dirac p₂
  let Q₂ : Measure S1 :=
    ENNReal.ofReal (1 / 2) • Measure.dirac p₁ +
      ENNReal.ofReal (1 / 2) • Measure.dirac p₂
  have hQ₁_prob : IsProbabilityMeasure Q₁ := by
    refine ⟨?_⟩
    simp only [Q₁, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    norm_num
  have hQ₂_prob : IsProbabilityMeasure Q₂ := by
    refine ⟨?_⟩
    simp only [Q₂, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hj_cont : Continuous j := continuous_subtypeVal
  have hj_int₁ : Integrable j Q₁ :=
    ((integrable_dirac' hj_cont.stronglyMeasurable (by simp)).smul_measure
      ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac' hj_cont.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_ne_top)
  have hj_sq₁ : Integrable (fun x : S1 ↦ ‖j x‖ ^ 2) Q₁ :=
    integrable_of_continuous_of_compactSpace Q₁ (hj_cont.norm.pow 2)
  have hj_int₂ : Integrable j Q₂ :=
    ((integrable_dirac' hj_cont.stronglyMeasurable (by simp)).smul_measure
      ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac' hj_cont.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_ne_top)
  have hj_sq₂ : Integrable (fun x : S1 ↦ ‖j x‖ ^ 2) Q₂ :=
    integrable_of_continuous_of_compactSpace Q₂ (hj_cont.norm.pow 2)
  have hmean₁ : (∫ x, j x ∂Q₁) = (1 / 2 : ℝ) • e₀ := by
    rw [integral_add_measure
      ((integrable_dirac' hj_cont.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac' hj_cont.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      integral_dirac' j p₁ hj_cont.stronglyMeasurable,
      integral_dirac' j p₂ hj_cont.stronglyMeasurable]
    simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 4),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4), j, p₁, p₂,
      smul_neg, ← sub_eq_add_neg, ← sub_smul]
    norm_num
  have hmean₂ : (∫ x, j x ∂Q₂) = 0 := by
    rw [integral_add_measure
      ((integrable_dirac' hj_cont.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac' hj_cont.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      integral_dirac' j p₁ hj_cont.stronglyMeasurable,
      integral_dirac' j p₂ hj_cont.stronglyMeasurable]
    simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), j, p₁, p₂, smul_neg]
    exact add_neg_cancel _
  have h_inner_e₀ : ∀ w : EuclideanSpace ℝ (Fin 2), inner ℝ e₀ w = w.ofLp 0 := by
    intro w
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [e₀, circleUnitVec, Fin.sum_univ_two, dotProduct]
    norm_num
  have hfar₁ : ∀ z : S1, ‖(1 / 2 : ℝ) • e₀ - z.val‖ ≤ ‖(1 / 2 : ℝ) • e₀ - p₂.val‖ := by
    intro z
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sub_circle_sq _ z, norm_sub_circle_sq _ p₂]
    have h1 : inner ℝ ((1 / 2 : ℝ) • e₀) z.val = (1 / 2 : ℝ) * z.val.ofLp 0 := by
      rw [real_inner_smul_left, h_inner_e₀]
    have h2 : inner ℝ ((1 / 2 : ℝ) • e₀) p₂.val = -(1 / 2 : ℝ) := by
      rw [real_inner_smul_left, h_inner_e₀]
      simp only [p₂, e₀, circleUnitVec, PiLp.neg_apply, Matrix.cons_val_zero]
      norm_num
    have hz_coord : -(1 : ℝ) ≤ z.val.ofLp 0 := by
      have ha : |z.val.ofLp 0| ≤ ‖z.val‖ := PiLp.norm_apply_le z.val 0
      have hz1 : ‖z.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
      rw [hz1, abs_le] at ha
      exact ha.1
    linarith
  have hset₁ : frechetAntimeanSet Q₁ = {p₂} := by
    rw [frechetAntimeanSet_eq_preimage_farthestProjSet hm_chord hj_int₁ hj_sq₁, hmean₁]
    ext z
    simp only [Set.mem_preimage, mem_farthestProjSet_iff, Set.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hle⟩ ↦ ?_, fun heq ↦ ?_⟩
    · have heq_norm : ‖(1 / 2 : ℝ) • e₀ - z.val‖ = ‖(1 / 2 : ℝ) • e₀ - p₂.val‖ :=
        le_antisymm (hfar₁ z) (hle p₂)
      have heq_sq : ‖(1 / 2 : ℝ) • e₀ - z.val‖ ^ 2 = ‖(1 / 2 : ℝ) • e₀ - p₂.val‖ ^ 2 := by
        rw [heq_norm]
      rw [norm_sub_circle_sq _ z, norm_sub_circle_sq _ p₂] at heq_sq
      have h1 : inner ℝ ((1 / 2 : ℝ) • e₀) z.val = (1 / 2 : ℝ) * z.val.ofLp 0 := by
        rw [real_inner_smul_left, h_inner_e₀]
      have h2 : inner ℝ ((1 / 2 : ℝ) • e₀) p₂.val = -(1 / 2 : ℝ) := by
        rw [real_inner_smul_left, h_inner_e₀]
        simp only [p₂, e₀, circleUnitVec, PiLp.neg_apply, Matrix.cons_val_zero]
        norm_num
      have hz0 : z.val.ofLp 0 = -1 := by linarith
      have hdiff_norm : ‖z.val - p₂.val‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real]
        have hz1 : ‖z.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
        have hp2_1 : ‖p₂.val‖ = 1 := mem_sphere_zero_iff_norm.mp p₂.property
        have hzp2 : inner ℝ z.val p₂.val = -z.val.ofLp 0 := by
          rw [real_inner_comm]
          simp only [p₂, inner_neg_left, h_inner_e₀]
        rw [hz1, hp2_1, hzp2, hz0]
        ring
      have hdiff_zero : z.val = p₂.val :=
        sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_norm))
      exact Subtype.ext hdiff_zero
    · subst heq
      exact ⟨⟨p₂, rfl⟩, hfar₁⟩
  have hnonfocal₁ : IsAlphaNonfocal j (∫ x, j x ∂Q₁) := by
    rw [isAlphaNonfocal_mean_iff_unique_frechetAntimean Subtype.val_injective hm_chord
      hj_int₁ hj_sq₁, hset₁]
    exact ⟨p₂, rfl, fun _ hy ↦ hy⟩
  have hset₂ : frechetAntimeanSet Q₂ = Set.univ := by
    rw [frechetAntimeanSet_eq_preimage_farthestProjSet hm_chord hj_int₂ hj_sq₂, hmean₂]
    ext z
    simp only [Set.mem_preimage, mem_farthestProjSet_iff, Set.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff, zero_sub, norm_neg, Set.mem_univ, iff_true]
    refine ⟨⟨z, rfl⟩, fun w ↦ ?_⟩
    rw [mem_sphere_zero_iff_norm.mp w.property, mem_sphere_zero_iff_norm.mp z.property]
  have hnot_nonfocal₂ : ¬ IsAlphaNonfocal j (∫ x, j x ∂Q₂) := by
    rw [isAlphaNonfocal_mean_iff_unique_frechetAntimean Subtype.val_injective hm_chord
      hj_int₂ hj_sq₂, hset₂]
    rintro ⟨p₀, _, huniq⟩
    exact hp_ne ((huniq p₁ (Set.mem_univ _)).trans (huniq p₂ (Set.mem_univ _)).symm)
  exact ⟨Q₁, Q₂, p₁, p₂, hQ₁_prob, hQ₂_prob, hnonfocal₁, hset₁, hnot_nonfocal₂,
    by simp only [hset₂, Set.mem_univ], by simp only [hset₂, Set.mem_univ], hp_ne⟩

end Witnesses

end ProbabilityTheory

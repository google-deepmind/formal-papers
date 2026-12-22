module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.Probability.Kernel.Randomization

/-!
# Fernique's Almost-Sure Skorokhod Parametrization on Polish Spaces

This module proves Fernique's universal almost-sure parametrization theorem (1988) for Borel
probability measures on Polish spaces under standard Lean axioms, together with base-case and
sharpness witnesses:

1. **Fernique parametrizations (`IsFerniqueParametrization`, `IsFerniqueParametrizationIcc`)**:
   a map `Φ : ProbabilityMeasure Y → unitInterval → Y` (or `ℝ → Y` with `volume.restrict (Icc 0 1)`)
   such that every `Φ ν` is measurable with law `ν` and weak convergence `νs n → ν₀` is
   equivalent to `volume`-almost-sure convergence `Φ (νs n) ω → Φ ν₀ ω`.
2. **Randomized dyadic ball partition trees (`exists_null_frontier_randomized_ball_tree`)**:
   on any nonempty separable metric space with dense sequence `a : ℕ → Y`, randomizing ball radii
   in `[2 ^ (-(k + 2)), 2 ^ (-(k + 1))]` under product Lebesgue measure produces nested countable
   Borel partitions whose cell boundaries are simultaneously `ν₀`-null almost surely.
3. **Existence of Fernique parametrizations (`exists_ferniqueParametrization`,
   `exists_ferniqueParametrization_Icc`)**: constructing the universal realization on
   `((ℕ × ℕ → unitInterval) × unitInterval)` and transporting it to `unitInterval` via a
   measure-preserving Borel coding.
4. **Base-case and sharpness results**: Dirac specialization (`IsFerniqueParametrization.dirac_ae`),
   failure of continuous realizations for `(1 / 2) (δ₀ + δ₁)` on `ℝ`
   (`not_exists_continuous_realization_half_dirac`), and failure of everywhere convergence after
   null-set modification (`exists_modified_ferniqueParametrization_not_forall_tendsto`).

## Main declarations

* `MeasureTheory.ProbabilityMeasure.IsFerniqueParametrization`,
  `MeasureTheory.ProbabilityMeasure.IsFerniqueParametrizationIcc`: universal almost-sure
  Skorokhod parametrization predicates on `unitInterval` and `(ℝ, volume.restrict (Set.Icc 0 1))`.
* `MeasureTheory.Measure.exists_null_frontier_randomized_ball_tree`: existence of randomized
  dyadic ball partition trees with almost-surely `ν₀`-null cell boundaries.
* `MeasureTheory.ProbabilityMeasure.exists_ferniqueParametrization`,
  `MeasureTheory.ProbabilityMeasure.exists_ferniqueParametrization_Icc`: Fernique's parametrization
  theorem on arbitrary Polish Borel spaces.
* `MeasureTheory.ProbabilityMeasure.IsFerniqueParametrization.dirac_ae`,
  `MeasureTheory.ProbabilityMeasure.not_exists_continuous_realization_half_dirac`,
  `MeasureTheory.ProbabilityMeasure.not_continuous_ferniqueParametrization_half_dirac`,
  `MeasureTheory.ProbabilityMeasure.exists_modified_ferniqueParametrization_not_forall_tendsto`:
  base-case specialization and sharpness witnesses.

## References

* Adam Jakubowski, *The Riesz representation in submetric spaces and its probabilistic aspects*,
  arXiv:2610.35661 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology unitInterval

namespace MeasureTheory.ProbabilityMeasure

/-- A **Fernique parametrization** on a measurable topological space `Y` is a map
`Φ : ProbabilityMeasure Y → unitInterval → Y` such that every `Φ ν` is measurable with law `ν`
under Lebesgue measure on `unitInterval`, and weak convergence `νs n → ν₀` in
`ProbabilityMeasure Y` is equivalent to `volume`-almost-sure convergence `Φ (νs n) ω → Φ ν₀ ω`. -/
def IsFerniqueParametrization {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (Φ : ProbabilityMeasure Y → unitInterval → Y) : Prop :=
  (∀ ν, Measurable (Φ ν)) ∧
  (∀ ν, (volume : Measure unitInterval).map (Φ ν) = (ν : Measure Y)) ∧
  (∀ (νs : ℕ → ProbabilityMeasure Y) (ν₀ : ProbabilityMeasure Y),
    Tendsto νs atTop (𝓝 ν₀) ↔
      ∀ᵐ ω ∂(volume : Measure unitInterval), Tendsto (fun n ↦ Φ (νs n) ω) atTop (𝓝 (Φ ν₀ ω)))

theorem isFerniqueParametrization_iff {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {Φ : ProbabilityMeasure Y → unitInterval → Y} :
    IsFerniqueParametrization Φ ↔
      (∀ ν, Measurable (Φ ν)) ∧
      (∀ ν, (volume : Measure unitInterval).map (Φ ν) = (ν : Measure Y)) ∧
      (∀ (νs : ℕ → ProbabilityMeasure Y) (ν₀ : ProbabilityMeasure Y),
        Tendsto νs atTop (𝓝 ν₀) ↔
          ∀ᵐ ω ∂(volume : Measure unitInterval),
            Tendsto (fun n ↦ Φ (νs n) ω) atTop (𝓝 (Φ ν₀ ω))) :=
  Iff.rfl

theorem IsFerniqueParametrization.measurable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {Φ : ProbabilityMeasure Y → unitInterval → Y}
    (hΦ : IsFerniqueParametrization Φ) (ν : ProbabilityMeasure Y) : Measurable (Φ ν) :=
  hΦ.1 ν

theorem IsFerniqueParametrization.map_eq {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {Φ : ProbabilityMeasure Y → unitInterval → Y}
    (hΦ : IsFerniqueParametrization Φ) (ν : ProbabilityMeasure Y) :
    (volume : Measure unitInterval).map (Φ ν) = (ν : Measure Y) :=
  hΦ.2.1 ν

theorem IsFerniqueParametrization.tendsto_iff_ae_tendsto {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {Φ : ProbabilityMeasure Y → unitInterval → Y}
    (hΦ : IsFerniqueParametrization Φ) (νs : ℕ → ProbabilityMeasure Y) (ν₀ : ProbabilityMeasure Y) :
    Tendsto νs atTop (𝓝 ν₀) ↔
      ∀ᵐ ω ∂(volume : Measure unitInterval), Tendsto (fun n ↦ Φ (νs n) ω) atTop (𝓝 (Φ ν₀ ω)) :=
  hΦ.2.2 νs ν₀

/-- A **Fernique parametrization on `(ℝ, volume.restrict (Set.Icc 0 1))`**, matching the
standard real-interval convention `([0, 1], ℬ_{[0, 1]}, ℓ)`. -/
def IsFerniqueParametrizationIcc {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (Φ : ProbabilityMeasure Y → ℝ → Y) : Prop :=
  (∀ ν, Measurable (Φ ν)) ∧
  (∀ ν, (volume.restrict (Icc (0 : ℝ) 1)).map (Φ ν) = (ν : Measure Y)) ∧
  (∀ (νs : ℕ → ProbabilityMeasure Y) (ν₀ : ProbabilityMeasure Y),
    Tendsto νs atTop (𝓝 ν₀) ↔
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), Tendsto (fun n ↦ Φ (νs n) t) atTop (𝓝 (Φ ν₀ t)))

theorem isFerniqueParametrizationIcc_iff {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {Φ : ProbabilityMeasure Y → ℝ → Y} :
    IsFerniqueParametrizationIcc Φ ↔
      (∀ ν, Measurable (Φ ν)) ∧
      (∀ ν, (volume.restrict (Icc (0 : ℝ) 1)).map (Φ ν) = (ν : Measure Y)) ∧
      (∀ (νs : ℕ → ProbabilityMeasure Y) (ν₀ : ProbabilityMeasure Y),
        Tendsto νs atTop (𝓝 ν₀) ↔
          ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
            Tendsto (fun n ↦ Φ (νs n) t) atTop (𝓝 (Φ ν₀ t))) :=
  Iff.rfl

theorem IsFerniqueParametrizationIcc.measurable {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {Φ : ProbabilityMeasure Y → ℝ → Y}
    (hΦ : IsFerniqueParametrizationIcc Φ) (ν : ProbabilityMeasure Y) : Measurable (Φ ν) :=
  hΦ.1 ν

theorem IsFerniqueParametrizationIcc.map_eq {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {Φ : ProbabilityMeasure Y → ℝ → Y}
    (hΦ : IsFerniqueParametrizationIcc Φ) (ν : ProbabilityMeasure Y) :
    (volume.restrict (Icc (0 : ℝ) 1)).map (Φ ν) = (ν : Measure Y) :=
  hΦ.2.1 ν

theorem IsFerniqueParametrizationIcc.tendsto_iff_ae_tendsto {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {Φ : ProbabilityMeasure Y → ℝ → Y}
    (hΦ : IsFerniqueParametrizationIcc Φ) (νs : ℕ → ProbabilityMeasure Y)
    (ν₀ : ProbabilityMeasure Y) :
    Tendsto νs atTop (𝓝 ν₀) ↔
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), Tendsto (fun n ↦ Φ (νs n) t) atTop (𝓝 (Φ ν₀ t)) :=
  hΦ.2.2 νs ν₀

/-- Composing a Fernique parametrization on `unitInterval` with `Set.projIcc 0 1 zero_le_one`
produces a Fernique parametrization on `(ℝ, volume.restrict (Set.Icc 0 1))`. -/
theorem IsFerniqueParametrization.comp_projIcc {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {Φ : ProbabilityMeasure Y → unitInterval → Y}
    (hΦ : IsFerniqueParametrization Φ) :
    IsFerniqueParametrizationIcc (fun ν t ↦ Φ ν (Set.projIcc 0 1 zero_le_one t)) := by
  have hproj_meas : Measurable (Set.projIcc (0 : ℝ) 1 zero_le_one) :=
    continuous_projIcc.measurable
  have hproj_map :
      (volume.restrict (Icc (0 : ℝ) 1)).map (Set.projIcc 0 1 zero_le_one) =
        (volume : Measure unitInterval) := by
    rw [← unitInterval.measurePreserving_subtypeVal.map_eq,
      Measure.map_map hproj_meas measurable_subtypeVal]
    have hcomp : Set.projIcc (0 : ℝ) 1 zero_le_one ∘ ((↑) : unitInterval → ℝ) = id := by
      ext ω
      exact congrArg Subtype.val (Set.projIcc_val zero_le_one ω)
    rw [hcomp, Measure.map_id]
  refine ⟨fun ν ↦ (hΦ.measurable ν).comp hproj_meas, fun ν ↦ ?_, fun νs ν₀ ↦ ?_⟩
  · change (volume.restrict (Icc (0 : ℝ) 1)).map
      (Φ ν ∘ Set.projIcc 0 1 zero_le_one) = (ν : Measure Y)
    rw [← Measure.map_map (hΦ.measurable ν) hproj_meas, hproj_map, hΦ.map_eq ν]
  · rw [hΦ.tendsto_iff_ae_tendsto νs ν₀, ← unitInterval.measurePreserving_subtypeVal.map_eq,
      unitInterval.measurableEmbedding_subtypeVal.ae_map_iff]
    refine Filter.eventually_congr (Eventually.of_forall fun ω ↦ ?_)
    simp only [Set.projIcc_val zero_le_one]

end MeasureTheory.ProbabilityMeasure

/-! ### Randomized dyadic ball partition trees -/

section RandomizedBallTree

private abbrev RandParam := ℕ × ℕ → unitInterval

private noncomputable def randParamMeasure : Measure RandParam :=
  Measure.infinitePi fun _ ↦ (volume : Measure unitInterval)

private instance instIsProbabilityMeasureRandParamMeasure :
    IsProbabilityMeasure randParamMeasure := by
  dsimp [randParamMeasure]
  infer_instance

private lemma null_frontier_inter_of_null {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    {μ : Measure Y} {s t : Set Y} (hs : μ (frontier s) = 0) (ht : μ (frontier t) = 0) :
    μ (frontier (s ∩ t)) = 0 :=
  measure_mono_null (frontier_inter_subset s t)
    (measure_union_null (measure_mono_null inter_subset_left hs)
      (measure_mono_null inter_subset_right ht))

private noncomputable def randRad (r : RandParam) (k j : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (k + 2) * (1 + (r (k, j) : ℝ))

private lemma randRad_mem (r : RandParam) (k j : ℕ) :
    randRad r k j ∈ Icc ((1 / 2 : ℝ) ^ (k + 2)) ((1 / 2 : ℝ) ^ (k + 1)) := by
  have hr0 : 0 ≤ (r (k, j) : ℝ) := (r (k, j)).property.1
  have hr1 : (r (k, j) : ℝ) ≤ 1 := (r (k, j)).property.2
  have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2) := by positivity
  refine ⟨?_, ?_⟩
  · dsimp [randRad]
    nlinarith
  · dsimp [randRad]
    have htwo : (1 / 2 : ℝ) ^ (k + 2) * 2 = (1 / 2 : ℝ) ^ (k + 1) := by ring
    nlinarith

private lemma measurable_randRad (k j : ℕ) : Measurable (fun r : RandParam ↦ randRad r k j) := by
  unfold randRad
  exact measurable_const.mul
    (measurable_const.add (measurable_subtypeVal.comp (measurable_pi_apply (k, j))))

private noncomputable def randBasePart {Y : Type*} [PseudoMetricSpace Y] (a : ℕ → Y)
    (r : RandParam) (k : ℕ) : ℕ → Set Y :=
  disjointed (fun j ↦ Metric.ball (a j) (randRad r k j))

private noncomputable def randCell {Y : Type*} [PseudoMetricSpace Y] (a : ℕ → Y)
    (r : RandParam) : ∀ k : ℕ, (Fin k → ℕ) → Set Y
  | 0, _ => univ
  | k + 1, α => randCell a r k (Fin.init α) ∩ randBasePart a r k (α (Fin.last k))

private noncomputable def randBasePartProd {Y : Type*} [PseudoMetricSpace Y] (a : ℕ → Y)
    (k : ℕ) : ℕ → Set (RandParam × Y) :=
  disjointed (fun j ↦ {p : RandParam × Y | dist p.2 (a j) < randRad p.1 k j})

private noncomputable def randCellProd {Y : Type*} [PseudoMetricSpace Y] (a : ℕ → Y) :
    ∀ k : ℕ, (Fin k → ℕ) → Set (RandParam × Y)
  | 0, _ => univ
  | k + 1, α => randCellProd a k (Fin.init α) ∩ randBasePartProd a k (α (Fin.last k))

private lemma measurableSet_randBasePartProd {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (a : ℕ → Y) (k j : ℕ) :
    MeasurableSet (randBasePartProd a k j) := by
  have hball (m : ℕ) :
      MeasurableSet {p : RandParam × Y | dist p.2 (a m) < randRad p.1 k m} := by
    have hd : Measurable (fun p : RandParam × Y ↦ dist p.2 (a m)) :=
      (continuous_dist.comp (continuous_snd.prodMk continuous_const)).measurable
    have hr : Measurable (fun p : RandParam × Y ↦ randRad p.1 k m) :=
      (measurable_randRad k m).comp measurable_fst
    exact measurableSet_lt hd hr
  exact disjointedRec (p := MeasurableSet) (fun _ _ ht ↦ ht.diff (hball _)) (hball j)

private lemma measurableSet_randCellProd {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (a : ℕ → Y) :
    ∀ (k : ℕ) (α : Fin k → ℕ), MeasurableSet (randCellProd a k α)
  | 0, _ => .univ
  | k + 1, α => (measurableSet_randCellProd a k (Fin.init α)).inter
      (measurableSet_randBasePartProd a k (α (Fin.last k)))

private lemma preimage_randBasePartProd {Y : Type*} [PseudoMetricSpace Y] (a : ℕ → Y)
    (r : RandParam) (k j : ℕ) :
    Prod.mk r ⁻¹' randBasePartProd a k j = randBasePart a r k j := by
  ext y
  simp [randBasePartProd, randBasePart, disjointed]

private lemma preimage_randCellProd {Y : Type*} [PseudoMetricSpace Y] (a : ℕ → Y)
    (r : RandParam) :
    ∀ (k : ℕ) (α : Fin k → ℕ), Prod.mk r ⁻¹' randCellProd a k α = randCell a r k α
  | 0, _ => rfl
  | k + 1, α => by
    simp only [randCellProd, randCell, Set.preimage_inter,
      preimage_randCellProd a r k (Fin.init α), preimage_randBasePartProd]

private lemma measurable_measure_randCell {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (a : ℕ → Y) (ν : Measure Y) [SFinite ν] (k : ℕ) (α : Fin k → ℕ) :
    Measurable (fun r : RandParam ↦ ν (randCell a r k α)) := by
  simpa only [preimage_randCellProd] using
    measurable_measure_prodMk_left (measurableSet_randCellProd a k α)

private lemma measurable_measureReal_randCell {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (a : ℕ → Y) (ν : Measure Y) [IsFiniteMeasure ν]
    (k : ℕ) (α : Fin k → ℕ) :
    Measurable (fun r : RandParam ↦ ν.real (randCell a r k α)) :=
  (measurable_measure_randCell a ν k α).ennreal_toReal

private lemma measurableSet_randCell {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (a : ℕ → Y) (r : RandParam) (k : ℕ) (α : Fin k → ℕ) :
    MeasurableSet (randCell a r k α) := by
  rw [← preimage_randCellProd a r k α]
  exact measurable_prodMk_left (measurableSet_randCellProd a k α)

private lemma randCell_snoc {Y : Type*} [PseudoMetricSpace Y] (a : ℕ → Y) (r : RandParam)
    (k : ℕ) (β : Fin k → ℕ) (j : ℕ) :
    randCell a r (k + 1) (Fin.snoc β j) = randCell a r k β ∩ randBasePart a r k j := by
  simp only [randCell, Fin.init_snoc, Fin.snoc_last]

private lemma randCell_subset_init {Y : Type*} [PseudoMetricSpace Y] (a : ℕ → Y) (r : RandParam)
    (k : ℕ) (α : Fin (k + 1) → ℕ) :
    randCell a r (k + 1) α ⊆ randCell a r k (Fin.init α) := by
  simp only [randCell, inter_subset_left]

private lemma pairwise_disjoint_randBasePart {Y : Type*} [PseudoMetricSpace Y] (a : ℕ → Y)
    (r : RandParam) (k : ℕ) : Pairwise (Disjoint on randBasePart a r k) :=
  disjoint_disjointed _

private lemma iUnion_randBasePart {Y : Type*} [PseudoMetricSpace Y] {a : ℕ → Y}
    (ha : DenseRange a) (r : RandParam) (k : ℕ) :
    (⋃ j : ℕ, randBasePart a r k j) = univ := by
  rw [randBasePart, iUnion_disjointed, eq_univ_iff_forall]
  intro y
  obtain ⟨j, hj⟩ := (Metric.denseRange_iff.1 ha) y ((1 / 2 : ℝ) ^ (k + 2)) (by positivity)
  refine mem_iUnion.2 ⟨j, Metric.mem_ball.2 ?_⟩
  exact hj.trans_le (randRad_mem r k j).1

private lemma pairwise_disjoint_randCell_snoc {Y : Type*} [PseudoMetricSpace Y] (a : ℕ → Y)
    (r : RandParam) (k : ℕ) (β : Fin k → ℕ) :
    Pairwise (Disjoint on fun j : ℕ ↦ randCell a r (k + 1) (Fin.snoc β j)) := by
  intro i j hij
  rw [onFun, randCell_snoc, randCell_snoc]
  exact (pairwise_disjoint_randBasePart a r k hij).mono inter_subset_right inter_subset_right

private lemma iUnion_randCell_snoc {Y : Type*} [PseudoMetricSpace Y] {a : ℕ → Y}
    (ha : DenseRange a) (r : RandParam) (k : ℕ) (β : Fin k → ℕ) :
    (⋃ j : ℕ, randCell a r (k + 1) (Fin.snoc β j)) = randCell a r k β := by
  simp_rw [randCell_snoc, ← inter_iUnion, iUnion_randBasePart ha r k, inter_univ]

private lemma pairwise_disjoint_randCell {Y : Type*} [PseudoMetricSpace Y] (a : ℕ → Y)
    (r : RandParam) : ∀ k : ℕ, Pairwise (Disjoint on randCell a r k)
  | 0 => fun α₁ α₂ hne ↦ (hne (Subsingleton.elim α₁ α₂)).elim
  | k + 1 => by
    intro α₁ α₂ hne
    by_cases hinit : Fin.init α₁ = Fin.init α₂
    · have hlast : α₁ (Fin.last k) ≠ α₂ (Fin.last k) := by
        intro hlast_eq
        apply hne
        rw [← Fin.snoc_init_self α₁, ← Fin.snoc_init_self α₂, hinit, hlast_eq]
      exact (pairwise_disjoint_randBasePart a r k hlast).mono
        inter_subset_right inter_subset_right
    · exact (pairwise_disjoint_randCell a r k hinit).mono
        inter_subset_left inter_subset_left

private lemma iUnion_randCell {Y : Type*} [PseudoMetricSpace Y] {a : ℕ → Y}
    (ha : DenseRange a) (r : RandParam) :
    ∀ k : ℕ, (⋃ α : Fin k → ℕ, randCell a r k α) = univ
  | 0 => iUnion_const univ
  | k + 1 => by
    rw [eq_univ_iff_forall]
    intro y
    obtain ⟨β, hβ⟩ := mem_iUnion.1 ((iUnion_randCell ha r k).symm ▸ mem_univ y)
    obtain ⟨j, hj⟩ := mem_iUnion.1 ((iUnion_randBasePart ha r k).symm ▸ mem_univ y)
    refine mem_iUnion.2 ⟨Fin.snoc β j, ?_⟩
    rw [randCell_snoc]
    exact ⟨hβ, hj⟩

private lemma dist_lt_of_mem_randCell_succ {Y : Type*} [PseudoMetricSpace Y] (a : ℕ → Y)
    (r : RandParam) (k : ℕ) (α : Fin (k + 1) → ℕ) {y : Y} (hy : y ∈ randCell a r (k + 1) α) :
    dist y (a (α (Fin.last k))) < (1 / 2 : ℝ) ^ (k + 1) := by
  have hmem : y ∈ randBasePart a r k (α (Fin.last k)) := hy.2
  have hball : y ∈ Metric.ball (a (α (Fin.last k))) (randRad r k (α (Fin.last k))) :=
    disjointed_subset (fun j ↦ Metric.ball (a j) (randRad r k j)) (α (Fin.last k)) hmem
  exact (Metric.mem_ball.1 hball).trans_le (randRad_mem r k (α (Fin.last k))).2

private lemma frontier_ball_subset_sphere {Y : Type*} [PseudoMetricSpace Y] (c : Y) (ρ : ℝ) :
    frontier (Metric.ball c ρ) ⊆ Metric.sphere c ρ := by
  rw [frontier, ← Metric.closedBall_sdiff_ball, Metric.isOpen_ball.interior_eq]
  exact sdiff_subset_sdiff Metric.closure_ball_subset_closedBall Subset.rfl

private lemma ae_null_sphere_randParam {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (a : ℕ → Y) (ν₀ : Measure Y) [SFinite ν₀] (k j : ℕ) :
    ∀ᵐ r ∂randParamMeasure,
      ν₀ {y : Y | dist y (a j) = (1 / 2 : ℝ) ^ (k + 2) * (1 + (r (k, j) : ℝ))} = 0 := by
  let S : Set (unitInterval × Y) :=
    {p | dist p.2 (a j) = (1 / 2 : ℝ) ^ (k + 2) * (1 + (p.1 : ℝ))}
  have hS_meas : MeasurableSet S := by
    have hd : Measurable (fun p : unitInterval × Y ↦ dist p.2 (a j)) :=
      (continuous_dist.comp (continuous_snd.prodMk continuous_const)).measurable
    have hr : Measurable (fun p : unitInterval × Y ↦
        (1 / 2 : ℝ) ^ (k + 2) * (1 + (p.1 : ℝ))) :=
      measurable_const.mul (measurable_const.add (measurable_subtypeVal.comp measurable_fst))
    exact measurableSet_eq_fun hd hr
  have hprod_zero : ((volume : Measure unitInterval).prod ν₀) S = 0 := by
    rw [Measure.prod_apply_symm hS_meas]
    refine (lintegral_eq_zero_iff' ?_).2 (Eventually.of_forall fun y ↦ ?_)
    · exact (measurable_measure_prodMk_right hS_meas).aemeasurable
    · have hsub : {s : unitInterval | (s, y) ∈ S}.Subsingleton := by
        intro s₁ hs₁ s₂ hs₂
        have heq : (1 / 2 : ℝ) ^ (k + 2) * (1 + (s₁ : ℝ)) =
            (1 / 2 : ℝ) ^ (k + 2) * (1 + (s₂ : ℝ)) := by
          dsimp [S] at hs₁ hs₂
          linarith
        have hpow : (1 / 2 : ℝ) ^ (k + 2) ≠ 0 := by positivity
        have hval : (s₁ : ℝ) = (s₂ : ℝ) := by
          have h1 : 1 + (s₁ : ℝ) = 1 + (s₂ : ℝ) := mul_left_cancel₀ hpow heq
          linarith
        exact Subtype.ext hval
      exact hsub.measure_zero _
  rw [Measure.prod_apply hS_meas] at hprod_zero
  have hm_sec : Measurable (fun s : unitInterval ↦ ν₀ (Prod.mk s ⁻¹' S)) :=
    measurable_measure_prodMk_left hS_meas
  have hae_s : ∀ᵐ s ∂(volume : Measure unitInterval), ν₀ (Prod.mk s ⁻¹' S) = 0 :=
    (lintegral_eq_zero_iff hm_sec).1 hprod_zero
  have hmp : MeasurePreserving (Function.eval (k, j) : RandParam → unitInterval)
      randParamMeasure (volume : Measure unitInterval) :=
    measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ ↦ (volume : Measure unitInterval)) (k, j)
  exact hmp.quasiMeasurePreserving.ae_eq_comp hae_s

private lemma null_frontier_randCell_of_null_sphere {Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] (a : ℕ → Y) (ν₀ : Measure Y)
    {r : RandParam}
    (hr : ∀ k j : ℕ, ν₀ {y : Y | dist y (a j) = randRad r k j} = 0) :
    ∀ (k : ℕ) (α : Fin k → ℕ), ν₀ (frontier (randCell a r k α)) = 0 := by
  have hbase (k j : ℕ) : ν₀ (frontier (randBasePart a r k j)) = 0 := by
    have hball (m : ℕ) : ν₀ (frontier (Metric.ball (a m) (randRad r k m))) = 0 :=
      measure_mono_null (frontier_ball_subset_sphere (a m) (randRad r k m)) (hr k m)
    refine disjointedRec (p := fun t ↦ ν₀ (frontier t) = 0) (fun t m ht ↦ ?_) (hball j)
    rw [Set.sdiff_eq]
    exact null_frontier_inter_of_null ht (by rw [frontier_compl]; exact hball m)
  intro k
  induction k with
  | zero => intro α; simp [randCell]
  | succ k ih =>
    intro α
    exact null_frontier_inter_of_null (ih (Fin.init α)) (hbase k (α (Fin.last k)))

end RandomizedBallTree

namespace MeasureTheory.Measure

/-- **Null-frontier randomized ball partitions** (Fernique, 1988): on any nonempty separable
metric space `Y` with dense sequence `a : ℕ → Y`, randomizing ball radii in
`[2 ^ (-(k + 2)), 2 ^ (-(k + 1))]` under product Lebesgue measure on `ℕ × ℕ → unitInterval` yields
refining countable Borel partitions `cell r k : (Fin k → ℕ) → Set Y` whose cells have diameter at
most `2 ^ (1 - k)` for `k ≥ 1` and whose boundaries are simultaneously `ν₀`-null almost surely. -/
theorem exists_null_frontier_randomized_ball_tree
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {a : ℕ → Y} (ha : DenseRange a) (ν₀ : Measure Y) [SFinite ν₀] :
    ∃ cell : (ℕ × ℕ → unitInterval) → ∀ k : ℕ, (Fin k → ℕ) → Set Y,
      (∀ r α, cell r 0 α = univ) ∧
      (∀ r k (β : Fin k → ℕ),
        Pairwise (Disjoint on fun j : ℕ ↦ cell r (k + 1) (Fin.snoc β j))) ∧
      (∀ r k (β : Fin k → ℕ), (⋃ j : ℕ, cell r (k + 1) (Fin.snoc β j)) = cell r k β) ∧
      (∀ r k α, MeasurableSet (cell r k α)) ∧
      (∀ r k, Pairwise (Disjoint on cell r k)) ∧
      (∀ r k, (⋃ α : Fin k → ℕ, cell r k α) = univ) ∧
      (∀ r k (α : Fin (k + 1) → ℕ), ∀ x ∈ cell r (k + 1) α, ∀ y ∈ cell r (k + 1) α,
        dist x y < (1 / 2 : ℝ) ^ k) ∧
      ∀ᵐ r ∂Measure.infinitePi (fun _ : ℕ × ℕ ↦ (volume : Measure unitInterval)),
        ∀ k α, ν₀ (frontier (cell r k α)) = 0 := by
  refine ⟨randCell a, fun _ _ ↦ rfl, pairwise_disjoint_randCell_snoc a,
    fun r k β ↦ iUnion_randCell_snoc ha r k β, measurableSet_randCell a,
    pairwise_disjoint_randCell a, iUnion_randCell ha, ?_, ?_⟩
  · intro r k α x hx y hy
    have hx' : dist x (a (α (Fin.last k))) < (1 / 2 : ℝ) ^ (k + 1) :=
      dist_lt_of_mem_randCell_succ a r k α hx
    have hy' : dist y (a (α (Fin.last k))) < (1 / 2 : ℝ) ^ (k + 1) :=
      dist_lt_of_mem_randCell_succ a r k α hy
    have htwo : (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k := by ring
    calc dist x y ≤ dist x (a (α (Fin.last k))) + dist (a (α (Fin.last k))) y :=
        dist_triangle _ _ _
      _ = dist x (a (α (Fin.last k))) + dist y (a (α (Fin.last k))) := by rw [dist_comm _ y]
      _ < (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1) := add_lt_add hx' hy'
      _ = (1 / 2 : ℝ) ^ k := htwo
  · have hall : ∀ᵐ r ∂randParamMeasure,
        ∀ k j : ℕ, ν₀ {y : Y | dist y (a j) = randRad r k j} = 0 := by
      rw [ae_all_iff]
      intro k
      rw [ae_all_iff]
      intro j
      exact ae_null_sphere_randParam a ν₀ k j
    filter_upwards [hall] with r hr
    exact null_frontier_randCell_of_null_sphere a ν₀ hr

end MeasureTheory.Measure

/-! ### Universal Fernique construction on Polish spaces -/

section FerniqueConstruction

private lemma iUnion_Ico_eq_of_monotone_tendsto {S : ℕ → ℝ} {R : ℝ}
    (hmono : Monotone S) (htend : Tendsto S atTop (𝓝 R)) :
    (⋃ j : ℕ, Ico (S j) (S (j + 1))) = Ico (S 0) R := by
  refine Subset.antisymm (iUnion_subset fun j t ht ↦ ?_) fun t ht ↦ ?_
  · exact ⟨(hmono (Nat.zero_le j)).trans ht.1,
      ht.2.trans_le (ge_of_tendsto htend (eventually_atTop.2 ⟨j + 1, fun _ hm ↦ hmono hm⟩))⟩
  · classical
    have hex : ∃ n : ℕ, t < S n := (htend.eventually (lt_mem_nhds ht.2)).exists
    set m := Nat.find hex
    have hm_spec : t < S m := Nat.find_spec hex
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ (hm0 ▸ hm_spec).not_ge ht.1
    refine mem_iUnion.2 ⟨m - 1, ?_, ?_⟩
    · exact not_lt.1 (Nat.find_min hex (Nat.sub_lt hm_pos zero_lt_one))
    · rwa [Nat.sub_add_cancel hm_pos]

private lemma pairwise_disjoint_Ico_of_monotone {S : ℕ → ℝ} (hmono : Monotone S) :
    Pairwise (Disjoint on fun j : ℕ ↦ Ico (S j) (S (j + 1))) := by
  intro i j hij
  rw [onFun, Set.disjoint_left]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · intro t hti htj
    exact (hti.2.trans_le (hmono (Nat.succ_le_of_lt hlt))).not_ge htj.1
  · intro t hti htj
    exact (htj.2.trans_le (hmono (Nat.succ_le_of_lt hgt))).not_ge hti.1

private lemma tendsto_sum_range_measureReal_iUnion {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν] {s : ℕ → Set Y}
    (hs_meas : ∀ j, MeasurableSet (s j)) (hs_disj : Pairwise (Disjoint on s)) :
    Tendsto (fun n ↦ ∑ j ∈ Finset.range n, ν.real (s j)) atTop (𝓝 (ν.real (⋃ j, s j))) := by
  have hsum : HasSum (fun j ↦ ν (s j)) (ν (⋃ j, s j)) := by
    rw [measure_iUnion hs_disj hs_meas]
    exact CompleteLattice.summable.hasSum
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp hsum.tendsto_sum_nat
  refine hreal.congr fun n ↦ ?_
  simp only [Function.comp_apply, measureReal_def]
  exact ENNReal.toReal_sum fun j _ ↦ measure_ne_top ν (s j)

private def fernRepPt {Y : Type*} (a : ℕ → Y) (x₀ : Y) : ∀ k : ℕ, (Fin k → ℕ) → Y
  | 0, _ => x₀
  | m + 1, α => a (α (Fin.last m))

private lemma dist_fernRepPt_lt {Y : Type*} [PseudoMetricSpace Y] (a : ℕ → Y) (r : RandParam)
    (x₀ : Y) (m : ℕ) (α : Fin (m + 1) → ℕ) {y : Y} (hy : y ∈ randCell a r (m + 1) α) :
    dist (fernRepPt a x₀ (m + 1) α) y < (1 / 2 : ℝ) ^ (m + 1) := by
  rw [fernRepPt, dist_comm]
  exact dist_lt_of_mem_randCell_succ a r m α hy

private noncomputable def fernLeft {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (a : ℕ → Y) (r : RandParam) (ν : Measure Y) : ∀ k : ℕ, (Fin k → ℕ) → ℝ
  | 0, _ => 0
  | k + 1, α =>
    fernLeft a r ν k (Fin.init α) +
      ∑ j ∈ Finset.range (α (Fin.last k)), ν.real (randCell a r (k + 1) (Fin.snoc (Fin.init α) j))

private noncomputable def fernRight {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (a : ℕ → Y) (r : RandParam) (ν : Measure Y) (k : ℕ) (α : Fin k → ℕ) : ℝ :=
  fernLeft a r ν k α + ν.real (randCell a r k α)

private noncomputable def fernSubInt {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (a : ℕ → Y) (r : RandParam) (ν : Measure Y) (k : ℕ) (α : Fin k → ℕ) : Set ℝ :=
  Ico (fernLeft a r ν k α) (fernRight a r ν k α)

private lemma measurable_fernLeft {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (a : ℕ → Y) (ν : Measure Y) [IsFiniteMeasure ν] :
    ∀ (k : ℕ) (α : Fin k → ℕ), Measurable (fun r : RandParam ↦ fernLeft a r ν k α)
  | 0, _ => measurable_const
  | k + 1, α => by
    refine (measurable_fernLeft a ν k (Fin.init α)).add ?_
    exact Finset.measurable_sum _ fun j _ ↦
      measurable_measureReal_randCell a ν (k + 1) (Fin.snoc (Fin.init α) j)

private lemma measurable_fernRight {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (a : ℕ → Y) (ν : Measure Y) [IsFiniteMeasure ν]
    (k : ℕ) (α : Fin k → ℕ) :
    Measurable (fun r : RandParam ↦ fernRight a r ν k α) :=
  (measurable_fernLeft a ν k α).add (measurable_measureReal_randCell a ν k α)

private lemma fernLeft_snoc {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (a : ℕ → Y) (r : RandParam) (ν : Measure Y) (k : ℕ) (β : Fin k → ℕ) (n : ℕ) :
    fernLeft a r ν (k + 1) (Fin.snoc β n) =
      fernLeft a r ν k β + ∑ j ∈ Finset.range n, ν.real (randCell a r (k + 1) (Fin.snoc β j)) := by
  simp only [fernLeft, Fin.init_snoc, Fin.snoc_last]

private lemma fernRight_snoc_eq_fernLeft_succ {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (a : ℕ → Y) (r : RandParam) (ν : Measure Y) (k : ℕ) (β : Fin k → ℕ) (n : ℕ) :
    fernRight a r ν (k + 1) (Fin.snoc β n) = fernLeft a r ν (k + 1) (Fin.snoc β (n + 1)) := by
  rw [fernRight, fernLeft_snoc, fernLeft_snoc, Finset.sum_range_succ, add_assoc]

private lemma monotone_fernLeft_snoc {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (a : ℕ → Y) (r : RandParam) (ν : Measure Y) (k : ℕ) (β : Fin k → ℕ) :
    Monotone (fun n : ℕ ↦ fernLeft a r ν (k + 1) (Fin.snoc β n)) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [← fernRight_snoc_eq_fernLeft_succ, fernRight]
  exact le_add_of_nonneg_right measureReal_nonneg

private lemma tendsto_fernLeft_snoc {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {a : ℕ → Y} (ha : DenseRange a) (r : RandParam)
    (ν : Measure Y) [IsFiniteMeasure ν] (k : ℕ) (β : Fin k → ℕ) :
    Tendsto (fun n : ℕ ↦ fernLeft a r ν (k + 1) (Fin.snoc β n)) atTop
      (𝓝 (fernRight a r ν k β)) := by
  simp_rw [fernLeft_snoc, fernRight, ← iUnion_randCell_snoc ha r k β]
  exact tendsto_const_nhds.add
    (tendsto_sum_range_measureReal_iUnion ν
      (fun j ↦ measurableSet_randCell a r (k + 1) (Fin.snoc β j))
      (pairwise_disjoint_randCell_snoc a r k β))

private lemma iUnion_child_fernSubInt {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {a : ℕ → Y} (ha : DenseRange a) (r : RandParam)
    (ν : Measure Y) [IsFiniteMeasure ν] (k : ℕ) (β : Fin k → ℕ) :
    (⋃ j : ℕ, fernSubInt a r ν (k + 1) (Fin.snoc β j)) = fernSubInt a r ν k β := by
  have h0 : fernLeft a r ν (k + 1) (Fin.snoc β 0) = fernLeft a r ν k β := by
    rw [fernLeft_snoc, Finset.range_zero, Finset.sum_empty, add_zero]
  simp_rw [fernSubInt, fernRight_snoc_eq_fernLeft_succ]
  rw [iUnion_Ico_eq_of_monotone_tendsto (monotone_fernLeft_snoc a r ν k β)
    (tendsto_fernLeft_snoc ha r ν k β), h0]

private lemma fernSubInt_subset_init {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {a : ℕ → Y} (ha : DenseRange a) (r : RandParam)
    (ν : Measure Y) [IsFiniteMeasure ν] (k : ℕ) (α : Fin (k + 1) → ℕ) :
    fernSubInt a r ν (k + 1) α ⊆ fernSubInt a r ν k (Fin.init α) := by
  conv_lhs => rw [← Fin.snoc_init_self α]
  rw [← iUnion_child_fernSubInt ha r ν k (Fin.init α)]
  exact subset_iUnion (fun j : ℕ ↦ fernSubInt a r ν (k + 1) (Fin.snoc (Fin.init α) j))
    (α (Fin.last k))

private lemma pairwise_disjoint_fernSubInt {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {a : ℕ → Y} (ha : DenseRange a) (r : RandParam)
    (ν : Measure Y) [IsFiniteMeasure ν] :
    ∀ k : ℕ, Pairwise (Disjoint on fernSubInt a r ν k)
  | 0 => fun α₁ α₂ hne ↦ (hne (Subsingleton.elim α₁ α₂)).elim
  | k + 1 => by
    intro α₁ α₂ hne
    by_cases hinit : Fin.init α₁ = Fin.init α₂
    · have hlast : α₁ (Fin.last k) ≠ α₂ (Fin.last k) := by
        intro hlast_eq
        apply hne
        rw [← Fin.snoc_init_self α₁, ← Fin.snoc_init_self α₂, hinit, hlast_eq]
      rw [onFun, ← Fin.snoc_init_self α₁, ← Fin.snoc_init_self α₂, hinit]
      have hpair := pairwise_disjoint_Ico_of_monotone (monotone_fernLeft_snoc a r ν k (Fin.init α₂))
      simpa only [onFun, fernSubInt, fernRight_snoc_eq_fernLeft_succ] using hpair hlast
    · exact (pairwise_disjoint_fernSubInt ha r ν k hinit).mono
        (fernSubInt_subset_init ha r ν k α₁) (fernSubInt_subset_init ha r ν k α₂)

private lemma iUnion_fernSubInt {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {a : ℕ → Y} (ha : DenseRange a) (r : RandParam)
    (ν : Measure Y) [IsProbabilityMeasure ν] :
    ∀ k : ℕ, (⋃ α : Fin k → ℕ, fernSubInt a r ν k α) = Ico (0 : ℝ) 1
  | 0 => by
    have h0 (α : Fin 0 → ℕ) : fernSubInt a r ν 0 α = Ico (0 : ℝ) 1 := by
      simp [fernSubInt, fernLeft, fernRight, randCell]
    simp_rw [h0]
    exact iUnion_const _
  | k + 1 => by
    refine Subset.antisymm (iUnion_subset fun α ↦ ?_) fun t ht ↦ ?_
    · exact (fernSubInt_subset_init ha r ν k α).trans
        ((subset_iUnion (fernSubInt a r ν k) (Fin.init α)).trans
          (iUnion_fernSubInt ha r ν k).subset)
    · obtain ⟨β, hβ⟩ := mem_iUnion.1 ((iUnion_fernSubInt ha r ν k).symm ▸ ht)
      obtain ⟨j, hj⟩ := mem_iUnion.1 ((iUnion_child_fernSubInt ha r ν k β).symm ▸ hβ)
      exact mem_iUnion.2 ⟨Fin.snoc β j, hj⟩

private lemma fernSubInt_subset_Ico {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {a : ℕ → Y} (ha : DenseRange a) (r : RandParam)
    (ν : Measure Y) [IsProbabilityMeasure ν] (k : ℕ) (α : Fin k → ℕ) :
    fernSubInt a r ν k α ⊆ Ico (0 : ℝ) 1 :=
  (subset_iUnion (fernSubInt a r ν k) α).trans (iUnion_fernSubInt ha r ν k).subset

private lemma nonempty_randCell_of_mem_fernSubInt {Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] (a : ℕ → Y) (r : RandParam) (ν : Measure Y) {k : ℕ} {α : Fin k → ℕ}
    {t : ℝ} (ht : t ∈ fernSubInt a r ν k α) : (randCell a r k α).Nonempty := by
  have hlt : fernLeft a r ν k α < fernRight a r ν k α := ht.1.trans_lt ht.2
  rw [fernRight, lt_add_iff_pos_right] at hlt
  exact ne_empty_iff_nonempty.1 fun hemp ↦ by simp [hemp] at hlt

private lemma volume_unitInterval_preimage_fernSubInt {Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {a : ℕ → Y} (ha : DenseRange a)
    (r : RandParam) (ν : Measure Y) [IsProbabilityMeasure ν] (k : ℕ) (α : Fin k → ℕ) :
    (volume : Measure unitInterval) {u : unitInterval | (u : ℝ) ∈ fernSubInt a r ν k α} =
      ν (randCell a r k α) := by
  have hsub : fernSubInt a r ν k α ⊆ Icc (0 : ℝ) 1 :=
    (fernSubInt_subset_Ico ha r ν k α).trans Ico_subset_Icc_self
  have hmeas : MeasurableSet (fernSubInt a r ν k α) := measurableSet_Ico
  have hmp : (volume : Measure unitInterval) {u : unitInterval | (u : ℝ) ∈ fernSubInt a r ν k α} =
      (volume.restrict (Icc (0 : ℝ) 1)) (fernSubInt a r ν k α) :=
    unitInterval.measurePreserving_subtypeVal.measure_preimage hmeas.nullMeasurableSet
  rw [hmp, Measure.restrict_apply hmeas, inter_eq_left.2 hsub, fernSubInt, Real.volume_Ico,
    fernRight, add_sub_cancel_left, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _)]

private noncomputable def fernApprox {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (a : ℕ → Y) (r : RandParam) (x₀ : Y) (ν : Measure Y) (k : ℕ) (t : ℝ) : Y := by
  classical
  exact if h : ∃ α : Fin k → ℕ, t ∈ fernSubInt a r ν k α then
    fernRepPt a x₀ k h.choose
  else x₀

private lemma fernApprox_of_mem {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {a : ℕ → Y} (ha : DenseRange a) (r : RandParam) (x₀ : Y)
    (ν : Measure Y) [IsFiniteMeasure ν] {k : ℕ} {α : Fin k → ℕ} {t : ℝ}
    (ht : t ∈ fernSubInt a r ν k α) :
    fernApprox a r x₀ ν k t = fernRepPt a x₀ k α := by
  have hex : ∃ α' : Fin k → ℕ, t ∈ fernSubInt a r ν k α' := ⟨α, ht⟩
  unfold fernApprox
  simp only [hex, ↓reduceDIte]
  have heq : hex.choose = α := by
    by_contra hne
    exact Set.disjoint_left.1 (pairwise_disjoint_fernSubInt ha r ν k hne) hex.choose_spec ht
  rw [heq]

private lemma fernApprox_of_notMem {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {a : ℕ → Y} (ha : DenseRange a) (r : RandParam) (x₀ : Y)
    (ν : Measure Y) [IsProbabilityMeasure ν] {k : ℕ} {t : ℝ}
    (ht : t ∉ Ico (0 : ℝ) 1) :
    fernApprox a r x₀ ν k t = x₀ := by
  have hnot : ¬ ∃ α : Fin k → ℕ, t ∈ fernSubInt a r ν k α := by
    rintro ⟨α, hα⟩
    exact ht (fernSubInt_subset_Ico ha r ν k α hα)
  unfold fernApprox
  simp only [hnot, ↓reduceDIte]

private lemma measurable_fernApprox_prod {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {a : ℕ → Y} (ha : DenseRange a) (x₀ : Y)
    (ν : Measure Y) [IsProbabilityMeasure ν] (k : ℕ) :
    Measurable (fun p : RandParam × unitInterval ↦ fernApprox a p.1 x₀ ν k (p.2 : ℝ)) := by
  intro s _
  have hmem_meas (α : Fin k → ℕ) :
      MeasurableSet {p : RandParam × unitInterval | (p.2 : ℝ) ∈ fernSubInt a p.1 ν k α} := by
    have hL : Measurable (fun p : RandParam × unitInterval ↦ fernLeft a p.1 ν k α) :=
      (measurable_fernLeft a ν k α).comp measurable_fst
    have hR : Measurable (fun p : RandParam × unitInterval ↦ fernRight a p.1 ν k α) :=
      (measurable_fernRight a ν k α).comp measurable_fst
    have hU : Measurable (fun p : RandParam × unitInterval ↦ (p.2 : ℝ)) :=
      measurable_subtypeVal.comp measurable_snd
    exact (measurableSet_le hL hU).inter (measurableSet_lt hU hR)
  have hpre :
      (fun p : RandParam × unitInterval ↦ fernApprox a p.1 x₀ ν k (p.2 : ℝ)) ⁻¹' s =
        ({p : RandParam × unitInterval | (p.2 : ℝ) = 1} ∩ {p | x₀ ∈ s}) ∪
          ⋃ α : Fin k → ℕ,
            ({p : RandParam × unitInterval | (p.2 : ℝ) ∈ fernSubInt a p.1 ν k α} ∩
              {p | fernRepPt a x₀ k α ∈ s}) := by
    ext p
    by_cases hp1 : (p.2 : ℝ) = 1
    · have hnot : (p.2 : ℝ) ∉ Ico (0 : ℝ) 1 := by simp [hp1]
      rw [mem_preimage, fernApprox_of_notMem ha p.1 x₀ ν hnot]
      simp only [mem_union, mem_inter_iff, Set.mem_ofPred_eq, hp1, true_and, mem_iUnion]
      refine ⟨fun hs ↦ Or.inl hs, ?_⟩
      rintro (hs | ⟨α, hα, _⟩)
      · exact hs
      · exact False.elim ((hp1 ▸ hnot) (fernSubInt_subset_Ico ha p.1 ν k α hα))
    · have ht : (p.2 : ℝ) ∈ Ico (0 : ℝ) 1 :=
        ⟨(p.2).property.1, lt_of_le_of_ne (p.2).property.2 hp1⟩
      obtain ⟨α, hα⟩ := mem_iUnion.1 ((iUnion_fernSubInt ha p.1 ν k).symm ▸ ht)
      rw [mem_preimage, fernApprox_of_mem ha p.1 x₀ ν hα]
      simp only [mem_union, mem_inter_iff, Set.mem_ofPred_eq, hp1, false_and, false_or, mem_iUnion]
      refine ⟨fun hs ↦ ⟨α, hα, hs⟩, ?_⟩
      rintro ⟨α', hα', hs⟩
      have heq : α' = α := by
        by_contra hne
        exact Set.disjoint_left.1 (pairwise_disjoint_fernSubInt ha p.1 ν k hne) hα' hα
      rwa [← heq]
  rw [hpre]
  have h1 : MeasurableSet {p : RandParam × unitInterval | (p.2 : ℝ) = 1} :=
    measurableSet_eq_fun (measurable_subtypeVal.comp measurable_snd) measurable_const
  exact (h1.inter (.const _)).union
    (MeasurableSet.iUnion fun α ↦ (hmem_meas α).inter (.const _))

private lemma exists_fin_add_mem_fernSubInt {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {a : ℕ → Y} (ha : DenseRange a) (r : RandParam)
    (ν : Measure Y) [IsFiniteMeasure ν] {t : ℝ} :
    ∀ (d k : ℕ) (α : Fin k → ℕ), t ∈ fernSubInt a r ν k α →
      ∃ β : Fin (k + d) → ℕ, t ∈ fernSubInt a r ν (k + d) β ∧
        randCell a r (k + d) β ⊆ randCell a r k α
  | 0, k, α, ht => ⟨α, ht, Subset.rfl⟩
  | d + 1, k, α, ht => by
    obtain ⟨β, hβ, hsub⟩ := exists_fin_add_mem_fernSubInt ha r ν d k α ht
    obtain ⟨j, hj⟩ := mem_iUnion.1 ((iUnion_child_fernSubInt ha r ν (k + d) β).symm ▸ hβ)
    refine ⟨Fin.snoc β j, hj, ?_⟩
    exact (randCell_subset_init a r (k + d) (Fin.snoc β j)).trans (by rwa [Fin.init_snoc])

private lemma dist_fernApprox_succ_le {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {a : ℕ → Y} (ha : DenseRange a) (r : RandParam) (x₀ : Y)
    (ν : Measure Y) [IsProbabilityMeasure ν] {k : ℕ} (hk : 2 ≤ k) (t : ℝ) :
    dist (fernApprox a r x₀ ν k t) (fernApprox a r x₀ ν (k + 1) t) ≤ (1 / 2 : ℝ) ^ (k - 2) := by
  by_cases ht : t ∈ Ico (0 : ℝ) 1
  · obtain ⟨α, hα⟩ := mem_iUnion.1 ((iUnion_fernSubInt ha r ν (k + 1)).symm ▸ ht)
    have hα_init : t ∈ fernSubInt a r ν k (Fin.init α) := fernSubInt_subset_init ha r ν k α hα
    rw [fernApprox_of_mem ha r x₀ ν hα_init, fernApprox_of_mem ha r x₀ ν hα]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    obtain ⟨y, hy⟩ := nonempty_randCell_of_mem_fernSubInt a r ν hα
    have hy_init : y ∈ randCell a r (m + 1 + 1) (Fin.init α) :=
      randCell_subset_init a r (m + 1 + 1) α hy
    have hx₁ : dist (fernRepPt a x₀ (m + 2) (Fin.init α)) y < (1 / 2 : ℝ) ^ (m + 2) :=
      dist_fernRepPt_lt a r x₀ (m + 1) (Fin.init α) hy_init
    have hx₂ : dist (fernRepPt a x₀ (m + 3) α) y < (1 / 2 : ℝ) ^ (m + 3) :=
      dist_fernRepPt_lt a r x₀ (m + 2) α hy
    have hle₁ : (1 / 2 : ℝ) ^ (m + 2) ≤ (1 / 2 : ℝ) ^ (m + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    have hle₂ : (1 / 2 : ℝ) ^ (m + 3) ≤ (1 / 2 : ℝ) ^ (m + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    have htwo : (1 / 2 : ℝ) ^ (m + 1) + (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m := by ring
    simp only [Nat.add_sub_cancel]
    calc dist (fernRepPt a x₀ (m + 2) (Fin.init α)) (fernRepPt a x₀ (m + 3) α)
        ≤ dist (fernRepPt a x₀ (m + 2) (Fin.init α)) y +
            dist y (fernRepPt a x₀ (m + 3) α) := dist_triangle _ _ _
      _ = dist (fernRepPt a x₀ (m + 2) (Fin.init α)) y +
            dist (fernRepPt a x₀ (m + 3) α) y := by
          rw [dist_comm y (fernRepPt a x₀ (m + 3) α)]
      _ ≤ (1 / 2 : ℝ) ^ (m + 1) + (1 / 2 : ℝ) ^ (m + 1) :=
          add_le_add (hx₁.le.trans hle₁) (hx₂.le.trans hle₂)
      _ = (1 / 2 : ℝ) ^ m := htwo
  · rw [fernApprox_of_notMem ha r x₀ ν ht, fernApprox_of_notMem ha r x₀ ν ht, dist_self]
    positivity

private lemma cauchySeq_fernApprox {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {a : ℕ → Y} (ha : DenseRange a) (r : RandParam) (x₀ : Y)
    (ν : Measure Y) [IsProbabilityMeasure ν] (t : ℝ) :
    CauchySeq (fun k ↦ fernApprox a r x₀ ν k t) := by
  have hshift : CauchySeq (fun m ↦ fernApprox a r x₀ ν (m + 2) t) := by
    refine cauchySeq_of_dist_le_of_summable (fun m ↦ (1 / 2 : ℝ) ^ m) (fun m ↦ ?_)
      summable_geometric_two
    have hle := dist_fernApprox_succ_le ha r x₀ ν (by omega : 2 ≤ m + 2) t
    have hsub : m + 2 - 2 = m := Nat.add_sub_cancel m 2
    rwa [hsub] at hle
  exact (cauchySeq_shift 2).1 hshift

private noncomputable def fernSpaceApprox {Y : Type*} [PseudoMetricSpace Y] {a : ℕ → Y}
    (ha : DenseRange a) (r : RandParam) (x₀ : Y) (k : ℕ) (y : Y) : Y := by
  classical
  exact fernRepPt a x₀ k (mem_iUnion.1 ((iUnion_randCell ha r k).symm ▸ mem_univ y)).choose

private lemma fernSpaceApprox_of_mem {Y : Type*} [PseudoMetricSpace Y] {a : ℕ → Y}
    (ha : DenseRange a) (r : RandParam) (x₀ : Y) {k : ℕ} {α : Fin k → ℕ} {y : Y}
    (hy : y ∈ randCell a r k α) :
    fernSpaceApprox ha r x₀ k y = fernRepPt a x₀ k α := by
  have hex := mem_iUnion.1 ((iUnion_randCell ha r k).symm ▸ mem_univ y)
  unfold fernSpaceApprox
  have heq : hex.choose = α := by
    by_contra hne
    exact Set.disjoint_left.1 (pairwise_disjoint_randCell a r k hne) hex.choose_spec hy
  rw [heq]

private lemma measurable_fernSpaceApprox {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {a : ℕ → Y} (ha : DenseRange a) (r : RandParam) (x₀ : Y) (k : ℕ) :
    Measurable (fernSpaceApprox ha r x₀ k) := by
  intro s _
  have hpre : fernSpaceApprox ha r x₀ k ⁻¹' s =
      ⋃ α : Fin k → ℕ, (randCell a r k α ∩ {y | fernRepPt a x₀ k α ∈ s}) := by
    ext y
    obtain ⟨α, hα⟩ := mem_iUnion.1 ((iUnion_randCell ha r k).symm ▸ mem_univ y)
    simp only [mem_preimage, fernSpaceApprox_of_mem ha r x₀ hα, mem_iUnion, mem_inter_iff,
      Set.mem_ofPred_eq]
    refine ⟨fun hs ↦ ⟨α, hα, hs⟩, ?_⟩
    rintro ⟨α', hα', hs⟩
    have heq : α' = α := by
      by_contra hne
      exact Set.disjoint_left.1 (pairwise_disjoint_randCell a r k hne) hα' hα
    rwa [← heq]
  rw [hpre]
  exact MeasurableSet.iUnion fun α ↦ (measurableSet_randCell a r k α).inter (.const _)

private lemma tendsto_fernSpaceApprox {Y : Type*} [PseudoMetricSpace Y] {a : ℕ → Y}
    (ha : DenseRange a) (r : RandParam) (x₀ : Y) (y : Y) :
    Tendsto (fun k ↦ fernSpaceApprox ha r x₀ k y) atTop (𝓝 y) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop (m + 1)] with k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨α, hα⟩ := mem_iUnion.1 ((iUnion_randCell ha r (d + (m + 1))).symm ▸ mem_univ y)
  rw [fernSpaceApprox_of_mem ha r x₀ hα]
  have hpow : (1 / 2 : ℝ) ^ (d + m + 1) ≤ (1 / 2 : ℝ) ^ m :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  have hdist : dist (fernRepPt a x₀ (d + m + 1) α) y < (1 / 2 : ℝ) ^ (d + m + 1) :=
    dist_fernRepPt_lt a r x₀ (d + m) α hα
  exact lt_of_lt_of_le hdist (hpow.trans hm.le)

private lemma map_fernApprox_eq_map_fernSpaceApprox {Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {a : ℕ → Y} (ha : DenseRange a)
    (r : RandParam) (x₀ : Y) (ν : Measure Y) [IsProbabilityMeasure ν] (k : ℕ) :
    (volume : Measure unitInterval).map (fun u : unitInterval ↦ fernApprox a r x₀ ν k (u : ℝ)) =
      ν.map (fernSpaceApprox ha r x₀ k) := by
  classical
  ext s hs
  have hm_u : Measurable (fun u : unitInterval ↦ fernApprox a r x₀ ν k (u : ℝ)) :=
    (measurable_fernApprox_prod ha x₀ ν k).comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hm_u hs, Measure.map_apply (measurable_fernSpaceApprox ha r x₀ k) hs]
  have hpre_u : (fun u : unitInterval ↦ fernApprox a r x₀ ν k (u : ℝ)) ⁻¹' s =
      ({u : unitInterval | (u : ℝ) = 1} ∩ {u | x₀ ∈ s}) ∪
        ⋃ α : Fin k → ℕ,
          (if fernRepPt a x₀ k α ∈ s then
            {u : unitInterval | (u : ℝ) ∈ fernSubInt a r ν k α}
          else ∅) := by
    ext u
    by_cases hu1 : (u : ℝ) = 1
    · have hnot : (u : ℝ) ∉ Ico (0 : ℝ) 1 := by simp [hu1]
      rw [mem_preimage, fernApprox_of_notMem ha r x₀ ν hnot]
      simp only [mem_union, mem_inter_iff, Set.mem_ofPred_eq, hu1, true_and, mem_iUnion]
      refine ⟨fun h ↦ Or.inl h, ?_⟩
      rintro (h | ⟨α, hα⟩)
      · exact h
      · split_ifs at hα with hrep
        · exact False.elim (hnot (hu1 ▸ fernSubInt_subset_Ico ha r ν k α hα))
        · simp at hα
    · have ht : (u : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨u.property.1, lt_of_le_of_ne u.property.2 hu1⟩
      obtain ⟨α, hα⟩ := mem_iUnion.1 ((iUnion_fernSubInt ha r ν k).symm ▸ ht)
      rw [mem_preimage, fernApprox_of_mem ha r x₀ ν hα]
      simp only [mem_union, mem_inter_iff, Set.mem_ofPred_eq, hu1, false_and, false_or, mem_iUnion]
      refine ⟨fun h ↦ ⟨α, by simp [h, hα]⟩, ?_⟩
      rintro ⟨α', hα'⟩
      split_ifs at hα' with hrep
      · have heq : α' = α := by
          by_contra hne
          exact Set.disjoint_left.1 (pairwise_disjoint_fernSubInt ha r ν k hne) hα' hα
        rwa [← heq]
      · simp at hα'
  have hpre_ν : fernSpaceApprox ha r x₀ k ⁻¹' s =
      ⋃ α : Fin k → ℕ, (if fernRepPt a x₀ k α ∈ s then randCell a r k α else ∅) := by
    ext y
    obtain ⟨α, hα⟩ := mem_iUnion.1 ((iUnion_randCell ha r k).symm ▸ mem_univ y)
    simp only [mem_preimage, fernSpaceApprox_of_mem ha r x₀ hα, mem_iUnion]
    refine ⟨fun h ↦ ⟨α, by simp [h, hα]⟩, ?_⟩
    rintro ⟨α', hα'⟩
    split_ifs at hα' with hrep
    · have heq : α' = α := by
        by_contra hne
        exact Set.disjoint_left.1 (pairwise_disjoint_randCell a r k hne) hα' hα
      rwa [← heq]
    · simp at hα'
  have hnull1 : (volume : Measure unitInterval)
      ({u : unitInterval | (u : ℝ) = 1} ∩ {u | x₀ ∈ s}) = 0 := by
    refine measure_mono_null inter_subset_left ?_
    have hsub : {u : unitInterval | (u : ℝ) = 1} ⊆ {(1 : unitInterval)} := fun u hu ↦
      Subtype.ext hu
    exact measure_mono_null hsub (measure_singleton _)
  have hd_u : Pairwise (Disjoint on fun α : Fin k → ℕ ↦
      if fernRepPt a x₀ k α ∈ s then
        {u : unitInterval | (u : ℝ) ∈ fernSubInt a r ν k α}
      else ∅) := by
    intro α₁ α₂ hne
    rw [onFun, Set.disjoint_left]
    intro u h₁ h₂
    split_ifs at h₁ with hp₁
    · split_ifs at h₂ with hp₂
      · exact Set.disjoint_left.1 (pairwise_disjoint_fernSubInt ha r ν k hne) h₁ h₂
      · cases h₂
    · cases h₁
  have hm_u (α : Fin k → ℕ) :
      MeasurableSet (if fernRepPt a x₀ k α ∈ s then
        {u : unitInterval | (u : ℝ) ∈ fernSubInt a r ν k α}
      else ∅) := by
    split_ifs
    · exact measurableSet_preimage measurable_subtypeVal
        (by rw [fernSubInt]; exact measurableSet_Ico)
    · exact .empty
  have hd_ν : Pairwise (Disjoint on fun α : Fin k → ℕ ↦
      if fernRepPt a x₀ k α ∈ s then randCell a r k α else ∅) := by
    intro α₁ α₂ hne
    refine (pairwise_disjoint_randCell a r k hne).mono ?_ ?_ <;>
      (dsimp only; split_ifs <;> [exact Subset.rfl; exact empty_subset _])
  have hm_ν (α : Fin k → ℕ) :
      MeasurableSet (if fernRepPt a x₀ k α ∈ s then randCell a r k α else ∅) := by
    split_ifs
    · exact measurableSet_randCell a r k α
    · exact .empty
  have hunion_eq :
      (volume : Measure unitInterval)
        (({u : unitInterval | (u : ℝ) = 1} ∩ {u | x₀ ∈ s}) ∪
          ⋃ α : Fin k → ℕ,
            if fernRepPt a x₀ k α ∈ s then
              {u : unitInterval | (u : ℝ) ∈ fernSubInt a r ν k α}
            else ∅) =
      (volume : Measure unitInterval)
        (⋃ α : Fin k → ℕ,
          if fernRepPt a x₀ k α ∈ s then
            {u : unitInterval | (u : ℝ) ∈ fernSubInt a r ν k α}
          else ∅) := by
    refine le_antisymm ?_ (measure_mono subset_union_right)
    calc (volume : Measure unitInterval)
          (({u : unitInterval | (u : ℝ) = 1} ∩ {u | x₀ ∈ s}) ∪
            ⋃ α : Fin k → ℕ,
              if fernRepPt a x₀ k α ∈ s then
                {u : unitInterval | (u : ℝ) ∈ fernSubInt a r ν k α}
              else ∅)
        ≤ (volume : Measure unitInterval) ({u : unitInterval | (u : ℝ) = 1} ∩ {u | x₀ ∈ s}) +
            (volume : Measure unitInterval)
              (⋃ α : Fin k → ℕ,
                if fernRepPt a x₀ k α ∈ s then
                  {u : unitInterval | (u : ℝ) ∈ fernSubInt a r ν k α}
                else ∅) := measure_union_le _ _
      _ = (volume : Measure unitInterval)
            (⋃ α : Fin k → ℕ,
              if fernRepPt a x₀ k α ∈ s then
                {u : unitInterval | (u : ℝ) ∈ fernSubInt a r ν k α}
              else ∅) := by rw [hnull1, zero_add]
  rw [hpre_u, hunion_eq, hpre_ν, measure_iUnion hd_u hm_u, measure_iUnion hd_ν hm_ν]
  refine tsum_congr fun α ↦ ?_
  by_cases hrep : fernRepPt a x₀ k α ∈ s
  · simp only [hrep, ↓reduceIte]
    exact volume_unitInterval_preimage_fernSubInt ha r ν k α
  · simp [hrep]

private noncomputable def fernEndpointSet {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (a : ℕ → Y) (r : RandParam) (ν : Measure Y) : Set ℝ :=
  ⋃ (k : ℕ) (α : Fin k → ℕ), ({fernLeft a r ν k α, fernRight a r ν k α} : Set ℝ)

private lemma countable_fernEndpointSet {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (a : ℕ → Y) (r : RandParam) (ν : Measure Y) :
    (fernEndpointSet a r ν).Countable :=
  Set.countable_iUnion fun _ ↦
    Set.countable_iUnion fun _ ↦ (Set.countable_singleton _).insert _

private lemma continuousAt_fernLeft {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (a : ℕ → Y) (r : RandParam) (μ : ProbabilityMeasure Y)
    (hnull : ∀ k α, (μ : Measure Y) (frontier (randCell a r k α)) = 0) :
    ∀ (k : ℕ) (α : Fin k → ℕ),
      ContinuousAt (fun ν : ProbabilityMeasure Y ↦ fernLeft a r (ν : Measure Y) k α) μ
  | 0, _ => continuousAt_const
  | k + 1, α => by
    have hcell (m : ℕ) (β : Fin m → ℕ) :
        ContinuousAt (fun ν : ProbabilityMeasure Y ↦
          (ν : Measure Y).real (randCell a r m β)) μ := by
      have hm := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
        (tendsto_id : Tendsto id (𝓝 μ) (𝓝 μ)) (hnull m β)
      exact (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure Y) (randCell a r m β))).comp hm
    refine (continuousAt_fernLeft a r μ hnull k (Fin.init α)).add ?_
    have hsum : ∀ n : ℕ, ContinuousAt (fun ν : ProbabilityMeasure Y ↦
        ∑ j ∈ Finset.range n,
          (ν : Measure Y).real (randCell a r (k + 1) (Fin.snoc (Fin.init α) j))) μ := by
      intro n
      induction n with
      | zero => simpa only [Finset.range_zero, Finset.sum_empty] using continuousAt_const
      | succ n ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (hcell (k + 1) (Fin.snoc (Fin.init α) n))
    exact hsum (α (Fin.last k))

private lemma continuousAt_fernRight {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (a : ℕ → Y) (r : RandParam) (μ : ProbabilityMeasure Y)
    (hnull : ∀ k α, (μ : Measure Y) (frontier (randCell a r k α)) = 0)
    (k : ℕ) (α : Fin k → ℕ) :
    ContinuousAt (fun ν : ProbabilityMeasure Y ↦ fernRight a r (ν : Measure Y) k α) μ := by
  have hcell : ContinuousAt (fun ν : ProbabilityMeasure Y ↦
      (ν : Measure Y).real (randCell a r k α)) μ := by
    have hm := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
      (tendsto_id : Tendsto id (𝓝 μ) (𝓝 μ)) (hnull k α)
    exact (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure Y) (randCell a r k α))).comp hm
  exact (continuousAt_fernLeft a r μ hnull k α).add hcell

private noncomputable def fernMap {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] (a : ℕ → Y) (r : RandParam) (x₀ : Y) (ν : Measure Y) (t : ℝ) : Y := by
  classical
  exact if h : ∃ y : Y, Tendsto (fun k ↦ fernApprox a r x₀ ν k t) atTop (𝓝 y) then h.choose else x₀

private lemma tendsto_fernApprox {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {a : ℕ → Y} (ha : DenseRange a)
    (r : RandParam) (x₀ : Y) (ν : Measure Y) [IsProbabilityMeasure ν] (t : ℝ) :
    Tendsto (fun k ↦ fernApprox a r x₀ ν k t) atTop (𝓝 (fernMap a r x₀ ν t)) := by
  have hex : ∃ y : Y, Tendsto (fun k ↦ fernApprox a r x₀ ν k t) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (cauchySeq_fernApprox ha r x₀ ν t)
  unfold fernMap
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec

private lemma fernMap_mem_closure {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {a : ℕ → Y} (ha : DenseRange a)
    (r : RandParam) (x₀ : Y) (ν : Measure Y) [IsProbabilityMeasure ν]
    {k : ℕ} {α : Fin k → ℕ} {t : ℝ} (ht : t ∈ fernSubInt a r ν k α) :
    fernMap a r x₀ ν t ∈ closure (randCell a r k α) := by
  have h_subseq : Tendsto (fun d ↦ fernApprox a r x₀ ν (k + (d + 1)) t) atTop
      (𝓝 (fernMap a r x₀ ν t)) := by
    have hshift : Tendsto (fun d ↦ fernApprox a r x₀ ν ((d + 1) + k) t) atTop
        (𝓝 (fernMap a r x₀ ν t)) :=
      (tendsto_add_atTop_iff_nat 1).2
        ((tendsto_add_atTop_iff_nat k).2 (tendsto_fernApprox ha r x₀ ν t))
    convert hshift using 3
    omega
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 h_subseq (ε / 2) (half_pos hε))
  set d := max N m
  have hd_lim : dist (fernApprox a r x₀ ν (k + (d + 1)) t) (fernMap a r x₀ ν t) < ε / 2 :=
    hN d (le_max_left N m)
  obtain ⟨β, hβ, hsub⟩ := exists_fin_add_mem_fernSubInt ha r ν (d + 1) k α ht
  obtain ⟨z, hz⟩ := nonempty_randCell_of_mem_fernSubInt a r ν hβ
  have hdist_z : dist (fernApprox a r x₀ ν (k + (d + 1)) t) z < ε / 2 := by
    rw [fernApprox_of_mem ha r x₀ ν hβ]
    have hlt : dist (fernRepPt a x₀ ((k + d) + 1) β) z < (1 / 2 : ℝ) ^ ((k + d) + 1) :=
      dist_fernRepPt_lt a r x₀ (k + d) β hz
    have hpow : (1 / 2 : ℝ) ^ ((k + d) + 1) ≤ (1 / 2 : ℝ) ^ m :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    exact lt_of_lt_of_le hlt (hpow.trans hm.le)
  refine ⟨z, hsub hz, ?_⟩
  rw [dist_comm] at hd_lim
  linarith [dist_triangle (fernMap a r x₀ ν t) (fernApprox a r x₀ ν (k + (d + 1)) t) z]

private lemma measurable_fernMap_prod {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {a : ℕ → Y} (ha : DenseRange a) (x₀ : Y)
    (ν : Measure Y) [IsProbabilityMeasure ν] :
    Measurable (fun p : RandParam × unitInterval ↦ fernMap a p.1 x₀ ν (p.2 : ℝ)) :=
  measurable_of_tendsto_metrizable (fun k ↦ measurable_fernApprox_prod ha x₀ ν k)
    (tendsto_pi_nhds.2 fun p ↦ tendsto_fernApprox ha p.1 x₀ ν (p.2 : ℝ))

private lemma map_fernMap_unitInterval {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {a : ℕ → Y} (ha : DenseRange a)
    (r : RandParam) (x₀ : Y) (ν : Measure Y) [IsProbabilityMeasure ν] :
    (volume : Measure unitInterval).map (fun u : unitInterval ↦ fernMap a r x₀ ν (u : ℝ)) = ν := by
  set U := (volume : Measure unitInterval)
  have hm_lim : Measurable (fun u : unitInterval ↦ fernMap a r x₀ ν (u : ℝ)) :=
    (measurable_fernMap_prod ha x₀ ν).comp (measurable_const.prodMk measurable_id)
  have hm_app (k : ℕ) : Measurable (fun u : unitInterval ↦ fernApprox a r x₀ ν k (u : ℝ)) :=
    (measurable_fernApprox_prod ha x₀ ν k).comp (measurable_const.prodMk measurable_id)
  have : IsProbabilityMeasure (U.map (fun u : unitInterval ↦ fernMap a r x₀ ν (u : ℝ))) :=
    (Measure.isProbabilityMeasure_map_iff hm_lim.aemeasurable).2 inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f : Y →ᵇ ℝ ↦ ?_
  have hint_lhs : Tendsto (fun k ↦ ∫ u, f (fernApprox a r x₀ ν k (u : ℝ)) ∂U) atTop
      (𝓝 (∫ y, f y ∂(U.map (fun u : unitInterval ↦ fernMap a r x₀ ν (u : ℝ))))) := by
    rw [integral_map hm_lim.aemeasurable f.continuous.aestronglyMeasurable]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun k ↦ (f.continuous.measurable.comp (hm_app k)).aestronglyMeasurable)
      (integrable_const ‖f‖)
      (fun _ ↦ Eventually.of_forall fun _ ↦ f.norm_coe_le_norm _)
      (Eventually.of_forall fun u ↦
        (f.continuous.tendsto _).comp (tendsto_fernApprox ha r x₀ ν (u : ℝ)))
  have hint_rhs : Tendsto (fun k ↦ ∫ y, f (fernSpaceApprox ha r x₀ k y) ∂ν) atTop
      (𝓝 (∫ y, f y ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun k ↦ (f.continuous.measurable.comp
        (measurable_fernSpaceApprox ha r x₀ k)).aestronglyMeasurable)
      (integrable_const ‖f‖)
      (fun _ ↦ Eventually.of_forall fun _ ↦ f.norm_coe_le_norm _)
      (Eventually.of_forall fun y ↦
        (f.continuous.tendsto y).comp (tendsto_fernSpaceApprox ha r x₀ y))
  have heq_k (k : ℕ) :
      ∫ u, f (fernApprox a r x₀ ν k (u : ℝ)) ∂U = ∫ y, f (fernSpaceApprox ha r x₀ k y) ∂ν := by
    rw [← integral_map (hm_app k).aemeasurable f.continuous.aestronglyMeasurable,
      ← integral_map (measurable_fernSpaceApprox ha r x₀ k).aemeasurable
        f.continuous.aestronglyMeasurable,
      map_fernApprox_eq_map_fernSpaceApprox ha r x₀ ν k]
  exact tendsto_nhds_unique hint_lhs (by simpa only [heq_k] using hint_rhs)

private lemma map_fernMap_prod {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {a : ℕ → Y} (ha : DenseRange a) (x₀ : Y)
    (ν : Measure Y) [IsProbabilityMeasure ν] :
    (randParamMeasure.prod (volume : Measure unitInterval)).map
      (fun p : RandParam × unitInterval ↦ fernMap a p.1 x₀ ν (p.2 : ℝ)) = ν := by
  ext s hs
  rw [Measure.map_apply (measurable_fernMap_prod ha x₀ ν) hs, Measure.prod_apply
    ((measurable_fernMap_prod ha x₀ ν) hs)]
  have hsec (r : RandParam) :
      (volume : Measure unitInterval) (Prod.mk r ⁻¹'
        ((fun p : RandParam × unitInterval ↦ fernMap a p.1 x₀ ν (p.2 : ℝ)) ⁻¹' s)) = ν s := by
    have hm_u : Measurable (fun u : unitInterval ↦ fernMap a r x₀ ν (u : ℝ)) :=
      (measurable_fernMap_prod ha x₀ ν).comp (measurable_const.prodMk measurable_id)
    change (volume : Measure unitInterval)
      ((fun u : unitInterval ↦ fernMap a r x₀ ν (u : ℝ)) ⁻¹' s) = ν s
    rw [← Measure.map_apply hm_u hs, map_fernMap_unitInterval ha r x₀ ν]
  simp_rw [hsec]
  simp

private lemma continuousAt_fernMap_of_null_frontier {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {a : ℕ → Y} (ha : DenseRange a)
    (r : RandParam) (x₀ : Y) (μ : ProbabilityMeasure Y)
    (hnull : ∀ k α, (μ : Measure Y) (frontier (randCell a r k α)) = 0)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (htN : t ∉ fernEndpointSet a r (μ : Measure Y)) :
    ContinuousAt (fun ν : ProbabilityMeasure Y ↦ fernMap a r x₀ (ν : Measure Y) t) μ := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  set k := m + 1
  obtain ⟨α, hα⟩ := mem_iUnion.1 ((iUnion_fernSubInt ha r (μ : Measure Y) k).symm ▸ ht)
  have hne_left : t ≠ fernLeft a r (μ : Measure Y) k α := fun heq ↦
    htN (mem_iUnion₂.2 ⟨k, α, by simp [heq]⟩)
  have hlt_left : fernLeft a r (μ : Measure Y) k α < t := lt_of_le_of_ne hα.1 hne_left.symm
  have h_ev₁ := (continuousAt_fernLeft a r μ hnull k α).eventually (gt_mem_nhds hlt_left)
  have h_ev₂ := (continuousAt_fernRight a r μ hnull k α).eventually (lt_mem_nhds hα.2)
  filter_upwards [h_ev₁, h_ev₂] with ν hν₁ hν₂
  have hmem_ν : fernMap a r x₀ (ν : Measure Y) t ∈ closure (randCell a r k α) :=
    fernMap_mem_closure ha r x₀ (ν : Measure Y) ⟨hν₁.le, hν₂⟩
  have hmem_μ : fernMap a r x₀ (μ : Measure Y) t ∈ closure (randCell a r k α) :=
    fernMap_mem_closure ha r x₀ (μ : Measure Y) hα
  have hdiam_open : ∀ x ∈ randCell a r k α, ∀ y ∈ randCell a r k α,
      dist x y ≤ (1 / 2 : ℝ) ^ m := by
    intro x hx y hy
    have hx' := dist_lt_of_mem_randCell_succ a r m α hx
    have hy' := dist_lt_of_mem_randCell_succ a r m α hy
    have htwo : (1 / 2 : ℝ) ^ (m + 1) + (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m := by ring
    rw [dist_comm y _] at hy'
    linarith [dist_triangle x (a (α (Fin.last m))) y]
  have hdiam_cl : dist (fernMap a r x₀ (ν : Measure Y) t) (fernMap a r x₀ (μ : Measure Y) t) ≤
      (1 / 2 : ℝ) ^ m := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨x, hx, hdx⟩ := Metric.mem_closure_iff.1 hmem_ν (δ / 2) (half_pos hδ)
    obtain ⟨y, hy, hdy⟩ := Metric.mem_closure_iff.1 hmem_μ (δ / 2) (half_pos hδ)
    rw [dist_comm] at hdy
    linarith [dist_triangle (fernMap a r x₀ (ν : Measure Y) t) x (fernMap a r x₀ (μ : Measure Y) t),
      dist_triangle x y (fernMap a r x₀ (μ : Measure Y) t), hdiam_open x hx y hy]
  exact hdiam_cl.trans_lt hm

end FerniqueConstruction

namespace MeasureTheory.ProbabilityMeasure

/-- **Fernique's Parametrization Theorem (1988):** on any Polish Borel space `Y`, there exists a
universal map `Φ : ProbabilityMeasure Y → unitInterval → Y` such that every `Φ ν` is measurable
with law `ν` under Lebesgue measure on `unitInterval`, and weak convergence `νs n → ν₀` is
equivalent to `volume`-almost-sure convergence `Φ (νs n) ω → Φ ν₀ ω`. -/
theorem exists_ferniqueParametrization
    {Y : Type*} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] :
    ∃ Φ : ProbabilityMeasure Y → unitInterval → Y, IsFerniqueParametrization Φ := by
  cases isEmpty_or_nonempty Y
  · have not_prob (ν : ProbabilityMeasure Y) : False :=
      not_nonempty_iff.2 ‹IsEmpty Y› (Measure.nonempty_of_neZero (ν : Measure Y))
    exact ⟨fun ν _ ↦ False.elim (not_prob ν), fun ν ↦ False.elim (not_prob ν),
      fun ν ↦ False.elim (not_prob ν), fun _ ν₀ ↦ False.elim (not_prob ν₀)⟩
  · let _ : TopologicalSpace.UpgradedIsCompletelyMetrizableSpace Y :=
      TopologicalSpace.upgradeIsCompletelyMetrizable Y
    let x₀ : Y := Classical.arbitrary Y
    obtain ⟨a, ha⟩ := TopologicalSpace.exists_dense_seq Y
    let Ω₀ := RandParam × unitInterval
    let P₀ : Measure Ω₀ := randParamMeasure.prod (volume : Measure unitInterval)
    have hP₀ : IsProbabilityMeasure P₀ := inferInstance
    let ψ : unitInterval → Ω₀ :=
      TauCeti.Probability.unitIntervalCoding Ω₀ P₀.toProbabilityMeasure
    have hψ_meas : Measurable ψ :=
      TauCeti.Probability.measurable_unitIntervalCoding P₀.toProbabilityMeasure
    have hψ_map : (volume : Measure unitInterval).map ψ = P₀ :=
      TauCeti.Probability.map_volume_unitIntervalCoding P₀.toProbabilityMeasure
    let Φ : ProbabilityMeasure Y → unitInterval → Y := fun ν ω ↦
      fernMap a (ψ ω).1 x₀ (ν : Measure Y) ((ψ ω).2 : ℝ)
    have hΦ_meas (ν : ProbabilityMeasure Y) : Measurable (Φ ν) :=
      (measurable_fernMap_prod ha x₀ (ν : Measure Y)).comp hψ_meas
    have hΦ_map (ν : ProbabilityMeasure Y) :
        (volume : Measure unitInterval).map (Φ ν) = (ν : Measure Y) := by
      dsimp [Φ]
      change (volume : Measure unitInterval).map
        ((fun p : Ω₀ ↦ fernMap a p.1 x₀ (ν : Measure Y) (p.2 : ℝ)) ∘ ψ) = (ν : Measure Y)
      rw [← Measure.map_map (measurable_fernMap_prod ha x₀ (ν : Measure Y)) hψ_meas,
        hψ_map, map_fernMap_prod ha x₀ (ν : Measure Y)]
    refine ⟨Φ, hΦ_meas, hΦ_map, fun νs ν₀ ↦ ?_⟩
    constructor
    · intro hνs
      have hm_set : MeasurableSet {p : Ω₀ |
          Tendsto (fun n ↦ fernMap a p.1 x₀ (νs n : Measure Y) (p.2 : ℝ)) atTop
            (𝓝 (fernMap a p.1 x₀ (ν₀ : Measure Y) (p.2 : ℝ)))} := by
        have hchar : {p : Ω₀ |
            Tendsto (fun n ↦ fernMap a p.1 x₀ (νs n : Measure Y) (p.2 : ℝ)) atTop
              (𝓝 (fernMap a p.1 x₀ (ν₀ : Measure Y) (p.2 : ℝ)))} =
            ⋂ (k : ℕ), ⋃ (N : ℕ), ⋂ (n : ℕ), ⋂ (_ : N ≤ n),
              {p : Ω₀ | dist (fernMap a p.1 x₀ (νs n : Measure Y) (p.2 : ℝ))
                (fernMap a p.1 x₀ (ν₀ : Measure Y) (p.2 : ℝ)) < (1 / 2 : ℝ) ^ k} := by
          ext p
          simp only [Metric.tendsto_nhds, eventually_atTop, Set.mem_ofPred_eq, mem_iInter,
            mem_iUnion]
          refine ⟨fun h k ↦ h ((1 / 2 : ℝ) ^ k) (by positivity), fun h ε hε ↦ ?_⟩
          obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
          obtain ⟨N, hN⟩ := h k
          exact ⟨N, fun n hn ↦ (hN n hn).trans hk⟩
        rw [hchar]
        refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
          MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
        exact measurableSet_lt
          (continuous_dist.measurable.comp
            ((measurable_fernMap_prod ha x₀ (νs n : Measure Y)).prodMk
              (measurable_fernMap_prod ha x₀ (ν₀ : Measure Y))))
          measurable_const
      have hae_prod : ∀ᵐ p ∂P₀,
          Tendsto (fun n ↦ fernMap a p.1 x₀ (νs n : Measure Y) (p.2 : ℝ)) atTop
            (𝓝 (fernMap a p.1 x₀ (ν₀ : Measure Y) (p.2 : ℝ))) := by
        rw [Measure.ae_prod_iff_ae_ae hm_set]
        have hall_r : ∀ᵐ r ∂randParamMeasure,
            ∀ k α, (ν₀ : Measure Y) (frontier (randCell a r k α)) = 0 := by
          have hall_kj : ∀ᵐ r ∂randParamMeasure,
              ∀ k j : ℕ, (ν₀ : Measure Y) {y : Y | dist y (a j) = randRad r k j} = 0 := by
            rw [ae_all_iff]
            intro k
            rw [ae_all_iff]
            intro j
            exact ae_null_sphere_randParam a (ν₀ : Measure Y) k j
          filter_upwards [hall_kj] with r hr
          exact null_frontier_randCell_of_null_sphere a (ν₀ : Measure Y) hr
        filter_upwards [hall_r] with r hr
        have h1_null : (volume : Measure unitInterval) {(1 : unitInterval)} = 0 :=
          measure_singleton _
        have hend_null : (volume : Measure unitInterval)
            (Subtype.val ⁻¹' fernEndpointSet a r (ν₀ : Measure Y)) = 0 := by
          rw [unitInterval.measurePreserving_subtypeVal.measure_preimage
            (countable_fernEndpointSet a r (ν₀ : Measure Y)).measurableSet.nullMeasurableSet,
            Measure.restrict_apply
              (countable_fernEndpointSet a r (ν₀ : Measure Y)).measurableSet]
          exact measure_mono_null inter_subset_left
            ((countable_fernEndpointSet a r (ν₀ : Measure Y)).measure_zero _)
        filter_upwards [compl_mem_ae_iff.2 h1_null, compl_mem_ae_iff.2 hend_null] with u hu1 huN
        have hu_ico : (u : ℝ) ∈ Ico (0 : ℝ) 1 :=
          ⟨u.property.1, lt_of_le_of_ne u.property.2 fun heq ↦ hu1 (Subtype.ext heq)⟩
        exact (continuousAt_fernMap_of_null_frontier ha r x₀ ν₀ hr hu_ico huN).tendsto.comp hνs
      exact (ae_map_iff hψ_meas.aemeasurable hm_set).1 (hψ_map.symm ▸ hae_prod)
    · intro hae
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
      intro f
      have hlaw (ν : ProbabilityMeasure Y) :
          ∫ y, f y ∂(ν : Measure Y) = ∫ ω, f (Φ ν ω) ∂(volume : Measure unitInterval) := by
        rw [← hΦ_map ν,
          integral_map (hΦ_meas ν).aemeasurable f.continuous.aestronglyMeasurable]
      simp_rw [hlaw]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
        (fun n ↦ (f.continuous.measurable.comp (hΦ_meas (νs n))).aestronglyMeasurable)
        (integrable_const ‖f‖)
        (fun _ ↦ Eventually.of_forall fun _ ↦ f.norm_coe_le_norm _) ?_
      filter_upwards [hae] with ω hω
      exact (f.continuous.tendsto _).comp hω

/-- **Fernique's Parametrization Theorem on `[0, 1] ⊂ ℝ`:** on any Polish Borel space `Y`,
there exists a universal map `Φ : ProbabilityMeasure Y → ℝ → Y` satisfying
`IsFerniqueParametrizationIcc Φ`. -/
theorem exists_ferniqueParametrization_Icc
    {Y : Type*} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] :
    ∃ Φ : ProbabilityMeasure Y → ℝ → Y, IsFerniqueParametrizationIcc Φ := by
  obtain ⟨Φ, hΦ⟩ := exists_ferniqueParametrization (Y := Y)
  exact ⟨_, hΦ.comp_projIcc⟩

/-! ### Base-case specialization and sharpness properties -/

/-- For any Dirac measure `δ_y`, any Fernique parametrization evaluates to `y` almost surely on
`unitInterval`. -/
theorem IsFerniqueParametrization.dirac_ae
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {Φ : ProbabilityMeasure Y → unitInterval → Y} (hΦ : IsFerniqueParametrization Φ) (y : Y)
    [MeasurableSingletonClass Y] :
    ∀ᵐ ω ∂(volume : Measure unitInterval), Φ (Measure.dirac y).toProbabilityMeasure ω = y := by
  rw [ae_iff]
  have hle : (volume : Measure unitInterval) {ω | Φ (Measure.dirac y).toProbabilityMeasure ω ≠ y} ≤
      ((volume : Measure unitInterval).map (Φ (Measure.dirac y).toProbabilityMeasure)) {y}ᶜ :=
    Measure.le_map_apply (hΦ.measurable _).aemeasurable ({y}ᶜ)
  rw [hΦ.map_eq _, Measure.coe_toProbabilityMeasure,
    Measure.dirac_apply' y (measurableSet_singleton y).compl, indicator_of_notMem (by simp)] at hle
  exact nonpos_iff_eq_zero.1 hle

/-- **No continuous realization:** on `ℝ`, there is no continuous function `f : unitInterval → ℝ`
whose pushforward under Lebesgue measure equals `(1 / 2) δ₀ + (1 / 2) δ₁`. -/
theorem not_exists_continuous_realization_half_dirac :
    ¬ ∃ f : unitInterval → ℝ, Continuous f ∧
      (volume : Measure unitInterval).map f =
        (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1 := by
  rintro ⟨f, hf_cont, hf_map⟩
  have hmem0 : (0 : ℝ) ∈ range f := by
    by_contra h0
    have hpre : f ⁻¹' {(0 : ℝ)} = ∅ := eq_empty_of_forall_notMem fun ω hω ↦ h0 ⟨ω, hω⟩
    have hm := congrArg (fun μ : Measure ℝ ↦ μ {(0 : ℝ)}) hf_map
    rw [Measure.map_apply hf_cont.measurable (measurableSet_singleton 0), hpre, measure_empty,
      add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ (measurableSet_singleton 0),
      Measure.dirac_apply' _ (measurableSet_singleton 0), indicator_of_mem (mem_singleton (0 : ℝ)),
      indicator_of_notMem (by norm_num : (1 : ℝ) ∉ ({(0 : ℝ)} : Set ℝ))] at hm
    simp only [smul_eq_mul, Pi.one_apply, mul_one, mul_zero, add_zero, one_div] at hm
    exact ENNReal.inv_ne_zero.2 (by norm_num) hm.symm
  have hmem1 : (1 : ℝ) ∈ range f := by
    by_contra h1
    have hpre : f ⁻¹' {(1 : ℝ)} = ∅ := eq_empty_of_forall_notMem fun ω hω ↦ h1 ⟨ω, hω⟩
    have hm := congrArg (fun μ : Measure ℝ ↦ μ {(1 : ℝ)}) hf_map
    rw [Measure.map_apply hf_cont.measurable (measurableSet_singleton 1), hpre, measure_empty,
      add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ (measurableSet_singleton 1),
      Measure.dirac_apply' _ (measurableSet_singleton 1), indicator_of_mem (mem_singleton (1 : ℝ)),
      indicator_of_notMem (by norm_num : (0 : ℝ) ∉ ({(1 : ℝ)} : Set ℝ))] at hm
    simp only [smul_eq_mul, Pi.one_apply, mul_one, mul_zero, zero_add, one_div] at hm
    exact ENNReal.inv_ne_zero.2 (by norm_num) hm.symm
  have hconn : IsConnected (range f) :=
    (image_univ (f := f)) ▸ isConnected_univ.image f hf_cont.continuousOn
  have h01 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  obtain ⟨ω₀, hω₀⟩ := hconn.Icc_subset hmem0 hmem1 h01
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_ball.mem_iff.1
    ((isOpen_Ioo.preimage hf_cont).mem_nhds (show f ω₀ ∈ Ioo (0 : ℝ) 1 by rw [hω₀]; norm_num))
  set a : ℝ := max 0 ((ω₀ : ℝ) - r / 2)
  set b : ℝ := min 1 ((ω₀ : ℝ) + r / 2)
  have hab : a < b := by
    have h0 : (0 : ℝ) ≤ (ω₀ : ℝ) := ω₀.property.1
    have h1 : (ω₀ : ℝ) ≤ 1 := ω₀.property.2
    simp only [a, b, lt_min_iff, max_lt_iff]
    exact ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hsub_pre : Subtype.val ⁻¹' Ioo a b ⊆ f ⁻¹' Ioo (0 : ℝ) 1 := by
    intro u hu
    refine hr_sub (Metric.mem_ball.2 ?_)
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    have ha' : (ω₀ : ℝ) - r / 2 < (u : ℝ) := lt_of_le_of_lt (le_max_right _ _) hu.1
    have hb' : (u : ℝ) < (ω₀ : ℝ) + r / 2 := lt_of_lt_of_le hu.2 (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  have hpos : 0 < (volume : Measure unitInterval) (f ⁻¹' Ioo (0 : ℝ) 1) := by
    refine lt_of_lt_of_le ?_ (measure_mono hsub_pre)
    rw [unitInterval.measurePreserving_subtypeVal.measure_preimage
      measurableSet_Ioo.nullMeasurableSet,
      Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.2
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc (le_max_left _ _) (min_le_left _ _))),
      Real.volume_Ioo, ENNReal.ofReal_pos]
    exact sub_pos.2 hab
  exact hpos.ne' (by rw [← Measure.map_apply hf_cont.measurable measurableSet_Ioo, hf_map]; simp)

/-- In particular, no Fernique parametrization on `ℝ` can produce continuous sample paths for every
probability measure. -/
theorem not_continuous_ferniqueParametrization_half_dirac
    {Φ : ProbabilityMeasure ℝ → unitInterval → ℝ} (hΦ : IsFerniqueParametrization Φ) :
    ¬ ∀ ν, Continuous (Φ ν) := by
  intro hcont
  let μhalf : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  have hprob : IsProbabilityMeasure μhalf := ⟨by
    simp only [μhalf, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  apply not_exists_continuous_realization_half_dirac
  refine ⟨Φ μhalf.toProbabilityMeasure, hcont _, ?_⟩
  rw [hΦ.map_eq _]
  simp [μhalf]

/-- **Failure of everywhere convergence:** whenever a Polish space `Y` has at least two distinct
points, modifying any Fernique parametrization on the null set `{0} ⊂ unitInterval` yields another
valid Fernique parametrization along which pointwise convergence at `ω = 0` fails for a weakly
convergent sequence `νs n → δ_{y₀}`. -/
theorem exists_modified_ferniqueParametrization_not_forall_tendsto
    {Y : Type*} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Nontrivial Y] :
    ∃ (Φ : ProbabilityMeasure Y → unitInterval → Y)
      (νs : ℕ → ProbabilityMeasure Y) (ν₀ : ProbabilityMeasure Y) (ω : unitInterval),
      IsFerniqueParametrization Φ ∧
      Tendsto νs atTop (𝓝 ν₀) ∧
      ¬ Tendsto (fun n ↦ Φ (νs n) ω) atTop (𝓝 (Φ ν₀ ω)) := by
  classical
  obtain ⟨Φ₀, hΦ₀⟩ := exists_ferniqueParametrization (Y := Y)
  obtain ⟨y₀, y₁, hne⟩ := exists_pair_ne Y
  let δ₀ : ProbabilityMeasure Y := (Measure.dirac y₀).toProbabilityMeasure
  let Φ : ProbabilityMeasure Y → unitInterval → Y := fun ν ω ↦
    if ω = 0 then (if ν = δ₀ then y₁ else y₀) else Φ₀ ν ω
  have hae_eq (ν : ProbabilityMeasure Y) : Φ ν =ᵐ[(volume : Measure unitInterval)] Φ₀ ν := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : unitInterval))] with ω hω
    have hω0 : ω ≠ 0 := hω
    simp [Φ, hω0]
  have hΦ : IsFerniqueParametrization Φ := by
    refine ⟨fun ν ↦ Measurable.ite (measurableSet_singleton _) measurable_const (hΦ₀.measurable ν),
      fun ν ↦ by rw [Measure.map_congr (hae_eq ν), hΦ₀.map_eq ν], fun νs ν₀ ↦ ?_⟩
    rw [hΦ₀.tendsto_iff_ae_tendsto νs ν₀]
    refine Filter.eventually_congr ?_
    filter_upwards [ae_all_iff.2 fun n ↦ hae_eq (νs n), hae_eq ν₀] with ω hωn hω0
    simp only [hωn, hω0]
  let c₁ : ℕ → ℝ≥0 := fun n ↦ (1 : ℝ≥0) / ((n : ℝ≥0) + 2)
  let c₀ : ℕ → ℝ≥0 := fun n ↦ ((n : ℝ≥0) + 1) / ((n : ℝ≥0) + 2)
  have hc_sum (n : ℕ) : c₁ n + c₀ n = 1 := by
    have hden : (n : ℝ≥0) + 2 ≠ 0 := by positivity
    calc c₁ n + c₀ n = (1 + ((n : ℝ≥0) + 1)) / ((n : ℝ≥0) + 2) := (add_div _ _ _).symm
      _ = ((n : ℝ≥0) + 2) / ((n : ℝ≥0) + 2) := by ring
      _ = 1 := div_self hden
  let μs : ℕ → Measure Y := fun n ↦
    (c₁ n : ℝ≥0∞) • Measure.dirac y₁ + (c₀ n : ℝ≥0∞) • Measure.dirac y₀
  have hμs_prob (n : ℕ) : IsProbabilityMeasure (μs n) := ⟨by
    simp only [μs, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, ← ENNReal.coe_add,
      hc_sum n, ENNReal.coe_one]⟩
  let νs : ℕ → ProbabilityMeasure Y := fun n ↦ ⟨μs n, hμs_prob n⟩
  have hνs_tendsto : Tendsto νs atTop (𝓝 δ₀) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have hint_n (n : ℕ) :
        ∫ y, f y ∂(νs n : Measure Y) = (c₁ n : ℝ) * f y₁ + (c₀ n : ℝ) * f y₀ := by
      rw [show (νs n : Measure Y) = μs n from rfl]
      dsimp only [μs]
      rw [integral_add_measure
        (Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.coe_ne_top)
        (Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.coe_ne_top),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      simp [ENNReal.coe_toReal]
    simp_rw [hint_n]
    rw [show ∫ y, f y ∂(δ₀ : Measure Y) = 0 * f y₁ + 1 * f y₀ by simp [δ₀, integral_dirac]]
    have h1 : Tendsto (fun n : ℕ ↦ (c₁ n : ℝ)) atTop (𝓝 0) := by
      have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [c₁] using hlim
    have h2 : Tendsto (fun n : ℕ ↦ (c₀ n : ℝ)) atTop (𝓝 1) := by
      have heq (n : ℕ) : (c₀ n : ℝ) = 1 - (c₁ n : ℝ) := by
        have h := congrArg ((↑) : ℝ≥0 → ℝ) (hc_sum n)
        push_cast at h
        linarith
      simp_rw [heq]
      simpa using tendsto_const_nhds.sub h1
    exact (h1.mul_const (f y₁)).add (h2.mul_const (f y₀))
  have hνs_ne (n : ℕ) : νs n ≠ δ₀ := by
    intro heq
    have hm := congrArg (fun ν : ProbabilityMeasure Y ↦ (ν : Measure Y) {y₁}) heq
    rw [show (νs n : Measure Y) = μs n from rfl, Measure.coe_toProbabilityMeasure] at hm
    dsimp only [μs, δ₀] at hm
    rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ (measurableSet_singleton y₁),
      Measure.dirac_apply' _ (measurableSet_singleton y₁),
      indicator_of_mem (mem_singleton y₁), indicator_of_notMem (mem_singleton_iff.not.2 hne)] at hm
    simp only [smul_eq_mul, Pi.one_apply, mul_one, mul_zero, add_zero, ENNReal.coe_eq_zero] at hm
    have hden : (n : ℝ≥0) + 2 ≠ 0 := by positivity
    exact one_ne_zero ((div_eq_zero_iff.1 hm).resolve_right hden)
  refine ⟨Φ, νs, δ₀, 0, hΦ, hνs_tendsto, ?_⟩
  simp_rw [show ∀ n, Φ (νs n) 0 = y₀ from fun n ↦ by simp [Φ, hνs_ne n],
    show Φ δ₀ 0 = y₁ by simp [Φ]]
  exact fun hlim ↦ hne (tendsto_nhds_unique tendsto_const_nhds hlim)
end MeasureTheory.ProbabilityMeasure

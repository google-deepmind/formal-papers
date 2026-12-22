module

public import PaperLib.MeasureTheory.OptimalTransport.SemiDiscreteVoronoi
public import Mathlib.MeasureTheory.Integral.Average

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Foundations of Quantization for Probability Measures

This module develops the foundational quadratic quantization theory of probability measures on
pseudometric, Banach, and Hilbert spaces, bridged canonically to `MeasureTheory.voronoiCellIn`,
`MeasureTheory.voronoiQuantizedMeasure`, `TauCeti.HasFiniteMoment`, `TauCeti.wassersteinEDist`, and
`TauCeti.wassersteinQuantizationError`:

1. **Voronoi regions**: for a finite codebook `α : Finset X` and center `a : X` in a pseudometric
   space `X`, `ProbabilityTheory.voronoiRegion` defines the global closed Voronoi region
   `{x : X | ∀ b ∈ α, dist x a ≤ dist x b}` as `MeasureTheory.voronoiCellIn Set.univ α a`, together
   with nearest-point `Finset.inf'` characterization, closedness, Borel measurability, and covering
   identities.
2. **Distortion error, $n$th quantization error, and quadratic Wasserstein bridge**:
   `ProbabilityTheory.distortionError` defines the quadratic distortion
   `∫ x, (α.inf' hα fun a ↦ dist x a) ^ 2 ∂P` (with value `0` on `∅`), and
   `ProbabilityTheory.quantizationError` defines the $n$th quantization error as the `sInf` of
   `distortionError P α` over nonempty codebooks of cardinality at most `n`. Under finite second
   moments (`ProbabilityTheory.hasFiniteMoment_two_iff_integrable_norm_sq`), we equate
   `distortionError P α` with `(W₂(P, voronoiQuantizedMeasure Set.univ α P))²` and
   `quantizationError n P` with `(TauCeti.wassersteinQuantizationError 2 n P).toReal ^ 2`.
3. **Optimal sets of $n$-means and Graf--Luschgy existence & exact-cardinality theorem**:
   `ProbabilityTheory.IsOptimalNMeans` characterizes optimal codebooks of size at most `n`. We prove
   existence of optimal $n$-means on proper normed spaces
   (`ProbabilityTheory.exists_isOptimalNMeans`), strict positivity of distortion when
   `(α.card : ENat) < P.support.encard`, and exact cardinality `α.card = n` whenever
   `(n : ENat) ≤ P.support.encard` (`ProbabilityTheory.IsOptimalNMeans.card_eq`, without requiring
   finite-dimensionality or properness).
4. **Pythagorean set-average identity and optimal $1$-mean**: on any separable real Hilbert space,
   we establish Bochner integrability of the identity under finite second moment, the setwise and
   global Huygens--Steiner / Pythagorean identities around `⨍ z in S, z ∂P` and global mean
   `∫ x, x ∂P`, uniqueness `{∫ x, x ∂P}` of the optimal $1$-mean, and the variance
   formula `quantizationError 1 P = ∫ x, ‖x - ∫ y, y ∂P‖ ^ 2 ∂P`.
5. **Quantization dimension and exponential-decay zero-dimension criterion**:
   `ProbabilityTheory.HasQuantizationDimension` and `ProbabilityTheory.quantizationDimension`
   formalize the asymptotic rate `2 log n / (-log Vₙ(P))`, and we prove that eventual geometric
   decay `0 < Vₙ(P) ≤ C rⁿ` (`0 < r < 1`) forces quantization dimension `0`.
6. **Concrete benchmarks on `ℝ` and `EuclideanSpace ℝ (Fin 2)`**: non-vacuity and sharpness
   witnesses for discrete mixtures, continuous uniform laws, and multidimensional Euclidean laws.

## Main declarations

- `ProbabilityTheory.voronoiRegion`, `ProbabilityTheory.voronoiRegion_def`,
  `ProbabilityTheory.mem_voronoiRegion_iff`, `ProbabilityTheory.mem_voronoiRegion_iff_dist_eq_inf'`,
  `ProbabilityTheory.self_mem_voronoiRegion`, `ProbabilityTheory.voronoiRegion_singleton`,
  `ProbabilityTheory.voronoiRegion_subset_of_subset`, `ProbabilityTheory.isClosed_voronoiRegion`,
  `ProbabilityTheory.measurableSet_voronoiRegion`, `ProbabilityTheory.biUnion_voronoiRegion`.
- `ProbabilityTheory.distortionError`, `ProbabilityTheory.distortionError_def`,
  `ProbabilityTheory.distortionError_of_nonempty`, `ProbabilityTheory.distortionError_empty`,
  `ProbabilityTheory.distortionError_singleton`, `ProbabilityTheory.distortionError_nonneg`,
  `ProbabilityTheory.distortionError_eq_sum_disjointVoronoiCellIn`,
  `ProbabilityTheory.distortionError_eq_sum_voronoiRegion`,
  `ProbabilityTheory.distortionError_anti_of_integrable`,
  `ProbabilityTheory.integrable_inf'_dist_sq`, `ProbabilityTheory.distortionError_anti`,
  `ProbabilityTheory.hasFiniteMoment_two_iff_integrable_norm_sq`,
  `ProbabilityTheory.distortionError_eq_wassersteinEDist_voronoiQuantizedMeasure_sq`.
- `ProbabilityTheory.quantizationError`, `ProbabilityTheory.quantizationError_def`,
  `ProbabilityTheory.quantizationError_zero`, `ProbabilityTheory.quantizationError_nonneg`,
  `ProbabilityTheory.quantizationError_le_distortionError`,
  `ProbabilityTheory.le_quantizationError`, `ProbabilityTheory.quantizationError_anti`,
  `ProbabilityTheory.quantizationError_eq_wassersteinQuantizationError_sq`.
- `ProbabilityTheory.IsOptimalNMeans`, `ProbabilityTheory.isOptimalNMeans_def`,
  `ProbabilityTheory.isOptimalNMeans_iff`, `ProbabilityTheory.IsOptimalNMeans.nonempty`,
  `ProbabilityTheory.IsOptimalNMeans.card_le`,
  `ProbabilityTheory.IsOptimalNMeans.distortionError_le`,
  `ProbabilityTheory.IsOptimalNMeans.distortionError_eq_quantizationError`,
  `ProbabilityTheory.isOptimalNMeans_iff_distortionError_eq_quantizationError`,
  `ProbabilityTheory.exists_isOptimalNMeans`,
  `ProbabilityTheory.distortionError_pos_of_lt_support_encard`,
  `ProbabilityTheory.IsOptimalNMeans.card_eq`,
  `ProbabilityTheory.IsOptimalNMeans.card_eq_of_infinite_support`,
  `ProbabilityTheory.quantizationError_pos_of_infinite_support`.
- `ProbabilityTheory.integrable_id_of_integrable_norm_sq`,
  `ProbabilityTheory.setIntegral_norm_sub_sq_eq_setAverage_add`,
  `ProbabilityTheory.integral_norm_sub_sq_eq_integral_add`,
  `ProbabilityTheory.isOptimalNMeans_one_iff`, `ProbabilityTheory.quantizationError_one_eq`.
- `ProbabilityTheory.HasQuantizationDimension`, `ProbabilityTheory.hasQuantizationDimension_def`,
  `ProbabilityTheory.hasQuantizationDimension_iff`, `ProbabilityTheory.quantizationDimension`,
  `ProbabilityTheory.quantizationDimension_def`,
  `ProbabilityTheory.HasQuantizationDimension.quantizationDimension_eq`,
  `ProbabilityTheory.HasQuantizationDimension.unique`,
  `ProbabilityTheory.hasQuantizationDimension_zero_of_eventually_exp_decay`,
  `ProbabilityTheory.quantizationDimension_eq_zero_of_eventually_exp_decay`.
- `ProbabilityTheory.exists_twoPoint_real_quantization_witness`,
  `ProbabilityTheory.exists_uniformIcoTwo_quantization_witness`,
  `ProbabilityTheory.exists_euclidean_finTwo_quantization_witness`.

## References

* Juan Gomez, Haily Martinez, Mrinal K. Roychowdhury, Alexis Salazar, Daniel J. Vallez,
  *Quantization for a set of discrete distributions on the set of natural numbers*,
  arXiv:2305.02372 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Voronoi regions -/

section VoronoiRegion

variable {X : Type*} [PseudoMetricSpace X]

/-- Closed Voronoi region of a point `a` relative to a finite codebook `α` in the whole space `X`,
defined as `MeasureTheory.voronoiCellIn Set.univ α a`. -/
def voronoiRegion (α : Finset X) (a : X) : Set X :=
  MeasureTheory.voronoiCellIn Set.univ α a

/-- Definitional equation for `ProbabilityTheory.voronoiRegion`. -/
theorem voronoiRegion_def (α : Finset X) (a : X) :
    voronoiRegion α a = MeasureTheory.voronoiCellIn Set.univ α a :=
  rfl

@[simp, grind =]
theorem mem_voronoiRegion_iff {α : Finset X} {a x : X} :
    x ∈ voronoiRegion α a ↔ ∀ b ∈ α, dist x a ≤ dist x b := by
  simp [voronoiRegion_def]

/-- For a nonempty codebook `α` and `a ∈ α`, a point `x` lies in `voronoiRegion α a` if and only if
`dist x a` attains the minimum distance `α.inf' hα fun b ↦ dist x b`. -/
theorem mem_voronoiRegion_iff_dist_eq_inf' {α : Finset X} (hα : α.Nonempty) {a x : X}
    (ha : a ∈ α) :
    x ∈ voronoiRegion α a ↔ dist x a = α.inf' hα fun b ↦ dist x b := by
  rw [mem_voronoiRegion_iff]
  exact ⟨fun hx ↦ le_antisymm (Finset.le_inf' hα _ hx) (Finset.inf'_le (fun b ↦ dist x b) ha),
    fun heq b hb ↦ heq ▸ Finset.inf'_le (fun c ↦ dist x c) hb⟩

/-- Every point `a` belongs to its own Voronoi region `voronoiRegion α a`. -/
theorem self_mem_voronoiRegion (α : Finset X) (a : X) : a ∈ voronoiRegion α a :=
  mem_voronoiRegion_iff.2 fun b _ ↦ by simp

/-- The Voronoi region of the unique point in a singleton codebook `{a}` is `Set.univ`. -/
@[simp, grind =]
theorem voronoiRegion_singleton (a : X) : voronoiRegion ({a} : Finset X) a = Set.univ := by
  ext x
  simp

/-- Enlarging the codebook `α ⊆ β` shrinks each closed Voronoi region. -/
theorem voronoiRegion_subset_of_subset {α β : Finset X} (hαβ : α ⊆ β) (a : X) :
    voronoiRegion β a ⊆ voronoiRegion α a :=
  fun _ hx ↦ mem_voronoiRegion_iff.2 fun b hb ↦ (mem_voronoiRegion_iff.1 hx) b (hαβ hb)

/-- Every Voronoi region `voronoiRegion α a` is closed in `X`. -/
theorem isClosed_voronoiRegion (α : Finset X) (a : X) : IsClosed (voronoiRegion α a) := by
  have heq : voronoiRegion α a = ⋂ b ∈ α, {x : X | dist x a ≤ dist x b} := by
    ext x
    simp
  rw [heq]
  exact isClosed_biInter fun b _ ↦
    isClosed_le (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)

/-- On any pseudometric space with measurable open sets, `voronoiRegion α a` is measurable. -/
theorem measurableSet_voronoiRegion [MeasurableSpace X] [OpensMeasurableSpace X] (α : Finset X)
    (a : X) : MeasurableSet (voronoiRegion α a) :=
  (isClosed_voronoiRegion α a).measurableSet

/-- For any nonempty finite codebook `α`, the closed Voronoi regions `voronoiRegion α a` (`a ∈ α`)
cover `X`. -/
theorem biUnion_voronoiRegion {α : Finset X} (hα : α.Nonempty) :
    (⋃ a ∈ α, voronoiRegion α a) = Set.univ := by
  simp_rw [voronoiRegion_def]
  exact MeasureTheory.biUnion_voronoiCellIn Set.univ hα

end VoronoiRegion

/-! ### 2. Distortion error, $n$th quantization error, and Wasserstein bridge -/

section DistortionAndQuantizationError

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

private lemma continuous_inf'_dist {α : Finset X} (hα : α.Nonempty) :
    Continuous fun x : X ↦ α.inf' hα fun a ↦ dist x a := by
  induction α using Finset.cons_induction with
  | empty => exact absurd hα Finset.not_nonempty_empty
  | cons a t hat ih =>
      rcases t.eq_empty_or_nonempty with rfl | ht
      · simpa using continuous_id.dist continuous_const
      · have heq : (fun x : X ↦ (Finset.cons a t hat).inf' hα fun b ↦ dist x b) =
            fun x : X ↦ min (dist x a) (t.inf' ht fun b ↦ dist x b) := by
          ext x
          exact Finset.inf'_cons ht (fun b ↦ dist x b)
        rw [heq]
        exact (continuous_id.dist continuous_const).min (ih ht)

private lemma inf'_dist_nonneg {α : Finset X} (hα : α.Nonempty) (x : X) :
    0 ≤ α.inf' hα fun a ↦ dist x a :=
  Finset.le_inf' hα _ fun _ _ ↦ dist_nonneg

private lemma infEDist_eq_ofReal_inf' {α : Finset X} (hα : α.Nonempty) (x : X) :
    Metric.infEDist x (α : Set X) = ENNReal.ofReal (α.inf' hα fun a ↦ dist x a) := by
  obtain ⟨a₀, ha₀, hmin⟩ := α.exists_min_image (fun a ↦ dist x a) hα
  have hinf : α.inf' hα (fun a ↦ dist x a) = dist x a₀ :=
    le_antisymm (Finset.inf'_le (fun a ↦ dist x a) ha₀) (Finset.le_inf' hα _ hmin)
  rw [hinf, ← edist_dist]
  refine le_antisymm (Metric.infEDist_le_edist_of_mem ha₀) (Metric.le_infEDist.2 fun b hb ↦ ?_)
  rw [edist_dist, edist_dist]
  exact ENNReal.ofReal_le_ofReal (hmin b hb)

variable [MeasurableSpace X]

/-- Quadratic distortion error of a measure `P` with respect to a finite codebook `α`:
`∫ x, (α.inf' hα fun a ↦ dist x a) ^ 2 ∂P` when `α` is nonempty, and `0` when `α = ∅`. -/
noncomputable def distortionError (P : Measure X) (α : Finset X) : ℝ :=
  if hα : α.Nonempty then ∫ x, (α.inf' hα fun a ↦ dist x a) ^ 2 ∂P else 0

/-- Definitional equation for `ProbabilityTheory.distortionError`. -/
theorem distortionError_def (P : Measure X) (α : Finset X) :
    distortionError P α =
      if hα : α.Nonempty then ∫ x, (α.inf' hα fun a ↦ dist x a) ^ 2 ∂P else 0 :=
  rfl

/-- For a nonempty codebook `α`, `distortionError P α` is the integral of the squared minimum
distance to `α`. -/
theorem distortionError_of_nonempty (P : Measure X) {α : Finset X} (hα : α.Nonempty) :
    distortionError P α = ∫ x, (α.inf' hα fun a ↦ dist x a) ^ 2 ∂P := by
  simp [distortionError_def, hα]

@[simp, grind =]
theorem distortionError_empty (P : Measure X) : distortionError P (∅ : Finset X) = 0 := by
  simp [distortionError_def]

/-- For a singleton codebook `{a}`, `distortionError P {a}` equals `∫ x, dist x a ^ 2 ∂P`. -/
@[simp, grind =]
theorem distortionError_singleton (P : Measure X) (a : X) :
    distortionError P ({a} : Finset X) = ∫ x, dist x a ^ 2 ∂P := by
  rw [distortionError_of_nonempty P (Finset.singleton_nonempty a)]
  simp

/-- The quadratic distortion error is always nonnegative. -/
theorem distortionError_nonneg (P : Measure X) (α : Finset X) : 0 ≤ distortionError P α := by
  by_cases hα : α.Nonempty
  · rw [distortionError_of_nonempty P hα]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  · simp [distortionError_def, hα]

/-- Cellwise decomposition of `distortionError P α` over the disjointified Voronoi partition
`MeasureTheory.disjointVoronoiCellIn Set.univ α a`. -/
theorem distortionError_eq_sum_disjointVoronoiCellIn [OpensMeasurableSpace X] {P : Measure X}
    {α : Finset X} (hα : α.Nonempty)
    (hP : Integrable (fun x ↦ (α.inf' hα fun a ↦ dist x a) ^ 2) P) :
    distortionError P α =
      ∑ a ∈ α, ∫ x in MeasureTheory.disjointVoronoiCellIn Set.univ α a, dist x a ^ 2 ∂P := by
  rw [distortionError_of_nonempty P hα]
  have hcover : (⋃ a : α, MeasureTheory.disjointVoronoiCellIn Set.univ α a.val) = Set.univ := by
    rw [← MeasureTheory.biUnion_disjointVoronoiCellIn Set.univ hα]
    ext x
    simp [mem_iUnion, Subtype.exists]
  have hdisj : Pairwise (Disjoint on fun a : α ↦
      MeasureTheory.disjointVoronoiCellIn Set.univ α a.val) := fun _ _ hne ↦
    MeasureTheory.pairwiseDisjoint_disjointVoronoiCellIn Set.univ α (Subtype.coe_prop _)
      (Subtype.coe_prop _) (Subtype.coe_ne_coe.2 hne)
  calc
    ∫ x, (α.inf' hα fun a ↦ dist x a) ^ 2 ∂P
        = ∫ x in ⋃ a : α, MeasureTheory.disjointVoronoiCellIn Set.univ α a.val,
            (α.inf' hα fun a ↦ dist x a) ^ 2 ∂P := by
          rw [hcover, Measure.restrict_univ]
    _ = ∑ a : α, ∫ x in MeasureTheory.disjointVoronoiCellIn Set.univ α a.val,
          (α.inf' hα fun b ↦ dist x b) ^ 2 ∂P :=
        integral_iUnion_fintype
          (fun a : α ↦ MeasureTheory.measurableSet_disjointVoronoiCellIn MeasurableSet.univ α a.val)
          hdisj (fun _ ↦ hP.integrableOn)
    _ = ∑ a ∈ α, ∫ x in MeasureTheory.disjointVoronoiCellIn Set.univ α a,
          (α.inf' hα fun b ↦ dist x b) ^ 2 ∂P :=
        Finset.sum_coe_sort α fun a ↦
          ∫ x in MeasureTheory.disjointVoronoiCellIn Set.univ α a,
            (α.inf' hα fun b ↦ dist x b) ^ 2 ∂P
    _ = ∑ a ∈ α, ∫ x in MeasureTheory.disjointVoronoiCellIn Set.univ α a, dist x a ^ 2 ∂P := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        refine setIntegral_congr_fun
          (MeasureTheory.measurableSet_disjointVoronoiCellIn MeasurableSet.univ α a) fun x hx ↦ ?_
        have hxV : x ∈ voronoiRegion α a :=
          voronoiRegion_def α a ▸
            MeasureTheory.disjointVoronoiCellIn_subset Set.univ α a hx
        rw [(mem_voronoiRegion_iff_dist_eq_inf' hα ha).1 hxV]

/-- When all pairwise equidistant bisectors in `α` are `P`-null, `distortionError P α` equals the
sum of cellwise squared-distance integrals over `voronoiRegion α a`. -/
theorem distortionError_eq_sum_voronoiRegion [OpensMeasurableSpace X] {P : Measure X}
    {α : Finset X} (hα : α.Nonempty)
    (hP : Integrable (fun x ↦ (α.inf' hα fun a ↦ dist x a) ^ 2) P)
    (hbis : ∀ a ∈ α, ∀ b ∈ α, b ≠ a → P {x : X | dist x a = dist x b} = 0) :
    distortionError P α = ∑ a ∈ α, ∫ x in voronoiRegion α a, dist x a ^ 2 ∂P := by
  rw [distortionError_eq_sum_disjointVoronoiCellIn hα hP]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [voronoiRegion_def]
  exact setIntegral_congr_set
    (MeasureTheory.voronoiCellIn_ae_eq_disjointVoronoiCellIn (Ω := Set.univ)
      (fun b hb hne ↦ by simpa using hbis a ha b hb hne)).symm

/-- Adding points to a nonempty codebook `α ⊆ β` cannot increase `distortionError` whenever the
squared distance to `α` is `P`-integrable. -/
theorem distortionError_anti_of_integrable [OpensMeasurableSpace X] {P : Measure X}
    {α β : Finset X} (hα : α.Nonempty) (hαβ : α ⊆ β)
    (hP : Integrable (fun x ↦ (α.inf' hα fun a ↦ dist x a) ^ 2) P) :
    distortionError P β ≤ distortionError P α := by
  have hβ : β.Nonempty := hα.mono hαβ
  have hle : ∀ x : X, (β.inf' hβ fun a ↦ dist x a) ^ 2 ≤ (α.inf' hα fun a ↦ dist x a) ^ 2 :=
    fun x ↦ sq_le_sq' (by linarith [inf'_dist_nonneg hβ x, inf'_dist_nonneg hα x])
      (Finset.le_inf' hα _ fun a ha ↦ Finset.inf'_le (fun b ↦ dist x b) (hαβ ha))
  have hPβ : Integrable (fun x ↦ (β.inf' hβ fun a ↦ dist x a) ^ 2) P :=
    hP.mono' (((continuous_inf'_dist hβ).pow 2).measurable.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle x)
  rw [distortionError_of_nonempty P hβ, distortionError_of_nonempty P hα]
  exact integral_mono hPβ hP hle

/-- The $n$th quadratic quantization error $V_n(P)$ of a measure `P`, defined as the infimum of
`distortionError P α` over all nonempty finite codebooks `α` with `α.card ≤ n`. -/
noncomputable def quantizationError (n : ℕ) (P : Measure X) : ℝ :=
  sInf {v : ℝ | ∃ α : Finset X, α.Nonempty ∧ α.card ≤ n ∧ v = distortionError P α}

/-- Definitional equation for `ProbabilityTheory.quantizationError`. -/
theorem quantizationError_def (n : ℕ) (P : Measure X) :
    quantizationError n P =
      sInf {v : ℝ | ∃ α : Finset X, α.Nonempty ∧ α.card ≤ n ∧ v = distortionError P α} :=
  rfl

@[simp, grind =]
theorem quantizationError_zero (P : Measure X) : quantizationError 0 P = 0 := by
  rw [quantizationError_def]
  have hempty : {v : ℝ | ∃ α : Finset X, α.Nonempty ∧ α.card ≤ 0 ∧ v = distortionError P α} = ∅ :=
    eq_empty_of_forall_notMem fun _ ⟨α, hα, hcard, _⟩ ↦ not_lt_of_ge hcard hα.card_pos
  rw [hempty, Real.sInf_empty]

/-- The $n$th quantization error is nonnegative for all `n`. -/
theorem quantizationError_nonneg (n : ℕ) (P : Measure X) : 0 ≤ quantizationError n P :=
  Real.sInf_nonneg fun _ ⟨α, _, _, hv⟩ ↦ hv ▸ distortionError_nonneg P α

/-- Every nonempty codebook `α` of cardinality at most `n` upper-bounds `quantizationError n P`. -/
theorem quantizationError_le_distortionError {n : ℕ} {P : Measure X} {α : Finset X}
    (hα : α.Nonempty) (hcard : α.card ≤ n) :
    quantizationError n P ≤ distortionError P α :=
  csInf_le ⟨0, fun _ ⟨β, _, _, hv⟩ ↦ hv ▸ distortionError_nonneg P β⟩ ⟨α, hα, hcard, rfl⟩

/-- On a nonempty space `X` with `1 ≤ n`, any uniform lower bound `c` on `distortionError P α` over
nonempty codebooks of size at most `n` bounds `quantizationError n P` from below. -/
theorem le_quantizationError [Nonempty X] {n : ℕ} (hn : 1 ≤ n) {P : Measure X} {c : ℝ}
    (hc : ∀ α : Finset X, α.Nonempty → α.card ≤ n → c ≤ distortionError P α) :
    c ≤ quantizationError n P := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact le_csInf ⟨distortionError P {x₀}, {x₀}, Finset.singleton_nonempty x₀, by simpa using hn,
    rfl⟩ fun _ ⟨α, hα, hcard, hv⟩ ↦ hv ▸ hc α hα hcard

/-- Monotonicity (antitonicity) of the quantization error: for `1 ≤ m ≤ n` on a nonempty space `X`,
`quantizationError n P ≤ quantizationError m P`. -/
theorem quantizationError_anti [Nonempty X] {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (P : Measure X) :
    quantizationError n P ≤ quantizationError m P :=
  le_quantizationError hm fun _ hα hcard ↦ quantizationError_le_distortionError hα (hcard.trans hmn)

/-- **Bridge between `quantizationError` and `TauCeti.wassersteinQuantizationError`**: for `1 ≤ n`
and a probability measure `P` with finite second moment on a second-countable Borel pseudometric
space with measurable singletons, `quantizationError n P` equals the square of the `2`-Wasserstein
quantization error. -/
theorem quantizationError_eq_wassersteinQuantizationError_sq [OpensMeasurableSpace X]
    [MeasurableSingletonClass X] [SecondCountableTopology X] {n : ℕ} (hn : 1 ≤ n) {P : Measure X}
    [IsProbabilityMeasure P] (hP : TauCeti.HasFiniteMoment 2 P) :
    quantizationError n P = (TauCeti.wassersteinQuantizationError 2 n P).toReal ^ 2 := by
  have hp2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hP' : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) P := hp2.symm ▸ hP
  have hW := MeasureTheory.wassersteinQuantizationError_toReal_rpow_eq_iInf_disjointVoronoiCellIn
    (p := 2) (by norm_num) hn MeasurableSet.univ hP' (by simp)
  rw [hp2, Real.rpow_two] at hW
  rw [hW, quantizationError_def]
  congr 1
  ext v
  refine exists_congr fun α ↦ and_congr_right fun hα ↦ and_congr_right fun _ ↦ ?_
  have hsum :=
    MeasureTheory.wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_sum_disjointVoronoiCellIn
      (p := 2) (by norm_num) MeasurableSet.univ hα hP' (by simp)
  have hint :=
    MeasureTheory.wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_setIntegral_inf'
      (p := 2) (by norm_num) MeasurableSet.univ hα hP' (by simp)
  rw [← hsum, hint, Measure.restrict_univ, distortionError_of_nonempty P hα]
  simp_rw [Real.rpow_two]

end PseudoMetric

section NormedBridge

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

private lemma integrable_norm_sub_sq [OpensMeasurableSpace E] {P : Measure E} [IsFiniteMeasure P]
    (hP : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) (a : E) :
    Integrable (fun x : E ↦ ‖x - a‖ ^ 2) P := by
  refine ((hP.const_mul 2).add (integrable_const (2 * ‖a‖ ^ 2))).mono'
    ((((continuous_id.sub continuous_const).norm).pow 2).measurable.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [norm_sub_le x a, norm_nonneg (x - a), sq_nonneg (‖x‖ - ‖a‖)]

/-- On a normed group with measurable open sets, if `P` is a finite measure with finite second
moment `Integrable (fun x ↦ ‖x‖ ^ 2) P`, then `(α.inf' hα fun a ↦ dist x a) ^ 2` is `P`-integrable
for every nonempty finite codebook `α`. -/
theorem integrable_inf'_dist_sq [OpensMeasurableSpace E] {P : Measure E} [IsFiniteMeasure P]
    (hP : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) {α : Finset E} (hα : α.Nonempty) :
    Integrable (fun x ↦ (α.inf' hα fun a ↦ dist x a) ^ 2) P := by
  have ⟨a₀, ha₀⟩ := hα
  refine (integrable_norm_sub_sq hP a₀).mono'
    (((continuous_inf'_dist hα).pow 2).measurable.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← dist_eq_norm]
  exact sq_le_sq' (by linarith [inf'_dist_nonneg hα x, dist_nonneg (x := x) (y := a₀)])
    (Finset.inf'_le (fun a ↦ dist x a) ha₀)

/-- Enlarging a nonempty codebook `α ⊆ β` in a normed group does not increase `distortionError`
under a finite measure with finite second moment. -/
theorem distortionError_anti [OpensMeasurableSpace E] {P : Measure E} [IsFiniteMeasure P]
    (hP : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) {α β : Finset E} (hα : α.Nonempty) (hαβ : α ⊆ β) :
    distortionError P β ≤ distortionError P α :=
  distortionError_anti_of_integrable hα hαβ (integrable_inf'_dist_sq hP hα)

/-- On any normed group with Borel measurable structure, a finite measure `P` satisfies
`TauCeti.HasFiniteMoment 2 P` if and only if `x ↦ ‖x‖ ^ 2` is Bochner integrable. -/
theorem hasFiniteMoment_two_iff_integrable_norm_sq [BorelSpace E] {P : Measure E}
    [IsFiniteMeasure P] :
    TauCeti.HasFiniteMoment 2 P ↔ Integrable (fun x : E ↦ ‖x‖ ^ 2) P := by
  rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : E))
    measurable_edist_right.aestronglyMeasurable, ← memLp_dist_iff_memLp_edist]
  have hdist : (fun y : E ↦ dist y 0) = fun y : E ↦ ‖y‖ := by
    ext y
    exact dist_zero_right y
  rw [hdist, memLp_two_iff_integrable_sq_norm continuous_norm.measurable.aestronglyMeasurable]
  simp_rw [Real.norm_of_nonneg (norm_nonneg _)]

/-- **Bridge between `distortionError` and semi-discrete `2`-Wasserstein quantization**: for any
finite measure `P` with finite second moment and nonempty finite codebook `α`, the squared
`2`-Wasserstein distance from `P` to `MeasureTheory.voronoiQuantizedMeasure Set.univ α P` equals
`distortionError P α`. -/
theorem distortionError_eq_wassersteinEDist_voronoiQuantizedMeasure_sq [BorelSpace E]
    {P : Measure E} [IsFiniteMeasure P] (hP : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) {α : Finset E}
    (hα : α.Nonempty) :
    (TauCeti.wassersteinEDist 2 P (MeasureTheory.voronoiQuantizedMeasure Set.univ α P)).toReal ^ 2 =
      distortionError P α := by
  have hp2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hmom : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) P :=
    hp2.symm ▸ hasFiniteMoment_two_iff_integrable_norm_sq.2 hP
  have h := MeasureTheory.wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_setIntegral_inf'
    (p := 2) (by norm_num) MeasurableSet.univ hα hmom (by simp)
  rw [hp2, Real.rpow_two, Measure.restrict_univ] at h
  simp_rw [Real.rpow_two] at h
  rw [h, distortionError_of_nonempty P hα]

end NormedBridge

end DistortionAndQuantizationError

/-! ### 3. Optimal sets of $n$-means: existence and exact cardinality -/

section OptimalNMeans

section General

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A finite codebook `α : Finset X` is an *optimal set of $n$-means* for `P` if `α` is nonempty,
has cardinality at most `n`, and minimizes `distortionError P` among all nonempty codebooks of
cardinality at most `n`. -/
def IsOptimalNMeans (n : ℕ) (P : Measure X) (α : Finset X) : Prop :=
  α.Nonempty ∧ α.card ≤ n ∧
    ∀ β : Finset X, β.Nonempty → β.card ≤ n → distortionError P α ≤ distortionError P β

/-- Definitional equation for `ProbabilityTheory.IsOptimalNMeans`. -/
theorem isOptimalNMeans_def (n : ℕ) (P : Measure X) (α : Finset X) :
    IsOptimalNMeans n P α =
      (α.Nonempty ∧ α.card ≤ n ∧
        ∀ β : Finset X, β.Nonempty → β.card ≤ n → distortionError P α ≤ distortionError P β) :=
  rfl

@[simp, grind =]
theorem isOptimalNMeans_iff {n : ℕ} {P : Measure X} {α : Finset X} :
    IsOptimalNMeans n P α ↔
      α.Nonempty ∧ α.card ≤ n ∧
        ∀ β : Finset X, β.Nonempty → β.card ≤ n → distortionError P α ≤ distortionError P β :=
  Iff.rfl

/-- Every optimal set of $n$-means is nonempty. -/
theorem IsOptimalNMeans.nonempty {n : ℕ} {P : Measure X} {α : Finset X}
    (h : IsOptimalNMeans n P α) : α.Nonempty :=
  h.1

/-- Every optimal set of $n$-means has cardinality at most `n`. -/
theorem IsOptimalNMeans.card_le {n : ℕ} {P : Measure X} {α : Finset X}
    (h : IsOptimalNMeans n P α) : α.card ≤ n :=
  h.2.1

/-- An optimal set of $n$-means achieves distortion at most that of any nonempty competitor `β`
with `β.card ≤ n`. -/
theorem IsOptimalNMeans.distortionError_le {n : ℕ} {P : Measure X} {α β : Finset X}
    (h : IsOptimalNMeans n P α) (hβ : β.Nonempty) (hcard : β.card ≤ n) :
    distortionError P α ≤ distortionError P β :=
  h.2.2 β hβ hcard

/-- Every optimal set of $n$-means attains `quantizationError n P`. -/
theorem IsOptimalNMeans.distortionError_eq_quantizationError {n : ℕ} {P : Measure X} {α : Finset X}
    (h : IsOptimalNMeans n P α) :
    distortionError P α = quantizationError n P := by
  have : Nonempty X := ⟨h.nonempty.choose⟩
  have hn : 1 ≤ n := h.nonempty.card_pos.trans_le h.card_le
  exact le_antisymm (le_quantizationError hn h.2.2)
    (quantizationError_le_distortionError h.nonempty h.card_le)

/-- A codebook `α` is an optimal set of $n$-means if and only if `α` is nonempty, `α.card ≤ n`, and
`distortionError P α = quantizationError n P`. -/
theorem isOptimalNMeans_iff_distortionError_eq_quantizationError {n : ℕ} {P : Measure X}
    {α : Finset X} :
    IsOptimalNMeans n P α ↔
      α.Nonempty ∧ α.card ≤ n ∧ distortionError P α = quantizationError n P := by
  refine ⟨fun h ↦ ⟨h.nonempty, h.card_le, h.distortionError_eq_quantizationError⟩, ?_⟩
  rintro ⟨hα, hcard, heq⟩
  exact ⟨hα, hcard, fun _ hβ hβcard ↦ heq ▸ quantizationError_le_distortionError hβ hβcard⟩

end General

section NormedExistenceAndCard

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- **Existence of optimal sets of $n$-means** (Graf--Luschgy): on any proper normed group `E`,
every probability measure `P` with finite second moment admits an optimal set of $n$-means for every
`1 ≤ n`. -/
theorem exists_isOptimalNMeans [ProperSpace E] {P : Measure E} [IsProbabilityMeasure P]
    (hP : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) {n : ℕ} (hn : 1 ≤ n) :
    ∃ α : Finset E, IsOptimalNMeans n P α := by
  obtain ⟨α, hα, hcard, hmin⟩ :=
    TauCeti.exists_forall_eLpNorm_infEDist_le (p := 2) (N := n) (by simp) (by omega) P
  have heq : ∀ {γ : Finset E} (hγ : γ.Nonempty),
      eLpNorm (fun x ↦ Metric.infEDist x (γ : Set E)) 2 P ^ (2 : ℝ) =
        ENNReal.ofReal (distortionError P γ) := by
    intro γ hγ
    have hm : AEMeasurable (fun x : E ↦ Metric.infEDist x (γ : Set E)) P :=
      (Metric.continuous_infEDist (s := (γ : Set E))).measurable.aemeasurable
    have hlp := TauCeti.eLpNorm_rpow_eq_lintegral (p := 2) (by simp) (by simp) hm
    rw [ENNReal.toReal_ofNat] at hlp
    rw [hlp, distortionError_of_nonempty P hγ,
      ofReal_integral_eq_lintegral_ofReal (integrable_inf'_dist_sq hP hγ)
        (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [infEDist_eq_ofReal_inf' hγ x,
      ENNReal.ofReal_rpow_of_nonneg (inf'_dist_nonneg hγ x) (by norm_num), Real.rpow_two]
  refine ⟨α, hα, hcard, fun β hβ hβcard ↦ ?_⟩
  have hpow : eLpNorm (fun x ↦ Metric.infEDist x (α : Set E)) 2 P ^ (2 : ℝ) ≤
      eLpNorm (fun x ↦ Metric.infEDist x (β : Set E)) 2 P ^ (2 : ℝ) :=
    ENNReal.rpow_le_rpow (hmin β hβ hβcard) (by norm_num)
  rw [heq hα, heq hβ] at hpow
  exact (ENNReal.ofReal_le_ofReal_iff (distortionError_nonneg P β)).1 hpow

omit [BorelSpace E] in
private lemma exists_mem_support_notMem_finset {P : Measure E} {α : Finset E}
    (hcard : (α.card : ENat) < P.support.encard) :
    ∃ x₀ ∈ P.support, x₀ ∉ α := by
  have hnot_sub : ¬ (P.support ⊆ (α : Set E)) := fun hsub ↦
    not_le_of_gt hcard ((Set.encard_le_encard hsub).trans_eq (Set.encard_coe_eq_coe_finsetCard α))
  obtain ⟨x₀, hx₀supp, hx₀not⟩ := Set.not_subset.1 hnot_sub
  exact ⟨x₀, hx₀supp, hx₀not⟩

/-- Whenever a nonempty finite codebook `α` has strictly fewer elements than the topological support
of a finite second-moment measure `P`, `distortionError P α` is strictly positive. -/
theorem distortionError_pos_of_lt_support_encard {P : Measure E} [IsFiniteMeasure P]
    (hP : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) {α : Finset E} (hα : α.Nonempty)
    (hcard : (α.card : ENat) < P.support.encard) :
    0 < distortionError P α := by
  obtain ⟨x₀, hx₀supp, hx₀α⟩ := exists_mem_support_notMem_finset hcard
  let d₀ : ℝ := α.inf' hα fun a ↦ dist x₀ a
  have hd₀_pos : 0 < d₀ :=
    (Finset.lt_inf'_iff hα).2 fun a ha ↦ dist_pos.2 fun heq ↦ hx₀α (heq ▸ ha)
  let r : ℝ := d₀ / 2
  have hr_pos : 0 < r := half_pos hd₀_pos
  have hB_pos : 0 < P (Metric.ball x₀ r) :=
    (Measure.mem_support_iff_forall x₀).1 hx₀supp _ (Metric.ball_mem_nhds x₀ hr_pos)
  have hB_real_pos : 0 < P.real (Metric.ball x₀ r) :=
    ENNReal.toReal_pos hB_pos.ne' (measure_ne_top P _)
  have hint := integrable_inf'_dist_sq hP hα
  have hball_lb : ∀ x ∈ Metric.ball x₀ r, r ^ 2 ≤ (α.inf' hα fun a ↦ dist x a) ^ 2 := by
    intro x hx
    have hxr : dist x x₀ < r := Metric.mem_ball.1 hx
    refine sq_le_sq' (by linarith [inf'_dist_nonneg hα x]) (Finset.le_inf' hα _ fun a ha ↦ ?_)
    have hd₀_le : d₀ ≤ dist x₀ a := Finset.inf'_le (fun b ↦ dist x₀ b) ha
    have htri : dist x₀ a ≤ dist x x₀ + dist x a := by
      simpa [dist_comm x₀ x] using dist_triangle x₀ x a
    dsimp only [r] at hxr ⊢
    linarith
  rw [distortionError_of_nonempty P hα]
  calc
    0 < P.real (Metric.ball x₀ r) * r ^ 2 := mul_pos hB_real_pos (sq_pos_of_pos hr_pos)
    _ = ∫ _ in Metric.ball x₀ r, r ^ 2 ∂P := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in Metric.ball x₀ r, (α.inf' hα fun a ↦ dist x a) ^ 2 ∂P :=
          setIntegral_mono_on integrableOn_const hint.integrableOn measurableSet_ball hball_lb
    _ ≤ ∫ x, (α.inf' hα fun a ↦ dist x a) ^ 2 ∂P :=
          setIntegral_le_integral hint (ae_of_all _ fun _ ↦ sq_nonneg _)

/-- **Exact cardinality of optimal $n$-means** (Graf--Luschgy): on any normed group `E` (without
requiring finite-dimensionality or properness), if `P` is a probability measure with finite second
moment whose topological support contains at least `n` points (`(n : ENat) ≤ P.support.encard`),
then every optimal set of $n$-means `α` has exact cardinality `α.card = n`. -/
theorem IsOptimalNMeans.card_eq {P : Measure E} [IsProbabilityMeasure P] {n : ℕ} {α : Finset E}
    (hopt : IsOptimalNMeans n P α) (hP : Integrable (fun x : E ↦ ‖x‖ ^ 2) P)
    (hsupp : (n : ENat) ≤ P.support.encard) :
    α.card = n := by
  classical
  refine le_antisymm hopt.card_le ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨x₀, hx₀supp, hx₀α⟩ :=
    exists_mem_support_notMem_finset ((ENat.natCast_lt_natCast.2 hlt).trans_le hsupp)
  let β : Finset E := insert x₀ α
  have hβ : β.Nonempty := Finset.insert_nonempty x₀ α
  have hβcard : β.card ≤ n := by rw [Finset.card_insert_of_notMem hx₀α]; omega
  let d₀ : ℝ := α.inf' hopt.nonempty fun a ↦ dist x₀ a
  have hd₀_pos : 0 < d₀ :=
    (Finset.lt_inf'_iff hopt.nonempty).2 fun a ha ↦ dist_pos.2 fun heq ↦ hx₀α (heq ▸ ha)
  let r : ℝ := d₀ / 3
  have hr_pos : 0 < r := by positivity
  have hB_pos : 0 < P (Metric.ball x₀ r) :=
    (Measure.mem_support_iff_forall x₀).1 hx₀supp _ (Metric.ball_mem_nhds x₀ hr_pos)
  have hB_real_pos : 0 < P.real (Metric.ball x₀ r) :=
    ENNReal.toReal_pos hB_pos.ne' (measure_ne_top P _)
  have hintα := integrable_inf'_dist_sq hP hopt.nonempty
  have hintβ := integrable_inf'_dist_sq hP hβ
  have hdiff_nonneg : ∀ x : E,
      0 ≤ (α.inf' hopt.nonempty fun a ↦ dist x a) ^ 2 - (β.inf' hβ fun a ↦ dist x a) ^ 2 := by
    intro x
    have hle : (β.inf' hβ fun a ↦ dist x a) ≤ α.inf' hopt.nonempty fun a ↦ dist x a :=
      Finset.le_inf' hopt.nonempty _ fun a ha ↦
        Finset.inf'_le (fun b ↦ dist x b) (Finset.mem_insert_of_mem ha)
    exact sub_nonneg.2 (sq_le_sq' (by linarith [inf'_dist_nonneg hβ x]) hle)
  have hball_gap : ∀ x ∈ Metric.ball x₀ r,
      3 * r ^ 2 ≤
        (α.inf' hopt.nonempty fun a ↦ dist x a) ^ 2 - (β.inf' hβ fun a ↦ dist x a) ^ 2 := by
    intro x hx
    have hxr : dist x x₀ < r := Metric.mem_ball.1 hx
    have hβ_ub : (β.inf' hβ fun a ↦ dist x a) ^ 2 ≤ r ^ 2 := by
      have hle : (β.inf' hβ fun a ↦ dist x a) ≤ r :=
        (Finset.inf'_le (fun a ↦ dist x a) (Finset.mem_insert_self x₀ α)).trans hxr.le
      exact sq_le_sq' (by linarith [inf'_dist_nonneg hβ x]) hle
    have hα_lb : (2 * r) ^ 2 ≤ (α.inf' hopt.nonempty fun a ↦ dist x a) ^ 2 := by
      have hle : 2 * r ≤ α.inf' hopt.nonempty fun a ↦ dist x a := by
        refine Finset.le_inf' hopt.nonempty _ fun a ha ↦ ?_
        have hd₀_le : d₀ ≤ dist x₀ a := Finset.inf'_le (fun b ↦ dist x₀ b) ha
        have htri : dist x₀ a ≤ dist x x₀ + dist x a := by
          simpa [dist_comm x₀ x] using dist_triangle x₀ x a
        dsimp only [r] at hxr ⊢
        linarith
      exact sq_le_sq' (by linarith [inf'_dist_nonneg hopt.nonempty x]) hle
    linarith
  have hstrict : 0 < distortionError P α - distortionError P β := by
    rw [distortionError_of_nonempty P hopt.nonempty, distortionError_of_nonempty P hβ,
      ← integral_sub hintα hintβ]
    calc
      0 < P.real (Metric.ball x₀ r) * (3 * r ^ 2) :=
        mul_pos hB_real_pos (by positivity)
      _ = ∫ _ in Metric.ball x₀ r, 3 * r ^ 2 ∂P := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in Metric.ball x₀ r,
            ((α.inf' hopt.nonempty fun a ↦ dist x a) ^ 2 -
              (β.inf' hβ fun a ↦ dist x a) ^ 2) ∂P :=
          setIntegral_mono_on integrableOn_const (hintα.sub hintβ).integrableOn
            measurableSet_ball hball_gap
      _ ≤ ∫ x,
            ((α.inf' hopt.nonempty fun a ↦ dist x a) ^ 2 -
              (β.inf' hβ fun a ↦ dist x a) ^ 2) ∂P :=
          setIntegral_le_integral (hintα.sub hintβ) (ae_of_all _ hdiff_nonneg)
  linarith [hopt.distortionError_le hβ hβcard]

/-- If `P` has infinite topological support, every optimal set of $n$-means has exact cardinality
`n`. -/
theorem IsOptimalNMeans.card_eq_of_infinite_support {P : Measure E} [IsProbabilityMeasure P]
    {n : ℕ} {α : Finset E} (hopt : IsOptimalNMeans n P α)
    (hP : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) (hsupp : P.support.Infinite) :
    α.card = n :=
  hopt.card_eq hP (by simp [hsupp.encard_eq])

/-- On a proper normed group, if `P` is a probability measure with finite second moment and infinite
topological support, then `0 < quantizationError n P` for every `1 ≤ n`. -/
theorem quantizationError_pos_of_infinite_support [ProperSpace E] {P : Measure E}
    [IsProbabilityMeasure P] (hP : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) (hsupp : P.support.Infinite)
    {n : ℕ} (hn : 1 ≤ n) :
    0 < quantizationError n P := by
  obtain ⟨α, hopt⟩ := exists_isOptimalNMeans hP hn
  rw [← hopt.distortionError_eq_quantizationError]
  exact distortionError_pos_of_lt_support_encard hP hopt.nonempty
    (by simp [hsupp.encard_eq])

end NormedExistenceAndCard

end OptimalNMeans

/-! ### 4. Pythagorean set-average identity and optimal $1$-mean -/

section OneMean

/-- On a separable normed group with measurable open sets, finite second moment under a finite
measure `P` implies Bochner integrability of `id : E → E`. -/
theorem integrable_id_of_integrable_norm_sq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {P : Measure E} [IsFiniteMeasure P] (hP : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) :
    Integrable (id : E → E) P := by
  refine ((hP.add (integrable_const (1 : ℝ))).div_const 2).mono' aestronglyMeasurable_id
    (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply, id_eq]
  nlinarith [sq_nonneg (‖x‖ - 1)]

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- **Setwise Pythagorean (Huygens--Steiner) identity**: on a separable real Hilbert space `E`, for
any measurable set `S` with `P S ≠ ∞`, `IntegrableOn (fun x ↦ ‖x‖ ^ 2) S P`, and any point `y : E`,
the second moment of `x - y` over `S` decomposes orthogonally around the set average
`⨍ z in S, z ∂P`. -/
theorem setIntegral_norm_sub_sq_eq_setAverage_add {P : Measure E} {S : Set E}
    (hS : MeasurableSet S) (hPS : P S ≠ ∞) (hP : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) S P)
    (y : E) :
    ∫ x in S, ‖x - y‖ ^ 2 ∂P =
      ∫ x in S, ‖x - ⨍ z in S, z ∂P‖ ^ 2 ∂P + P.real S * ‖(⨍ z in S, z ∂P) - y‖ ^ 2 := by
  have : Fact (P S < ∞) := ⟨hPS.lt_top⟩
  let μ_S : E := ⨍ z in S, z ∂P
  have hid : IntegrableOn (id : E → E) S P := integrable_id_of_integrable_norm_sq hP
  have hsub : IntegrableOn (fun x : E ↦ x - μ_S) S P := hid.sub integrableOn_const
  let L : E →L[ℝ] ℝ := innerSL ℝ (μ_S - y)
  have hcross_eq : (fun x : E ↦ 2 * ⟪x - μ_S, μ_S - y⟫_ℝ) = fun x : E ↦ 2 * L (x - μ_S) := by
    ext x
    rw [real_inner_comm]
    rfl
  have hcross_int : IntegrableOn (fun x : E ↦ 2 * ⟪x - μ_S, μ_S - y⟫_ℝ) S P := by
    rw [hcross_eq]
    exact (L.integrable_comp hsub).const_mul 2
  have hcross_zero : ∫ x in S, 2 * ⟪x - μ_S, μ_S - y⟫_ℝ ∂P = 0 := by
    rw [hcross_eq, integral_const_mul, L.integral_comp_comm hsub]
    have hzero : ∫ x in S, (x - μ_S) ∂P = 0 := setAverage_sub_setAverage hPS id
    rw [hzero, map_zero, mul_zero]
  have hsq : IntegrableOn (fun x : E ↦ ‖x - μ_S‖ ^ 2) S P := integrable_norm_sub_sq hP μ_S
  have hsq_cross : IntegrableOn (fun x : E ↦ ‖x - μ_S‖ ^ 2 + 2 * ⟪x - μ_S, μ_S - y⟫_ℝ) S P :=
    hsq.add hcross_int
  have hconst : IntegrableOn (fun _ : E ↦ ‖μ_S - y‖ ^ 2) S P := integrableOn_const
  have hexpand : ∫ x in S, ‖x - y‖ ^ 2 ∂P =
      ∫ x in S, ((‖x - μ_S‖ ^ 2 + 2 * ⟪x - μ_S, μ_S - y⟫_ℝ) + ‖μ_S - y‖ ^ 2) ∂P := by
    refine setIntegral_congr_fun hS fun x _ ↦ ?_
    have hxy : x - y = (x - μ_S) + (μ_S - y) := by abel
    rw [hxy, norm_add_sq_real]
  rw [hexpand, integral_add hsq_cross hconst, integral_add hsq hcross_int, hcross_zero,
    add_zero, setIntegral_const, smul_eq_mul]

/-- **Global Pythagorean (bias--variance) identity**: for a probability measure `P` with finite
second moment on a separable real Hilbert space `E` and any `y : E`,
`∫ x, ‖x - y‖ ^ 2 ∂P = ∫ x, ‖x - ∫ z, z ∂P‖ ^ 2 ∂P + ‖(∫ z, z ∂P) - y‖ ^ 2`. -/
theorem integral_norm_sub_sq_eq_integral_add {P : Measure E} [IsProbabilityMeasure P]
    (hP : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) (y : E) :
    ∫ x, ‖x - y‖ ^ 2 ∂P = ∫ x, ‖x - ∫ z, z ∂P‖ ^ 2 ∂P + ‖(∫ z, z ∂P) - y‖ ^ 2 := by
  have h := setIntegral_norm_sub_sq_eq_setAverage_add MeasurableSet.univ (measure_ne_top P Set.univ)
    hP.integrableOn y
  simpa [Measure.restrict_univ, average_eq_integral] using h

/-- **Uniqueness of the optimal $1$-mean**: for a probability measure `P` with finite second moment
on a separable real Hilbert space `E`, `{∫ x, x ∂P}` is the unique optimal set of $1$-means. -/
theorem isOptimalNMeans_one_iff {P : Measure E} [IsProbabilityMeasure P]
    (hP : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) {α : Finset E} :
    IsOptimalNMeans 1 P α ↔ α = {∫ x, x ∂P} := by
  let m : E := ∫ x, x ∂P
  have hsingle : ∀ y : E, distortionError P {y} = distortionError P {m} + ‖m - y‖ ^ 2 := by
    intro y
    simp only [distortionError_singleton, dist_eq_norm, m]
    exact integral_norm_sub_sq_eq_integral_add hP y
  constructor
  · intro hopt
    have hcard1 : α.card = 1 :=
      le_antisymm hopt.card_le hopt.nonempty.card_pos
    obtain ⟨y, rfl⟩ := Finset.card_eq_one.1 hcard1
    have hle := hopt.distortionError_le (Finset.singleton_nonempty m) (by simp)
    rw [hsingle y] at hle
    have hsq_le : ‖m - y‖ ^ 2 ≤ 0 := by linarith
    have hmy : m - y = 0 :=
      norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq_le (sq_nonneg _)))
    have hym : y = m := (sub_eq_zero.1 hmy).symm
    rw [hym]
  · rintro rfl
    refine ⟨Finset.singleton_nonempty m, by simp, fun β hβ hβcard ↦ ?_⟩
    have hcard1 : β.card = 1 := le_antisymm hβcard hβ.card_pos
    obtain ⟨y, rfl⟩ := Finset.card_eq_one.1 hcard1
    rw [hsingle y]
    linarith [sq_nonneg ‖m - y‖]

/-- **First quantization error equals variance**: for a probability measure `P` with finite second
moment on a separable real Hilbert space `E`, `quantizationError 1 P = ∫ x, ‖x - ∫ y, y ∂P‖ ^ 2 ∂P`.
-/
theorem quantizationError_one_eq {P : Measure E} [IsProbabilityMeasure P]
    (hP : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) :
    quantizationError 1 P = ∫ x, ‖x - ∫ y, y ∂P‖ ^ 2 ∂P := by
  have hopt : IsOptimalNMeans 1 P {∫ y, y ∂P} := (isOptimalNMeans_one_iff hP).2 rfl
  rw [← hopt.distortionError_eq_quantizationError, distortionError_singleton]
  simp_rw [dist_eq_norm]

end Hilbert

end OneMean

/-! ### 5. Quantization dimension and exponential decay -/

section QuantizationDimension

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Predicate asserting that `P` has quadratic quantization dimension `D`, i.e.
`2 * Real.log n / (-Real.log (quantizationError n P)) → D` as `n → ∞`. -/
def HasQuantizationDimension (P : Measure X) (D : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ 2 * Real.log (n : ℝ) / (-Real.log (quantizationError n P))) atTop (𝓝 D)

/-- Definitional equation for `ProbabilityTheory.HasQuantizationDimension`. -/
theorem hasQuantizationDimension_def (P : Measure X) (D : ℝ) :
    HasQuantizationDimension P D =
      Tendsto (fun n : ℕ ↦ 2 * Real.log (n : ℝ) / (-Real.log (quantizationError n P)))
        atTop (𝓝 D) :=
  rfl

@[simp, grind =]
theorem hasQuantizationDimension_iff {P : Measure X} {D : ℝ} :
    HasQuantizationDimension P D ↔
      Tendsto (fun n : ℕ ↦ 2 * Real.log (n : ℝ) / (-Real.log (quantizationError n P)))
        atTop (𝓝 D) :=
  Iff.rfl

/-- Value of the quadratic quantization dimension of `P`, defined via `limUnder atTop` of
`2 * Real.log n / (-Real.log (quantizationError n P))`. -/
noncomputable def quantizationDimension (P : Measure X) : ℝ :=
  limUnder atTop (fun n : ℕ ↦ 2 * Real.log (n : ℝ) / (-Real.log (quantizationError n P)))

/-- Definitional equation for `ProbabilityTheory.quantizationDimension`. -/
theorem quantizationDimension_def (P : Measure X) :
    quantizationDimension P =
      limUnder atTop (fun n : ℕ ↦ 2 * Real.log (n : ℝ) / (-Real.log (quantizationError n P))) :=
  rfl

/-- If `HasQuantizationDimension P D`, then `quantizationDimension P = D`. -/
theorem HasQuantizationDimension.quantizationDimension_eq {P : Measure X} {D : ℝ}
    (h : HasQuantizationDimension P D) :
    quantizationDimension P = D :=
  h.limUnder_eq

/-- Uniqueness of the quantization dimension of `P`. -/
theorem HasQuantizationDimension.unique {P : Measure X} {D₁ D₂ : ℝ}
    (h₁ : HasQuantizationDimension P D₁) (h₂ : HasQuantizationDimension P D₂) :
    D₁ = D₂ :=
  tendsto_nhds_unique h₁ h₂

/-- **Exponential decay implies zero quantization dimension**: if `0 < C`, `0 < r < 1`, and
eventually `0 < quantizationError n P ≤ C * r ^ n`, then `HasQuantizationDimension P 0`. -/
theorem hasQuantizationDimension_zero_of_eventually_exp_decay {P : Measure X} {C r : ℝ}
    (hC : 0 < C) (hr0 : 0 < r) (hr1 : r < 1)
    (hev : ∀ᶠ n : ℕ in atTop, 0 < quantizationError n P ∧ quantizationError n P ≤ C * r ^ n) :
    HasQuantizationDimension P 0 := by
  rw [hasQuantizationDimension_iff]
  let a : ℝ := -Real.log r
  have ha_pos : 0 < a := neg_pos.2 (Real.log_neg hr0 hr1)
  have hupper_lim : Tendsto (fun n : ℕ ↦ 2 * (Real.log (n : ℝ) / (a * (n : ℝ) - Real.log C)))
      atTop (𝓝 0) := by
    have hbase := (Real.tendsto_pow_log_div_mul_add_atTop a (-Real.log C) 1 ha_pos.ne').comp
      tendsto_natCast_atTop_atTop
    have hmul := hbase.const_mul (2 : ℝ)
    rw [mul_zero] at hmul
    refine hmul.congr fun n ↦ ?_
    simp only [Function.comp_apply, pow_one, sub_eq_add_neg]
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 1 (Real.log C / a))
  have hev_pos : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 0 < a * (n : ℝ) - Real.log C := by
    filter_upwards [eventually_ge_atTop N₀] with n hn
    have hgt1 : (1 : ℝ) < (n : ℝ) :=
      (le_max_left 1 (Real.log C / a)).trans_lt (hN₀.trans_le (Nat.cast_le.2 hn))
    have hgtC : Real.log C / a < (n : ℝ) :=
      (le_max_right 1 (Real.log C / a)).trans_lt (hN₀.trans_le (Nat.cast_le.2 hn))
    refine ⟨by exact_mod_cast hgt1.le, sub_pos.2 ?_⟩
    have hmul := (div_lt_iff₀ ha_pos).1 hgtC
    linarith
  have hev_bounds : ∀ᶠ n : ℕ in atTop,
      0 ≤ 2 * Real.log (n : ℝ) / (-Real.log (quantizationError n P)) ∧
        2 * Real.log (n : ℝ) / (-Real.log (quantizationError n P)) ≤
          2 * (Real.log (n : ℝ) / (a * (n : ℝ) - Real.log C)) := by
    filter_upwards [hev, hev_pos] with n ⟨hq_pos, hq_le⟩ ⟨hn1, hden_pos⟩
    have hlog_ub : Real.log (quantizationError n P) ≤ Real.log C - a * (n : ℝ) := by
      calc
        Real.log (quantizationError n P) ≤ Real.log (C * r ^ n) := Real.log_le_log hq_pos hq_le
        _ = Real.log C + (n : ℝ) * Real.log r := by
          rw [Real.log_mul hC.ne' (pow_pos hr0 n).ne', Real.log_pow]
        _ = Real.log C - a * (n : ℝ) := by dsimp only [a]; ring
    have hden_le : a * (n : ℝ) - Real.log C ≤ -Real.log (quantizationError n P) := by linarith
    have hnum_nonneg : 0 ≤ 2 * Real.log (n : ℝ) :=
      mul_nonneg zero_le_two (Real.log_nonneg (by exact_mod_cast hn1))
    refine ⟨div_nonneg hnum_nonneg (hden_pos.trans_le hden_le).le, ?_⟩
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
    (hev_bounds.mono fun _ h ↦ h.1) (hev_bounds.mono fun _ h ↦ h.2)

/-- Under eventual geometric decay `0 < quantizationError n P ≤ C * r ^ n` (`0 < C`, `0 < r < 1`),
`quantizationDimension P = 0`. -/
theorem quantizationDimension_eq_zero_of_eventually_exp_decay {P : Measure X} {C r : ℝ}
    (hC : 0 < C) (hr0 : 0 < r) (hr1 : r < 1)
    (hev : ∀ᶠ n : ℕ in atTop, 0 < quantizationError n P ∧ quantizationError n P ≤ C * r ^ n) :
    quantizationDimension P = 0 :=
  (hasQuantizationDimension_zero_of_eventually_exp_decay hC hr0 hr1 hev).quantizationDimension_eq

end QuantizationDimension

/-! ### 6. Concrete benchmarks on `ℝ` and `EuclideanSpace ℝ (Fin 2)` -/

section Benchmarks

private lemma isProbabilityMeasure_half_dirac_add {E : Type*} [MeasurableSpace E] (a b : E) :
    IsProbabilityMeasure
      ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b) := by
  refine ⟨?_⟩
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  rw [ENNReal.div_add_div_same, show (1 : ℝ≥0∞) + 1 = 2 by norm_num,
    ENNReal.div_self (by norm_num) (by simp)]

private lemma integrable_half_dirac_add {E F : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [NormedAddCommGroup F] (a b : E) (f : E → F) :
    Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b) := by
  have hc : (1 / 2 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)
  exact ((integrable_dirac (by simp)).smul_measure hc).add_measure
    ((integrable_dirac (by simp)).smul_measure hc)

private lemma integral_half_dirac_add {E F : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (a b : E) (f : E → F) :
    ∫ x, f x ∂((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b) =
      (1 / 2 : ℝ) • f a + (1 / 2 : ℝ) • f b := by
  have hc : (1 / 2 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure hc
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac b) :=
    (integrable_dirac (by simp)).smul_measure hc
  have htoReal : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, htoReal]

private lemma isOptimalNMeans_two_half_dirac_add {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E] (a b : E) :
    let P := (1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b
    IsOptimalNMeans 2 P ({a, b} : Finset E) ∧ quantizationError 2 P = 0 := by
  intro P
  have hne : ({a, b} : Finset E).Nonempty := ⟨a, by simp⟩
  have hinf_zero : ∀ x ∈ ({a, b} : Finset E), (({a, b} : Finset E).inf' hne fun c ↦ dist x c) = 0 :=
    fun x hx ↦ le_antisymm
      (by have h := Finset.inf'_le (fun c ↦ dist x c) hx; rwa [dist_self] at h)
      (inf'_dist_nonneg hne x)
  have hdist : distortionError P ({a, b} : Finset E) = 0 := by
    rw [distortionError_of_nonempty P hne,
      integral_half_dirac_add a b fun x ↦ (({a, b} : Finset E).inf' hne fun c ↦ dist x c) ^ 2,
      hinf_zero a (by simp), hinf_zero b (by simp)]
    norm_num
  have hopt : IsOptimalNMeans 2 P ({a, b} : Finset E) :=
    ⟨hne, Finset.card_le_two, fun β _ _ ↦ by rw [hdist]; exact distortionError_nonneg P β⟩
  exact ⟨hopt, hopt.distortionError_eq_quantizationError.symm.trans hdist⟩

/-- **Two-point symmetric mixture benchmark on `ℝ`**: for
`P = (1/2) • δ₀ + (1/2) • δ₂`, `{1}` is the unique optimal $1$-mean with `quantizationError 1 P = 1`
(whereas `{0}` is strictly suboptimal), and `{0, 2}` is an optimal $2$-mean achieving
`quantizationError 2 P = 0`. -/
theorem exists_twoPoint_real_quantization_witness :
    let P : Measure ℝ :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ)
    IsProbabilityMeasure P ∧
      Integrable (fun x : ℝ ↦ ‖x‖ ^ 2) P ∧
      IsOptimalNMeans 1 P ({1} : Finset ℝ) ∧
      ¬ IsOptimalNMeans 1 P ({0} : Finset ℝ) ∧
      quantizationError 1 P = 1 ∧
      IsOptimalNMeans 2 P ({0, 2} : Finset ℝ) ∧
      quantizationError 2 P = 0 := by
  intro P
  have hprob : IsProbabilityMeasure P := isProbabilityMeasure_half_dirac_add 0 2
  have hint : Integrable (fun x : ℝ ↦ ‖x‖ ^ 2) P :=
    integrable_half_dirac_add 0 2 fun x : ℝ ↦ ‖x‖ ^ 2
  have hmean : ∫ x : ℝ, x ∂P = 1 := by
    rw [show P = (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ)
      from rfl, integral_half_dirac_add 0 2 fun x : ℝ ↦ x]
    norm_num
  have hopt1 : IsOptimalNMeans 1 P ({1} : Finset ℝ) := by
    rw [isOptimalNMeans_one_iff hint, hmean]
  have hnot_opt1 : ¬ IsOptimalNMeans 1 P ({0} : Finset ℝ) := by
    rw [isOptimalNMeans_one_iff hint, hmean, Finset.singleton_inj]
    norm_num
  have hq1 : quantizationError 1 P = 1 := by
    rw [quantizationError_one_eq hint, hmean,
      show P = (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ)
        from rfl, integral_half_dirac_add 0 2 fun x : ℝ ↦ ‖x - 1‖ ^ 2]
    norm_num
  obtain ⟨hopt2, hq2⟩ := isOptimalNMeans_two_half_dirac_add (0 : ℝ) 2
  exact ⟨hprob, hint, hopt1, hnot_opt1, hq1, hopt2, hq2⟩

/-- **Continuous uniform benchmark on `[0, 2) ⊆ ℝ`**: for `MeasureTheory.uniformIcoTwo`, `{1}` is
the optimal $1$-mean with `quantizationError 1 = 1 / 3`, the two-point codebook `{1/2, 3/2}` has
`distortionError = 1 / 12`, and `0 < quantizationError 2 ≤ 1 / 12`. -/
theorem exists_uniformIcoTwo_quantization_witness :
    IsOptimalNMeans 1 MeasureTheory.uniformIcoTwo ({1} : Finset ℝ) ∧
      quantizationError 1 MeasureTheory.uniformIcoTwo = 1 / 3 ∧
      distortionError MeasureTheory.uniformIcoTwo ({1 / 2, 3 / 2} : Finset ℝ) = 1 / 12 ∧
      0 < quantizationError 2 MeasureTheory.uniformIcoTwo ∧
      quantizationError 2 MeasureTheory.uniformIcoTwo ≤ 1 / 12 := by
  obtain ⟨hprob, hmom_ofReal, _, _, _, _, hW2⟩ :=
    MeasureTheory.exists_voronoiQuantizedMeasure_real_witness
  have hp2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hmom : TauCeti.HasFiniteMoment 2 MeasureTheory.uniformIcoTwo := hp2 ▸ hmom_ofReal
  have hint : Integrable (fun x : ℝ ↦ ‖x‖ ^ 2) MeasureTheory.uniformIcoTwo :=
    hasFiniteMoment_two_iff_integrable_norm_sq.1 hmom
  have hmean : ∫ x : ℝ, x ∂MeasureTheory.uniformIcoTwo = 1 := by
    rw [MeasureTheory.uniformIcoTwo_def, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2), integral_id]
    norm_num
  have hopt1 : IsOptimalNMeans 1 MeasureTheory.uniformIcoTwo ({1} : Finset ℝ) := by
    rw [isOptimalNMeans_one_iff hint, hmean]
  have hq1 : quantizationError 1 MeasureTheory.uniformIcoTwo = 1 / 3 := by
    rw [quantizationError_one_eq hint, hmean, MeasureTheory.uniformIcoTwo_def,
      integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    simp_rw [Real.norm_eq_abs, sq_abs]
    rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ 2) (1 : ℝ), integral_pow]
    norm_num
  have hSne : ({1 / 2, 3 / 2} : Finset ℝ).Nonempty := ⟨1 / 2, by simp⟩
  have hdistS :
      distortionError MeasureTheory.uniformIcoTwo ({1 / 2, 3 / 2} : Finset ℝ) = 1 / 12 := by
    have hΩ : MeasureTheory.uniformIcoTwo (Set.Ico (0 : ℝ) 2)ᶜ = 0 := by
      rw [MeasureTheory.uniformIcoTwo_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.restrict_apply measurableSet_Ico.compl, compl_inter_self, measure_empty, mul_zero]
    have heq_meas :
        MeasureTheory.voronoiQuantizedMeasure Set.univ ({1 / 2, 3 / 2} : Finset ℝ)
            MeasureTheory.uniformIcoTwo =
          MeasureTheory.voronoiQuantizedMeasure (Set.Ico 0 2) ({1 / 2, 3 / 2} : Finset ℝ)
            MeasureTheory.uniformIcoTwo := by
      rw [MeasureTheory.voronoiQuantizedMeasure_def, MeasureTheory.voronoiQuantizedMeasure_def]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hcell : MeasureTheory.disjointVoronoiCellIn (Set.Ico (0 : ℝ) 2) {1 / 2, 3 / 2} z =
          MeasureTheory.disjointVoronoiCellIn Set.univ {1 / 2, 3 / 2} z ∩ Set.Ico 0 2 := by
        ext x; simp [MeasureTheory.mem_disjointVoronoiCellIn_iff, and_comm]
      have hae : (MeasureTheory.disjointVoronoiCellIn Set.univ ({1 / 2, 3 / 2} : Finset ℝ) z :
            Set ℝ) =ᵐ[MeasureTheory.uniformIcoTwo]
          MeasureTheory.disjointVoronoiCellIn (Set.Ico 0 2) {1 / 2, 3 / 2} z := by
        rw [hcell, ae_eq_set]
        have hsub_compl :
            MeasureTheory.disjointVoronoiCellIn Set.univ ({1 / 2, 3 / 2} : Finset ℝ) z \
                (MeasureTheory.disjointVoronoiCellIn Set.univ {1 / 2, 3 / 2} z ∩ Set.Ico 0 2) ⊆
              (Set.Ico (0 : ℝ) 2)ᶜ := fun _ hx hB ↦ hx.2 ⟨hx.1, hB⟩
        exact ⟨measure_mono_null hsub_compl hΩ,
          measure_mono_null (sdiff_eq_empty.2 inter_subset_left).subset measure_empty⟩
      rw [measure_congr hae]
    rw [← distortionError_eq_wassersteinEDist_voronoiQuantizedMeasure_sq hint hSne, heq_meas]
    rwa [hp2, Real.rpow_two] at hW2
  have hsupp_inf : MeasureTheory.uniformIcoTwo.support.Infinite := by
    have hsub : Set.Ioo (0 : ℝ) 2 ⊆ MeasureTheory.uniformIcoTwo.support := by
      intro x hx
      rw [Measure.mem_support_iff_forall]
      intro U hU
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
      let a := max (0 : ℝ) (x - ε / 2)
      let b := min (2 : ℝ) (x + ε / 2)
      have hab : a < b := by
        simp only [a, b, lt_min_iff, max_lt_iff]
        exact ⟨⟨by norm_num, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
      have hIoo_sub : Set.Ioo a b ⊆ U ∩ Set.Ico 0 2 := fun y hy ↦
        ⟨hball (Metric.mem_ball.2 (by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [(le_max_right (0 : ℝ) (x - ε / 2)).trans_lt hy.1],
            by linarith [hy.2.trans_le (min_le_right (2 : ℝ) (x + ε / 2))]⟩)),
          ⟨(le_max_left _ _).trans hy.1.le, hy.2.trans_le (min_le_left _ _)⟩⟩
      have hpos_Ioo : 0 < volume.restrict (Set.Ico (0 : ℝ) 2) (Set.Ioo a b) := by
        rw [Measure.restrict_apply measurableSet_Ioo,
          Set.inter_eq_left.2 (fun y hy ↦ (hIoo_sub hy).2), Real.volume_Ioo]
        exact ENNReal.ofReal_pos.2 (sub_pos.2 hab)
      rw [MeasureTheory.uniformIcoTwo_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact ENNReal.mul_pos (by simp)
        ((hpos_Ioo.trans_le (measure_mono fun y hy ↦ (hIoo_sub hy).1)).ne')
    exact (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 2)).mono hsub
  have hq2_pos : 0 < quantizationError 2 MeasureTheory.uniformIcoTwo :=
    quantizationError_pos_of_infinite_support hint hsupp_inf (by omega)
  have hq2_le : quantizationError 2 MeasureTheory.uniformIcoTwo ≤ 1 / 12 := by
    rw [← hdistS]; exact quantizationError_le_distortionError hSne Finset.card_le_two
  exact ⟨hopt1, hq1, hdistS, hq2_pos, hq2_le⟩

/-- **Two-dimensional Euclidean benchmark on `EuclideanSpace ℝ (Fin 2)`**: for the symmetric
antipodal mixture `P = (1/2) • δ_{e₀} + (1/2) • δ_{-e₀}`, `{0}` is the unique optimal $1$-mean with
`quantizationError 1 P = 1`, shifting along the orthogonal axis `e₁` gives
`distortionError P {e₁} = 2` (verifying the Hilbert Pythagorean identity), and `{e₀, -e₀}` is an
optimal $2$-mean with `quantizationError 2 P = 0`. -/
theorem exists_euclidean_finTwo_quantization_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let P : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac e₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac (-e₀)
    IsProbabilityMeasure P ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) P ∧
      IsOptimalNMeans 1 P ({0} : Finset (EuclideanSpace ℝ (Fin 2))) ∧
      quantizationError 1 P = 1 ∧
      distortionError P ({e₁} : Finset (EuclideanSpace ℝ (Fin 2))) = 2 ∧
      IsOptimalNMeans 2 P ({e₀, -e₀} : Finset (EuclideanSpace ℝ (Fin 2))) ∧
      quantizationError 2 P = 0 := by
  classical
  intro e₀ e₁ P
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have hprob : IsProbabilityMeasure P := isProbabilityMeasure_half_dirac_add e₀ (-e₀)
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) P :=
    integrable_half_dirac_add e₀ (-e₀) fun x ↦ ‖x‖ ^ 2
  have hmean : ∫ x : EuclideanSpace ℝ (Fin 2), x ∂P = 0 := by
    rw [show P = (1 / 2 : ℝ≥0∞) • Measure.dirac e₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac (-e₀)
      from rfl, integral_half_dirac_add e₀ (-e₀) fun x ↦ x, smul_neg, add_neg_cancel]
  have hopt1 : IsOptimalNMeans 1 P ({0} : Finset (EuclideanSpace ℝ (Fin 2))) := by
    rw [isOptimalNMeans_one_iff hint, hmean]
  have hq1 : quantizationError 1 P = 1 := by
    rw [quantizationError_one_eq hint, hmean]
    simp only [sub_zero]
    rw [show P = (1 / 2 : ℝ≥0∞) • Measure.dirac e₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac (-e₀)
      from rfl, integral_half_dirac_add e₀ (-e₀) fun x ↦ ‖x‖ ^ 2, norm_neg, he₀_norm]
    norm_num
  have hdist_e1 : distortionError P ({e₁} : Finset (EuclideanSpace ℝ (Fin 2))) = 2 := by
    rw [distortionError_singleton]
    simp_rw [dist_eq_norm]
    rw [integral_norm_sub_sq_eq_integral_add hint e₁, hmean]
    have hq1' : ∫ x : EuclideanSpace ℝ (Fin 2), ‖x - 0‖ ^ 2 ∂P = 1 := by
      simpa [quantizationError_one_eq hint, hmean] using hq1
    rw [hq1', zero_sub, norm_neg, he₁_norm]
    norm_num
  obtain ⟨hopt2, hq2⟩ := isOptimalNMeans_two_half_dirac_add e₀ (-e₀)
  exact ⟨hprob, hint, hopt1, hq1, hdist_e1, hopt2, hq2⟩

end Benchmarks

end ProbabilityTheory

module

public import PaperLib.Probability.Quantization.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Centroidal Voronoi Properties of Optimal Sets of Means

This module establishes the Graf--Luschgy centroidal Voronoi tessellation properties for optimal
sets of $n$-means on separable real Hilbert spaces (without finite-dimensionality or properness
restrictions), together with open Voronoi cell geometry and sharpness counterexamples:

1. **Open Voronoi cells and half-space boundary geometry**: on any pseudometric space `X`,
   `ProbabilityTheory.openVoronoiRegion` defines the strict Voronoi cell
   `{x : X | ∀ b ∈ α, b ≠ a → dist x a < dist x b}`. On any real inner product space `E`, we
   prove `interior (voronoiRegion α a) = openVoronoiRegion α a`, identify the topological
   boundary `frontier (voronoiRegion α a)` with `voronoiRegion α a \ openVoronoiRegion α a`,
   contain it in the union of pairwise bisectors `{x : E | dist x a = dist x b}`, and equate it
   with `⋃ (b ∈ α) (_ : b ≠ a), voronoiRegion α a ∩ voronoiRegion α b` when `a ∈ α`.
2. **Centroidal Voronoi properties of optimal sets of $n$-means**: on any Borel normed group `E`,
   if `P` is a probability measure with finite second moment and `(n : ENat) ≤ P.support.encard`,
   every cell of an optimal set of $n$-means `α` carries strictly positive `P`-mass
   (`ProbabilityTheory.IsOptimalNMeans.measure_voronoiRegion_pos` and
   `ProbabilityTheory.IsOptimalNMeans.measure_openVoronoiRegion_pos`). On any separable real
   Hilbert space `E`, comparing two measurable Voronoi tie-breaking partitions yields:
   - conditional-expectation stationarity (`a = ⨍ x in voronoiRegion α a, x ∂P` whenever
     `0 < P (voronoiRegion α a)`, and unconditionally when `(n : ENat) ≤ P.support.encard`),
   - `P`-null pairwise Voronoi overlaps `P (voronoiRegion α a ∩ voronoiRegion α b) = 0` (`a ≠ b`),
   - `P`-null Voronoi boundaries `P (frontier (voronoiRegion α a)) = 0`,
   - additive cellwise distortion decomposition
     `distortionError P α = ∑ a ∈ α, ∫ x in voronoiRegion α a, ‖x - a‖ ^ 2 ∂P`, and
   - closed convex hull localization `a ∈ closure (convexHull ℝ P.support)`.
3. **Positive benchmark and sharpness counterexamples on `ℝ`**: we verify all centroidal Voronoi
   properties on `(1 / 2) δ₀ + (1 / 2) δ₂` with `α = {0, 2}`, show that omitting
   `(n : ENat) ≤ P.support.encard` allows zero-mass cells and centroid failure via `n = 3`,
   `α = {0, 2, 5}` on `(1 / 2) δ₀ + (1 / 2) δ₂`, and show that omitting optimality allows positive
   boundary mass, failed centroid stationarity, and failed additive distortion decomposition via
   `α = {-1, 1}` on `(1 / 3) (δ_{-1} + δ₀ + δ₁)`.

## Main declarations

- `ProbabilityTheory.openVoronoiRegion`, `ProbabilityTheory.openVoronoiRegion_def`,
  `ProbabilityTheory.mem_openVoronoiRegion_iff`, `ProbabilityTheory.openVoronoiRegion_singleton`,
  `ProbabilityTheory.openVoronoiRegion_subset_voronoiRegion`,
  `ProbabilityTheory.isOpen_openVoronoiRegion`,
  `ProbabilityTheory.openVoronoiRegion_subset_interior_voronoiRegion`,
  `ProbabilityTheory.openVoronoiRegion_eq_sdiff_biUnion`,
  `ProbabilityTheory.measurableSet_openVoronoiRegion`,
  `ProbabilityTheory.interior_voronoiRegion_eq_openVoronoiRegion`,
  `ProbabilityTheory.frontier_voronoiRegion_eq_diff_open`,
  `ProbabilityTheory.frontier_voronoiRegion_subset_bisectors`,
  `ProbabilityTheory.frontier_voronoiRegion_eq_biUnion_inter`.
- `ProbabilityTheory.IsOptimalNMeans.measure_openVoronoiRegion_pos`,
  `ProbabilityTheory.IsOptimalNMeans.measure_voronoiRegion_pos`,
  `ProbabilityTheory.IsOptimalNMeans.eq_setAverage_voronoiRegion_of_pos`,
  `ProbabilityTheory.IsOptimalNMeans.eq_setAverage_voronoiRegion`,
  `ProbabilityTheory.IsOptimalNMeans.measure_voronoiRegion_inter_eq_zero`,
  `ProbabilityTheory.IsOptimalNMeans.measure_frontier_voronoiRegion_eq_zero`,
  `ProbabilityTheory.IsOptimalNMeans.openVoronoiRegion_ae_eq_voronoiRegion`,
  `ProbabilityTheory.IsOptimalNMeans.eq_setAverage_openVoronoiRegion_of_pos`,
  `ProbabilityTheory.IsOptimalNMeans.eq_setAverage_openVoronoiRegion`,
  `ProbabilityTheory.IsOptimalNMeans.distortionError_eq_sum_voronoiRegion`,
  `ProbabilityTheory.IsOptimalNMeans.mem_closedConvexHull_support`,
  `ProbabilityTheory.IsOptimalNMeans.centroidalVoronoi_properties`.
- `ProbabilityTheory.exists_twoPoint_cvt_positive_witness`,
  `ProbabilityTheory.exists_cvt_support_card_sharpness_witness`,
  `ProbabilityTheory.exists_cvt_nonoptimal_sharpness_witness`.

## References

* Juan Gomez, Haily Martinez, Mrinal K. Roychowdhury, Alexis Salazar, Daniel J. Vallez,
  *Quantization for a set of discrete distributions on the set of natural numbers*,
  arXiv:2305.02372 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Open Voronoi cells and boundary geometry -/

section OpenVoronoi

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Strict (open) Voronoi region of a point `a` relative to a finite codebook `α`: the set of
points strictly closer to `a` than to every other point `b ∈ α`. -/
def openVoronoiRegion (α : Finset X) (a : X) : Set X :=
  {x | ∀ b ∈ α, b ≠ a → dist x a < dist x b}

/-- Definitional equation for `ProbabilityTheory.openVoronoiRegion`. -/
theorem openVoronoiRegion_def (α : Finset X) (a : X) :
    openVoronoiRegion α a = {x | ∀ b ∈ α, b ≠ a → dist x a < dist x b} :=
  rfl

@[simp, grind =]
theorem mem_openVoronoiRegion_iff {α : Finset X} {a x : X} :
    x ∈ openVoronoiRegion α a ↔ ∀ b ∈ α, b ≠ a → dist x a < dist x b :=
  Iff.rfl

@[simp, grind =]
theorem openVoronoiRegion_singleton (a : X) : openVoronoiRegion ({a} : Finset X) a = Set.univ := by
  ext x
  simp

/-- Every open Voronoi region is contained in the corresponding closed Voronoi region. -/
theorem openVoronoiRegion_subset_voronoiRegion (α : Finset X) (a : X) :
    openVoronoiRegion α a ⊆ voronoiRegion α a := by
  intro x hx
  rw [mem_voronoiRegion_iff]
  intro b hb
  by_cases hba : b = a
  · rw [hba]
  · exact (hx b hb hba).le

/-- Every open Voronoi region `openVoronoiRegion α a` is open in `X`. -/
theorem isOpen_openVoronoiRegion (α : Finset X) (a : X) : IsOpen (openVoronoiRegion α a) := by
  classical
  have heq : openVoronoiRegion α a = ⋂ b ∈ α.erase a, {x : X | dist x a < dist x b} := by
    ext x
    simp only [mem_openVoronoiRegion_iff, mem_iInter, Finset.mem_erase, mem_ofPred_eq]
    exact ⟨fun h b ⟨hne, hb⟩ ↦ h b hb hne, fun h b hb hne ↦ h b ⟨hne, hb⟩⟩
  rw [heq]
  exact isOpen_biInter_finset fun b _ ↦
    isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)

/-- Every open Voronoi region is contained in the topological interior of the closed Voronoi
region. -/
theorem openVoronoiRegion_subset_interior_voronoiRegion (α : Finset X) (a : X) :
    openVoronoiRegion α a ⊆ interior (voronoiRegion α a) :=
  interior_maximal (openVoronoiRegion_subset_voronoiRegion α a) (isOpen_openVoronoiRegion α a)

/-- For `a ∈ α`, `openVoronoiRegion α a` is the complement in `voronoiRegion α a` of all other
closed Voronoi regions `voronoiRegion α b` (`b ∈ α`, `b ≠ a`). -/
theorem openVoronoiRegion_eq_sdiff_biUnion {α : Finset X} {a : X} (ha : a ∈ α) :
    openVoronoiRegion α a =
      voronoiRegion α a \ ⋃ (b ∈ α) (_ : b ≠ a), voronoiRegion α b := by
  ext x
  simp only [mem_openVoronoiRegion_iff, Set.mem_sdiff, mem_voronoiRegion_iff, mem_iUnion,
    not_exists, not_forall, not_le]
  constructor
  · intro hx
    refine ⟨fun b hb ↦ ?_, fun b hb hba ↦ ⟨a, ha, hx b hb hba⟩⟩
    by_cases heq : b = a
    · rw [heq]
    · exact (hx b hb heq).le
  · rintro ⟨hxle, hnot⟩ b hb hba
    obtain ⟨c, hc, hlt⟩ := hnot b hb hba
    exact (hxle c hc).trans_lt hlt

/-- On a pseudometric space with measurable open sets, `openVoronoiRegion α a` is measurable. -/
theorem measurableSet_openVoronoiRegion [MeasurableSpace X] [OpensMeasurableSpace X]
    (α : Finset X) (a : X) : MeasurableSet (openVoronoiRegion α a) :=
  (isOpen_openVoronoiRegion α a).measurableSet

end PseudoMetric

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In any real inner product space `E`, the topological interior of `voronoiRegion α a` equals
`openVoronoiRegion α a`. -/
theorem interior_voronoiRegion_eq_openVoronoiRegion (α : Finset E) (a : E) :
    interior (voronoiRegion α a) = openVoronoiRegion α a := by
  refine subset_antisymm ?_ (openVoronoiRegion_subset_interior_voronoiRegion α a)
  intro x hx
  rw [mem_openVoronoiRegion_iff]
  intro b hb hba
  have hxV : x ∈ voronoiRegion α a := interior_subset hx
  have hle : dist x a ≤ dist x b := (mem_voronoiRegion_iff.1 hxV) b hb
  refine lt_of_le_of_ne hle ?_
  intro heq
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  have hba_pos : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hba)
  let t : ℝ := r / (2 * ‖b - a‖)
  have ht_pos : 0 < t := by positivity
  let xt : E := x + t • (b - a)
  have hxt_ball : xt ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, show xt - x = t • (b - a) by simp [xt],
      norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hmul : t * ‖b - a‖ = r / 2 := by
      dsimp only [t]
      field_simp [hba_pos.ne']
    rw [hmul]
    exact half_lt_self hr_pos
  have hxt_le : dist xt a ≤ dist xt b := (mem_voronoiRegion_iff.1 (hr_sub hxt_ball)) b hb
  have hsq_le : ‖xt - a‖ ^ 2 ≤ ‖xt - b‖ ^ 2 := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact sq_le_sq' (by linarith [dist_nonneg (x := xt) (y := a), dist_nonneg (x := xt) (y := b)])
      hxt_le
  have hsq_eq : ‖x - a‖ ^ 2 = ‖x - b‖ ^ 2 := by
    rw [← dist_eq_norm, ← dist_eq_norm, heq]
  have hinner : 2 * ⟪x - a, b - a⟫_ℝ = ‖b - a‖ ^ 2 := by
    have hexp : ‖x - b‖ ^ 2 = ‖x - a‖ ^ 2 - 2 * ⟪x - a, b - a⟫_ℝ + ‖b - a‖ ^ 2 := by
      rw [show x - b = (x - a) - (b - a) by abel, norm_sub_sq_real]
    linarith
  have hdiff : ‖xt - b‖ ^ 2 - ‖xt - a‖ ^ 2 = -(2 * t * ‖b - a‖ ^ 2) := by
    have ha_exp : ‖xt - a‖ ^ 2 =
        ‖x - a‖ ^ 2 + 2 * t * ⟪x - a, b - a⟫_ℝ + t ^ 2 * ‖b - a‖ ^ 2 := by
      rw [show xt - a = (x - a) + t • (b - a) by dsimp only [xt]; abel, norm_add_sq_real,
        real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
      ring
    have hb_exp : ‖xt - b‖ ^ 2 =
        ‖x - a‖ ^ 2 + 2 * (t - 1) * ⟪x - a, b - a⟫_ℝ + (t - 1) ^ 2 * ‖b - a‖ ^ 2 := by
      rw [show xt - b = (x - a) + (t - 1) • (b - a) by
          dsimp only [xt]; rw [sub_smul, one_smul]; abel,
        norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [ha_exp, hb_exp]
    linarith
  have hneg : ‖xt - b‖ ^ 2 - ‖xt - a‖ ^ 2 < 0 := by
    rw [hdiff]
    have hpos : 0 < 2 * t * ‖b - a‖ ^ 2 :=
      mul_pos (mul_pos zero_lt_two ht_pos) (sq_pos_of_pos hba_pos)
    linarith
  linarith

/-- In a real inner product space, the topological boundary of `voronoiRegion α a` is
`voronoiRegion α a \ openVoronoiRegion α a`. -/
theorem frontier_voronoiRegion_eq_diff_open (α : Finset E) (a : E) :
    frontier (voronoiRegion α a) = voronoiRegion α a \ openVoronoiRegion α a := by
  rw [(isClosed_voronoiRegion α a).frontier_eq, interior_voronoiRegion_eq_openVoronoiRegion]

/-- In a real inner product space, the topological boundary `frontier (voronoiRegion α a)` is
contained in the union of equidistant bisectors `{x : E | dist x a = dist x b}` over
`b ∈ α` with `b ≠ a`. -/
theorem frontier_voronoiRegion_subset_bisectors (α : Finset E) (a : E) :
    frontier (voronoiRegion α a) ⊆ ⋃ (b ∈ α) (_ : b ≠ a), {x : E | dist x a = dist x b} := by
  intro x hx
  rw [frontier_voronoiRegion_eq_diff_open, Set.mem_sdiff, mem_openVoronoiRegion_iff] at hx
  push Not at hx
  obtain ⟨hxV, b, hb, hba, hle⟩ := hx
  exact mem_iUnion₂.2 ⟨b, hb, mem_iUnion.2 ⟨hba,
    le_antisymm ((mem_voronoiRegion_iff.1 hxV) b hb) hle⟩⟩

/-- In a real inner product space, when `a ∈ α`, the topological boundary
`frontier (voronoiRegion α a)` equals the union of pairwise overlaps
`voronoiRegion α a ∩ voronoiRegion α b` over `b ∈ α` with `b ≠ a`. -/
theorem frontier_voronoiRegion_eq_biUnion_inter {α : Finset E} {a : E} (ha : a ∈ α) :
    frontier (voronoiRegion α a) =
      ⋃ (b ∈ α) (_ : b ≠ a), voronoiRegion α a ∩ voronoiRegion α b := by
  ext x
  rw [frontier_voronoiRegion_eq_diff_open, Set.mem_sdiff]
  simp only [mem_iUnion, exists_prop, mem_inter_iff]
  constructor
  · rintro ⟨hxV, hxnot⟩
    rw [mem_openVoronoiRegion_iff] at hxnot
    push Not at hxnot
    obtain ⟨b, hb, hba, hle⟩ := hxnot
    refine ⟨b, hb, hba, hxV, mem_voronoiRegion_iff.2 fun c hc ↦ ?_⟩
    exact hle.trans ((mem_voronoiRegion_iff.1 hxV) c hc)
  · rintro ⟨b, hb, hba, hxVa, hxVb⟩
    refine ⟨hxVa, fun hxopen ↦ ?_⟩
    exact not_lt_of_ge ((mem_voronoiRegion_iff.1 hxVb) a ha) (hxopen b hb hba)

end InnerProduct

end OpenVoronoi

/-! ### 2. Centroidal Voronoi properties of optimal sets of means -/

section CentroidalVoronoi

private lemma integrable_norm_sub_sq {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {P : Measure E} [IsFiniteMeasure P]
    (hP : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) (a : E) :
    Integrable (fun x : E ↦ ‖x - a‖ ^ 2) P := by
  refine ((hP.const_mul 2).add (integrable_const (2 * ‖a‖ ^ 2))).mono'
    ((((continuous_id.sub continuous_const).norm).pow 2).measurable.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [norm_sub_le x a, norm_nonneg (x - a), sq_nonneg (‖x‖ - ‖a‖)]

private lemma measure_pos_of_openVoronoiRegion_subset {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure E} [IsProbabilityMeasure P]
    {n : ℕ} {α : Finset E} (hopt : IsOptimalNMeans n P α)
    (hP : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) (hsupp : (n : ENat) ≤ P.support.encard)
    {a : E} (ha : a ∈ α) {S : Set E} (hsub : openVoronoiRegion α a ⊆ S) :
    0 < P S := by
  classical
  have hcard : α.card = n := hopt.card_eq hP hsupp
  rcases Nat.eq_or_lt_of_le hopt.nonempty.card_pos with h1 | hgt1
  · obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.1 h1.symm
    have haeq : a = a₀ := by simpa [ha₀] using ha
    have hSuniv : S = Set.univ := by
      refine Set.eq_univ_iff_forall.2 fun x ↦ hsub ?_
      rw [ha₀, haeq, openVoronoiRegion_singleton]
      exact trivial
    rw [hSuniv, measure_univ]
    exact zero_lt_one
  · by_contra hle
    push Not at hle
    have hPS0 : P S = 0 := le_antisymm hle zero_le
    let β : Finset E := α.erase a
    have hβ_card : β.card = α.card - 1 := Finset.card_erase_of_mem ha
    have hβ : β.Nonempty := Finset.card_pos.1 (by omega)
    have hβ_lt : β.card < n := by omega
    have hae_not : ∀ᵐ x ∂P, x ∉ S := ae_iff.2 (by simpa using hPS0)
    have hae : ∀ᵐ x ∂P,
        (β.inf' hβ fun b ↦ dist x b) ^ 2 = (α.inf' hopt.nonempty fun b ↦ dist x b) ^ 2 := by
      filter_upwards [hae_not] with x hxnot
      have hnot_open : x ∉ openVoronoiRegion α a := fun hxopen ↦ hxnot (hsub hxopen)
      rw [mem_openVoronoiRegion_iff] at hnot_open
      push Not at hnot_open
      obtain ⟨b₀, hb₀, hb₀ne, hle_a⟩ := hnot_open
      have hb₀β : b₀ ∈ β := Finset.mem_erase.2 ⟨hb₀ne, hb₀⟩
      have hle1 : (β.inf' hβ fun b ↦ dist x b) ≤ α.inf' hopt.nonempty fun b ↦ dist x b := by
        refine Finset.le_inf' hopt.nonempty _ fun c hc ↦ ?_
        by_cases hca : c = a
        · rw [hca]
          exact (Finset.inf'_le (fun b ↦ dist x b) hb₀β).trans hle_a
        · exact Finset.inf'_le (fun b ↦ dist x b) (Finset.mem_erase.2 ⟨hca, hc⟩)
      have hle2 : (α.inf' hopt.nonempty fun b ↦ dist x b) ≤ β.inf' hβ fun b ↦ dist x b :=
        Finset.le_inf' hβ _ fun c hc ↦
          Finset.inf'_le (fun b ↦ dist x b) (Finset.mem_of_mem_erase hc)
      rw [le_antisymm hle1 hle2]
    have hdist_eq : distortionError P β = distortionError P α := by
      rw [distortionError_of_nonempty P hβ, distortionError_of_nonempty P hopt.nonempty]
      exact integral_congr_ae hae
    have hβ_opt : IsOptimalNMeans n P β :=
      ⟨hβ, hβ_lt.le, fun γ hγ hγcard ↦ by
        rw [hdist_eq]
        exact hopt.distortionError_le hγ hγcard⟩
    exact hβ_lt.ne (hβ_opt.card_eq hP hsupp)

section NormedPositivity

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- **Strict positivity of open Voronoi cell mass**: for any optimal set of $n$-means `α` of a
probability measure `P` with finite second moment and `(n : ENat) ≤ P.support.encard`, every
open Voronoi cell `openVoronoiRegion α a` (`a ∈ α`) has strictly positive `P`-measure. -/
theorem IsOptimalNMeans.measure_openVoronoiRegion_pos {P : Measure E} [IsProbabilityMeasure P]
    {n : ℕ} {α : Finset E} (hopt : IsOptimalNMeans n P α)
    (hP : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) (hsupp : (n : ENat) ≤ P.support.encard)
    {a : E} (ha : a ∈ α) :
    0 < P (openVoronoiRegion α a) :=
  measure_pos_of_openVoronoiRegion_subset hopt hP hsupp ha Subset.rfl

/-- **Strict positivity of closed Voronoi cell mass**: for any optimal set of $n$-means `α` of a
probability measure `P` with finite second moment and `(n : ENat) ≤ P.support.encard`, every
closed Voronoi cell `voronoiRegion α a` (`a ∈ α`) has strictly positive `P`-measure. -/
theorem IsOptimalNMeans.measure_voronoiRegion_pos {P : Measure E} [IsProbabilityMeasure P]
    {n : ℕ} {α : Finset E} (hopt : IsOptimalNMeans n P α)
    (hP : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) (hsupp : (n : ENat) ≤ P.support.encard)
    {a : E} (ha : a ∈ α) :
    0 < P (voronoiRegion α a) :=
  measure_pos_of_openVoronoiRegion_subset hopt hP hsupp ha
    (openVoronoiRegion_subset_voronoiRegion α a)

end NormedPositivity

section InclusivePartition

variable {E : Type*} [PseudoMetricSpace E] [DecidableEq E]

private noncomputable def inclusiveVoronoiPartition (α : Finset E) (a c : E) : Set E :=
  if c = a then voronoiRegion α a
  else MeasureTheory.disjointVoronoiCellIn (voronoiRegion α a)ᶜ (α.erase a) c

private lemma inclusiveVoronoiPartition_self (α : Finset E) (a : E) :
    inclusiveVoronoiPartition α a a = voronoiRegion α a := by
  simp [inclusiveVoronoiPartition]

private lemma measurableSet_inclusiveVoronoiPartition [MeasurableSpace E] [OpensMeasurableSpace E]
    (α : Finset E) (a c : E) : MeasurableSet (inclusiveVoronoiPartition α a c) := by
  by_cases hca : c = a
  · simp only [inclusiveVoronoiPartition, hca, ↓reduceIte]
    exact measurableSet_voronoiRegion α a
  · simp only [inclusiveVoronoiPartition, hca, ↓reduceIte]
    exact MeasureTheory.measurableSet_disjointVoronoiCellIn
      (measurableSet_voronoiRegion α a).compl (α.erase a) c

private lemma pairwiseDisjoint_inclusiveVoronoiPartition (α : Finset E) (a : E) :
    (α : Set E).PairwiseDisjoint (inclusiveVoronoiPartition α a) := by
  intro c₁ hc₁ c₂ hc₂ hne
  dsimp only [Function.onFun, inclusiveVoronoiPartition]
  split_ifs with hc₁a hc₂a hc₂a'
  · exact absurd (hc₁a.trans hc₂a.symm) hne
  · exact disjoint_compl_right.mono_right
      (MeasureTheory.disjointVoronoiCellIn_subset_ambient _ _ _)
  · exact disjoint_compl_left.mono_left
      (MeasureTheory.disjointVoronoiCellIn_subset_ambient _ _ _)
  · exact MeasureTheory.pairwiseDisjoint_disjointVoronoiCellIn (voronoiRegion α a)ᶜ (α.erase a)
      (Finset.mem_erase.2 ⟨hc₁a, hc₁⟩) (Finset.mem_erase.2 ⟨hc₂a', hc₂⟩) hne

private lemma biUnion_inclusiveVoronoiPartition {α : Finset E} {a : E} (ha : a ∈ α) :
    (⋃ c ∈ α, inclusiveVoronoiPartition α a c) = Set.univ := by
  refine Set.eq_univ_iff_forall.2 fun x ↦ ?_
  by_cases hx : x ∈ voronoiRegion α a
  · exact mem_iUnion₂.2 ⟨a, ha, by simpa [inclusiveVoronoiPartition] using hx⟩
  · have hnot : ∃ c ∈ α, dist x c < dist x a := by
      have hx' := hx
      rw [mem_voronoiRegion_iff] at hx'
      push Not at hx'
      exact hx'
    obtain ⟨c₀, hc₀, hlt⟩ := hnot
    have hc₀ne : c₀ ≠ a := fun h ↦ by subst h; exact lt_irrefl _ hlt
    have herase : (α.erase a).Nonempty := ⟨c₀, Finset.mem_erase.2 ⟨hc₀ne, hc₀⟩⟩
    have hxU : x ∈ ⋃ c ∈ α.erase a,
        MeasureTheory.disjointVoronoiCellIn (voronoiRegion α a)ᶜ (α.erase a) c := by
      rw [MeasureTheory.biUnion_disjointVoronoiCellIn (voronoiRegion α a)ᶜ herase]
      exact hx
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hxU
    exact mem_iUnion₂.2 ⟨c, Finset.mem_of_mem_erase hc, by
      simpa [inclusiveVoronoiPartition, Finset.ne_of_mem_erase hc] using hxc⟩

private lemma inclusiveVoronoiPartition_subset {α : Finset E} {a c : E} :
    inclusiveVoronoiPartition α a c ⊆ voronoiRegion α c := by
  by_cases hca : c = a
  · simp [inclusiveVoronoiPartition, hca]
  · intro x hx
    simp only [inclusiveVoronoiPartition, hca, ↓reduceIte,
      MeasureTheory.mem_disjointVoronoiCellIn_iff, mem_compl_iff, mem_voronoiRegion_iff] at hx
    rcases hx with ⟨hxnot, hmin, _⟩
    push Not at hxnot
    obtain ⟨d, hd, hlt⟩ := hxnot
    have hda : d ≠ a := fun h ↦ by subst h; exact lt_irrefl _ hlt
    have hcd : dist x c ≤ dist x d := hmin d (Finset.mem_erase.2 ⟨hda, hd⟩)
    refine mem_voronoiRegion_iff.2 fun w hw ↦ ?_
    by_cases hwa : w = a
    · rw [hwa]
      exact (hcd.trans_lt hlt).le
    · exact hmin w (Finset.mem_erase.2 ⟨hwa, hw⟩)

end InclusivePartition

section HilbertCVT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] in
private lemma setIntegral_sq_le_of_voronoiPartition {P : Measure E} [IsProbabilityMeasure P]
    {n : ℕ} {α : Finset E} (hopt : IsOptimalNMeans n P α)
    (hP : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) {a : E} (ha : a ∈ α)
    {C : E → Set E} (hC_meas : ∀ c ∈ α, MeasurableSet (C c))
    (hC_disj : (α : Set E).PairwiseDisjoint C) (hC_cover : (⋃ c ∈ α, C c) = Set.univ)
    (hC_sub : ∀ c ∈ α, C c ⊆ voronoiRegion α c) (y : E) :
    ∫ x in C a, ‖x - a‖ ^ 2 ∂P ≤ ∫ x in C a, ‖x - y‖ ^ 2 ∂P := by
  classical
  let α' : Finset E := insert y (α.erase a)
  have hα' : α'.Nonempty := Finset.insert_nonempty y _
  have hα'_card : α'.card ≤ n := by
    have hcard_erase : (α.erase a).card = α.card - 1 := Finset.card_erase_of_mem ha
    have hpos : 1 ≤ α.card := Finset.card_pos.2 ⟨a, ha⟩
    have hle : α.card ≤ n := hopt.card_le
    exact (Finset.card_insert_le y _).trans (by omega)
  have hle_dist : distortionError P α ≤ distortionError P α' :=
    hopt.distortionError_le hα' hα'_card
  have hintα := integrable_inf'_dist_sq hP hopt.nonempty
  have hintα' := integrable_inf'_dist_sq hP hα'
  have hpartα : distortionError P α = ∑ c ∈ α, ∫ x in C c, ‖x - c‖ ^ 2 ∂P := by
    rw [distortionError_of_nonempty P hopt.nonempty, ← setIntegral_univ, ← hC_cover,
      integral_biUnion_finset α hC_meas hC_disj fun _ _ ↦ hintα.integrableOn]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    refine setIntegral_congr_fun (hC_meas c hc) fun x hx ↦ ?_
    rw [← (mem_voronoiRegion_iff_dist_eq_inf' hopt.nonempty hc).1 (hC_sub c hc hx), dist_eq_norm]
  have hpartα' : distortionError P α' ≤
      ∫ x in C a, ‖x - y‖ ^ 2 ∂P + ∑ c ∈ α.erase a, ∫ x in C c, ‖x - c‖ ^ 2 ∂P := by
    rw [distortionError_of_nonempty P hα', ← setIntegral_univ, ← hC_cover,
      integral_biUnion_finset α hC_meas hC_disj fun _ _ ↦ hintα'.integrableOn,
      ← Finset.add_sum_erase α (fun c ↦ ∫ x in C c, (α'.inf' hα' fun b ↦ dist x b) ^ 2 ∂P) ha]
    refine add_le_add ?_ (Finset.sum_le_sum fun c hc ↦ ?_)
    · refine setIntegral_mono_on hintα'.integrableOn (integrable_norm_sub_sq hP y).integrableOn
        (hC_meas a ha) fun x _ ↦ ?_
      have hnonneg : 0 ≤ α'.inf' hα' fun b ↦ dist x b :=
        Finset.le_inf' hα' _ fun _ _ ↦ dist_nonneg
      have hle_y : (α'.inf' hα' fun b ↦ dist x b) ≤ dist x y :=
        Finset.inf'_le (fun b ↦ dist x b) (Finset.mem_insert_self y _)
      rw [← dist_eq_norm]
      exact sq_le_sq' (by linarith [dist_nonneg (x := x) (y := y)]) hle_y
    · refine setIntegral_mono_on hintα'.integrableOn (integrable_norm_sub_sq hP c).integrableOn
        (hC_meas c (Finset.mem_of_mem_erase hc)) fun x _ ↦ ?_
      have hnonneg : 0 ≤ α'.inf' hα' fun b ↦ dist x b :=
        Finset.le_inf' hα' _ fun _ _ ↦ dist_nonneg
      have hle_c : (α'.inf' hα' fun b ↦ dist x b) ≤ dist x c :=
        Finset.inf'_le (fun b ↦ dist x b) (Finset.mem_insert_of_mem hc)
      rw [← dist_eq_norm]
      exact sq_le_sq' (by linarith [dist_nonneg (x := x) (y := c)]) hle_c
  rw [hpartα, ← Finset.add_sum_erase α (fun c ↦ ∫ x in C c, ‖x - c‖ ^ 2 ∂P) ha] at hle_dist
  linarith

private lemma setIntegral_sub_eq_zero_of_voronoiPartition {P : Measure E} [IsProbabilityMeasure P]
    {n : ℕ} {α : Finset E} (hopt : IsOptimalNMeans n P α)
    (hP : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) {a : E} (ha : a ∈ α)
    {C : E → Set E} (hC_meas : ∀ c ∈ α, MeasurableSet (C c))
    (hC_disj : (α : Set E).PairwiseDisjoint C) (hC_cover : (⋃ c ∈ α, C c) = Set.univ)
    (hC_sub : ∀ c ∈ α, C c ⊆ voronoiRegion α c) :
    ∫ x in C a, (x - a) ∂P = 0 ∧ (0 < P (C a) → a = ⨍ x in C a, x ∂P) := by
  by_cases hCa0 : P (C a) = 0
  · refine ⟨?_, fun hpos ↦ absurd hCa0 hpos.ne'⟩
    rw [show P.restrict (C a) = 0 from Measure.restrict_eq_zero.2 hCa0, integral_zero_measure]
  · have hne_top : P (C a) ≠ ∞ := measure_ne_top P (C a)
    have hP_real_pos : 0 < P.real (C a) := ENNReal.toReal_pos hCa0 hne_top
    let μ : E := ⨍ x in C a, x ∂P
    have hpyth := setIntegral_norm_sub_sq_eq_setAverage_add (hC_meas a ha) hne_top hP.integrableOn a
    have hmin := setIntegral_sq_le_of_voronoiPartition hopt hP ha hC_meas hC_disj hC_cover hC_sub μ
    have hsq_le : P.real (C a) * ‖μ - a‖ ^ 2 ≤ 0 := by linarith
    have hsq_eq : ‖μ - a‖ ^ 2 = 0 := by
      have hnonneg : 0 ≤ P.real (C a) * ‖μ - a‖ ^ 2 := mul_nonneg hP_real_pos.le (sq_nonneg _)
      exact (mul_eq_zero.1 (le_antisymm hsq_le hnonneg)).resolve_left hP_real_pos.ne'
    have ha_eq : a = μ := (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq_eq))).symm
    refine ⟨?_, fun _ ↦ ha_eq⟩
    have : Fact (P (C a) < ∞) := ⟨hne_top.lt_top⟩
    have hzero : ∫ x in C a, (x - μ) ∂P = 0 := setAverage_sub_setAverage hne_top id
    have hfun : (fun x : E ↦ x - a) = fun x : E ↦ x - μ := by ext x; rw [ha_eq]
    rw [hfun]
    exact hzero

/-- **Conditional-expectation characterization of optimal $n$-means on positive cells**: for any
optimal set of $n$-means `α` on a separable real Hilbert space `E`, every `a ∈ α` with
`0 < P (voronoiRegion α a)` equals the conditional expectation `⨍ x in voronoiRegion α a, x ∂P`.
-/
theorem IsOptimalNMeans.eq_setAverage_voronoiRegion_of_pos {P : Measure E} [IsProbabilityMeasure P]
    {n : ℕ} {α : Finset E} (hopt : IsOptimalNMeans n P α)
    (hP : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) {a : E} (ha : a ∈ α)
    (hpos : 0 < P (voronoiRegion α a)) :
    a = ⨍ x in voronoiRegion α a, x ∂P := by
  classical
  have h := (setIntegral_sub_eq_zero_of_voronoiPartition hopt hP ha
    (fun c _ ↦ measurableSet_inclusiveVoronoiPartition α a c)
    (pairwiseDisjoint_inclusiveVoronoiPartition α a)
    (biUnion_inclusiveVoronoiPartition ha)
    (fun _ _ ↦ inclusiveVoronoiPartition_subset)).2
  rw [inclusiveVoronoiPartition_self] at h
  exact h hpos

/-- **Centroidal (Lloyd fixed-point) property of optimal $n$-means**: for any probability measure
`P` with finite second moment and `(n : ENat) ≤ P.support.encard` on a separable real Hilbert
space `E`, every point `a` of an optimal set of $n$-means `α` equals the conditional expectation
`⨍ x in voronoiRegion α a, x ∂P`. -/
theorem IsOptimalNMeans.eq_setAverage_voronoiRegion {P : Measure E} [IsProbabilityMeasure P]
    {n : ℕ} {α : Finset E} (hopt : IsOptimalNMeans n P α)
    (hP : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) (hsupp : (n : ENat) ≤ P.support.encard)
    {a : E} (ha : a ∈ α) :
    a = ⨍ x in voronoiRegion α a, x ∂P :=
  hopt.eq_setAverage_voronoiRegion_of_pos hP ha (hopt.measure_voronoiRegion_pos hP hsupp ha)

/-- **Nullness of pairwise Voronoi cell overlaps**: for any optimal set of $n$-means `α` of a
probability measure `P` with finite second moment on a separable real Hilbert space `E`, distinct
code points `a, b ∈ α` (`a ≠ b`) have `P`-null Voronoi overlap
`P (voronoiRegion α a ∩ voronoiRegion α b) = 0`. -/
theorem IsOptimalNMeans.measure_voronoiRegion_inter_eq_zero {P : Measure E} [IsProbabilityMeasure P]
    {n : ℕ} {α : Finset E} (hopt : IsOptimalNMeans n P α)
    (hP : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) {a b : E} (ha : a ∈ α) (hb : b ∈ α)
    (hab : a ≠ b) :
    P (voronoiRegion α a ∩ voronoiRegion α b) = 0 := by
  classical
  let B : Set E := voronoiRegion α a ∩ voronoiRegion α b
  have hB_meas : MeasurableSet B :=
    (measurableSet_voronoiRegion α a).inter (measurableSet_voronoiRegion α b)
  let C : E → Set E := fun c ↦
    if c = a then voronoiRegion α a \ B
    else if c = b then inclusiveVoronoiPartition α a b ∪ B
    else inclusiveVoronoiPartition α a c
  have hC_meas : ∀ c ∈ α, MeasurableSet (C c) := fun c _ ↦ by
    dsimp only [C]
    split_ifs
    · exact (measurableSet_voronoiRegion α a).diff hB_meas
    · exact (measurableSet_inclusiveVoronoiPartition α a b).union hB_meas
    · exact measurableSet_inclusiveVoronoiPartition α a c
  have hB_disj : ∀ c, c ≠ a → Disjoint B (inclusiveVoronoiPartition α a c) := by
    intro c hca
    refine Set.disjoint_left.2 fun x hxB hxC ↦ ?_
    simp only [inclusiveVoronoiPartition, hca, ↓reduceIte] at hxC
    exact (MeasureTheory.disjointVoronoiCellIn_subset_ambient _ _ _ hxC) hxB.1
  have hC_disj : (α : Set E).PairwiseDisjoint C := by
    intro c₁ hc₁ c₂ hc₂ hne
    have hinc := pairwiseDisjoint_inclusiveVoronoiPartition α a hc₁ hc₂ hne
    have hsub_a : voronoiRegion α a \ B ⊆ inclusiveVoronoiPartition α a a := by
      rw [inclusiveVoronoiPartition_self]
      exact Set.sdiff_subset
    by_cases hc₁a : c₁ = a <;> by_cases hc₂a : c₂ = a
    · exact absurd (hc₁a.trans hc₂a.symm) hne
    · by_cases hc₂b : c₂ = b
      · simp only [Function.onFun, C, hc₁a, hc₂b, hab.symm, ↓reduceIte]
        exact Set.disjoint_union_right.2
          ⟨(hc₁a ▸ hc₂b ▸ hinc).mono_left hsub_a, disjoint_sdiff_self_left⟩
      · simp only [Function.onFun, C, hc₁a, hc₂a, hc₂b, ↓reduceIte]
        exact (hc₁a ▸ hinc).mono_left hsub_a
    · by_cases hc₁b : c₁ = b
      · simp only [Function.onFun, C, hc₁b, hc₂a, hab.symm, ↓reduceIte]
        exact Set.disjoint_union_left.2
          ⟨(hc₂a ▸ hc₁b ▸ hinc).mono_right hsub_a, disjoint_sdiff_self_right⟩
      · simp only [Function.onFun, C, hc₁a, hc₁b, hc₂a, ↓reduceIte]
        exact (hc₂a ▸ hinc).mono_right hsub_a
    · by_cases hc₁b : c₁ = b <;> by_cases hc₂b : c₂ = b
      · exact absurd (hc₁b.trans hc₂b.symm) hne
      · simp only [Function.onFun, C, hc₁b, hc₂a, hc₂b, hab.symm, ↓reduceIte]
        exact Set.disjoint_union_left.2 ⟨hc₁b ▸ hinc, hB_disj c₂ hc₂a⟩
      · simp only [Function.onFun, C, hc₁a, hc₁b, hc₂b, hab.symm, ↓reduceIte]
        exact Set.disjoint_union_right.2 ⟨hc₂b ▸ hinc, (hB_disj c₁ hc₁a).symm⟩
      · simp only [Function.onFun, C, hc₁a, hc₁b, hc₂a, hc₂b, ↓reduceIte]
        exact hinc
  have hC_cover : (⋃ c ∈ α, C c) = Set.univ := by
    refine Set.eq_univ_iff_forall.2 fun x ↦ ?_
    have hxU : x ∈ ⋃ c ∈ α, inclusiveVoronoiPartition α a c := by
      rw [biUnion_inclusiveVoronoiPartition ha]; exact trivial
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hxU
    by_cases hca : c = a
    · rw [hca, inclusiveVoronoiPartition_self] at hxc
      by_cases hxB : x ∈ B
      · exact mem_iUnion₂.2 ⟨b, hb, by simp [C, hab.symm, hxB]⟩
      · exact mem_iUnion₂.2 ⟨a, ha, by simp [C, hxc, hxB]⟩
    · by_cases hcb : c = b
      · exact mem_iUnion₂.2 ⟨b, hb, by simp [C, hab.symm, hcb ▸ hxc]⟩
      · exact mem_iUnion₂.2 ⟨c, hc, by simp [C, hca, hcb, hxc]⟩
  have hC_sub : ∀ c ∈ α, C c ⊆ voronoiRegion α c := fun _ _ ↦ by
    dsimp only [C]
    split_ifs with hca hcb
    · rw [hca]; exact Set.sdiff_subset
    · rw [hcb]
      exact Set.union_subset inclusiveVoronoiPartition_subset inter_subset_right
    · exact inclusiveVoronoiPartition_subset
  have hint1 := (setIntegral_sub_eq_zero_of_voronoiPartition hopt hP ha
    (fun c _ ↦ measurableSet_inclusiveVoronoiPartition α a c)
    (pairwiseDisjoint_inclusiveVoronoiPartition α a)
    (biUnion_inclusiveVoronoiPartition ha)
    (fun _ _ ↦ inclusiveVoronoiPartition_subset)).1
  rw [inclusiveVoronoiPartition_self] at hint1
  have hint2 := (setIntegral_sub_eq_zero_of_voronoiPartition hopt hP ha
    hC_meas hC_disj hC_cover hC_sub).1
  simp only [C, ↓reduceIte] at hint2
  have hid : Integrable (fun x : E ↦ x - a) P :=
    (integrable_id_of_integrable_norm_sq hP).sub (integrable_const a)
  have hdiff_int : ∫ x in B, (x - a) ∂P = 0 := by
    have hdiff := setIntegral_sdiff hB_meas hid.integrableOn inter_subset_left
    rw [hint1, hint2, zero_sub] at hdiff
    exact neg_eq_zero.1 hdiff.symm
  let L : E →L[ℝ] ℝ := innerSL ℝ (b - a)
  have hL_int : ∫ x in B, ⟪b - a, x - a⟫_ℝ ∂P = 0 := by
    have hL_eq : (fun x : E ↦ ⟪b - a, x - a⟫_ℝ) = fun x : E ↦ L (x - a) := rfl
    have hL_comm := L.integral_comp_comm (hid.integrableOn (s := B))
    rw [hdiff_int, map_zero] at hL_comm
    rw [hL_eq]
    exact hL_comm
  have hconst_val : ∀ x ∈ B, ⟪b - a, x - a⟫_ℝ = ‖b - a‖ ^ 2 / 2 := fun x ⟨hxVa, hxVb⟩ ↦ by
    have hdist : dist x a = dist x b :=
      le_antisymm ((mem_voronoiRegion_iff.1 hxVa) b hb) ((mem_voronoiRegion_iff.1 hxVb) a ha)
    have hsq : ‖x - a‖ ^ 2 = ‖x - b‖ ^ 2 := by rw [← dist_eq_norm, ← dist_eq_norm, hdist]
    have hexp : ‖x - b‖ ^ 2 = ‖x - a‖ ^ 2 - 2 * ⟪x - a, b - a⟫_ℝ + ‖b - a‖ ^ 2 := by
      rw [show x - b = (x - a) - (b - a) by abel, norm_sub_sq_real]
    rw [real_inner_comm]
    linarith
  have hL_const : ∫ x in B, ⟪b - a, x - a⟫_ℝ ∂P = P.real B * (‖b - a‖ ^ 2 / 2) := by
    rw [setIntegral_congr_fun hB_meas hconst_val, setIntegral_const, smul_eq_mul]
  rw [hL_const] at hL_int
  have hpos_norm : 0 < ‖b - a‖ ^ 2 / 2 := by
    have hne : b - a ≠ 0 := sub_ne_zero.2 hab.symm
    exact half_pos (sq_pos_of_pos (norm_pos_iff.2 hne))
  have hreal0 : P.real B = 0 := (mul_eq_zero.1 hL_int).resolve_right hpos_norm.ne'
  exact (ENNReal.toReal_eq_zero_iff (P B)).1 hreal0 |>.resolve_right (measure_ne_top P B)

/-- **Boundary $P$-nullness of optimal Voronoi cells**: for any optimal set of $n$-means `α` of
a probability measure `P` with finite second moment on a separable real Hilbert space `E`, every
cell `voronoiRegion α a` (`a ∈ α`) has `P`-null topological boundary
`P (frontier (voronoiRegion α a)) = 0`. -/
theorem IsOptimalNMeans.measure_frontier_voronoiRegion_eq_zero {P : Measure E}
    [IsProbabilityMeasure P] {n : ℕ} {α : Finset E} (hopt : IsOptimalNMeans n P α)
    (hP : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) {a : E} (ha : a ∈ α) :
    P (frontier (voronoiRegion α a)) = 0 := by
  classical
  have hsub : frontier (voronoiRegion α a) ⊆
      ⋃ b ∈ α.erase a, voronoiRegion α a ∩ voronoiRegion α b := by
    rw [frontier_voronoiRegion_eq_biUnion_inter ha]
    intro x hx
    simp only [mem_iUnion, exists_prop] at hx ⊢
    rcases hx with ⟨b, hb, hba, hxab⟩
    exact ⟨b, Finset.mem_erase.2 ⟨hba, hb⟩, hxab⟩
  refine measure_mono_null hsub (le_antisymm ?_ zero_le)
  refine (measure_biUnion_finset_le (α.erase a) fun b ↦
    voronoiRegion α a ∩ voronoiRegion α b).trans ?_
  exact le_of_eq <| Finset.sum_eq_zero fun b hb ↦
    hopt.measure_voronoiRegion_inter_eq_zero hP ha (Finset.mem_of_mem_erase hb)
      (Finset.ne_of_mem_erase hb).symm

/-- For an optimal set of $n$-means `α` on a separable real Hilbert space `E`, the open and closed
Voronoi regions of any `a ∈ α` agree `P`-almost everywhere. -/
theorem IsOptimalNMeans.openVoronoiRegion_ae_eq_voronoiRegion {P : Measure E}
    [IsProbabilityMeasure P] {n : ℕ} {α : Finset E} (hopt : IsOptimalNMeans n P α)
    (hP : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) {a : E} (ha : a ∈ α) :
    openVoronoiRegion α a =ᵐ[P] voronoiRegion α a := by
  rw [ae_eq_set]
  refine ⟨measure_mono_null (μ := P)
    (sdiff_eq_empty.2 (openVoronoiRegion_subset_voronoiRegion α a)).subset measure_empty, ?_⟩
  rw [← frontier_voronoiRegion_eq_diff_open]
  exact hopt.measure_frontier_voronoiRegion_eq_zero hP ha

/-- **Open-cell conditional-expectation characterization**: for any optimal set of $n$-means `α`
on a separable real Hilbert space `E`, every `a ∈ α` with `0 < P (openVoronoiRegion α a)` equals
`⨍ x in openVoronoiRegion α a, x ∂P`. -/
theorem IsOptimalNMeans.eq_setAverage_openVoronoiRegion_of_pos {P : Measure E}
    [IsProbabilityMeasure P] {n : ℕ} {α : Finset E} (hopt : IsOptimalNMeans n P α)
    (hP : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) {a : E} (ha : a ∈ α)
    (hpos : 0 < P (openVoronoiRegion α a)) :
    a = ⨍ x in openVoronoiRegion α a, x ∂P := by
  have hae := hopt.openVoronoiRegion_ae_eq_voronoiRegion hP ha
  have hpos_closed : 0 < P (voronoiRegion α a) := by rwa [← measure_congr hae]
  rw [setAverage_congr hae]
  exact hopt.eq_setAverage_voronoiRegion_of_pos hP ha hpos_closed

/-- **Open-cell centroidal property of optimal $n$-means**: under finite second moment and
`(n : ENat) ≤ P.support.encard` on a separable real Hilbert space `E`, every `a ∈ α` in an optimal
set of $n$-means satisfies `a = ⨍ x in openVoronoiRegion α a, x ∂P`. -/
theorem IsOptimalNMeans.eq_setAverage_openVoronoiRegion {P : Measure E} [IsProbabilityMeasure P]
    {n : ℕ} {α : Finset E} (hopt : IsOptimalNMeans n P α)
    (hP : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) (hsupp : (n : ENat) ≤ P.support.encard)
    {a : E} (ha : a ∈ α) :
    a = ⨍ x in openVoronoiRegion α a, x ∂P :=
  hopt.eq_setAverage_openVoronoiRegion_of_pos hP ha
    (hopt.measure_openVoronoiRegion_pos hP hsupp ha)

/-- **Additive Voronoi distortion decomposition**: for any optimal set of $n$-means `α` of a
probability measure `P` with finite second moment on a separable real Hilbert space `E`,
`distortionError P α = ∑ a ∈ α, ∫ x in voronoiRegion α a, ‖x - a‖ ^ 2 ∂P`. -/
theorem IsOptimalNMeans.distortionError_eq_sum_voronoiRegion {P : Measure E}
    [IsProbabilityMeasure P] {n : ℕ} {α : Finset E} (hopt : IsOptimalNMeans n P α)
    (hP : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) :
    distortionError P α = ∑ a ∈ α, ∫ x in voronoiRegion α a, ‖x - a‖ ^ 2 ∂P := by
  classical
  rw [distortionError_eq_sum_disjointVoronoiCellIn hopt.nonempty
    (integrable_inf'_dist_sq hP hopt.nonempty)]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hae : MeasureTheory.disjointVoronoiCellIn Set.univ α a =ᵐ[P] voronoiRegion α a := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (μ := P) (sdiff_eq_empty.2 fun x hx ↦
      voronoiRegion_def α a ▸ MeasureTheory.disjointVoronoiCellIn_subset Set.univ α a hx).subset
      measure_empty, ?_⟩
    have hsub : voronoiRegion α a \ MeasureTheory.disjointVoronoiCellIn Set.univ α a ⊆
        ⋃ b ∈ α.erase a, voronoiRegion α a ∩ voronoiRegion α b := by
      intro x ⟨hxV, hxnot⟩
      rw [MeasureTheory.mem_disjointVoronoiCellIn_iff] at hxnot
      push Not at hxnot
      obtain ⟨b, hb, heq, hrel⟩ := hxnot trivial (mem_voronoiRegion_iff.1 hxV)
      have hba : b ≠ a := fun h ↦ (irrefl_of WellOrderingRel a) (h ▸ hrel)
      refine mem_iUnion₂.2 ⟨b, Finset.mem_erase.2 ⟨hba, hb⟩, hxV,
        mem_voronoiRegion_iff.2 fun c hc ↦ ?_⟩
      rw [heq]
      exact (mem_voronoiRegion_iff.1 hxV) c hc
    refine measure_mono_null hsub (le_antisymm ?_ zero_le)
    refine (measure_biUnion_finset_le (α.erase a) fun b ↦
      voronoiRegion α a ∩ voronoiRegion α b).trans ?_
    exact le_of_eq <| Finset.sum_eq_zero fun b hb ↦
      hopt.measure_voronoiRegion_inter_eq_zero hP ha (Finset.mem_of_mem_erase hb)
        (Finset.ne_of_mem_erase hb).symm
  rw [setIntegral_congr_set hae]
  simp_rw [dist_eq_norm]

/-- **Closed convex hull localization**: under finite second moment and
`(n : ENat) ≤ P.support.encard` on a separable real Hilbert space `E`, every code point `a ∈ α`
of an optimal set of $n$-means lies in `closure (convexHull ℝ P.support)`. -/
theorem IsOptimalNMeans.mem_closedConvexHull_support {P : Measure E} [IsProbabilityMeasure P]
    {n : ℕ} {α : Finset E} (hopt : IsOptimalNMeans n P α)
    (hP : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) (hsupp : (n : ENat) ≤ P.support.encard)
    {a : E} (ha : a ∈ α) :
    a ∈ closure (convexHull ℝ P.support) := by
  rw [hopt.eq_setAverage_voronoiRegion hP hsupp ha]
  have hpos := hopt.measure_voronoiRegion_pos hP hsupp ha
  have hfs : ∀ᵐ x ∂P.restrict (voronoiRegion α a), x ∈ convexHull ℝ P.support :=
    (ae_restrict_of_ae (Measure.support_mem_ae (μ := P))).mono fun _ hx ↦
      subset_convexHull ℝ P.support hx
  exact (convex_convexHull ℝ P.support).set_average_mem_closure hpos.ne'
    (measure_ne_top P (voronoiRegion α a)) hfs
    (integrable_id_of_integrable_norm_sq hP).integrableOn

/-- **Graf--Luschgy centroidal Voronoi tessellation properties**: on a separable real Hilbert
space `E`, if `P` is a probability measure with finite second moment,
`(n : ENat) ≤ P.support.encard`, and `α` is an optimal set of $n$-means for `P`, then `α.card = n`,
the closed Voronoi cells cover `E`, and for every `a ∈ α`:
(i) `0 < P (voronoiRegion α a)`,
(ii) `P (frontier (voronoiRegion α a)) = 0`,
(iii) `a = ⨍ x in voronoiRegion α a, x ∂P`, and
(iv) `∀ b ∈ α, a ≠ b → P (voronoiRegion α a ∩ voronoiRegion α b) = 0` and
`distortionError P α = ∑ b ∈ α, ∫ x in voronoiRegion α b, ‖x - b‖ ^ 2 ∂P`. -/
theorem IsOptimalNMeans.centroidalVoronoi_properties {P : Measure E} [IsProbabilityMeasure P]
    {n : ℕ} {α : Finset E} (hopt : IsOptimalNMeans n P α)
    (hP : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) (hsupp : (n : ENat) ≤ P.support.encard) :
    α.card = n ∧
      (⋃ b ∈ α, voronoiRegion α b) = Set.univ ∧
      (∀ a ∈ α,
        0 < P (voronoiRegion α a) ∧
          P (frontier (voronoiRegion α a)) = 0 ∧
          a = ⨍ x in voronoiRegion α a, x ∂P ∧
          ∀ b ∈ α, a ≠ b → P (voronoiRegion α a ∩ voronoiRegion α b) = 0) ∧
      distortionError P α = ∑ b ∈ α, ∫ x in voronoiRegion α b, ‖x - b‖ ^ 2 ∂P :=
  ⟨hopt.card_eq hP hsupp, biUnion_voronoiRegion hopt.nonempty,
    fun a ha ↦ ⟨hopt.measure_voronoiRegion_pos hP hsupp (a := a) ha,
      hopt.measure_frontier_voronoiRegion_eq_zero hP ha,
      hopt.eq_setAverage_voronoiRegion hP hsupp ha,
      fun _ hb hab ↦ hopt.measure_voronoiRegion_inter_eq_zero hP ha hb hab⟩,
    hopt.distortionError_eq_sum_voronoiRegion hP⟩

end HilbertCVT

end CentroidalVoronoi

/-! ### 3. Concrete positive benchmark and sharpness counterexamples -/

section SharpnessWitnesses

private lemma real_dist_le_iff (a b x : ℝ) :
    dist x a ≤ dist x b ↔ 2 * (b - a) * x ≤ b ^ 2 - a ^ 2 := by
  rw [Real.dist_eq, Real.dist_eq, ← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
  constructor <;> intro h <;> linarith

private lemma voronoiRegion_pair_real {a b : ℝ} (hab : a < b) :
    voronoiRegion ({a, b} : Finset ℝ) a = Set.Iic ((a + b) / 2) ∧
      voronoiRegion ({a, b} : Finset ℝ) b = Set.Ici ((a + b) / 2) := by
  have hba : 0 < b - a := sub_pos.2 hab
  constructor <;> ext x <;>
    simp only [mem_voronoiRegion_iff, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq, real_dist_le_iff, mem_Iic, mem_Ici]
  · constructor
    · rintro ⟨_, h⟩; nlinarith
    · intro hx; exact ⟨by nlinarith, by nlinarith⟩
  · constructor
    · rintro ⟨h, _⟩; nlinarith
    · intro hx; exact ⟨by nlinarith, by nlinarith⟩

private lemma mem_support_of_smul_dirac_le {P : Measure ℝ} {z : ℝ} {c : ℝ≥0∞} (hc : 0 < c)
    (hle : c • Measure.dirac z ≤ P) : z ∈ P.support := by
  rw [Measure.mem_support_iff_forall]
  intro U hU
  have hzU : z ∈ U := mem_of_mem_nhds hU
  have hdir : (c • Measure.dirac z) U = c := by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem hzU, mul_one]
  exact hc.trans_le (hdir ▸ hle U)

private lemma support_halfDiracZeroTwo :
    ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac 2).support =
      {0, 2} := by
  let P : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac 2
  refine subset_antisymm ?_ ?_
  · have hopen : IsOpen ({0, 2} : Set ℝ)ᶜ :=
      (Set.Finite.insert 0 (Set.finite_singleton 2)).isClosed.isOpen_compl
    have hnull : P ({0, 2} : Set ℝ)ᶜ = 0 := by
      simp [P, Measure.dirac_apply' _ hopen.measurableSet]
    have hsub := Measure.subset_compl_support_of_isOpen hopen hnull
    change P.support ⊆ {0, 2}
    intro x hx
    by_contra hnot
    exact hsub hnot hx
  · rintro z (rfl | rfl)
    · exact mem_support_of_smul_dirac_le (by norm_num) (fun _ ↦ le_self_add)
    · exact mem_support_of_smul_dirac_le (by norm_num) (fun _ ↦ le_add_self)

private lemma integrable_threeDirac {F : Type*} [NormedAddCommGroup F] (f : ℝ → F) :
    Integrable f
      ((1 / 3 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 3 : ℝ≥0∞) • Measure.dirac 0 +
        (1 / 3 : ℝ≥0∞) • Measure.dirac 1) := by
  have hc : (1 / 3 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)
  exact (((integrable_dirac (by simp)).smul_measure hc).add_measure
    ((integrable_dirac (by simp)).smul_measure hc)).add_measure
    ((integrable_dirac (by simp)).smul_measure hc)

private lemma integral_threeDirac {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : ℝ → F) :
    ∫ x, f x ∂((1 / 3 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 3 : ℝ≥0∞) • Measure.dirac 0 +
        (1 / 3 : ℝ≥0∞) • Measure.dirac 1) =
      (1 / 3 : ℝ) • f (-1) + (1 / 3 : ℝ) • f 0 + (1 / 3 : ℝ) • f 1 := by
  have hc : (1 / 3 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)
  have h1 : Integrable f ((1 / 3 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure hc
  have h2 : Integrable f ((1 / 3 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure hc
  have h3 : Integrable f ((1 / 3 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure hc
  have htoReal : (1 / 3 : ℝ≥0∞).toReal = 1 / 3 := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  rw [integral_add_measure (h1.add_measure h2) h3, integral_add_measure h1 h2,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac, htoReal]

private lemma setIntegral_threeDirac (S : Set ℝ) (hS : MeasurableSet S) (f : ℝ → ℝ) :
    ∫ x in S, f x ∂((1 / 3 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 3 : ℝ≥0∞) • Measure.dirac 0 +
        (1 / 3 : ℝ≥0∞) • Measure.dirac 1) =
      (1 / 3 : ℝ) * S.indicator f (-1) + (1 / 3 : ℝ) * S.indicator f 0 +
        (1 / 3 : ℝ) * S.indicator f 1 := by
  rw [← integral_indicator hS, integral_threeDirac]
  simp only [smul_eq_mul]

private lemma isProbabilityMeasure_threeDirac :
    IsProbabilityMeasure
      ((1 / 3 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 3 : ℝ≥0∞) • Measure.dirac 0 +
        (1 / 3 : ℝ≥0∞) • Measure.dirac 1) := by
  refine ⟨?_⟩
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [ENNReal.div_add_div_same, ENNReal.div_add_div_same,
    show (1 : ℝ≥0∞) + 1 + 1 = 3 by norm_num, ENNReal.div_self (by norm_num) (by simp)]

private lemma two_le_support_encard_threeDirac :
    (2 : ENat) ≤
      ((1 / 3 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 3 : ℝ≥0∞) • Measure.dirac 0 +
        (1 / 3 : ℝ≥0∞) • Measure.dirac 1).support.encard := by
  have hsupp_sub : ({-1, 0, 1} : Set ℝ) ⊆
      ((1 / 3 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 3 : ℝ≥0∞) • Measure.dirac 0 +
        (1 / 3 : ℝ≥0∞) • Measure.dirac 1).support := by
    rintro z (rfl | rfl | rfl)
    · exact mem_support_of_smul_dirac_le (by norm_num)
        (fun _ ↦ le_add_of_le_of_nonneg le_self_add zero_le)
    · exact mem_support_of_smul_dirac_le (by norm_num)
        (fun _ ↦ le_add_of_le_of_nonneg le_add_self zero_le)
    · exact mem_support_of_smul_dirac_le (by norm_num) (fun _ ↦ le_add_self)
  have h23 : (2 : ENat) ≤ ({-1, 0, 1} : Set ℝ).encard := by
    rw [Set.encard_insert_of_notMem (by norm_num), Set.encard_pair (by norm_num)]
    decide
  exact h23.trans (Set.encard_le_encard hsupp_sub)

private lemma inf'_pair_sq_le {α : Finset ℝ} (hα : α.Nonempty) {b : ℝ} (hb : b ∈ α) (x : ℝ) :
    (α.inf' hα fun a ↦ dist x a) ^ 2 ≤ dist x b ^ 2 := by
  have h0 : 0 ≤ α.inf' hα fun a ↦ dist x a := Finset.le_inf' hα _ fun _ _ ↦ dist_nonneg
  exact sq_le_sq' (by linarith [dist_nonneg (x := x) (y := b)]) (Finset.inf'_le _ hb)

private lemma distortionError_threeDirac_pair :
    let P : Measure ℝ :=
      (1 / 3 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 3 : ℝ≥0∞) • Measure.dirac 0 +
        (1 / 3 : ℝ≥0∞) • Measure.dirac 1
    distortionError P ({-1, 1} : Finset ℝ) = 1 / 3 ∧
      ¬ IsOptimalNMeans 2 P ({-1, 1} : Finset ℝ) := by
  intro P
  let α : Finset ℝ := {-1, 1}
  have hα_ne : α.Nonempty := ⟨-1, by simp [α]⟩
  have hdist_α : distortionError P α = 1 / 3 := by
    rw [distortionError_of_nonempty P hα_ne, integral_threeDirac]
    have hinf_m1 : (α.inf' hα_ne fun a ↦ dist (-1 : ℝ) a) = 0 :=
      le_antisymm ((Finset.inf'_le (fun a ↦ dist (-1 : ℝ) a)
        (Finset.mem_insert_self (-1 : ℝ) {1})).trans_eq (dist_self (-1)))
        (Finset.le_inf' hα_ne _ fun _ _ ↦ dist_nonneg)
    have hinf_0 : (α.inf' hα_ne fun a ↦ dist (0 : ℝ) a) = 1 := by
      refine le_antisymm ((Finset.inf'_le (fun a ↦ dist (0 : ℝ) a)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1))).trans_eq
        (by norm_num [Real.dist_eq])) (Finset.le_inf' hα_ne _ fun a ha ↦ ?_)
      simp only [α, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> norm_num [Real.dist_eq]
    have hinf_1 : (α.inf' hα_ne fun a ↦ dist (1 : ℝ) a) = 0 :=
      le_antisymm ((Finset.inf'_le (fun a ↦ dist (1 : ℝ) a)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1))).trans_eq (dist_self 1))
        (Finset.le_inf' hα_ne _ fun _ _ ↦ dist_nonneg)
    rw [hinf_m1, hinf_0, hinf_1]
    norm_num
  refine ⟨hdist_α, fun hopt ↦ ?_⟩
  let β : Finset ℝ := {-1, 1 / 2}
  have hβ_ne : β.Nonempty := ⟨-1, by simp [β]⟩
  have hle := hopt.distortionError_le hβ_ne Finset.card_le_two
  have hdist_β : distortionError P β ≤ 1 / 6 := by
    rw [distortionError_of_nonempty P hβ_ne, integral_threeDirac]
    have hm1 : (β.inf' hβ_ne fun a ↦ dist (-1 : ℝ) a) ^ 2 ≤ 0 :=
      (inf'_pair_sq_le hβ_ne (Finset.mem_insert_self (-1 : ℝ) {1 / 2}) (-1)).trans_eq
        (by norm_num [Real.dist_eq])
    have h0 : (β.inf' hβ_ne fun a ↦ dist (0 : ℝ) a) ^ 2 ≤ 1 / 4 :=
      (inf'_pair_sq_le hβ_ne
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self (1 / 2 : ℝ))) 0).trans_eq
        (by norm_num [Real.dist_eq])
    have h1 : (β.inf' hβ_ne fun a ↦ dist (1 : ℝ) a) ^ 2 ≤ 1 / 4 :=
      (inf'_pair_sq_le hβ_ne
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self (1 / 2 : ℝ))) 1).trans_eq
        (by norm_num [Real.dist_eq])
    simp only [smul_eq_mul]
    linarith
  linarith

/-- **Positive centroidal Voronoi witness on `ℝ`**: for `P = (1 / 2) • δ₀ + (1 / 2) • δ₂` and
the optimal $2$-mean codebook `α = {0, 2}`, all standing hypotheses and all centroidal Voronoi
conclusions hold explicitly (`voronoiRegion α 0 = (-∞, 1]`, `voronoiRegion α 2 = [1, ∞)`,
each cell has strictly positive mass, boundary `{1}` and overlap `{1}` have mass `0`, each
point is its cell conditional expectation, and the distortion error equals the cellwise sum). -/
theorem exists_twoPoint_cvt_positive_witness :
    let P : Measure ℝ :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac 2
    let α : Finset ℝ := {0, 2}
    IsProbabilityMeasure P ∧
      Integrable (fun x : ℝ ↦ ‖x‖ ^ 2) P ∧
      (2 : ENat) ≤ P.support.encard ∧
      IsOptimalNMeans 2 P α ∧
      voronoiRegion α 0 = Set.Iic 1 ∧
      voronoiRegion α 2 = Set.Ici 1 ∧
      0 < P (voronoiRegion α 0) ∧
      0 < P (voronoiRegion α 2) ∧
      P (frontier (voronoiRegion α 0)) = 0 ∧
      P (frontier (voronoiRegion α 2)) = 0 ∧
      (0 : ℝ) = ⨍ x in voronoiRegion α 0, x ∂P ∧
      (2 : ℝ) = ⨍ x in voronoiRegion α 2, x ∂P ∧
      P (voronoiRegion α 0 ∩ voronoiRegion α 2) = 0 ∧
      distortionError P α = ∑ a ∈ α, ∫ x in voronoiRegion α a, ‖x - a‖ ^ 2 ∂P := by
  intro P α
  obtain ⟨hprob, hint, _, _, _, hopt2, _⟩ := exists_twoPoint_real_quantization_witness
  have hsupp_card : (2 : ENat) ≤ P.support.encard := by
    rw [support_halfDiracZeroTwo, Set.encard_pair (by norm_num)]
  obtain ⟨hV0, hV2⟩ := voronoiRegion_pair_real (by norm_num : (0 : ℝ) < 2)
  norm_num at hV0 hV2
  have h0_mem : (0 : ℝ) ∈ α := by simp [α]
  have h2_mem : (2 : ℝ) ∈ α := by simp [α]
  exact ⟨hprob, hint, hsupp_card, hopt2, hV0, hV2,
    hopt2.measure_voronoiRegion_pos hint hsupp_card h0_mem,
    hopt2.measure_voronoiRegion_pos hint hsupp_card h2_mem,
    hopt2.measure_frontier_voronoiRegion_eq_zero hint h0_mem,
    hopt2.measure_frontier_voronoiRegion_eq_zero hint h2_mem,
    hopt2.eq_setAverage_voronoiRegion hint hsupp_card h0_mem,
    hopt2.eq_setAverage_voronoiRegion hint hsupp_card h2_mem,
    hopt2.measure_voronoiRegion_inter_eq_zero hint h0_mem h2_mem (by norm_num),
    hopt2.distortionError_eq_sum_voronoiRegion hint⟩

/-- **Sharpness counterexample for the support-cardinality hypothesis**:
for `P = (1 / 2) • δ₀ + (1 / 2) • δ₂` and `n = 3`, the codebook `α = {0, 2, 5}` is an optimal set
of $3$-means (`distortionError P α = 0`), while `P.support.encard = 2 < 3`,
`voronoiRegion α 5 = [7 / 2, ∞)` has `P`-measure `0`, and `5 ≠ ⨍ x in voronoiRegion α 5, x ∂P`.
-/
theorem exists_cvt_support_card_sharpness_witness :
    let P : Measure ℝ :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac 2
    let α : Finset ℝ := {0, 2, 5}
    IsProbabilityMeasure P ∧
      Integrable (fun x : ℝ ↦ ‖x‖ ^ 2) P ∧
      P.support.encard = 2 ∧
      ¬ ((3 : ENat) ≤ P.support.encard) ∧
      IsOptimalNMeans 3 P α ∧
      voronoiRegion α 5 = Set.Ici (7 / 2) ∧
      P (voronoiRegion α 5) = 0 ∧
      (5 : ℝ) ≠ ⨍ x in voronoiRegion α 5, x ∂P := by
  intro P α
  obtain ⟨hprob, hint, _, _, _, _, _⟩ := exists_twoPoint_real_quantization_witness
  have hsupp_eq : P.support = {0, 2} := support_halfDiracZeroTwo
  have hsupp_encard : P.support.encard = 2 := by
    rw [hsupp_eq, Set.encard_pair (by norm_num)]
  have hnot_le : ¬ ((3 : ENat) ≤ P.support.encard) := by
    rw [hsupp_encard]
    decide
  have hα_ne : α.Nonempty := ⟨0, by simp [α]⟩
  have hα_card : α.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
  have hdist0 : distortionError P α = 0 := by
    rw [distortionError_of_nonempty P hα_ne]
    have hae : (fun x : ℝ ↦ (α.inf' hα_ne fun a ↦ dist x a) ^ 2) =ᵐ[P] 0 := by
      filter_upwards [Measure.support_mem_ae (μ := P)] with x hx
      rw [hsupp_eq] at hx
      have hxα : x ∈ α := by
        rcases hx with rfl | rfl <;> simp [α]
      have hle : (α.inf' hα_ne fun a ↦ dist x a) ≤ 0 :=
        (Finset.inf'_le (fun a ↦ dist x a) hxα).trans_eq (dist_self x)
      have hge : 0 ≤ (α.inf' hα_ne fun a ↦ dist x a) :=
        Finset.le_inf' hα_ne _ fun _ _ ↦ dist_nonneg
      simp [le_antisymm hle hge]
    rw [integral_congr_ae hae]
    simp
  have hopt3 : IsOptimalNMeans 3 P α :=
    ⟨hα_ne, hα_card, fun β _ _ ↦ by rw [hdist0]; exact distortionError_nonneg P β⟩
  have hV5 : voronoiRegion α 5 = Set.Ici (7 / 2) := by
    ext x
    simp only [α, mem_voronoiRegion_iff, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq, real_dist_le_iff, mem_Ici]
    constructor
    · rintro ⟨_, _, h52⟩; linarith
    · intro hx; exact ⟨by linarith, by linarith, by linarith⟩
  have hP5 : P (voronoiRegion α 5) = 0 := by
    rw [hV5]
    have h0 : (0 : ℝ) ∉ Set.Ici (7 / 2 : ℝ) := by norm_num
    have h2 : (2 : ℝ) ∉ Set.Ici (7 / 2 : ℝ) := by norm_num
    simp [P, Measure.dirac_apply' _ measurableSet_Ici, h0, h2]
  have havg5 : (5 : ℝ) ≠ ⨍ x in voronoiRegion α 5, x ∂P := by
    have hres : P.restrict (voronoiRegion α 5) = 0 := Measure.restrict_eq_zero.2 hP5
    rw [setAverage_eq, hres, integral_zero_measure, smul_zero]
    norm_num
  exact ⟨hprob, hint, hsupp_encard, hnot_le, hopt3, hV5, hP5, havg5⟩

/-- **Sharpness counterexample for optimality**: for the uniform three-point law
`P = (1 / 3) • (δ_{-1} + δ₀ + δ₁)` on `ℝ` (`P.support.encard = 3 ≥ 2`), the non-optimal
codebook `α = {-1, 1}` violates boundary nullness (`P (frontier (voronoiRegion α (-1))) = 1 / 3`),
disjointness (`P (voronoiRegion α (-1) ∩ voronoiRegion α 1) = 1 / 3`), centroidal stationarity
(`-1 ≠ -1 / 2 = ⨍ x in voronoiRegion α (-1), x ∂P`), and additive distortion decomposition
(`∑ a ∈ α, ∫ x in voronoiRegion α a, ‖x - a‖ ^ 2 ∂P = 2 / 3 ≠ 1 / 3 = distortionError P α`). -/
theorem exists_cvt_nonoptimal_sharpness_witness :
    let P : Measure ℝ :=
      (1 / 3 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 3 : ℝ≥0∞) • Measure.dirac 0 +
        (1 / 3 : ℝ≥0∞) • Measure.dirac 1
    let α : Finset ℝ := {-1, 1}
    IsProbabilityMeasure P ∧
      Integrable (fun x : ℝ ↦ ‖x‖ ^ 2) P ∧
      (2 : ENat) ≤ P.support.encard ∧
      ¬ IsOptimalNMeans 2 P α ∧
      voronoiRegion α (-1) = Set.Iic 0 ∧
      frontier (voronoiRegion α (-1)) = {0} ∧
      P (frontier (voronoiRegion α (-1))) = 1 / 3 ∧
      P (frontier (voronoiRegion α (-1))) ≠ 0 ∧
      P (voronoiRegion α (-1) ∩ voronoiRegion α 1) = 1 / 3 ∧
      P (voronoiRegion α (-1) ∩ voronoiRegion α 1) ≠ 0 ∧
      ⨍ x in voronoiRegion α (-1), x ∂P = -1 / 2 ∧
      (-1 : ℝ) ≠ ⨍ x in voronoiRegion α (-1), x ∂P ∧
      ∑ a ∈ α, ∫ x in voronoiRegion α a, ‖x - a‖ ^ 2 ∂P ≠ distortionError P α := by
  intro P α
  obtain ⟨hdist_α, hnot_opt⟩ := distortionError_threeDirac_pair
  obtain ⟨hVm1, hV1⟩ := voronoiRegion_pair_real (by norm_num : (-1 : ℝ) < 1)
  norm_num at hVm1 hV1
  have hfront : frontier (voronoiRegion α (-1)) = {0} := by rw [hVm1, frontier_Iic]
  have hinter : voronoiRegion α (-1) ∩ voronoiRegion α 1 = {0} := by
    rw [hVm1, hV1]
    ext x
    simp [le_antisymm_iff]
  have hP0 : P {0} = 1 / 3 := by
    simp only [P, add_apply, smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
      smul_eq_mul]
    norm_num
  have hP_front : P (frontier (voronoiRegion α (-1))) = 1 / 3 := by rw [hfront, hP0]
  have hP_inter : P (voronoiRegion α (-1) ∩ voronoiRegion α 1) = 1 / 3 := by rw [hinter, hP0]
  have hPm1 : P (voronoiRegion α (-1)) = 2 / 3 := by
    rw [hVm1]
    simp only [P, add_apply, smul_apply, Measure.dirac_apply' _ measurableSet_Iic, smul_eq_mul]
    have hm1 : (-1 : ℝ) ∈ Set.Iic (0 : ℝ) := by norm_num
    have h0 : (0 : ℝ) ∈ Set.Iic (0 : ℝ) := by norm_num
    have h1 : (1 : ℝ) ∉ Set.Iic (0 : ℝ) := by norm_num
    simp only [Set.indicator_of_mem hm1, Set.indicator_of_mem h0, Set.indicator_of_notMem h1,
      Pi.one_apply, mul_one, mul_zero, add_zero]
    rw [ENNReal.div_add_div_same, show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
  have havg_eq : ⨍ x in voronoiRegion α (-1), x ∂P = -1 / 2 := by
    rw [setAverage_eq, Measure.real_def, hPm1, ENNReal.toReal_div, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofNat]
    have hint_m1 : ∫ x in voronoiRegion α (-1), x ∂P = -1 / 3 := by
      rw [hVm1, setIntegral_threeDirac _ measurableSet_Iic]
      simp only [Set.indicator_apply, Set.mem_Iic]
      norm_num
    rw [hint_m1, smul_eq_mul]
    norm_num
  have hsum_ne : ∑ a ∈ α, ∫ x in voronoiRegion α a, ‖x - a‖ ^ 2 ∂P ≠ distortionError P α := by
    have hsum_eq : ∑ a ∈ α, ∫ x in voronoiRegion α a, ‖x - a‖ ^ 2 ∂P = 2 / 3 := by
      rw [Finset.sum_pair (by norm_num : (-1 : ℝ) ≠ 1)]
      have hi1 : ∫ x in voronoiRegion α (-1), ‖x - (-1)‖ ^ 2 ∂P = 1 / 3 := by
        rw [hVm1, setIntegral_threeDirac _ measurableSet_Iic]
        simp only [Set.indicator_apply, Set.mem_Iic]
        norm_num
      have hi2 : ∫ x in voronoiRegion α 1, ‖x - 1‖ ^ 2 ∂P = 1 / 3 := by
        rw [hV1, setIntegral_threeDirac _ measurableSet_Ici]
        simp only [Set.indicator_apply, Set.mem_Ici]
        norm_num
      rw [hi1, hi2]
      norm_num
    rw [hsum_eq, hdist_α]
    norm_num
  exact ⟨isProbabilityMeasure_threeDirac, integrable_threeDirac _, two_le_support_encard_threeDirac,
    hnot_opt, hVm1, hfront, hP_front, by rw [hP_front]; norm_num, hP_inter,
    by rw [hP_inter]; norm_num, havg_eq, by rw [havg_eq]; norm_num, hsum_ne⟩

end SharpnessWitnesses

end ProbabilityTheory

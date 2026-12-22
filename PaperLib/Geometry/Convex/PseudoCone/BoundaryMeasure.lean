module

public import PaperLib.Geometry.Convex.SmoothBody
public import PaperLib.Geometry.Euclidean.MedialAxis
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Boundary Hausdorff Measure Monotonicity, Cylinder Bounds, and Conical Differentiability

Reusable finite-dimensional Euclidean Hausdorff measure and convex-analysis lemmas over
`Mathlib`, `TauCeti`, and `PaperLib`:

- **Boundary Hausdorff measure monotonicity**: `1`-Lipschitz nearest-point projection onto closed
  convex sets (`Convex.lipschitzWith_one_nearestPointProj`), subset/fiber boundary projection
  (`Convex.frontier_inter_subset_nearestPointProj_image`), and
  $\mathcal{H}^{\dim E - 1}(\partial A) \le \mathcal{H}^{\dim E - 1}(\partial B)$ for nested
  convex bodies with $\mathrm{int}(A) \neq \emptyset$
  (`Convex.euclideanHausdorffMeasure_frontier_mono`), plus submodule, orthogonal-hyperplane, and
  hyperplane-slice variants.
- **Cylinder & product Hausdorff measure upper bounds**:
  $\mathcal{H}^{d+1}(A + [a, b] v) \le C_d (b - a + 1) \mathcal{H}^d(A)$ for $\|v\| \le 1$ and
  $a \le b$ (`Convex.euclideanHausdorffMeasure_vadd_Icc_le`), with sharp `ENNReal.ofReal (b - a)`
  refinements for $a < b$ and $\mathcal{H}^d(A) < \infty$.
- **Cone-slice homogeneity & hyperplane section integrals**: radial scaling of $\mathcal{H}^d$ and
  hyperplane slice Cavalieri formulas.
- **Almost-everywhere differentiability & conical polar transfer**: a.e. differentiability of convex
  and concave functions on open sets and transfer along rays to `volume.toSphere`.
- **Nontrivial Euclidean witnesses** on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Convex.lipschitzWith_one_nearestPointProj`,
  `Convex.frontier_inter_subset_nearestPointProj_image`,
  `Convex.euclideanHausdorffMeasure_frontier_inter_le`,
  `Convex.euclideanHausdorffMeasure_frontier_mono`.
- `Convex.euclideanHausdorffMeasure_frontier_submodule_mono`,
  `Convex.euclideanHausdorffMeasure_frontier_orthogonal_mono`,
  `Convex.frontier_inter_inner_eq_eq_image`,
  `Convex.euclideanHausdorffMeasure_frontier_inter_inner_eq_mono`.
- `Convex.vadd_Icc_smul_singleton_eq_image`, `Convex.hausdorffMeasure_prod_Icc_le`,
  `Convex.euclideanHausdorffMeasure_vadd_Icc_le_of_lt`,
  `Convex.euclideanHausdorffMeasure_vadd_Icc_le_of_ne_top`,
  `Convex.euclideanHausdorffMeasure_vadd_Icc_le`.
- `Convex.euclideanHausdorffMeasure_smul_pos`, `Convex.euclideanHausdorffMeasure_coneSlice_smul`,
  `Convex.euclideanHausdorffMeasure_coneSlice_inner_eq_smul`,
  `Convex.volume_hyperplaneSection_eq_euclideanHausdorffMeasure`,
  `Convex.volume_sep_inner_mem_eq_lintegral_hausdorff`,
  `Convex.volume_sep_inner_gt_eq_lintegral_hausdorff`.
- `ConvexOn.ae_differentiableAt`, `ConcaveOn.ae_differentiableAt_of_mem_interior`,
  `ConcaveOn.ae_differentiableAt_of_mem`, `ConcaveOn.ae_differentiableAt`,
  `Convex.differentiableAt_of_smul_pos_of_homogeneous`,
  `Convex.ae_toSphere_differentiableAt_of_homogeneous`,
  `Convex.ae_toSphere_differentiableAt_of_convexOn_homogeneous`,
  `Convex.ae_toSphere_differentiableAt_of_concaveOn_homogeneous`.
- `Convex.euclideanHausdorffMeasure_frontier_closedBall_finTwo_ennreal`,
  `Convex.strict_boundary_mono_euclideanFinTwo`, `Convex.cylinder_segment_measure_euclideanFinTwo`,
  `Convex.absCoordZeroEuclideanFinTwo`, `Convex.absCoordZeroEuclideanFinTwo_def`,
  `Convex.convexOn_absCoordZeroEuclideanFinTwo`, `Convex.absCoordZeroEuclideanFinTwo_smul_pos`,
  `Convex.ae_toSphere_differentiableAt_absCoordZero`,
  `Convex.not_differentiableAt_absCoordZero_unitVecOne`.

## References

* Vu Trung Hieu, Akiko Takeda, *Computing local minimizers in polynomial optimization under
  genericity conditions*, arXiv:2311.00838 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open MeasureTheory Measure Metric Set Filter Module Function TauCeti
open scoped Topology ENNReal NNReal RealInnerProductSpace Pointwise

namespace Convex

/-! ### Section 1: Nearest-point projection and boundary Hausdorff measure monotonicity -/

section BoundaryMonotonicity

private lemma lipschitzWith_euclideanHausdorffMeasure_image_le {X Y : Type*}
    [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) (d : ℕ) (s : Set X) :
    μHE[d] (f '' s) ≤ (K : ℝ≥0∞) ^ d * μHE[d] s := by
  simp only [euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul]
  have hraw : μH[(d : ℝ)] (f '' s) ≤ (K : ℝ≥0∞) ^ d * μH[(d : ℝ)] s := by
    simpa [ENNReal.rpow_natCast] using hf.hausdorffMeasure_image_le (Nat.cast_nonneg d) s
  rw [mul_left_comm]; gcongr

section HilbertProj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For any nonempty closed convex subset `C` of a Hilbert space, the nearest-point projection
`Metric.nearestPointProj C` is `1`-Lipschitz. -/
theorem lipschitzWith_one_nearestPointProj [CompleteSpace E] {C : Set E} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) :
    LipschitzWith 1 (Metric.nearestPointProj C) := by
  have hunp := Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv
  have hmem : ∀ z : E, Metric.nearestPointProj C z ∈ C ∧
      ∀ q ∈ C, ⟪z - Metric.nearestPointProj C z, q - Metric.nearestPointProj C z⟫ ≤ 0 :=
    fun z ↦ (Metric.mem_metricProjSet_iff_inner_le_zero hC_conv).mp
      (Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet (hunp ▸ mem_univ z))
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  set p := Metric.nearestPointProj C x; set q := Metric.nearestPointProj C y
  obtain ⟨hpC, hp_in⟩ := hmem x; obtain ⟨hqC, hq_in⟩ := hmem y
  have hsub_id : ⟪p - q, p - q⟫ = ⟪x - y, p - q⟫ + ⟪x - p, q - p⟫ + ⟪y - q, p - q⟫ := by
    rw [show q - p = -(p - q) by abel, inner_neg_right]
    nth_rw 1 [show p - q = (x - y) - (x - p) + (y - q) by abel]
    rw [inner_add_left, inner_sub_left]; ring
  have hnorm_sq : ‖p - q‖ ^ 2 ≤ ‖x - y‖ * ‖p - q‖ := by
    rw [← real_inner_self_eq_norm_sq, hsub_id]
    linarith [real_inner_le_norm (x - y) (p - q), hp_in q hqC, hq_in p hpC]
  rcases eq_or_lt_of_le (norm_nonneg (p - q)) with h0 | hpos
  · exact h0 ▸ norm_nonneg _
  · exact le_of_mul_le_mul_right (by simpa [sq] using hnorm_sq) hpos

/-- For nested convex bodies `A ⊆ B` in a complete real inner product space with
`interior A` nonempty, every subset `S ⊆ frontier A` is contained in the `nearestPointProj A`-image
of `(frontier B \ A) ∪ (frontier B ∩ S)`. -/
theorem frontier_inter_subset_nearestPointProj_image [CompleteSpace E] {A B : ConvexBody E}
    (hAB : (A : Set E) ⊆ B) (hInt : (interior (A : Set E)).Nonempty)
    {S : Set E} (hS : S ⊆ frontier (A : Set E)) :
    S ⊆ Metric.nearestPointProj (A : Set E) ''
      ((frontier (B : Set E) \ (A : Set E)) ∪ (frontier (B : Set E) ∩ S)) := by
  have hunp := Metric.unpSet_eq_univ_of_isClosed_convex A.nonempty A.isClosed A.convex
  intro x hxS
  have hxFr : x ∈ frontier (A : Set E) := hS hxS
  have hxA : x ∈ (A : Set E) := A.isClosed.closure_eq ▸ frontier_subset_closure hxFr
  have hxB : x ∈ (B : Set E) := hAB hxA
  by_cases hxFrB : x ∈ frontier (B : Set E)
  · exact ⟨x, Or.inr ⟨hxFrB, hxS⟩, Metric.nearestPointProj_of_mem hxA⟩
  · have hxIntB : x ∈ interior (B : Set E) := by_contra fun h ↦ hxFrB ⟨subset_closure hxB, h⟩
    obtain ⟨u, hu⟩ := A.exists_isOuterNormal hInt hxFr
    set T : Set ℝ := {t : ℝ | 0 ≤ t ∧ x + t • u ∈ (B : Set E)}
    have hT_ne : T.Nonempty := ⟨0, le_rfl, by simpa using hxB⟩
    have hT_bdd : BddAbove T := by
      obtain ⟨R, hR⟩ := B.isBounded.subset_closedBall 0
      refine ⟨R + ‖x‖, fun t ht ↦ ?_⟩
      have hmem : ‖x + t • u‖ ≤ R := mem_closedBall_zero_iff.mp (hR ht.2)
      have hnorm_t : t = ‖(x + t • u) - x‖ := by
        rw [add_sub_cancel_left, norm_smul, hu.norm_eq_one, mul_one, Real.norm_of_nonneg ht.1]
      linarith [norm_sub_le (x + t • u) x]
    have hT_closed : IsClosed T := isClosed_Ici.inter
      (B.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const)))
    set t₀ : ℝ := sSup T
    have ht₀_mem : t₀ ∈ T := hT_closed.csSup_mem hT_ne hT_bdd
    have ht₀_pos : 0 < t₀ := by
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxIntB)
      refine lt_of_lt_of_le (half_pos hδ_pos) (le_csSup hT_bdd ⟨(half_pos hδ_pos).le, hδ_ball ?_⟩)
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu.norm_eq_one, mul_one,
        Real.norm_of_nonneg (half_pos hδ_pos).le]
      exact half_lt_self hδ_pos
    set y : E := x + t₀ • u
    have hy_notIntB : y ∉ interior (B : Set E) := fun hyInt ↦ by
      obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hyInt)
      have hmemT : t₀ + ε / 2 ∈ T := ⟨by linarith, hε_ball (by
        rw [mem_ball, dist_eq_norm, show x + (t₀ + ε / 2) • u - y = (ε / 2) • u by
          simp only [y, add_smul]; abel,
          norm_smul, hu.norm_eq_one, mul_one, Real.norm_of_nonneg (half_pos hε_pos).le]
        exact half_lt_self hε_pos)⟩
      linarith [le_csSup hT_bdd hmemT, half_pos hε_pos]
    have hy_notA : y ∉ (A : Set E) := fun hyA ↦ by
      have heq : ⟪u, y⟫ = ⟪u, x⟫ + t₀ := by
        simp [y, inner_add_right, real_inner_smul_right, hu.norm_eq_one]
      linarith [hu.inner_le hyA]
    refine ⟨y, Or.inl ⟨⟨subset_closure ht₀_mem.2, hy_notIntB⟩, hy_notA⟩, ?_⟩
    refine (Metric.eq_nearestPointProj_of_mem_unpSet (hunp ▸ mem_univ y) ?_).symm
    rw [Metric.mem_metricProjSet_iff_inner_le_zero A.convex]
    refine ⟨hxA, fun z hzA ↦ ?_⟩
    rw [show y - x = t₀ • u by simp [y], real_inner_smul_left, inner_sub_right]
    exact mul_nonpos_of_nonneg_of_nonpos ht₀_pos.le (sub_nonpos.mpr (hu.inner_le hzA))

/-- For a closed convex set `K ⊆ E`, unit vector `v`, and hyperplane `{x | ⟪x, v⟫ = c}` meeting
`interior K`, the ambient boundary slice `frontier K ∩ {x | ⟪x, v⟫ = c}` is the isometric image
of the relative boundary in `(ℝ ∙ v)ᗮ` under `y ↦ c • v + y`. -/
theorem frontier_inter_inner_eq_eq_image {K : Set E} (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) {v : E} (hv : ‖v‖ = 1) (c : ℝ)
    (hInt : ∃ z ∈ interior K, ⟪z, v⟫ = c) :
    frontier K ∩ {x : E | ⟪x, v⟫ = c} =
      (fun y : (ℝ ∙ v)ᗮ ↦ c • v + (y : E)) ''
        frontier ((fun y : (ℝ ∙ v)ᗮ ↦ c • v + (y : E)) ⁻¹' K) := by
  set φ : (ℝ ∙ v)ᗮ → E := fun y ↦ c • v + (y : E)
  have hφ_cont : Continuous φ := continuous_const.add continuous_subtypeVal
  have horth : ∀ w : E, ⟪w, v⟫ = c → w - c • v ∈ (ℝ ∙ v)ᗮ := fun w hwc ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hv, hwc]; ring
  obtain ⟨z, hzInt, hzc⟩ := hInt
  let z₀ : (ℝ ∙ v)ᗮ := ⟨z - c • v, horth z hzc⟩
  ext x
  refine ⟨fun ⟨hxFr, hxc⟩ ↦ ?_, ?_⟩
  · let y : (ℝ ∙ v)ᗮ := ⟨x - c • v, horth x hxc⟩
    have hy_coe : c • v + (y : E) = x := by simp [y]
    have hy_mem : y ∈ φ ⁻¹' K := by
      change c • v + (y : E) ∈ K; rw [hy_coe]
      exact hK_closed.closure_eq ▸ frontier_subset_closure hxFr
    refine ⟨y, ⟨subset_closure hy_mem, fun hyInt ↦ hxFr.2 ?_⟩, hy_coe⟩
    rcases eq_or_ne x z with rfl | hxz
    · exact hzInt
    · obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hyInt)
      have hyz_pos : 0 < ‖y - z₀‖ := norm_pos_iff.mpr fun h0 ↦ hxz (sub_eq_zero.mp (by
        have hcoe : (y : E) - (z₀ : E) = 0 := congrArg Subtype.val h0
        dsimp only [y, z₀] at hcoe; simpa using hcoe))
      set t : ℝ := (ε / 2) / ‖y - z₀‖
      have ht_pos : 0 < t := div_pos (half_pos hε_pos) hyz_pos
      let y' : (ℝ ∙ v)ᗮ := y + t • (y - z₀)
      have hy'_K : φ y' ∈ K := hε_ball (by
        rw [mem_ball, dist_eq_norm, show y' - y = t • (y - z₀) by simp only [y']; abel,
          norm_smul, Real.norm_of_nonneg ht_pos.le, div_mul_cancel₀ _ hyz_pos.ne']
        exact half_lt_self hε_pos)
      have hyz : ((y - z₀ : (ℝ ∙ v)ᗮ) : E) = x - z := by
        rw [Submodule.coe_sub]; dsimp only [y, z₀]; abel
      have h1t : (1 + t) ≠ 0 := by positivity
      have hcomb : (1 / (1 + t)) • φ y' + (t / (1 + t)) • z = x := by
        have hφ_y' : φ y' = x + t • (x - z) := by
          simp only [φ, y', Submodule.coe_add, Submodule.coe_smul_of_tower, hyz, ← add_assoc,
            hy_coe]
        rw [hφ_y', smul_add, smul_smul, smul_sub,
          show (1 / (1 + t)) • x + ((1 / (1 + t) * t) • x - (1 / (1 + t) * t) • z) +
            (t / (1 + t)) • z = (1 / (1 + t) + t / (1 + t)) • x by
            rw [show 1 / (1 + t) * t = t / (1 + t) by ring, add_smul]; abel,
          ← add_div, div_self h1t, one_smul]
      exact hcomb ▸ hK_conv.combo_self_interior_mem_interior hy'_K hzInt
        (by positivity) (by positivity) (by rw [← add_div, div_self h1t])
  · rintro ⟨y, hyFr, rfl⟩
    have hy0 : ⟪(y : E), v⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
    have hy_pre : y ∈ φ ⁻¹' K :=
      (hK_closed.preimage hφ_cont).closure_eq ▸ frontier_subset_closure hyFr
    refine ⟨⟨subset_closure hy_pre, fun hxInt ↦ hyFr.2 ?_⟩,
      by simp [φ, inner_add_left, real_inner_smul_left, hv, hy0]⟩
    exact interior_maximal (preimage_mono interior_subset) (isOpen_interior.preimage hφ_cont) hxInt

end HilbertProj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For nested convex bodies `A ⊆ B` with `interior A` nonempty and any subset `S ⊆ frontier A`,
`μHE[d] S ≤ μHE[d] ((frontier B \ A) ∪ (frontier B ∩ S))` for every dimension `d : ℕ`. -/
theorem euclideanHausdorffMeasure_frontier_inter_le {A B : ConvexBody E}
    (hAB : (A : Set E) ⊆ B) (hInt : (interior (A : Set E)).Nonempty)
    (d : ℕ) {S : Set E} (hS : S ⊆ frontier (A : Set E)) :
    μHE[d] S ≤ μHE[d] ((frontier (B : Set E) \ (A : Set E)) ∪ (frontier (B : Set E) ∩ S)) := by
  set T : Set E := (frontier (B : Set E) \ (A : Set E)) ∪ (frontier (B : Set E) ∩ S)
  calc
    μHE[d] S ≤ μHE[d] (Metric.nearestPointProj (A : Set E) '' T) :=
      measure_mono (frontier_inter_subset_nearestPointProj_image hAB hInt hS)
    _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) ^ d * μHE[d] T := lipschitzWith_euclideanHausdorffMeasure_image_le
      (lipschitzWith_one_nearestPointProj A.nonempty A.isClosed A.convex) d T
    _ = μHE[d] T := by simp

/-- **Monotonicity of boundary Hausdorff measure for convex bodies**: if `A ⊆ B` are convex
bodies in a finite-dimensional real inner product space and `interior A` is nonempty, then
`μHE[finrank ℝ E - 1] (frontier A) ≤ μHE[finrank ℝ E - 1] (frontier B)`. -/
theorem euclideanHausdorffMeasure_frontier_mono {A B : ConvexBody E}
    (hAB : (A : Set E) ⊆ B) (hInt : (interior (A : Set E)).Nonempty) :
    μHE[finrank ℝ E - 1] (frontier (A : Set E)) ≤
      μHE[finrank ℝ E - 1] (frontier (B : Set E)) :=
  (euclideanHausdorffMeasure_frontier_inter_le hAB hInt (finrank ℝ E - 1) Subset.rfl).trans
    (measure_mono (union_subset sdiff_subset inter_subset_left))

/-- Submodule version of boundary Hausdorff measure monotonicity for convex bodies inside any
linear submodule `S : Submodule ℝ E`. -/
theorem euclideanHausdorffMeasure_frontier_submodule_mono (S : Submodule ℝ E)
    {A B : ConvexBody S} (hAB : (A : Set S) ⊆ B) (hInt : (interior (A : Set S)).Nonempty) :
    μHE[finrank ℝ S - 1] (frontier (A : Set S)) ≤
      μHE[finrank ℝ S - 1] (frontier (B : Set S)) :=
  euclideanHausdorffMeasure_frontier_mono hAB hInt

/-- Orthogonal-hyperplane version of boundary Hausdorff measure monotonicity for convex bodies in
`(ℝ ∙ v)ᗮ`, indexed by `finrank ℝ E - 2`. -/
theorem euclideanHausdorffMeasure_frontier_orthogonal_mono {v : E} (hv : v ≠ 0)
    {A B : ConvexBody (ℝ ∙ v)ᗮ} (hAB : (A : Set (ℝ ∙ v)ᗮ) ⊆ B)
    (hInt : (interior (A : Set (ℝ ∙ v)ᗮ)).Nonempty) :
    μHE[finrank ℝ E - 2] (frontier (A : Set (ℝ ∙ v)ᗮ)) ≤
      μHE[finrank ℝ E - 2] (frontier (B : Set (ℝ ∙ v)ᗮ)) := by
  have hrank : finrank ℝ (ℝ ∙ v)ᗮ = finrank ℝ E - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
    rw [finrank_span_singleton hv] at hadd; omega
  rw [show finrank ℝ E - 2 = finrank ℝ (ℝ ∙ v)ᗮ - 1 by omega]
  exact euclideanHausdorffMeasure_frontier_mono hAB hInt

/-- **Monotonicity of hyperplane-slice boundary Hausdorff measure for closed convex sets**: if
`K ⊆ C` are closed convex sets in `E`, `‖v‖ = 1`, the slice `C ∩ {x | ⟪x, v⟫ = c}` is bounded,
and `{x | ⟪x, v⟫ = c}` meets `interior K`, then
`μHE[finrank ℝ E - 2] (frontier K ∩ {x | ⟪x, v⟫ = c}) ≤
  μHE[finrank ℝ E - 2] (frontier C ∩ {x | ⟪x, v⟫ = c})`. -/
theorem euclideanHausdorffMeasure_frontier_inter_inner_eq_mono
    {K C : Set E} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hKC : K ⊆ C)
    {v : E} (hv : ‖v‖ = 1) (c : ℝ)
    (hC_bdd : Bornology.IsBounded (C ∩ {x : E | ⟪x, v⟫ = c}))
    (hInt : ∃ z ∈ interior K, ⟪z, v⟫ = c) :
    μHE[finrank ℝ E - 2] (frontier K ∩ {x : E | ⟪x, v⟫ = c}) ≤
      μHE[finrank ℝ E - 2] (frontier C ∩ {x : E | ⟪x, v⟫ = c}) := by
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (hv ▸ one_ne_zero)
  set φ : (ℝ ∙ v)ᗮ → E := fun y ↦ c • v + (y : E)
  have hφ_iso : Isometry φ := TauCeti.isometry_smul_add_coe c
  have hconv_pre : ∀ S : Set E, Convex ℝ S → Convex ℝ (φ ⁻¹' S) :=
    fun S hS y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ by
      rw [mem_preimage]
      have hlin : φ (a • y₁ + b • y₂) = a • φ y₁ + b • φ y₂ := by
        simp only [φ, Submodule.coe_add, Submodule.coe_smul_of_tower, smul_add, ← smul_assoc,
          smul_eq_mul]
        calc
          c • v + (a • (y₁ : E) + b • (y₂ : E))
            = ((a * c) • v + (b * c) • v) + (a • (y₁ : E) + b • (y₂ : E)) := by
                rw [← add_smul, ← add_mul, hab, one_mul]
          _ = ((a * c) • v + a • (y₁ : E)) + ((b * c) • v + b • (y₂ : E)) := by abel
      exact hlin ▸ hS hy₁ hy₂ ha hb hab
  obtain ⟨z, hzInt, hzc⟩ := hInt
  let z₀ : (ℝ ∙ v)ᗮ := ⟨z - c • v, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hv, hzc]; ring⟩
  have hφz₀ : φ z₀ = z := by simp [φ, z₀]
  have hK_pre_ne : (φ ⁻¹' K).Nonempty := ⟨z₀, by simpa [hφz₀] using interior_subset hzInt⟩
  have hC_pre_bdd : Bornology.IsBounded (φ ⁻¹' C) := by
    obtain ⟨R, hR⟩ := hC_bdd.subset_closedBall 0
    refine isBounded_iff_forall_norm_le.mpr ⟨R + |c|, fun y hy ↦ ?_⟩
    have hy0 : ⟪(y : E), v⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
    have hmem : ‖φ y‖ ≤ R := mem_closedBall_zero_iff.mp (hR ⟨hy, by
      simp [φ, inner_add_left, real_inner_smul_left, hv, hy0]⟩)
    have htri : ‖(y : E)‖ ≤ ‖φ y‖ + ‖c • v‖ := by
      rw [show (y : E) = φ y - c • v by simp [φ]]; exact norm_sub_le _ _
    change ‖(y : E)‖ ≤ R + |c|
    linarith [show ‖c • v‖ = |c| by rw [norm_smul, hv, mul_one, Real.norm_eq_abs]]
  have hC_pre_comp : IsCompact (φ ⁻¹' C) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨hC_closed.preimage hφ_iso.continuous, hC_pre_bdd⟩
  let AK : ConvexBody (ℝ ∙ v)ᗮ := ⟨φ ⁻¹' K, hconv_pre K hK_conv,
    IsCompact.of_isClosed_subset hC_pre_comp (hK_closed.preimage hφ_iso.continuous)
      (preimage_mono hKC), hK_pre_ne⟩
  let BC : ConvexBody (ℝ ∙ v)ᗮ :=
    ⟨φ ⁻¹' C, hconv_pre C hC_conv, hC_pre_comp, hK_pre_ne.mono (preimage_mono hKC)⟩
  have hInt_pre : (interior (AK : Set (ℝ ∙ v)ᗮ)).Nonempty :=
    ⟨z₀, interior_maximal (preimage_mono interior_subset)
      (isOpen_interior.preimage hφ_iso.continuous)
      (by simpa [hφz₀] using hzInt)⟩
  rw [frontier_inter_inner_eq_eq_image hK_closed hK_conv hv c ⟨z, hzInt, hzc⟩,
    frontier_inter_inner_eq_eq_image hC_closed hC_conv hv c ⟨z, interior_mono hKC hzInt, hzc⟩,
    hφ_iso.euclideanHausdorffMeasure_image, hφ_iso.euclideanHausdorffMeasure_image]
  exact euclideanHausdorffMeasure_frontier_orthogonal_mono hv_ne
    (show (AK : Set (ℝ ∙ v)ᗮ) ⊆ BC from preimage_mono hKC) hInt_pre

end BoundaryMonotonicity

/-! ### Section 2: Cylinder and product Hausdorff measure upper bounds -/

section CylinderMeasure

/-- Set identity rewriting `A +ᵥ (Set.Icc a b • ({v} : Set E))` as the image of `A ×ˢ Set.Icc a b`
under `(x, t) ↦ x + t • v`. -/
theorem vadd_Icc_smul_singleton_eq_image {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Set E) (a b : ℝ) (v : E) :
    A +ᵥ (Set.Icc a b • ({v} : Set E)) =
      (fun p : E × ℝ ↦ p.1 + p.2 • v) '' (A ×ˢ Set.Icc a b) := by
  ext z
  rw [Set.mem_vadd]
  constructor
  · rintro ⟨x, hx, _, ⟨t, ht, _, rfl, rfl⟩, rfl⟩; exact ⟨(x, t), ⟨hx, ht⟩, rfl⟩
  · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩; exact ⟨x, hx, t • v, ⟨t, ht, v, rfl, rfl⟩, rfl⟩

private def dyadicInterval (a L : ℝ) (M k : ℕ) : Set ℝ :=
  if k < M then Set.Icc (a + (k : ℝ) * (L / M)) (a + ((k : ℝ) + 1) * (L / M)) else ∅

private lemma Icc_subset_iUnion_dyadicInterval {a b L : ℝ} (hL : L = b - a) (hab : a < b)
    {M : ℕ} (hM : 0 < M) :
    Set.Icc a b ⊆ ⋃ k : ℕ, dyadicInterval a L M k := by
  intro y hy
  have hstep_pos : 0 < L / M := div_pos (hL ▸ sub_pos.mpr hab) (Nat.cast_pos.mpr hM)
  set q : ℝ := (y - a) / (L / M)
  have hq_nonneg : 0 ≤ q := div_nonneg (sub_nonneg.mpr hy.1) hstep_pos.le
  set k : ℕ := min (Nat.floor q) (M - 1)
  have hk_lt : k < M := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hM zero_lt_one)
  refine mem_iUnion.mpr ⟨k, ?_⟩
  simp only [dyadicInterval, hk_lt, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (min_le_left (Nat.floor q) (M - 1))).trans (Nat.floor_le hq_nonneg))
      hstep_pos.le
    rw [div_mul_cancel₀ _ hstep_pos.ne'] at hmul; linarith
  · by_cases hfl : Nat.floor q ≤ M - 1
    · have hk_eq : k = Nat.floor q := min_eq_left hfl
      have hmul := mul_le_mul_of_nonneg_right (hk_eq ▸ Nat.lt_floor_add_one q).le hstep_pos.le
      rw [div_mul_cancel₀ _ hstep_pos.ne'] at hmul; linarith
    · have hk_eq : k = M - 1 := min_eq_right (by omega)
      have hk1 : (k : ℝ) + 1 = M := by rw [hk_eq, Nat.cast_sub hM]; simp
      rw [hk1, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hM.ne'), hL]; linarith [hy.2]

private lemma ediam_dyadicInterval_le (a L : ℝ) (M k : ℕ) :
    ediam (dyadicInterval a L M k) ≤ ENNReal.ofReal (L / M) := by
  by_cases hk : k < M
  · simp only [dyadicInterval, hk, ↓reduceIte, Real.ediam_Icc]
    exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
  · simp [dyadicInterval, hk]

private lemma ediam_prod_le {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (s : Set X) (u : Set Y) :
    ediam (s ×ˢ u) ≤ max (ediam s) (ediam u) := by
  rw [Metric.ediam_le_iff]
  rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩
  rw [Prod.edist_eq]
  exact max_le_max (Metric.edist_le_ediam_of_mem hx₁ hx₂) (Metric.edist_le_ediam_of_mem hy₁ hy₂)

private lemma tsum_dyadicInterval_le {E : Type*} [NormedAddCommGroup E]
    (a L : ℝ) (M : ℕ) (s : Set E) {h : ℝ≥0∞}
    (hs : ediam s ≤ h) (hstep : ∀ k, ediam (dyadicInterval a L M k) ≤ h) (d : ℕ) :
    (∑' k : ℕ, ⨆ _ : (s ×ˢ dyadicInterval a L M k).Nonempty,
      ediam (s ×ˢ dyadicInterval a L M k) ^ ((d + 1 : ℕ) : ℝ)) ≤ (M : ℝ≥0∞) * h ^ (d + 1) := by
  have hsupp : ∀ k : ℕ, k ∉ Finset.range M →
      (⨆ _ : (s ×ˢ dyadicInterval a L M k).Nonempty,
        ediam (s ×ˢ dyadicInterval a L M k) ^ ((d + 1 : ℕ) : ℝ)) = 0 := fun k hk ↦ by
    have hemp : dyadicInterval a L M k = ∅ := by
      simp [dyadicInterval, not_lt.mp (Finset.mem_range.not.mp hk)]
    simp [hemp]
  rw [tsum_eq_sum hsupp]
  calc
    (∑ k ∈ Finset.range M, ⨆ _ : (s ×ˢ dyadicInterval a L M k).Nonempty,
        ediam (s ×ˢ dyadicInterval a L M k) ^ ((d + 1 : ℕ) : ℝ))
      ≤ ∑ _k ∈ Finset.range M, h ^ (d + 1) := Finset.sum_le_sum fun k _ ↦ iSup_le fun _ ↦ by
          rw [ENNReal.rpow_natCast]
          exact pow_le_pow_left ((ediam_prod_le _ _).trans (max_le hs (hstep k))) (d + 1)
    _ = (M : ℝ≥0∞) * h ^ (d + 1) := by simp

private lemma exists_small_delta_prod_Icc {L : ℝ} {μ R C : ℝ≥0∞}
    (hμ_top : μ ≠ ∞) (hR : 0 < R) (hC : ENNReal.ofReal L * μ < C) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ENNReal.ofReal δ ≤ R ∧
      ENNReal.ofReal (L + δ) * μ + ENNReal.ofReal ((L + 2) * δ) < C := by
  have hlim : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (L + δ) * μ +
      ENNReal.ofReal ((L + 2) * δ)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal L * μ)) := by
    simpa using ((ENNReal.Tendsto.mul ((ENNReal.continuous_ofReal.comp
      (continuous_const.add continuous_id)).tendsto 0) (Or.inr hμ_top) tendsto_const_nhds
      (Or.inr ENNReal.ofReal_ne_top)).add ((ENNReal.continuous_ofReal.comp
      (continuous_const.mul continuous_id)).tendsto 0)).mono_left nhdsWithin_le_nhds
  have hev2 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ENNReal.ofReal δ ≤ R := by
    rcases eq_or_ne R ∞ with rfl | hR_top
    · exact Eventually.of_forall fun _ ↦ le_top
    · exact (eventually_nhdsWithin_of_eventually_nhds
        (Iio_mem_nhds (ENNReal.toReal_pos hR.ne' hR_top))).mono
        fun _ h ↦ ENNReal.ofReal_le_of_le_toReal h.le
  obtain ⟨δ, h1, h2, h3, h4⟩ := (eventually_mem_nhdsWithin.and
    ((hlim.eventually (gt_mem_nhds hC)).and
      ((eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds zero_lt_one)).and hev2))).exists
  exact ⟨δ, h1, h3, h4, h2⟩

private lemma tsum_dyadicInterval_term_le {E : Type*} [NormedAddCommGroup E]
    (d : ℕ) (a L δ : ℝ) (hL_pos : 0 < L) (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (s : Set E) (hs_diam : ediam s ≤ ENNReal.ofReal δ) (n : ℕ) {r : ℝ} {M : ℕ}
    (hr_eq : r = max (ediam s).toReal (if d = 0 then δ else δ * (1 / 2) ^ (n + 2)))
    (hM_eq : M = Nat.ceil (L / r)) (hr_pos : 0 < r) (hr_le_δ : r ≤ δ)
    (hstep_le : ∀ k, ediam (dyadicInterval a L M k) ≤ ENNReal.ofReal r) :
    (∑' k : ℕ, ⨆ _ : (s ×ˢ dyadicInterval a L M k).Nonempty,
      ediam (s ×ˢ dyadicInterval a L M k) ^ ((d + 1 : ℕ) : ℝ)) ≤
    ENNReal.ofReal (L + δ) * (⨆ _ : s.Nonempty, ediam s ^ (d : ℝ)) +
      ENNReal.ofReal ((L + 1) * δ) * (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
  by_cases hne : s.Nonempty
  · have hne_top : ediam s ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs_diam
    have hdiam_le : ediam s ≤ ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_toReal hne_top, hr_eq]
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    refine (tsum_dyadicInterval_le a L M s hdiam_le hstep_le d).trans ?_
    have hMr : (M : ℝ) * r ≤ L + δ := by
      have hmul := mul_le_mul_of_nonneg_right
        (hM_eq ▸ Nat.ceil_lt_add_one (div_pos hL_pos hr_pos).le).le hr_pos.le
      rw [add_mul, div_mul_cancel₀ _ hr_pos.ne', one_mul] at hmul; linarith
    rw [← ENNReal.ofReal_pow hr_pos.le, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hpow_split : (M : ℝ) * r ^ (d + 1) ≤ (L + δ) * r ^ d := by
      rw [pow_succ', ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hMr (pow_nonneg hr_pos.le d)
    refine (ENNReal.ofReal_le_ofReal hpow_split).trans ?_
    by_cases hd0 : d = 0
    · subst hd0
      simp only [pow_zero, mul_one, CharP.cast_eq_zero, ENNReal.rpow_zero]
      rw [ciSup_pos hne, mul_one]; exact le_self_add
    · set u₀ : ℝ := (ediam s).toReal
      set v₀ : ℝ := δ * (1 / 2) ^ (n + 2)
      have hr_pow : r ^ d ≤ u₀ ^ d + v₀ ^ d := by
        rw [show r = max u₀ v₀ by simp [hr_eq, hd0, u₀, v₀]]
        rcases le_total u₀ v₀ with huv | huv
        · rw [max_eq_right huv]
          exact le_add_of_nonneg_left (pow_nonneg ENNReal.toReal_nonneg d)
        · rw [max_eq_left huv]
          exact le_add_of_nonneg_right (pow_nonneg (by positivity) d)
      have hv₀_pow : v₀ ^ d ≤ v₀ := by
        have hv₀_le_one : v₀ ≤ 1 :=
          (mul_le_of_le_one_right hδ_pos.le (pow_le_one₀ (by norm_num) (by norm_num))).trans
            hδ_le_one
        simpa using pow_le_pow_of_le_one (by positivity) hv₀_le_one
          (Nat.one_le_iff_ne_zero.mpr hd0)
      have hreal_bound : (L + δ) * r ^ d ≤
          (L + δ) * u₀ ^ d + ((L + 1) * δ) * (1 / 2) ^ (n + 1) := by
        have h1 : (L + δ) * r ^ d ≤ (L + δ) * u₀ ^ d + (L + δ) * v₀ := by nlinarith
        have hhalf : v₀ ≤ δ * (1 / 2) ^ (n + 1) := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hδ_pos.le
        have h2 : (L + δ) * v₀ ≤ (L + 1) * (δ * (1 / 2) ^ (n + 1)) :=
          mul_le_mul (by linarith) hhalf (by positivity) (by linarith)
        nlinarith
      refine (ENNReal.ofReal_le_ofReal hreal_bound).trans ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      refine add_le_add ?_ ?_
      · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
          ← ENNReal.rpow_natCast, ENNReal.ofReal_toReal hne_top, ciSup_pos hne]
      · have hhalf_coe : ENNReal.ofReal (1 / 2) = (1 / 2 : ℝ≥0∞) := by
          rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, ← one_div]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), hhalf_coe]
  · have hemp : ∀ k : ℕ, ¬ (s ×ˢ dyadicInterval a L M k).Nonempty :=
      fun k ⟨⟨x, _⟩, hx, _⟩ ↦ hne ⟨x, hx⟩
    simp only [tsum_congr fun k ↦ (iSup_neg (hemp k)).trans bot_eq_zero, tsum_zero, zero_le]

/-- On the product `E × ℝ` equipped with Mathlib's supremum metric, the `(d + 1)`-dimensional raw
Hausdorff measure of a cylinder `A ×ˢ Set.Icc a b` with `a < b` satisfies
`μH[d + 1] (A ×ˢ Set.Icc a b) ≤ ENNReal.ofReal (b - a) * μH[d] A`. -/
theorem hausdorffMeasure_prod_Icc_le (d : ℕ) {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (A : Set E) {a b : ℝ} (hab : a < b) :
    μH[(d + 1 : ℕ)] (A ×ˢ Set.Icc a b) ≤ ENNReal.ofReal (b - a) * μH[d] A := by
  set L : ℝ := b - a
  have hL_pos : 0 < L := sub_pos.mpr hab
  by_cases hμ_top : μH[d] A = ∞
  · rw [hμ_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hL_pos).ne']; exact le_top
  rw [hausdorffMeasure_apply]
  refine iSup_le fun R ↦ iSup_le fun hR ↦ le_of_forall_gt_imp_ge_of_dense fun C hC ↦ ?_
  obtain ⟨δ, hδ_pos, hδ_le_one, hδR, hδC⟩ := exists_small_delta_prod_Icc hμ_top hR hC
  have hlt_inf : (⨅ (t : ℕ → Set E) (_ : A ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ ENNReal.ofReal δ),
        ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (d : ℝ)) <
      μH[d] A + ENNReal.ofReal (δ / (L + 1)) := by
    refine lt_of_le_of_lt ?_ (ENNReal.lt_add_right hμ_top
      (ENNReal.ofReal_pos.mpr (div_pos hδ_pos (by linarith))).ne')
    rw [hausdorffMeasure_apply]
    exact le_iSup₂ (f := fun r (_ : 0 < r) ↦ ⨅ (t : ℕ → Set E) (_ : A ⊆ ⋃ n, t n)
      (_ : ∀ n, ediam (t n) ≤ r), ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (d : ℝ))
      (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ_pos)
  obtain ⟨t, ht_diam, ht_cov, ht_sum⟩ := by simpa [iInf_lt_iff] using hlt_inf
  let r : ℕ → ℝ := fun n ↦ max (ediam (t n)).toReal (if d = 0 then δ else δ * (1 / 2) ^ (n + 2))
  have hr_pos : ∀ n, 0 < r n := fun n ↦
    lt_of_lt_of_le (by split_ifs <;> positivity) (le_max_right _ _)
  have hr_le_δ : ∀ n, r n ≤ δ := fun n ↦ max_le
    (ENNReal.toReal_le_of_le_ofReal hδ_pos.le (ht_diam n))
    (by split_ifs <;> [exact le_rfl;
      exact mul_le_of_le_one_right hδ_pos.le (pow_le_one₀ (by norm_num) (by norm_num))])
  let M : ℕ → ℕ := fun n ↦ Nat.ceil (L / r n)
  have hM_pos : ∀ n, 0 < M n := fun n ↦ Nat.ceil_pos.mpr (div_pos hL_pos (hr_pos n))
  have hstep_le : ∀ n k, ediam (dyadicInterval a L (M n) k) ≤ ENNReal.ofReal (r n) := fun n k ↦
    (ediam_dyadicInterval_le _ _ _ _).trans (ENNReal.ofReal_le_ofReal (by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (hM_pos n))]
      exact ((div_le_iff₀ (hr_pos n)).mp (Nat.le_ceil _)).trans_eq (mul_comm _ _)))
  let u : ℕ → Set (E × ℝ) := fun m ↦
    t (Nat.unpair m).1 ×ˢ dyadicInterval a L (M (Nat.unpair m).1) (Nat.unpair m).2
  refine iInf₂_le_of_le u ?_ <| iInf_le_of_le ?_ ?_
  · rintro ⟨x, y⟩ ⟨hxA, hyI⟩
    obtain ⟨n, hxn⟩ := mem_iUnion.mp (ht_cov hxA)
    obtain ⟨k, hyk⟩ := mem_iUnion.mp
      (Icc_subset_iUnion_dyadicInterval (rfl : L = b - a) hab (hM_pos n) hyI)
    exact mem_iUnion.mpr ⟨Nat.pair n k, by simp [u, hxn, hyk]⟩
  · intro m; set n := (Nat.unpair m).1
    exact ((ediam_prod_le _ _).trans (max_le_max (ht_diam n) (hstep_le n _))).trans
      ((max_le le_rfl (ENNReal.ofReal_le_ofReal (hr_le_δ n))).trans hδR)
  · have hterm_n := fun n ↦ tsum_dyadicInterval_term_le d a L δ hL_pos hδ_pos hδ_le_one (t n)
      (ht_diam n) n rfl rfl (hr_pos n) (hr_le_δ n) (hstep_le n)
    have hgeom : (∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + 1)) = 1 := by
      simp_rw [pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric]; norm_num
      rw [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
    have hsum_cast : (∑' n : ℕ, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (d : ℝ)) ≤
        μH[d] A + ENNReal.ofReal (δ / (L + 1)) := by
      simpa only [ENNReal.rpow_natCast] using ht_sum.le
    have hrem_le : ENNReal.ofReal (L + δ) * ENNReal.ofReal (δ / (L + 1)) +
        ENNReal.ofReal ((L + 1) * δ) ≤ ENNReal.ofReal ((L + 2) * δ) := by
      rw [← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (L + δ) * (δ / (L + 1)) ≤ (L + 1) * (δ / (L + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hδ_pos.le (by linarith))
      rw [mul_div_cancel₀ _ (by linarith)] at h1; nlinarith
    calc
      (∑' m : ℕ, ⨆ _ : (u m).Nonempty, ediam (u m) ^ ((d + 1 : ℕ) : ℝ))
        = ∑' n : ℕ, ∑' k : ℕ, ⨆ _ : (t n ×ˢ dyadicInterval a L (M n) k).Nonempty,
            ediam (t n ×ˢ dyadicInterval a L (M n) k) ^ ((d + 1 : ℕ) : ℝ) := by
          rw [(Nat.pairEquiv.tsum_eq _).symm, tsum_prod']
          exact tsum_congr fun n ↦ tsum_congr fun k ↦ by
            rw [show Nat.pairEquiv (n, k) = Nat.pair n k from rfl]; simp only [u, Nat.unpair_pair]
      _ ≤ ∑' n : ℕ, (ENNReal.ofReal (L + δ) * (⨆ _ : (t n).Nonempty, ediam (t n) ^ (d : ℝ)) +
            ENNReal.ofReal ((L + 1) * δ) * (1 / 2 : ℝ≥0∞) ^ (n + 1)) := tsum_le_tsum hterm_n
      _ = ENNReal.ofReal (L + δ) * (∑' n : ℕ, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (d : ℝ)) +
            ENNReal.ofReal ((L + 1) * δ) * (∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + 1)) := by
          rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ ≤ ENNReal.ofReal (L + δ) * μH[d] A +
            (ENNReal.ofReal (L + δ) * ENNReal.ofReal (δ / (L + 1)) +
              ENNReal.ofReal ((L + 1) * δ)) := by
          have h1 : ENNReal.ofReal (L + δ) *
              (∑' n : ℕ, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (d : ℝ)) +
              ENNReal.ofReal ((L + 1) * δ) * (∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + 1)) ≤
              ENNReal.ofReal (L + δ) * (μH[d] A + ENNReal.ofReal (δ / (L + 1))) +
              ENNReal.ofReal ((L + 1) * δ) * 1 := by rw [hgeom]; gcongr
          rwa [mul_add, mul_one, add_assoc] at h1
      _ ≤ ENNReal.ofReal (L + δ) * μH[d] A + ENNReal.ofReal ((L + 2) * δ) := by gcongr
      _ ≤ C := hδC.le

private noncomputable def cylinderScalarConst (d : ℕ) : ℝ≥0 :=
  (2 : ℝ≥0) ^ (d + 1) *
    (volume (ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) / 2 ^ (d + 1)).toNNReal *
    (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) / 2 ^ d).toNNReal⁻¹

/-- Sharp cylinder Hausdorff measure upper bound for `a < b`: for every `d : ℕ`, there exists a
constant `C : ℝ≥0` depending only on `d` such that for any real normed space `E`, any subset
`A : Set E`, any vector `v : E` with `‖v‖ ≤ 1`, and any `a < b`,
`μHE[d + 1] (A +ᵥ (Set.Icc a b • ({v} : Set E))) ≤ C * ENNReal.ofReal (b - a) * μHE[d] A`. -/
theorem euclideanHausdorffMeasure_vadd_Icc_le_of_lt (d : ℕ) :
    ∃ C : ℝ≥0, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [MeasurableSpace E] [BorelSpace E] (A : Set E) {v : E} (_ : ‖v‖ ≤ 1)
      {a b : ℝ}, a < b →
      μHE[(d + 1 : ℕ)] (A +ᵥ (Set.Icc a b • ({v} : Set E))) ≤
        C * ENNReal.ofReal (b - a) * μHE[d] A := by
  refine ⟨cylinderScalarConst d, fun {E} _ _ _ _ A v hv a b hab ↦ ?_⟩
  rw [vadd_Icc_smul_singleton_eq_image]
  let Φ : E × ℝ → E := fun p ↦ p.1 + p.2 • v
  have hΦ_lip : LipschitzWith 2 Φ := by
    rw [lipschitzWith_iff_dist_le_mul]; rintro ⟨x₁, t₁⟩ ⟨x₂, t₂⟩
    simp only [Φ, NNReal.coe_ofNat, dist_eq_norm]
    have h1 : ‖(x₁ + t₁ • v) - (x₂ + t₂ • v)‖ ≤ ‖x₁ - x₂‖ + |t₁ - t₂| * ‖v‖ := by
      rw [show (x₁ + t₁ • v) - (x₂ + t₂ • v) = (x₁ - x₂) + (t₁ - t₂) • v by rw [sub_smul]; abel,
        ← Real.norm_eq_abs, ← norm_smul]
      exact norm_add_le _ _
    have h2 : |t₁ - t₂| * ‖v‖ ≤ |t₁ - t₂| := mul_le_of_le_one_right (abs_nonneg _) hv
    have hmax : ‖(x₁, t₁) - (x₂, t₂)‖ = max ‖x₁ - x₂‖ |t₁ - t₂| := by
      rw [← dist_eq_norm (x₁, t₁) (x₂, t₂), Prod.dist_eq, dist_eq_norm, Real.dist_eq]
    linarith [le_max_left ‖x₁ - x₂‖ |t₁ - t₂|, le_max_right ‖x₁ - x₂‖ |t₁ - t₂|]
  set ω₁ := volume (ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) / 2 ^ (d + 1)
  set ω₀ := volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) / 2 ^ d
  have hω₀_ne : ω₀ ≠ 0 := EuclideanSpace.volume_ball_div_two_pow_ne_zero d
  have hω₀_top : ω₀ ≠ ∞ := EuclideanSpace.volume_ball_div_two_pow_ne_top d
  have hμ_eq : μHE[d] A = ω₀ * μH[d] A := by
    rw [TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure d]; rfl
  have hμ1_eq : μHE[(d + 1 : ℕ)] (Φ '' (A ×ˢ Set.Icc a b)) =
      ω₁ * μH[(d + 1 : ℕ)] (Φ '' (A ×ˢ Set.Icc a b)) := by
    rw [TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure (d + 1)]; rfl
  have hH_lip : μH[(d + 1 : ℕ)] (Φ '' (A ×ˢ Set.Icc a b)) ≤
      (2 : ℝ≥0∞) ^ (d + 1) * μH[(d + 1 : ℕ)] (A ×ˢ Set.Icc a b) := by
    have h0 := hΦ_lip.hausdorffMeasure_image_le (Nat.cast_nonneg (d + 1)) (A ×ˢ Set.Icc a b)
    rwa [ENNReal.rpow_natCast, ENNReal.coe_ofNat] at h0
  have hC_eq : ((cylinderScalarConst d : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (d + 1) * ω₁ * ω₀⁻¹ := by
    simp only [cylinderScalarConst, ω₁, ω₀, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat,
      ENNReal.coe_inv (ENNReal.toNNReal_ne_zero.mpr ⟨hω₀_ne, hω₀_top⟩),
      ENNReal.coe_toNNReal (EuclideanSpace.volume_ball_div_two_pow_ne_top (d + 1)),
      ENNReal.coe_toNNReal hω₀_top]
  rw [hμ1_eq, hμ_eq, hC_eq]
  calc ω₁ * μH[(d + 1 : ℕ)] (Φ '' (A ×ˢ Set.Icc a b))
      ≤ ω₁ * ((2 : ℝ≥0∞) ^ (d + 1) * μH[(d + 1 : ℕ)] (A ×ˢ Set.Icc a b)) := by gcongr
    _ ≤ ω₁ * ((2 : ℝ≥0∞) ^ (d + 1) * (ENNReal.ofReal (b - a) * μH[d] A)) := by
        gcongr; exact hausdorffMeasure_prod_Icc_le d A hab
    _ = (2 : ℝ≥0∞) ^ (d + 1) * ω₁ * (ω₀⁻¹ * ω₀) * ENNReal.ofReal (b - a) * μH[d] A := by
        rw [ENNReal.inv_mul_cancel hω₀_ne hω₀_top]; ring
    _ = ((2 : ℝ≥0∞) ^ (d + 1) * ω₁ * ω₀⁻¹) * ENNReal.ofReal (b - a) * (ω₀ * μH[d] A) := by ring

/-- Finite-measure cylinder Hausdorff measure upper bound for all `a ≤ b` whenever
`μHE[d] A ≠ ∞`. -/
theorem euclideanHausdorffMeasure_vadd_Icc_le_of_ne_top (d : ℕ) :
    ∃ C : ℝ≥0, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [MeasurableSpace E] [BorelSpace E] (A : Set E) (_ : μHE[d] A ≠ ∞) {v : E} (_ : ‖v‖ ≤ 1)
      {a b : ℝ}, a ≤ b →
      μHE[(d + 1 : ℕ)] (A +ᵥ (Set.Icc a b • ({v} : Set E))) ≤
        C * ENNReal.ofReal (b - a) * μHE[d] A := by
  obtain ⟨C, hC⟩ := euclideanHausdorffMeasure_vadd_Icc_le_of_lt d
  refine ⟨C, fun {E} _ _ _ _ A hA v hv a b hab ↦ ?_⟩
  rcases hab.lt_or_eq with hlt | rfl
  · exact hC A hv hlt
  · have himg : A +ᵥ (Set.Icc a a • ({v} : Set E)) = (fun x : E ↦ (a • v) + x) '' A := by
      ext z; rw [Set.mem_vadd]
      exact ⟨fun ⟨x, hx, _, ⟨t, ⟨hta, hta'⟩, _, rfl, rfl⟩, h⟩ ↦
          ⟨x, hx, by rwa [vadd_eq_add, le_antisymm hta' hta, add_comm] at h⟩,
        fun ⟨x, hx, h⟩ ↦
          ⟨x, hx, a • v, ⟨a, left_mem_Icc.mpr le_rfl, v, rfl, rfl⟩,
            by rw [vadd_eq_add, add_comm]; exact h⟩⟩
    rw [himg, (isometry_add_left (a • v)).euclideanHausdorffMeasure_image,
      (Measure.euclideanHausdorffMeasure_zero_or_top (Nat.lt_succ_self d) A).resolve_right hA]
    simp

/-- **Cylinder Hausdorff measure upper bound**: for every `d : ℕ`, there exists a dimensional
constant `C : ℝ≥0` such that for any real normed space `E`, any subset `A : Set E`, any vector
`v : E` with `‖v‖ ≤ 1`, and any `a ≤ b`,
`μHE[d + 1] (A +ᵥ (Set.Icc a b • ({v} : Set E))) ≤ C * ENNReal.ofReal (b - a + 1) * μHE[d] A`. -/
theorem euclideanHausdorffMeasure_vadd_Icc_le (d : ℕ) :
    ∃ C : ℝ≥0, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [MeasurableSpace E] [BorelSpace E] (A : Set E) {v : E} (_ : ‖v‖ ≤ 1)
      {a b : ℝ}, a ≤ b →
      μHE[(d + 1 : ℕ)] (A +ᵥ (Set.Icc a b • ({v} : Set E))) ≤
        C * ENNReal.ofReal (b - a + 1) * μHE[d] A := by
  obtain ⟨C, hC⟩ := euclideanHausdorffMeasure_vadd_Icc_le_of_lt d
  refine ⟨C, fun {E} _ _ _ _ A v hv a b hab ↦ ?_⟩
  have hsub : A +ᵥ (Set.Icc a b • ({v} : Set E)) ⊆ A +ᵥ (Set.Icc a (b + 1) • ({v} : Set E)) := by
    rintro z ⟨x, hx, w, ⟨t, ⟨hta, htb⟩, w', hw', rfl⟩, rfl⟩
    rw [mem_singleton_iff] at hw'; subst hw'
    exact ⟨x, hx, t • w', ⟨t, ⟨hta, htb.trans (by linarith)⟩, w', rfl, rfl⟩, rfl⟩
  have hle := (measure_mono hsub).trans (hC A hv (lt_add_of_le_of_pos hab zero_lt_one))
  rwa [show (b + 1) - a = b - a + 1 by ring] at hle

end CylinderMeasure

/-! ### Section 3: Cone-slice homogeneity and hyperplane section integrals -/

section ConeAndHyperplane

/-- Positive scaling of `μHE[d]` under dilation by `r > 0`:
`μHE[d] (r • s) = ENNReal.ofReal r ^ d * μHE[d] s`. -/
theorem euclideanHausdorffMeasure_smul_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (d : ℕ) {r : ℝ} (hr : 0 < r) (s : Set E) :
    μHE[d] (r • s) = ENNReal.ofReal r ^ d * μHE[d] s := by
  rw [Measure.euclideanHausdorffMeasure_smul₀ d hr.ne' s, ENNReal.smul_def, smul_eq_mul,
    ENNReal.coe_pow, ← eNorm_eq_nnNorm, Real.eNorm_eq_ofReal hr.le]

/-- Positive homogeneity of `μHE[d]` on level slices of a positively `1`-homogeneous functional `p`
intersected with a positively cone-invariant set `K`. -/
theorem euclideanHausdorffMeasure_coneSlice_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (d : ℕ)
    {K : Set E} (hK : ∀ x ∈ K, ∀ r : ℝ, 0 < r → r • x ∈ K)
    {p : E → ℝ} (hp : ∀ x : E, ∀ r : ℝ, 0 < r → p (r • x) = r * p x) (c : ℝ) {t : ℝ} (ht : 0 < t) :
    μHE[d] {x ∈ K | p x = t * c} = ENNReal.ofReal t ^ d * μHE[d] {x ∈ K | p x = c} := by
  have hset : {x ∈ K | p x = t * c} = t • {x ∈ K | p x = c} := by
    ext x; rw [Set.mem_smul_set]
    constructor
    · rintro ⟨hxK, hpx⟩
      refine ⟨t⁻¹ • x, ⟨hK x hxK t⁻¹ (inv_pos.mpr ht), ?_⟩, smul_inv_smul₀ ht.ne' x⟩
      rw [hp x t⁻¹ (inv_pos.mpr ht), hpx, inv_mul_cancel_left₀ ht.ne']
    · rintro ⟨y, ⟨hyK, hpy⟩, rfl⟩; exact ⟨hK y hyK t ht, by rw [hp y t ht, hpy]⟩
  rw [hset, euclideanHausdorffMeasure_smul_pos d ht]

/-- Inner-product specialization of cone-slice homogeneity: for a positively cone-invariant set `K`
in an `n`-dimensional real inner product space,
`μHE[n - 1] {x ∈ K | ⟪x, v⟫ = t * c}` scales as `ENNReal.ofReal t ^ (n - 1)` for `t > 0`. -/
theorem euclideanHausdorffMeasure_coneSlice_inner_eq_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : ∀ x ∈ K, ∀ r : ℝ, 0 < r → r • x ∈ K) (v : E) (c : ℝ) {t : ℝ} (ht : 0 < t) :
    μHE[finrank ℝ E - 1] {x ∈ K | ⟪x, v⟫ = t * c} =
      ENNReal.ofReal t ^ (finrank ℝ E - 1) * μHE[finrank ℝ E - 1] {x ∈ K | ⟪x, v⟫ = c} :=
  euclideanHausdorffMeasure_coneSlice_smul (finrank ℝ E - 1) hK
    (fun x r _ ↦ real_inner_smul_left x v r) c ht

/-- For a unit vector `v` and Borel measurable set `s`, the Lebesgue measure of the orthogonal
hyperplane section `{y : (ℝ ∙ v)ᗮ | (y : E) + c • v ∈ s}` equals
`μHE[finrank ℝ E - 1] (s ∩ {x : E | ⟪x, v⟫ = c})`. -/
theorem volume_hyperplaneSection_eq_euclideanHausdorffMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {v : E} (hv : ‖v‖ = 1) (c : ℝ) {s : Set E} (hs : MeasurableSet s) :
    volume {y : (ℝ ∙ v)ᗮ | (y : E) + c • v ∈ s} =
      μHE[finrank ℝ E - 1] (s ∩ {x : E | ⟪x, v⟫ = c}) := by
  have hmH : MeasurableSet {x : E | ⟪x, v⟫ = c} :=
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
  rw [← Measure.restrict_apply' hmH, TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hv c,
    Measure.map_apply (TauCeti.isometry_smul_add_coe c).continuous.measurable hs]
  congr 1 with y; simp [add_comm]

/-- Cavalieri's formula for a Borel set `s` at heights in a measurable set `I` along a unit vector
`v`, expressed in terms of `(n - 1)`-dimensional Hausdorff measure on hyperplane slices. -/
theorem volume_sep_inner_mem_eq_lintegral_hausdorff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {v : E} (hv : ‖v‖ = 1) {s : Set E} (hs : MeasurableSet s) {I : Set ℝ} (hI : MeasurableSet I) :
    volume {x ∈ s | ⟪v, x⟫ ∈ I} =
      ∫⁻ t in I, μHE[finrank ℝ E - 1] (s ∩ {x : E | ⟪x, v⟫ = t}) := by
  rw [TauCeti.volume_sep_inner_mem_eq_setLIntegral v hv hs.nullMeasurableSet hI]
  exact setLIntegral_congr_fun hI fun t _ ↦
    volume_hyperplaneSection_eq_euclideanHausdorffMeasure hv t hs

/-- Cavalieri's formula for a Borel set `s` in an open half-space `{x | a < ⟪v, x⟫}`, expressed in
terms of `(n - 1)`-dimensional Euclidean Hausdorff measure on parallel hyperplane slices. -/
theorem volume_sep_inner_gt_eq_lintegral_hausdorff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {v : E} (hv : ‖v‖ = 1) {s : Set E} (hs : MeasurableSet s) (a : ℝ) :
    volume {x ∈ s | a < ⟪v, x⟫} =
      ∫⁻ t in Set.Ioi a, μHE[finrank ℝ E - 1] (s ∩ {x : E | ⟪x, v⟫ = t}) :=
  volume_sep_inner_mem_eq_lintegral_hausdorff hv hs measurableSet_Ioi

end ConeAndHyperplane

/-! ### Section 4: Almost-everywhere differentiability and conical polar transfer -/

section ConicalDifferentiability

/-- A convex function on an open set `U` in a finite-dimensional real normed space is
differentiable at almost every point of `U`. -/
theorem _root_.ConvexOn.ae_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf : ConvexOn ℝ U f) : ∀ᵐ x ∂μ, x ∈ U → DifferentiableAt ℝ f x :=
  hf.ae_differentiableAt_of_mem_interior.mono fun _ hx hxU ↦ hx (hU.interior_eq.symm ▸ hxU)

/-- A real concave function on a finite-dimensional real normed space is differentiable at almost
every interior point of its domain. -/
theorem _root_.ConcaveOn.ae_differentiableAt_of_mem_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {s : Set E} {f : E → ℝ} (hf : ConcaveOn ℝ s f) :
    ∀ᵐ x ∂μ, x ∈ interior s → DifferentiableAt ℝ f x :=
  hf.neg.ae_differentiableAt_of_mem_interior.mono fun _ hx hx_int ↦
    differentiableAt_neg_iff.mp (hx hx_int)

/-- A real concave function on a finite-dimensional real normed space is differentiable at almost
every point of its domain. -/
theorem _root_.ConcaveOn.ae_differentiableAt_of_mem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {s : Set E} {f : E → ℝ} (hf : ConcaveOn ℝ s f) :
    ∀ᵐ x ∂μ, x ∈ s → DifferentiableAt ℝ f x :=
  hf.neg.ae_differentiableAt_of_mem.mono fun _ hx hxs ↦ differentiableAt_neg_iff.mp (hx hxs)

/-- A concave function on an open set `U` in a finite-dimensional real normed space is
differentiable at almost every point of `U`. -/
theorem _root_.ConcaveOn.ae_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf : ConcaveOn ℝ U f) : ∀ᵐ x ∂μ, x ∈ U → DifferentiableAt ℝ f x :=
  hf.ae_differentiableAt_of_mem_interior.mono fun _ hx hxU ↦ hx (hU.interior_eq.symm ▸ hxU)

/-- If `U` is open, `f : E → ℝ` is positively `p`-homogeneous on `U`, and `f` is differentiable at
`t • x` for some `t > 0`, then `f` is differentiable at `x`. -/
theorem differentiableAt_of_smul_pos_of_homogeneous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} (hU_open : IsOpen U) {f : E → ℝ} {p : ℝ}
    (hf_hom : ∀ y ∈ U, ∀ s : ℝ, 0 < s → f (s • y) = s ^ p * f y)
    {x : E} (hxU : x ∈ U) {t : ℝ} (ht : 0 < t) (hf_tx : DifferentiableAt ℝ f (t • x)) :
    DifferentiableAt ℝ f x := by
  have heq : f =ᶠ[𝓝 x] fun y ↦ t ^ (-p) * f (t • y) := by
    filter_upwards [hU_open.mem_nhds hxU] with y hyU
    rw [hf_hom y hyU t ht, ← mul_assoc, Real.rpow_neg ht.le, inv_mul_cancel₀
      (Real.rpow_pos_of_pos ht p).ne', one_mul]
  exact ((hf_tx.comp x (t • ContinuousLinearMap.id ℝ E).differentiable.differentiableAt).const_mul
    (t ^ (-p))).congr_of_eventuallyEq heq

/-- **Conical polar differentiability transfer**: if `U ⊆ E` is open and positively
cone-invariant, `f : E → ℝ` is positively `p`-homogeneous on `U`, and `f` is differentiable
`μ`-almost everywhere on `U`, then for `μ.toSphere`-almost every unit vector `u ∈ sphere 0 1`,
`(u : E) ∈ U → DifferentiableAt ℝ f (u : E)`. -/
theorem ae_toSphere_differentiableAt_of_homogeneous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {U : Set E} (hU_open : IsOpen U) (hU_cone : ∀ x ∈ U, ∀ t : ℝ, 0 < t → t • x ∈ U)
    {f : E → ℝ} {p : ℝ} (hf_hom : ∀ x ∈ U, ∀ t : ℝ, 0 < t → f (t • x) = t ^ p * f x)
    (hf_ae : ∀ᵐ x ∂μ, x ∈ U → DifferentiableAt ℝ f x) :
    ∀ᵐ u : sphere (0 : E) 1 ∂μ.toSphere, (u : E) ∈ U → DifferentiableAt ℝ f (u : E) := by
  filter_upwards [μ.ae_toSphere_ae_Ioi_of_ae hf_ae] with u hu huU
  have hex : ∃ t : ℝ, 0 < t ∧ (t • (u : E) ∈ U → DifferentiableAt ℝ f (t • (u : E))) := by
    by_contra! hnot
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ {t : ℝ | ¬ (0 < t → t • (u : E) ∈ U →
        DifferentiableAt ℝ f (t • (u : E)))} :=
      fun t ht hP ↦ (hnot t ht.1).2 (hP ht.1 (hnot t ht.1).1)
    have hvol0 : volume (Set.Ioo (0 : ℝ) 1) = 0 := measure_mono_null hsub (ae_iff.mp hu)
    simp at hvol0
  obtain ⟨t, ht_pos, ht_diff⟩ := hex
  exact differentiableAt_of_smul_pos_of_homogeneous hU_open hf_hom huU ht_pos
    (ht_diff (hU_cone (u : E) huU t ht_pos))

/-- A convex positively `p`-homogeneous function on an open cone `U` is differentiable at
`μ.toSphere`-almost every unit vector in `U`. -/
theorem ae_toSphere_differentiableAt_of_convexOn_homogeneous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {U : Set E} (hU_open : IsOpen U) (hU_cone : ∀ x ∈ U, ∀ t : ℝ, 0 < t → t • x ∈ U)
    {f : E → ℝ} (hf_conv : ConvexOn ℝ U f) {p : ℝ}
    (hf_hom : ∀ x ∈ U, ∀ t : ℝ, 0 < t → f (t • x) = t ^ p * f x) :
    ∀ᵐ u : sphere (0 : E) 1 ∂μ.toSphere, (u : E) ∈ U → DifferentiableAt ℝ f (u : E) :=
  ae_toSphere_differentiableAt_of_homogeneous hU_open hU_cone hf_hom
    (hf_conv.ae_differentiableAt hU_open)

/-- A concave positively `p`-homogeneous function on an open cone `U` is differentiable at
`μ.toSphere`-almost every unit vector in `U`. -/
theorem ae_toSphere_differentiableAt_of_concaveOn_homogeneous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {U : Set E} (hU_open : IsOpen U) (hU_cone : ∀ x ∈ U, ∀ t : ℝ, 0 < t → t • x ∈ U)
    {f : E → ℝ} (hf_conc : ConcaveOn ℝ U f) {p : ℝ}
    (hf_hom : ∀ x ∈ U, ∀ t : ℝ, 0 < t → f (t • x) = t ^ p * f x) :
    ∀ᵐ u : sphere (0 : E) 1 ∂μ.toSphere, (u : E) ∈ U → DifferentiableAt ℝ f (u : E) :=
  ae_toSphere_differentiableAt_of_homogeneous hU_open hU_cone hf_hom
    (hf_conc.ae_differentiableAt hU_open)

end ConicalDifferentiability

/-! ### Section 5: Nontrivial Euclidean witnesses -/

section Witnesses

/-- One-dimensional Euclidean Hausdorff perimeter of a closed disk of radius `R > 0` in `ℝ²`. -/
theorem euclideanHausdorffMeasure_frontier_closedBall_finTwo_ennreal {R : ℝ} (hR : 0 < R) :
    μHE[finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1]
      (frontier (closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)) =
      ENNReal.ofReal (2 * Real.pi * R) := by
  rw [frontier_closedBall (0 : EuclideanSpace ℝ (Fin 2)) hR.ne',
    TauCeti.euclideanHausdorffMeasure_sphere (0 : EuclideanSpace ℝ (Fin 2)) hR,
    finrank_euclideanSpace_fin, show (2 : ℕ) - 1 = 1 by decide, pow_one,
    EuclideanSpace.volume_ball]
  simp only [Nat.cast_ofNat, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul,
    show (2 : ℝ) / 2 + 1 = 2 by norm_num, show Real.Gamma 2 = 1 by simp, div_one]
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; nlinarith [Real.pi_pos, Real.sq_sqrt Real.pi_pos.le]

/-- Nontrivial witness for boundary Hausdorff measure monotonicity on `EuclideanSpace ℝ (Fin 2)`:
concentric disks of radius `1` and `2` satisfy `2π = μHE[1](∂B(0, 1)) < μHE[1](∂B(0, 2)) = 4π`. -/
theorem strict_boundary_mono_euclideanFinTwo :
    μHE[finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1]
      (frontier ((ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2))
        _ (by norm_num : (0 : ℝ) ≤ 1) :
        ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)))) <
    μHE[finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1]
      (frontier ((ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2))
        _ (by norm_num : (0 : ℝ) ≤ 2) :
        ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hle := euclideanHausdorffMeasure_frontier_mono
    (A := ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) _ (by norm_num : (0 : ℝ) ≤ 1))
    (B := ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) _ (by norm_num : (0 : ℝ) ≤ 2))
    (by simp [ConvexBody.coe_closedBall, closedBall_subset_closedBall])
    ⟨0, by simp [ConvexBody.coe_closedBall, interior_closedBall]⟩
  rw [ConvexBody.coe_closedBall, ConvexBody.coe_closedBall,
    euclideanHausdorffMeasure_frontier_closedBall_finTwo_ennreal zero_lt_one,
    euclideanHausdorffMeasure_frontier_closedBall_finTwo_ennreal zero_lt_two] at hle ⊢
  refine lt_of_le_of_ne hle ?_
  rw [ne_eq, ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)]; linarith [Real.pi_pos]

/-- Exact one-dimensional Hausdorff measure witness for `{0} +ᵥ (Set.Icc 0 3 • {e₀})` in
`EuclideanSpace ℝ (Fin 2)`, confirming sharp `(b - a)` scaling. -/
theorem cylinder_segment_measure_euclideanFinTwo :
    μHE[(0 + 1 : ℕ)]
      (({(0 : EuclideanSpace ℝ (Fin 2))} : Set (EuclideanSpace ℝ (Fin 2))) +ᵥ
        (Set.Icc (0 : ℝ) 3 • ({!₂[(1 : ℝ), 0]} : Set (EuclideanSpace ℝ (Fin 2))))) =
      ENNReal.ofReal (3 - 0) * μHE[0] ({(0 : EuclideanSpace ℝ (Fin 2))} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  have hseg : ({(0 : EuclideanSpace ℝ (Fin 2))} : Set (EuclideanSpace ℝ (Fin 2))) +ᵥ
      (Set.Icc (0 : ℝ) 3 • ({e₀} : Set (EuclideanSpace ℝ (Fin 2)))) =
      segment ℝ (0 : EuclideanSpace ℝ (Fin 2)) ((3 : ℝ) • e₀) := by
    ext x; rw [Set.mem_vadd, segment_eq_image]
    simp only [mem_singleton_iff, Set.mem_smul, exists_exists_and_eq_and, exists_eq_left,
      mem_image, zero_add, smul_zero, smul_smul, vadd_eq_add]
    exact ⟨fun ⟨t, ⟨ht0, ht3⟩, h⟩ ↦ ⟨t / 3, ⟨by positivity, by linarith⟩, by
        rwa [div_mul_cancel₀ _ (by norm_num)]⟩,
      fun ⟨s, ⟨hs0, hs1⟩, h⟩ ↦ ⟨s * 3, ⟨by positivity, by linarith⟩, h⟩⟩
  have hnnorm3 : ‖(3 : ℝ) • e₀‖₊ = 3 := by
    ext; simp [coe_nnNorm, norm_smul, e₀, EuclideanSpace.norm_eq]
  rw [hseg, zero_add, Measure.euclideanHausdorffMeasure_one, hausdorffMeasure_segment,
    Measure.euclideanHausdorffMeasure_zero, hausdorffMeasure_zero_singleton, mul_one,
    edist_zero_left, hnnorm3]; norm_num

/-- Coordinate-zero absolute value `x ↦ |x 0|` on `EuclideanSpace ℝ (Fin 2)`. -/
def absCoordZeroEuclideanFinTwo (x : EuclideanSpace ℝ (Fin 2)) : ℝ := |x 0|

/-- Definitional unfolding of `Convex.absCoordZeroEuclideanFinTwo`. -/
@[simp] theorem absCoordZeroEuclideanFinTwo_def (x : EuclideanSpace ℝ (Fin 2)) :
    absCoordZeroEuclideanFinTwo x = |x 0| := rfl

/-- `absCoordZeroEuclideanFinTwo` is convex on `Set.univ`. -/
theorem convexOn_absCoordZeroEuclideanFinTwo :
    ConvexOn ℝ Set.univ absCoordZeroEuclideanFinTwo :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
    simp only [absCoordZeroEuclideanFinTwo_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x 0) (b * y 0)⟩

/-- `absCoordZeroEuclideanFinTwo` is positively `1`-homogeneous on `Set.univ`. -/
theorem absCoordZeroEuclideanFinTwo_smul_pos (x : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 < t) :
    absCoordZeroEuclideanFinTwo (t • x) = t ^ (1 : ℝ) * absCoordZeroEuclideanFinTwo x := by
  simp [absCoordZeroEuclideanFinTwo_def, abs_mul, abs_of_pos ht]

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: `absCoordZeroEuclideanFinTwo` is differentiable
at `volume.toSphere`-almost every unit vector on `S¹`. -/
theorem ae_toSphere_differentiableAt_absCoordZero :
    ∀ᵐ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere,
      DifferentiableAt ℝ absCoordZeroEuclideanFinTwo (u : EuclideanSpace ℝ (Fin 2)) :=
  (ae_toSphere_differentiableAt_of_convexOn_homogeneous isOpen_univ (fun _ _ _ _ ↦ mem_univ _)
    convexOn_absCoordZeroEuclideanFinTwo
    (fun x _ _ ht ↦ absCoordZeroEuclideanFinTwo_smul_pos x ht)).mono fun _ hu ↦ hu (mem_univ _)

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: at `u₁ = (0, 1) ∈ S¹`,
`absCoordZeroEuclideanFinTwo` is not differentiable. -/
theorem not_differentiableAt_absCoordZero_unitVecOne :
    ¬ DifferentiableAt ℝ absCoordZeroEuclideanFinTwo
      (⟨!₂[(0 : ℝ), 1], by simp [EuclideanSpace.norm_eq]⟩ :
        sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  intro hdiff
  set e₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  set e₁ : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1]
  have hdir : ∀ v : EuclideanSpace ℝ (Fin 2), Tendsto (fun t : ℝ ↦ t⁻¹ *
      (absCoordZeroEuclideanFinTwo (e₁ + t • v) - absCoordZeroEuclideanFinTwo e₁))
      (𝓝[>] 0) (𝓝 (fderiv ℝ absCoordZeroEuclideanFinTwo e₁ v)) := fun v ↦ by
    have hmap : HasFDerivAt (fun t : ℝ ↦ e₁ + t • v) ((1 : ℝ →L[ℝ] ℝ).smulRight v) 0 :=
      ((hasFDerivAt_id 0).smul_const v).const_add e₁
    have hhas0 : HasFDerivAt absCoordZeroEuclideanFinTwo
        (fderiv ℝ absCoordZeroEuclideanFinTwo e₁) (e₁ + (0 : ℝ) • v) := by
      simpa using hdiff.hasFDerivAt
    simpa [Function.comp_def, smul_eq_mul] using
      (hhas0.comp 0 hmap).hasDerivAt.tendsto_slope_zero_right
  have hval (s : EuclideanSpace ℝ (Fin 2)) (hs : ∀ t : ℝ, 0 < t → t⁻¹ *
      (absCoordZeroEuclideanFinTwo (e₁ + t • s) - absCoordZeroEuclideanFinTwo e₁) = 1) :
      fderiv ℝ absCoordZeroEuclideanFinTwo e₁ s = 1 :=
    tendsto_nhds_unique ((hdir s).congr' (eventually_mem_nhdsWithin.mono hs)) tendsto_const_nhds
  have hpos := hval e₀ fun t ht ↦ by simp [e₁, e₀, abs_of_pos ht, inv_mul_cancel₀ ht.ne']
  have hneg := hval (-e₀) fun t ht ↦ by simp [e₁, e₀, abs_of_pos ht, inv_mul_cancel₀ ht.ne']
  rw [map_neg, hpos] at hneg; linarith

end Witnesses

end Convex

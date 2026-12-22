module

public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.ConvexBoundary.ConvexPerimeter
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.Analysis.Convex.CompactFrontier
import PaperLib.Geometry.Convex.Blaschke
import PaperLib.Geometry.Convex.Homothetic
import PaperLib.Geometry.Convex.SmoothBody
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import TauCeti.Topology.Frontier

/-!
# Hausdorff Dimension, Boundary Distance, and Symmetric-Difference Convergence

For convex subsets of finite-dimensional real normed and inner product spaces, this module develops:

1. **Hausdorff dimension vs. nonempty interior**: for any set `s`, `dimH s` is bounded above by the
   dimension of `(affineSpan ℝ s).direction`, and for a convex set `K`, `(interior K).Nonempty` is
   equivalent to `K.Nonempty ∧ dimH K = Module.finrank ℝ E` (and `dimH K = Module.finrank ℝ E`
   when `Nontrivial E`), characterizing `Convex.IsConvexBody` via compactness, convexity, and full
   Hausdorff dimension.
2. **Boundary vs. body Hausdorff distance**: for full-dimensional convex bodies `K₁, K₂` in a
   nontrivial finite-dimensional real inner product space, `convexHull ℝ (frontier K) = K` and
   `Metric.hausdorffDist (frontier K₁) (frontier K₂) = Metric.hausdorffDist K₁ K₂`.
3. **Equivalence of Hausdorff and symmetric-difference convergence**: for a full-dimensional convex
   body `K` and a uniformly bounded sequence of nonempty compact convex sets `Kseq n`, convergence
   in `Metric.hausdorffDist` to `K` is equivalent to `volume.real (symmDiff (Kseq n) K) → 0`, and
   yields continuity of volume, lower semicontinuity of boundary `(dim E - 1)`-Hausdorff measure,
   and continuity of `∫ x in Kseq n, Metric.infDist x (frontier (Kseq n)) ^ p` for `0 < p`.
4. **Half-space cut monotonicity of boundary distance**: intersecting a compact set `K` with
   a closed half-space `{z | c ≤ ⟪z, u⟫}` can only decrease the distance from surviving points to
   the boundary, and hence decreases `∫ x in ..., Metric.infDist x (frontier ...) ^ p` for `0 ≤ p`.
5. **Non-vacuity and sharpness witnesses** in `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Convex.dimH_le_finrank_direction_affineSpan`,
  `Convex.nonempty_interior_iff_nonempty_and_dimH_eq_finrank`,
  `Convex.nonempty_interior_iff_dimH_eq_finrank`,
  `Convex.isConvexBody_iff_isCompact_convex_dimH_eq_finrank`
- `Convex.IsConvexBody.frontier_nonempty`, `Convex.IsConvexBody.isCompact_frontier`,
  `Convex.IsConvexBody.convexHull_frontier`, `Convex.IsConvexBody.hausdorffDist_frontier_eq`,
  `ConvexBody.hausdorffDist_frontier_eq`
- `Convex.tendsto_volume_real_symmDiff_of_tendsto_hausdorffDist`,
  `Convex.tendsto_hausdorffDist_iff_tendsto_volume_real_symmDiff`,
  `Convex.tendsto_volume_real_of_tendsto_hausdorffDist`,
  `Convex.euclideanHausdorffMeasure_frontier_le_liminf_of_tendsto_hausdorffDist`,
  `Convex.tendsto_setIntegral_infDist_frontier_rpow_of_tendsto_hausdorffDist`
- `Convex.infDist_frontier_inter_halfSpace_le`,
  `Convex.setIntegral_infDist_frontier_rpow_inter_halfSpace_le`
- `Convex.tendsto_closedBall_succ_inv_euclideanFinTwo`,
  `Convex.tendsto_symmDiff_not_hausdorffDist_thinRect_euclideanFinTwo`

## References

* Qiang Du, Xin Yang Lu, Chong Wang, *The average distance problem with perimeter-to-area ratio
  penalization*, arXiv:2201.10100 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Convex
open _root_.PaperLib.Convex

/-! ### 1. Hausdorff Dimension vs. Nonempty Interior -/

section DimH

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For any subset `s` of a finite-dimensional real normed space `E`, the Hausdorff dimension of `s`
is at most the dimension of the direction of its affine span. -/
theorem dimH_le_finrank_direction_affineSpan {s : Set E} :
    dimH s ≤ (Module.finrank ℝ (affineSpan ℝ s).direction : ℝ≥0∞) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · calc dimH s ≤ dimH (convexHull ℝ s) := dimH_mono (subset_convexHull ℝ s)
      _ = (Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ s)) : ℝ≥0∞) :=
        Real.Convex.dimH_eq_finrank_vectorSpan (convex_convexHull ℝ s) hne.convexHull
      _ = (Module.finrank ℝ (affineSpan ℝ s).direction : ℝ≥0∞) := by
        rw [← direction_affineSpan, affineSpan_convexHull]

/-- A convex set `K` in a finite-dimensional real normed space `E` has nonempty interior if and only
if `K` is nonempty and `dimH K = Module.finrank ℝ E`. -/
theorem nonempty_interior_iff_nonempty_and_dimH_eq_finrank {K : Set E} (hK : Convex ℝ K) :
    (interior K).Nonempty ↔ K.Nonempty ∧ dimH K = (Module.finrank ℝ E : ℝ≥0∞) := by
  constructor
  · intro hint
    exact ⟨hint.mono interior_subset, Real.dimH_of_nonempty_interior hint⟩
  · rintro ⟨hne, hdim⟩
    rw [Real.Convex.dimH_eq_finrank_vectorSpan hK hne, Nat.cast_inj] at hdim
    have hdir : (affineSpan ℝ K).direction = ⊤ := by
      rw [direction_affineSpan]
      exact Submodule.eq_top_of_finrank_eq hdim
    have hne_aff : (affineSpan ℝ K : Set E).Nonempty := hne.mono (subset_affineSpan ℝ K)
    have htop : affineSpan ℝ K = ⊤ :=
      (AffineSubspace.direction_eq_top_iff_of_nonempty hne_aff).mp hdir
    exact hK.interior_nonempty_iff_affineSpan_eq_top.mpr htop

/-- In a nontrivial finite-dimensional real normed space `E`, a convex set `K` has nonempty interior
if and only if `dimH K = Module.finrank ℝ E`. -/
theorem nonempty_interior_iff_dimH_eq_finrank [Nontrivial E] {K : Set E} (hK : Convex ℝ K) :
    (interior K).Nonempty ↔ dimH K = (Module.finrank ℝ E : ℝ≥0∞) := by
  rw [nonempty_interior_iff_nonempty_and_dimH_eq_finrank hK]
  refine ⟨And.right, fun hdim ↦ ⟨?_, hdim⟩⟩
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  subst hne
  rw [dimH_empty, eq_comm, Nat.cast_eq_zero] at hdim
  exact Module.finrank_pos.ne' hdim

/-- In a nontrivial finite-dimensional real normed space `E`, a subset `K` is a full-dimensional
convex body (`Convex.IsConvexBody K`) if and only if `K` is compact, convex, and has Hausdorff
dimension `Module.finrank ℝ E`. -/
theorem isConvexBody_iff_isCompact_convex_dimH_eq_finrank [Nontrivial E] {K : Set E} :
    IsConvexBody K ↔ IsCompact K ∧ Convex ℝ K ∧ dimH K = (Module.finrank ℝ E : ℝ≥0∞) := by
  rw [isConvexBody_iff]
  refine ⟨fun ⟨hc, hcp, hint⟩ ↦ ⟨hcp, hc, (nonempty_interior_iff_dimH_eq_finrank hc).mp hint⟩,
    fun ⟨hcp, hc, hdim⟩ ↦ ⟨hc, hcp, (nonempty_interior_iff_dimH_eq_finrank hc).mpr hdim⟩⟩

end DimH

/-! ### 2. Boundary vs. Body Hausdorff Distance -/

section FrontierHausdorff

private lemma frontier_nonempty_of_isCompact_nonempty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {K : Set E} (hK_comp : IsCompact K) (hK_ne : K.Nonempty) :
    (frontier K).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hsub : K ⊆ interior K :=
    Set.sdiff_eq_empty.mp (by rwa [frontier, hK_comp.isClosed.closure_eq] at h)
  rcases isClopen_iff.mp
      ⟨hK_comp.isClosed, interior_eq_iff_isOpen.mp (interior_subset.antisymm hsub)⟩ with rfl | rfl
  · exact hK_ne.ne_empty rfl
  · obtain ⟨C, hC⟩ := hK_comp.isBounded.subset_closedBall (0 : E)
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hnn : 0 ≤ (max C 0 + 1) / ‖v‖ := by positivity
    have hw : ‖((max C 0 + 1) / ‖v‖) • v‖ ≤ C := by
      simpa [mem_closedBall_zero_iff] using hC (mem_univ _)
    rw [norm_smul, Real.norm_of_nonneg hnn, div_mul_cancel₀ _ (norm_pos_iff.mpr hv).ne'] at hw
    linarith [le_max_left C 0]

/-- In a nontrivial real normed space, the frontier of any full-dimensional convex body is
nonempty. -/
theorem IsConvexBody.frontier_nonempty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {K : Set E} (hK : IsConvexBody K) : (frontier K).Nonempty :=
  frontier_nonempty_of_isCompact_nonempty hK.isCompact hK.nonempty

/-- The frontier of any full-dimensional convex body in a Hausdorff space is compact. -/
theorem IsConvexBody.isCompact_frontier {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [T2Space E] {K : Set E} (hK : IsConvexBody K) :
    IsCompact (frontier K) :=
  hK.isCompact.of_isClosed_subset isClosed_frontier hK.isClosed.frontier_subset

/-- In a nontrivial finite-dimensional real normed space, a full-dimensional convex body equals the
convex hull of its frontier. -/
theorem IsConvexBody.convexHull_frontier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {K : Set E} (hK : IsConvexBody K) :
    convexHull ℝ (frontier K) = K := by
  rw [hK.isCompact.convexHull_frontier_eq_convexHull, hK.convex.convexHull_eq]

private lemma infDist_frontier_le_hausdorffDist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K₁ K₂ : Set E}
    (hK₁ : IsConvexBody K₁) (hK₂ : IsConvexBody K₂) {q : E} (hq : q ∈ frontier K₁) :
    infDist q (frontier K₂) ≤ hausdorffDist K₁ K₂ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set r' : ℝ := hausdorffDist K₁ K₂ + ε
  have hr'_pos : 0 < r' := add_pos_of_nonneg_of_pos hausdorffDist_nonneg hε
  have hfin : hausdorffEDist K₁ K₂ ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hK₁.nonempty hK₂.nonempty hK₁.isBounded
      hK₂.isBounded
  have hqK₁ : q ∈ K₁ := hK₁.isClosed.closure_eq ▸ frontier_subset_closure hq
  obtain ⟨y, hyK₂, hqy⟩ :=
    exists_dist_lt_of_hausdorffDist_lt hqK₁ (lt_add_of_pos_right _ hε) hfin
  obtain ⟨ν, hν⟩ := hK₁.toConvexBody.exists_isOuterNormal hK₁.nonempty_interior hq
  set w : E := q + r' • ν
  have hqw : dist q w ≤ r' := by
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hr'_pos.le,
      hν.norm_eq_one, mul_one]
  have hw_inf : r' ≤ infDist w K₁ := by
    refine (le_infDist hK₁.nonempty).mpr fun z hz ↦ ?_
    have hz_in : ⟪ν, z⟫ ≤ ⟪ν, q⟫ := hν.inner_le hz
    have hinner : r' ≤ ⟪ν, w - z⟫ := by
      have hwz : w - z = (q - z) + r' • ν := by
        dsimp [w]
        abel
      rw [hwz, inner_add_right, real_inner_smul_right, inner_sub_right,
        real_inner_self_eq_norm_sq, hν.norm_eq_one, one_pow, mul_one]
      linarith
    calc r' ≤ ⟪ν, w - z⟫ := hinner
      _ ≤ ‖ν‖ * ‖w - z‖ := real_inner_le_norm ν (w - z)
      _ = dist w z := by rw [hν.norm_eq_one, one_mul, dist_eq_norm]
  have hw_notMem : w ∉ K₂ := by
    intro hwK₂
    have hfin' : hausdorffEDist K₂ K₁ ≠ ⊤ := by rwa [hausdorffEDist_comm]
    have hle : infDist w K₁ ≤ hausdorffDist K₂ K₁ := infDist_le_hausdorffDist_of_mem hwK₂ hfin'
    rw [hausdorffDist_comm] at hle
    linarith
  have hseg_conn : IsPreconnected (segment ℝ y w) := (convex_segment y w).isPreconnected
  obtain ⟨p, hp_seg, hp_fr⟩ :=
    hseg_conn.inter_frontier_nonempty ⟨y, left_mem_segment ℝ y w, hyK₂⟩
      ⟨w, right_mem_segment ℝ y w, hw_notMem⟩
  have hp_ball : p ∈ closedBall q r' := by
    refine (convex_closedBall q r').segment_subset ?_ ?_ hp_seg
    · exact mem_closedBall.mpr (dist_comm q y ▸ hqy.le)
    · exact mem_closedBall.mpr (dist_comm q w ▸ hqw)
  exact (infDist_le_dist_of_mem hp_fr).trans (dist_comm q p ▸ mem_closedBall.mp hp_ball)

/-- **Boundary vs. Body Hausdorff Distance**: for full-dimensional convex bodies `K₁, K₂` in a
nontrivial finite-dimensional real inner product space, the Hausdorff distance between their
boundaries equals the Hausdorff distance between the bodies themselves. -/
theorem IsConvexBody.hausdorffDist_frontier_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {K₁ K₂ : Set E}
    (hK₁ : IsConvexBody K₁) (hK₂ : IsConvexBody K₂) :
    hausdorffDist (frontier K₁) (frontier K₂) = hausdorffDist K₁ K₂ := by
  refine le_antisymm ?_ ?_
  · refine hausdorffDist_le_of_infDist hausdorffDist_nonneg
      (fun q hq ↦ infDist_frontier_le_hausdorffDist hK₁ hK₂ hq)
      (fun q hq ↦ ?_)
    rw [hausdorffDist_comm]
    exact infDist_frontier_le_hausdorffDist hK₂ hK₁ hq
  · let A₁ : NonemptyCompacts E := ⟨⟨frontier K₁, hK₁.isCompact_frontier⟩, hK₁.frontier_nonempty⟩
    let A₂ : NonemptyCompacts E := ⟨⟨frontier K₂, hK₂.isCompact_frontier⟩, hK₂.frontier_nonempty⟩
    have hle := A₁.dist_convexHullBody_le A₂
    have h₁ : A₁.convexHullBody = hK₁.toConvexBody := ConvexBody.ext hK₁.convexHull_frontier
    have h₂ : A₂.convexHullBody = hK₂.toConvexBody := ConvexBody.ext hK₂.convexHull_frontier
    rw [h₁, h₂] at hle
    exact hle

end FrontierHausdorff

end Convex

namespace ConvexBody

/-- Bundled `ConvexBody` version of `Convex.IsConvexBody.hausdorffDist_frontier_eq`: in a nontrivial
finite-dimensional real inner product space, the Hausdorff distance between the frontiers of two
convex bodies with nonempty interiors equals `dist K₁ K₂`. -/
theorem hausdorffDist_frontier_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (K₁ K₂ : ConvexBody E)
    (h₁ : (interior (K₁ : Set E)).Nonempty) (h₂ : (interior (K₂ : Set E)).Nonempty) :
    hausdorffDist (frontier (K₁ : Set E)) (frontier (K₂ : Set E)) = dist K₁ K₂ := by
  have hc₁ : Convex.IsConvexBody (K₁ : Set E) := ⟨K₁.convex, K₁.isCompact, h₁⟩
  have hc₂ : Convex.IsConvexBody (K₂ : Set E) := ⟨K₂.convex, K₂.isCompact, h₂⟩
  exact hc₁.hausdorffDist_frontier_eq hc₂

end ConvexBody

namespace Convex
open _root_.PaperLib.Convex

/-! ### 3. Hausdorff Convergence ↔ Symmetric-Difference (`L¹`) Convergence -/

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Sandwiching lemma for centered full-dimensional convex bodies: if `closedBall 0 r₀ ⊆ K` with
`0 < r₀`, `A` is nonempty, compact, and convex, and `hausdorffDist A K < δ` with `0 < δ < r₀`, then
`(1 - δ / r₀) • K ⊆ A` and `A ⊆ (1 + δ / r₀) • K`. -/
private lemma smul_subset_and_subset_smul_of_hausdorffDist_lt {K A : Set E}
    (hK : IsConvexBody K) (hA_conv : Convex ℝ A) (hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hball : closedBall (0 : E) r₀ ⊆ K) (hδ₀ : 0 < δ) (hδr : δ < r₀)
    (hd : hausdorffDist A K < δ) :
    (1 - δ / r₀) • K ⊆ A ∧ A ⊆ (1 + δ / r₀) • K := by
  have hfinAK : hausdorffEDist A K ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hA_ne hK.nonempty hA_comp.isBounded hK.isBounded
  have hfinKA : hausdorffEDist K A ≠ ⊤ := by rwa [hausdorffEDist_comm]
  have hdKA : hausdorffDist K A < δ := by rwa [hausdorffDist_comm]
  have hball_A : closedBall (0 : E) (r₀ - δ) ⊆ A := by
    by_contra hnot
    obtain ⟨x, hx_ball, hx_notA⟩ := not_subset.mp hnot
    obtain ⟨z, hzA, hzx⟩ := hA_comp.exists_infDist_eq_dist hA_ne x
    have hxz_pos : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hx_notA (h ▸ hzA))
    set v : E := x - z
    have hv_sep : ∀ y ∈ A, ⟪v, y⟫ ≤ ⟪v, z⟫ := by
      intro y hy
      by_contra hlt
      push Not at hlt
      set s : ℝ := min 1 (⟪v, y - z⟫ / ‖y - z‖ ^ 2)
      have hyz_ne : y - z ≠ 0 := by
        intro h0
        rw [sub_eq_zero.mp h0] at hlt
        exact lt_irrefl _ hlt
      have hyz_pos : 0 < ‖y - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hyz_ne)
      have hv_yz : 0 < ⟪v, y - z⟫ := by rw [inner_sub_right]; linarith
      have hs_pos : 0 < s := lt_min zero_lt_one (div_pos hv_yz hyz_pos)
      have hs_le1 : s ≤ 1 := min_le_left _ _
      have hs_le2 : s * ‖y - z‖ ^ 2 ≤ ⟪v, y - z⟫ :=
        (le_div_iff₀ hyz_pos).mp (min_le_right _ _)
      have hz'A : (1 - s) • z + s • y ∈ A :=
        hA_conv hzA hy (sub_nonneg.mpr hs_le1) hs_pos.le (sub_add_cancel 1 s)
      have hdist_le : ‖x - z‖ ≤ ‖x - ((1 - s) • z + s • y)‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm, ← hzx]
        exact infDist_le_dist_of_mem hz'A
      have hsq_le : ‖v‖ ^ 2 ≤ ‖v - s • (y - z)‖ ^ 2 := by
        have heq : x - ((1 - s) • z + s • y) = v - s • (y - z) := by
          dsimp [v]; module
        rw [← heq]
        exact sq_le_sq' (by linarith [norm_nonneg (x - z)]) hdist_le
      have hsq_exp : ‖v - s • (y - z)‖ ^ 2 =
          ‖v‖ ^ 2 - 2 * (s * ⟪v, y - z⟫) + s ^ 2 * ‖y - z‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow,
          real_inner_smul_right]
      rw [hsq_exp] at hsq_le
      have hle0 : s * (2 * ⟪v, y - z⟫ - s * ‖y - z‖ ^ 2) ≤ 0 := by linarith
      have hpos2 : 0 < s * (2 * ⟪v, y - z⟫ - s * ‖y - z‖ ^ 2) :=
        mul_pos hs_pos (by linarith)
      linarith
    set u : E := ‖v‖⁻¹ • v
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxz_pos.le), inv_mul_cancel₀ hxz_pos.ne']
    have hu_sep : ∀ y ∈ A, ⟪u, y⟫ ≤ ⟪u, x⟫ := by
      intro y hy
      have h1 : ⟪v, y⟫ ≤ ⟪v, x⟫ := by
        have hv2 : ⟪v, x - z⟫ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
        rw [inner_sub_right] at hv2
        linarith [hv_sep y hy, sq_pos_of_pos hxz_pos]
      dsimp [u]
      rw [real_inner_smul_left, real_inner_smul_left]
      exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hxz_pos.le)
    have hxu : ⟪u, x⟫ ≤ r₀ - δ := by
      calc ⟪u, x⟫ ≤ ‖u‖ * ‖x‖ := real_inner_le_norm u x
        _ = ‖x‖ := by rw [hu_norm, one_mul]
        _ ≤ r₀ - δ := mem_closedBall_zero_iff.mp hx_ball
    have hr₀u_K : r₀ • u ∈ K := hball <| by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr₀.le, hu_norm, mul_one]
    obtain ⟨y, hyA, hry⟩ := exists_dist_lt_of_hausdorffDist_lt hr₀u_K hdKA hfinKA
    have hdist_ge : δ ≤ dist (r₀ • u) y := by
      calc δ = r₀ - (r₀ - δ) := by ring
        _ ≤ r₀ - ⟪u, x⟫ := by linarith
        _ ≤ r₀ - ⟪u, y⟫ := by linarith [hu_sep y hyA]
        _ = ⟪u, r₀ • u - y⟫ := by
          rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm]
          ring
        _ ≤ ‖u‖ * ‖r₀ • u - y‖ := real_inner_le_norm u _
        _ = dist (r₀ • u) y := by rw [hu_norm, one_mul, dist_eq_norm]
    linarith
  constructor
  · rintro _ ⟨k, hkK, rfl⟩
    obtain ⟨a, haA, hka⟩ := exists_dist_lt_of_hausdorffDist_lt hkK hdKA hfinKA
    have hnorm_ka : ‖k - a‖ < δ := by rwa [← dist_eq_norm]
    set z : E := ((r₀ - δ) / δ) • (k - a)
    have hz_ball : z ∈ closedBall (0 : E) (r₀ - δ) := by
      rw [mem_closedBall_zero_iff, norm_smul,
        Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hδr.le) hδ₀.le)]
      calc (r₀ - δ) / δ * ‖k - a‖ ≤ (r₀ - δ) / δ * δ :=
          mul_le_mul_of_nonneg_left hnorm_ka.le (div_nonneg (sub_nonneg.mpr hδr.le) hδ₀.le)
        _ = r₀ - δ := div_mul_cancel₀ _ hδ₀.ne'
    have hzA : z ∈ A := hball_A hz_ball
    have hw1 : 0 ≤ 1 - δ / r₀ := sub_nonneg.mpr ((div_le_one hr₀).mpr hδr.le)
    have hw2 : 0 ≤ δ / r₀ := div_nonneg hδ₀.le hr₀.le
    have hcomb : (1 - δ / r₀) • a + (δ / r₀) • z ∈ A :=
      hA_conv haA hzA hw1 hw2 (sub_add_cancel 1 (δ / r₀))
    have heq : (1 - δ / r₀) • a + (δ / r₀) • z = (1 - δ / r₀) • k := by
      dsimp [z]
      rw [smul_smul, div_mul_div_cancel₀' hδ₀.ne',
        show (r₀ - δ) / r₀ = 1 - δ / r₀ by rw [sub_div, div_self hr₀.ne']]
      module
    rwa [heq] at hcomb
  · intro a haA
    obtain ⟨k, hkK, hak⟩ := exists_dist_lt_of_hausdorffDist_lt haA hd hfinAK
    have hnorm_ak : ‖a - k‖ < δ := by rwa [← dist_eq_norm]
    set z : E := (r₀ / δ) • (a - k)
    have hzK : z ∈ K := hball <| by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg hr₀.le hδ₀.le)]
      calc r₀ / δ * ‖a - k‖ ≤ r₀ / δ * δ :=
          mul_le_mul_of_nonneg_left hnorm_ak.le (div_nonneg hr₀.le hδ₀.le)
        _ = r₀ := div_mul_cancel₀ _ hδ₀.ne'
    set t : ℝ := 1 / (1 + δ / r₀)
    have h1p : 0 < 1 + δ / r₀ := by positivity
    have ht0 : 0 ≤ t := div_nonneg zero_le_one h1p.le
    have ht1 : 0 ≤ 1 - t := by
      dsimp [t]
      rw [sub_nonneg, div_le_one h1p]
      linarith [div_pos hδ₀ hr₀]
    have hcomb : t • k + (1 - t) • z ∈ K :=
      hK.convex hkK hzK ht0 ht1 (add_sub_cancel t 1)
    refine ⟨t • k + (1 - t) • z, hcomb, ?_⟩
    dsimp [t, z]
    have hr_ne : r₀ ≠ 0 := hr₀.ne'
    have hδ_ne : δ ≠ 0 := hδ₀.ne'
    have h1p_ne : 1 + δ / r₀ ≠ 0 := h1p.ne'
    rw [smul_add, smul_smul, smul_smul, smul_smul]
    have hc1 : (1 + δ / r₀) * (1 / (1 + δ / r₀)) = 1 := mul_one_div_cancel h1p_ne
    have hc2 : (1 + δ / r₀) * (1 - 1 / (1 + δ / r₀)) * (r₀ / δ) = 1 := by
      field_simp
      ring
    rw [hc1, hc2, one_smul, one_smul, add_sub_cancel]

end

section SymmDiffConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Hausdorff convergence implies eventual full-dimensionality and symmetric-difference (`L¹`)
convergence**: if `K` is a full-dimensional convex body in a finite-dimensional real inner product
space and `Kseq n` is eventually nonempty, compact, and convex with
`hausdorffDist (Kseq n) K → 0`, then `Kseq n` is eventually a full-dimensional convex body and
`volume.real (symmDiff (Kseq n) K) → 0`. -/
theorem tendsto_volume_real_symmDiff_of_tendsto_hausdorffDist [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : IsConvexBody K) {Kseq : ℕ → Set E}
    (h_ev : ∀ᶠ n in atTop, Convex ℝ (Kseq n) ∧ IsCompact (Kseq n) ∧ (Kseq n).Nonempty)
    (htend : Tendsto (fun n ↦ hausdorffDist (Kseq n) K) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, IsConvexBody (Kseq n)) ∧
      Tendsto (fun n ↦ volume.real (symmDiff (Kseq n) K)) atTop (𝓝 0) := by
  obtain ⟨x₀, _, h0_int, hK₀⟩ := hK.exists_mem_interior_zero_mem
  obtain ⟨r₀, hr₀_pos, hball_int⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
  set r₁ : ℝ := r₀ / 2
  have hr₁_pos : 0 < r₁ := half_pos hr₀_pos
  set K₀ : Set E := -x₀ +ᵥ K
  have hball_K₀ : closedBall (0 : E) r₁ ⊆ K₀ :=
    (closedBall_subset_ball (half_lt_self hr₀_pos)).trans hball_int
  have hhd_eq : ∀ n, hausdorffDist (-x₀ +ᵥ Kseq n) K₀ = hausdorffDist (Kseq n) K := by
    intro n
    have hiso : Isometry (fun x : E ↦ -x₀ + x) := Isometry.of_dist_eq fun x y ↦ by
      simp [dist_eq_norm]
    simpa [K₀, ← image_vadd, vadd_eq_add] using hausdorffDist_image hiso
  have hev_body : ∀ᶠ n in atTop, IsConvexBody (Kseq n) := by
    have hlt : ∀ᶠ n in atTop, hausdorffDist (Kseq n) K < r₁ / 2 :=
      htend.eventually (gt_mem_nhds (half_pos hr₁_pos))
    filter_upwards [h_ev, hlt] with n ⟨hc, hcp, hne⟩ hdn
    rw [← hhd_eq n] at hdn
    have hA_conv : Convex ℝ (-x₀ +ᵥ Kseq n) := hc.vadd (-x₀)
    have hA_comp : IsCompact (-x₀ +ᵥ Kseq n) := by
      simpa [← image_vadd] using hcp.image (continuous_const_vadd (-x₀))
    have hA_ne : (-x₀ +ᵥ Kseq n).Nonempty := hne.vadd_set
    have hsand := smul_subset_and_subset_smul_of_hausdorffDist_lt hK₀ hA_conv hA_comp hA_ne
      hr₁_pos hball_K₀ (half_pos hr₁_pos) (half_lt_self hr₁_pos) hdn
    have h12 : (1 - (r₁ / 2) / r₁ : ℝ) ≠ 0 := by
      rw [div_div_cancel_left₀ hr₁_pos.ne']
      norm_num
    have hint₀ : (interior (-x₀ +ᵥ Kseq n)).Nonempty :=
      (hK₀.smul h12).nonempty_interior.mono (interior_mono hsand.1)
    have hint : (interior (Kseq n)).Nonempty := by
      have himg := (Homeomorph.addLeft x₀).image_interior (-x₀ +ᵥ Kseq n)
      have heq_img : (Homeomorph.addLeft x₀) '' (-x₀ +ᵥ Kseq n) = Kseq n := by
        ext z
        simp [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
      rw [heq_img] at himg
      rw [← himg]
      exact hint₀.image _
    exact ⟨hc, hcp, hint⟩
  refine ⟨hev_body, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  set d : ℕ := Module.finrank ℝ E
  have hcont : Continuous (fun t : ℝ ↦ ((1 + t) ^ d - (1 - t) ^ d) * volume.real K₀) := by fun_prop
  have hlim0 : Tendsto (fun t : ℝ ↦ ((1 + t) ^ d - (1 - t) ^ d) * volume.real K₀) (𝓝 0) (𝓝 0) := by
    simpa using hcont.tendsto 0
  obtain ⟨η, hη_pos, hη_lt⟩ := Metric.mem_nhds_iff.mp (hlim0.eventually (gt_mem_nhds hε))
  set δ : ℝ := min (r₁ / 2) (η / 2 * r₁)
  have hδ_pos : 0 < δ := lt_min (half_pos hr₁_pos) (mul_pos (half_pos hη_pos) hr₁_pos)
  have hδ_lt_r₁ : δ < r₁ := (min_le_left _ _).trans_lt (half_lt_self hr₁_pos)
  have hδ_div_lt : δ / r₁ < η := by
    calc δ / r₁ ≤ (η / 2 * r₁) / r₁ :=
        div_le_div_of_nonneg_right (min_le_right _ _) hr₁_pos.le
      _ = η / 2 := mul_div_cancel_right₀ _ hr₁_pos.ne'
      _ < η := half_lt_self hη_pos
  filter_upwards [h_ev, htend.eventually (gt_mem_nhds hδ_pos)] with n ⟨hc, hcp, hne⟩ hdn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  rw [← hhd_eq n] at hdn
  have hA_conv : Convex ℝ (-x₀ +ᵥ Kseq n) := hc.vadd (-x₀)
  have hA_comp : IsCompact (-x₀ +ᵥ Kseq n) := by
    simpa [← image_vadd] using hcp.image (continuous_const_vadd (-x₀))
  have hA_ne : (-x₀ +ᵥ Kseq n).Nonempty := hne.vadd_set
  obtain ⟨hsub1, hsub2⟩ := smul_subset_and_subset_smul_of_hausdorffDist_lt hK₀ hA_conv hA_comp hA_ne
    hr₁_pos hball_K₀ hδ_pos hδ_lt_r₁ hdn
  set t : ℝ := δ / r₁
  have ht_pos : 0 < t := div_pos hδ_pos hr₁_pos
  have ht_lt1 : t < 1 := (div_lt_one hr₁_pos).mpr hδ_lt_r₁
  have h0_K₀ : (0 : E) ∈ K₀ := interior_subset h0_int
  have hsub_K₀_1 : (1 - t) • K₀ ⊆ K₀ := by
    rintro _ ⟨y, hy, rfl⟩
    have := hK₀.convex hy h0_K₀ (sub_nonneg.mpr ht_lt1.le) ht_pos.le (sub_add_cancel 1 t)
    simpa using this
  have hsub_K₀_2 : K₀ ⊆ (1 + t) • K₀ := fun y hy ↦
    Convex.mem_smul_of_zero_mem hK₀.convex h0_K₀ hy (by linarith)
  have hsymm_sub : symmDiff (-x₀ +ᵥ Kseq n) K₀ ⊆ (1 + t) • K₀ \ (1 - t) • K₀ := by
    rintro z (⟨hzA, hzK⟩ | ⟨hzK, hzA⟩)
    · exact ⟨hsub2 hzA, fun h1 ↦ hzK (hsub_K₀_1 h1)⟩
    · exact ⟨hsub_K₀_2 hzK, fun h1 ↦ hzA (hsub1 h1)⟩
  have htrans_eq :
      volume.real (symmDiff (Kseq n) K) = volume.real (symmDiff (-x₀ +ᵥ Kseq n) K₀) := by
    have hset : -x₀ +ᵥ symmDiff (Kseq n) K = symmDiff (-x₀ +ᵥ Kseq n) K₀ := by
      ext z
      simp only [mem_vadd_set_iff_neg_vadd_mem, mem_symmDiff, K₀, neg_neg]
    rw [← hset, ← image_vadd, measureReal_def, measureReal_def]
    simp only [vadd_eq_add, image_add_left, measure_preimage_add]
  have h_outer_fin : volume ((1 + t) • K₀) ≠ ⊤ :=
    (hK₀.isCompact.smul (1 + t)).measure_lt_top.ne
  have h_inner_meas : MeasurableSet ((1 - t) • K₀) :=
    (hK₀.isCompact.smul (1 - t)).isClosed.measurableSet
  have h_inner_sub_outer : (1 - t) • K₀ ⊆ (1 + t) • K₀ := hsub_K₀_1.trans hsub_K₀_2
  have hvol_diff :
      volume.real ((1 + t) • K₀ \ (1 - t) • K₀) =
        ((1 + t) ^ d - (1 - t) ^ d) * volume.real K₀ := by
    have hadd := measureReal_sdiff_add_inter (μ := volume) (s := (1 + t) • K₀)
      h_inner_meas h_outer_fin
    rw [inter_eq_self_of_subset_right h_inner_sub_outer] at hadd
    have hv1 : volume.real ((1 + t) • K₀) = (1 + t) ^ d * volume.real K₀ :=
      volumeReal_smul_nonneg (by linarith) K₀
    have hv2 : volume.real ((1 - t) • K₀) = (1 - t) ^ d * volume.real K₀ :=
      volumeReal_smul_nonneg (by linarith) K₀
    linarith
  have ht_ball : t ∈ ball (0 : ℝ) η := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact hδ_div_lt
  calc volume.real (symmDiff (Kseq n) K)
      = volume.real (symmDiff (-x₀ +ᵥ Kseq n) K₀) := htrans_eq
    _ ≤ volume.real ((1 + t) • K₀ \ (1 - t) • K₀) :=
        measureReal_mono hsymm_sub (measure_ne_top_of_subset sdiff_subset h_outer_fin)
    _ = ((1 + t) ^ d - (1 - t) ^ d) * volume.real K₀ := hvol_diff
    _ < ε := hη_lt ht_ball

/-- **Equivalence of Hausdorff and symmetric-difference convergence for uniformly bounded convex
sets**: if `K` is a full-dimensional convex body and `Kseq n` is eventually nonempty, compact,
convex, and contained in `closedBall 0 R`, then `hausdorffDist (Kseq n) K → 0` if and only if
`volume.real (symmDiff (Kseq n) K) → 0`. -/
theorem tendsto_hausdorffDist_iff_tendsto_volume_real_symmDiff [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : IsConvexBody K) {Kseq : ℕ → Set E} {R : ℝ}
    (h_ev : ∀ᶠ n in atTop,
      Convex ℝ (Kseq n) ∧ IsCompact (Kseq n) ∧ (Kseq n).Nonempty ∧ Kseq n ⊆ closedBall (0 : E) R) :
    Tendsto (fun n ↦ hausdorffDist (Kseq n) K) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ volume.real (symmDiff (Kseq n) K)) atTop (𝓝 0) := by
  constructor
  · intro htend
    exact (tendsto_volume_real_symmDiff_of_tendsto_hausdorffDist hK
      (h_ev.mono fun n hn ↦ ⟨hn.1, hn.2.1, hn.2.2.1⟩) htend).2
  · intro hsymm
    obtain ⟨N, hN⟩ := eventually_atTop.mp h_ev
    set R' : ℝ := max R 0
    obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall 0
    set B_rad : ℝ := max R' M
    let Bseq : ℕ → ConvexBody E := fun n ↦
      if hn : N ≤ n then ⟨Kseq n, (hN n hn).1, (hN n hn).2.1, (hN n hn).2.2.1⟩
      else hK.toConvexBody
    have hB_mem : ∀ n, Bseq n ∈ {L : ConvexBody E | (L : Set E) ⊆ closedBall (0 : E) B_rad} := by
      intro n
      dsimp [Bseq]
      split_ifs with hn
      · exact (hN n hn).2.2.2.trans (closedBall_subset_closedBall
          ((le_max_left R 0).trans (le_max_left R' M)))
      · exact hM.trans (closedBall_subset_closedBall (le_max_right R' M))
    have hB_eq : ∀ᶠ n in atTop, hausdorffDist (Kseq n) K = dist (Bseq n) hK.toConvexBody := by
      filter_upwards [eventually_ge_atTop N] with n hn
      simp only [Bseq, hn, ↓reduceDIte]
      rfl
    rw [tendsto_congr' hB_eq]
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    have hcompact : IsCompact {L : ConvexBody E | (L : Set E) ⊆ closedBall (0 : E) B_rad} :=
      ConvexBody.isCompact_setOf_subset (isCompact_closedBall (0 : E) B_rad)
    obtain ⟨L, _, φ, hφ, hlimL⟩ := hcompact.tendsto_subseq (fun k ↦ hB_mem (ns k))
    refine ⟨φ, ?_⟩
    have hnsφ_top : Tendsto (fun k ↦ ns (φ k)) atTop atTop := hns.comp hφ.tendsto_atTop
    have hsymm_sub : Tendsto (fun k ↦ volume.real (symmDiff (Bseq (ns (φ k)) : Set E) K))
        atTop (𝓝 0) := by
      have heq : ∀ᶠ k in atTop,
          volume.real (symmDiff (Kseq (ns (φ k))) K) =
            volume.real (symmDiff (Bseq (ns (φ k)) : Set E) K) := by
        filter_upwards [hnsφ_top.eventually (eventually_ge_atTop N)] with k hk
        simp [Bseq, hk]
      exact (hsymm.comp hnsφ_top).congr' heq
    have hint_sub : interior K ⊆ (L : Set E) := by
      intro x hx_int
      by_contra hx_notL
      have hpos : 0 < infDist x (L : Set E) :=
        (L.isClosed.notMem_iff_infDist_pos L.nonempty).mp hx_notL
      obtain ⟨r, hr_pos, hr_sub⟩ :=
        Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int)
      set ρ : ℝ := min (r / 2) (infDist x (L : Set E) / 3)
      have hρ_pos : 0 < ρ := lt_min (half_pos hr_pos) (by linarith)
      have hball_K : ball x ρ ⊆ K :=
        (ball_subset_ball (min_le_left _ _)).trans
          ((ball_subset_ball (half_lt_self hr_pos).le).trans hr_sub)
      have hev_disj : ∀ᶠ k in atTop, Disjoint (ball x ρ) (Bseq (ns (φ k)) : Set E) := by
        have hd_lt : ∀ᶠ k in atTop, dist (Bseq (ns (φ k))) L < ρ :=
          (tendsto_iff_dist_tendsto_zero.mp hlimL).eventually (gt_mem_nhds hρ_pos)
        filter_upwards [hd_lt] with k hdk
        rw [Set.disjoint_left]
        intro y hy_ball hy_Bk
        have hfin : hausdorffEDist (Bseq (ns (φ k)) : Set E) (L : Set E) ≠ ⊤ :=
          hausdorffEDist_ne_top_of_nonempty_of_bounded (Bseq _).nonempty L.nonempty
            (Bseq _).isBounded L.isBounded
        obtain ⟨z, hzL, hyz⟩ := exists_dist_lt_of_hausdorffDist_lt hy_Bk hdk hfin
        have hxz : infDist x (L : Set E) ≤ dist x z := infDist_le_dist_of_mem hzL
        have hxy : dist x y < ρ := mem_ball'.mp hy_ball
        have htri : dist x z ≤ dist x y + dist y z := dist_triangle x y z
        have hρ_le : ρ ≤ infDist x (L : Set E) / 3 := min_le_right _ _
        linarith
      have hball_vol_pos : 0 < volume.real (ball x ρ) := by
        have hv0 : 0 < volume (ball x ρ) :=
          isOpen_ball.measure_pos volume (nonempty_ball.mpr hρ_pos)
        exact ENNReal.toReal_pos hv0.ne' measure_ball_lt_top.ne
      have hev_ge : ∀ᶠ k in atTop,
          volume.real (ball x ρ) ≤ volume.real (symmDiff (Bseq (ns (φ k)) : Set E) K) := by
        filter_upwards [hev_disj] with k hdisj
        have hsub_symm : ball x ρ ⊆ symmDiff (Bseq (ns (φ k)) : Set E) K :=
          fun y hy ↦ Or.inr ⟨hball_K hy, Set.disjoint_left.mp hdisj hy⟩
        have hfin_symm : volume (symmDiff (Bseq (ns (φ k)) : Set E) K) ≠ ⊤ :=
          measure_symmDiff_ne_top (Bseq _).isCompact.measure_lt_top.ne hK.volume_ne_top
        exact measureReal_mono hsub_symm hfin_symm
      have hle0 : volume.real (ball x ρ) ≤ 0 :=
        le_of_tendsto_of_tendsto tendsto_const_nhds hsymm_sub hev_ge
      linarith
    have hKL : K ⊆ (L : Set E) := by
      have hcl : K = closure (interior K) :=
        ((hK.convex.closure_interior_eq_closure_of_nonempty_interior hK.nonempty_interior).trans
          hK.isClosed.closure_eq).symm
      rw [hcl]
      exact closure_minimal hint_sub L.isClosed
    have hL_body : IsConvexBody (L : Set E) :=
      ⟨L.convex, L.isCompact, hK.nonempty_interior.mono (interior_mono hKL)⟩
    have hhd_L : Tendsto (fun k ↦ hausdorffDist (Bseq (ns (φ k)) : Set E) (L : Set E))
        atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.mp hlimL
    have hsymm_L : Tendsto (fun k ↦ volume.real (symmDiff (Bseq (ns (φ k)) : Set E) (L : Set E)))
        atTop (𝓝 0) :=
      (tendsto_volume_real_symmDiff_of_tendsto_hausdorffDist hL_body
        (.of_forall fun _ ↦ ⟨(Bseq _).convex, (Bseq _).isCompact, (Bseq _).nonempty⟩) hhd_L).2
    have hvol_le : volume.real (L : Set E) ≤ volume.real K := by
      have hdiff_le : ∀ k,
          volume.real ((L : Set E) \ K) ≤
            volume.real (symmDiff (Bseq (ns (φ k)) : Set E) (L : Set E)) +
              volume.real (symmDiff (Bseq (ns (φ k)) : Set E) K) := by
        intro k
        have hsub_u : (L : Set E) \ K ⊆
            symmDiff (Bseq (ns (φ k)) : Set E) (L : Set E) ∪
              symmDiff (Bseq (ns (φ k)) : Set E) K := by
          intro z ⟨hzL, hzK⟩
          by_cases hzB : z ∈ (Bseq (ns (φ k)) : Set E)
          · exact Or.inr (Or.inl ⟨hzB, hzK⟩)
          · exact Or.inl (Or.inr ⟨hzL, hzB⟩)
        have hf1 : volume (symmDiff (Bseq (ns (φ k)) : Set E) (L : Set E)) ≠ ⊤ :=
          measure_symmDiff_ne_top (Bseq _).isCompact.measure_lt_top.ne
            L.isCompact.measure_lt_top.ne
        have hf2 : volume (symmDiff (Bseq (ns (φ k)) : Set E) K) ≠ ⊤ :=
          measure_symmDiff_ne_top (Bseq _).isCompact.measure_lt_top.ne hK.volume_ne_top
        exact (measureReal_mono hsub_u (measure_union_ne_top hf1 hf2)).trans
          (measureReal_union_le _ _)
      have hdiff_zero : volume.real ((L : Set E) \ K) ≤ 0 := by
        refine le_of_tendsto_of_tendsto (b := atTop) tendsto_const_nhds ?_ (.of_forall hdiff_le)
        simpa using hsymm_L.add hsymm_sub
      have hadd := measureReal_sdiff_add_inter (μ := volume) (s := (L : Set E))
        hK.measurableSet L.isCompact.measure_lt_top.ne
      rw [inter_eq_self_of_subset_right hKL] at hadd
      linarith
    have hLK_eq : K = (L : Set E) :=
      eq_of_subset_of_volume_real_le hK.isClosed L.convex hK.nonempty_interior hKL L.isBounded
        hvol_le
    have hL_eq_K : L = hK.toConvexBody := ConvexBody.ext hLK_eq.symm
    rw [hL_eq_K] at hlimL
    exact tendsto_iff_dist_tendsto_zero.mp hlimL

/-- Volume continuity under symmetric-difference convergence to a finite-measure set. -/
theorem tendsto_volume_real_of_tendsto_volume_real_symmDiff [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_meas : MeasurableSet K) (hK_fin : volume K ≠ ⊤) {Kseq : ℕ → Set E}
    (h_ev : ∀ᶠ n in atTop, MeasurableSet (Kseq n) ∧ volume (Kseq n) ≠ ⊤)
    (hsymm : Tendsto (fun n ↦ volume.real (symmDiff (Kseq n) K)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ volume.real (Kseq n)) atTop (𝓝 (volume.real K)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h_ev, hsymm.eventually (gt_mem_nhds hε)] with n ⟨hmn, hfn⟩ hsn
  rw [Real.dist_eq]
  have h1 := measureReal_sdiff_add_inter (μ := volume) (s := Kseq n) hK_meas hfn
  have h2 := measureReal_sdiff_add_inter (μ := volume) (s := K) hmn hK_fin
  rw [inter_comm] at h2
  have hfin_symm : volume (symmDiff (Kseq n) K) ≠ ⊤ := measure_symmDiff_ne_top hfn hK_fin
  have hle1 : volume.real (Kseq n \ K) ≤ volume.real (symmDiff (Kseq n) K) :=
    measureReal_mono subset_union_left hfin_symm
  have hle2 : volume.real (K \ Kseq n) ≤ volume.real (symmDiff (Kseq n) K) :=
    measureReal_mono subset_union_right hfin_symm
  have habs : |volume.real (Kseq n) - volume.real K| ≤ volume.real (symmDiff (Kseq n) K) := by
    rw [abs_le]
    constructor <;> linarith [measureReal_nonneg (μ := volume) (s := K \ Kseq n),
      measureReal_nonneg (μ := volume) (s := Kseq n \ K)]
  exact habs.trans_lt hsn

/-- Volume continuity for sequences of compact convex sets converging in Hausdorff distance to a
full-dimensional convex body. -/
theorem tendsto_volume_real_of_tendsto_hausdorffDist [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : IsConvexBody K) {Kseq : ℕ → Set E}
    (h_ev : ∀ᶠ n in atTop, Convex ℝ (Kseq n) ∧ IsCompact (Kseq n) ∧ (Kseq n).Nonempty)
    (htend : Tendsto (fun n ↦ hausdorffDist (Kseq n) K) atTop (𝓝 0)) :
    Tendsto (fun n ↦ volume.real (Kseq n)) atTop (𝓝 (volume.real K)) :=
  tendsto_volume_real_of_tendsto_volume_real_symmDiff hK.measurableSet hK.volume_ne_top
    (h_ev.mono fun _ hn ↦ ⟨hn.2.1.isClosed.measurableSet, hn.2.1.measure_lt_top.ne⟩)
    (tendsto_volume_real_symmDiff_of_tendsto_hausdorffDist hK h_ev htend).2

/-- **Lower semicontinuity of boundary `(dim E - 1)`-Hausdorff measure** under Hausdorff convergence
of nonempty compact convex sets to a full-dimensional convex body. -/
theorem euclideanHausdorffMeasure_frontier_le_liminf_of_tendsto_hausdorffDist
    [MeasurableSpace E] [BorelSpace E] {K : Set E} (hK : IsConvexBody K)
    {Kseq : ℕ → Set E}
    (h_ev : ∀ᶠ n in atTop, Convex ℝ (Kseq n) ∧ IsCompact (Kseq n) ∧ (Kseq n).Nonempty)
    (htend : Tendsto (fun n ↦ hausdorffDist (Kseq n) K) atTop (𝓝 0)) :
    μHE[Module.finrank ℝ E - 1] (frontier K) ≤
      liminf (fun n ↦ μHE[Module.finrank ℝ E - 1] (frontier (Kseq n))) atTop := by
  obtain ⟨hev_body, hsymm⟩ :=
    tendsto_volume_real_symmDiff_of_tendsto_hausdorffDist hK h_ev htend
  have hsymm_enn : Tendsto (fun n ↦ volume (symmDiff (Kseq n) K)) atTop (𝓝 0) := by
    have heq : ∀ᶠ n in atTop,
        volume (symmDiff (Kseq n) K) = ENNReal.ofReal (volume.real (symmDiff (Kseq n) K)) := by
      filter_upwards [hev_body] with n hn
      exact (ENNReal.ofReal_toReal (measure_symmDiff_ne_top hn.volume_ne_top hK.volume_ne_top)).symm
    rw [tendsto_congr' heq, ← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal hsymm
  have hper_le :
      TauCeti.perimeter volume (⊤ : Opens E) K ≤
        liminf (fun n ↦ TauCeti.perimeter volume (⊤ : Opens E) (Kseq n)) atTop := by
    refine TauCeti.perimeter_le_liminf (hev_body.mono fun n hn ↦ hn.nullMeasurableSet)
      hK.nullMeasurableSet fun C _ _ ↦ ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsymm_enn
      (fun _ ↦ bot_le) fun n ↦ measure_mono inter_subset_left
  have hper_K :
      TauCeti.perimeter volume (⊤ : Opens E) K = μHE[Module.finrank ℝ E - 1] (frontier K) :=
    hK.convex.perimeter_eq_euclideanHausdorffMeasure_frontier_of_nonempty_interior
      hK.nonempty_interior
  have hper_seq : ∀ᶠ n in atTop,
      TauCeti.perimeter volume (⊤ : Opens E) (Kseq n) =
        μHE[Module.finrank ℝ E - 1] (frontier (Kseq n)) := by
    filter_upwards [hev_body] with n hn
    exact hn.convex.perimeter_eq_euclideanHausdorffMeasure_frontier_of_nonempty_interior
      hn.nonempty_interior
  rw [hper_K, liminf_congr hper_seq] at hper_le
  exact hper_le

/-- Lower semicontinuity of boundary `(dim E - 1)`-Hausdorff measure under uniformly bounded
symmetric-difference convergence to a full-dimensional convex body. -/
theorem euclideanHausdorffMeasure_frontier_le_liminf_of_tendsto_volume_real_symmDiff
    [MeasurableSpace E] [BorelSpace E] {K : Set E} (hK : IsConvexBody K)
    {Kseq : ℕ → Set E} {R : ℝ}
    (h_ev : ∀ᶠ n in atTop,
      Convex ℝ (Kseq n) ∧ IsCompact (Kseq n) ∧ (Kseq n).Nonempty ∧ Kseq n ⊆ closedBall (0 : E) R)
    (hsymm : Tendsto (fun n ↦ volume.real (symmDiff (Kseq n) K)) atTop (𝓝 0)) :
    μHE[Module.finrank ℝ E - 1] (frontier K) ≤
      liminf (fun n ↦ μHE[Module.finrank ℝ E - 1] (frontier (Kseq n))) atTop :=
  euclideanHausdorffMeasure_frontier_le_liminf_of_tendsto_hausdorffDist hK
    (h_ev.mono fun _ hn ↦ ⟨hn.1, hn.2.1, hn.2.2.1⟩)
    ((tendsto_hausdorffDist_iff_tendsto_volume_real_symmDiff hK h_ev).mpr hsymm)

/-- **Continuity of power-weighted boundary-distance integrals** under Hausdorff convergence to a
full-dimensional convex body (`p > 0`). -/
theorem tendsto_setIntegral_infDist_frontier_rpow_of_tendsto_hausdorffDist
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {K : Set E} (hK : IsConvexBody K)
    {Kseq : ℕ → Set E} {p : ℝ} (hp : 0 < p)
    (h_ev : ∀ᶠ n in atTop, Convex ℝ (Kseq n) ∧ IsCompact (Kseq n) ∧ (Kseq n).Nonempty)
    (htend : Tendsto (fun n ↦ hausdorffDist (Kseq n) K) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x in Kseq n, infDist x (frontier (Kseq n)) ^ p) atTop
      (𝓝 (∫ x in K, infDist x (frontier K) ^ p)) := by
  obtain ⟨hev_body, _⟩ :=
    tendsto_volume_real_symmDiff_of_tendsto_hausdorffDist hK h_ev htend
  obtain ⟨M, hM_pos, hKM⟩ := hK.isBounded.exists_pos_norm_le
  set B : Set E := closedBall (0 : E) (M + 1)
  have hK_sub_B : K ⊆ B := fun x hx ↦ mem_closedBall_zero_iff.mpr (by linarith [hKM x hx])
  have hev_sub_B : ∀ᶠ n in atTop, Kseq n ⊆ B := by
    filter_upwards [hev_body, htend.eventually (gt_mem_nhds zero_lt_one)] with n hn hdn x hx
    have hfin : hausdorffEDist (Kseq n) K ≠ ⊤ :=
      hausdorffEDist_ne_top_of_nonempty_of_bounded hn.nonempty hK.nonempty hn.isBounded hK.isBounded
    obtain ⟨y, hyK, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt hx hdn hfin
    rw [mem_closedBall_zero_iff]
    have h1 : ‖x - y‖ < 1 := by rwa [← dist_eq_norm]
    have h2 : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
      calc ‖x‖ = ‖y + (x - y)‖ := by abel_nf
        _ ≤ ‖y‖ + ‖x - y‖ := norm_add_le _ _
    linarith [hKM y hyK]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_body.and hev_sub_B)
  let F : ℕ → E → ℝ := fun n x ↦
    if hn : N ≤ n then (Kseq n).indicator (fun z ↦ infDist z (frontier (Kseq n)) ^ p) x
    else K.indicator (fun z ↦ infDist z (frontier K) ^ p) x
  let f : E → ℝ := K.indicator (fun z ↦ infDist z (frontier K) ^ p)
  have hF_eq : ∀ᶠ n in atTop,
      (∫ x in Kseq n, infDist x (frontier (Kseq n)) ^ p) = ∫ x, F n x := by
    filter_upwards [eventually_ge_atTop N] with n hn
    simp [F, hn, integral_indicator (hN n hn).1.measurableSet]
  rw [tendsto_congr' hF_eq, ← integral_indicator hK.measurableSet]
  set C_bd : ℝ := (2 * (M + 1)) ^ p
  let bound : E → ℝ := B.indicator (fun _ ↦ C_bd)
  have hbound_int : Integrable bound volume :=
    IntegrableOn.integrable_indicator
      (integrableOn_const (hs := (isCompact_closedBall (0 : E) (M + 1)).measure_lt_top.ne))
      isClosed_closedBall.measurableSet
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) volume := by
    intro n
    dsimp [F]
    split_ifs with hn
    · exact (((continuous_infDist_pt _).rpow_const fun _ ↦ Or.inr hp.le).aestronglyMeasurable
        ).indicator (hN n hn).1.measurableSet
    · exact (((continuous_infDist_pt _).rpow_const fun _ ↦ Or.inr hp.le).aestronglyMeasurable
        ).indicator hK.measurableSet
  have h_inf_le : ∀ {S : Set E}, IsConvexBody S → S ⊆ B → ∀ x ∈ S,
      infDist x (frontier S) ^ p ≤ C_bd := by
    intro S hS hSB x hxS
    obtain ⟨q, hq⟩ := hS.frontier_nonempty
    have hqS : q ∈ S := hS.isClosed.closure_eq ▸ frontier_subset_closure hq
    have hxB : ‖x‖ ≤ M + 1 := mem_closedBall_zero_iff.mp (hSB hxS)
    have hqB : ‖q‖ ≤ M + 1 := mem_closedBall_zero_iff.mp (hSB hqS)
    have hd_le : infDist x (frontier S) ≤ 2 * (M + 1) := by
      calc infDist x (frontier S) ≤ dist x q := infDist_le_dist_of_mem hq
        _ = ‖x - q‖ := dist_eq_norm x q
        _ ≤ ‖x‖ + ‖q‖ := norm_sub_le x q
        _ ≤ 2 * (M + 1) := by linarith
    exact Real.rpow_le_rpow infDist_nonneg hd_le hp.le
  have hF_bound : ∀ n, ∀ᵐ x ∂volume, ‖F n x‖ ≤ bound x := by
    intro n
    refine .of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs]
    dsimp [F, bound]
    split_ifs with hn
    · by_cases hx : x ∈ Kseq n
      · rw [indicator_of_mem hx, indicator_of_mem ((hN n hn).2 hx),
          abs_of_nonneg (Real.rpow_nonneg infDist_nonneg p)]
        exact h_inf_le (hN n hn).1 (hN n hn).2 x hx
      · rw [indicator_of_notMem hx, abs_zero]
        exact indicator_nonneg (fun _ _ ↦ by positivity) x
    · by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, indicator_of_mem (hK_sub_B hx),
          abs_of_nonneg (Real.rpow_nonneg infDist_nonneg p)]
        exact h_inf_le hK hK_sub_B x hx
      · rw [indicator_of_notMem hx, abs_zero]
        exact indicator_nonneg (fun _ _ ↦ by positivity) x
  have hfr_null : volume (frontier K) = 0 := hK.convex.addHaar_frontier volume
  have hhd_fr : Tendsto (fun n ↦
      if hn : N ≤ n then hausdorffDist (frontier (Kseq n)) (frontier K) else 0) atTop (𝓝 0) := by
    have heq : ∀ᶠ n in atTop,
        hausdorffDist (Kseq n) K =
          if hn : N ≤ n then hausdorffDist (frontier (Kseq n)) (frontier K) else 0 := by
      filter_upwards [eventually_ge_atTop N] with n hn
      simp only [hn, ↓reduceDIte]
      exact ((hN n hn).1.hausdorffDist_frontier_eq hK).symm
    exact htend.congr' heq
  have hF_lim : ∀ᵐ x ∂volume, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x)) := by
    have hae : ∀ᵐ x ∂volume, x ∉ frontier K := by
      rw [ae_iff]
      simpa using hfr_null
    filter_upwards [hae] with x hx_nfr
    by_cases hxK : x ∈ K
    · have hpos_fr : 0 < infDist x (frontier K) :=
        (isClosed_frontier.notMem_iff_infDist_pos hK.frontier_nonempty).mp hx_nfr
      have hev_mem : ∀ᶠ n in atTop, x ∈ Kseq n := by
        filter_upwards [eventually_ge_atTop N,
          htend.eventually (gt_mem_nhds (half_pos hpos_fr))] with n hn hdn
        by_contra hx_not
        have hfin : hausdorffEDist K (Kseq n) ≠ ⊤ :=
          hausdorffEDist_ne_top_of_nonempty_of_bounded hK.nonempty (hN n hn).1.nonempty
            hK.isBounded (hN n hn).1.isBounded
        have hdn' : hausdorffDist K (Kseq n) < infDist x (frontier K) / 2 := by
          rwa [hausdorffDist_comm]
        obtain ⟨y, hy_Kn, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt hxK hdn' hfin
        obtain ⟨q, hq_seg, hq_fr⟩ := (convex_segment y x).isPreconnected.inter_frontier_nonempty
          ⟨y, left_mem_segment ℝ y x, hy_Kn⟩ ⟨x, right_mem_segment ℝ y x, hx_not⟩
        have hxq : dist x q ≤ dist x y := by
          have hq_ball : q ∈ closedBall x (dist x y) :=
            (convex_closedBall x (dist x y)).segment_subset
              (mem_closedBall.mpr (dist_comm y x ▸ le_rfl)) (mem_closedBall_self dist_nonneg) hq_seg
          simpa [dist_comm] using mem_closedBall.mp hq_ball
        have hfr_eq : hausdorffDist (frontier (Kseq n)) (frontier K) = hausdorffDist (Kseq n) K :=
          (hN n hn).1.hausdorffDist_frontier_eq hK
        have hfin_fr : hausdorffEDist (frontier (Kseq n)) (frontier K) ≠ ⊤ :=
          hausdorffEDist_ne_top_of_nonempty_of_bounded (hN n hn).1.frontier_nonempty
            hK.frontier_nonempty (hN n hn).1.isCompact_frontier.isBounded
            hK.isCompact_frontier.isBounded
        have hinf_le : infDist x (frontier K) ≤
            infDist x (frontier (Kseq n)) + hausdorffDist (frontier (Kseq n)) (frontier K) :=
          infDist_le_infDist_add_hausdorffDist hfin_fr
        have hinf_Kn : infDist x (frontier (Kseq n)) ≤ dist x q := infDist_le_dist_of_mem hq_fr
        linarith
      have h_inf_tend : Tendsto (fun n ↦
          if hn : N ≤ n then infDist x (frontier (Kseq n)) else infDist x (frontier K))
          atTop (𝓝 (infDist x (frontier K))) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [eventually_ge_atTop N, hhd_fr.eventually (gt_mem_nhds hε)] with n hn hfr_lt
        simp only [hn, ↓reduceDIte] at hfr_lt ⊢
        rw [Real.dist_eq, abs_lt]
        have hfr_lt' : hausdorffDist (frontier (Kseq n)) (frontier K) < ε := by
          simpa [Real.dist_eq, abs_of_nonneg hausdorffDist_nonneg] using hfr_lt
        have hfin1 : hausdorffEDist (frontier K) (frontier (Kseq n)) ≠ ⊤ :=
          hausdorffEDist_ne_top_of_nonempty_of_bounded hK.frontier_nonempty
            (hN n hn).1.frontier_nonempty hK.isCompact_frontier.isBounded
            (hN n hn).1.isCompact_frontier.isBounded
        have hfin2 : hausdorffEDist (frontier (Kseq n)) (frontier K) ≠ ⊤ := by
          rwa [hausdorffEDist_comm]
        have h1 := infDist_le_infDist_add_hausdorffDist (x := x) hfin1
        have h2 := infDist_le_infDist_add_hausdorffDist (x := x) hfin2
        rw [hausdorffDist_comm] at h1
        constructor <;> linarith
      have hrpow : Tendsto (fun n ↦
          (if hn : N ≤ n then infDist x (frontier (Kseq n)) else infDist x (frontier K)) ^ p)
          atTop (𝓝 (infDist x (frontier K) ^ p)) :=
        h_inf_tend.rpow_const (Or.inr hp.le)
      have heq_F : ∀ᶠ n in atTop,
          (if hn : N ≤ n then infDist x (frontier (Kseq n)) else infDist x (frontier K)) ^ p =
            F n x := by
        filter_upwards [eventually_ge_atTop N, hev_mem] with n hn hxn
        simp [F, hn, hxn]
      simpa [f, hxK] using hrpow.congr' heq_F
    · have hpos_K : 0 < infDist x K :=
        (hK.isClosed.notMem_iff_infDist_pos hK.nonempty).mp hxK
      have hev_notMem : ∀ᶠ n in atTop, x ∉ Kseq n := by
        filter_upwards [eventually_ge_atTop N, htend.eventually (gt_mem_nhds hpos_K)] with n hn hdn
          hxn
        have hfin : hausdorffEDist (Kseq n) K ≠ ⊤ :=
          hausdorffEDist_ne_top_of_nonempty_of_bounded (hN n hn).1.nonempty hK.nonempty
            (hN n hn).1.isBounded hK.isBounded
        have hle := infDist_le_hausdorffDist_of_mem hxn hfin
        linarith
      have heq0 : ∀ᶠ n in atTop, (0 : ℝ) = F n x := by
        filter_upwards [eventually_ge_atTop N, hev_notMem] with n hn hxn
        simp [F, hn, hxn]
      simpa [f, hxK] using tendsto_const_nhds.congr' heq0
  exact tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim

/-- Continuity of power-weighted boundary-distance integrals under uniformly bounded
symmetric-difference convergence to a full-dimensional convex body (`p > 0`). -/
theorem tendsto_setIntegral_infDist_frontier_rpow_of_tendsto_volume_real_symmDiff
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {K : Set E} (hK : IsConvexBody K)
    {Kseq : ℕ → Set E} {R p : ℝ} (hp : 0 < p)
    (h_ev : ∀ᶠ n in atTop,
      Convex ℝ (Kseq n) ∧ IsCompact (Kseq n) ∧ (Kseq n).Nonempty ∧ Kseq n ⊆ closedBall (0 : E) R)
    (hsymm : Tendsto (fun n ↦ volume.real (symmDiff (Kseq n) K)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x in Kseq n, infDist x (frontier (Kseq n)) ^ p) atTop
      (𝓝 (∫ x in K, infDist x (frontier K) ^ p)) :=
  tendsto_setIntegral_infDist_frontier_rpow_of_tendsto_hausdorffDist hK hp
    (h_ev.mono fun _ hn ↦ ⟨hn.1, hn.2.1, hn.2.2.1⟩)
    ((tendsto_hausdorffDist_iff_tendsto_volume_real_symmDiff hK h_ev).mpr hsymm)

end SymmDiffConvergence

/-! ### 4. Half-Space Cut Monotonicity of Boundary Distance -/

section HalfSpaceCut

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Pointwise half-space cut monotonicity of boundary distance**: intersecting a compact
set `K` in a real inner product space with a closed half-space `{z | c ≤ ⟪z, u⟫}` can only
decrease the distance from any surviving point `x ∈ K ∩ {z | c ≤ ⟪z, u⟫}` to the boundary. -/
theorem infDist_frontier_inter_halfSpace_le [Nontrivial E] {K : Set E}
    (hK_comp : IsCompact K) (u : E) (c : ℝ) {x : E}
    (hx : x ∈ K ∩ {z : E | c ≤ ⟪z, u⟫}) :
    infDist x (frontier (K ∩ {z : E | c ≤ ⟪z, u⟫})) ≤ infDist x (frontier K) := by
  set H : Set E := {z : E | c ≤ ⟪z, u⟫}
  have hK_ne : K.Nonempty := ⟨x, hx.1⟩
  have hfrK_ne : (frontier K).Nonempty := frontier_nonempty_of_isCompact_nonempty hK_comp hK_ne
  have hfrK_comp : IsCompact (frontier K) :=
    hK_comp.of_isClosed_subset isClosed_frontier hK_comp.isClosed.frontier_subset
  obtain ⟨y, hy_frK, hxy⟩ := hfrK_comp.exists_infDist_eq_dist hfrK_ne x
  rw [hxy]
  by_cases hyH : y ∈ H
  · have hy_frKH : y ∈ frontier (K ∩ H) := by
      refine ⟨subset_closure ⟨hK_comp.isClosed.closure_eq ▸ frontier_subset_closure hy_frK, hyH⟩,
        fun hy_int ↦ hy_frK.2 ?_⟩
      exact interior_mono inter_subset_left hy_int
    exact infDist_le_dist_of_mem hy_frKH
  · have hH_closed : IsClosed H :=
      isClosed_le continuous_const (Continuous.inner continuous_id continuous_const)
    have hKH_comp : IsCompact (K ∩ H) := hK_comp.inter_right hH_closed
    have hfrKH_ne : (frontier (K ∩ H)).Nonempty :=
      frontier_nonempty_of_isCompact_nonempty hKH_comp ⟨x, hx⟩
    obtain ⟨q, hq_seg, hq_fr⟩ := (convex_segment x y).isPreconnected.inter_frontier_nonempty
      ⟨x, left_mem_segment ℝ x y, hx⟩ ⟨y, right_mem_segment ℝ x y, fun h ↦ hyH h.2⟩
    have hxq : dist x q ≤ dist x y := by
      have hq_ball : q ∈ closedBall x (dist x y) :=
        (convex_closedBall x (dist x y)).segment_subset
          (mem_closedBall_self dist_nonneg) (mem_closedBall.mpr (dist_comm x y ▸ le_rfl)) hq_seg
      simpa [dist_comm] using mem_closedBall.mp hq_ball
    exact (infDist_le_dist_of_mem hq_fr).trans hxq

/-- **Integral half-space cut monotonicity**: for any `p ≥ 0` and any compact set `K` in a
finite-dimensional real inner product space, intersecting `K` with `{z | c ≤ ⟪z, u⟫}` decreases
the `p`-th power integral of the distance to the boundary. -/
theorem setIntegral_infDist_frontier_rpow_inter_halfSpace_le [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {K : Set E}
    (hK_comp : IsCompact K) (u : E) (c : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    ∫ x in K ∩ {z : E | c ≤ ⟪z, u⟫}, infDist x (frontier (K ∩ {z : E | c ≤ ⟪z, u⟫})) ^ p ≤
      ∫ x in K, infDist x (frontier K) ^ p := by
  set H : Set E := {z : E | c ≤ ⟪z, u⟫}
  have hH_closed : IsClosed H :=
    isClosed_le continuous_const (Continuous.inner continuous_id continuous_const)
  have hKH_comp : IsCompact (K ∩ H) := hK_comp.inter_right hH_closed
  have hint_K : IntegrableOn (fun x ↦ infDist x (frontier K) ^ p) K volume :=
    ((continuous_infDist_pt _).rpow_const fun _ ↦ Or.inr hp).continuousOn.integrableOn_compact
      hK_comp
  have hint_KH : IntegrableOn (fun x ↦ infDist x (frontier (K ∩ H)) ^ p) (K ∩ H) volume :=
    ((continuous_infDist_pt _).rpow_const fun _ ↦ Or.inr hp).continuousOn.integrableOn_compact
      hKH_comp
  have h1 :
      ∫ x in K ∩ H, infDist x (frontier (K ∩ H)) ^ p ≤
        ∫ x in K ∩ H, infDist x (frontier K) ^ p := by
    refine setIntegral_mono_on hint_KH (hint_K.mono_set inter_subset_left)
      (hKH_comp.isClosed.measurableSet) fun x hx ↦ ?_
    exact Real.rpow_le_rpow infDist_nonneg (infDist_frontier_inter_halfSpace_le hK_comp u c hx) hp
  have h2 :
      ∫ x in K ∩ H, infDist x (frontier K) ^ p ≤ ∫ x in K, infDist x (frontier K) ^ p :=
    setIntegral_mono_set hint_K (.of_forall fun _ ↦ Real.rpow_nonneg infDist_nonneg p)
      (Eventually.of_forall fun _ h ↦ inter_subset_left h)
  exact h1.trans h2

end HalfSpaceCut

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness** in `ℝ²`: the shrinking balls `B(0, 1 + 1/(n+1))` converge to the unit
disk `B(0, 1)` in Hausdorff distance, in `volume.real (symmDiff _ _)`, and in
`∫ x in _, infDist x (frontier _)`. -/
theorem tendsto_closedBall_succ_inv_euclideanFinTwo :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1
    let Kseq : ℕ → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun n ↦ closedBall 0 (1 + ((n : ℝ) + 1)⁻¹)
    IsConvexBody K ∧
      Tendsto (fun n ↦ hausdorffDist (Kseq n) K) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ volume.real (symmDiff (Kseq n) K)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ x in Kseq n, infDist x (frontier (Kseq n))) atTop
        (𝓝 (∫ x in K, infDist x (frontier K))) := by
  intro K Kseq
  have hK : IsConvexBody K :=
    ⟨convex_closedBall 0 1, isCompact_closedBall 0 1,
      ⟨0, mem_interior.mpr ⟨ball 0 1, ball_subset_closedBall, isOpen_ball,
        mem_ball_self zero_lt_one⟩⟩⟩
  have h_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hhd : Tendsto (fun n ↦ hausdorffDist (Kseq n) K) atTop (𝓝 0) := by
    have hle : ∀ n, hausdorffDist (Kseq n) K ≤ ((n : ℝ) + 1)⁻¹ := by
      intro n
      have hr : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
      refine hausdorffDist_le_of_mem_dist hr (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · by_cases hx0 : x = 0
        · refine ⟨0, mem_closedBall_self zero_le_one, ?_⟩
          simp [hx0, hr]
        · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          have hx_le : ‖x‖ ≤ 1 + ((n : ℝ) + 1)⁻¹ := mem_closedBall_zero_iff.mp hx
          by_cases h1 : ‖x‖ ≤ 1
          · exact ⟨x, mem_closedBall_zero_iff.mpr h1, by simp [hr]⟩
          · push Not at h1
            refine ⟨‖x‖⁻¹ • x, mem_closedBall_zero_iff.mpr ?_, ?_⟩
            · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
                inv_mul_cancel₀ hx_pos.ne']
            · rw [dist_eq_norm,
                show x - ‖x‖⁻¹ • x = (1 - ‖x‖⁻¹) • x by rw [sub_smul, one_smul],
                norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ((inv_le_one₀ hx_pos).mpr h1.le)),
                sub_mul, one_mul, inv_mul_cancel₀ hx_pos.ne']
              linarith
      · exact ⟨x, closedBall_subset_closedBall (by linarith) hx, by simp [hr]⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_inv
      (fun _ ↦ hausdorffDist_nonneg) hle
  have h_ev : ∀ᶠ n in atTop, Convex ℝ (Kseq n) ∧ IsCompact (Kseq n) ∧ (Kseq n).Nonempty :=
    .of_forall fun n ↦
      ⟨convex_closedBall _ _, isCompact_closedBall _ _, nonempty_closedBall.mpr (by positivity)⟩
  have hsymm := (tendsto_volume_real_symmDiff_of_tendsto_hausdorffDist hK h_ev hhd).2
  have hint : Tendsto (fun n ↦ ∫ x in Kseq n, infDist x (frontier (Kseq n))) atTop
      (𝓝 (∫ x in K, infDist x (frontier K))) := by
    simpa only [Real.rpow_one] using
      tendsto_setIntegral_infDist_frontier_rpow_of_tendsto_hausdorffDist hK zero_lt_one h_ev hhd
  exact ⟨hK, hhd, hsymm, hint⟩

/-- **Sharpness witness** in `ℝ²` showing the nonempty-interior hypothesis on `K` cannot be
dropped in `tendsto_hausdorffDist_iff_tendsto_volume_real_symmDiff`: for the degenerate segment
`K = [0, 1] × {0}` and uniformly bounded thin rectangles `Kseq n = [0, 2] × [0, 1/(n+1)]`, we have
`volume.real (symmDiff (Kseq n) K) → 0` while `hausdorffDist (Kseq n) K ≥ 1` for all `n`. -/
theorem tendsto_symmDiff_not_hausdorffDist_thinRect_euclideanFinTwo :
    let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) :=
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv
    let K : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | e x 0 ∈ Icc 0 1 ∧ e x 1 = 0}
    let Kseq : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun n ↦
      {x | e x 0 ∈ Icc 0 2 ∧ e x 1 ∈ Icc 0 ((n : ℝ) + 1)⁻¹}
    Convex ℝ K ∧ IsCompact K ∧ K.Nonempty ∧
      (∀ n, Convex ℝ (Kseq n) ∧ IsCompact (Kseq n) ∧ (Kseq n).Nonempty ∧
        Kseq n ⊆ closedBall 0 3) ∧
      Tendsto (fun n ↦ volume.real (symmDiff (Kseq n) K)) atTop (𝓝 0) ∧
      ∀ n, 1 ≤ hausdorffDist (Kseq n) K := by
  intro e K Kseq
  have hK_eq : K = e ⁻¹' (Set.pi univ fun i : Fin 2 ↦ if i = 0 then Icc 0 1 else {0}) := by
    ext x
    simp [K, Fin.forall_fin_two]
  have hK_conv : Convex ℝ K := by
    rw [hK_eq]
    refine (convex_pi fun i _ ↦ ?_).linear_preimage e.toLinearMap
    split_ifs
    · exact convex_Icc 0 1
    · exact convex_singleton 0
  have hK_comp : IsCompact K := by
    rw [hK_eq]
    have hcomp_pi : IsCompact (Set.pi univ fun i : Fin 2 ↦ if i = 0 then Icc (0 : ℝ) 1 else {0}) :=
      isCompact_univ_pi fun i ↦ by split_ifs <;> [exact isCompact_Icc; exact isCompact_singleton]
    simpa [e.image_symm_eq_preimage] using hcomp_pi.image e.symm.continuous
  have hK_ne : K.Nonempty := ⟨0, by simp [K]⟩
  have hKseq_eq : ∀ n,
      Kseq n = e ⁻¹' (Set.pi univ fun i : Fin 2 ↦
        if i = 0 then Icc 0 2 else Icc 0 ((n : ℝ) + 1)⁻¹) := by
    intro n; ext x; simp [Kseq, Fin.forall_fin_two]
  have h_props : ∀ n, Convex ℝ (Kseq n) ∧ IsCompact (Kseq n) ∧ (Kseq n).Nonempty ∧
      Kseq n ⊆ closedBall 0 3 := by
    intro n
    have hc : Convex ℝ (Kseq n) := by
      rw [hKseq_eq n]
      exact (convex_pi fun _ _ ↦ by
        split_ifs <;> exact convex_Icc _ _).linear_preimage e.toLinearMap
    have hcp : IsCompact (Kseq n) := by
      rw [hKseq_eq n]
      have hcomp_pi : IsCompact (Set.pi univ fun i : Fin 2 ↦
          if i = 0 then Icc (0 : ℝ) 2 else Icc 0 ((n : ℝ) + 1)⁻¹) :=
        isCompact_univ_pi fun i ↦ by split_ifs <;> exact isCompact_Icc
      simpa [e.image_symm_eq_preimage] using hcomp_pi.image e.symm.continuous
    have hne : (Kseq n).Nonempty := ⟨0, ⟨⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, by positivity⟩⟩⟩
    have hsub : Kseq n ⊆ closedBall 0 3 := by
      intro x hx
      rw [mem_closedBall_zero_iff]
      have hx0 : |e x 0| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1.1], hx.1.2⟩
      have hx1 : |e x 1| ≤ 1 := by
        have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
        exact abs_le.mpr ⟨by linarith [hx.2.1], hx.2.2.trans hinv⟩
      have hnorm_sq : ‖x‖ ^ 2 ≤ 3 ^ 2 := by
        have heq : ‖x‖ ^ 2 = ∑ i : Fin 2, ‖e x i‖ ^ 2 := by
          simp [e, EuclideanSpace.norm_sq_eq]
        rw [heq, Fin.sum_univ_two]
        have h0 : ‖e x 0‖ ^ 2 ≤ 2 ^ 2 := by
          rw [Real.norm_eq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (e x 0)]) hx0
        have h1 : ‖e x 1‖ ^ 2 ≤ 1 ^ 2 := by
          rw [Real.norm_eq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (e x 1)]) hx1
        linarith
      exact le_of_sq_le_sq hnorm_sq (by norm_num)
    exact ⟨hc, hcp, hne, hsub⟩
  have hK_null : volume K = 0 := by
    have hne_top : affineSpan ℝ K ≠ ⊤ := by
      intro htop
      have h_aff : e.symm ![0, 1] ∈ affineSpan ℝ K := by rw [htop]; trivial
      have h_eq1 : ∀ x ∈ affineSpan ℝ K, e x 1 = 0 := by
        intro x hx
        have hsub : affineSpan ℝ K ≤ (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 ∘ₗ
            e.toLinearMap).ker.toAffineSubspace := by
          refine affineSpan_le.mpr fun y hy ↦ ?_
          simp [hy.2]
        exact hsub hx
      have h1 := h_eq1 _ h_aff
      simp [e] at h1
    exact measure_mono_null (subset_affineSpan ℝ K)
      (MeasureTheory.Measure.addHaar_affineSubspace volume (affineSpan ℝ K) hne_top)
  have hsymm_tend : Tendsto (fun n ↦ volume.real (symmDiff (Kseq n) K)) atTop (𝓝 0) := by
    have heq : ∀ n, volume.real (symmDiff (Kseq n) K) = volume.real (Kseq n) := by
      intro n
      have hs1 : volume (Kseq n \ K) = volume (Kseq n) := by
        apply le_antisymm (measure_mono sdiff_subset)
        have hu : Kseq n ⊆ (Kseq n \ K) ∪ K := subset_sdiff_union (Kseq n) K
        exact (measure_mono hu).trans ((measure_union_le _ _).trans (by simp [hK_null]))
      have hs2 : volume (K \ Kseq n) = 0 := measure_mono_null sdiff_subset hK_null
      have hs : volume (symmDiff (Kseq n) K) = volume (Kseq n) := by
        apply le_antisymm
        · exact (measure_union_le _ _).trans (by simp [hs1, hs2])
        · exact hs1.symm.trans_le (measure_mono subset_union_left)
      simp [measureReal_def, hs]
    simp_rw [heq]
    have hvol_eq : ∀ n,
        volume (Kseq n) = ENNReal.ofReal (2 * ((n : ℝ) + 1)⁻¹) := by
      intro n
      have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
      let a : Fin 2 → ℝ := fun _ ↦ 0
      let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else ((n : ℝ) + 1)⁻¹
      have hpre : Kseq n = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' Icc a b := by
        ext x
        have he : e x = x.ofLp := rfl
        have hcoe : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm x = x.ofLp := rfl
        change (e x 0 ∈ Icc 0 2 ∧ e x 1 ∈ Icc 0 ((n : ℝ) + 1)⁻¹) ↔ x.ofLp ∈ Icc a b
        rw [he]
        constructor
        · rintro ⟨⟨h00, h01⟩, ⟨h10, h11⟩⟩
          exact ⟨fun i ↦ by fin_cases i <;> assumption, fun i ↦ by fin_cases i <;> assumption⟩
        · rintro ⟨ha, hb⟩
          exact ⟨⟨ha 0, hb 0⟩, ⟨ha 1, hb 1⟩⟩
      rw [hpre, hmp.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
      simp [a, b, Fin.prod_univ_two, ENNReal.ofReal_mul]
    have hvol_real : ∀ n, volume.real (Kseq n) = 2 * ((n : ℝ) + 1)⁻¹ := by
      intro n
      rw [measureReal_def, hvol_eq n, ENNReal.toReal_ofReal (by positivity)]
    simp_rw [hvol_real]
    have h_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.mul h_inv
  have hhd_ge : ∀ n, 1 ≤ hausdorffDist (Kseq n) K := by
    intro n
    let p : EuclideanSpace ℝ (Fin 2) := e.symm ![2, 0]
    have hp1 : e p 1 = 0 := by simp [p]
    have hp_mem : p ∈ Kseq n :=
      ⟨⟨by simp [p], by simp [p]⟩,
        ⟨hp1.le, by rw [hp1]; positivity⟩⟩
    have hfin : hausdorffEDist (Kseq n) K ≠ ⊤ :=
      hausdorffEDist_ne_top_of_nonempty_of_bounded (h_props n).2.2.1 hK_ne
        (h_props n).2.1.isBounded hK_comp.isBounded
    have h1 : infDist p K ≤ hausdorffDist (Kseq n) K := infDist_le_hausdorffDist_of_mem hp_mem hfin
    have h2 : 1 ≤ infDist p K := by
      refine (le_infDist hK_ne).mpr fun q hq ↦ ?_
      have h0 : 1 ≤ |e p 0 - e q 0| := by
        have hp0 : e p 0 = 2 := by simp [p]
        rw [hp0]
        have hq0 : e q 0 ≤ 1 := hq.1.2
        rw [abs_of_nonneg (by linarith)]
        linarith
      have hcoord : |e p 0 - e q 0| ≤ dist p q := by
        rw [dist_eq_norm]
        have hsq : |e p 0 - e q 0| ^ 2 ≤ ‖p - q‖ ^ 2 := by
          have heq : ‖p - q‖ ^ 2 = ∑ i : Fin 2, ‖e (p - q) i‖ ^ 2 := by
            simp [e, EuclideanSpace.norm_sq_eq]
          rw [heq, Fin.sum_univ_two, map_sub, Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs,
            sq_abs]
          nlinarith [sq_nonneg ‖e p 1 - e q 1‖]
        exact le_of_sq_le_sq hsq (norm_nonneg _)
      exact h0.trans hcoord
    exact h2.trans h1
  exact ⟨hK_conv, hK_comp, hK_ne, h_props, hsymm_tend, hhd_ge⟩

end Witnesses

end Convex


/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetRegularity
public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity

import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Convex and Rectangular Bounded Lipschitz Domains in Euclidean Space

This module bridges convex Lipschitz regularity
(`Convex.exists_isLipschitzDomainWith_of_isBounded`) and boundary-graph Lipschitz domains
(`MeasureTheory.IsBoundedLipschitzDomain`), specializes to open orthogonal boxes
`TauCeti.polyhedronBox a b`, and develops the complete geometric and surface-measure toolkit for
2D open rectangles `(a₁, b₁) × (a₂, b₂) ⊆ EuclideanSpace ℝ (Fin 2)`:

1. **Convex bounded open domains are `MeasureTheory.IsBoundedLipschitzDomain`**:
   `PaperLib.Variational.Hemivariational.isBoundedLipschitzDomain_of_convex`,
   `PaperLib.Variational.Hemivariational.isBoundedLipschitzDomain_polyhedronBox`, and
   `PaperLib.Variational.Hemivariational.isConnected_polyhedronBox`.
2. **2D Open Rectangle Geometry and Edge Partition**:
   `PaperLib.Variational.Hemivariational.openRect`,
   `PaperLib.Variational.Hemivariational.rectBottomEdge`,
   `PaperLib.Variational.Hemivariational.rectTopEdge`,
   `PaperLib.Variational.Hemivariational.rectLeftEdge`,
   `PaperLib.Variational.Hemivariational.rectRightEdge` with `_def`,
   `@[grind =] mem_*`, frontier containment, pairwise disjointness, corner surface-measure
   nullity, exact `euclideanSurfaceMeasure` edge values and strict positivity, and exact Lebesgue
   area `volume`.
3. **Outward Unit Normal and 1D Interval-Integral Reduction**:
   `PaperLib.Variational.Hemivariational.rectOutwardNormal`, unit-norm and edge-value identities,
   and exact 1D `intervalIntegral` formulas for surface integrals over each open edge.
4. **Sharpness Witness**:
   a negative witness for the unbounded open strip `{x | 0 < x 1 ∧ x 1 < 1}`.

## Main definitions

* `PaperLib.Variational.Hemivariational.openRect`,
  `PaperLib.Variational.Hemivariational.rectBottomEdge`,
  `PaperLib.Variational.Hemivariational.rectTopEdge`,
  `PaperLib.Variational.Hemivariational.rectLeftEdge`,
  `PaperLib.Variational.Hemivariational.rectRightEdge`,
  `PaperLib.Variational.Hemivariational.rectOutwardNormal`.

## Main results

* `PaperLib.Variational.Hemivariational.isBoundedLipschitzDomain_of_convex`,
  `PaperLib.Variational.Hemivariational.isBoundedLipschitzDomain_polyhedronBox`,
  `PaperLib.Variational.Hemivariational.isConnected_polyhedronBox`.
* `PaperLib.Variational.Hemivariational.openRect_def`,
  `PaperLib.Variational.Hemivariational.coe_openRect`,
  `PaperLib.Variational.Hemivariational.mem_openRect_iff`,
  `PaperLib.Variational.Hemivariational.openRect_eq_polyhedronBox`,
  `PaperLib.Variational.Hemivariational.isBoundedLipschitzDomain_openRect`,
  `PaperLib.Variational.Hemivariational.isConnected_openRect`,
  `PaperLib.Variational.Hemivariational.volume_openRect_eq`.
* `PaperLib.Variational.Hemivariational.rectBottomEdge_def`,
  `PaperLib.Variational.Hemivariational.rectTopEdge_def`,
  `PaperLib.Variational.Hemivariational.rectLeftEdge_def`,
  `PaperLib.Variational.Hemivariational.rectRightEdge_def` (with `@[grind =]` membership,
  measurability, frontier inclusion, pairwise disjointness, exact `euclideanSurfaceMeasure` values
  and positivity).
* `PaperLib.Variational.Hemivariational.frontier_openRect_sdiff_edges_measure_zero`.
* `PaperLib.Variational.Hemivariational.rectOutwardNormal_def` and edge-evaluation / unit-norm
  lemmas.
* `PaperLib.Variational.Hemivariational.setIntegral_rectBottomEdge_eq_intervalIntegral`,
  `PaperLib.Variational.Hemivariational.setIntegral_rectTopEdge_eq_intervalIntegral`,
  `PaperLib.Variational.Hemivariational.setIntegral_rectLeftEdge_eq_intervalIntegral`,
  `PaperLib.Variational.Hemivariational.setIntegral_rectRightEdge_eq_intervalIntegral`.
* `PaperLib.Variational.Hemivariational.not_isBoundedLipschitzDomain_openStrip`.

## References

* P. Loewen, *Optimal Control via Nonsmooth Analysis*, CRM Proceedings and Lecture Notes,
  American Mathematical Society, 1993, DOI `10.1090/crmp/002`, ISBN `9780821869963`.
* F. H. Clarke, *Optimization and Nonsmooth Analysis*, SIAM, 1990,
  DOI `10.1137/1.9781611971309`, ISBN `9780898712568`.
* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Chapman and
  Hall/CRC, 2025, DOI `10.1201/9781003583004`, ISBN `9781003583004`.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer, 2001, DOI `10.1007/978-3-642-61798-0`, ISBN `9783540411604`.
* Jianguo Huang, Chunmei Wang, Haoqin Wang, *Adaptive Learning on the Grids for Elliptic
  Hemivariational Inequalities*, arXiv:2104.04881 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.Variational.Hemivariational

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Bounded Open Convex Domains Satisfy `MeasureTheory.IsBoundedLipschitzDomain` -/

section ConvexToBoundaryChart

/-- Every bounded set `Ω ⊆ EuclideanSpace ℝ (Fin d)` (`0 < d`) whose `euclideanSplitEquiv hd`
image is a `Set.IsLipschitzDomainWith` satisfies `MeasureTheory.IsBoundedLipschitzDomain Ω`. -/
private lemma isBoundedLipschitzDomain_of_image_isLipschitzDomainWith {d : ℕ} (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hbdd : IsBounded Ω) {L : ℝ≥0}
    (hLip : (TauCeti.PDE.euclideanSplitEquiv hd '' Ω).IsLipschitzDomainWith L) :
    IsBoundedLipschitzDomain Ω := by
  let g := (TauCeti.PDE.euclideanSplitEquiv hd).toAffineIsometryEquiv
  let U : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) := g '' Ω
  obtain ⟨hU_open, hU_at⟩ := (Set.isLipschitzDomainWith_iff U L).1 hLip
  have hopen : IsOpen Ω := by rwa [← g.toHomeomorph.isOpen_image]
  have hU_bdd : IsBounded U := g.lipschitzWith.isBounded_image hbdd
  have hK_cpt : IsCompact (frontier U) :=
    isCompact_of_isClosed_isBounded isClosed_frontier
      (hU_bdd.closure.subset frontier_subset_closure)
  obtain ⟨t, e, φ, a, b, hcharts, hcov⟩ :=
    hK_cpt.exists_finset_isLipschitzChartWith_cover hU_at
  have hopen_cov : ∀ i : {p // p ∈ t}, IsOpen ((e i.val) ⁻¹' normalCylinder (a i.val) (b i.val)) :=
    fun i ↦ (isOpen_normalCylinder _ _).preimage (e i.val).continuous
  have hsub_cov : frontier U ⊆ ⋃ i : {p // p ∈ t},
      (e i.val) ⁻¹' normalCylinder (a i.val) (b i.val) := fun z hz ↦ by
    obtain ⟨p, hpt, hzp⟩ := mem_iUnion₂.1 (hcov hz)
    exact mem_iUnion.2 ⟨⟨p, hpt⟩, hzp⟩
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric hK_cpt hopen_cov hsub_cov
  let M : ℝ := max (L : ℝ) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hL_le_M : (L : ℝ) ≤ M := le_max_left _ _
  let r₀ : ℝ := δ / (2 * M + 3)
  have hr₀_pos : 0 < r₀ := div_pos hδ_pos (by positivity)
  refine isBoundedLipschitzDomain_iff.2 ⟨hbdd, r₀, M,
    hasLipschitzBoundary_iff.2 ⟨hd, hr₀_pos, hM_pos, hopen, fun z hz ↦ ?_⟩⟩
  have hgz_fr : g z ∈ frontier U := by
    change g.toHomeomorph z ∈ frontier (g.toHomeomorph '' Ω)
    rw [← g.toHomeomorph.image_frontier]
    exact ⟨z, hz, rfl⟩
  obtain ⟨⟨p, hpt⟩, hball_sub⟩ := hleb (g z) hgz_fr
  obtain ⟨-, -, hchart⟩ := hcharts p hpt
  let q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) := e p (g z)
  let e' := (e p).trans (AffineIsometryEquiv.constVAdd ℝ _ (-q))
  let ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ := fun w ↦ φ p (w + q.snd) - q.fst
  have hψ0 : ψ 0 = 0 := by
    have hq_cyl : q ∈ normalCylinder (a p) (b p) := hball_sub (mem_ball_self hδ_pos)
    have hq_fst : q.fst = φ p q.snd :=
      hchart.toIsLipschitzChart.fst_apply_eq_of_mem_frontier hgz_fr hq_cyl
    simp [ψ, hq_fst]
  have hψ_lip : ∀ u v : EuclideanSpace ℝ (Fin (d - 1)), |ψ u - ψ v| ≤ M * ‖u - v‖ := by
    intro u v
    have hsub : ψ u - ψ v = φ p (u + q.snd) - φ p (v + q.snd) := by simp only [ψ]; ring
    rw [hsub, ← Real.dist_eq, ← dist_eq_norm]
    have hd1 := hchart.lipschitzWith.dist_le_mul (u + q.snd) (v + q.snd)
    rw [dist_add_right] at hd1
    exact hd1.trans (mul_le_mul_of_nonneg_right hL_le_M dist_nonneg)
  let Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (TauCeti.PDE.euclideanSplitEquiv hd).trans
      ((e p).linearIsometryEquiv.trans (TauCeti.PDE.euclideanSplitEquiv hd).symm)
  let C : BoundaryGraphChart d :=
    { center := z, rotation := Q, profile := ψ }
  have hto_e' : ∀ x : EuclideanSpace ℝ (Fin d),
      TauCeti.PDE.euclideanSplitEquiv hd (C.toCoord x) = e' (g x) := fun x ↦ by
    rw [BoundaryGraphChart.toCoord_apply]
    have hrot : Q (x - z) =
        (TauCeti.PDE.euclideanSplitEquiv hd).symm ((e p).linearIsometryEquiv (g x - g z)) := by
      simp only [Q, LinearIsometryEquiv.trans_apply]
      have hg_sub : TauCeti.PDE.euclideanSplitEquiv hd (x - z) = g x - g z :=
        map_sub (TauCeti.PDE.euclideanSplitEquiv hd) x z
      exact congrArg (TauCeti.PDE.euclideanSplitEquiv hd).symm
        (congrArg (e p).linearIsometryEquiv hg_sub)
    rw [hrot, LinearIsometryEquiv.apply_symm_apply]
    have hlin : (e p).linearIsometryEquiv (g x - g z) = e p (g x) - q := by
      have hsub := (e p).map_vsub (g x) (g z)
      simpa [q, vsub_eq_sub] using hsub
    rw [hlin]
    simp [e', sub_eq_add_neg, add_comm]
  have hfrom_e' : ∀ y : EuclideanSpace ℝ (Fin d),
      C.fromCoord y = g.symm (e'.symm (TauCeti.PDE.euclideanSplitEquiv hd y)) := fun y ↦ by
    apply (TauCeti.PDE.euclideanSplitEquiv hd).injective
    have hg_id : TauCeti.PDE.euclideanSplitEquiv hd (g.symm (e'.symm
        (TauCeti.PDE.euclideanSplitEquiv hd y))) =
        e'.symm (TauCeti.PDE.euclideanSplitEquiv hd y) :=
      g.apply_symm_apply _
    have h1 := hto_e' (C.fromCoord y)
    rw [C.toCoord_fromCoord] at h1
    have h2 : g (C.fromCoord y) = e'.symm (TauCeti.PDE.euclideanSplitEquiv hd y) :=
      e'.injective (by simpa [e'.apply_symm_apply] using h1.symm)
    have h3 : TauCeti.PDE.euclideanSplitEquiv hd (C.fromCoord y) = g (C.fromCoord y) := rfl
    rw [h3, h2, hg_id]
  have hcyl_in_ball : ∀ y : EuclideanSpace ℝ (Fin d), y ∈ boundaryCylinder d r₀ M →
      (e p).symm (q + TauCeti.PDE.euclideanSplitEquiv hd y) ∈ ball (g z) δ := by
    intro y hy
    rcases mem_boundaryCylinder.mp hy with ⟨htang, hvert⟩
    rw [mem_ball, dist_eq_norm]
    have heq : (e p).symm (q + TauCeti.PDE.euclideanSplitEquiv hd y) - g z =
        (e p).linearIsometryEquiv.symm (TauCeti.PDE.euclideanSplitEquiv hd y) := by
      have hsub := (e p).symm.map_vsub (q + TauCeti.PDE.euclideanSplitEquiv hd y) q
      rw [vsub_eq_sub, add_sub_cancel_left] at hsub
      have hgz : (e p).symm q = g z := (e p).symm_apply_apply (g z)
      rw [hgz] at hsub
      change (e p).symm (q + TauCeti.PDE.euclideanSplitEquiv hd y) - g z =
        (e p).linearIsometryEquiv.symm (TauCeti.PDE.euclideanSplitEquiv hd y)
      exact hsub.symm
    rw [heq, LinearIsometryEquiv.norm_map, (TauCeti.PDE.euclideanSplitEquiv hd).norm_map]
    have hsq := norm_sq_euclideanSplitJoin hd (tangentialCoord y) (verticalCoord y)
    rw [euclideanSplitJoin_tangentialCoord_verticalCoord] at hsq
    have hle : ‖y‖ ≤ ‖tangentialCoord y‖ + |verticalCoord y| := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), hsq]
      nlinarith [norm_nonneg (tangentialCoord y), abs_nonneg (verticalCoord y),
        sq_abs (verticalCoord y)]
    have hmul : (2 * M + 3) * r₀ = δ := by
      dsimp only [r₀]
      have hne : (2 * M + 3 : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    linarith
  have h_iff : ∀ y ∈ boundaryCylinder d r₀ M,
      (C.fromCoord y ∈ Ω ↔ C.profile (tangentialCoord y) < verticalCoord y) ∧
      (C.fromCoord y ∈ frontier Ω ↔ verticalCoord y = C.profile (tangentialCoord y)) := by
    intro y hy
    have hball_pt := hcyl_in_ball y hy
    have h_cyl_orig : q + TauCeti.PDE.euclideanSplitEquiv hd y ∈ normalCylinder (a p) (b p) := by
      have hm := hball_sub hball_pt
      simpa using hm
    have hfrom_g : g (C.fromCoord y) = (e p).symm (q + TauCeti.PDE.euclideanSplitEquiv hd y) := by
      rw [hfrom_e', g.apply_symm_apply]
      have hconst : (AffineIsometryEquiv.constVAdd ℝ
          (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) (-q)).symm
          (TauCeti.PDE.euclideanSplitEquiv hd y) =
          q + TauCeti.PDE.euclideanSplitEquiv hd y := by
        rw [AffineIsometryEquiv.symm_apply_eq]
        simp [add_comm]
      change (e p).symm ((AffineIsometryEquiv.constVAdd ℝ _ (-q)).symm
        (TauCeti.PDE.euclideanSplitEquiv hd y)) = _
      rw [hconst]
    have hmem_U : g (C.fromCoord y) ∈ U ↔
        φ p (q.snd + tangentialCoord y) < q.fst + verticalCoord y := by
      have hm := hchart.toIsLipschitzChart.mem_iff (x := g (C.fromCoord y))
        (by simpa [hfrom_g] using h_cyl_orig)
      simpa [hfrom_g, add_comm] using hm
    have hmem_Ω : C.fromCoord y ∈ Ω ↔ ψ (tangentialCoord y) < verticalCoord y := by
      have hg_img : C.fromCoord y ∈ Ω ↔ g (C.fromCoord y) ∈ U :=
        (g.injective.mem_set_image).symm
      rw [hg_img, hmem_U]
      simp only [ψ]
      rw [add_comm (tangentialCoord y) q.snd]
      constructor <;> intro h <;> linarith
    have hmem_fr_U : g (C.fromCoord y) ∈ frontier U ↔
        verticalCoord y = ψ (tangentialCoord y) := by
      have hfr_cyl := hchart.toIsLipschitzChart.image_frontier_inter_normalCylinder
      have h_eq : g (C.fromCoord y) ∈ frontier U ↔
          e p (g (C.fromCoord y)) ∈
            {w | w.fst = φ p w.snd} ∩ normalCylinder (a p) (b p) := by
        constructor
        · intro hx
          have hmem : e p (g (C.fromCoord y)) ∈
              e p '' frontier U ∩ normalCylinder (a p) (b p) :=
            ⟨⟨_, hx, rfl⟩, by simpa [hfrom_g] using h_cyl_orig⟩
          rwa [hfr_cyl] at hmem
        · intro hx
          rw [← hfr_cyl] at hx
          exact (e p).injective.mem_set_image.mp hx.1
      rw [h_eq]
      have he_pt : e p (g (C.fromCoord y)) = q + TauCeti.PDE.euclideanSplitEquiv hd y := by
        simp [hfrom_g]
      rw [he_pt]
      simp only [mem_inter_iff, mem_ofPred_eq, h_cyl_orig, and_true, WithLp.add_fst,
        WithLp.add_snd, TauCeti.PDE.fst_euclideanSplitEquiv,
        TauCeti.PDE.snd_euclideanSplitEquiv, ψ]
      rw [add_comm q.snd (tangentialCoord y)]
      constructor <;> intro h <;> linarith
    have hmem_fr : C.fromCoord y ∈ frontier Ω ↔
        verticalCoord y = C.profile (tangentialCoord y) := by
      have hfr_img : C.fromCoord y ∈ frontier Ω ↔ g (C.fromCoord y) ∈ frontier U := by
        change C.fromCoord y ∈ frontier Ω ↔
          g.toHomeomorph (C.fromCoord y) ∈ frontier (g.toHomeomorph '' Ω)
        rw [← g.toHomeomorph.image_frontier]
        exact (g.injective.mem_set_image).symm
      exact hfr_img.trans hmem_fr_U
    exact ⟨hmem_Ω, hmem_fr⟩
  refine ⟨C, rfl, hψ0, hψ_lip, ?_⟩
  rw [BoundaryGraphChart.matchesCylinder_iff]
  refine ⟨Set.ext fun y ↦ ?_, Set.ext fun y ↦ ?_⟩
  · constructor
    · rintro ⟨hy_im, hy_cyl⟩
      rw [C.mem_image_toCoord] at hy_im
      exact ⟨hy_cyl, (h_iff y hy_cyl).1.mp hy_im⟩
    · rintro ⟨hy_cyl, hlt⟩
      exact ⟨C.mem_image_toCoord.mpr ((h_iff y hy_cyl).1.mpr hlt), hy_cyl⟩
  · constructor
    · rintro ⟨hy_im, hy_cyl⟩
      rw [C.mem_image_toCoord] at hy_im
      exact ⟨hy_cyl, (h_iff y hy_cyl).2.mp hy_im⟩
    · rintro ⟨hy_cyl, heq⟩
      exact ⟨C.mem_image_toCoord.mpr ((h_iff y hy_cyl).2.mpr heq), hy_cyl⟩

/-- Every bounded open convex set `Ω ⊆ EuclideanSpace ℝ (Fin d)` (`0 < d`) is a
`MeasureTheory.IsBoundedLipschitzDomain`. -/
theorem isBoundedLipschitzDomain_of_convex {d : ℕ} (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hconv : Convex ℝ Ω) (hopen : IsOpen Ω)
    (hbdd : IsBounded Ω) :
    IsBoundedLipschitzDomain Ω := by
  let g := (TauCeti.PDE.euclideanSplitEquiv hd).toAffineIsometryEquiv
  obtain ⟨L, hLip⟩ :=
    (hconv.affine_image g.toAffineEquiv.toAffineMap).exists_isLipschitzDomainWith_of_isBounded
      (g.toHomeomorph.isOpenMap Ω hopen) (g.lipschitzWith.isBounded_image hbdd)
  exact isBoundedLipschitzDomain_of_image_isLipschitzDomainWith hd hbdd hLip

end ConvexToBoundaryChart

open TauCeti.PDE

/-! ### 2. Orthogonal Boxes `TauCeti.polyhedronBox` -/

section PolyhedronBoxDomain

/-- For `∀ m, a m < b m`, the open orthogonal box `TauCeti.polyhedronBox a b` in
`EuclideanSpace ℝ (Fin d)` is convex. -/
private lemma convex_polyhedronBox {d : ℕ} (a b : Fin d → ℝ) :
    Convex ℝ (polyhedronBox a b : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [← openPolyhedron_polyhedronBox a b]
  exact convex_openPolyhedron _ _

/-- For `0 < d`, every open orthogonal box `TauCeti.polyhedronBox a b` is a
`MeasureTheory.IsBoundedLipschitzDomain`. -/
theorem isBoundedLipschitzDomain_polyhedronBox {d : ℕ} (hd : 0 < d) (a b : Fin d → ℝ) :
    IsBoundedLipschitzDomain (polyhedronBox a b : Set (EuclideanSpace ℝ (Fin d))) :=
  isBoundedLipschitzDomain_of_convex hd (convex_polyhedronBox a b) (polyhedronBox a b).isOpen
    (isBounded_polyhedronBox a b)

/-- When `∀ m, a m < b m`, the open orthogonal box `TauCeti.polyhedronBox a b` is connected. -/
theorem isConnected_polyhedronBox {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ m, a m < b m) :
    IsConnected (polyhedronBox a b : Set (EuclideanSpace ℝ (Fin d))) :=
  (convex_polyhedronBox a b).isConnected (nonempty_polyhedronBox hab)

end PolyhedronBoxDomain

/-! ### 3. 2D Open Rectangle Geometry, Open Edges, and Surface Measures -/

section OpenRect2D

/-- Open 2D rectangle `(a₁, b₁) × (a₂, b₂)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def openRect (a₁ b₁ a₂ b₂ : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x | a₁ < x 0 ∧ x 0 < b₁ ∧ a₂ < x 1 ∧ x 1 < b₂},
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (0 : Fin 2))).inter <|
      (isOpen_lt (PiLp.continuous_apply 2 _ (0 : Fin 2)) continuous_const).inter <|
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (1 : Fin 2))).inter
          (isOpen_lt (PiLp.continuous_apply 2 _ (1 : Fin 2)) continuous_const)⟩

/-- Explicit unfolding of `PaperLib.Variational.Hemivariational.openRect`. -/
theorem openRect_def (a₁ b₁ a₂ b₂ : ℝ) :
    openRect a₁ b₁ a₂ b₂ =
      ⟨{x | a₁ < x 0 ∧ x 0 < b₁ ∧ a₂ < x 1 ∧ x 1 < b₂}, (openRect a₁ b₁ a₂ b₂).isOpen⟩ :=
  rfl

/-- Set-level coercion of `PaperLib.Variational.Hemivariational.openRect`. -/
@[simp, grind =]
theorem coe_openRect (a₁ b₁ a₂ b₂ : ℝ) :
    (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))) =
      {x | a₁ < x 0 ∧ x 0 < b₁ ∧ a₂ < x 1 ∧ x 1 < b₂} :=
  rfl

/-- Pointwise membership in `PaperLib.Variational.Hemivariational.openRect`. -/
@[grind =]
theorem mem_openRect_iff {a₁ b₁ a₂ b₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ openRect a₁ b₁ a₂ b₂ ↔ a₁ < x 0 ∧ x 0 < b₁ ∧ a₂ < x 1 ∧ x 1 < b₂ :=
  Iff.rfl

/-- Identification of `openRect a₁ b₁ a₂ b₂` with `TauCeti.polyhedronBox` on `Fin 2`. -/
theorem openRect_eq_polyhedronBox (a₁ b₁ a₂ b₂ : ℝ) :
    openRect a₁ b₁ a₂ b₂ = polyhedronBox ![a₁, a₂] ![b₁, b₂] := by
  ext x
  simp only [mem_openRect_iff, SetLike.mem_coe, mem_polyhedronBox_iff, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, and_assoc]

/-- Every 2D open rectangle `openRect a₁ b₁ a₂ b₂` is a
`MeasureTheory.IsBoundedLipschitzDomain`. -/
theorem isBoundedLipschitzDomain_openRect (a₁ b₁ a₂ b₂ : ℝ) :
    IsBoundedLipschitzDomain (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [openRect_eq_polyhedronBox]
  exact isBoundedLipschitzDomain_polyhedronBox (by omega) ![a₁, a₂] ![b₁, b₂]

/-- Every nonempty 2D open rectangle `openRect a₁ b₁ a₂ b₂` (`a₁ < b₁`, `a₂ < b₂`) is connected. -/
theorem isConnected_openRect {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    IsConnected (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [openRect_eq_polyhedronBox]
  exact isConnected_polyhedronBox fun m ↦ by fin_cases m <;> assumption

/-- Exact Lebesgue area of a 2D open rectangle `(a₁, b₁) × (a₂, b₂)` when `a₁ ≤ b₁`. -/
theorem volume_openRect_eq {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) :
    volume (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))) =
      ENNReal.ofReal ((b₁ - a₁) * (b₂ - a₂)) := by
  have hpre : (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))) =
      WithLp.ofLp ⁻¹' Set.pi Set.univ
        (Fin.cons (Ioo a₁ b₁) (Fin.cons (Ioo a₂ b₂) finZeroElim)) := by
    ext x
    simp only [coe_openRect, mem_ofPred_eq, mem_preimage, mem_univ_pi]
    refine ⟨fun ⟨h1, h2, h3, h4⟩ m ↦ ?_, fun h ↦ ?_⟩
    · fin_cases m
      · exact ⟨h1, h2⟩
      · exact ⟨h3, h4⟩
    · exact ⟨(h 0).1, (h 0).2, (h 1).1, (h 1).2⟩
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun m ↦ by fin_cases m <;> exact measurableSet_Ioo).nullMeasurableSet,
    volume_pi_pi, Fin.prod_univ_two]
  simp only [Fin.cons_zero, Fin.cons_one, Real.volume_Ioo]
  rw [← ENNReal.ofReal_mul (sub_nonneg.2 h₁)]

/-- Open bottom edge `(a₁, b₁) × {a₂}` of the rectangle `openRect a₁ b₁ a₂ b₂`. -/
@[expose]
def rectBottomEdge (a₁ b₁ a₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | a₁ < x 0 ∧ x 0 < b₁ ∧ x 1 = a₂}

/-- Unfolding of `PaperLib.Variational.Hemivariational.rectBottomEdge`. -/
theorem rectBottomEdge_def (a₁ b₁ a₂ : ℝ) :
    rectBottomEdge a₁ b₁ a₂ = {x | a₁ < x 0 ∧ x 0 < b₁ ∧ x 1 = a₂} :=
  rfl

/-- Pointwise membership in `PaperLib.Variational.Hemivariational.rectBottomEdge`. -/
@[grind =]
theorem mem_rectBottomEdge_iff {a₁ b₁ a₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ rectBottomEdge a₁ b₁ a₂ ↔ a₁ < x 0 ∧ x 0 < b₁ ∧ x 1 = a₂ :=
  Iff.rfl

/-- Open top edge `(a₁, b₁) × {b₂}` of the rectangle `openRect a₁ b₁ a₂ b₂`. -/
@[expose]
def rectTopEdge (a₁ b₁ b₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | a₁ < x 0 ∧ x 0 < b₁ ∧ x 1 = b₂}

/-- Unfolding of `PaperLib.Variational.Hemivariational.rectTopEdge`. -/
theorem rectTopEdge_def (a₁ b₁ b₂ : ℝ) :
    rectTopEdge a₁ b₁ b₂ = {x | a₁ < x 0 ∧ x 0 < b₁ ∧ x 1 = b₂} :=
  rfl

/-- Pointwise membership in `PaperLib.Variational.Hemivariational.rectTopEdge`. -/
@[grind =]
theorem mem_rectTopEdge_iff {a₁ b₁ b₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ rectTopEdge a₁ b₁ b₂ ↔ a₁ < x 0 ∧ x 0 < b₁ ∧ x 1 = b₂ :=
  Iff.rfl

/-- Open left edge `{a₁} × (a₂, b₂)` of the rectangle `openRect a₁ b₁ a₂ b₂`. -/
@[expose]
def rectLeftEdge (a₁ a₂ b₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 = a₁ ∧ a₂ < x 1 ∧ x 1 < b₂}

/-- Unfolding of `PaperLib.Variational.Hemivariational.rectLeftEdge`. -/
theorem rectLeftEdge_def (a₁ a₂ b₂ : ℝ) :
    rectLeftEdge a₁ a₂ b₂ = {x | x 0 = a₁ ∧ a₂ < x 1 ∧ x 1 < b₂} :=
  rfl

/-- Pointwise membership in `PaperLib.Variational.Hemivariational.rectLeftEdge`. -/
@[grind =]
theorem mem_rectLeftEdge_iff {a₁ a₂ b₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ rectLeftEdge a₁ a₂ b₂ ↔ x 0 = a₁ ∧ a₂ < x 1 ∧ x 1 < b₂ :=
  Iff.rfl

/-- Open right edge `{b₁} × (a₂, b₂)` of the rectangle `openRect a₁ b₁ a₂ b₂`. -/
@[expose]
def rectRightEdge (b₁ a₂ b₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 = b₁ ∧ a₂ < x 1 ∧ x 1 < b₂}

/-- Unfolding of `PaperLib.Variational.Hemivariational.rectRightEdge`. -/
theorem rectRightEdge_def (b₁ a₂ b₂ : ℝ) :
    rectRightEdge b₁ a₂ b₂ = {x | x 0 = b₁ ∧ a₂ < x 1 ∧ x 1 < b₂} :=
  rfl

/-- Pointwise membership in `PaperLib.Variational.Hemivariational.rectRightEdge`. -/
@[grind =]
theorem mem_rectRightEdge_iff {b₁ a₂ b₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ rectRightEdge b₁ a₂ b₂ ↔ x 0 = b₁ ∧ a₂ < x 1 ∧ x 1 < b₂ :=
  Iff.rfl

private lemma measurableSet_coord_eq {c : ℝ} (i : Fin 2) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x i = c} :=
  (isClosed_eq (PiLp.continuous_apply 2 _ i) continuous_const).measurableSet

private lemma measurableSet_coord_Ioo {a b : ℝ} (i : Fin 2) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | a < x i ∧ x i < b} :=
  ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)).inter
    (isOpen_lt (PiLp.continuous_apply 2 _ i) continuous_const)).measurableSet

/-- Each open edge of a 2D rectangle is Borel measurable. -/
theorem measurableSet_rectBottomEdge (a₁ b₁ a₂ : ℝ) :
    MeasurableSet (rectBottomEdge a₁ b₁ a₂) := by
  rw [show rectBottomEdge a₁ b₁ a₂ =
      {x : EuclideanSpace ℝ (Fin 2) | a₁ < x 0 ∧ x 0 < b₁} ∩ {x | x 1 = a₂} by
    ext x; simp [mem_rectBottomEdge_iff, and_assoc]]
  exact (measurableSet_coord_Ioo 0).inter (measurableSet_coord_eq 1)

theorem measurableSet_rectTopEdge (a₁ b₁ b₂ : ℝ) :
    MeasurableSet (rectTopEdge a₁ b₁ b₂) := by
  rw [show rectTopEdge a₁ b₁ b₂ =
      {x : EuclideanSpace ℝ (Fin 2) | a₁ < x 0 ∧ x 0 < b₁} ∩ {x | x 1 = b₂} by
    ext x; simp [mem_rectTopEdge_iff, and_assoc]]
  exact (measurableSet_coord_Ioo 0).inter (measurableSet_coord_eq 1)

theorem measurableSet_rectLeftEdge (a₁ a₂ b₂ : ℝ) :
    MeasurableSet (rectLeftEdge a₁ a₂ b₂) := by
  rw [show rectLeftEdge a₁ a₂ b₂ =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 = a₁} ∩ {x | a₂ < x 1 ∧ x 1 < b₂} by
    ext x; simp [mem_rectLeftEdge_iff]]
  exact (measurableSet_coord_eq 0).inter (measurableSet_coord_Ioo 1)

theorem measurableSet_rectRightEdge (b₁ a₂ b₂ : ℝ) :
    MeasurableSet (rectRightEdge b₁ a₂ b₂) := by
  rw [show rectRightEdge b₁ a₂ b₂ =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 = b₁} ∩ {x | a₂ < x 1 ∧ x 1 < b₂} by
    ext x; simp [mem_rectRightEdge_iff]]
  exact (measurableSet_coord_eq 0).inter (measurableSet_coord_Ioo 1)

/-- Explicit closure characterization for nonempty 2D open rectangles. -/
theorem closure_openRect_eq {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    closure (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))) =
      {x | a₁ ≤ x 0 ∧ x 0 ≤ b₁ ∧ a₂ ≤ x 1 ∧ x 1 ≤ b₂} := by
  have hne : (openPolyhedron (polyhedronBoxNormal (ι := Fin 2))
      (polyhedronBoxThreshold ![a₁, a₂] ![b₁, b₂])).Nonempty := by
    rw [openPolyhedron_polyhedronBox, ← openRect_eq_polyhedronBox]
    exact ⟨WithLp.toLp 2 ![(a₁ + b₁) / 2, (a₂ + b₂) / 2],
      ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩⟩
  rw [openRect_eq_polyhedronBox, ← openPolyhedron_polyhedronBox,
    closure_openPolyhedron_eq_closedPolyhedron hne]
  ext x
  simp only [mem_closedPolyhedron_iff, Sum.forall, polyhedronBoxNormal_inl,
    polyhedronBoxNormal_inr, polyhedronBoxThreshold_inl, polyhedronBoxThreshold_inr,
    EuclideanSpace.inner_single_right, inner_neg_right, one_mul, neg_le_neg_iff, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, mem_ofPred_eq]
  exact ⟨fun ⟨hb, ha⟩ ↦ ⟨ha.1, hb.1, ha.2, hb.2⟩,
    fun h ↦ ⟨⟨h.2.1, h.2.2.2⟩, ⟨h.1, h.2.2.1⟩⟩⟩

/-- Explicit frontier characterization for nonempty 2D open rectangles. -/
theorem frontier_openRect_eq {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    frontier (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))) =
      {x | (a₁ ≤ x 0 ∧ x 0 ≤ b₁ ∧ a₂ ≤ x 1 ∧ x 1 ≤ b₂) ∧
        (x 0 = a₁ ∨ x 0 = b₁ ∨ x 1 = a₂ ∨ x 1 = b₂)} := by
  rw [(openRect a₁ b₁ a₂ b₂).isOpen.frontier_eq, closure_openRect_eq h₁ h₂]
  ext x
  simp only [Set.mem_sdiff, mem_ofPred_eq, coe_openRect]
  constructor
  · rintro ⟨hx, hnot⟩
    refine ⟨hx, ?_⟩
    by_contra! hne
    exact hnot ⟨lt_of_le_of_ne hx.1 hne.1.symm, lt_of_le_of_ne hx.2.1 hne.2.1,
      lt_of_le_of_ne hx.2.2.1 hne.2.2.1.symm, lt_of_le_of_ne hx.2.2.2 hne.2.2.2⟩
  · rintro ⟨hx, heq⟩
    refine ⟨hx, fun hmem ↦ ?_⟩
    rcases heq with h | h | h | h <;> linarith [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2]

/-- Each open edge is contained in `frontier (openRect a₁ b₁ a₂ b₂)`. -/
theorem rectBottomEdge_subset_frontier {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    rectBottomEdge a₁ b₁ a₂ ⊆
      frontier (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro x hx
  rw [frontier_openRect_eq h₁ h₂]
  exact ⟨⟨hx.1.le, hx.2.1.le, hx.2.2.ge, hx.2.2.le.trans h₂.le⟩, Or.inr (Or.inr (Or.inl hx.2.2))⟩

theorem rectTopEdge_subset_frontier {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    rectTopEdge a₁ b₁ b₂ ⊆
      frontier (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro x hx
  rw [frontier_openRect_eq h₁ h₂]
  exact ⟨⟨hx.1.le, hx.2.1.le, h₂.le.trans hx.2.2.ge, hx.2.2.le⟩, Or.inr (Or.inr (Or.inr hx.2.2))⟩

theorem rectLeftEdge_subset_frontier {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    rectLeftEdge a₁ a₂ b₂ ⊆
      frontier (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro x hx
  rw [frontier_openRect_eq h₁ h₂]
  exact ⟨⟨hx.1.ge, hx.1.le.trans h₁.le, hx.2.1.le, hx.2.2.le⟩, Or.inl hx.1⟩

theorem rectRightEdge_subset_frontier {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    rectRightEdge b₁ a₂ b₂ ⊆
      frontier (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro x hx
  rw [frontier_openRect_eq h₁ h₂]
  exact ⟨⟨h₁.le.trans hx.1.ge, hx.1.le, hx.2.1.le, hx.2.2.le⟩, Or.inr (Or.inl hx.1)⟩

/-- Pairwise disjointness among the four open edges of `openRect a₁ b₁ a₂ b₂`. -/
theorem disjoint_rectBottomEdge_rectTopEdge {a₁ b₁ a₂ b₂ : ℝ} (h₂ : a₂ < b₂) :
    Disjoint (rectBottomEdge a₁ b₁ a₂) (rectTopEdge a₁ b₁ b₂) :=
  disjoint_left.2 fun _ hx1 hx2 ↦ h₂.ne (hx1.2.2.symm.trans hx2.2.2)

theorem disjoint_rectBottomEdge_rectLeftEdge (a₁ b₁ a₂ b₂ : ℝ) :
    Disjoint (rectBottomEdge a₁ b₁ a₂) (rectLeftEdge a₁ a₂ b₂) :=
  disjoint_left.2 fun _ hx1 hx2 ↦ hx1.1.ne' hx2.1

theorem disjoint_rectBottomEdge_rectRightEdge (a₁ b₁ a₂ b₂ : ℝ) :
    Disjoint (rectBottomEdge a₁ b₁ a₂) (rectRightEdge b₁ a₂ b₂) :=
  disjoint_left.2 fun _ hx1 hx2 ↦ hx1.2.1.ne hx2.1

theorem disjoint_rectTopEdge_rectLeftEdge (a₁ b₁ a₂ b₂ : ℝ) :
    Disjoint (rectTopEdge a₁ b₁ b₂) (rectLeftEdge a₁ a₂ b₂) :=
  disjoint_left.2 fun _ hx1 hx2 ↦ hx1.1.ne' hx2.1

theorem disjoint_rectTopEdge_rectRightEdge (a₁ b₁ a₂ b₂ : ℝ) :
    Disjoint (rectTopEdge a₁ b₁ b₂) (rectRightEdge b₁ a₂ b₂) :=
  disjoint_left.2 fun _ hx1 hx2 ↦ hx1.2.1.ne hx2.1

theorem disjoint_rectLeftEdge_rectRightEdge {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) :
    Disjoint (rectLeftEdge a₁ a₂ b₂) (rectRightEdge b₁ a₂ b₂) :=
  disjoint_left.2 fun _ hx1 hx2 ↦ h₁.ne (hx1.1.symm.trans hx2.1)

/-- Surface measure computation along a horizontal line segment `(a, b) × {c}`. -/
private lemma euclideanSurfaceMeasure_horizontal_edge
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {a b c : ℝ}
    (hsub : {x : EuclideanSpace ℝ (Fin 2) | a < x 0 ∧ x 0 < b ∧ x 1 = c} ⊆ frontier Ω)
    (hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | a < x 0 ∧ x 0 < b ∧ x 1 = c}) :
    euclideanSurfaceMeasure Ω {x : EuclideanSpace ℝ (Fin 2) | a < x 0 ∧ x 0 < b ∧ x 1 = c} =
      ENNReal.ofReal (b - a) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | a < x 0 ∧ x 0 < b ∧ x 1 = c}
  let ι_h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 ![t 0, c]
  have hι_iso : Isometry ι_h := by
    refine Isometry.of_dist_eq fun t₁ t₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_one]
    simp [ι_h]
  have hS_img : S = ι_h '' {t : EuclideanSpace ℝ (Fin 1) | a < t 0 ∧ t 0 < b} := by
    ext x
    constructor
    · intro hx
      refine ⟨WithLp.toLp 2 ![x 0], ⟨hx.1, hx.2.1⟩, ?_⟩
      ext i
      fin_cases i
      · simp [ι_h]
      · simpa [ι_h] using hx.2.2.symm
    · rintro ⟨t, ht, rfl⟩
      exact ⟨by simpa [ι_h] using ht.1, by simpa [ι_h] using ht.2, by simp [ι_h]⟩
  have hpre_Ioo : {t : EuclideanSpace ℝ (Fin 1) | a < t 0 ∧ t 0 < b} =
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) ⁻¹' Ioo a b := by
    ext t
    simp [EuclideanSpace.proj]
  rw [euclideanSurfaceMeasure_apply Ω hmeas, inter_eq_left.2 hsub]
  change μHE[1] S = ENNReal.ofReal (b - a)
  rw [hS_img, hι_iso.euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume 1, hpre_Ioo,
    (volume_preserving_euclideanSpace_proj (0 : Fin 1)).measure_preimage
      measurableSet_Ioo.nullMeasurableSet,
    Real.volume_Ioo]

/-- Surface measure computation along a vertical line segment `{c} × (a, b)`. -/
private lemma euclideanSurfaceMeasure_vertical_edge
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {c a b : ℝ}
    (hsub : {x : EuclideanSpace ℝ (Fin 2) | x 0 = c ∧ a < x 1 ∧ x 1 < b} ⊆ frontier Ω)
    (hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x 0 = c ∧ a < x 1 ∧ x 1 < b}) :
    euclideanSurfaceMeasure Ω {x : EuclideanSpace ℝ (Fin 2) | x 0 = c ∧ a < x 1 ∧ x 1 < b} =
      ENNReal.ofReal (b - a) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = c ∧ a < x 1 ∧ x 1 < b}
  let ι_v : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 ![c, t 0]
  have hι_iso : Isometry ι_v := by
    refine Isometry.of_dist_eq fun t₁ t₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_one]
    simp [ι_v]
  have hS_img : S = ι_v '' {t : EuclideanSpace ℝ (Fin 1) | a < t 0 ∧ t 0 < b} := by
    ext x
    constructor
    · intro hx
      refine ⟨WithLp.toLp 2 ![x 1], ⟨hx.2.1, hx.2.2⟩, ?_⟩
      ext i
      fin_cases i
      · simpa [ι_v] using hx.1.symm
      · simp [ι_v]
    · rintro ⟨t, ht, rfl⟩
      exact ⟨by simp [ι_v], by simpa [ι_v] using ht.1, by simpa [ι_v] using ht.2⟩
  have hpre_Ioo : {t : EuclideanSpace ℝ (Fin 1) | a < t 0 ∧ t 0 < b} =
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) ⁻¹' Ioo a b := by
    ext t
    simp [EuclideanSpace.proj]
  rw [euclideanSurfaceMeasure_apply Ω hmeas, inter_eq_left.2 hsub]
  change μHE[1] S = ENNReal.ofReal (b - a)
  rw [hS_img, hι_iso.euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume 1, hpre_Ioo,
    (volume_preserving_euclideanSpace_proj (0 : Fin 1)).measure_preimage
      measurableSet_Ioo.nullMeasurableSet,
    Real.volume_Ioo]

/-- Exact surface measure of the bottom open edge of `openRect a₁ b₁ a₂ b₂`. -/
theorem euclideanSurfaceMeasure_rectBottomEdge_eq {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    euclideanSurfaceMeasure (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2)))
        (rectBottomEdge a₁ b₁ a₂) =
      ENNReal.ofReal (b₁ - a₁) :=
  euclideanSurfaceMeasure_horizontal_edge (rectBottomEdge_subset_frontier h₁ h₂)
    (measurableSet_rectBottomEdge a₁ b₁ a₂)

/-- Exact surface measure of the top open edge of `openRect a₁ b₁ a₂ b₂`. -/
theorem euclideanSurfaceMeasure_rectTopEdge_eq {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    euclideanSurfaceMeasure (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2)))
        (rectTopEdge a₁ b₁ b₂) =
      ENNReal.ofReal (b₁ - a₁) :=
  euclideanSurfaceMeasure_horizontal_edge (rectTopEdge_subset_frontier h₁ h₂)
    (measurableSet_rectTopEdge a₁ b₁ b₂)

/-- Exact surface measure of the left open edge of `openRect a₁ b₁ a₂ b₂`. -/
theorem euclideanSurfaceMeasure_rectLeftEdge_eq {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    euclideanSurfaceMeasure (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2)))
        (rectLeftEdge a₁ a₂ b₂) =
      ENNReal.ofReal (b₂ - a₂) :=
  euclideanSurfaceMeasure_vertical_edge (rectLeftEdge_subset_frontier h₁ h₂)
    (measurableSet_rectLeftEdge a₁ a₂ b₂)

/-- Exact surface measure of the right open edge of `openRect a₁ b₁ a₂ b₂`. -/
theorem euclideanSurfaceMeasure_rectRightEdge_eq {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    euclideanSurfaceMeasure (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2)))
        (rectRightEdge b₁ a₂ b₂) =
      ENNReal.ofReal (b₂ - a₂) :=
  euclideanSurfaceMeasure_vertical_edge (rectRightEdge_subset_frontier h₁ h₂)
    (measurableSet_rectRightEdge b₁ a₂ b₂)

/-- Strict positivity of `euclideanSurfaceMeasure` on the bottom open edge. -/
theorem euclideanSurfaceMeasure_rectBottomEdge_pos {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    0 < euclideanSurfaceMeasure (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2)))
      (rectBottomEdge a₁ b₁ a₂) := by
  rw [euclideanSurfaceMeasure_rectBottomEdge_eq h₁ h₂, ENNReal.ofReal_pos]
  linarith

/-- Strict positivity of `euclideanSurfaceMeasure` on the top open edge. -/
theorem euclideanSurfaceMeasure_rectTopEdge_pos {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    0 < euclideanSurfaceMeasure (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2)))
      (rectTopEdge a₁ b₁ b₂) := by
  rw [euclideanSurfaceMeasure_rectTopEdge_eq h₁ h₂, ENNReal.ofReal_pos]
  linarith

/-- Strict positivity of `euclideanSurfaceMeasure` on the left open edge. -/
theorem euclideanSurfaceMeasure_rectLeftEdge_pos {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    0 < euclideanSurfaceMeasure (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2)))
      (rectLeftEdge a₁ a₂ b₂) := by
  rw [euclideanSurfaceMeasure_rectLeftEdge_eq h₁ h₂, ENNReal.ofReal_pos]
  linarith

/-- Strict positivity of `euclideanSurfaceMeasure` on the right open edge. -/
theorem euclideanSurfaceMeasure_rectRightEdge_pos {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    0 < euclideanSurfaceMeasure (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2)))
      (rectRightEdge b₁ a₂ b₂) := by
  rw [euclideanSurfaceMeasure_rectRightEdge_eq h₁ h₂, ENNReal.ofReal_pos]
  linarith

/-- The four corners of `openRect a₁ b₁ a₂ b₂` have `euclideanSurfaceMeasure` equal to zero. -/
theorem frontier_openRect_sdiff_edges_measure_zero {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    euclideanSurfaceMeasure (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2)))
      (frontier (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))) \
        (rectBottomEdge a₁ b₁ a₂ ∪ rectTopEdge a₁ b₁ b₂ ∪
          rectLeftEdge a₁ a₂ b₂ ∪ rectRightEdge b₁ a₂ b₂)) = 0 := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := openRect a₁ b₁ a₂ b₂
  let E : Set (EuclideanSpace ℝ (Fin 2)) :=
    rectBottomEdge a₁ b₁ a₂ ∪ rectTopEdge a₁ b₁ b₂ ∪ rectLeftEdge a₁ a₂ b₂ ∪ rectRightEdge b₁ a₂ b₂
  have hE_meas : MeasurableSet E :=
    (((measurableSet_rectBottomEdge a₁ b₁ a₂).union (measurableSet_rectTopEdge a₁ b₁ b₂)).union
      (measurableSet_rectLeftEdge a₁ a₂ b₂)).union (measurableSet_rectRightEdge b₁ a₂ b₂)
  have hsub : frontier Ω \ E ⊆
      ({WithLp.toLp 2 ![a₁, a₂], WithLp.toLp 2 ![a₁, b₂],
        WithLp.toLp 2 ![b₁, a₂], WithLp.toLp 2 ![b₁, b₂]} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x ⟨hx_fr, hx_not⟩
    rw [frontier_openRect_eq h₁ h₂] at hx_fr
    rcases hx_fr with ⟨⟨hx0_ge, hx0_le, hx1_ge, hx1_le⟩, hbd⟩
    have hx0_eq : x 0 = a₁ ∨ x 0 = b₁ := by
      rcases hbd with h0a | h0b | h1a | h1b
      · exact Or.inl h0a
      · exact Or.inr h0b
      · by_contra! hnot
        exact hx_not (Or.inl (Or.inl (Or.inl
          ⟨lt_of_le_of_ne hx0_ge hnot.1.symm, lt_of_le_of_ne hx0_le hnot.2, h1a⟩)))
      · by_contra! hnot
        exact hx_not (Or.inl (Or.inl (Or.inr
          ⟨lt_of_le_of_ne hx0_ge hnot.1.symm, lt_of_le_of_ne hx0_le hnot.2, h1b⟩)))
    have hx1_eq : x 1 = a₂ ∨ x 1 = b₂ := by
      rcases hbd with h0a | h0b | h1a | h1b
      · by_contra! hnot
        exact hx_not (Or.inl (Or.inr
          ⟨h0a, lt_of_le_of_ne hx1_ge hnot.1.symm, lt_of_le_of_ne hx1_le hnot.2⟩))
      · by_contra! hnot
        exact hx_not (Or.inr
          ⟨h0b, lt_of_le_of_ne hx1_ge hnot.1.symm, lt_of_le_of_ne hx1_le hnot.2⟩)
      · exact Or.inl h1a
      · exact Or.inr h1b
    have hpt : ∀ p q : ℝ, x 0 = p → x 1 = q → x = WithLp.toLp 2 ![p, q] := fun p q hp hq ↦ by
      ext i; fin_cases i <;> simp [hp, hq]
    rcases hx0_eq with h0 | h0 <;> rcases hx1_eq with h1 | h1
    · exact Or.inl (hpt a₁ a₂ h0 h1)
    · exact Or.inr (Or.inl (hpt a₁ b₂ h0 h1))
    · exact Or.inr (Or.inr (Or.inl (hpt b₁ a₂ h0 h1)))
    · exact Or.inr (Or.inr (Or.inr (hpt b₁ b₂ h0 h1)))
  have hfr_meas : MeasurableSet (frontier Ω) := isClosed_frontier.measurableSet
  rw [euclideanSurfaceMeasure_apply Ω (hfr_meas.diff hE_meas)]
  refine measure_mono_null (inter_subset_left.trans hsub) ?_
  have hpt0 : ∀ p : EuclideanSpace ℝ (Fin 2),
      (μH[((1 : ℕ) : ℝ)] : Measure (EuclideanSpace ℝ (Fin 2))) {p} = 0 := fun p ↦ by
    let _ : NullSingletonClass
        (μH[((1 : ℕ) : ℝ)] : Measure (EuclideanSpace ℝ (Fin 2))) :=
      Measure.nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin 2))
        (show (0 : ℝ) < ((1 : ℕ) : ℝ) by norm_num)
    exact measure_singleton p
  have h10 : (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2)))
      ({WithLp.toLp 2 ![a₁, a₂], WithLp.toLp 2 ![a₁, b₂],
        WithLp.toLp 2 ![b₁, a₂], WithLp.toLp 2 ![b₁, b₂]}) = 0 := by
    rw [Measure.euclideanHausdorffMeasure_eq_zero_iff]
    simp only [Set.insert_eq]
    refine le_antisymm ?_ zero_le
    refine (measure_union_le _ _).trans ?_
    rw [hpt0, zero_add]
    refine (measure_union_le _ _).trans ?_
    rw [hpt0, zero_add]
    refine (measure_union_le _ _).trans ?_
    rw [hpt0, hpt0, add_zero]
  exact h10

/-! ### 4. Outward Unit Normal and 1D Interval-Integral Reduction on 2D Rectangles -/

/-- Canonical outward unit normal field on the four open edges of `openRect a₁ b₁ a₂ b₂`. -/
@[expose]
def rectOutwardNormal (a₁ b₁ a₂ b₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  let _ := b₁
  let _ := b₂
  if x 1 = a₂ ∧ a₁ < x 0 ∧ x 0 < b₁ then WithLp.toLp 2 ![0, -1]
  else if x 1 = b₂ ∧ a₁ < x 0 ∧ x 0 < b₁ then WithLp.toLp 2 ![0, 1]
  else if x 0 = a₁ ∧ a₂ < x 1 ∧ x 1 < b₂ then WithLp.toLp 2 ![-1, 0]
  else WithLp.toLp 2 ![1, 0]

/-- Unfolding of `PaperLib.Variational.Hemivariational.rectOutwardNormal`. -/
theorem rectOutwardNormal_def (a₁ b₁ a₂ b₂ : ℝ) :
    rectOutwardNormal a₁ b₁ a₂ b₂ = fun x ↦
      if x 1 = a₂ ∧ a₁ < x 0 ∧ x 0 < b₁ then WithLp.toLp 2 ![0, -1]
      else if x 1 = b₂ ∧ a₁ < x 0 ∧ x 0 < b₁ then WithLp.toLp 2 ![0, 1]
      else if x 0 = a₁ ∧ a₂ < x 1 ∧ x 1 < b₂ then WithLp.toLp 2 ![-1, 0]
      else WithLp.toLp 2 ![1, 0] :=
  rfl

/-- `rectOutwardNormal` is Borel measurable on `EuclideanSpace ℝ (Fin 2)`. -/
theorem measurable_rectOutwardNormal (a₁ b₁ a₂ b₂ : ℝ) :
    Measurable (rectOutwardNormal a₁ b₁ a₂ b₂) := by
  classical
  have hc0 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (PiLp.continuous_apply 2 _ (0 : Fin 2)).measurable
  have hc1 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (PiLp.continuous_apply 2 _ (1 : Fin 2)).measurable
  have hm1 : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x 1 = a₂ ∧ a₁ < x 0 ∧ x 0 < b₁} :=
    (measurableSet_eq_fun hc1 measurable_const).inter
      ((measurableSet_lt measurable_const hc0).inter (measurableSet_lt hc0 measurable_const))
  have hm2 : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x 1 = b₂ ∧ a₁ < x 0 ∧ x 0 < b₁} :=
    (measurableSet_eq_fun hc1 measurable_const).inter
      ((measurableSet_lt measurable_const hc0).inter (measurableSet_lt hc0 measurable_const))
  have hm3 : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x 0 = a₁ ∧ a₂ < x 1 ∧ x 1 < b₂} :=
    (measurableSet_eq_fun hc0 measurable_const).inter
      ((measurableSet_lt measurable_const hc1).inter (measurableSet_lt hc1 measurable_const))
  refine Measurable.ite hm1 measurable_const (Measurable.ite hm2 measurable_const
    (Measurable.ite hm3 measurable_const measurable_const))

/-- On the bottom open edge, `rectOutwardNormal` equals `(0, -1)`. -/
@[simp, grind =]
theorem rectOutwardNormal_eq_on_bottom {a₁ b₁ a₂ b₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ rectBottomEdge a₁ b₁ a₂) :
    rectOutwardNormal a₁ b₁ a₂ b₂ x = WithLp.toLp 2 ![0, -1] := by
  simp [rectOutwardNormal, hx.1, hx.2.1, hx.2.2]

/-- On the top open edge, `rectOutwardNormal` equals `(0, 1)`. -/
theorem rectOutwardNormal_eq_on_top {a₁ b₁ a₂ b₂ : ℝ} (h₂ : a₂ < b₂)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ rectTopEdge a₁ b₁ b₂) :
    rectOutwardNormal a₁ b₁ a₂ b₂ x = WithLp.toLp 2 ![0, 1] := by
  have hne : x 1 ≠ a₂ := hx.2.2.symm ▸ h₂.ne'
  dsimp only [rectOutwardNormal]
  split_ifs with h1 h2
  · exact absurd h1.1 hne
  · rfl
  · exact absurd ⟨hx.2.2, hx.1, hx.2.1⟩ h2
  · exact absurd ⟨hx.2.2, hx.1, hx.2.1⟩ h2

/-- On the left open edge, `rectOutwardNormal` equals `(-1, 0)`. -/
theorem rectOutwardNormal_eq_on_left {a₁ b₁ a₂ b₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ rectLeftEdge a₁ a₂ b₂) :
    rectOutwardNormal a₁ b₁ a₂ b₂ x = WithLp.toLp 2 ![-1, 0] := by
  dsimp only [rectOutwardNormal]
  split_ifs with h1 h2 h3
  · exfalso; linarith [hx.1, h1.2.1]
  · exfalso; linarith [hx.1, h2.2.1]
  · rfl
  · exact absurd ⟨hx.1, hx.2.1, hx.2.2⟩ h3

/-- On the right open edge, `rectOutwardNormal` equals `(1, 0)`. -/
theorem rectOutwardNormal_eq_on_right {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ rectRightEdge b₁ a₂ b₂) :
    rectOutwardNormal a₁ b₁ a₂ b₂ x = WithLp.toLp 2 ![1, 0] := by
  dsimp only [rectOutwardNormal]
  split_ifs with h1 h2 h3
  · exfalso; linarith [hx.1, h1.2.2]
  · exfalso; linarith [hx.1, h2.2.2]
  · exfalso; linarith [hx.1, h3.1]
  · rfl

/-- On every point of the four open edges, `rectOutwardNormal` has unit Euclidean norm. -/
theorem norm_rectOutwardNormal_eq_one {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ rectBottomEdge a₁ b₁ a₂ ∪ rectTopEdge a₁ b₁ b₂ ∪
      rectLeftEdge a₁ a₂ b₂ ∪ rectRightEdge b₁ a₂ b₂) :
    ‖rectOutwardNormal a₁ b₁ a₂ b₂ x‖ = 1 := by
  have hnorm2 : ∀ u v : ℝ, u ^ 2 + v ^ 2 = 1 →
      ‖(WithLp.toLp 2 ![u, v] : EuclideanSpace ℝ (Fin 2))‖ = 1 := fun u v huv ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simpa [Real.norm_eq_abs, sq_abs] using huv
  rcases hx with ((hx | hx) | hx) | hx
  · rw [rectOutwardNormal_eq_on_bottom hx]
    exact hnorm2 0 (-1) (by norm_num)
  · rw [rectOutwardNormal_eq_on_top h₂ hx]
    exact hnorm2 0 1 (by norm_num)
  · rw [rectOutwardNormal_eq_on_left hx]
    exact hnorm2 (-1) 0 (by norm_num)
  · rw [rectOutwardNormal_eq_on_right h₁ hx]
    exact hnorm2 1 0 (by norm_num)

/-- Reduction of surface integrals over a horizontal open edge `(a, b) × {c}` to a 1D
`intervalIntegral`. -/
private lemma setIntegral_horizontal_edge_eq_intervalIntegral
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {a b c : ℝ} (hab : a ≤ b)
    (hsub : {x : EuclideanSpace ℝ (Fin 2) | a < x 0 ∧ x 0 < b ∧ x 1 = c} ⊆ frontier Ω)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : EuclideanSpace ℝ (Fin 2) → G) :
    ∫ x in {x : EuclideanSpace ℝ (Fin 2) | a < x 0 ∧ x 0 < b ∧ x 1 = c},
        g x ∂euclideanSurfaceMeasure Ω =
      ∫ t in a..b, g (WithLp.toLp 2 ![t, c]) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | a < x 0 ∧ x 0 < b ∧ x 1 = c}
  let ι_h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 ![t 0, c]
  have hι_iso : Isometry ι_h := by
    refine Isometry.of_dist_eq fun t₁ t₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_one]
    simp [ι_h]
  have hS_img : S = ι_h '' (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) ⁻¹' Ioo a b) := by
    ext x
    constructor
    · intro hx
      refine ⟨WithLp.toLp 2 ![x 0], ?_, ?_⟩
      · simp [EuclideanSpace.proj, hx.1, hx.2.1]
      · ext i
        fin_cases i
        · simp [ι_h]
        · simpa [ι_h] using hx.2.2.symm
    · rintro ⟨t, ht, rfl⟩
      simp only [mem_preimage, EuclideanSpace.proj, mem_Ioo] at ht
      exact ⟨by simpa [ι_h] using ht.1, by simpa [ι_h] using ht.2, by simp [ι_h]⟩
  have hS_meas : MeasurableSet S := by
    rw [show S = {x : EuclideanSpace ℝ (Fin 2) | a < x 0 ∧ x 0 < b} ∩ {x | x 1 = c} by
      ext x; simp [S, and_assoc]]
    exact (measurableSet_coord_Ioo 0).inter (measurableSet_coord_eq 1)
  have hmp_res : MeasurePreserving ι_h (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      ((μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (range ι_h)) := by
    refine ⟨hι_iso.continuous.measurable, ?_⟩
    have hmap := hι_iso.map_euclideanHausdorffMeasure (d := 1)
    rwa [EuclideanSpace.euclideanHausdorffMeasure_eq_volume 1] at hmap
  have hS_sub_rng : S ⊆ range ι_h := by
    rw [hS_img]
    exact image_subset_range _ _
  have hres_eq : (euclideanSurfaceMeasure Ω).restrict S =
      ((μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (range ι_h)).restrict S := by
    rw [euclideanSurfaceMeasure_def, Measure.restrict_restrict hS_meas,
      Measure.restrict_restrict hS_meas, inter_eq_left.2 hsub, inter_eq_left.2 hS_sub_rng]
  have hpre_S : ι_h ⁻¹' S = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) ⁻¹' Ioo a b := by
    rw [hS_img, hι_iso.injective.preimage_image]
  change ∫ x in S, g x ∂euclideanSurfaceMeasure Ω = _
  rw [hres_eq, ← hmp_res.setIntegral_preimage_emb hι_iso.isClosedEmbedding.measurableEmbedding g S,
    hpre_S]
  have hproj : ∫ t in EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) ⁻¹' Ioo a b, g (ι_h t) =
      ∫ t in Ioo a b, g (WithLp.toLp 2 ![t, c]) := by
    have hcomp := (volume_preserving_euclideanSpace_proj (0 : Fin 1)).setIntegral_preimage_emb
      (measurableEmbedding_euclideanSpace_proj (0 : Fin 1))
      (fun r : ℝ ↦ g (WithLp.toLp 2 ![r, c])) (Ioo a b)
    simpa [ι_h, EuclideanSpace.proj] using hcomp
  rw [hproj, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

/-- Reduction of surface integrals over a vertical open edge `{c} × (a, b)` to a 1D
`intervalIntegral`. -/
private lemma setIntegral_vertical_edge_eq_intervalIntegral
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {c a b : ℝ} (hab : a ≤ b)
    (hsub : {x : EuclideanSpace ℝ (Fin 2) | x 0 = c ∧ a < x 1 ∧ x 1 < b} ⊆ frontier Ω)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : EuclideanSpace ℝ (Fin 2) → G) :
    ∫ x in {x : EuclideanSpace ℝ (Fin 2) | x 0 = c ∧ a < x 1 ∧ x 1 < b},
        g x ∂euclideanSurfaceMeasure Ω =
      ∫ t in a..b, g (WithLp.toLp 2 ![c, t]) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = c ∧ a < x 1 ∧ x 1 < b}
  let ι_v : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 ![c, t 0]
  have hι_iso : Isometry ι_v := by
    refine Isometry.of_dist_eq fun t₁ t₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_one]
    simp [ι_v]
  have hS_img : S = ι_v '' (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) ⁻¹' Ioo a b) := by
    ext x
    constructor
    · intro hx
      refine ⟨WithLp.toLp 2 ![x 1], ?_, ?_⟩
      · simp [EuclideanSpace.proj, hx.2.1, hx.2.2]
      · ext i
        fin_cases i
        · simpa [ι_v] using hx.1.symm
        · simp [ι_v]
    · rintro ⟨t, ht, rfl⟩
      simp only [mem_preimage, EuclideanSpace.proj, mem_Ioo] at ht
      exact ⟨by simp [ι_v], by simpa [ι_v] using ht.1, by simpa [ι_v] using ht.2⟩
  have hS_meas : MeasurableSet S := by
    rw [show S = {x : EuclideanSpace ℝ (Fin 2) | x 0 = c} ∩ {x | a < x 1 ∧ x 1 < b} by
      ext x; simp [S]]
    exact (measurableSet_coord_eq 0).inter (measurableSet_coord_Ioo 1)
  have hmp_res : MeasurePreserving ι_v (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      ((μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (range ι_v)) := by
    refine ⟨hι_iso.continuous.measurable, ?_⟩
    have hmap := hι_iso.map_euclideanHausdorffMeasure (d := 1)
    rwa [EuclideanSpace.euclideanHausdorffMeasure_eq_volume 1] at hmap
  have hS_sub_rng : S ⊆ range ι_v := by
    rw [hS_img]
    exact image_subset_range _ _
  have hres_eq : (euclideanSurfaceMeasure Ω).restrict S =
      ((μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (range ι_v)).restrict S := by
    rw [euclideanSurfaceMeasure_def, Measure.restrict_restrict hS_meas,
      Measure.restrict_restrict hS_meas, inter_eq_left.2 hsub, inter_eq_left.2 hS_sub_rng]
  have hpre_S : ι_v ⁻¹' S = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) ⁻¹' Ioo a b := by
    rw [hS_img, hι_iso.injective.preimage_image]
  change ∫ x in S, g x ∂euclideanSurfaceMeasure Ω = _
  rw [hres_eq, ← hmp_res.setIntegral_preimage_emb hι_iso.isClosedEmbedding.measurableEmbedding g S,
    hpre_S]
  have hproj : ∫ t in EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) ⁻¹' Ioo a b, g (ι_v t) =
      ∫ t in Ioo a b, g (WithLp.toLp 2 ![c, t]) := by
    have hcomp := (volume_preserving_euclideanSpace_proj (0 : Fin 1)).setIntegral_preimage_emb
      (measurableEmbedding_euclideanSpace_proj (0 : Fin 1))
      (fun r : ℝ ↦ g (WithLp.toLp 2 ![c, r])) (Ioo a b)
    simpa [ι_v, EuclideanSpace.proj] using hcomp
  rw [hproj, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

/-- Exact 1D interval-integral reduction on the bottom open edge `(a₁, b₁) × {a₂}`. -/
theorem setIntegral_rectBottomEdge_eq_intervalIntegral {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : EuclideanSpace ℝ (Fin 2) → G) :
    ∫ x in rectBottomEdge a₁ b₁ a₂,
        g x ∂euclideanSurfaceMeasure (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))) =
      ∫ t in a₁..b₁, g (WithLp.toLp 2 ![t, a₂]) :=
  setIntegral_horizontal_edge_eq_intervalIntegral h₁.le (rectBottomEdge_subset_frontier h₁ h₂) g

/-- Exact 1D interval-integral reduction on the top open edge `(a₁, b₁) × {b₂}`. -/
theorem setIntegral_rectTopEdge_eq_intervalIntegral {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : EuclideanSpace ℝ (Fin 2) → G) :
    ∫ x in rectTopEdge a₁ b₁ b₂,
        g x ∂euclideanSurfaceMeasure (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))) =
      ∫ t in a₁..b₁, g (WithLp.toLp 2 ![t, b₂]) :=
  setIntegral_horizontal_edge_eq_intervalIntegral h₁.le (rectTopEdge_subset_frontier h₁ h₂) g

/-- Exact 1D interval-integral reduction on the left open edge `{a₁} × (a₂, b₂)`. -/
theorem setIntegral_rectLeftEdge_eq_intervalIntegral {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : EuclideanSpace ℝ (Fin 2) → G) :
    ∫ x in rectLeftEdge a₁ a₂ b₂,
        g x ∂euclideanSurfaceMeasure (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))) =
      ∫ t in a₂..b₂, g (WithLp.toLp 2 ![a₁, t]) :=
  setIntegral_vertical_edge_eq_intervalIntegral h₂.le (rectLeftEdge_subset_frontier h₁ h₂) g

/-- Exact 1D interval-integral reduction on the right open edge `{b₁} × (a₂, b₂)`. -/
theorem setIntegral_rectRightEdge_eq_intervalIntegral {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : EuclideanSpace ℝ (Fin 2) → G) :
    ∫ x in rectRightEdge b₁ a₂ b₂,
        g x ∂euclideanSurfaceMeasure (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))) =
      ∫ t in a₂..b₂, g (WithLp.toLp 2 ![b₁, t]) :=
  setIntegral_vertical_edge_eq_intervalIntegral h₂.le (rectRightEdge_subset_frontier h₁ h₂) g

end OpenRect2D

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness for the `(0, 1) × (0, 1)` unit-square domain: bounded Lipschitz, connected,
area `1`, and all four open edges have surface measure `1`. -/
private theorem openRect_unitSquare_witness :
    let Ω := openRect 0 1 0 1
    IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
    IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
    volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) = 1 ∧
    euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))) (rectBottomEdge 0 1 0) = 1 ∧
    euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))) (rectTopEdge 0 1 1) = 1 ∧
    euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))) (rectLeftEdge 0 0 1) = 1 ∧
    euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))) (rectRightEdge 1 0 1) = 1 := by
  have h01 : (0 : ℝ) < 1 := zero_lt_one
  refine ⟨isBoundedLipschitzDomain_openRect 0 1 0 1,
    isConnected_openRect h01 h01, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using volume_openRect_eq (a₁ := 0) (b₁ := 1) (a₂ := 0) (b₂ := 1) h01.le
  · simpa using euclideanSurfaceMeasure_rectBottomEdge_eq h01 h01
  · simpa using euclideanSurfaceMeasure_rectTopEdge_eq h01 h01
  · simpa using euclideanSurfaceMeasure_rectLeftEdge_eq h01 h01
  · simpa using euclideanSurfaceMeasure_rectRightEdge_eq h01 h01

/-- Negative sharpness witness: boundedness cannot be omitted in
`PaperLib.Variational.Hemivariational.isBoundedLipschitzDomain_of_convex`: the open strip
`{x : EuclideanSpace ℝ (Fin 2) | 0 < x 1 ∧ x 1 < 1}` is convex, open, and nonempty,
yet not `MeasureTheory.IsBoundedLipschitzDomain`. -/
theorem not_isBoundedLipschitzDomain_openStrip :
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 1 ∧ x 1 < 1}
    Convex ℝ S ∧ IsOpen S ∧ S.Nonempty ∧ ¬ IsBoundedLipschitzDomain S := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 1 ∧ x 1 < 1}
  have hconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [zero_smul, zero_add] at hab ⊢
      rw [hab, one_smul]
      exact hy
    · refine ⟨?_, ?_⟩
      · change 0 < a * x 1 + b * y 1
        nlinarith [hx.1, hy.1]
      · change a * x 1 + b * y 1 < 1
        calc a * x 1 + b * y 1 < a * 1 + b * 1 :=
              add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2 ha_pos)
                (mul_le_mul_of_nonneg_left hy.2.le hb)
          _ = 1 := by rw [← add_mul, hab, one_mul]
  have hopen : IsOpen S :=
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (1 : Fin 2))).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ (1 : Fin 2)) continuous_const)
  have hne : S.Nonempty := ⟨WithLp.toLp 2 ![0, 1 / 2], by simp [S]; norm_num⟩
  have hnot : ¬ IsBoundedLipschitzDomain S := by
    intro hLip
    obtain ⟨R, hR⟩ := (isBoundedLipschitzDomain_iff.mp hLip).1.subset_closedBall 0
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![max R 0 + 1, 1 / 2]
    have hpS : p ∈ S := by simp [S, p]; norm_num
    have hp_ball := hR hpS
    rw [mem_closedBall_zero_iff] at hp_ball
    have h0 : |p 0| ≤ ‖p‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p (0 : Fin 2)
    have hp0 : p 0 = max R 0 + 1 := by simp [p]
    have hle : max R 0 + 1 ≤ R := by
      calc max R 0 + 1 ≤ |max R 0 + 1| := le_abs_self _
        _ = |p 0| := by rw [hp0]
        _ ≤ ‖p‖ := h0
        _ ≤ R := hp_ball
    linarith [le_max_left R 0]
  exact ⟨hconv, hopen, hne, hnot⟩

end Witnesses

end PaperLib.Variational.Hemivariational

end


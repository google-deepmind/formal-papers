module

public import PaperLib.Analysis.PolyhedralBanach.FaceFigure
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Convex.Exposed

/-!
# Polytope 1-Skeletons, Dual Ascent, Connectivity, and Edge Lifting

Graph-theoretic and geometric structure of the 1-skeleton (vertex–edge graph) of a convex polytope
in a finite-dimensional real normed space, built on
`PaperLib.Analysis.PolyhedralBanach.{Polytope,FacePoly,FaceFigure}` and
`Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected`:

- **Face restriction and edges as segments**: any face of a polytope contained in another face is a
  face of that face (`Convex.isFace_of_isFace_of_subset`); edges of a face are precisely edges of
  the ambient polytope contained in that face (`Convex.IsFace.isEdge_iff`); every edge is the closed
  segment between two distinct extreme points (`Convex.IsEdge.extremePoints_eq_pair`,
  `Convex.isEdge_segment_iff`).
- **Polytope 1-skeleton graph**: `Convex.polytopeGraph` on `P.extremePoints ℝ`, with face subgraph
  embedding (`Convex.IsFace.polytopeGraph_adj_iff`) and invariance under continuous linear
  equivalences (`Convex.polytopeGraphCongrEquiv`).
- **Dual ascent, connectivity, and non-coplanarity**: via vertex figures at an extreme point, any
  linear functional taking a strictly larger value somewhere on `P` increases strictly along an
  incident edge (`Convex.IsPolytope.exists_adj_lt_dual`), yielding connectivity of the 1-skeleton
  (`Convex.IsPolytope.connected_polytopeGraph`), escape from any proper affine subspace containing
  `v` (`Convex.IsPolytope.exists_adj_not_mem_affineSubspace`), and non-coplanarity of incident
  edges at a vertex of a full-dimensional polytope
  (`Convex.IsPolytope.exists_adj_ne_dual_at_vertex`,
  `Convex.IsPolytope.incident_edges_not_subset_hyperplane`).
- **Edge lifting under continuous linear maps**: lifting edges of linear images along preimages of
  segment faces (`Convex.IsPolytope.exists_adj_mem_preimage_of_isFace_image`).
- **Concrete non-vacuity and sharpness witnesses** on `Fin 2 → ℝ`: the standard unit triangle has a
  connected 1-skeleton and non-coplanar incident edges, whereas the 1-dimensional unit segment
  `segment ℝ 0 ![1, 0]` has all incident edges contained in the hyperplane `{x | x 1 = 0}`, and
  the non-passing hyperplane `{x | x 0 + x 1 = 1}` contains all neighbors of `(0, 0)` in the
  standard triangle.

## Main declarations

- `Convex.isFace_of_isFace_of_subset`, `Convex.IsFace.isEdge_iff`,
  `Convex.IsEdge.extremePoints_eq_pair`, `Convex.isEdge_segment_iff`.
- `Convex.polytopeGraph`, `Convex.polytopeGraph_def`, `Convex.polytopeGraph_adj`,
  `Convex.polytopeGraph_adj_iff_isEdge`, `Convex.IsFace.polytopeGraph_adj_iff`,
  `Convex.polytopeGraphCongrEquiv`.
- `Convex.IsPolytope.exists_adj_lt_dual`, `Convex.IsPolytope.connected_polytopeGraph`,
  `Convex.IsPolytope.exists_adj_not_mem_affineSubspace`,
  `Convex.IsPolytope.exists_adj_ne_dual_at_vertex`,
  `Convex.IsPolytope.incident_edges_not_subset_hyperplane`.
- `Convex.IsPolytope.exists_adj_mem_preimage_of_isFace_image`.
- `Convex.connected_polytopeGraph_unitTriangle_fin_two`,
  `Convex.incident_edges_unitTriangle_not_subset_hyperplane_fin_two`,
  `Convex.incident_edges_unitSegment_subset_hyperplane_fin_two`,
  `Convex.exists_hyperplane_containing_all_neighbors_unitTriangle_fin_two`.

## References

* Brett Leroux, Luis Rademacher, *Expansion of random $0/1$ polytopes*, arXiv:2207.03627 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set

namespace Convex

/-! ### Face restriction and edges as segments -/

section SegmentAlg

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma left_mem_extremePoints_segment {u v : E} :
    u ∈ (segment ℝ u v).extremePoints ℝ := by
  refine mem_extremePoints_iff_left.mpr ⟨left_mem_segment ℝ u v, ?_⟩
  intro a ha b hb hx
  obtain ⟨s₁, t₁, hs₁, ht₁, hst₁, rfl⟩ := ha
  obtain ⟨s₂, t₂, hs₂, ht₂, hst₂, rfl⟩ := hb
  obtain ⟨α, β, hα, hβ, hαβ, hmix⟩ := hx
  by_cases huv : u = v
  · subst huv; rw [← add_smul, hst₁, one_smul]
  · have hsum_s : α * s₁ + β * s₂ = 1 - (α * t₁ + β * t₂) := by nlinarith
    have hcomb : (α * t₁ + β * t₂) • (v - u) = 0 := by
      have hlin : α • (s₁ • u + t₁ • v) + β • (s₂ • u + t₂ • v) =
          u + (α * t₁ + β * t₂) • (v - u) := by
        calc α • (s₁ • u + t₁ • v) + β • (s₂ • u + t₂ • v)
            = (α * s₁ + β * s₂) • u + (α * t₁ + β * t₂) • v := by
              simp only [smul_add, smul_smul, add_smul]; abel
          _ = (1 - (α * t₁ + β * t₂)) • u + (α * t₁ + β * t₂) • v := by rw [hsum_s]
          _ = u + (α * t₁ + β * t₂) • (v - u) := by
              simp only [sub_smul, smul_sub, one_smul]; abel
      rw [hlin] at hmix
      simpa [add_eq_left] using hmix
    have hcoeff : α * t₁ + β * t₂ = 0 :=
      (smul_eq_zero.mp hcomb).resolve_right (sub_ne_zero.mpr (Ne.symm huv))
    have ht₁0 : t₁ = 0 := by nlinarith
    have hs₁1 : s₁ = 1 := by linarith
    simp [ht₁0, hs₁1]

private lemma extremePoints_segment_eq_pair {u v : E} :
    (segment ℝ u v).extremePoints ℝ = {u, v} := by
  refine Subset.antisymm (by
      rw [← convexHull_pair]
      exact extremePoints_convexHull_subset) ?_
  rintro _ (rfl | rfl)
  · exact left_mem_extremePoints_segment
  · rw [segment_symm]; exact left_mem_extremePoints_segment

private lemma affineDim_segment_eq_one {u v : E} (huv : u ≠ v) :
    affineDim (segment ℝ u v) = 1 := by
  rw [affineDim_def, ← convexHull_pair, ← direction_affineSpan, affineSpan_convexHull,
    direction_affineSpan, vectorSpan_pair, vsub_eq_sub]
  exact finrank_span_singleton (sub_ne_zero.mpr huv)

end SegmentAlg

section EdgesBasic

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- If `F` and `G` are faces of a set `P` with `G ⊆ F`, then `G` is a face of `F`. -/
theorem isFace_of_isFace_of_subset {P F G : Set E}
    (hF : IsFace P F) (hG : IsFace P G) (hGF : G ⊆ F) : IsFace F G :=
  hG.mono hF.subset hGF

/-- The segment `segment ℝ u v` is an edge of `P` if and only if `u ≠ v` and `segment ℝ u v` is a
face of `P`. -/
theorem isEdge_segment_iff {P : Set E} {u v : E} :
    IsEdge P (segment ℝ u v) ↔ u ≠ v ∧ IsFace P (segment ℝ u v) := by
  refine ⟨fun hE ↦ ⟨fun huv ↦ ?_, hE.1⟩, fun ⟨huv, hF⟩ ↦
    ⟨hF, ⟨u, left_mem_segment ℝ u v⟩, affineDim_segment_eq_one huv⟩⟩
  have hdim := hE.2.2
  rw [huv, segment_same, affineDim_singleton] at hdim
  omega

end EdgesBasic

section EdgesFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a face `F` of a polytope `P`, a subset `e ⊆ F` is an edge of `F` if and only if it is an
edge of `P`. -/
theorem IsFace.isEdge_iff {P F e : Set E} (hP : IsPolytope P) (hF : IsFace P F) (heF : e ⊆ F) :
    IsEdge F e ↔ IsEdge P e := by
  simp only [Convex.isEdge_iff, isKFace_iff]
  exact ⟨fun ⟨he, hne, hdim⟩ ↦ ⟨hF.trans hP he, hne, hdim⟩,
    fun ⟨he, hne, hdim⟩ ↦ ⟨isFace_of_isFace_of_subset hF he heF, hne, hdim⟩⟩

/-- Every edge `e` of a polytope `P` is the closed segment between two distinct extreme points
`u, v ∈ P.extremePoints ℝ`, and its own extreme-point set is `{u, v}`. -/
theorem IsEdge.extremePoints_eq_pair {P e : Set E} (hP : IsPolytope P) (hE : IsEdge P e) :
    ∃ u v : E, u ≠ v ∧ u ∈ P.extremePoints ℝ ∧ v ∈ P.extremePoints ℝ ∧
      e = segment ℝ u v ∧ e.extremePoints ℝ = {u, v} := by
  classical
  have hEf : IsFace P e := hE.1
  have hEne : e.Nonempty := hE.2.1
  have hEdim : affineDim e = 1 := hE.2.2
  have hEpoly : IsPolytope e := hP.of_isFace hEf
  have hEconv_ext : e = convexHull ℝ (e.extremePoints ℝ) := hEpoly.convexHull_extremePoints
  have hExt_ne : (e.extremePoints ℝ).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, convexHull_empty] at hEconv_ext
    exact hEne.ne_empty hEconv_ext
  have hExt_not_sub : ¬ (e.extremePoints ℝ).Subsingleton := fun hsub ↦ by
    have he_sub : e.Subsingleton := by
      rcases hsub.eq_empty_or_singleton with h | ⟨a, ha⟩
      · exact (hExt_ne.ne_empty h).elim
      · rw [hEconv_ext, ha, convexHull_singleton]; exact subsingleton_singleton
    have h0 := affineDim_eq_zero_iff_subsingleton.mpr he_sub
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp hExt_not_sub
  let d : E := b - a
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hspan_eq : vectorSpan ℝ e = Submodule.span ℝ {d} := by
    have hle : Submodule.span ℝ {d} ≤ vectorSpan ℝ e :=
      Submodule.span_le.mpr (singleton_subset_iff.mpr
        (vsub_mem_vectorSpan ℝ (extremePoints_subset hb) (extremePoints_subset ha)))
    exact (Submodule.eq_of_le_of_finrank_eq hle (by
      rw [finrank_span_singleton hd_ne, ← affineDim_def, hEdim])).symm
  have hcoord : ∀ x ∈ e, ∃ t : ℝ, x = a + t • d := fun x hx ↦ by
    have hmem : x - a ∈ Submodule.span ℝ {d} :=
      hspan_eq ▸ vsub_mem_vectorSpan ℝ hx (extremePoints_subset ha)
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨t, by rw [ht]; abel⟩
  let S : Finset E := hEpoly.extremePoints_finite.toFinset
  have hSne : S.Nonempty := ⟨a, hEpoly.extremePoints_finite.mem_toFinset.mpr ha⟩
  let coord : E → ℝ := fun x ↦ if hx : x ∈ e then (hcoord x hx).choose else 0
  have hcoord_spec : ∀ x, (hx : x ∈ e) → x = a + coord x • d := fun x hx ↦ by
    simp only [coord, hx, ↓reduceDIte]; exact (hcoord x hx).choose_spec
  obtain ⟨u, huS, hu_min⟩ := S.exists_min_image coord hSne
  obtain ⟨v, hvS, hv_max⟩ := S.exists_max_image coord hSne
  have hu_ext : u ∈ e.extremePoints ℝ := hEpoly.extremePoints_finite.mem_toFinset.mp huS
  have hv_ext : v ∈ e.extremePoints ℝ := hEpoly.extremePoints_finite.mem_toFinset.mp hvS
  have huv_ne : u ≠ v := by
    intro huv
    have haS : a ∈ S := hEpoly.extremePoints_finite.mem_toFinset.mpr ha
    have hbS : b ∈ S := hEpoly.extremePoints_finite.mem_toFinset.mpr hb
    have hca : coord a = coord b := by
      have h1 := hu_min a haS; have h2 := hv_max a haS
      have h3 := hu_min b hbS; have h4 := hv_max b hbS
      rw [huv] at h1 h3; linarith
    have heq : a = b := by
      have hae := hcoord_spec a (extremePoints_subset ha)
      have hbe := hcoord_spec b (extremePoints_subset hb)
      rw [hca] at hae; exact hae.trans hbe.symm
    exact hab heq
  have hcu_lt_cv : coord u < coord v := by
    refine lt_of_le_of_ne (hu_min v hvS) fun hEq ↦ huv_ne ?_
    have hue := hcoord_spec u (extremePoints_subset hu_ext)
    have hve := hcoord_spec v (extremePoints_subset hv_ext)
    rw [hEq] at hue; exact hue.trans hve.symm
  have hExt_sub_seg : e.extremePoints ℝ ⊆ segment ℝ u v := by
    intro x hx
    have hxS : x ∈ S := hEpoly.extremePoints_finite.mem_toFinset.mpr hx
    have hlo : coord u ≤ coord x := hu_min x hxS
    have hhi : coord x ≤ coord v := hv_max x hxS
    have hden : 0 < coord v - coord u := sub_pos.mpr hcu_lt_cv
    let t : ℝ := (coord x - coord u) / (coord v - coord u)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hhi _)
    refine ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, ?_⟩
    have hue := hcoord_spec u (extremePoints_subset hu_ext)
    have hve := hcoord_spec v (extremePoints_subset hv_ext)
    have hxe := hcoord_spec x (extremePoints_subset hx)
    have hcomb : (1 - t) * coord u + t * coord v = coord x := by
      dsimp only [t]; field_simp [hden.ne']; ring
    calc (1 - t) • u + t • v
        = (1 - t) • (a + coord u • d) + t • (a + coord v • d) := by rw [← hue, ← hve]
      _ = ((1 - t) + t) • a + ((1 - t) * coord u + t * coord v) • d := by
            simp only [smul_add, smul_smul, add_smul]; abel
      _ = a + coord x • d := by rw [sub_add_cancel, one_smul, hcomb]
      _ = x := hxe.symm
  have he_eq_seg : e = segment ℝ u v := by
    refine Subset.antisymm ?_
      ((hEf.convex hP.convex).segment_subset (extremePoints_subset hu_ext)
        (extremePoints_subset hv_ext))
    rw [hEconv_ext]
    exact convexHull_min hExt_sub_seg (convex_segment u v)
  refine ⟨u, v, huv_ne, (hEf.extremePoints_eq.subset hu_ext).1,
    (hEf.extremePoints_eq.subset hv_ext).1, he_eq_seg, he_eq_seg ▸ extremePoints_segment_eq_pair⟩

end EdgesFiniteDim

/-! ### Polytope 1-skeleton graph -/

section GraphDef

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The **1-skeleton (vertex–edge graph)** `polytopeGraph P` of a subset `P`: vertices are
`P.extremePoints ℝ`, and two vertices `u, v` are adjacent if `u ≠ v` and the closed segment
`segment ℝ u v` is a face of `P`. -/
def polytopeGraph (P : Set E) : SimpleGraph (P.extremePoints ℝ) where
  Adj u v := u.val ≠ v.val ∧ IsFace P (segment ℝ u.val v.val)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [segment_symm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `Convex.polytopeGraph`. -/
theorem polytopeGraph_def (P : Set E) :
    polytopeGraph P =
      { Adj := fun u v ↦ u.val ≠ v.val ∧ IsFace P (segment ℝ u.val v.val)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [segment_symm]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization for `Convex.polytopeGraph`. -/
@[simp, grind =]
theorem polytopeGraph_adj {P : Set E} {u v : P.extremePoints ℝ} :
    (polytopeGraph P).Adj u v ↔ u.val ≠ v.val ∧ IsFace P (segment ℝ u.val v.val) := Iff.rfl

/-- Adjacency in `polytopeGraph P` is equivalent to the connecting segment being an edge of `P`. -/
theorem polytopeGraph_adj_iff_isEdge {P : Set E} {u v : P.extremePoints ℝ} :
    (polytopeGraph P).Adj u v ↔ IsEdge P (segment ℝ u.val v.val) :=
  isEdge_segment_iff.symm

end GraphDef

section GraphEquiv

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup E'] [Module ℝ E'] [TopologicalSpace E']
  [IsTopologicalAddGroup E']

/-- Continuous linear equivalences induce graph isomorphisms between polytope 1-skeletons. -/
def polytopeGraphCongrEquiv (P : Set E) (e : E ≃L[ℝ] E') :
    polytopeGraph P ≃g polytopeGraph (e '' P) where
  toFun u := ⟨e u.val, by
    refine mem_extremePoints_iff_left.mpr ⟨⟨u.val, u.property.1, rfl⟩, ?_⟩
    rintro _ ⟨a, haP, rfl⟩ _ ⟨b, hbP, rfl⟩ ⟨α, β, hα, hβ, hαβ, hmix⟩
    have hseg : u.val ∈ openSegment ℝ a b :=
      ⟨α, β, hα, hβ, hαβ, e.injective (by simpa [map_add, map_smul] using hmix)⟩
    exact congrArg e ((mem_extremePoints_iff_left.mp u.property).2 a haP b hbP hseg)⟩
  invFun v := ⟨e.symm v.val, by
    obtain ⟨x, hxP, hxv⟩ := extremePoints_subset v.property
    have hsym : e.symm v.val = x := by rw [← hxv]; exact e.symm_apply_apply x
    rw [hsym]
    refine mem_extremePoints_iff_left.mpr ⟨hxP, fun a haP b hbP ⟨α, β, hα, hβ, hαβ, hmix⟩ ↦ ?_⟩
    have hseg : v.val ∈ openSegment ℝ (e a) (e b) :=
      ⟨α, β, hα, hβ, hαβ, by rw [← hxv]; simpa [map_add, map_smul] using congrArg e hmix⟩
    have hmem := (mem_extremePoints_iff_left.mp v.property).2 (e a) ⟨a, haP, rfl⟩
        (e b) ⟨b, hbP, rfl⟩ hseg
    exact e.injective (hmem.trans hxv.symm)⟩
  left_inv u := Subtype.ext (e.symm_apply_apply u.val)
  right_inv v := Subtype.ext (e.apply_symm_apply v.val)
  map_rel_iff' {u v} := by
    simp only [polytopeGraph_adj, Equiv.coe_fn_mk]
    have hne : e u.val ≠ e v.val ↔ u.val ≠ v.val := e.injective.ne_iff
    have himg : e '' segment ℝ u.val v.val = segment ℝ (e u.val) (e v.val) :=
      image_segment ℝ e.toLinearMap.toAffineMap u.val v.val
    refine and_congr hne ⟨fun hF ↦ ?_, fun hF ↦ ?_⟩
    · have hb := (isFace_iff.mp hF).image_continuousAffineEquiv e.symm.toContinuousAffineEquiv
      have hseg_back : e.symm.toContinuousAffineEquiv '' segment ℝ (e u.val) (e v.val) =
          segment ℝ u.val v.val := by
        rw [← himg, ContinuousLinearEquiv.coe_toContinuousAffineEquiv, ← Set.image_comp]
        simp
      have hP_back : e.symm.toContinuousAffineEquiv '' (e '' P) = P := by
        rw [ContinuousLinearEquiv.coe_toContinuousAffineEquiv, ← Set.image_comp]
        simp
      rwa [hP_back, hseg_back, ← isFace_iff] at hb
    · rw [← himg, isFace_iff]
      simpa [ContinuousLinearEquiv.coe_toContinuousAffineEquiv] using
        (isFace_iff.mp hF).image_continuousAffineEquiv e.toContinuousAffineEquiv

/-- Forward application of `polytopeGraphCongrEquiv`. -/
@[simp]
theorem polytopeGraphCongrEquiv_apply (P : Set E) (e : E ≃L[ℝ] E') (u : P.extremePoints ℝ) :
    (polytopeGraphCongrEquiv P e u).val = e u.val := rfl

/-- Inverse application of `polytopeGraphCongrEquiv`. -/
@[simp]
theorem polytopeGraphCongrEquiv_symm_apply (P : Set E) (e : E ≃L[ℝ] E')
    (v : (e '' P).extremePoints ℝ) :
    ((polytopeGraphCongrEquiv P e).symm v).val = e.symm v.val := rfl

end GraphEquiv

section GraphFace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Face subgraph embedding**: for a face `F` of a polytope `P`, `polytopeGraph F` is an induced
subgraph of `polytopeGraph P`. -/
theorem IsFace.polytopeGraph_adj_iff {P F : Set E} (hP : IsPolytope P) (hF : IsFace P F)
    (u v : F.extremePoints ℝ) :
    (polytopeGraph F).Adj u v ↔
      (polytopeGraph P).Adj ⟨u.val, (hF.extremePoints_eq.subset u.property).1⟩
        ⟨v.val, (hF.extremePoints_eq.subset v.property).1⟩ := by
  rw [polytopeGraph_adj_iff_isEdge, polytopeGraph_adj_iff_isEdge]
  exact hF.isEdge_iff hP ((hF.convex hP.convex).segment_subset
    (extremePoints_subset u.property) (extremePoints_subset v.property))

end GraphFace

/-! ### Dual ascent, connectivity, and non-coplanarity -/

section DualAscentAndConnectivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Dual ascent along the 1-skeleton**: if a continuous linear functional `g` attains a value
strictly greater than `g v` on a polytope `P`, then `v` has a neighbor `w` in `polytopeGraph P`
with `g v < g w`. -/
theorem IsPolytope.exists_adj_lt_dual {P : Set E} (hP : IsPolytope P)
    {v : E} (hv : v ∈ P.extremePoints ℝ) (g : StrongDual ℝ E)
    (hgt : ∃ p ∈ P, g v < g p) :
    ∃ w, ∃ hw : w ∈ P.extremePoints ℝ, (polytopeGraph P).Adj ⟨v, hv⟩ ⟨w, hw⟩ ∧ g v < g w := by
  obtain ⟨p₀, hp₀P, hp₀_gt⟩ := hgt
  have hdim : 1 ≤ affineDim P := by
    by_contra h0
    have hsub := (affineDim_eq_zero_iff_subsingleton (P := P)).mp (by omega)
    have hp₀v : p₀ = v := hsub hp₀P (extremePoints_subset hv)
    linarith [hp₀v ▸ hp₀_gt]
  obtain ⟨f, c, hfv, hfw⟩ := exists_separating_functional_vertex hP hdim hv
  set Q' : Set E := vertexFigure P f c
  have hQ'poly : IsPolytope Q' := isPolytope_vertexFigure hP f c
  have hbij := vertexFigure_isKFace_bijOn hP hv hfv hfw (k := 1) le_rfl
  by_contra hno
  push Not at hno
  have hQ'_ext_le : ∀ x ∈ Q'.extremePoints ℝ, g x ≤ g v := by
    intro x hx
    have hx_face : IsKFace Q' 0 {x} :=
      ⟨(hQ'poly.isFace_iff_isExtreme (convex_singleton x)).mpr (isExtreme_singleton.mpr hx),
        singleton_nonempty x, affineDim_singleton x⟩
    obtain ⟨e, ⟨hE, hve⟩, he_eq⟩ := hbij.surjOn hx_face
    dsimp only at he_eq
    have hEdge : IsEdge P e := hE
    obtain ⟨u₁, u₂, hu₁₂, hu₁_ext, hu₂_ext, rfl, hseg_ext⟩ := hEdge.extremePoints_eq_pair hP
    have hv_in : v ∈ ({u₁, u₂} : Set E) := by
      rw [← hseg_ext, hE.1.extremePoints_eq]
      exact ⟨hv, hve⟩
    have ⟨w, hw_ext, hvw_ne, hseg_eq⟩ :
        ∃ w ∈ P.extremePoints ℝ, v ≠ w ∧ segment ℝ u₁ u₂ = segment ℝ v w := by
      rcases hv_in with hvu | hvu
      · exact ⟨u₂, hu₂_ext, hvu ▸ hu₁₂, hvu ▸ rfl⟩
      · exact ⟨u₁, hu₁_ext, hvu ▸ hu₁₂.symm, hvu ▸ segment_symm ℝ u₁ u₂⟩
    have hadj : (polytopeGraph P).Adj ⟨v, hv⟩ ⟨w, hw_ext⟩ :=
      ⟨hvw_ne, hseg_eq ▸ hE.1⟩
    have hgw_le : g w ≤ g v := hno w hw_ext hadj
    have hx_mem : x ∈ segment ℝ v w := by
      have hx_in : x ∈ vertexFigure (segment ℝ u₁ u₂) f c := by
        rw [he_eq]; exact mem_singleton x
      rw [← hseg_eq]; exact hx_in.1
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx_mem
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc a * g v + b * g w ≤ a * g v + b * g v := by gcongr
      _ = (a + b) * g v := (add_mul a b (g v)).symm
      _ = g v := by rw [hab, one_mul]
  have hQ'_sub : Q' ⊆ {z : E | g z ≤ g v} := by
    rw [hQ'poly.convexHull_extremePoints]
    exact convexHull_min hQ'_ext_le ((convex_Iic (g v)).linear_preimage g.toLinearMap)
  have hP_ext_le : ∀ w ∈ P.extremePoints ℝ, g w ≤ g v := by
    intro w hw
    by_cases hwv : w = v
    · rw [hwv]
    · have hfw_lt : f w < c := hfw w hw hwv
      have hden : 0 < f v - f w := by linarith
      let t : ℝ := (c - f w) / (f v - f w)
      have ht_pos : 0 < t := div_pos (by linarith) hden
      have ht_lt1 : t < 1 := (div_lt_one hden).mpr (by linarith)
      let x : E := (1 - t) • w + t • v
      have hxQ' : x ∈ Q' := by
        refine ⟨hP.convex (extremePoints_subset hw) (extremePoints_subset hv)
          (sub_nonneg.mpr ht_lt1.le) ht_pos.le (sub_add_cancel 1 t), ?_⟩
        change f x = c
        simp only [x, map_add, map_smul, smul_eq_mul]
        dsimp only [t]; field_simp [hden.ne']; ring
      have hgx : g x ≤ g v := hQ'_sub hxQ'
      simp only [x, map_add, map_smul, smul_eq_mul] at hgx
      have h1t : 0 < 1 - t := sub_pos.mpr ht_lt1
      nlinarith
  have hP_sub : P ⊆ {z : E | g z ≤ g v} := by
    rw [hP.convexHull_extremePoints]
    exact convexHull_min hP_ext_le ((convex_Iic (g v)).linear_preimage g.toLinearMap)
  have hp₀_le : g p₀ ≤ g v := hP_sub hp₀P
  linarith

/-- **Connectivity of the 1-skeleton**: the vertex–edge graph `polytopeGraph P` of any nonempty
convex polytope `P` is connected. -/
theorem IsPolytope.connected_polytopeGraph {P : Set E} (hP : IsPolytope P) (hPne : P.Nonempty) :
    (polytopeGraph P).Connected := by
  classical
  have hExt_ne : (P.extremePoints ℝ).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hPe : P = ∅ := by rw [hP.convexHull_extremePoints, h, convexHull_empty]
    exact hPne.ne_empty hPe
  refine SimpleGraph.Connected.mk (nonempty := hExt_ne.to_subtype) fun u w ↦ ?_
  have hw_face : IsFace P {w.val} :=
    (hP.isFace_iff_isExtreme (convex_singleton w.val)).mpr (isExtreme_singleton.mpr w.property)
  obtain ⟨g, hgw_eq⟩ := hw_face (singleton_nonempty w.val)
  have hgw_max : ∀ y ∈ P, g y ≤ g w.val := (hgw_eq ▸ mem_singleton w.val).2
  have hgw_strict : ∀ y ∈ P, y ≠ w.val → g y < g w.val := fun y hy hne ↦
    lt_of_le_of_ne (hgw_max y hy) fun heq ↦ hne <|
      mem_singleton_iff.mp (hgw_eq.symm ▸ ⟨hy, fun z hz ↦ heq ▸ hgw_max z hz⟩)
  let V : Finset E := hP.extremePoints_finite.toFinset
  suffices hreach : ∀ n : ℕ, ∀ x : P.extremePoints ℝ,
      (V.filter fun z ↦ g x.val < g z).card = n → (polytopeGraph P).Reachable x w from
    hreach _ u rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hcard
    by_cases hxw : x = w
    · subst hxw; exact SimpleGraph.Reachable.refl _
    · have hx_lt : g x.val < g w.val :=
        hgw_strict x.val (extremePoints_subset x.property) (fun h ↦ hxw (Subtype.ext h))
      obtain ⟨y, hy_ext, hadj, hgy⟩ := hP.exists_adj_lt_dual x.property g
        ⟨w.val, extremePoints_subset w.property, hx_lt⟩
      have hss : (V.filter fun z ↦ g y < g z) ⊂ (V.filter fun z ↦ g x.val < g z) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
        · obtain ⟨hzV, hgz⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨hzV, hgy.trans hgz⟩
        · have hy_in : y ∈ V.filter fun z ↦ g x.val < g z :=
            Finset.mem_filter.mpr ⟨hP.extremePoints_finite.mem_toFinset.mpr hy_ext, hgy⟩
          rw [← heq] at hy_in
          exact (lt_irrefl (g y)) (Finset.mem_filter.mp hy_in).2
      have hcard_lt : (V.filter fun z ↦ g y < g z).card < n := by
        rw [← hcard]; exact Finset.card_lt_card hss
      exact hadj.reachable.trans (ih _ hcard_lt ⟨y, hy_ext⟩ rfl)

/-- If a vertex `v` of a polytope `P` lies in an affine subspace `H` that does not contain all of
`P`, then `v` has a neighbor `w` in `polytopeGraph P` outside `H`. -/
theorem IsPolytope.exists_adj_not_mem_affineSubspace {P : Set E} (hP : IsPolytope P)
    {v : E} (hv : v ∈ P.extremePoints ℝ) (H : AffineSubspace ℝ E) (hvH : v ∈ H)
    (hnot : ¬ (P ⊆ (H : Set E))) :
    ∃ w, ∃ hw : w ∈ P.extremePoints ℝ, (polytopeGraph P).Adj ⟨v, hv⟩ ⟨w, hw⟩ ∧ w ∉ H := by
  obtain ⟨p, hpP, hpH⟩ := Set.not_subset.mp hnot
  have hpv_not : p - v ∉ H.direction := fun hdir ↦ hpH <| by
    have h := AffineSubspace.vadd_mem_of_mem_direction hdir hvH
    rwa [vadd_eq_add, sub_add_cancel] at h
  obtain ⟨f, hfpv, hfker⟩ := Submodule.exists_le_ker_of_notMem hpv_not
  let g₀ : StrongDual ℝ E := f.toContinuousLinearMap
  have hg₀_eq : ∀ z ∈ H, g₀ z = g₀ v := fun z hzH ↦ by
    have hsub : z - v ∈ H.direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hzH hvH
    have h0 : g₀ (z - v) = 0 := LinearMap.mem_ker.mp (hfker hsub)
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  have hgp_ne : g₀ p ≠ g₀ v := fun heq ↦ hfpv <| by
    change g₀ (p - v) = 0
    rw [map_sub, heq, sub_self]
  let g : StrongDual ℝ E := if g₀ v < g₀ p then g₀ else -g₀
  have hg_gt : g v < g p := by
    dsimp only [g]
    split_ifs with hlt
    · exact hlt
    · simp only [neg_apply]
      have hgt' : g₀ p < g₀ v := lt_of_le_of_ne (not_lt.mp hlt) hgp_ne
      linarith
  obtain ⟨w, hw, hadj, hgw⟩ := hP.exists_adj_lt_dual hv g ⟨p, hpP, hg_gt⟩
  refine ⟨w, hw, hadj, fun hwH ↦ ?_⟩
  have hgw_eq : g w = g v := by
    dsimp only [g]
    split_ifs <;> simp [hg₀_eq w hwH]
  linarith

/-- **Non-coplanarity of incident edges (hyperplane through `v`)**: at any vertex `v` of a
full-dimensional polytope `P` and for any nonzero functional `ℓ`, some neighbor `w` of `v` in
`polytopeGraph P` satisfies `ℓ w ≠ ℓ v`. -/
theorem IsPolytope.exists_adj_ne_dual_at_vertex {P : Set E} (hP : IsPolytope P)
    (hfull : affineSpan ℝ P = ⊤) {v : E} (hv : v ∈ P.extremePoints ℝ)
    (ℓ : StrongDual ℝ E) (hℓ : ℓ ≠ 0) :
    ∃ w, ∃ hw : w ∈ P.extremePoints ℝ, (polytopeGraph P).Adj ⟨v, hv⟩ ⟨w, hw⟩ ∧ ℓ w ≠ ℓ v := by
  let H : AffineSubspace ℝ E := AffineSubspace.mk' v (LinearMap.ker ℓ.toLinearMap)
  have hvH : v ∈ H := AffineSubspace.self_mem_mk' v _
  have hmemH : ∀ x : E, x ∈ H ↔ ℓ x = ℓ v := fun x ↦ by
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, ContinuousLinearMap.coe_coe,
      map_sub, sub_eq_zero]
  have hnot : ¬ (P ⊆ (H : Set E)) := fun hPH ↦ by
    have htop : (⊤ : AffineSubspace ℝ E) ≤ H := hfull ▸ affineSpan_le.mpr hPH
    obtain ⟨u, hu⟩ : ∃ u : E, ℓ u ≠ 0 := by
      by_contra hall; push Not at hall; exact hℓ (ContinuousLinearMap.ext hall)
    have hval := (hmemH (v + u)).mp (htop (AffineSubspace.mem_top ℝ E (v + u)))
    rw [map_add] at hval
    exact hu (by linarith)
  obtain ⟨w, hw, hadj, hwH⟩ := hP.exists_adj_not_mem_affineSubspace hv H hvH hnot
  exact ⟨w, hw, hadj, fun hwc ↦ hwH ((hmemH w).mpr hwc)⟩

/-- **Non-coplanarity of incident edges (Ziegler Prop. 2.4)**: at any vertex `v` of a
full-dimensional polytope `P`, the union of all edges of `P` incident to `v` is not contained in
any affine hyperplane `{x | ℓ x = c}` with `ℓ ≠ 0`. -/
theorem IsPolytope.incident_edges_not_subset_hyperplane {P : Set E} (hP : IsPolytope P)
    (hfull : affineSpan ℝ P = ⊤) {v : E} (hv : v ∈ P.extremePoints ℝ)
    (ℓ : StrongDual ℝ E) (hℓ : ℓ ≠ 0) (c : ℝ) :
    ¬ (⋃ (e : Set E) (_ : IsEdge P e ∧ v ∈ e), e ⊆ {x : E | ℓ x = c}) := by
  intro hsub
  obtain ⟨w, hw, hadj, hlw⟩ := hP.exists_adj_ne_dual_at_vertex hfull hv ℓ hℓ
  have hE : IsEdge P (segment ℝ v w) := polytopeGraph_adj_iff_isEdge.mp hadj
  have hseg_sub : segment ℝ v w ⊆ {x : E | ℓ x = c} := fun x hx ↦
    hsub (mem_iUnion₂.mpr ⟨segment ℝ v w, ⟨hE, left_mem_segment ℝ v w⟩, hx⟩)
  have hlv : ℓ v = c := hseg_sub (left_mem_segment ℝ v w)
  have hlw' : ℓ w = c := hseg_sub (right_mem_segment ℝ v w)
  exact hlw (hlw'.trans hlv.symm)

end DualAscentAndConnectivity

/-! ### Edge lifting under continuous linear maps -/

section EdgeLifting

variable {E E' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- **Edge lifting under continuous linear maps**: if `segment ℝ u' v'` (`u' ≠ v'`) is a face of
the linear image `π '' P` of a polytope `P` with `u' ∈ π '' P`, and every extreme point of `P`
mapping into `segment ℝ u' v'` lands at `u'` or `v'`, then every extreme point `t` of `P` over `v'`
is adjacent in `polytopeGraph P` to an extreme point `s` of `P` over `u'`. -/
theorem IsPolytope.exists_adj_mem_preimage_of_isFace_image
    (π : E →L[ℝ] E') {P : Set E} (hP : IsPolytope P) {u' v' : E'}
    (hu'v' : u' ≠ v') (he : IsFace (π '' P) (segment ℝ u' v')) (hu'_mem : u' ∈ π '' P)
    (hverts : ∀ x ∈ P.extremePoints ℝ, π x ∈ segment ℝ u' v' → π x = u' ∨ π x = v')
    {t : E} (ht : t ∈ P.extremePoints ℝ) (htπ : π t = v') :
    ∃ s, ∃ hs : s ∈ P.extremePoints ℝ, π s = u' ∧ (polytopeGraph P).Adj ⟨t, ht⟩ ⟨s, hs⟩ := by
  set F : Set E := P ∩ π ⁻¹' segment ℝ u' v'
  have hF : IsFace P F := isFace_preimage_inter_of_isFace_image π he
  have hFP : IsPolytope F := hP.of_isFace hF
  have htF_ext : t ∈ F.extremePoints ℝ := by
    rw [hF.extremePoints_eq]
    exact ⟨ht, extremePoints_subset ht, by rw [mem_preimage, htπ]; exact right_mem_segment ℝ u' v'⟩
  obtain ⟨p, hpP, hpπ⟩ := hu'_mem
  have hpF : p ∈ F := ⟨hpP, by rw [mem_preimage, hpπ]; exact left_mem_segment ℝ u' v'⟩
  obtain ⟨g', -, hg'_eval⟩ :=
    exists_dual_vector ℝ (u' - v') (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hu'v'))
  have hnorm_pos : 0 < ‖u' - v'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu'v')
  have hg'_sub : g' u' - g' v' = ‖u' - v'‖ := by
    simpa [map_sub] using hg'_eval
  have hg'_lt : g' v' < g' u' := by linarith
  let g : StrongDual ℝ E := g'.comp π
  have hg_lt : g t < g p := by
    change g' (π t) < g' (π p)
    rw [htπ, hpπ]
    exact hg'_lt
  obtain ⟨s, hsF, hadjF, hgs⟩ := hFP.exists_adj_lt_dual htF_ext g ⟨p, hpF, hg_lt⟩
  have hs_ext : s ∈ P.extremePoints ℝ := (hF.extremePoints_eq.subset hsF).1
  have hs_seg : π s ∈ segment ℝ u' v' := (hF.extremePoints_eq.subset hsF).2.2
  have hsπ : π s = u' := by
    rcases hverts s hs_ext hs_seg with h | h
    · exact h
    · change g' (π t) < g' (π s) at hgs
      rw [htπ, h] at hgs
      exact (lt_irrefl _ hgs).elim
  have hadjP : (polytopeGraph P).Adj ⟨t, ht⟩ ⟨s, hs_ext⟩ :=
    (hF.polytopeGraph_adj_iff hP ⟨t, htF_ext⟩ ⟨s, hsF⟩).mp hadjF
  exact ⟨s, hs_ext, hsπ, hadjP⟩

end EdgeLifting

/-! ### Non-vacuity and sharpness witnesses on `Fin 2 → ℝ` -/

section Witnesses

private abbrev unitTriangleFinTwo : Set (Fin 2 → ℝ) :=
  pyramid (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]) ![0, 1]

private lemma isPolytope_unitTriangle : IsPolytope unitTriangleFinTwo :=
  isPolytope_pyramid (isPolytope_pyramid ⟨{0}, by simp⟩ ![1, 0]) ![0, 1]

private lemma nonempty_unitTriangle : unitTriangleFinTwo.Nonempty :=
  ⟨0, subset_pyramid _ _ (subset_pyramid _ _ (mem_singleton _))⟩

private lemma affineSpan_unitTriangle_eq_top : affineSpan ℝ unitTriangleFinTwo = ⊤ := by
  have h0 : (0 : Fin 2 → ℝ) ∈ unitTriangleFinTwo :=
    subset_pyramid _ _ (subset_pyramid _ _ (mem_singleton _))
  have h1 : (![1, 0] : Fin 2 → ℝ) ∈ unitTriangleFinTwo :=
    subset_pyramid _ _ (apex_mem_pyramid _ _)
  have h2 : (![0, 1] : Fin 2 → ℝ) ∈ unitTriangleFinTwo :=
    apex_mem_pyramid _ _
  have hdir : (affineSpan ℝ unitTriangleFinTwo).direction = ⊤ := by
    rw [direction_affineSpan, eq_top_iff]
    intro x _
    have hx1 : (![1, 0] : Fin 2 → ℝ) ∈ vectorSpan ℝ unitTriangleFinTwo := by
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ h1 h0
    have hx2 : (![0, 1] : Fin 2 → ℝ) ∈ vectorSpan ℝ unitTriangleFinTwo := by
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ h2 h0
    have hdecomp : x = x 0 • (![1, 0] : Fin 2 → ℝ) + x 1 • (![0, 1] : Fin 2 → ℝ) := by
      ext i; fin_cases i <;> simp
    rw [hdecomp]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx1) (Submodule.smul_mem _ _ hx2)
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hxdir : x ∈ (affineSpan ℝ unitTriangleFinTwo).direction := hdir ▸ Submodule.mem_top
  simpa [vadd_eq_add] using
    AffineSubspace.vadd_mem_of_mem_direction hxdir (subset_affineSpan ℝ _ h0)

private lemma zero_mem_extremePoints_unitTriangle :
    (0 : Fin 2 → ℝ) ∈ unitTriangleFinTwo.extremePoints ℝ := by
  have hseg_ne : (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]).Nonempty :=
    ⟨0, subset_pyramid _ _ (mem_singleton _)⟩
  have hnot0 : (![1, 0] : Fin 2 → ℝ) ∉ affineSpan ℝ ({(0 : Fin 2 → ℝ)} : Set (Fin 2 → ℝ)) := by
    intro hmem
    have hle : affineSpan ℝ ({(0 : Fin 2 → ℝ)} : Set (Fin 2 → ℝ)) ≤
        (⊥ : Submodule ℝ (Fin 2 → ℝ)).toAffineSubspace :=
      affineSpan_le.mpr (singleton_subset_iff.mpr
        (show (0 : Fin 2 → ℝ) ∈ (⊥ : Submodule ℝ (Fin 2 → ℝ)) from Submodule.zero_mem _))
    have h0 : (![1, 0] : Fin 2 → ℝ) = 0 := (Submodule.mem_bot ℝ).mp (hle hmem)
    have := congrFun h0 0; norm_num at this
  have hnot1 : (![0, 1] : Fin 2 → ℝ) ∉ affineSpan ℝ (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]) := by
    intro hmem
    have hle : affineSpan ℝ (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]) ≤
        (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)).toAffineSubspace := by
      rw [pyramid_def, affineSpan_convexHull, affineSpan_le]
      rintro x (rfl | hx)
      · change (![1, 0] : Fin 2 → ℝ) 1 = 0; simp
      · rw [mem_singleton_iff] at hx; subst hx; change (0 : Fin 2 → ℝ) 1 = 0; simp
    have h0 : (![0, 1] : Fin 2 → ℝ) 1 = 0 := hle hmem; norm_num at h0
  have hface : IsFace unitTriangleFinTwo ({(0 : Fin 2 → ℝ)} : Set (Fin 2 → ℝ)) :=
    isFace_of_isFace_base_pyramid (convex_pyramid _ _) hseg_ne hnot1
      (isFace_base_pyramid (convex_singleton 0) (singleton_nonempty 0) hnot0)
  exact exposedPoints_subset_extremePoints (mem_exposedPoints_iff_exposed_singleton.mpr hface)

/-- Positive non-vacuity witness on `Fin 2 → ℝ`: the 1-skeleton of the standard unit triangle is
connected and full-dimensional. -/
theorem connected_polytopeGraph_unitTriangle_fin_two :
    (polytopeGraph (pyramid (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]) ![0, 1])).Connected ∧
      affineSpan ℝ (pyramid (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]) ![0, 1]) = ⊤ :=
  ⟨isPolytope_unitTriangle.connected_polytopeGraph nonempty_unitTriangle,
    affineSpan_unitTriangle_eq_top⟩

/-- Positive non-vacuity witness on `Fin 2 → ℝ`: the edges of the standard unit triangle incident
to `(0, 0)` are not contained in any affine hyperplane `{x | ℓ x = c}` (`ℓ ≠ 0`). -/
theorem incident_edges_unitTriangle_not_subset_hyperplane_fin_two
    (ℓ : StrongDual ℝ (Fin 2 → ℝ)) (hℓ : ℓ ≠ 0) (c : ℝ) :
    ¬ (⋃ (e : Set (Fin 2 → ℝ))
      (_ : IsEdge (pyramid (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]) ![0, 1]) e ∧ (0 : Fin 2 → ℝ) ∈ e),
      e ⊆ {x : Fin 2 → ℝ | ℓ x = c}) :=
  isPolytope_unitTriangle.incident_edges_not_subset_hyperplane
    affineSpan_unitTriangle_eq_top zero_mem_extremePoints_unitTriangle ℓ hℓ c

/-- Sharpness witness for full-dimensionality on `Fin 2 → ℝ`: for the 1-dimensional unit segment
`segment ℝ 0 ![1, 0]`, every edge incident to `0` is contained in the hyperplane
`{x : Fin 2 → ℝ | x 1 = 0}`. -/
theorem incident_edges_unitSegment_subset_hyperplane_fin_two :
    let P : Set (Fin 2 → ℝ) := segment ℝ (0 : Fin 2 → ℝ) ![1, 0]
    let ℓ : StrongDual ℝ (Fin 2 → ℝ) := ContinuousLinearMap.proj 1
    IsPolytope P ∧ ℓ ≠ 0 ∧ (0 : Fin 2 → ℝ) ∈ P.extremePoints ℝ ∧
      (⋃ (e : Set (Fin 2 → ℝ)) (_ : IsEdge P e ∧ (0 : Fin 2 → ℝ) ∈ e), e) ⊆
        {x : Fin 2 → ℝ | ℓ x = 0} := by
  let P : Set (Fin 2 → ℝ) := segment ℝ (0 : Fin 2 → ℝ) ![1, 0]
  let ℓ : StrongDual ℝ (Fin 2 → ℝ) := ContinuousLinearMap.proj 1
  have hPpoly : IsPolytope P := ⟨{0, ![1, 0]}, by simp [P, convexHull_pair]⟩
  have hℓne : ℓ ≠ 0 := fun h ↦ by
    have := DFunLike.congr_fun h (![0, 1] : Fin 2 → ℝ)
    simp [ℓ] at this
  have h0ext : (0 : Fin 2 → ℝ) ∈ P.extremePoints ℝ := by
    rw [extremePoints_segment_eq_pair]; exact mem_insert _ _
  refine ⟨hPpoly, hℓne, h0ext, ?_⟩
  refine iUnion₂_subset fun e ⟨hE, _⟩ x hx ↦ ?_
  have hxP : x ∈ P := hE.1.subset hx
  obtain ⟨a, b, -, -, -, rfl⟩ := hxP
  change (a • (0 : Fin 2 → ℝ) + b • (![1, 0] : Fin 2 → ℝ)) 1 = 0
  simp

/-- Sharpness witness on `Fin 2 → ℝ`: the hyperplane `{x | x 0 + x 1 = 1}` (not passing through
`(0, 0)`) contains every neighbor of `(0, 0)` in the 1-skeleton of the standard unit triangle,
showing that the non-coplanarity of neighbors requires the hyperplane to pass through `v`
(`∃ w, Adj v w ∧ ℓ w ≠ ℓ v`) rather than an arbitrary constant `c`. -/
theorem exists_hyperplane_containing_all_neighbors_unitTriangle_fin_two :
    let T : Set (Fin 2 → ℝ) := pyramid (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]) ![0, 1]
    ∃ (h0 : (0 : Fin 2 → ℝ) ∈ T.extremePoints ℝ) (ℓ : StrongDual ℝ (Fin 2 → ℝ)) (c : ℝ),
      ℓ ≠ 0 ∧ ∀ (w : Fin 2 → ℝ) (hw : w ∈ T.extremePoints ℝ),
        (polytopeGraph T).Adj ⟨0, h0⟩ ⟨w, hw⟩ → ℓ w = c := by
  let T : Set (Fin 2 → ℝ) := pyramid (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]) ![0, 1]
  let ℓ : StrongDual ℝ (Fin 2 → ℝ) :=
    (ContinuousLinearMap.proj (0 : Fin 2) : StrongDual ℝ (Fin 2 → ℝ)) +
      ContinuousLinearMap.proj (1 : Fin 2)
  have hℓne : ℓ ≠ 0 := fun h ↦ by
    have := DFunLike.congr_fun h (![1, 0] : Fin 2 → ℝ)
    simp [ℓ] at this
  refine ⟨zero_mem_extremePoints_unitTriangle, ℓ, 1, hℓne, fun w hw hadj ↦ ?_⟩
  have hT_eq : T = convexHull ℝ ({(0 : Fin 2 → ℝ), ![1, 0], ![0, 1]} : Set _) := by
    rw [show T = pyramid (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]) ![0, 1] from rfl,
      pyramid_def, pyramid_def]
    refine Subset.antisymm
      (convexHull_min (insert_subset
        (subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))))
        (convexHull_min (insert_subset
          (subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_insert _ _)))
          (singleton_subset_iff.mpr (subset_convexHull ℝ _ (mem_insert _ _))))
          (convex_convexHull ℝ _))) (convex_convexHull ℝ _))
      (convexHull_min ?_ (convex_convexHull ℝ _))
    rintro x (rfl | rfl | rfl)
    · exact subset_pyramid _ _ (subset_pyramid _ _ (mem_singleton _))
    · exact subset_pyramid _ _ (apex_mem_pyramid _ _)
    · exact apex_mem_pyramid _ _
  have hw_in : w ∈ ({(0 : Fin 2 → ℝ), ![1, 0], ![0, 1]} : Set _) := by
    change w ∈ T.extremePoints ℝ at hw
    rw [hT_eq] at hw
    exact extremePoints_convexHull_subset hw
  have hne0 : (0 : Fin 2 → ℝ) ≠ w := hadj.1
  rcases hw_in with rfl | rfl | rfl
  · exact (hne0 rfl).elim
  · change (![1, 0] : Fin 2 → ℝ) 0 + (![1, 0] : Fin 2 → ℝ) 1 = 1; norm_num
  · change (![0, 1] : Fin 2 → ℝ) 0 + (![0, 1] : Fin 2 → ℝ) 1 = 1; norm_num

end Witnesses

end Convex

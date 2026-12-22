module

public import PaperLib.Analysis.PolyhedralBanach.FaceFigure
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Geometry.Convex.Cone.Pointed

import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Analysis.Convex.Extreme

/-!
# Polytope 1-Skeletons, Vertex Edge Cones, and Linear Edge Descent

Vertex adjacency, the $1$-skeleton graph, vertex feasible-cone generation by incident edge
directions, linear edge descent, and connectedness of the $1$-skeleton for arbitrary finite-
dimensional convex polytopes (`Convex.IsPolytope`), built on
`PaperLib.Analysis.PolyhedralBanach.{Polytope,FacePoly,FaceFigure}`:

1. **Vertex adjacency and 1-skeleton (`Convex.IsAdjacentVertex`, `Convex.polytopeSkeleton`)**:
   equivalence between `IsAdjacentVertex P u v` and existence of an edge (`1`-face) containing
   both `u` and `v`, segment characterization of `1`-faces (`Convex.isEdge_iff_exists_segment`),
   and invariance under affine equivalences.
2. **Vertex feasible-cone generation (`Convex.IsPolytope.exists_finset_sum_isAdjacentVertex`,
   `Convex.IsPolytope.sub_mem_hull_adjacentVertices`)**: at any extreme point `v` of a polytope `P`,
   every feasible difference `y - v` (`y ∈ P`) lies in the pointed conic hull of adjacent-edge
   directions `{w - v | IsAdjacentVertex P v w}`, proved via vertex figures.
3. **Linear edge descent and 1-skeleton connectedness**:
   `Convex.IsPolytope.exists_isAdjacentVertex_lt_linear`,
   `Convex.IsPolytope.exists_isAdjacentVertex_lt_affine`,
   `Convex.IsPolytope.reflTransGen_isAdjacentVertex`, and
   `Convex.IsPolytope.polytopeSkeleton_connected`, establishing connectedness of the $1$-skeleton of
   every nonempty convex polytope.
4. **Concrete witnesses on `Fin 2 → ℝ`**: positive connectedness and strict edge-descent witnesses
   on the unit square `[-1, 1]²`, and a negative witness showing an optimal vertex admits no
   strictly improving adjacent vertex.

## Main declarations

- `Convex.IsAdjacentVertex`, `Convex.isAdjacentVertex_def`, `Convex.isAdjacentVertex_iff`,
  `Convex.IsAdjacentVertex.symm`, `Convex.isAdjacentVertex_iff_exists_isEdge`,
  `Convex.isEdge_iff_exists_segment`, `Convex.IsAdjacentVertex.image_affineEquiv`.
- `Convex.polytopeSkeleton`, `Convex.polytopeSkeleton_def`, `Convex.polytopeSkeleton_adj`.
- `Convex.IsPolytope.exists_finset_sum_isAdjacentVertex`,
  `Convex.IsPolytope.sub_mem_hull_adjacentVertices`.
- `Convex.IsPolytope.exists_isAdjacentVertex_lt_linear`,
  `Convex.IsPolytope.exists_isAdjacentVertex_lt_affine`,
  `Convex.IsPolytope.reflTransGen_isAdjacentVertex`,
  `Convex.IsPolytope.polytopeSkeleton_connected`.
- `Convex.exists_isAdjacentVertex_lt_unitSquare_fin_two`,
  `Convex.not_exists_isAdjacentVertex_lt_min_unitSquare_fin_two`,
  `Convex.polytopeSkeleton_connected_unitSquare_fin_two`.

## References

* Fan Chung, Sawyer Jack Robertson, *Optimal Transport on Graphs and Stochastically Evolving
  Trees*, arXiv:2608.14839 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped BigOperators

namespace Convex

/-! ### 1. Vertex Adjacency and 1-Skeleton Graph -/

section AdjacencyDefs

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Two points `u, v` are **adjacent vertices** of a set `P` if both are extreme points of `P`,
`u ≠ v`, and the closed segment `segment ℝ u v` is an edge (`1`-face) of `P`. -/
def IsAdjacentVertex (P : Set E) (u v : E) : Prop :=
  u ∈ P.extremePoints ℝ ∧ v ∈ P.extremePoints ℝ ∧ u ≠ v ∧ IsEdge P (segment ℝ u v)

/-- Definitional unfolding of `Convex.IsAdjacentVertex`. -/
theorem isAdjacentVertex_def (P : Set E) (u v : E) :
    IsAdjacentVertex P u v =
      (u ∈ P.extremePoints ℝ ∧ v ∈ P.extremePoints ℝ ∧ u ≠ v ∧ IsEdge P (segment ℝ u v)) :=
  rfl

/-- Characterization of `Convex.IsAdjacentVertex`. -/
@[simp, grind =]
theorem isAdjacentVertex_iff {P : Set E} {u v : E} :
    IsAdjacentVertex P u v ↔
      u ∈ P.extremePoints ℝ ∧ v ∈ P.extremePoints ℝ ∧ u ≠ v ∧ IsEdge P (segment ℝ u v) :=
  Iff.rfl

/-- Vertex adjacency is symmetric. -/
theorem IsAdjacentVertex.symm {P : Set E} {u v : E} (h : IsAdjacentVertex P u v) :
    IsAdjacentVertex P v u :=
  ⟨h.2.1, h.1, h.2.2.1.symm, by rw [segment_symm]; exact h.2.2.2⟩

/-- The left endpoint of an adjacent vertex pair is an extreme point of `P`. -/
theorem IsAdjacentVertex.left_mem {P : Set E} {u v : E} (h : IsAdjacentVertex P u v) :
    u ∈ P.extremePoints ℝ :=
  h.1

/-- The right endpoint of an adjacent vertex pair is an extreme point of `P`. -/
theorem IsAdjacentVertex.right_mem {P : Set E} {u v : E} (h : IsAdjacentVertex P u v) :
    v ∈ P.extremePoints ℝ :=
  h.2.1

/-- Adjacent vertices are distinct. -/
theorem IsAdjacentVertex.ne {P : Set E} {u v : E} (h : IsAdjacentVertex P u v) : u ≠ v :=
  h.2.2.1

/-- The segment spanned by adjacent vertices is an edge (`1`-face) of `P`. -/
theorem IsAdjacentVertex.isEdge {P : Set E} {u v : E} (h : IsAdjacentVertex P u v) :
    IsEdge P (segment ℝ u v) :=
  h.2.2.2

/-- The **1-skeleton graph** of `P`: its vertices are `P.extremePoints ℝ`, and two vertices are
adjacent iff they satisfy `IsAdjacentVertex P`. -/
def polytopeSkeleton (P : Set E) : SimpleGraph (P.extremePoints ℝ) where
  Adj u v := IsAdjacentVertex P u.val v.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.ne rfl⟩

/-- Definitional unfolding of `Convex.polytopeSkeleton`. -/
theorem polytopeSkeleton_def (P : Set E) (u v : P.extremePoints ℝ) :
    (polytopeSkeleton P).Adj u v ↔ IsAdjacentVertex P u.val v.val :=
  Iff.rfl

/-- Characterization of adjacency in `Convex.polytopeSkeleton`. -/
@[simp, grind =]
theorem polytopeSkeleton_adj {P : Set E} {u v : P.extremePoints ℝ} :
    (polytopeSkeleton P).Adj u v ↔ IsAdjacentVertex P u.val v.val :=
  Iff.rfl

end AdjacencyDefs

section EdgeCharacterization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma exists_strongDual_apply_eq_one {e₀ : E} (he₀ : e₀ ≠ 0) :
    ∃ f : StrongDual ℝ E, f e₀ = 1 := by
  have hnot : e₀ ∉ (⊥ : Submodule ℝ E) := by simpa using he₀
  obtain ⟨f, hfe, _⟩ := Submodule.exists_le_ker_of_notMem hnot
  refine ⟨((f e₀)⁻¹ • f).toContinuousLinearMap, ?_⟩
  change (f e₀)⁻¹ * f e₀ = 1
  exact inv_mul_cancel₀ hfe

private lemma affineDim_one_subset_segment_of_exists_extrema {F : Set E} {S : Finset E}
    (hFdim : affineDim F = 1) (hSne : S.Nonempty) (hSF : (S : Set E) ⊆ F)
    (hFconv : F = convexHull ℝ (S : Set E)) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ F = segment ℝ u v := by
  classical
  have hfr1 : Module.finrank ℝ (vectorSpan ℝ F) = 1 := by simpa [affineDim_def] using hFdim
  obtain ⟨e₀, he₀_ne, hspan⟩ := finrank_eq_one_iff'.mp hfr1
  have he₀_E : (e₀ : E) ≠ 0 := fun h ↦ he₀_ne (Subtype.ext h)
  obtain ⟨f, hf1⟩ := exists_strongDual_apply_eq_one he₀_E
  obtain ⟨u, huS, hu_min⟩ := S.exists_min_image f hSne
  obtain ⟨v, hvS, hv_max⟩ := S.exists_max_image f hSne
  have huv_ne : u ≠ v := by
    intro heq
    have hconst : ∀ w ∈ S, f w = f u := fun w hw ↦
      le_antisymm (heq ▸ hv_max w hw) (hu_min w hw)
    have hdiff0 : ∀ w ∈ S, w = u := fun w hw ↦ by
      have hwsub : w - u ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ (hSF hw) (hSF huS)
      obtain ⟨c, hc⟩ := hspan ⟨w - u, hwsub⟩
      have hcval : c • (e₀ : E) = w - u := congrArg Subtype.val hc
      have hfw : f (w - u) = 0 := by rw [map_sub, hconst w hw, sub_self]
      have hc0 : c = 0 := by
        simpa [← hcval, map_smul, hf1] using hfw
      rw [hc0, zero_smul] at hcval
      exact sub_eq_zero.mp hcval.symm
    have hFsub : F.Subsingleton := by
      have hSsub : (S : Set E) ⊆ {u} := fun w hw ↦ mem_singleton_iff.mpr (hdiff0 w hw)
      have hconv_sub : F ⊆ {u} :=
        hFconv ▸ (convexHull_mono hSsub).trans (by rw [convexHull_singleton])
      exact Set.subsingleton_singleton.anti hconv_sub
    have hdim0 := affineDim_eq_zero_iff_subsingleton.mpr hFsub
    omega
  refine ⟨u, huS, v, hvS, huv_ne, Subset.antisymm ?_ ?_⟩
  · have hFsub_seg : F ⊆ segment ℝ u v := by
      rw [hFconv]
      refine convexHull_min (fun w hwS ↦ ?_) (convex_segment u v)
      have hw_sub : w - u ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ (hSF hwS) (hSF huS)
      have hv_sub : v - u ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ (hSF hvS) (hSF huS)
      obtain ⟨cw, hcw⟩ := hspan ⟨w - u, hw_sub⟩
      obtain ⟨cv, hcv⟩ := hspan ⟨v - u, hv_sub⟩
      have hcwE : cw • (e₀ : E) = w - u := congrArg Subtype.val hcw
      have hcvE : cv • (e₀ : E) = v - u := congrArg Subtype.val hcv
      have hfcw : f w - f u = cw := by
        have := congrArg f hcwE
        simpa [map_smul, map_sub, hf1] using this.symm
      have hfcv : f v - f u = cv := by
        have := congrArg f hcvE
        simpa [map_smul, map_sub, hf1] using this.symm
      have hcv_pos : 0 < cv := by
        by_contra hle; push Not at hle
        have hle' : cv = 0 := by
          have := hu_min v hvS; linarith
        rw [hle', zero_smul] at hcvE
        exact huv_ne (sub_eq_zero.mp hcvE.symm).symm
      have hcw_nn : 0 ≤ cw := by have := hu_min w hwS; linarith
      have hcw_le : cw ≤ cv := by have := hv_max w hwS; linarith
      let t : ℝ := cw / cv
      have ht0 : 0 ≤ t := div_nonneg hcw_nn hcv_pos.le
      have ht1 : t ≤ 1 := (div_le_one hcv_pos).mpr hcw_le
      refine ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, ?_⟩
      calc (1 - t) • u + t • v = u + t • (v - u) := by module
        _ = u + t • (cv • (e₀ : E)) := by rw [← hcvE]
        _ = u + (t * cv) • (e₀ : E) := by rw [smul_smul]
        _ = u + cw • (e₀ : E) := by dsimp [t]; rw [div_mul_cancel₀ _ hcv_pos.ne']
        _ = u + (w - u) := by rw [hcwE]
        _ = w := by abel
    exact hFsub_seg
  · rw [hFconv]
    exact (convex_convexHull ℝ (S : Set E)).segment_subset
      (subset_convexHull ℝ (S : Set E) huS) (subset_convexHull ℝ (S : Set E) hvS)

/-- Every edge (`1`-face) of a convex polytope `P` equals the closed segment between two adjacent
vertices of `P`. -/
theorem isEdge_iff_exists_segment {P F : Set E} (hP : IsPolytope P) :
    IsEdge P F ↔ ∃ u v : E, IsAdjacentVertex P u v ∧ F = segment ℝ u v := by
  classical
  refine ⟨fun hF ↦ ?_, fun ⟨_, _, huv, hFeq⟩ ↦ hFeq ▸ huv.isEdge⟩
  have hSfin : (P.extremePoints ℝ ∩ F).Finite := hP.extremePoints_finite.inter_of_left F
  let S : Finset E := hSfin.toFinset
  have hScoe : (S : Set E) = P.extremePoints ℝ ∩ F := hSfin.coe_toFinset
  have hFconv : F = convexHull ℝ (S : Set E) := by
    rw [hScoe]; exact hF.1.eq_convexHull_extremePoints hP
  have hSne : S.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    have hFe : F = ∅ := by rw [hFconv, hEmp, Finset.coe_empty, convexHull_empty]
    exact hF.2.1.ne_empty hFe
  obtain ⟨u, huS, v, hvS, huv_ne, hseg⟩ :=
    affineDim_one_subset_segment_of_exists_extrema hF.2.2 hSne
      (hScoe ▸ Set.inter_subset_right) hFconv
  have huext : u ∈ P.extremePoints ℝ := by
    have hu' : u ∈ (S : Set E) := Finset.mem_coe.mpr huS
    rw [hScoe] at hu'
    exact hu'.1
  have hvext : v ∈ P.extremePoints ℝ := by
    have hv' : v ∈ (S : Set E) := Finset.mem_coe.mpr hvS
    rw [hScoe] at hv'
    exact hv'.1
  exact ⟨u, v, ⟨huext, hvext, huv_ne, hseg ▸ hF⟩, hseg⟩

omit [FiniteDimensional ℝ E] in
private lemma eq_endpoints_of_mem_segment_extremePoint {P : Set E} {u w v : E}
    (hu : u ∈ P.extremePoints ℝ) (hw : w ∈ P.extremePoints ℝ) (huw_ne : u ≠ w)
    (hv : v ∈ P.extremePoints ℝ) (hv_seg : v ∈ segment ℝ u w) :
    v = u ∨ v = w := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hvu, hvw⟩
  obtain ⟨a, b, ha, hb, hab, hmix⟩ := hv_seg
  have ha0 : a ≠ 0 := fun h0 ↦ hvw (by
    rw [h0, zero_smul, zero_add] at hmix
    have hb1 : b = 1 := by linarith
    rw [hb1, one_smul] at hmix
    exact hmix.symm)
  have hb0 : b ≠ 0 := fun h0 ↦ hvu (by
    rw [h0, zero_smul, add_zero] at hmix
    have ha1 : a = 1 := by linarith
    rw [ha1, one_smul] at hmix
    exact hmix.symm)
  have hopen : v ∈ openSegment ℝ u w :=
    ⟨a, b, lt_of_le_of_ne ha ha0.symm, lt_of_le_of_ne hb hb0.symm, hab, hmix⟩
  have hpair :=
    (mem_extremePoints.mp hv).2 u (extremePoints_subset hu) w (extremePoints_subset hw) hopen
  exact huw_ne (hpair.1.trans hpair.2.symm)

/-- If `F` is an edge of a polytope `P` containing an extreme point `v ∈ P.extremePoints ℝ`,
then `F = segment ℝ v w` for some vertex `w` adjacent to `v`. -/
theorem exists_isAdjacentVertex_eq_segment_of_isEdge {P F : Set E} (hP : IsPolytope P)
    (hF : IsEdge P F) {v : E} (hv : v ∈ P.extremePoints ℝ) (hvF : v ∈ F) :
    ∃ w : E, IsAdjacentVertex P v w ∧ F = segment ℝ v w := by
  obtain ⟨u, w, huw, rfl⟩ := (isEdge_iff_exists_segment hP).mp hF
  rcases eq_endpoints_of_mem_segment_extremePoint huw.1 huw.2.1 huw.ne hv hvF with rfl | rfl
  · exact ⟨w, huw, rfl⟩
  · exact ⟨u, huw.symm, segment_symm ℝ u v⟩

/-- Two extreme points `u ≠ v` of a convex polytope `P` are adjacent iff they both lie in a common
edge (`1`-face) of `P`. -/
theorem isAdjacentVertex_iff_exists_isEdge {P : Set E} (hP : IsPolytope P) {u v : E} :
    IsAdjacentVertex P u v ↔
      u ∈ P.extremePoints ℝ ∧ v ∈ P.extremePoints ℝ ∧ u ≠ v ∧
        ∃ F : Set E, IsEdge P F ∧ u ∈ F ∧ v ∈ F := by
  constructor
  · intro huv
    exact ⟨huv.1, huv.2.1, huv.2.2.1, segment ℝ u v, huv.2.2.2,
      left_mem_segment ℝ u v, right_mem_segment ℝ u v⟩
  · rintro ⟨hu, hv, huv_ne, F, hF, huF, hvF⟩
    obtain ⟨w, huw, rfl⟩ := exists_isAdjacentVertex_eq_segment_of_isEdge hP hF hu huF
    rcases eq_endpoints_of_mem_segment_extremePoint huw.1 huw.2.1 huw.ne hv hvF with rfl | rfl
    · exact absurd rfl huv_ne
    · exact huw

omit [FiniteDimensional ℝ E] in
private lemma affineEquiv_image_extremePoints {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    (f : E ≃ᵃ[ℝ] E') (s : Set E) :
    f '' s.extremePoints ℝ = (f '' s).extremePoints ℝ := by
  ext y
  obtain ⟨x, rfl⟩ := f.surjective y
  have hseg : ∀ a b : E, f '' openSegment ℝ a b = openSegment ℝ (f a) (f b) :=
    image_openSegment ℝ f.toAffineMap
  simp only [mem_extremePoints_iff_left, f.injective.mem_set_image]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun y₁ hy₁ y₂ hy₂ hy_seg ↦ ?_⟩
    rcases hy₁ with ⟨x₁, hx₁, rfl⟩
    rcases hy₂ with ⟨x₂, hx₂, rfl⟩
    rw [← hseg x₁ x₂] at hy_seg
    rcases hy_seg with ⟨z, hz, hfz⟩
    exact congrArg f (h x₁ hx₁ x₂ hx₂ (f.injective hfz ▸ hz))
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun x₁ hx₁ x₂ hx₂ hx_seg ↦ ?_⟩
    have hfx_seg : f x ∈ openSegment ℝ (f x₁) (f x₂) := by
      rw [← hseg x₁ x₂]
      exact ⟨x, hx_seg, rfl⟩
    exact f.injective (h (f x₁) ⟨x₁, hx₁, rfl⟩ (f x₂) ⟨x₂, hx₂, rfl⟩ hfx_seg)

/-- Affine equivalences preserve vertex adjacency of convex polytopes. -/
theorem IsAdjacentVertex.image_affineEquiv {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {P : Set E} {u v : E}
    (h : IsAdjacentVertex P u v) (e : E ≃ᵃ[ℝ] E') :
    IsAdjacentVertex (e '' P) (e u) (e v) := by
  have hu : e u ∈ (e '' P).extremePoints ℝ := by
    rw [← affineEquiv_image_extremePoints e P]
    exact Set.mem_image_of_mem e h.1
  have hv : e v ∈ (e '' P).extremePoints ℝ := by
    rw [← affineEquiv_image_extremePoints e P]
    exact Set.mem_image_of_mem e h.2.1
  refine ⟨hu, hv, fun heq ↦ h.ne (e.injective heq), ?_⟩
  have hseg : e '' segment ℝ u v = segment ℝ (e u) (e v) := image_segment ℝ e.toAffineMap u v
  rw [← hseg]
  exact h.isEdge.image_affineEquiv e

end EdgeCharacterization

/-! ### 2. Vertex Edge-Cone Generation, Edge Descent, and 1-Skeleton Connectedness -/

section ConeGenerationAndConnectedness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma exists_pos_smul_isAdjacentVertex_of_mem_vertexFigure_extremePoints
    {P : Set E} (hP : IsPolytope P) {v : E} (hv : v ∈ P.extremePoints ℝ)
    {f : StrongDual ℝ E} {c : ℝ}
    (hfv : c < f v) (hfw : ∀ w ∈ P.extremePoints ℝ, w ≠ v → f w < c)
    {q : E} (hq : q ∈ (vertexFigure P f c).extremePoints ℝ) :
    ∃ (w : E) (τ : ℝ), IsAdjacentVertex P v w ∧ 0 < τ ∧ q - v = τ • (w - v) := by
  have hQ'poly : IsPolytope (vertexFigure P f c) := isPolytope_vertexFigure hP f c
  have hq0 : IsKFace (vertexFigure P f c) 0 {q} :=
    isKFace_iff.mpr ⟨(hQ'poly.isFace_iff_isExtreme (convex_singleton q)).mpr
      (isExtreme_singleton.mpr hq), singleton_nonempty q, affineDim_singleton q⟩
  obtain ⟨F, ⟨hF_edge, hvF⟩, hVF_eq⟩ :=
    (vertexFigure_isKFace_bijOn hP hv hfv hfw (k := 1) le_rfl).surjOn hq0
  obtain ⟨w, hvw, rfl⟩ := exists_isAdjacentVertex_eq_segment_of_isEdge hP hF_edge hv hvF
  have hq_mem : q ∈ vertexFigure (segment ℝ v w) f c := by
    have hq_sing : q ∈ ({q} : Set E) := mem_singleton q
    rwa [← hVF_eq] at hq_sing
  rcases hq_mem with ⟨⟨a, b, ha, hb, hab, hmix⟩, hfq⟩
  have hfq_eq : f q = c := hfq
  have hq_ne_v : q ≠ v := fun hqv ↦ by rw [hqv] at hfq_eq; linarith
  have hb_pos : 0 < b := by
    refine lt_of_le_of_ne hb fun hb0 ↦ hq_ne_v ?_
    rw [← hb0, zero_smul, add_zero] at hmix
    have ha1 : a = 1 := by linarith
    rw [ha1, one_smul] at hmix
    exact hmix.symm
  refine ⟨w, b, hvw, hb_pos, ?_⟩
  rw [← hmix]
  calc a • v + b • w - v = (a + b - 1) • v + b • (w - v) := by module
    _ = b • (w - v) := by rw [hab, sub_self, zero_smul, zero_add]

private lemma exists_finset_sum_isAdjacentVertex_of_lt {P : Set E} (hP : IsPolytope P)
    {v : E} (hv : v ∈ P.extremePoints ℝ) {f : StrongDual ℝ E} {c : ℝ}
    (hfv : c < f v) (hfw : ∀ w ∈ P.extremePoints ℝ, w ≠ v → f w < c)
    {p₀ : E} (hp₀ : p₀ ∈ P) (hfp₀ : f p₀ < c) :
    ∃ (S : Finset E) (α : E → ℝ),
      (∀ w ∈ S, IsAdjacentVertex P v w) ∧ (∀ w ∈ S, 0 ≤ α w) ∧
      p₀ - v = ∑ w ∈ S, α w • (w - v) := by
  classical
  have hden : 0 < f v - f p₀ := by linarith
  let t₀ : ℝ := (c - f p₀) / (f v - f p₀)
  have ht₀_pos : 0 < t₀ := div_pos (by linarith) hden
  have ht₀_lt1 : t₀ < 1 := (div_lt_one hden).mpr (by linarith)
  have h1mt₀_pos : 0 < 1 - t₀ := sub_pos.mpr ht₀_lt1
  let z : E := (1 - t₀) • p₀ + t₀ • v
  have hzP : z ∈ P :=
    hP.convex hp₀ (extremePoints_subset hv) h1mt₀_pos.le ht₀_pos.le (sub_add_cancel 1 t₀)
  have hfz : f z = c := by
    simp only [z, map_add, map_smul, smul_eq_mul, t₀]
    field_simp [hden.ne']
    ring
  have hzVF : z ∈ vertexFigure P f c := ⟨hzP, hfz⟩
  have hQ'poly : IsPolytope (vertexFigure P f c) := isPolytope_vertexFigure hP f c
  rw [hQ'poly.convexHull_extremePoints, _root_.convexHull_eq] at hzVF
  obtain ⟨ι, T, μ, q, hμ_nn, hμ_sum, hq_ext, hz_eq⟩ := hzVF
  have hcenter : T.centerMass μ q = ∑ i ∈ T, μ i • q i := by
    rw [Finset.centerMass_eq_of_sum_1 T q hμ_sum]
  rw [hcenter] at hz_eq
  choose w τ hw_adj hτ_pos hq_sub using fun (i : T) ↦
    exists_pos_smul_isAdjacentVertex_of_mem_vertexFigure_extremePoints hP hv hfv hfw
      (hq_ext i.val i.property)
  have hz_sub : z - v = ∑ i : T, (μ i.val * τ i) • (w i - v) := by
    calc z - v = (∑ i ∈ T, μ i • q i) - (∑ i ∈ T, μ i) • v := by rw [hz_eq, hμ_sum, one_smul]
      _ = ∑ i ∈ T, μ i • (q i - v) := by
        rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_sub]
      _ = ∑ i : T, μ i.val • (q i.val - v) := (Finset.sum_coe_sort T (fun i ↦ μ i • (q i - v))).symm
      _ = ∑ i : T, (μ i.val * τ i) • (w i - v) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hq_sub i, smul_smul]
  have hp₀_sub : p₀ - v = (1 - t₀)⁻¹ • (z - v) := by
    have hzv : z - v = (1 - t₀) • (p₀ - v) := by
      calc z - v = (1 - t₀) • p₀ + t₀ • v - v := rfl
        _ = (1 - t₀) • p₀ + (t₀ - 1) • v := by module
        _ = (1 - t₀) • (p₀ - v) := by module
    rw [hzv, smul_smul, inv_mul_cancel₀ h1mt₀_pos.ne', one_smul]
  let S : Finset E := Finset.univ.image w
  let α : E → ℝ := fun u ↦
    ∑ i ∈ (Finset.univ : Finset T).filter (fun j ↦ w j = u), (1 - t₀)⁻¹ * (μ i.val * τ i)
  refine ⟨S, α, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact hw_adj i
  · intro u _
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (inv_nonneg.mpr h1mt₀_pos.le) (mul_nonneg (hμ_nn i.val i.property) (hτ_pos i).le)
  · rw [hp₀_sub, hz_sub, Finset.smul_sum]
    have hterm : ∑ i : T, (1 - t₀)⁻¹ • ((μ i.val * τ i) • (w i - v)) =
        ∑ i : T, ((1 - t₀)⁻¹ * (μ i.val * τ i)) • (w i - v) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]
    rw [hterm, ← Finset.sum_fiberwise_of_maps_to (t := S) (g := w)
      (fun i _ ↦ Finset.mem_image_of_mem w (Finset.mem_univ i))]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.mp hi).2]

/-- **Vertex feasible-cone edge generation**: at any extreme point `v` of a finite-dimensional
convex polytope `P`, every vector `y - v` with `y ∈ P` is a nonnegative linear combination of
incident edge directions `w - v` (`IsAdjacentVertex P v w`). -/
theorem IsPolytope.exists_finset_sum_isAdjacentVertex {P : Set E} (hP : IsPolytope P)
    {v : E} (hv : v ∈ P.extremePoints ℝ) {y : E} (hy : y ∈ P) :
    ∃ (S : Finset E) (α : E → ℝ),
      (∀ w ∈ S, IsAdjacentVertex P v w) ∧ (∀ w ∈ S, 0 ≤ α w) ∧
      y - v = ∑ w ∈ S, α w • (w - v) := by
  classical
  by_cases hyv : y = v
  · exact ⟨∅, fun _ ↦ 0, fun _ h ↦ False.elim (Finset.notMem_empty _ h),
      fun _ _ ↦ le_rfl, by simp [hyv]⟩
  have hdim : 1 ≤ affineDim P := by
    by_contra hlt
    have h0 : affineDim P = 0 := by omega
    exact hyv (affineDim_eq_zero_iff_subsingleton.mp h0 hy (extremePoints_subset hv))
  obtain ⟨f, c, hfv, hfw⟩ := exists_separating_functional_vertex hP hdim hv
  have hy_conv : y ∈ convexHull ℝ (P.extremePoints ℝ) := by rwa [← hP.convexHull_extremePoints]
  rw [_root_.convexHull_eq] at hy_conv
  obtain ⟨ι, T, μ, s, hμ_nn, hμ_sum, hs_ext, hy_eq⟩ := hy_conv
  rw [Finset.centerMass_eq_of_sum_1 T s hμ_sum] at hy_eq
  let T' : Finset ι := T.filter (fun i ↦ s i ≠ v)
  let M : ℝ := ∑ i ∈ T', μ i
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun i hi ↦ hμ_nn i (Finset.mem_filter.mp hi).1
  have hM_pos : 0 < M := by
    refine lt_of_le_of_ne hM_nn fun hM0 ↦ hyv ?_
    have hμ_zero : ∀ i ∈ T', μ i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ hμ_nn i (Finset.mem_filter.mp hi).1).mp hM0.symm
    have hy_v : y = (∑ i ∈ T, μ i) • v := by
      rw [← hy_eq, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      by_cases his : s i = v
      · rw [his]
      · have hμ0 := hμ_zero i (Finset.mem_filter.mpr ⟨hi, his⟩)
        rw [hμ0, zero_smul, zero_smul]
    rwa [hμ_sum, one_smul] at hy_v
  let p₀ : E := ∑ i ∈ T', (μ i / M) • s i
  have hp₀_sum : ∑ i ∈ T', μ i / M = 1 := by
    rw [← Finset.sum_div]
    exact div_self hM_pos.ne'
  have hp₀P : p₀ ∈ P := hP.convex.sum_mem
    (fun i hi ↦ div_nonneg (hμ_nn i (Finset.mem_filter.mp hi).1) hM_pos.le)
    hp₀_sum fun i hi ↦ extremePoints_subset (hs_ext i (Finset.mem_filter.mp hi).1)
  have hp₀_lt : f p₀ < c := by
    have hsum_lt : ∑ i ∈ T', (μ i / M) * f (s i) < ∑ i ∈ T', (μ i / M) * c := by
      have hex_pos : ∃ i₀ ∈ T', 0 < μ i₀ / M := by
        by_contra hall
        push Not at hall
        have hzero : ∑ i ∈ T', μ i / M = 0 := Finset.sum_eq_zero fun i hi ↦
          le_antisymm (hall i hi) (div_nonneg (hμ_nn i (Finset.mem_filter.mp hi).1) hM_pos.le)
        linarith [hp₀_sum]
      obtain ⟨i₀, hi₀, hi₀_pos⟩ := hex_pos
      exact Finset.sum_lt_sum
        (fun i hi ↦ mul_le_mul_of_nonneg_left
          (hfw (s i) (hs_ext i (Finset.mem_filter.mp hi).1) (Finset.mem_filter.mp hi).2).le
          (div_nonneg (hμ_nn i (Finset.mem_filter.mp hi).1) hM_pos.le))
        ⟨i₀, hi₀, mul_lt_mul_of_pos_left
          (hfw (s i₀) (hs_ext i₀ (Finset.mem_filter.mp hi₀).1) (Finset.mem_filter.mp hi₀).2)
          hi₀_pos⟩
    have hfp₀_eq : f p₀ = ∑ i ∈ T', (μ i / M) * f (s i) := by
      simp [p₀, map_sum, map_smul, smul_eq_mul]
    rw [hfp₀_eq]
    refine hsum_lt.trans_eq ?_
    rw [← Finset.sum_mul, hp₀_sum, one_mul]
  obtain ⟨S, α, hS_adj, hα_nn, hp₀_eq⟩ :=
    exists_finset_sum_isAdjacentVertex_of_lt hP hv hfv hfw hp₀P hp₀_lt
  have hy_sub : y - v = M • (p₀ - v) := by
    calc y - v = (∑ i ∈ T, μ i • s i) - (∑ i ∈ T, μ i) • v := by rw [hy_eq, hμ_sum, one_smul]
      _ = ∑ i ∈ T, μ i • (s i - v) := by
        rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_sub]
      _ = ∑ i ∈ T', μ i • (s i - v) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ T) fun i hi hn ↦ ?_
        have his : s i = v := by
          by_contra hne; exact hn (Finset.mem_filter.mpr ⟨hi, hne⟩)
        rw [his, sub_self, smul_zero]
      _ = M • (p₀ - v) := by
        dsimp only [p₀]
        have hMv : M • v = ∑ i ∈ T', μ i • v := by
          calc M • v = (M * 1) • v := by rw [mul_one]
            _ = (M * ∑ i ∈ T', μ i / M) • v := by rw [hp₀_sum]
            _ = (∑ i ∈ T', M * (μ i / M)) • v := by rw [Finset.mul_sum]
            _ = (∑ i ∈ T', μ i) • v := by
              congr 1
              exact Finset.sum_congr rfl fun i _ ↦ mul_div_cancel₀ _ hM_pos.ne'
            _ = ∑ i ∈ T', μ i • v := Finset.sum_smul
        rw [smul_sub, Finset.smul_sum, hMv, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul, mul_div_cancel₀ _ hM_pos.ne', smul_sub]
  refine ⟨S, fun w ↦ M * α w, hS_adj, fun w hw ↦ mul_nonneg hM_pos.le (hα_nn w hw), ?_⟩
  rw [hy_sub, hp₀_eq, Finset.smul_sum]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [smul_smul]

/-- Every feasible difference `y - v` (`y ∈ P`) at an extreme point `v` of a convex polytope `P`
lies in the pointed conic hull of the adjacent-edge directions
`{w - v | IsAdjacentVertex P v w}`. -/
theorem IsPolytope.sub_mem_hull_adjacentVertices {P : Set E} (hP : IsPolytope P)
    {v : E} (hv : v ∈ P.extremePoints ℝ) {y : E} (hy : y ∈ P) :
    y - v ∈ PointedCone.hull ℝ {d : E | ∃ w : E, IsAdjacentVertex P v w ∧ d = w - v} := by
  obtain ⟨S, α, hS_adj, hα_nn, hsum⟩ := hP.exists_finset_sum_isAdjacentVertex hv hy
  rw [hsum]
  exact Submodule.sum_mem _ fun w hw ↦ PointedCone.smul_mem _ (hα_nn w hw)
    (PointedCone.subset_hull ⟨w, hS_adj w hw, rfl⟩)

/-- **Linear edge-descent lemma**: if `v` is an extreme point of a convex polytope `P` and some
point `y ∈ P` attains a strictly smaller value under a linear functional `φ : E →ₗ[ℝ] ℝ`, then
some vertex `w` adjacent to `v` satisfies `φ w < φ v`. -/
theorem IsPolytope.exists_isAdjacentVertex_lt_linear {P : Set E} (hP : IsPolytope P)
    {v : E} (hv : v ∈ P.extremePoints ℝ) {y : E} (hy : y ∈ P) (φ : E →ₗ[ℝ] ℝ)
    (hlt : φ y < φ v) :
    ∃ w : E, IsAdjacentVertex P v w ∧ φ w < φ v := by
  obtain ⟨S, α, hS_adj, hα_nn, hsum⟩ := hP.exists_finset_sum_isAdjacentVertex hv hy
  have hsub_lt : ∑ w ∈ S, α w * (φ w - φ v) < 0 := by
    have h1 : φ (y - v) = ∑ w ∈ S, α w * (φ w - φ v) := by
      rw [hsum, map_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [map_smul, map_sub, smul_eq_mul]
    rw [← h1, map_sub]
    linarith
  by_contra hnot
  push Not at hnot
  have hnonneg : 0 ≤ ∑ w ∈ S, α w * (φ w - φ v) := Finset.sum_nonneg fun w hw ↦
    mul_nonneg (hα_nn w hw) (sub_nonneg.mpr (hnot w (hS_adj w hw)))
  linarith

/-- **Affine edge-descent lemma**: if `v` is an extreme point of a convex polytope `P` and some
point `y ∈ P` attains a strictly smaller value under an affine functional `φ : E →ᴬ[ℝ] ℝ`, then
some vertex `w` adjacent to `v` satisfies `φ w < φ v`. -/
theorem IsPolytope.exists_isAdjacentVertex_lt_affine {P : Set E} (hP : IsPolytope P)
    {v : E} (hv : v ∈ P.extremePoints ℝ) {y : E} (hy : y ∈ P) (φ : E →ᴬ[ℝ] ℝ)
    (hlt : φ y < φ v) :
    ∃ w : E, IsAdjacentVertex P v w ∧ φ w < φ v := by
  have hlin : φ.linear y < φ.linear v := by
    have hy0 := φ.linear_apply_vsub y v
    change φ.linear (y - v) = φ y - φ v at hy0
    rw [map_sub] at hy0
    linarith
  obtain ⟨w, hvw, hlt_lin⟩ := hP.exists_isAdjacentVertex_lt_linear hv hy φ.linear hlin
  refine ⟨w, hvw, ?_⟩
  have hw0 := φ.linear_apply_vsub w v
  change φ.linear (w - v) = φ w - φ v at hw0
  rw [map_sub] at hw0
  linarith

/-- Any two extreme points of a convex polytope `P` are connected by a finite chain of
`IsAdjacentVertex P` steps. -/
theorem IsPolytope.reflTransGen_isAdjacentVertex {P : Set E} (hP : IsPolytope P)
    {u v : E} (hu : u ∈ P.extremePoints ℝ) (hv : v ∈ P.extremePoints ℝ) :
    Relation.ReflTransGen (IsAdjacentVertex P) v u := by
  classical
  have hu_face : IsFace P {u} :=
    (hP.isFace_iff_isExtreme (convex_singleton u)).mpr (isExtreme_singleton.mpr hu)
  obtain ⟨f, hfu⟩ := hu_face (singleton_nonempty u)
  let g : StrongDual ℝ E := -f
  have hgu_min : ∀ x ∈ P, x ≠ u → g u < g x := fun x hxP hxu ↦ by
    have hfx_le : f x ≤ f u := (hfu ▸ mem_singleton u).2 x hxP
    have hne : f x ≠ f u := fun heq ↦ hxu <| by
      have hx_mem : x ∈ ({u} : Set E) :=
        hfu.symm ▸ ⟨hxP, fun z hz ↦ heq ▸ (hfu ▸ mem_singleton u).2 z hz⟩
      exact mem_singleton_iff.mp hx_mem
    have : f x < f u := lt_of_le_of_ne hfx_le hne
    change -f u < -f x
    linarith
  let C : Finset E := hP.extremePoints_finite.toFinset.filter
    fun w ↦ Relation.ReflTransGen (IsAdjacentVertex P) v w
  have hvC : v ∈ C := Finset.mem_filter.mpr
    ⟨hP.extremePoints_finite.mem_toFinset.mpr hv, .refl⟩
  obtain ⟨w₀, hw₀C, hw₀_min⟩ := C.exists_min_image g ⟨v, hvC⟩
  have hw₀_ext : w₀ ∈ P.extremePoints ℝ :=
    hP.extremePoints_finite.mem_toFinset.mp (Finset.mem_filter.mp hw₀C).1
  have hw₀_reach : Relation.ReflTransGen (IsAdjacentVertex P) v w₀ :=
    (Finset.mem_filter.mp hw₀C).2
  by_cases hw₀u : w₀ = u
  · exact hw₀u ▸ hw₀_reach
  · obtain ⟨w₁, hw₀w₁, hgw₁⟩ := hP.exists_isAdjacentVertex_lt_linear hw₀_ext
      (extremePoints_subset hu) g.toLinearMap (hgu_min w₀ (extremePoints_subset hw₀_ext) hw₀u)
    have hw₁C : w₁ ∈ C := Finset.mem_filter.mpr
      ⟨hP.extremePoints_finite.mem_toFinset.mpr hw₀w₁.right_mem,
       hw₀_reach.tail hw₀w₁⟩
    exact False.elim ((hw₀_min w₁ hw₁C).not_gt hgw₁)

/-- **1-skeleton connectedness (Balinski's theorem for $k = 1$)**: the $1$-skeleton graph
`polytopeSkeleton P` of any nonempty convex polytope `P` is connected. -/
theorem IsPolytope.polytopeSkeleton_connected {P : Set E} (hP : IsPolytope P) (hPne : P.Nonempty) :
    (polytopeSkeleton P).Connected := by
  have hex_ne : (P.extremePoints ℝ).Nonempty := by
    by_contra hEmp
    rw [Set.not_nonempty_iff_eq_empty] at hEmp
    have hPe : P = ∅ := by rw [hP.convexHull_extremePoints, hEmp, convexHull_empty]
    exact hPne.ne_empty hPe
  have : Nonempty (P.extremePoints ℝ) := ⟨⟨hex_ne.some, hex_ne.some_mem⟩⟩
  refine ⟨fun ⟨v, hv⟩ ⟨u, hu⟩ ↦ ?_⟩
  have hreach := hP.reflTransGen_isAdjacentVertex hu hv
  have hlift : ∀ {a b : E} (ha : a ∈ P.extremePoints ℝ) (hb : b ∈ P.extremePoints ℝ),
      Relation.ReflTransGen (IsAdjacentVertex P) a b →
      (polytopeSkeleton P).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b ha hb hr
    revert ha hb
    induction hr with
    | refl => intro ha hb; exact SimpleGraph.Reachable.refl _
    | @tail x y hax hxy ih =>
      intro ha hy
      exact (ih ha hxy.left_mem).trans (SimpleGraph.Adj.reachable hxy)
  exact hlift hv hu hreach

end ConeGenerationAndConnectedness

/-! ### 3. Concrete Positive and Sharpness Witnesses on `Fin 2 → ℝ` -/

section Witnesses

private lemma isPolytope_unitSquareFinTwo :
    IsPolytope (Metric.closedBall (0 : Fin 2 → ℝ) 1) := by
  let e₀ : StrongDual ℝ (Fin 2 → ℝ) := ContinuousLinearMap.proj 0
  let e₁ : StrongDual ℝ (Fin 2 → ℝ) := ContinuousLinearMap.proj 1
  have hcp : IsCompactPolyhedron (Metric.closedBall (0 : Fin 2 → ℝ) 1) := by
    refine isCompactPolyhedron_iff_exists_halfspace.mpr
      ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, isCompact_closedBall 0 1,
       4, ![e₀, -e₀, e₁, -e₁], fun _ ↦ 1, ?_⟩
    ext x
    simp only [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one,
      Real.norm_eq_abs, abs_le, Fin.forall_fin_two, mem_iInter,
      ContinuousLinearMap.mem_supportingHalfspace_iff]
    refine ⟨fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ i ↦ by fin_cases i <;> simp [e₀, e₁] <;> linarith, fun h ↦ ?_⟩
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [e₀, e₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ContinuousLinearMap.proj_apply, neg_apply] at h0 h1 h2 h3
    exact ⟨⟨by linarith, h0⟩, ⟨by linarith, h2⟩⟩
  exact (isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hcp).2

private lemma corner_mem_extremePoints_unitSquare (s₀ s₁ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1)
    (hs₁ : s₁ = 1 ∨ s₁ = -1) :
    (![s₀, s₁] : Fin 2 → ℝ) ∈ (Metric.closedBall (0 : Fin 2 → ℝ) 1).extremePoints ℝ := by
  let P : Set (Fin 2 → ℝ) := Metric.closedBall 0 1
  have hvP : (![s₀, s₁] : Fin 2 → ℝ) ∈ P := by
    simp only [P, Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one,
      Real.norm_eq_abs, Fin.forall_fin_two]
    rcases hs₀ with rfl | rfl <;> rcases hs₁ with rfl | rfl <;> norm_num
  refine ⟨hvP, fun x hxP y hyP ⟨a, b, ha, hb, hab, hmix⟩ ↦ ?_⟩
  have hmem (z : Fin 2 → ℝ) (hz : z ∈ P) (i : Fin 2) : -1 ≤ z i ∧ z i ≤ 1 := by
    simp only [P, Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one,
      Real.norm_eq_abs, abs_le] at hz
    exact hz i
  have hx0 := hmem x hxP 0; have hx1 := hmem x hxP 1
  have hy0 := hmem y hyP 0; have hy1 := hmem y hyP 1
  have hm0 : a * x 0 + b * y 0 = s₀ := by simpa using congrFun hmix 0
  have hm1 : a * x 1 + b * y 1 = s₁ := by simpa using congrFun hmix 1
  have heq_coord (c : ℝ) (hc : c = 1 ∨ c = -1) {u v : ℝ} (hu : -1 ≤ u ∧ u ≤ 1)
      (hv' : -1 ≤ v ∧ v ≤ 1) (hm : a * u + b * v = c) : u = c ∧ v = c := by
    rcases hc with rfl | rfl <;> constructor <;> nlinarith
  have hc0 := heq_coord s₀ hs₀ hx0 hy0 hm0
  have hc1 := heq_coord s₁ hs₁ hx1 hy1 hm1
  exact by ext i; fin_cases i <;> simp [hc0.1, hc1.1]

/-- Positive witness on `Fin 2 → ℝ`: the $1$-skeleton of `[-1, 1]²` is connected. -/
theorem polytopeSkeleton_connected_unitSquare_fin_two :
    (polytopeSkeleton (Metric.closedBall (0 : Fin 2 → ℝ) 1)).Connected :=
  isPolytope_unitSquareFinTwo.polytopeSkeleton_connected
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩

/-- Positive witness on `Fin 2 → ℝ`: from the non-optimal corner `(1, 1)` of `[-1, 1]²`,
edge descent along `x ↦ x 0 + x 1` finds a strictly smaller adjacent corner. -/
theorem exists_isAdjacentVertex_lt_unitSquare_fin_two :
    let P : Set (Fin 2 → ℝ) := Metric.closedBall 0 1
    let φ : StrongDual ℝ (Fin 2 → ℝ) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) +
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
    ∃ w : Fin 2 → ℝ, IsAdjacentVertex P ![1, 1] w ∧ φ w < φ ![1, 1] := by
  intro P φ
  refine isPolytope_unitSquareFinTwo.exists_isAdjacentVertex_lt_linear
    (corner_mem_extremePoints_unitSquare 1 1 (Or.inl rfl) (Or.inl rfl))
    (Metric.mem_closedBall_self zero_le_one) φ.toLinearMap ?_
  simp [φ]

/-- Negative sharpness witness on `Fin 2 → ℝ`: at the optimal corner `(-1, -1)` minimizing
`x ↦ x 0 + x 1` on `[-1, 1]²`, no adjacent vertex has strictly smaller value. -/
theorem not_exists_isAdjacentVertex_lt_min_unitSquare_fin_two :
    let P : Set (Fin 2 → ℝ) := Metric.closedBall 0 1
    let φ : StrongDual ℝ (Fin 2 → ℝ) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) +
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
    (-1 : Fin 2 → ℝ) ∈ P.extremePoints ℝ ∧
      ¬ ∃ w : Fin 2 → ℝ, IsAdjacentVertex P (-1) w ∧ φ w < φ (-1) := by
  intro P φ
  have hm1 : (-1 : Fin 2 → ℝ) = ![-1, -1] := by ext i; fin_cases i <;> simp
  have hex : (-1 : Fin 2 → ℝ) ∈ P.extremePoints ℝ := by
    rw [hm1]; exact corner_mem_extremePoints_unitSquare (-1) (-1) (Or.inr rfl) (Or.inr rfl)
  refine ⟨hex, ?_⟩
  rintro ⟨w, hw_adj, hw_lt⟩
  have hwP : w ∈ P := extremePoints_subset hw_adj.right_mem
  simp only [P, Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one,
    Real.norm_eq_abs, abs_le] at hwP
  have h0 := (hwP 0).1; have h1 := (hwP 1).1
  simp only [φ, add_apply, ContinuousLinearMap.proj_apply, Pi.neg_apply,
    Pi.one_apply] at hw_lt
  linarith

end Witnesses

end Convex

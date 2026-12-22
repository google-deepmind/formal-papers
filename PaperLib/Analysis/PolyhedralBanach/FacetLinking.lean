module

public import PaperLib.Analysis.PolyhedralBanach.FacePoly
public import PaperLib.Geometry.Convex.Homothetic

import PaperLib.Analysis.PolyhedralBanach.UnitBall
import PaperLib.Geometry.Convex.Polytope.NormalCone
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Iterated Subfacets, Vertex Barycenters, and Facet-Linking Divisions

Facet sets, iterated subfacets, vertex barycenters, pyramid and iterated-pyramid facet
classifications, simplex facet descriptions, proper polytope divisions, and the facet-linking
operator on convex polytopes in finite-dimensional real normed spaces, built on
`PaperLib.Analysis.PolyhedralBanach.{Polytope,FacePoly}`, `Convex.IsSimplex`, and
`TauCeti.Analysis.Convex.{Combination,Intrinsic}`.

## Main declarations

- `Convex.facets`, `Convex.facets_def`, `Convex.mem_facets_iff`, `Convex.IsPolytope.facets_finite`,
  `Convex.facets_image_affineEquiv`, `Convex.iteratedSubfacets`, `Convex.iteratedSubfacets_def`,
  `Convex.iteratedSubfacets_zero`, `Convex.iteratedSubfacets_one`, `Convex.iteratedSubfacets_succ`,
  `Convex.IsPolytope.{finite_iteratedSubfacets,mem_iteratedSubfacets_iff_isKFace}`,
  `Convex.IsPolytope.iteratedSubfacets_eq_empty_of_gt`.
- `Convex.vertexBarycenter`, `Convex.vertexBarycenter_{def,eq_centroid,eq_smul_sum}`,
  `Convex.IsPolytope.{vertexBarycenter_mem_intrinsicInterior,vertexBarycenter_mem_interior}`,
  `Convex.IsPolytope.vertexBarycenter_mem`.
- `Convex.facets_pyramid_of_one_le_affineDim`, `Convex.IsFacet.notMem_affineSpan_of_mem_interior`,
  `Convex.IsFacet.{affineDim_pyramid_of_mem_interior,nonempty_interior_pyramid_of_mem_interior}`,
  `Convex.facets_pyramid_of_isFacet_of_mem_interior`, `Convex.facets_pyramid_singleton`,
  `Convex.injective_and_notMem_affineSpan_of_affineDim_eq`,
  `Convex.facets_convexHull_range_union_of_affineDim_eq`,
  `Convex.ncard_facets_convexHull_range_union_le`, `Convex.facets_closedSimplex`,
  `Convex.IsSimplex.{facets_eq,ncard_facets}`.
- `Convex.IsProperPolytopeDivision`, `Convex.isProperPolytopeDivision_{def,iff,iff_affineDim}`,
  `Convex.facetLinking`, `Convex.facetLinking_def`, `Convex.mem_facetLinking_iff`,
  `Convex.IsPolytope.finite_facetLinking`, `Convex.ncard_facetLinking_le`,
  `Convex.IsSimplex.isSimplex_of_mem_facetLinking`,
  `Convex.IsPolytope.{isProperPolytopeDivision_facetLinking,ncard_facetLinking_eq}`,
  `Convex.IsProperPolytopeDivision.{refine,refine_vertexBarycenter}`, and `Fin 2 → ℝ` witnesses.

## References

* Evie Nielen, Oliver Tse, Karen Veroy, *Polytope Division Method: A Scalable Sampling Method
  for Problems with High-dimensional Parameters*, arXiv:2410.17938 (2024) (source licensed under
  CC BY 4.0).
-/

@[expose] public section
open Set Filter Topology
namespace Convex
open _root_.PaperLib.Convex

/-! ### 1. Facet sets and iterated subfacets -/
section IteratedSubfacetsBasic
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
/-- The **facet set** `{F | IsFacet P F}` of a subset `P`. -/
def facets (P : Set E) : Set (Set E) := {F | IsFacet P F}

theorem facets_def (P : Set E) : facets P = {F | IsFacet P F} := rfl

@[simp, grind =] theorem mem_facets_iff {P F : Set E} : F ∈ facets P ↔ IsFacet P F := Iff.rfl

@[simp] theorem facets_empty : facets (∅ : Set E) = ∅ := by
  ext F; simp only [mem_facets_iff, isFacet_iff, mem_empty_iff_false, iff_false, not_and]
  intro hF ⟨x, hx⟩ _ _; exact hF.subset hx

@[simp] theorem facets_singleton (x : E) : facets ({x} : Set E) = ∅ := by
  ext F; simp only [mem_facets_iff, isFacet_iff, affineDim_singleton, mem_empty_iff_false,
    iff_false, not_and]; intro _ _ _ hdim; omega

/-- **Iterated subfacets** of depth `k` of a subset `P`: `iteratedSubfacets 0 P = {P}` and
`iteratedSubfacets (k + 1) P = ⋃ F ∈ iteratedSubfacets k P, facets F`. -/
def iteratedSubfacets : ℕ → Set E → Set (Set E)
  | 0, P => {P}
  | k + 1, P => ⋃ F ∈ iteratedSubfacets k P, facets F

theorem iteratedSubfacets_def (k : ℕ) (P : Set E) :
    iteratedSubfacets k P = match k with
      | 0 => {P}
      | m + 1 => ⋃ F ∈ iteratedSubfacets m P, facets F := by cases k <;> rfl

@[simp] theorem iteratedSubfacets_zero (P : Set E) : iteratedSubfacets 0 P = {P} := rfl

theorem iteratedSubfacets_succ (k : ℕ) (P : Set E) :
    iteratedSubfacets (k + 1) P = ⋃ F ∈ iteratedSubfacets k P, facets F := rfl

@[simp] theorem iteratedSubfacets_one (P : Set E) : iteratedSubfacets 1 P = facets P := by
  simp [iteratedSubfacets_succ]

@[grind =] theorem mem_iteratedSubfacets_zero_iff {P F : Set E} :
    F ∈ iteratedSubfacets 0 P ↔ F = P := Set.mem_singleton_iff

theorem mem_iteratedSubfacets_succ_iff {k : ℕ} {P G : Set E} :
    G ∈ iteratedSubfacets (k + 1) P ↔ ∃ F ∈ iteratedSubfacets k P, IsFacet F G := by
  simp only [iteratedSubfacets_succ, Set.mem_iUnion, mem_facets_iff, exists_prop]

/-- Every iterated subfacet of a convex polytope is again a convex polytope. -/
theorem IsPolytope.of_mem_iteratedSubfacets {P F : Set E} {k : ℕ}
    (hP : IsPolytope P) (hF : F ∈ iteratedSubfacets k P) : IsPolytope F := by
  induction k generalizing F with
  | zero => rwa [mem_iteratedSubfacets_zero_iff.mp hF]
  | succ _ ih =>
    obtain ⟨G, hG, hGF⟩ := mem_iteratedSubfacets_succ_iff.mp hF
    exact (ih hG).of_isFace (isFacet_iff.mp hGF).1
end IteratedSubfacetsBasic

section IteratedSubfacetsNormed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- A convex polytope has only finitely many facets (`(facets P).Finite`). -/
theorem IsPolytope.facets_finite {P : Set E} (hP : IsPolytope P) : (facets P).Finite :=
  hP.finite_facets

/-- For every `k : ℕ`, a convex polytope has only finitely many `k`-th iterated subfacets. -/
theorem IsPolytope.finite_iteratedSubfacets {P : Set E} (hP : IsPolytope P) (k : ℕ) :
    (iteratedSubfacets k P).Finite := by
  induction k with
  | zero => simp
  | succ _ ih =>
    rw [iteratedSubfacets_succ]
    exact ih.biUnion fun _ hG ↦ (hP.of_mem_iteratedSubfacets hG).facets_finite
variable [FiniteDimensional ℝ E]
/-- Affine equivalences commute with taking facet sets. -/
theorem facets_image_affineEquiv {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (e : E ≃ᵃ[ℝ] E') (P : Set E) : facets (e '' P) = (Set.image e) '' facets P := by
  ext G; simp only [mem_facets_iff, mem_image]
  refine ⟨fun hG ↦ ⟨e.symm '' G, ?_, by rw [← Set.image_comp]; simp⟩,
    fun ⟨F, hF, hFG⟩ ↦ hFG ▸ hF.image_affineEquiv e⟩
  have heq : e '' (e.symm '' G) = G := by rw [← Set.image_comp]; simp
  exact (isFacet_image_affineEquiv_iff e P (e.symm '' G)).mp (heq.symm ▸ hG)

private lemma mem_iteratedSubfacets_imp {P F : Set E} {k : ℕ}
    (hP : IsPolytope P) (hF : F ∈ iteratedSubfacets k P) :
    IsFace P F ∧ ((k = 0 ∧ F = P) ∨ (1 ≤ k ∧ F.Nonempty ∧ affineDim F + k = affineDim P)) := by
  induction k generalizing F with
  | zero =>
    obtain rfl := mem_iteratedSubfacets_zero_iff.mp hF; exact ⟨isFace_self F, Or.inl ⟨rfl, rfl⟩⟩
  | succ _ ih =>
    obtain ⟨G, hG, hGF⟩ := mem_iteratedSubfacets_succ_iff.mp hF
    obtain ⟨hPG, hG_cases⟩ := ih hG; obtain ⟨hGF_face, hFne, _, _⟩ := isFacet_iff.mp hGF
    refine ⟨hPG.trans hP hGF_face, Or.inr ⟨by omega, hFne, ?_⟩⟩
    rcases hG_cases with ⟨rfl, rfl⟩ | ⟨_, _, _⟩ <;> omega

/-- When `affineDim P < k`, the `k`-th iterated subfacet set of a polytope `P` is empty. -/
theorem IsPolytope.iteratedSubfacets_eq_empty_of_gt {P : Set E} {k : ℕ}
    (hP : IsPolytope P) (hk : affineDim P < k) : iteratedSubfacets k P = ∅ := by
  ext F; simp only [mem_empty_iff_false, iff_false]; intro hF
  rcases (mem_iteratedSubfacets_imp hP hF).2 with ⟨rfl, _⟩ | ⟨_, _, _⟩ <;> omega

/-- **Graded-face characterization of iterated subfacets**: for a nonempty convex polytope `P` and
`k ≤ affineDim P`, the `k`-th iterated subfacets of `P` are precisely the `(affineDim P - k)`-faces
of `P`. -/
theorem IsPolytope.mem_iteratedSubfacets_iff_isKFace {P F : Set E} {k : ℕ}
    (hP : IsPolytope P) (hPne : P.Nonempty) (hk : k ≤ affineDim P) :
    F ∈ iteratedSubfacets k P ↔ IsKFace P (affineDim P - k) F := by
  refine ⟨fun hF ↦ ?_, fun hF ↦ ?_⟩
  · obtain ⟨hPF, hcases⟩ := mem_iteratedSubfacets_imp hP hF
    rcases hcases with ⟨rfl, rfl⟩ | ⟨_, hFne, _⟩
    · exact isKFace_iff.mpr ⟨isFace_self F, hPne, by simp⟩
    · exact isKFace_iff.mpr ⟨hPF, hFne, by omega⟩
  · induction k generalizing F with
    | zero =>
      rw [Nat.sub_zero] at hF; obtain ⟨hPF, hFne, _⟩ := isKFace_iff.mp hF
      rw [mem_iteratedSubfacets_zero_iff]; by_contra hne
      have := affineDim_lt_of_isFace_ne hP.convex hPF hFne hne; omega
    | succ m ih =>
      obtain ⟨G, hFG, hG⟩ := exists_isKFace_succ_of_isKFace hP hF (by omega)
      rw [show affineDim P - (m + 1) + 1 = affineDim P - m by omega] at hG
      obtain ⟨hPF, hFne, hFdim⟩ := isKFace_iff.mp hF; obtain ⟨hPG, _, _⟩ := isKFace_iff.mp hG
      exact mem_iteratedSubfacets_succ_iff.mpr ⟨G, ih (by omega) hG,
        isFacet_iff.mpr ⟨isFace_iff.mpr ((isFace_iff.mp hPF).mono hPG.subset hFG), hFne,
          fun heq ↦ by rw [heq] at hFdim; omega, by omega⟩⟩
end IteratedSubfacetsNormed

/-! ### 2. Vertex barycenter of a polytope -/
section VertexBarycenterAlg
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- The **vertex barycenter** of a subset `P`: the centroid `V.centroid ℝ id` of its extreme-point
finset `V` when `(P.extremePoints ℝ).Finite`, and `0` otherwise. -/
noncomputable def vertexBarycenter (P : Set E) : E :=
  @dite _ ((P.extremePoints ℝ).Finite) (Classical.propDecidable _)
    (fun h ↦ h.toFinset.centroid ℝ id) (fun _ ↦ 0)

theorem vertexBarycenter_def (P : Set E) :
    vertexBarycenter P = @dite _ ((P.extremePoints ℝ).Finite) (Classical.propDecidable _)
      (fun h ↦ h.toFinset.centroid ℝ id) (fun _ ↦ 0) := rfl

/-- If a `Finset` `V` represents `P.extremePoints ℝ`, then `vertexBarycenter P = V.centroid ℝ id`.
-/
theorem vertexBarycenter_eq_centroid {P : Set E} {V : Finset E}
    (hV : (V : Set E) = P.extremePoints ℝ) : vertexBarycenter P = V.centroid ℝ id := by
  have hfin : (P.extremePoints ℝ).Finite := hV ▸ V.finite_toSet
  have hto : hfin.toFinset = V := Finset.coe_inj.mp (hfin.coe_toFinset.trans hV.symm)
  rw [vertexBarycenter_def, dite_eq_left_of_eq_true (eq_true hfin), hto]

/-- Explicit arithmetic-mean formula `(V.card : ℝ)⁻¹ • ∑ v ∈ V, v` for `vertexBarycenter P` when
`V` is nonempty and `(V : Set E) = P.extremePoints ℝ`. -/
theorem vertexBarycenter_eq_smul_sum {P : Set E} {V : Finset E}
    (hV : (V : Set E) = P.extremePoints ℝ) (hVne : V.Nonempty) :
    vertexBarycenter P = (V.card : ℝ)⁻¹ • ∑ v ∈ V, v := by
  rw [vertexBarycenter_eq_centroid hV, Finset.centroid_eq_centerMass V hVne id, Finset.centerMass]
  simp only [Finset.centroidWeights_apply, id_eq, Finset.sum_const, nsmul_eq_mul]
  rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hVne.card_ne_zero), inv_one, one_smul,
    ← Finset.smul_sum]

@[simp] theorem vertexBarycenter_singleton (x : E) : vertexBarycenter ({x} : Set E) = x := by
  classical
  rw [vertexBarycenter_eq_smul_sum (V := {x}) (by simp) (Finset.singleton_nonempty x)]; simp
end VertexBarycenterAlg

section VertexBarycenterNormed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- For every nonempty convex polytope `P` in a real normed space, `vertexBarycenter P` lies in the
intrinsic (relative) interior `intrinsicInterior ℝ P`. -/
theorem IsPolytope.vertexBarycenter_mem_intrinsicInterior {P : Set E}
    (hP : IsPolytope P) (hPne : P.Nonempty) : vertexBarycenter P ∈ intrinsicInterior ℝ P := by
  classical
  let V : Finset E := hP.extremePoints_finite.toFinset
  have hV : (V : Set E) = P.extremePoints ℝ := hP.extremePoints_finite.coe_toFinset
  have hPeq : P = convexHull ℝ (V : Set E) := hV ▸ hP.convexHull_extremePoints
  let W : Submodule ℝ E := Submodule.span ℝ (V : Set E)
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ V.finite_toSet
  have hPW_sub : P ⊆ (W : Set E) := hPeq ▸ convexHull_min Submodule.subset_span W.convex
  obtain ⟨x₀, hx₀P⟩ := hPne
  obtain ⟨pW, hpW⟩ := Set.Nonempty.intrinsicInterior
    (hP.convex.linear_preimage W.subtype) ⟨⟨x₀, hPW_sub hx₀P⟩, hx₀P⟩
  let φ : W →ᵃⁱ[ℝ] E := W.subtypeₗᵢ.toAffineIsometry
  have hφ_img : φ '' (((↑) : W → E) ⁻¹' P) = P :=
    Subset.antisymm (image_preimage_subset _ _) fun y hy ↦ ⟨⟨y, hPW_sub hy⟩, hy, rfl⟩
  have hp_int : (pW : E) ∈ intrinsicInterior ℝ P := by
    rw [← hφ_img, AffineIsometry.intrinsicInterior_image]; exact ⟨pW, hpW, rfl⟩
  have hp_aff : (pW : E) ∈ affineSpan ℝ (V : Set E) := by
    rw [← affineSpan_convexHull, ← hPeq]
    exact subset_affineSpan ℝ P (intrinsicInterior_subset hp_int)
  obtain ⟨ε, hε_pos, hline⟩ := V.exists_lineMap_centroid_mem_convexHull hp_aff
  rw [← hPeq] at hline; rw [vertexBarycenter_eq_centroid hV]
  have h1e_pos : 0 < 1 + ε := by linarith
  refine hP.convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
    hp_int (subset_intrinsicClosure hline)
    ⟨ε * (1 + ε)⁻¹, (1 + ε)⁻¹, mul_pos hε_pos (inv_pos.mpr h1e_pos), inv_pos.mpr h1e_pos,
      by field_simp; ring, ?_⟩
  rw [AffineMap.lineMap_apply_module]
  have hc1 : ε * (1 + ε)⁻¹ + (1 + ε)⁻¹ * (1 - (1 + ε)) = 0 := by field_simp; ring
  have hc2 : (1 + ε)⁻¹ * (1 + ε) = 1 := inv_mul_cancel₀ h1e_pos.ne'
  calc (ε * (1 + ε)⁻¹) • (pW : E) +
          (1 + ε)⁻¹ • ((1 - (1 + ε)) • (pW : E) + (1 + ε) • V.centroid ℝ id)
      = (ε * (1 + ε)⁻¹ + (1 + ε)⁻¹ * (1 - (1 + ε))) • (pW : E) +
          ((1 + ε)⁻¹ * (1 + ε)) • V.centroid ℝ id := by module
    _ = V.centroid ℝ id := by rw [hc1, hc2]; simp

/-- For every convex polytope `P` with nonempty interior, `vertexBarycenter P ∈ interior P`. -/
theorem IsPolytope.vertexBarycenter_mem_interior {P : Set E}
    (hP : IsPolytope P) (hPint : (interior P).Nonempty) : vertexBarycenter P ∈ interior P := by
  have htop : affineSpan ℝ P = ⊤ := eq_top_iff.mpr
    ((isOpen_interior.affineSpan_eq_top hPint).symm.le.trans (affineSpan_mono ℝ interior_subset))
  have hx := (TauCeti.mem_intrinsicInterior_iff_eventually.mp
    (hP.vertexBarycenter_mem_intrinsicInterior (hPint.mono interior_subset))).2
  exact mem_interior_iff_mem_nhds.mpr
    (hx.mono fun y hy ↦ hy (htop.symm ▸ AffineSubspace.mem_top ℝ E y))

/-- For every nonempty convex polytope `P`, `vertexBarycenter P ∈ P`. -/
theorem IsPolytope.vertexBarycenter_mem {P : Set E}
    (hP : IsPolytope P) (hPne : P.Nonempty) : vertexBarycenter P ∈ P :=
  intrinsicInterior_subset (hP.vertexBarycenter_mem_intrinsicInterior hPne)
end VertexBarycenterNormed

/-! ### 3. Facets of pyramids, iterated pyramids, and simplices -/

section PyramidFacets
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma affineDim_convexHull_eq (S : Set E) : affineDim (convexHull ℝ S) = affineDim S := by
  rw [affineDim_def, affineDim_def, ← direction_affineSpan, affineSpan_convexHull,
    direction_affineSpan]

private lemma convexHull_insert_eq_pyramid (A : Set E) (p : E) :
    convexHull ℝ (insert p A) = pyramid (convexHull ℝ A) p := by
  rw [pyramid_def]
  exact Subset.antisymm (convexHull_mono (insert_subset_insert (subset_convexHull ℝ A)))
    (convexHull_min (insert_subset (subset_convexHull ℝ _ (mem_insert p A))
      (convexHull_mono (subset_insert p A))) (convex_convexHull ℝ _))

private lemma affineDim_eq_finrank_of_nonempty_interior {S : Set E} (hS : (interior S).Nonempty) :
    affineDim S = Module.finrank ℝ E := by
  rw [affineDim_def, ← direction_affineSpan,
    eq_top_iff.mpr ((isOpen_interior.affineSpan_eq_top hS).symm.le.trans
      (affineSpan_mono ℝ interior_subset)), AffineSubspace.direction_top, finrank_top]

private lemma notMem_affineSpan_of_affineDim_insert_eq {S : Set E} {p : E}
    (hdim : affineDim (insert p S) = affineDim S + 1) : p ∉ affineSpan ℝ S := fun hp ↦ by
  have hspan : affineSpan ℝ (insert p S) = affineSpan ℝ S :=
    le_antisymm (affineSpan_le.mpr (insert_subset hp (subset_affineSpan ℝ S)))
      (affineSpan_mono ℝ (subset_insert p S))
  rw [affineDim_eq_finrank_direction_affineSpan, affineDim_eq_finrank_direction_affineSpan,
    hspan] at hdim; omega

private lemma isPolytope_convexHull_range_union {F : Set E} (hF : IsPolytope F) {n : ℕ}
    (x : Fin n → E) : IsPolytope (convexHull ℝ (Set.range x ∪ F)) := by
  classical
  obtain ⟨S, rfl⟩ := hF; refine ⟨Finset.univ.image x ∪ S, ?_⟩
  rw [Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact Subset.antisymm
    (convexHull_mono (union_subset_union_right _ (subset_convexHull ℝ (S : Set E))))
    (convexHull_min (union_subset (subset_union_left.trans (subset_convexHull ℝ _))
      (convexHull_mono subset_union_right)) (convex_convexHull ℝ _))

/-- No interior point of `P` belongs to the affine span of a facet of `P`. -/
theorem IsFacet.notMem_affineSpan_of_mem_interior {P F : Set E}
    (hF : IsFacet P F) {x : E} (hx : x ∈ interior P) : x ∉ affineSpan ℝ F := by
  obtain ⟨hFace, hFne, hFP, _⟩ := isFacet_iff.mp hF
  obtain ⟨l, hl⟩ := hFace hFne; obtain ⟨f₀, hf₀F⟩ := hFne
  have hl_ne : l ≠ 0 := by rintro rfl; exact hFP (by rw [hl]; ext; simp)
  have hf₀_pair : f₀ ∈ P ∧ ∀ y ∈ P, l y ≤ l f₀ := by rwa [hl] at hf₀F
  have hconst : F.EqOn l.toAffineMap (AffineMap.const ℝ E (l f₀)) := fun z hz ↦ by
    have hz_pair : z ∈ P ∧ ∀ y ∈ P, l y ≤ l z := by rwa [hl] at hz
    exact le_antisymm (hf₀_pair.2 z hz_pair.1) (hz_pair.2 f₀ hf₀_pair.1)
  intro hx_aff
  have hlx_eq : l x = l f₀ := AffineMap.eqOn_affineSpan hconst hx_aff
  have hx_sub : x ∈ interior (l.supportingHalfspace (l f₀)) :=
    interior_mono (fun y hy ↦ hf₀_pair.2 y hy) hx
  rw [ContinuousLinearMap.interior_supportingHalfspace hl_ne (l f₀)] at hx_sub
  change l x < l f₀ at hx_sub; linarith

variable [FiniteDimensional ℝ E]
private lemma nonempty_interior_iff_nonempty_and_affineDim_eq {S : Set E} (hS : Convex ℝ S) :
    (interior S).Nonempty ↔ S.Nonempty ∧ affineDim S = Module.finrank ℝ E := by
  refine ⟨fun hint ↦ ⟨hint.mono interior_subset, affineDim_eq_finrank_of_nonempty_interior hint⟩,
    fun ⟨⟨x₀, hx₀⟩, hdim⟩ ↦ ?_⟩
  rw [hS.interior_nonempty_iff_affineSpan_eq_top]
  have hdir : (affineSpan ℝ S).direction = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rwa [direction_affineSpan, ← affineDim_def])
  exact AffineSubspace.ext_of_direction_eq (by rw [hdir, AffineSubspace.direction_top])
    ⟨x₀, subset_affineSpan ℝ S hx₀, AffineSubspace.mem_top ℝ E x₀⟩

/-- **Facet classification of a pyramid**: if `F` is a nonempty convex polytope with
`1 ≤ affineDim F` and `x ∉ affineSpan ℝ F`, then the facets of `pyramid F x` are the base `F`
together with the pyramids `pyramid G x` over the facets `G` of `F`. -/
theorem facets_pyramid_of_one_le_affineDim {F : Set E} (hF : IsPolytope F) (hFne : F.Nonempty)
    (hdim : 1 ≤ affineDim F) {x : E} (hx : x ∉ affineSpan ℝ F) :
    facets (pyramid F x) = insert F ((fun G ↦ pyramid G x) '' facets F) := by
  have hdimP : affineDim (pyramid F x) = affineDim F + 1 := affineDim_pyramid hFne hx
  ext H; simp only [mem_facets_iff, mem_insert_iff, mem_image]; constructor
  · intro hH; obtain ⟨hHface, hHne, _, hHdim⟩ := isFacet_iff.mp hH
    have hHdim_eq : affineDim H = affineDim F := by omega
    rcases (isFace_pyramid_iff hF.convex hFne hx).mp hHface with hHF | ⟨G, hGF, rfl⟩
    · left; by_contra hne; have := affineDim_lt_of_isFace_ne hF.convex hHF hHne hne; omega
    · right
      have hGne : G.Nonempty := G.eq_empty_or_nonempty.elim
        (fun h ↦ by rw [h, pyramid_empty, affineDim_singleton] at hHdim_eq; omega) id
      have hxG : x ∉ affineSpan ℝ G := fun h ↦ hx (affineSpan_mono ℝ hGF.subset h)
      have hdimG : affineDim G + 1 = affineDim F := by rw [← hHdim_eq, affineDim_pyramid hGne hxG]
      exact ⟨G, isFacet_iff.mpr ⟨hGF, hGne, fun heq ↦ by rw [heq] at hdimG; omega, hdimG⟩, rfl⟩
  · rintro (rfl | ⟨G, hG, rfl⟩)
    · exact isFacet_iff.mpr ⟨isFace_base_pyramid hF.convex hFne hx, hFne,
        fun heq ↦ by rw [← heq] at hdimP; omega, hdimP.symm⟩
    · obtain ⟨hGF, hGne, _, hdimG⟩ := isFacet_iff.mp hG
      have hxG : x ∉ affineSpan ℝ G := fun h ↦ hx (affineSpan_mono ℝ hGF.subset h)
      have hdimPG : affineDim (pyramid G x) = affineDim F := by
        rw [affineDim_pyramid hGne hxG, hdimG]
      exact isFacet_iff.mpr ⟨isFace_pyramid_of_isFace hF.convex hFne hx hGF,
        ⟨x, apex_mem_pyramid G x⟩, fun heq ↦ by rw [heq] at hdimPG; omega, by omega⟩

/-- For a facet `F` of `P` and `x ∈ interior P`, `pyramid F x` has full affine dimension
`Module.finrank ℝ E`. -/
theorem IsFacet.affineDim_pyramid_of_mem_interior {P F : Set E}
    (hF : IsFacet P F) {x : E} (hx : x ∈ interior P) :
    affineDim (pyramid F x) = Module.finrank ℝ E := by
  rw [affineDim_pyramid (isFacet_iff.mp hF).2.1 (hF.notMem_affineSpan_of_mem_interior hx),
    (isFacet_iff.mp hF).2.2.2, affineDim_eq_finrank_of_nonempty_interior ⟨x, hx⟩]

/-- For a facet `F` of `P` and `x ∈ interior P`, `pyramid F x` has nonempty interior. -/
theorem IsFacet.nonempty_interior_pyramid_of_mem_interior {P F : Set E}
    (hF : IsFacet P F) {x : E} (hx : x ∈ interior P) : (interior (pyramid F x)).Nonempty :=
  (nonempty_interior_iff_nonempty_and_affineDim_eq (convex_pyramid F x)).mpr
    ⟨⟨x, apex_mem_pyramid F x⟩, hF.affineDim_pyramid_of_mem_interior hx⟩

/-- Interior-point pyramid facet theorem: in dimension `≥ 2`, for any polytope `P`, facet `F` of
`P`, and `x ∈ interior P`, `x ∉ affineSpan ℝ F`, `pyramid F x` is full-dimensional with nonempty
interior, and `facets (pyramid F x) = insert F ((fun G ↦ pyramid G x) '' facets F)`. -/
theorem facets_pyramid_of_isFacet_of_mem_interior {P F : Set E} (hdim : 2 ≤ Module.finrank ℝ E)
    (hP : IsPolytope P) (hF : IsFacet P F) {x : E} (hx : x ∈ interior P) :
    x ∉ affineSpan ℝ F ∧ affineDim (pyramid F x) = Module.finrank ℝ E ∧
      (interior (pyramid F x)).Nonempty ∧
      facets (pyramid F x) = insert F ((fun G ↦ pyramid G x) '' facets F) := by
  have hx_not := hF.notMem_affineSpan_of_mem_interior hx
  have hdimP := affineDim_eq_finrank_of_nonempty_interior ⟨x, hx⟩
  have hdimF : 1 ≤ affineDim F := by have := (isFacet_iff.mp hF).2.2.2; omega
  exact ⟨hx_not, hF.affineDim_pyramid_of_mem_interior hx,
    hF.nonempty_interior_pyramid_of_mem_interior hx,
    facets_pyramid_of_one_le_affineDim (hP.of_isFace (isFacet_iff.mp hF).1)
      (isFacet_iff.mp hF).2.1 hdimF hx_not⟩

/-- The facets of a nondegenerate segment `pyramid {v} x` (`x ≠ v`) are `{v}` and `{x}`. -/
theorem facets_pyramid_singleton {v x : E} (hxv : x ≠ v) :
    facets (pyramid {v} x) = {{v}, {x}} := by
  have hx_not : x ∉ affineSpan ℝ ({v} : Set E) := fun hx_mem ↦ by
    have hsub := AffineSubspace.vsub_mem_direction hx_mem
      (subset_affineSpan ℝ ({v} : Set E) (mem_singleton v))
    rw [direction_affineSpan, vectorSpan_singleton, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hsub
    exact hxv hsub
  have hdim1 : affineDim (pyramid {v} x) = 1 := by
    rw [affineDim_pyramid (singleton_nonempty v) hx_not, affineDim_singleton]
  ext H; simp only [mem_facets_iff, isFacet_iff, hdim1, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hHface, hHne, _, hHdim⟩; have hH0 : affineDim H = 0 := by omega
    rcases (isFace_pyramid_iff (convex_singleton v) (singleton_nonempty v) hx_not).mp hHface with
      hHv | ⟨G, hGv, rfl⟩
    · obtain ⟨y, hy⟩ := hHne
      exact Or.inl (Subset.antisymm hHv.subset ((mem_singleton_iff.mp (hHv.subset hy)) ▸
        singleton_subset_iff.mpr hy))
    · rcases G.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
      · exact Or.inr (pyramid_empty x)
      · have hGeq : G = {v} := Subset.antisymm hGv.subset
          ((mem_singleton_iff.mp (hGv.subset hy)) ▸ singleton_subset_iff.mpr hy)
        rw [hGeq, hdim1] at hH0; omega
  · rintro (rfl | rfl)
    · exact ⟨isFace_base_pyramid (convex_singleton v) (singleton_nonempty v) hx_not,
        singleton_nonempty v, fun h ↦ by rw [← h, affineDim_singleton] at hdim1; omega,
        by rw [affineDim_singleton]⟩
    · exact ⟨isFace_apex_pyramid (convex_singleton v) (singleton_nonempty v) hx_not,
        singleton_nonempty x, fun h ↦ by rw [← h, affineDim_singleton] at hdim1; omega,
        by rw [affineDim_singleton]⟩

private lemma affineDim_insert_le {S : Set E} (hSne : S.Nonempty) (p : E) :
    affineDim (insert p S) ≤ affineDim S + 1 := by
  by_cases hp : p ∈ affineSpan ℝ S
  · have hspan : affineSpan ℝ (insert p S) = affineSpan ℝ S :=
      le_antisymm (affineSpan_le.mpr (insert_subset hp (subset_affineSpan ℝ S)))
        (affineSpan_mono ℝ (subset_insert p S))
    rw [affineDim_eq_finrank_direction_affineSpan, affineDim_eq_finrank_direction_affineSpan,
      hspan]; omega
  · rw [← affineDim_convexHull_eq, ← pyramid_def, affineDim_pyramid hSne hp]

private lemma affineDim_range_union_le {n : ℕ} {S : Set E} (hSne : S.Nonempty) (x : Fin n → E) :
    affineDim (Set.range x ∪ S) ≤ affineDim S + n := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hunion : Set.range x ∪ S = insert (x (Fin.last m)) (Set.range (x ∘ Fin.castSucc) ∪ S) := by
      ext z; simp only [mem_union, mem_range, mem_insert_iff, Function.comp_apply]
      refine ⟨?_, ?_⟩
      · rintro (⟨i, rfl⟩ | hzS)
        · exact (Fin.eq_castSucc_or_eq_last i).elim (fun ⟨j, hj⟩ ↦ Or.inr (Or.inl ⟨j, hj ▸ rfl⟩))
            fun hl ↦ Or.inl (hl ▸ rfl)
        · exact Or.inr (Or.inr hzS)
      · rintro (rfl | ⟨j, rfl⟩ | hzS)
        exacts [Or.inl ⟨Fin.last m, rfl⟩, Or.inl ⟨Fin.castSucc j, rfl⟩, Or.inr hzS]
    rw [hunion]
    have h1 := affineDim_insert_le (S := Set.range (x ∘ Fin.castSucc) ∪ S)
      (hSne.mono subset_union_right) (x (Fin.last m))
    have h2 := ih (x ∘ Fin.castSucc); omega

/-- **Iterated-pyramid affine independence step**: if `F` is nonempty and adding `x : Fin n → E`
increases the affine dimension of `F` by `n`, then `x` is injective and every `x i` lies outside
the affine span of `(Set.range x \ {x i}) ∪ F`. -/
theorem injective_and_notMem_affineSpan_of_affineDim_eq {F : Set E} {n : ℕ} (hFne : F.Nonempty)
    {x : Fin n → E} (hdim : affineDim (convexHull ℝ (Set.range x ∪ F)) = affineDim F + n) :
    Function.Injective x ∧ ∀ i : Fin n, x i ∉ affineSpan ℝ ((Set.range x \ {x i}) ∪ F) := by
  classical
  rw [affineDim_convexHull_eq] at hdim
  have hcard (i : Fin n) : Fintype.card {k : Fin n // k ≠ i} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]; simp
  have hinj : Function.Injective x := by
    intro i j hij; by_contra hne; have hn_pos : 1 ≤ n := Nat.one_le_of_lt i.isLt
    let e : Fin (n - 1) ≃ {k : Fin n // k ≠ i} := (Fintype.equivFinOfCardEq (hcard i)).symm
    let y : Fin (n - 1) → E := fun k ↦ x (e k).val
    have hrange : Set.range y = Set.range x := by
      ext z; simp only [mem_range, y]; refine ⟨fun ⟨k, hk⟩ ↦ ⟨(e k).val, hk⟩, fun ⟨k, hk⟩ ↦ ?_⟩
      exact if hki : k = i then ⟨e.symm ⟨j, Ne.symm hne⟩, by simp [← hk, hki, hij]⟩
        else ⟨e.symm ⟨k, hki⟩, by simp [hk]⟩
    have hle := affineDim_range_union_le hFne y; rw [hrange] at hle; omega
  refine ⟨hinj, fun i ↦ ?_⟩; have hn_pos : 1 ≤ n := Nat.one_le_of_lt i.isLt
  let e : Fin (n - 1) ≃ {k : Fin n // k ≠ i} := (Fintype.equivFinOfCardEq (hcard i)).symm
  let y : Fin (n - 1) → E := fun k ↦ x (e k).val
  have hrange_diff : Set.range y = Set.range x \ {x i} := by
    ext z; simp only [mem_range, Set.mem_sdiff, mem_singleton_iff, y]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨⟨(e k).val, hk⟩, fun hzx ↦ (e k).property (hinj (hk.trans hzx))⟩, ?_⟩
    rintro ⟨⟨k, rfl⟩, hne⟩; exact ⟨e.symm ⟨k, fun hki ↦ hne (congrArg x hki)⟩, by simp⟩
  have hins : insert (x i) ((Set.range x \ {x i}) ∪ F) = Set.range x ∪ F := by
    ext z; simp only [mem_insert_iff, mem_union, Set.mem_sdiff, mem_singleton_iff, mem_range]
    exact ⟨by rintro (rfl | ⟨⟨k, rfl⟩, _⟩ | hzF); exacts [Or.inl ⟨i, rfl⟩, Or.inl ⟨k, rfl⟩,
        Or.inr hzF],
      by rintro (⟨k, rfl⟩ | hzF); exacts [if h : x k = x i then Or.inl h else
        Or.inr (Or.inl ⟨⟨k, rfl⟩, h⟩), Or.inr (Or.inr hzF)]⟩
  have hle1 : affineDim ((Set.range x \ {x i}) ∪ F) ≤ affineDim F + (n - 1) := by
    simpa [hrange_diff] using affineDim_range_union_le hFne y
  have hle2 := affineDim_insert_le (S := (Set.range x \ {x i}) ∪ F)
    (hFne.mono subset_union_right) (x i)
  exact notMem_affineSpan_of_affineDim_insert_eq (by rw [hins, hdim] at hle2 ⊢; omega)

/-- **Iterated pyramid facet theorem**: for a nonempty convex polytope `F` with `1 ≤ affineDim F`
and `x : Fin n → E` satisfying `affineDim (convexHull ℝ (Set.range x ∪ F)) = affineDim F + n`,
the facets of `convexHull ℝ (Set.range x ∪ F)` are the `n` base-side hulls omitting one `x i`
together with the iterated pyramids over the facets of `F`. -/
theorem facets_convexHull_range_union_of_affineDim_eq {F : Set E} {n : ℕ}
    (hF : IsPolytope F) (hFne : F.Nonempty) (hdimF : 1 ≤ affineDim F) {x : Fin n → E}
    (hdim : affineDim (convexHull ℝ (Set.range x ∪ F)) = affineDim F + n) :
    facets (convexHull ℝ (Set.range x ∪ F)) =
      (Set.range fun i : Fin n ↦ convexHull ℝ ((Set.range x \ {x i}) ∪ F)) ∪
        ((fun G ↦ convexHull ℝ (Set.range x ∪ G)) '' facets F) := by
  induction n with
  | zero =>
    have hempty : Set.range x = ∅ := by ext z; simp
    have hrng : (Set.range fun i : Fin 0 ↦ convexHull ℝ ((∅ \ {x i}) ∪ F)) = ∅ := by ext H; simp
    rw [hempty, empty_union, hF.convex.convexHull_eq, hrng, empty_union]
    ext H; simp only [mem_facets_iff, mem_image, empty_union]
    exact ⟨fun hH ↦ ⟨H, hH, ((isFacet_iff.mp hH).1.convex hF.convex).convexHull_eq⟩,
      fun ⟨G, hG, hGH⟩ ↦ hGH ▸ (((isFacet_iff.mp hG).1.convex hF.convex).convexHull_eq.symm ▸ hG)⟩
  | succ m ih =>
    obtain ⟨hinj, hnot⟩ := injective_and_notMem_affineSpan_of_affineDim_eq hFne hdim
    let x' : Fin m → E := x ∘ Fin.castSucc; let p : E := x (Fin.last m)
    have hrange_x' : Set.range x' = Set.range x \ {p} := by
      ext z; simp only [mem_range, Set.mem_sdiff, mem_singleton_iff, x', p, Function.comp_apply]
      refine ⟨fun ⟨j, hj⟩ ↦ ⟨⟨Fin.castSucc j, hj⟩,
          fun h ↦ Fin.castSucc_ne_last j (hinj (hj.trans h))⟩, ?_⟩
      rintro ⟨⟨i, rfl⟩, hne⟩
      exact (Fin.eq_castSucc_or_eq_last i).elim (fun ⟨j, hj⟩ ↦ ⟨j, hj.symm ▸ rfl⟩)
        fun hl ↦ False.elim (hne (congrArg x hl))
    have hrange_ins : Set.range x = insert p (Set.range x') := by
      rw [hrange_x', insert_sdiff_singleton, insert_eq_of_mem (mem_range_self (Fin.last m))]
    have hsdiff_cast (j : Fin m) :
        insert p (Set.range x' \ {x' j}) = Set.range x \ {x (Fin.castSucc j)} := by
      rw [hrange_ins]; dsimp [x', p]; ext z
      simp only [mem_insert_iff, Set.mem_sdiff, mem_singleton_iff, mem_range, Function.comp_apply]
      exact ⟨by rintro (rfl | ⟨hz, hzj⟩); exacts [⟨Or.inl rfl, fun h ↦
        Fin.castSucc_ne_last j (hinj h.symm)⟩, ⟨Or.inr hz, hzj⟩],
        fun ⟨hz, hzj⟩ ↦ hz.elim Or.inl fun hz' ↦ Or.inr ⟨hz', hzj⟩⟩
    let P' : Set E := convexHull ℝ (Set.range x' ∪ F)
    have hP'_poly : IsPolytope P' := isPolytope_convexHull_range_union hF x'
    have hP'_ne : P'.Nonempty := (hFne.mono subset_union_right).convexHull
    have hp_not : p ∉ affineSpan ℝ P' := by
      rw [affineSpan_convexHull, hrange_x']; exact hnot (Fin.last m)
    have hpyr_eq : convexHull ℝ (Set.range x ∪ F) = pyramid P' p := by
      rw [hrange_ins, insert_union, convexHull_insert_eq_pyramid]
    have hdim_P' : affineDim P' = affineDim F + m := by
      have h1 := affineDim_pyramid hP'_ne hp_not; rw [← hpyr_eq, hdim] at h1; omega
    rw [hpyr_eq, facets_pyramid_of_one_le_affineDim hP'_poly hP'_ne (by omega) hp_not,
      ih hdim_P', image_union, ← insert_union]; congr 1
    · ext H; simp only [mem_insert_iff, mem_image, mem_range]; refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨_, ⟨j, rfl⟩, rfl⟩)
        · exact ⟨Fin.last m, by dsimp [P', p]; rw [hrange_x']⟩
        · exact ⟨Fin.castSucc j,
            by rw [← convexHull_insert_eq_pyramid, ← insert_union, hsdiff_cast j]⟩
      · rintro ⟨i, rfl⟩; rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · exact Or.inr ⟨_, ⟨j, rfl⟩,
            by rw [← convexHull_insert_eq_pyramid, ← insert_union, hsdiff_cast j]⟩
        · left; dsimp [P', p]; rw [hrange_x']
    · rw [← image_comp]; congr 1; funext G; dsimp only [Function.comp_apply]
      rw [← convexHull_insert_eq_pyramid, ← insert_union, ← hrange_ins]

/-- Facet-count upper bound for an `n`-fold iterated pyramid over a polytope `F` with
`1 ≤ affineDim F`: `(facets (convexHull ℝ (Set.range x ∪ F))).ncard ≤ n + (facets F).ncard`. -/
theorem ncard_facets_convexHull_range_union_le {F : Set E} {n : ℕ}
    (hF : IsPolytope F) (hFne : F.Nonempty) (hdimF : 1 ≤ affineDim F) {x : Fin n → E}
    (hdim : affineDim (convexHull ℝ (Set.range x ∪ F)) = affineDim F + n) :
    (facets (convexHull ℝ (Set.range x ∪ F))).ncard ≤ n + (facets F).ncard := by
  classical
  rw [facets_convexHull_range_union_of_affineDim_eq hF hFne hdimF hdim]
  let A : Set (Set E) := Set.range fun i : Fin n ↦ convexHull ℝ ((Set.range x \ {x i}) ∪ F)
  let B : Set (Set E) := (fun G ↦ convexHull ℝ (Set.range x ∪ G)) '' facets F
  have hAle : A.ncard ≤ n := by
    rw [show A = ↑(Finset.univ.image fun i : Fin n ↦ convexHull ℝ ((Set.range x \ {x i}) ∪ F)) by
      simp [A], Set.ncard_coe_finset]; exact Finset.card_image_le.trans (by simp)
  exact (Set.ncard_union_le A B).trans (Nat.add_le_add hAle (Set.ncard_image_le hF.facets_finite))

/-- **Facets of an `n`-simplex (`1 ≤ n`)**: the facets of `s.closedSimplex` are precisely the
convex hulls obtained by omitting one vertex `s.points j` (`j : Fin (n + 1)`). -/
theorem facets_closedSimplex {n : ℕ} (hn : 1 ≤ n) (s : Affine.Simplex ℝ E n) :
    facets s.closedSimplex =
      Set.range fun j : Fin (n + 1) ↦ convexHull ℝ (Set.range s.points \ {s.points j}) := by
  classical
  have hdimS : affineDim s.closedSimplex = n := by
    rw [affineDim_def, Affine.Simplex.closedSimplex_def, ← direction_affineSpan,
      affineSpan_convexHull, direction_affineSpan]
    exact s.independent.finrank_vectorSpan (Fintype.card_fin (n + 1))
  have himg_erase (j : Fin (n + 1)) :
      s.points '' ((Finset.univ.erase j : Finset (Fin (n + 1))) : Set (Fin (n + 1))) =
        Set.range s.points \ {s.points j} := by
    ext y; simp only [mem_image, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true,
      Set.mem_sdiff, mem_range, mem_singleton_iff]
    exact ⟨fun ⟨i, hij, hiy⟩ ↦ ⟨⟨i, hiy⟩, fun hyj ↦ hij (s.independent.injective (hiy.trans hyj))⟩,
      fun ⟨⟨i, hiy⟩, hyj⟩ ↦ ⟨i, fun hij ↦ hyj (hiy.symm.trans (congrArg s.points hij)), hiy⟩⟩
  have hdim_sub (I : Finset (Fin (n + 1))) (hIne : I.Nonempty) :
      affineDim (convexHull ℝ (s.points '' (I : Set (Fin (n + 1))))) = I.card - 1 := by
    rw [affineDim_convexHull_eq, show s.points '' (I : Set (Fin (n + 1))) =
      Set.range (fun i : I ↦ s.points i.val) by ext y; simp, affineDim_def]
    exact (s.independent.comp_embedding (Function.Embedding.subtype _)).finrank_vectorSpan
      ((Fintype.card_coe I).trans (Nat.sub_add_cancel hIne.card_pos).symm)
  ext F; simp only [mem_facets_iff, isFacet_iff, hdimS, mem_range]; constructor
  · rintro ⟨hFface, hFne, _, hFdim⟩
    obtain ⟨I, rfl⟩ := (isFace_closedSimplex_iff s).mp hFface
    let I₀ : Finset (Fin (n + 1)) := I.toFinite.toFinset
    have hI₀_coe : (I₀ : Set (Fin (n + 1))) = I := Set.Finite.coe_toFinset _
    have hI₀_ne : I₀.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [← hI₀_coe, h] at hFne; simp at hFne
    rw [← hI₀_coe] at hFdim ⊢
    have hcard_I₀ : I₀.card = n := by
      have := hdim_sub I₀ hI₀_ne; have := hI₀_ne.card_pos; omega
    have hcard_compl : (Finset.univ \ I₀).card = 1 := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I₀)
      rw [Finset.card_fin, hcard_I₀] at h; omega
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard_compl
    have hI₀_eq : I₀ = Finset.univ.erase j := by
      ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨fun hi hji ↦ ?_, fun hij ↦ by_contra fun hni ↦ hij (Finset.mem_singleton.mp
        (hj ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hni⟩))⟩
      subst hji; exact (Finset.mem_sdiff.mp (hj ▸ Finset.mem_singleton_self i)).2 hi
    exact ⟨j, by rw [hI₀_eq, himg_erase]⟩
  · rintro ⟨j, rfl⟩; rw [← himg_erase j]
    let I₀ : Finset (Fin (n + 1)) := Finset.univ.erase j
    have hI₀_card : I₀.card = n := by simp [I₀, Finset.card_erase_of_mem (Finset.mem_univ j)]
    have hI₀_ne : I₀.Nonempty := Finset.card_pos.mp (by omega)
    have hdimF : affineDim (convexHull ℝ (s.points '' (I₀ : Set (Fin (n + 1))))) = n - 1 := by
      rw [hdim_sub I₀ hI₀_ne, hI₀_card]
    exact ⟨(isFace_closedSimplex_iff s).mpr ⟨I₀, rfl⟩,
      ((Finset.coe_nonempty.mpr hI₀_ne).image s.points).convexHull,
      fun heq ↦ by rw [heq, hdimS] at hdimF; omega, by rw [hdimF]; omega⟩

/-- **Facets of a full-dimensional simplex**: in a nontrivial finite-dimensional real normed space,
the facets of `σ` (`IsSimplex σ`) are the convex hulls of `σ.extremePoints ℝ \ {v}` for
`v ∈ σ.extremePoints ℝ`. -/
theorem IsSimplex.facets_eq [Nontrivial E] {σ : Set E} (hσ : IsSimplex σ) :
    facets σ = (fun v ↦ convexHull ℝ (σ.extremePoints ℝ \ {v})) '' σ.extremePoints ℝ := by
  have hn : 1 ≤ Module.finrank ℝ E := Nat.one_le_of_lt Module.finrank_pos
  obtain ⟨s, rfl⟩ := isSimplex_iff_of_finiteDimensional.mp hσ
  rw [facets_closedSimplex hn s, extremePoints_closedSimplex s]
  ext F; simp only [mem_range, mem_image]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨s.points j, ⟨j, rfl⟩, hj⟩, fun ⟨_, ⟨j, rfl⟩, hj⟩ ↦ ⟨j, hj⟩⟩

/-- Every full-dimensional simplex in a nontrivial finite-dimensional real normed space has exactly
`Module.finrank ℝ E + 1` facets. -/
theorem IsSimplex.ncard_facets [Nontrivial E] {σ : Set E} (hσ : IsSimplex σ) :
    (facets σ).ncard = Module.finrank ℝ E + 1 := by
  have hn : 1 ≤ Module.finrank ℝ E := Nat.one_le_of_lt Module.finrank_pos
  obtain ⟨s, rfl⟩ := isSimplex_iff_of_finiteDimensional.mp hσ; rw [facets_closedSimplex hn s]
  have hinj : Function.Injective (fun j : Fin (Module.finrank ℝ E + 1) ↦
      convexHull ℝ (Set.range s.points \ {s.points j})) := by
    intro i j hij; by_contra hne; dsimp only at hij
    have hmem : s.points i ∈ convexHull ℝ (Set.range s.points \ {s.points i}) := by
      rw [hij]; exact subset_convexHull ℝ _ ⟨⟨i, rfl⟩, fun h ↦ hne (s.independent.injective h)⟩
    have hext_s : s.points i ∈ s.closedSimplex.extremePoints ℝ := by
      rw [extremePoints_closedSimplex s]; exact ⟨i, rfl⟩
    exact (extremePoints_convexHull_subset ⟨hmem, fun x hx y hy hseg ↦ hext_s.2
      (convexHull_mono Set.sdiff_subset hx) (convexHull_mono Set.sdiff_subset hy) hseg⟩).2 rfl
  rw [Set.ncard_range_of_injective hinj, Nat.card_fin]
end PyramidFacets

/-! ### 4. Proper polytope divisions and the facet-linking operator -/
section ProperDivisionBasic
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- A finite collection `𝒟` of subsets of `E` is a **proper polytope division** of `P` if every
`D ∈ 𝒟` is a convex polytope with nonempty interior, `⋃ D ∈ 𝒟, D = P`, and distinct cells of `𝒟`
have disjoint interiors. -/
def IsProperPolytopeDivision (P : Set E) (𝒟 : Set (Set E)) : Prop :=
  𝒟.Finite ∧ (∀ D ∈ 𝒟, IsPolytope D ∧ (interior D).Nonempty) ∧
    (⋃ D ∈ 𝒟, D) = P ∧ 𝒟.PairwiseDisjoint interior

theorem isProperPolytopeDivision_def (P : Set E) (𝒟 : Set (Set E)) :
    IsProperPolytopeDivision P 𝒟 = (𝒟.Finite ∧ (∀ D ∈ 𝒟, IsPolytope D ∧ (interior D).Nonempty) ∧
      (⋃ D ∈ 𝒟, D) = P ∧ 𝒟.PairwiseDisjoint interior) := rfl

@[simp, grind =] theorem isProperPolytopeDivision_iff {P : Set E} {𝒟 : Set (Set E)} :
    IsProperPolytopeDivision P 𝒟 ↔ 𝒟.Finite ∧ (∀ D ∈ 𝒟, IsPolytope D ∧ (interior D).Nonempty) ∧
      (⋃ D ∈ 𝒟, D) = P ∧ 𝒟.PairwiseDisjoint interior := Iff.rfl

theorem IsProperPolytopeDivision.finite {P : Set E} {𝒟 : Set (Set E)}
    (h : IsProperPolytopeDivision P 𝒟) : 𝒟.Finite := h.1

theorem IsProperPolytopeDivision.isPolytope_of_mem {P : Set E} {𝒟 : Set (Set E)}
    (h : IsProperPolytopeDivision P 𝒟) {D : Set E} (hD : D ∈ 𝒟) : IsPolytope D := (h.2.1 D hD).1

theorem IsProperPolytopeDivision.nonempty_interior_of_mem {P : Set E} {𝒟 : Set (Set E)}
    (h : IsProperPolytopeDivision P 𝒟) {D : Set E} (hD : D ∈ 𝒟) : (interior D).Nonempty :=
  (h.2.1 D hD).2

theorem IsProperPolytopeDivision.biUnion_eq {P : Set E} {𝒟 : Set (Set E)}
    (h : IsProperPolytopeDivision P 𝒟) : (⋃ D ∈ 𝒟, D) = P := h.2.2.1

theorem IsProperPolytopeDivision.subset_of_mem {P : Set E} {𝒟 : Set (Set E)}
    (h : IsProperPolytopeDivision P 𝒟) {D : Set E} (hD : D ∈ 𝒟) : D ⊆ P :=
  fun _ hx ↦ h.2.2.1 ▸ mem_iUnion₂.mpr ⟨D, hD, hx⟩

theorem IsProperPolytopeDivision.pairwiseDisjoint_interior {P : Set E} {𝒟 : Set (Set E)}
    (h : IsProperPolytopeDivision P 𝒟) : 𝒟.PairwiseDisjoint interior := h.2.2.2

/-- The **facet-linking operator** `facetLinking p P`: the family of pyramids `pyramid F p` over all
facets `F` of `P`. -/
def facetLinking (p : E) (P : Set E) : Set (Set E) := (fun F ↦ pyramid F p) '' facets P

theorem facetLinking_def (p : E) (P : Set E) :
    facetLinking p P = (fun F ↦ pyramid F p) '' facets P := rfl

@[simp, grind =] theorem mem_facetLinking_iff {p : E} {P D : Set E} :
    D ∈ facetLinking p P ↔ ∃ F ∈ facets P, pyramid F p = D := Iff.rfl
end ProperDivisionBasic

section FacetLinkingNormed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- For every convex polytope `P` and point `p`, `facetLinking p P` is finite. -/
theorem IsPolytope.finite_facetLinking {P : Set E} (hP : IsPolytope P) (p : E) :
    (facetLinking p P).Finite := hP.facets_finite.image _

/-- For every convex polytope `P` and point `p`, `(facetLinking p P).ncard ≤ (facets P).ncard`. -/
theorem ncard_facetLinking_le {P : Set E} (hP : IsPolytope P) (p : E) :
    (facetLinking p P).ncard ≤ (facets P).ncard := Set.ncard_image_le hP.facets_finite

private lemma ray_base_of_pyramid_eq {p w q : E} {t : ℝ} (h1t : 0 < 1 - t)
    (hw : w = (1 - t) • q + t • p) : q = (1 - (1 - t)⁻¹) • p + (1 - t)⁻¹ • w := by
  rw [hw]
  have hc1 : (1 - t)⁻¹ * (1 - t) = 1 := inv_mul_cancel₀ h1t.ne'
  have hc2 : (1 - (1 - t)⁻¹) + (1 - t)⁻¹ * t = 0 := by field_simp; ring
  calc q = ((1 - t)⁻¹ * (1 - t)) • q + ((1 - (1 - t)⁻¹) + (1 - t)⁻¹ * t) • p := by
        rw [hc1, hc2]; simp
    _ = (1 - (1 - t)⁻¹) • p + (1 - t)⁻¹ • ((1 - t) • q + t • p) := by module

private lemma not_ray_param_lt_of_isFacet {P F₁ F₂ : Set E} {p w q₁ q₂ : E} {s₁ s₂ : ℝ}
    (hp : p ∈ interior P) (hF₁ : IsFacet P F₁) (hF₂ : IsFacet P F₂)
    (hq₁ : q₁ ∈ F₁) (hq₂ : q₂ ∈ F₂) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (heq₁ : q₁ = (1 - s₁) • p + s₁ • w) (heq₂ : q₂ = (1 - s₂) • p + s₂ • w) : ¬ s₁ < s₂ :=
  fun hlt ↦ by
    have hr : s₁ / s₂ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hs₁ hs₂, (div_lt_one hs₂).mpr hlt⟩
    have hc1 : (1 - s₁ / s₂) + (s₁ / s₂) * (1 - s₂) = 1 - s₁ := by field_simp; ring
    have hc2 : (s₁ / s₂) * s₂ = s₁ := div_mul_cancel₀ s₁ hs₂.ne'
    have hcombo : (1 - s₁ / s₂) • p + (s₁ / s₂) • q₂ = q₁ := by
      rw [heq₂, heq₁]
      calc (1 - s₁ / s₂) • p + (s₁ / s₂) • ((1 - s₂) • p + s₂ • w)
          = ((1 - s₁ / s₂) + (s₁ / s₂) * (1 - s₂)) • p + ((s₁ / s₂) * s₂) • w := by module
        _ = (1 - s₁) • p + s₁ • w := by rw [hc1, hc2]
    exact hF₁.notMem_affineSpan_of_mem_interior hp (subset_affineSpan ℝ F₁
      ((isFacet_iff.mp hF₁).1.mem_left_of_open_combo (interior_subset hp)
        ((isFacet_iff.mp hF₂).1.subset hq₂) hr (hcombo ▸ hq₁)))

variable [FiniteDimensional ℝ E]
/-- Affine-dimension characterization of `IsProperPolytopeDivision` in a finite-dimensional real
normed space: nonempty interior is equivalent to `D.Nonempty ∧ affineDim D = Module.finrank ℝ E`,
and pairwise disjoint interiors to `interior D ∩ interior D' = ∅` for `D ≠ D'`. -/
theorem isProperPolytopeDivision_iff_affineDim {P : Set E} {𝒟 : Set (Set E)} :
    IsProperPolytopeDivision P 𝒟 ↔
      𝒟.Finite ∧ (∀ D ∈ 𝒟, IsPolytope D ∧ D.Nonempty ∧ affineDim D = Module.finrank ℝ E) ∧
        (⋃ D ∈ 𝒟, D) = P ∧ ∀ D ∈ 𝒟, ∀ D' ∈ 𝒟, D ≠ D' → interior D ∩ interior D' = ∅ := by
  rw [isProperPolytopeDivision_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ (and_congr_right fun _ ↦ ?_)
  · exact forall₂_congr fun D _ ↦ and_congr_right fun hD ↦
      nonempty_interior_iff_nonempty_and_affineDim_eq hD.convex
  · exact ⟨fun h D hD D' hD' hne ↦ Set.disjoint_iff_inter_eq_empty.mp (h hD hD' hne),
      fun h D hD D' hD' hne ↦ Set.disjoint_iff_inter_eq_empty.mpr (h D hD D' hD' hne)⟩

/-- **Simplex closure under facet-linking**: for a full-dimensional simplex `σ` (`IsSimplex σ`) and
an interior point `p ∈ interior σ`, every pyramid `D ∈ facetLinking p σ` is again a simplex. -/
theorem IsSimplex.isSimplex_of_mem_facetLinking {σ D : Set E} {p : E}
    (hσ : IsSimplex σ) (hp : p ∈ interior σ) (hD : D ∈ facetLinking p σ) : IsSimplex D := by
  obtain ⟨F, hF_mem, rfl⟩ := mem_facetLinking_iff.mp hD
  have hF : IsFacet σ F := mem_facets_iff.mp hF_mem
  obtain ⟨t, hFt⟩ :=
    IsSimplex.exists_affineSimplex_of_isFace hσ (isFacet_iff.mp hF).1 (isFacet_iff.mp hF).2.1
  have hdimD := hF.affineDim_pyramid_of_mem_interior hp
  have hm : affineDim F + 1 = Module.finrank ℝ E := by
    rw [← hdimD,
      affineDim_pyramid (isFacet_iff.mp hF).2.1 (hF.notMem_affineSpan_of_mem_interior hp)]
  let pts : Fin ((affineDim F + 1) + 1) → E := Fin.cons p t.points
  have hhull : convexHull ℝ (Set.range pts) = pyramid F p := by
    rw [Fin.range_cons p t.points, convexHull_insert_eq_pyramid,
      ← Affine.Simplex.closedSimplex_def, ← hFt]
  have hind : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ pts (Fintype.card_fin _),
      ← affineDim_def, ← affineDim_convexHull_eq, hhull, hdimD, hm]
  have hcast : Module.finrank ℝ E + 1 = (affineDim F + 1) + 1 := congrArg (· + 1) hm.symm
  refine isSimplex_iff_of_finiteDimensional.mpr ⟨⟨pts ∘ Fin.cast hcast,
    hind.comp_embedding (finCongr hcast).toEmbedding⟩, ?_⟩
  rw [Affine.Simplex.closedSimplex_def, ← hhull]
  congr 1; ext z; simp only [mem_range, Function.comp_apply]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨Fin.cast hcast.symm j, by simpa using hj⟩,
    fun ⟨i, hi⟩ ↦ ⟨Fin.cast hcast i, hi⟩⟩

private lemma notMem_interior_pyramid_apex {Q : Set E} (hQ : Convex ℝ Q) (hQne : Q.Nonempty)
    {p : E} (hp : p ∉ affineSpan ℝ Q) : p ∉ interior (pyramid Q p) := by
  obtain ⟨l, hl⟩ := isFace_apex_pyramid hQ hQne hp (singleton_nonempty p)
  have hl_ne : l ≠ 0 := by
    rintro rfl; obtain ⟨q, hq⟩ := hQne
    have hqp : q ∈ ({p} : Set E) := by rw [hl]; exact ⟨subset_pyramid Q p hq, fun _ _ ↦ by simp⟩
    exact hp (mem_singleton_iff.mp hqp ▸ subset_affineSpan ℝ Q hq)
  have hp_max : p ∈ pyramid Q p ∧ ∀ y ∈ pyramid Q p, l y ≤ l p := by
    have := mem_singleton p; rwa [hl] at this
  intro hp_int
  have hsub : p ∈ interior (l.supportingHalfspace (l p)) :=
    interior_mono (fun y hy ↦ hp_max.2 y hy) hp_int
  rw [ContinuousLinearMap.interior_supportingHalfspace hl_ne (l p)] at hsub
  change l p < l p at hsub; linarith

private lemma eq_of_interior_pyramid_inter_nonempty {P F₁ F₂ : Set E} {p : E}
    (hP : IsPolytope P) (hp : p ∈ interior P) (hF₁ : IsFacet P F₁) (hF₂ : IsFacet P F₂)
    (hinter : (interior (pyramid F₁ p) ∩ interior (pyramid F₂ p)).Nonempty) : F₁ = F₂ := by
  have hp₁ := hF₁.notMem_affineSpan_of_mem_interior hp
  have hconv₁ := (isFacet_iff.mp hF₁).1.convex hP.convex
  have hconv₂ := (isFacet_iff.mp hF₂).1.convex hP.convex
  have hne₁ := (isFacet_iff.mp hF₁).2.1; have hne₂ := (isFacet_iff.mp hF₂).2.1
  let U : Set E := interior (pyramid F₁ p) ∩ interior (pyramid F₂ p)
  have hpt : ∀ w ∈ U, ∃ t ∈ Icc (0 : ℝ) 1, ∃ q ∈ F₁ ∩ F₂, w = (1 - t) • q + t • p := by
    intro w ⟨hw₁, hw₂⟩
    have hwp : w ≠ p := fun h ↦ notMem_interior_pyramid_apex hconv₁ hne₁ hp₁ (h ▸ hw₁)
    obtain ⟨t₁, ht₁, q₁, hq₁, hw_eq₁⟩ := (mem_pyramid_iff hconv₁ hne₁).mp (interior_subset hw₁)
    obtain ⟨t₂, ht₂, q₂, hq₂, hw_eq₂⟩ := (mem_pyramid_iff hconv₂ hne₂).mp (interior_subset hw₂)
    have h1t₁ : 0 < 1 - t₁ := sub_pos.mpr (lt_of_le_of_ne ht₁.2 fun h1 ↦ hwp (by simp [hw_eq₁, h1]))
    have h1t₂ : 0 < 1 - t₂ := sub_pos.mpr (lt_of_le_of_ne ht₂.2 fun h1 ↦ hwp (by simp [hw_eq₂, h1]))
    have hq₁_eq := ray_base_of_pyramid_eq h1t₁ hw_eq₁
    have hq₂_eq := ray_base_of_pyramid_eq h1t₂ hw_eq₂
    have hs_eq : (1 - t₁)⁻¹ = (1 - t₂)⁻¹ := le_antisymm
      (not_lt.mp (not_ray_param_lt_of_isFacet hp hF₂ hF₁ hq₂ hq₁ (inv_pos.mpr h1t₂)
        (inv_pos.mpr h1t₁) hq₂_eq hq₁_eq))
      (not_lt.mp (not_ray_param_lt_of_isFacet hp hF₁ hF₂ hq₁ hq₂ (inv_pos.mpr h1t₁)
        (inv_pos.mpr h1t₂) hq₁_eq hq₂_eq))
    have hq_eq : q₁ = q₂ := by rw [hq₁_eq, hs_eq, ← hq₂_eq]
    exact ⟨t₁, ht₁, q₁, ⟨hq₁, hq_eq ▸ hq₂⟩, hw_eq₁⟩
  obtain ⟨z₀, hz₀⟩ := hinter; obtain ⟨_, _, q₀, hq₀, _⟩ := hpt z₀ hz₀
  have hU_sub : U ⊆ pyramid (F₁ ∩ F₂) p := fun w hw ↦ by
    obtain ⟨t, ht, q, hq, rfl⟩ := hpt w hw
    exact (convex_pyramid (F₁ ∩ F₂) p) (subset_pyramid (F₁ ∩ F₂) p hq) (apex_mem_pyramid _ p)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hdim_pyr := affineDim_eq_finrank_of_nonempty_interior
    ⟨z₀, interior_maximal hU_sub (isOpen_interior.inter isOpen_interior) hz₀⟩
  rw [affineDim_pyramid ⟨q₀, hq₀⟩ (fun h ↦ hp₁ (affineSpan_mono ℝ inter_subset_left h))] at hdim_pyr
  have hdim_F₁ : affineDim F₁ + 1 = Module.finrank ℝ E := by
    rw [(isFacet_iff.mp hF₁).2.2.2, affineDim_eq_finrank_of_nonempty_interior ⟨p, hp⟩]
  have hdim_F₂ : affineDim F₂ + 1 = Module.finrank ℝ E := by
    rw [(isFacet_iff.mp hF₂).2.2.2, affineDim_eq_finrank_of_nonempty_interior ⟨p, hp⟩]
  have hface_12 : IsFace F₁ (F₁ ∩ F₂) := isFace_iff.mpr
    (((isFace_iff.mp (isFacet_iff.mp hF₁).1).inter (isFace_iff.mp (isFacet_iff.mp hF₂).1)).mono
      (isFacet_iff.mp hF₁).1.subset inter_subset_left)
  have hsub₁₂ : F₁ ⊆ F₂ := inter_eq_left.mp <| by
    by_contra hne; have := affineDim_lt_of_isFace_ne hconv₁ hface_12 ⟨q₀, hq₀⟩ hne; omega
  have hface_F₁_F₂ : IsFace F₂ F₁ := isFace_iff.mpr
    ((isFace_iff.mp (isFacet_iff.mp hF₁).1).mono (isFacet_iff.mp hF₂).1.subset hsub₁₂)
  by_contra hne; have := affineDim_lt_of_isFace_ne hconv₂ hface_F₁_F₂ hne₁ hne; omega

/-- **Facet-linking division theorem**: in a nontrivial finite-dimensional real normed space, for
every convex polytope `P` and interior point `p ∈ interior P`, `facetLinking p P` is a proper
polytope division of `P`. -/
theorem IsPolytope.isProperPolytopeDivision_facetLinking [Nontrivial E] {P : Set E} {p : E}
    (hP : IsPolytope P) (hp : p ∈ interior P) : IsProperPolytopeDivision P (facetLinking p P) := by
  refine ⟨hP.finite_facetLinking p, ?_, ?_, ?_⟩
  · rintro D ⟨F, hF, rfl⟩
    exact ⟨isPolytope_pyramid (hP.of_isFace (isFacet_iff.mp hF).1) p,
      (mem_facets_iff.mp hF).nonempty_interior_pyramid_of_mem_interior hp⟩
  · refine Subset.antisymm (fun x hx ↦ ?_) fun x hxP ↦ ?_
    · obtain ⟨_, ⟨F, hF, rfl⟩, hxD⟩ := mem_iUnion₂.mp hx
      exact convexHull_min (insert_subset (interior_subset hp) (isFacet_iff.mp hF).1.subset)
        hP.convex hxD
    · by_cases hxp : x = p
      · subst hxp
        have hdimP : 1 ≤ affineDim P := by
          rw [affineDim_eq_finrank_of_nonempty_interior ⟨x, hp⟩]
          exact Nat.one_le_of_lt Module.finrank_pos
        have ⟨v, hv⟩ : (P.extremePoints ℝ).Nonempty := by
          by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
          have hx' : x ∈ P := interior_subset hp
          rw [hP.convexHull_extremePoints, h, convexHull_empty] at hx'; exact hx'
        obtain ⟨F, hF, -⟩ := exists_isFacet_superset hP
          ((hP.isFace_iff_isExtreme (convex_singleton v)).mpr (isExtreme_singleton.mpr hv))
          (singleton_nonempty v) (fun heq ↦ by rw [← heq, affineDim_singleton] at hdimP; omega)
        exact mem_iUnion₂.mpr ⟨pyramid F x, ⟨F, hF, rfl⟩, apex_mem_pyramid F x⟩
      · obtain ⟨T, hT1, hy_fr⟩ :=
          hP.isCompact.exists_lineMap_mem_intrinsicFrontier (interior_subset hp) hxP hxp
        set y : E := AffineMap.lineMap p x T
        have hy_sdiff : y ∈ P \ intrinsicInterior ℝ P := by
          rwa [hP.isCompact.isClosed.sdiff_intrinsicInterior (𝕜 := ℝ)]
        obtain ⟨F, hF, hMF⟩ := exists_isFacet_superset hP
          (isFace_minimalFace hP hy_sdiff.1) (minimalFace_nonempty P y)
          (fun heq ↦ hy_sdiff.2 (heq ▸ mem_intrinsicInterior_minimalFace hP hy_sdiff.1))
        have hT_pos : 0 < T := by linarith
        have hy_eq : y = (1 - T) • p + T • x := AffineMap.lineMap_apply_module p x T
        have hx_eq : x = (1 - (1 - T⁻¹)) • y + (1 - T⁻¹) • p := by
          rw [hy_eq]
          have hc1 : (1 - (1 - T⁻¹)) * T = 1 := by simp [inv_mul_cancel₀ hT_pos.ne']
          have hc2 : (1 - (1 - T⁻¹)) * (1 - T) + (1 - T⁻¹) = 0 := by field_simp; ring
          calc x = ((1 - (1 - T⁻¹)) * T) • x +
                ((1 - (1 - T⁻¹)) * (1 - T) + (1 - T⁻¹)) • p := by rw [hc1, hc2]; simp
            _ = (1 - (1 - T⁻¹)) • ((1 - T) • p + T • x) + (1 - T⁻¹) • p := by module
        refine mem_iUnion₂.mpr ⟨pyramid F p, ⟨F, hF, rfl⟩, hx_eq ▸ ?_⟩
        exact (convex_pyramid F p) (subset_pyramid F p (hMF (mem_minimalFace P y)))
          (apex_mem_pyramid F p) (by linarith [inv_pos.mpr hT_pos])
          (sub_nonneg.mpr (inv_le_one_of_one_le₀ hT1)) (sub_add_cancel 1 (1 - T⁻¹))
  · rintro D₁ ⟨F₁, hF₁, rfl⟩ D₂ ⟨F₂, hF₂, rfl⟩ hne
    exact Set.disjoint_iff_inter_eq_empty.mpr (Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦
      hne (congrArg (fun F ↦ pyramid F p)
        (eq_of_interior_pyramid_inter_nonempty hP hp hF₁ hF₂ ⟨z, hz⟩)))

/-- For a convex polytope `P` and `p ∈ interior P` in a finite-dimensional real normed space,
`F ↦ pyramid F p` is injective on `facets P`, so
`(facetLinking p P).ncard = (facets P).ncard`. -/
theorem IsPolytope.ncard_facetLinking_eq {P : Set E} {p : E}
    (hP : IsPolytope P) (hp : p ∈ interior P) :
    (facetLinking p P).ncard = (facets P).ncard := by
  rw [facetLinking_def]; refine Set.InjOn.ncard_image fun F₁ hF₁ F₂ hF₂ heq ↦ ?_
  obtain ⟨z, hz⟩ := (mem_facets_iff.mp hF₁).nonempty_interior_pyramid_of_mem_interior hp
  exact eq_of_interior_pyramid_inter_nonempty hP hp hF₁ hF₂ ⟨z, hz, heq ▸ hz⟩

/-- **Local refinement of a proper polytope division**: replacing a cell `D ∈ 𝒟` by
`facetLinking q D` at an interior point `q ∈ interior D` produces a proper polytope division of `P`.
-/
theorem IsProperPolytopeDivision.refine [Nontrivial E] {P D : Set E} {𝒟 : Set (Set E)} {q : E}
    (h𝒟 : IsProperPolytopeDivision P 𝒟) (hD : D ∈ 𝒟) (hq : q ∈ interior D) :
    IsProperPolytopeDivision P ((𝒟 \ {D}) ∪ facetLinking q D) := by
  have hFL := (h𝒟.isPolytope_of_mem hD).isProperPolytopeDivision_facetLinking hq
  refine ⟨h𝒟.finite.sdiff.union hFL.finite, ?_, ?_, ?_⟩
  · rintro C (hC | hC)
    exacts [⟨h𝒟.isPolytope_of_mem hC.1, h𝒟.nonempty_interior_of_mem hC.1⟩,
      ⟨hFL.isPolytope_of_mem hC, hFL.nonempty_interior_of_mem hC⟩]
  · rw [biUnion_union, hFL.biUnion_eq, ← h𝒟.biUnion_eq]
    ext x; simp only [mem_union, mem_iUnion, Set.mem_sdiff, mem_singleton_iff]
    exact ⟨by rintro (⟨C, ⟨hC, _⟩, hx⟩ | hxD); exacts [⟨C, hC, hx⟩, ⟨D, hD, hxD⟩],
      fun ⟨C, hC, hx⟩ ↦ if hCD : C = D then Or.inr (hCD ▸ hx) else Or.inl ⟨C, ⟨hC, hCD⟩, hx⟩⟩
  · rintro C₁ (hC₁ | hC₁) C₂ (hC₂ | hC₂) hne
    · exact h𝒟.pairwiseDisjoint_interior hC₁.1 hC₂.1 hne
    · exact (h𝒟.pairwiseDisjoint_interior hC₁.1 hD hC₁.2).mono_right
        (interior_mono (hFL.subset_of_mem hC₂))
    · exact (h𝒟.pairwiseDisjoint_interior hD hC₂.1 (Ne.symm hC₂.2)).mono_left
        (interior_mono (hFL.subset_of_mem hC₁))
    · exact hFL.pairwiseDisjoint_interior hC₁ hC₂ hne

/-- Refining a cell `D ∈ 𝒟` of a proper polytope division at its canonical `vertexBarycenter D`
produces a proper polytope division of `P`. -/
theorem IsProperPolytopeDivision.refine_vertexBarycenter [Nontrivial E]
    {P D : Set E} {𝒟 : Set (Set E)} (h𝒟 : IsProperPolytopeDivision P 𝒟) (hD : D ∈ 𝒟) :
    IsProperPolytopeDivision P ((𝒟 \ {D}) ∪ facetLinking (vertexBarycenter D) D) :=
  h𝒟.refine hD ((h𝒟.isPolytope_of_mem hD).vertexBarycenter_mem_interior
    (h𝒟.nonempty_interior_of_mem hD))
end FacetLinkingNormed

/-! ### 5. Non-vacuity and sharpness witnesses on `Fin 2 → ℝ` -/
section Witnesses
/-- Positive witness on `Fin 2 → ℝ`: `facetLinking 0 [-1, 1]²` is a proper polytope division of
`[-1, 1]²` into `4` triangles, and `vertexBarycenter [-1, 1]² = 0`. -/
theorem isProperPolytopeDivision_facetLinking_closedBall_fin_two :
    let P : Set (Fin 2 → ℝ) := Metric.closedBall 0 1
    vertexBarycenter P = 0 ∧ IsProperPolytopeDivision P (facetLinking 0 P) ∧
      (facetLinking 0 P).ncard = 4 := by
  classical
  intro P
  have hpolyh : NormedSpace.IsPolyhedral (Fin 2 → ℝ) := NormedSpace.isPolyhedral_iff.mpr
    (Set.finite_of_ncard_pos <| by
      rw [← Nat.card_coe_set_eq, NormedSpace.natCard_extremePoints_closedBall_fin_two]; norm_num)
  have hP : IsPolytope P := hpolyh.isPolytope_closedBall
  have h0_int : (0 : Fin 2 → ℝ) ∈ interior P :=
    Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one)
  have hmem_neg {x : Fin 2 → ℝ} (hx : x ∈ P) : -x ∈ P := by
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢; rwa [norm_neg]
  have hV_fin := hP.extremePoints_finite; let V : Finset (Fin 2 → ℝ) := hV_fin.toFinset
  have hV_neg : ∀ v ∈ V, -v ∈ V := fun v hv ↦ by
    rw [Set.Finite.mem_toFinset] at hv ⊢; obtain ⟨hvB, hvE⟩ := hv
    refine ⟨hmem_neg hvB, fun x hx y hy ⟨a, b, ha, hb, hab, hmix⟩ ↦ ?_⟩
    have heq := hvE (hmem_neg hx) (hmem_neg hy) ⟨a, b, ha, hb, hab, by
      calc a • (-x) + b • (-y) = -(a • x + b • y) := by module
        _ = v := by rw [hmix, neg_neg]⟩
    exact neg_inj.mp (heq.trans (neg_neg v).symm)
  have hsum0 : ∑ v ∈ V, v = 0 := by
    have hinv : ∑ v ∈ V, v = ∑ v ∈ V, -v :=
      Finset.sum_bij (fun v _ ↦ -v) hV_neg (fun _ _ _ _ h ↦ neg_inj.mp h)
        (fun v hv ↦ ⟨-v, hV_neg v hv, neg_neg v⟩) fun v _ ↦ (neg_neg v).symm
    rw [Finset.sum_neg_distrib] at hinv; ext i; have hi := congrFun hinv i
    simp only [Finset.sum_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢; linarith
  have hVne : V.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0P : (0 : Fin 2 → ℝ) ∈ P := interior_subset h0_int
    rw [hP.convexHull_extremePoints, ← hV_fin.coe_toFinset, show hV_fin.toFinset = ∅ from h] at h0P
    simp at h0P
  have hncard : (facets P).ncard = 4 := by
    rw [← Nat.card_coe_set_eq]; exact NormedSpace.natCard_facets_closedBall_fin_two
  exact ⟨by rw [vertexBarycenter_eq_smul_sum hV_fin.coe_toFinset hVne, hsum0, smul_zero],
    hP.isProperPolytopeDivision_facetLinking h0_int, (hP.ncard_facetLinking_eq h0_int).trans hncard⟩

/-- Sharpness witness on `Fin 2 → ℝ`: at the boundary point `![1, 0] ∈ [-1, 1]²`,
`facetLinking ![1, 0] [-1, 1]²` contains a degenerate `1`-dimensional cell with empty interior and
hence fails `IsProperPolytopeDivision`, showing `p ∈ interior P` cannot be weakened to `p ∈ P`. -/
theorem not_isProperPolytopeDivision_facetLinking_boundary_fin_two :
    let P : Set (Fin 2 → ℝ) := Metric.closedBall 0 1
    (![1, 0] : Fin 2 → ℝ) ∈ P ∧ ¬ IsProperPolytopeDivision P (facetLinking ![1, 0] P) := by
  intro P; let p : Fin 2 → ℝ := ![1, 0]
  have hpP : p ∈ P := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; fin_cases i <;> simp [p]
  refine ⟨hpP, fun hdiv ↦ ?_⟩
  let e₀ : StrongDual ℝ (Fin 2 → ℝ) := ContinuousLinearMap.proj 0
  have hF_fac : IsFacet P e₀.normExposedFace :=
    NormedSpace.proj_zero_mem_extremePoints_dual_fin_two.2.1
  have hpF : p ∈ e₀.normExposedFace := by
    rw [NormedSpace.normExposedFace_proj_zero_fin_two]; simp [p]
  have hpyr_eq : pyramid e₀.normExposedFace p = e₀.normExposedFace := by
    rw [pyramid_def, insert_eq_of_mem hpF,
      ((isFacet_iff.mp hF_fac).1.convex (convex_closedBall 0 1)).convexHull_eq]
  obtain ⟨z, hz_int⟩ := hdiv.nonempty_interior_of_mem
    (mem_facetLinking_iff.mpr ⟨e₀.normExposedFace, hF_fac, hpyr_eq⟩)
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz_int)
  have hz'_mem : z + (r / 2) • ![1, 0] ∈ e₀.normExposedFace := hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    have hn1 : ‖(![1, 0] : Fin 2 → ℝ)‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> norm_num
    linarith [mul_le_of_le_one_right (half_pos hr_pos).le hn1]
  have hz_eq := (StrongDual.mem_normExposedFace_iff.mp (interior_subset hz_int)).2
  have hz'_eq := (StrongDual.mem_normExposedFace_iff.mp hz'_mem).2
  change z 0 = 1 at hz_eq; change z 0 + r / 2 * 1 = 1 at hz'_eq; linarith

/-- Negative witness on `Fin 2 → ℝ`: the overlapping family `{[-1, 1]², [-1/2, 1/2]²}` covers
`[-1, 1]²` by full-dimensional polytopes yet fails `IsProperPolytopeDivision` because their
interiors both contain `0`. -/
theorem not_isProperPolytopeDivision_overlapping_closedBalls_fin_two :
    let P : Set (Fin 2 → ℝ) := Metric.closedBall 0 1
    let Q : Set (Fin 2 → ℝ) := Metric.closedBall 0 (1 / 2)
    ¬ IsProperPolytopeDivision P {P, Q} := by
  intro P Q hdiv
  have hPQ : P ≠ Q := fun heq ↦ by
    have hmem : (![1, 0] : Fin 2 → ℝ) ∈ Q := heq ▸ (Metric.mem_closedBall.mpr <| by
      rw [dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]; intro i; fin_cases i <;> norm_num)
    rw [Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hmem
    have h0 := hmem 0; norm_num at h0
  exact Set.disjoint_left.mp (hdiv.pairwiseDisjoint_interior (mem_insert P {Q})
    (mem_insert_of_mem P (mem_singleton Q)) hPQ)
    (Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one))
    (Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)))

/-- Sharpness witness on `Fin 2 → ℝ` for `1 ≤ n` in `facets_closedSimplex`: a `0`-simplex has
`facets s.closedSimplex = ∅`, whereas omitting its unique vertex yields `{∅} ≠ ∅`. -/
theorem not_facets_closedSimplex_zero_fin_two :
    ∃ s : Affine.Simplex ℝ (Fin 2 → ℝ) 0,
      facets s.closedSimplex ≠
        Set.range fun j : Fin (0 + 1) ↦ convexHull ℝ (Set.range s.points \ {s.points j}) := by
  have hind : AffineIndependent ℝ (fun _ : Fin 1 ↦ (0 : Fin 2 → ℝ)) := by
    rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ _ (Fintype.card_fin 1)]
    simp [Set.range_const]
  refine ⟨⟨fun _ ↦ 0, hind⟩, ?_⟩
  have hcs : (⟨fun _ ↦ 0, hind⟩ : Affine.Simplex ℝ (Fin 2 → ℝ) 0).closedSimplex = {0} := by
    rw [Affine.Simplex.closedSimplex_def, Set.range_const, convexHull_singleton]
  rw [hcs, facets_singleton]; intro heq
  have hmem : (∅ : Set (Fin 2 → ℝ)) ∈ (∅ : Set (Set (Fin 2 → ℝ))) := by rw [heq]; exact ⟨0, by simp⟩
  exact hmem
end Witnesses
end Convex

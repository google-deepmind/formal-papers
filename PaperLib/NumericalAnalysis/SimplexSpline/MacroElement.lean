module

public import PaperLib.Geometry.Euclidean.SimplexMetric
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Sym.Sym2

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Convex.Segment
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Planar Conformal Triangulations, $C^m$ Edge Gluing, and Vertex–Edge Macro-Element Assembly

Conformal planar triangulations (`Sym2` edges) and refinement preservation, analytic $C^m$ edge
gluing, general vertex–edge Hermite macro-element assembly ($\dim = k_V |\mathcal{V}| +
k_E |\mathcal{E}|$), univariate Hermite edge-determination, and `[Nontrivial]` witnesses.

## Main declarations (`namespace SimplexSpline`)

- `triVertexSet`, `triEdgeSet`, `triVertices`, `triEdges`, `triDomain`, `IsConformalTriangulation`,
  `openSimplex_disjoint_of_ne`, `isCompact_triDomain`, `isClosed_triDomain`,
  `card_triVertexSet_eq_three`, `card_triEdgeSet_eq_three`, `refine_isConformalTriangulation`,
  `triDomain_refine`.
- `contDiffOn_of_iteratedFDeriv_eq_on_inter`, `contDiffOn_of_iteratedFDeriv_eq_on_edge`,
  `iteratedFDeriv_eq_on_edge_of_contDiffOn`.
- `localDofMap`, `globalMacroSpace`, `globalMacroEquiv`, `finrank_globalMacroSpace`,
  `globalMacroFunEquiv`, `finrank_globalMacroFun`, `poly_eq_zero_of_two_point_derivs`,
  `poly_eq_zero_of_endpoint_derivs`, `stdSquareTriangulation`, `tJunctionTriangulation`,
  `p1AffineSubmodule`, `finrank_p1_stdSquareTriangulation`.

## References

* L. L. Stachó, *On Hermitian interpolation of first order data with locally generated
  C1-splines over triangular meshes*, arXiv:2308.15201 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace SimplexSpline

/-! ### 1. Conformal Planar Triangulations -/

section Triangulations

variable (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))

/-- The finite set of three vertices of a planar affine triangle. -/
noncomputable def triVertexSet : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {T.points 0, T.points 1, T.points 2}

/-- The finite set of three unordered edges of a planar affine triangle. -/
noncomputable def triEdgeSet : Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) :=
  {s(T.points 0, T.points 1), s(T.points 1, T.points 2), s(T.points 2, T.points 0)}

@[simp, grind =]
theorem mem_triVertexSet_iff {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ triVertexSet T ↔ v = T.points 0 ∨ v = T.points 1 ∨ v = T.points 2 := by simp [triVertexSet]

/-- A point belongs to `triVertexSet T` iff it is `T.points i` for some `i : Fin 3`. -/
theorem mem_triVertexSet_iff_exists {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ triVertexSet T ↔ ∃ i : Fin 3, T.points i = v :=
  (mem_triVertexSet_iff T).trans
    ⟨by rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩],
     fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [hi.symm]⟩

@[grind ←]
theorem point_mem_triVertexSet (i : Fin 3) : T.points i ∈ triVertexSet T :=
  (mem_triVertexSet_iff_exists T).mpr ⟨i, rfl⟩

@[simp, grind =]
theorem mem_triEdgeSet_iff {e : Sym2 (EuclideanSpace ℝ (Fin 2))} :
    e ∈ triEdgeSet T ↔ e = s(T.points 0, T.points 1) ∨
      e = s(T.points 1, T.points 2) ∨ e = s(T.points 2, T.points 0) := by simp [triEdgeSet]

/-- An unordered pair belongs to `triEdgeSet T` iff it equals `s(T.points i, T.points (i + 1))`. -/
theorem mem_triEdgeSet_iff_exists {e : Sym2 (EuclideanSpace ℝ (Fin 2))} :
    e ∈ triEdgeSet T ↔ ∃ i : Fin 3, s(T.points i, T.points (i + 1)) = e :=
  (mem_triEdgeSet_iff T).trans
    ⟨by rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩],
     fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [hi.symm]⟩

@[grind ←]
theorem edge_mem_triEdgeSet (i : Fin 3) : s(T.points i, T.points (i + 1)) ∈ triEdgeSet T :=
  (mem_triEdgeSet_iff_exists T).mpr ⟨i, rfl⟩

/-- Distinct indices `i ≠ j` in `Fin 3` define an edge of `T`. -/
theorem edge_mem_triEdgeSet_of_ne {i j : Fin 3} (hij : i ≠ j) :
    s(T.points i, T.points j) ∈ triEdgeSet T := by
  rw [mem_triEdgeSet_iff]; fin_cases i <;> fin_cases j <;> simp_all [Sym2.eq_swap]

/-- Every planar affine triangle has exactly three distinct vertices. -/
theorem card_triVertexSet_eq_three : (triVertexSet T).card = 3 := by
  rw [triVertexSet, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton] <;> simp [T.independent.injective.eq_iff]

/-- Every planar affine triangle has exactly three distinct unordered edges. -/
theorem card_triEdgeSet_eq_three : (triEdgeSet T).card = 3 := by
  rw [triEdgeSet, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton] <;> simp [T.independent.injective.eq_iff]

private noncomputable abbrev bary {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ T.closedSimplex) :
    Fin 3 → ℝ := (T.barycentricEquiv.symm ⟨x, hx⟩).val

private theorem exists_edge_pair {u v : EuclideanSpace ℝ (Fin 2)} (h : s(u, v) ∈ triEdgeSet T) :
    ∃ i j k : Fin 3, i ≠ j ∧ k ∉ ({i, j} : Finset (Fin 3)) ∧ T.points i = u ∧ T.points j = v := by
  obtain ⟨i, hi⟩ := (mem_triEdgeSet_iff_exists T).mp h
  have hne : i ≠ i + 1 ∧ i + 2 ∉ ({i, i + 1} : Finset (Fin 3)) := by fin_cases i <;> decide
  rw [Sym2.eq_iff] at hi; rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
  exacts [⟨i, i + 1, i + 2, hne.1, hne.2, h1, h2⟩,
    ⟨i + 1, i, i + 2, hne.1.symm, Finset.pair_comm i (i + 1) ▸ hne.2, h2, h1⟩]

private theorem faceSet_pair_eq_segment (i j : Fin 3) :
    T.faceSet {i, j} = segment ℝ (T.points i) (T.points j) := by
  rw [Affine.Simplex.faceSet_def, Finset.coe_pair, Set.image_pair, convexHull_pair]

/-- Endpoints of an edge of `T` are distinct vertices whose segment lies in `T.closedSimplex`. -/
theorem segment_subset_closedSimplex_of_mem_triEdgeSet {u v : EuclideanSpace ℝ (Fin 2)}
    (h : s(u, v) ∈ triEdgeSet T) :
    u ∈ triVertexSet T ∧ v ∈ triVertexSet T ∧ u ≠ v ∧ segment ℝ u v ⊆ T.closedSimplex :=
  let ⟨i, j, _, hij, _, hi, hj⟩ := exists_edge_pair T h
  ⟨hi ▸ point_mem_triVertexSet T i, hj ▸ point_mem_triVertexSet T j,
    fun heq ↦ hij (T.independent.injective (hi.trans (heq.trans hj.symm))),
    hi ▸ hj ▸ faceSet_pair_eq_segment T i j ▸ T.faceSet_subset_closedSimplex {i, j}⟩

private theorem mem_faceSet_iff_bary_zero (K : Finset (Fin 3)) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ T.closedSimplex) : x ∈ T.faceSet K ↔ ∀ m ∉ K, bary T hx m = 0 := by
  refine ⟨fun hxK ↦ ?_, fun hzero ↦ ?_⟩
  · rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact (T.faceSet_empty ▸ hxK).elim
    · obtain ⟨k, hK⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hKne)
      obtain ⟨α, -, hα1, hαx⟩ :=
        (T.face hK).mem_closedSimplex_iff.mp (T.face_closedSimplex hK ▸ hxK)
      let e := K.orderEmbOfFin hK
      let β : Fin 3 → ℝ := fun m ↦ ∑ i : Fin (k + 1), if e i = m then α i else 0
      have hβ1 : ∑ j : Fin 3, β j = 1 := by
        dsimp [β]; rw [Finset.sum_comm]; simp [hα1]
      have hβx : ∑ j : Fin 3, β j • T.points j = x := by
        simp_rw [β, Finset.sum_smul, ite_smul, zero_smul]
        rw [Finset.sum_comm]
        simpa [Affine.Simplex.face_points, e] using hαx
      intro m hm
      rw [bary, T.barycentric_coords_injective (T.barycentricEquiv.symm ⟨x, hx⟩).property.2 hβ1
        ((T.sum_barycentricEquiv_symm_smul ⟨x, hx⟩).trans hβx.symm)]
      exact Finset.sum_eq_zero fun i _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ (K.orderEmbOfFin_mem hK i : e i ∈ K)) hm
  · have hsumK := (Finset.sum_subset (Finset.subset_univ K) fun m _ hm ↦ hzero m hm).trans
      (T.barycentricEquiv.symm ⟨x, hx⟩).property.2
    have hptK := (Finset.sum_subset (Finset.subset_univ K) fun m _ hm ↦
      show bary T hx m • T.points m = 0 by rw [hzero m hm, zero_smul]).trans
      (T.sum_barycentricEquiv_symm_smul ⟨x, hx⟩)
    rw [Affine.Simplex.faceSet_def, ← show K.centerMass (bary T hx) T.points = x by
      simp [Finset.centerMass, hsumK, hptK]]
    exact Finset.centerMass_mem_convexHull K (fun m _ ↦
        (T.barycentricEquiv.symm ⟨x, hx⟩).property.1 m)
      (by linarith) fun m hm ↦ ⟨m, hm, rfl⟩

private theorem faceSet_inter_faceSet (K₁ K₂ : Finset (Fin 3)) :
    T.faceSet K₁ ∩ T.faceSet K₂ = T.faceSet (K₁ ∩ K₂) :=
  Subset.antisymm (fun _ ⟨h1, h2⟩ ↦ let hx := T.faceSet_subset_closedSimplex K₁ h1
    (mem_faceSet_iff_bary_zero T _ hx).mpr fun m hm ↦
      (not_and_or.mp (Finset.mem_inter.not.mp hm)).elim
        ((mem_faceSet_iff_bary_zero T K₁ hx).mp h1 m) ((mem_faceSet_iff_bary_zero T K₂ hx).mp h2 m))
    (Set.subset_inter (T.faceSet_mono Finset.inter_subset_left)
      (T.faceSet_mono Finset.inter_subset_right))

/-- Every edge segment of `T` is disjoint from the open simplex `T.openSimplex`. -/
theorem disjoint_openSimplex_segment_of_mem_triEdgeSet {u v : EuclideanSpace ℝ (Fin 2)}
    (h : s(u, v) ∈ triEdgeSet T) : Disjoint T.openSimplex (segment ℝ u v) := by
  obtain ⟨i, j, k, -, hk, rfl, rfl⟩ := exists_edge_pair T h
  refine Set.disjoint_left.mpr fun x hxopen hxseg ↦ ?_
  obtain ⟨α, hαpos, hαsum, hαx⟩ := T.mem_openSimplex_iff.mp hxopen
  have hxcl := T.openSimplex_subset_closedSimplex hxopen
  have h0 := (mem_faceSet_iff_bary_zero T {i, j} hxcl).mp
    (faceSet_pair_eq_segment T i j ▸ hxseg) k hk
  rw [bary, T.barycentric_coords_injective (T.barycentricEquiv.symm ⟨x, hxcl⟩).property.2
    (Affine.Simplex.sum_coordBarycentric α) ((T.sum_barycentricEquiv_symm_smul _).trans
      (hαx.symm.trans (T.coordMap_eq_sum_coordBarycentric α)))] at h0
  cases k using Fin.cases with
  | zero => simp only [Affine.Simplex.coordBarycentric_zero] at h0; linarith
  | succ m => exact (hαpos m).ne' (by simpa using h0)

/-- No vertex of `T` belongs to `T.openSimplex`. -/
theorem point_notMem_openSimplex (i : Fin 3) : T.points i ∉ T.openSimplex := fun h ↦
  Set.disjoint_left.mp (disjoint_openSimplex_segment_of_mem_triEdgeSet T (edge_mem_triEdgeSet T i))
    h (left_mem_segment ℝ _ _)

variable {ι : Type*} (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))

/-- The finite set of all vertices of a finite family of planar affine triangles. -/
noncomputable def triVertices [Fintype ι] : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.univ.biUnion fun t ↦ triVertexSet (F t)

/-- The finite set of all unordered edges of a finite family of planar affine triangles. -/
noncomputable def triEdges [Fintype ι] : Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) :=
  Finset.univ.biUnion fun t ↦ triEdgeSet (F t)

/-- The closed domain $\Omega = \bigcup_t \Delta(T_t)$ of a triangle family. -/
def triDomain : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ t, (F t).closedSimplex

@[simp, grind =]
theorem mem_triDomain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ triDomain F ↔ ∃ t, x ∈ (F t).closedSimplex := Set.mem_iUnion

@[simp, grind =]
theorem mem_triVertices_iff [Fintype ι] {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ triVertices F ↔ ∃ t, v ∈ triVertexSet (F t) := by simp [triVertices]

@[simp, grind =]
theorem mem_triEdges_iff [Fintype ι] {e : Sym2 (EuclideanSpace ℝ (Fin 2))} :
    e ∈ triEdges F ↔ ∃ t, e ∈ triEdgeSet (F t) := by simp [triEdges]

/-- Every vertex `(F t).points i` lies in `triVertices F`. -/
theorem point_mem_triVertices [Fintype ι] (t : ι) (i : Fin 3) : (F t).points i ∈ triVertices F :=
  (mem_triVertices_iff F).mpr ⟨t, point_mem_triVertexSet (F t) i⟩

/-- Every edge `s((F t).points i, (F t).points (i + 1))` lies in `triEdges F`. -/
theorem edge_mem_triEdges [Fintype ι] (t : ι) (i : Fin 3) :
    s((F t).points i, (F t).points (i + 1)) ∈ triEdges F :=
  (mem_triEdges_iff F).mpr ⟨t, edge_mem_triEdgeSet (F t) i⟩

/-- A family of planar affine triangles is a **conformal triangulation** if distinct triangles
intersect in the empty set, a shared vertex, or a shared edge segment. -/
def IsConformalTriangulation : Prop :=
  ∀ t₁ t₂ : ι, t₁ ≠ t₂ →
    (F t₁).closedSimplex ∩ (F t₂).closedSimplex = ∅ ∨
    (∃ v, v ∈ triVertexSet (F t₁) ∧ v ∈ triVertexSet (F t₂) ∧
      (F t₁).closedSimplex ∩ (F t₂).closedSimplex = {v}) ∨
    (∃ u v, s(u, v) ∈ triEdgeSet (F t₁) ∧ s(u, v) ∈ triEdgeSet (F t₂) ∧
      (F t₁).closedSimplex ∩ (F t₂).closedSimplex = segment ℝ u v)

/-- Distinct triangles in a conformal triangulation have disjoint open simplices. -/
theorem openSimplex_disjoint_of_ne {F} (hF : IsConformalTriangulation F) {t₁ t₂ : ι}
    (hne : t₁ ≠ t₂) : Disjoint (F t₁).openSimplex (F t₂).openSimplex :=
  Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    have hx : x ∈ (F t₁).closedSimplex ∩ (F t₂).closedSimplex :=
      ⟨(F t₁).openSimplex_subset_closedSimplex hx₁, (F t₂).openSimplex_subset_closedSimplex hx₂⟩
    rcases hF t₁ t₂ hne with hemp | ⟨v, hv₁, -, hv⟩ | ⟨u, v, huv₁, -, huv⟩
    · rw [hemp] at hx; exact hx
    · obtain ⟨i, hi⟩ := (mem_triVertexSet_iff_exists (F t₁)).mp hv₁
      exact point_notMem_openSimplex (F t₁) i
        (hi.trans (Set.mem_singleton_iff.mp (hv ▸ hx)).symm ▸ hx₁)
    · exact Set.disjoint_left.mp
        (disjoint_openSimplex_segment_of_mem_triEdgeSet (F t₁) huv₁) hx₁ (huv ▸ hx)

/-- The domain of a finite family of planar affine triangles is compact. -/
theorem isCompact_triDomain [Finite ι] : IsCompact (triDomain F) :=
  isCompact_iUnion fun t ↦ (F t).isCompact_closedSimplex

/-- The domain of a finite family of planar affine triangles is closed. -/
theorem isClosed_triDomain [Finite ι] : IsClosed (triDomain F) := (isCompact_triDomain F).isClosed

/-! #### Refinement preservation -/

private theorem closedSimplex_inter_faceSet_eq_faceSet
    {S T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hST : S.closedSimplex ⊆ T.closedSimplex) (K : Finset (Fin 3)) :
    ∃ I : Finset (Fin 3), (∀ m ∈ I, S.points m ∈ T.faceSet K) ∧
      S.closedSimplex ∩ T.faceSet K = S.faceSet I := by
  classical
  let I := Finset.univ.filter fun m ↦ S.points m ∈ T.faceSet K
  refine ⟨I, fun m hm ↦ (Finset.mem_filter.mp hm).2, Subset.antisymm (fun x ⟨hxS, hxK⟩ ↦ ?_)
    (Set.subset_inter (S.faceSet_subset_closedSimplex I) <| convexHull_min
      (by rintro _ ⟨m, hm, rfl⟩; exact (Finset.mem_filter.mp hm).2) (T.convex_faceSet K))⟩
  let α := bary S hxS
  let β : Fin 3 → Fin 3 → ℝ := fun j ↦ bary T (hST (S.point_mem_closedSimplex j))
  let γ : Fin 3 → ℝ := fun r ↦ ∑ j : Fin 3, α j * β j r
  have hγ1 : ∑ r : Fin 3, γ r = 1 := by
    dsimp [γ]; rw [Finset.sum_comm]
    calc ∑ j : Fin 3, ∑ r : Fin 3, α j * β j r
      _ = ∑ j : Fin 3, α j * ∑ r : Fin 3, β j r :=
          Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ j : Fin 3, α j := Finset.sum_congr rfl fun j _ ↦ by
          rw [show ∑ r : Fin 3, β j r = 1 from
            (T.barycentricEquiv.symm ⟨S.points j, hST
                (S.point_mem_closedSimplex j)⟩).property.2, mul_one]
      _ = 1 := (S.barycentricEquiv.symm ⟨x, hxS⟩).property.2
  have hγx : ∑ r : Fin 3, γ r • T.points r = x := by
    simp_rw [γ, Finset.sum_smul, mul_smul]; rw [Finset.sum_comm]
    calc ∑ j : Fin 3, ∑ r : Fin 3, α j • β j r • T.points r
      _ = ∑ j : Fin 3, α j • ∑ r : Fin 3, β j r • T.points r :=
          Finset.sum_congr rfl fun j _ ↦ (Finset.smul_sum).symm
      _ = ∑ j : Fin 3, α j • S.points j := Finset.sum_congr rfl fun j _ ↦ by
          rw [show ∑ r : Fin 3, β j r • T.points r = S.points j from
            T.sum_barycentricEquiv_symm_smul ⟨S.points j, hST (S.point_mem_closedSimplex j)⟩]
      _ = x := S.sum_barycentricEquiv_symm_smul ⟨x, hxS⟩
  have hpull := congrFun (T.barycentric_coords_injective
      (T.barycentricEquiv.symm ⟨x, hST hxS⟩).property.2
    hγ1 ((T.sum_barycentricEquiv_symm_smul ⟨x, hST hxS⟩).trans hγx.symm))
  refine (mem_faceSet_iff_bary_zero S I hxS).mpr fun m hmI ↦ ?_
  obtain ⟨r, hrK, hmr⟩ : ∃ r ∉ K, β m r ≠ 0 := by
    by_contra hall; push Not at hall
    exact (by simpa [I] using hmI : S.points m ∉ T.faceSet K)
      ((mem_faceSet_iff_bary_zero T K (hST (S.point_mem_closedSimplex m))).mpr hall)
  exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_nonneg ((S.barycentricEquiv.symm ⟨x, hxS⟩).property.1 j)
      ((T.barycentricEquiv.symm ⟨S.points j, hST (S.point_mem_closedSimplex j)⟩).property.1 r)).mp
      ((hpull r).symm.trans ((mem_faceSet_iff_bary_zero T K (hST hxS)).mp hxK r hrK)) m
      (Finset.mem_univ m))).resolve_right hmr

private theorem inter_segment_of_subset {S T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hST : S.closedSimplex ⊆ T.closedSimplex) {u v : EuclideanSpace ℝ (Fin 2)}
    (huv : s(u, v) ∈ triEdgeSet T) :
    S.closedSimplex ∩ segment ℝ u v = ∅ ∨
    (∃ p, p ∈ triVertexSet S ∧ S.closedSimplex ∩ segment ℝ u v = {p}) ∨
    (∃ a b, s(a, b) ∈ triEdgeSet S ∧ S.closedSimplex ∩ segment ℝ u v = segment ℝ a b) := by
  obtain ⟨i, j, -, -, -, rfl, rfl⟩ := exists_edge_pair T huv
  obtain ⟨I, hI, hface⟩ := closedSimplex_inter_faceSet_eq_faceSet hST {i, j}
  rw [faceSet_pair_eq_segment] at hface hI
  have hlt3 : I.card < 3 := by
    by_contra hge
    have hIu := Finset.eq_univ_of_card I
      (le_antisymm (by simpa using I.card_le_univ) (not_lt.mp hge))
    have hcol : ∀ m : Fin 3, ∃ t : ℝ, S.points m = T.points i + t • (T.points j - T.points i) :=
      fun m ↦ let ⟨a, b, _, _, hab, hpt⟩ := hI m (hIu ▸ Finset.mem_univ m)
      ⟨b, by rw [← hpt, show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]; abel⟩
    obtain ⟨t₀, ht₀⟩ := hcol 0; obtain ⟨t₁, ht₁⟩ := hcol 1; obtain ⟨t₂, ht₂⟩ := hcol 2
    have hcomb := Fintype.linearIndependent_iff.mp S.linearIndependent_points_succ_sub_zero
      ![t₂ - t₀, -(t₁ - t₀)] (by
        rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Fin.succ_zero_eq_one, show (1 : Fin 2).succ = 2 from rfl, ht₀, ht₁, ht₂]; module)
    exact absurd (S.independent.injective (ht₁.trans ((show t₁ = t₀ by
      have := hcomb 1; simp at this; linarith) ▸ ht₀.symm))) (by decide)
  rw [hface]; rcases (show I.card = 0 ∨ I.card = 1 ∨ I.card = 2 by omega) with h0 | h1 | h2
  · exact Or.inl (by rw [Finset.card_eq_zero.mp h0, Affine.Simplex.faceSet_empty])
  · obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp h1
    exact Or.inr (Or.inl ⟨S.points m, point_mem_triVertexSet S m, S.faceSet_singleton m⟩)
  · obtain ⟨m₁, m₂, hne, rfl⟩ := Finset.card_eq_two.mp h2
    exact Or.inr (Or.inr ⟨S.points m₁, S.points m₂, edge_mem_triEdgeSet_of_ne S hne,
      faceSet_pair_eq_segment S m₁ m₂⟩)

private theorem refine_edge_case {κ : Type*}
    {R₁ R₂ : κ → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hR₂ : IsConformalTriangulation R₂) {k₁ k₂ : κ} {a b : EuclideanSpace ℝ (Fin 2)}
    (hab : s(a, b) ∈ triEdgeSet (R₁ k₁)) (hmatch : ∃ k₂', s(a, b) ∈ triEdgeSet (R₂ k₂')) :
    segment ℝ a b ∩ (R₂ k₂).closedSimplex = ∅ ∨
    (∃ w, w ∈ triVertexSet (R₁ k₁) ∧ w ∈ triVertexSet (R₂ k₂) ∧
      segment ℝ a b ∩ (R₂ k₂).closedSimplex = {w}) ∨
    (∃ c d, s(c, d) ∈ triEdgeSet (R₁ k₁) ∧ s(c, d) ∈ triEdgeSet (R₂ k₂) ∧
      segment ℝ a b ∩ (R₂ k₂).closedSimplex = segment ℝ c d) := by
  have hab1 := segment_subset_closedSimplex_of_mem_triEdgeSet _ hab
  obtain ⟨k₂', hk₂'⟩ := hmatch
  have hab2 := (segment_subset_closedSimplex_of_mem_triEdgeSet _ hk₂').2.2.2
  by_cases heqk : k₂' = k₂
  · subst heqk; exact Or.inr (Or.inr ⟨a, b, hab, hk₂', Set.inter_eq_left.mpr hab2⟩)
  · rw [show segment ℝ a b ∩ (R₂ k₂).closedSimplex =
        segment ℝ a b ∩ ((R₂ k₂').closedSimplex ∩ (R₂ k₂).closedSimplex) from
      Subset.antisymm (fun _ ⟨h1, h2⟩ ↦ ⟨h1, hab2 h1, h2⟩) (fun _ ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩)]
    rcases hR₂ k₂' k₂ heqk with hemp | ⟨w, hw', hw2, hw⟩ | ⟨c, d, hcd1, hcd2, hcd⟩
    · exact Or.inl (by rw [hemp, Set.inter_empty])
    · rw [hw]; by_cases hwm : w ∈ segment ℝ a b
      · obtain ⟨i, j, -, -, -, rfl, rfl⟩ := exists_edge_pair (R₂ k₂') hk₂'
        obtain ⟨m, rfl⟩ := (mem_triVertexSet_iff_exists (R₂ k₂')).mp hw'
        have hmij := (Finset.mem_insert.mp ((R₂ k₂').point_mem_faceSet_iff.mp
          (faceSet_pair_eq_segment (R₂ k₂') i j ▸ hwm))).imp id Finset.mem_singleton.mp
        exact Or.inr (Or.inl ⟨_, by rcases hmij with rfl | rfl; exacts [hab1.1, hab1.2.1], hw2,
          Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hwm)⟩)
      · exact Or.inl (Set.inter_singleton_eq_empty.mpr hwm)
    · rw [hcd]
      obtain ⟨i₁, j₁, -, hij₁, -, rfl, rfl⟩ := exists_edge_pair (R₂ k₂') hk₂'
      obtain ⟨i₂, j₂, -, hij₂, -, rfl, rfl⟩ := exists_edge_pair (R₂ k₂') hcd1
      rw [← faceSet_pair_eq_segment, ← faceSet_pair_eq_segment, faceSet_inter_faceSet]
      by_cases hK : ({i₁, j₁} : Finset (Fin 3)) = {i₂, j₂}
      · have heq : s((R₂ k₂').points i₁, (R₂ k₂').points j₁) =
            s((R₂ k₂').points i₂, (R₂ k₂').points j₂) := by
          rcases (show (i₁ = i₂ ∧ j₁ = j₂) ∨ (i₁ = j₂ ∧ j₁ = i₂) by
            revert hK; fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> decide)
            with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [rfl, Sym2.eq_swap]
        exact Or.inr (Or.inr ⟨_, _, hab, heq ▸ hcd2, by
          rw [hK, Finset.inter_self, ← hK, faceSet_pair_eq_segment]⟩)
      · obtain ⟨m, hm1, hm2, hm⟩ : ∃ m, (m = i₁ ∨ m = j₁) ∧ (m = i₂ ∨ m = j₂) ∧
            ({i₁, j₁} : Finset (Fin 3)) ∩ {i₂, j₂} = {m} := by
          revert hij₁ hij₂ hK; fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
            decide
        have hcd2' := segment_subset_closedSimplex_of_mem_triEdgeSet _ hcd2
        exact Or.inr (Or.inl ⟨(R₂ k₂').points m,
          by rcases hm1 with rfl | rfl; exacts [hab1.1, hab1.2.1],
          by rcases hm2 with rfl | rfl; exacts [hcd2'.1, hcd2'.2.1],
          by rw [hm, Affine.Simplex.faceSet_singleton]⟩)

/-- **Refinement preservation**: subdividing every macro-triangle `T t` by a conformal
triangulation `R t` inside `(T t).closedSimplex` with matching boundary sub-edges along shared
macro-edges produces a conformal triangulation `fun p : ι × κ ↦ R p.1 p.2`. -/
theorem refine_isConformalTriangulation {κ : Type*} [Fintype κ]
    {T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {R : ι → κ → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hT : IsConformalTriangulation T) (hR : ∀ t, IsConformalTriangulation (R t))
    (hsub : ∀ t k, (R t k).closedSimplex ⊆ (T t).closedSimplex)
    (hedge : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ u v, s(u, v) ∈ triEdgeSet (T t₁) → s(u, v) ∈ triEdgeSet (T t₂) →
      ∀ a b, segment ℝ a b ⊆ segment ℝ u v →
        (s(a, b) ∈ triEdges (R t₁) ↔ s(a, b) ∈ triEdges (R t₂))) :
    IsConformalTriangulation (fun p : ι × κ ↦ R p.1 p.2) := by
  rintro ⟨t₁, k₁⟩ ⟨t₂, k₂⟩ hne
  by_cases ht : t₁ = t₂
  · subst ht; exact hR t₁ k₁ k₂ (fun hk ↦ hne (congrArg (t₁, ·) hk))
  · have hIsub := Set.inter_subset_inter (hsub t₁ k₁) (hsub t₂ k₂)
    rcases hT t₁ t₂ ht with hemp | ⟨v, hv₁, hv₂, hv⟩ | ⟨u, v, huv₁, huv₂, huv⟩
    · exact Or.inl (Set.eq_empty_of_subset (hIsub.trans_eq hemp) rfl)
    · rw [hv] at hIsub; by_cases hvm : v ∈ (R t₁ k₁).closedSimplex ∩ (R t₂ k₂).closedSimplex
      · have hv_mem : ∀ {S M : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))},
            S.closedSimplex ⊆ M.closedSimplex → v ∈ triVertexSet M → v ∈ S.closedSimplex →
            v ∈ triVertexSet S := fun {S M} hSM hvM hvS ↦ by
          obtain ⟨i, rfl⟩ := (mem_triVertexSet_iff_exists M).mp hvM
          obtain ⟨I, hI, hEq⟩ := closedSimplex_inter_faceSet_eq_faceSet hSM {i}
          have hmem : M.points i ∈ S.faceSet I := hEq ▸ ⟨hvS, M.point_mem_faceSet (by simp)⟩
          rcases I.eq_empty_or_nonempty with rfl | ⟨m, hm⟩
          · exact (S.faceSet_empty ▸ hmem).elim
          · exact (by simpa [M.faceSet_singleton] using hI m hm : S.points m = _) ▸
              point_mem_triVertexSet S m
        exact Or.inr (Or.inl ⟨v, hv_mem (hsub t₁ k₁) hv₁ hvm.1, hv_mem (hsub t₂ k₂) hv₂ hvm.2,
          Subset.antisymm hIsub (Set.singleton_subset_iff.mpr hvm)⟩)
      · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦
          hvm (Set.mem_singleton_iff.mp (hIsub hx) ▸ hx))
    · have hcap : ∀ {A B C : Set (EuclideanSpace ℝ (Fin 2))}, A ∩ B ⊆ C → A ∩ B = (A ∩ C) ∩ B :=
        fun h ↦ Subset.antisymm (fun _ hx ↦ ⟨⟨hx.1, h hx⟩, hx.2⟩) (fun _ hx ↦ ⟨hx.1.1, hx.2⟩)
      have hI1 := hcap (huv ▸ hIsub)
      have hI2 := (Set.inter_comm _ _).trans (hcap (Set.inter_comm _ _ ▸ huv ▸ hIsub))
      rcases inter_segment_of_subset (hsub t₁ k₁) huv₁ with hA0 | ⟨p, hpV, hAp⟩ | ⟨a, b, hab, hAab⟩
      · exact Or.inl (by rw [hI1, hA0, Set.empty_inter])
      · rcases inter_segment_of_subset (hsub t₂ k₂) huv₂ with
          hB0 | ⟨q, hqV, hBq⟩ | ⟨c, d, hcd, hBcd⟩
        · exact Or.inl (by rw [hI2, hB0, Set.empty_inter])
        · rw [hI1, hAp]; by_cases hp2 : p ∈ (R t₂ k₂).closedSimplex
          · have hpq : p = q := Set.mem_singleton_iff.mp (hBq ▸ ⟨hp2,
              (hAp.symm ▸ Set.mem_singleton p : p ∈ (R t₁ k₁).closedSimplex ∩ segment ℝ u v).2⟩)
            exact Or.inr (Or.inl ⟨p, hpV, hpq ▸ hqV,
              Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hp2)⟩)
          · exact Or.inl (Set.singleton_inter_eq_empty.mpr hp2)
        · rw [hI2, hBcd]
          rcases refine_edge_case (hR t₁) hcd ((mem_triEdges_iff (R t₁)).mp
            ((hedge t₁ t₂ ht u v huv₁ huv₂ c d (hBcd ▸ Set.inter_subset_right)).mpr
              ((mem_triEdges_iff (R t₂)).mpr ⟨k₂, hcd⟩))) with
            h0 | ⟨w, hw2, hw1, hw⟩ | ⟨a', b', h2, h1, hseg⟩
          exacts [Or.inl h0, Or.inr (Or.inl ⟨w, hw1, hw2, hw⟩),
            Or.inr (Or.inr ⟨a', b', h1, h2, hseg⟩)]
      · rw [hI1, hAab]
        exact refine_edge_case (hR t₂) hab <| (mem_triEdges_iff (R t₂)).mp
          ((hedge t₁ t₂ ht u v huv₁ huv₂ a b (hAab ▸ Set.inter_subset_right)).mp
            ((mem_triEdges_iff (R t₁)).mpr ⟨k₁, hab⟩))

/-- Covering local refinements preserve `triDomain`. -/
theorem triDomain_refine {κ : Type*} {T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {R : ι → κ → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hcov : ∀ t, ⋃ k, (R t k).closedSimplex = (T t).closedSimplex) :
    triDomain (fun p : ι × κ ↦ R p.1 p.2) = triDomain T := by
  ext x; simp only [mem_triDomain_iff, Prod.exists]
  exact ⟨fun ⟨t, k, hx⟩ ↦ ⟨t, hcov t ▸ Set.mem_iUnion.mpr ⟨k, hx⟩⟩,
    fun ⟨t, hx⟩ ↦ let ⟨k, hk⟩ := Set.mem_iUnion.mp (hcov t ▸ hx); ⟨t, k, hk⟩⟩

end Triangulations

/-! ### 2. Analytic $C^m$ Gluing Across a Shared Edge -/

section AnalyticGluing

universe u

private theorem hasFDerivAt_piecewise_closed {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A B : Set E} (hA : IsClosed A) (hB : IsClosed B)
    {f f₁ f₂ : E → F} (hf₁ : Differentiable ℝ f₁) (hf₂ : Differentiable ℝ f₂)
    (h₁ : ∀ x ∈ A, f x = f₁ x) (h₂ : ∀ x ∈ B, f x = f₂ x) {x : E} {L : E →L[ℝ] F}
    (hL₁ : x ∈ A → L = fderiv ℝ f₁ x) (hL₂ : x ∈ B → L = fderiv ℝ f₂ x)
    (hx : x ∈ interior (A ∪ B)) : HasFDerivAt f L x := by
  by_cases hxB : x ∈ B
  · by_cases hxA : x ∈ A
    · have hd₁ : HasFDerivAt f₁ L x := (hL₁ hxA).symm ▸ (hf₁ x).hasFDerivAt
      have hd₂ : HasFDerivAt f₂ L x := (hL₂ hxB).symm ▸ (hf₂ x).hasFDerivAt
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hd₁ hd₂ ⊢
      intro c hc
      have hmem : ((fun h ↦ x + h) ⁻¹' interior (A ∪ B)) ∈ 𝓝 (0 : E) :=
        (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
          (isOpen_interior.mem_nhds (by simpa using hx : x + 0 ∈ interior (A ∪ B)))
      filter_upwards [hd₁ hc, hd₂ hc, hmem] with h hh₁ hh₂ hxh
      rcases interior_subset hxh with hA' | hB'
      · rwa [h₁ (x + h) hA', h₁ x hxA]
      · rwa [h₂ (x + h) hB', h₂ x hxB]
    · exact ((hL₂ hxB).symm ▸ (hf₂ x).hasFDerivAt).congr_of_eventuallyEq <|
        Filter.eventually_of_mem ((isOpen_interior.inter hA.isOpen_compl).mem_nhds ⟨hx, hxA⟩)
          fun y hy ↦ h₂ y ((interior_subset hy.1).resolve_left hy.2)
  · exact ((hL₁ ((interior_subset hx).resolve_right hxB)).symm ▸
      (hf₁ x).hasFDerivAt).congr_of_eventuallyEq <|
      Filter.eventually_of_mem ((isOpen_interior.inter hB.isOpen_compl).mem_nhds ⟨hx, hxB⟩)
        fun y hy ↦ h₁ y ((interior_subset hy.1).resolve_right hy.2)

/-- **General $C^m$ closed-set gluing**: if `f` agrees with `C^m` functions `f₁, f₂` on closed sets
`A, B` whose iterated Fréchet derivatives up to order `m` match on `A ∩ B`, then `f` is `C^m` on
`interior (A ∪ B)`. -/
theorem contDiffOn_of_iteratedFDeriv_eq_on_inter {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A B : Set E} (hA : IsClosed A) (hB : IsClosed B) :
    ∀ (m : ℕ) {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {f f₁ f₂ : E → F},
      ContDiff ℝ m f₁ → ContDiff ℝ m f₂ → (∀ x ∈ A, f x = f₁ x) → (∀ x ∈ B, f x = f₂ x) →
      (∀ k ≤ m, ∀ x ∈ A ∩ B, iteratedFDeriv ℝ k f₁ x = iteratedFDeriv ℝ k f₂ x) →
      ContDiffOn ℝ m f (interior (A ∪ B))
  | 0, _, _, _, _, _, _, hf₁, hf₂, h₁, h₂, _ => by
    rw [Nat.cast_zero, contDiffOn_zero]
    exact ((hf₁.continuous.continuousOn.congr h₁).union_of_isClosed
      (hf₂.continuous.continuousOn.congr h₂) hA hB).mono interior_subset
  | m + 1, F, _, _, f, f₁, f₂, hf₁, hf₂, h₁, h₂, hedge => by
    classical
    let g : E → E →L[ℝ] F := fun x ↦ if x ∈ A then fderiv ℝ f₁ x else fderiv ℝ f₂ x
    have hgA : ∀ x ∈ A, g x = fderiv ℝ f₁ x := fun x hx ↦ by simp [g, hx]
    have hgB : ∀ x ∈ B, g x = fderiv ℝ f₂ x := fun x hx ↦ by
      by_cases hxA : x ∈ A
      · simp only [g, hxA, ↓reduceIte]; ext v; simpa [iteratedFDeriv_one_apply] using
          congrArg (fun L ↦ L fun _ : Fin 1 ↦ v) (hedge 1 (by omega) x ⟨hxA, hx⟩)
      · simp [g, hxA]
    have hhas : ∀ x ∈ interior (A ∪ B), HasFDerivAt f (g x) x := fun x hx ↦
      hasFDerivAt_piecewise_closed hA hB (hf₁.differentiable (by simp))
        (hf₂.differentiable (by simp)) h₁ h₂ (hgA x) (hgB x) hx
    have hcast : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by norm_cast
    rw [hcast, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_interior]
    exact ⟨fun x hx ↦ (hhas x hx).differentiableAt.differentiableWithinAt,
      fun hω ↦ absurd hω (by simp), (contDiffOn_of_iteratedFDeriv_eq_on_inter hA hB m
        (contDiff_succ_iff_fderiv.mp (hcast ▸ hf₁)).2.2
        (contDiff_succ_iff_fderiv.mp (hcast ▸ hf₂)).2.2 hgA hgB fun k hk x hx ↦
          (continuousMultilinearCurryRightEquiv' ℝ k E F).symm.injective <| by
            simpa [iteratedFDeriv_succ_eq_comp_right] using hedge (k + 1) (by omega) x hx).congr
        fun x hx ↦ (hhas x hx).fderiv⟩

/-- **Analytic $C^m$ gluing across a shared triangle edge** `segment ℝ u v`. -/
theorem contDiffOn_of_iteratedFDeriv_eq_on_edge
    {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {u v : EuclideanSpace ℝ (Fin 2)}
    (hinter : T₁.closedSimplex ∩ T₂.closedSimplex = segment ℝ u v)
    {m : ℕ} {f f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ} (hf₁ : ContDiff ℝ m f₁)
    (hf₂ : ContDiff ℝ m f₂) (h₁ : ∀ x ∈ T₁.closedSimplex, f x = f₁ x)
    (h₂ : ∀ x ∈ T₂.closedSimplex, f x = f₂ x)
    (hedge : ∀ k ≤ m, ∀ x ∈ segment ℝ u v, iteratedFDeriv ℝ k f₁ x = iteratedFDeriv ℝ k f₂ x) :
    ContDiffOn ℝ m f (interior (T₁.closedSimplex ∪ T₂.closedSimplex)) :=
  contDiffOn_of_iteratedFDeriv_eq_on_inter T₁.isClosed_closedSimplex T₂.isClosed_closedSimplex m
    hf₁ hf₂ h₁ h₂ (fun k hk x hx ↦ hedge k hk x (hinter ▸ hx))

private theorem iteratedFDeriv_eq_on_closure_openSimplex
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) {m : ℕ} {f g : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiffOn ℝ m f U)
    (hg : ContDiff ℝ m g) (hagree : ∀ x ∈ T.openSimplex, f x = g x) {k : ℕ} (hk : k ≤ m)
    {x : EuclideanSpace ℝ (Fin 2)} (hxT : x ∈ T.closedSimplex) (hxU : x ∈ U) :
    iteratedFDeriv ℝ k f x = iteratedFDeriv ℝ k g x := by
  have hne : (𝓝[T.openSimplex ∩ U] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp <|
    mem_closure_iff.mpr fun V hV hxV ↦ by
      obtain ⟨y, hyVU, hyT⟩ :=
        mem_closure_iff.mp (T.closure_openSimplex ▸ hxT) (V ∩ U) (hV.inter hU) ⟨hxV, hxU⟩
      exact ⟨y, hyVU.1, hyT, hyVU.2⟩
  exact tendsto_nhds_unique
    ((((hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hk) hU.uniqueDiffOn).congr
      fun y hy ↦ (iteratedFDerivWithin_of_isOpen k hU hy).symm).continuousAt
        (hU.mem_nhds hxU)).tendsto.mono_left nhdsWithin_le_nhds)
    (((hg.continuous_iteratedFDeriv (by exact_mod_cast hk)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun y
        (hy : y ∈ T.openSimplex ∩ U) ↦ (Filter.EventuallyEq.iteratedFDeriv ℝ
          (h := Filter.eventually_of_mem (T.isOpen_openSimplex.mem_nhds hy.1) hagree)
          k).eq_of_nhds.symm))

/-- **Converse of analytic $C^m$ edge gluing**: iterated derivatives of `f₁, f₂` up to order `m`
coincide on `segment ℝ u v ∩ U`. -/
theorem iteratedFDeriv_eq_on_edge_of_contDiffOn
    {T₁ T₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {u v : EuclideanSpace ℝ (Fin 2)}
    (hinter : T₁.closedSimplex ∩ T₂.closedSimplex = segment ℝ u v)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) {m : ℕ}
    {f f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiffOn ℝ m f U) (hf₁ : ContDiff ℝ m f₁)
    (hf₂ : ContDiff ℝ m f₂) (h₁ : ∀ x ∈ T₁.openSimplex, f x = f₁ x)
    (h₂ : ∀ x ∈ T₂.openSimplex, f x = f₂ x) :
    ∀ k ≤ m, ∀ x ∈ segment ℝ u v ∩ U, iteratedFDeriv ℝ k f₁ x = iteratedFDeriv ℝ k f₂ x :=
  fun _ hk _ ⟨hxseg, hxU⟩ ↦
    (iteratedFDeriv_eq_on_closure_openSimplex hU hf hf₁ h₁ hk (hinter.symm ▸ hxseg).1
      hxU).symm.trans
      (iteratedFDeriv_eq_on_closure_openSimplex hU hf hf₂ h₂ hk (hinter.symm ▸ hxseg).2 hxU)

end AnalyticGluing

/-! ### 3. General Vertex–Edge Hermite Macro-Element Assembly -/

section MacroAssembly

variable {ι : Type*} [Fintype ι] {kV kE : ℕ}
variable (T : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
variable (S : ι → Submodule ℝ (EuclideanSpace ℝ (Fin 2) → ℝ))
variable (ΦV : ∀ v ∈ triVertices T, (EuclideanSpace ℝ (Fin 2) → ℝ) →ₗ[ℝ] (Fin kV → ℝ))
variable (ΦE : ∀ e ∈ triEdges T, (EuclideanSpace ℝ (Fin 2) → ℝ) →ₗ[ℝ] (Fin kE → ℝ))

/-- The local vertex–edge DOF evaluation map on triangle `t`. -/
noncomputable def localDofMap (t : ι) :
    S t →ₗ[ℝ] (Fin 3 → Fin kV → ℝ) × (Fin 3 → Fin kE → ℝ) where
  toFun f := (fun i ↦ ΦV ((T t).points i) (point_mem_triVertices T t i) f.val,
    fun i ↦ ΦE s((T t).points i, (T t).points (i + 1)) (edge_mem_triEdges T t i) f.val)
  map_add' _ _ := by ext _ _ <;> simp
  map_smul' _ _ := by ext _ _ <;> simp

@[simp, grind =]
theorem localDofMap_apply_fst (t : ι) (f : S t) (i : Fin 3) :
    (localDofMap T S ΦV ΦE t f).1 i = ΦV ((T t).points i) (point_mem_triVertices T t i) f.val := rfl

@[simp, grind =]
theorem localDofMap_apply_snd (t : ι) (f : S t) (i : Fin 3) :
    (localDofMap T S ΦV ΦE t f).2 i =
      ΦE s((T t).points i, (T t).points (i + 1)) (edge_mem_triEdges T t i) f.val := rfl

/-- Global conforming macro-element space of tuples `s : ∀ t, S t` with matching shared DOFs. -/
noncomputable def globalMacroSpace : Submodule ℝ (∀ t : ι, S t) where
  carrier := {s |
    (∀ t₁ t₂ v (hv : v ∈ triVertices T), v ∈ triVertexSet (T t₁) → v ∈ triVertexSet (T t₂) →
      ΦV v hv (s t₁).val = ΦV v hv (s t₂).val) ∧
    (∀ t₁ t₂ e (he : e ∈ triEdges T), e ∈ triEdgeSet (T t₁) → e ∈ triEdgeSet (T t₂) →
      ΦE e he (s t₁).val = ΦE e he (s t₂).val)}
  zero_mem' := ⟨fun _ _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ _ ↦ by simp⟩
  add_mem' ha hb := ⟨fun t₁ t₂ v hv h₁ h₂ ↦ by simp [ha.1 t₁ t₂ v hv h₁ h₂, hb.1 t₁ t₂ v hv h₁ h₂],
    fun t₁ t₂ e he h₁ h₂ ↦ by simp [ha.2 t₁ t₂ e he h₁ h₂, hb.2 t₁ t₂ e he h₁ h₂]⟩
  smul_mem' _ _ ha := ⟨fun t₁ t₂ v hv h₁ h₂ ↦ by simp [ha.1 t₁ t₂ v hv h₁ h₂],
    fun t₁ t₂ e he h₁ h₂ ↦ by simp [ha.2 t₁ t₂ e he h₁ h₂]⟩

@[simp, grind =]
theorem mem_globalMacroSpace_iff {s : ∀ t : ι, S t} :
    s ∈ globalMacroSpace T S ΦV ΦE ↔
      (∀ t₁ t₂ v (hv : v ∈ triVertices T), v ∈ triVertexSet (T t₁) → v ∈ triVertexSet (T t₂) →
        ΦV v hv (s t₁).val = ΦV v hv (s t₂).val) ∧
      (∀ t₁ t₂ e (he : e ∈ triEdges T), e ∈ triEdgeSet (T t₁) → e ∈ triEdgeSet (T t₂) →
        ΦE e he (s t₁).val = ΦE e he (s t₂).val) := Iff.rfl

/-- **Main Vertex–Edge Macro-Element Assembly Equivalence**: if every local DOF map is bijective,
`globalMacroSpace` is linearly equivalent to global vertex and edge DOF arrays. -/
noncomputable def globalMacroEquiv
    (hbij : ∀ t : ι, Function.Bijective (localDofMap T S ΦV ΦE t)) :
    globalMacroSpace T S ΦV ΦE ≃ₗ[ℝ]
      (triVertices T → Fin kV → ℝ) × (triEdges T → Fin kE → ℝ) := by
  let locE t := LinearEquiv.ofBijective (localDofMap T S ΦV ΦE t) (hbij t)
  let pickV (v : triVertices T) := Classical.choose ((mem_triVertices_iff T).mp v.property)
  have hpickV := fun v : triVertices T ↦ Classical.choose_spec
      ((mem_triVertices_iff T).mp v.property)
  let pickE (e : triEdges T) := Classical.choose ((mem_triEdges_iff T).mp e.property)
  have hpickE := fun e : triEdges T ↦ Classical.choose_spec ((mem_triEdges_iff T).mp e.property)
  let invT (d : (triVertices T → Fin kV → ℝ) × (triEdges T → Fin kE → ℝ)) (t : ι) : S t :=
    (locE t).symm (fun i ↦ d.1 ⟨(T t).points i, point_mem_triVertices T t i⟩,
      fun i ↦ d.2 ⟨s((T t).points i, (T t).points (i + 1)), edge_mem_triEdges T t i⟩)
  have hinvV : ∀ d t v (hv : v ∈ triVertices T), v ∈ triVertexSet (T t) →
      ΦV v hv (invT d t).val = d.1 ⟨v, hv⟩ := fun d t v hv hvt ↦ by
    obtain ⟨i, rfl⟩ := (mem_triVertexSet_iff_exists (T t)).mp hvt
    exact congrFun (congrArg Prod.fst ((locE t).apply_symm_apply _)) i
  have hinvE : ∀ d t e (he : e ∈ triEdges T), e ∈ triEdgeSet (T t) →
      ΦE e he (invT d t).val = d.2 ⟨e, he⟩ := fun d t e he het ↦ by
    obtain ⟨i, rfl⟩ := (mem_triEdgeSet_iff_exists (T t)).mp het
    exact congrFun (congrArg Prod.snd ((locE t).apply_symm_apply _)) i
  exact
    { toFun := fun s ↦ (fun v ↦ ΦV v.val v.property (s.val
        (pickV v)).val, fun e ↦ ΦE e.val e.property (s.val (pickE e)).val)
      map_add' := fun _ _ ↦ by ext _ _ <;> simp
      map_smul' := fun _ _ ↦ by ext _ _ <;> simp
      invFun := fun d ↦ ⟨invT d,
        ⟨fun t₁ t₂ v hv h₁ h₂ ↦ (hinvV d t₁ v hv h₁).trans (hinvV d t₂ v hv h₂).symm,
         fun t₁ t₂ e he h₁ h₂ ↦ (hinvE d t₁ e he h₁).trans (hinvE d t₂ e he h₂).symm⟩⟩
      left_inv := fun s ↦ Subtype.ext <| funext fun t ↦ (hbij t).1 <| Prod.ext
        (funext fun i ↦ (hinvV _ t _ _ (point_mem_triVertexSet (T t) i)).trans
          (s.property.1 _ t _ _ (hpickV _) (point_mem_triVertexSet (T t) i)))
        (funext fun i ↦ (hinvE _ t _ _ (edge_mem_triEdgeSet (T t) i)).trans
          (s.property.2 _ t _ _ (hpickE _) (edge_mem_triEdgeSet (T t) i)))
      right_inv := fun d ↦ Prod.ext (funext fun v ↦ hinvV d (pickV v) v.val v.property (hpickV v))
        (funext fun e ↦ hinvE d (pickE e) e.val e.property (hpickE e)) }

/-- Vertex DOF evaluation of `globalMacroEquiv` coincides with `ΦV` on any incident triangle `t`. -/
theorem globalMacroEquiv_apply_fst (hbij : ∀ t : ι, Function.Bijective (localDofMap T S ΦV ΦE t))
    (s : globalMacroSpace T S ΦV ΦE) (v : triVertices T) {t : ι} (ht : v.val ∈ triVertexSet (T t)) :
    (globalMacroEquiv T S ΦV ΦE hbij s).1 v = ΦV v.val v.property (s.val t).val :=
  s.property.1 _ t v.val v.property (Classical.choose_spec
      ((mem_triVertices_iff T).mp v.property)) ht

/-- Edge DOF evaluation of `globalMacroEquiv` coincides with `ΦE` on any incident triangle `t`. -/
theorem globalMacroEquiv_apply_snd (hbij : ∀ t : ι, Function.Bijective (localDofMap T S ΦV ΦE t))
    (s : globalMacroSpace T S ΦV ΦE) (e : triEdges T) {t : ι} (ht : e.val ∈ triEdgeSet (T t)) :
    (globalMacroEquiv T S ΦV ΦE hbij s).2 e = ΦE e.val e.property (s.val t).val :=
  s.property.2 _ t e.val e.property (Classical.choose_spec ((mem_triEdges_iff T).mp e.property)) ht

/-- **Main Vertex–Edge Macro-Element Dimension Formula**:
$\dim \mathcal{S} = k_V |\mathcal{V}| + k_E |\mathcal{E}|$. -/
theorem finrank_globalMacroSpace (hbij : ∀ t : ι, Function.Bijective (localDofMap T S ΦV ΦE t)) :
    Module.finrank ℝ (globalMacroSpace T S ΦV ΦE) =
      kV * (triVertices T).card + kE * (triEdges T).card := by
  rw [(globalMacroEquiv T S ΦV ΦE hbij).finrank_eq, Module.finrank_prod]
  simp [Module.finrank_pi_fintype, mul_comm]

section FunGluing

variable (G : Submodule ℝ (triDomain T → ℝ))
variable (huniq : ∀ t (f₁ f₂ : S t), (∀ x ∈ (T t).closedSimplex, f₁.val x = f₂.val x) → f₁ = f₂)
variable (hmem : ∀ g : triDomain T → ℝ, g ∈ G ↔ ∃ s ∈ globalMacroSpace T S ΦV ΦE,
  ∀ t x (hx : x ∈ (T t).closedSimplex), g ⟨x, Set.mem_iUnion.mpr ⟨t, hx⟩⟩ = (s t).val x)
variable (hglue : ∀ s ∈ globalMacroSpace T S ΦV ΦE, ∀ t₁ t₂ x,
  x ∈ (T t₁).closedSimplex → x ∈ (T t₂).closedSimplex → (s t₁).val x = (s t₂).val x)

/-- **Function-space gluing isomorphism** identifying `G` with `globalMacroSpace T S ΦV ΦE`. -/
noncomputable def globalMacroFunEquiv : G ≃ₗ[ℝ] globalMacroSpace T S ΦV ΦE :=
  let toF (g : G) := Classical.choose ((hmem g.val).mp g.property)
  let htoF (g : G) := Classical.choose_spec ((hmem g.val).mp g.property)
  let pick (x : triDomain T) := Classical.choose (Set.mem_iUnion.mp x.property)
  let hpick (x : triDomain T) := Classical.choose_spec (Set.mem_iUnion.mp x.property)
  let invF (s : globalMacroSpace T S ΦV ΦE) : G :=
    ⟨fun x ↦ (s.val (pick x)).val x.val, (hmem _).mpr ⟨s.val, s.property, fun t x hx ↦
      hglue s.val s.property _ t x (hpick ⟨x, Set.mem_iUnion.mpr ⟨t, hx⟩⟩) hx⟩⟩
  { toFun := fun g ↦ ⟨toF g, (htoF g).1⟩
    map_add' := fun g₁ g₂ ↦ Subtype.ext <| funext fun t ↦ huniq t _ _ fun x hx ↦
      ((htoF (g₁ + g₂)).2 t x hx).symm.trans
        (congrArg₂ (· + ·) ((htoF g₁).2 t x hx) ((htoF g₂).2 t x hx))
    map_smul' := fun c g ↦ Subtype.ext <| funext fun t ↦ huniq t _ _ fun x hx ↦
      ((htoF (c • g)).2 t x hx).symm.trans (congrArg (c * ·) ((htoF g).2 t x hx))
    invFun := invF
    left_inv := fun g ↦ Subtype.ext <| funext fun x ↦ let ⟨t, ht⟩ := Set.mem_iUnion.mp x.property
      (hglue _ (htoF g).1 _ t x.val (hpick x) ht).trans ((htoF g).2 t x.val ht).symm
    right_inv := fun s ↦ Subtype.ext <| funext fun t ↦ huniq t _ _ fun x hx ↦
      ((htoF (invF s)).2 t x hx).symm.trans
        (hglue s.val s.property _ t x (hpick ⟨x, Set.mem_iUnion.mpr ⟨t, hx⟩⟩) hx) }

@[simp, grind =]
theorem globalMacroFunEquiv_apply_val (g : G) (t : ι) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (T t).closedSimplex) :
    ((globalMacroFunEquiv T S ΦV ΦE G huniq hmem hglue g).val t).val x =
      g.val ⟨x, Set.mem_iUnion.mpr ⟨t, hx⟩⟩ :=
  ((Classical.choose_spec ((hmem g.val).mp g.property)).2 t x hx).symm

include huniq hmem hglue in
/-- Dimension formula for a global conforming macro-element function space `G`. -/
theorem finrank_globalMacroFun (hbij : ∀ t : ι, Function.Bijective (localDofMap T S ΦV ΦE t)) :
    Module.finrank ℝ G = kV * (triVertices T).card + kE * (triEdges T).card := by
  rw [(globalMacroFunEquiv T S ΦV ΦE G huniq hmem hglue).finrank_eq,
    finrank_globalMacroSpace T S ΦV ΦE hbij]

end FunGluing

end MacroAssembly

/-! ### 4. Univariate Hermite Edge-Determination Lemma -/

section UnivariateHermite

/-- A polynomial over a characteristic-zero field of `natDegree ≤ d` whose derivatives up to order
`a` vanish at `x₀` and up to order `b` vanish at `x₁` (`x₀ ≠ x₁`) with `d < a + b + 2` is zero. -/
theorem poly_eq_zero_of_two_point_derivs {K : Type*} [Field K] [CharZero K]
    {x₀ x₁ : K} (hne : x₀ ≠ x₁) {p : Polynomial K} {d a b : ℕ}
    (hdeg : p.natDegree ≤ d) (hd : d < a + b + 2)
    (h₀ : ∀ k ≤ a, (Polynomial.derivative^[k] p).eval x₀ = 0)
    (h₁ : ∀ k ≤ b, (Polynomial.derivative^[k] p).eval x₁ = 0) : p = 0 := by
  classical
  by_contra hp
  have hm₀ := Polynomial.lt_rootMultiplicity_of_isRoot_iterate_derivative hp h₀
  have hm₁ := Polynomial.lt_rootMultiplicity_of_isRoot_iterate_derivative hp h₁
  have hle := (Multiset.card_le_card (Multiset.le_iff_count.mpr fun x ↦ by
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    split_ifs <;> simp_all : Multiset.replicate (p.roots.count x₀) x₀ +
      Multiset.replicate (p.roots.count x₁) x₁ ≤ p.roots)).trans (Polynomial.card_roots' p)
  simp only [Multiset.card_add, Multiset.card_replicate, Polynomial.count_roots] at hle; omega

/-- **Univariate Hermite edge-determination lemma**: a real polynomial `p` of `natDegree ≤ d`
whose derivatives up to order `a` vanish at `0` and up to order `b` vanish at `1` with
`d < a + b + 2` is zero. -/
theorem poly_eq_zero_of_endpoint_derivs {p : Polynomial ℝ} {d a b : ℕ}
    (hdeg : p.natDegree ≤ d) (hd : d < a + b + 2)
    (h₀ : ∀ k ≤ a, (Polynomial.derivative^[k] p).eval 0 = 0)
    (h₁ : ∀ k ≤ b, (Polynomial.derivative^[k] p).eval 1 = 0) : p = 0 :=
  poly_eq_zero_of_two_point_derivs (zero_ne_one : (0 : ℝ) ≠ 1) hdeg hd h₀ h₁

end UnivariateHermite

/-! ### 5. `[Nontrivial]` Witnesses -/

section Witnesses

private abbrev v2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]

/-- Three planar points with nonzero $2 \times 2$ edge determinant have linearly independent edge
vectors from `p 0`. -/
theorem linearIndependent_sub_zero_fin2 (p : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (hdet : (p 1 0 - p 0 0) * (p 2 1 - p 0 1) - (p 1 1 - p 0 1) * (p 2 0 - p 0 0) ≠ 0) :
    LinearIndependent ℝ (fun i : Fin 2 ↦ p i.succ - p 0) := Fintype.linearIndependent_iff.mpr
  fun c hc i ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp hc) 0; have h1 := congrFun (congrArg WithLp.ofLp hc) 1
    simp only [Fin.sum_univ_two, Fin.succ_zero_eq_one, show (1 : Fin 2).succ = 2 from rfl,
      PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul] at h0 h1
    fin_cases i
    · exact (mul_eq_zero.mp (show _ * c 0 = 0 by
        linear_combination (p 2 1 - p 0 1) * h0 - (p 2 0 - p 0 0) * h1)).resolve_left hdet
    · exact (mul_eq_zero.mp (show _ * c 1 = 0 by
        linear_combination -(p 1 1 - p 0 1) * h0 + (p 1 0 - p 0 0) * h1)).resolve_left hdet

/-- Standard two-triangle conformal triangulation of $[0,1]^2$ split along $[(0,0),(1,1)]$. -/
noncomputable def stdSquareTriangulation : Fin 2 → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))
  | 0 => Affine.Simplex.ofLinearIndependentSubZero
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1]]
      (linearIndependent_sub_zero_fin2 _ (by simp))
  | 1 => Affine.Simplex.ofLinearIndependentSubZero
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, 1]]
      (linearIndependent_sub_zero_fin2 _ (by simp))

/-- The standard two-triangle unit-square triangulation is conformal. -/
theorem isConformalTriangulation_stdSquareTriangulation :
    IsConformalTriangulation stdSquareTriangulation := by
  have he0 : s(v2 0 0, v2 1 1) ∈ triEdgeSet (stdSquareTriangulation 0) := by
    rw [mem_triEdgeSet_iff]; right; right; simp [stdSquareTriangulation, v2, Sym2.eq_swap]
  have he1 : s(v2 0 0, v2 1 1) ∈ triEdgeSet (stdSquareTriangulation 1) := by
    rw [mem_triEdgeSet_iff]; left; simp [stdSquareTriangulation, v2]
  have hinter : (stdSquareTriangulation 0).closedSimplex ∩
      (stdSquareTriangulation 1).closedSimplex = segment ℝ (v2 0 0) (v2 1 1) := by
    refine Subset.antisymm (fun z ⟨hz0, hz1⟩ ↦ ?_)
      (Set.subset_inter (segment_subset_closedSimplex_of_mem_triEdgeSet _ he0).2.2.2
        (segment_subset_closedSimplex_of_mem_triEdgeSet _ he1).2.2.2)
    obtain ⟨α, hα0, hα1, rfl⟩ := (Affine.Simplex.mem_closedSimplex_iff _).mp hz0
    obtain ⟨β, hβ0, _, hβz⟩ := (Affine.Simplex.mem_closedSimplex_iff _).mp hz1
    have hx := congrFun (congrArg WithLp.ofLp hβz) 0
    have hy := congrFun (congrArg WithLp.ofLp hβz) 1
    rw [Fin.sum_univ_three] at hα1; rw [Fin.sum_univ_three, Fin.sum_univ_three] at hx hy
    simp only [stdSquareTriangulation, Affine.Simplex.ofLinearIndependentSubZero_points,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one, zero_add,
      add_zero] at hx hy
    rw [segment_eq_image]; refine ⟨α 2, ⟨hα0 2, by linarith [hα0 0, hα0 1]⟩, ?_⟩
    ext i; fin_cases i <;> simp [v2, Fin.sum_univ_three, stdSquareTriangulation]
    linarith [hα0 1, hβ0 2]
  intro t₁ t₂ hne; right; right
  rcases (show t₁ = 0 ∨ t₁ = 1 by omega) with rfl | rfl <;>
    rcases (show t₂ = 0 ∨ t₂ = 1 by omega) with rfl | rfl
  exacts [absurd rfl hne, ⟨_, _, he0, he1, hinter⟩,
    ⟨_, _, he1, he0, (Set.inter_comm _ _).trans hinter⟩, absurd rfl hne]

/-- `stdSquareTriangulation` has exactly 4 vertices. -/
theorem card_triVertices_stdSquareTriangulation :
    (triVertices stdSquareTriangulation).card = 4 := by
  have hset : triVertices stdSquareTriangulation = {v2 0 0, v2 1 0, v2 1 1, v2 0 1} := by
    ext v; simp only [mem_triVertices_iff, Fin.exists_fin_two, mem_triVertexSet_iff,
      Finset.mem_insert, Finset.mem_singleton, stdSquareTriangulation, v2,
      Affine.Simplex.ofLinearIndependentSubZero_points, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; tauto
  rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [v2]

/-- `stdSquareTriangulation` has exactly 5 edges. -/
theorem card_triEdges_stdSquareTriangulation : (triEdges stdSquareTriangulation).card = 5 := by
  have hset : triEdges stdSquareTriangulation = {s(v2 0 0, v2 1 0), s(v2 1 0, v2 1 1),
      s(v2 1 1, v2 0 0), s(v2 1 1, v2 0 1), s(v2 0 1, v2 0 0)} := by
    ext e; simp only [mem_triEdges_iff, Fin.exists_fin_two, mem_triEdgeSet_iff, Finset.mem_insert,
      Finset.mem_singleton, stdSquareTriangulation, v2,
      Affine.Simplex.ofLinearIndependentSubZero_points, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hsw : (e = s(WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 1])) ↔
        (e = s(WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, 0])) := by rw [Sym2.eq_swap]
    tauto
  rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [v2]

/-- Non-conformal two-triangle T-junction configuration meeting along `[(0,0), (1/2,0)]`. -/
noncomputable def tJunctionTriangulation : Fin 2 → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))
  | 0 => Affine.Simplex.ofLinearIndependentSubZero
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
      (linearIndependent_sub_zero_fin2 _ (by simp))
  | 1 => Affine.Simplex.ofLinearIndependentSubZero
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1 / 2, 0], WithLp.toLp 2 ![0, -1]]
      (linearIndependent_sub_zero_fin2 _ (by simp))

/-- The T-junction configuration is not a conformal triangulation. -/
theorem not_isConformalTriangulation_tJunction :
    ¬ IsConformalTriangulation tJunctionTriangulation := fun hconf ↦ by
  let T0 := tJunctionTriangulation 0; let T1 := tJunctionTriangulation 1
  have h00 : v2 0 0 ∈ T0.closedSimplex ∩ T1.closedSimplex :=
    ⟨T0.point_mem_closedSimplex 0, T1.point_mem_closedSimplex 0⟩
  have hhalf : v2 (1 / 2) 0 ∈ T0.closedSimplex ∩ T1.closedSimplex :=
    ⟨(Affine.Simplex.mem_closedSimplex_iff _).mpr ⟨![1 / 2, 1 / 2, 0],
      fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_three]; norm_num,
      by ext i; fin_cases i <;> simp [T0, Fin.sum_univ_three, tJunctionTriangulation]⟩,
      T1.point_mem_closedSimplex 1⟩
  have hbd : ∀ z ∈ T1.closedSimplex, z 0 ≤ 1 / 2 ∧ z 1 ≤ 0 := by
    rintro z hz; obtain ⟨α, hα0, hα1, rfl⟩ := (Affine.Simplex.mem_closedSimplex_iff _).mp hz
    rw [Fin.sum_univ_three] at hα1 ⊢
    simp only [T1, tJunctionTriangulation, Affine.Simplex.ofLinearIndependentSubZero_points,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_add, add_zero]
    exact ⟨by linarith [hα0 0, hα0 1, hα0 2], by linarith [hα0 2]⟩
  rcases hconf 0 1 (by decide) with hemp | ⟨v, -, -, hv⟩ | ⟨u, v, huv0, -, huv⟩
  · rw [hemp] at h00; exact h00
  · have hEq := (Set.mem_singleton_iff.mp (hv ▸ h00)).trans
      (Set.mem_singleton_iff.mp (hv ▸ hhalf)).symm
    have : (0 : ℝ) = 1 / 2 := by simpa [v2] using congrFun (congrArg WithLp.ofLp hEq) 0
    norm_num at this
  · rw [mem_triEdgeSet_iff] at huv0
    have hsub : segment ℝ u v ⊆ T1.closedSimplex := huv ▸ Set.inter_subset_right
    have h10 : v2 1 0 ∉ T1.closedSimplex := fun h ↦ by have := (hbd _ h).1; norm_num [v2] at this
    have h01 : v2 0 1 ∉ T1.closedSimplex := fun h ↦ by have := (hbd _ h).2; norm_num [v2] at this
    rcases huv0 with h | h | h <;> rw [Sym2.eq_iff] at h <;>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact h10 (hsub (left_mem_segment ℝ _ _)) | exact h10 (hsub (right_mem_segment ℝ _ _))
            | exact h01 (hsub (left_mem_segment ℝ _ _)) | exact h01 (hsub (right_mem_segment ℝ _ _))

/-- The space of affine-linear ($P_1$) real functions on $\mathbb{R}^2$. -/
def p1AffineSubmodule : Submodule ℝ (EuclideanSpace ℝ (Fin 2) → ℝ) where
  carrier := {f | ∃ a b c : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), f x = a + b * x 0 + c * x 1}
  zero_mem' := ⟨0, 0, 0, fun _ ↦ by simp⟩
  add_mem' := fun ⟨a₁, b₁, c₁, h₁⟩ ⟨a₂, b₂, c₂, h₂⟩ ↦
    ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, fun x ↦ by simp [h₁ x, h₂ x]; ring⟩
  smul_mem' := fun r _ ⟨a, b, c, h⟩ ↦ ⟨r * a, r * b, r * c, fun x ↦ by simp [h x]; ring⟩

@[simp, grind =]
theorem mem_p1AffineSubmodule_iff {f : EuclideanSpace ℝ (Fin 2) → ℝ} :
    f ∈ p1AffineSubmodule ↔
      ∃ a b c : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), f x = a + b * x 0 + c * x 1 := Iff.rfl

private theorem p1_bijective_of_det (p : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (hdet : (p 1 0 - p 0 0) * (p 2 1 - p 0 1) - (p 1 1 - p 0 1) * (p 2 0 - p 0 0) ≠ 0) :
    Function.Bijective (fun f : p1AffineSubmodule ↦
      ((fun i : Fin 3 ↦ fun _ : Fin 1 ↦ f.val (p i)), (fun _ : Fin 3 ↦ (0 : Fin 0 → ℝ)))) := by
  set D := (p 1 0 - p 0 0) * (p 2 1 - p 0 1) - (p 1 1 - p 0 1) * (p 2 0 - p 0 0)
  refine ⟨fun f g hfg ↦ ?_, fun d ↦ ?_⟩
  · obtain ⟨a₁, b₁, c₁, hf⟩ := f.property; obtain ⟨a₂, b₂, c₂, hg⟩ := g.property
    have hv : ∀ i : Fin 3, a₁ + b₁ * p i 0 + c₁ * p i 1 = a₂ + b₂ * p i 0 + c₂ * p i 1 :=
      fun i ↦ by simpa [hf, hg] using congrFun (congrFun (congrArg Prod.fst hfg) i) 0
    have hb : b₁ = b₂ := sub_eq_zero.mp <| (mul_eq_zero.mp (show D * (b₁ - b₂) = 0 by
      linear_combination (p 2 1 - p 0 1) * (hv 1 - hv 0) -
        (p 1 1 - p 0 1) * (hv 2 - hv 0))).resolve_left hdet
    have hc : c₁ = c₂ := sub_eq_zero.mp <| (mul_eq_zero.mp (show D * (c₁ - c₂) = 0 by
      linear_combination (p 1 0 - p 0 0) * (hv 2 - hv 0) -
        (p 2 0 - p 0 0) * (hv 1 - hv 0))).resolve_left hdet
    have ha : a₁ = a₂ := by have := hv 0; subst hb hc; linarith
    exact Subtype.ext <| funext fun x ↦ by rw [hf x, hg x, ha, hb, hc]
  · set b := ((d.1 1 0 - d.1 0 0) * (p 2 1 - p 0 1) - (d.1 2 0 - d.1 0 0) * (p 1 1 - p 0 1)) / D
    set c := ((p 1 0 - p 0 0) * (d.1 2 0 - d.1 0 0) - (p 2 0 - p 0 0) * (d.1 1 0 - d.1 0 0)) / D
    set a := d.1 0 0 - b * p 0 0 - c * p 0 1
    refine ⟨⟨fun x ↦ a + b * x 0 + c * x 1, ⟨a, b, c, fun _ ↦ rfl⟩⟩, Prod.ext (by
      ext i j; rcases (show j = 0 by omega) with rfl
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
        (simp only [a, b, c]; field_simp [hdet]; simp only [D]; ring)) (by ext i j; exact j.elim0)⟩

/-- Concrete $P_1$ assembly witness on `stdSquareTriangulation`: $k_V = 1$, $k_E = 0$,
$\dim = 1 \cdot 4 + 0 \cdot 5 = 4$. -/
theorem finrank_p1_stdSquareTriangulation :
    let ΦV : ∀ v ∈ triVertices stdSquareTriangulation,
        (EuclideanSpace ℝ (Fin 2) → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) :=
      fun v _ ↦ ⟨⟨fun f _ ↦ f v, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    let ΦE : ∀ e ∈ triEdges stdSquareTriangulation,
        (EuclideanSpace ℝ (Fin 2) → ℝ) →ₗ[ℝ] (Fin 0 → ℝ) := fun _ _ ↦ 0
    Module.finrank ℝ
      (globalMacroSpace stdSquareTriangulation (fun _ ↦ p1AffineSubmodule) ΦV ΦE) = 4 := by
  intro ΦV ΦE
  have hbij : ∀ t : Fin 2, Function.Bijective
      (localDofMap stdSquareTriangulation (fun _ ↦ p1AffineSubmodule) ΦV ΦE t) := fun t ↦ by
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · exact p1_bijective_of_det _ (by simp [stdSquareTriangulation])
    · exact p1_bijective_of_det _ (by simp [stdSquareTriangulation])
  rw [finrank_globalMacroSpace stdSquareTriangulation (fun _ ↦ p1AffineSubmodule) ΦV ΦE hbij,
    card_triVertices_stdSquareTriangulation, card_triEdges_stdSquareTriangulation]

end Witnesses

end SimplexSpline

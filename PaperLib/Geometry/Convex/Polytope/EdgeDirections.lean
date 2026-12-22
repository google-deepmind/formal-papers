module

public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Strict.Extreme

/-!
# Edge-Direction Structure and Vertex Minimality of Convex Polytopes

This module develops the geometric edge-direction and vertex-minimality theory for compact convex
polytopes $P \subset E$ in a finite-dimensional real inner product space $E$, building on
`Convex.IsPolytope`, `Convex.IsEdge`, `Convex.supportFaceSet`, and
`VariationalAnalysis.convexNormalCone`:

- **Edges and unit edge directions**: `Convex.polytopeEdgeDirs P` (the set of all unit vectors
  $e \in E$ parallel to some $1$-face/edge of $P$) and `Convex.vertexEdgeDirs P v` (the set of
  unit edge directions $\frac{v' - v}{\|v' - v\|}$ pointing from a vertex $v$ to its adjacent
  vertices $v'$ along edges of $P$).
- **Two-vertex characterization of edges**: every $1$-face ($1$-dimensional face) $F$ of a convex
  polytope $P$ is a closed segment $\mathrm{segment}_{\mathbb{R}}(v, v')$ between two distinct
  vertices $v, v' \in \mathrm{ext}(P)$.
- **Finiteness of edge directions**: `Convex.IsPolytope.finite_polytopeEdgeDirs` and
  `Convex.IsPolytope.finite_vertexEdgeDirs`.
- **Vertex tangent-cone / edge-cone generation**:
  for every vertex $v \in \mathrm{ext}(P)$ and every point $u \in P$, the displacement $u - v$
  lies in the nonnegative conical hull of `Convex.vertexEdgeDirs P v` (every point of $P$ is a
  vertex plus a nonnegative combination of adjacent-edge vectors).
- **Strict vertex optimality from positive edge inner products**: if a direction $\sigma \in E$
  satisfies $\langle \sigma, e \rangle > 0$ for every $e \in E(v)$, then $\langle \sigma, u - v
  \rangle > 0$ for every $u \in P \setminus \{v\}$, so $v$ is the unique solution of the normal
  cone inclusion $0 \in \sigma + N_P(u)$.
- **Quantitative edge-margin vertex-minimality bound**: if $\langle \sigma, e \rangle \ge \delta$
  for every $e \in E(v)$ (with $\delta \ge 0$), then
  $\langle \sigma, u - v \rangle \ge c_P \delta \|u - v\|$ for all $u \in P$, with an explicit
  positive geometric constant $c_P > 0$ depending only on the polytope $P$.

## Main declarations

- `Convex.AreAdjacentVertices`, `Convex.areAdjacentVertices_def`,
  `Convex.areAdjacentVertices_iff`, `Convex.vertexEdgeDirs`, `Convex.vertexEdgeDirs_def`,
  `Convex.mem_vertexEdgeDirs_iff`, `Convex.polytopeEdgeDirs`, `Convex.polytopeEdgeDirs_def`,
  `Convex.mem_polytopeEdgeDirs_iff`.
- `Convex.IsPolytope.isEdge_iff_exists_segment`, `Convex.IsPolytope.finite_polytopeEdgeDirs`,
  `Convex.IsPolytope.finite_vertexEdgeDirs`, `Convex.vertexEdgeDirs_subset_polytopeEdgeDirs`.
- `Convex.IsPolytope.exists_nonneg_sum_vertexEdgeDirs`,
  `Convex.IsPolytope.inner_pos_of_forall_vertexEdgeDirs_pos`,
  `Convex.IsPolytope.eq_of_neg_mem_convexNormalCone_of_forall_vertexEdgeDirs_pos`,
  `Convex.IsPolytope.exists_pos_inner_ge_mul_norm_sub_of_forall_vertexEdgeDirs_ge`.
- `Convex.IsPolytope.exists_edge_mem_of_not_singleton_supportFaceSet`.
- `Convex.vertexEdgeDirs_Icc_zero_one_zero` and `Convex.polytopeEdgeDirs_Icc_zero_one`:
  concrete witnesses on $[0, 1] \subset \mathbb{R}$.

## References

* Alberto Domínguez Corella, Vladimir Veliov, *Hölder regularity in bang-bang type affine
  optimal control problems*, arXiv:2511.14459 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise RealInnerProductSpace

namespace Convex

section EdgeDefinitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two points `v` and `v'` are **adjacent vertices** of a set `P` if they are distinct extreme
points of `P` whose closed segment `segment ℝ v v'` is a face (hence an edge) of `P`. -/
def AreAdjacentVertices (P : Set E) (v v' : E) : Prop :=
  v ∈ P.extremePoints ℝ ∧ v' ∈ P.extremePoints ℝ ∧ v ≠ v' ∧ IsFace P (segment ℝ v v')

/-- Definitional unfolding of `Convex.AreAdjacentVertices`. -/
theorem areAdjacentVertices_def (P : Set E) (v v' : E) :
    AreAdjacentVertices P v v' =
      (v ∈ P.extremePoints ℝ ∧ v' ∈ P.extremePoints ℝ ∧ v ≠ v' ∧ IsFace P (segment ℝ v v')) := rfl

/-- Characterization of `Convex.AreAdjacentVertices`. -/
@[simp, grind =]
theorem areAdjacentVertices_iff {P : Set E} {v v' : E} :
    AreAdjacentVertices P v v' ↔
      v ∈ P.extremePoints ℝ ∧ v' ∈ P.extremePoints ℝ ∧ v ≠ v' ∧ IsFace P (segment ℝ v v') :=
  Iff.rfl

/-- Symmetry of vertex adjacency in a convex set. -/
theorem AreAdjacentVertices.symm {P : Set E} {v v' : E} (h : AreAdjacentVertices P v v') :
    AreAdjacentVertices P v' v :=
  ⟨h.2.1, h.1, h.2.2.1.symm, by rw [segment_symm]; exact h.2.2.2⟩

/-- The set $E(v)$ of **unit edge directions** emanating from a vertex `v` of `P`: unit vectors
`‖v' - v‖⁻¹ • (v' - v)` for all vertices `v'` adjacent to `v` in `P`. -/
def vertexEdgeDirs (P : Set E) (v : E) : Set E :=
  {e : E | ∃ v' : E, AreAdjacentVertices P v v' ∧ e = ‖v' - v‖⁻¹ • (v' - v)}

/-- Definitional unfolding of `Convex.vertexEdgeDirs`. -/
theorem vertexEdgeDirs_def (P : Set E) (v : E) :
    vertexEdgeDirs P v =
      {e : E | ∃ v' : E, AreAdjacentVertices P v v' ∧ e = ‖v' - v‖⁻¹ • (v' - v)} := rfl

/-- Membership characterization for `Convex.vertexEdgeDirs`. -/
@[simp, grind =]
theorem mem_vertexEdgeDirs_iff {P : Set E} {v e : E} :
    e ∈ vertexEdgeDirs P v ↔ ∃ v' : E, AreAdjacentVertices P v v' ∧ e = ‖v' - v‖⁻¹ • (v' - v) :=
  Iff.rfl

/-- The set $E(P)$ of **all unit edge directions** of a set `P`: unit vectors `e` parallel to
some edge (`AreAdjacentVertices P v v'`) of `P`. -/
def polytopeEdgeDirs (P : Set E) : Set E :=
  {e : E | ∃ v v' : E, AreAdjacentVertices P v v' ∧ e = ‖v' - v‖⁻¹ • (v' - v)}

/-- Definitional unfolding of `Convex.polytopeEdgeDirs`. -/
theorem polytopeEdgeDirs_def (P : Set E) :
    polytopeEdgeDirs P =
      {e : E | ∃ v v' : E, AreAdjacentVertices P v v' ∧ e = ‖v' - v‖⁻¹ • (v' - v)} := rfl

/-- Membership characterization for `Convex.polytopeEdgeDirs`. -/
@[simp, grind =]
theorem mem_polytopeEdgeDirs_iff {P : Set E} {e : E} :
    e ∈ polytopeEdgeDirs P ↔
      ∃ v v' : E, AreAdjacentVertices P v v' ∧ e = ‖v' - v‖⁻¹ • (v' - v) := Iff.rfl

/-- Every vertex edge direction at `v` belongs to the global edge-direction set of `P`. -/
theorem vertexEdgeDirs_subset_polytopeEdgeDirs (P : Set E) (v : E) :
    vertexEdgeDirs P v ⊆ polytopeEdgeDirs P :=
  fun _ ⟨v', hadj, heq⟩ ↦ ⟨v, v', hadj, heq⟩

/-- Every element of `polytopeEdgeDirs P` has norm `1`. -/
theorem norm_eq_one_of_mem_polytopeEdgeDirs {P : Set E} {e : E} (he : e ∈ polytopeEdgeDirs P) :
    ‖e‖ = 1 := by
  rcases he with ⟨v, v', hadj, rfl⟩
  have hne : v' - v ≠ 0 := sub_ne_zero.mpr hadj.2.2.1.symm
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

/-- Every element of `vertexEdgeDirs P v` has norm `1`. -/
theorem norm_eq_one_of_mem_vertexEdgeDirs {P : Set E} {v e : E} (he : e ∈ vertexEdgeDirs P v) :
    ‖e‖ = 1 :=
  norm_eq_one_of_mem_polytopeEdgeDirs (vertexEdgeDirs_subset_polytopeEdgeDirs P v he)

/-- `polytopeEdgeDirs P` is symmetric under negation. -/
theorem neg_mem_polytopeEdgeDirs {P : Set E} {e : E} (he : e ∈ polytopeEdgeDirs P) :
    -e ∈ polytopeEdgeDirs P := by
  rcases he with ⟨v, v', hadj, rfl⟩
  refine ⟨v', v, hadj.symm, ?_⟩
  rw [norm_sub_rev, ← smul_neg, neg_sub]

end EdgeDefinitions

section EdgeGeometry

section FiniteEdgeDirs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A convex polytope has only finitely many unit edge directions. -/
theorem IsPolytope.finite_polytopeEdgeDirs {P : Set E} (hP : IsPolytope P) :
    (polytopeEdgeDirs P).Finite := by
  have hprod : ((P.extremePoints ℝ) ×ˢ (P.extremePoints ℝ)).Finite :=
    hP.extremePoints_finite.prod hP.extremePoints_finite
  refine (hprod.image (fun p : E × E ↦ ‖p.2 - p.1‖⁻¹ • (p.2 - p.1))).subset ?_
  rintro e ⟨v, v', hadj, rfl⟩
  exact ⟨(v, v'), ⟨hadj.1, hadj.2.1⟩, rfl⟩

/-- At any vertex `v`, a convex polytope has only finitely many incident unit edge directions. -/
theorem IsPolytope.finite_vertexEdgeDirs {P : Set E} (hP : IsPolytope P) (v : E) :
    (vertexEdgeDirs P v).Finite :=
  hP.finite_polytopeEdgeDirs.subset (vertexEdgeDirs_subset_polytopeEdgeDirs P v)

/-- Two distinct points form a `1`-dimensional closed segment. -/
private lemma affineDim_segment_eq_one {v v' : E} (hne : v ≠ v') :
    affineDim (segment ℝ v v') = 1 := by
  have hspan : vectorSpan ℝ (segment ℝ v v') = Submodule.span ℝ {v' - v} := by
    rw [show segment ℝ v v' = convexHull ℝ ({v, v'} : Set E) from (convexHull_pair v v').symm,
      ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan, vectorSpan_pair,
      vsub_eq_sub, Submodule.span_singleton_eq_span_singleton]
    refine ⟨(-1 : ℝˣ), ?_⟩
    simp
  rw [affineDim_def, hspan, finrank_span_singleton (sub_ne_zero.mpr hne.symm)]

end FiniteEdgeDirs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every `1`-face (`IsEdge`) of a convex polytope `P` is the closed segment between two distinct
extreme points of `P`, and conversely every face equal to `segment ℝ v v'` for distinct vertices
`v, v'` is a `1`-face. -/
theorem IsPolytope.isEdge_iff_exists_segment {P F : Set E} (hP : IsPolytope P) :
    IsEdge P F ↔ ∃ v v' : E, AreAdjacentVertices P v v' ∧ F = segment ℝ v v' := by
  classical
  constructor
  · intro hF
    rcases hF with ⟨hFface, hFne, hFdim⟩
    have hFpoly : IsPolytope F := hP.of_isFace hFface
    have hFext_fin : (F.extremePoints ℝ).Finite := hFpoly.extremePoints_finite
    have hFconv : F = convexHull ℝ (F.extremePoints ℝ) := hFpoly.convexHull_extremePoints
    have hdim_ext : Module.finrank ℝ (vectorSpan ℝ (F.extremePoints ℝ)) = 1 := by
      have hv : vectorSpan ℝ F = vectorSpan ℝ (F.extremePoints ℝ) := by
        nth_rw 1 [hFconv]
        rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
      rw [← hv]; exact hFdim
    have htwo : ∃ v ∈ F.extremePoints ℝ, ∃ v' ∈ F.extremePoints ℝ, v ≠ v' := by
      by_contra hnot
      push Not at hnot
      have hsub : (F.extremePoints ℝ).Subsingleton := fun x hx y hy ↦ hnot x hx y hy
      have h0 : affineDim (F.extremePoints ℝ) = 0 := affineDim_eq_zero_iff_subsingleton.mpr hsub
      rw [affineDim_def] at h0
      omega
    obtain ⟨v₀, hv₀, v₁, hv₁, hne₀⟩ := htwo
    have hspan_eq : vectorSpan ℝ (F.extremePoints ℝ) = Submodule.span ℝ {v₁ - v₀} := by
      have hle : Submodule.span ℝ {v₁ - v₀} ≤ vectorSpan ℝ (F.extremePoints ℝ) := by
        rw [Submodule.span_singleton_le_iff_mem]
        exact vsub_mem_vectorSpan ℝ hv₁ hv₀
      have hdim1 : Module.finrank ℝ (Submodule.span ℝ {v₁ - v₀}) = 1 :=
        finrank_span_singleton (sub_ne_zero.mpr hne₀.symm)
      exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
    have hparam : ∀ w ∈ F.extremePoints ℝ, ∃ t : ℝ, w = v₀ + t • (v₁ - v₀) := by
      intro w hw
      have hmem : w - v₀ ∈ Submodule.span ℝ {v₁ - v₀} :=
        hspan_eq ▸ vsub_mem_vectorSpan ℝ hw hv₀
      rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨t, ht⟩ := hmem
      exact ⟨t, by rw [ht]; abel⟩
    choose tCoord htCoord using hparam
    let S : Finset E := hFext_fin.toFinset
    have hSne : S.Nonempty := ⟨v₀, hFext_fin.mem_toFinset.mpr hv₀⟩
    let val : E → ℝ := fun w ↦ if hw : w ∈ F.extremePoints ℝ then tCoord w hw else 0
    obtain ⟨vMin, hvMinS, hvMin_le⟩ := S.exists_min_image val hSne
    obtain ⟨vMax, hvMaxS, hvMax_ge⟩ := S.exists_max_image val hSne
    have hvMin : vMin ∈ F.extremePoints ℝ := hFext_fin.mem_toFinset.mp hvMinS
    have hvMax : vMax ∈ F.extremePoints ℝ := hFext_fin.mem_toFinset.mp hvMaxS
    have hval_eq (w : E) (hw : w ∈ F.extremePoints ℝ) : w = v₀ + val w • (v₁ - v₀) := by
      simpa [val, hw] using htCoord w hw
    have hne : vMin ≠ vMax := by
      intro heq
      have hall : ∀ w ∈ F.extremePoints ℝ, val w = val vMin := fun w hw ↦ by
        have hwS : w ∈ S := hFext_fin.mem_toFinset.mpr hw
        exact le_antisymm (heq ▸ hvMax_ge w hwS) (hvMin_le w hwS)
      have h0eq := hval_eq v₀ hv₀
      have h1eq := hval_eq v₁ hv₁
      rw [hall v₀ hv₀] at h0eq
      rw [hall v₁ hv₁] at h1eq
      exact hne₀ (h0eq.trans h1eq.symm)
    have hdt_pos : 0 < val vMax - val vMin := by
      have hle : val vMin ≤ val vMax := hvMin_le vMax hvMaxS
      have hlt : val vMin < val vMax := lt_of_le_of_ne hle fun heq ↦ hne <| by
        have hmin_eq := hval_eq vMin hvMin
        have hmax_eq := hval_eq vMax hvMax
        rw [heq] at hmin_eq
        exact hmin_eq.trans hmax_eq.symm
      linarith
    have hsub_seg : F.extremePoints ℝ ⊆ segment ℝ vMin vMax := by
      intro w hw
      have hwS : w ∈ S := hFext_fin.mem_toFinset.mpr hw
      have hlo : val vMin ≤ val w := hvMin_le w hwS
      have hhi : val w ≤ val vMax := hvMax_ge w hwS
      let s : ℝ := (val w - val vMin) / (val vMax - val vMin)
      refine ⟨1 - s, s, ?_, div_nonneg (sub_nonneg.mpr hlo) hdt_pos.le, sub_add_cancel 1 s, ?_⟩
      · rw [sub_nonneg]; exact (div_le_one hdt_pos).mpr (by linarith)
      · rw [hval_eq vMin hvMin, hval_eq vMax hvMax, hval_eq w hw]
        have hcomb : (1 - s) * val vMin + s * val vMax = val w := by
          dsimp [s]; field_simp [hdt_pos.ne']; ring
        calc (1 - s) • (v₀ + val vMin • (v₁ - v₀)) + s • (v₀ + val vMax • (v₁ - v₀))
            = ((1 - s) + s) • v₀ + ((1 - s) * val vMin + s * val vMax) • (v₁ - v₀) := by
              rw [smul_add, smul_add, add_smul, add_smul, smul_smul, smul_smul]; abel
          _ = v₀ + val w • (v₁ - v₀) := by rw [sub_add_cancel, one_smul, hcomb]
    have hFeq : F = segment ℝ vMin vMax := by
      refine Subset.antisymm ?_ ?_
      · rw [hFconv]
        exact convexHull_min hsub_seg (convex_segment vMin vMax)
      · exact (hFface.convex hP.convex).segment_subset
          (extremePoints_subset hvMin) (extremePoints_subset hvMax)
    have hvMinP : vMin ∈ P.extremePoints ℝ := (hFface.extremePoints_eq ▸ hvMin).1
    have hvMaxP : vMax ∈ P.extremePoints ℝ := (hFface.extremePoints_eq ▸ hvMax).1
    exact ⟨vMin, vMax, ⟨hvMinP, hvMaxP, hne, hFeq ▸ hFface⟩, hFeq⟩
  · rintro ⟨v, v', ⟨_, _, hne, hface⟩, rfl⟩
    exact ⟨hface, ⟨v, left_mem_segment ℝ v v'⟩, affineDim_segment_eq_one hne⟩

/-- Every convex polytope of affine dimension at least `1` containing a vertex `v` possesses at
least one edge incident to `v`. -/
theorem IsPolytope.exists_adjacent_vertex_of_affineDim_pos {P : Set E} (hP : IsPolytope P)
    {v : E} (hv : v ∈ P.extremePoints ℝ) (hdim : 0 < affineDim P) :
    ∃ v' : E, AreAdjacentVertices P v v' := by
  have hvP : v ∈ P := extremePoints_subset hv
  have hmin : minimalFace P v = {v} := (minimalFace_eq_singleton_iff hP hvP).mpr hv
  have hK0 : IsKFace P 0 ({v} : Set E) :=
    ⟨hmin ▸ isFace_minimalFace hP hvP, singleton_nonempty v, affineDim_singleton v⟩
  obtain ⟨F, hvF, hFedge⟩ := exists_isKFace_succ_of_isKFace hP hK0 hdim
  obtain ⟨w₁, w₂, hadj, rfl⟩ := hP.isEdge_iff_exists_segment.mp hFedge
  have hv_mem : v ∈ segment ℝ w₁ w₂ := hvF (mem_singleton v)
  have hv_ext_seg : v ∈ (segment ℝ w₁ w₂).extremePoints ℝ := by
    rw [hadj.2.2.2.extremePoints_eq]
    exact ⟨hv, hv_mem⟩
  have hseg_ext : (segment ℝ w₁ w₂).extremePoints ℝ ⊆ {w₁, w₂} := by
    rw [show segment ℝ w₁ w₂ = convexHull ℝ ({w₁, w₂} : Set E) from (convexHull_pair w₁ w₂).symm]
    exact extremePoints_convexHull_subset
  rcases hseg_ext hv_ext_seg with rfl | rfl
  · exact ⟨w₂, hadj⟩
  · exact ⟨w₁, hadj.symm⟩

end EdgeGeometry

section VertexConeAndOptimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- If a supporting face `supportFaceSet P σ` of a convex polytope `P` is not a singleton, then
it contains an edge of `P` (hence some unit edge direction `e ∈ polytopeEdgeDirs P` satisfies
`⟪σ, e⟫ = 0`). -/
theorem IsPolytope.exists_edge_subset_supportFaceSet {P : Set E} (hP : IsPolytope P)
    (σ : E) (hcard : ¬ (supportFaceSet P σ).Subsingleton) :
    ∃ v v' : E, AreAdjacentVertices P v v' ∧ segment ℝ v v' ⊆ supportFaceSet P σ ∧
      ⟪σ, ‖v' - v‖⁻¹ • (v' - v)⟫ = 0 := by
  set F := supportFaceSet P σ
  have hFface : IsFace P F := isFace_supportFaceSet P σ
  have hFpoly : IsPolytope F := hP.of_isFace hFface
  have hFdim_pos : 0 < affineDim F := by
    by_contra hle
    push Not at hle
    exact hcard (affineDim_eq_zero_iff_subsingleton.mp (Nat.eq_zero_of_le_zero hle))
  have hFne : F.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hcard (hemp ▸ subsingleton_empty)
  have hFext_ne : (F.extremePoints ℝ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hFempty : F = ∅ := by rw [hFpoly.convexHull_extremePoints, hemp, convexHull_empty]
    exact hFne.ne_empty hFempty
  obtain ⟨v, hvF⟩ := hFext_ne
  obtain ⟨v', ⟨_, hv'F, hne, hsegF⟩⟩ := hFpoly.exists_adjacent_vertex_of_affineDim_pos hvF hFdim_pos
  have hvP : v ∈ P.extremePoints ℝ := (hFface.extremePoints_eq ▸ hvF).1
  have hv'P : v' ∈ P.extremePoints ℝ := (hFface.extremePoints_eq ▸ hv'F).1
  have hsegP : IsFace P (segment ℝ v v') := hFface.trans hP hsegF
  have horth : ⟪σ, ‖v' - v‖⁻¹ • (v' - v)⟫ = 0 := by
    have hv_in : v ∈ F := extremePoints_subset hvF
    have hv'_in : v' ∈ F := extremePoints_subset hv'F
    have hle1 : ⟪v', σ⟫ ≤ ⟪v, σ⟫ := hv_in.2 v' hv'_in.1
    have hle2 : ⟪v, σ⟫ ≤ ⟪v', σ⟫ := hv'_in.2 v hv_in.1
    rw [real_inner_smul_right, inner_sub_right]
    have : ⟪σ, v'⟫ - ⟪σ, v⟫ = 0 := by linarith [real_inner_comm σ v', real_inner_comm σ v]
    rw [this, mul_zero]
  exact ⟨v, v', ⟨hvP, hv'P, hne, hsegP⟩, hsegF.subset, horth⟩

/-- **Non-orthogonality to all edge directions forces a unique linear maximizer**: if a polytope
`P` is nonempty and `⟪σ, e⟫ ≠ 0` for every unit edge direction `e ∈ polytopeEdgeDirs P`, then
`supportFaceSet P σ` is a singleton `{v}` for a unique vertex `v ∈ P.extremePoints ℝ`. -/
theorem IsPolytope.existsUnique_supportFaceSet_of_forall_edge_ne_zero {P : Set E}
    (hP : IsPolytope P) (hPne : P.Nonempty) {σ : E}
    (hσ : ∀ e ∈ polytopeEdgeDirs P, ⟪σ, e⟫ ≠ 0) :
    ∃ v ∈ P.extremePoints ℝ, supportFaceSet P σ = {v} := by
  have hFne : (supportFaceSet P σ).Nonempty := supportFaceSet_nonempty hP.isCompact hPne σ
  have hsub : (supportFaceSet P σ).Subsingleton := by
    by_contra hnot
    obtain ⟨v, v', hadj, -, horth⟩ := hP.exists_edge_subset_supportFaceSet σ hnot
    exact hσ _ ⟨v, v', hadj, rfl⟩ horth
  obtain ⟨v, hv⟩ := hFne
  have hFeq : supportFaceSet P σ = {v} :=
    Subset.antisymm (fun _ hw ↦ mem_singleton_iff.mpr (hsub hw hv)) (singleton_subset_iff.mpr hv)
  have hv_ext : v ∈ P.extremePoints ℝ :=
    exposedPoints_subset_extremePoints
      (mem_exposedPoints_iff_exposed_singleton.mpr (hFeq ▸ isFace_supportFaceSet P σ))
  exact ⟨v, hv_ext, hFeq⟩

/-- **Vertex strict-optimality lemma (edge-cone characterization)**: for a convex polytope `P`,
a vertex `v ∈ P.extremePoints ℝ`, and a vector `σ ∈ E`, if `⟪σ, e⟫ > 0` for every incident unit
edge direction `e ∈ vertexEdgeDirs P v`, then `⟪σ, u - v⟫ > 0` for every `u ∈ P \ {v}`. -/
theorem IsPolytope.inner_pos_of_forall_vertexEdgeDirs_pos {P : Set E} (hP : IsPolytope P)
    {v : E} (hv : v ∈ P.extremePoints ℝ) {σ : E}
    (hpos : ∀ e ∈ vertexEdgeDirs P v, 0 < ⟪σ, e⟫) :
    ∀ u ∈ P, u ≠ v → 0 < ⟪σ, u - v⟫ := by
  classical
  have hvP : v ∈ P := extremePoints_subset hv
  suffices hsupp : supportFaceSet P (-σ) = {v} by
    intro u huP huv
    by_contra hle
    push Not at hle
    have hu_in : u ∈ supportFaceSet P (-σ) := by
      have hv_in : v ∈ supportFaceSet P (-σ) := hsupp.symm ▸ mem_singleton v
      refine ⟨huP, fun y hyP ↦ ?_⟩
      have h1 := hv_in.2 y hyP
      simp only [inner_neg_right, neg_le_neg_iff] at h1 ⊢
      rw [inner_sub_right] at hle
      linarith [real_inner_comm σ u, real_inner_comm σ v]
    rw [hsupp, mem_singleton_iff] at hu_in
    exact huv hu_in
  by_contra hne_supp
  have hFne : (supportFaceSet P (-σ)).Nonempty := supportFaceSet_nonempty hP.isCompact ⟨v, hvP⟩ (-σ)
  have hex_ne : ∃ w ∈ P, w ≠ v ∧ ⟪σ, w⟫ ≤ ⟪σ, v⟫ := by
    by_cases hv_in : v ∈ supportFaceSet P (-σ)
    · have hnot_sub : ¬ (supportFaceSet P (-σ) ⊆ {v}) := fun hsub ↦
        hne_supp (Subset.antisymm hsub (singleton_subset_iff.mpr hv_in))
      rw [Set.not_subset] at hnot_sub
      obtain ⟨w, hwF, hwnv⟩ := hnot_sub
      have hw_le : ⟪σ, w⟫ ≤ ⟪σ, v⟫ := by
        have h := hwF.2 v hvP
        simp only [inner_neg_right, neg_le_neg_iff] at h
        linarith [real_inner_comm σ w, real_inner_comm σ v]
      exact ⟨w, hwF.1, mem_singleton_iff.not.mp hwnv, hw_le⟩
    · obtain ⟨w, hwF⟩ := hFne
      have hwnv : w ≠ v := fun h ↦ hv_in (h ▸ hwF)
      have hw_le : ⟪σ, w⟫ ≤ ⟪σ, v⟫ := by
        have h := hwF.2 v hvP
        simp only [inner_neg_right, neg_le_neg_iff] at h
        linarith [real_inner_comm σ w, real_inner_comm σ v]
      exact ⟨w, hwF.1, hwnv, hw_le⟩
  obtain ⟨d, hd_face⟩ :=
    (isFace_iff_exists_supportFaceSet (singleton_nonempty v)).mp
      ((minimalFace_eq_singleton_iff hP hvP).mpr hv ▸ isFace_minimalFace hP hvP)
  have hd_pos : ∀ x ∈ P, x ≠ v → 0 < ⟪-d, x - v⟫ := by
    intro x hxP hxv
    have hlt : ⟪x, d⟫ < ⟪v, d⟫ :=
      lt_of_le_of_ne ((hd_face.symm ▸ mem_singleton v).2 x hxP) fun heq ↦ hxv <| by
        have hx_in : x ∈ supportFaceSet P d := ⟨hxP, fun y hyP ↦
          heq.symm ▸ (hd_face.symm ▸ mem_singleton v).2 y hyP⟩
        exact mem_singleton_iff.mp (hd_face ▸ hx_in)
    rw [inner_neg_left, inner_sub_right]
    linarith [real_inner_comm d x, real_inner_comm d v]
  let c : ℝ → E := fun θ ↦ (1 - θ) • (-d) + θ • σ
  let S : Set ℝ := {θ ∈ Icc (0 : ℝ) 1 | ∀ x ∈ P, 0 ≤ ⟪c θ, x - v⟫}
  have h0S : (0 : ℝ) ∈ S := ⟨left_mem_Icc.mpr zero_le_one, fun x hxP ↦ by
    simp only [c, sub_zero, one_smul, zero_smul, add_zero]
    rcases eq_or_ne x v with rfl | hxv
    · simp
    · exact (hd_pos x hxP hxv).le⟩
  have hS_closed : IsClosed S := by
    have heq : S = Icc (0 : ℝ) 1 ∩ ⋂ x ∈ P, {θ : ℝ | 0 ≤ ⟪c θ, x - v⟫} := by
      ext θ; simp [S]
    rw [heq]
    refine isClosed_Icc.inter (isClosed_biInter fun x _ ↦ isClosed_le continuous_const ?_)
    have hc_cont : Continuous c :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    exact hc_cont.inner continuous_const
  have hS_bdd : BddAbove S := ⟨1, fun _ hθ ↦ hθ.1.2⟩
  let θStar : ℝ := sSup S
  have hθStar_mem : θStar ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd
  have hv_in_Fstar : v ∈ supportFaceSet P (-c θStar) := by
    refine ⟨hvP, fun y hyP ↦ ?_⟩
    have h := hθStar_mem.2 y hyP
    rw [inner_neg_right, inner_neg_right, neg_le_neg_iff]
    rw [inner_sub_right] at h
    linarith [real_inner_comm (c θStar) y, real_inner_comm (c θStar) v]
  have hnot_sub : ¬ (supportFaceSet P (-c θStar)).Subsingleton := by
    intro hsub
    have hFeq : supportFaceSet P (-c θStar) = {v} :=
      Subset.antisymm (fun _ hw ↦ mem_singleton_iff.mpr (hsub hw hv_in_Fstar))
        (singleton_subset_iff.mpr hv_in_Fstar)
    have hstrict : ∀ x ∈ P, x ≠ v → 0 < ⟪c θStar, x - v⟫ := by
      intro x hxP hxv
      refine lt_of_le_of_ne (hθStar_mem.2 x hxP) fun heq ↦ hxv ?_
      have hx_in : x ∈ supportFaceSet P (-c θStar) := by
        refine ⟨hxP, fun y hyP ↦ ?_⟩
        have h1 := hθStar_mem.2 y hyP
        rw [inner_neg_right, inner_neg_right, neg_le_neg_iff]
        rw [inner_sub_right] at h1 heq
        linarith [real_inner_comm (c θStar) y, real_inner_comm (c θStar) x]
      exact mem_singleton_iff.mp (hFeq ▸ hx_in)
    rcases eq_or_lt_of_le hθStar_mem.1.2 with h1 | hlt1
    · obtain ⟨w, hwP, hwnv, hw_le⟩ := hex_ne
      have hpos_w := hstrict w hwP hwnv
      simp only [c, h1, sub_self, zero_smul, one_smul, zero_add, inner_sub_right] at hpos_w
      linarith
    · let Vother : Finset E := hP.extremePoints_finite.toFinset.erase v
      have hVpos : ∀ u ∈ Vother, 0 < ⟪c θStar, u - v⟫ := fun u hu ↦ by
        have hmem := Finset.mem_erase.mp hu
        exact hstrict u (extremePoints_subset (hP.extremePoints_finite.mem_toFinset.mp hmem.2))
          hmem.1
      have hex_eps : ∃ ε > 0, θStar + ε ≤ 1 ∧ ∀ u ∈ Vother, 0 ≤ ⟪c (θStar + ε), u - v⟫ := by
        rcases Vother.eq_empty_or_nonempty with hemp | hVne
        · refine ⟨1 - θStar, sub_pos.mpr hlt1, le_of_eq (add_sub_cancel _ _), fun u hu ↦ ?_⟩
          simp [hemp] at hu
        · let m : ℝ := Vother.inf' hVne (fun u ↦ ⟪c θStar, u - v⟫)
          have hm_pos : 0 < m := (Finset.lt_inf'_iff hVne).mpr hVpos
          let M : ℝ := 1 + Vother.sup' hVne (fun u ↦ |⟪σ - (-d), u - v⟫|)
          have hM_pos : 0 < M := by
            have hnn : 0 ≤ Vother.sup' hVne (fun u ↦ |⟪σ - (-d), u - v⟫|) :=
              le_trans (abs_nonneg _)
                (Finset.le_sup' (fun u ↦ |⟪σ - (-d), u - v⟫|) hVne.choose_spec)
            linarith
          let ε : ℝ := min (1 - θStar) (m / M)
          have hε_pos : 0 < ε := lt_min (sub_pos.mpr hlt1) (div_pos hm_pos hM_pos)
          refine ⟨ε, hε_pos, by linarith [min_le_left (1 - θStar) (m / M)], fun u hu ↦ ?_⟩
          have hc_eq : c (θStar + ε) = c θStar + ε • (σ - (-d)) := by
            dsimp only [c]; module
          rw [hc_eq, inner_add_left, real_inner_smul_left]
          have h1 : m ≤ ⟪c θStar, u - v⟫ := Finset.inf'_le _ hu
          have h2 : |⟪σ - (-d), u - v⟫| ≤ M := by
            have hle := Finset.le_sup' (fun u ↦ |⟪σ - (-d), u - v⟫|) hu
            dsimp [M]; linarith
          have h3 : ε * |⟪σ - (-d), u - v⟫| ≤ m := by
            calc ε * |⟪σ - (-d), u - v⟫| ≤ (m / M) * M :=
                  mul_le_mul (min_le_right _ _) h2 (abs_nonneg _) (div_nonneg hm_pos.le hM_pos.le)
              _ = m := div_mul_cancel₀ m hM_pos.ne'
          have h4 : -|⟪σ - (-d), u - v⟫| ≤ ⟪σ - (-d), u - v⟫ := neg_abs_le _
          have h5 : -(ε * |⟪σ - (-d), u - v⟫|) ≤ ε * ⟪σ - (-d), u - v⟫ := by
            have := mul_le_mul_of_nonneg_left h4 hε_pos.le
            linarith
          linarith
      obtain ⟨ε, hε_pos, hε_le1, hε_V⟩ := hex_eps
      have hmem_S : θStar + ε ∈ S := by
        refine ⟨⟨by linarith [hθStar_mem.1.1], hε_le1⟩, fun x hxP ↦ ?_⟩
        have hconv_half : Convex ℝ {z : E | 0 ≤ ⟪c (θStar + ε), z - v⟫} := by
          intro a ha b hb s t hs ht hst
          change 0 ≤ ⟪c (θStar + ε), (s • a + t • b) - v⟫
          have hsub : (s • a + t • b) - v = s • (a - v) + t • (b - v) := by
            have hv1 : v = (s + t) • v := by rw [hst, one_smul]
            calc (s • a + t • b) - v = (s • a + t • b) - (s + t) • v := by rw [← hv1]
              _ = s • (a - v) + t • (b - v) := by rw [add_smul, smul_sub, smul_sub]; abel
          rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
          exact add_nonneg (mul_nonneg hs ha) (mul_nonneg ht hb)
        have hx_conv : x ∈ convexHull ℝ (P.extremePoints ℝ) := hP.convexHull_extremePoints ▸ hxP
        exact convexHull_min (fun u hu ↦ by
          rcases eq_or_ne u v with rfl | huv
          · simp
          · exact hε_V u (Finset.mem_erase.mpr ⟨huv, hP.extremePoints_finite.mem_toFinset.mpr hu⟩))
          hconv_half hx_conv
      have hle_sup : θStar + ε ≤ θStar := le_csSup hS_bdd hmem_S
      linarith
  set Fstar := supportFaceSet P (-c θStar)
  have hFstar_face : IsFace P Fstar := isFace_supportFaceSet P (-c θStar)
  have hFstar_poly : IsPolytope Fstar := hP.of_isFace hFstar_face
  have hFstar_dim : 0 < affineDim Fstar := by
    by_contra hle
    push Not at hle
    exact hnot_sub (affineDim_eq_zero_iff_subsingleton.mp (Nat.eq_zero_of_le_zero hle))
  have hv_ext_Fstar : v ∈ Fstar.extremePoints ℝ := by
    rw [hFstar_face.extremePoints_eq]; exact ⟨hv, hv_in_Fstar⟩
  obtain ⟨v', ⟨_, hv'Fstar, hne_vv', hseg_Fstar⟩⟩ :=
    hFstar_poly.exists_adjacent_vertex_of_affineDim_pos hv_ext_Fstar hFstar_dim
  have hadj_P : AreAdjacentVertices P v v' :=
    ⟨hv, (hFstar_face.extremePoints_eq ▸ hv'Fstar).1, hne_vv', hFstar_face.trans hP hseg_Fstar⟩
  have hv'_in_Fstar : v' ∈ Fstar := extremePoints_subset hv'Fstar
  have horth_c : ⟪c θStar, v' - v⟫ = 0 := by
    have h1 := hv_in_Fstar.2 v' hv'_in_Fstar.1
    have h2 := hv'_in_Fstar.2 v hvP
    simp only [inner_neg_right, neg_le_neg_iff] at h1 h2
    rw [inner_sub_right]
    linarith [real_inner_comm (c θStar) v', real_inner_comm (c θStar) v]
  have h1_pos : 0 < ⟪-d, v' - v⟫ := hd_pos v' (extremePoints_subset hadj_P.2.1) hne_vv'.symm
  have hnorm_pos : 0 < ‖v' - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_vv'.symm)
  have h2_pos : 0 < ⟪σ, v' - v⟫ := by
    have he := hpos (‖v' - v‖⁻¹ • (v' - v)) ⟨v', hadj_P, rfl⟩
    rw [real_inner_smul_right] at he
    have := mul_pos hnorm_pos he
    rwa [← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul] at this
  have hcomb_pos : 0 < ⟪c θStar, v' - v⟫ := by
    dsimp only [c]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rcases eq_or_lt_of_le hθStar_mem.1.1 with h0 | hgt0
    · rw [← h0]; linarith
    · have hnn : 0 ≤ (1 - θStar) * ⟪-d, v' - v⟫ :=
        mul_nonneg (sub_nonneg.mpr hθStar_mem.1.2) h1_pos.le
      have hpos2 : 0 < θStar * ⟪σ, v' - v⟫ := mul_pos hgt0 h2_pos
      linarith
  linarith

/-- **Unique solution of normal-cone inclusion from positive edge inner products**: for a convex
polytope `P`, a vertex `v ∈ P.extremePoints ℝ`, and `σ ∈ E` satisfying `⟪σ, e⟫ > 0` for all
`e ∈ vertexEdgeDirs P v`, any `u ∈ E` with `-σ ∈ VariationalAnalysis.convexNormalCone P u` must
equal `v`. -/
theorem IsPolytope.eq_of_neg_mem_convexNormalCone_of_forall_vertexEdgeDirs_pos {P : Set E}
    (hP : IsPolytope P) {v : E} (hv : v ∈ P.extremePoints ℝ) {σ : E}
    (hpos : ∀ e ∈ vertexEdgeDirs P v, 0 < ⟪σ, e⟫) {u : E}
    (hu : -σ ∈ VariationalAnalysis.convexNormalCone P u) :
    u = v := by
  by_contra huv
  have huP : u ∈ P := hu.1
  have h1 : 0 < ⟪σ, u - v⟫ := hP.inner_pos_of_forall_vertexEdgeDirs_pos hv hpos u huP huv
  have h2 : ⟪-σ, v - u⟫ ≤ 0 := hu.2 v (extremePoints_subset hv)
  rw [inner_sub_right] at h1
  rw [inner_neg_left, inner_sub_right] at h2
  linarith

/-- **Polytope vertex edge-cone generation**: for a convex polytope `P` and a vertex
`v ∈ P.extremePoints ℝ`, every displacement `u - v` with `u ∈ P` lies in the nonnegative conical
hull of `vertexEdgeDirs P v`. -/
theorem IsPolytope.exists_nonneg_sum_vertexEdgeDirs {P : Set E} (hP : IsPolytope P)
    {v : E} (hv : v ∈ P.extremePoints ℝ) {u : E} (hu : u ∈ P) :
    ∃ (c : E → ℝ), (∀ e, 0 ≤ c e) ∧
      u - v = ∑ e ∈ (hP.finite_vertexEdgeDirs v).toFinset, c e • e := by
  classical
  let E_v : Finset E := (hP.finite_vertexEdgeDirs v).toFinset
  let C : Set E := {w : E | ∃ c : E → ℝ, (∀ e, 0 ≤ c e) ∧ w = ∑ e ∈ E_v, c e • e}
  suffices hu_mem : u - v ∈ C from hu_mem
  have hvP : v ∈ P := extremePoints_subset hv
  have hC_conv : Convex ℝ C := by
    rintro _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩ a b ha hb _
    refine ⟨fun e ↦ a * c₁ e + b * c₂ e, fun e ↦ add_nonneg (mul_nonneg ha (hc₁ e))
      (mul_nonneg hb (hc₂ e)), ?_⟩
    simp only [Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib]
  have hC_carath : ∀ w ∈ C, ∃ I : Finset E, I ⊆ E_v ∧ LinearIndependent ℝ (fun e : I ↦ (e : E)) ∧
      ∃ c : I → ℝ, (∀ e, 0 ≤ c e) ∧ w = ∑ e : I, c e • (e : E) := by
    rintro w ⟨c, hc, rfl⟩
    suffices ∀ (n : ℕ) (S : Finset E) (c : E → ℝ), S ⊆ E_v → S.card = n →
        (∀ e ∈ S, 0 ≤ c e) →
        ∃ I : Finset E, I ⊆ S ∧ LinearIndependent ℝ (fun e : I ↦ (e : E)) ∧
          ∃ d : I → ℝ, (∀ e, 0 ≤ d e) ∧ ∑ e ∈ S, c e • e = ∑ e : I, d e • (e : E) by
      obtain ⟨I, hIS, hIli, d, hd, hsum⟩ := this E_v.card E_v c Subset.rfl rfl (fun e _ ↦ hc e)
      exact ⟨I, hIS, hIli, d, hd, hsum⟩
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S c hSE hcard hcS
      by_cases hli : LinearIndependent ℝ (fun e : S ↦ (e : E))
      · refine ⟨S, Subset.rfl, hli, fun e ↦ c e.val, fun e ↦ hcS e.val e.property, ?_⟩
        rw [← Finset.sum_coe_sort S (fun e ↦ c e • e)]
      · by_cases hzero : ∃ e₀ ∈ S, c e₀ = 0
        · obtain ⟨e₀, he₀S, hc0⟩ := hzero
          have hcard' : (S.erase e₀).card < n := hcard ▸ Finset.card_erase_lt_of_mem he₀S
          obtain ⟨I, hIS', hIli, d, hd, hsum⟩ :=
            ih (S.erase e₀).card hcard' (S.erase e₀) c ((Finset.erase_subset e₀ S).trans hSE) rfl
              (fun e he ↦ hcS e (Finset.mem_of_mem_erase he))
          refine ⟨I, hIS'.trans (Finset.erase_subset e₀ S), hIli, d, hd, ?_⟩
          rw [← hsum, ← Finset.add_sum_erase S (fun e ↦ c e • e) he₀S, hc0, zero_smul, zero_add]
        · push Not at hzero
          have hc_pos : ∀ e ∈ S, 0 < c e :=
            fun e he ↦ lt_of_le_of_ne (hcS e he) (Ne.symm (hzero e he))
          rw [Fintype.linearIndependent_iff] at hli
          push Not at hli
          obtain ⟨g, hgsum, e₁, hgne⟩ := hli
          obtain ⟨g', hg'sum, e₂, hg'pos⟩ : ∃ g' : S → ℝ,
              (∑ e : S, g' e • (e : E) = 0) ∧ ∃ e₂ : S, 0 < g' e₂ := by
            rcases lt_or_gt_of_ne hgne with hneg | hpos
            · refine ⟨-g, ?_, e₁, neg_pos.mpr hneg⟩
              simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hgsum, neg_zero]
            · exact ⟨g, hgsum, e₁, hpos⟩
          let Spos : Finset S := Finset.univ.filter (fun e : S ↦ 0 < g' e)
          have hSpos_ne : Spos.Nonempty := ⟨e₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg'pos⟩⟩
          obtain ⟨eStar, heStar_mem, heStar_min⟩ :=
            Spos.exists_min_image (fun e : S ↦ c e.val / g' e) hSpos_ne
          have hgStar_pos : 0 < g' eStar := (Finset.mem_filter.mp heStar_mem).2
          let t : ℝ := c eStar.val / g' eStar
          have ht_pos : 0 < t := div_pos (hc_pos eStar.val eStar.property) hgStar_pos
          let c' : E → ℝ := fun e ↦ if he : e ∈ S then c e - t * g' ⟨e, he⟩ else 0
          have hc'_nn : ∀ e ∈ S, 0 ≤ c' e := fun e he ↦ by
            simp only [c', he, dite_true]
            by_cases hge : 0 < g' ⟨e, he⟩
            · have hle : t ≤ c e / g' ⟨e, he⟩ :=
                heStar_min ⟨e, he⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
              have hmul := (le_div_iff₀ hge).mp hle
              linarith
            · push Not at hge
              nlinarith [hcS e he]
          have hc'_zero : c' eStar.val = 0 := by
            simp only [c', eStar.property, dite_true, t]
            rw [div_mul_cancel₀ _ hgStar_pos.ne', sub_self]
          have hsum_eq : ∑ e ∈ S, c e • e = ∑ e ∈ S.erase eStar.val, c' e • e := by
            have h1 : ∑ e ∈ S, c' e • e = ∑ e ∈ S, c e • e := by
              rw [← Finset.sum_coe_sort S (fun e ↦ c' e • e),
                ← Finset.sum_coe_sort S (fun e ↦ c e • e)]
              have hsub : ∀ e : S, c' e.val • (e : E) =
                  c e.val • (e : E) - (t * g' e) • (e : E) := by
                intro e; simp only [c', e.property, dite_true, sub_smul]
              simp_rw [hsub, Finset.sum_sub_distrib, ← smul_smul, ← Finset.smul_sum, hg'sum,
                smul_zero, sub_zero]
            rw [← h1, ← Finset.add_sum_erase S
                (fun e ↦ c' e • e) eStar.property, hc'_zero, zero_smul,
              zero_add]
          have hcard' : (S.erase eStar.val).card < n :=
              hcard ▸ Finset.card_erase_lt_of_mem eStar.property
          obtain ⟨I, hIS', hIli, d, hd, hsum'⟩ :=
            ih (S.erase eStar.val).card hcard' (S.erase eStar.val) c'
              ((Finset.erase_subset eStar.val S).trans hSE) rfl
              (fun e he ↦ hc'_nn e (Finset.mem_of_mem_erase he))
          exact ⟨I, hIS'.trans (Finset.erase_subset eStar.val S), hIli, d, hd, hsum_eq.trans hsum'⟩
  have hC_closed : IsClosed C := by
    let Fams : Finset (Finset E) :=
      E_v.powerset.filter (fun I ↦ LinearIndependent ℝ (fun e : I ↦ (e : E)))
    let coneI (I : Finset E) : Set E :=
      (fun (c : I → ℝ) ↦ ∑ e : I, c e • (e : E)) '' {c : I → ℝ | ∀ e, 0 ≤ c e}
    have hC_eq : C = ⋃ I ∈ Fams, coneI I := by
      ext w
      simp only [mem_iUnion, exists_prop]
      constructor
      · intro hw
        obtain ⟨I, hIE, hIli, c, hc, rfl⟩ := hC_carath w hw
        exact ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hIE, hIli⟩, c, hc, rfl⟩
      · rintro ⟨I, hI, c, hc, rfl⟩
        have hIE : I ⊆ E_v := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
        refine ⟨fun e ↦ if he : e ∈ I then c ⟨e, he⟩ else 0, fun e ↦ ?_, ?_⟩
        · dsimp only
          split_ifs with he
          · exact hc ⟨e, he⟩
          · exact le_rfl
        · rw [← Finset.sum_subset hIE (fun e _ heI ↦ by simp [heI]),
            ← Finset.sum_coe_sort I (fun e ↦ (if he : e ∈ I then c ⟨e, he⟩ else 0) • e)]
          exact Finset.sum_congr rfl fun e _ ↦ by simp [e.property]
    rw [hC_eq]
    refine Fams.finite_toSet.isClosed_biUnion fun I hI ↦ ?_
    have hIli : LinearIndependent ℝ (fun e : I ↦ (e : E)) := (Finset.mem_filter.mp hI).2
    let L : (I → ℝ) →ₗ[ℝ] E :=
      { toFun := fun c ↦ ∑ e : I, c e • (e : E)
        map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r c ↦ by simp [Finset.smul_sum, smul_smul] }
    have hLker : LinearMap.ker L = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro c hc
      ext e
      exact Fintype.linearIndependent_iff.mp hIli c hc e
    have hLclosed : Topology.IsClosedEmbedding (L.toContinuousLinearMap) :=
      LinearMap.isClosedEmbedding_of_injective (f := L) hLker
    have horth_closed : IsClosed {c : I → ℝ | ∀ e, 0 ≤ c e} := by
      rw [show {c : I → ℝ | ∀ e, 0 ≤ c e} = ⋂ e : I, {c : I → ℝ | 0 ≤ c e} by ext; simp]
      exact isClosed_iInter fun e ↦ isClosed_le continuous_const (continuous_apply e)
    exact hLclosed.isClosedMap _ horth_closed
  by_contra hnot
  obtain ⟨f, s, hfs_lt, hfs_gt⟩ := geometric_hahn_banach_closed_point hC_conv hC_closed hnot
  let σ : E := (InnerProductSpace.toDual ℝ E).symm (-f)
  have hf_eq : ∀ w : E, -f w = ⟪σ, w⟫ := fun w ↦ by simp [σ]
  have h0C : (0 : E) ∈ C := ⟨fun _ ↦ 0, fun _ ↦ le_rfl, by simp⟩
  have hσ_nonneg : ∀ e ∈ vertexEdgeDirs P v, 0 ≤ ⟪σ, e⟫ := by
    intro e he
    have heC : ∀ t : ℝ, 0 ≤ t → t • e ∈ C := fun t ht ↦ by
      refine ⟨fun x ↦ if x = e then t else 0, fun x ↦ ?_, ?_⟩
      · dsimp only
        split_ifs
        · exact ht
        · exact le_rfl
      · have he_mem : e ∈ E_v := (hP.finite_vertexEdgeDirs v).mem_toFinset.mpr he
        rw [Finset.sum_eq_single e (fun x _ hxe ↦ by simp [hxe]) (fun h ↦ absurd he_mem h)]
        simp
    by_contra hneg
    push Not at hneg
    have hfe_pos : 0 < f e := by have := hf_eq e; linarith
    let t : ℝ := (|s| + 1) / f e
    have ht_nn : 0 ≤ t := div_nonneg (by positivity) hfe_pos.le
    have hlt := hfs_lt (t • e) (heC t ht_nn)
    rw [map_smul, smul_eq_mul] at hlt
    have hteq : t * f e = |s| + 1 := div_mul_cancel₀ _ hfe_pos.ne'
    linarith [le_abs_self s]
  have hσ_neg : ⟪σ, u - v⟫ < 0 := by
    have h0 := hfs_lt 0 h0C
    rw [map_zero] at h0
    have h1 := hf_eq (u - v)
    linarith
  obtain ⟨d, hd_face⟩ :=
    (isFace_iff_exists_supportFaceSet (singleton_nonempty v)).mp
      ((minimalFace_eq_singleton_iff hP hvP).mpr hv ▸ isFace_minimalFace hP hvP)
  have hd_pos : ∀ x ∈ P, x ≠ v → 0 < ⟪-d, x - v⟫ := by
    intro x hxP hxv
    have hlt : ⟪x, d⟫ < ⟪v, d⟫ :=
      lt_of_le_of_ne ((hd_face.symm ▸ mem_singleton v).2 x hxP) fun heq ↦ hxv <| by
        have hx_in : x ∈ supportFaceSet P d := ⟨hxP, fun y hyP ↦
          heq.symm ▸ (hd_face.symm ▸ mem_singleton v).2 y hyP⟩
        exact mem_singleton_iff.mp (hd_face ▸ hx_in)
    rw [inner_neg_left, inner_sub_right]
    linarith [real_inner_comm d x, real_inner_comm d v]
  let ε : ℝ := (-⟪σ, u - v⟫) / (2 * (|⟪-d, u - v⟫| + 1))
  have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
  let σ' : E := σ + ε • (-d)
  have hσ'_pos : ∀ e ∈ vertexEdgeDirs P v, 0 < ⟪σ', e⟫ := by
    intro e he
    rcases he with ⟨v', hadj, rfl⟩
    have h1 : 0 ≤ ⟪σ, ‖v' - v‖⁻¹ • (v' - v)⟫ := hσ_nonneg _ ⟨v', hadj, rfl⟩
    have hnorm_pos : 0 < ‖v' - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hadj.2.2.1.symm)
    have h2 : 0 < ⟪-d, ‖v' - v‖⁻¹ • (v' - v)⟫ := by
      rw [real_inner_smul_right]
      exact mul_pos (inv_pos.mpr hnorm_pos)
        (hd_pos v' (extremePoints_subset hadj.2.1) hadj.2.2.1.symm)
    dsimp only [σ']
    rw [inner_add_left, real_inner_smul_left]
    linarith [mul_pos hε_pos h2]
  have hσ'_neg : ⟪σ', u - v⟫ < 0 := by
    dsimp only [σ']
    rw [inner_add_left, real_inner_smul_left]
    have hmul : ε * |⟪-d, u - v⟫| ≤ (-⟪σ, u - v⟫) / 2 := by
      dsimp only [ε]
      have hden : (0 : ℝ) < |⟪-d, u - v⟫| + 1 := by positivity
      calc (-⟪σ, u - v⟫) / (2 * (|⟪-d, u - v⟫| + 1)) * |⟪-d, u - v⟫|
          ≤ (-⟪σ, u - v⟫) / (2 * (|⟪-d, u - v⟫| + 1)) * (|⟪-d, u - v⟫| + 1) := by
            gcongr; linarith
        _ = (-⟪σ, u - v⟫) / 2 := by field_simp [hden.ne']
    have habs : ⟪-d, u - v⟫ ≤ |⟪-d, u - v⟫| := le_abs_self _
    have hmul2 : ε * ⟪-d, u - v⟫ ≤ ε * |⟪-d, u - v⟫| :=
      mul_le_mul_of_nonneg_left habs hε_pos.le
    linarith
  have huv : u ≠ v := by rintro rfl; simp at hσ_neg
  have hcontra := hP.inner_pos_of_forall_vertexEdgeDirs_pos hv hσ'_pos u hu huv
  linarith

/-- **Quantitative edge-margin lower bound on a convex polytope**: for any convex polytope `P`,
there exists a positive geometric constant `c_P > 0` such that for every vertex
`v ∈ P.extremePoints ℝ`, every `σ ∈ E`, every `δ ≥ 0`, and every `u ∈ P`, if
`δ ≤ ⟪σ, e⟫` for all `e ∈ vertexEdgeDirs P v`, then
`c_P * δ * ‖u - v‖ ≤ ⟪σ, u - v⟫`. -/
theorem IsPolytope.exists_pos_inner_ge_mul_norm_sub_of_forall_vertexEdgeDirs_ge {P : Set E}
    (hP : IsPolytope P) :
    ∃ c > (0 : ℝ), ∀ v ∈ P.extremePoints ℝ, ∀ (σ : E) (δ : ℝ), 0 ≤ δ →
      (∀ e ∈ vertexEdgeDirs P v, δ ≤ ⟪σ, e⟫) →
      ∀ u ∈ P, c * δ * ‖u - v‖ ≤ ⟪σ, u - v⟫ := by
  refine ⟨1, zero_lt_one, fun v hv σ δ hδ hge u hu ↦ ?_⟩
  obtain ⟨c, hc, hsum⟩ := hP.exists_nonneg_sum_vertexEdgeDirs hv hu
  rw [one_mul, hsum, inner_sum]
  calc δ * ‖∑ e ∈ (hP.finite_vertexEdgeDirs v).toFinset, c e • e‖
      ≤ δ * ∑ e ∈ (hP.finite_vertexEdgeDirs v).toFinset, ‖c e • e‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hδ
    _ = ∑ e ∈ (hP.finite_vertexEdgeDirs v).toFinset, c e * δ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have he_mem : e ∈ vertexEdgeDirs P v := (hP.finite_vertexEdgeDirs v).mem_toFinset.mp he
        rw [norm_smul, Real.norm_of_nonneg (hc e), norm_eq_one_of_mem_vertexEdgeDirs he_mem,
          mul_one, mul_comm]
    _ ≤ ∑ e ∈ (hP.finite_vertexEdgeDirs v).toFinset, ⟪σ, c e • e⟫ := by
        refine Finset.sum_le_sum fun e he ↦ ?_
        have he_mem : e ∈ vertexEdgeDirs P v := (hP.finite_vertexEdgeDirs v).mem_toFinset.mp he
        rw [real_inner_smul_right]
        exact mul_le_mul_of_nonneg_left (hge e he_mem) (hc e)

end VertexConeAndOptimality

section Witnesses

/-- **Concrete witness on `[0, 1] ⊂ ℝ`**: the unique unit edge direction from vertex `0` is `1`. -/
theorem vertexEdgeDirs_Icc_zero_one_zero :
    vertexEdgeDirs (Icc (0 : ℝ) 1) 0 = {1} := by
  have hext : (Icc (0 : ℝ) 1).extremePoints ℝ = {0, 1} := Set.extremePoints_Icc zero_le_one
  have h0_mem : (0 : ℝ) ∈ (Icc (0 : ℝ) 1).extremePoints ℝ := by rw [hext]; exact Or.inl rfl
  have h1_mem : (1 : ℝ) ∈ (Icc (0 : ℝ) 1).extremePoints ℝ := by rw [hext]; exact Or.inr rfl
  ext e
  constructor
  · rintro ⟨v', ⟨_, hv', hne, _⟩, rfl⟩
    rw [hext, mem_insert_iff, mem_singleton_iff] at hv'
    rcases hv' with rfl | rfl
    · exact absurd rfl hne
    · rw [mem_singleton_iff]; norm_num
  · intro he
    rw [mem_singleton_iff] at he
    subst he
    refine ⟨1, ⟨h0_mem, h1_mem, zero_ne_one, ?_⟩, by norm_num⟩
    rw [segment_eq_Icc (zero_le_one : (0 : ℝ) ≤ 1)]
    exact isFace_self _

/-- **Concrete witness on `[0, 1] ⊂ ℝ`**: the unit edge directions of `[0, 1]` are `{1, -1}`. -/
theorem polytopeEdgeDirs_Icc_zero_one :
    polytopeEdgeDirs (Icc (0 : ℝ) 1) = {1, -1} := by
  have hext : (Icc (0 : ℝ) 1).extremePoints ℝ = {0, 1} := Set.extremePoints_Icc zero_le_one
  have h0_mem : (0 : ℝ) ∈ (Icc (0 : ℝ) 1).extremePoints ℝ := by rw [hext]; exact Or.inl rfl
  have h1_mem : (1 : ℝ) ∈ (Icc (0 : ℝ) 1).extremePoints ℝ := by rw [hext]; exact Or.inr rfl
  ext e
  constructor
  · rintro ⟨v, v', ⟨hv, hv', hne, _⟩, rfl⟩
    rw [hext, mem_insert_iff, mem_singleton_iff] at hv hv'
    rw [mem_insert_iff, mem_singleton_iff]
    rcases hv with rfl | rfl <;> rcases hv' with rfl | rfl
    · exact absurd rfl hne
    · left; norm_num
    · right; norm_num
    · exact absurd rfl hne
  · intro he
    rw [mem_insert_iff, mem_singleton_iff] at he
    rcases he with rfl | rfl
    · refine ⟨0, 1, ⟨h0_mem, h1_mem, zero_ne_one, ?_⟩, by norm_num⟩
      rw [segment_eq_Icc (zero_le_one : (0 : ℝ) ≤ 1)]
      exact isFace_self _
    · refine ⟨1, 0, ⟨h1_mem, h0_mem, one_ne_zero, ?_⟩, by norm_num⟩
      rw [segment_symm, segment_eq_Icc (zero_le_one : (0 : ℝ) ≤ 1)]
      exact isFace_self _

end Witnesses

end Convex

module

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.Interpolation
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.UniformPlanar
import Mathlib.Algebra.MvPolynomial.CommRing
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Global Nodal Interpolation Operators, Global $O(h^{k+1})/O(h^k)$ Bounds, and Sharpness

This module constructs the global degree-`k` (`k ≥ 1`) conforming Lagrange nodal interpolation
operators on `(σ, Q)`-conforming planar simplicial meshes `hmesh : IsConformingMesh Ω mesh σ Q`
and proves optimal-order global $L²(Ω)$ and $H¹(Ω)$ Bramble–Hilbert convergence bounds together
with concrete `(0, 1)²` uniform-mesh instantiations and sharpness counterexamples.

## Main declarations

* `FiniteElement.globalNodalInterpW1p0`, `FiniteElement.globalVecNodalInterpW1p0`: global
  degree-`k` conforming Lagrange interpolation on `W^{k+1,2}(Ω) ∩ H¹₀(Ω)` into the homogeneous
  Dirichlet subspaces `zeroOnFacetsScalarSubmodule` and `zeroOnFacetsVecSubmodule` on any
  `(σ, Q)`-conforming planar mesh (`d = 2`).
* `FiniteElement.globalNodalInterpConvex`, `FiniteElement.globalVecNodalInterpConvex`: global
  degree-`k` conforming Lagrange interpolation on `W^{k+1,2}(Ω)` without boundary conditions on
  convex conforming planar domains.
* `FiniteElement.norm_value_sub_globalNodalInterpW1p0_le`,
  `FiniteElement.norm_gradient_sub_globalNodalInterpW1p0_le`,
  `FiniteElement.norm_value_sub_globalVecNodalInterpW1p0_le`,
  `FiniteElement.w1pVecGradNorm_sub_globalVecNodalInterpW1p0_le`: global $O(h^{k+1})$ $L²$ and
  $O(h^k)$ $H¹$ error bounds on any `(σ, Q)`-conforming planar mesh, plus the convex analogs
  `FiniteElement.norm_value_sub_globalNodalInterpConvex_le` and
  `FiniteElement.norm_gradient_sub_globalNodalInterpConvex_le`.
* `FiniteElement.norm_value_sub_globalNodalInterpW1p0_uniformTriMesh_le`,
  `FiniteElement.norm_gradient_sub_globalNodalInterpW1p0_uniformTriMesh_le`: explicit
  $O(N^{-(k+1)})$ and $O(N^{-k})$ bounds on `unitSquareOpen` with `uniformTriMesh N hN`.
* `FiniteElement.not_exists_pointEval_bound_w12_unitSquare`: sharpness of `k ≥ 1` (`H¹` lacks
  pointwise evaluation continuity in 2D).
* `FiniteElement.exists_polyFunSubmodule_succ_ne_simplexLagrangeInterpFun_refTriangle2D`:
  sharpness of the polynomial interpolation degree `k` vs `k + 1`.

## References

* Xuejun Xu, Shangyou Zhang, *A family of stabilizer-free virtual elements on triangular
  meshes*, arXiv:2309.09660 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace FiniteElement

open Bornology Filter FiniteElement.TaylorHood Function MeasureTheory Metric Set TauCeti
open PaperLib.FiniteElement.TaylorHood
open TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace RealInnerProductSpace
open scoped Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

theorem triangleOpens_le {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {T : MeshSimplex[2]} (hT : T ∈ mesh) :
    triangleOpens T ≤ ⟨Ω, hmesh.isOpen⟩ := fun x hx ↦ by
  change x ∈ (triangleOpens T : Set Euc[2]) at hx
  rw [coe_triangleOpens] at hx
  exact hmesh.interior_subset hT hx

/-! ### 1. Vertex Principal Nodes, Non-Overlap Lemmas, and Continuous Cover Gluing -/

section MeshGluingHelpers

/-- Principal lattice index of vertex `a : Fin 3` in degree `k ≥ 1`. -/
def vertexPrincipalLattice (a : Fin 3) (k : ℕ) : MvPolynomial.PrincipalLattice 2 k :=
  ⟨fun m ↦ if Fin.castSucc m = a then k else 0, by
    rw [Fin.sum_univ_two]
    fin_cases a <;> simp⟩

theorem principalNode_vertexPrincipalLattice (T : MeshSimplex[2]) (a : Fin 3) {k : ℕ}
    (hk : 1 ≤ k) : T.principalNode (vertexPrincipalLattice a k) = T.points a := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [Affine.Simplex.principalNode_eq_sum_smul, Fin.sum_univ_three]
  change Affine.Simplex.principalWeights 2 k (vertexPrincipalLattice a k) (Fin.castSucc 0) •
        T.points 0 +
      Affine.Simplex.principalWeights 2 k (vertexPrincipalLattice a k) (Fin.castSucc 1) •
        T.points 1 +
      Affine.Simplex.principalWeights 2 k (vertexPrincipalLattice a k) (Fin.last 2) •
        T.points 2 = _
  rw [Affine.Simplex.principalWeights_castSucc_of_pos hk,
    Affine.Simplex.principalWeights_castSucc_of_pos hk,
    Affine.Simplex.principalWeights_last_of_pos hk, MvPolynomial.barycentricSlack_def,
    Fin.sum_univ_two]
  fin_cases a <;> simp [vertexPrincipalLattice, div_self hkpos.ne']

theorem simplexLagrangeInterpFun_apply_vertex (T : MeshSimplex[2]) {k : ℕ} (hk : 1 ≤ k)
    (g : Euc[2] → ℝ) (a : Fin 3) :
    simplexLagrangeInterpFun T k g (T.points a) = g (T.points a) := by
  rw [← principalNode_vertexPrincipalLattice T a hk, simplexLagrangeInterpFun_apply_principalNode]

private lemma classify_mem_closedInterior (T : MeshSimplex[2]) {x : Euc[2]}
    (hx : x ∈ T.closedInterior) :
    x ∈ interior T.closedInterior ∨ (∃ i : Fin 3, x ∈ openSimplexFace T i) ∨
      (∃ a : Fin 3, x = T.points a) := by
  by_cases hxi : x ∈ interior T.closedInterior
  · exact Or.inl hxi
  · have hfr : x ∈ frontier T.closedInterior := (isClosed_closedInterior T).frontier_eq ▸ ⟨hx, hxi⟩
    rw [frontier_closedInterior_eq_iUnion_simplexFace] at hfr
    obtain ⟨i, hxi_face⟩ := mem_iUnion.mp hfr
    by_cases hxo : x ∈ openSimplexFace T i
    · exact Or.inr (Or.inl ⟨i, hxo⟩)
    · have hne := (mem_openSimplexFace_iff_mem_simplexFace_ne T i).not.mp hxo
      push Not at hne
      rcases Classical.em (x = T.points (Fin.succAbove i 0)) with h0 | h0
      · exact Or.inr (Or.inr ⟨Fin.succAbove i 0, h0⟩)
      · exact Or.inr (Or.inr ⟨Fin.succAbove i 1, hne hxi_face h0⟩)

private lemma eq_of_mem_interior_of_mem_closedInterior {Ω : Set Euc[2]}
    {mesh : Finset MeshSimplex[2]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    {T₁ T₂ : MeshSimplex[2]} (hT₁ : T₁ ∈ mesh) (hT₂ : T₂ ∈ mesh) {x : Euc[2]}
    (hx₁ : x ∈ interior T₁.closedInterior) (hx₂ : x ∈ T₂.closedInterior) : T₁ = T₂ := by
  by_contra hne
  rw [← closure_interior_closedInterior T₂] at hx₂
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx₁
  obtain ⟨z, hz2, hzB⟩ := Metric.mem_closure_iff.mp hx₂ r hr
  exact Set.disjoint_left.mp (hmesh.disjoint_interior hT₁ hT₂ hne)
    (hball (Metric.mem_ball_comm.mp hzB)) hz2

private lemma eq_or_eq_of_mem_openSimplexFace_of_mem_closedInterior {Ω : Set Euc[2]}
    {mesh : Finset MeshSimplex[2]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    {T₁ T₃ S : MeshSimplex[2]} (hT₁ : T₁ ∈ mesh) (hT₃ : T₃ ∈ mesh) (hS : S ∈ mesh)
    {i₁ i₃ : Fin 3} (hface : simplexFace T₁ i₁ = simplexFace T₃ i₃)
    (hnorm : simplexOutwardNormal T₃ i₃ = -simplexOutwardNormal T₁ i₁)
    {x : Euc[2]} (hx : x ∈ openSimplexFace T₁ i₁) (hxS : x ∈ S.closedInterior) :
    S = T₁ ∨ S = T₃ := by
  by_contra hne
  push Not at hne
  have hx₃ : x ∈ openSimplexFace T₃ i₃ := mem_openSimplexFace_of_simplexFace_eq hface hx
  obtain ⟨δ₁, hδ₁, _, hb₁, _⟩ := exists_ball_interior_of_mem_openSimplexFace T₁ i₁ hx
  obtain ⟨δ₃, hδ₃, _, hb₃, _⟩ := exists_ball_interior_of_mem_openSimplexFace T₃ i₃ hx₃
  let δ := min δ₁ δ₃
  have hδ : 0 < δ := lt_min hδ₁ hδ₃
  have hthr₁ : ⟪x, simplexOutwardNormal T₁ i₁⟫ = simplexFacetThreshold T₁ i₁ :=
    (openSimplexFace_eq_openPolyhedronFacet T₁ i₁ ▸ hx).2.1
  have hthr₃ : ⟪x, simplexOutwardNormal T₃ i₃⟫ = simplexFacetThreshold T₃ i₃ :=
    (openSimplexFace_eq_openPolyhedronFacet T₃ i₃ ▸ hx₃).2.1
  have hthr_neg : simplexFacetThreshold T₃ i₃ = -simplexFacetThreshold T₁ i₁ := by
    rw [← hthr₃, hnorm, inner_neg_right, hthr₁]
  have hball_sub : Metric.ball x δ ⊆ T₁.closedInterior ∪ T₃.closedInterior := fun w hw ↦ by
    by_cases hside : ⟪w, simplexOutwardNormal T₁ i₁⟫ ≤ simplexFacetThreshold T₁ i₁
    · exact Or.inl (hb₁ w ((Metric.ball_subset_ball (min_le_left _ _)) hw) hside)
    · have hw₃ : ⟪w, simplexOutwardNormal T₃ i₃⟫ ≤ simplexFacetThreshold T₃ i₃ := by
        rw [hnorm, inner_neg_right, hthr_neg]; linarith
      exact Or.inr (hb₃ w ((Metric.ball_subset_ball (min_le_right _ _)) hw) hw₃)
  let U : Set Euc[2] := Metric.ball x δ ∩ interior S.closedInterior
  have hU_open : IsOpen U := isOpen_ball.inter isOpen_interior
  have hU_ne : U.Nonempty := by
    rw [← closure_interior_closedInterior S] at hxS
    obtain ⟨w, hwS, hwB⟩ := Metric.mem_closure_iff.mp hxS δ hδ
    exact ⟨w, Metric.mem_ball_comm.mp hwB, hwS⟩
  have hU_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
  have hU_sub_fr : U ⊆ frontier T₁.closedInterior ∪ frontier T₃.closedInterior :=
    fun w ⟨hwB, hwS⟩ ↦ by
      have hnot₁ : w ∉ interior T₁.closedInterior :=
        Set.disjoint_right.mp (hmesh.disjoint_interior hT₁ hS hne.1.symm) hwS
      have hnot₃ : w ∉ interior T₃.closedInterior :=
        Set.disjoint_right.mp (hmesh.disjoint_interior hT₃ hS hne.2.symm) hwS
      rcases hball_sub hwB with hw₁ | hw₃
      · exact Or.inl ((isClosed_closedInterior T₁).frontier_eq ▸ ⟨hw₁, hnot₁⟩)
      · exact Or.inr ((isClosed_closedInterior T₃).frontier_eq ▸ ⟨hw₃, hnot₃⟩)
  have hU_zero : volume U = 0 :=
    measure_mono_null hU_sub_fr
      (measure_union_null (volume_frontier_closedInterior_eq_zero T₁)
        (volume_frontier_closedInterior_eq_zero T₃))
  exact hU_pos.ne' hU_zero

private lemma eq_of_mem_openSimplexFace_boundary_of_convex {Ω : Set Euc[2]}
    {mesh : Finset MeshSimplex[2]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (hconv : Convex ℝ Ω) {T S : MeshSimplex[2]} (hT : T ∈ mesh) (hS : S ∈ mesh) {i : Fin 3}
    (hbd : simplexFace T i ⊆ frontier Ω) {x : Euc[2]} (hx : x ∈ openSimplexFace T i)
    (hxS : x ∈ S.closedInterior) : S = T := by
  let ν := simplexOutwardNormal T i
  let a := simplexFacetThreshold T i
  have hν : ‖ν‖ = 1 := norm_simplexOutwardNormal T i
  obtain ⟨δ, hδ, hb_int, _, _⟩ := exists_ball_interior_of_mem_openSimplexFace T i hx
  have hxa : ⟪x, ν⟫ = a := (openSimplexFace_eq_openPolyhedronFacet T i ▸ hx).2.1
  have hx_fr : x ∈ frontier Ω := hbd (openSimplexFace_subset_simplexFace T i hx)
  have hhalf : ∀ w ∈ Ω, ⟪w, ν⟫ < a := by
    by_contra hnot
    push Not at hnot
    obtain ⟨w, hwΩ, hwa⟩ := hnot
    obtain ⟨ε, hε, hw_ball⟩ := Metric.isOpen_iff.mp hmesh.isOpen w hwΩ
    let w' := w + (ε / 2) • ν
    have hw'Ω : w' ∈ Ω := hw_ball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), hν, mul_one]
      exact half_lt_self hε)
    have hw'a : a < ⟪w', ν⟫ := by
      have h1 : ⟪w', ν⟫ = ⟪w, ν⟫ + (ε / 2) * ⟪ν, ν⟫ := by
        dsimp only [w']; rw [inner_add_left, real_inner_smul_left]
      rw [real_inner_self_eq_norm_sq, hν, one_pow, mul_one] at h1
      linarith
    let s := δ / (2 * (‖x - w'‖ + 1))
    have hs_pos : 0 < s := by positivity
    let y₀ := x + s • (x - w')
    have hy₀_ball : y₀ ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hs_pos.le]
      have hle : s * ‖x - w'‖ ≤ δ / 2 := by
        dsimp only [s]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [norm_nonneg (x - w')]
      linarith
    have hy₀_lt : ⟪y₀, ν⟫ < a := by
      have h1 : ⟪y₀, ν⟫ = ⟪x, ν⟫ + s * (⟪x, ν⟫ - ⟪w', ν⟫) := by
        dsimp only [y₀]; rw [inner_add_left, real_inner_smul_left, inner_sub_left]
      rw [hxa] at h1
      nlinarith
    have hy₀_Ω : y₀ ∈ Ω := hmesh.interior_subset hT (hb_int y₀ hy₀_ball hy₀_lt)
    have hx_seg : x ∈ segment ℝ y₀ w' := by
      refine ⟨1 / (1 + s), s / (1 + s), by positivity, by positivity, by field_simp, ?_⟩
      ext j
      have hden : 1 + s ≠ 0 := by positivity
      change (1 / (1 + s)) * (x.ofLp j + s * (x.ofLp j - w'.ofLp j)) +
          (s / (1 + s)) * w'.ofLp j = x.ofLp j
      field_simp
      ring
    exact hx_fr.2 (by rw [hmesh.isOpen.interior_eq]; exact hconv.segment_subset hy₀_Ω hw'Ω hx_seg)
  rw [← closure_interior_closedInterior S] at hxS
  obtain ⟨z, hzS, hzB⟩ := Metric.mem_closure_iff.mp hxS δ hδ
  have hzΩ : z ∈ Ω := hmesh.interior_subset hS hzS
  have hzT : z ∈ interior T.closedInterior := hb_int z (Metric.mem_ball_comm.mp hzB) (hhalf z hzΩ)
  by_contra hne
  exact Set.disjoint_left.mp (hmesh.disjoint_interior hS hT hne) hzS hzT

private lemma continuousOn_biUnion_isClosed {ι F : Type*} [NormedAddCommGroup F]
    (s : Finset ι) (C : ι → Set Euc[2]) (hC : ∀ i ∈ s, IsClosed (C i)) (f : Euc[2] → F)
    (hf : ∀ i ∈ s, ContinuousOn f (C i)) :
    ContinuousOn f (⋃ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hU : (⋃ i ∈ insert a s, C i) = C a ∪ ⋃ i ∈ s, C i := by
      ext x; simp
    rw [hU]
    refine (hf a (Finset.mem_insert_self a s)).union_of_isClosed
      (ih (fun i hi ↦ hC i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))
      (hC a (Finset.mem_insert_self a s))
      (isClosed_biUnion_finset fun i hi ↦ hC i (Finset.mem_insert_of_mem hi))

end MeshGluingHelpers

/-! ### 2. Global Nodal Interpolation Operators (`H¹₀(Ω)` and Convex Domains) -/

section GlobalInterpolationOperators

theorem eq_zero_simplexLagrangeInterpFun_of_mem_frontier_of_mem_w1p0 {Ω : Set Euc[2]}
    {mesh : Finset MeshSimplex[2]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    {T : MeshSimplex[2]} (hT : T ∈ mesh) {k : ℕ} (hk : 1 ≤ k)
    {u : Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1)}
    (hu0 : Wkp.firstOrder k u ∈ w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2)
    {x : Euc[2]} (hxT : x ∈ T.closedInterior) (hxfr : x ∈ frontier Ω) :
    simplexLagrangeInterpFun T k
        (triangleWkpToCont T hk (Wkp.restrictL (hmesh.interior_subset hT) (k + 1) u)) x = 0 := by
  rcases classify_mem_closedInterior T hxT with hxi | ⟨i, hxo⟩ | ⟨a, rfl⟩
  · exact (hxfr.2 (by rw [hmesh.isOpen.interior_eq]; exact hmesh.interior_subset hT hxi)).elim
  · have hbd : simplexFace T i ⊆ frontier Ω := by
      rcases hmesh.facet_dichotomy hT i with hbd | ⟨hopen, _⟩
      · exact hbd
      · exact (hxfr.2 (by rw [hmesh.isOpen.interior_eq]; exact hopen hxo)).elim
    have heq0 := eqOn_segment_of_eq_principalNode hk
      (simplexLagrangeInterpFun_mem T k _) (Submodule.zero_mem _)
      (T.points (Fin.succAbove i 0)) (T.points (Fin.succAbove i 1)) fun j ↦ by
        have hnode := (principalNode_facePrincipalLattice T i hk j).symm
        rw [hnode, simplexLagrangeInterpFun_apply_principalNode, Pi.zero_apply]
        have hmem_face : T.principalNode (facePrincipalLattice i k j) ∈ simplexFace T i := by
          rw [simplexFace_eq_segment_succAbove]
          rw [principalNode_facePrincipalLattice T i hk j]
          refine ⟨1 - (j : ℝ) / k, (j : ℝ) / k, ?_, by positivity, by ring, rfl⟩
          have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
          rw [sub_nonneg, div_le_one hkpos]
          exact Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)
        exact triangleWkpToCont_eq_zero_on_boundaryFacet_of_mem_w1p0 hmesh hT hbd hk hu0 _ hmem_face
    exact heq0 (simplexFace_eq_segment_succAbove T i ▸ openSimplexFace_subset_simplexFace T i hxo)
  · rw [simplexLagrangeInterpFun_apply_vertex T hk]
    exact triangleWkpToCont_eq_zero_of_mem_frontier_of_mem_w1p0 hmesh hT hk hu0 hxT hxfr

theorem eq_simplexLagrangeInterpFun_of_mem_inter_of_mem_w1p0 {Ω : Set Euc[2]}
    {mesh : Finset MeshSimplex[2]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    {T₁ T₂ : MeshSimplex[2]} (hT₁ : T₁ ∈ mesh) (hT₂ : T₂ ∈ mesh) {k : ℕ} (hk : 1 ≤ k)
    {u : Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1)}
    (hu0 : Wkp.firstOrder k u ∈ w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2)
    {x : Euc[2]} (hx₁ : x ∈ T₁.closedInterior) (hx₂ : x ∈ T₂.closedInterior) :
    simplexLagrangeInterpFun T₁ k
        (triangleWkpToCont T₁ hk (Wkp.restrictL (hmesh.interior_subset hT₁) (k + 1) u)) x =
      simplexLagrangeInterpFun T₂ k
        (triangleWkpToCont T₂ hk (Wkp.restrictL (hmesh.interior_subset hT₂) (k + 1) u)) x := by
  by_cases hxΩ : x ∈ Ω
  · have hshared_face : ∀ {S₁ S₂ : MeshSimplex[2]} (hS₁ : S₁ ∈ mesh) (hS₂ : S₂ ∈ mesh)
        {i₁ i₂ : Fin 3}, simplexFace S₁ i₁ = simplexFace S₂ i₂ → x ∈ simplexFace S₁ i₁ →
        simplexLagrangeInterpFun S₁ k
            (triangleWkpToCont S₁ hk (Wkp.restrictL (hmesh.interior_subset hS₁) (k + 1) u)) x =
          simplexLagrangeInterpFun S₂ k
            (triangleWkpToCont S₂ hk (Wkp.restrictL (hmesh.interior_subset hS₂) (k + 1) u)) x := by
      intro S₁ S₂ hS₁ hS₂ i₁ i₂ hface hxF
      let g₁ := triangleWkpToCont S₁ hk (Wkp.restrictL (hmesh.interior_subset hS₁) (k + 1) u)
      let g₂ := triangleWkpToCont S₂ hk (Wkp.restrictL (hmesh.interior_subset hS₂) (k + 1) u)
      have hstep1 : EqOn (simplexLagrangeInterpFun S₁ k g₁) (simplexLagrangeInterpFun S₁ k g₂)
          (simplexFace S₁ i₁) := by
        rw [simplexFace_eq_segment_succAbove S₁ i₁]
        refine eqOn_segment_of_eq_principalNode hk (simplexLagrangeInterpFun_mem S₁ k g₁)
          (simplexLagrangeInterpFun_mem S₁ k g₂) _ _ fun j ↦ ?_
        have hnode := (principalNode_facePrincipalLattice S₁ i₁ hk j).symm
        rw [hnode, simplexLagrangeInterpFun_apply_principalNode,
          simplexLagrangeInterpFun_apply_principalNode]
        have hm₁ : S₁.principalNode (facePrincipalLattice i₁ k j) ∈ S₁.closedInterior :=
          S₁.principalNode_mem_closedInterior _
        have hm₂ : S₁.principalNode (facePrincipalLattice i₁ k j) ∈ S₂.closedInterior := by
          have hmf : S₁.principalNode (facePrincipalLattice i₁ k j) ∈ simplexFace S₁ i₁ := by
            rw [simplexFace_eq_segment_succAbove, principalNode_facePrincipalLattice S₁ i₁ hk j]
            have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
            refine ⟨1 - (j : ℝ) / k, (j : ℝ) / k, ?_, by positivity, by ring, rfl⟩
            rw [sub_nonneg, div_le_one hkpos]; exact Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)
          exact (hface ▸ hmf).1
        exact triangleWkpToCont_eq_of_mem_inter_of_mem_w1p0 hmesh hS₁ hS₂ hk hu0 hm₁ hm₂
      exact (hstep1 hxF).trans (eqOn_simplexFace_of_sharedFace hface hk g₂ hxF)
    rcases classify_mem_closedInterior T₁ hx₁ with hx₁i | ⟨i₁, hx₁o⟩ | ⟨a₁, rfl⟩
    · obtain rfl := eq_of_mem_interior_of_mem_closedInterior hmesh hT₁ hT₂ hx₁i hx₂; rfl
    · have hnbd : ¬ simplexFace T₁ i₁ ⊆ frontier Ω := fun hbd ↦
        (hmesh.isOpen.frontier_eq ▸ hbd (openSimplexFace_subset_simplexFace T₁ i₁ hx₁o)).2 hxΩ
      rcases hmesh.facet_dichotomy hT₁ i₁ with hbd | ⟨_, T₃, hT₃, i₃, hface, hnorm⟩
      · exact (hnbd hbd).elim
      · rcases eq_or_eq_of_mem_openSimplexFace_of_mem_closedInterior hmesh hT₁ hT₃ hT₂ hface hnorm
            hx₁o hx₂ with rfl | rfl
        · rfl
        · exact hshared_face hT₁ hT₃ hface (openSimplexFace_subset_simplexFace T₁ i₁ hx₁o)
    · rcases classify_mem_closedInterior T₂ hx₂ with hx₂i | ⟨i₂, hx₂o⟩ | ⟨a₂, ha₂⟩
      · obtain rfl := eq_of_mem_interior_of_mem_closedInterior hmesh hT₂ hT₁ hx₂i hx₁; rfl
      · have hnbd : ¬ simplexFace T₂ i₂ ⊆ frontier Ω := fun hbd ↦
          (hmesh.isOpen.frontier_eq ▸ hbd (openSimplexFace_subset_simplexFace T₂ i₂ hx₂o)).2 hxΩ
        rcases hmesh.facet_dichotomy hT₂ i₂ with hbd | ⟨_, T₃, hT₃, i₃, hface, hnorm⟩
        · exact (hnbd hbd).elim
        · rcases eq_or_eq_of_mem_openSimplexFace_of_mem_closedInterior hmesh hT₂ hT₃ hT₁ hface hnorm
              hx₂o hx₁ with rfl | rfl
          · rfl
          · exact (hshared_face hT₂ hT₃ hface (openSimplexFace_subset_simplexFace T₂ i₂ hx₂o)).symm
      · rw [simplexLagrangeInterpFun_apply_vertex T₁ hk, ha₂,
          simplexLagrangeInterpFun_apply_vertex T₂ hk, ← ha₂]
        exact triangleWkpToCont_eq_of_mem_inter_of_mem_w1p0 hmesh hT₁ hT₂ hk hu0 hx₁ hx₂
  · have hxfr : x ∈ frontier Ω := by
      rw [hmesh.isOpen.frontier_eq]
      exact ⟨hmesh.closedInterior_subset_closure hT₁ hx₁, hxΩ⟩
    exact (eq_zero_simplexLagrangeInterpFun_of_mem_frontier_of_mem_w1p0 hmesh hT₁ hk hu0 hx₁
      hxfr).trans
      (eq_zero_simplexLagrangeInterpFun_of_mem_frontier_of_mem_w1p0 hmesh hT₂ hk hu0 hx₂ hxfr).symm

/-- Underlying pointwise function of `globalNodalInterpW1p0`. -/
def globalNodalInterpW1p0Fun {Ω : Set Euc[2]}
    {mesh : Finset MeshSimplex[2]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    {k : ℕ} (hk : 1 ≤ k) (u : Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1)) (x : Euc[2]) : ℝ :=
  @dite ℝ (x ∈ ⋃ T ∈ mesh, T.closedInterior) (Classical.dec _)
    (fun hx ↦
      let T := Classical.choose (mem_iUnion₂.mp hx)
      have hT : T ∈ mesh := (Classical.choose_spec (mem_iUnion₂.mp hx)).1
      simplexLagrangeInterpFun T k
        (triangleWkpToCont T hk (Wkp.restrictL (hmesh.interior_subset hT) (k + 1) u)) x)
    (fun _ ↦ 0)

private lemma globalNodalInterpW1p0Fun_eqOn {Ω : Set Euc[2]}
    {mesh : Finset MeshSimplex[2]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    {k : ℕ} (hk : 1 ≤ k) {u : Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1)}
    (hu0 : Wkp.firstOrder k u ∈ w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2)
    {T : MeshSimplex[2]} (hT : T ∈ mesh) :
    EqOn (globalNodalInterpW1p0Fun hmesh hk u)
      (simplexLagrangeInterpFun T k
        (triangleWkpToCont T hk (Wkp.restrictL (hmesh.interior_subset hT) (k + 1) u)))
      T.closedInterior := fun x hxT ↦ by
  have hx : x ∈ ⋃ S ∈ mesh, S.closedInterior := mem_biUnion hT hxT
  dsimp only [globalNodalInterpW1p0Fun]
  rw [dite_eq_left hx]
  let S := Classical.choose (mem_iUnion₂.mp hx)
  have hS : S ∈ mesh := (Classical.choose_spec (mem_iUnion₂.mp hx)).1
  have hxS : x ∈ S.closedInterior := (Classical.choose_spec (mem_iUnion₂.mp hx)).2
  exact eq_simplexLagrangeInterpFun_of_mem_inter_of_mem_w1p0 hmesh hS hT hk hu0 hxS hxT

/-- **Global degree-`k` conforming Lagrange nodal interpolant on `W^{k+1,2}(Ω) ∩ H¹₀(Ω)`** (`k ≥ 1`)
for any `(σ, Q)`-conforming planar mesh. -/
def globalNodalInterpW1p0 {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ} (hk : 1 ≤ k)
    (u : Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1))
    (hu0 : Wkp.firstOrder k u ∈ w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2) :
    ConformingScalarFE hmesh k where
  toFun := globalNodalInterpW1p0Fun hmesh hk u
  mem_submodule' := by
    refine ⟨?_, fun T hT ↦ ⟨_, simplexLagrangeInterpFun_mem T k _,
      globalNodalInterpW1p0Fun_eqOn hmesh hk hu0 hT⟩⟩
    rw [← hmesh.iUnion_closedInterior]
    refine continuousOn_biUnion_isClosed mesh (fun T ↦ T.closedInterior)
      (fun T _ ↦ isClosed_closedInterior T) _ fun T hT ↦ ?_
    have hc : ContinuousOn
        (simplexLagrangeInterpFun T k
          (triangleWkpToCont T hk (Wkp.restrictL (hmesh.interior_subset hT) (k + 1) u)))
        T.closedInterior :=
      (analyticOnNhd_of_mem_polyFunSubmodule
        (simplexLagrangeInterpFun_mem T k _)).continuous.continuousOn
    exact hc.congr fun _ hx ↦ globalNodalInterpW1p0Fun_eqOn hmesh hk hu0 hT hx
  eq_zero_of_notMem' x hx := by
    rw [← hmesh.iUnion_closedInterior] at hx
    dsimp only [globalNodalInterpW1p0Fun]
    exact dite_eq_right hx

theorem globalNodalInterpW1p0_apply_of_mem {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]}
    {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ} (hk : 1 ≤ k)
    {u : Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1)}
    (hu0 : Wkp.firstOrder k u ∈ w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2)
    {T : MeshSimplex[2]} (hT : T ∈ mesh) {x : Euc[2]} (hx : x ∈ T.closedInterior) :
    globalNodalInterpW1p0 hmesh hk u hu0 x =
      simplexLagrangeInterpFun T k
        (triangleWkpToCont T hk (Wkp.restrictL (hmesh.interior_subset hT) (k + 1) u)) x :=
  globalNodalInterpW1p0Fun_eqOn hmesh hk hu0 hT hx

theorem globalNodalInterpW1p0_mem_zeroOnFacets {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]}
    {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ} (hk : 1 ≤ k)
    (u : Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1))
    (hu0 : Wkp.firstOrder k u ∈ w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2) :
    globalNodalInterpW1p0 hmesh hk u hu0 ∈
      zeroOnFacetsScalarSubmodule hmesh k (boundaryMeshFacets Ω mesh) := by
  rw [mem_zeroOnFacetsScalarSubmodule_iff]
  rintro ⟨T, i⟩ hb x hx
  obtain ⟨hT, hbd⟩ := mem_boundaryMeshFacets_iff.mp hb
  rw [globalNodalInterpW1p0_apply_of_mem hmesh hk hu0 hT hx.1]
  exact eq_zero_simplexLagrangeInterpFun_of_mem_frontier_of_mem_w1p0 hmesh hT hk hu0 hx.1 (hbd hx)

theorem restrictL_scalarFEToW1p_globalNodalInterpW1p0 {Ω : Set Euc[2]}
    {mesh : Finset MeshSimplex[2]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    {k : ℕ} (hk : 1 ≤ k) (u : Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1))
    (hu0 : Wkp.firstOrder k u ∈ w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2)
    {T : MeshSimplex[2]} (hT : T ∈ mesh) :
    W1p.restrictL (triangleOpens_le hmesh hT)
        (scalarFEToW1p hmesh (globalNodalInterpW1p0 hmesh hk u hu0)) =
      triangleNodalInterpW1pL T hk
        (Wkp.restrictL (U := triangleOpens T) (hmesh.interior_subset hT) (k + 1) u) := by
  apply W1p.ext_value
  apply Lp.ext
  have h1 := W1p.value_restrictL_ae (triangleOpens_le hmesh hT)
    (scalarFEToW1p hmesh (globalNodalInterpW1p0 hmesh hk u hu0))
  have h2 := (value_scalarFEToW1p_ae hmesh (globalNodalInterpW1p0 hmesh hk u hu0)).filter_mono
    (ae_mono (Measure.restrict_mono (triangleOpens_le hmesh hT) le_rfl))
  have h3 := value_triangleNodalInterpW1pL_ae T hk
    (Wkp.restrictL (U := triangleOpens T) (hmesh.interior_subset hT) (k + 1) u)
  filter_upwards [h1, h2, h3, ae_restrict_mem (triangleOpens T).isOpen.measurableSet]
    with x hx1 hx2 hx3 hxT
  rw [hx1, hx2, hx3]
  exact globalNodalInterpW1p0_apply_of_mem hmesh hk hu0 hT (interior_subset hxT)

/-- **Global degree-`k` conforming vector Lagrange interpolant on `(W^{k+1,2}(Ω) ∩ H¹₀(Ω))²`**
(`k ≥ 1`) for any `(σ, Q)`-conforming planar mesh. -/
def globalVecNodalInterpW1p0 {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ} (hk : 1 ≤ k)
    (u : Fin 2 → Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1))
    (hu0 : ∀ c : Fin 2, Wkp.firstOrder k (u c) ∈ w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2) :
    ConformingVecFE hmesh k :=
  ConformingFE.coordEquiv.symm fun c ↦ globalNodalInterpW1p0 hmesh hk (u c) (hu0 c)

@[simp, grind =]
theorem coord_globalVecNodalInterpW1p0 {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ} (hk : 1 ≤ k)
    (u : Fin 2 → Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1))
    (hu0 : ∀ c : Fin 2, Wkp.firstOrder k (u c) ∈ w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2)
    (c : Fin 2) :
    (globalVecNodalInterpW1p0 hmesh hk u hu0).coord c =
      globalNodalInterpW1p0 hmesh hk (u c) (hu0 c) :=
  rfl

theorem globalVecNodalInterpW1p0_mem_zeroOnFacets {Ω : Set Euc[2]}
    {mesh : Finset MeshSimplex[2]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    {k : ℕ} (hk : 1 ≤ k) (u : Fin 2 → Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1))
    (hu0 : ∀ c : Fin 2, Wkp.firstOrder k (u c) ∈ w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2) :
    globalVecNodalInterpW1p0 hmesh hk u hu0 ∈
      zeroOnFacetsVecSubmodule hmesh k (boundaryMeshFacets Ω mesh) := by
  rw [mem_zeroOnFacetsVecSubmodule_iff]
  rintro ⟨T, i⟩ hb x hx
  ext c
  change (globalNodalInterpW1p0 hmesh hk (u c) (hu0 c)) x = 0
  exact mem_zeroOnFacetsScalarSubmodule_iff.mp
    (globalNodalInterpW1p0_mem_zeroOnFacets hmesh hk (u c) (hu0 c)) (T, i) hb x hx

/-- Continuous representative on `closure Ω` of `u ∈ W^{k+1,2}(Ω)` on a bounded convex planar
domain `Ω`. -/
def convexWkpToCont {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]}
    {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q) (hconv : Convex ℝ Ω)
    {k : ℕ} (hk : 1 ≤ k) (u : Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1)) (x : Euc[2]) : ℝ :=
  let bcfMap := (exists_boundedContinuousL_of_convex (U := ⟨Ω, hmesh.isOpen⟩) hconv
    hmesh.isBounded hk).choose
  @dite ℝ (x ∈ closure Ω) (Classical.dec _) (fun hx ↦ bcfMap u ⟨x, hx⟩) (fun _ ↦ 0)

private lemma convexWkpToCont_continuousOn_closure {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]}
    {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q) (hconv : Convex ℝ Ω)
    {k : ℕ} (hk : 1 ≤ k) (u : Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1)) :
    ContinuousOn (convexWkpToCont hmesh hconv hk u) (closure Ω) := by
  let bcfMap := (exists_boundedContinuousL_of_convex (U := ⟨Ω, hmesh.isOpen⟩) hconv
    hmesh.isBounded hk).choose
  have hc : Continuous fun z : closure Ω ↦ bcfMap u z := (bcfMap u).continuous
  rw [continuousOn_iff_continuous_domRestrict]
  convert hc using 1
  ext ⟨z, hz⟩
  exact dite_eq_left hz

private lemma convexWkpToCont_eqOn_triangle {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]}
    {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q) (hconv : Convex ℝ Ω)
    {k : ℕ} (hk : 1 ≤ k) (u : Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1))
    {T : MeshSimplex[2]} (hT : T ∈ mesh) :
    EqOn (convexWkpToCont hmesh hconv hk u)
      (triangleWkpToCont T hk
        (Wkp.restrictL (U := triangleOpens T) (hmesh.interior_subset hT) (k + 1) u))
      T.closedInterior := by
  let Ωo : Opens Euc[2] := ⟨Ω, hmesh.isOpen⟩
  let u_T := Wkp.restrictL (U := triangleOpens T) (hmesh.interior_subset hT) (k + 1) u
  have hspec := (exists_boundedContinuousL_of_convex (U := Ωo) hconv hmesh.isBounded hk).choose_spec
  have hae : (convexWkpToCont hmesh hconv hk u : Euc[2] → ℝ)
      =ᵐ[volume.restrict (interior T.closedInterior)] triangleWkpToCont T hk u_T := by
    have h1 : ∀ᵐ z ∂volume.restrict Ω,
        Wkp.value (k + 1) u z = convexWkpToCont hmesh hconv hk u z := by
      filter_upwards [ae_restrict_of_ae (hspec u),
        ae_restrict_mem hmesh.isOpen.measurableSet] with z hz hzΩ
      dsimp only [convexWkpToCont]
      rw [dite_eq_left (subset_closure hzΩ)]
      exact (hz hzΩ).symm
    have h2 := h1.filter_mono (ae_mono (Measure.restrict_mono (hmesh.interior_subset hT) le_rfl))
    have h3 : (Wkp.value (k + 1) u_T : Euc[2] → ℝ)
        =ᵐ[volume.restrict (interior T.closedInterior)] Wkp.value (k + 1) u := by
      rw [← coe_triangleOpens]
      exact Wkp.value_restrictL_ae (U := triangleOpens T) (hmesh.interior_subset hT) (k + 1) u
    have h4 := triangleWkpToCont_ae_eq T hk u_T
    filter_upwards [h2, h3, h4] with z hz2 hz3 hz4
    exact hz2.symm.trans (hz3.symm.trans hz4)
  have heq_int : EqOn (convexWkpToCont hmesh hconv hk u) (triangleWkpToCont T hk u_T)
      (interior T.closedInterior) :=
    Measure.eqOn_open_of_ae_eq hae isOpen_interior
      ((convexWkpToCont_continuousOn_closure hmesh hconv hk u).mono
        (interior_subset.trans (hmesh.closedInterior_subset_closure hT)))
      ((continuousOn_triangleWkpToCont T hk u_T).mono interior_subset)
  intro x hx
  rw [← closure_interior_closedInterior T] at hx
  have hct1 := (convexWkpToCont_continuousOn_closure hmesh hconv hk u).mono
    (hmesh.closedInterior_subset_closure hT)
  have hct2 := continuousOn_triangleWkpToCont T hk u_T
  rw [← closure_interior_closedInterior T] at hct1 hct2
  have : (nhdsWithin x (interior T.closedInterior)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact tendsto_nhds_unique
    ((hct1 x hx).mono_left (nhdsWithin_mono x subset_closure))
    (((hct2 x hx).mono_left (nhdsWithin_mono x subset_closure)).congr'
      (eventuallyEq_nhdsWithin_iff.mpr (.of_forall fun _ hy ↦ (heq_int hy).symm)))

theorem eq_simplexLagrangeInterpFun_of_mem_inter_of_convex {Ω : Set Euc[2]}
    {mesh : Finset MeshSimplex[2]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (hconv : Convex ℝ Ω) {T₁ T₂ : MeshSimplex[2]} (hT₁ : T₁ ∈ mesh) (hT₂ : T₂ ∈ mesh)
    {k : ℕ} (hk : 1 ≤ k) (u : Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1))
    {x : Euc[2]} (hx₁ : x ∈ T₁.closedInterior) (hx₂ : x ∈ T₂.closedInterior) :
    simplexLagrangeInterpFun T₁ k (convexWkpToCont hmesh hconv hk u) x =
      simplexLagrangeInterpFun T₂ k (convexWkpToCont hmesh hconv hk u) x := by
  rcases classify_mem_closedInterior T₁ hx₁ with hx₁i | ⟨i₁, hx₁o⟩ | ⟨a₁, rfl⟩
  · obtain rfl := eq_of_mem_interior_of_mem_closedInterior hmesh hT₁ hT₂ hx₁i hx₂; rfl
  · rcases hmesh.facet_dichotomy hT₁ i₁ with hbd | ⟨_, T₃, hT₃, i₃, hface, hnorm⟩
    · obtain rfl := eq_of_mem_openSimplexFace_boundary_of_convex hmesh hconv hT₁ hT₂ hbd hx₁o hx₂
      rfl
    · rcases eq_or_eq_of_mem_openSimplexFace_of_mem_closedInterior hmesh hT₁ hT₃ hT₂ hface hnorm
          hx₁o hx₂ with rfl | rfl
      · rfl
      · exact eqOn_simplexFace_of_sharedFace hface hk _
          (openSimplexFace_subset_simplexFace T₁ i₁ hx₁o)
  · rcases classify_mem_closedInterior T₂ hx₂ with hx₂i | ⟨i₂, hx₂o⟩ | ⟨a₂, ha₂⟩
    · obtain rfl := eq_of_mem_interior_of_mem_closedInterior hmesh hT₂ hT₁ hx₂i hx₁; rfl
    · rcases hmesh.facet_dichotomy hT₂ i₂ with hbd | ⟨_, T₃, hT₃, i₃, hface, hnorm⟩
      · obtain rfl := eq_of_mem_openSimplexFace_boundary_of_convex hmesh hconv hT₂ hT₁ hbd hx₂o hx₁
        rfl
      · rcases eq_or_eq_of_mem_openSimplexFace_of_mem_closedInterior hmesh hT₂ hT₃ hT₁ hface hnorm
            hx₂o hx₁ with rfl | rfl
        · rfl
        · exact (eqOn_simplexFace_of_sharedFace hface hk _
            (openSimplexFace_subset_simplexFace T₂ i₂ hx₂o)).symm
    · rw [simplexLagrangeInterpFun_apply_vertex T₁ hk, ha₂,
        simplexLagrangeInterpFun_apply_vertex T₂ hk]

/-- Underlying pointwise function of `globalNodalInterpConvex`. -/
def globalNodalInterpConvexFun {Ω : Set Euc[2]}
    {mesh : Finset MeshSimplex[2]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (hconv : Convex ℝ Ω) {k : ℕ} (hk : 1 ≤ k)
    (u : Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1)) (x : Euc[2]) : ℝ :=
  @dite ℝ (x ∈ ⋃ T ∈ mesh, T.closedInterior) (Classical.dec _)
    (fun hx ↦
      let T := Classical.choose (mem_iUnion₂.mp hx)
      simplexLagrangeInterpFun T k (convexWkpToCont hmesh hconv hk u) x)
    (fun _ ↦ 0)

private lemma globalNodalInterpConvexFun_eqOn {Ω : Set Euc[2]}
    {mesh : Finset MeshSimplex[2]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (hconv : Convex ℝ Ω) {k : ℕ} (hk : 1 ≤ k)
    (u : Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1)) {T : MeshSimplex[2]} (hT : T ∈ mesh) :
    EqOn (globalNodalInterpConvexFun hmesh hconv hk u)
      (simplexLagrangeInterpFun T k (convexWkpToCont hmesh hconv hk u)) T.closedInterior := by
  intro x hxT
  have hx : x ∈ ⋃ S ∈ mesh, S.closedInterior := mem_biUnion hT hxT
  dsimp only [globalNodalInterpConvexFun]
  rw [dite_eq_left hx]
  let S := Classical.choose (mem_iUnion₂.mp hx)
  have hS : S ∈ mesh := (Classical.choose_spec (mem_iUnion₂.mp hx)).1
  have hxS : x ∈ S.closedInterior := (Classical.choose_spec (mem_iUnion₂.mp hx)).2
  exact eq_simplexLagrangeInterpFun_of_mem_inter_of_convex hmesh hconv hS hT hk u hxS hxT

/-- **Global degree-`k` conforming Lagrange nodal interpolant on `W^{k+1,2}(Ω)`** (`k ≥ 1`)
without boundary conditions on any convex `(σ, Q)`-conforming planar mesh. -/
def globalNodalInterpConvex {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (hconv : Convex ℝ Ω) {k : ℕ} (hk : 1 ≤ k)
    (u : Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1)) : ConformingScalarFE hmesh k where
  toFun := globalNodalInterpConvexFun hmesh hconv hk u
  mem_submodule' := by
    refine ⟨?_, fun T hT ↦ ⟨_, simplexLagrangeInterpFun_mem T k _,
      globalNodalInterpConvexFun_eqOn hmesh hconv hk u hT⟩⟩
    rw [← hmesh.iUnion_closedInterior]
    refine continuousOn_biUnion_isClosed mesh (fun T ↦ T.closedInterior)
      (fun T _ ↦ isClosed_closedInterior T) _ fun T hT ↦ ?_
    have hc : ContinuousOn
        (simplexLagrangeInterpFun T k (convexWkpToCont hmesh hconv hk u)) T.closedInterior :=
      (analyticOnNhd_of_mem_polyFunSubmodule
        (simplexLagrangeInterpFun_mem T k _)).continuous.continuousOn
    exact hc.congr fun _ hx ↦ globalNodalInterpConvexFun_eqOn hmesh hconv hk u hT hx
  eq_zero_of_notMem' x hx := by
    rw [← hmesh.iUnion_closedInterior] at hx
    dsimp only [globalNodalInterpConvexFun]
    exact dite_eq_right hx

theorem globalNodalInterpConvex_apply_of_mem {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]}
    {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q) (hconv : Convex ℝ Ω)
    {k : ℕ} (hk : 1 ≤ k) (u : Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1))
    {T : MeshSimplex[2]} (hT : T ∈ mesh) {x : Euc[2]} (hx : x ∈ T.closedInterior) :
    globalNodalInterpConvex hmesh hconv hk u x =
      simplexLagrangeInterpFun T k (convexWkpToCont hmesh hconv hk u) x :=
  globalNodalInterpConvexFun_eqOn hmesh hconv hk u hT hx

theorem restrictL_scalarFEToW1p_globalNodalInterpConvex {Ω : Set Euc[2]}
    {mesh : Finset MeshSimplex[2]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (hconv : Convex ℝ Ω) {k : ℕ} (hk : 1 ≤ k) (u : Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1))
    {T : MeshSimplex[2]} (hT : T ∈ mesh) :
    W1p.restrictL (triangleOpens_le hmesh hT)
        (scalarFEToW1p hmesh (globalNodalInterpConvex hmesh hconv hk u)) =
      triangleNodalInterpW1pL T hk
        (Wkp.restrictL (U := triangleOpens T) (hmesh.interior_subset hT) (k + 1) u) := by
  apply W1p.ext_value
  apply Lp.ext
  have h1 := W1p.value_restrictL_ae (triangleOpens_le hmesh hT)
    (scalarFEToW1p hmesh (globalNodalInterpConvex hmesh hconv hk u))
  have h2 := (value_scalarFEToW1p_ae hmesh (globalNodalInterpConvex hmesh hconv hk u)).filter_mono
    (ae_mono (Measure.restrict_mono (triangleOpens_le hmesh hT) le_rfl))
  have h3 := value_triangleNodalInterpW1pL_ae T hk
    (Wkp.restrictL (U := triangleOpens T) (hmesh.interior_subset hT) (k + 1) u)
  filter_upwards [h1, h2, h3, ae_restrict_mem (triangleOpens T).isOpen.measurableSet]
    with x hx1 hx2 hx3 hxT
  rw [hx1, hx2, hx3, globalNodalInterpConvex_apply_of_mem hmesh hconv hk u hT (interior_subset hxT)]
  have hpoly_eq :
      simplexLagrangeInterpFun T k (convexWkpToCont hmesh hconv hk u) =
        simplexLagrangeInterpFun T k
          (triangleWkpToCont T hk
            (Wkp.restrictL (U := triangleOpens T) (hmesh.interior_subset hT) (k + 1) u)) := by
    refine sub_eq_zero.mp
      (T.eq_zero_of_forall_apply_euclidean_principalNode_eq_zero
        ((Module.polyFunSubmodule Euc[2] k).sub_mem
          (simplexLagrangeInterpFun_mem T k _) (simplexLagrangeInterpFun_mem T k _))
        fun α ↦ ?_)
    simp only [Pi.sub_apply, simplexLagrangeInterpFun_apply_principalNode]
    exact sub_eq_zero.mpr
      (convexWkpToCont_eqOn_triangle hmesh hconv hk u hT (T.principalNode_mem_closedInterior α))
  rw [hpoly_eq]

/-- **Global degree-`k` conforming vector Lagrange interpolant on `(W^{k+1,2}(Ω))²`** (`k ≥ 1`)
without boundary conditions on any convex `(σ, Q)`-conforming planar mesh. -/
def globalVecNodalInterpConvex {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (hconv : Convex ℝ Ω) {k : ℕ} (hk : 1 ≤ k)
    (u : Fin 2 → Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1)) : ConformingVecFE hmesh k :=
  ConformingFE.coordEquiv.symm fun c ↦ globalNodalInterpConvex hmesh hconv hk (u c)

@[simp, grind =]
theorem coord_globalVecNodalInterpConvex {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (hconv : Convex ℝ Ω) {k : ℕ} (hk : 1 ≤ k)
    (u : Fin 2 → Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1)) (c : Fin 2) :
    (globalVecNodalInterpConvex hmesh hconv hk u).coord c =
      globalNodalInterpConvex hmesh hconv hk (u c) :=
  rfl

end GlobalInterpolationOperators

/-! ### 3. Global Optimal-Order $O(h^{k+1})$ and $O(h^k)$ Bramble–Hilbert Error Bounds -/

section GlobalErrorBounds

private lemma restrictL_firstOrder {U Ωo : Opens Euc[2]} (hU : U ≤ Ωo) {k : ℕ}
    (u : Wkp volume Ωo 2 (k + 1)) :
    W1p.restrictL hU (Wkp.firstOrder k u) = Wkp.firstOrder k (Wkp.restrictL hU (k + 1) u) := by
  refine W1p.restrictL_eq_of_value_ae_eq hU ?_
  rw [Wkp.value_firstOrder, Wkp.value_firstOrder]
  exact (Wkp.value_restrictL_ae hU (k + 1) u).symm

private lemma sum_norm_iteratedGradient_restrictL_sq {Ω : Set Euc[2]}
    {mesh : Finset MeshSimplex[2]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    {k : ℕ} (u : Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1)) :
    ∑ T ∈ mesh.attach,
        ‖Wkp.iteratedGradient k
          (Wkp.restrictL (triangleOpens_le hmesh T.property) (k + 1) u)‖ ^ 2 =
      ‖Wkp.iteratedGradient k u‖ ^ 2 := by
  have hint_ig : IntegrableOn (fun x ↦ ‖Wkp.iteratedGradient k u x‖ ^ 2) Ω volume :=
    (Lp.memLp (Wkp.iteratedGradient k u)).norm.integrable_sq
  have hset : (∫ x in ↑(⟨Ω, hmesh.isOpen⟩ : Opens Euc[2]), ‖Wkp.iteratedGradient k u x‖ ^ 2) =
      ∫ x in Ω, ‖Wkp.iteratedGradient k u x‖ ^ 2 := rfl
  rw [← Lp.integral_norm_sq_eq_norm_sq, hset,
    hmesh.setIntegral_eq_sum_closedInterior hint_ig, ← Finset.sum_attach (s := mesh)]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [← Lp.integral_norm_sq_eq_norm_sq,
    ← Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T.val),
    ← coe_triangleOpens]
  refine integral_congr_ae ?_
  filter_upwards [Wkp.iteratedGradient_restrictL_ae (triangleOpens_le hmesh T.property) k u]
    with x hx
  rw [hx]

private lemma global_error_L2_le_of_local {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]}
    {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ} (hk : 1 ≤ k)
    (u : Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1)) (q : ConformingScalarFE hmesh k)
    (hres : ∀ (T : MeshSimplex[2]) (hT : T ∈ mesh),
      W1p.restrictL (triangleOpens_le hmesh hT) (scalarFEToW1p hmesh q) =
        triangleNodalInterpW1pL T hk
          (Wkp.restrictL (triangleOpens_le hmesh hT) (k + 1) u)) :
    ‖W1p.value (Wkp.firstOrder k u - scalarFEToW1p hmesh q)‖ ≤
      brambleHilbertRefConst k hk * (2 * simplexMeshDiam mesh) ^ (k + 1) *
        ‖Wkp.iteratedGradient k u‖ := by
  let e := Wkp.firstOrder k u - scalarFEToW1p hmesh q
  have hint_e : IntegrableOn (fun x ↦ (W1p.value e x) ^ 2) Ω volume := by
    have hm := (Lp.memLp (W1p.value e)).norm.integrable_sq
    simpa [IntegrableOn, Real.norm_eq_abs, sq_abs] using hm
  have hsum_e : ‖W1p.value e‖ ^ 2 =
      ∑ T ∈ mesh.attach,
        ‖W1p.value (Wkp.firstOrder k
          (Wkp.restrictL (triangleOpens_le hmesh T.property) (k + 1) u) -
          triangleNodalInterpW1pL T.val hk
            (Wkp.restrictL (triangleOpens_le hmesh T.property) (k + 1) u))‖ ^ 2 := by
    have hset : (∫ x in ↑(⟨Ω, hmesh.isOpen⟩ : Opens Euc[2]), (W1p.value e x) ^ 2) =
        ∫ x in Ω, (W1p.value e x) ^ 2 := rfl
    rw [← W1p.integral_value_sq_eq_norm_value_sq, hset,
      hmesh.setIntegral_eq_sum_closedInterior hint_e, ← Finset.sum_attach (s := mesh)]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have he_res : W1p.restrictL (triangleOpens_le hmesh T.property) e =
        Wkp.firstOrder k (Wkp.restrictL (triangleOpens_le hmesh T.property) (k + 1) u) -
        triangleNodalInterpW1pL T.val hk
          (Wkp.restrictL (triangleOpens_le hmesh T.property) (k + 1) u) :=
      (map_sub (W1p.restrictL (triangleOpens_le hmesh T.property)) (Wkp.firstOrder k u)
        (scalarFEToW1p hmesh q)).trans
        (congrArg₂ (· - ·) (restrictL_firstOrder (triangleOpens_le hmesh T.property) u)
          (hres T.val T.property))
    conv_lhs =>
      rw [← Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T.val),
        ← coe_triangleOpens T.val]
    conv_rhs => rw [← he_res, ← W1p.integral_value_sq_eq_norm_value_sq]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_restrictL_ae (triangleOpens_le hmesh T.property) e] with x hx
    rw [hx]
  have hbh_nn := (brambleHilbertRefConst_pos k hk).le
  have hh_nn := simplexMeshDiam_nonneg mesh
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), hsum_e]
  have hterm : ∀ T ∈ mesh.attach,
      ‖W1p.value (Wkp.firstOrder k
        (Wkp.restrictL (triangleOpens_le hmesh T.property) (k + 1) u) -
        triangleNodalInterpW1pL T.val hk
          (Wkp.restrictL (triangleOpens_le hmesh T.property) (k + 1) u))‖ ^ 2 ≤
      (brambleHilbertRefConst k hk * (2 * simplexMeshDiam mesh) ^ (k + 1)) ^ 2 *
        ‖Wkp.iteratedGradient k
          (Wkp.restrictL (triangleOpens_le hmesh T.property) (k + 1) u)‖ ^ 2 := by
    intro T _
    have hloc := norm_value_sub_triangleNodalInterpW1pL_le hk T.val
      (Wkp.restrictL (triangleOpens_le hmesh T.property) (k + 1) u)
    have hdiam : (2 * Metric.diam T.val.closedInterior) ^ (k + 1) ≤
        (2 * simplexMeshDiam mesh) ^ (k + 1) :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (le_simplexMeshDiam T.property) zero_le_two) _
    have hloc' : ‖W1p.value (Wkp.firstOrder k
        (Wkp.restrictL (triangleOpens_le hmesh T.property) (k + 1) u) -
        triangleNodalInterpW1pL T.val hk
          (Wkp.restrictL (triangleOpens_le hmesh T.property) (k + 1) u))‖ ≤
        (brambleHilbertRefConst k hk * (2 * simplexMeshDiam mesh) ^ (k + 1)) *
          ‖Wkp.iteratedGradient k
            (Wkp.restrictL (triangleOpens_le hmesh T.property) (k + 1) u)‖ :=
      hloc.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiam hbh_nn) (norm_nonneg _))
    exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hloc').trans_eq (by ring)
  calc ∑ T ∈ mesh.attach,
        ‖W1p.value (Wkp.firstOrder k
          (Wkp.restrictL (triangleOpens_le hmesh T.property) (k + 1) u) -
          triangleNodalInterpW1pL T.val hk
            (Wkp.restrictL (triangleOpens_le hmesh T.property) (k + 1) u))‖ ^ 2
      ≤ ∑ T ∈ mesh.attach,
          (brambleHilbertRefConst k hk * (2 * simplexMeshDiam mesh) ^ (k + 1)) ^ 2 *
            ‖Wkp.iteratedGradient k
              (Wkp.restrictL (triangleOpens_le hmesh T.property) (k + 1) u)‖ ^ 2 :=
        Finset.sum_le_sum hterm
    _ = (brambleHilbertRefConst k hk * (2 * simplexMeshDiam mesh) ^ (k + 1)) ^ 2 *
          ∑ T ∈ mesh.attach, ‖Wkp.iteratedGradient k
            (Wkp.restrictL (triangleOpens_le hmesh T.property) (k + 1) u)‖ ^ 2 := by
        rw [← Finset.mul_sum]
    _ = (brambleHilbertRefConst k hk * (2 * simplexMeshDiam mesh) ^ (k + 1) *
          ‖Wkp.iteratedGradient k u‖) ^ 2 := by
        rw [sum_norm_iteratedGradient_restrictL_sq hmesh u]; ring

private lemma global_error_H1_le_of_local {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]}
    {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ} (hk : 1 ≤ k)
    (u : Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1)) (q : ConformingScalarFE hmesh k)
    (hres : ∀ (T : MeshSimplex[2]) (hT : T ∈ mesh),
      W1p.restrictL (triangleOpens_le hmesh hT) (scalarFEToW1p hmesh q) =
        triangleNodalInterpW1pL T hk
          (Wkp.restrictL (triangleOpens_le hmesh hT) (k + 1) u)) :
    ‖W1p.gradient (Wkp.firstOrder k u - scalarFEToW1p hmesh q)‖ ≤
      brambleHilbertRefConst k hk * σ * (2 * simplexMeshDiam mesh) ^ k * 2 *
        ‖Wkp.iteratedGradient k u‖ := by
  let e := Wkp.firstOrder k u - scalarFEToW1p hmesh q
  have hint_e : IntegrableOn (fun x ↦ ‖W1p.gradient e x‖ ^ 2) Ω volume :=
    (Lp.memLp (W1p.gradient e)).norm.integrable_sq
  have hsum_e : ‖W1p.gradient e‖ ^ 2 =
      ∑ T ∈ mesh.attach,
        ‖W1p.gradient (Wkp.firstOrder k
          (Wkp.restrictL (triangleOpens_le hmesh T.property) (k + 1) u) -
          triangleNodalInterpW1pL T.val hk
            (Wkp.restrictL (triangleOpens_le hmesh T.property) (k + 1) u))‖ ^ 2 := by
    have hset : (∫ x in ↑(⟨Ω, hmesh.isOpen⟩ : Opens Euc[2]), ‖W1p.gradient e x‖ ^ 2) =
        ∫ x in Ω, ‖W1p.gradient e x‖ ^ 2 := rfl
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, hset,
      hmesh.setIntegral_eq_sum_closedInterior hint_e, ← Finset.sum_attach (s := mesh)]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have he_res : W1p.restrictL (triangleOpens_le hmesh T.property) e =
        Wkp.firstOrder k (Wkp.restrictL (triangleOpens_le hmesh T.property) (k + 1) u) -
        triangleNodalInterpW1pL T.val hk
          (Wkp.restrictL (triangleOpens_le hmesh T.property) (k + 1) u) :=
      (map_sub (W1p.restrictL (triangleOpens_le hmesh T.property)) (Wkp.firstOrder k u)
        (scalarFEToW1p hmesh q)).trans
        (congrArg₂ (· - ·) (restrictL_firstOrder (triangleOpens_le hmesh T.property) u)
          (hres T.val T.property))
    conv_lhs =>
      rw [← Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T.val),
        ← coe_triangleOpens T.val]
    conv_rhs => rw [← he_res, ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    refine integral_congr_ae ?_
    filter_upwards [W1p.gradient_restrictL_ae (triangleOpens_le hmesh T.property) e] with x hx
    rw [hx]
  obtain ⟨T₀, hT₀⟩ := hmesh.nonempty
  have hσ_pos : 0 < σ := by
    have h := hmesh.isShapeRegularSimplex hT₀
    rw [isShapeRegularSimplex_iff] at h
    nlinarith [diam_closedInterior_pos T₀, simplexInradius_pos T₀]
  have hbh_nn := (brambleHilbertRefConst_pos k hk).le
  have hh_nn := simplexMeshDiam_nonneg mesh
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), hsum_e]
  have hterm : ∀ T ∈ mesh.attach,
      ‖W1p.gradient (Wkp.firstOrder k
        (Wkp.restrictL (triangleOpens_le hmesh T.property) (k + 1) u) -
        triangleNodalInterpW1pL T.val hk
          (Wkp.restrictL (triangleOpens_le hmesh T.property) (k + 1) u))‖ ^ 2 ≤
      (brambleHilbertRefConst k hk * σ * (2 * simplexMeshDiam mesh) ^ k * 2) ^ 2 *
        ‖Wkp.iteratedGradient k
          (Wkp.restrictL (triangleOpens_le hmesh T.property) (k + 1) u)‖ ^ 2 := by
    intro T _
    have hloc := norm_gradient_sub_triangleNodalInterpW1pL_le hk T.val
      (hmesh.isShapeRegularSimplex T.property)
      (Wkp.restrictL (triangleOpens_le hmesh T.property) (k + 1) u)
    have hdiam : (2 * Metric.diam T.val.closedInterior) ^ k ≤ (2 * simplexMeshDiam mesh) ^ k :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (le_simplexMeshDiam T.property) zero_le_two) _
    have hloc' : ‖W1p.gradient (Wkp.firstOrder k
        (Wkp.restrictL (triangleOpens_le hmesh T.property) (k + 1) u) -
        triangleNodalInterpW1pL T.val hk
          (Wkp.restrictL (triangleOpens_le hmesh T.property) (k + 1) u))‖ ≤
        (brambleHilbertRefConst k hk * σ * (2 * simplexMeshDiam mesh) ^ k * 2) *
          ‖Wkp.iteratedGradient k
            (Wkp.restrictL (triangleOpens_le hmesh T.property) (k + 1) u)‖ := by
      refine hloc.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiam (mul_nonneg hbh_nn hσ_pos.le)) zero_le_two
    exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hloc').trans_eq (by ring)
  calc ∑ T ∈ mesh.attach,
        ‖W1p.gradient (Wkp.firstOrder k
          (Wkp.restrictL (triangleOpens_le hmesh T.property) (k + 1) u) -
          triangleNodalInterpW1pL T.val hk
            (Wkp.restrictL (triangleOpens_le hmesh T.property) (k + 1) u))‖ ^ 2
      ≤ ∑ T ∈ mesh.attach,
          (brambleHilbertRefConst k hk * σ * (2 * simplexMeshDiam mesh) ^ k * 2) ^ 2 *
            ‖Wkp.iteratedGradient k
              (Wkp.restrictL (triangleOpens_le hmesh T.property) (k + 1) u)‖ ^ 2 :=
        Finset.sum_le_sum hterm
    _ = (brambleHilbertRefConst k hk * σ * (2 * simplexMeshDiam mesh) ^ k * 2) ^ 2 *
          ∑ T ∈ mesh.attach, ‖Wkp.iteratedGradient k
            (Wkp.restrictL (triangleOpens_le hmesh T.property) (k + 1) u)‖ ^ 2 := by
        rw [← Finset.mul_sum]
    _ = (brambleHilbertRefConst k hk * σ * (2 * simplexMeshDiam mesh) ^ k * 2 *
          ‖Wkp.iteratedGradient k u‖) ^ 2 := by
        rw [sum_norm_iteratedGradient_restrictL_sq hmesh u]; ring

/-- **Global degree-`k` Bramble–Hilbert $L²(Ω)$ interpolation error estimate on `H¹₀(Ω)`** (`k ≥ 1`)
for any `(σ, Q)`-conforming planar mesh. -/
theorem norm_value_sub_globalNodalInterpW1p0_le {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]}
    {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ} (hk : 1 ≤ k)
    (u : Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1))
    (hu0 : Wkp.firstOrder k u ∈ w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2) :
    ‖W1p.value (Wkp.firstOrder k u - scalarFEToW1p hmesh (globalNodalInterpW1p0 hmesh hk u hu0))‖ ≤
      brambleHilbertRefConst k hk * (2 * simplexMeshDiam mesh) ^ (k + 1) *
        ‖Wkp.iteratedGradient k u‖ :=
  global_error_L2_le_of_local hmesh hk u (globalNodalInterpW1p0 hmesh hk u hu0)
    fun _ hT ↦ restrictL_scalarFEToW1p_globalNodalInterpW1p0 hmesh hk u hu0 hT

/-- **Global degree-`k` Bramble–Hilbert $H¹(Ω)$-seminorm interpolation error estimate on
`H¹₀(Ω)`** (`k ≥ 1`) for any `(σ, Q)`-conforming planar mesh. -/
theorem norm_gradient_sub_globalNodalInterpW1p0_le {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]}
    {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ} (hk : 1 ≤ k)
    (u : Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1))
    (hu0 : Wkp.firstOrder k u ∈ w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2) :
    ‖W1p.gradient
        (Wkp.firstOrder k u - scalarFEToW1p hmesh (globalNodalInterpW1p0 hmesh hk u hu0))‖ ≤
      brambleHilbertRefConst k hk * σ * (2 * simplexMeshDiam mesh) ^ k * 2 *
        ‖Wkp.iteratedGradient k u‖ :=
  global_error_H1_le_of_local hmesh hk u (globalNodalInterpW1p0 hmesh hk u hu0)
    fun _ hT ↦ restrictL_scalarFEToW1p_globalNodalInterpW1p0 hmesh hk u hu0 hT

/-- **Global vector degree-`k` Bramble–Hilbert $L²(Ω)$ interpolation error estimate on
`(H¹₀(Ω))²`** (`k ≥ 1`). -/
theorem norm_value_sub_globalVecNodalInterpW1p0_le {Ω : Set Euc[2]}
    {mesh : Finset MeshSimplex[2]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    {k : ℕ} (hk : 1 ≤ k) (u : Fin 2 → Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1))
    (hu0 : ∀ c : Fin 2, Wkp.firstOrder k (u c) ∈ w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2) :
    Real.sqrt (∑ c : Fin 2, ‖W1p.value (Wkp.firstOrder k (u c) -
        vecFEToW1p hmesh (globalVecNodalInterpW1p0 hmesh hk u hu0) c)‖ ^ 2) ≤
      brambleHilbertRefConst k hk * (2 * simplexMeshDiam mesh) ^ (k + 1) *
        Real.sqrt (∑ c : Fin 2, ‖Wkp.iteratedGradient k (u c)‖ ^ 2) := by
  have hbh_nn := (brambleHilbertRefConst_pos k hk).le
  have hh_nn := simplexMeshDiam_nonneg mesh
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hterm : ∀ c : Fin 2,
      ‖W1p.value (Wkp.firstOrder k (u c) -
        vecFEToW1p hmesh (globalVecNodalInterpW1p0 hmesh hk u hu0) c)‖ ^ 2 ≤
      (brambleHilbertRefConst k hk * (2 * simplexMeshDiam mesh) ^ (k + 1)) ^ 2 *
        ‖Wkp.iteratedGradient k (u c)‖ ^ 2 := fun c ↦ by
    rw [vecFEToW1p_apply, coord_globalVecNodalInterpW1p0]
    have hc := norm_value_sub_globalNodalInterpW1p0_le hmesh hk (u c) (hu0 c)
    exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hc).trans_eq (by ring)
  have hsq_nn : 0 ≤ ∑ c : Fin 2, ‖Wkp.iteratedGradient k (u c)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc ∑ c : Fin 2, ‖W1p.value (Wkp.firstOrder k (u c) -
          vecFEToW1p hmesh (globalVecNodalInterpW1p0 hmesh hk u hu0) c)‖ ^ 2
      ≤ ∑ c : Fin 2, (brambleHilbertRefConst k hk * (2 * simplexMeshDiam mesh) ^ (k + 1)) ^ 2 *
          ‖Wkp.iteratedGradient k (u c)‖ ^ 2 := Finset.sum_le_sum fun c _ ↦ hterm c
    _ = (brambleHilbertRefConst k hk * (2 * simplexMeshDiam mesh) ^ (k + 1)) ^ 2 *
          ∑ c : Fin 2, ‖Wkp.iteratedGradient k (u c)‖ ^ 2 := by rw [← Finset.mul_sum]
    _ = (brambleHilbertRefConst k hk * (2 * simplexMeshDiam mesh) ^ (k + 1) *
          Real.sqrt (∑ c : Fin 2, ‖Wkp.iteratedGradient k (u c)‖ ^ 2)) ^ 2 := by
        conv_rhs => rw [mul_pow, Real.sq_sqrt hsq_nn]

/-- **Global vector degree-`k` Bramble–Hilbert $H¹(Ω)$-seminorm interpolation error estimate on
`(H¹₀(Ω))²`** (`k ≥ 1`). -/
theorem w1pVecGradNorm_sub_globalVecNodalInterpW1p0_le {Ω : Set Euc[2]}
    {mesh : Finset MeshSimplex[2]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    {k : ℕ} (hk : 1 ≤ k) (u : Fin 2 → Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1))
    (hu0 : ∀ c : Fin 2, Wkp.firstOrder k (u c) ∈ w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2) :
    w1pVecGradNorm (fun c ↦ Wkp.firstOrder k (u c) -
        vecFEToW1p hmesh (globalVecNodalInterpW1p0 hmesh hk u hu0) c) ≤
      brambleHilbertRefConst k hk * σ * (2 * simplexMeshDiam mesh) ^ k * 2 *
        Real.sqrt (∑ c : Fin 2, ‖Wkp.iteratedGradient k (u c)‖ ^ 2) := by
  obtain ⟨T₀, hT₀⟩ := hmesh.nonempty
  have hσ_pos : 0 < σ := by
    have h := hmesh.isShapeRegularSimplex hT₀
    rw [isShapeRegularSimplex_iff] at h
    nlinarith [diam_closedInterior_pos T₀, simplexInradius_pos T₀]
  have hbh_nn := (brambleHilbertRefConst_pos k hk).le
  have hh_nn := simplexMeshDiam_nonneg mesh
  rw [← sq_le_sq₀ (w1pVecGradNorm_nonneg _) (by positivity), w1pVecGradNorm_sq]
  have hterm : ∀ c : Fin 2,
      ‖W1p.gradient (Wkp.firstOrder k (u c) -
        vecFEToW1p hmesh (globalVecNodalInterpW1p0 hmesh hk u hu0) c)‖ ^ 2 ≤
      (brambleHilbertRefConst k hk * σ * (2 * simplexMeshDiam mesh) ^ k * 2) ^ 2 *
        ‖Wkp.iteratedGradient k (u c)‖ ^ 2 := fun c ↦ by
    rw [vecFEToW1p_apply, coord_globalVecNodalInterpW1p0]
    have hc := norm_gradient_sub_globalNodalInterpW1p0_le hmesh hk (u c) (hu0 c)
    exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hc).trans_eq (by ring)
  have hsq_nn : 0 ≤ ∑ c : Fin 2, ‖Wkp.iteratedGradient k (u c)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc ∑ c : Fin 2, ‖W1p.gradient (Wkp.firstOrder k (u c) -
          vecFEToW1p hmesh (globalVecNodalInterpW1p0 hmesh hk u hu0) c)‖ ^ 2
      ≤ ∑ c : Fin 2, (brambleHilbertRefConst k hk * σ * (2 * simplexMeshDiam mesh) ^ k * 2) ^ 2 *
          ‖Wkp.iteratedGradient k (u c)‖ ^ 2 := Finset.sum_le_sum fun c _ ↦ hterm c
    _ = (brambleHilbertRefConst k hk * σ * (2 * simplexMeshDiam mesh) ^ k * 2) ^ 2 *
          ∑ c : Fin 2, ‖Wkp.iteratedGradient k (u c)‖ ^ 2 := by rw [← Finset.mul_sum]
    _ = (brambleHilbertRefConst k hk * σ * (2 * simplexMeshDiam mesh) ^ k * 2 *
          Real.sqrt (∑ c : Fin 2, ‖Wkp.iteratedGradient k (u c)‖ ^ 2)) ^ 2 := by
        conv_rhs => rw [mul_pow, Real.sq_sqrt hsq_nn]

/-- **Global degree-`k` Bramble–Hilbert $L²(Ω)$ interpolation error estimate without boundary
conditions on convex planar domains** (`k ≥ 1`). -/
theorem norm_value_sub_globalNodalInterpConvex_le {Ω : Set Euc[2]}
    {mesh : Finset MeshSimplex[2]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (hconv : Convex ℝ Ω) {k : ℕ} (hk : 1 ≤ k) (u : Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1)) :
    ‖W1p.value
        (Wkp.firstOrder k u - scalarFEToW1p hmesh (globalNodalInterpConvex hmesh hconv hk u))‖ ≤
      brambleHilbertRefConst k hk * (2 * simplexMeshDiam mesh) ^ (k + 1) *
        ‖Wkp.iteratedGradient k u‖ :=
  global_error_L2_le_of_local hmesh hk u (globalNodalInterpConvex hmesh hconv hk u)
    fun _ hT ↦ restrictL_scalarFEToW1p_globalNodalInterpConvex hmesh hconv hk u hT

/-- **Global degree-`k` Bramble–Hilbert $H¹(Ω)$-seminorm interpolation error estimate without
boundary conditions on convex planar domains** (`k ≥ 1`). -/
theorem norm_gradient_sub_globalNodalInterpConvex_le {Ω : Set Euc[2]}
    {mesh : Finset MeshSimplex[2]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (hconv : Convex ℝ Ω) {k : ℕ} (hk : 1 ≤ k) (u : Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 (k + 1)) :
    ‖W1p.gradient
        (Wkp.firstOrder k u - scalarFEToW1p hmesh (globalNodalInterpConvex hmesh hconv hk u))‖ ≤
      brambleHilbertRefConst k hk * σ * (2 * simplexMeshDiam mesh) ^ k * 2 *
        ‖Wkp.iteratedGradient k u‖ :=
  global_error_H1_le_of_local hmesh hk u (globalNodalInterpConvex hmesh hconv hk u)
    fun _ hT ↦ restrictL_scalarFEToW1p_globalNodalInterpConvex hmesh hconv hk u hT

/-- **Concrete $(0, 1)^2$ uniform-triangulation $O(N^{-(k+1)})$ $L²$ error bound** (`N ≥ 1`,
`k ≥ 1`). -/
theorem norm_value_sub_globalNodalInterpW1p0_uniformTriMesh_le (N : ℕ) (hN : 0 < N) {k : ℕ}
    (hk : 1 ≤ k) (u : Wkp volume ⟨unitSquareOpen, isOpen_unitSquareOpen⟩ 2 (k + 1))
    (hu0 : Wkp.firstOrder k u ∈ w1p0Submodule volume ⟨unitSquareOpen, isOpen_unitSquareOpen⟩ 2) :
    ‖W1p.value (Wkp.firstOrder k u - scalarFEToW1p (isConformingMesh_uniformTriMesh N hN)
        (globalNodalInterpW1p0 (isConformingMesh_uniformTriMesh N hN) hk u hu0))‖ ≤
      brambleHilbertRefConst k hk * (2 * (Real.sqrt 2 / N)) ^ (k + 1) *
        ‖Wkp.iteratedGradient k u‖ := by
  simpa [simplexMeshDiam_uniformTriMesh N hN] using
    norm_value_sub_globalNodalInterpW1p0_le (isConformingMesh_uniformTriMesh N hN) hk u hu0

/-- **Concrete $(0, 1)^2$ uniform-triangulation $O(N^{-k})$ $H¹$ error bound** (`N ≥ 1`,
`k ≥ 1`). -/
theorem norm_gradient_sub_globalNodalInterpW1p0_uniformTriMesh_le (N : ℕ) (hN : 0 < N) {k : ℕ}
    (hk : 1 ≤ k) (u : Wkp volume ⟨unitSquareOpen, isOpen_unitSquareOpen⟩ 2 (k + 1))
    (hu0 : Wkp.firstOrder k u ∈ w1p0Submodule volume ⟨unitSquareOpen, isOpen_unitSquareOpen⟩ 2) :
    ‖W1p.gradient (Wkp.firstOrder k u - scalarFEToW1p (isConformingMesh_uniformTriMesh N hN)
        (globalNodalInterpW1p0 (isConformingMesh_uniformTriMesh N hN) hk u hu0))‖ ≤
      brambleHilbertRefConst k hk * (2 + 2 * Real.sqrt 2) * (2 * (Real.sqrt 2 / N)) ^ k * 2 *
        ‖Wkp.iteratedGradient k u‖ := by
  simpa [simplexMeshDiam_uniformTriMesh N hN] using
    norm_gradient_sub_globalNodalInterpW1p0_le (isConformingMesh_uniformTriMesh N hN) hk u hu0

end GlobalErrorBounds

/-! ### 4. Sharpness Counterexamples -/

section SharpnessCounterexamples

private lemma harmonic_range_two_pow_ge (m : ℕ) :
    (1 : ℝ) + (m : ℝ) / 2 ≤ ∑ j ∈ Finset.range (2 ^ m), (1 : ℝ) / ((j : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', two_mul, Finset.sum_range_add]
    have htail : (1 : ℝ) / 2 ≤
        ∑ j ∈ Finset.range (2 ^ m), (1 : ℝ) / (((2 ^ m + j : ℕ) : ℝ) + 1) := by
      have hterm : ∀ j ∈ Finset.range (2 ^ m),
          (1 : ℝ) / (2 * (2 ^ m : ℝ)) ≤ (1 : ℝ) / (((2 ^ m + j : ℕ) : ℝ) + 1) := by
        intro j hj
        rw [Finset.mem_range] at hj
        have hle : ((2 ^ m + j : ℕ) : ℝ) + 1 ≤ 2 * (2 ^ m : ℝ) := by
          push_cast; linarith [show (j : ℝ) + 1 ≤ (2 ^ m : ℝ) by exact_mod_cast hj]
        exact one_div_le_one_div_of_le (by positivity) hle
      have hs := Finset.sum_le_sum hterm
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat] at hs
      have hhalf : (2 : ℝ) ^ m * ((1 : ℝ) / (2 * (2 : ℝ) ^ m)) = 1 / 2 := by
        field_simp
      linarith
    have hcast : ∀ j : ℕ, (((2 ^ m + j : ℕ) : ℝ) + 1) = (2 ^ m : ℝ) + (j : ℝ) + 1 :=
      fun j ↦ by push_cast; ring
    simp_rw [hcast] at htail
    push_cast
    linarith

private lemma inv_sq_sum_le_two (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hbound : ∀ n : ℕ, 1 ≤ n →
        ∑ j ∈ Finset.range n, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        rw [Finset.sum_range_succ]
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hgap : (1 : ℝ) / ((n : ℝ) + 1) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
          rw [div_sub_div _ _ hn_pos.ne' (by positivity)]
          simp only [one_mul, mul_one, add_sub_cancel_left]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        push_cast at ih ⊢
        linarith
    have := hbound N hN
    have hn_pos : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith

private lemma inv_four_pow_sum_le_two (N : ℕ) :
    ∑ j ∈ Finset.range N, ((4 : ℝ)⁻¹) ^ j ≤ 2 := by
  have h : ∀ n : ℕ, ∑ j ∈ Finset.range n, ((4 : ℝ)⁻¹) ^ j ≤ 4 / 3 := by
    intro n
    have hrec : ∀ m : ℕ,
        ∑ j ∈ Finset.range m, ((4 : ℝ)⁻¹) ^ j ≤ 4 / 3 - (4 / 3) * ((4 : ℝ)⁻¹) ^ m := by
      intro m
      induction m with
      | zero => norm_num
      | succ m ih =>
        rw [Finset.sum_range_succ, pow_succ]
        linarith
    linarith [hrec n, show (0 : ℝ) ≤ (4 / 3) * ((4 : ℝ)⁻¹) ^ n by positivity]
  linarith [h N]

/-- **Sharpness of `k ≥ 1`**: in planar dimension `d = 2`, `H¹(Ω)` does not admit a continuous
pointwise evaluation bound (witnessed on `unitSquareOpen` via dyadic concentric annulus sums). -/
theorem not_exists_pointEval_bound_w12_unitSquare :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ φ : 𝓓(⟨unitSquareOpen, isOpen_unitSquareOpen⟩, ℝ),
      |φ (vec2 (1 / 2) (1 / 2))| ≤
        C * ‖W1p.ofTestFunctionₗ volume ⟨unitSquareOpen, isOpen_unitSquareOpen⟩ 2 φ‖ := by
  rintro ⟨C, hC0, hC⟩
  let Ωo : Opens Vec2 := ⟨unitSquareOpen, isOpen_unitSquareOpen⟩
  let x₀ : Vec2 := vec2 (1 / 2) (1 / 2)
  have hball_sub : Metric.ball x₀ (1 / 4) ⊆ unitSquareOpen := fun y hy ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    rw [mem_unitSquareOpen_iff]
    have hc0 : |y.ofLp 0 - x₀.ofLp 0| ≤ ‖y - x₀‖ := PiLp.norm_apply_le (y - x₀) 0
    have hc1 : |y.ofLp 1 - x₀.ofLp 1| ≤ ‖y - x₀‖ := PiLp.norm_apply_le (y - x₀) 1
    change |y 0 - x₀ 0| ≤ ‖y - x₀‖ at hc0
    change |y 1 - x₀ 1| ≤ ‖y - x₀‖ at hc1
    simp only [x₀, vec2_zero, vec2_one] at hc0 hc1
    obtain ⟨h0a, h0b⟩ := abs_lt.mp (hc0.trans_lt hy)
    obtain ⟨h1a, h1b⟩ := abs_lt.mp (hc1.trans_lt hy)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨ψ₀, M₀, hψ₀, _, hψ₀_one, hψ₀_cpt, hψ₀_tsupp, hM0, _, _⟩ :=
    (isCompact_closedBall (0 : Vec2) (1 / 16)).exists_contDiff_cutoff_with_bounds
      (isOpen_ball (x := (0 : Vec2)) (ε := (1 / 4 : ℝ)))
      (closedBall_subset_ball (by norm_num : (1 / 16 : ℝ) < 1 / 4))
  have hψ₀_0 : ψ₀ 0 = 1 :=
    interior_subset (hψ₀_one (mem_closedBall_self (by norm_num)))
  let g : ℕ → Vec2 → ℝ := fun j x ↦ (1 / ((j : ℝ) + 1)) * ψ₀ ((4 ^ j : ℝ) • (x - x₀))
  have hg_cd : ∀ j : ℕ, ContDiff ℝ ∞ (g j) := fun j ↦
    contDiff_const.mul (hψ₀.comp ((contDiff_id.sub contDiff_const).const_smul (4 ^ j : ℝ)))
  have hg_tsupp : ∀ j : ℕ, tsupport (g j) ⊆ Metric.ball x₀ (1 / (4 * (4 ^ j : ℝ))) := fun j ↦ by
    let T_map : Vec2 → Vec2 := fun x ↦ (4 ^ j : ℝ) • (x - x₀)
    have hT_cont : Continuous T_map := by fun_prop
    have hpre_cl : IsClosed (T_map ⁻¹' tsupport ψ₀) :=
      (isClosed_tsupport (f := ψ₀)).preimage hT_cont
    have hsub_supp : support (g j) ⊆ T_map ⁻¹' tsupport ψ₀ := fun x hx ↦
      subset_tsupport _ (right_ne_zero_of_mul hx)
    have hsub_tsupp : tsupport (g j) ⊆ T_map ⁻¹' tsupport ψ₀ := closure_minimal hsub_supp hpre_cl
    intro x hx
    have h4j_pos : (0 : ℝ) < (4 ^ j : ℝ) := by positivity
    have hball0 : T_map x ∈ Metric.ball (0 : Vec2) (1 / 4) := hψ₀_tsupp (hsub_tsupp hx)
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg h4j_pos.le] at hball0
    rw [Metric.mem_ball, dist_eq_norm]
    have hlt := (lt_div_iff₀' h4j_pos).mpr hball0
    have heq : (1 / 4 : ℝ) / (4 ^ j : ℝ) = 1 / (4 * (4 ^ j : ℝ)) := by ring
    linarith
  have hg_sub_sq : ∀ j : ℕ, tsupport (g j) ⊆ unitSquareOpen := fun j ↦
    (hg_tsupp j).trans ((Metric.ball_subset_ball (by
      have h1 : (1 : ℝ) ≤ (4 ^ j : ℝ) := one_le_pow₀ (by norm_num)
      exact one_div_le_one_div_of_le (by positivity) (by linarith))).trans hball_sub)
  have hg_cpt : ∀ j : ℕ, HasCompactSupport (g j) := fun j ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (1 / 4))
      (subset_tsupport _ |>.trans (hg_tsupp j) |>.trans ((Metric.ball_subset_ball (by
        have h1 : (1 : ℝ) ≤ (4 ^ j : ℝ) := one_le_pow₀ (by norm_num)
        exact one_div_le_one_div_of_le (by positivity) (by linarith))).trans
        Metric.ball_subset_closedBall))
  let φ_j : ℕ → 𝓓(Ωo, ℝ) := fun j ↦ ⟨g j, hg_cd j, hg_cpt j, hg_sub_sq j⟩
  have hgrad_inner_zero : ∀ j : ℕ, ∀ x ∈ Metric.ball x₀ (1 / (16 * (4 ^ j : ℝ))),
      gradient (g j) x = 0 := by
    intro j x hx
    have h4j_pos : (0 : ℝ) < (4 ^ j : ℝ) := by positivity
    have hx0_ball : (4 ^ j : ℝ) • (x - x₀) ∈ Metric.ball (0 : Vec2) (1 / 16) := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg h4j_pos.le]
      rw [Metric.mem_ball, dist_eq_norm] at hx
      calc (4 ^ j : ℝ) * ‖x - x₀‖ < (4 ^ j : ℝ) * (1 / (16 * (4 ^ j : ℝ))) :=
            mul_lt_mul_of_pos_left hx h4j_pos
        _ = 1 / 16 := by field_simp
    have hopen : IsOpen ((fun y : Vec2 ↦ (4 ^ j : ℝ) • (y - x₀)) ⁻¹'
        Metric.ball (0 : Vec2) (1 / 16)) :=
      isOpen_ball.preimage (by fun_prop)
    have hnhds : g j =ᶠ[𝓝 x] fun _ ↦ 1 / ((j : ℝ) + 1) := by
      filter_upwards [hopen.mem_nhds hx0_ball] with y hy
      have hy1 : ψ₀ ((4 ^ j : ℝ) • (y - x₀)) = 1 :=
        interior_subset (hψ₀_one (Metric.ball_subset_closedBall hy))
      simp [g, hy1]
    have hfd : fderiv ℝ (g j) x = 0 := by
      rw [hnhds.fderiv_eq, fderiv_const_apply]
    simp [gradient, hfd]
  have hgrad_outer_zero : ∀ j : ℕ, ∀ x ∉ Metric.ball x₀ (1 / (4 * (4 ^ j : ℝ))),
      gradient (g j) x = 0 := by
    intro j x hx
    have hnt : x ∉ tsupport (g j) := fun hm ↦ hx (hg_tsupp j hm)
    have hnhds : g j =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_compl_iff.mpr (isClosed_tsupport (f := g j))).mem_nhds hnt]
        with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hfd : fderiv ℝ (g j) x = 0 := by
      rw [hnhds.fderiv_eq]; simp
    simp [gradient, hfd]
  have hgrad_disj : ∀ j₁ j₂ : ℕ, j₁ < j₂ → ∀ x : Vec2,
      gradient (g j₁) x = 0 ∨ gradient (g j₂) x = 0 := by
    intro j₁ j₂ hlt x
    by_cases hx₂ : x ∈ Metric.ball x₀ (1 / (4 * (4 ^ j₂ : ℝ)))
    · left
      refine hgrad_inner_zero j₁ x (Metric.ball_subset_ball ?_ hx₂)
      have hpow : (4 ^ (j₁ + 1) : ℝ) ≤ (4 ^ j₂ : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 4) hlt
      have hle : 16 * (4 ^ j₁ : ℝ) ≤ 4 * (4 ^ j₂ : ℝ) := by
        rw [pow_succ'] at hpow; linarith
      exact one_div_le_one_div_of_le (by positivity) hle
    · right
      exact hgrad_outer_zero j₂ x hx₂
  let C_val := Real.sqrt (∫ y : Vec2, (ψ₀ y) ^ 2)
  let C_grad := Real.sqrt (∫ y : Vec2, ‖gradient ψ₀ y‖ ^ 2)
  have hval_bound : ∀ N : ℕ,
      ‖W1p.value (W1p.ofTestFunctionₗ volume Ωo 2 (∑ j ∈ Finset.range N, φ_j j))‖ ≤
        2 * C_val := by
    intro N
    rw [map_sum]
    have hsum_val : W1p.value (∑ j ∈ Finset.range N, W1p.ofTestFunctionₗ volume Ωo 2 (φ_j j)) =
        ∑ j ∈ Finset.range N, W1p.value (W1p.ofTestFunctionₗ volume Ωo 2 (φ_j j)) :=
      map_sum _ _ _
    rw [hsum_val]
    refine (norm_sum_le _ _).trans ?_
    have hterm_val : ∀ j ∈ Finset.range N,
        ‖W1p.value (W1p.ofTestFunctionₗ volume Ωo 2 (φ_j j))‖ ≤ ((4 : ℝ)⁻¹) ^ j * C_val := by
      intro j _
      have h4j_pos : (0 : ℝ) < (4 ^ j : ℝ) := by positivity
      have hsq : ‖W1p.value (W1p.ofTestFunctionₗ volume Ωo 2 (φ_j j))‖ ^ 2 ≤
          (((4 : ℝ)⁻¹) ^ j * C_val) ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq]
        have hae : (fun x ↦ ‖W1p.value (W1p.ofTestFunctionₗ volume Ωo 2 (φ_j j)) x‖ ^ 2)
            =ᵐ[volume.restrict Ωo] fun x ↦ (g j x) ^ 2 := by
          filter_upwards [testFunctionLp_apply_ae (mu := volume) (Omega := Ωo) 2 (φ_j j)]
            with x hx
          rw [W1p.value_ofTestFunctionₗ, hx, Real.norm_eq_abs, sq_abs]
          rfl
        rw [integral_congr_ae hae]
        have hsub_int : ∫ x in Ωo, (g j x) ^ 2 ≤ ∫ x : Vec2, (g j x) ^ 2 := by
          refine setIntegral_le_integral ?_ (.of_forall fun x ↦ sq_nonneg _)
          exact ((hg_cd j).continuous.pow 2).integrable_of_hasCompactSupport
            (by simpa [sq] using (hg_cpt j).mul_left (f := g j))
        have hint_full : ∫ x : Vec2, (g j x) ^ 2 =
            ((1 / ((j : ℝ) + 1)) ^ 2 * ((4 ^ j : ℝ) ^ 2)⁻¹) * ∫ y : Vec2, (ψ₀ y) ^ 2 := by
          simp_rw [g, mul_pow]
          rw [integral_const_mul, mul_assoc]
          congr 1
          have htrans : ∫ x : Vec2, (ψ₀ ((4 ^ j : ℝ) • (x - x₀))) ^ 2 =
              ∫ z : Vec2, (ψ₀ ((4 ^ j : ℝ) • z)) ^ 2 := by
            have := integral_add_right_eq_self (μ := volume)
              (fun z : Vec2 ↦ (ψ₀ ((4 ^ j : ℝ) • z)) ^ 2) (-x₀)
            simpa [sub_eq_add_neg] using this
          rw [htrans, Measure.integral_comp_smul_of_nonneg (μ := volume)
            (fun y : Vec2 ↦ (ψ₀ y) ^ 2) (4 ^ j : ℝ) (hR := h4j_pos.le),
            finrank_euclideanSpace_fin, smul_eq_mul]
        have hsq_C : C_val ^ 2 = ∫ y : Vec2, (ψ₀ y) ^ 2 :=
          Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
        have hinv_le : (1 / ((j : ℝ) + 1)) ^ 2 ≤ 1 := by
          rw [one_div, inv_pow, inv_le_one₀ (by positivity)]
          nlinarith [show (0 : ℝ) ≤ j by positivity]
        calc ∫ x in Ωo, (g j x) ^ 2
            ≤ ∫ x : Vec2, (g j x) ^ 2 := hsub_int
          _ = (1 / ((j : ℝ) + 1)) ^ 2 * (((4 ^ j : ℝ) ^ 2)⁻¹ * C_val ^ 2) := by
              rw [hint_full, hsq_C]; ring
          _ ≤ 1 * (((4 ^ j : ℝ) ^ 2)⁻¹ * C_val ^ 2) :=
              mul_le_mul_of_nonneg_right hinv_le (by positivity)
          _ = (((4 : ℝ)⁻¹) ^ j * C_val) ^ 2 := by
              rw [inv_pow]; ring
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    calc ∑ j ∈ Finset.range N, ‖W1p.value (W1p.ofTestFunctionₗ volume Ωo 2 (φ_j j))‖
        ≤ ∑ j ∈ Finset.range N, ((4 : ℝ)⁻¹) ^ j * C_val := Finset.sum_le_sum hterm_val
      _ = (∑ j ∈ Finset.range N, ((4 : ℝ)⁻¹) ^ j) * C_val := by rw [← Finset.sum_mul]
      _ ≤ 2 * C_val := mul_le_mul_of_nonneg_right (inv_four_pow_sum_le_two N) (Real.sqrt_nonneg _)
  have hgrad_bound : ∀ N : ℕ,
      ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ωo 2 (∑ j ∈ Finset.range N, φ_j j))‖ ^ 2 ≤
        2 * C_grad ^ 2 := by
    intro N
    let Φ := ∑ j ∈ Finset.range N, φ_j j
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    have hae : (fun x ↦ ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ωo 2 Φ) x‖ ^ 2)
        =ᵐ[volume.restrict Ωo] fun x ↦ ‖gradient (Φ : Vec2 → ℝ) x‖ ^ 2 := by
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ωo) 2 Φ]
        with x hx
      rw [W1p.gradient_ofTestFunctionₗ, hx]
    rw [integral_congr_ae hae]
    have hgrad_sum : ∀ x : Vec2,
        gradient (Φ : Vec2 → ℝ) x = ∑ j ∈ Finset.range N, gradient (g j) x := by
      intro x
      have hfd : fderiv ℝ (Φ : Vec2 → ℝ) x = ∑ j ∈ Finset.range N, fderiv ℝ (g j) x := by
        have hcoe : (Φ : Vec2 → ℝ) = ∑ j ∈ Finset.range N, g j := by
          ext y; simp [Φ, φ_j]
        rw [hcoe]
        exact fderiv_sum fun j _ ↦ (hg_cd j).differentiable (by simp) x
      simp [gradient, hfd, map_sum]
    have hnorm_sum_sq : ∀ x : Vec2,
        ‖∑ j ∈ Finset.range N, gradient (g j) x‖ ^ 2 =
          ∑ j ∈ Finset.range N, ‖gradient (g j) x‖ ^ 2 := by
      intro x
      have hpw : Pairwise fun j₁ j₂ ↦ ⟪gradient (g j₁) x, gradient (g j₂) x⟫ = 0 := by
        intro j₁ j₂ hne
        rcases hne.lt_or_gt with hlt | hlt
        · rcases hgrad_disj j₁ j₂ hlt x with h0 | h0 <;> simp [h0]
        · rcases hgrad_disj j₂ j₁ hlt x with h0 | h0 <;> simp [h0]
      rw [← real_inner_self_eq_norm_sq, inner_sum]
      refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
      rw [sum_inner, Finset.sum_eq_single j₁ (fun j₂ _ hne ↦ hpw hne) (fun h ↦ (h hj₁).elim),
        real_inner_self_eq_norm_sq]
    have hle_full : ∫ x in Ωo, ‖gradient (Φ : Vec2 → ℝ) x‖ ^ 2 ≤
        ∑ j ∈ Finset.range N, ∫ x : Vec2, ‖gradient (g j) x‖ ^ 2 := by
      have hint_grad : ∀ j : ℕ, Integrable (fun x : Vec2 ↦ ‖gradient (g j) x‖ ^ 2) volume :=
        fun j ↦ by
          have hc : Continuous fun x : Vec2 ↦ ‖gradient (g j) x‖ ^ 2 :=
            ((InnerProductSpace.toDual ℝ Vec2).symm.continuous.comp
              ((hg_cd j).continuous_fderiv (by simp))).norm.pow 2
          refine hc.integrable_of_hasCompactSupport ?_
          refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (1 / 4))
            fun x hx ↦ ?_
          have hnz : gradient (g j) x ≠ 0 := by simpa using hx
          have hmem : x ∈ Metric.ball x₀ (1 / (4 * (4 ^ j : ℝ))) := by
            by_contra hnm; exact hnz (hgrad_outer_zero j x hnm)
          have hle14 : 1 / (4 * (4 ^ j : ℝ)) ≤ 1 / 4 := by
            have h1 : (1 : ℝ) ≤ (4 ^ j : ℝ) := one_le_pow₀ (by norm_num)
            exact one_div_le_one_div_of_le (by positivity) (by linarith)
          exact Metric.ball_subset_closedBall (Metric.ball_subset_ball hle14 hmem)
      have hint_sum : Integrable (fun x : Vec2 ↦ ∑ j ∈ Finset.range N, ‖gradient (g j) x‖ ^ 2)
          volume := integrable_finsetSum _ fun j _ ↦ hint_grad j
      simp_rw [hgrad_sum, hnorm_sum_sq]
      calc ∫ x in Ωo, ∑ j ∈ Finset.range N, ‖gradient (g j) x‖ ^ 2
          ≤ ∫ x : Vec2, ∑ j ∈ Finset.range N, ‖gradient (g j) x‖ ^ 2 :=
            setIntegral_le_integral hint_sum (.of_forall fun _ ↦
              Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ = ∑ j ∈ Finset.range N, ∫ x : Vec2, ‖gradient (g j) x‖ ^ 2 :=
            integral_finsetSum _ fun j _ ↦ hint_grad j
    have hterm_grad : ∀ j : ℕ, ∫ x : Vec2, ‖gradient (g j) x‖ ^ 2 =
        (1 / ((j : ℝ) + 1)) ^ 2 * C_grad ^ 2 := fun j ↦ by
      have h4j_pos : (0 : ℝ) < (4 ^ j : ℝ) := by positivity
      have hpt : ∀ x : Vec2,
          ‖gradient (g j) x‖ ^ 2 =
            ((1 / ((j : ℝ) + 1)) ^ 2 * (4 ^ j : ℝ) ^ 2) *
              ‖gradient ψ₀ ((4 ^ j : ℝ) • (x - x₀))‖ ^ 2 := fun x ↦ by
        let L : Vec2 →L[ℝ] Vec2 := (4 ^ j : ℝ) • ContinuousLinearMap.id ℝ Vec2
        have hlin : HasFDerivAt (fun y : Vec2 ↦ (4 ^ j : ℝ) • (y - x₀)) L x :=
          ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x₀).const_smul (4 ^ j : ℝ)
        have hcomp : HasFDerivAt (fun y : Vec2 ↦ ψ₀ ((4 ^ j : ℝ) • (y - x₀)))
            ((fderiv ℝ ψ₀ ((4 ^ j : ℝ) • (x - x₀))).comp L) x :=
          (hψ₀.differentiable (by simp) _).hasFDerivAt.comp x hlin
        have hg_fd : fderiv ℝ (g j) x =
            (1 / ((j : ℝ) + 1)) • ((fderiv ℝ ψ₀ ((4 ^ j : ℝ) • (x - x₀))).comp L) := by
          have hmul := hcomp.const_smul (1 / ((j : ℝ) + 1))
          have hfun : ((1 / ((j : ℝ) + 1)) • fun y : Vec2 ↦ ψ₀ ((4 ^ j : ℝ) • (y - x₀))) =
              g j := by
            ext y; simp [g, smul_eq_mul]
          rw [hfun] at hmul
          exact hmul.fderiv
        rw [norm_gradient_eq_norm_fderiv, norm_gradient_eq_norm_fderiv, hg_fd, norm_smul,
          Real.norm_of_nonneg (by positivity)]
        have hL_comp : ‖(fderiv ℝ ψ₀ ((4 ^ j : ℝ) • (x - x₀))).comp L‖ =
            (4 ^ j : ℝ) * ‖fderiv ℝ ψ₀ ((4 ^ j : ℝ) • (x - x₀))‖ := by
          have heq : (fderiv ℝ ψ₀ ((4 ^ j : ℝ) • (x - x₀))).comp L =
              (4 ^ j : ℝ) • fderiv ℝ ψ₀ ((4 ^ j : ℝ) • (x - x₀)) := by
            ext v; simp [L]
          rw [heq, norm_smul, Real.norm_of_nonneg h4j_pos.le, mul_comm]
        rw [hL_comp]; ring
      simp_rw [hpt, integral_const_mul]
      have htrans : ∫ x : Vec2, ‖gradient ψ₀ ((4 ^ j : ℝ) • (x - x₀))‖ ^ 2 =
          ∫ z : Vec2, ‖gradient ψ₀ ((4 ^ j : ℝ) • z)‖ ^ 2 := by
        have := integral_add_right_eq_self (μ := volume)
          (fun z : Vec2 ↦ ‖gradient ψ₀ ((4 ^ j : ℝ) • z)‖ ^ 2) (-x₀)
        simpa [sub_eq_add_neg] using this
      rw [htrans, Measure.integral_comp_smul_of_nonneg (μ := volume)
        (fun y : Vec2 ↦ ‖gradient ψ₀ y‖ ^ 2) (4 ^ j : ℝ) (hR := h4j_pos.le),
        finrank_euclideanSpace_fin, smul_eq_mul]
      have hsq_C : C_grad ^ 2 = ∫ y : Vec2, ‖gradient ψ₀ y‖ ^ 2 :=
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
      rw [← hsq_C]
      field_simp [h4j_pos.ne']
    calc ∫ x in Ωo, ‖gradient (Φ : Vec2 → ℝ) x‖ ^ 2
        ≤ ∑ j ∈ Finset.range N, ∫ x : Vec2, ‖gradient (g j) x‖ ^ 2 := hle_full
      _ = ∑ j ∈ Finset.range N, (1 / ((j : ℝ) + 1)) ^ 2 * C_grad ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ hterm_grad j
      _ = (∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) ^ 2) * C_grad ^ 2 := by
          simp only [one_div_pow, ← Finset.sum_mul]
      _ ≤ 2 * C_grad ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_sq_sum_le_two N) (sq_nonneg _)
  let M_norm := Real.sqrt ((2 * C_val) ^ 2 + 2 * C_grad ^ 2)
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * (C * M_norm))
  let N := 2 ^ m
  let Φ : 𝓓(Ωo, ℝ) := ∑ j ∈ Finset.range N, φ_j j
  have hΦ_val : (1 : ℝ) + (m : ℝ) / 2 ≤ Φ x₀ := by
    have hsum : Φ x₀ = ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) := by
      simp [Φ, φ_j, g, hψ₀_0]
    rw [hsum]; exact harmonic_range_two_pow_ge m
  have hΦ_norm : ‖W1p.ofTestFunctionₗ volume Ωo 2 Φ‖ ≤ M_norm := by
    rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
      W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
      Real.sq_sqrt (by positivity)]
    have hv := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (hval_bound N)
    exact add_le_add hv (hgrad_bound N)
  have hbad := hC Φ
  have hle_eval : (1 : ℝ) + (m : ℝ) / 2 ≤ |Φ x₀| := hΦ_val.trans (le_abs_self _)
  have hle_C : |Φ x₀| ≤ C * M_norm := hbad.trans (mul_le_mul_of_nonneg_left hΦ_norm hC0.le)
  linarith

/-- **Sharpness of polynomial degree `k`**: on `refTriangle2D` (`k ≥ 1`), the degree-`(k + 1)`
polynomial `p(x) = ∏_{j=0}^k (x₁ - j/k)` lies in `P_{k+1}` yet vanishes at every degree-`k`
principal lattice node, so `simplexLagrangeInterpFun refTriangle2D k p ≠ p`. -/
theorem exists_polyFunSubmodule_succ_ne_simplexLagrangeInterpFun_refTriangle2D
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ p ∈ Module.polyFunSubmodule Euc[2] (k + 1),
      simplexLagrangeInterpFun refTriangle2D k p ≠ p := by
  let p : Euc[2] → ℝ := fun x ↦ ∏ j : Fin (k + 1), (x.ofLp 0 - (j.val : ℝ) / k)
  let r : MvPolynomial (Fin 2) ℝ :=
    ∏ j : Fin (k + 1), (MvPolynomial.X 0 - MvPolynomial.C ((j.val : ℝ) / k))
  have hr_deg : r.totalDegree ≤ k + 1 := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ j : Fin (k + 1),
          (MvPolynomial.X 0 - MvPolynomial.C ((j.val : ℝ) / k) : MvPolynomial (Fin 2) ℝ).totalDegree
        ≤ ∑ _j : Fin (k + 1), 1 := Finset.sum_le_sum fun j _ ↦ by
          refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
          · exact (MvPolynomial.totalDegree_X (0 : Fin 2) (R := ℝ)).le
          · simp
      _ = k + 1 := by simp
  have hp_mem : p ∈ Module.polyFunSubmodule Euc[2] (k + 1) :=
    Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨r,
      (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hr_deg, fun x ↦ by
      simp [p, r, map_prod, MvPolynomial.eval_X]⟩
  have hp_nodes : ∀ α : MvPolynomial.PrincipalLattice 2 k,
      p (refTriangle2D.principalNode α) = 0 := by
    intro α
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have h0 : (refTriangle2D.principalNode α).ofLp 0 = ((α.val 1 : ℕ) : ℝ) / k := by
      rw [Affine.Simplex.principalNode_eq_sum_smul, Fin.sum_univ_three]
      change (Affine.Simplex.principalWeights 2 k α (Fin.castSucc 0) •
            refTriangle2D.points 0 +
          Affine.Simplex.principalWeights 2 k α (Fin.castSucc 1) •
            refTriangle2D.points 1 +
          Affine.Simplex.principalWeights 2 k α (Fin.last 2) •
            refTriangle2D.points 2).ofLp 0 = _
      rw [Affine.Simplex.principalWeights_castSucc_of_pos hk,
        Affine.Simplex.principalWeights_castSucc_of_pos hk,
        Affine.Simplex.principalWeights_last_of_pos hk]
      simp
    have hα_le : α.val 1 ≤ k := by
      have hsum := α.property
      rw [Fin.sum_univ_two] at hsum; omega
    let j₀ : Fin (k + 1) := ⟨α.val 1, Nat.lt_succ_of_le hα_le⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    rw [h0]; simp [j₀]
  have hinterp_zero : simplexLagrangeInterpFun refTriangle2D k p = 0 := by
    refine refTriangle2D.eq_zero_of_forall_apply_euclidean_principalNode_eq_zero
      (simplexLagrangeInterpFun_mem refTriangle2D k p) fun α ↦ ?_
    rw [simplexLagrangeInterpFun_apply_principalNode, hp_nodes α]
  have hp_nz : p ≠ 0 := fun hp0 ↦ by
    let x_hi : Euc[2] := WithLp.toLp 2 ![2, 0]
    have hval := congrFun hp0 x_hi
    have hprod_ne : p x_hi ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
      have hj : (j.val : ℝ) / k ≤ 1 := by
        have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        rw [div_le_one hkpos]; exact Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)
      change (2 : ℝ) - (j.val : ℝ) / k ≠ 0; linarith
    exact hprod_ne hval
  refine ⟨p, hp_mem, ?_⟩
  rw [hinterp_zero]; exact hp_nz.symm

end SharpnessCounterexamples

end FiniteElement

end

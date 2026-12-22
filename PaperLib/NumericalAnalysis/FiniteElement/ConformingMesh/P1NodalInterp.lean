module

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.P1Nodal

import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.UniformSimplicialComplex
import PaperLib.NumericalAnalysis.FiniteElement.SimplexTriangulation.Basic

/-!
# Piecewise-Affine $P_1$ Nodal Interpolation on Conforming Simplicial Meshes

This module develops vector- and scalar-valued piecewise-affine $P_1$ nodal interpolation
`p1NodalInterp` on `(σ, Q)`-conforming simplicial triangulations satisfying
`IsTriangulationSimplicialComplex Ω mesh`:

1. **Definition, algebraic API, and simplexwise barycentric formula**: `p1NodalInterp`,
   `p1NodalScalarInterp`, vertex exactness `p1NodalInterp_apply_vertex`, support in
   `closure Ω`, simplex representation `p1NodalInterp_eq_sum_on_simplex`, convexity preservation
   `p1NodalInterp_mem_convex`, and continuity on `closure Ω`.
2. **Maximum-norm stability and Lipschitz error estimates**: sup-norm bound
   `norm_p1NodalInterp_le`, nodal-perturbation stability
   `norm_p1NodalInterp_sub_p1NodalInterp_le_nodal`, `O(h_T)` / `O(k)` nodal interpolation error
   `norm_p1NodalInterp_sub_self_le` for Lipschitz functions on `closure Ω`, simplex-local
   `(σ * L)`-Lipschitz continuity `norm_p1NodalInterp_sub_le_on_simplex`, and global `(σ * L)`
   Lipschitz continuity `norm_p1NodalInterp_sub_le` on convex `closure Ω`.
3. **Non-vacuity**: explicit planar triangulation witness `exists_p1NodalInterp_nondegenerate`.

## Main declarations

* `FiniteElement.p1NodalInterp`, `FiniteElement.p1NodalScalarInterp`,
  `FiniteElement.p1NodalInterp_eq_sum_on_simplex`, `FiniteElement.p1NodalInterp_mem_convex`,
  `FiniteElement.continuousOn_p1NodalInterp`.
* `FiniteElement.norm_p1NodalInterp_le`,
  `FiniteElement.norm_p1NodalInterp_sub_p1NodalInterp_le_nodal`,
  `FiniteElement.norm_p1NodalInterp_sub_self_le_on_simplex`,
  `FiniteElement.norm_p1NodalInterp_sub_self_le`,
  `FiniteElement.norm_p1NodalInterp_sub_le_on_simplex`,
  `FiniteElement.norm_p1NodalInterp_sub_le`.
* `FiniteElement.exists_p1NodalInterp_nondegenerate`.

## References

* Javier de Frutos, Julia Novo, *Optimal bounds for numerical approximations of finite horizon
  problems based on dynamic programming approach*, arXiv:2602.16574 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

namespace FiniteElement

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Piecewise-Affine $P_1$ Nodal Interpolant and Algebraic API -/

section P1NodalInterpBasic

variable {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {hmesh : IsConformingMesh Ω mesh σ Q} {htri : IsTriangulationSimplicialComplex Ω mesh}

/-- Piecewise-affine $P_1$ nodal interpolant `∑ P ∈ meshVertices mesh, p1NodalHat P x • g P`
valued in any real vector space `G`. Vanishes identically outside `closure Ω`. -/
def p1NodalInterp (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) {G : Type*} [AddCommGroup G] [Module ℝ G]
    (g : Euc[d] → G) (x : Euc[d]) : G :=
  ∑ P ∈ meshVertices mesh, p1NodalHat hmesh htri P x • g P

theorem p1NodalInterp_def (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) {G : Type*} [AddCommGroup G] [Module ℝ G]
    (g : Euc[d] → G) (x : Euc[d]) :
    p1NodalInterp hmesh htri g x = ∑ P ∈ meshVertices mesh, p1NodalHat hmesh htri P x • g P := by
  rfl

section Algebraic

variable {G : Type*} [AddCommGroup G] [Module ℝ G]

theorem p1NodalInterp_congr {g₁ g₂ : Euc[d] → G}
    (h : ∀ P ∈ meshVertices mesh, g₁ P = g₂ P) (x : Euc[d]) :
    p1NodalInterp hmesh htri g₁ x = p1NodalInterp hmesh htri g₂ x := by
  simp only [p1NodalInterp_def]
  exact Finset.sum_congr rfl fun P hP ↦ by rw [h P hP]

@[simp]
theorem p1NodalInterp_zero (x : Euc[d]) :
    p1NodalInterp hmesh htri (0 : Euc[d] → G) x = 0 := by
  simp [p1NodalInterp_def]

@[simp]
theorem p1NodalInterp_neg (g : Euc[d] → G) (x : Euc[d]) :
    p1NodalInterp hmesh htri (-g) x = -p1NodalInterp hmesh htri g x := by
  simp [p1NodalInterp_def, Finset.sum_neg_distrib]

@[simp]
theorem p1NodalInterp_add (g₁ g₂ : Euc[d] → G) (x : Euc[d]) :
    p1NodalInterp hmesh htri (g₁ + g₂) x =
      p1NodalInterp hmesh htri g₁ x + p1NodalInterp hmesh htri g₂ x := by
  simp [p1NodalInterp_def, smul_add, Finset.sum_add_distrib]

@[simp]
theorem p1NodalInterp_sub (g₁ g₂ : Euc[d] → G) (x : Euc[d]) :
    p1NodalInterp hmesh htri (g₁ - g₂) x =
      p1NodalInterp hmesh htri g₁ x - p1NodalInterp hmesh htri g₂ x := by
  simp [p1NodalInterp_def, smul_sub, Finset.sum_sub_distrib]

@[simp]
theorem p1NodalInterp_smul (c : ℝ) (g : Euc[d] → G) (x : Euc[d]) :
    p1NodalInterp hmesh htri (c • g) x = c • p1NodalInterp hmesh htri g x := by
  simp [p1NodalInterp_def, Finset.smul_sum, smul_comm _ c]

@[simp]
theorem p1NodalInterp_apply_vertex (g : Euc[d] → G) {R : Euc[d]} (hR : R ∈ meshVertices mesh) :
    p1NodalInterp hmesh htri g R = g R := by
  classical
  rw [p1NodalInterp_def]
  refine (Finset.sum_eq_single R (fun P _ hPR ↦ ?_) (fun hn ↦ (hn hR).elim)).trans ?_
  · rw [p1NodalHat_apply_vertex hmesh htri P hR, ite_eq_right_iff.mpr fun h ↦ (hPR h.symm).elim,
      zero_smul]
  · simp [p1NodalHat_apply_vertex hmesh htri R hR]

theorem p1NodalInterp_eq_zero_of_notMem_closure (g : Euc[d] → G) {x : Euc[d]}
    (hx : x ∉ closure Ω) : p1NodalInterp hmesh htri g x = 0 := by
  rw [p1NodalInterp_def]
  exact Finset.sum_eq_zero fun P _ ↦ by
    rw [(p1NodalHat hmesh htri P).apply_eq_zero_of_notMem_closure hx, zero_smul]

/-- On every simplex `T ∈ mesh`, `p1NodalInterp` agrees with the local barycentric combination of
its vertex values. -/
theorem p1NodalInterp_eq_sum_on_simplex (g : Euc[d] → G) {T : MeshSimplex[d]} (hT : T ∈ mesh)
    {x : Euc[d]} (hx : x ∈ T.closedInterior) :
    p1NodalInterp hmesh htri g x = ∑ i : Fin (d + 1), barycentricCoord T i x • g (T.points i) := by
  classical
  rw [p1NodalInterp_def]
  have hsub : Finset.univ.image T.points ⊆ meshVertices mesh := fun P hP ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP
    exact mem_meshVertices_of_point hT i
  rw [← Finset.sum_subset hsub fun P _ hPnot ↦ by
    have hPr : P ∉ Set.range T.points := fun ⟨i, hi⟩ ↦
      hPnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
    rw [p1NodalHat_apply, nodalP1Basis_simplicialComplexOfMesh_eq_on_simplex htri hT P x hx,
      dite_eq_right_of_eq_false (eq_false hPr), zero_smul]]
  rw [Finset.sum_image (fun i _ j _ hij ↦ T.independent.injective hij)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : T.points i ∈ Set.range T.points := ⟨i, rfl⟩
  rw [p1NodalHat_apply, nodalP1Basis_simplicialComplexOfMesh_eq_on_simplex htri hT _ x hx,
    dite_eq_left_of_eq_true (eq_true hi), T.independent.injective hi.choose_spec]

theorem p1NodalInterp_const (c : G) {x : Euc[d]} (hx : x ∈ closure Ω) :
    p1NodalInterp hmesh htri (fun _ ↦ c) x = c := by
  obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.mp (hmesh.iUnion_closedInterior.symm ▸ hx)
  rw [p1NodalInterp_eq_sum_on_simplex _ hT hxT, ← Finset.sum_smul, sum_barycentricCoord, one_smul]

/-- Every point value `p1NodalInterp hmesh htri g x` (`x ∈ closure Ω`) lies in any convex set
containing all nodal values `{g P | P ∈ meshVertices mesh}`. -/
theorem p1NodalInterp_mem_convex {S : Set G} (hS : Convex ℝ S) {g : Euc[d] → G}
    (hg : ∀ P ∈ meshVertices mesh, g P ∈ S) {x : Euc[d]} (hx : x ∈ closure Ω) :
    p1NodalInterp hmesh htri g x ∈ S := by
  obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.mp (hmesh.iUnion_closedInterior.symm ▸ hx)
  rw [p1NodalInterp_eq_sum_on_simplex g hT hxT]
  have hnn := (mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hxT
  exact hS.sum_mem (fun i _ ↦ hnn i) (sum_barycentricCoord T x)
    fun i _ ↦ hg (T.points i) (mem_meshVertices_of_point hT i)

theorem p1NodalInterp_linear_comp {H : Type*} [AddCommGroup H] [Module ℝ H] (L : G →ₗ[ℝ] H)
    (g : Euc[d] → G) (x : Euc[d]) :
    p1NodalInterp hmesh htri (L ∘ g) x = L (p1NodalInterp hmesh htri g x) := by
  simp only [p1NodalInterp_def, Function.comp_apply, map_sum, map_smul]

end Algebraic

section TopologicalAndScalarFE

private lemma continuousOn_finset_sum_helper {ι X G : Type*} [TopologicalSpace X]
    [AddCommMonoid G] [TopologicalSpace G] [ContinuousAdd G] (s : Finset ι) (f : ι → X → G)
    (S : Set X) (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert i s his ih =>
    have hsum : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x :=
      funext fun x ↦ Finset.sum_insert his
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Continuity of `p1NodalInterp hmesh htri g` on `closure Ω` for any finite-dimensional or
topological vector space `G`. -/
theorem continuousOn_p1NodalInterp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : Euc[d] → G) : ContinuousOn (p1NodalInterp hmesh htri g) (closure Ω) := by
  have hfun : p1NodalInterp hmesh htri g =
      fun x ↦ ∑ P ∈ meshVertices mesh, p1NodalHat hmesh htri P x • g P :=
    funext fun x ↦ p1NodalInterp_def hmesh htri g x
  rw [hfun]
  exact continuousOn_finset_sum_helper _ _ _ fun P _ ↦
    ((p1NodalHat hmesh htri P).continuousOn_closure).smul continuousOn_const

private lemma sum_smul_p1NodalHat_apply (s : Finset Euc[d]) (g : Euc[d] → ℝ) (x : Euc[d]) :
    (∑ P ∈ s, g P • p1NodalHat hmesh htri P : ConformingScalarFE hmesh 1) x =
      ∑ P ∈ s, p1NodalHat hmesh htri P x • g P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert P s hPs ih =>
    rw [Finset.sum_insert hPs, Finset.sum_insert hPs]
    change (g P • p1NodalHat hmesh htri P + ∑ Q ∈ s, g Q • p1NodalHat hmesh htri Q) x = _
    simp only [ConformingFE.coe_add, Pi.add_apply, ConformingFE.coe_smul, Pi.smul_apply,
      smul_eq_mul, ih, mul_comm]

theorem p1NodalInterp_mem_lagrangeSimplexSubmodule (g : Euc[d] → ℝ) :
    p1NodalInterp hmesh htri g ∈ lagrangeSimplexSubmodule Ω mesh 1 := by
  let v : ConformingScalarFE hmesh 1 := ∑ P ∈ meshVertices mesh, g P • p1NodalHat hmesh htri P
  have hv_eq : (v : Euc[d] → ℝ) = p1NodalInterp hmesh htri g := by
    ext x
    rw [p1NodalInterp_def]
    exact sum_smul_p1NodalHat_apply (hmesh := hmesh) (htri := htri) (meshVertices mesh) g x
  exact hv_eq ▸ v.mem_submodule

/-- Scalar $P_1$ nodal interpolation operator `(Euc[d] → ℝ) →ₗ[ℝ] ConformingScalarFE hmesh 1`. -/
def p1NodalScalarInterp (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) :
    (Euc[d] → ℝ) →ₗ[ℝ] ConformingScalarFE hmesh 1 where
  toFun g :=
    ⟨p1NodalInterp hmesh htri g, p1NodalInterp_mem_lagrangeSimplexSubmodule g,
      fun _ hx ↦ p1NodalInterp_eq_zero_of_notMem_closure g hx⟩
  map_add' g₁ g₂ := by ext x; simp
  map_smul' c g := by ext x; simp

@[simp]
theorem p1NodalScalarInterp_apply (g : Euc[d] → ℝ) (x : Euc[d]) :
    p1NodalScalarInterp hmesh htri g x = p1NodalInterp hmesh htri g x := by
  rfl

@[simp]
theorem p1NodalScalarInterp_eq_self (v : ConformingScalarFE hmesh 1) :
    p1NodalScalarInterp hmesh htri v = v := by
  refine DFunLike.ext _ _ fun x ↦ ?_
  rw [p1NodalScalarInterp_apply, p1NodalInterp_def]
  have hv := eq_sum_p1NodalHat hmesh htri v
  have hxv : v x = ∑ P ∈ meshVertices mesh, p1NodalHat hmesh htri P x • v P := by
    conv_lhs => rw [hv]
    exact sum_smul_p1NodalHat_apply (hmesh := hmesh) (htri := htri) (meshVertices mesh) v x
  exact hxv.symm

end TopologicalAndScalarFE

end P1NodalInterpBasic

/-! ### 2. Maximum-Norm Stability, Interpolation Error, and Shape-Regular Lipschitz Bounds -/

section NormAndLipschitzBounds

variable {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {hmesh : IsConformingMesh Ω mesh σ Q} {htri : IsTriangulationSimplicialComplex Ω mesh}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Discrete maximum principle / sup-norm stability of `p1NodalInterp` everywhere on `Euc[d]`. -/
theorem norm_p1NodalInterp_le {g : Euc[d] → G} {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ P ∈ meshVertices mesh, ‖g P‖ ≤ M) (x : Euc[d]) :
    ‖p1NodalInterp hmesh htri g x‖ ≤ M := by
  by_cases hx : x ∈ closure Ω
  · obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.mp (hmesh.iUnion_closedInterior.symm ▸ hx)
    rw [p1NodalInterp_eq_sum_on_simplex g hT hxT]
    have hnn := (mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hxT
    calc ‖∑ i : Fin (d + 1), barycentricCoord T i x • g (T.points i)‖
        ≤ ∑ i : Fin (d + 1), ‖barycentricCoord T i x • g (T.points i)‖ := norm_sum_le _ _
      _ = ∑ i : Fin (d + 1), barycentricCoord T i x * ‖g (T.points i)‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hnn i)]
      _ ≤ ∑ i : Fin (d + 1), barycentricCoord T i x * M :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hg (T.points i) (mem_meshVertices_of_point hT i)) (hnn i)
      _ = M := by rw [← Finset.sum_mul, sum_barycentricCoord, one_mul]
  · rw [p1NodalInterp_eq_zero_of_notMem_closure g hx, norm_zero]
    exact hM

/-- Nodal perturbation stability `‖I_k g₁ x - I_k g₂ x‖ ≤ max_P ‖g₁ P - g₂ P‖`. -/
theorem norm_p1NodalInterp_sub_p1NodalInterp_le_nodal {g₁ g₂ : Euc[d] → G} {ε : ℝ}
    (hε : 0 ≤ ε) (hdiff : ∀ P ∈ meshVertices mesh, ‖g₁ P - g₂ P‖ ≤ ε) (x : Euc[d]) :
    ‖p1NodalInterp hmesh htri g₁ x - p1NodalInterp hmesh htri g₂ x‖ ≤ ε := by
  rw [← p1NodalInterp_sub]
  exact norm_p1NodalInterp_le hε hdiff x

/-- Simplex-local `O(diam T)` interpolation error estimate for `p1NodalInterp`. -/
theorem norm_p1NodalInterp_sub_self_le_on_simplex {g : Euc[d] → G} {T : MeshSimplex[d]}
    (hT : T ∈ mesh) {x : Euc[d]} (hx : x ∈ T.closedInterior) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ i : Fin (d + 1), ‖g (T.points i) - g x‖ ≤ L * ‖T.points i - x‖) :
    ‖p1NodalInterp hmesh htri g x - g x‖ ≤ L * Metric.diam T.closedInterior := by
  have hnn := (mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx
  have hsub : p1NodalInterp hmesh htri g x - g x =
      ∑ i : Fin (d + 1), barycentricCoord T i x • (g (T.points i) - g x) := by
    rw [p1NodalInterp_eq_sum_on_simplex g hT hx]
    conv_lhs =>
      arg 2
      rw [← one_smul ℝ (g x), ← sum_barycentricCoord T x, Finset.sum_smul]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
  rw [hsub]
  calc ‖∑ i : Fin (d + 1), barycentricCoord T i x • (g (T.points i) - g x)‖
      ≤ ∑ i : Fin (d + 1), ‖barycentricCoord T i x • (g (T.points i) - g x)‖ := norm_sum_le _ _
    _ = ∑ i : Fin (d + 1), barycentricCoord T i x * ‖g (T.points i) - g x‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (hnn i)]
    _ ≤ ∑ i : Fin (d + 1), barycentricCoord T i x * (L * Metric.diam T.closedInterior) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hnn i)
        refine (hlip i).trans (mul_le_mul_of_nonneg_left ?_ hL)
        rw [← dist_eq_norm]
        exact Metric.dist_le_diam_of_mem (isBounded_closedInterior T)
          (T.point_mem_closedInterior i) hx
    _ = L * Metric.diam T.closedInterior := by
        rw [← Finset.sum_mul, sum_barycentricCoord, one_mul]

/-- Global `O(simplexMeshDiam mesh)` nodal interpolation error estimate on `closure Ω` for any
`L`-Lipschitz function on `closure Ω`. -/
theorem norm_p1NodalInterp_sub_self_le {g : Euc[d] → G} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖g x - g y‖ ≤ L * ‖x - y‖)
    {x : Euc[d]} (hx : x ∈ closure Ω) :
    ‖p1NodalInterp hmesh htri g x - g x‖ ≤ L * simplexMeshDiam mesh := by
  obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.mp (hmesh.iUnion_closedInterior.symm ▸ hx)
  have h1 := norm_p1NodalInterp_sub_self_le_on_simplex (hmesh := hmesh) (htri := htri) hT hxT hL
    fun i ↦ hlip (T.points i)
      (hmesh.closedInterior_subset_closure hT (T.point_mem_closedInterior i)) x hx
  exact h1.trans (mul_le_mul_of_nonneg_left (le_simplexMeshDiam hT) hL)

/-- On any simplex `T ∈ mesh` (`[NeZero d]`), if nodal values on `T` have Lipschitz quotient at
most `L`, then `p1NodalInterp hmesh htri g` is `(σ * L)`-Lipschitz on `T.closedInterior`. -/
theorem norm_p1NodalInterp_sub_le_on_simplex [NeZero d] {g : Euc[d] → G} {T : MeshSimplex[d]}
    (hT : T ∈ mesh) {x y : Euc[d]} (hx : x ∈ T.closedInterior) (hy : y ∈ T.closedInterior)
    {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ i : Fin (d + 1),
      ‖g (T.points i) - g (T.points 0)‖ ≤ L * ‖T.points i - T.points 0‖) :
    ‖p1NodalInterp hmesh htri g x - p1NodalInterp hmesh htri g y‖ ≤ (σ * L) * ‖x - y‖ := by
  have hdiff : p1NodalInterp hmesh htri g x - p1NodalInterp hmesh htri g y =
      ∑ i : Fin (d + 1),
        (barycentricCoord T i x - barycentricCoord T i y) • (g (T.points i) - g (T.points 0)) := by
    rw [p1NodalInterp_eq_sum_on_simplex g hT hx, p1NodalInterp_eq_sum_on_simplex g hT hy,
      ← Finset.sum_sub_distrib]
    have hzero : ∑ i : Fin (d + 1),
        (barycentricCoord T i x - barycentricCoord T i y) • g (T.points 0) = 0 := by
      rw [← Finset.sum_smul, Finset.sum_sub_distrib, sum_barycentricCoord, sum_barycentricCoord,
        sub_self, zero_smul]
    calc ∑ i : Fin (d + 1),
          (barycentricCoord T i x • g (T.points i) - barycentricCoord T i y • g (T.points i))
        = ∑ i : Fin (d + 1), (barycentricCoord T i x - barycentricCoord T i y) • g (T.points i) :=
          Finset.sum_congr rfl fun i _ ↦ (sub_smul _ _ _).symm
      _ = ∑ i : Fin (d + 1), (barycentricCoord T i x - barycentricCoord T i y) • g (T.points i) -
            ∑ i : Fin (d + 1),
              (barycentricCoord T i x - barycentricCoord T i y) • g (T.points 0) := by
          rw [hzero, sub_zero]
      _ = ∑ i : Fin (d + 1),
            (barycentricCoord T i x - barycentricCoord T i y) •
              (g (T.points i) - g (T.points 0)) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
  have hgrad_sum :
      ∑ i : Fin (d + 1), ‖affineGrad (barycentricCoord T i)‖ = (simplexInradius T)⁻¹ := by
    rw [simplexInradius_def, inv_inv]
  have hreg : Metric.diam T.closedInterior / simplexInradius T ≤ σ :=
    (div_le_iff₀ (simplexInradius_pos T)).mpr (hmesh.isShapeRegularSimplex hT)
  rw [hdiff]
  calc ‖∑ i : Fin (d + 1),
        (barycentricCoord T i x - barycentricCoord T i y) • (g (T.points i) - g (T.points 0))‖
      ≤ ∑ i : Fin (d + 1),
          ‖(barycentricCoord T i x - barycentricCoord T i y) • (g (T.points i) - g (T.points 0))‖ :=
        norm_sum_le _ _
    _ = ∑ i : Fin (d + 1),
          |barycentricCoord T i x - barycentricCoord T i y| *
            ‖g (T.points i) - g (T.points 0)‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin (d + 1),
          (‖affineGrad (barycentricCoord T i)‖ * ‖x - y‖) * (L * Metric.diam T.closedInterior) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul ?_ ?_ (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        · rw [← inner_affineGrad_sub (barycentricCoord T i) y x]
          exact (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_sub_rev])
        · refine (hlip i).trans (mul_le_mul_of_nonneg_left ?_ hL)
          rw [← dist_eq_norm]
          exact Metric.dist_le_diam_of_mem (isBounded_closedInterior T)
            (T.point_mem_closedInterior i) (T.point_mem_closedInterior 0)
    _ = ((∑ i : Fin (d + 1), ‖affineGrad (barycentricCoord T i)‖) *
          Metric.diam T.closedInterior) * (L * ‖x - y‖) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
    _ = (Metric.diam T.closedInterior / simplexInradius T) * (L * ‖x - y‖) := by
        rw [hgrad_sum, div_eq_inv_mul]
    _ ≤ σ * (L * ‖x - y‖) :=
        mul_le_mul_of_nonneg_right hreg (mul_nonneg hL (norm_nonneg _))
    _ = (σ * L) * ‖x - y‖ := by ring

/-- Global `(σ * L)`-Lipschitz continuity of `p1NodalInterp hmesh htri g` on `closure Ω` when
`closure Ω` is convex and nodal values on `meshVertices mesh` satisfy `‖g P - g Q‖ ≤ L * ‖P - Q‖`.
-/
theorem norm_p1NodalInterp_sub_le [NeZero d] (hconv : Convex ℝ (closure Ω)) {g : Euc[d] → G}
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ P ∈ meshVertices mesh, ∀ Q ∈ meshVertices mesh,
      ‖g P - g Q‖ ≤ L * ‖P - Q‖) {x y : Euc[d]} (hx : x ∈ closure Ω) (hy : y ∈ closure Ω) :
    ‖p1NodalInterp hmesh htri g x - p1NodalInterp hmesh htri g y‖ ≤ (σ * L) * ‖x - y‖ := by
  have hσL : 0 ≤ σ * L := mul_nonneg (by linarith [hmesh.two_le_σ]) hL
  simpa only [norm_sub_rev y x] using
    norm_sub_le_of_finite_closed_cover hconv mesh (fun T ↦ T.closedInterior)
      (p1NodalInterp hmesh htri g) hσL (fun T _ ↦ isClosed_closedInterior T)
      hmesh.iUnion_closedInterior.ge
      (fun T hT a ha b hb ↦ by
        rw [norm_sub_rev (p1NodalInterp hmesh htri g b), norm_sub_rev b a]
        exact norm_p1NodalInterp_sub_le_on_simplex (hmesh := hmesh) (htri := htri) hT ha.2 hb.2 hL
          fun i ↦ hlip (T.points i) (mem_meshVertices_of_point hT i)
            (T.points 0) (mem_meshVertices_of_point hT 0))
      hy hx

end NormAndLipschitzBounds

/-! ### 3. Concrete Non-Degenerate Witness on the Unit Square -/

section Witness

private lemma abs_coord_zero_sub_le_norm (a b : Euc[2]) : |a.ofLp 0 - b.ofLp 0| ≤ ‖a - b‖ := by
  rw [EuclideanSpace.norm_eq]
  have hsq : |a.ofLp 0 - b.ofLp 0| ^ 2 ≤ ∑ i : Fin 2, ‖(a - b).ofLp i‖ ^ 2 := by
    have h0 : ‖(a - b).ofLp 0‖ ^ 2 ≤ ∑ i : Fin 2, ‖(a - b).ofLp i‖ ^ 2 :=
      Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖(a - b).ofLp i‖) (Finset.mem_univ (0 : Fin 2))
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using h0
  calc |a.ofLp 0 - b.ofLp 0|
      = Real.sqrt (|a.ofLp 0 - b.ofLp 0| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
    _ ≤ Real.sqrt (∑ i : Fin 2, ‖(a - b).ofLp i‖ ^ 2) := Real.sqrt_le_sqrt hsq

private theorem p1NodalInterp_unitSquare_witness_of {mesh : Finset MeshSimplex[2]} {σ Q : ℝ}
    (hmesh : IsConformingMesh TaylorHood.unitSquareOpen mesh σ Q)
    (htri : IsTriangulationSimplicialComplex TaylorHood.unitSquareOpen mesh) :
    Convex ℝ (closure TaylorHood.unitSquareOpen) ∧
      ∃ g : Euc[2] → ℝ,
        (∀ x ∈ closure TaylorHood.unitSquareOpen,
          p1NodalInterp hmesh htri g x ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ x ∈ closure TaylorHood.unitSquareOpen,
          |p1NodalInterp hmesh htri g x - g x| ≤ simplexMeshDiam mesh) ∧
        (∀ x ∈ closure TaylorHood.unitSquareOpen, ∀ y ∈ closure TaylorHood.unitSquareOpen,
          |p1NodalInterp hmesh htri g x - p1NodalInterp hmesh htri g y| ≤ σ * ‖x - y‖) := by
  refine ⟨convex_unitSquareOpen.closure, fun x ↦ x.ofLp 0, ?_, ?_, ?_⟩
  · refine fun x hx ↦
      p1NodalInterp_mem_convex (convex_Icc (0 : ℝ) 1) (fun P hP ↦ ?_) hx
    have hP_cl : P ∈ closure TaylorHood.unitSquareOpen := meshVertices_subset_closure hmesh hP
    rw [TaylorHood.closure_unitSquareOpen] at hP_cl
    exact ((TaylorHood.mem_unitSquareClosed_iff P).mp hP_cl).1
  · have hlip_proj : ∀ a b : Euc[2], ‖a.ofLp 0 - b.ofLp 0‖ ≤ 1 * ‖a - b‖ := fun a b ↦ by
      simpa only [Real.norm_eq_abs, one_mul] using abs_coord_zero_sub_le_norm a b
    intro x hx
    simpa only [Real.norm_eq_abs, one_mul] using
      norm_p1NodalInterp_sub_self_le (hmesh := hmesh) (htri := htri)
        (g := fun z : Euc[2] ↦ z.ofLp 0) zero_le_one (fun a _ b _ ↦ hlip_proj a b) hx
  · have hlip_proj : ∀ a b : Euc[2], ‖a.ofLp 0 - b.ofLp 0‖ ≤ 1 * ‖a - b‖ := fun a b ↦ by
      simpa only [Real.norm_eq_abs, one_mul] using abs_coord_zero_sub_le_norm a b
    intro x hx y hy
    simpa only [Real.norm_eq_abs, mul_one] using
      norm_p1NodalInterp_sub_le (hmesh := hmesh) (htri := htri)
        (g := fun z : Euc[2] ↦ z.ofLp 0) convex_unitSquareOpen.closure zero_le_one
        (fun a _ b _ ↦ hlip_proj a b) hx hy

/-- Non-vacuity benchmark on `(0, 1)²` with `uniformTriMesh 2`: the $P_1$ nodal interpolant of a
`1`-Lipschitz scalar function satisfies `‖I_k g x - g x‖ ≤ simplexMeshDiam mesh` everywhere on
`[0, 1]²`, `(σ * 1)`-Lipschitz continuity on `[0, 1]²`, and preserves `[0, 1]`. -/
theorem exists_p1NodalInterp_nondegenerate :
    ∃ (Ω : Set Euc[2]) (mesh : Finset MeshSimplex[2]) (σ Q : ℝ)
      (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh),
      Convex ℝ (closure Ω) ∧
      ∃ g : Euc[2] → ℝ,
        (∀ x ∈ closure Ω, p1NodalInterp hmesh htri g x ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ x ∈ closure Ω, |p1NodalInterp hmesh htri g x - g x| ≤ simplexMeshDiam mesh) ∧
        (∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
          |p1NodalInterp hmesh htri g x - p1NodalInterp hmesh htri g y| ≤ σ * ‖x - y‖) :=
  ⟨TaylorHood.unitSquareOpen, TaylorHood.uniformTriMesh 2 Nat.zero_lt_two,
    2 + 2 * Real.sqrt 2, 1, isConformingMesh_uniformTriMesh 2 Nat.zero_lt_two,
    isTriangulationSimplicialComplex_uniformTriMesh 2 Nat.zero_lt_two,
    p1NodalInterp_unitSquare_witness_of (isConformingMesh_uniformTriMesh 2 Nat.zero_lt_two)
      (isTriangulationSimplicialComplex_uniformTriMesh 2 Nat.zero_lt_two)⟩

end Witness

end FiniteElement

end

module

public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Approximation
public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice
public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialLagrange
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.ContinuousMap.Algebra

import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.LocallyFinite

/-!
# Multidimensional Conforming Simplicial Lagrange Finite Element Spaces

Develops multidimensional $C^0$-conforming high-order Lagrange finite element spaces on conforming
simplicial triangulations and their $L^2(\Omega)$-orthogonal projections under standard Lean axioms:

1. **Simplicial triangulations and barycentric geometry**: `FiniteElement.SimplicialTriangulation`
   with element diameters, mesh size `SimplicialTriangulation.meshSize`, quasi-uniform shape
   regularity `SimplicialTriangulation.IsQuasiUniformShapeRegular`, continuous affine barycentric
   coordinates `FiniteElement.simplexBaryCoord`, falling-factorial local Lagrange basis
   `FiniteElement.simplexLagrangeFun`, polynomial reproduction
   `FiniteElement.eq_sum_simplexLagrangeFun`, and inter-element face trace compatibility
   `FiniteElement.sum_simplexLagrangeFun_eq_of_mem_inter`.
2. **Global conforming space and $L^2(\Omega)$ projection**:
   `SimplicialTriangulation.lagrangeSubmodule`, global node finset
   `SimplicialTriangulation.lagrangeNodeFinset`, global nodal interpolant
   `SimplicialTriangulation.lagrangeNodalInterp`, global cardinal nodal basis
   `SimplicialTriangulation.lagrangeNodalBasis`, membership of constants and hypervolume monomials,
   canonical embedding `FiniteElement.continuousClosureToL2`, finite-dimensional closed subspace
   `SimplicialTriangulation.lagrangeL2Submodule`, and orthogonal projector
   `SimplicialTriangulation.lagrangeL2Proj`.

## References

* Arushi Arushi, Naresh Kumar, *A High-Order Conformal FEM for Multidimensional Nonlinear
  Collisional Breakage Equations: Analysis and Computation*, arXiv:2604.10613 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace FiniteElement

/-! ### 1. Simplicial Triangulations, Barycentric Coordinates, and Local Lagrange Basis -/

section SimplicialLocal

/-- Bridge identity identifying `FiniteElement.totalDegreePolySubmodule d r` with
`Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) r`. -/
theorem totalDegreePolySubmodule_eq_polyFunSubmodule (d r : ℕ) :
    totalDegreePolySubmodule d r = Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) r := by
  ext f; rw [Module.mem_polyFunSubmodule_euclidean_iff]
  constructor
  · intro hf; rw [totalDegreePolySubmodule_def] at hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨α, hα, rfl⟩
      let s : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm α
      refine ⟨MvPolynomial.monomial s 1, ?_, fun x ↦ ?_⟩
      · rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_monomial _ one_ne_zero]
        simpa [s, Finsupp.sum_fintype] using hα
      · simp [monomialFun_def, MvPolynomial.eval_monomial, s, Finsupp.prod_fintype]
    · exact ⟨0, Submodule.zero_mem _, fun _ ↦ by simp⟩
    · rintro f₁ f₂ _ _ ⟨p₁, hp₁, hf₁⟩ ⟨p₂, hp₂, hf₂⟩
      exact ⟨p₁ + p₂, Submodule.add_mem _ hp₁ hp₂, fun x ↦ by simp [hf₁ x, hf₂ x]⟩
    · rintro c f₁ _ ⟨p₁, hp₁, hf₁⟩
      exact ⟨c • p₁, Submodule.smul_mem _ c hp₁, fun x ↦ by simp [hf₁ x]⟩
  · rintro ⟨p, hp, hfp⟩
    rw [MvPolynomial.mem_restrictTotalDegree] at hp
    have hsum : f = ∑ s ∈ p.support, (p.coeff s) • monomialFun (fun i ↦ s i) := by
      ext x
      calc f x = MvPolynomial.eval x.ofLp (∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s)) :=
            by rw [← p.as_sum, hfp x]
        _ = _ := by
            rw [map_sum]
            simp [monomialFun_def, MvPolynomial.eval_monomial, Finsupp.prod_fintype]
    rw [hsum]
    refine Submodule.sum_mem _ fun s hs ↦ Submodule.smul_mem _ _
      (monomialFun_mem_totalDegreePolySubmodule ?_)
    have hs_le : s.sum (fun _ e ↦ e) ≤ p.totalDegree :=
      Finset.le_sup (f := fun m : Fin d →₀ ℕ ↦ m.sum fun _ e ↦ e) hs
    have hs_sum : ∑ i : Fin d, s i ≤ p.totalDegree := by simpa [Finsupp.sum_fintype] using hs_le
    exact hs_sum.trans hp

/-- Conforming $d$-simplicial triangulation of an open set `Ω ⊆ EuclideanSpace ℝ (Fin d)`. -/
@[ext]
structure SimplicialTriangulation (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) where
  /-- Finite set of nondegenerate $d$-simplices forming the mesh. -/
  cells : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
  /-- The triangulation contains at least one simplex. -/
  nonempty_cells : cells.Nonempty
  /-- The closed simplices cover `closure Ω`. -/
  cover : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) = ⋃ S ∈ cells, S.closedInterior
  /-- Distinct simplices have pairwise disjoint topological interiors. -/
  pairwise_disjoint_interior :
    (cells : Set (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)).Pairwise
      (fun S₁ S₂ ↦ Disjoint (interior S₁.closedInterior) (interior S₂.closedInterior))
  /-- Face-to-face conformity: any two closed simplices meet inside the convex hull of their
  shared vertices. -/
  conforming : ∀ ⦃S₁⦄, S₁ ∈ cells → ∀ ⦃S₂⦄, S₂ ∈ cells →
    S₁.closedInterior ∩ S₂.closedInterior ⊆
      convexHull ℝ (Set.range S₁.points ∩ Set.range S₂.points)

/-- Euclidean diameter `Metric.diam S.closedInterior` of a simplex `S`. -/
def SimplicialTriangulation.elemDiam {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (_ : SimplicialTriangulation d Ω)
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : ℝ := Metric.diam S.closedInterior

theorem SimplicialTriangulation.elemDiam_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T : SimplicialTriangulation d Ω) :
    T.elemDiam = fun S ↦ Metric.diam S.closedInterior := by rfl

@[simp, grind =]
theorem SimplicialTriangulation.elemDiam_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T : SimplicialTriangulation d Ω)
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    T.elemDiam S = Metric.diam S.closedInterior := by rfl

/-- Global mesh size `h = max_{S ∈ T.cells} diam(S.closedInterior)`. -/
def SimplicialTriangulation.meshSize {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T : SimplicialTriangulation d Ω) : ℝ := T.cells.sup' T.nonempty_cells T.elemDiam

theorem SimplicialTriangulation.meshSize_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T : SimplicialTriangulation d Ω) :
    T.meshSize = T.cells.sup' T.nonempty_cells T.elemDiam := by rfl

/-- Every cell diameter is bounded above by `T.meshSize`. -/
theorem SimplicialTriangulation.le_meshSize {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T : SimplicialTriangulation d Ω) {S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d}
    (hS : S ∈ T.cells) : T.elemDiam S ≤ T.meshSize := Finset.le_sup' T.elemDiam hS

/-- In positive dimension `0 < d`, `T.meshSize` is strictly positive. -/
theorem SimplicialTriangulation.meshSize_pos {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (T : SimplicialTriangulation d Ω) : 0 < T.meshSize := by
  obtain ⟨S, hS⟩ := T.nonempty_cells
  let i₀ : Fin (d + 1) := 0; let i₁ : Fin (d + 1) := ⟨1, Nat.succ_lt_succ hd⟩
  have hdist_pos : 0 < dist (S.points i₀) (S.points i₁) :=
    dist_pos.mpr fun h ↦ (show i₀ ≠ i₁ by simp [i₀, i₁]) (S.independent.injective h)
  have hbdd : Bornology.IsBounded S.closedInterior := by
    rw [← S.convexHull_eq_closedInterior]
    exact ((Set.finite_range S.points).isCompact_convexHull ℝ).isBounded
  exact lt_of_lt_of_le (hdist_pos.trans_le (Metric.dist_le_diam_of_mem hbdd
    (S.point_mem_closedInterior i₀) (S.point_mem_closedInterior i₁))) (T.le_meshSize hS)

/-- Quasi-uniformity and inscribed-ball shape regularity of a simplicial triangulation `T`. -/
def SimplicialTriangulation.IsQuasiUniformShapeRegular {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (T : SimplicialTriangulation d Ω)
    (γ₁ γ₂ c_reg : ℝ) : Prop :=
  0 < γ₁ ∧ γ₁ ≤ γ₂ ∧ 0 < c_reg ∧
    (∀ S ∈ T.cells, γ₁ * T.meshSize ≤ T.elemDiam S ∧ T.elemDiam S ≤ γ₂ * T.meshSize) ∧
    (∀ S ∈ T.cells, ∃ c : EuclideanSpace ℝ (Fin d),
      Metric.ball c (c_reg * T.meshSize) ⊆ interior S.closedInterior)

@[simp, grind =]
theorem SimplicialTriangulation.isQuasiUniformShapeRegular_iff {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {T : SimplicialTriangulation d Ω}
    {γ₁ γ₂ c_reg : ℝ} :
    T.IsQuasiUniformShapeRegular γ₁ γ₂ c_reg ↔
      0 < γ₁ ∧ γ₁ ≤ γ₂ ∧ 0 < c_reg ∧
        (∀ S ∈ T.cells, γ₁ * T.meshSize ≤ T.elemDiam S ∧ T.elemDiam S ≤ γ₂ * T.meshSize) ∧
        (∀ S ∈ T.cells, ∃ c : EuclideanSpace ℝ (Fin d),
          Metric.ball c (c_reg * T.meshSize) ⊆ interior S.closedInterior) := by rfl

private def simplexAffineBasis {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    AffineBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin d)) :=
  ⟨S.points, S.independent, (S.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr
    (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])⟩

/-- Continuous affine `i`-th barycentric coordinate `λ_i : EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] ℝ`. -/
def simplexBaryCoord {d : ℕ} (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (i : Fin (d + 1)) : EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] ℝ :=
  { toAffineMap := (simplexAffineBasis S).coord i
    cont := ((simplexAffineBasis S).coord i).continuous_of_finiteDimensional }

/-- Vertex Kronecker delta `simplexBaryCoord S i (S.points j) = δ_{i j}`. -/
@[simp]
theorem simplexBaryCoord_points {d : ℕ} (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (i j : Fin (d + 1)) : simplexBaryCoord S i (S.points j) = if i = j then 1 else 0 :=
  (simplexAffineBasis S).coord_apply i j

/-- Partition of unity `∑ i, simplexBaryCoord S i x = 1`. -/
@[simp]
theorem sum_simplexBaryCoord {d : ℕ} (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (x : EuclideanSpace ℝ (Fin d)) : ∑ i : Fin (d + 1), simplexBaryCoord S i x = 1 :=
  (simplexAffineBasis S).sum_coord_apply_eq_one x

/-- Affine combination reconstruction `Finset.univ.affineCombination ℝ S.points (λ(x)) = x`. -/
theorem affineCombination_simplexBaryCoord {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (x : EuclideanSpace ℝ (Fin d)) :
    Finset.univ.affineCombination ℝ S.points (fun i ↦ simplexBaryCoord S i x) = x :=
  (simplexAffineBasis S).affineCombination_coord_eq_self x

/-- Barycentric coordinate evaluation on normalized affine combinations of `S.points`. -/
theorem simplexBaryCoord_affineCombination {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {w : Fin (d + 1) → ℝ}
    (hw : ∑ j : Fin (d + 1), w j = 1) (i : Fin (d + 1)) :
    simplexBaryCoord S i (Finset.univ.affineCombination ℝ S.points w) = w i :=
  (simplexAffineBasis S).coord_apply_combination_of_mem (Finset.mem_univ i) hw

/-- Membership in `S.closedInterior` is equivalent to nonnegativity of all barycentric coords. -/
theorem mem_closedInterior_iff_simplexBaryCoord_nonneg {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ S.closedInterior ↔ ∀ i : Fin (d + 1), 0 ≤ simplexBaryCoord S i x := by
  conv_lhs => rw [← affineCombination_simplexBaryCoord S x]
  rw [S.affineCombination_mem_closedInterior_iff (sum_simplexBaryCoord S x)]
  refine ⟨fun h i ↦ (h i).1, fun h i ↦ ⟨h i, ?_⟩⟩
  rw [← sum_simplexBaryCoord S x]; exact Finset.single_le_sum (fun j _ ↦ h j) (Finset.mem_univ i)

/-- Every Euclidean simplex `S.closedInterior` is closed. -/
theorem isClosed_closedInterior_euclidean {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : IsClosed S.closedInterior := by
  have hEq : S.closedInterior = ⋂ i : Fin (d + 1), {x | 0 ≤ simplexBaryCoord S i x} := by
    ext x; simp [mem_closedInterior_iff_simplexBaryCoord_nonneg]
  rw [hEq]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (simplexBaryCoord S i).continuous

/-- In positive dimension `0 < d`, `x ∈ interior S.closedInterior` iff all `d + 1` barycentric
coordinates of `x` are strictly positive. -/
theorem mem_interior_closedInterior_iff_simplexBaryCoord_pos {d : ℕ} (hd : 0 < d)
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ interior S.closedInterior ↔ ∀ i : Fin (d + 1), 0 < simplexBaryCoord S i x := by
  let U : Set (EuclideanSpace ℝ (Fin d)) := ⋂ i : Fin (d + 1), {y | 0 < simplexBaryCoord S i y}
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (simplexBaryCoord S i).continuous
  have hU_sub : U ⊆ S.closedInterior := fun y hy ↦
    (mem_closedInterior_iff_simplexBaryCoord_nonneg S y).mpr fun i ↦ (mem_iInter.mp hy i).le
  refine ⟨fun hx i ↦ ?_, fun hx ↦ interior_maximal hU_sub hU_open (mem_iInter.mpr hx)⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let j : Fin (d + 1) := if i = 0 then ⟨1, Nat.succ_lt_succ hd⟩ else 0
  have hij : i ≠ j := by
    by_cases h0 : i = 0
    · subst h0; simp [j]
    · simp [j, h0]
  let v := S.points i - S.points j
  have hv_pos : 0 < ‖v‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hij (S.independent.injective h))
  let t := r / (2 * ‖v‖)
  have ht_pos : 0 < t := by positivity
  have hy_mem : x - t • v ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    have : t * ‖v‖ = r / 2 := by dsimp [t]; field_simp [hv_pos.ne']
    linarith
  have hy_cl := (mem_closedInterior_iff_simplexBaryCoord_nonneg S _).mp (hball hy_mem) i
  have hlin : (simplexBaryCoord S i).toAffineMap.linear v = 1 := by
    have := ((simplexBaryCoord S i).toAffineMap).linear_apply_vsub (S.points i) (S.points j)
    change (simplexBaryCoord S i).toAffineMap.linear (S.points i - S.points j) = _
    rw [← vsub_eq_sub, this]
    change simplexBaryCoord S i (S.points i) - simplexBaryCoord S i (S.points j) = 1
    simp [hij]
  have hval : simplexBaryCoord S i (x - t • v) = simplexBaryCoord S i x - t := by
    have h1 := ((simplexBaryCoord S i).toAffineMap).map_vadd x (-t • v)
    have hvadd : (-t • v) +ᵥ x = x - t • v := by simp [vadd_eq_add, sub_eq_add_neg, add_comm]
    change simplexBaryCoord S i ((-t • v) +ᵥ x) =
      (simplexBaryCoord S i).toAffineMap.linear (-t • v) +ᵥ simplexBaryCoord S i x at h1
    rw [hvadd, map_smul, hlin] at h1
    simpa [vadd_eq_add, sub_eq_add_neg, add_comm] using h1
  linarith

/-- Barycentric multi-index tuple `Fin.snoc α.1 (barycentricSlack α)` summing to `r`. -/
def principalBaryTuple {d r : ℕ} (α : MvPolynomial.PrincipalLattice d r) : Fin (d + 1) → ℕ :=
  Fin.snoc α.val (MvPolynomial.barycentricSlack α)

@[simp, grind =]
theorem principalBaryTuple_castSucc {d r : ℕ} (α : MvPolynomial.PrincipalLattice d r) (j : Fin d) :
    principalBaryTuple α (Fin.castSucc j) = α.val j := by simp [principalBaryTuple]

@[simp, grind =]
theorem principalBaryTuple_last {d r : ℕ} (α : MvPolynomial.PrincipalLattice d r) :
    principalBaryTuple α (Fin.last d) = MvPolynomial.barycentricSlack α := by
  simp [principalBaryTuple]

/-- Sum identity `∑ i, principalBaryTuple α i = r`. -/
theorem sum_principalBaryTuple {d r : ℕ} (α : MvPolynomial.PrincipalLattice d r) :
    ∑ i : Fin (d + 1), principalBaryTuple α i = r := by
  rw [Fin.sum_univ_castSucc]; simp [MvPolynomial.sum_add_barycentricSlack]

/-- Local falling-factorial Lagrange basis polynomial on `S` associated with
`α : MvPolynomial.PrincipalLattice d r` (`1 ≤ r`). -/
def simplexLagrangeFun {d : ℕ} (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {r : ℕ} (_hr : 1 ≤ r) (α : MvPolynomial.PrincipalLattice d r)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin (d + 1), ∏ m ∈ Finset.range (principalBaryTuple α i),
    (((principalBaryTuple α i : ℝ) - (m : ℝ))⁻¹) * ((r : ℝ) * simplexBaryCoord S i x - (m : ℝ))

theorem simplexLagrangeFun_def {d : ℕ} (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {r : ℕ} (hr : 1 ≤ r) (α : MvPolynomial.PrincipalLattice d r) :
    simplexLagrangeFun S hr α = fun x ↦
      ∏ i : Fin (d + 1), ∏ m ∈ Finset.range (principalBaryTuple α i),
        (((principalBaryTuple α i : ℝ) - (m : ℝ))⁻¹) *
          ((r : ℝ) * simplexBaryCoord S i x - (m : ℝ)) := by rfl

@[simp, grind =]
theorem simplexLagrangeFun_apply {d : ℕ} (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {r : ℕ} (hr : 1 ≤ r) (α : MvPolynomial.PrincipalLattice d r)
    (x : EuclideanSpace ℝ (Fin d)) :
    simplexLagrangeFun S hr α x =
      ∏ i : Fin (d + 1), ∏ m ∈ Finset.range (principalBaryTuple α i),
        (((principalBaryTuple α i : ℝ) - (m : ℝ))⁻¹) *
          ((r : ℝ) * simplexBaryCoord S i x - (m : ℝ)) := by rfl

private lemma refAffineEquiv_symm_eq_simplexBaryCoord {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (S.refAffineEquiv finrank_euclideanSpace_fin).symm x j =
      simplexBaryCoord S (Fin.castSucc j) x := by
  let y := (S.refAffineEquiv finrank_euclideanSpace_fin).symm x
  have hx := (S.refAffineEquiv finrank_euclideanSpace_fin).apply_symm_apply x
  have hb := S.refAffineEquiv_apply_eq_barycentric finrank_euclideanSpace_fin y
  let w : Fin (d + 1) → ℝ := Fin.snoc y (1 - ∑ i : Fin d, y i)
  have hw_sum : ∑ i : Fin (d + 1), w i = 1 := by rw [Fin.sum_univ_castSucc]; simp [w]
  have hw_comb : Finset.univ.affineCombination ℝ S.points w = x := by
    rw [Finset.univ.affineCombination_eq_linear_combination S.points w hw_sum,
      Fin.sum_univ_castSucc]
    simp only [w, Fin.snoc_castSucc, Fin.snoc_last]; rw [add_comm]; exact hb.symm.trans hx
  have hcoord := simplexBaryCoord_affineCombination S hw_sum (Fin.castSucc j)
  rw [hw_comb] at hcoord; rw [hcoord]; simp [w, y]

/-- Identification of `simplexLagrangeFun S hr α` with the affine pullback of
`MvPolynomial.simplicialRefLagrange α`. -/
theorem simplexLagrangeFun_eq_eval_simplicialRefLagrange {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {r : ℕ} (hr : 1 ≤ r)
    (α : MvPolynomial.PrincipalLattice d r) (x : EuclideanSpace ℝ (Fin d)) :
    simplexLagrangeFun S hr α x =
      MvPolynomial.eval ((S.refAffineEquiv finrank_euclideanSpace_fin).symm x)
        (MvPolynomial.simplicialRefLagrange α) := by
  rw [simplexLagrangeFun_apply, Fin.prod_univ_castSucc, MvPolynomial.eval_simplicialRefLagrange,
    MvPolynomial.simplicialNewtonLagrange_def]
  simp only [principalBaryTuple_castSucc, principalBaryTuple_last, map_mul, map_prod, map_sub,
    MvPolynomial.eval_C, MvPolynomial.eval_X, map_sum, Pi.smul_apply, smul_eq_mul]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun m _ ↦ ?_
    rw [refAffineEquiv_symm_eq_simplexBaryCoord]
  · refine Finset.prod_congr rfl fun m _ ↦ ?_
    have hsum := sum_simplexBaryCoord S x; rw [Fin.sum_univ_castSucc] at hsum
    have h1 : simplexBaryCoord S (Fin.last d) x =
        1 - ∑ j : Fin d, (S.refAffineEquiv finrank_euclideanSpace_fin).symm x j := by
      simp_rw [refAffineEquiv_symm_eq_simplexBaryCoord]; linarith
    have hlast : (r : ℝ) * simplexBaryCoord S (Fin.last d) x =
        (r : ℝ) - ∑ j : Fin d, (r : ℝ) *
          (S.refAffineEquiv finrank_euclideanSpace_fin).symm x j := by
      rw [h1, mul_sub, mul_one, Finset.mul_sum]
    rw [hlast]

/-- Every `simplexLagrangeFun S hr α` belongs to `totalDegreePolySubmodule d r`. -/
theorem simplexLagrangeFun_mem_totalDegreePolySubmodule {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {r : ℕ} (hr : 1 ≤ r)
    (α : MvPolynomial.PrincipalLattice d r) :
    simplexLagrangeFun S hr α ∈ totalDegreePolySubmodule d r := by
  rw [totalDegreePolySubmodule_eq_polyFunSubmodule]
  exact (Module.mem_polyFunSubmodule_iff_of_affineEquiv
    (S.refAffineEquiv finrank_euclideanSpace_fin).symm).mpr
    ⟨MvPolynomial.simplicialRefLagrange α,
      MvPolynomial.simplicialRefLagrange_mem_restrictTotalDegree α,
      simplexLagrangeFun_eq_eval_simplicialRefLagrange S hr α⟩

/-- Kronecker delta `simplexLagrangeFun S hr α (S.principalNode β) = δ_{α β}`. -/
theorem simplexLagrangeFun_principalNode {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {r : ℕ} (hr : 1 ≤ r)
    (α β : MvPolynomial.PrincipalLattice d r) :
    simplexLagrangeFun S hr α (S.principalNode β) = if α = β then 1 else 0 := by
  rw [simplexLagrangeFun_eq_eval_simplicialRefLagrange,
    S.refAffineEquiv_symm_principalNode finrank_euclideanSpace_fin hr β,
    MvPolynomial.eval_simplicialRefLagrange_refSimplexNode]

/-- Exact Lagrange expansion of any `p ∈ totalDegreePolySubmodule d r` on a simplex `S`. -/
theorem eq_sum_simplexLagrangeFun {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {r : ℕ} (hr : 1 ≤ r)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ totalDegreePolySubmodule d r)
    (x : EuclideanSpace ℝ (Fin d)) :
    p x = ∑ α : MvPolynomial.PrincipalLattice d r,
      p (S.principalNode α) * simplexLagrangeFun S hr α x := by
  have hp' : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) r := by
    rwa [← totalDegreePolySubmodule_eq_polyFunSubmodule]
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    ∑ α : MvPolynomial.PrincipalLattice d r,
      p (S.principalNode α) * simplexLagrangeFun S hr α y
  have hq : q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) r := by
    rw [← totalDegreePolySubmodule_eq_polyFunSubmodule]
    have hqeq : q = ∑ α : MvPolynomial.PrincipalLattice d r,
        (p (S.principalNode α)) • simplexLagrangeFun S hr α := by
      ext y; simp [q, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hqeq]
    exact Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ (p (S.principalNode α))
      (simplexLagrangeFun_mem_totalDegreePolySubmodule S hr α)
  refine congrFun
    ((S.isUnisolvent_polyFunSubmodule_euclidean_principalNode r).eq_of_forall_apply_eq
      hp' hq fun β ↦ ?_) x
  change p (S.principalNode β) = q (S.principalNode β)
  simp only [q, simplexLagrangeFun_principalNode, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Partition of unity `∑ α, simplexLagrangeFun S hr α x = 1`. -/
theorem sum_simplexLagrangeFun_eq_one {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {r : ℕ} (hr : 1 ≤ r)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑ α : MvPolynomial.PrincipalLattice d r, simplexLagrangeFun S hr α x = 1 := by
  have h1 : (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) ∈ totalDegreePolySubmodule d r := by
    have : (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) = monomialFun 0 := by
      ext y; simp [monomialFun_def]
    rw [this]; exact monomialFun_mem_totalDegreePolySubmodule (by simp)
  simpa using (eq_sum_simplexLagrangeFun S hr h1 x).symm

private def reindexPrincipalLattice {d r : ℕ} (σ : Equiv.Perm (Fin (d + 1)))
    (α : MvPolynomial.PrincipalLattice d r) : MvPolynomial.PrincipalLattice d r :=
  ⟨fun j ↦ principalBaryTuple α (σ (Fin.castSucc j)), by
    have hperm : ∑ i : Fin (d + 1), principalBaryTuple α (σ i) = r := by
      rw [Equiv.sum_comp σ (principalBaryTuple α), sum_principalBaryTuple α]
    rw [Fin.sum_univ_castSucc] at hperm; exact Nat.le.intro hperm⟩

private lemma principalBaryTuple_reindex {d r : ℕ} (σ : Equiv.Perm (Fin (d + 1)))
    (α : MvPolynomial.PrincipalLattice d r) (i : Fin (d + 1)) :
    principalBaryTuple (reindexPrincipalLattice σ α) i = principalBaryTuple α (σ i) := by
  refine Fin.lastCases ?_ (fun j ↦ by simp [reindexPrincipalLattice]) i
  have h1 := sum_principalBaryTuple (reindexPrincipalLattice σ α)
  have h2 : ∑ k : Fin (d + 1), principalBaryTuple α (σ k) = r := by
    rw [Equiv.sum_comp σ (principalBaryTuple α), sum_principalBaryTuple α]
  rw [Fin.sum_univ_castSucc] at h1 h2
  have h3 : ∑ j : Fin d, principalBaryTuple (reindexPrincipalLattice σ α) (Fin.castSucc j) =
      ∑ j : Fin d, principalBaryTuple α (σ (Fin.castSucc j)) :=
    Finset.sum_congr rfl fun j _ ↦ by simp [reindexPrincipalLattice]
  omega

private def reindexPrincipalLatticeEquiv {d r : ℕ} (σ : Equiv.Perm (Fin (d + 1))) :
    MvPolynomial.PrincipalLattice d r ≃ MvPolynomial.PrincipalLattice d r where
  toFun := reindexPrincipalLattice σ
  invFun := reindexPrincipalLattice σ.symm
  left_inv α := Subtype.ext (funext fun j ↦ by
    change principalBaryTuple (reindexPrincipalLattice σ α) (σ.symm (Fin.castSucc j)) = α.val j
    rw [principalBaryTuple_reindex, σ.apply_symm_apply, principalBaryTuple_castSucc])
  right_inv α := Subtype.ext (funext fun j ↦ by
    change principalBaryTuple (reindexPrincipalLattice σ.symm α) (σ (Fin.castSucc j)) = α.val j
    rw [principalBaryTuple_reindex, σ.symm_apply_apply, principalBaryTuple_castSucc])

/-- **Inter-element trace compatibility**: on any two conforming simplices `S₁, S₂` meeting along
the convex hull of their shared vertices, local Lagrange expansions of any nodal assignment `g`
agree pointwise on `S₁.closedInterior ∩ S₂.closedInterior`. -/
theorem sum_simplexLagrangeFun_eq_of_mem_inter {d : ℕ}
    {S₁ S₂ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {r : ℕ} (hr : 1 ≤ r)
    (hconf : S₁.closedInterior ∩ S₂.closedInterior ⊆
      convexHull ℝ (Set.range S₁.points ∩ Set.range S₂.points))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ S₁.closedInterior ∩ S₂.closedInterior) :
    ∑ α : MvPolynomial.PrincipalLattice d r,
        g (S₁.principalNode α) * simplexLagrangeFun S₁ hr α x =
      ∑ α : MvPolynomial.PrincipalLattice d r,
        g (S₂.principalNode α) * simplexLagrangeFun S₂ hr α x := by
  classical
  let V : Finset (EuclideanSpace ℝ (Fin d)) :=
    (Finset.univ.image S₁.points) ∩ (Finset.univ.image S₂.points)
  have hx_hull : x ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d))) := by
    have hV : (V : Set (EuclideanSpace ℝ (Fin d))) = Set.range S₁.points ∩ Set.range S₂.points := by
      ext z; simp [V]
    rw [hV]; exact hconf hx
  rw [Finset.convexHull_eq] at hx_hull
  obtain ⟨w, _, hw_sum, hw_comb⟩ := hx_hull
  have hSV1 : ∀ z ∈ V, z ∈ Set.range S₁.points := fun z hz ↦ by
    simpa using (Finset.mem_inter.mp hz).1
  have hSV2 : ∀ z ∈ V, z ∈ Set.range S₂.points := fun z hz ↦ by
    simpa using (Finset.mem_inter.mp hz).2
  have hcoord : ∀ (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d),
      (∀ z ∈ V, z ∈ Set.range S.points) → ∀ i : Fin (d + 1),
        simplexBaryCoord S i x = if S.points i ∈ V then w (S.points i) else 0 := by
    intro S hSV i
    let u : Fin (d + 1) → ℝ := fun j ↦ if S.points j ∈ V then w (S.points j) else 0
    let F : Finset (Fin (d + 1)) := Finset.univ.filter fun j ↦ S.points j ∈ V
    have hF_img : F.image S.points = V := by
      ext z; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, F]
      exact ⟨fun ⟨j, hj, hje⟩ ↦ hje ▸ hj, fun hz ↦ let ⟨j, hj⟩ := hSV z hz; ⟨j, hj ▸ hz, hj⟩⟩
    have hu_sum : ∑ j : Fin (d + 1), u j = 1 := by
      calc ∑ j : Fin (d + 1), u j
        _ = ∑ j ∈ F, w (S.points j) := by rw [← Finset.sum_filter]
        _ = ∑ z ∈ F.image S.points, w z :=
            (Finset.sum_image fun a _ b _ h ↦ S.independent.injective h).symm
        _ = 1 := by rw [hF_img, hw_sum]
    have hu_comb : Finset.univ.affineCombination ℝ S.points u = x := by
      rw [Finset.univ.affineCombination_eq_linear_combination S.points u hu_sum]
      have hcm : V.centerMass w id = ∑ z ∈ V, w z • z := by simp [Finset.centerMass, hw_sum]
      rw [← hw_comb, hcm, ← hF_img, Finset.sum_image fun a _ b _ h ↦ S.independent.injective h,
        Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : S.points j ∈ V <;> simp [u, hj]
    rw [← hu_comb, simplexBaryCoord_affineCombination S hu_sum i]
  let F₁ : Finset (Fin (d + 1)) := Finset.univ.filter fun i ↦ S₁.points i ∈ V
  let F₂ : Finset (Fin (d + 1)) := Finset.univ.filter fun i ↦ S₂.points i ∈ V
  have hF_card : ∀ (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d),
      (∀ z ∈ V, z ∈ Set.range S.points) → (Finset.univ.filter fun i ↦ S.points i ∈ V).card =
        V.card := fun S hSV ↦ by
    rw [← Finset.card_image_of_injective _ S.independent.injective]
    congr 1; ext z; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj, hje⟩ ↦ hje ▸ hj, fun hz ↦ let ⟨j, hj⟩ := hSV z hz; ⟨j, hj ▸ hz, hj⟩⟩
  have hcard_F : F₁.card = F₂.card := (hF_card S₁ hSV1).trans (hF_card S₂ hSV2).symm
  let toF2 : {i // i ∈ F₁} → {j // j ∈ F₂} := fun ⟨i, hi⟩ ↦
    have hm : S₁.points i ∈ Set.range S₂.points := hSV2 _ (Finset.mem_filter.mp hi).2
    ⟨hm.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hm.choose_spec.symm ▸ (Finset.mem_filter.mp hi).2⟩⟩
  let toF1 : {j // j ∈ F₂} → {i // i ∈ F₁} := fun ⟨j, hj⟩ ↦
    have hm : S₂.points j ∈ Set.range S₁.points := hSV1 _ (Finset.mem_filter.mp hj).2
    ⟨hm.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hm.choose_spec.symm ▸ (Finset.mem_filter.mp hj).2⟩⟩
  have htoF2 : ∀ p : {i // i ∈ F₁}, S₂.points (toF2 p).val = S₁.points p.val :=
    fun ⟨i, hi⟩ ↦ (hSV2 _ (Finset.mem_filter.mp hi).2).choose_spec
  have htoF1 : ∀ q : {j // j ∈ F₂}, S₁.points (toF1 q).val = S₂.points q.val :=
    fun ⟨j, hj⟩ ↦ (hSV1 _ (Finset.mem_filter.mp hj).2).choose_spec
  let hFe : {i // i ∈ F₁} ≃ {j // j ∈ F₂} :=
    { toFun := toF2, invFun := toF1
      left_inv := fun p ↦ Subtype.ext <| S₁.independent.injective <| (htoF1 _).trans (htoF2 p)
      right_inv := fun q ↦ Subtype.ext <| S₂.independent.injective <| (htoF2 _).trans (htoF1 q) }
  let hce : {i // i ∉ F₁} ≃ {j // j ∉ F₂} := Fintype.equivOfCardEq
    (by simp only [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hcard_F])
  let σ : Equiv.Perm (Fin (d + 1)) := (Equiv.sumCompl (· ∈ F₁)).symm.trans
    ((Equiv.sumCongr hFe hce).trans (Equiv.sumCompl (· ∈ F₂)))
  have hσ_mem : ∀ i, σ i ∈ F₂ ↔ i ∈ F₁ := fun i ↦ by
    by_cases hi : i ∈ F₁
    · simp only [σ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hi,
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl, hi, iff_true]
      exact (hFe ⟨i, hi⟩).property
    · simp only [σ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hi,
        Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr, hi, iff_false]
      exact (hce ⟨i, hi⟩).property
  have hσ_pts : ∀ i ∈ F₁, S₂.points (σ i) = S₁.points i := fun i hi ↦ by
    simp only [σ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hi,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]; exact htoF2 ⟨i, hi⟩
  have hσ_bary : ∀ i, simplexBaryCoord S₂ (σ i) x = simplexBaryCoord S₁ i x := fun i ↦ by
    rw [hcoord S₂ hSV2 (σ i), hcoord S₁ hSV1 i]
    by_cases hi : i ∈ F₁
    · have hV1 : S₁.points i ∈ V := (Finset.mem_filter.mp hi).2
      simp only [hV1, ↓reduceIte, hσ_pts i hi]
    · have hV1 : S₁.points i ∉ V := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hV2 : S₂.points (σ i) ∉ V := fun h ↦
        hi ((hσ_mem i).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      simp only [hV1, hV2, ↓reduceIte]
  symm; rw [← Equiv.sum_comp (reindexPrincipalLatticeEquiv σ.symm)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hval_eq : simplexLagrangeFun S₂ hr (reindexPrincipalLatticeEquiv σ.symm α) x =
      simplexLagrangeFun S₁ hr α x := by
    simp only [simplexLagrangeFun_apply, reindexPrincipalLatticeEquiv, Equiv.coe_fn_mk]
    rw [← Equiv.prod_comp σ]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [principalBaryTuple_reindex, σ.symm_apply_apply, hσ_bary]
  rw [hval_eq]
  by_cases hzero : simplexLagrangeFun S₁ hr α x = 0
  · rw [hzero, mul_zero, mul_zero]
  · congr 1; congr 1
    have hsupp : ∀ i, i ∉ F₁ → principalBaryTuple α i = 0 := fun i hi ↦ by
      by_contra hpos
      have hV1 : S₁.points i ∉ V := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hb0 : simplexBaryCoord S₁ i x = 0 := by rw [hcoord S₁ hSV1 i]; simp [hV1]
      exact hzero <| by
        rw [simplexLagrangeFun_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ i) <|
          Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.pos_of_ne_zero hpos)) (by simp [hb0])
    have hpw : ∀ (β : MvPolynomial.PrincipalLattice d r) (k : Fin (d + 1)),
        Affine.Simplex.principalWeights d r β k = (principalBaryTuple β k : ℝ) / (r : ℝ) := by
      intro β k
      refine Fin.lastCases (by rw [Affine.Simplex.principalWeights_last_of_pos hr,
        principalBaryTuple_last]) (fun j ↦ by
        rw [Affine.Simplex.principalWeights_castSucc_of_pos hr, principalBaryTuple_castSucc]) k
    rw [Affine.Simplex.principalNode_eq_sum_smul, Affine.Simplex.principalNode_eq_sum_smul,
      ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hw_eq : Affine.Simplex.principalWeights d r (reindexPrincipalLatticeEquiv σ.symm α) (σ i) =
        Affine.Simplex.principalWeights d r α i := by
      rw [hpw, hpw]
      change (principalBaryTuple (reindexPrincipalLattice σ.symm α) (σ i) : ℝ) / (r : ℝ) = _
      rw [principalBaryTuple_reindex, σ.symm_apply_apply]
    rw [hw_eq]
    by_cases hi : i ∈ F₁
    · rw [hσ_pts i hi]
    · rw [hpw α i, hsupp i hi]; simp

end SimplicialLocal

/-! ### 2. Global Conforming Simplicial Space, Nodal Basis, and $L^2(\Omega)$ Projection -/

section GlobalSimplicialSpace

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Global $C^0(\overline{\Omega})$ conforming degree-`r` simplicial Lagrange finite element
submodule of `C(closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ℝ)`. -/
def SimplicialTriangulation.lagrangeSubmodule (T : SimplicialTriangulation d Ω) (r : ℕ) :
    Submodule ℝ C(closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ℝ) where
  carrier := {v | ∀ S ∈ T.cells, ∃ p ∈ totalDegreePolySubmodule d r,
    ∀ x : closure (Ω : Set (EuclideanSpace ℝ (Fin d))), x.val ∈ S.closedInterior → v x = p x.val}
  zero_mem' := fun _ _ ↦ ⟨0, Submodule.zero_mem _, fun _ _ ↦ rfl⟩
  add_mem' := fun {u v} hu hv S hS ↦ by
    obtain ⟨pu, hpu, hueq⟩ := hu S hS; obtain ⟨pv, hpv, hveq⟩ := hv S hS
    exact ⟨pu + pv, Submodule.add_mem _ hpu hpv, fun x hx ↦ by simp [hueq x hx, hveq x hx]⟩
  smul_mem' := fun c {v} hv S hS ↦ by
    obtain ⟨p, hp, hveq⟩ := hv S hS
    exact ⟨c • p, Submodule.smul_mem _ c hp, fun x hx ↦ by simp [hveq x hx]⟩

@[simp, grind =]
theorem SimplicialTriangulation.mem_lagrangeSubmodule_iff (T : SimplicialTriangulation d Ω)
    {r : ℕ} {v : C(closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ℝ)} :
    v ∈ T.lagrangeSubmodule r ↔
      ∀ S ∈ T.cells, ∃ p ∈ totalDegreePolySubmodule d r,
        ∀ x : closure (Ω : Set (EuclideanSpace ℝ (Fin d))),
          x.val ∈ S.closedInterior → v x = p x.val := by rfl

/-- Finite set of all global degree-`r` Lagrange nodes across all cells of `T`. -/
def SimplicialTriangulation.lagrangeNodeFinset (T : SimplicialTriangulation d Ω) (r : ℕ) :
    Finset (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact T.cells.biUnion fun S ↦ Finset.univ.image (S.principalNode (k := r))

/-- Membership characterization for `T.lagrangeNodeFinset r`. -/
theorem SimplicialTriangulation.mem_lagrangeNodeFinset_iff (T : SimplicialTriangulation d Ω)
    {r : ℕ} {z : EuclideanSpace ℝ (Fin d)} :
    z ∈ T.lagrangeNodeFinset r ↔
      ∃ S ∈ T.cells, ∃ α : MvPolynomial.PrincipalLattice d r, S.principalNode α = z := by
  classical
  simp [SimplicialTriangulation.lagrangeNodeFinset]

/-- Every node in `T.lagrangeNodeFinset r` lies in `closure Ω`. -/
theorem SimplicialTriangulation.lagrangeNode_mem_closure (T : SimplicialTriangulation d Ω)
    {r : ℕ} {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ T.lagrangeNodeFinset r) :
    z ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨S, hS, α, rfl⟩ := (T.mem_lagrangeNodeFinset_iff).mp hz
  rw [T.cover]; exact Set.mem_biUnion hS (S.principalNode_mem_closedInterior α)

private lemma exists_cell_of_mem_closure (T : SimplicialTriangulation d Ω)
    (x : closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ S ∈ T.cells, x.val ∈ S.closedInterior := by
  have hx : x.val ∈ ⋃ S ∈ T.cells, S.closedInterior := T.cover ▸ x.property
  obtain ⟨S, hS, hxS⟩ := mem_iUnion₂.mp hx; exact ⟨S, hS, hxS⟩

private lemma iUnion_cells_closure_eq_univ (T : SimplicialTriangulation d Ω) :
    (⋃ S : {S // S ∈ T.cells},
      {x : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) | x.val ∈ S.val.closedInterior}) =
          univ := by
  ext x; simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
  obtain ⟨S, hS, hxS⟩ := exists_cell_of_mem_closure T x; exact ⟨⟨S, hS⟩, hxS⟩

/-- Global conforming nodal interpolant `I_h g ∈ C(closure Ω, ℝ)` gluing local Lagrange expansions
across all cells of `T`. -/
def SimplicialTriangulation.lagrangeNodalInterp (T : SimplicialTriangulation d Ω)
    {r : ℕ} (hr : 1 ≤ r) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    C(closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ℝ) :=
  let cov : {S // S ∈ T.cells} → Set (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun S ↦ {x | x.val ∈ S.val.closedInterior}
  let loc : ∀ S : {S // S ∈ T.cells}, cov S → ℝ := fun S x ↦
    ∑ α : MvPolynomial.PrincipalLattice d r,
      g (S.val.principalNode α) * simplexLagrangeFun S.val hr α x.val.val
  have hagree : ∀ (S₁ S₂ : {S // S ∈ T.cells})
      (x : closure (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (h₁ : x ∈ cov S₁) (h₂ : x ∈ cov S₂), loc S₁ ⟨x, h₁⟩ = loc S₂ ⟨x, h₂⟩ :=
    fun S₁ S₂ _ h₁ h₂ ↦
      sum_simplexLagrangeFun_eq_of_mem_inter hr (T.conforming S₁.property S₂.property) g ⟨h₁, h₂⟩
  have hcov := iUnion_cells_closure_eq_univ T
  { toFun := Set.liftCover cov loc hagree hcov
    continuous_toFun := by
      refine (locallyFinite_of_finite cov).continuous hcov
        (fun S ↦ (isClosed_closedInterior_euclidean S.val).preimage continuous_subtypeVal)
        fun S ↦ ?_
      have hcont : Continuous fun x : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ↦
          ∑ α : MvPolynomial.PrincipalLattice d r,
            g (S.val.principalNode α) * simplexLagrangeFun S.val hr α x.val :=
        continuous_finsetSum _ fun α _ ↦ continuous_const.mul <|
          (contDiff_of_mem_totalDegreePolySubmodule
            (simplexLagrangeFun_mem_totalDegreePolySubmodule S.val hr α)).continuous.comp
            continuous_subtypeVal
      exact hcont.continuousOn.congr fun x hx ↦ Set.liftCover_of_mem (S := cov) hx }

/-- Elementwise restriction formula for `T.lagrangeNodalInterp`. -/
theorem SimplicialTriangulation.lagrangeNodalInterp_apply_of_mem (T : SimplicialTriangulation d Ω)
    {r : ℕ} (hr : 1 ≤ r) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    {S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hS : S ∈ T.cells)
    {x : closure (Ω : Set (EuclideanSpace ℝ (Fin d)))} (hx : x.val ∈ S.closedInterior) :
    T.lagrangeNodalInterp hr g x =
      ∑ α : MvPolynomial.PrincipalLattice d r,
        g (S.principalNode α) * simplexLagrangeFun S hr α x.val := by
  dsimp only [SimplicialTriangulation.lagrangeNodalInterp, ContinuousMap.coe_mk]
  exact Set.liftCover_of_mem (i := (⟨S, hS⟩ : {S // S ∈ T.cells})) hx

/-- `T.lagrangeNodalInterp hr g` belongs to `T.lagrangeSubmodule r`. -/
theorem SimplicialTriangulation.lagrangeNodalInterp_mem (T : SimplicialTriangulation d Ω)
    {r : ℕ} (hr : 1 ≤ r) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    T.lagrangeNodalInterp hr g ∈ T.lagrangeSubmodule r := by
  intro S hS
  refine ⟨fun y ↦ ∑ α : MvPolynomial.PrincipalLattice d r,
      g (S.principalNode α) * simplexLagrangeFun S hr α y, ?_,
    fun _ hx ↦ T.lagrangeNodalInterp_apply_of_mem hr g hS hx⟩
  have hfn : (fun y ↦ ∑ α : MvPolynomial.PrincipalLattice d r,
      g (S.principalNode α) * simplexLagrangeFun S hr α y) =
      ∑ α : MvPolynomial.PrincipalLattice d r,
        (g (S.principalNode α)) • simplexLagrangeFun S hr α := by
    ext y; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfn]
  exact Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ (g (S.principalNode α))
    (simplexLagrangeFun_mem_totalDegreePolySubmodule S hr α)

/-- `T.lagrangeNodalInterp hr g` interpolates `g` at every global Lagrange node. -/
@[simp]
theorem SimplicialTriangulation.lagrangeNodalInterp_node (T : SimplicialTriangulation d Ω)
    {r : ℕ} (hr : 1 ≤ r) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ T.lagrangeNodeFinset r) :
    T.lagrangeNodalInterp hr g ⟨z, T.lagrangeNode_mem_closure hz⟩ = g z := by
  obtain ⟨S, hS, β, rfl⟩ := (T.mem_lagrangeNodeFinset_iff).mp hz
  rw [T.lagrangeNodalInterp_apply_of_mem hr g hS (S.principalNode_mem_closedInterior β)]
  simp only [simplexLagrangeFun_principalNode, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Global polynomial reproduction: `T.lagrangeNodalInterp hr p` reproduces any
`p ∈ totalDegreePolySubmodule d r` pointwise on `closure Ω`. -/
theorem SimplicialTriangulation.lagrangeNodalInterp_eq_of_mem_poly
    (T : SimplicialTriangulation d Ω) {r : ℕ} (hr : 1 ≤ r)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ totalDegreePolySubmodule d r)
    (x : closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    T.lagrangeNodalInterp hr p x = p x.val := by
  obtain ⟨S, hS, hxS⟩ := exists_cell_of_mem_closure T x
  rw [T.lagrangeNodalInterp_apply_of_mem hr p hS hxS]
  exact (eq_sum_simplexLagrangeFun S hr hp x.val).symm

/-- Global cardinal nodal basis function `φ_z ∈ C(closure Ω, ℝ)` for `z ∈ lagrangeNodeFinset`. -/
def SimplicialTriangulation.lagrangeNodalBasis (T : SimplicialTriangulation d Ω)
    {r : ℕ} (hr : 1 ≤ r) (z : {z // z ∈ T.lagrangeNodeFinset r}) :
    C(closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ℝ) :=
  T.lagrangeNodalInterp hr fun y ↦ by classical exact if y = z.val then 1 else 0

/-- Membership of `T.lagrangeNodalBasis hr z` in `T.lagrangeSubmodule r`. -/
theorem SimplicialTriangulation.lagrangeNodalBasis_mem (T : SimplicialTriangulation d Ω)
    {r : ℕ} (hr : 1 ≤ r) (z : {z // z ∈ T.lagrangeNodeFinset r}) :
    T.lagrangeNodalBasis hr z ∈ T.lagrangeSubmodule r := T.lagrangeNodalInterp_mem hr _

/-- Kronecker delta `φ_{z₁}(z₂) = δ_{z₁, z₂}` for the global simplicial nodal basis. -/
theorem SimplicialTriangulation.lagrangeNodalBasis_node (T : SimplicialTriangulation d Ω)
    {r : ℕ} (hr : 1 ≤ r) (z₁ z₂ : {z // z ∈ T.lagrangeNodeFinset r}) :
    T.lagrangeNodalBasis hr z₁ ⟨z₂.val, T.lagrangeNode_mem_closure z₂.property⟩ =
      if z₁ = z₂ then 1 else 0 := by
  classical
  rw [SimplicialTriangulation.lagrangeNodalBasis, T.lagrangeNodalInterp_node hr _ z₂.property]
  by_cases h : z₁ = z₂
  · subst h; simp
  · have hne : z₂.val ≠ z₁.val := fun heq ↦ h (Subtype.ext heq.symm)
    simp [h, hne]

/-- Compact element-patch support: `φ_z` vanishes on cells not containing `z`. -/
theorem SimplicialTriangulation.lagrangeNodalBasis_eq_zero_of_notMem_cell
    (T : SimplicialTriangulation d Ω) {r : ℕ} (hr : 1 ≤ r)
    (z : {z // z ∈ T.lagrangeNodeFinset r})
    {S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hS : S ∈ T.cells)
    (hz : ∀ α : MvPolynomial.PrincipalLattice d r, S.principalNode α ≠ z.val)
    {x : closure (Ω : Set (EuclideanSpace ℝ (Fin d)))} (hx : x.val ∈ S.closedInterior) :
    T.lagrangeNodalBasis hr z x = 0 := by
  classical
  rw [SimplicialTriangulation.lagrangeNodalBasis, T.lagrangeNodalInterp_apply_of_mem hr _ hS hx]
  exact Finset.sum_eq_zero fun α _ ↦ by simp [hz α]

/-- Every `v ∈ T.lagrangeSubmodule r` equals its global nodal expansion. -/
theorem SimplicialTriangulation.eq_sum_lagrangeNodalBasis (T : SimplicialTriangulation d Ω)
    {r : ℕ} (hr : 1 ≤ r) {v : C(closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ℝ)}
    (hv : v ∈ T.lagrangeSubmodule r) :
    v = ∑ z : {z // z ∈ T.lagrangeNodeFinset r},
      v ⟨z.val, T.lagrangeNode_mem_closure z.property⟩ • T.lagrangeNodalBasis hr z := by
  classical
  ext x
  obtain ⟨S, hS, hxS⟩ := exists_cell_of_mem_closure T x
  obtain ⟨p, hp, hvp⟩ := hv S hS
  rw [hvp x hxS, eq_sum_simplexLagrangeFun S hr hp x.val]
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, SimplicialTriangulation.lagrangeNodalBasis,
    T.lagrangeNodalInterp_apply_of_mem hr _ hS hxS]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hmem : S.principalNode α ∈ T.lagrangeNodeFinset r :=
    (T.mem_lagrangeNodeFinset_iff).mpr ⟨S, hS, α, rfl⟩
  rw [Finset.sum_eq_single (⟨S.principalNode α, hmem⟩ : {z // z ∈ T.lagrangeNodeFinset r})]
  · simp only [↓reduceIte, one_mul]
    rw [hvp ⟨S.principalNode α, T.lagrangeNode_mem_closure hmem⟩
      (S.principalNode_mem_closedInterior α)]
  · intro z _ hz
    have hne : S.principalNode α ≠ z.val := fun h ↦ hz (Subtype.ext h.symm)
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Linear independence of the global simplicial nodal basis. -/
theorem SimplicialTriangulation.linearIndependent_lagrangeNodalBasis
    (T : SimplicialTriangulation d Ω) {r : ℕ} (hr : 1 ≤ r) :
    LinearIndependent ℝ (T.lagrangeNodalBasis hr) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc z ↦ ?_
  have heval := DFunLike.congr_fun hc ⟨z.val, T.lagrangeNode_mem_closure z.property⟩
  simp only [FunLike.coe_sum, FunLike.coe_smul, zero_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, T.lagrangeNodalBasis_node hr] at heval
  simpa using heval

/-- Finite-dimensionality of `T.lagrangeSubmodule r`. -/
instance SimplicialTriangulation.instFiniteDimensionalLagrangeSubmodule
    (T : SimplicialTriangulation d Ω) (r : ℕ) : FiniteDimensional ℝ (T.lagrangeSubmodule r) := by
  have hsub : T.lagrangeSubmodule r ≤ T.lagrangeSubmodule (max r 1) := fun v hv S hS ↦
    let ⟨p, hp, hvp⟩ := hv S hS; ⟨p, totalDegreePolySubmodule_mono (le_max_left r 1) hp, hvp⟩
  have hfd_max : FiniteDimensional ℝ (T.lagrangeSubmodule (max r 1)) := by
    have hr1 : 1 ≤ max r 1 := le_max_right r 1
    let φ : {z // z ∈ T.lagrangeNodeFinset (max r 1)} → T.lagrangeSubmodule (max r 1) :=
      fun z ↦ ⟨T.lagrangeNodalBasis hr1 z, T.lagrangeNodalBasis_mem hr1 z⟩
    refine Module.Finite.of_surjective (Fintype.linearCombination ℝ φ) fun ⟨v, hv⟩ ↦
      ⟨fun z ↦ v ⟨z.val, T.lagrangeNode_mem_closure z.property⟩, Subtype.ext ?_⟩
    simpa [Fintype.linearCombination_apply, φ] using (T.eq_sum_lagrangeNodalBasis hr1 hv).symm
  exact Module.Finite.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)

/-- Constant `1` belongs to `T.lagrangeSubmodule r` for every `r : ℕ`. -/
theorem SimplicialTriangulation.one_mem_lagrangeSubmodule (T : SimplicialTriangulation d Ω)
    (r : ℕ) : (1 : C(closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ℝ)) ∈
      T.lagrangeSubmodule r := fun _ _ ↦ by
  have h1 : (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) = monomialFun 0 := by
    ext y; simp [monomialFun_def]
  exact ⟨fun _ ↦ 1, h1 ▸ monomialFun_mem_totalDegreePolySubmodule (by simp), fun _ _ ↦ rfl⟩

/-- The hypervolume monomial `x ↦ ∏ i : Fin d, x i` belongs to `T.lagrangeSubmodule r` for
`d ≤ r`. -/
theorem SimplicialTriangulation.prodCoord_mem_lagrangeSubmodule (T : SimplicialTriangulation d Ω)
    {r : ℕ} (hdr : d ≤ r) :
    (⟨fun x ↦ ∏ i : Fin d, x.val i, continuous_finsetProd _ fun i _ ↦
        (EuclideanSpace.proj i).continuous.comp continuous_subtypeVal⟩ :
      C(closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ℝ)) ∈ T.lagrangeSubmodule r := fun _ _ ↦
  ⟨monomialFun (fun _ : Fin d ↦ 1),
    monomialFun_mem_totalDegreePolySubmodule (by simpa using hdr),
    fun x _ ↦ by simp [monomialFun_def]⟩

private lemma memLp_extend_closure (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (v : C(closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ℝ)) :
    MemLp (Function.extend Subtype.val v 0) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  let _ : CompactSpace (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isCompact_iff_compactSpace.mp hΩ.isCompact_closure
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa [Measure.restrict_apply_univ] using
      (measure_mono subset_closure).trans_lt hΩ.isCompact_closure.measure_lt_top⟩
  have hcontOn : ContinuousOn (Function.extend Subtype.val v 0)
      (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))).domRestrict
        (Function.extend Subtype.val v 0) = v := by
      ext x; exact Subtype.val_injective.extend_apply v 0 x
    rw [heq]; exact v.continuous
  refine MemLp.of_bound ((hcontOn.mono subset_closure).aestronglyMeasurable
    Ω.isOpen.measurableSet) ‖v‖ ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [Subtype.val_injective.extend_apply v 0 ⟨x, subset_closure hx⟩]
  exact ContinuousMap.norm_coe_le_norm v ⟨x, subset_closure hx⟩

private def continuousClosureToL2LM (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    C(closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ℝ) →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) where
  toFun v := (memLp_extend_closure Ω hΩ v).toLp (Function.extend Subtype.val v 0)
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(memLp_extend_closure Ω hΩ (u + v)).coeFn_toLp,
      (memLp_extend_closure Ω hΩ u).coeFn_toLp, (memLp_extend_closure Ω hΩ v).coeFn_toLp,
      Lp.coeFn_add ((memLp_extend_closure Ω hΩ u).toLp _)
        ((memLp_extend_closure Ω hΩ v).toLp _),
      ae_restrict_mem Ω.isOpen.measurableSet] with x h1 h2 h3 h4 hx
    rw [h1, h4, Pi.add_apply, h2, h3,
      Subtype.val_injective.extend_apply (u + v) 0 ⟨x, subset_closure hx⟩,
      Subtype.val_injective.extend_apply u 0 ⟨x, subset_closure hx⟩,
      Subtype.val_injective.extend_apply v 0 ⟨x, subset_closure hx⟩]; rfl
  map_smul' c v := by
    apply Lp.ext
    filter_upwards [(memLp_extend_closure Ω hΩ (c • v)).coeFn_toLp,
      (memLp_extend_closure Ω hΩ v).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_extend_closure Ω hΩ v).toLp _),
      ae_restrict_mem Ω.isOpen.measurableSet] with x h1 h2 h3 hx
    rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2,
      Subtype.val_injective.extend_apply (c • v) 0 ⟨x, subset_closure hx⟩,
      Subtype.val_injective.extend_apply v 0 ⟨x, subset_closure hx⟩]; rfl

/-- Canonical continuous linear embedding `C(closure Ω, ℝ) →L[ℝ] L²(Ω)` for bounded open `Ω`. -/
def continuousClosureToL2 (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    C(closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ℝ) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  let _ : CompactSpace (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isCompact_iff_compactSpace.mp hΩ.isCompact_closure
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa [Measure.restrict_apply_univ] using
      (measure_mono subset_closure).trans_lt hΩ.isCompact_closure.measure_lt_top⟩
  (continuousClosureToL2LM Ω hΩ).mkContinuous
    ((measureUnivNNReal (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) : ℝ) ^ (2 : ℝ)⁻¹)
    fun v ↦ by
      have hbd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ‖(continuousClosureToL2LM Ω hΩ v : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ≤ ‖v‖ := by
        filter_upwards [(memLp_extend_closure Ω hΩ v).coeFn_toLp,
          ae_restrict_mem Ω.isOpen.measurableSet] with x h1 hx
        change ‖((memLp_extend_closure Ω hΩ v).toLp _ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ≤ ‖v‖
        rw [h1, Subtype.val_injective.extend_apply v 0 ⟨x, subset_closure hx⟩]
        exact ContinuousMap.norm_coe_le_norm v ⟨x, subset_closure hx⟩
      simpa [ENNReal.toReal_ofNat] using Lp.norm_le_of_ae_bound (norm_nonneg v) hbd

/-- Almost-everywhere evaluation identity for `continuousClosureToL2 Ω hΩ v`. -/
theorem continuousClosureToL2_ae_eq (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (v : C(closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ℝ)) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (continuousClosureToL2 Ω hΩ v : EuclideanSpace ℝ (Fin d) → ℝ) x =
        Function.extend Subtype.val v 0 x :=
  (memLp_extend_closure Ω hΩ v).coeFn_toLp

/-- Almost-everywhere evaluation of `continuousClosureToL2 Ω hΩ v` on `Ω` equals `v ⟨x, ...⟩`. -/
theorem continuousClosureToL2_ae_eq_mem (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (v : C(closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ℝ)) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∃ hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (continuousClosureToL2 Ω hΩ v : EuclideanSpace ℝ (Fin d) → ℝ) x = v ⟨x, hx⟩ := by
  filter_upwards [continuousClosureToL2_ae_eq Ω hΩ v,
    ae_restrict_mem Ω.isOpen.measurableSet] with x hx1 hx2
  exact ⟨subset_closure hx2,
    hx1.trans (Subtype.val_injective.extend_apply v 0 ⟨x, subset_closure hx2⟩)⟩

/-- Injectivity of `continuousClosureToL2 Ω hΩ` on every bounded open set `Ω`. -/
theorem continuousClosureToL2_injective (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    Function.Injective (continuousClosureToL2 Ω hΩ) := by
  intro u v huv
  have hae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      Function.extend Subtype.val u 0 x = Function.extend Subtype.val v 0 x := by
    filter_upwards [continuousClosureToL2_ae_eq Ω hΩ u, continuousClosureToL2_ae_eq Ω hΩ v]
      with x hu hv
    rw [← hu, huv, hv]
  have heq_open : ∀ (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ (Ω : Set _)),
      u ⟨x, subset_closure hx⟩ = v ⟨x, subset_closure hx⟩ := by
    intro x hx; by_contra hne
    obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp
      (isOpen_ne.preimage (u.continuous.sub v.continuous))
    let U : Set (EuclideanSpace ℝ (Fin d)) := (Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ W
    have hU_open : IsOpen U := Ω.isOpen.inter hW_open
    have hxU : x ∈ U :=
      ⟨hx, (Set.ext_iff.mp hW_eq ⟨x, subset_closure hx⟩).mpr (sub_ne_zero.mpr hne)⟩
    have hU_sub_null : U ⊆ {y | Function.extend Subtype.val u 0 y ≠
        Function.extend Subtype.val v 0 y} := by
      rintro y ⟨hyΩ, hyW⟩
      have hyne : u ⟨y, subset_closure hyΩ⟩ ≠ v ⟨y, subset_closure hyΩ⟩ :=
        sub_ne_zero.mp ((Set.ext_iff.mp hW_eq ⟨y, subset_closure hyΩ⟩).mp hyW)
      change Function.extend Subtype.val u 0 y ≠ Function.extend Subtype.val v 0 y
      rw [Subtype.val_injective.extend_apply u 0 ⟨y, subset_closure hyΩ⟩,
        Subtype.val_injective.extend_apply v 0 ⟨y, subset_closure hyΩ⟩]
      exact hyne
    have hnull := measure_mono_null hU_sub_null (ae_iff.mp hae)
    rw [Measure.restrict_apply hU_open.measurableSet, Set.inter_eq_left.mpr inter_subset_left]
      at hnull
    exact (hU_open.measure_pos volume ⟨x, hxU⟩).ne' hnull
  have hdense : Dense (Subtype.val ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin d))) :
      Set (closure (Ω : Set (EuclideanSpace ℝ (Fin d))))) := by
    rw [dense_iff_closure_eq]; ext ⟨y, hy⟩
    simp only [mem_univ, iff_true, mem_closure_iff]
    intro o ho hyo
    obtain ⟨W, hW_open, rfl⟩ := isOpen_induced_iff.mp ho
    obtain ⟨z, hzW, hzΩ⟩ := mem_closure_iff.mp hy W hW_open hyo
    exact ⟨⟨z, subset_closure hzΩ⟩, hzW, hzΩ⟩
  exact DFunLike.coe_injective <| Continuous.ext_on hdense u.continuous v.continuous
    fun ⟨y, _⟩ hyΩ ↦ heq_open y hyΩ

/-- Image of `T.lagrangeSubmodule r` inside `L²(Ω)` via `continuousClosureToL2 Ω hΩ`. -/
def SimplicialTriangulation.lagrangeL2Submodule (T : SimplicialTriangulation d Ω)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (r : ℕ) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
  (T.lagrangeSubmodule r).map (continuousClosureToL2 Ω hΩ).toLinearMap

theorem SimplicialTriangulation.lagrangeL2Submodule_def (T : SimplicialTriangulation d Ω)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (r : ℕ) :
    T.lagrangeL2Submodule hΩ r =
      (T.lagrangeSubmodule r).map (continuousClosureToL2 Ω hΩ).toLinearMap := by rfl

@[simp, grind =]
theorem SimplicialTriangulation.mem_lagrangeL2Submodule_iff (T : SimplicialTriangulation d Ω)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {r : ℕ}
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} :
    f ∈ T.lagrangeL2Submodule hΩ r ↔
      ∃ v ∈ T.lagrangeSubmodule r, continuousClosureToL2 Ω hΩ v = f := by rfl

instance SimplicialTriangulation.instFiniteDimensionalLagrangeL2Submodule
    (T : SimplicialTriangulation d Ω)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (r : ℕ) :
    FiniteDimensional ℝ (T.lagrangeL2Submodule hΩ r) :=
  Module.Finite.map (T.lagrangeSubmodule r) (continuousClosureToL2 Ω hΩ).toLinearMap

instance SimplicialTriangulation.instCompleteSpaceLagrangeL2Submodule
    (T : SimplicialTriangulation d Ω)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (r : ℕ) :
    CompleteSpace (T.lagrangeL2Submodule hΩ r) :=
  FiniteDimensional.completeSpace ℝ (T.lagrangeL2Submodule hΩ r)

/-- Orthogonal $L^2(\Omega)$-projection onto `T.lagrangeL2Submodule hΩ r`. -/
def SimplicialTriangulation.lagrangeL2Proj (T : SimplicialTriangulation d Ω)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (r : ℕ) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (T.lagrangeL2Submodule hΩ r).starProjection

theorem SimplicialTriangulation.lagrangeL2Proj_def (T : SimplicialTriangulation d Ω)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (r : ℕ) :
    T.lagrangeL2Proj hΩ r = (T.lagrangeL2Submodule hΩ r).starProjection := by rfl

/-- Best $L^2$-approximation property of `T.lagrangeL2Proj hΩ r`. -/
theorem SimplicialTriangulation.norm_sub_lagrangeL2Proj_le (T : SimplicialTriangulation d Ω)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (r : ℕ)
    (u : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hw : w ∈ T.lagrangeL2Submodule hΩ r) :
    ‖u - T.lagrangeL2Proj hΩ r u‖ ≤ ‖u - w‖ := by
  rw [SimplicialTriangulation.lagrangeL2Proj_def,
    Submodule.starProjection_minimal (U := T.lagrangeL2Submodule hΩ r) u]
  exact ciInf_le ⟨0, by rintro _ ⟨v, rfl⟩; exact norm_nonneg _⟩
    (⟨w, hw⟩ : T.lagrangeL2Submodule hΩ r)

end GlobalSimplicialSpace

end FiniteElement

end

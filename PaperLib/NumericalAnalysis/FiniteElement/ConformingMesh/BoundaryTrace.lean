module

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.Basic
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Boundary Facet Partitions, Zero-Trace Submodules, and Discrete Boundary Curl Trace Bound

This module extends `ConformingMesh.Basic` with boundary facet partitions, conforming Dirichlet and
zero-mean finite element subspaces, gradient/pressure seminorms, and the unconditional discrete
boundary curl trace inequality on `(σ, Q)`-conforming simplicial meshes:

1. **Polynomial partial derivatives (`partialDerivPoly`)**: `fderiv ℝ p x (single l 1)` is a
   polynomial of degree `≤ k` for `p ∈ Module.polyFunSubmodule Euc[d] k`, giving the bundled
   linear map `partialDerivPoly`.
2. **Boundary facet partitions and conforming subspaces**: `IsBoundaryFacetPartition`,
   `isBoundaryFacetPartition_allDirichlet`, `zeroOnFacetsScalarSubmodule`,
   `zeroOnFacetsVecSubmodule` (coinciding with frontier vanishing at `boundaryMeshFacets Ω mesh`),
   and `zeroMeanScalarSubmodule`.
3. **Gradient seminorms and `W^{1,2}(Ω)` identifications**: `gradInner`, `gradNormSq`, `gradNorm`,
   `pressureGradInner`, `pressureGradNormSq`, `pressureGradNorm`, and exact `TauCeti.W1p`
   identifications.
4. **Boundary curl pairing and unconditional trace inequality**: `boundaryCurlForm`,
   `boundaryCurlForm_const_right`, `boundaryCurlForm_d3_eq_cross` (matching
   `(curl3D p_u x) ⬝ᵥ (ν ⨯₃ grad p_q x)` in 3D), and `abs_boundaryCurlForm_le` with exact
   constant `Q * discreteTraceConst d (max k_u k_p) σ ^ 2 * (simplexMeshDiam mesh)⁻¹`.

## Main declarations

* `FiniteElement.partialDerivPoly`, `FiniteElement.gradComp_mem_polyFunSubmodule`.
* `FiniteElement.IsBoundaryFacetPartition`, `FiniteElement.isBoundaryFacetPartition_allDirichlet`,
  `FiniteElement.zeroOnFacetsScalarSubmodule`, `FiniteElement.zeroOnFacetsVecSubmodule`,
  `FiniteElement.zeroMeanScalarSubmodule`.
* `FiniteElement.gradInner`, `FiniteElement.gradNormSq`, `FiniteElement.gradNorm`,
  `FiniteElement.pressureGradInner`, `FiniteElement.pressureGradNormSq`,
  `FiniteElement.pressureGradNorm`.
* `FiniteElement.boundaryCurlForm`, `FiniteElement.boundaryCurlForm_const_right`,
  `FiniteElement.boundaryCurlForm_d3_integrand_eq_cross`, `FiniteElement.abs_boundaryCurlForm_le`.

## References

* Douglas R. Q. Pacheco, *Consistent splitting SAV schemes for finite element approximations of
  incompressible flows*, arXiv:2503.20474 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace FiniteElement

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient Matrix RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

private lemma continuous_finsetSum {ι α M : Type*} [TopologicalSpace α] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Polynomial Partial Derivatives and Gradient Linearity -/

section PolyGrad

variable {d : ℕ}

theorem gradient_polyFun_add {k : ℕ} (p₁ p₂ : Module.polyFunSubmodule Euc[d] k) (x : Euc[d]) :
    gradient (((p₁ + p₂ : Module.polyFunSubmodule Euc[d] k) : Euc[d] → ℝ)) x =
      gradient (p₁ : Euc[d] → ℝ) x + gradient (p₂ : Euc[d] → ℝ) x := by
  have hd₁ := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule p₁.property).1 x
  have hd₂ := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule p₂.property).1 x
  apply ext_inner_right ℝ; intro v
  rw [inner_add_left, inner_gradient_left, inner_gradient_left, inner_gradient_left]
  change fderiv ℝ ((p₁ : Euc[d] → ℝ) + (p₂ : Euc[d] → ℝ)) x v = _
  rw [(hd₁.hasFDerivAt.add hd₂.hasFDerivAt).fderiv, add_apply]

theorem gradient_polyFun_smul {k : ℕ} (r : ℝ) (p : Module.polyFunSubmodule Euc[d] k)
    (x : Euc[d]) : gradient (((r • p : Module.polyFunSubmodule Euc[d] k) : Euc[d] → ℝ)) x =
      r • gradient (p : Euc[d] → ℝ) x := by
  have hd := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule p.property).1 x
  apply ext_inner_right ℝ; intro v
  rw [real_inner_smul_left, inner_gradient_left, inner_gradient_left]
  change fderiv ℝ (r • (p : Euc[d] → ℝ)) x v = _
  rw [(hd.hasFDerivAt.const_smul r).fderiv, smul_apply, smul_eq_mul]

private lemma differentiableAt_and_fderiv_single_mvPolynomial (r : MvPolynomial (Fin d) ℝ)
    (l : Fin d) (x : Euc[d]) :
    DifferentiableAt ℝ (fun y : Euc[d] ↦ MvPolynomial.eval y.ofLp r) x ∧
      fderiv ℝ (fun y : Euc[d] ↦ MvPolynomial.eval y.ofLp r) x (EuclideanSpace.single l 1) =
        MvPolynomial.eval x.ofLp (MvPolynomial.pderiv l r) := by
  induction r using MvPolynomial.induction_on with
  | C a =>
    refine ⟨by simp only [MvPolynomial.eval_C]; exact differentiableAt_const a, ?_⟩
    simp [fderiv_const_apply]
  | add p q hp hq =>
    have hsum : (fun y : Euc[d] ↦ MvPolynomial.eval y.ofLp (p + q)) =
        (fun y : Euc[d] ↦ MvPolynomial.eval y.ofLp p) +
          fun y : Euc[d] ↦ MvPolynomial.eval y.ofLp q := by
      ext y; simp
    rw [hsum]
    refine ⟨hp.1.add hq.1, ?_⟩
    rw [(hp.1.hasFDerivAt.add hq.1.hasFDerivAt).fderiv, add_apply, hp.2, hq.2,
      map_add, map_add]
  | mul_X p i hp =>
    let coordCLM : Euc[d] →L[ℝ] ℝ := EuclideanSpace.proj i
    have hc : DifferentiableAt ℝ coordCLM x := coordCLM.differentiableAt
    have hmul : (fun y : Euc[d] ↦ MvPolynomial.eval y.ofLp (p * MvPolynomial.X i)) =
        fun y : Euc[d] ↦ MvPolynomial.eval y.ofLp p * coordCLM y := by
      ext y; simp [coordCLM]
    rw [hmul]
    refine ⟨hp.1.mul hc, ?_⟩
    rw [(hp.1.hasFDerivAt.fun_mul hc.hasFDerivAt).fderiv, add_apply,
      smul_apply, smul_apply, coordCLM.fderiv, smul_eq_mul, smul_eq_mul]
    change MvPolynomial.eval x.ofLp p * (EuclideanSpace.single l (1 : ℝ)).ofLp i +
        coordCLM x *
          fderiv ℝ (fun y : Euc[d] ↦ MvPolynomial.eval y.ofLp p) x (EuclideanSpace.single l 1) =
      MvPolynomial.eval x.ofLp (MvPolynomial.pderiv l (p * MvPolynomial.X i))
    rw [hp.2, Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul,
      map_add, map_mul, map_mul]
    have hsingle : (EuclideanSpace.single l (1 : ℝ)).ofLp i = if i = l then (1 : ℝ) else 0 := by
      simp [PiLp.single_apply, eq_comm]
    have hx_eval : coordCLM x = MvPolynomial.eval x.ofLp (MvPolynomial.X i) := by
      simp [coordCLM]
    rw [hsingle, hx_eval]
    by_cases hil : i = l
    · subst hil; simp [Pi.single_eq_same]
    · simp [hil, Pi.single_eq_of_ne]

/-- Every directional partial derivative `(gradient p x).ofLp l` of a polynomial `p ∈ P_k(ℝ^d)` lies
in `P_k(ℝ^d)`. -/
theorem gradComp_mem_polyFunSubmodule {k : ℕ} (p : Module.polyFunSubmodule Euc[d] k) (l : Fin d) :
    (fun x : Euc[d] ↦ (gradient (p : Euc[d] → ℝ) x).ofLp l) ∈ Module.polyFunSubmodule Euc[d] k := by
  obtain ⟨r, hr, hpr⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp p.property
  rw [MvPolynomial.mem_restrictTotalDegree] at hr
  refine Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨MvPolynomial.pderiv l r, ?_, fun x ↦ ?_⟩
  · rw [MvPolynomial.mem_restrictTotalDegree]
    exact (MvPolynomial.totalDegree_pderiv_le l r).trans (Nat.sub_le _ _ |>.trans hr)
  · have hfun : (p : Euc[d] → ℝ) = fun y : Euc[d] ↦ MvPolynomial.eval y.ofLp r := funext hpr
    have hfd := (differentiableAt_and_fderiv_single_mvPolynomial r l x).2
    rw [← hfun] at hfd
    rw [← hfd, ← inner_gradient_left, EuclideanSpace.inner_single_right, one_mul]
    simp only [conj_trivial]

/-- Partial differentiation along coordinate `l` on `Module.polyFunSubmodule Euc[d] k`. -/
def partialDerivPoly (k : ℕ) (l : Fin d) :
    Module.polyFunSubmodule Euc[d] k →ₗ[ℝ] Module.polyFunSubmodule Euc[d] k where
  toFun p := ⟨fun x ↦ (gradient (p : Euc[d] → ℝ) x).ofLp l, gradComp_mem_polyFunSubmodule p l⟩
  map_add' p₁ p₂ := by
    ext x
    change (gradient (((p₁ + p₂ : Module.polyFunSubmodule Euc[d] k) : Euc[d] → ℝ)) x).ofLp l = _
    rw [gradient_polyFun_add]
    rfl
  map_smul' r p := by
    ext x
    change (gradient (((r • p : Module.polyFunSubmodule Euc[d] k) : Euc[d] → ℝ)) x).ofLp l = _
    rw [gradient_polyFun_smul]
    rfl

@[simp, grind =]
theorem partialDerivPoly_apply {k : ℕ} (l : Fin d) (p : Module.polyFunSubmodule Euc[d] k)
    (x : Euc[d]) :
    (partialDerivPoly k l p : Euc[d] → ℝ) x = (gradient (p : Euc[d] → ℝ) x).ofLp l := rfl

end PolyGrad

/-! ### 2. Boundary Facet Partitions and Conforming Subspaces -/

section BoundaryPartitionAndSubspaces

variable {d : ℕ}

/-- Disjoint decomposition `boundaryMeshFacets Ω mesh = Γ_D ∪ Γ_N` into Dirichlet and Neumann
boundary facets. -/
structure IsBoundaryFacetPartition (Ω : Set Euc[d]) (mesh : Finset MeshSimplex[d])
    (Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))) : Prop where
  /-- Dirichlet facets are mesh boundary facets. -/
  subset_dirichlet : Γ_D ⊆ boundaryMeshFacets Ω mesh
  /-- Neumann facets are mesh boundary facets. -/
  subset_neumann : Γ_N ⊆ boundaryMeshFacets Ω mesh
  /-- Dirichlet and Neumann facet sets are disjoint. -/
  disjoint : Disjoint Γ_D Γ_N
  /-- Every mesh boundary facet lies in `Γ_D` or `Γ_N`. -/
  mem_or_mem : ∀ {b}, b ∈ boundaryMeshFacets Ω mesh → b ∈ Γ_D ∨ b ∈ Γ_N

/-- All-Dirichlet boundary partition `(boundaryMeshFacets Ω mesh, ∅)`. -/
theorem isBoundaryFacetPartition_allDirichlet (Ω : Set Euc[d]) (mesh : Finset MeshSimplex[d]) :
    IsBoundaryFacetPartition Ω mesh (boundaryMeshFacets Ω mesh) ∅ where
  subset_dirichlet := Subset.rfl
  subset_neumann := Finset.empty_subset _
  disjoint := Finset.disjoint_empty_right _
  mem_or_mem h := Or.inl h

namespace IsBoundaryFacetPartition

theorem disjUnion_eq {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) :
    Γ_D.disjUnion Γ_N hpart.disjoint = boundaryMeshFacets Ω mesh := by
  ext b
  rw [Finset.mem_disjUnion]
  exact ⟨fun h ↦ h.elim (fun hm ↦ hpart.subset_dirichlet hm) (fun hm ↦ hpart.subset_neumann hm),
    hpart.mem_or_mem⟩

theorem union_eq [DecidableEq (MeshSimplex[d] × Fin (d + 1))]
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) :
    Γ_D ∪ Γ_N = boundaryMeshFacets Ω mesh := by
  ext b
  rw [Finset.mem_union]
  exact ⟨fun h ↦ h.elim (fun hm ↦ hpart.subset_dirichlet hm) (fun hm ↦ hpart.subset_neumann hm),
    hpart.mem_or_mem⟩

theorem sum_boundary_eq_dirichlet_add_neumann {M : Type*} [AddCommMonoid M]
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (f : MeshSimplex[d] × Fin (d + 1) → M) :
    (∑ b ∈ boundaryMeshFacets Ω mesh, f b) = (∑ b ∈ Γ_D, f b) + ∑ b ∈ Γ_N, f b := by
  rw [← hpart.disjUnion_eq, Finset.sum_disjUnion]

end IsBoundaryFacetPartition

/-- Submodule of `ConformingScalarFE hmesh k` vanishing on every facet in `Γ`. -/
def zeroOnFacetsScalarSubmodule {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (Γ : Finset (MeshSimplex[d] × Fin (d + 1))) : Submodule ℝ (ConformingScalarFE hmesh k) where
  carrier := {q | ∀ b ∈ Γ, ∀ x ∈ simplexFace b.1 b.2, q x = 0}
  zero_mem' _ _ _ _ := rfl
  add_mem' h₁ h₂ b hb x hx := by simp [h₁ b hb x hx, h₂ b hb x hx]
  smul_mem' r _ h b hb x hx := by simp [h b hb x hx]

@[simp, grind =]
theorem mem_zeroOnFacetsScalarSubmodule_iff {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ Q : ℝ} {hmesh : IsConformingMesh Ω mesh σ Q} {k : ℕ}
    {Γ : Finset (MeshSimplex[d] × Fin (d + 1))} {q : ConformingScalarFE hmesh k} :
    q ∈ zeroOnFacetsScalarSubmodule hmesh k Γ ↔
      ∀ b ∈ Γ, ∀ x ∈ simplexFace b.1 b.2, q x = 0 := Iff.rfl

/-- Submodule of `ConformingVecFE hmesh k` vanishing on every facet in `Γ`. -/
def zeroOnFacetsVecSubmodule {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (Γ : Finset (MeshSimplex[d] × Fin (d + 1))) : Submodule ℝ (ConformingVecFE hmesh k) where
  carrier := {u | ∀ b ∈ Γ, ∀ x ∈ simplexFace b.1 b.2, u x = 0}
  zero_mem' _ _ _ _ := rfl
  add_mem' h₁ h₂ b hb x hx := by simp [h₁ b hb x hx, h₂ b hb x hx]
  smul_mem' r _ h b hb x hx := by simp [h b hb x hx]

@[simp, grind =]
theorem mem_zeroOnFacetsVecSubmodule_iff {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ Q : ℝ} {hmesh : IsConformingMesh Ω mesh σ Q} {k : ℕ}
    {Γ : Finset (MeshSimplex[d] × Fin (d + 1))} {u : ConformingVecFE hmesh k} :
    u ∈ zeroOnFacetsVecSubmodule hmesh k Γ ↔
      ∀ b ∈ Γ, ∀ x ∈ simplexFace b.1 b.2, u x = 0 := Iff.rfl

/-- Vanishing on `boundaryMeshFacets Ω mesh` coincides with vanishing on `frontier Ω`. -/
theorem mem_zeroOnFacetsVecSubmodule_allDirichlet_iff {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} {hmesh : IsConformingMesh Ω mesh σ Q} {k : ℕ}
    {u : ConformingVecFE hmesh k} :
    u ∈ zeroOnFacetsVecSubmodule hmesh k (boundaryMeshFacets Ω mesh) ↔
      ∀ x ∈ frontier Ω, u x = 0 := by
  refine ⟨fun hu x hx ↦ ?_, fun hu b hb x hx ↦ hu x ((mem_boundaryMeshFacets_iff.mp hb).2 hx)⟩
  rw [hmesh.frontier_eq] at hx
  rcases mem_iUnion₂.mp hx with ⟨T, hT, h⟩
  rcases mem_iUnion₂.mp h with ⟨i, hsub, hxF⟩
  exact hu (T, i) (mem_boundaryMeshFacets_iff.mpr ⟨hT, hsub⟩) x hxF

/-- Submodule of `ConformingScalarFE hmesh k` with zero spatial integral over `Ω`. -/
def zeroMeanScalarSubmodule {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) : Submodule ℝ (ConformingScalarFE hmesh k) where
  carrier := {q | ∫ x in Ω, q x = 0}
  zero_mem' := by simp
  add_mem' {q₁ q₂} h₁ h₂ := by
    have hi₁ : IntegrableOn (q₁ : Euc[d] → ℝ) Ω volume :=
      (q₁.continuousOn_closure.integrableOn_compact hmesh.isCompact_closure).mono_set
        subset_closure
    have hi₂ : IntegrableOn (q₂ : Euc[d] → ℝ) Ω volume :=
      (q₂.continuousOn_closure.integrableOn_compact hmesh.isCompact_closure).mono_set
        subset_closure
    change ∫ x in Ω, (q₁ x + q₂ x) = 0
    rw [integral_add hi₁ hi₂, h₁, h₂, add_zero]
  smul_mem' r {q} h := by
    change ∫ x in Ω, (r * q x) = 0
    rw [integral_const_mul, h, mul_zero]

@[simp, grind =]
theorem mem_zeroMeanScalarSubmodule_iff {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ Q : ℝ} {hmesh : IsConformingMesh Ω mesh σ Q} {k : ℕ} {q : ConformingScalarFE hmesh k} :
    q ∈ zeroMeanScalarSubmodule hmesh k ↔ ∫ x in Ω, q x = 0 := Iff.rfl

end BoundaryPartitionAndSubspaces

/-! ### 3. Velocity and Pressure Gradient `L^2(Ω)` Seminorms -/

section GradientSeminorms

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

omit [NeZero d] in
private lemma integrableOn_inner_of_memLp {f g : Euc[d] → Euc[d]} {s : Set Euc[d]}
    (hf : MemLp f 2 (volume.restrict s)) (hg : MemLp g 2 (volume.restrict s)) :
    IntegrableOn (fun x ↦ ⟪f x, g x⟫) s volume :=
  (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (.of_forall fun x ↦ norm_inner_le_norm (f x) (g x))

/-- Bilinear `L^2(Ω)` velocity gradient inner product `∫_Ω ∑ c, ⟪∇_h u_c, ∇_h v_c⟫`. -/
def gradInner (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    ConformingVecFE hmesh k →ₗ[ℝ] ConformingVecFE hmesh k →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ ∫ x in Ω, ∑ c : Fin d, ⟪u.compGrad c x, v.compGrad c x⟫
      map_add' := fun v₁ v₂ ↦ by
        have hint : ∀ v : ConformingVecFE hmesh k,
            IntegrableOn (fun x ↦ ∑ c : Fin d, ⟪u.compGrad c x, v.compGrad c x⟫) Ω volume :=
          fun v ↦ integrable_finsetSum Finset.univ fun c _ ↦
            integrableOn_inner_of_memLp
              (memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM (u.coord c)))
              (memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM (v.coord c)))
        have hpt : (fun x ↦ ∑ c : Fin d, ⟪u.compGrad c x, (v₁ + v₂).compGrad c x⟫) =
            fun x ↦ (∑ c : Fin d, ⟪u.compGrad c x, v₁.compGrad c x⟫) +
              ∑ c : Fin d, ⟪u.compGrad c x, v₂.compGrad c x⟫ := by
          ext x; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          change ⟪u.compGrad c x, (ConformingFE.compGradLM c (v₁ + v₂)) x⟫ = _
          rw [map_add, Pi.add_apply, inner_add_right]; rfl
        rw [hpt, integral_add (hint v₁) (hint v₂)]
      map_smul' := fun r v ↦ by
        have hpt : (fun x ↦ ∑ c : Fin d, ⟪u.compGrad c x, (r • v).compGrad c x⟫) =
            fun x ↦ r * ∑ c : Fin d, ⟪u.compGrad c x, v.compGrad c x⟫ := by
          ext x; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          change ⟪u.compGrad c x, (ConformingFE.compGradLM c (r • v)) x⟫ = _
          rw [map_smul, Pi.smul_apply, real_inner_smul_right]; rfl
        simp only [RingHom.id_apply, smul_eq_mul, hpt, integral_const_mul] }
  map_add' u₁ u₂ := by
    ext v
    have hint : ∀ u : ConformingVecFE hmesh k,
        IntegrableOn (fun x ↦ ∑ c : Fin d, ⟪u.compGrad c x, v.compGrad c x⟫) Ω volume :=
      fun u ↦ integrable_finsetSum Finset.univ fun c _ ↦
        integrableOn_inner_of_memLp
          (memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM (u.coord c)))
          (memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM (v.coord c)))
    have hpt : (fun x ↦ ∑ c : Fin d, ⟪(u₁ + u₂).compGrad c x, v.compGrad c x⟫) =
        fun x ↦ (∑ c : Fin d, ⟪u₁.compGrad c x, v.compGrad c x⟫) +
          ∑ c : Fin d, ⟪u₂.compGrad c x, v.compGrad c x⟫ := by
      ext x; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      change ⟪(ConformingFE.compGradLM c (u₁ + u₂)) x, v.compGrad c x⟫ = _
      rw [map_add, Pi.add_apply, inner_add_left]; rfl
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, hpt,
      integral_add (hint u₁) (hint u₂)]
  map_smul' r u := by
    ext v
    have hpt : (fun x ↦ ∑ c : Fin d, ⟪(r • u).compGrad c x, v.compGrad c x⟫) =
        fun x ↦ r * ∑ c : Fin d, ⟪u.compGrad c x, v.compGrad c x⟫ := by
      ext x; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      change ⟪(ConformingFE.compGradLM c (r • u)) x, v.compGrad c x⟫ = _
      rw [map_smul, Pi.smul_apply, real_inner_smul_left]; rfl
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul, hpt, integral_const_mul]

theorem gradInner_def (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (u v : ConformingVecFE hmesh k) :
    gradInner hmesh k u v = ∫ x in Ω, ∑ c : Fin d, ⟪u.compGrad c x, v.compGrad c x⟫ := rfl

theorem gradInner_comm (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (u v : ConformingVecFE hmesh k) : gradInner hmesh k u v = gradInner hmesh k v u := by
  simp only [gradInner_def]
  refine setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦ Finset.sum_congr rfl fun c _ ↦
    real_inner_comm _ _

/-- Squared `L^2(Ω)` velocity gradient seminorm `gradInner hmesh k u u`. -/
def gradNormSq (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (u : ConformingVecFE hmesh k) : ℝ :=
  gradInner hmesh k u u

/-- `L^2(Ω)` velocity gradient seminorm `√(gradNormSq hmesh k u)`. -/
def gradNorm (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (u : ConformingVecFE hmesh k) : ℝ :=
  Real.sqrt (gradNormSq hmesh k u)

theorem gradNormSq_def (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (u : ConformingVecFE hmesh k) :
    gradNormSq hmesh k u = gradInner hmesh k u u := rfl

theorem gradNorm_def (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (u : ConformingVecFE hmesh k) :
    gradNorm hmesh k u = Real.sqrt (gradNormSq hmesh k u) := rfl

theorem gradNormSq_nonneg (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (u : ConformingVecFE hmesh k) : 0 ≤ gradNormSq hmesh k u := by
  rw [gradNormSq_def, gradInner_def]
  exact integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg

theorem gradNorm_nonneg (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (u : ConformingVecFE hmesh k) : 0 ≤ gradNorm hmesh k u := Real.sqrt_nonneg _

@[simp, grind =]
theorem gradNorm_sq (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (u : ConformingVecFE hmesh k) : gradNorm hmesh k u ^ 2 = gradNormSq hmesh k u :=
  Real.sq_sqrt (gradNormSq_nonneg hmesh u)

@[simp, grind =]
theorem gradNormSq_zero (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    gradNormSq hmesh k 0 = 0 := by simp [gradNormSq_def]

@[simp, grind =]
theorem gradNorm_zero (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    gradNorm hmesh k 0 = 0 := by simp [gradNorm_def]

theorem gradNormSq_eq_w1pVecGradNorm_sq (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (u : ConformingVecFE hmesh k) :
    gradNormSq hmesh k u = TauCeti.w1pVecGradNorm (vecFEToW1p hmesh u) ^ 2 := by
  rw [gradNormSq_def, gradInner_def, w1pVecGradNorm_vecFEToW1p_sq]
  refine setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦
    Finset.sum_congr rfl fun c _ ↦ real_inner_self_eq_norm_sq _

theorem gradNorm_eq_w1pVecGradNorm (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (u : ConformingVecFE hmesh k) :
    gradNorm hmesh k u = TauCeti.w1pVecGradNorm (vecFEToW1p hmesh u) := by
  refine (sq_eq_sq₀ (gradNorm_nonneg hmesh u) (TauCeti.w1pVecGradNorm_nonneg _)).1 ?_
  rw [gradNorm_sq, gradNormSq_eq_w1pVecGradNorm_sq]

/-- Bilinear `L^2(Ω)` pressure gradient inner product `∫_Ω ⟪∇_h p, ∇_h q⟫`. -/
def pressureGradInner (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    ConformingScalarFE hmesh k →ₗ[ℝ] ConformingScalarFE hmesh k →ₗ[ℝ] ℝ where
  toFun p :=
    { toFun := fun q ↦ ∫ x in Ω, ⟪p.grad x, q.grad x⟫
      map_add' := fun q₁ q₂ ↦ by
        have hint : ∀ q : ConformingScalarFE hmesh k,
            IntegrableOn (fun x ↦ ⟪p.grad x, q.grad x⟫) Ω volume := fun q ↦
          integrableOn_inner_of_memLp (memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM p))
            (memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM q))
        have hpt : (fun x ↦ ⟪p.grad x, (q₁ + q₂).grad x⟫) =
            fun x ↦ ⟪p.grad x, q₁.grad x⟫ + ⟪p.grad x, q₂.grad x⟫ := by
          ext x; change ⟪p.grad x, (ConformingFE.gradLM (q₁ + q₂)) x⟫ = _
          rw [map_add, Pi.add_apply, inner_add_right]; rfl
        rw [hpt, integral_add (hint q₁) (hint q₂)]
      map_smul' := fun r q ↦ by
        have hpt : (fun x ↦ ⟪p.grad x, (r • q).grad x⟫) =
            fun x ↦ r * ⟪p.grad x, q.grad x⟫ := by
          ext x; change ⟪p.grad x, (ConformingFE.gradLM (r • q)) x⟫ = _
          rw [map_smul, Pi.smul_apply, real_inner_smul_right]; rfl
        simp only [RingHom.id_apply, smul_eq_mul, hpt, integral_const_mul] }
  map_add' p₁ p₂ := by
    ext q
    have hint : ∀ p : ConformingScalarFE hmesh k,
        IntegrableOn (fun x ↦ ⟪p.grad x, q.grad x⟫) Ω volume := fun p ↦
      integrableOn_inner_of_memLp (memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM p))
        (memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM q))
    have hpt : (fun x ↦ ⟪(p₁ + p₂).grad x, q.grad x⟫) =
        fun x ↦ ⟪p₁.grad x, q.grad x⟫ + ⟪p₂.grad x, q.grad x⟫ := by
      ext x; change ⟪(ConformingFE.gradLM (p₁ + p₂)) x, q.grad x⟫ = _
      rw [map_add, Pi.add_apply, inner_add_left]; rfl
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, hpt,
      integral_add (hint p₁) (hint p₂)]
  map_smul' r p := by
    ext q
    have hpt : (fun x ↦ ⟪(r • p).grad x, q.grad x⟫) =
        fun x ↦ r * ⟪p.grad x, q.grad x⟫ := by
      ext x; change ⟪(ConformingFE.gradLM (r • p)) x, q.grad x⟫ = _
      rw [map_smul, Pi.smul_apply, real_inner_smul_left]; rfl
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul, hpt, integral_const_mul]

theorem pressureGradInner_def (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (p q : ConformingScalarFE hmesh k) :
    pressureGradInner hmesh k p q = ∫ x in Ω, ⟪p.grad x, q.grad x⟫ := rfl

theorem pressureGradInner_comm (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (p q : ConformingScalarFE hmesh k) :
    pressureGradInner hmesh k p q = pressureGradInner hmesh k q p := by
  simp only [pressureGradInner_def]
  exact setIntegral_congr_fun hmesh.isOpen.measurableSet fun _ _ ↦ real_inner_comm _ _

/-- Squared `L^2(Ω)` pressure gradient seminorm `pressureGradInner hmesh k p p`. -/
def pressureGradNormSq (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (p : ConformingScalarFE hmesh k) : ℝ := pressureGradInner hmesh k p p

/-- `L^2(Ω)` pressure gradient seminorm `√(pressureGradNormSq hmesh k p)`. -/
def pressureGradNorm (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (p : ConformingScalarFE hmesh k) : ℝ := Real.sqrt (pressureGradNormSq hmesh k p)

theorem pressureGradNormSq_def (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (p : ConformingScalarFE hmesh k) :
    pressureGradNormSq hmesh k p = pressureGradInner hmesh k p p := rfl

theorem pressureGradNorm_def (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (p : ConformingScalarFE hmesh k) :
    pressureGradNorm hmesh k p = Real.sqrt (pressureGradNormSq hmesh k p) := rfl

theorem pressureGradNormSq_nonneg (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (p : ConformingScalarFE hmesh k) : 0 ≤ pressureGradNormSq hmesh k p := by
  rw [pressureGradNormSq_def, pressureGradInner_def]
  exact integral_nonneg fun _ ↦ real_inner_self_nonneg

theorem pressureGradNorm_nonneg (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (p : ConformingScalarFE hmesh k) : 0 ≤ pressureGradNorm hmesh k p := Real.sqrt_nonneg _

@[simp, grind =]
theorem pressureGradNorm_sq (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (p : ConformingScalarFE hmesh k) :
    pressureGradNorm hmesh k p ^ 2 = pressureGradNormSq hmesh k p :=
  Real.sq_sqrt (pressureGradNormSq_nonneg hmesh p)

@[simp, grind =]
theorem pressureGradNormSq_zero (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    pressureGradNormSq hmesh k 0 = 0 := by simp [pressureGradNormSq_def]

@[simp, grind =]
theorem pressureGradNorm_zero (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    pressureGradNorm hmesh k 0 = 0 := by simp [pressureGradNorm_def]

theorem pressureGradNormSq_eq_w1p (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (p : ConformingScalarFE hmesh k) :
    pressureGradNormSq hmesh k p = ‖TauCeti.W1p.gradient (scalarFEToW1p hmesh p)‖ ^ 2 := by
  rw [pressureGradNormSq_def, pressureGradInner_def, norm_gradient_scalarFEToW1p_sq]
  refine setIntegral_congr_fun hmesh.isOpen.measurableSet fun _ _ ↦ real_inner_self_eq_norm_sq _

end GradientSeminorms

/-! ### 4. Boundary Curl Form and Unconditional Trace Estimate -/

section BoundaryCurlTrace

variable {d : ℕ} [NeZero d]

private lemma integrable_face_continuous {T : MeshSimplex[d]} {i : Fin (d + 1)} {f : Euc[d] → ℝ}
    (hf : Continuous f) : IntegrableOn f (simplexFace T i) μHE[d - 1] := by
  have : IsFiniteMeasure ((μHE[d - 1]).restrict (simplexFace T i)) :=
    ⟨by simp [euclideanHausdorffMeasure_simplexFace_lt_top T i]⟩
  obtain ⟨M, hM⟩ := (isCompact_simplexFace T i).exists_bound_of_continuousOn hf.continuousOn
  exact (memLp_top_of_bound hf.aestronglyMeasurable M
    ((ae_restrict_iff' (measurableSet_simplexFace T i)).mpr (.of_forall hM))).integrable le_top

private lemma setIntegral_simplexFace_sq_mul_sq_le {T : MeshSimplex[d]} {i : Fin (d + 1)}
    {f g : Euc[d] → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ x in simplexFace T i, f x * g x ∂μHE[d - 1] ≤
      Real.sqrt (∫ x in simplexFace T i, (f x) ^ 2 ∂μHE[d - 1]) *
        Real.sqrt (∫ x in simplexFace T i, (g x) ^ 2 ∂μHE[d - 1]) := by
  let ν := (μHE[d - 1]).restrict (simplexFace T i)
  have : IsFiniteMeasure ν := ⟨by simp [ν, euclideanHausdorffMeasure_simplexFace_lt_top T i]⟩
  obtain ⟨M₁, hM₁⟩ := (isCompact_simplexFace T i).exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_simplexFace T i).exists_bound_of_continuousOn hg.continuousOn
  have mf : MemLp f 2 ν := (memLp_top_of_bound hf.aestronglyMeasurable M₁
    ((ae_restrict_iff' (measurableSet_simplexFace T i)).mpr (.of_forall hM₁))).mono_exponent le_top
  have mg : MemLp g 2 ν := (memLp_top_of_bound hg.aestronglyMeasurable M₂
    ((ae_restrict_iff' (measurableSet_simplexFace T i)).mpr (.of_forall hM₂))).mono_exponent le_top
  have hinner : ∫ x in simplexFace T i, f x * g x ∂μHE[d - 1] = ⟪mf.toLp f, mg.toLp g⟫ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [mf.coeFn_toLp, mg.coeFn_toLp] with x hfx hgx
    simp only [RCLike.inner_apply, conj_trivial, hfx, hgx, mul_comm]
  have hnf : ‖mf.toLp f‖ = Real.sqrt (∫ x in simplexFace T i, (f x) ^ 2 ∂μHE[d - 1]) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def,
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    refine integral_congr_ae ?_
    filter_upwards [mf.coeFn_toLp] with x hfx
    simp [hfx, sq]
  have hng : ‖mg.toLp g‖ = Real.sqrt (∫ x in simplexFace T i, (g x) ^ 2 ∂μHE[d - 1]) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def,
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    refine integral_congr_ae ?_
    filter_upwards [mg.coeFn_toLp] with x hgx
    simp [hgx, sq]
  rw [hinner, ← hnf, ← hng]
  exact real_inner_le_norm _ _

/-- Tangent-derivative vanishing on `openSimplexFace T i`: any `p ∈ P_k(ℝ^d)` vanishing on
`simplexFace T i` has `gradient p x = ⟪gradient p x, ν_i⟫ • ν_i` on `openSimplexFace T i`. -/
private lemma gradient_eq_proj_normal_on_openSimplexFace {k : ℕ} (T : MeshSimplex[d])
    (i : Fin (d + 1)) {p : Euc[d] → ℝ} (hp : p ∈ Module.polyFunSubmodule Euc[d] k)
    (hp0 : ∀ y ∈ simplexFace T i, p y = 0) {x : Euc[d]} (hx : x ∈ openSimplexFace T i) :
    gradient p x =
      ⟪gradient p x, simplexOutwardNormal T i⟫ • simplexOutwardNormal T i := by
  let ν := simplexOutwardNormal T i
  have hperp : ∀ v : Euc[d], ⟪v, ν⟫ = 0 → ⟪gradient p x, v⟫ = 0 := fun v hv ↦ by
    have hcont : ∀ j : Fin (d + 1), Continuous (fun t : ℝ ↦ barycentricCoord T j (x + t • v)) :=
      fun j ↦ (barycentricCoord T j).continuous_of_finiteDimensional.comp
        (continuous_const.add (continuous_id.smul continuous_const))
    have hpos_nhds : ∀ j : Fin (d + 1), j ≠ i →
        ∀ᶠ t in nhds (0 : ℝ), 0 ≤ barycentricCoord T j (x + t • v) := fun j hj ↦
      ((hcont j).tendsto 0).eventually (le_mem_nhds (by simpa using hx.2 j hj))
    have hall : ∀ᶠ t in nhds (0 : ℝ), ∀ j : Fin (d + 1), j ≠ i →
        0 ≤ barycentricCoord T j (x + t • v) := by
      rw [Filter.eventually_all]; intro j
      by_cases hj : j = i
      · exact .of_forall fun _ hne ↦ (hne hj).elim
      · exact (hpos_nhds j hj).mono fun _ h _ ↦ h
    have hi0 : ∀ t : ℝ, barycentricCoord T i (x + t • v) = 0 := fun t ↦ by
      have hdiff := inner_affineGrad_sub (barycentricCoord T i) x (x + t • v)
      have hgrad_eq : affineGrad (barycentricCoord T i) = -(simplexAltitude T i)⁻¹ • ν := by
        simp [ν, simplexOutwardNormal_def, neg_smul, smul_smul,
          inv_mul_cancel₀ (simplexAltitude_pos T i).ne']
      have hgrad_perp : ⟪affineGrad (barycentricCoord T i), t • v⟫ = 0 := by
        rw [real_inner_smul_right, hgrad_eq, real_inner_smul_left]
        dsimp only [ν]
        rw [real_inner_comm]
        have hvv : ⟪v, simplexOutwardNormal T i⟫ = 0 := hv
        rw [hvv, mul_zero, mul_zero]
      rw [add_sub_cancel_left] at hdiff
      linarith [hx.1]
    have hzero : ∀ᶠ t in nhds (0 : ℝ), p (x + t • v) = 0 := hall.mono fun t ht ↦ by
      have hmem_cl : x + t • v ∈ T.closedInterior :=
        (mem_closedInterior_iff_barycentricCoord_nonneg T _).mpr fun j ↦
          if hj : j = i then hj ▸ (hi0 t).ge else ht j hj
      exact hp0 _ ⟨hmem_cl, hi0 t⟩
    have hp_diff := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp).1 x
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hcomp : HasDerivAt (fun t : ℝ ↦ p (x + t • v)) (fderiv ℝ p x v) 0 := by
      have hd : HasFDerivAt p (fderiv ℝ p x) (x + (0 : ℝ) • v) := by
        simpa using hp_diff.hasFDerivAt
      exact hd.comp_hasDerivAt (0 : ℝ) hline
    have hder0 : deriv (fun t : ℝ ↦ p (x + t • v)) 0 = 0 :=
      (Filter.EventuallyEq.deriv_eq hzero).trans (by simp)
    rw [hcomp.deriv] at hder0
    rwa [inner_gradient_left]
  let w := gradient p x - ⟪gradient p x, ν⟫ • ν
  have hw_perp : ⟪w, ν⟫ = 0 := by
    simp only [w, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_simplexOutwardNormal, ν]
    ring
  have hw0 : ⟪w, w⟫ = 0 := by
    have h1 : ⟪gradient p x, w⟫ = 0 := hperp w hw_perp
    simp only [w, inner_sub_left, real_inner_smul_left, h1, zero_sub, neg_eq_zero, mul_eq_zero]
    exact Or.inr (by rwa [real_inner_comm])
  exact sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℝ) |>.mp hw0)

/-- Boundary curl pairing
`∑ b ∈ Γ_D, ∫_{F_b} ∑ m, (∑ l, (∂_l p_{u_m} - ∂_m p_{u_l}) ν_l) ∂_m p_q dμHE[d - 1]`. -/
def boundaryCurlForm {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {Γ_D : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hΓ : Γ_D ⊆ boundaryMeshFacets Ω mesh) (k_u k_p : ℕ) :
    ConformingVecFE hmesh k_u →ₗ[ℝ] ConformingScalarFE hmesh k_p →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun q ↦ ∑ b ∈ Γ_D.attach,
        let hT : b.val.1 ∈ mesh := (mem_boundaryMeshFacets_iff.mp (hΓ b.property)).1
        let pu : Fin d → Euc[d] → ℝ := fun c ↦
          (localPolyRep hT (ConformingFE.toSubmoduleLM (u.coord c)) : Euc[d] → ℝ)
        let pq : Euc[d] → ℝ := (localPolyRep hT (ConformingFE.toSubmoduleLM q) : Euc[d] → ℝ)
        ∫ x in simplexFace b.val.1 b.val.2,
          ∑ m : Fin d, (∑ l : Fin d,
            ((gradient (pu m) x).ofLp l - (gradient (pu l) x).ofLp m) *
              (simplexOutwardNormal b.val.1 b.val.2).ofLp l) *
            (gradient pq x).ofLp m ∂μHE[d - 1]
      map_add' := fun q₁ q₂ ↦ by
        dsimp only
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        let hT : b.val.1 ∈ mesh := (mem_boundaryMeshFacets_iff.mp (hΓ b.property)).1
        have hcont_u : ∀ c : Fin d, Continuous (gradient
            (localPolyRep hT (ConformingFE.toSubmoduleLM (u.coord c)) : Euc[d] → ℝ)) := fun c ↦
          (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp
            (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
              (localPolyRep hT (ConformingFE.toSubmoduleLM (u.coord c))).property).2
        have hcont_q : ∀ (r : ConformingScalarFE hmesh k_p), Continuous
            (gradient (localPolyRep hT (ConformingFE.toSubmoduleLM r) : Euc[d] → ℝ)) := fun r ↦
          (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp
            (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
              (localPolyRep hT (ConformingFE.toSubmoduleLM r)).property).2
        have hint : ∀ (r : ConformingScalarFE hmesh k_p), IntegrableOn (fun x ↦ ∑ m : Fin d,
            (∑ l : Fin d,
              ((gradient (localPolyRep hT (ConformingFE.toSubmoduleLM (u.coord m)) : Euc[d] → ℝ)
                  x).ofLp l -
                (gradient (localPolyRep hT (ConformingFE.toSubmoduleLM (u.coord l)) : Euc[d] → ℝ)
                  x).ofLp m) * (simplexOutwardNormal b.val.1 b.val.2).ofLp l) *
              (gradient (localPolyRep hT (ConformingFE.toSubmoduleLM r) : Euc[d] → ℝ) x).ofLp m)
            (simplexFace b.val.1 b.val.2) μHE[d - 1] := fun r ↦ by
          refine integrable_face_continuous (continuous_finsetSum Finset.univ fun m _ ↦ ?_)
          refine (continuous_finsetSum Finset.univ fun l _ ↦ ?_).mul
            ((PiLp.continuous_apply 2 _ m).comp (hcont_q r))
          exact (((PiLp.continuous_apply 2 _ l).comp (hcont_u m)).sub
            ((PiLp.continuous_apply 2 _ m).comp (hcont_u l))).mul continuous_const
        have hpt : (fun x ↦ ∑ m : Fin d, (∑ l : Fin d,
              ((gradient (localPolyRep hT (ConformingFE.toSubmoduleLM (u.coord m)) : Euc[d] → ℝ)
                  x).ofLp l -
                (gradient (localPolyRep hT (ConformingFE.toSubmoduleLM (u.coord l)) : Euc[d] → ℝ)
                  x).ofLp m) * (simplexOutwardNormal b.val.1 b.val.2).ofLp l) *
              (gradient (localPolyRep hT (ConformingFE.toSubmoduleLM (q₁ + q₂)) : Euc[d] → ℝ)
                x).ofLp m) = fun x ↦
            (∑ m : Fin d, (∑ l : Fin d,
              ((gradient (localPolyRep hT (ConformingFE.toSubmoduleLM (u.coord m)) : Euc[d] → ℝ)
                  x).ofLp l -
                (gradient (localPolyRep hT (ConformingFE.toSubmoduleLM (u.coord l)) : Euc[d] → ℝ)
                  x).ofLp m) * (simplexOutwardNormal b.val.1 b.val.2).ofLp l) *
              (gradient (localPolyRep hT (ConformingFE.toSubmoduleLM q₁) : Euc[d] → ℝ)
                x).ofLp m) +
            ∑ m : Fin d, (∑ l : Fin d,
              ((gradient (localPolyRep hT (ConformingFE.toSubmoduleLM (u.coord m)) : Euc[d] → ℝ)
                  x).ofLp l -
                (gradient (localPolyRep hT (ConformingFE.toSubmoduleLM (u.coord l)) : Euc[d] → ℝ)
                  x).ofLp m) * (simplexOutwardNormal b.val.1 b.val.2).ofLp l) *
              (gradient (localPolyRep hT (ConformingFE.toSubmoduleLM q₂) : Euc[d] → ℝ)
                x).ofLp m := by
          ext x; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [map_add, map_add, gradient_polyFun_add, WithLp.ofLp_add, Pi.add_apply, mul_add]
        rw [hpt, integral_add (hint q₁) (hint q₂)]
      map_smul' := fun r q ↦ by
        dsimp only
        simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        let hT : b.val.1 ∈ mesh := (mem_boundaryMeshFacets_iff.mp (hΓ b.property)).1
        have hpt : (fun x ↦ ∑ m : Fin d, (∑ l : Fin d,
              ((gradient (localPolyRep hT (ConformingFE.toSubmoduleLM (u.coord m)) : Euc[d] → ℝ)
                x).ofLp l -
                (gradient (localPolyRep hT (ConformingFE.toSubmoduleLM (u.coord l)) : Euc[d] → ℝ)
                x).ofLp m) * (simplexOutwardNormal b.val.1 b.val.2).ofLp l) *
              (gradient (localPolyRep hT (ConformingFE.toSubmoduleLM (r • q)) : Euc[d] → ℝ)
                x).ofLp m) = fun x ↦
            r * ∑ m : Fin d, (∑ l : Fin d,
              ((gradient (localPolyRep hT (ConformingFE.toSubmoduleLM (u.coord m)) : Euc[d] → ℝ)
                x).ofLp l -
                (gradient (localPolyRep hT (ConformingFE.toSubmoduleLM (u.coord l)) : Euc[d] → ℝ)
                x).ofLp m) * (simplexOutwardNormal b.val.1 b.val.2).ofLp l) *
              (gradient (localPolyRep hT (ConformingFE.toSubmoduleLM q) : Euc[d] → ℝ)
                x).ofLp m := by
          ext x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [map_smul, map_smul, gradient_polyFun_smul, WithLp.ofLp_smul, Pi.smul_apply,
            smul_eq_mul]
          ring
        rw [hpt, integral_const_mul] }
  map_add' u₁ u₂ := by
    ext q
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    let hT : b.val.1 ∈ mesh := (mem_boundaryMeshFacets_iff.mp (hΓ b.property)).1
    have hcont_u : ∀ (u' : ConformingVecFE hmesh k_u) (c : Fin d), Continuous
        (gradient (localPolyRep hT (ConformingFE.toSubmoduleLM (u'.coord c)) : Euc[d] → ℝ)) :=
      fun u' c ↦ (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp
        (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
          (localPolyRep hT (ConformingFE.toSubmoduleLM (u'.coord c))).property).2
    have hcont_q : Continuous
        (gradient (localPolyRep hT (ConformingFE.toSubmoduleLM q) : Euc[d] → ℝ)) :=
      (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp
        (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
          (localPolyRep hT (ConformingFE.toSubmoduleLM q)).property).2
    have hint : ∀ (u' : ConformingVecFE hmesh k_u), IntegrableOn (fun x ↦ ∑ m : Fin d,
        (∑ l : Fin d,
          ((gradient (localPolyRep hT (ConformingFE.toSubmoduleLM (u'.coord m)) : Euc[d] → ℝ)
            x).ofLp l -
            (gradient (localPolyRep hT (ConformingFE.toSubmoduleLM (u'.coord l)) : Euc[d] → ℝ)
            x).ofLp m) * (simplexOutwardNormal b.val.1 b.val.2).ofLp l) *
          (gradient (localPolyRep hT (ConformingFE.toSubmoduleLM q) : Euc[d] → ℝ) x).ofLp m)
        (simplexFace b.val.1 b.val.2) μHE[d - 1] := fun u' ↦ by
      refine integrable_face_continuous (continuous_finsetSum Finset.univ fun m _ ↦ ?_)
      refine (continuous_finsetSum Finset.univ fun l _ ↦ ?_).mul
        ((PiLp.continuous_apply 2 _ m).comp hcont_q)
      exact (((PiLp.continuous_apply 2 _ l).comp (hcont_u u' m)).sub
        ((PiLp.continuous_apply 2 _ m).comp (hcont_u u' l))).mul continuous_const
    have hpt : (fun x ↦ ∑ m : Fin d, (∑ l : Fin d,
          ((gradient (localPolyRep hT (ConformingFE.toSubmoduleLM ((u₁ + u₂).coord m)) : Euc[d] → ℝ)
            x).ofLp l -
            (gradient (localPolyRep hT (ConformingFE.toSubmoduleLM ((u₁ + u₂).coord l)) :
              Euc[d] → ℝ) x).ofLp m) * (simplexOutwardNormal b.val.1 b.val.2).ofLp l) *
            (gradient (localPolyRep hT (ConformingFE.toSubmoduleLM q) : Euc[d] → ℝ) x).ofLp m) =
        fun x ↦
        (∑ m : Fin d, (∑ l : Fin d,
          ((gradient (localPolyRep hT (ConformingFE.toSubmoduleLM (u₁.coord m)) : Euc[d] → ℝ)
            x).ofLp l -
            (gradient (localPolyRep hT (ConformingFE.toSubmoduleLM (u₁.coord l)) : Euc[d] → ℝ)
            x).ofLp m) * (simplexOutwardNormal b.val.1 b.val.2).ofLp l) *
          (gradient (localPolyRep hT (ConformingFE.toSubmoduleLM q) : Euc[d] → ℝ) x).ofLp m) +
        ∑ m : Fin d, (∑ l : Fin d,
          ((gradient (localPolyRep hT (ConformingFE.toSubmoduleLM (u₂.coord m)) : Euc[d] → ℝ)
            x).ofLp l -
            (gradient (localPolyRep hT (ConformingFE.toSubmoduleLM (u₂.coord l)) : Euc[d] → ℝ)
            x).ofLp m) * (simplexOutwardNormal b.val.1 b.val.2).ofLp l) *
          (gradient (localPolyRep hT (ConformingFE.toSubmoduleLM q) : Euc[d] → ℝ) x).ofLp m := by
      ext x; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← add_mul]
      refine congrArg (· *
        (gradient (localPolyRep hT (ConformingFE.toSubmoduleLM q) : Euc[d] → ℝ) x).ofLp m) ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hc : ∀ c : Fin d, (u₁ + u₂).coord c = u₁.coord c + u₂.coord c := fun _ ↦ rfl
      rw [hc m, hc l, map_add, map_add, map_add, map_add, gradient_polyFun_add,
        gradient_polyFun_add, WithLp.ofLp_add, WithLp.ofLp_add, Pi.add_apply, Pi.add_apply]
      ring
    rw [hpt, integral_add (hint u₁) (hint u₂)]
  map_smul' r u := by
    ext q
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    let hT : b.val.1 ∈ mesh := (mem_boundaryMeshFacets_iff.mp (hΓ b.property)).1
    have hpt : (fun x ↦ ∑ m : Fin d, (∑ l : Fin d,
          ((gradient (localPolyRep hT (ConformingFE.toSubmoduleLM ((r • u).coord m)) : Euc[d] → ℝ)
            x).ofLp l -
            (gradient (localPolyRep hT (ConformingFE.toSubmoduleLM ((r • u).coord l)) : Euc[d] → ℝ)
            x).ofLp m) * (simplexOutwardNormal b.val.1 b.val.2).ofLp l) *
          (gradient (localPolyRep hT (ConformingFE.toSubmoduleLM q) : Euc[d] → ℝ) x).ofLp m) =
        fun x ↦
        r * ∑ m : Fin d, (∑ l : Fin d,
          ((gradient (localPolyRep hT (ConformingFE.toSubmoduleLM (u.coord m)) : Euc[d] → ℝ)
            x).ofLp l -
            (gradient (localPolyRep hT (ConformingFE.toSubmoduleLM (u.coord l)) : Euc[d] → ℝ)
            x).ofLp m) * (simplexOutwardNormal b.val.1 b.val.2).ofLp l) *
          (gradient (localPolyRep hT (ConformingFE.toSubmoduleLM q) : Euc[d] → ℝ) x).ofLp m := by
      ext x
      have hcoord : ∀ (c j : Fin d),
          (gradient (localPolyRep hT (ConformingFE.toSubmoduleLM ((r • u).coord c)) : Euc[d] → ℝ)
            x).ofLp j = r * (gradient (localPolyRep hT (ConformingFE.toSubmoduleLM (u.coord c)) :
            Euc[d] → ℝ) x).ofLp j := fun c j ↦ by
        have hc : (r • u).coord c = r • u.coord c := rfl
        rw [hc, map_smul, map_smul, gradient_polyFun_smul, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp_rw [hcoord, ← mul_sub, mul_assoc, ← Finset.mul_sum]
      ring
    rw [hpt, integral_const_mul]

theorem boundaryCurlForm_def {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {Γ_D : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hΓ : Γ_D ⊆ boundaryMeshFacets Ω mesh) {k_u k_p : ℕ}
    (u : ConformingVecFE hmesh k_u) (q : ConformingScalarFE hmesh k_p) :
    boundaryCurlForm hmesh hΓ k_u k_p u q =
      ∑ b ∈ Γ_D.attach,
        let hT : b.val.1 ∈ mesh := (mem_boundaryMeshFacets_iff.mp (hΓ b.property)).1
        let pu : Fin d → Euc[d] → ℝ := fun c ↦
          (localPolyRep hT (ConformingFE.toSubmoduleLM (u.coord c)) : Euc[d] → ℝ)
        let pq : Euc[d] → ℝ := (localPolyRep hT (ConformingFE.toSubmoduleLM q) : Euc[d] → ℝ)
        ∫ x in simplexFace b.val.1 b.val.2,
          ∑ m : Fin d, (∑ l : Fin d,
            ((gradient (pu m) x).ofLp l - (gradient (pu l) x).ofLp m) *
              (simplexOutwardNormal b.val.1 b.val.2).ofLp l) *
            (gradient pq x).ofLp m ∂μHE[d - 1] := rfl

/-- Constant-in-`Ω` pressures annihilate `boundaryCurlForm`. -/
theorem boundaryCurlForm_const_right {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {Γ_D : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hΓ : Γ_D ⊆ boundaryMeshFacets Ω mesh) {k_u k_p : ℕ}
    (u : ConformingVecFE hmesh k_u) {q : ConformingScalarFE hmesh k_p} {c : ℝ}
    (hq : ∀ x ∈ Ω, q x = c) : boundaryCurlForm hmesh hΓ k_u k_p u q = 0 := by
  rw [boundaryCurlForm_def]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  have hT : b.val.1 ∈ mesh := (mem_boundaryMeshFacets_iff.mp (hΓ b.property)).1
  let e := (Module.finBasis ℝ Euc[d]).equivFun
  have hconst_mem : (fun _ : Euc[d] ↦ c) ∈ Module.polyFunSubmodule Euc[d] k_p :=
    (Module.mem_polyFunSubmodule_iff_of_linearEquiv e).mpr ⟨MvPolynomial.C c,
      (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
        (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le k_p), fun _ ↦ by simp⟩
  have hq_cl : EqOn (q : Euc[d] → ℝ) (fun _ ↦ c) (closure Ω) := fun y hy ↦ by
    have : (nhdsWithin y Ω).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hy
    have htc : Tendsto (fun _ : Euc[d] ↦ c) (nhdsWithin y Ω) (nhds c) := tendsto_const_nhds
    exact tendsto_nhds_unique
      ((q.continuousOn_closure y hy).mono_left (nhdsWithin_mono y subset_closure))
      (htc.congr' (eventuallyEq_nhdsWithin_iff.mpr (.of_forall fun _ hz ↦ (hq _ hz).symm)))
  have hclosure : EqOn (ConformingFE.toSubmoduleLM q : Euc[d] → ℝ) (fun _ ↦ c)
      b.val.1.closedInterior := fun x hx ↦ hq_cl (hmesh.closedInterior_subset_closure hT hx)
  have hrep := localPolyRep_eq_of_eqOn hT (p := ⟨fun _ ↦ c, hconst_mem⟩) hclosure
  have hgrad0 : ∀ x, gradient (localPolyRep hT (ConformingFE.toSubmoduleLM q) : Euc[d] → ℝ) x =
      0 := fun x ↦ by
    rw [hrep]
    apply ext_inner_right ℝ; intro v
    rw [inner_gradient_left, inner_zero_left]
    change fderiv ℝ (fun _ : Euc[d] ↦ c) x v = 0
    simp
  dsimp only
  simp_rw [hgrad0]
  simp

/-- In dimension `d = 3`, the integrand of `boundaryCurlForm` coincides identically with
`(∇ × p_{u, T}) ⋅ (ν_i(T) × ∇ p_{q, T})`. -/
theorem boundaryCurlForm_d3_integrand_eq_cross (pu : Fin 3 → Euc[3] → ℝ) (pq : Euc[3] → ℝ)
    (ν x : Euc[3]) :
    (∑ m : Fin 3, (∑ l : Fin 3,
      ((gradient (pu m) x).ofLp l - (gradient (pu l) x).ofLp m) * ν.ofLp l) *
        (gradient pq x).ofLp m) =
      (((![((gradient (pu 2) x).ofLp 1 - (gradient (pu 1) x).ofLp 2),
          ((gradient (pu 0) x).ofLp 2 - (gradient (pu 2) x).ofLp 0),
          ((gradient (pu 1) x).ofLp 0 - (gradient (pu 0) x).ofLp 1)] : Fin 3 → ℝ) ⬝ᵥ
        ((ν.ofLp ⨯₃ (gradient pq x).ofLp)))) := by
  simp only [Fin.sum_univ_three, dotProduct, crossProduct, LinearMap.mk₂_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- **Unconditional discrete boundary curl trace inequality**: for every
`u ∈ ConformingVecFE hmesh k_u` vanishing on `Γ_D` and every `q ∈ ConformingScalarFE hmesh k_p`,
`|boundaryCurlForm hmesh hΓ k_u k_p u q| ≤
  Q * (discreteTraceConst d (max k_u k_p) σ)^2 * (simplexMeshDiam mesh)⁻¹ *
    pressureGradNorm hmesh k_p q * gradNorm hmesh k_u u`. -/
theorem abs_boundaryCurlForm_le {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {Γ_D : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hΓ : Γ_D ⊆ boundaryMeshFacets Ω mesh) {k_u k_p : ℕ}
    {u : ConformingVecFE hmesh k_u} (hu : u ∈ zeroOnFacetsVecSubmodule hmesh k_u Γ_D)
    (q : ConformingScalarFE hmesh k_p) :
    |boundaryCurlForm hmesh hΓ k_u k_p u q| ≤
      Q * discreteTraceConst d (max k_u k_p) σ ^ 2 * (simplexMeshDiam mesh)⁻¹ *
        pressureGradNorm hmesh k_p q * gradNorm hmesh k_u u := by
  classical
  let k : ℕ := max k_u k_p
  let C_tr : ℝ := discreteTraceConst d k σ
  let fTerm : MeshSimplex[d] × Fin (d + 1) → ℝ := fun b ↦
    if hb : b ∈ Γ_D then
      let hT : b.1 ∈ mesh := (mem_boundaryMeshFacets_iff.mp (hΓ hb)).1
      let pu : Fin d → Euc[d] → ℝ := fun c ↦
        (localPolyRep hT (ConformingFE.toSubmoduleLM (u.coord c)) : Euc[d] → ℝ)
      let pq : Euc[d] → ℝ := (localPolyRep hT (ConformingFE.toSubmoduleLM q) : Euc[d] → ℝ)
      |∫ x in simplexFace b.1 b.2,
          ∑ m : Fin d, (∑ l : Fin d,
            ((gradient (pu m) x).ofLp l - (gradient (pu l) x).ofLp m) *
              (simplexOutwardNormal b.1 b.2).ofLp l) *
            (gradient pq x).ofLp m ∂μHE[d - 1]|
    else 0
  have hsum_abs : |boundaryCurlForm hmesh hΓ k_u k_p u q| ≤
      ∑ T ∈ mesh, ∑ i : Fin (d + 1), fTerm (T, i) := by
    rw [boundaryCurlForm_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hattach : ∑ b ∈ Γ_D.attach,
        |let hT : b.val.1 ∈ mesh := (mem_boundaryMeshFacets_iff.mp (hΓ b.property)).1
         let pu : Fin d → Euc[d] → ℝ := fun c ↦
           (localPolyRep hT (ConformingFE.toSubmoduleLM (u.coord c)) : Euc[d] → ℝ)
         let pq : Euc[d] → ℝ := (localPolyRep hT (ConformingFE.toSubmoduleLM q) : Euc[d] → ℝ)
         ∫ x in simplexFace b.val.1 b.val.2,
           ∑ m : Fin d, (∑ l : Fin d,
             ((gradient (pu m) x).ofLp l - (gradient (pu l) x).ofLp m) *
               (simplexOutwardNormal b.val.1 b.val.2).ofLp l) *
             (gradient pq x).ofLp m ∂μHE[d - 1]| = ∑ b ∈ Γ_D, fTerm b := by
      rw [← Finset.sum_attach Γ_D fTerm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      dsimp only [fTerm]; rw [dite_eq_left b.property]
    rw [hattach, ← Finset.sum_product']
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun b hb ↦ ?_) (fun b _ _ ↦ by
      dsimp only [fTerm]; split_ifs; positivity)
    exact Finset.mem_product.mpr ⟨(mem_boundaryMeshFacets_iff.mp (hΓ hb)).1, Finset.mem_univ _⟩
  let qCell : MeshSimplex[d] → ℝ := fun T ↦
    if hT : T ∈ mesh then
      ∫ x in T.closedInterior,
        ‖gradient (localPolyRep hT (ConformingFE.toSubmoduleLM q) : Euc[d] → ℝ) x‖ ^ 2
    else 0
  let uCell : MeshSimplex[d] → ℝ := fun T ↦
    if hT : T ∈ mesh then
      ∫ x in T.closedInterior,
        ∑ c : Fin d,
          ‖gradient (localPolyRep hT (ConformingFE.toSubmoduleLM (u.coord c)) : Euc[d] → ℝ) x‖ ^ 2
    else 0
  have hface_bound : ∀ (T : MeshSimplex[d]) (hT : T ∈ mesh) (i : Fin (d + 1)),
      fTerm (T, i) ≤
        σ * refSimplexTraceConstSq d k * (Metric.diam T.closedInterior)⁻¹ *
          Real.sqrt (qCell T) * Real.sqrt (uCell T) := fun T hT i ↦ by
    have hdiam_pos : 0 < Metric.diam T.closedInterior := diam_closedInterior_pos T
    have hσ0 : 0 ≤ σ := by linarith [hmesh.two_le_σ]
    have href0 : 0 ≤ refSimplexTraceConstSq d k := (refSimplexTraceConstSq_pos d k).le
    have hq_nn : 0 ≤ qCell T := by
      dsimp only [qCell]; rw [dite_eq_left hT]; exact integral_nonneg fun _ ↦ sq_nonneg _
    have hu_nn : 0 ≤ uCell T := by
      dsimp only [uCell]; rw [dite_eq_left hT]
      exact integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    by_cases hbi : (T, i) ∈ Γ_D
    · let pu : Fin d → Euc[d] → ℝ := fun c ↦
        (localPolyRep hT (ConformingFE.toSubmoduleLM (u.coord c)) : Euc[d] → ℝ)
      let pq : Euc[d] → ℝ := (localPolyRep hT (ConformingFE.toSubmoduleLM q) : Euc[d] → ℝ)
      let ν := simplexOutwardNormal T i
      let z : Euc[d] → Euc[d] := fun x ↦ WithLp.toLp 2 fun m : Fin d ↦
        ∑ l : Fin d, ((gradient (pu m) x).ofLp l - (gradient (pu l) x).ofLp m) * ν.ofLp l
      let gq : Euc[d] → Euc[d] := fun x ↦ gradient pq x
      let zu : Euc[d] → ℝ := fun x ↦ Real.sqrt (∑ c : Fin d, ‖gradient (pu c) x‖ ^ 2)
      have hcont_pu : ∀ c : Fin d, Continuous (gradient (pu c)) := fun c ↦
        (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp
          (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
            (localPolyRep hT (ConformingFE.toSubmoduleLM (u.coord c))).property).2
      have hcont_gq : Continuous gq :=
        (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp
          (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
            (localPolyRep hT (ConformingFE.toSubmoduleLM q)).property).2
      have hcont_z : Continuous z := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun m ↦
        continuous_finsetSum Finset.univ fun l _ ↦
          (((PiLp.continuous_apply 2 _ l).comp (hcont_pu m)).sub
            ((PiLp.continuous_apply 2 _ m).comp (hcont_pu l))).mul continuous_const)
      have hcont_zu : Continuous zu := Real.continuous_sqrt.comp
        (continuous_finsetSum Finset.univ fun c _ ↦ (hcont_pu c).norm.pow 2)
      have hinner_eq : (fun x ↦ ∑ m : Fin d, (∑ l : Fin d,
            ((gradient (pu m) x).ofLp l - (gradient (pu l) x).ofLp m) * ν.ofLp l) *
            (gradient pq x).ofLp m) = fun x ↦ ⟪z x, gq x⟫ := by
        ext x; rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp [z, gq, RCLike.inner_apply, conj_trivial, mul_comm]
      have h_z_ae : ∀ᵐ x ∂(μHE[d - 1]).restrict (simplexFace T i), ‖z x‖ ≤ zu x := by
        have hae_open : ∀ᵐ x ∂(μHE[d - 1]).restrict (simplexFace T i), x ∈ openSimplexFace T i := by
          rw [ae_restrict_iff' (measurableSet_simplexFace T i), MeasureTheory.ae_iff]
          have hnull := euclideanHausdorffMeasure_simplexFace_diff_openSimplexFace_eq_zero T i
          refine measure_mono_null (fun x hx ↦ ?_) hnull
          simp only [Set.mem_ofPred_eq, not_imp] at hx
          exact hx
        filter_upwards [hae_open] with x hx_open
        have hpu0 : ∀ c : Fin d, ∀ y ∈ simplexFace T i, pu c y = 0 := fun c y hy ↦ by
          have hu_y := hu (T, i) hbi y hy
          have hcoord : (u y).ofLp c = 0 := by rw [hu_y]; rfl
          exact (eqOn_localPolyRep hT (ConformingFE.toSubmoduleLM (u.coord c)) hy.1).symm.trans
            hcoord
        have hgrad_n : ∀ c : Fin d, gradient (pu c) x =
            ⟪gradient (pu c) x, ν⟫ • ν := fun c ↦
          gradient_eq_proj_normal_on_openSimplexFace T i
            (localPolyRep hT (ConformingFE.toSubmoduleLM (u.coord c))).property (hpu0 c) hx_open
        let a : Euc[d] := WithLp.toLp 2 fun c : Fin d ↦ ⟪gradient (pu c) x, ν⟫
        have hν_norm : ‖ν‖ = 1 := norm_simplexOutwardNormal T i
        have hza : z x = a - ⟪a, ν⟫ • ν := by
          ext m; simp only [z, a, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
          have hml : ∀ l : Fin d, (gradient (pu m) x).ofLp l - (gradient (pu l) x).ofLp m =
              a.ofLp m * ν.ofLp l - a.ofLp l * ν.ofLp m := fun l ↦ by
            rw [hgrad_n m, hgrad_n l]
            simp [a, smul_eq_mul]
          have hν_sq : ∑ l : Fin d, ν.ofLp l * ν.ofLp l = 1 := by
            have hnorm : ‖ν‖ ^ 2 = 1 := by rw [hν_norm, one_pow]
            rw [EuclideanSpace.real_norm_sq_eq] at hnorm
            simpa [sq] using hnorm
          calc ∑ l : Fin d, ((gradient (pu m) x).ofLp l - (gradient (pu l) x).ofLp m) * ν.ofLp l
              = ∑ l : Fin d, (a.ofLp m * (ν.ofLp l * ν.ofLp l) -
                  (ν.ofLp l * a.ofLp l) * ν.ofLp m) := Finset.sum_congr rfl fun l _ ↦ by
                rw [hml l]; ring
            _ = a.ofLp m * (∑ l : Fin d, ν.ofLp l * ν.ofLp l) -
                  (∑ l : Fin d, ν.ofLp l * a.ofLp l) * ν.ofLp m := by
                rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
            _ = a.ofLp m - (∑ l : Fin d, ν.ofLp l * a.ofLp l) * ν.ofLp m := by rw [hν_sq, mul_one]
        have hz_sq : ‖z x‖ ^ 2 ≤ ‖a‖ ^ 2 := by
          rw [hza, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
            real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
            real_inner_smul_right, real_inner_self_eq_norm_sq a, real_inner_self_eq_norm_sq ν,
            hν_norm, real_inner_comm ν a]
          nlinarith [sq_nonneg ⟪a, ν⟫]
        have ha_sq : ‖a‖ ^ 2 ≤ ∑ c : Fin d, ‖gradient (pu c) x‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          refine Finset.sum_le_sum fun c _ ↦ ?_
          calc (a.ofLp c) ^ 2 = ⟪gradient (pu c) x, ν⟫ ^ 2 := rfl
            _ ≤ (‖gradient (pu c) x‖ * ‖ν‖) ^ 2 := by
                refine sq_le_sq.mpr ?_
                rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
                exact abs_real_inner_le_norm (gradient (pu c) x) ν
            _ = ‖gradient (pu c) x‖ ^ 2 := by rw [hν_norm, mul_one]
        exact le_of_sq_le_sq (hz_sq.trans (ha_sq.trans_eq
          (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm)) (Real.sqrt_nonneg _)
      have hint_z_gq : IntegrableOn (fun x ↦ ‖z x‖ * ‖gq x‖) (simplexFace T i) μHE[d - 1] :=
        integrable_face_continuous (hcont_z.norm.mul hcont_gq.norm)
      have hint_zu_gq : IntegrableOn (fun x ↦ zu x * ‖gq x‖) (simplexFace T i) μHE[d - 1] :=
        integrable_face_continuous (hcont_zu.mul hcont_gq.norm)
      have habs_le_cs : |∫ x in simplexFace T i, ⟪z x, gq x⟫ ∂μHE[d - 1]| ≤
          Real.sqrt (∫ x in simplexFace T i, (zu x) ^ 2 ∂μHE[d - 1]) *
            Real.sqrt (∫ x in simplexFace T i, ‖gq x‖ ^ 2 ∂μHE[d - 1]) := by
        calc |∫ x in simplexFace T i, ⟪z x, gq x⟫ ∂μHE[d - 1]|
            = ‖∫ x in simplexFace T i, ⟪z x, gq x⟫ ∂μHE[d - 1]‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ x in simplexFace T i, ‖z x‖ * ‖gq x‖ ∂μHE[d - 1] := by
              refine (norm_integral_le_integral_norm _).trans
                (integral_mono (integrable_face_continuous (hcont_z.inner hcont_gq)).norm
                  hint_z_gq fun x ↦ ?_)
              simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm (z x) (gq x)
          _ ≤ ∫ x in simplexFace T i, zu x * ‖gq x‖ ∂μHE[d - 1] :=
              integral_mono_ae hint_z_gq hint_zu_gq
                (h_z_ae.mono fun _ h ↦ mul_le_mul_of_nonneg_right h (norm_nonneg _))
          _ ≤ Real.sqrt (∫ x in simplexFace T i, (zu x) ^ 2 ∂μHE[d - 1]) *
                Real.sqrt (∫ x in simplexFace T i, ‖gq x‖ ^ 2 ∂μHE[d - 1]) :=
              setIntegral_simplexFace_sq_mul_sq_le hcont_zu hcont_gq.norm
      have htrace_q : Metric.diam T.closedInterior *
            ∫ x in simplexFace T i, ‖gq x‖ ^ 2 ∂μHE[d - 1] ≤
          σ * refSimplexTraceConstSq d k * qCell T := by
        have hq_pt : ∀ x, ‖gq x‖ ^ 2 = ∑ m : Fin d, ((gradient pq x).ofLp m) ^ 2 := fun x ↦ by
          rw [EuclideanSpace.real_norm_sq_eq]
        have hint_face_m : ∀ m : Fin d,
            IntegrableOn (fun x ↦ ((gradient pq x).ofLp m) ^ 2) (simplexFace T i) μHE[d - 1] :=
          fun m ↦ integrable_face_continuous (((PiLp.continuous_apply 2 _ m).comp hcont_gq).pow 2)
        have hint_cell_m : ∀ m : Fin d,
            IntegrableOn (fun x ↦ ((gradient pq x).ofLp m) ^ 2) T.closedInterior volume := fun m ↦
          (((PiLp.continuous_apply 2 _ m).comp hcont_gq).pow 2).continuousOn.integrableOn_compact
            (isCompact_closedInterior T)
        simp_rw [hq_pt]
        rw [integral_finsetSum Finset.univ fun m _ ↦ hint_face_m m, Finset.mul_sum]
        calc ∑ m : Fin d, Metric.diam T.closedInterior *
              ∫ x in simplexFace T i, ((gradient pq x).ofLp m) ^ 2 ∂μHE[d - 1]
            ≤ ∑ m : Fin d, σ * refSimplexTraceConstSq d k *
                ∫ x in T.closedInterior, ((gradient pq x).ofLp m) ^ 2 := by
              refine Finset.sum_le_sum fun m _ ↦ diam_mul_setIntegral_simplexFace_sq_le_mul_sigma
                (hmesh.isShapeRegularSimplex hT) i ?_
              exact Module.polyFunSubmodule_mono (le_max_right k_u k_p)
                (gradComp_mem_polyFunSubmodule (localPolyRep hT (ConformingFE.toSubmoduleLM q)) m)
          _ = σ * refSimplexTraceConstSq d k * qCell T := by
              rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ fun m _ ↦ hint_cell_m m]
              dsimp only [qCell]; rw [dite_eq_left hT]
              refine congrArg (_ * ·) (integral_congr_ae (.of_forall fun x ↦
                (EuclideanSpace.real_norm_sq_eq _).symm))
      have htrace_u : Metric.diam T.closedInterior *
            ∫ x in simplexFace T i, (zu x) ^ 2 ∂μHE[d - 1] ≤
          σ * refSimplexTraceConstSq d k * uCell T := by
        have hzu_pt : ∀ x, (zu x) ^ 2 =
            ∑ c : Fin d, ∑ l : Fin d, ((gradient (pu c) x).ofLp l) ^ 2 := fun x ↦ by
          dsimp only [zu]; rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          exact Finset.sum_congr rfl fun c _ ↦ EuclideanSpace.real_norm_sq_eq _
        have hint_face_cl : ∀ c l : Fin d,
            IntegrableOn (fun x ↦ ((gradient (pu c) x).ofLp l) ^ 2) (simplexFace T i) μHE[d - 1] :=
          fun c l ↦ integrable_face_continuous
            (((PiLp.continuous_apply 2 _ l).comp (hcont_pu c)).pow 2)
        have hint_cell_cl : ∀ c l : Fin d,
            IntegrableOn (fun x ↦ ((gradient (pu c) x).ofLp l) ^ 2) T.closedInterior volume :=
          fun c l ↦ (((PiLp.continuous_apply 2 _ l).comp (hcont_pu c)).pow 2).continuousOn
            |>.integrableOn_compact (isCompact_closedInterior T)
        simp_rw [hzu_pt]
        rw [integral_finsetSum Finset.univ fun c _ ↦
            integrable_finsetSum Finset.univ fun l _ ↦ hint_face_cl c l]
        simp_rw [integral_finsetSum Finset.univ fun l _ ↦ hint_face_cl _ l, Finset.mul_sum]
        calc ∑ c : Fin d, ∑ l : Fin d, Metric.diam T.closedInterior *
              ∫ x in simplexFace T i, ((gradient (pu c) x).ofLp l) ^ 2 ∂μHE[d - 1]
            ≤ ∑ c : Fin d, ∑ l : Fin d, σ * refSimplexTraceConstSq d k *
                ∫ x in T.closedInterior, ((gradient (pu c) x).ofLp l) ^ 2 := by
              refine Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun l _ ↦
                diam_mul_setIntegral_simplexFace_sq_le_mul_sigma
                  (hmesh.isShapeRegularSimplex hT) i ?_
              exact Module.polyFunSubmodule_mono (le_max_left k_u k_p)
                (gradComp_mem_polyFunSubmodule
                  (localPolyRep hT (ConformingFE.toSubmoduleLM (u.coord c))) l)
          _ = σ * refSimplexTraceConstSq d k * uCell T := by
              simp_rw [← Finset.mul_sum,
                ← integral_finsetSum Finset.univ fun l _ ↦ hint_cell_cl _ l]
              rw [← integral_finsetSum Finset.univ fun c _ ↦
                integrable_finsetSum Finset.univ fun l _ ↦ hint_cell_cl c l]
              dsimp only [uCell]; rw [dite_eq_left hT]
              refine congrArg (_ * ·) (integral_congr_ae (.of_forall fun x ↦
                Finset.sum_congr rfl fun c _ ↦ (EuclideanSpace.real_norm_sq_eq _).symm))
      have hsqrt_q : Real.sqrt (Metric.diam T.closedInterior) *
            Real.sqrt (∫ x in simplexFace T i, ‖gq x‖ ^ 2 ∂μHE[d - 1]) ≤
          Real.sqrt (σ * refSimplexTraceConstSq d k) * Real.sqrt (qCell T) := by
        rw [← Real.sqrt_mul Metric.diam_nonneg, ← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt htrace_q
      have hsqrt_u : Real.sqrt (Metric.diam T.closedInterior) *
            Real.sqrt (∫ x in simplexFace T i, (zu x) ^ 2 ∂μHE[d - 1]) ≤
          Real.sqrt (σ * refSimplexTraceConstSq d k) * Real.sqrt (uCell T) := by
        rw [← Real.sqrt_mul Metric.diam_nonneg, ← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt htrace_u
      have hmul_diam : Metric.diam T.closedInterior *
            |∫ x in simplexFace T i,
              ∑ m : Fin d, (∑ l : Fin d,
                ((gradient (pu m) x).ofLp l - (gradient (pu l) x).ofLp m) * ν.ofLp l) *
                (gradient pq x).ofLp m ∂μHE[d - 1]| ≤
          σ * refSimplexTraceConstSq d k * Real.sqrt (qCell T) * Real.sqrt (uCell T) := by
        rw [hinner_eq]
        calc Metric.diam T.closedInterior *
              |∫ x in simplexFace T i, ⟪z x, gq x⟫ ∂μHE[d - 1]|
            ≤ Metric.diam T.closedInterior *
                (Real.sqrt (∫ x in simplexFace T i, (zu x) ^ 2 ∂μHE[d - 1]) *
                  Real.sqrt (∫ x in simplexFace T i, ‖gq x‖ ^ 2 ∂μHE[d - 1])) :=
              mul_le_mul_of_nonneg_left habs_le_cs hdiam_pos.le
          _ = (Real.sqrt (Metric.diam T.closedInterior) *
                  Real.sqrt (∫ x in simplexFace T i, ‖gq x‖ ^ 2 ∂μHE[d - 1])) *
                (Real.sqrt (Metric.diam T.closedInterior) *
                  Real.sqrt (∫ x in simplexFace T i, (zu x) ^ 2 ∂μHE[d - 1])) := by
              have hs := Real.mul_self_sqrt hdiam_pos.le
              linarith [show Metric.diam T.closedInterior *
                  (Real.sqrt (∫ x in simplexFace T i, (zu x) ^ 2 ∂μHE[d - 1]) *
                    Real.sqrt (∫ x in simplexFace T i, ‖gq x‖ ^ 2 ∂μHE[d - 1])) =
                (Real.sqrt (Metric.diam T.closedInterior) *
                  Real.sqrt (Metric.diam T.closedInterior)) *
                  (Real.sqrt (∫ x in simplexFace T i, (zu x) ^ 2 ∂μHE[d - 1]) *
                    Real.sqrt (∫ x in simplexFace T i, ‖gq x‖ ^ 2 ∂μHE[d - 1])) by rw [hs]]
          _ ≤ (Real.sqrt (σ * refSimplexTraceConstSq d k) * Real.sqrt (qCell T)) *
                (Real.sqrt (σ * refSimplexTraceConstSq d k) * Real.sqrt (uCell T)) :=
              mul_le_mul hsqrt_q hsqrt_u (by positivity) (by positivity)
          _ = σ * refSimplexTraceConstSq d k * Real.sqrt (qCell T) * Real.sqrt (uCell T) := by
              rw [show (Real.sqrt (σ * refSimplexTraceConstSq d k) * Real.sqrt (qCell T)) *
                  (Real.sqrt (σ * refSimplexTraceConstSq d k) * Real.sqrt (uCell T)) =
                (Real.sqrt (σ * refSimplexTraceConstSq d k) *
                  Real.sqrt (σ * refSimplexTraceConstSq d k)) *
                  Real.sqrt (qCell T) * Real.sqrt (uCell T) by ring,
                Real.mul_self_sqrt (by positivity)]
      calc fTerm (T, i)
          = (Metric.diam T.closedInterior)⁻¹ *
              (Metric.diam T.closedInterior *
                |∫ x in simplexFace T i,
                  ∑ m : Fin d, (∑ l : Fin d,
                    ((gradient (pu m) x).ofLp l - (gradient (pu l) x).ofLp m) * ν.ofLp l) *
                    (gradient pq x).ofLp m ∂μHE[d - 1]|) := by
            dsimp only [fTerm]
            rw [dite_eq_left hbi, ← mul_assoc, inv_mul_cancel₀ hdiam_pos.ne', one_mul]
        _ ≤ (Metric.diam T.closedInterior)⁻¹ *
              (σ * refSimplexTraceConstSq d k * Real.sqrt (qCell T) * Real.sqrt (uCell T)) :=
            mul_le_mul_of_nonneg_left hmul_diam (inv_nonneg.mpr hdiam_pos.le)
        _ = σ * refSimplexTraceConstSq d k * (Metric.diam T.closedInterior)⁻¹ *
              Real.sqrt (qCell T) * Real.sqrt (uCell T) := by ring
    · dsimp only [fTerm]; rw [dite_eq_right hbi]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hσ0 href0) (inv_nonneg.mpr hdiam_pos.le))
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hcell_sum : ∑ T ∈ mesh, ∑ i : Fin (d + 1), fTerm (T, i) ≤
      Q * C_tr ^ 2 * (simplexMeshDiam mesh)⁻¹ *
        ∑ T ∈ mesh, Real.sqrt (qCell T) * Real.sqrt (uCell T) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun T hT ↦ ?_
    have hinv_le := hmesh.diam_inv_le_Q_mul_inv hT
    have hσ_le : σ ≤ max σ 1 := le_max_left σ 1
    have href0 : 0 ≤ refSimplexTraceConstSq d k := (refSimplexTraceConstSq_pos d k).le
    have hsq_nn : 0 ≤ Real.sqrt (qCell T) * Real.sqrt (uCell T) := by positivity
    calc ∑ i : Fin (d + 1), fTerm (T, i)
        ≤ ∑ _i : Fin (d + 1),
            σ * refSimplexTraceConstSq d k * (Metric.diam T.closedInterior)⁻¹ *
              Real.sqrt (qCell T) * Real.sqrt (uCell T) :=
          Finset.sum_le_sum fun i _ ↦ hface_bound T hT i
      _ = ((d : ℝ) + 1) * σ * refSimplexTraceConstSq d k *
            ((Metric.diam T.closedInterior)⁻¹ * (Real.sqrt (qCell T) * Real.sqrt (uCell T))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]; ring
      _ ≤ ((d : ℝ) + 1) * max σ 1 * refSimplexTraceConstSq d k *
            ((Q * (simplexMeshDiam mesh)⁻¹) * (Real.sqrt (qCell T) * Real.sqrt (uCell T))) := by
          refine mul_le_mul ?_ (mul_le_mul_of_nonneg_right hinv_le hsq_nn) (by positivity)
            (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ href0
          exact mul_le_mul_of_nonneg_left hσ_le (by positivity)
      _ = Q * C_tr ^ 2 * (simplexMeshDiam mesh)⁻¹ *
            (Real.sqrt (qCell T) * Real.sqrt (uCell T)) := by
          dsimp only [C_tr]; rw [discreteTraceConst_sq]; ring
  have hcs_mesh : ∑ T ∈ mesh, Real.sqrt (qCell T) * Real.sqrt (uCell T) ≤
      Real.sqrt (∑ T ∈ mesh, qCell T) * Real.sqrt (∑ T ∈ mesh, uCell T) := by
    have hq_nn : ∀ T ∈ mesh, 0 ≤ qCell T := fun T hT ↦ by
      dsimp only [qCell]; rw [dite_eq_left hT]; exact integral_nonneg fun _ ↦ sq_nonneg _
    have hu_nn : ∀ T ∈ mesh, 0 ≤ uCell T := fun T hT ↦ by
      dsimp only [uCell]; rw [dite_eq_left hT]
      exact integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq mesh
      (fun T ↦ Real.sqrt (qCell T)) (fun T ↦ Real.sqrt (uCell T))
    have hq_eq : ∑ T ∈ mesh, Real.sqrt (qCell T) ^ 2 = ∑ T ∈ mesh, qCell T :=
      Finset.sum_congr rfl fun T hT ↦ Real.sq_sqrt (hq_nn T hT)
    have hu_eq : ∑ T ∈ mesh, Real.sqrt (uCell T) ^ 2 = ∑ T ∈ mesh, uCell T :=
      Finset.sum_congr rfl fun T hT ↦ Real.sq_sqrt (hu_nn T hT)
    rw [hq_eq, hu_eq] at hsq
    have hrhs : (∑ T ∈ mesh, qCell T) * ∑ T ∈ mesh, uCell T =
        (Real.sqrt (∑ T ∈ mesh, qCell T) * Real.sqrt (∑ T ∈ mesh, uCell T)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg hq_nn), Real.sq_sqrt (Finset.sum_nonneg hu_nn)]
    exact le_of_sq_le_sq (hsq.trans_eq hrhs) (by positivity)
  have hq_norm : ∑ T ∈ mesh, qCell T = pressureGradNormSq hmesh k_p q := by
    have hint_q : IntegrableOn (fun x ↦ ⟪q.grad x, q.grad x⟫) Ω volume :=
      (memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM q)).norm.integrable_sq.congr
        (.of_forall fun _ ↦ (real_inner_self_eq_norm_sq _).symm)
    rw [pressureGradNormSq_def, pressureGradInner_def,
      hmesh.setIntegral_eq_sum_closedInterior hint_q]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    dsimp only [qCell]; rw [dite_eq_left hT]
    refine integral_congr_ae ?_
    filter_upwards [hmesh.piecewiseGrad_ae_eq_on_closedInterior hT (ConformingFE.toSubmoduleLM q)]
      with x hx
    have hqx : q.grad x =
        gradient (localPolyRep hT (ConformingFE.toSubmoduleLM q) : Euc[d] → ℝ) x := hx
    rw [hqx, real_inner_self_eq_norm_sq]
  have hu_norm : ∑ T ∈ mesh, uCell T = gradNormSq hmesh k_u u := by
    have hint_u : IntegrableOn (fun x ↦ ∑ c : Fin d, ⟪u.compGrad c x, u.compGrad c x⟫) Ω volume :=
      integrable_finsetSum Finset.univ fun c _ ↦
        integrableOn_inner_of_memLp
          (memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM (u.coord c)))
          (memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM (u.coord c)))
    rw [gradNormSq_def, gradInner_def, hmesh.setIntegral_eq_sum_closedInterior hint_u]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    dsimp only [uCell]; rw [dite_eq_left hT]
    refine integral_congr_ae ?_
    filter_upwards [Filter.eventually_all.2 fun c ↦
      hmesh.piecewiseGrad_ae_eq_on_closedInterior hT (ConformingFE.toSubmoduleLM (u.coord c))]
      with x hcx
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hcux : u.compGrad c x =
        gradient (localPolyRep hT (ConformingFE.toSubmoduleLM (u.coord c)) : Euc[d] → ℝ) x := hcx c
    rw [hcux, real_inner_self_eq_norm_sq]
  have hpref : 0 ≤ Q * C_tr ^ 2 * (simplexMeshDiam mesh)⁻¹ :=
    mul_nonneg (mul_nonneg hmesh.Q_pos.le (sq_nonneg C_tr))
      (inv_nonneg.mpr (simplexMeshDiam_nonneg mesh))
  calc |boundaryCurlForm hmesh hΓ k_u k_p u q|
      ≤ ∑ T ∈ mesh, ∑ i : Fin (d + 1), fTerm (T, i) := hsum_abs
    _ ≤ Q * C_tr ^ 2 * (simplexMeshDiam mesh)⁻¹ *
          ∑ T ∈ mesh, Real.sqrt (qCell T) * Real.sqrt (uCell T) := hcell_sum
    _ ≤ Q * C_tr ^ 2 * (simplexMeshDiam mesh)⁻¹ *
          (Real.sqrt (∑ T ∈ mesh, qCell T) * Real.sqrt (∑ T ∈ mesh, uCell T)) :=
        mul_le_mul_of_nonneg_left hcs_mesh hpref
    _ = Q * C_tr ^ 2 * (simplexMeshDiam mesh)⁻¹ *
          pressureGradNorm hmesh k_p q * gradNorm hmesh k_u u := by
        rw [hq_norm, hu_norm, ← pressureGradNorm_def, ← gradNorm_def]; ring

end BoundaryCurlTrace

end FiniteElement

end

module

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.PlanarSobolevKernel
public import TauCeti.Analysis.Sobolev.Wkp.Restriction

import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import TauCeti.Analysis.Calculus.IteratedGradient.Multilinear
import TauCeti.Analysis.Distribution.TestFunction.Basic
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Compactness
import TauCeti.Analysis.Sobolev.Wkp.StarConvex
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Local Lagrange Nodal Interpolation, Bramble–Hilbert Compactness, and Affine Scaling

This module builds the local simplicial Lagrange nodal interpolation operator and Bramble–Hilbert
error theory on planar triangles (`T : Affine.Simplex ℝ Euc[2] 2`) for every polynomial degree
`k ≥ 1`, directly on `TauCeti.Wkp` and `TauCeti.W1p`:

1. **Local Lagrange nodal interpolation**: `simplexLagrangeInterpFun T k` on functions
   `Euc[d] → ℝ`, affine equivariance `simplexLagrangeInterpFun_comp_simplexChart` along
   `simplexChart T`, continuous boundary extension `triangleWkpToBCFL` / `triangleWkpToCont` for
   `W^{k+1,2}(int T)` (`k ≥ 1`), and bounded linear operator
   `triangleNodalInterpW1pL T hk : Wkp volume (triangleOpens T) 2 (k + 1) →L[ℝ] W1p ...`.
2. **Peetre compactness Bramble–Hilbert on `refTriangle2D`**: using compactness of
   `Wkp.lowerOrderL`, finite-dimensionality of `ker (iteratedGradient k) = P_k`, and exact
   reproduction `I_h p = p` for `p ∈ P_k`, `exists_refTriangle2D_brambleHilbert` yields
   `brambleHilbertRefConst k hk > 0` with
   `‖Wkp.firstOrder k u - triangleNodalInterpW1pL refTriangle2D hk u‖ ≤ C * ‖iteratedGradient k u‖`.
3. **Affine scaling on shape-regular planar triangles**: explicit operator-norm bounds on
   `(simplexChart T).linear` (`≤ 2 * diam T`) and `(simplexChart T).symm.linear`
   (`≤ σ / diam T` under `IsShapeRegularSimplex T σ`), combined with test-function density, yield
   * `norm_value_sub_triangleNodalInterpW1pL_le`: `L^2(int T)` error bound `O(h_T^{k+1})`;
   * `norm_gradient_sub_triangleNodalInterpW1pL_le`: `H^1(int T)` error bound `O(σ * h_T^k)`.

## Main declarations

* `FiniteElement.simplexLagrangeInterpFun`,
  `FiniteElement.simplexLagrangeInterpFun_comp_simplexChart`.
* `FiniteElement.triangleOpens`, `FiniteElement.triangleWkpToBCFL`,
  `FiniteElement.triangleWkpToCont`, `FiniteElement.triangleNodalInterpW1pL`.
* `FiniteElement.exists_refTriangle2D_brambleHilbert`, `FiniteElement.brambleHilbertRefConst`.
* `FiniteElement.norm_value_sub_triangleNodalInterpW1pL_le`,
  `FiniteElement.norm_gradient_sub_triangleNodalInterpW1pL_le`.

## References

* Xuejun Xu, Shangyou Zhang, *A family of stabilizer-free virtual elements on triangular
  meshes*, arXiv:2309.09660 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace FiniteElement

open Bornology Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal NNReal
  RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

section LocalInterpolationAndBrambleHilbert

/-- Local simplicial degree-`k` Lagrange nodal interpolation operator on functions `Euc[d] → ℝ`. -/
def simplexLagrangeInterpFun {d : ℕ} (T : MeshSimplex[d]) (k : ℕ) :
    (Euc[d] → ℝ) →ₗ[ℝ] (Euc[d] → ℝ) :=
  (T.isUnisolvent_polyFunSubmodule_euclidean_principalNode k).nodalInterpolant

theorem simplexLagrangeInterpFun_def {d : ℕ} (T : MeshSimplex[d]) (k : ℕ) (f : Euc[d] → ℝ) :
    simplexLagrangeInterpFun T k f =
      (T.isUnisolvent_polyFunSubmodule_euclidean_principalNode k).nodalInterpolant f := rfl

theorem simplexLagrangeInterpFun_mem {d : ℕ} (T : MeshSimplex[d]) (k : ℕ) (f : Euc[d] → ℝ) :
    simplexLagrangeInterpFun T k f ∈ Module.polyFunSubmodule Euc[d] k :=
  (T.isUnisolvent_polyFunSubmodule_euclidean_principalNode k).nodalInterpolant_mem f

@[simp, grind =]
theorem simplexLagrangeInterpFun_apply_principalNode {d : ℕ} (T : MeshSimplex[d]) (k : ℕ)
    (f : Euc[d] → ℝ) (α : MvPolynomial.PrincipalLattice d k) :
    simplexLagrangeInterpFun T k f (T.principalNode α) = f (T.principalNode α) :=
  (T.isUnisolvent_polyFunSubmodule_euclidean_principalNode k).apply_nodalInterpolant f α

theorem simplexLagrangeInterpFun_of_mem {d : ℕ} (T : MeshSimplex[d]) (k : ℕ) {p : Euc[d] → ℝ}
    (hp : p ∈ Module.polyFunSubmodule Euc[d] k) :
    simplexLagrangeInterpFun T k p = p :=
  (T.isUnisolvent_polyFunSubmodule_euclidean_principalNode k).nodalInterpolant_of_mem hp

@[simp]
theorem simplexChart_principalNode {d : ℕ} (T : MeshSimplex[d]) (k : ℕ)
    (α : MvPolynomial.PrincipalLattice d k) :
    simplexChart T ((refSimplex d).principalNode α) = T.principalNode α := by
  rw [Affine.Simplex.principalNode_def, Affine.Simplex.principalNode_def]
  change (simplexChart T).toAffineMap (Finset.univ.affineCombination ℝ (refSimplex d).points
    (Affine.Simplex.principalWeights d k α)) = _
  rw [Finset.univ.map_affineCombination (refSimplex d).points
    (Affine.Simplex.principalWeights d k α) (Affine.Simplex.sum_principalWeights α)
    (simplexChart T).toAffineMap,
    show ((simplexChart T).toAffineMap ∘ (refSimplex d).points) = T.points from
      funext fun i ↦ simplexChart_apply_vertex T i]

theorem simplexLagrangeInterpFun_comp_simplexChart {d : ℕ} (T : MeshSimplex[d]) (k : ℕ)
    (f : Euc[d] → ℝ) :
    simplexLagrangeInterpFun T k f ∘ simplexChart T =
      simplexLagrangeInterpFun (refSimplex d) k (f ∘ simplexChart T) := by
  have hsub : simplexLagrangeInterpFun T k f ∘ simplexChart T -
      simplexLagrangeInterpFun (refSimplex d) k (f ∘ simplexChart T) ∈
        Module.polyFunSubmodule Euc[d] k :=
    Submodule.sub_mem _ ((comp_simplexChart_mem_polyFunSubmodule T).mpr
      (simplexLagrangeInterpFun_mem T k f))
      (simplexLagrangeInterpFun_mem (refSimplex d) k (f ∘ simplexChart T))
  have hdiff := (refSimplex d).eq_zero_of_forall_apply_euclidean_principalNode_eq_zero hsub
    fun α ↦ by
      simp only [Pi.sub_apply, Function.comp_apply, simplexChart_principalNode,
        simplexLagrangeInterpFun_apply_principalNode]
      exact sub_self _
  exact sub_eq_zero.mp hdiff

/-- The open interior `interior T.closedInterior` packaged as an `Opens Euc[d]`. -/
def triangleOpens {d : ℕ} (T : MeshSimplex[d]) : Opens Euc[d] :=
  ⟨interior T.closedInterior, isOpen_interior⟩

@[simp]
theorem coe_triangleOpens {d : ℕ} (T : MeshSimplex[d]) :
    (triangleOpens T : Set Euc[d]) = interior T.closedInterior := rfl

lemma convex_triangleOpens {d : ℕ} (T : MeshSimplex[d]) :
    Convex ℝ (triangleOpens T : Set Euc[d]) :=
  (T.convexHull_eq_closedInterior ▸ convex_convexHull ℝ (Set.range T.points)).interior

lemma isBounded_triangleOpens {d : ℕ} (T : MeshSimplex[d]) :
    Bornology.IsBounded (triangleOpens T : Set Euc[d]) :=
  (isBounded_closedInterior T).subset interior_subset

/-- Bounded continuous representative map `W^{k+1,2}(int T) →L[ℝ] C_b(T)` for `k ≥ 1`. -/
def triangleWkpToBCFL (T : MeshSimplex[2]) {k : ℕ} (hk : 1 ≤ k) :
    Wkp volume (triangleOpens T) 2 (k + 1) →L[ℝ] (T.closedInterior →ᵇ ℝ) :=
  let bcfMap := (exists_boundedContinuousL_of_convex (convex_triangleOpens T)
    (isBounded_triangleOpens T) hk).choose
  let hcl : (T.closedInterior : Set Euc[2]) = closure (triangleOpens T : Set Euc[2]) :=
    (closure_interior_closedInterior T).symm
  let fCl : C(T.closedInterior, closure (triangleOpens T : Set Euc[2])) :=
    ⟨fun x ↦ ⟨x.val, hcl ▸ x.property⟩, continuous_subtypeVal.subtype_mk _⟩
  LinearMap.mkContinuous
    { toFun := fun u ↦ (bcfMap u).compContinuous fCl
      map_add' := fun u v ↦ by
        ext x
        simp only [BoundedContinuousFunction.compContinuous_apply, map_add, add_apply]
      map_smul' := fun c u ↦ by
        ext x
        simp only [BoundedContinuousFunction.compContinuous_apply, map_smul, smul_apply,
          smul_eq_mul, RingHom.id_apply] }
    ‖bcfMap‖ fun u ↦
      (BoundedContinuousFunction.norm_compContinuous_le _ _).trans (bcfMap.le_opNorm u)

/-- Continuous extension `Euc[2] → ℝ` of `u ∈ W^{k+1,2}(int T)` on `T.closedInterior` (`k ≥ 1`).
-/
def triangleWkpToCont (T : MeshSimplex[2]) {k : ℕ} (hk : 1 ≤ k)
    (u : Wkp volume (triangleOpens T) 2 (k + 1)) (x : Euc[2]) : ℝ :=
  @dite ℝ (x ∈ T.closedInterior) (Classical.dec _)
    (fun hx ↦ triangleWkpToBCFL T hk u ⟨x, hx⟩) (fun _ ↦ 0)

@[simp, grind =]
theorem triangleWkpToCont_of_mem (T : MeshSimplex[2]) {k : ℕ} (hk : 1 ≤ k)
    (u : Wkp volume (triangleOpens T) 2 (k + 1)) {x : Euc[2]} (hx : x ∈ T.closedInterior) :
    triangleWkpToCont T hk u x = triangleWkpToBCFL T hk u ⟨x, hx⟩ := by
  rw [triangleWkpToCont]; exact dite_eq_left hx

@[simp, grind =]
theorem triangleWkpToCont_of_notMem (T : MeshSimplex[2]) {k : ℕ} (hk : 1 ≤ k)
    (u : Wkp volume (triangleOpens T) 2 (k + 1)) {x : Euc[2]} (hx : x ∉ T.closedInterior) :
    triangleWkpToCont T hk u x = 0 := by
  rw [triangleWkpToCont]; exact dite_eq_right hx

theorem continuousOn_triangleWkpToCont (T : MeshSimplex[2]) {k : ℕ} (hk : 1 ≤ k)
    (u : Wkp volume (triangleOpens T) 2 (k + 1)) :
    ContinuousOn (triangleWkpToCont T hk u) T.closedInterior := by
  have hc : Continuous fun x : T.closedInterior ↦ triangleWkpToBCFL T hk u x :=
    (triangleWkpToBCFL T hk u).continuous
  rw [continuousOn_iff_continuous_domRestrict]
  convert hc using 1
  ext x
  exact triangleWkpToCont_of_mem T hk u x.property

theorem triangleWkpToCont_ae_eq (T : MeshSimplex[2]) {k : ℕ} (hk : 1 ≤ k)
    (u : Wkp volume (triangleOpens T) 2 (k + 1)) :
    (Wkp.value (k + 1) u : Euc[2] → ℝ) =ᵐ[volume.restrict (interior T.closedInterior)]
      triangleWkpToCont T hk u := by
  have hspec := (exists_boundedContinuousL_of_convex (convex_triangleOpens T)
    (isBounded_triangleOpens T) hk).choose_spec u
  filter_upwards [ae_restrict_of_ae hspec, ae_restrict_mem isOpen_interior.measurableSet]
    with x hx hmem
  have h1 := hx hmem
  rw [triangleWkpToCont_of_mem T hk u (interior_subset hmem)]
  change Wkp.value (k + 1) u x = (exists_boundedContinuousL_of_convex (convex_triangleOpens T)
    (isBounded_triangleOpens T) hk).choose u ⟨x, subset_closure hmem⟩
  exact h1.symm

theorem triangleWkpToCont_eq_of_continuousOn (T : MeshSimplex[2]) {k : ℕ} (hk : 1 ≤ k)
    (u : Wkp volume (triangleOpens T) 2 (k + 1)) {g : Euc[2] → ℝ}
    (hg : ContinuousOn g T.closedInterior)
    (hug : (Wkp.value (k + 1) u : Euc[2] → ℝ) =ᵐ[volume.restrict (interior T.closedInterior)] g) :
    EqOn (triangleWkpToCont T hk u) g T.closedInterior := by
  have heq_int : EqOn (triangleWkpToCont T hk u) g (interior T.closedInterior) :=
    Measure.eqOn_open_of_ae_eq ((triangleWkpToCont_ae_eq T hk u).symm.trans hug) isOpen_interior
      ((continuousOn_triangleWkpToCont T hk u).mono interior_subset) (hg.mono interior_subset)
  intro x hx
  have hcl : x ∈ closure (interior T.closedInterior) :=
    (closure_interior_closedInterior T).symm ▸ hx
  have : (nhdsWithin x (interior T.closedInterior)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp hcl
  exact tendsto_nhds_unique
    ((continuousOn_triangleWkpToCont T hk u x hx).mono_left (nhdsWithin_mono x interior_subset))
    (((hg x hx).mono_left (nhdsWithin_mono x interior_subset)).congr'
      (eventuallyEq_nhdsWithin_iff.mpr (.of_forall fun _ hy ↦ (heq_int hy).symm)))

lemma memLp_triangleOpens_of_continuous (T : MeshSimplex[2]) {G : Type*}
    [NormedAddCommGroup G] {f : Euc[2] → G}
    (hf : Continuous f) : MemLp f 2 (volume.restrict (triangleOpens T : Set Euc[2])) := by
  have hfin : IsFiniteMeasure (volume.restrict (triangleOpens T : Set Euc[2])) :=
    ⟨by rw [Measure.restrict_apply_univ, coe_triangleOpens]
        exact (isBounded_interior_closedInterior T).measure_lt_top⟩
  exact (TauCeti.memLp_top_of_continuousOn_closure (Ω := triangleOpens T) volume
    (isBounded_triangleOpens T) hf.continuousOn).mono_exponent le_top

/-- Embed a `C^1` function on `ℝ²` into `W^{1,2}(int T)`. -/
def contDiff1ToTriangleW1p (T : MeshSimplex[2]) {f : Euc[2] → ℝ}
    (hf : ContDiff ℝ 1 f) : W1p volume (triangleOpens T) 2 :=
  let hmf := memLp_triangleOpens_of_continuous T hf.continuous
  let hcg : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ Euc[2]).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
  let hmg := memLp_triangleOpens_of_continuous T hcg
  W1p.mk (hmf.toLp f) (hmg.toLp (gradient f)) <| by
    refine ((TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hf.contDiffOn).congr_ae
      hmf.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hmg.coeFn_toLp] with x hx; rw [hx]

theorem value_contDiff1ToTriangleW1p_ae (T : MeshSimplex[2]) {f : Euc[2] → ℝ}
    (hf : ContDiff ℝ 1 f) :
    (W1p.value (contDiff1ToTriangleW1p T hf) : Euc[2] → ℝ) =ᵐ[volume.restrict (triangleOpens T)]
      f := by
  rw [contDiff1ToTriangleW1p, W1p.value_mk]
  exact (memLp_triangleOpens_of_continuous T hf.continuous).coeFn_toLp

theorem gradient_contDiff1ToTriangleW1p_ae (T : MeshSimplex[2]) {f : Euc[2] → ℝ}
    (hf : ContDiff ℝ 1 f) :
    (W1p.gradient (contDiff1ToTriangleW1p T hf) : Euc[2] → Euc[2])
      =ᵐ[volume.restrict (triangleOpens T)] gradient f := by
  rw [contDiff1ToTriangleW1p, W1p.gradient_mk]
  exact (memLp_triangleOpens_of_continuous T
    ((InnerProductSpace.toDual ℝ Euc[2]).symm.continuous.comp
      (hf.continuous_fderiv one_ne_zero))).coeFn_toLp

/-- Continuous evaluation at the `α`-th principal lattice node on `W^{k+1,2}(int T)` (`k ≥ 1`).
-/
def triangleNodeEvalL (T : MeshSimplex[2]) {k : ℕ} (hk : 1 ≤ k)
    (α : MvPolynomial.PrincipalLattice 2 k) :
    Wkp volume (triangleOpens T) 2 (k + 1) →L[ℝ] ℝ :=
  let pt : T.closedInterior := ⟨T.principalNode α, T.principalNode_mem_closedInterior α⟩
  (LinearMap.mkContinuous
    { toFun := fun f : T.closedInterior →ᵇ ℝ ↦ f pt
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun f ↦ by
      change |f pt| ≤ 1 * ‖f‖
      rw [one_mul, ← Real.norm_eq_abs]
      exact f.norm_coe_le_norm pt).comp
    (triangleWkpToBCFL T hk)

theorem triangleNodeEvalL_apply (T : MeshSimplex[2]) {k : ℕ} (hk : 1 ≤ k)
    (α : MvPolynomial.PrincipalLattice 2 k) (u : Wkp volume (triangleOpens T) 2 (k + 1)) :
    triangleNodeEvalL T hk α u = triangleWkpToCont T hk u (T.principalNode α) := by
  simp only [triangleNodeEvalL, ContinuousLinearMap.comp_apply, LinearMap.mkContinuous_apply]
  exact (triangleWkpToCont_of_mem T hk u (T.principalNode_mem_closedInterior α)).symm

/-- Local degree-`k` Lagrange nodal interpolation operator
`W^{k+1,2}(int T) →L[ℝ] W^{1,2}(int T)` on a planar triangle `T` (`k ≥ 1`). -/
def triangleNodalInterpW1pL (T : MeshSimplex[2]) {k : ℕ} (hk : 1 ≤ k) :
    Wkp volume (triangleOpens T) 2 (k + 1) →L[ℝ] W1p volume (triangleOpens T) 2 :=
  ∑ α : MvPolynomial.PrincipalLattice 2 k,
    (triangleNodeEvalL T hk α).smulRight
      (contDiff1ToTriangleW1p T (analyticOnNhd_of_mem_polyFunSubmodule
        ((T.isUnisolvent_polyFunSubmodule_euclidean_principalNode k).nodalBasis
          α).property).contDiff)

private lemma coeFn_sum_Lp {E : Type*} [MeasurableSpace E] {μ : Measure E} {ι : Type*}
    (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    ((∑ i ∈ s, f i : Lp ℝ 2 μ) : E → ℝ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    simpa only [Finset.sum_empty, Pi.zero_apply] using hx
  | @insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx1 hx2
    rw [Finset.sum_insert ha, hx1, Pi.add_apply, hx2, Finset.sum_insert ha]

theorem value_triangleNodalInterpW1pL_ae (T : MeshSimplex[2]) {k : ℕ} (hk : 1 ≤ k)
    (u : Wkp volume (triangleOpens T) 2 (k + 1)) :
    (W1p.value (triangleNodalInterpW1pL T hk u) : Euc[2] → ℝ)
      =ᵐ[volume.restrict (interior T.closedInterior)]
        simplexLagrangeInterpFun T k (triangleWkpToCont T hk u) := by
  let hθ_cd : ∀ α : MvPolynomial.PrincipalLattice 2 k, ContDiff ℝ 1
      (((T.isUnisolvent_polyFunSubmodule_euclidean_principalNode k).nodalBasis α : Euc[2] → ℝ)) :=
    fun α ↦ (analyticOnNhd_of_mem_polyFunSubmodule
      ((T.isUnisolvent_polyFunSubmodule_euclidean_principalNode k).nodalBasis α).property).contDiff
  have hval : W1p.value (triangleNodalInterpW1pL T hk u) =
      ∑ α : MvPolynomial.PrincipalLattice 2 k,
        (triangleNodeEvalL T hk α u) • W1p.value (contDiff1ToTriangleW1p T (hθ_cd α)) := by
    rw [triangleNodalInterpW1pL, sum_apply, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [ContinuousLinearMap.smulRight_apply, map_smul]
  rw [hval]
  filter_upwards [coeFn_sum_Lp Finset.univ (fun α ↦
      (triangleNodeEvalL T hk α u) • W1p.value (contDiff1ToTriangleW1p T (hθ_cd α))),
    (Filter.eventually_all).2 fun α ↦ Lp.coeFn_smul (triangleNodeEvalL T hk α u)
      (W1p.value (contDiff1ToTriangleW1p T (hθ_cd α))),
    (Filter.eventually_all).2 fun α ↦ value_contDiff1ToTriangleW1p_ae T (hθ_cd α)]
    with x hsum hsmul hbasis
  rw [hsum]
  simp only [simplexLagrangeInterpFun, Submodule.IsUnisolvent.nodalInterpolant_def,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, LinearMap.proj_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [hsmul α, Pi.smul_apply, smul_eq_mul, hbasis α, triangleNodeEvalL_apply]

theorem eq_of_gradient_triangleNodalInterpW1pL_ae (T : MeshSimplex[2]) {k : ℕ} (hk : 1 ≤ k)
    (u : Wkp volume (triangleOpens T) 2 (k + 1)) :
    triangleNodalInterpW1pL T hk u =
      contDiff1ToTriangleW1p T (analyticOnNhd_of_mem_polyFunSubmodule
        (simplexLagrangeInterpFun_mem T k (triangleWkpToCont T hk u))).contDiff := by
  apply W1p.ext_value
  apply Lp.ext
  exact (value_triangleNodalInterpW1pL_ae T hk u).trans
    (value_contDiff1ToTriangleW1p_ae T _).symm

theorem gradient_triangleNodalInterpW1pL_ae (T : MeshSimplex[2]) {k : ℕ} (hk : 1 ≤ k)
    (u : Wkp volume (triangleOpens T) 2 (k + 1)) :
    (W1p.gradient (triangleNodalInterpW1pL T hk u) : Euc[2] → Euc[2])
      =ᵐ[volume.restrict (interior T.closedInterior)]
        gradient (simplexLagrangeInterpFun T k (triangleWkpToCont T hk u)) := by
  rw [eq_of_gradient_triangleNodalInterpW1pL_ae T hk u]
  exact gradient_contDiff1ToTriangleW1p_ae T _

private lemma exists_op_bound_of_compact_estimate_of_ker_le
    {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T_ker : E →L[ℝ] F) (K_comp : E →L[ℝ] G) (E_ref : E →L[ℝ] H)
    (hK : IsCompactOperator K_comp) (hbound : ∀ u, ‖u‖ ≤ (1 : ℝ) * ‖T_ker u‖ + ‖K_comp u‖)
    (hker_le : T_ker.ker ≤ E_ref.ker) :
    ∃ C : ℝ, 0 < C ∧ ∀ u, ‖E_ref u‖ ≤ C * ‖T_ker u‖ := by
  have : FiniteDimensional ℝ T_ker.ker :=
    T_ker.finiteDimensional_ker_of_compact_estimate hK hbound
  obtain ⟨M, hM_closed, hM_compl⟩ :=
    (Submodule.ClosedComplemented.of_finiteDimensional T_ker.ker).exists_isClosed_isCompl
  obtain ⟨c, hcpos, hc⟩ :=
    T_ker.exists_pos_mul_norm_le_of_compact_estimate hK hbound hM_closed hM_compl.disjoint
  refine ⟨(‖E_ref‖ + 1) / c, by positivity, fun u ↦ ?_⟩
  obtain ⟨p, hp, m, hm, hpm⟩ := Submodule.mem_sup.mp
    (hM_compl.sup_eq_top ▸ (Submodule.mem_top : u ∈ ⊤))
  rw [← hpm]
  have hp_E : E_ref p = 0 := LinearMap.mem_ker.mp (hker_le hp)
  have hp_T : T_ker p = 0 := LinearMap.mem_ker.mp hp
  have hm_norm : ‖m‖ ≤ c⁻¹ * ‖T_ker m‖ := (le_inv_mul_iff₀ hcpos).mpr (hc m hm)
  rw [map_add, hp_E, zero_add, map_add, hp_T, zero_add]
  calc ‖E_ref m‖ ≤ ‖E_ref‖ * ‖m‖ := E_ref.le_opNorm m
    _ ≤ (‖E_ref‖ + 1) * ‖m‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg m)
    _ ≤ (‖E_ref‖ + 1) * (c⁻¹ * ‖T_ker m‖) := mul_le_mul_of_nonneg_left hm_norm (by positivity)
    _ = ((‖E_ref‖ + 1) / c) * ‖T_ker m‖ := by rw [div_eq_mul_inv, mul_assoc]

private lemma norm_le_iteratedGradientL_add_lowerOrderL (k : ℕ)
    (u : Wkp volume (triangleOpens refTriangle2D) 2 (k + 1)) :
    ‖u‖ ≤ (1 : ℝ) * ‖Wkp.iteratedGradientL (mu := volume) (Omega := triangleOpens refTriangle2D)
      (p := 2) k u‖ +
      ‖Wkp.lowerOrderL (mu := volume) (Omega := triangleOpens refTriangle2D) (p := 2) k u‖ := by
  have h := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient k u
  rw [← Wkp.lowerOrderL_apply, ← Wkp.iteratedGradientL_apply] at h
  linarith [h]

private lemma ker_iteratedGradientL_le_ker_refTriangle2D (k : ℕ) (hk : 1 ≤ k) :
    (Wkp.iteratedGradientL (mu := volume) (Omega := triangleOpens refTriangle2D) (p := 2) k).ker ≤
      (Wkp.firstOrderL k - triangleNodalInterpW1pL refTriangle2D hk).ker := by
  intro u hu
  rw [LinearMap.mem_ker] at hu ⊢
  have hu_ig : Wkp.iteratedGradient k u = 0 := by
    rw [← Wkp.iteratedGradientL_apply]; exact hu
  have hne : (triangleOpens refTriangle2D : Set Euc[2]).Nonempty :=
    closure_nonempty_iff.mp ⟨refTriangle2D.points 0,
      (closure_interior_closedInterior refTriangle2D).symm ▸
        refTriangle2D.convexHull_eq_closedInterior ▸ subset_convexHull ℝ _ ⟨0, rfl⟩⟩
  obtain ⟨p, hp_mem, hup⟩ := exists_polyFunSubmodule_ae_eq_of_iteratedGradient_eq_zero
    (convex_triangleOpens refTriangle2D) hne k hu_ig
  have hcont_p : ContinuousOn (p : Euc[2] → ℝ) refTriangle2D.closedInterior :=
    (analyticOnNhd_of_mem_polyFunSubmodule hp_mem).continuous.continuousOn
  have hcont_eq := triangleWkpToCont_eq_of_continuousOn refTriangle2D hk u hcont_p hup
  have hI_eq : simplexLagrangeInterpFun refTriangle2D k (triangleWkpToCont refTriangle2D hk u) =
      p := by
    have h1 : simplexLagrangeInterpFun refTriangle2D k (triangleWkpToCont refTriangle2D hk u) =
        simplexLagrangeInterpFun refTriangle2D k p := by
      simp only [simplexLagrangeInterpFun, Submodule.IsUnisolvent.nodalInterpolant_def]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [LinearMap.proj_apply]
      congr 1
      exact hcont_eq (refTriangle2D.principalNode_mem_closedInterior α)
    exact h1.trans (simplexLagrangeInterpFun_of_mem refTriangle2D k hp_mem)
  change ((Wkp.firstOrderL (mu := volume) (Omega := triangleOpens refTriangle2D) (p := 2) k -
      triangleNodalInterpW1pL refTriangle2D hk) u) = 0
  rw [sub_apply, Wkp.firstOrderL_apply, sub_eq_zero]
  apply W1p.ext_value
  apply Lp.ext
  rw [Wkp.value_firstOrder]
  have hval_ae := value_triangleNodalInterpW1pL_ae refTriangle2D hk u
  rw [← coe_triangleOpens refTriangle2D] at hval_ae
  exact hup.trans ((Filter.EventuallyEq.of_eq hI_eq.symm).trans hval_ae.symm)

/-- **Bramble–Hilbert compactness estimate on the reference triangle `refTriangle2D`**: for each
`k ≥ 1`, there exists `C > 0` such that every `u ∈ W^{k+1,2}(int refTriangle2D)` satisfies
`‖Wkp.firstOrder k u - triangleNodalInterpW1pL refTriangle2D hk u‖ ≤
  C * ‖Wkp.iteratedGradient k u‖`. -/
theorem exists_refTriangle2D_brambleHilbert (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : Wkp volume (triangleOpens refTriangle2D) 2 (k + 1),
        ‖Wkp.firstOrder k u - triangleNodalInterpW1pL refTriangle2D hk u‖ ≤
          C * ‖Wkp.iteratedGradient k u‖ := by
  have hK : IsCompactOperator
      (Wkp.lowerOrderL (mu := volume) (Omega := triangleOpens refTriangle2D) (p := 2) k) :=
    Wkp.isCompactOperator_lowerOrderL_of_isCompactOperator_w1pValue
      (W1p.isCompactOperator_value_of_isLipschitzDomain
        ((convex_triangleOpens refTriangle2D).isLipschitzDomain_of_affineIsometryEquiv
          (triangleOpens refTriangle2D).isOpen
          (EuclideanSpace.finTwoEquivProd ℝ).toAffineIsometryEquiv)
        (isBounded_triangleOpens refTriangle2D)) k
  obtain ⟨C, hCpos, hC⟩ := exists_op_bound_of_compact_estimate_of_ker_le
    (Wkp.iteratedGradientL (mu := volume) (Omega := triangleOpens refTriangle2D) (p := 2) k)
    (Wkp.lowerOrderL (mu := volume) (Omega := triangleOpens refTriangle2D) (p := 2) k)
    (Wkp.firstOrderL k - triangleNodalInterpW1pL refTriangle2D hk)
    hK (norm_le_iteratedGradientL_add_lowerOrderL k)
    (ker_iteratedGradientL_le_ker_refTriangle2D k hk)
  refine ⟨C, hCpos, fun u ↦ ?_⟩
  have h1 := hC u
  rwa [sub_apply, Wkp.firstOrderL_apply, Wkp.iteratedGradientL_apply] at h1

/-- Reference Bramble–Hilbert constant `C_{BH}(k) > 0` on `refTriangle2D`. -/
def brambleHilbertRefConst (k : ℕ) (hk : 1 ≤ k) : ℝ :=
  (exists_refTriangle2D_brambleHilbert k hk).choose

theorem brambleHilbertRefConst_pos (k : ℕ) (hk : 1 ≤ k) : 0 < brambleHilbertRefConst k hk :=
  (exists_refTriangle2D_brambleHilbert k hk).choose_spec.1

theorem norm_firstOrder_sub_triangleNodalInterpW1pL_refTriangle2D_le (k : ℕ) (hk : 1 ≤ k)
    (u : Wkp volume (triangleOpens refTriangle2D) 2 (k + 1)) :
    ‖Wkp.firstOrder k u - triangleNodalInterpW1pL refTriangle2D hk u‖ ≤
      brambleHilbertRefConst k hk * ‖Wkp.iteratedGradient k u‖ :=
  (exists_refTriangle2D_brambleHilbert k hk).choose_spec.2 u

private lemma point_mem_closedInterior (T : MeshSimplex[2]) (i : Fin 3) :
    T.points i ∈ T.closedInterior :=
  T.convexHull_eq_closedInterior ▸ subset_convexHull ℝ (Set.range T.points) ⟨i, rfl⟩

private lemma norm_simplexChart_linear_le (T : MeshSimplex[2]) :
    ‖(simplexChart T).linear.toContinuousLinearMap‖ ≤ 2 * Metric.diam T.closedInterior := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hv_decomp : v = v.ofLp 0 • EuclideanSpace.single 0 (1 : ℝ) +
      v.ofLp 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  have hB : ∀ j : Fin 2,
      (simplexChart T).linear (EuclideanSpace.single j (1 : ℝ)) =
        T.points j.succ - T.points 0 := fun j ↦ by
    have h0 := simplexChart_apply_vertex T 0
    have hj := simplexChart_apply_vertex T j.succ
    rw [refSimplex_points_zero] at h0
    rw [refSimplex_points_succ] at hj
    have heq := (simplexChart T).map_vadd 0 (EuclideanSpace.single j (1 : ℝ))
    simp only [vadd_eq_add, add_zero, h0, hj] at heq
    exact eq_sub_of_add_eq heq.symm
  have hdj : ∀ j : Fin 2,
      ‖T.points j.succ - T.points 0‖ ≤ Metric.diam T.closedInterior := fun j ↦ by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem (isBounded_closedInterior T)
      (point_mem_closedInterior T j.succ) (point_mem_closedInterior T 0)
  have hv0 : |v.ofLp 0| ≤ ‖v‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
  have hv1 : |v.ofLp 1| ≤ ‖v‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 1
  change ‖(simplexChart T).linear v‖ ≤ _
  calc ‖(simplexChart T).linear v‖
      = ‖v.ofLp 0 • (T.points (0 : Fin 2).succ - T.points 0) +
          v.ofLp 1 • (T.points (1 : Fin 2).succ - T.points 0)‖ := by
        conv_lhs => rw [hv_decomp, map_add, map_smul, map_smul, hB 0, hB 1]
    _ ≤ |v.ofLp 0| * ‖T.points (0 : Fin 2).succ - T.points 0‖ +
          |v.ofLp 1| * ‖T.points (1 : Fin 2).succ - T.points 0‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖v‖ * Metric.diam T.closedInterior + ‖v‖ * Metric.diam T.closedInterior :=
        add_le_add (mul_le_mul hv0 (hdj 0) (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul hv1 (hdj 1) (norm_nonneg _) (norm_nonneg _))
    _ = 2 * Metric.diam T.closedInterior * ‖v‖ := by ring

private lemma mem_refTriangle2D_closedInterior_norm_le_one {y : Euc[2]}
    (hy : y ∈ refTriangle2D.closedInterior) : ‖y‖ ≤ 1 := by
  have hsub : convexHull ℝ (Set.range refTriangle2D.points) ⊆ Metric.closedBall (0 : Euc[2]) 1 := by
    refine convexHull_min ?_ (convex_closedBall 0 1)
    rintro _ ⟨i, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_one_iff₀ (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    match i with
    | 0 => rw [refTriangle2D_points_zero]; norm_num
    | 1 => rw [refTriangle2D_points_one]; norm_num
    | 2 => rw [refTriangle2D_points_two]; norm_num
  rw [← refTriangle2D.convexHull_eq_closedInterior] at hy
  simpa only [Metric.mem_closedBall, dist_zero_right] using hsub hy

private lemma norm_simplexChart_symm_linear_le {σ : ℝ} (T : MeshSimplex[2])
    (hσ : IsShapeRegularSimplex T σ) :
    ‖(simplexChart T).symm.linear.toContinuousLinearMap‖ ≤
      σ * (Metric.diam T.closedInterior)⁻¹ := by
  have hrpos : 0 < simplexInradius T := simplexInradius_pos T
  have hdpos : 0 < Metric.diam T.closedInterior := diam_closedInterior_pos T
  have hσ_pos : 0 < σ := by
    have h := hσ; rw [isShapeRegularSimplex_iff] at h; nlinarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  by_cases hw : w = 0
  · subst hw; simp [ContinuousLinearMap.map_zero]
  have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let u := (simplexInradius T / ‖w‖) • w
  have hu : ‖u‖ = simplexInradius T := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hwnorm.ne']
  have hin₁ : simplexIncenter T + u ∈ T.closedInterior :=
    closedBall_simplexIncenter_subset_closedInterior T <| by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hu]
  have hin₂ : simplexIncenter T - u ∈ T.closedInterior :=
    closedBall_simplexIncenter_subset_closedInterior T <| by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, hu]
  have href₁ : (simplexChart T).symm (simplexIncenter T + u) ∈ refTriangle2D.closedInterior := by
    rw [← image_closedInterior_simplexChart T] at hin₁
    rcases hin₁ with ⟨y, hy, hyx⟩
    rw [← refSimplex_two_eq_refTriangle2D]
    simpa [← hyx] using hy
  have href₂ : (simplexChart T).symm (simplexIncenter T - u) ∈ refTriangle2D.closedInterior := by
    rw [← image_closedInterior_simplexChart T] at hin₂
    rcases hin₂ with ⟨y, hy, hyx⟩
    rw [← refSimplex_two_eq_refTriangle2D]
    simpa [← hyx] using hy
  have hdiff : (simplexChart T).symm (simplexIncenter T + u) -
      (simplexChart T).symm (simplexIncenter T - u) =
      (2 * (simplexInradius T / ‖w‖)) • (simplexChart T).symm.linear w := by
    have h1 : (simplexChart T).symm (simplexIncenter T + u) =
        (simplexChart T).symm.linear u + (simplexChart T).symm (simplexIncenter T) := by
      rw [add_comm, ← vadd_eq_add, (simplexChart T).symm.map_vadd, vadd_eq_add]
    have h2 : (simplexChart T).symm (simplexIncenter T - u) =
        (simplexChart T).symm.linear (-u) + (simplexChart T).symm (simplexIncenter T) := by
      rw [sub_eq_add_neg, add_comm, ← vadd_eq_add, (simplexChart T).symm.map_vadd, vadd_eq_add]
    have hu_lin : (simplexChart T).symm.linear u =
        (simplexInradius T / ‖w‖) • (simplexChart T).symm.linear w := map_smul _ _ _
    rw [h1, h2, add_sub_add_right_eq_sub, map_neg, sub_neg_eq_add, hu_lin, ← two_smul ℝ,
      smul_smul]
  have hnorm_le : 2 * (simplexInradius T / ‖w‖) * ‖(simplexChart T).symm.linear w‖ ≤ 2 := by
    have h0 : ‖(2 * (simplexInradius T / ‖w‖)) • (simplexChart T).symm.linear w‖ ≤ 2 := by
      rw [← hdiff]
      exact (norm_sub_le _ _).trans
        (by linarith [mem_refTriangle2D_closedInterior_norm_le_one href₁,
          mem_refTriangle2D_closedInterior_norm_le_one href₂])
    rwa [norm_smul, Real.norm_of_nonneg (by positivity)] at h0
  have h1 : simplexInradius T * ‖(simplexChart T).symm.linear w‖ ≤ ‖w‖ := by
    calc simplexInradius T * ‖(simplexChart T).symm.linear w‖
        = ‖w‖ * (2 * (simplexInradius T / ‖w‖) * ‖(simplexChart T).symm.linear w‖ / 2) := by
          field_simp [hwnorm.ne']
      _ ≤ ‖w‖ * (2 / 2) := by gcongr
      _ = ‖w‖ := by ring
  have h2 : Metric.diam T.closedInterior * ‖(simplexChart T).symm.linear w‖ ≤ σ * ‖w‖ := by
    have hsr : Metric.diam T.closedInterior ≤ σ * simplexInradius T := hσ
    calc Metric.diam T.closedInterior * ‖(simplexChart T).symm.linear w‖
        ≤ (σ * simplexInradius T) * ‖(simplexChart T).symm.linear w‖ :=
          mul_le_mul_of_nonneg_right hsr (norm_nonneg _)
      _ = σ * (simplexInradius T * ‖(simplexChart T).symm.linear w‖) := by ring
      _ ≤ σ * ‖w‖ := mul_le_mul_of_nonneg_left h1 hσ_pos.le
  change ‖(simplexChart T).symm.linear w‖ ≤ σ * (Metric.diam T.closedInterior)⁻¹ * ‖w‖
  rw [← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ hdpos]
  linarith [h2]

private lemma norm_iteratedFDeriv_comp_continuousAffineEquiv (m : ℕ)
    (A : Euc[2] ≃ᵃ[ℝ] Euc[2]) {F : Euc[2] → ℝ} (hF : ContDiff ℝ ∞ F) (x : Euc[2]) :
    ‖iteratedFDeriv ℝ m (F ∘ A) x‖ ≤
      ‖iteratedFDeriv ℝ m F (A x)‖ * ‖A.linear.toContinuousLinearMap‖ ^ m := by
  let B : Euc[2] →L[ℝ] Euc[2] := A.linear.toContinuousLinearMap
  have hA : (F ∘ A) = (fun z ↦ F (A 0 + z)) ∘ B := by
    ext y
    change F (A y) = F (A 0 + A.linear y)
    have h0 := A.map_vadd 0 y
    simp only [vadd_eq_add, add_zero] at h0
    rw [h0, add_comm]
  have hF_shift : ContDiff ℝ ∞ (fun z : Euc[2] ↦ F (A 0 + z)) :=
    hF.comp (contDiff_const.add contDiff_id)
  have hcomp := B.iteratedFDeriv_comp_right hF_shift x (i := m) (by simp)
  rw [hA, hcomp]
  refine ((iteratedFDeriv ℝ m (fun z ↦ F (A 0 + z)) (B x)).norm_compContinuousLinearMap_le
    fun _ ↦ B).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, iteratedFDeriv_comp_add_left]
  have h0 := A.map_vadd 0 x
  simp only [vadd_eq_add, add_zero] at h0
  rw [add_comm (A 0) (B x), show B x + A 0 = A x from h0.symm, mul_comm]

private lemma testFunction_err_ae {k : ℕ} (hk : 1 ≤ k) (S : MeshSimplex[2])
    (φs : 𝓓((⊤ : Opens Euc[2]), ℝ)) :
    let us := Wkp.restrictL (le_top : triangleOpens S ≤ ⊤) (k + 1)
      (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) (k + 1) φs)
    let es : Euc[2] → ℝ := (φs : Euc[2] → ℝ) - simplexLagrangeInterpFun S k φs
    (W1p.value (Wkp.firstOrder k us - triangleNodalInterpW1pL S hk us) : Euc[2] → ℝ)
      =ᵐ[volume.restrict (triangleOpens S)] es ∧
    (W1p.gradient (Wkp.firstOrder k us - triangleNodalInterpW1pL S hk us) : Euc[2] → Euc[2])
      =ᵐ[volume.restrict (triangleOpens S)] gradient es ∧
    (Wkp.iteratedGradient k us : Euc[2] → IteratedGradient Euc[2] k)
      =ᵐ[volume.restrict (triangleOpens S)] iteratedGradientChain (φs : Euc[2] → ℝ) k := by
  intro us es
  have hu_ae : (Wkp.value (k + 1) us : Euc[2] → ℝ)
      =ᵐ[volume.restrict (triangleOpens S)] (φs : Euc[2] → ℝ) :=
    (Wkp.value_restrictL_ae (le_top : triangleOpens S ≤ ⊤) (k + 1) _).trans (by
      rw [Wkp.value_ofTestFunctionₗ]
      exact ae_restrict_of_ae_restrict_of_subset (subset_univ _)
        (TauCeti.testFunctionLp_apply_ae 2 φs))
  have hcont_u := triangleWkpToCont_eq_of_continuousOn S hk us φs.continuous.continuousOn hu_ae
  have hp_eq : simplexLagrangeInterpFun S k (triangleWkpToCont S hk us) =
      simplexLagrangeInterpFun S k φs := by
    simp only [simplexLagrangeInterpFun, Submodule.IsUnisolvent.nodalInterpolant_def]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [LinearMap.proj_apply]; congr 1; exact hcont_u (S.principalNode_mem_closedInterior α)
  have hval : (W1p.value (Wkp.firstOrder k us - triangleNodalInterpW1pL S hk us) : Euc[2] → ℝ)
      =ᵐ[volume.restrict (triangleOpens S)] es := by
    filter_upwards [Lp.coeFn_sub (W1p.value (Wkp.firstOrder k us))
        (W1p.value (triangleNodalInterpW1pL S hk us)),
      hu_ae, value_triangleNodalInterpW1pL_ae S hk us] with x hsub h1 h2
    rw [map_sub, hsub, Pi.sub_apply, Wkp.value_firstOrder, h1, h2, hp_eq]
    rfl
  have hgu : (W1p.gradient (Wkp.firstOrder k us) : Euc[2] → Euc[2])
      =ᵐ[volume.restrict (triangleOpens S)] gradient (φs : Euc[2] → ℝ) := by
    have hweak₁ : HasWeakFDerivOn volume (triangleOpens S) (φs : Euc[2] → ℝ)
        (fun x ↦ innerSL ℝ (W1p.gradient (Wkp.firstOrder k us) x)) :=
      (W1p.hasWeakFDerivOn (Wkp.firstOrder k us)).congr_ae (by rwa [Wkp.value_firstOrder])
    have hae := hweak₁.ae_eq (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn
      (φs.contDiff.of_le (by simp)).contDiffOn)
    filter_upwards [hae] with x hx
    exact (InnerProductSpace.toDual ℝ Euc[2]).injective hx
  have hgrad_p : gradient es = gradient (φs : Euc[2] → ℝ) -
      gradient (simplexLagrangeInterpFun S k φs) := by
    ext x v
    have h1 := ((φs.contDiff.of_le (by simp)).differentiable one_ne_zero x).hasFDerivAt
    have h2 := ((analyticOnNhd_of_mem_polyFunSubmodule
      (simplexLagrangeInterpFun_mem S k φs)).contDiff (n := 1)
      |>.differentiable one_ne_zero x).hasFDerivAt
    have hgi : ∀ (g : Euc[2] → ℝ), (gradient g x).ofLp v =
        ⟪gradient g x, EuclideanSpace.single v (1 : ℝ)⟫ := fun g ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, star_trivial]
    rw [Pi.sub_apply, WithLp.ofLp_sub, Pi.sub_apply, hgi, hgi, hgi,
      inner_gradient_left, inner_gradient_left, inner_gradient_left]
    change fderiv ℝ ((φs : Euc[2] → ℝ) - simplexLagrangeInterpFun S k φs) x _ = _
    rw [(h1.sub h2).fderiv, sub_apply]
  have hgrad : (W1p.gradient (Wkp.firstOrder k us - triangleNodalInterpW1pL S hk us) :
      Euc[2] → Euc[2]) =ᵐ[volume.restrict (triangleOpens S)] gradient es := by
    filter_upwards [Lp.coeFn_sub (W1p.gradient (Wkp.firstOrder k us))
        (W1p.gradient (triangleNodalInterpW1pL S hk us)),
      hgu, gradient_triangleNodalInterpW1pL_ae S hk us] with x hsub h1 h2
    rw [map_sub, hsub, Pi.sub_apply, h1, h2, hp_eq, hgrad_p, Pi.sub_apply]
  exact ⟨hval, hgrad,
    Wkp.iteratedGradient_ae_eq_of_contDiffOn k us (φs.contDiff.of_le (by simp)).contDiffOn hu_ae⟩

private def testFunCompSimplexChart (T : MeshSimplex[2]) (φ : 𝓓((⊤ : Opens Euc[2]), ℝ)) :
    𝓓((⊤ : Opens Euc[2]), ℝ) :=
  { toFun := fun y ↦ φ (simplexChart T y)
    contDiff' := by
      change ContDiff ℝ ∞ ((φ : Euc[2] → ℝ) ∘ fun y ↦ simplexChart T y)
      have heq : (fun y : Euc[2] ↦ simplexChart T y) =
          fun y ↦ simplexChart T 0 + (simplexChart T).linear.toContinuousLinearMap y := by
        funext y
        have h0 := (simplexChart T).map_vadd 0 y
        simp only [vadd_eq_add, add_zero] at h0
        exact h0.trans (add_comm _ _)
      rw [heq]
      exact φ.contDiff.comp
        (contDiff_const.add (simplexChart T).linear.toContinuousLinearMap.contDiff)
    hasCompactSupport' :=
      φ.hasCompactSupport.comp_homeomorph (simplexChart T).toContinuousAffineEquiv.toHomeomorph
    tsupport_subset' := subset_univ _ }

private lemma norm_value_sub_triangleNodalInterpW1pL_of_testFunction {k : ℕ} (hk : 1 ≤ k)
    (T : MeshSimplex[2]) (φ : 𝓓((⊤ : Opens Euc[2]), ℝ)) :
    let u := Wkp.restrictL (le_top : triangleOpens T ≤ ⊤) (k + 1)
      (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) (k + 1) φ)
    ‖W1p.value (Wkp.firstOrder k u - triangleNodalInterpW1pL T hk u)‖ ≤
      brambleHilbertRefConst k hk * (2 * Metric.diam T.closedInterior) ^ (k + 1) *
        ‖Wkp.iteratedGradient k u‖ := by
  intro u
  let ψ := testFunCompSimplexChart T φ
  let u_ref := Wkp.restrictL (le_top : triangleOpens refTriangle2D ≤ ⊤) (k + 1)
    (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) (k + 1) ψ)
  let e_T : Euc[2] → ℝ := (φ : Euc[2] → ℝ) - simplexLagrangeInterpFun T k φ
  let e_ref : Euc[2] → ℝ := (ψ : Euc[2] → ℝ) - simplexLagrangeInterpFun refTriangle2D k ψ
  obtain ⟨heT_val, _, heT_ig⟩ := testFunction_err_ae hk T φ
  obtain ⟨heref_val, _, heref_ig⟩ := testFunction_err_ae hk refTriangle2D ψ
  have he_comp : e_ref = e_T ∘ simplexChart T := by
    ext y
    change (ψ : Euc[2] → ℝ) y - simplexLagrangeInterpFun refTriangle2D k ψ y =
      φ (simplexChart T y) - simplexLagrangeInterpFun T k φ (simplexChart T y)
    rw [show (ψ : Euc[2] → ℝ) = (φ : Euc[2] → ℝ) ∘ simplexChart T from rfl,
      ← refSimplex_two_eq_refTriangle2D, ← simplexLagrangeInterpFun_comp_simplexChart]
    rfl
  let J := |LinearMap.det (simplexChart T).linear.toLinearMap|
  have hJ : 0 < J := abs_det_simplexChart_pos T
  have hB := norm_simplexChart_linear_le T
  have hcov : ∀ g : Euc[2] → ℝ,
      ∫ x in triangleOpens T, g x =
        J * ∫ y in triangleOpens refTriangle2D, g (simplexChart T y) := fun g ↦ by
    rw [coe_triangleOpens, Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T),
      coe_triangleOpens, Measure.restrict_congr_set
        (ae_eq_volume_interior_closedInterior refTriangle2D),
      ← refSimplex_two_eq_refTriangle2D]
    exact setIntegral_closedInterior_eq_det_simplexChart_mul T g
  have hval_sq : ‖W1p.value (Wkp.firstOrder k u - triangleNodalInterpW1pL T hk u)‖ ^ 2 =
      J * ‖W1p.value (Wkp.firstOrder k u_ref -
        triangleNodalInterpW1pL refTriangle2D hk u_ref)‖ ^ 2 := by
    rw [← W1p.integral_value_sq_eq_norm_value_sq, ← W1p.integral_value_sq_eq_norm_value_sq,
      integral_congr_ae (heT_val.mono fun x hx ↦ by rw [hx]),
      integral_congr_ae (heref_val.mono fun y hy ↦ by rw [hy]), hcov]
    dsimp only [e_ref, e_T] at he_comp
    simp_rw [he_comp, Function.comp_apply]
  have h_ig_sq : J * ‖Wkp.iteratedGradient k u_ref‖ ^ 2 ≤
      ((2 * Metric.diam T.closedInterior) ^ (k + 1)) ^ 2 * ‖Wkp.iteratedGradient k u‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq,
      integral_congr_ae (heT_ig.mono fun x hx ↦ by rw [hx, TauCeti.norm_iteratedGradientChain]),
      integral_congr_ae (heref_ig.mono fun y hy ↦ by rw [hy, TauCeti.norm_iteratedGradientChain]),
      hcov]
    simp only [coe_triangleOpens]
    have hmono : ∫ y in interior refTriangle2D.closedInterior,
        ‖iteratedFDeriv ℝ (k + 1) (ψ : Euc[2] → ℝ) y‖ ^ 2 ≤
        ∫ y in interior refTriangle2D.closedInterior,
          ((2 * Metric.diam T.closedInterior) ^ (k + 1)) ^ 2 *
            ‖iteratedFDeriv ℝ (k + 1) (φ : Euc[2] → ℝ) (simplexChart T y)‖ ^ 2 := by
      refine setIntegral_mono_on ?_ ?_ isOpen_interior.measurableSet fun y _ ↦ ?_
      · exact ((ψ.contDiff.continuous_iteratedFDeriv (m := k + 1) (mod_cast le_top)).norm.pow
          2).continuousOn.integrableOn_compact (isCompact_closedInterior refTriangle2D)
          |>.mono_set interior_subset
      · have hci := (φ.contDiff.continuous_iteratedFDeriv (m := k + 1) (mod_cast le_top)).comp
          (simplexChart T).toContinuousAffineEquiv.continuous
        exact ((continuous_const.mul (hci.norm.pow 2)).continuousOn.integrableOn_compact
          (isCompact_closedInterior refTriangle2D)).mono_set interior_subset
      · rw [show (ψ : Euc[2] → ℝ) = (φ : Euc[2] → ℝ) ∘ simplexChart T from rfl]
        have hchain := (norm_iteratedFDeriv_comp_continuousAffineEquiv (k + 1) (simplexChart T)
          φ.contDiff y).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hB _)
          (norm_nonneg _))
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hchain |>.trans_eq (by ring)
    rw [integral_const_mul] at hmono
    exact (mul_le_mul_of_nonneg_left hmono hJ.le).trans_eq (by ring)
  have hBH := norm_firstOrder_sub_triangleNodalInterpW1pL_refTriangle2D_le k hk u_ref
  have hv_ref : ‖W1p.value (Wkp.firstOrder k u_ref -
      triangleNodalInterpW1pL refTriangle2D hk u_ref)‖ ≤
      brambleHilbertRefConst k hk * ‖Wkp.iteratedGradient k u_ref‖ := by
    have hval_le : ‖W1p.value (Wkp.firstOrder k u_ref -
        triangleNodalInterpW1pL refTriangle2D hk u_ref)‖ ≤
        ‖Wkp.firstOrder k u_ref - triangleNodalInterpW1pL refTriangle2D hk u_ref‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
      linarith [sq_nonneg (‖W1p.gradient (Wkp.firstOrder k u_ref -
        triangleNodalInterpW1pL refTriangle2D hk u_ref)‖)]
    exact hval_le.trans hBH
  have hbh_nn := (brambleHilbertRefConst_pos k hk).le
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), hval_sq]
  have hv_sq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hv_ref
  calc J * ‖W1p.value (Wkp.firstOrder k u_ref -
          triangleNodalInterpW1pL refTriangle2D hk u_ref)‖ ^ 2
      ≤ J * (brambleHilbertRefConst k hk ^ 2 * ‖Wkp.iteratedGradient k u_ref‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hv_sq.trans_eq (by ring)) hJ.le
    _ = brambleHilbertRefConst k hk ^ 2 * (J * ‖Wkp.iteratedGradient k u_ref‖ ^ 2) := by ring
    _ ≤ brambleHilbertRefConst k hk ^ 2 *
        (((2 * Metric.diam T.closedInterior) ^ (k + 1)) ^ 2 * ‖Wkp.iteratedGradient k u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h_ig_sq (sq_nonneg _)
    _ = (brambleHilbertRefConst k hk * (2 * Metric.diam T.closedInterior) ^ (k + 1) *
        ‖Wkp.iteratedGradient k u‖) ^ 2 := by ring

private lemma norm_gradient_sub_triangleNodalInterpW1pL_of_testFunction {k : ℕ} (hk : 1 ≤ k)
    {σ : ℝ} (T : MeshSimplex[2]) (hσ : IsShapeRegularSimplex T σ)
    (φ : 𝓓((⊤ : Opens Euc[2]), ℝ)) :
    let u := Wkp.restrictL (le_top : triangleOpens T ≤ ⊤) (k + 1)
      (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) (k + 1) φ)
    ‖W1p.gradient (Wkp.firstOrder k u - triangleNodalInterpW1pL T hk u)‖ ≤
      brambleHilbertRefConst k hk * σ * (2 * Metric.diam T.closedInterior) ^ k * 2 *
        ‖Wkp.iteratedGradient k u‖ := by
  intro u
  let ψ := testFunCompSimplexChart T φ
  let u_ref := Wkp.restrictL (le_top : triangleOpens refTriangle2D ≤ ⊤) (k + 1)
    (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) (k + 1) ψ)
  let e_T : Euc[2] → ℝ := (φ : Euc[2] → ℝ) - simplexLagrangeInterpFun T k φ
  let e_ref : Euc[2] → ℝ := (ψ : Euc[2] → ℝ) - simplexLagrangeInterpFun refTriangle2D k ψ
  obtain ⟨_, heT_grad, heT_ig⟩ := testFunction_err_ae hk T φ
  obtain ⟨_, heref_grad, heref_ig⟩ := testFunction_err_ae hk refTriangle2D ψ
  have he_comp : e_ref = e_T ∘ simplexChart T := by
    ext y
    change (ψ : Euc[2] → ℝ) y - simplexLagrangeInterpFun refTriangle2D k ψ y =
      φ (simplexChart T y) - simplexLagrangeInterpFun T k φ (simplexChart T y)
    rw [show (ψ : Euc[2] → ℝ) = (φ : Euc[2] → ℝ) ∘ simplexChart T from rfl,
      ← refSimplex_two_eq_refTriangle2D, ← simplexLagrangeInterpFun_comp_simplexChart]
    rfl
  let J := |LinearMap.det (simplexChart T).linear.toLinearMap|
  have hJ : 0 < J := abs_det_simplexChart_pos T
  have hB := norm_simplexChart_linear_le T
  have hB_symm := norm_simplexChart_symm_linear_le T hσ
  have hd_pos : 0 < Metric.diam T.closedInterior := diam_closedInterior_pos T
  have hσ_pos : 0 < σ := by
    have h := hσ; rw [isShapeRegularSimplex_iff] at h; nlinarith [simplexInradius_pos T]
  have hcov : ∀ g : Euc[2] → ℝ,
      ∫ x in triangleOpens T, g x =
        J * ∫ y in triangleOpens refTriangle2D, g (simplexChart T y) := fun g ↦ by
    rw [coe_triangleOpens, Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T),
      coe_triangleOpens, Measure.restrict_congr_set
        (ae_eq_volume_interior_closedInterior refTriangle2D),
      ← refSimplex_two_eq_refTriangle2D]
    exact setIntegral_closedInterior_eq_det_simplexChart_mul T g
  have h_ig_sq : J * ‖Wkp.iteratedGradient k u_ref‖ ^ 2 ≤
      ((2 * Metric.diam T.closedInterior) ^ (k + 1)) ^ 2 * ‖Wkp.iteratedGradient k u‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq,
      integral_congr_ae (heT_ig.mono fun x hx ↦ by rw [hx, TauCeti.norm_iteratedGradientChain]),
      integral_congr_ae (heref_ig.mono fun y hy ↦ by rw [hy, TauCeti.norm_iteratedGradientChain]),
      hcov]
    simp only [coe_triangleOpens]
    have hmono : ∫ y in interior refTriangle2D.closedInterior,
        ‖iteratedFDeriv ℝ (k + 1) (ψ : Euc[2] → ℝ) y‖ ^ 2 ≤
        ∫ y in interior refTriangle2D.closedInterior,
          ((2 * Metric.diam T.closedInterior) ^ (k + 1)) ^ 2 *
            ‖iteratedFDeriv ℝ (k + 1) (φ : Euc[2] → ℝ) (simplexChart T y)‖ ^ 2 := by
      refine setIntegral_mono_on ?_ ?_ isOpen_interior.measurableSet fun y _ ↦ ?_
      · exact ((ψ.contDiff.continuous_iteratedFDeriv (m := k + 1) (mod_cast le_top)).norm.pow
          2).continuousOn.integrableOn_compact (isCompact_closedInterior refTriangle2D)
          |>.mono_set interior_subset
      · have hci := (φ.contDiff.continuous_iteratedFDeriv (m := k + 1) (mod_cast le_top)).comp
          (simplexChart T).toContinuousAffineEquiv.continuous
        exact ((continuous_const.mul (hci.norm.pow 2)).continuousOn.integrableOn_compact
          (isCompact_closedInterior refTriangle2D)).mono_set interior_subset
      · rw [show (ψ : Euc[2] → ℝ) = (φ : Euc[2] → ℝ) ∘ simplexChart T from rfl]
        have hchain := (norm_iteratedFDeriv_comp_continuousAffineEquiv (k + 1) (simplexChart T)
          φ.contDiff y).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hB _)
          (norm_nonneg _))
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hchain |>.trans_eq (by ring)
    rw [integral_const_mul] at hmono
    exact (mul_le_mul_of_nonneg_left hmono hJ.le).trans_eq (by ring)
  have hgrad_le : ‖W1p.gradient (Wkp.firstOrder k u - triangleNodalInterpW1pL T hk u)‖ ^ 2 ≤
      (σ * (Metric.diam T.closedInterior)⁻¹) ^ 2 *
        (J * ‖W1p.gradient (Wkp.firstOrder k u_ref -
          triangleNodalInterpW1pL refTriangle2D hk u_ref)‖ ^ 2) := by
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
      ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
      integral_congr_ae (heT_grad.mono fun x hx ↦ by rw [hx]),
      integral_congr_ae (heref_grad.mono fun y hy ↦ by rw [hy]), hcov]
    simp only [coe_triangleOpens]
    have hmono : ∫ y in interior refTriangle2D.closedInterior,
        ‖gradient e_T (simplexChart T y)‖ ^ 2 ≤
        ∫ y in interior refTriangle2D.closedInterior,
          (σ * (Metric.diam T.closedInterior)⁻¹) ^ 2 * ‖gradient e_ref y‖ ^ 2 := by
      refine setIntegral_mono_on ?_ ?_ isOpen_interior.measurableSet fun y _ ↦ ?_
      · have hc : Continuous (gradient e_T ∘ simplexChart T) :=
          ((InnerProductSpace.toDual ℝ Euc[2]).symm.continuous.comp
            (((φ.contDiff.of_le (by simp)).sub ((analyticOnNhd_of_mem_polyFunSubmodule
              (simplexLagrangeInterpFun_mem T k φ)).contDiff
              (n := 1))).continuous_fderiv one_ne_zero)).comp
              (simplexChart T).toContinuousAffineEquiv.continuous
        exact (hc.norm.pow 2).continuousOn.integrableOn_compact
          (isCompact_closedInterior refTriangle2D) |>.mono_set interior_subset
      · have hc : Continuous (gradient e_ref) :=
          (InnerProductSpace.toDual ℝ Euc[2]).symm.continuous.comp
            (((ψ.contDiff.of_le (by simp)).sub ((analyticOnNhd_of_mem_polyFunSubmodule
              (simplexLagrangeInterpFun_mem refTriangle2D k ψ)).contDiff
              (n := 1))).continuous_fderiv one_ne_zero)
        exact ((continuous_const.mul (hc.norm.pow 2)).continuousOn.integrableOn_compact
          (isCompact_closedInterior refTriangle2D)).mono_set interior_subset
      · have heT_d : DifferentiableAt ℝ e_T (simplexChart T y) :=
          ((φ.contDiff.of_le (by simp)).sub ((analyticOnNhd_of_mem_polyFunSubmodule
            (simplexLagrangeInterpFun_mem T k φ)).contDiff (n := 1))).differentiable
            one_ne_zero _
        have hcomp_d : fderiv ℝ e_ref y = (fderiv ℝ e_T (simplexChart T y)).comp
            (simplexChart T).linear.toContinuousLinearMap := by
          rw [he_comp]
          exact (heT_d.hasFDerivAt.comp y
            (simplexChart T).toContinuousAffineEquiv.toContinuousAffineMap.hasFDerivAt).fderiv
        have hfd_T : fderiv ℝ e_T (simplexChart T y) =
            (fderiv ℝ e_ref y).comp (simplexChart T).symm.linear.toContinuousLinearMap := by
          ext v
          simp only [hcomp_d, ContinuousLinearMap.comp_apply]
          congr 1
          exact ((simplexChart T).linear.apply_symm_apply v).symm
        have hpt_n : ‖gradient e_T (simplexChart T y)‖ ≤
            (σ * (Metric.diam T.closedInterior)⁻¹) * ‖gradient e_ref y‖ := by
          rw [norm_gradient_eq_norm_fderiv, norm_gradient_eq_norm_fderiv, hfd_T]
          exact ((fderiv ℝ e_ref y).opNorm_comp_le _).trans (by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right hB_symm (norm_nonneg _))
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hpt_n |>.trans_eq (by ring)
    rw [integral_const_mul] at hmono
    exact (mul_le_mul_of_nonneg_left hmono hJ.le).trans_eq (by ring)
  have hBH := norm_firstOrder_sub_triangleNodalInterpW1pL_refTriangle2D_le k hk u_ref
  have hg_ref : ‖W1p.gradient (Wkp.firstOrder k u_ref -
      triangleNodalInterpW1pL refTriangle2D hk u_ref)‖ ≤
      brambleHilbertRefConst k hk * ‖Wkp.iteratedGradient k u_ref‖ := by
    have hg_le : ‖W1p.gradient (Wkp.firstOrder k u_ref -
        triangleNodalInterpW1pL refTriangle2D hk u_ref)‖ ≤
        ‖Wkp.firstOrder k u_ref - triangleNodalInterpW1pL refTriangle2D hk u_ref‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
      linarith [sq_nonneg (‖W1p.value (Wkp.firstOrder k u_ref -
        triangleNodalInterpW1pL refTriangle2D hk u_ref)‖)]
    exact hg_le.trans hBH
  have hbh_nn := (brambleHilbertRefConst_pos k hk).le
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  have hg_sq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hg_ref
  calc ‖W1p.gradient (Wkp.firstOrder k u - triangleNodalInterpW1pL T hk u)‖ ^ 2
      ≤ (σ * (Metric.diam T.closedInterior)⁻¹) ^ 2 * (J * (brambleHilbertRefConst k hk ^ 2 *
          ‖Wkp.iteratedGradient k u_ref‖ ^ 2)) :=
        hgrad_le.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hg_sq.trans_eq (by ring)) hJ.le) (sq_nonneg _))
    _ = (σ * (Metric.diam T.closedInterior)⁻¹) ^ 2 * brambleHilbertRefConst k hk ^ 2 *
          (J * ‖Wkp.iteratedGradient k u_ref‖ ^ 2) := by ring
    _ ≤ (σ * (Metric.diam T.closedInterior)⁻¹) ^ 2 * brambleHilbertRefConst k hk ^ 2 *
          (((2 * Metric.diam T.closedInterior) ^ (k + 1)) ^ 2 * ‖Wkp.iteratedGradient k u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h_ig_sq (by positivity)
    _ = (brambleHilbertRefConst k hk * σ * (2 * Metric.diam T.closedInterior) ^ k * 2 *
        ‖Wkp.iteratedGradient k u‖) ^ 2 := by
        simp only [pow_succ]; field_simp [hd_pos.ne']

/-- **Local degree-`k` Bramble–Hilbert $L^2$ error estimate on a planar triangle `T`** (`k ≥ 1`).
-/
theorem norm_value_sub_triangleNodalInterpW1pL_le {k : ℕ} (hk : 1 ≤ k) (T : MeshSimplex[2])
    (u : Wkp volume (triangleOpens T) 2 (k + 1)) :
    ‖W1p.value (Wkp.firstOrder k u - triangleNodalInterpW1pL T hk u)‖ ≤
      brambleHilbertRefConst k hk * (2 * Metric.diam T.closedInterior) ^ (k + 1) *
        ‖Wkp.iteratedGradient k u‖ := by
  let L := (W1p.value (mu := volume) (Omega := triangleOpens T) (p := 2)).comp
    (Wkp.firstOrderL k - triangleNodalInterpW1pL T hk)
  let I := Wkp.iteratedGradientL (mu := volume) (Omega := triangleOpens T) (p := 2) k
  have hf : Continuous fun v : Wkp volume (triangleOpens T) 2 (k + 1) ↦
      ‖W1p.value (Wkp.firstOrder k v - triangleNodalInterpW1pL T hk v)‖ :=
    L.continuous.norm.congr fun v ↦ by
      dsimp only [L]
      rw [ContinuousLinearMap.comp_apply, sub_apply, Wkp.firstOrderL_apply]
  have hg : Continuous fun v : Wkp volume (triangleOpens T) 2 (k + 1) ↦
      brambleHilbertRefConst k hk * (2 * Metric.diam T.closedInterior) ^ (k + 1) *
        ‖Wkp.iteratedGradient k v‖ :=
    ((continuous_const (y := brambleHilbertRefConst k hk *
        (2 * Metric.diam T.closedInterior) ^ (k + 1))).mul I.continuous.norm).congr fun v ↦ by
      dsimp only [I]; rw [Pi.mul_apply, Wkp.iteratedGradientL_apply]
  exact (Wkp.denseRange_restrictL_ofTestFunctionₗ_top_of_convex (by norm_num) (k + 1)
    (convex_triangleOpens T)).induction_on u (isClosed_le hf hg)
    fun φ ↦ norm_value_sub_triangleNodalInterpW1pL_of_testFunction hk T φ

/-- **Local degree-`k` Bramble–Hilbert $H^1$-seminorm error estimate on a shape-regular planar
triangle `T`** (`k ≥ 1`). -/
theorem norm_gradient_sub_triangleNodalInterpW1pL_le {k : ℕ} (hk : 1 ≤ k) {σ : ℝ}
    (T : MeshSimplex[2]) (hσ : IsShapeRegularSimplex T σ)
    (u : Wkp volume (triangleOpens T) 2 (k + 1)) :
    ‖W1p.gradient (Wkp.firstOrder k u - triangleNodalInterpW1pL T hk u)‖ ≤
      brambleHilbertRefConst k hk * σ * (2 * Metric.diam T.closedInterior) ^ k * 2 *
        ‖Wkp.iteratedGradient k u‖ := by
  let L := (W1p.gradient (mu := volume) (Omega := triangleOpens T) (p := 2)).comp
    (Wkp.firstOrderL k - triangleNodalInterpW1pL T hk)
  let I := Wkp.iteratedGradientL (mu := volume) (Omega := triangleOpens T) (p := 2) k
  have hf : Continuous fun v : Wkp volume (triangleOpens T) 2 (k + 1) ↦
      ‖W1p.gradient (Wkp.firstOrder k v - triangleNodalInterpW1pL T hk v)‖ :=
    L.continuous.norm.congr fun v ↦ by
      dsimp only [L]
      rw [ContinuousLinearMap.comp_apply, sub_apply, Wkp.firstOrderL_apply]
  have hg : Continuous fun v : Wkp volume (triangleOpens T) 2 (k + 1) ↦
      brambleHilbertRefConst k hk * σ * (2 * Metric.diam T.closedInterior) ^ k * 2 *
        ‖Wkp.iteratedGradient k v‖ :=
    ((continuous_const (y := brambleHilbertRefConst k hk * σ *
        (2 * Metric.diam T.closedInterior) ^ k * 2)).mul I.continuous.norm).congr fun v ↦ by
      dsimp only [I]; rw [Pi.mul_apply, Wkp.iteratedGradientL_apply]
  exact (Wkp.denseRange_restrictL_ofTestFunctionₗ_top_of_convex (by norm_num) (k + 1)
    (convex_triangleOpens T)).induction_on u (isClosed_le hf hg)
    fun φ ↦ norm_gradient_sub_triangleNodalInterpW1pL_of_testFunction hk T hσ φ

end LocalInterpolationAndBrambleHilbert

end FiniteElement

end

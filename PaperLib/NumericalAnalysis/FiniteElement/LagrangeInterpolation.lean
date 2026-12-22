module

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.BoundaryTrace
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.P1Nodal
public import PaperLib.NumericalAnalysis.FiniteElement.OswaldNodalAveraging
public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import PaperLib.Analysis.LipschitzMaxwellRegularity.ConvexDirichletShift
import PaperLib.Analysis.LipschitzMaxwellRegularity.WeberPicardGeometry
import PaperLib.NumericalAnalysis.FiniteElement.OswaldErrorEstimate
import PaperLib.NumericalAnalysis.FiniteElement.SimplicialSobolevEstimate
import PaperLib.NumericalAnalysis.FiniteElement.SimplicialSobolevEstimate.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Morrey
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.Analysis.Sobolev.Wkp.Zero
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Global $P_1$ Nodal Lagrange Interpolation and Convex $H^2$ Dirichlet Coercivity

This module develops four interconnected finite-element and elliptic-regularity results on
conforming shape-regular simplicial meshes in $\mathbb{R}^d$ ($1 \le d \le 3$), proved entirely
under standard Lean axioms:

1. **Conforming $P_1$ Dirichlet subspace $V_h \subseteq H^1_0(\Omega)$**:
   `FiniteElement.scalarFEToW1p0` embeds conforming scalar Lagrange elements vanishing on all
   boundary facets injectively into `TauCeti.W1p0 volume ⟨Ω, hmesh.isOpen⟩ 2`. Its degree-1 image
   `FiniteElement.p1DirichletSubmodule` is finite-dimensional and complete, and is spanned by the
   interior Courant nodal hat functions `FiniteElement.p1DirichletNodalHat`, whose $L^2(\Omega)$
   values are linearly independent.
2. **Global $P_1$ nodal Lagrange interpolation error estimates ($1 \le d \le 3$)**:
   For $W \in H^2(\Omega)$ admitting a continuous representative $w \in C(\overline{\Omega})$ with
   $w|_{\partial\Omega} = 0$, the global $P_1$ nodal interpolant $I_h w \in V_h$ satisfies
   $$\|W - I_h w\|_{L^2(\Omega)}^2 \le C h^4 |W|_{H^2(\Omega)}^2, \qquad
     \|\nabla W - \nabla(I_h w)\|_{L^2(\Omega)}^2 \le C h^2 |W|_{H^2(\Omega)}^2,$$
   with $C = C(d, \sigma) > 0$ depending only on the dimension and shape-regularity constant
   (`FiniteElement.exists_p1_lagrangeInterp_error_bounds`).
3. **Continuous vanishing-boundary representative and convex $P_1$ interpolation ($d = 3$)**:
   On a convex conforming polyhedral domain $\Omega \subset \mathbb{R}^3$, every
   $W \in H^2(\Omega) \cap H^1_0(\Omega)$ admits a continuous representative on
   $\overline{\Omega}$ vanishing identically on $\partial\Omega$
   (`FiniteElement.exists_continuousOn_closure_zero_frontier_of_wkp_two_convex`), yielding
   unconditional $P_1$ interpolation bounds in $H^1_0(\Omega)$
   (`FiniteElement.exists_p1_lagrangeInterp_error_bounds_convex`).
4. **Global convex-domain $H^2$ Dirichlet coercivity in $\mathbb{R}^3$**:
   Every weak solution $u \in H^1_0(\Omega)$ of $-\Delta u = f \in L^2(\Omega)$ on a bounded
   open convex domain $\Omega \subset \mathbb{R}^3$ lifts to $W \in H^2(\Omega)$ with
   $|W|_{H^2(\Omega)}^2 \le c_3 \|f\|_{L^2(\Omega)}^2$
   (`FiniteElement.exists_wkp_two_hessian_le_of_convex`).

## References

* Ulrich Langer, Olaf Steinbach, Huidong Yang, *Robust discretization and solvers for elliptic
  optimal control problems with energy regularization*, arXiv:2102.03515 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

namespace FiniteElement

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Conforming `P₁` Dirichlet Subspace `V_h ⊆ H¹₀(Ω)` -/

section P1DirichletSubspace

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

/-- Canonical linear embedding of conforming degree-`k` scalar Lagrange elements vanishing on all
boundary facets into `H¹₀(Ω) = TauCeti.W1p0 volume ⟨Ω, hmesh.isOpen⟩ 2`. -/
def scalarFEToW1p0 (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    zeroOnFacetsScalarSubmodule hmesh k (boundaryMeshFacets Ω mesh) →ₗ[ℝ]
      TauCeti.W1p0 volume ⟨Ω, hmesh.isOpen⟩ 2 where
  toFun q := ⟨scalarFEToW1p hmesh q.val,
    scalarFEToW1p_mem_w1p0Submodule hmesh
      (mem_zeroOnFacetsScalarSubmodule_allDirichlet_iff.mp q.property)⟩
  map_add' q₁ q₂ := Subtype.ext (map_add (scalarFEToW1p hmesh) q₁.val q₂.val)
  map_smul' c q := Subtype.ext (map_smul (scalarFEToW1p hmesh) c q.val)

theorem coe_scalarFEToW1p0 (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (q : zeroOnFacetsScalarSubmodule hmesh k (boundaryMeshFacets Ω mesh)) :
    ((scalarFEToW1p0 hmesh k q : TauCeti.W1p0 volume ⟨Ω, hmesh.isOpen⟩ 2) :
      TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) = scalarFEToW1p hmesh q.val := by
  rfl

theorem value_scalarFEToW1p0_ae (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (q : zeroOnFacetsScalarSubmodule hmesh k (boundaryMeshFacets Ω mesh)) :
    (TauCeti.W1p.value (scalarFEToW1p0 hmesh k q : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) :
      Euc[d] → ℝ) =ᵐ[volume.restrict Ω] (q.val : Euc[d] → ℝ) :=
  value_scalarFEToW1p_ae hmesh q.val

theorem gradient_scalarFEToW1p0_ae (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (q : zeroOnFacetsScalarSubmodule hmesh k (boundaryMeshFacets Ω mesh)) :
    (TauCeti.W1p.gradient (scalarFEToW1p0 hmesh k q : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) :
      Euc[d] → Euc[d]) =ᵐ[volume.restrict Ω] q.val.grad :=
  gradient_scalarFEToW1p_ae hmesh q.val

theorem scalarFEToW1p0_injective (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    Function.Injective (scalarFEToW1p0 hmesh k) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  have hval : TauCeti.W1p.value (scalarFEToW1p hmesh q.val) = 0 := by
    have h1 : scalarFEToW1p hmesh q.val = 0 := by
      simpa only [coe_scalarFEToW1p0, ZeroMemClass.coe_zero] using congrArg Subtype.val hq
    rw [h1, map_zero]
  have hnorm : ‖q.val‖ ^ 2 = 0 := by
    rw [← norm_value_scalarFEToW1p_sq hmesh q.val, hval, norm_zero, zero_pow two_ne_zero]
  exact Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

/-- Conforming `P₁` Dirichlet finite element subspace `V_h = S_h^1(Ω_h) ∩ H¹₀(Ω)` inside
`TauCeti.W1p0 volume ⟨Ω, hmesh.isOpen⟩ 2`. -/
def p1DirichletSubmodule (hmesh : IsConformingMesh Ω mesh σ Q) :
    Submodule ℝ (TauCeti.W1p0 volume ⟨Ω, hmesh.isOpen⟩ 2) :=
  LinearMap.range (scalarFEToW1p0 hmesh 1)

theorem p1DirichletSubmodule_def (hmesh : IsConformingMesh Ω mesh σ Q) :
    p1DirichletSubmodule hmesh = LinearMap.range (scalarFEToW1p0 hmesh 1) := by
  rfl

@[simp]
theorem mem_p1DirichletSubmodule_iff (hmesh : IsConformingMesh Ω mesh σ Q)
    {u : TauCeti.W1p0 volume ⟨Ω, hmesh.isOpen⟩ 2} :
    u ∈ p1DirichletSubmodule hmesh ↔
      ∃ q : zeroOnFacetsScalarSubmodule hmesh 1 (boundaryMeshFacets Ω mesh),
        scalarFEToW1p0 hmesh 1 q = u := Iff.rfl

instance finiteDimensional_p1DirichletSubmodule (hmesh : IsConformingMesh Ω mesh σ Q) :
    FiniteDimensional ℝ (p1DirichletSubmodule hmesh) :=
  Module.Finite.range (scalarFEToW1p0 hmesh 1)

instance completeSpace_p1DirichletSubmodule (hmesh : IsConformingMesh Ω mesh σ Q) :
    CompleteSpace (p1DirichletSubmodule hmesh) := by
  let _ : NormedAddCommGroup (TauCeti.W1p0 volume ⟨Ω, hmesh.isOpen⟩ 2) :=
    Submodule.normedAddCommGroup (TauCeti.w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2).toSubmodule
  exact FiniteDimensional.completeSpace ℝ (p1DirichletSubmodule hmesh)

/-- Interior Courant `P₁` nodal hat basis function embedded in `H¹₀(Ω)`. -/
def p1DirichletNodalHat (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (P : interiorVertices Ω mesh) :
    TauCeti.W1p0 volume ⟨Ω, hmesh.isOpen⟩ 2 :=
  scalarFEToW1p0 hmesh 1
    ⟨p1NodalHat hmesh htri P.val, p1NodalHat_mem_zeroOnFacets hmesh htri P.property⟩

theorem p1DirichletNodalHat_def (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (P : interiorVertices Ω mesh) :
    p1DirichletNodalHat hmesh htri P =
      scalarFEToW1p0 hmesh 1
        ⟨p1NodalHat hmesh htri P.val, p1NodalHat_mem_zeroOnFacets hmesh htri P.property⟩ := by
  rfl

theorem p1DirichletNodalHat_mem (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (P : interiorVertices Ω mesh) :
    p1DirichletNodalHat hmesh htri P ∈ p1DirichletSubmodule hmesh :=
  ⟨⟨p1NodalHat hmesh htri P.val, p1NodalHat_mem_zeroOnFacets hmesh htri P.property⟩, rfl⟩

/-- The `L²(Ω)` value representatives of the interior Courant `P₁` hat basis are linearly
independent. -/
theorem linearIndependent_value_p1DirichletNodalHat (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) :
    LinearIndependent ℝ (fun P : interiorVertices Ω mesh ↦
      TauCeti.W1p.value (p1DirichletNodalHat hmesh htri P :
        TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)) := by
  let L : ConformingScalarFE hmesh 1 →ₗ[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
    (TauCeti.W1p.value (mu := volume) (Omega := ⟨Ω, hmesh.isOpen⟩) (p := 2)).toLinearMap.comp
      (scalarFEToW1p hmesh)
  have hker : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro q hq
    have hnorm : ‖q‖ ^ 2 = 0 := by
      rw [← norm_value_scalarFEToW1p_sq hmesh q]
      have hval : TauCeti.W1p.value (scalarFEToW1p hmesh q) = 0 := hq
      rw [hval, norm_zero, zero_pow two_ne_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  let ι : interiorVertices Ω mesh → meshVertices mesh :=
    fun P ↦ ⟨P.val, (mem_interiorVertices_iff.mp P.property).1⟩
  have hι_inj : Function.Injective ι := fun _ _ hPQ ↦
    Subtype.ext (congrArg (Subtype.val : meshVertices mesh → Euc[d]) hPQ)
  have hli_hat : LinearIndependent ℝ (fun P : interiorVertices Ω mesh ↦
      p1NodalHat hmesh htri P.val) :=
    (linearIndependent_p1NodalHat hmesh htri).comp ι hι_inj
  have hli := hli_hat.map' L hker
  have hfun : (L ∘ fun P : interiorVertices Ω mesh ↦ p1NodalHat hmesh htri P.val) =
      fun P : interiorVertices Ω mesh ↦
        TauCeti.W1p.value (p1DirichletNodalHat hmesh htri P :
          TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) := by
    funext P
    change TauCeti.W1p.value (scalarFEToW1p hmesh (p1NodalHat hmesh htri P.val)) = _
    rw [p1DirichletNodalHat_def, coe_scalarFEToW1p0]
  rwa [hfun] at hli

/-- The interior Courant `P₁` nodal hat functions span `p1DirichletSubmodule hmesh`. -/
theorem span_p1DirichletNodalHat_eq (hmesh : IsConformingMesh Ω mesh σ Q)
    (htri : IsTriangulationSimplicialComplex Ω mesh) :
    Submodule.span ℝ (Set.range (p1DirichletNodalHat hmesh htri)) =
      p1DirichletSubmodule hmesh := by
  rw [p1DirichletSubmodule_def]
  have hcomp : (scalarFEToW1p0 hmesh 1 ∘ p1NodalBasisZero hmesh htri) =
      p1DirichletNodalHat hmesh htri := by
    funext P
    rw [Function.comp_apply, p1DirichletNodalHat_def]
    exact congrArg (scalarFEToW1p0 hmesh 1) (Module.Basis.mk_apply _ _ P)
  rw [← hcomp, Set.range_comp, ← Submodule.map_span, (p1NodalBasisZero hmesh htri).span_eq]
  exact Submodule.map_top (scalarFEToW1p0 hmesh 1)

end P1DirichletSubspace

/-! ### 2. Global `P₁` Nodal Lagrange Interpolation Error Estimates (`1 ≤ d ≤ 3`) -/

section GlobalLagrangeInterpolation

variable {d : ℕ} [NeZero d]

/-- Two functions continuous on `T.closedInterior` that agree almost everywhere on
`simplexOpens T` agree pointwise everywhere on `T.closedInterior`. -/
private lemma eqOn_closedInterior_of_ae_eq_simplexOpens (T : MeshSimplex[d])
    {f g : Euc[d] → ℝ} (hf : ContinuousOn f T.closedInterior) (hg : ContinuousOn g T.closedInterior)
    (hae : f =ᵐ[volume.restrict (simplexOpens T : Set Euc[d])] g) :
    EqOn f g T.closedInterior := by
  have hae_int : f =ᵐ[volume.restrict (interior T.closedInterior)] g := by
    rwa [coe_simplexOpens] at hae
  have heq_int : EqOn f g (interior T.closedInterior) :=
    Measure.eqOn_open_of_ae_eq hae_int isOpen_interior (hf.mono interior_subset)
      (hg.mono interior_subset)
  intro x hx
  have hx_cl : x ∈ closure (interior T.closedInterior) := by
    rwa [closure_interior_closedInterior T]
  have : (nhdsWithin x (interior T.closedInterior)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp hx_cl
  exact tendsto_nhds_unique
    ((hf x hx).mono_left (nhdsWithin_mono x interior_subset))
    (((hg x hx).mono_left (nhdsWithin_mono x interior_subset)).congr'
      (eventuallyEq_nhdsWithin_iff.mpr (.of_forall fun _ hy ↦ (heq_int hy).symm)))

omit [NeZero d] in
/-- Every polynomial function in `Module.polyFunSubmodule Euc[d] k` is `C¹`-smooth. -/
private lemma contDiff_of_mem_polyFunSubmodule {k : ℕ} {f : Euc[d] → ℝ}
    (hf : f ∈ Module.polyFunSubmodule Euc[d] k) : ContDiff ℝ (1 : ℕ∞) f :=
  (analyticOnNhd_of_mem_polyFunSubmodule hf).contDiff

omit [NeZero d] in
/-- If `qWkp ∈ W^{2,2}(simplexOpens T)` has value a.e. equal to a smooth polynomial `q`, then its
weak gradient agrees a.e. with `gradient q` on `simplexOpens T`. -/
private lemma gradient_firstOrder_ae_eq_of_poly (T : MeshSimplex[d]) {k : ℕ}
    {q : Euc[d] → ℝ} (hq : q ∈ Module.polyFunSubmodule Euc[d] k)
    {qWkp : TauCeti.Wkp volume (simplexOpens T) 2 2}
    (hval : (TauCeti.Wkp.value 2 qWkp : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpens T)] q) :
    (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 qWkp) : Euc[d] → Euc[d]) =ᵐ[
      volume.restrict (simplexOpens T)] gradient q := by
  have hcd : ContDiff ℝ (1 : ℕ∞) q := contDiff_of_mem_polyFunSubmodule hq
  have hweak_q : TauCeti.HasWeakFDerivOn volume (simplexOpens T) q
      (fun x ↦ innerSL ℝ (gradient q x)) :=
    TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hcd.contDiffOn
  have hweak_u : TauCeti.HasWeakFDerivOn volume (simplexOpens T)
      (TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1 qWkp))
      (fun x ↦ innerSL ℝ (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 qWkp) x)) :=
    TauCeti.W1p.hasWeakFDerivOn (TauCeti.Wkp.firstOrder 1 qWkp)
  have hval1 : (TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1 qWkp) : Euc[d] → ℝ) =ᵐ[
      volume.restrict (simplexOpens T)] q := by
    rwa [TauCeti.Wkp.value_firstOrder 1 qWkp]
  have hweak_u' : TauCeti.HasWeakFDerivOn volume (simplexOpens T) q
      (fun x ↦ innerSL ℝ (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 qWkp) x)) :=
    hweak_u.congr_ae hval1
  filter_upwards [hweak_u'.ae_eq hweak_q] with x hx
  exact (InnerProductSpace.toDual ℝ Euc[d]).injective hx

omit [NeZero d] in
/-- Norm squared of an `L^2` function on an open set `U` equals the set integral of its squared
norm. -/
private lemma lp_norm_sq_eq_setIntegral {E : Type*} [NormedAddCommGroup E]
    {U : Set Euc[d]} (f : Lp E 2 (volume.restrict U)) :
    ‖f‖ ^ 2 = ∫ x in U, ‖f x‖ ^ 2 := by
  have h := (Lp.memLp f).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  rw [Lp.norm_def, h, ENNReal.toReal_ofReal (Real.rpow_nonneg
    (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _) _)]
  simp only [ENNReal.toReal_ofNat]
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul
    (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  norm_num

/-- On a cell `T ∈ mesh`, the piecewise gradient of `assembleConformingLagrangeFE` agrees a.e.
with `gradient (localLagrangeInterp T k w)`. -/
private lemma assembleConformingLagrangeFE_grad_ae_eq {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (hface : IsFaceToFaceMesh mesh) {k : ℕ} (hk : 1 ≤ k) (val : Euc[d] → ℝ)
    {T : MeshSimplex[d]} (hT : T ∈ mesh) :
    (assembleConformingLagrangeFE hmesh hface hk val).grad =ᵐ[volume.restrict T.closedInterior]
      gradient (localLagrangeInterp T k val) := by
  let q := assembleConformingLagrangeFE hmesh hface hk val
  have hloc : localPolyRep hT (ConformingFE.toSubmoduleLM q) =
      ⟨localLagrangeInterp T k val, localLagrangeInterp_mem T k val⟩ := by
    apply Subtype.ext
    have h1 := eqOn_localPolyRep hT (ConformingFE.toSubmoduleLM q)
    have h2 := assembleConformingLagrangeFE_eqOn_cell hmesh hface hk val hT
    have hsub : (localPolyRep hT (ConformingFE.toSubmoduleLM q) : Euc[d] → ℝ) -
        localLagrangeInterp T k val = 0 :=
      polyFunSubmodule_eq_zero_of_eqOn_zero (coe_simplexOpens T ▸ nonempty_simplexOpens T)
        (Submodule.sub_mem _ (localPolyRep hT _).property (localLagrangeInterp_mem T k val))
        fun x hx ↦ sub_eq_zero.mpr ((h1 hx).symm.trans (h2 hx))
    exact sub_eq_zero.mp hsub
  have hgrad := hmesh.piecewiseGrad_ae_eq_on_closedInterior hT (ConformingFE.toSubmoduleLM q)
  change piecewiseGrad (ConformingFE.toSubmoduleLM q) =ᵐ[volume.restrict T.closedInterior] _
  simpa only [hloc] using hgrad

/-- Local `H²` seminorm squared on a simplex cell equals the cell integral of the squared Hessian
norm of the global `H²` function. -/
private lemma cell_h2_seminorm_sq {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {T : MeshSimplex[d]}
    (hT_sub : simplexOpens T ≤ ⟨Ω, hmesh.isOpen⟩)
    (W : TauCeti.Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 2) :
    (sobolevSeminorm (simplexOpens T) 2 2 le_rfl (TauCeti.Wkp.restrictL hT_sub 2 W)) ^ 2 =
      ∫ x in T.closedInterior, ‖TauCeti.Wkp.iteratedGradient 1 W x‖ ^ 2 := by
  rw [sobolevSeminorm_succ_order, lowerOrderN_self, lp_norm_sq_eq_setIntegral,
    setIntegral_congr_set (ae_eq_volume_simplexOpens T).symm]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.Wkp.iteratedGradient_restrictL_ae hT_sub 1 W] with x hx
  rw [hx]

/-- Nodal-sum bound for `localLagrangeInterp T 1 w - q₁` derived from `L²` and `L∞` Bramble-Hilbert
approximations `q₁, q₂` and the simplicial polynomial inverse inequality. -/
private lemma cell_lagrange_poly_nodal_bound (T : MeshSimplex[d]) {C₁ C₂ C_inv H2_T : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hCinv : 0 < C_inv) (hH2_nn : 0 ≤ H2_T)
    {w q₁ q₂ : Euc[d] → ℝ} (hw_cont : ContinuousOn w T.closedInterior)
    (hq₁ : q₁ ∈ Module.polyFunSubmodule Euc[d] 1)
    (hq₂ : q₂ ∈ Module.polyFunSubmodule Euc[d] 1)
    (hq1_l2_sq : ∫ x in T.closedInterior, (w x - q₁ x) ^ 2 ≤
      (C₁ * (Metric.diam T.closedInterior) ^ 2 * H2_T) ^ 2)
    (hq2_sup : supNormOn T.closedInterior (fun x ↦ w x - q₂ x) ≤
      C₂ * (Metric.diam T.closedInterior) ^ ((2 : ℝ) - (d : ℝ) / 2) * H2_T)
    (hinv : supNormOn T.closedInterior (fun x ↦ q₁ x - q₂ x) ≤
      C_inv * (Metric.diam T.closedInterior) ^ (-(d : ℝ) / 2) *
        Real.sqrt (∫ x in T.closedInterior, (q₁ x - q₂ x) ^ 2)) :
    let V_B : ℝ := volume.real (Metric.closedBall (0 : Euc[d]) 1)
    let C_sup : ℝ := C_inv * (C₁ + C₂ * Real.sqrt V_B) + C₂
    let N_lat : ℝ := (Fintype.card (MvPolynomial.PrincipalLattice d 1) : ℝ)
    ∑ α : MvPolynomial.PrincipalLattice d 1,
      (localLagrangeInterp T 1 w (T.principalNode α) - q₁ (T.principalNode α)) ^ 2 ≤
      N_lat * (C_sup * (Metric.diam T.closedInterior) ^ ((2 : ℝ) - (d : ℝ) / 2) * H2_T) ^ 2 := by
  intro V_B C_sup N_lat
  have hVB_nn : 0 ≤ V_B := ENNReal.toReal_nonneg
  have hdiam_pos : 0 < Metric.diam T.closedInterior := diam_closedInterior_pos T
  have hT_comp : IsCompact T.closedInterior := isCompact_closedInterior T
  have hT_meas : MeasurableSet T.closedInterior := (isClosed_closedInterior T).measurableSet
  have hT_ne : T.closedInterior.Nonempty :=
    (nonempty_simplexOpens T).mono (coe_simplexOpens T ▸ interior_subset)
  have hq1_cont : ContinuousOn q₁ T.closedInterior :=
    (contDiff_of_mem_polyFunSubmodule hq₁).continuous.continuousOn
  have hq2_cont : ContinuousOn q₂ T.closedInterior :=
    (contDiff_of_mem_polyFunSubmodule hq₂).continuous.continuousOn
  have hwq1_cont : ContinuousOn (fun x ↦ w x - q₁ x) T.closedInterior := hw_cont.sub hq1_cont
  have hwq2_cont : ContinuousOn (fun x ↦ w x - q₂ x) T.closedInterior := hw_cont.sub hq2_cont
  have hq12_cont : ContinuousOn (fun x ↦ q₁ x - q₂ x) T.closedInterior := hq1_cont.sub hq2_cont
  have hq2_l2 : Real.sqrt (∫ x in T.closedInterior, (w x - q₂ x) ^ 2) ≤
      C₂ * Real.sqrt V_B * (Metric.diam T.closedInterior) ^ 2 * H2_T := by
    have hbdd : BddAbove ((fun x ↦ |w x - q₂ x|) '' T.closedInterior) :=
      (hT_comp.image_of_continuousOn hwq2_cont.abs).bddAbove
    have hpt : ∀ x ∈ T.closedInterior,
        (w x - q₂ x) ^ 2 ≤ supNormOn T.closedInterior (fun y ↦ w y - q₂ y) ^ 2 := fun x hx ↦ by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_supNormOn hbdd hx) 2
    have hint : IntegrableOn (fun x ↦ (w x - q₂ x) ^ 2) T.closedInterior volume :=
      ContinuousOn.integrableOn_compact hT_comp (hwq2_cont.pow 2)
    have hvol_le : ∫ x in T.closedInterior, (w x - q₂ x) ^ 2 ≤
        volume.real T.closedInterior *
          supNormOn T.closedInterior (fun y ↦ w y - q₂ y) ^ 2 := by
      calc ∫ x in T.closedInterior, (w x - q₂ x) ^ 2
        _ ≤ ∫ _ in T.closedInterior,
              supNormOn T.closedInterior (fun y ↦ w y - q₂ y) ^ 2 :=
            setIntegral_mono_on hint (integrableOn_const hT_comp.measure_lt_top.ne) hT_meas hpt
        _ = volume.real T.closedInterior *
              supNormOn T.closedInterior (fun y ↦ w y - q₂ y) ^ 2 := by
            rw [setIntegral_const, smul_eq_mul]
    have hpow_d : (Metric.diam T.closedInterior) ^ (d : ℝ) *
        ((Metric.diam T.closedInterior) ^ ((2 : ℝ) - (d : ℝ) / 2)) ^ 2 =
        ((Metric.diam T.closedInterior) ^ 2) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hdiam_pos.le,
        ← Real.rpow_add hdiam_pos, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul hdiam_pos.le]
      congr 1; ring
    have hsq : ∫ x in T.closedInterior, (w x - q₂ x) ^ 2 ≤
        (C₂ * Real.sqrt V_B * (Metric.diam T.closedInterior) ^ 2 * H2_T) ^ 2 := by
      have hvol := volume_real_closedInterior_le T
      calc ∫ x in T.closedInterior, (w x - q₂ x) ^ 2
        _ ≤ ((Metric.diam T.closedInterior) ^ d * V_B) *
              (C₂ * (Metric.diam T.closedInterior) ^ ((2 : ℝ) - (d : ℝ) / 2) * H2_T) ^ 2 :=
            hvol_le.trans (mul_le_mul hvol
              (pow_le_pow_left₀ (supNormOn_nonneg _) hq2_sup 2)
              (sq_nonneg _) (by positivity))
        _ = C₂ ^ 2 * V_B * ((Metric.diam T.closedInterior) ^ (d : ℝ) *
              ((Metric.diam T.closedInterior) ^ ((2 : ℝ) - (d : ℝ) / 2)) ^ 2) * H2_T ^ 2 := by
            rw [Real.rpow_natCast]; ring
        _ = C₂ ^ 2 * (Real.sqrt V_B) ^ 2 * ((Metric.diam T.closedInterior) ^ 2) ^ 2 *
              H2_T ^ 2 := by
            rw [hpow_d, Real.sq_sqrt hVB_nn]
        _ = (C₂ * Real.sqrt V_B * (Metric.diam T.closedInterior) ^ 2 * H2_T) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hq12_l2 : Real.sqrt (∫ x in T.closedInterior, (q₁ x - q₂ x) ^ 2) ≤
      (C₁ + C₂ * Real.sqrt V_B) * (Metric.diam T.closedInterior) ^ 2 * H2_T := by
    have h1m : MemLp (fun x ↦ w x - q₁ x) 2 (volume.restrict T.closedInterior) :=
      hwq1_cont.memLp_restrict_of_subset_isCompact hT_comp hT_meas Subset.rfl 2
    have h2m : MemLp (fun x ↦ w x - q₂ x) 2 (volume.restrict T.closedInterior) :=
      hwq2_cont.memLp_restrict_of_subset_isCompact hT_comp hT_meas Subset.rfl 2
    have htri : Real.sqrt (∫ x in T.closedInterior, (q₁ x - q₂ x) ^ 2) ≤
        Real.sqrt (∫ x in T.closedInterior, (w x - q₁ x) ^ 2) +
          Real.sqrt (∫ x in T.closedInterior, (w x - q₂ x) ^ 2) := by
      have hn := norm_sub_le (h2m.toLp _) (h1m.toLp _)
      have hLHS : ‖h2m.toLp _ - h1m.toLp _‖ =
          Real.sqrt (∫ x in T.closedInterior, (q₁ x - q₂ x) ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), lp_norm_sq_eq_setIntegral]
        congr 1; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (h2m.toLp _) (h1m.toLp _), h2m.coeFn_toLp,
          h1m.coeFn_toLp] with x hsub h2x h1x
        rw [hsub, Pi.sub_apply, h2x, h1x, Real.norm_eq_abs, sq_abs]; ring
      have hR1 : ‖h1m.toLp _‖ = Real.sqrt (∫ x in T.closedInterior, (w x - q₁ x) ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), lp_norm_sq_eq_setIntegral]
        congr 1; refine integral_congr_ae ?_
        filter_upwards [h1m.coeFn_toLp] with x hx
        rw [hx, Real.norm_eq_abs, sq_abs]
      have hR2 : ‖h2m.toLp _‖ = Real.sqrt (∫ x in T.closedInterior, (w x - q₂ x) ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), lp_norm_sq_eq_setIntegral]
        congr 1; refine integral_congr_ae ?_
        filter_upwards [h2m.coeFn_toLp] with x hx
        rw [hx, Real.norm_eq_abs, sq_abs]
      linarith
    have hq1_l2 : Real.sqrt (∫ x in T.closedInterior, (w x - q₁ x) ^ 2) ≤
        C₁ * (Metric.diam T.closedInterior) ^ 2 * H2_T :=
      (Real.sqrt_le_sqrt hq1_l2_sq).trans_eq (Real.sqrt_sq (by positivity))
    linarith
  have hq12_sup : supNormOn T.closedInterior (fun x ↦ q₁ x - q₂ x) ≤
      C_inv * (C₁ + C₂ * Real.sqrt V_B) *
        (Metric.diam T.closedInterior) ^ ((2 : ℝ) - (d : ℝ) / 2) * H2_T := by
    have hpow : (Metric.diam T.closedInterior) ^ (-(d : ℝ) / 2) *
        (Metric.diam T.closedInterior) ^ 2 =
        (Metric.diam T.closedInterior) ^ ((2 : ℝ) - (d : ℝ) / 2) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_add hdiam_pos]
      congr 1; ring
    calc supNormOn T.closedInterior (fun x ↦ q₁ x - q₂ x)
      _ ≤ C_inv * (Metric.diam T.closedInterior) ^ (-(d : ℝ) / 2) *
            ((C₁ + C₂ * Real.sqrt V_B) * (Metric.diam T.closedInterior) ^ 2 * H2_T) :=
          hinv.trans (mul_le_mul_of_nonneg_left hq12_l2 (by positivity))
      _ = C_inv * (C₁ + C₂ * Real.sqrt V_B) *
            ((Metric.diam T.closedInterior) ^ (-(d : ℝ) / 2) *
              (Metric.diam T.closedInterior) ^ 2) * H2_T := by ring
      _ = _ := by rw [hpow]
  have hwq1_sup : supNormOn T.closedInterior (fun x ↦ w x - q₁ x) ≤
      C_sup * (Metric.diam T.closedInterior) ^ ((2 : ℝ) - (d : ℝ) / 2) * H2_T := by
    have hsplit : (fun x ↦ w x - q₁ x) = (fun x ↦ (w x - q₂ x) - (q₁ x - q₂ x)) := by
      ext x; ring
    rw [hsplit]
    have hbdd2 : BddAbove ((fun x ↦ |w x - q₂ x|) '' T.closedInterior) :=
      (hT_comp.image_of_continuousOn hwq2_cont.abs).bddAbove
    have hbdd12 : BddAbove ((fun x ↦ |q₁ x - q₂ x|) '' T.closedInterior) :=
      (hT_comp.image_of_continuousOn hq12_cont.abs).bddAbove
    have hsub_le : supNormOn T.closedInterior (fun x ↦ (w x - q₂ x) - (q₁ x - q₂ x)) ≤
        supNormOn T.closedInterior (fun x ↦ w x - q₂ x) +
          supNormOn T.closedInterior (fun x ↦ q₁ x - q₂ x) :=
      supNormOn_le_of_forall hT_ne fun x hx ↦
        (abs_sub _ _).trans
          (add_le_add (abs_apply_le_supNormOn hbdd2 hx) (abs_apply_le_supNormOn hbdd12 hx))
    have hadd := add_le_add hq2_sup hq12_sup
    dsimp only [C_sup]
    linarith
  have hbdd1 : BddAbove ((fun x ↦ |w x - q₁ x|) '' T.closedInterior) :=
    (hT_comp.image_of_continuousOn hwq1_cont.abs).bddAbove
  calc ∑ α : MvPolynomial.PrincipalLattice d 1,
        (localLagrangeInterp T 1 w (T.principalNode α) - q₁ (T.principalNode α)) ^ 2
    _ ≤ ∑ _α : MvPolynomial.PrincipalLattice d 1,
          (C_sup * (Metric.diam T.closedInterior) ^ ((2 : ℝ) - (d : ℝ) / 2) * H2_T) ^ 2 := by
        refine Finset.sum_le_sum fun α _ ↦ ?_
        rw [localLagrangeInterp_apply_principalNode, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_apply_le_supNormOn hbdd1 (T.principalNode_mem_closedInterior α)).trans hwq1_sup) 2
    _ = N_lat * (C_sup * (Metric.diam T.closedInterior) ^ ((2 : ℝ) - (d : ℝ) / 2) * H2_T) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Local cell `L²` interpolation error bound on a single simplex `T ∈ mesh`. -/
private lemma cell_p1_l2_error_bound {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (hface : IsFaceToFaceMesh mesh)
    {T : MeshSimplex[d]} (hT : T ∈ mesh) (hT_sub : simplexOpens T ≤ ⟨Ω, hmesh.isOpen⟩)
    (W : TauCeti.Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 2) (w q₁ : Euc[d] → ℝ)
    (hw_cont : ContinuousOn w T.closedInterior)
    (hw_ae : (TauCeti.Wkp.value 2 W : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] w)
    (hq₁ : q₁ ∈ Module.polyFunSubmodule Euc[d] 1)
    (q_h : zeroOnFacetsScalarSubmodule hmesh 1 (boundaryMeshFacets Ω mesh))
    (hqh_eq : q_h.val = assembleConformingLagrangeFE hmesh hface le_rfl w)
    {C₁ C_p C_sup H2_T : ℝ} (hCp : 0 < C_p)
    (hq1_l2_sq : ∫ x in T.closedInterior, (w x - q₁ x) ^ 2 ≤
      (C₁ * (Metric.diam T.closedInterior) ^ 2 * H2_T) ^ 2)
    (hsum_nodal : ∑ α : MvPolynomial.PrincipalLattice d 1,
      (localLagrangeInterp T 1 w (T.principalNode α) - q₁ (T.principalNode α)) ^ 2 ≤
      (Fintype.card (MvPolynomial.PrincipalLattice d 1) : ℝ) *
        (C_sup * (Metric.diam T.closedInterior) ^ ((2 : ℝ) - (d : ℝ) / 2) * H2_T) ^ 2)
    (hpoly : ∫ x in T.closedInterior, (localLagrangeInterp T 1 w x - q₁ x) ^ 2 ≤
      C_p * (Metric.diam T.closedInterior) ^ d *
        ∑ α : MvPolynomial.PrincipalLattice d 1,
          (localLagrangeInterp T 1 w (T.principalNode α) - q₁ (T.principalNode α)) ^ 2) :
    let N_lat : ℝ := (Fintype.card (MvPolynomial.PrincipalLattice d 1) : ℝ)
    let C : ℝ := 2 * (C₁ ^ 2 + C_p * N_lat * C_sup ^ 2)
    let v_h : TauCeti.W1p0 volume ⟨Ω, hmesh.isOpen⟩ 2 := scalarFEToW1p0 hmesh 1 q_h
    ∫ x in T.closedInterior,
      ‖(TauCeti.Wkp.value 2 W -
        TauCeti.W1p.value (v_h : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)) x‖ ^ 2 ≤
      C * (Metric.diam T.closedInterior) ^ 4 * H2_T ^ 2 := by
  intro N_lat C v_h
  have hdiam_pos : 0 < Metric.diam T.closedInterior := diam_closedInterior_pos T
  let p : Euc[d] → ℝ := fun x ↦ localLagrangeInterp T 1 w x - q₁ x
  have hp_mem : p ∈ Module.polyFunSubmodule Euc[d] 1 :=
    Submodule.sub_mem _ (localLagrangeInterp_mem T 1 w) hq₁
  have hp_l2 : ∫ x in T.closedInterior, (p x) ^ 2 ≤
      C_p * N_lat * C_sup ^ 2 * (Metric.diam T.closedInterior) ^ 4 * H2_T ^ 2 := by
    have hpow_d : (Metric.diam T.closedInterior) ^ d *
        ((Metric.diam T.closedInterior) ^ ((2 : ℝ) - (d : ℝ) / 2)) ^ 2 =
        (Metric.diam T.closedInterior) ^ 4 := by
      rw [← Real.rpow_natCast _ d, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul hdiam_pos.le, ← Real.rpow_add hdiam_pos,
        ← Real.rpow_natCast _ 4]
      congr 1; ring
    calc ∫ x in T.closedInterior, (p x) ^ 2
      _ ≤ C_p * (Metric.diam T.closedInterior) ^ d *
            (N_lat * (C_sup * (Metric.diam T.closedInterior) ^ ((2 : ℝ) - (d : ℝ) / 2) *
              H2_T) ^ 2) :=
          hpoly.trans (mul_le_mul_of_nonneg_left hsum_nodal (by positivity))
      _ = C_p * N_lat * C_sup ^ 2 *
            ((Metric.diam T.closedInterior) ^ d *
              ((Metric.diam T.closedInterior) ^ ((2 : ℝ) - (d : ℝ) / 2)) ^ 2) * H2_T ^ 2 := by
          ring
      _ = _ := by rw [hpow_d]
  have hcell_eq : ∫ x in T.closedInterior,
        ‖(TauCeti.Wkp.value 2 W -
          TauCeti.W1p.value (v_h : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)) x‖ ^ 2 =
      ∫ x in T.closedInterior, ((w x - q₁ x) - p x) ^ 2 := by
    rw [setIntegral_congr_set (ae_eq_volume_simplexOpens T).symm,
      setIntegral_congr_set (ae_eq_volume_simplexOpens T).symm]
    refine integral_congr_ae ?_
    have hvh_ae := ae_restrict_of_ae_restrict_of_subset hT_sub
      (value_scalarFEToW1p0_ae hmesh 1 q_h)
    have hsub_ae := ae_restrict_of_ae_restrict_of_subset hT_sub
      (Lp.coeFn_sub (TauCeti.Wkp.value 2 W)
        (TauCeti.W1p.value (v_h : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)))
    have hw_T_ae := ae_restrict_of_ae_restrict_of_subset hT_sub hw_ae
    filter_upwards [hsub_ae, hw_T_ae, hvh_ae,
      ae_restrict_mem (simplexOpens T).isOpen.measurableSet] with x hsub hwx hvhx hx_mem
    have hxT : x ∈ T.closedInterior := interior_subset (coe_simplexOpens T ▸ hx_mem)
    have hq_eq : (q_h.val : Euc[d] → ℝ) x = localLagrangeInterp T 1 w x := by
      rw [hqh_eq]
      exact assembleConformingLagrangeFE_eqOn_cell hmesh hface le_rfl w hT hxT
    rw [hsub, Pi.sub_apply, hwx, hvhx, hq_eq, Real.norm_eq_abs, sq_abs]
    dsimp only [p]; ring
  have hint1 : IntegrableOn (fun x ↦ (w x - q₁ x) ^ 2) T.closedInterior volume :=
    ContinuousOn.integrableOn_compact (isCompact_closedInterior T)
      ((hw_cont.sub (contDiff_of_mem_polyFunSubmodule hq₁).continuous.continuousOn).pow 2)
  have hint2 : IntegrableOn (fun x ↦ (p x) ^ 2) T.closedInterior volume :=
    ContinuousOn.integrableOn_compact (isCompact_closedInterior T)
      ((contDiff_of_mem_polyFunSubmodule hp_mem).continuous.continuousOn.pow 2)
  have hint_sub : IntegrableOn (fun x ↦ ((w x - q₁ x) - p x) ^ 2) T.closedInterior volume :=
    ContinuousOn.integrableOn_compact (isCompact_closedInterior T)
      (((hw_cont.sub (contDiff_of_mem_polyFunSubmodule hq₁).continuous.continuousOn).sub
        (contDiff_of_mem_polyFunSubmodule hp_mem).continuous.continuousOn).pow 2)
  have hint_rhs : IntegrableOn (fun x ↦ 2 * (w x - q₁ x) ^ 2 + 2 * (p x) ^ 2)
      T.closedInterior volume :=
    ((hint1.const_mul 2).add (hint2.const_mul 2)).congr (.of_forall fun _ ↦ rfl)
  rw [hcell_eq]
  calc ∫ x in T.closedInterior, ((w x - q₁ x) - p x) ^ 2
    _ ≤ ∫ x in T.closedInterior, (2 * (w x - q₁ x) ^ 2 + 2 * (p x) ^ 2) :=
        setIntegral_mono_on hint_sub hint_rhs
          (isClosed_closedInterior T).measurableSet fun x _ ↦ by
            nlinarith [sq_nonneg ((w x - q₁ x) + p x)]
    _ = 2 * (∫ x in T.closedInterior, (w x - q₁ x) ^ 2) +
          2 * (∫ x in T.closedInterior, (p x) ^ 2) := by
        rw [integral_add (hint1.const_mul 2) (hint2.const_mul 2),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 * (C₁ * (Metric.diam T.closedInterior) ^ 2 * H2_T) ^ 2 +
          2 * (C_p * N_lat * C_sup ^ 2 * (Metric.diam T.closedInterior) ^ 4 * H2_T ^ 2) := by
        gcongr
    _ = C * (Metric.diam T.closedInterior) ^ 4 * H2_T ^ 2 := by dsimp only [C]; ring

/-- Local cell `H¹` seminorm interpolation error bound on a single simplex `T ∈ mesh`. -/
private lemma cell_p1_h1_error_bound {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (hface : IsFaceToFaceMesh mesh)
    {T : MeshSimplex[d]} (hT : T ∈ mesh) (hT_sub : simplexOpens T ≤ ⟨Ω, hmesh.isOpen⟩)
    (W : TauCeti.Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 2) (w q₁ : Euc[d] → ℝ)
    (hq₁ : q₁ ∈ Module.polyFunSubmodule Euc[d] 1)
    (q_h : zeroOnFacetsScalarSubmodule hmesh 1 (boundaryMeshFacets Ω mesh))
    (hqh_eq : q_h.val = assembleConformingLagrangeFE hmesh hface le_rfl w)
    {C₁ C_p C_sup H2_T : ℝ} (hCp : 0 < C_p)
    (hq1_h1_sq : ∫ x in T.closedInterior,
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W) x - gradient q₁ x‖ ^ 2 ≤
      (C₁ * Metric.diam T.closedInterior * H2_T) ^ 2)
    (hsum_nodal : ∑ α : MvPolynomial.PrincipalLattice d 1,
      (localLagrangeInterp T 1 w (T.principalNode α) - q₁ (T.principalNode α)) ^ 2 ≤
      (Fintype.card (MvPolynomial.PrincipalLattice d 1) : ℝ) *
        (C_sup * (Metric.diam T.closedInterior) ^ ((2 : ℝ) - (d : ℝ) / 2) * H2_T) ^ 2)
    (hpoly : ∫ x in T.closedInterior, ‖gradient (fun y ↦ localLagrangeInterp T 1 w y -
      q₁ y) x‖ ^ 2 ≤
      C_p * (Metric.diam T.closedInterior) ^ ((d : ℤ) - 2) *
        ∑ α : MvPolynomial.PrincipalLattice d 1,
          (localLagrangeInterp T 1 w (T.principalNode α) - q₁ (T.principalNode α)) ^ 2) :
    let N_lat : ℝ := (Fintype.card (MvPolynomial.PrincipalLattice d 1) : ℝ)
    let C : ℝ := 2 * (C₁ ^ 2 + C_p * N_lat * C_sup ^ 2)
    let v_h : TauCeti.W1p0 volume ⟨Ω, hmesh.isOpen⟩ 2 := scalarFEToW1p0 hmesh 1 q_h
    ∫ x in T.closedInterior,
      ‖(TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W) -
        TauCeti.W1p.gradient (v_h : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)) x‖ ^ 2 ≤
      C * (Metric.diam T.closedInterior) ^ 2 * H2_T ^ 2 := by
  intro N_lat C v_h
  have hdiam_pos : 0 < Metric.diam T.closedInterior := diam_closedInterior_pos T
  let p : Euc[d] → ℝ := fun x ↦ localLagrangeInterp T 1 w x - q₁ x
  have hp_mem : p ∈ Module.polyFunSubmodule Euc[d] 1 :=
    Submodule.sub_mem _ (localLagrangeInterp_mem T 1 w) hq₁
  have hp_h1 : ∫ x in T.closedInterior, ‖gradient p x‖ ^ 2 ≤
      C_p * N_lat * C_sup ^ 2 * (Metric.diam T.closedInterior) ^ 2 * H2_T ^ 2 := by
    have hpow_d : (Metric.diam T.closedInterior) ^ ((d : ℤ) - 2) *
        ((Metric.diam T.closedInterior) ^ ((2 : ℝ) - (d : ℝ) / 2)) ^ 2 =
        (Metric.diam T.closedInterior) ^ 2 := by
      rw [← Real.rpow_intCast _ ((d : ℤ) - 2), ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul hdiam_pos.le, ← Real.rpow_add hdiam_pos,
        ← Real.rpow_natCast _ 2]
      congr 1; push_cast; ring
    calc ∫ x in T.closedInterior, ‖gradient p x‖ ^ 2
      _ ≤ C_p * (Metric.diam T.closedInterior) ^ ((d : ℤ) - 2) *
            (N_lat * (C_sup * (Metric.diam T.closedInterior) ^ ((2 : ℝ) - (d : ℝ) / 2) *
              H2_T) ^ 2) :=
          hpoly.trans (mul_le_mul_of_nonneg_left hsum_nodal (by positivity))
      _ = C_p * N_lat * C_sup ^ 2 *
            ((Metric.diam T.closedInterior) ^ ((d : ℤ) - 2) *
              ((Metric.diam T.closedInterior) ^ ((2 : ℝ) - (d : ℝ) / 2)) ^ 2) * H2_T ^ 2 := by
          ring
      _ = _ := by rw [hpow_d]
  have hgrad_p : ∀ x, gradient p x =
      gradient (localLagrangeInterp T 1 w) x - gradient q₁ x := by
    intro x
    have h1 : DifferentiableAt ℝ (localLagrangeInterp T 1 w) x :=
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (localLagrangeInterp_mem T 1 w)).1 x
    have h2 : DifferentiableAt ℝ q₁ x :=
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hq₁).1 x
    change (InnerProductSpace.toDual ℝ Euc[d]).symm (fderiv ℝ (localLagrangeInterp T 1 w - q₁) x) =
      (InnerProductSpace.toDual ℝ Euc[d]).symm (fderiv ℝ (localLagrangeInterp T 1 w) x) -
        (InnerProductSpace.toDual ℝ Euc[d]).symm (fderiv ℝ q₁ x)
    rw [fderiv_sub h1 h2, map_sub]
  have hcell_eq : ∫ x in T.closedInterior,
        ‖(TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W) -
          TauCeti.W1p.gradient (v_h : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)) x‖ ^ 2 =
      ∫ x in T.closedInterior,
        ‖(TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W) x - gradient q₁ x) -
          gradient p x‖ ^ 2 := by
    rw [setIntegral_congr_set (ae_eq_volume_simplexOpens T).symm,
      setIntegral_congr_set (ae_eq_volume_simplexOpens T).symm]
    refine integral_congr_ae ?_
    have hvh_ae := ae_restrict_of_ae_restrict_of_subset hT_sub
      (gradient_scalarFEToW1p0_ae hmesh 1 q_h)
    have hsub_ae := ae_restrict_of_ae_restrict_of_subset hT_sub
      (Lp.coeFn_sub (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W))
        (TauCeti.W1p.gradient (v_h : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)))
    have hq_grad_ae := assembleConformingLagrangeFE_grad_ae_eq hmesh hface le_rfl w hT
    rw [← hqh_eq, ← Measure.restrict_congr_set (ae_eq_volume_simplexOpens T)] at hq_grad_ae
    filter_upwards [hsub_ae, hvh_ae, hq_grad_ae] with x hsub hvhx hqg
    rw [hsub, Pi.sub_apply, hvhx, hqg, hgrad_p]
    congr 1; abel_nf
  have hgradW_memLp : MemLp (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W)) 2
      (volume.restrict T.closedInterior) := by
    have hm := (Lp.memLp (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W))).restrict
      (simplexOpens T : Set Euc[d])
    rw [Measure.restrict_restrict_of_subset hT_sub,
      Measure.restrict_congr_set (ae_eq_volume_simplexOpens T)] at hm
    exact hm
  have hgradq1_cont : Continuous (gradient q₁) :=
    (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hq₁).2
  have hgradp_cont : Continuous (gradient p) :=
    (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp_mem).2
  have hgradq1_memLp : MemLp (gradient q₁) 2 (volume.restrict T.closedInterior) :=
    hgradq1_cont.continuousOn.memLp_restrict_of_subset_isCompact (isCompact_closedInterior T)
      (isClosed_closedInterior T).measurableSet Subset.rfl 2
  have hgradp_memLp : MemLp (gradient p) 2 (volume.restrict T.closedInterior) :=
    hgradp_cont.continuousOn.memLp_restrict_of_subset_isCompact (isCompact_closedInterior T)
      (isClosed_closedInterior T).measurableSet Subset.rfl 2
  have hint1 : IntegrableOn (fun x ↦
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W) x - gradient q₁ x‖ ^ 2)
      T.closedInterior volume :=
    (hgradW_memLp.sub hgradq1_memLp).integrable_norm_pow two_ne_zero
  have hint2 : IntegrableOn (fun x ↦ ‖gradient p x‖ ^ 2) T.closedInterior volume :=
    hgradp_memLp.integrable_norm_pow two_ne_zero
  have hint_sub : IntegrableOn (fun x ↦
      ‖(TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W) x - gradient q₁ x) -
        gradient p x‖ ^ 2) T.closedInterior volume :=
    ((hgradW_memLp.sub hgradq1_memLp).sub hgradp_memLp).integrable_norm_pow two_ne_zero
  have hint_rhs : IntegrableOn (fun x ↦
      2 * ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W) x - gradient q₁ x‖ ^ 2 +
        2 * ‖gradient p x‖ ^ 2) T.closedInterior volume :=
    ((hint1.const_mul 2).add (hint2.const_mul 2)).congr (.of_forall fun _ ↦ rfl)
  rw [hcell_eq]
  calc ∫ x in T.closedInterior,
        ‖(TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W) x - gradient q₁ x) -
          gradient p x‖ ^ 2
    _ ≤ ∫ x in T.closedInterior,
          (2 * ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W) x - gradient q₁ x‖ ^ 2 +
            2 * ‖gradient p x‖ ^ 2) :=
        setIntegral_mono_on hint_sub hint_rhs
          (isClosed_closedInterior T).measurableSet fun x _ ↦ by
            have htr := norm_sub_le
              (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W) x - gradient q₁ x)
              (gradient p x)
            nlinarith [sq_nonneg
              (‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W) x - gradient q₁ x‖ -
                ‖gradient p x‖), norm_nonneg
              ((TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W) x - gradient q₁ x) -
                gradient p x)]
    _ = 2 * (∫ x in T.closedInterior,
          ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W) x - gradient q₁ x‖ ^ 2) +
        2 * (∫ x in T.closedInterior, ‖gradient p x‖ ^ 2) := by
        rw [integral_add (hint1.const_mul 2) (hint2.const_mul 2),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 * (C₁ * Metric.diam T.closedInterior * H2_T) ^ 2 +
          2 * (C_p * N_lat * C_sup ^ 2 * (Metric.diam T.closedInterior) ^ 2 * H2_T ^ 2) := by
        gcongr
    _ = C * (Metric.diam T.closedInterior) ^ 2 * H2_T ^ 2 := by dsimp only [C]; ring

/-- Single-cell combined `L²` and `H¹` interpolation error bounds on `T ∈ mesh`. -/
private lemma cell_p1_lagrangeInterp_both_bounds {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q C₁ C₂ C_inv C_p : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (hface : IsFaceToFaceMesh mesh)
    (hC₁_pos : 0 < C₁) (hC₂_pos : 0 < C₂) (hCinv_pos : 0 < C_inv) (hCp_pos : 0 < C_p)
    {T : MeshSimplex[d]} (hT : T ∈ mesh)
    (W : TauCeti.Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 2) (w : Euc[d] → ℝ)
    (hw_cont : ContinuousOn w (closure Ω))
    (hw_ae : (TauCeti.Wkp.value 2 W : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] w)
    (q_h : zeroOnFacetsScalarSubmodule hmesh 1 (boundaryMeshFacets Ω mesh))
    (hqh_eq : q_h.val = assembleConformingLagrangeFE hmesh hface le_rfl w)
    (hBH : ∀ u : TauCeti.Wkp volume (simplexOpens T) 2 2,
      ∃ q ∈ Module.polyFunSubmodule Euc[d] 1,
        ∃ qWkp : TauCeti.Wkp volume (simplexOpens T) 2 2,
          (TauCeti.Wkp.value 2 qWkp : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpens T)] q ∧
          ∀ j (hj : j ≤ 2),
            sobolevSeminorm (simplexOpens T) j 2 hj (u - qWkp) ≤
              C₁ * (Metric.diam T.closedInterior) ^ (2 - j) *
                sobolevSeminorm (simplexOpens T) 2 2 le_rfl u)
    (hLinf : ∀ u : TauCeti.Wkp volume (simplexOpens T) 2 2,
      ∃ q ∈ Module.polyFunSubmodule Euc[d] 1,
        ∃ w_T : Euc[d] → ℝ,
          ContinuousOn w_T T.closedInterior ∧
          (TauCeti.Wkp.value 2 u : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpens T)] w_T ∧
          supNormOn T.closedInterior (fun x ↦ w_T x - q x) ≤
            C₂ * (Metric.diam T.closedInterior) ^ (((1 : ℕ) : ℝ) + 1 - (d : ℝ) / 2) *
              sobolevSeminorm (simplexOpens T) 2 2 le_rfl u)
    (hInv : ∀ {q : Euc[d] → ℝ}, q ∈ Module.polyFunSubmodule Euc[d] 1 →
      supNormOn T.closedInterior q ≤
        C_inv * (Metric.diam T.closedInterior) ^ (-(d : ℝ) / 2) *
          Real.sqrt (∫ x in T.closedInterior, (q x) ^ 2))
    (hPoly : ∀ p ∈ Module.polyFunSubmodule Euc[d] 1,
      ∫ x in T.closedInterior, (p x) ^ 2 ≤
        C_p * (Metric.diam T.closedInterior) ^ d *
          ∑ α : MvPolynomial.PrincipalLattice d 1, (p (T.principalNode α)) ^ 2 ∧
      ∫ x in T.closedInterior, ‖gradient p x‖ ^ 2 ≤
        C_p * (Metric.diam T.closedInterior) ^ ((d : ℤ) - 2) *
          ∑ α : MvPolynomial.PrincipalLattice d 1, (p (T.principalNode α)) ^ 2) :
    let V_B : ℝ := volume.real (Metric.closedBall (0 : Euc[d]) 1)
    let C_sup : ℝ := C_inv * (C₁ + C₂ * Real.sqrt V_B) + C₂
    let N_lat : ℝ := (Fintype.card (MvPolynomial.PrincipalLattice d 1) : ℝ)
    let C : ℝ := 2 * (C₁ ^ 2 + C_p * N_lat * C_sup ^ 2)
    let v_h : TauCeti.W1p0 volume ⟨Ω, hmesh.isOpen⟩ 2 := scalarFEToW1p0 hmesh 1 q_h
    ∫ x in T.closedInterior,
      ‖(TauCeti.Wkp.value 2 W -
        TauCeti.W1p.value (v_h : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)) x‖ ^ 2 ≤
      C * (simplexMeshDiam mesh) ^ 4 *
        ∫ x in T.closedInterior, ‖TauCeti.Wkp.iteratedGradient 1 W x‖ ^ 2 ∧
    ∫ x in T.closedInterior,
      ‖(TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W) -
        TauCeti.W1p.gradient (v_h : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)) x‖ ^ 2 ≤
      C * (simplexMeshDiam mesh) ^ 2 *
        ∫ x in T.closedInterior, ‖TauCeti.Wkp.iteratedGradient 1 W x‖ ^ 2 := by
  intro V_B C_sup N_lat C v_h
  have hVB_nn : 0 ≤ V_B := ENNReal.toReal_nonneg
  have hCsup_pos : 0 < C_sup := by positivity
  have hNlat_nn : 0 ≤ N_lat := Nat.cast_nonneg _
  have hC_pos : 0 < C := by positivity
  have hT_sub : simplexOpens T ≤ ⟨Ω, hmesh.isOpen⟩ := fun x hx ↦
    hmesh.interior_subset hT (coe_simplexOpens T ▸ hx)
  have hdiam_le : Metric.diam T.closedInterior ≤ simplexMeshDiam mesh := le_simplexMeshDiam hT
  let u_T : TauCeti.Wkp volume (simplexOpens T) 2 2 := TauCeti.Wkp.restrictL hT_sub 2 W
  let H2_T : ℝ := sobolevSeminorm (simplexOpens T) 2 2 le_rfl u_T
  have hH2_nn : 0 ≤ H2_T := sobolevSeminorm_nonneg _ _ _ _ _
  have hH2_sq : H2_T ^ 2 = ∫ x in T.closedInterior, ‖TauCeti.Wkp.iteratedGradient 1 W x‖ ^ 2 :=
    cell_h2_seminorm_sq hmesh hT_sub W
  obtain ⟨q₁, hq₁, q1Wkp, hq1_ae, hq1_est⟩ := hBH u_T
  obtain ⟨q₂, hq₂, w_T, hwT_cont, hwT_ae, hq2_est⟩ := hLinf u_T
  have hw_ae_T : (TauCeti.Wkp.value 2 u_T : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpens T)] w :=
    (TauCeti.Wkp.value_restrictL_ae hT_sub 2 W).trans
      (ae_restrict_of_ae_restrict_of_subset hT_sub hw_ae)
  have hw_cont_T : ContinuousOn w T.closedInterior :=
    hw_cont.mono (hmesh.closedInterior_subset_closure hT)
  have hw_eq_wT : EqOn w w_T T.closedInterior :=
    eqOn_closedInterior_of_ae_eq_simplexOpens T hw_cont_T hwT_cont (hw_ae_T.symm.trans hwT_ae)
  have hq1_l2_sq : ∫ x in T.closedInterior, (w x - q₁ x) ^ 2 ≤
      (C₁ * (Metric.diam T.closedInterior) ^ 2 * H2_T) ^ 2 := by
    have h0 : sobolevSeminorm (simplexOpens T) 0 2 (by omega) (u_T - q1Wkp) ≤
        C₁ * (Metric.diam T.closedInterior) ^ 2 * H2_T := by
      simpa only [Nat.sub_zero] using hq1_est 0 (by omega)
    rw [sobolevSeminorm_zero_order, ← TauCeti.Wkp.valueL_apply, map_sub,
      TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply] at h0
    have heq_int : ∫ x in T.closedInterior, (w x - q₁ x) ^ 2 =
        ‖TauCeti.Wkp.value 2 u_T - TauCeti.Wkp.value 2 q1Wkp‖ ^ 2 := by
      rw [lp_norm_sq_eq_setIntegral, setIntegral_congr_set (ae_eq_volume_simplexOpens T).symm]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.value 2 u_T) (TauCeti.Wkp.value 2 q1Wkp),
        hw_ae_T, hq1_ae] with x hsub hwu hq1x
      rw [hsub, Pi.sub_apply, hwu, hq1x, Real.norm_eq_abs, sq_abs]
    rw [heq_int]
    exact pow_le_pow_left₀ (norm_nonneg _) h0 2
  have hq1_h1_sq : ∫ x in T.closedInterior,
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W) x - gradient q₁ x‖ ^ 2 ≤
      (C₁ * Metric.diam T.closedInterior * H2_T) ^ 2 := by
    have h1 : sobolevSeminorm (simplexOpens T) 1 2 (by omega) (u_T - q1Wkp) ≤
        C₁ * Metric.diam T.closedInterior * H2_T := by
      simpa only [show 2 - 1 = 1 by omega, pow_one] using hq1_est 1 (by omega)
    rw [sobolevSeminorm_succ_order, lowerOrderN_succ (simplexOpens T) (k := 1) (m := 1) le_rfl,
      lowerOrderN_self, TauCeti.Wkp.iteratedGradient_zero, ← TauCeti.Wkp.firstOrder_one] at h1
    have hgrad_uT : (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u_T) : Euc[d] → Euc[d]) =ᵐ[
        volume.restrict (simplexOpens T)]
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W) := by
      rw [TauCeti.Wkp.firstOrder_one, TauCeti.Wkp.lowerOrder_restrictL,
        TauCeti.Wkp.restrictL_one, ← TauCeti.Wkp.firstOrder_one]
      exact TauCeti.W1p.gradient_restrictL_ae hT_sub (TauCeti.Wkp.firstOrder 1 W)
    have hgrad_q1 := gradient_firstOrder_ae_eq_of_poly T hq₁ hq1_ae
    have heq_int : ∫ x in T.closedInterior,
          ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W) x - gradient q₁ x‖ ^ 2 =
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (u_T - q1Wkp))‖ ^ 2 := by
      rw [lp_norm_sq_eq_setIntegral, setIntegral_congr_set (ae_eq_volume_simplexOpens T).symm]
      refine integral_congr_ae ?_
      have hsub_grad : TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (u_T - q1Wkp)) =
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u_T) -
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 q1Wkp) := by
        rw [← TauCeti.Wkp.firstOrderL_apply, map_sub, TauCeti.Wkp.firstOrderL_apply,
          TauCeti.Wkp.firstOrderL_apply, map_sub]
      rw [hsub_grad]
      filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u_T))
        (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 q1Wkp)), hgrad_uT, hgrad_q1] with
        x hsub hu hq1g
      rw [hsub, Pi.sub_apply, hu, hq1g]
    rw [heq_int]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hq2_sup : supNormOn T.closedInterior (fun x ↦ w x - q₂ x) ≤
      C₂ * (Metric.diam T.closedInterior) ^ ((2 : ℝ) - (d : ℝ) / 2) * H2_T := by
    have hcong : supNormOn T.closedInterior (fun x ↦ w x - q₂ x) =
        supNormOn T.closedInterior (fun x ↦ w_T x - q₂ x) := by
      rw [supNormOn_def, supNormOn_def]
      congr 1
      exact Set.image_congr fun x hx ↦ by rw [hw_eq_wT hx]
    rw [hcong]
    simpa only [Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num] using hq2_est
  have hsum_nodal := cell_lagrange_poly_nodal_bound T hC₁_pos hC₂_pos hCinv_pos hH2_nn
    hw_cont_T hq₁ hq₂ hq1_l2_sq hq2_sup (hInv (Submodule.sub_mem _ hq₁ hq₂))
  have hpoly_p := hPoly (fun x ↦ localLagrangeInterp T 1 w x - q₁ x)
    (Submodule.sub_mem _ (localLagrangeInterp_mem T 1 w) hq₁)
  have hl2_cell := cell_p1_l2_error_bound hmesh hface hT hT_sub W w q₁ hw_cont_T hw_ae hq₁ q_h
    hqh_eq hCp_pos hq1_l2_sq hsum_nodal hpoly_p.1
  have hh1_cell := cell_p1_h1_error_bound hmesh hface hT hT_sub W w q₁ hq₁ q_h
    hqh_eq hCp_pos hq1_h1_sq hsum_nodal hpoly_p.2
  rw [← hH2_sq]
  exact ⟨hl2_cell.trans (by gcongr), hh1_cell.trans (by gcongr)⟩

/-- Global `L²` and `H¹` norm-squared bounds aggregated from cellwise integral bounds. -/
private lemma p1_lagrangeInterp_global_of_cell {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q C : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (W : TauCeti.Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 2)
    (v : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)
    (hcells : ∀ T ∈ mesh,
      ∫ x in T.closedInterior,
        ‖(TauCeti.Wkp.value 2 W - TauCeti.W1p.value v) x‖ ^ 2 ≤
        C * (simplexMeshDiam mesh) ^ 4 *
          ∫ x in T.closedInterior, ‖TauCeti.Wkp.iteratedGradient 1 W x‖ ^ 2 ∧
      ∫ x in T.closedInterior,
        ‖(TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W) - TauCeti.W1p.gradient v) x‖ ^ 2 ≤
        C * (simplexMeshDiam mesh) ^ 2 *
          ∫ x in T.closedInterior, ‖TauCeti.Wkp.iteratedGradient 1 W x‖ ^ 2) :
    ‖TauCeti.Wkp.value 2 W - TauCeti.W1p.value v‖ ^ 2 ≤
      C * (simplexMeshDiam mesh) ^ 4 * ‖TauCeti.Wkp.iteratedGradient 1 W‖ ^ 2 ∧
    ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W) - TauCeti.W1p.gradient v‖ ^ 2 ≤
      C * (simplexMeshDiam mesh) ^ 2 * ‖TauCeti.Wkp.iteratedGradient 1 W‖ ^ 2 := by
  have hint_R : IntegrableOn (fun x ↦ ‖TauCeti.Wkp.iteratedGradient 1 W x‖ ^ 2) Ω volume :=
    (Lp.memLp _).integrable_norm_pow two_ne_zero
  constructor
  · rw [lp_norm_sq_eq_setIntegral, lp_norm_sq_eq_setIntegral]
    dsimp only [Opens.coe_mk]
    have hint_L : IntegrableOn (fun x ↦
        ‖(TauCeti.Wkp.value 2 W - TauCeti.W1p.value v) x‖ ^ 2) Ω volume :=
      (Lp.memLp _).integrable_norm_pow two_ne_zero
    rw [hmesh.setIntegral_eq_sum_closedInterior hint_L,
      hmesh.setIntegral_eq_sum_closedInterior hint_R, Finset.mul_sum]
    exact Finset.sum_le_sum fun T hT ↦ (hcells T hT).1
  · rw [lp_norm_sq_eq_setIntegral, lp_norm_sq_eq_setIntegral]
    dsimp only [Opens.coe_mk]
    have hint_L : IntegrableOn (fun x ↦
        ‖(TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W) -
          TauCeti.W1p.gradient v) x‖ ^ 2) Ω volume :=
      (Lp.memLp _).integrable_norm_pow two_ne_zero
    rw [hmesh.setIntegral_eq_sum_closedInterior hint_L,
      hmesh.setIntegral_eq_sum_closedInterior hint_R, Finset.mul_sum]
    exact Finset.sum_le_sum fun T hT ↦ (hcells T hT).2

/-- Global `L²` and `H¹` interpolation error bounds for fixed cellwise approximation constants. -/
private lemma p1_lagrangeInterp_global_of_consts {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q C₁ C₂ C_inv C_p : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (hface : IsFaceToFaceMesh mesh)
    (hC₁_pos : 0 < C₁) (hC₂_pos : 0 < C₂) (hCinv_pos : 0 < C_inv) (hCp_pos : 0 < C_p)
    (W : TauCeti.Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 2) (w : Euc[d] → ℝ)
    (hw_cont : ContinuousOn w (closure Ω))
    (hw_ae : (TauCeti.Wkp.value 2 W : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] w)
    (hw0 : ∀ x ∈ frontier Ω, w x = 0)
    (hBH : ∀ T ∈ mesh, ∀ u : TauCeti.Wkp volume (simplexOpens T) 2 2,
      ∃ q ∈ Module.polyFunSubmodule Euc[d] 1,
        ∃ qWkp : TauCeti.Wkp volume (simplexOpens T) 2 2,
          (TauCeti.Wkp.value 2 qWkp : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpens T)] q ∧
          ∀ j (hj : j ≤ 2),
            sobolevSeminorm (simplexOpens T) j 2 hj (u - qWkp) ≤
              C₁ * (Metric.diam T.closedInterior) ^ (2 - j) *
                sobolevSeminorm (simplexOpens T) 2 2 le_rfl u)
    (hLinf : ∀ T ∈ mesh, ∀ u : TauCeti.Wkp volume (simplexOpens T) 2 2,
      ∃ q ∈ Module.polyFunSubmodule Euc[d] 1,
        ∃ w_T : Euc[d] → ℝ,
          ContinuousOn w_T T.closedInterior ∧
          (TauCeti.Wkp.value 2 u : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpens T)] w_T ∧
          supNormOn T.closedInterior (fun x ↦ w_T x - q x) ≤
            C₂ * (Metric.diam T.closedInterior) ^ (((1 : ℕ) : ℝ) + 1 - (d : ℝ) / 2) *
              sobolevSeminorm (simplexOpens T) 2 2 le_rfl u)
    (hInv : ∀ T ∈ mesh, ∀ {q : Euc[d] → ℝ}, q ∈ Module.polyFunSubmodule Euc[d] 1 →
      supNormOn T.closedInterior q ≤
        C_inv * (Metric.diam T.closedInterior) ^ (-(d : ℝ) / 2) *
          Real.sqrt (∫ x in T.closedInterior, (q x) ^ 2))
    (hPoly : ∀ T ∈ mesh, ∀ p ∈ Module.polyFunSubmodule Euc[d] 1,
      ∫ x in T.closedInterior, (p x) ^ 2 ≤
        C_p * (Metric.diam T.closedInterior) ^ d *
          ∑ α : MvPolynomial.PrincipalLattice d 1, (p (T.principalNode α)) ^ 2 ∧
      ∫ x in T.closedInterior, ‖gradient p x‖ ^ 2 ≤
        C_p * (Metric.diam T.closedInterior) ^ ((d : ℤ) - 2) *
          ∑ α : MvPolynomial.PrincipalLattice d 1, (p (T.principalNode α)) ^ 2) :
    let V_B : ℝ := volume.real (Metric.closedBall (0 : Euc[d]) 1)
    let C_sup : ℝ := C_inv * (C₁ + C₂ * Real.sqrt V_B) + C₂
    let N_lat : ℝ := (Fintype.card (MvPolynomial.PrincipalLattice d 1) : ℝ)
    let C : ℝ := 2 * (C₁ ^ 2 + C_p * N_lat * C_sup ^ 2)
    let v : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2 :=
      scalarFEToW1p hmesh (assembleConformingLagrangeFE hmesh hface le_rfl w)
    ‖TauCeti.Wkp.value 2 W - TauCeti.W1p.value v‖ ^ 2 ≤
      C * (simplexMeshDiam mesh) ^ 4 * ‖TauCeti.Wkp.iteratedGradient 1 W‖ ^ 2 ∧
    ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W) - TauCeti.W1p.gradient v‖ ^ 2 ≤
      C * (simplexMeshDiam mesh) ^ 2 * ‖TauCeti.Wkp.iteratedGradient 1 W‖ ^ 2 := by
  let q_h : zeroOnFacetsScalarSubmodule hmesh 1 (boundaryMeshFacets Ω mesh) :=
    ⟨assembleConformingLagrangeFE hmesh hface le_rfl w,
      assembleConformingLagrangeFE_mem_zeroOnFacets hmesh hface le_rfl Subset.rfl w
        fun _ hp x hx ↦ hw0 x ((mem_boundaryMeshFacets_iff.mp hp).2 hx)⟩
  have hglob := p1_lagrangeInterp_global_of_cell hmesh W
    (scalarFEToW1p0 hmesh 1 q_h : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) fun T hT ↦
    cell_p1_lagrangeInterp_both_bounds hmesh hface hC₁_pos hC₂_pos hCinv_pos hCp_pos hT W w
      hw_cont hw_ae q_h rfl (hBH T hT) (hLinf T hT) (hInv T hT) (hPoly T hT)
  simpa only [coe_scalarFEToW1p0] using hglob

/-- Global `L²` and `H¹` interpolation error bounds stated directly on `scalarFEToW1p`. -/
private lemma p1_lagrangeInterp_global_bounds (hd : d ≤ 3) (σ : ℝ) :
    ∃ C > 0, ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
      (hmesh : IsConformingMesh Ω mesh σ Q) (hface : IsFaceToFaceMesh mesh)
      (W : TauCeti.Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 2) (w : Euc[d] → ℝ),
      ContinuousOn w (closure Ω) →
      (TauCeti.Wkp.value 2 W : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] w →
      (∀ x ∈ frontier Ω, w x = 0) →
      let v : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2 :=
        scalarFEToW1p hmesh (assembleConformingLagrangeFE hmesh hface le_rfl w)
      ‖TauCeti.Wkp.value 2 W - TauCeti.W1p.value v‖ ^ 2 ≤
        C * (simplexMeshDiam mesh) ^ 4 * ‖TauCeti.Wkp.iteratedGradient 1 W‖ ^ 2 ∧
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W) - TauCeti.W1p.gradient v‖ ^ 2 ≤
        C * (simplexMeshDiam mesh) ^ 2 * ‖TauCeti.Wkp.iteratedGradient 1 W‖ ^ 2 := by
  obtain ⟨C₁, hC₁_pos, hBH⟩ := exists_sobolev_approx_simplex (d := d) 1 σ
  obtain ⟨C₂, hC₂_pos, hLinf⟩ := exists_linfty_sobolev_approx_simplex (d := d) hd le_rfl σ
  obtain ⟨C_inv, hCinv_pos, hInv⟩ := exists_simplicial_poly_supNorm_le_l2 (d := d) 1 σ
  obtain ⟨C_p, hCp_pos, hPoly⟩ := exists_poly_l2_h1_le_sum_principalNode_sq d 1 σ
  let V_B : ℝ := volume.real (Metric.closedBall (0 : Euc[d]) 1)
  have hVB_nn : 0 ≤ V_B := ENNReal.toReal_nonneg
  let C_sup : ℝ := C_inv * (C₁ + C₂ * Real.sqrt V_B) + C₂
  have hCsup_pos : 0 < C_sup := by positivity
  let N_lat : ℝ := (Fintype.card (MvPolynomial.PrincipalLattice d 1) : ℝ)
  have hNlat_nn : 0 ≤ N_lat := Nat.cast_nonneg _
  let C : ℝ := 2 * (C₁ ^ 2 + C_p * N_lat * C_sup ^ 2)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun hmesh hface W w hw_cont hw_ae hw0 ↦ ?_⟩
  exact p1_lagrangeInterp_global_of_consts hmesh hface hC₁_pos hC₂_pos hCinv_pos hCp_pos
    W w hw_cont hw_ae hw0
    (fun T hT ↦ hBH T (hmesh.isShapeRegularSimplex hT))
    (fun T hT ↦ hLinf T (hmesh.isShapeRegularSimplex hT))
    (fun T hT ↦ hInv T (hmesh.isShapeRegularSimplex hT))
    (fun T hT ↦ hPoly (hmesh.isShapeRegularSimplex hT))

/-- **Global `P₁` nodal Lagrange interpolation error estimates (`1 ≤ d ≤ 3`)**: for every
conforming shape-regular face-to-face mesh on `Ω ⊆ ℝ^d` and every `W ∈ H²(Ω)` with continuous
representative `w` on `closure Ω` vanishing on `frontier Ω`, the assembled conforming `P₁` nodal
interpolant `v_h ∈ V_h ⊆ H¹₀(Ω)` satisfies optimal `O(h²)` `L²` and `O(h)` `H¹` error bounds. -/
theorem exists_p1_lagrangeInterp_error_bounds (hd : d ≤ 3) (σ : ℝ) :
    ∃ C > 0, ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
      (hmesh : IsConformingMesh Ω mesh σ Q) (hface : IsFaceToFaceMesh mesh)
      (W : TauCeti.Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 2) (w : Euc[d] → ℝ),
      ContinuousOn w (closure Ω) →
      (TauCeti.Wkp.value 2 W : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] w →
      ∀ hw0 : ∀ x ∈ frontier Ω, w x = 0,
      let v_h : TauCeti.W1p0 volume ⟨Ω, hmesh.isOpen⟩ 2 :=
        scalarFEToW1p0 hmesh 1
          ⟨assembleConformingLagrangeFE hmesh hface le_rfl w,
            assembleConformingLagrangeFE_mem_zeroOnFacets hmesh hface le_rfl Subset.rfl w
              fun _ hp x hx ↦ hw0 x ((mem_boundaryMeshFacets_iff.mp hp).2 hx)⟩
      v_h ∈ p1DirichletSubmodule hmesh ∧
      ‖TauCeti.Wkp.value 2 W -
          TauCeti.W1p.value (v_h : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)‖ ^ 2 ≤
        C * (simplexMeshDiam mesh) ^ 4 * ‖TauCeti.Wkp.iteratedGradient 1 W‖ ^ 2 ∧
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W) -
          TauCeti.W1p.gradient (v_h : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)‖ ^ 2 ≤
        C * (simplexMeshDiam mesh) ^ 2 * ‖TauCeti.Wkp.iteratedGradient 1 W‖ ^ 2 := by
  obtain ⟨C, hC_pos, hEst⟩ := p1_lagrangeInterp_global_bounds hd σ
  refine ⟨C, hC_pos, fun hmesh hface W w hw_cont hw_ae hw0 ↦ ?_⟩
  refine ⟨(mem_p1DirichletSubmodule_iff hmesh).mpr ⟨_, rfl⟩, ?_⟩
  simpa only [coe_scalarFEToW1p0] using hEst hmesh hface W w hw_cont hw_ae hw0

end GlobalLagrangeInterpolation

/-! ### 3. Continuous Vanishing-Boundary Representative and Convex `P₁` Interpolation (`d = 3`) -/

section ConvexInterpolation3D

/-- Every `W ∈ H²(Ω) ∩ H¹₀(Ω)` on a convex conforming polyhedral domain `Ω ⊂ ℝ³` admits a
continuous representative on `closure Ω` that vanishes identically on `frontier Ω`. -/
theorem exists_continuousOn_closure_zero_frontier_of_wkp_two_convex
    {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (hconv : Convex ℝ Ω)
    (W : TauCeti.Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 2)
    (hW0 : TauCeti.Wkp.lowerOrder 1 W ∈ TauCeti.w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2) :
    ∃ w : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContinuousOn w (closure Ω) ∧
      (TauCeti.Wkp.value 2 W : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict Ω] w ∧
      ∀ x ∈ frontier Ω, w x = 0 := by
  have hLip : Ω.IsLipschitzDomain (EuclideanSpace ℝ (Fin 2)) :=
    hconv.isLipschitzDomain_of_affineIsometryEquiv hmesh.isOpen
      MeasureTheory.euclid3ToProd.toAffineIsometryEquiv
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞) < 2 * (2 : ℝ≥0∞) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hW0' : TauCeti.Wkp.firstOrder 1 W ∈ TauCeti.w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2 := by
    rwa [TauCeti.Wkp.firstOrder_one]
  exact TauCeti.Wkp.exists_continuousOn_closure_ae_eq_and_eqOn_frontier_of_isLipschitzDomain
    (by norm_num) hdim hLip hmesh.isBounded hW0'

/-- Existential form of the `P₁` Lagrange interpolation error estimate. -/
private lemma p1_lagrangeInterp_exists_of_cont {d : ℕ} [NeZero d] (hd : d ≤ 3) (σ : ℝ) :
    ∃ C > 0, ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
      (hmesh : IsConformingMesh Ω mesh σ Q), IsFaceToFaceMesh mesh →
      ∀ (W : TauCeti.Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 2) (w : Euc[d] → ℝ),
        ContinuousOn w (closure Ω) →
        (TauCeti.Wkp.value 2 W : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] w →
        (∀ x ∈ frontier Ω, w x = 0) →
        ∃ v_h ∈ p1DirichletSubmodule hmesh,
          ‖TauCeti.Wkp.value 2 W -
              TauCeti.W1p.value (v_h : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)‖ ^ 2 ≤
            C * (simplexMeshDiam mesh) ^ 4 * ‖TauCeti.Wkp.iteratedGradient 1 W‖ ^ 2 ∧
          ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W) -
              TauCeti.W1p.gradient (v_h : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)‖ ^ 2 ≤
            C * (simplexMeshDiam mesh) ^ 2 * ‖TauCeti.Wkp.iteratedGradient 1 W‖ ^ 2 := by
  obtain ⟨C, hC_pos, hEst⟩ := p1_lagrangeInterp_global_bounds hd σ
  refine ⟨C, hC_pos, fun hmesh hface W w hw_cont hw_ae hw0 ↦ ?_⟩
  let q_h : zeroOnFacetsScalarSubmodule hmesh 1 (boundaryMeshFacets _ _) :=
    ⟨assembleConformingLagrangeFE hmesh hface le_rfl w,
      assembleConformingLagrangeFE_mem_zeroOnFacets hmesh hface le_rfl Subset.rfl w
        fun _ hp x hx ↦ hw0 x ((mem_boundaryMeshFacets_iff.mp hp).2 hx)⟩
  have hbounds := hEst hmesh hface W w hw_cont hw_ae hw0
  refine ⟨scalarFEToW1p0 hmesh 1 q_h, (mem_p1DirichletSubmodule_iff hmesh).mpr ⟨q_h, rfl⟩, ?_, ?_⟩
  · rw [coe_scalarFEToW1p0]
    exact hbounds.1
  · rw [coe_scalarFEToW1p0]
    exact hbounds.2

private lemma apply_convex_cont_rep
    {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (hconv : Convex ℝ Ω)
    (W : TauCeti.Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 2)
    (hW0 : TauCeti.Wkp.lowerOrder 1 W ∈ TauCeti.w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2)
    {P : Prop}
    (hP : ∀ w : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContinuousOn w (closure Ω) →
      (TauCeti.Wkp.value 2 W : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict Ω] w →
      (∀ x ∈ frontier Ω, w x = 0) → P) : P :=
  let ⟨w, hw_cont, hw_ae, hw0⟩ :=
    exists_continuousOn_closure_zero_frontier_of_wkp_two_convex hmesh hconv W hW0
  hP w hw_cont hw_ae hw0

private lemma exists_pos_mono {P Q : ℝ → Prop}
    (h : ∃ C > 0, P C) (hPQ : ∀ C, P C → Q C) : ∃ C > 0, Q C :=
  let ⟨C, hC, hP⟩ := h
  ⟨C, hC, hPQ C hP⟩

/-- **Global convex `P₁` nodal Lagrange interpolation error estimates in `ℝ³`**: for every convex
conforming face-to-face polyhedral mesh on `Ω ⊂ ℝ³` and every `W ∈ H²(Ω) ∩ H¹₀(Ω)`, there exists
`v_h ∈ V_h = p1DirichletSubmodule hmesh` with optimal `O(h²)` `L²` and `O(h)` `H¹` error bounds. -/
theorem exists_p1_lagrangeInterp_error_bounds_convex (σ : ℝ) :
    ∃ C > 0, ∀ {Ω : Set (EuclideanSpace ℝ (Fin 3))}
      {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)} {Q : ℝ}
      (hmesh : IsConformingMesh Ω mesh σ Q), IsFaceToFaceMesh mesh → Convex ℝ Ω →
      ∀ (W : TauCeti.Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 2),
      TauCeti.Wkp.lowerOrder 1 W ∈ TauCeti.w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2 →
      ∃ v_h ∈ p1DirichletSubmodule hmesh,
        ‖TauCeti.Wkp.value 2 W -
            TauCeti.W1p.value (v_h : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)‖ ^ 2 ≤
          C * (simplexMeshDiam mesh) ^ 4 * ‖TauCeti.Wkp.iteratedGradient 1 W‖ ^ 2 ∧
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W) -
            TauCeti.W1p.gradient (v_h : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)‖ ^ 2 ≤
          C * (simplexMeshDiam mesh) ^ 2 * ‖TauCeti.Wkp.iteratedGradient 1 W‖ ^ 2 :=
  exists_pos_mono (p1_lagrangeInterp_exists_of_cont (d := 3) le_rfl σ) fun _ hEst
      {_} {_} {_} hmesh hface hconv W hW0 ↦
    apply_convex_cont_rep hmesh hconv W hW0 (hEst hmesh hface W)

end ConvexInterpolation3D

/-! ### 4. Global Convex-Domain `H²` Dirichlet Coercivity in `ℝ³` -/

section ConvexDirichletCoercivity3D

/-- **Global convex-domain `H²` Dirichlet coercivity in `ℝ³`**: on any bounded open convex domain
`Ω ⊂ ℝ³`, there exists `c₃ > 0` such that every weak Dirichlet solution `u ∈ H¹₀(Ω)` of
`-Δu = f ∈ L²(Ω)` admits an `H²(Ω)` lift `W` satisfying `Wkp.lowerOrder 1 W = u` and
`‖Wkp.iteratedGradient 1 W‖ ^ 2 ≤ c₃ * ‖f‖ ^ 2`. -/
theorem exists_wkp_two_hessian_le_of_convex {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))))
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∃ c₃ > 0, ∀ (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))))
      (u : TauCeti.W1p0 volume Ω 2),
      TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u →
      ∃ W : TauCeti.Wkp volume Ω 2 2,
        TauCeti.Wkp.lowerOrder 1 W = (u : TauCeti.W1p volume Ω 2) ∧
        ‖TauCeti.Wkp.iteratedGradient 1 W‖ ^ 2 ≤ c₃ * ‖f‖ ^ 2 := by
  obtain ⟨C, hC_nn, hshift⟩ :=
    MeasureTheory.exists_convex_dirichlet_poisson_wkp_two_shift Ω.isOpen hbdd hconv
      (κ := 1) zero_lt_one
  obtain ⟨R₀, hR₀⟩ := hbdd.subset_ball (0 : EuclideanSpace ℝ (Fin 3))
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hball : (Ω : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.ball 0 R :=
    hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))
  let C_u : ℝ := (2 * R) * (2 * R + 1)
  have hCu_nn : 0 ≤ C_u := by positivity
  let K : ℝ := max 1 (C * (1 + C_u))
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨K ^ 2, by positivity, fun f u hu ↦ ?_⟩
  have hsol : ∀ v : TauCeti.W1p0 volume Ω 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
          (u : TauCeti.W1p volume Ω 2) (v : TauCeti.W1p volume Ω 2) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
          f x * TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x := by
    intro v
    simpa only [one_smul] using (TauCeti.PDE.isWeakSolutionDirichlet_iff f u).mp hu v
  obtain ⟨W, hW_eq, hW_norm⟩ := hshift f u hsol
  have hpoinc : ‖TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)‖ ≤
      2 * R * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ :=
    TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hball u.property
  have hgrad_sq : ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
      2 * R * ‖f‖ * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ := by
    have hE := hu.energyFormH1_eq_dirichletForcing u
    rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq,
      TauCeti.PDE.dirichletForcing_apply] at hE
    rw [hE]
    have h1 : ⟪f, TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)⟫ ≤
        ‖f‖ * ‖TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)‖ := real_inner_le_norm _ _
    have h2 : ‖f‖ * ‖TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)‖ ≤
        ‖f‖ * (2 * R * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖) :=
      mul_le_mul_of_nonneg_left hpoinc (norm_nonneg _)
    linarith only [h1, h2]
  have hgrad_le : ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ ≤ 2 * R * ‖f‖ := by
    by_cases hg0 : ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ = 0
    · rw [hg0]; positivity
    · have hg_pos : 0 < ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0)
      have hsq' : ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ *
          ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ ≤
          (2 * R * ‖f‖) * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ := by
        simpa only [sq] using hgrad_sq
      exact le_of_mul_le_mul_right hsq' hg_pos
  have hu_le : ‖(u : TauCeti.W1p volume Ω 2)‖ ≤ C_u * ‖f‖ := by
    have hsum : ‖(u : TauCeti.W1p volume Ω 2)‖ ≤
        ‖TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)‖ +
          ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ :=
      TauCeti.W1p.norm_le_norm_value_add_norm_gradient _
    have hval_le : ‖TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)‖ ≤
        2 * R * (2 * R * ‖f‖) :=
      hpoinc.trans (mul_le_mul_of_nonneg_left hgrad_le (by positivity))
    calc ‖(u : TauCeti.W1p volume Ω 2)‖
      _ ≤ ‖TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)‖ +
            ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ := hsum
      _ ≤ 2 * R * (2 * R * ‖f‖) + 2 * R * ‖f‖ := add_le_add hval_le hgrad_le
      _ = C_u * ‖f‖ := by dsimp only [C_u]; ring
  have hhess_le : ‖TauCeti.Wkp.iteratedGradient 1 W‖ ≤ K * ‖f‖ := by
    calc ‖TauCeti.Wkp.iteratedGradient 1 W‖
      _ ≤ ‖W‖ := TauCeti.Wkp.norm_iteratedGradient_le 1 W
      _ ≤ C * (‖f‖ + ‖(u : TauCeti.W1p volume Ω 2)‖) := hW_norm
      _ ≤ C * (‖f‖ + C_u * ‖f‖) := by gcongr
      _ = C * (1 + C_u) * ‖f‖ := by ring
      _ ≤ K * ‖f‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  refine ⟨W, hW_eq, ?_⟩
  calc ‖TauCeti.Wkp.iteratedGradient 1 W‖ ^ 2
    _ ≤ (K * ‖f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hhess_le 2
    _ = K ^ 2 * ‖f‖ ^ 2 := by ring

end ConvexDirichletCoercivity3D

/-! ### 5. Concrete 3D Witness on the Reference Tetrahedron -/

section ConcreteWitness3D

/-- Non-vacuity witness on the 3D reference tetrahedron `refSimplex 3`: there exists a nonzero
`W ∈ H²(int(T̂)) ∩ H¹₀(int(T̂))` satisfying all hypotheses of
`exists_continuousOn_closure_zero_frontier_of_wkp_two_convex` and
`exists_p1_lagrangeInterp_error_bounds_convex`, with a nontrivial continuous zero-boundary
representative. -/
theorem refSimplex3_wkp_two_witness :
    let T := refSimplex 3
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := interior T.closedInterior
    let hmesh := isConformingMesh_singleton T
    IsFaceToFaceMesh ({T} : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)) ∧
    Convex ℝ Ω ∧
    ∃ W : TauCeti.Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 2,
      W ≠ 0 ∧
      TauCeti.Wkp.lowerOrder 1 W ∈ TauCeti.w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2 := by
  dsimp only
  let T := refSimplex 3
  let Ω : Set (EuclideanSpace ℝ (Fin 3)) := interior T.closedInterior
  let hmesh := isConformingMesh_singleton T
  refine ⟨isFaceToFaceMesh_singleton T, ?_, ?_⟩
  · have hconv := convex_simplexOpens T
    rwa [coe_simplexOpens] at hconv
  · let x₀ : EuclideanSpace ℝ (Fin 3) := simplexIncenter T
    let r : ℝ := simplexInradius T
    have hr_pos : 0 < r := simplexInradius_pos T
    have hr_sub : Metric.ball x₀ r ⊆ Ω :=
      interior_maximal (Metric.ball_subset_closedBall.trans
        (closedBall_simplexIncenter_subset_closedInterior T)) Metric.isOpen_ball
    have hx₀ : x₀ ∈ Ω := hr_sub (Metric.mem_ball_self hr_pos)
    let b : ContDiffBump x₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩
    have htsupp : tsupport b ⊆ Ω := by
      rw [b.tsupport_eq]
      exact (Metric.closedBall_subset_ball (by change r / 2 < r; linarith)).trans hr_sub
    let φ : 𝓓(⟨Ω, hmesh.isOpen⟩, ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, htsupp⟩
    let W : TauCeti.Wkp volume ⟨Ω, hmesh.isOpen⟩ 2 2 :=
      TauCeti.Wkp.ofTestFunctionₗ 2 φ
    refine ⟨W, ?_, ?_⟩
    · intro hW0
      have hval0 : (TauCeti.Wkp.value 2 W : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict Ω]
          0 := by
        rw [hW0, ← TauCeti.Wkp.valueL_apply, map_zero]
        exact Lp.coeFn_zero _ _ _
      have hvalφ : (TauCeti.Wkp.value 2 W : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict Ω]
          (φ : EuclideanSpace ℝ (Fin 3) → ℝ) := by
        rw [TauCeti.Wkp.value_ofTestFunctionₗ 2 φ]
        exact TauCeti.testFunctionLp_apply_ae 2 φ
      have h0 : EqOn (φ : EuclideanSpace ℝ (Fin 3) → ℝ) 0 Ω :=
        Measure.eqOn_open_of_ae_eq (hvalφ.symm.trans hval0) hmesh.isOpen
          b.continuous.continuousOn continuousOn_const
      have h1 : (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x₀ = 1 :=
        b.one_of_mem_closedBall (Metric.mem_closedBall_self (by change (0 : ℝ) ≤ r / 4; linarith))
      have h2 : (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x₀ = 0 := h0 hx₀
      linarith
    · have hlow : TauCeti.Wkp.lowerOrder 1 W =
          TauCeti.W1p.ofTestFunctionₗ volume ⟨Ω, hmesh.isOpen⟩ 2 φ := by
        rw [TauCeti.Wkp.lowerOrder_ofTestFunctionₗ 1 φ, TauCeti.Wkp.ofTestFunctionₗ_one]
        rfl
      rw [hlow]
      exact TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ

end ConcreteWitness3D

end FiniteElement

end

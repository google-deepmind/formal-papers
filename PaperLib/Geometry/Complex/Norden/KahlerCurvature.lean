module

public import PaperLib.Geometry.Complex.Norden.HolomorphicCurvature
public import PaperLib.Geometry.Complex.Norden.LeftInvariant

import Mathlib.Tactic.FinCases
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Kähler–Norden (`𝒲₀`) Curvature Identities and Neutral Model Checks

Proves curvature commutation and scalar identities for Kähler–Norden (`𝒲₀`) manifolds
(`IsW0.curvatureTensor_apply_J`, `IsW0.secondAssociatedScalarCurv_eq_neg_scalarCurv`,
`IsW0.hasPointwiseConstHolomorphicSectionalCurv_zero`) and verifies vanishing curvature, Ricci,
scalar, Weyl, holomorphic sectional curvature, and non-degenerate/degenerate/totally real 2-plane
witnesses on the flat neutral `(2, 2)` model `stdNordenStructure4`.

## Main declarations

- `IsW0.curvatureTensor_apply_J`, `IsW0.curv_apply_J_right`, `IsW0.curv_apply_J_J_right`,
  `IsW0.curv_apply_J_left`, `IsW0.curv_apply_J_J_left`, `IsW0.curv_self_J`,
  `IsW0.ricci_apply_J_left`, `IsW0.ricci_apply_J_J`,
  `IsW0.secondAssociatedScalarCurv_eq_neg_scalarCurv`,
  `IsW0.scalarCurv_add_secondAssociatedScalarCurv_eq_zero`,
  `IsW0.hasPointwiseConstHolomorphicSectionalCurv_zero`.
- `stdNordenStructure4_curvatureTensor_eq_zero`, `stdNordenStructure4_curv_eq_zero`,
  `stdNordenStructure4_ricci_eq_zero`, `stdNordenStructure4_scalarCurv_eq_zero`,
  `stdNordenStructure4_associatedScalarCurv_eq_zero`,
  `stdNordenStructure4_secondAssociatedScalarCurv_eq_zero`,
  `stdNordenStructure4_weylTensor_eq_zero`,
  `stdNordenStructure4_hasPointwiseConstHolomorphicSectionalCurv_zero`,
  `stdNordenStructure4_plane_witnesses`.

## References

* Marta Teofilova, *Lie groups as four-dimensional special complex manifolds with Norden
  metric*, arXiv:1104.5349 (2011) (source licensed under CC-PDDC).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

open TauCeti.Manifold

namespace Manifold.NordenStructure

section W0AndModel

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {S : NordenStructure I M}

/-- On a Kähler–Norden (`𝒲₀`) manifold, the curvature operator `R(u, v)` commutes with `J`. -/
theorem IsW0.curvatureTensor_apply_J (h : S.IsW0) (x : M) (u v w : TangentSpace I x) :
    S.cov.curvatureTensor x u v (S.J x w) = S.J x (S.cov.curvatureTensor x u v w) := by
  have hcovJ := S.isW0_iff_covDerivJ_eq_zero.1 h
  have hcomm (Z : Π y : M, TangentSpace I y) (y : M) (a : TangentSpace I y)
      (hZ : MDiffAt (T% Z) y) : S.cov (fun z ↦ S.J z (Z z)) y a = S.J y (S.cov Z y a) := by
    have h0 := S.covDerivJ_apply hZ a; rw [hcovJ y a (Z y)] at h0; exact sub_eq_zero.1 h0.symm
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hJZ : CMDiff ∞ (T% fun y ↦ S.J y (Z y)) :=
    S.toAlmostComplex.toEndomorphism.contMDiff.clm_bundle_apply hZ
  have hZ_Y : (fun y ↦ S.cov (fun z ↦ S.J z (Z z)) y (Y y)) =
      fun y ↦ S.J y (S.cov Z y (Y y)) :=
    funext fun y ↦ hcomm Z y (Y y) (hZ.mdifferentiable (by simp) y)
  have hZ_X : (fun y ↦ S.cov (fun z ↦ S.J z (Z z)) y (X y)) =
      fun y ↦ S.J y (S.cov Z y (X y)) :=
    funext fun y ↦ hcomm Z y (X y) (hZ.mdifferentiable (by simp) y)
  have hYZ : MDiffAt (T% fun y ↦ S.cov Z y (Y y)) x :=
    (S.cov.contMDiff_apply hY hZ).mdifferentiable (by simp) x
  have hXZ : MDiffAt (T% fun y ↦ S.cov Z y (X y)) x :=
    (S.cov.contMDiff_apply hX hZ).mdifferentiable (by simp) x
  rw [S.cov.curvatureTensor_apply x hX hY hJZ, S.cov.curvatureTensor_apply x hX hY hZ,
    curvatureOperator_apply, curvatureOperator_apply, hZ_Y, hZ_X,
    hcomm _ x (X x) hYZ, hcomm _ x (Y x) hXZ,
    hcomm Z x (mlieBracket I X Y x) (hZ.mdifferentiable (by simp) x), map_sub, map_sub]

theorem IsW0.curv_apply_J_right (h : S.IsW0) (x : M) (u v w z : TangentSpace I x) :
    S.curv x u v (S.J x w) z = S.curv x u v w (S.J x z) := by
  rw [curv_apply, h.curvatureTensor_apply_J x u v w, S.metric_J_apply, curv_apply]

theorem IsW0.curv_apply_J_J_right (h : S.IsW0) (x : M) (u v w z : TangentSpace I x) :
    S.curv x u v (S.J x w) (S.J x z) = -S.curv x u v w z := by
  rw [curv_apply, h.curvatureTensor_apply_J x u v w, S.metric_J_J, curv_apply]

theorem IsW0.curv_apply_J_left (h : S.IsW0) (x : M) (u v w z : TangentSpace I x) :
    S.curv x (S.J x u) v w z = S.curv x u (S.J x v) w z := by
  rw [S.curv_swap_pairs, h.curv_apply_J_right x w z u v, ← S.curv_swap_pairs]

theorem IsW0.curv_apply_J_J_left (h : S.IsW0) (x : M) (u v w z : TangentSpace I x) :
    S.curv x (S.J x u) (S.J x v) w z = -S.curv x u v w z := by
  rw [S.curv_swap_pairs, h.curv_apply_J_J_right x w z u v, ← S.curv_swap_pairs]

theorem IsW0.curv_self_J (h : S.IsW0) (x : M) (u w z : TangentSpace I x) :
    S.curv x u (S.J x u) w z = 0 := by
  have h1 := h.curv_apply_J_left x u u w z
  have h2 := S.curv_antisymm_first x (S.J x u) u w z; linarith

theorem IsW0.ricci_apply_J_left (h : S.IsW0) (x : M) (u v : TangentSpace I x) :
    S.ricci x (S.J x u) v = S.ricci x u (S.J x v) := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b
  have h1 (i) : S.curv x (d i) (S.J x u) v (b i) = S.curv x (S.J x (d i)) u v (b i) :=
    (h.curv_apply_J_left x _ u v (b i)).symm
  have hsh : ∑ i, S.curv x (S.J x (d i)) u v (b i) = ∑ i, S.curv x (d i) u v (S.J x (b i)) := by
    let B : LinearMap.BilinForm ℝ (TangentSpace I x) :=
      (LinearMap.applyₗ v).comp ((S.curv x).flip u)
    have hB : ∑ i, B (S.J x (d i)) (b i) = ∑ i, B (d i) (S.J x (b i)) := by
      simpa only [TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
        J_apply] using (S.isNordenMetric x).sum_dualBasis_J_left_eq_right B b
    exact hB
  rw [S.ricci_eq_sum_dualBasis x b, S.ricci_eq_sum_dualBasis x b]
  change ∑ i, S.curv x (d i) (S.J x u) v (b i) = ∑ i, S.curv x (d i) u (S.J x v) (b i)
  simp_rw [h1]; rw [hsh]
  exact Finset.sum_congr rfl fun i _ ↦ (h.curv_apply_J_right x _ u v (b i)).symm

theorem IsW0.ricci_apply_J_J (h : S.IsW0) (x : M) (u v : TangentSpace I x) :
    S.ricci x (S.J x u) (S.J x v) = -S.ricci x u v := by
  rw [h.ricci_apply_J_left, S.J_apply_J, map_neg]

theorem IsW0.secondAssociatedScalarCurv_eq_neg_scalarCurv (h : S.IsW0) (x : M) :
    S.secondAssociatedScalarCurv x = -S.scalarCurv x := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  rw [S.secondAssociatedScalarCurv_eq_sum_dualBasis x b, S.scalarCurv_eq_double_sum_dualBasis x b]
  simp_rw [h.curv_apply_J_J_right, Finset.sum_neg_distrib]

theorem IsW0.scalarCurv_add_secondAssociatedScalarCurv_eq_zero (h : S.IsW0) (x : M) :
    S.scalarCurv x + S.secondAssociatedScalarCurv x = 0 := by
  rw [h.secondAssociatedScalarCurv_eq_neg_scalarCurv, add_neg_cancel]

theorem IsW0.hasPointwiseConstHolomorphicSectionalCurv_zero (h : S.IsW0) (x : M) :
    S.HasPointwiseConstHolomorphicSectionalCurv x 0 := by
  rw [hasPointwiseConstHolomorphicSectionalCurv_iff]
  intro u _
  rw [S.sectionalCurv_eq_div_pi1, h.curv_self_J, zero_div]

/-- Flat neutral `ℝ⁴` has vanishing curvature tensor everywhere. -/
theorem stdNordenStructure4_curvatureTensor_eq_zero (x : EuclideanSpace ℝ (Fin 4)) :
    stdNordenStructure4.cov.curvatureTensor x = 0 := by
  ext u v w
  let u₀ : EuclideanSpace ℝ (Fin 4) :=
    tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x u
  let v₀ : EuclideanSpace ℝ (Fin 4) :=
    tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x v
  let w₀ : EuclideanSpace ℝ (Fin 4) :=
    tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x w
  let X (a : EuclideanSpace ℝ (Fin 4)) :
      Π y : EuclideanSpace ℝ (Fin 4), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y := fun _ ↦ a
  have hX (a : EuclideanSpace ℝ (Fin 4)) : CMDiff ∞ (T% (X a)) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  have hcov (a y : EuclideanSpace ℝ (Fin 4)) (b : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y) :
      stdNordenStructure4.cov (X a) y b = 0 := by
    have hdiff : DifferentiableAt ℝ (fun _ : EuclideanSpace ℝ (Fin 4) ↦ a) y :=
      differentiableAt_const _
    rw [stdNordenStructure4_cov_eq_flat y (X a) ((hX a).mdifferentiable (by simp) y) b]
    apply (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y).injective
    rw [map_zero]
    exact (leviCivitaConnection_eq_fderiv_model_space (V := fun _ ↦ a) (x := y)
      hdiff b).trans (by rw [fderiv_const_apply]; rfl)
  have hbr : mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (X u₀) (X v₀) x = 0 := by
    have ht := (stdNordenStructure4.cov.torsion_eq_zero_iff.1
      stdNordenStructure4.isLeviCivitaConnection.torsion)
      ((hX u₀).mdifferentiable (by simp) x) ((hX v₀).mdifferentiable (by simp) x)
    rw [hcov v₀ x (X u₀ x), hcov u₀ x (X v₀ x), sub_self] at ht; exact ht.symm
  have h0_eq : (fun y : EuclideanSpace ℝ (Fin 4) ↦ stdNordenStructure4.cov (X w₀) y (X v₀ y)) =
      X 0 := funext fun y ↦ hcov w₀ y (X v₀ y)
  have h0_eq' : (fun y : EuclideanSpace ℝ (Fin 4) ↦ stdNordenStructure4.cov (X w₀) y (X u₀ y)) =
      X 0 := funext fun y ↦ hcov w₀ y (X u₀ y)
  change stdNordenStructure4.cov.curvatureTensor x (X u₀ x) (X v₀ x) (X w₀ x) = 0
  rw [stdNordenStructure4.cov.curvatureTensor_apply x (hX u₀) (hX v₀) (hX w₀),
    curvatureOperator_apply, h0_eq, h0_eq', hbr, hcov 0 x _, hcov 0 x _, map_zero,
    sub_self, sub_zero]

/-- Flat neutral `ℝ⁴` has vanishing lowered `(0, 4)`-curvature tensor everywhere. -/
theorem stdNordenStructure4_curv_eq_zero (x : EuclideanSpace ℝ (Fin 4)) :
    stdNordenStructure4.curv x = 0 := by
  ext u v w z; simp [stdNordenStructure4_curvatureTensor_eq_zero x]

/-- Flat neutral `ℝ⁴` is Ricci-flat. -/
theorem stdNordenStructure4_ricci_eq_zero (x : EuclideanSpace ℝ (Fin 4)) :
    stdNordenStructure4.ricci x = 0 := by
  rw [ricci_def]
  exact stdNordenStructure4.cov.ricciTensor_eq_zero_of_curvatureTensor_eq_zero x
    (stdNordenStructure4_curvatureTensor_eq_zero x)

/-- Flat neutral `ℝ⁴` is scalar-flat (`τ = 0`). -/
theorem stdNordenStructure4_scalarCurv_eq_zero (x : EuclideanSpace ℝ (Fin 4)) :
    stdNordenStructure4.scalarCurv x = 0 := by
  rw [scalarCurv_eq_metricTrace, stdNordenStructure4_ricci_eq_zero x,
    LinearMap.BilinForm.metricTrace_zero]

/-- Flat neutral `ℝ⁴` has vanishing associated scalar curvature (`τ* = 0`). -/
theorem stdNordenStructure4_associatedScalarCurv_eq_zero (x : EuclideanSpace ℝ (Fin 4)) :
    stdNordenStructure4.associatedScalarCurv x = 0 := by
  rw [associatedScalarCurv_def, stdNordenStructure4_ricci_eq_zero x]
  have hz : LinearMap.BilinForm.compRight (0 : LinearMap.BilinForm ℝ
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x))
      (stdNordenStructure4.J x).toLinearMap = 0 := by
    ext u v; rfl
  rw [hz, LinearMap.BilinForm.metricTrace_zero]

/-- Flat neutral `ℝ⁴` has vanishing second associated scalar curvature (`τ** = 0`). -/
theorem stdNordenStructure4_secondAssociatedScalarCurv_eq_zero (x : EuclideanSpace ℝ (Fin 4)) :
    stdNordenStructure4.secondAssociatedScalarCurv x = 0 := by
  rw [isW0_stdNordenStructure4.secondAssociatedScalarCurv_eq_neg_scalarCurv x,
    stdNordenStructure4_scalarCurv_eq_zero x, neg_zero]

/-- Flat neutral `ℝ⁴` has vanishing Weyl conformal curvature tensor. -/
theorem stdNordenStructure4_weylTensor_eq_zero (x : EuclideanSpace ℝ (Fin 4)) :
    stdNordenStructure4.weylTensor x = 0 := by
  ext u v w z
  rw [weylTensor_apply, stdNordenStructure4_curv_eq_zero x,
    stdNordenStructure4_ricci_eq_zero x, stdNordenStructure4_scalarCurv_eq_zero x]
  simp [psi1_apply]

/-- Flat neutral `ℝ⁴` has pointwise constant holomorphic sectional curvature `0`. -/
theorem stdNordenStructure4_hasPointwiseConstHolomorphicSectionalCurv_zero
    (x : EuclideanSpace ℝ (Fin 4)) :
    stdNordenStructure4.HasPointwiseConstHolomorphicSectionalCurv x 0 :=
  isW0_stdNordenStructure4.hasPointwiseConstHolomorphicSectionalCurv_zero x

/-- Concrete positive and negative 2-plane witnesses on `stdNordenStructure4`:
`(e₀, J e₀)` is a non-degenerate holomorphic 2-plane with sectional curvature `0`;
`(e₀ + e₃, J(e₀ + e₃))` is a degenerate holomorphic 2-plane; `(e₀, e₁)` is a non-degenerate
totally real pair; and `(e₀, J e₀)` is not totally real. -/
theorem stdNordenStructure4_plane_witnesses (x : EuclideanSpace ℝ (Fin 4)) :
    let e (i : Fin 4) : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x :=
      EuclideanSpace.basisFun (Fin 4) ℝ i
    stdNordenStructure4.IsHolomorphicPlane x
        (Submodule.span ℝ {e 0, stdNordenStructure4.J x (e 0)}) ∧
      stdNordenStructure4.metric.IsNonDegeneratePlane x (e 0) (stdNordenStructure4.J x (e 0)) ∧
      stdNordenStructure4.sectionalCurv x (e 0) (stdNordenStructure4.J x (e 0)) = 0 ∧
      stdNordenStructure4.IsHolomorphicPlane x
        (Submodule.span ℝ {e 0 + e 3, stdNordenStructure4.J x (e 0 + e 3)}) ∧
      ¬stdNordenStructure4.metric.IsNonDegeneratePlane x
        (e 0 + e 3) (stdNordenStructure4.J x (e 0 + e 3)) ∧
      stdNordenStructure4.IsTotallyRealPair x (e 0) (e 1) ∧
      stdNordenStructure4.metric.IsNonDegeneratePlane x (e 0) (e 1) ∧
      ¬stdNordenStructure4.IsTotallyRealPair x (e 0) (stdNordenStructure4.J x (e 0)) := by
  intro e
  let Jv (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x := stdNordenStructure4.J x v
  have hJ (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
      stdNordenStructure4.J x v =
        (stdAlmostComplex4 (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x v) :
          EuclideanSpace ℝ (Fin 4)) :=
    stdNordenStructure4_J_apply x v
  have hm (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
      stdNordenStructure4.metric x u v =
        stdNordenBilin4
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x u)
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x v) :=
    stdNordenStructure4_metric_apply x u v
  have hc (i : Fin 4) :
      tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x (e i) =
        EuclideanSpace.basisFun (Fin 4) ℝ i := rfl
  have hne : ∀ {v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x},
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x v) 0 ≠ 0 → v ≠ 0 :=
    fun hv0 h0 ↦ hv0 (by rw [h0, map_zero]; rfl)
  have hnd0 : stdNordenStructure4.metric.IsNonDegeneratePlane x (e 0)
      (stdNordenStructure4.J x (e 0)) := by
    rw [stdNordenStructure4.isNonDegeneratePlane_self_J_iff, hm, hm, hJ,
      show tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x
        (stdAlmostComplex4 (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x (e 0)) :
          EuclideanSpace ℝ (Fin 4)) =
        stdAlmostComplex4 (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x (e 0)) from rfl,
      hc 0, stdAlmostComplex4_apply, stdNordenBilin4_apply, stdNordenBilin4_apply]
    simp
  have hdeg03 : ¬stdNordenStructure4.metric.IsNonDegeneratePlane x (e 0 + e 3)
      (stdNordenStructure4.J x (e 0 + e 3)) := by
    rw [stdNordenStructure4.isNonDegeneratePlane_self_J_iff, not_not, hm, hm, hJ,
      show tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x
        (stdAlmostComplex4 (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x (e 0 + e 3)) :
          EuclideanSpace ℝ (Fin 4)) =
        stdAlmostComplex4 (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x (e 0 + e 3)) from
        rfl,
      map_add, hc 0, hc 3, stdAlmostComplex4_apply, stdNordenBilin4_apply, stdNordenBilin4_apply]
    simp
  have htr01 : stdNordenStructure4.IsTotallyRealPair x (e 0) (e 1) := by
    rw [isTotallyRealPair_iff, hm, hm, hm, hJ, hJ,
      show tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x
        (stdAlmostComplex4 (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x (e 0)) :
          EuclideanSpace ℝ (Fin 4)) =
        stdAlmostComplex4 (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x (e 0)) from rfl,
      show tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x
        (stdAlmostComplex4 (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x (e 1)) :
          EuclideanSpace ℝ (Fin 4)) =
        stdAlmostComplex4 (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x (e 1)) from rfl,
      hc 0, hc 1, stdAlmostComplex4_apply, stdAlmostComplex4_apply,
      stdNordenBilin4_apply, stdNordenBilin4_apply, stdNordenBilin4_apply]
    simp
  have hnd01 : stdNordenStructure4.metric.IsNonDegeneratePlane x (e 0) (e 1) := by
    rw [ContMDiffNondegenerateMetric.isNonDegeneratePlane_iff,
      ContMDiffNondegenerateMetric.planeDisc_def, hm, hm, hm, hc 0, hc 1,
      stdNordenBilin4_apply, stdNordenBilin4_apply, stdNordenBilin4_apply]
    simp
  have hntr0 : ¬stdNordenStructure4.IsTotallyRealPair x (e 0) (stdNordenStructure4.J x (e 0)) := by
    intro h; rw [isTotallyRealPair_iff, hm, hm, hm] at h
    have h02 := h.2.1
    rw [hJ, hJ,
      show tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x
        (stdAlmostComplex4 (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x
          (stdAlmostComplex4 (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x (e 0)) :
            EuclideanSpace ℝ (Fin 4))) : EuclideanSpace ℝ (Fin 4)) =
        stdAlmostComplex4 (stdAlmostComplex4
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x (e 0))) from rfl,
      hc 0, stdAlmostComplex4_apply, stdAlmostComplex4_apply, stdNordenBilin4_apply] at h02
    simp at h02
  have he0_0 : (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x (e 0)) 0 = 1 := by
    rw [hc 0]; simp
  have he03_0 : (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x (e 0 + e 3)) 0 = 1 := by
    rw [map_add, hc 0, hc 3]; simp
  refine ⟨stdNordenStructure4.isHolomorphicPlane_span_self_J x (hne (by rw [he0_0]; norm_num)),
    hnd0,
    (hasPointwiseConstHolomorphicSectionalCurv_iff _ _ _).1
      (stdNordenStructure4_hasPointwiseConstHolomorphicSectionalCurv_zero x) (e 0) hnd0,
    stdNordenStructure4.isHolomorphicPlane_span_self_J x (hne (by rw [he03_0]; norm_num)),
    hdeg03, htr01, hnd01, hntr0⟩

end W0AndModel

end Manifold.NordenStructure


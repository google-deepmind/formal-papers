module

public import PaperLib.Geometry.PseudoRiemannian.Soliton
public import PaperLib.Geometry.RobertsonWalker.Spacetime
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Bounds
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Family
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.OperatorTrace
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.RicciBounds
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Trace
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Derivation

/-!
# O'Neill Ricci Tensor and Scalar Curvature of Generalized Robertson–Walker Spacetimes

Building on `PaperLib.Geometry.RobertsonWalker.Spacetime` and
`PaperLib.Geometry.PseudoRiemannian.Curvature`, this module establishes the O'Neill vertical
Levi-Civita connection, vertical and mixed curvature tensor blocks, horizontal/mixed/vertical/full
Ricci tensor decomposition, scalar curvature, and unit-timelike divergence on generalized
Robertson–Walker (GRW) warped-product spacetimes $U \times_f F$ equipped with
$\bar{g} = -\pi_U^*(dt^2) + (f \circ \pi_U)^2 \pi_F^*(g_F)$, together with static-product
($f = 1$) corollaries, bridges to installed `RiemannianBundle` instances on the spatial fiber $F$,
and the flat-sliced exponential de Sitter Einstein specialization on
$\mathbb{R} \times \mathbb{R}^m$ (including $4$-dimensional flat-sliced de Sitter spacetime
$m = 3$, $c = 1$).

## Main declarations

- `TauCeti.Manifold.leviCivitaConnection_toNondegenerateMetric_apply_eq_of_inner_eq`,
  `TauCeti.Manifold.curvatureTensor_toNondegenerateMetric_eq_of_inner_eq`,
  `TauCeti.Manifold.ricciTensor_toNondegenerateMetric_eq_of_inner_eq`,
  `TauCeti.Manifold.scalarCurvature_toNondegenerateMetric_eq_of_inner_eq`,
  `TauCeti.Manifold.scalarCurvature_toNondegenerateMetric`.
- `TauCeti.Manifold.leviCivitaConnection_grwWarpedMetric_prodVectorField`,
  `TauCeti.Manifold.leviCivitaConnection_grwWarpedMetric_vertical`,
  `TauCeti.Manifold.curvatureTensor_grwWarpedMetric_vertical`.
- `TauCeti.Manifold.ricciTensor_grwWarpedMetric_horizontal`,
  `TauCeti.Manifold.ricciTensor_grwWarpedMetric_horizontal_eq_negTimeMetric`,
  `TauCeti.Manifold.ricciTensor_grwWarpedMetric_horizontal_vertical`,
  `TauCeti.Manifold.ricciTensor_grwWarpedMetric_vertical_horizontal`,
  `TauCeti.Manifold.ricciTensor_grwWarpedMetric_vertical`,
  `TauCeti.Manifold.ricciTensor_grwWarpedMetric`,
  `TauCeti.Manifold.scalarCurvature_grwWarpedMetric`,
  `TauCeti.Manifold.divVec_grwUnitTimeField`,
  `TauCeti.Manifold.ricciTensor_grwWarpedMetric_const_one`,
  `TauCeti.Manifold.scalarCurvature_grwWarpedMetric_const_one`,
  `TauCeti.Manifold.divVec_grwUnitTimeField_const_one`.
- `TauCeti.Manifold.contMDiff_exp_warping`, `TauCeti.Manifold.flatDeSitterMetric`,
  `TauCeti.Manifold.ricciTensor_grwWarpedMetric_exp_euclidean`,
  `TauCeti.Manifold.scalarCurvature_grwWarpedMetric_exp_euclidean`,
  `TauCeti.Manifold.divVec_grwUnitTimeField_exp_euclidean`,
  `TauCeti.Manifold.ricciTensor_flatDeSitterMetric`,
  `TauCeti.Manifold.scalarCurvature_flatDeSitterMetric`,
  `TauCeti.Manifold.divVec_grwUnitTimeField_flatDeSitterMetric`,
  `TauCeti.Manifold.ricciTensor_flatDeSitterMetric_three_one`,
  `TauCeti.Manifold.scalarCurvature_flatDeSitterMetric_three_one`,
  `TauCeti.Manifold.divVec_grwUnitTimeField_flatDeSitterMetric_three_one`.

## References

* Krishnendu De, Young Jin Suh, Uday Chand De, *Characterizations of Perfect fluid spacetimes
  obeying $f(\mathcal{R})$-gravity equipped with different gradient solitons*, arXiv:2202.03254
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function LinearMap Manifold Module Set
  TopologicalSpace VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold Topology

namespace TauCeti.Manifold

/-! ### 1. Bridges Between `toNondegenerateMetric` and Installed `RiemannianBundle`s -/

section FiberRiemannianBridge

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold JF ∞ F]

/-- When an installed `RiemannianBundle` on `TangentSpace JF` agrees pointwise with a smooth
Riemannian metric `gF`, `gF.toNondegenerateMetric.leviCivitaConnection` agrees on differentiable
vector fields with `CovariantDerivative.leviCivitaConnection JF F`. -/
theorem leviCivitaConnection_toNondegenerateMetric_apply_eq_of_inner_eq
    [RiemannianBundle (fun y : F ↦ TangentSpace JF y)]
    [IsContMDiffRiemannianBundle JF ∞ EF (fun y : F ↦ TangentSpace JF y)]
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (hgF : ∀ (y : F) (u v : TangentSpace JF y), gF.inner y u v = inner ℝ u v)
    {Y : Π y : F, TangentSpace JF y} {y : F} (hY : MDiffAt (T% Y) y) (v : TangentSpace JF y) :
    gF.toNondegenerateMetric.leviCivitaConnection Y y v =
      CovariantDerivative.leviCivitaConnection JF F Y y v :=
  gF.toNondegenerateMetric.leviCivitaConnection_apply_eq_of_apply_eq_inner
    (fun z a b ↦ (gF.toNondegenerateMetric_apply z a b).trans (hgF z a b)) hY v

section HausdorffFiberBridge

variable [T2Space F]

/-- When an installed smooth `RiemannianBundle` on `F` agrees pointwise with `gF`, the curvature
tensor of `gF.toNondegenerateMetric.leviCivitaConnection` equals that of
`CovariantDerivative.leviCivitaConnection JF F`. -/
theorem curvatureTensor_toNondegenerateMetric_eq_of_inner_eq
    [RiemannianBundle (fun y : F ↦ TangentSpace JF y)]
    [IsContMDiffRiemannianBundle JF ∞ EF (fun y : F ↦ TangentSpace JF y)]
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (hgF : ∀ (y : F) (u v : TangentSpace JF y), gF.inner y u v = inner ℝ u v) (y : F) :
    gF.toNondegenerateMetric.leviCivitaConnection.curvatureTensor y =
      (CovariantDerivative.leviCivitaConnection JF F).curvatureTensor y := by
  ext u v w
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq JF EF ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq JF EF ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq JF EF ∞ w
  rw [curvatureTensor_apply _ y hX hY hZ, curvatureTensor_apply _ y hX hY hZ,
    curvatureOperator_apply, curvatureOperator_apply]
  have heq {W : Π z : F, TangentSpace JF z} (hW : CMDiff ∞ (T% W)) {z : F}
      (u' : TangentSpace JF z) :=
    leviCivitaConnection_toNondegenerateMetric_apply_eq_of_inner_eq gF hgF
      (hW.mdifferentiableAt (by simp)) u'
  have hYZ : (fun z ↦ gF.toNondegenerateMetric.leviCivitaConnection Z z (Y z)) =
      fun z ↦ CovariantDerivative.leviCivitaConnection JF F Z z (Y z) := funext fun z ↦ heq hZ (Y z)
  have hXZ : (fun z ↦ gF.toNondegenerateMetric.leviCivitaConnection Z z (X z)) =
      fun z ↦ CovariantDerivative.leviCivitaConnection JF F Z z (X z) := funext fun z ↦ heq hZ (X z)
  rw [hYZ, hXZ, heq ((CovariantDerivative.leviCivitaConnection JF F).contMDiff_apply hY hZ),
    heq ((CovariantDerivative.leviCivitaConnection JF F).contMDiff_apply hX hZ), heq hZ]

/-- When an installed smooth `RiemannianBundle` on `F` agrees pointwise with `gF`, the Ricci
tensor of `gF.toNondegenerateMetric.leviCivitaConnection` equals that of
`CovariantDerivative.leviCivitaConnection JF F`. -/
theorem ricciTensor_toNondegenerateMetric_eq_of_inner_eq
    [RiemannianBundle (fun y : F ↦ TangentSpace JF y)]
    [IsContMDiffRiemannianBundle JF ∞ EF (fun y : F ↦ TangentSpace JF y)]
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (hgF : ∀ (y : F) (u v : TangentSpace JF y), gF.inner y u v = inner ℝ u v) (y : F) :
    gF.toNondegenerateMetric.leviCivitaConnection.ricciTensor y =
      (CovariantDerivative.leviCivitaConnection JF F).ricciTensor y := by
  ext u v
  simp only [ricciTensor_apply, curvatureTensor_toNondegenerateMetric_eq_of_inner_eq gF hgF y]

/-- When an installed smooth `RiemannianBundle` on `F` agrees pointwise with `gF`, the
`ContMDiffNondegenerateMetric.scalarCurvature` of `gF.toNondegenerateMetric` equals
`(CovariantDerivative.leviCivitaConnection JF F).scalarCurvature`. -/
theorem scalarCurvature_toNondegenerateMetric_eq_of_inner_eq
    [RiemannianBundle (fun y : F ↦ TangentSpace JF y)]
    [IsContMDiffRiemannianBundle JF ∞ EF (fun y : F ↦ TangentSpace JF y)]
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (hgF : ∀ (y : F) (u v : TangentSpace JF y), gF.inner y u v = inner ℝ u v) (y : F) :
    gF.toNondegenerateMetric.scalarCurvature gF.toNondegenerateMetric.leviCivitaConnection y =
      (CovariantDerivative.leviCivitaConnection JF F).scalarCurvature y := by
  let c := stdOrthonormalBasis ℝ (TangentSpace JF y)
  have hc : ∀ i j, gF.toNondegenerateMetric y (c.toBasis i) (c.toBasis j) =
      if i = j then (1 : ℝ) else 0 := fun i j ↦ by
    rw [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply, hgF]; exact c.inner_eq_ite i j
  rw [gF.toNondegenerateMetric.scalarCurvature_eq_sum_pseudoOrthonormal _ y c.toBasis
      (fun _ ↦ 1) (fun _ ↦ one_pow 2) hc,
    (CovariantDerivative.leviCivitaConnection JF F).scalarCurvature_eq_sum y c]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [one_mul, OrthonormalBasis.coe_toBasis,
    ricciTensor_toNondegenerateMetric_eq_of_inner_eq gF hgF y]

/-- For any smooth Riemannian metric `gF` on `F`, its nondegenerate-metric scalar curvature
coincides with `Bundle.ContMDiffRiemannianMetric.scalarCurvature`. -/
theorem scalarCurvature_toNondegenerateMetric
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y)) (y : F) :
    gF.toNondegenerateMetric.scalarCurvature gF.toNondegenerateMetric.leviCivitaConnection y =
      gF.scalarCurvature y := by
  let _ : RiemannianBundle (fun z : F ↦ TangentSpace JF z) := ⟨gF.toRiemannianMetric⟩
  rw [Bundle.ContMDiffRiemannianMetric.scalarCurvature_def]
  exact scalarCurvature_toNondegenerateMetric_eq_of_inner_eq gF (fun _ _ _ ↦ rfl) y

end HausdorffFiberBridge
end FiberRiemannianBridge

/-! ### 2. O'Neill Product/Vertical Connection and Pseudo-Orthonormal Basis on GRW Spacetimes -/

section GRWBasisHelpers

private def grwSign (κ : Type*) : Unit ⊕ κ → ℝ := Sum.elim (fun _ ↦ -1) (fun _ ↦ 1)

private lemma grwSign_sq (κ : Type*) (a : Unit ⊕ κ) : grwSign κ a ^ 2 = 1 := by
  rcases a with ⟨⟩ | i <;> norm_num [grwSign]

section TopologicalBasis

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]

private def openRealScalarLinearEquiv (U : Opens ℝ) (t : U) : TangentSpace 𝓘(ℝ, ℝ) t ≃ₗ[ℝ] ℝ where
  toFun u := NormedSpace.fromTangentSpace t.val (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) t u)
  map_add' u v := by rw [map_add, map_add]
  map_smul' r u := by rw [map_smul, map_smul]; rfl
  invFun r := r • openRealUnitField U t
  left_inv u := (eq_smul_openRealUnitField U t u).symm
  right_inv r := by
    dsimp only; rw [map_smul, map_smul, fromTangentSpace_openRealUnitField, smul_eq_mul, mul_one]

private def grwPseudoOrthonormalBasis (U : Opens ℝ) (f : U → ℝ) (hf_pos : ∀ t : U, 0 < f t)
    (p : U × F) {κ : Type*}
    (bF : Module.Basis κ ℝ (TangentSpace JF p.2)) :
    Module.Basis (Unit ⊕ κ) ℝ (TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :=
  let bU := (Module.Basis.singleton Unit ℝ).map (openRealScalarLinearEquiv U p.1).symm
  let bF' := bF.map (LinearEquiv.smulOfNeZero ℝ (TangentSpace JF p.2) (f p.1)⁻¹
    (inv_ne_zero (hf_pos p.1).ne'))
  (bU.prod bF').map (tangentSpaceProdEquiv p).symm.toLinearEquiv

private lemma grwPseudoOrthonormalBasis_inl (U : Opens ℝ) (f : U → ℝ) (hf_pos : ∀ t : U, 0 < f t)
    (p : U × F) {κ : Type*}
    (bF : Module.Basis κ ℝ (TangentSpace JF p.2)) :
    grwPseudoOrthonormalBasis U f hf_pos p bF (Sum.inl ()) = grwUnitTimeField (JF := JF) U F p := by
  apply (tangentSpaceProdEquiv p).injective
  rw [grwPseudoOrthonormalBasis, Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
    ContinuousLinearEquiv.apply_symm_apply, Module.Basis.prod_apply, Sum.elim_inl,
    Function.comp_apply, LinearMap.inl_apply, Module.Basis.map_apply, Module.Basis.singleton_apply,
    tangentSpaceProdEquiv_grwUnitTimeField]
  have h1 : (openRealScalarLinearEquiv U p.1).symm 1 = openRealUnitField U p.1 := by
    apply (openRealScalarLinearEquiv U p.1).injective
    rw [LinearEquiv.apply_symm_apply]; exact (fromTangentSpace_openRealUnitField U p.1).symm
  rw [h1]

private lemma grwPseudoOrthonormalBasis_inr (U : Opens ℝ) (f : U → ℝ) (hf_pos : ∀ t : U, 0 < f t)
    (p : U × F) {κ : Type*}
    (bF : Module.Basis κ ℝ (TangentSpace JF p.2)) (i : κ) :
    grwPseudoOrthonormalBasis U f hf_pos p bF (Sum.inr i) =
      (tangentSpaceProdEquiv p).symm (0, (f p.1)⁻¹ • bF i) := by
  apply (tangentSpaceProdEquiv p).injective
  rw [grwPseudoOrthonormalBasis, Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
    Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply,
    Module.Basis.map_apply, LinearEquiv.smulOfNeZero_apply]

private lemma symm_horizontal_eq_smul_grwUnitTimeField (U : Opens ℝ) (p : U × F)
    (u₁ : TangentSpace 𝓘(ℝ, ℝ) p.1) :
    (tangentSpaceProdEquiv p).symm (u₁, 0) =
      NormedSpace.fromTangentSpace p.1.val
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 u₁) • grwUnitTimeField (JF := JF) U F p := by
  apply (tangentSpaceProdEquiv p).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, map_smul, tangentSpaceProdEquiv_grwUnitTimeField,
    Prod.smul_mk, smul_zero, ← eq_smul_openRealUnitField U p.1 u₁]

section SmoothBasisPairing

variable [IsManifold JF ∞ F]

private lemma grwWarpedMetric_grwPseudoOrthonormalBasis (U : Opens ℝ)
    (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (p : U × F) {κ : Type*} [DecidableEq κ]
    (bF : Module.Basis κ ℝ (TangentSpace JF p.2))
    (hbF : ∀ i j, gF.inner p.2 (bF i) (bF j) = if i = j then 1 else 0) (a b : Unit ⊕ κ) :
    grwWarpedMetric U f hf hf_pos gF p
        (grwPseudoOrthonormalBasis U f hf_pos p bF a)
        (grwPseudoOrthonormalBasis U f hf_pos p bF b) =
      if a = b then grwSign κ a else 0 := by
  have hf₀ : f p.1 ≠ 0 := (hf_pos p.1).ne'
  rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j
  · rw [grwPseudoOrthonormalBasis_inl, grwWarpedMetric_grwUnitTimeField_self]; simp [grwSign]
  · rw [grwPseudoOrthonormalBasis_inl, grwPseudoOrthonormalBasis_inr, grwWarpedMetric_apply,
      tangentSpaceProdEquiv_grwUnitTimeField, ContinuousLinearEquiv.apply_symm_apply]
    simp [map_zero]
  · rw [grwPseudoOrthonormalBasis_inr, grwPseudoOrthonormalBasis_inl, grwWarpedMetric_apply,
      tangentSpaceProdEquiv_grwUnitTimeField, ContinuousLinearEquiv.apply_symm_apply]
    simp [map_zero]
  · rw [grwPseudoOrthonormalBasis_inr, grwPseudoOrthonormalBasis_inr, grwWarpedMetric_apply,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    simp only [map_zero, mul_zero, neg_zero, zero_add, map_smul, smul_apply, smul_eq_mul,
      hbF i j, Sum.inr.injEq, grwSign, Sum.elim_inr]
    split_ifs with hij; · field_simp [hf₀]
    · ring

private lemma sum_inner_mul_inner_of_orthonormal_basis {κ : Type*} [Fintype κ] [DecidableEq κ]
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y)) (y : F)
    (bF : Module.Basis κ ℝ (TangentSpace JF y))
    (hbF : ∀ i j, gF.inner y (bF i) (bF j) = if i = j then 1 else 0)
    (u₂ v₂ : TangentSpace JF y) :
    ∑ i, gF.inner y (bF i) v₂ * gF.inner y u₂ (bF i) = gF.inner y u₂ v₂ := by
  have hrepr (i : κ) : gF.inner y u₂ (bF i) = bF.repr u₂ i := by
    conv_lhs => rw [← bF.sum_repr u₂]
    rw [map_sum, sum_apply]
    simp only [map_smul, smul_apply, smul_eq_mul, hbF, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  conv_rhs => rw [← bF.sum_repr u₂]
  rw [map_sum, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hrepr i, map_smul, smul_apply, smul_eq_mul, mul_comm]

end SmoothBasisPairing
end TopologicalBasis
end GRWBasisHelpers

section GRWConnectionAndDiv

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold JF ∞ F]

private lemma exists_orthonormal_basis_gF
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y)) (y : F) :
    ∃ bF : Module.Basis (Fin (Module.finrank ℝ EF)) ℝ (TangentSpace JF y),
      ∀ i j, gF.inner y (bF i) (bF j) = if i = j then 1 else 0 := by
  let _ : RiemannianBundle (fun z : F ↦ TangentSpace JF z) := ⟨gF.toRiemannianMetric⟩
  let c := (stdOrthonormalBasis ℝ (TangentSpace JF y)).reindex (finCongr rfl)
  refine ⟨c.toBasis, fun i j ↦ ?_⟩
  change inner ℝ (c i) (c j) = if i = j then 1 else 0; exact c.inner_eq_ite i j

section WarpedConnection

variable (U : Opens ℝ) (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
  (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))

/-- **O'Neill Levi-Civita connection on product vector fields of `grwWarpedMetric`**: for a
product vector field `(Y₁, Y₂)` differentiable at `p = (t, y)` and a tangent vector `v` at `p`,
$\bar{\nabla}_v (Y_1, Y_2) = \bigl(\nabla^{-dt^2}_{v_1} Y_1 + f(t) f'(t) g_F(v_2, Y_2)\,\partial_t,
\nabla^F_{v_2} Y_2 + (df_t(v_1)/f(t)) Y_2 + (df_t(Y_1)/f(t)) v_2\bigr)$. -/
theorem leviCivitaConnection_grwWarpedMetric_prodVectorField
    {Y₁ : Π t : U, TangentSpace 𝓘(ℝ, ℝ) t} {Y₂ : Π y : F, TangentSpace JF y} {p : U × F}
    (hY₁ : MDiffAt (T% Y₁) p.1) (hY₂ : MDiffAt (T% Y₂) p.2)
    (v : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    tangentSpaceProdEquiv p
        ((grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection (prodVectorField Y₁ Y₂) p v) =
      ((negTimeMetric U).leviCivitaConnection Y₁ p.1 (tangentSpaceProdEquiv p v).1 +
          (f p.1 * timeDeriv U f p.1 *
            gF.inner p.2 (tangentSpaceProdEquiv p v).2 (Y₂ p.2)) • openRealUnitField U p.1,
        gF.toNondegenerateMetric.leviCivitaConnection Y₂ p.2 (tangentSpaceProdEquiv p v).2 +
          (mvfderiv 𝓘(ℝ, ℝ) f p.1 (tangentSpaceProdEquiv p v).1 / f p.1) • Y₂ p.2 +
          (mvfderiv 𝓘(ℝ, ℝ) f p.1 (Y₁ p.1) / f p.1) • (tangentSpaceProdEquiv p v).2) := by
  let e := tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p
  have hf₀ : ∀ t : U, f t ≠ 0 := fun t ↦ (hf_pos t).ne'
  have hX₁ := mdifferentiableAt_extend 𝓘(ℝ, ℝ) ℝ (V := TangentSpace 𝓘(ℝ, ℝ)) (e v).1
  have hX₂ := mdifferentiableAt_extend JF EF (V := TangentSpace JF) (e v).2
  have hXp : prodVectorField (extend ℝ (e v).1 : Π t : U, TangentSpace 𝓘(ℝ, ℝ) t)
      (extend EF (e v).2 : Π y : F, TangentSpace JF y) p = v := by
    apply e.injective
    rw [tangentSpaceProdEquiv_prodVectorField, extend_apply_self, extend_apply_self]
  apply e.symm.injective
  apply (grwWarpedMetric U f hf hf_pos gF).injective_apply_mdifferentiableAt_vectorField p
  ext Z hZ
  have hZ₁ := mdifferentiableAt_extend 𝓘(ℝ, ℝ) ℝ (V := TangentSpace 𝓘(ℝ, ℝ)) (e (Z p)).1
  have hZ₂ := mdifferentiableAt_extend JF EF (V := TangentSpace JF) (e (Z p)).2
  have hZp : prodVectorField (extend ℝ (e (Z p)).1 : Π t : U, TangentSpace 𝓘(ℝ, ℝ) t)
      (extend EF (e (Z p)).2 : Π y : F, TangentSpace JF y) p = Z p := by
    apply e.injective
    rw [tangentSpaceProdEquiv_prodVectorField, extend_apply_self, extend_apply_self]
  have hkoszul := (grwWarpedMetric U f hf hf_pos gF).two_apply_leviCivitaConnection_eq_koszul
    (mdifferentiableAt_prodVectorField hX₁ hX₂) (mdifferentiableAt_prodVectorField hY₁ hY₂)
    (mdifferentiableAt_prodVectorField hZ₁ hZ₂)
  rw [grwWarpedMetric_def,
    koszul_warpedNondegenerateMetric_prodVectorField (negTimeMetric U) hf hf₀
      gF.toNondegenerateMetric hX₁ hY₁ hZ₁ hX₂ hY₂ hZ₂,
    ← (negTimeMetric U).two_apply_leviCivitaConnection_eq_koszul hX₁ hY₁ hZ₁,
    ← gF.toNondegenerateMetric.two_apply_leviCivitaConnection_eq_koszul hX₂ hY₂ hZ₂,
    hXp, hZp, extend_apply_self, extend_apply_self, extend_apply_self, extend_apply_self]
      at hkoszul
  rw [e.symm_apply_apply]
  change grwWarpedMetric U f hf hf_pos gF p
      ((grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection (prodVectorField Y₁ Y₂) p v) (Z p) =
    grwWarpedMetric U f hf hf_pos gF p (e.symm _) (Z p)
  rw [grwWarpedMetric_def, warpedNondegenerateMetric_apply, warpedNondegenerateMetric_apply,
    e.apply_symm_apply]
  have hunit_pair : negTimeMetric U p.1 (openRealUnitField U p.1) (e (Z p)).1 =
      -NormedSpace.fromTangentSpace p.1.val
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (e (Z p)).1) := by
    rw [negTimeMetric_apply, fromTangentSpace_openRealUnitField, one_mul]
  have hdiv (a b : ℝ) : f p.1 ^ 2 * (a / f p.1 * b) = f p.1 * a * b := by
    have h0 := hf₀ p.1; field_simp [h0]
  rw [warpedNondegenerateMetric_apply] at hkoszul
  change 2 * (negTimeMetric U p.1 _ (e (Z p)).1 +
      f p.1 ^ 2 * gF.toNondegenerateMetric p.2 _ (e (Z p)).2) = _ at hkoszul
  change negTimeMetric U p.1 _ (e (Z p)).1 + _ =
    negTimeMetric U p.1 _ (e (Z p)).1 + f p.1 ^ 2 * gF.toNondegenerateMetric p.2 _ (e (Z p)).2
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hunit_pair,
    Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply] at hkoszul ⊢
  rw [mvfderiv_openReal_eq_mul_timeDeriv (e (Z p)).1, gF.symm p.2 (e (Z p)).2 (e v).2] at hkoszul
  simp only [mul_add, hdiv]; linarith

/-- **O'Neill vertical Levi-Civita connection of `grwWarpedMetric`**: for vertical vector fields
`(0, X)` and `(0, Y)` on `U × F` with `Y` differentiable at `p.2`,
$\bar{\nabla}_{(0, X)} (0, Y)(t, y) =
\bigl((f(t) f'(t) g_F(X(y), Y(y)))\,\partial_t,\ \nabla^F_{X(y)} Y(y)\bigr)$. -/
theorem leviCivitaConnection_grwWarpedMetric_vertical
    (X : Π y : F, TangentSpace JF y) {Y : Π y : F, TangentSpace JF y} {p : U × F}
    (hY : MDiffAt (T% Y) p.2) :
    tangentSpaceProdEquiv p
        ((grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection
          (prodVectorField 0 Y) p (prodVectorField 0 X p)) =
      ((f p.1 * timeDeriv U f p.1 * gF.inner p.2 (X p.2) (Y p.2)) • openRealUnitField U p.1,
        gF.toNondegenerateMetric.leviCivitaConnection Y p.2 (X p.2)) := by
  have h0₁ : MDiffAt (T% (0 : Π t : U, TangentSpace 𝓘(ℝ, ℝ) t)) p.1 :=
    (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))).mdifferentiableAt one_ne_zero
  rw [leviCivitaConnection_grwWarpedMetric_prodVectorField U f hf hf_pos gF h0₁ hY]
  simp only [tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply, map_zero, zero_div, zero_smul,
    add_zero, (negTimeMetric U).leviCivitaConnection.isCovariantDerivativeOnUniv.zero, zero_add]

/-- **Divergence of the unit horizontal timelike field $\partial_t$ on $U \times_f F$**:
$\mathrm{div}_{\bar{\nabla}}(\partial_t)(t, y) = m\,f'(t)/f(t)$. -/
theorem divVec_grwUnitTimeField (p : U × F) :
    divVec (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection
        (grwUnitTimeField (JF := JF) U F) p =
      (Module.finrank ℝ EF : ℝ) * (timeDeriv U f p.1 / f p.1) := by
  let gw := grwWarpedMetric U f hf hf_pos gF
  obtain ⟨bF, hbF⟩ := exists_orthonormal_basis_gF gF p.2
  let B := grwPseudoOrthonormalBasis U f hf_pos p bF
  let ε := grwSign (Fin (Module.finrank ℝ EF))
  have hB := grwWarpedMetric_grwPseudoOrthonormalBasis U f hf hf_pos gF p bF hbF
  rw [divVec_eq_sum_pseudoOrthonormal gw.leviCivitaConnection gw (grwUnitTimeField (JF := JF) U F)
    p B ε (grwSign_sq _) hB, Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton]
  have h0 : gw.leviCivitaConnection (grwUnitTimeField (JF := JF) U F) p (B (Sum.inl ())) = 0 := by
    apply (tangentSpaceProdEquiv p).injective
    have hBinl : B (Sum.inl ()) = grwUnitTimeField (JF := JF) U F p :=
      grwPseudoOrthonormalBasis_inl U f hf_pos p bF
    rw [hBinl, leviCivitaConnection_grwUnitTimeField, tangentSpaceProdEquiv_grwUnitTimeField,
      smul_zero, map_zero]; rfl
  have hi (i : Fin (Module.finrank ℝ EF)) :
      gw.leviCivitaConnection (grwUnitTimeField (JF := JF) U F) p (B (Sum.inr i)) =
      (timeDeriv U f p.1 / f p.1) • B (Sum.inr i) := by
    apply (tangentSpaceProdEquiv p).injective
    have hBinr : B (Sum.inr i) = (tangentSpaceProdEquiv p).symm (0, (f p.1)⁻¹ • bF i) :=
      grwPseudoOrthonormalBasis_inr U f hf_pos p bF i
    rw [hBinr, leviCivitaConnection_grwUnitTimeField, map_smul,
      ContinuousLinearEquiv.apply_symm_apply]; ext <;> simp
  have hBi (i : Fin (Module.finrank ℝ EF)) : gw p (B (Sum.inr i)) (B (Sum.inr i)) = 1 := by
    simpa only [↓reduceIte, grwSign, Sum.elim_inr] using hB (Sum.inr i) (Sum.inr i)
  rw [h0, map_zero, zero_apply, mul_zero, zero_add]
  have hterm (i : Fin (Module.finrank ℝ EF)) :
      ε (Sum.inr i) * gw p (gw.leviCivitaConnection (grwUnitTimeField (JF := JF) U F) p
        (B (Sum.inr i))) (B (Sum.inr i)) = timeDeriv U f p.1 / f p.1 := by
    rw [hi i, map_smul, smul_apply, smul_eq_mul, hBi i]
    change 1 * (timeDeriv U f p.1 / f p.1 * 1) = _; ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end WarpedConnection

/-- On a static product $U \times_1 F$ (`f = fun _ ↦ 1`), the divergence of $\partial_t$ vanishes
identically. -/
@[simp, grind =]
theorem divVec_grwUnitTimeField_const_one (U : Opens ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (fun _ : U ↦ (1 : ℝ)))
    (hf_pos : ∀ t : U, 0 < (fun _ : U ↦ (1 : ℝ)) t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y)) (p : U × F) :
    divVec (grwWarpedMetric U (fun _ ↦ 1) hf hf_pos gF).leviCivitaConnection
        (grwUnitTimeField (JF := JF) U F) p = 0 := by
  rw [divVec_grwUnitTimeField, timeDeriv_def, mvfderiv_const]; simp

end GRWConnectionAndDiv

/-! ### 3. Curvature Blocks, Ricci Tensor, and Scalar Curvature of `grwWarpedMetric` -/

section GRWRicciAndScalar

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold JF ∞ F]

section WarpedCurvature

variable (U : Opens ℝ) (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
  (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))

private lemma leviCivitaConnection_grwWarpedMetric_vertical_add_time
    {X W : Π y : F, TangentSpace JF y} {b : F → ℝ} {p : U × F}
    (hW : CMDiff ∞ (T% W)) (hb : ContMDiff JF 𝓘(ℝ) ∞ b) :
    tangentSpaceProdEquiv p
        ((grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection
          (prodVectorField 0 W +
            (fun q : U × F ↦ f q.1 * timeDeriv U f q.1 * b q.2) •
              grwUnitTimeField (JF := JF) U F) p (prodVectorField 0 X p)) =
      ((f p.1 * timeDeriv U f p.1 *
          (gF.inner p.2 (X p.2) (W p.2) + mvfderiv JF b p.2 (X p.2))) • openRealUnitField U p.1,
        gF.toNondegenerateMetric.leviCivitaConnection W p.2 (X p.2) +
          (timeDeriv U f p.1 ^ 2 * b p.2) • X p.2) := by
  let c : U × F → ℝ := fun q ↦ f q.1 * timeDeriv U f q.1 * b q.2
  have hff' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (fun t : U ↦ f t * timeDeriv U f t) :=
    hf.mul (contMDiff_timeDeriv hf)
  have hc_smooth : ContMDiff (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ) ∞ c :=
    (hff'.comp contMDiff_fst).mul (hb.comp contMDiff_snd)
  have h0W : MDiffAt (T% (prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) W)) p :=
    (contMDiff_prodVectorField
      (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))) hW p).mdifferentiableAt (by simp)
  have hE₁ : MDiffAt (T% (grwUnitTimeField (JF := JF) U F)) p :=
    (contMDiff_grwUnitTimeField U p).mdifferentiableAt (by simp)
  have hc : MDiffAt c p := (hc_smooth p).mdifferentiableAt (by simp)
  have hdc : mvfderiv (𝓘(ℝ, ℝ).prod JF) c p (prodVectorField 0 X p) =
      f p.1 * timeDeriv U f p.1 * mvfderiv JF b p.2 (X p.2) := by
    have h1 : MDiffAt (fun q : U × F ↦ f q.1 * timeDeriv U f q.1) p :=
      ((hff' p.1).comp p contMDiffAt_fst).mdifferentiableAt (by simp)
    have h2 : MDiffAt (fun q : U × F ↦ b q.2) p :=
      ((hb p.2).comp p contMDiffAt_snd).mdifferentiableAt (by simp)
    change mvfderiv (𝓘(ℝ, ℝ).prod JF)
        ((fun q : U × F ↦ f q.1 * timeDeriv U f q.1) * fun q : U × F ↦ b q.2) p
        (prodVectorField 0 X p) = _
    rw [mvfderiv_mul h1 h2]; simp only [add_apply, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul]
    have hfst := TauCeti.mvfderiv_comp_fst_apply (I := 𝓘(ℝ, ℝ)) (J := JF)
      (fun t : U ↦ f t * timeDeriv U f t) p (prodVectorField 0 X p)
    have hsnd := TauCeti.mvfderiv_comp_snd_apply (I := 𝓘(ℝ, ℝ)) (J := JF) b p
      (prodVectorField 0 X p)
    simp only [Function.comp_def] at hfst hsnd; rw [hfst, hsnd]
    simp only [prodVectorField_fst, prodVectorField_snd, Pi.zero_apply, map_zero, mul_zero,
      add_zero]
  rw [(grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.isCovariantDerivativeOnUniv.add
      h0W (hc.smul_section hE₁),
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz
      hE₁ hc]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul, hdc]
  rw [leviCivitaConnection_grwWarpedMetric_vertical U f hf hf_pos gF X
      ((hW p.2).mdifferentiableAt (by simp)),
    leviCivitaConnection_grwUnitTimeField, tangentSpaceProdEquiv_grwUnitTimeField,
    tangentSpaceProdEquiv_prodVectorField]
  have hf₀ : f p.1 ≠ 0 := (hf_pos p.1).ne'
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_zero, zero_add, ← add_smul]; congr 1; ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero, smul_smul]
    congr 2; dsimp only [c]; field_simp [hf₀]

private lemma curvatureOperator_grwWarpedMetric_vertical {X Y Z : Π y : F, TangentSpace JF y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (p : U × F) :
    tangentSpaceProdEquiv p
        ((grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.curvatureOperator
          (prodVectorField 0 X) (prodVectorField 0 Y) (prodVectorField 0 Z) p) =
      (0, gF.toNondegenerateMetric.leviCivitaConnection.curvatureOperator X Y Z p.2 +
        timeDeriv U f p.1 ^ 2 •
          (gF.inner p.2 (Y p.2) (Z p.2) • X p.2 - gF.inner p.2 (X p.2) (Z p.2) • Y p.2)) := by
  let covF := gF.toNondegenerateMetric.leviCivitaConnection
  have : IsManifold 𝓘(ℝ, ℝ) (minSmoothness ℝ 2) U := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold JF (minSmoothness ℝ 2) F := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
  have hzero : CMDiff ∞ (T% (0 : Π t : U, TangentSpace 𝓘(ℝ, ℝ) t)) :=
    contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))
  have hYZ : CMDiff ∞ (T% (fun y ↦ covF Z y (Y y))) := covF.contMDiff_apply hY hZ
  have hXZ : CMDiff ∞ (T% (fun y ↦ covF Z y (X y))) := covF.contMDiff_apply hX hZ
  have hbYZ : ContMDiff JF 𝓘(ℝ) ∞ (fun y ↦ gF.inner y (Y y) (Z y)) := by
    simpa only [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply] using
      contMDiff_metric_apply gF.toNondegenerateMetric hY hZ
  have hbXZ : ContMDiff JF 𝓘(ℝ) ∞ (fun y ↦ gF.inner y (X y) (Z y)) := by
    simpa only [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply] using
      contMDiff_metric_apply gF.toNondegenerateMetric hX hZ
  have hvert (V : Π y : F, TangentSpace JF y) :
      (fun q : U × F ↦ (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection
        (prodVectorField 0 Z) q (prodVectorField 0 V q)) =
      prodVectorField 0 (fun y ↦ covF Z y (V y)) +
        (fun q : U × F ↦ f q.1 * timeDeriv U f q.1 * gF.inner q.2 (V q.2) (Z q.2)) •
          grwUnitTimeField (JF := JF) U F := by
    funext q; apply (tangentSpaceProdEquiv q).injective
    rw [leviCivitaConnection_grwWarpedMetric_vertical U f hf hf_pos gF V
        ((hZ q.2).mdifferentiableAt (by simp)),
      Pi.add_apply, Pi.smul_apply', map_add, map_smul,
      tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_grwUnitTimeField]
    ext <;> simp [covF, add_comm]
  have hdX := (hX p.2).mdifferentiableAt (by simp)
  have hdY := (hY p.2).mdifferentiableAt (by simp)
  have hdZ := (hZ p.2).mdifferentiableAt (by simp)
  have hLCF := gF.toNondegenerateMetric.isLeviCivitaConnection_leviCivitaConnection
  have hm₁ := hLCF.isMetricCompatible.mvfderiv_eq hdY hdZ (X p.2)
  have hm₂ := hLCF.isMetricCompatible.mvfderiv_eq hdX hdZ (Y p.2)
  have ht := (covF.torsion_eq_zero_iff.mp hLCF.torsion) hdX hdY
  simp only [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply] at hm₁ hm₂
  have hbr : mlieBracket (𝓘(ℝ, ℝ).prod JF) (prodVectorField 0 X) (prodVectorField 0 Y) p =
      prodVectorField 0 (mlieBracket JF X Y) p := by
    rw [mlieBracket_prodVectorField ((hzero p.1).mdifferentiableAt (by simp))
      ((hzero p.1).mdifferentiableAt (by simp)) hdX hdY, mlieBracket_self]
  rw [curvatureOperator_apply, hvert Y, hvert X, hbr]; simp only [map_sub]
  rw [leviCivitaConnection_grwWarpedMetric_vertical_add_time U f hf hf_pos gF hYZ hbYZ,
    leviCivitaConnection_grwWarpedMetric_vertical_add_time U f hf hf_pos gF hXZ hbXZ,
    leviCivitaConnection_grwWarpedMetric_vertical U f hf hf_pos gF (mlieBracket JF X Y) hdZ]
  apply Prod.ext
  · simp only [Prod.fst_sub, hm₁, hm₂, ← ht, map_sub, sub_apply]; dsimp only [covF]
    rw [← sub_smul, ← sub_smul]; convert zero_smul ℝ (openRealUnitField U p.1); ring
  · simp only [Prod.snd_sub, curvatureOperator_apply]; module

private lemma curvatureOperator_grwWarpedMetric_vertical_unitTime
    {W : Π y : F, TangentSpace JF y} (hW : CMDiff ∞ (T% W)) (p : U × F) :
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.curvatureOperator
        (prodVectorField 0 W) (grwUnitTimeField (JF := JF) U F)
        (grwUnitTimeField (JF := JF) U F) p =
      -(timeDeriv U (timeDeriv U f) p.1 / f p.1) • prodVectorField 0 W p := by
  let gw := grwWarpedMetric U f hf hf_pos gF
  let v := grwCanonicalField (JF := JF) U F f
  let Y := prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) W
  let μ : U × F → ℝ := timeDeriv U f ∘ Prod.fst
  have hY : CMDiff ∞ (T% Y) :=
    contMDiff_prodVectorField (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))) hW
  have hv : CMDiff ∞ (T% v) := contMDiff_grwCanonicalField U hf
  have hE₁ : CMDiff ∞ (T% (grwUnitTimeField (JF := JF) U F)) := contMDiff_grwUnitTimeField U
  have hμ : ContMDiff (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ) ∞ μ := (contMDiff_timeDeriv hf).comp contMDiff_fst
  have hconc (Z : Π q : U × F, TangentSpace (𝓘(ℝ, ℝ).prod JF) q) :
      (fun q ↦ gw.leviCivitaConnection v q (Z q)) = μ • Z :=
    funext fun q ↦ leviCivitaConnection_grwCanonicalField U f hf hf_pos gF q (Z q)
  have hdμY : mvfderiv (𝓘(ℝ, ℝ).prod JF) μ p (Y p) = 0 := by
    rw [TauCeti.mvfderiv_comp_fst_apply, prodVectorField_fst, Pi.zero_apply, map_zero]
  have hdμv : mvfderiv (𝓘(ℝ, ℝ).prod JF) μ p (v p) = f p.1 * timeDeriv U (timeDeriv U f) p.1 := by
    have hvp : v p = prodVectorField (fun t : U ↦ f t • openRealUnitField U t) 0 p :=
      congr_fun (grwCanonicalField_def U F f) p
    rw [TauCeti.mvfderiv_comp_fst_apply, hvp, prodVectorField_fst, map_smul, smul_eq_mul,
      ← timeDeriv_def]
  have htf : gw.leviCivitaConnection Y p (v p) + mlieBracket (𝓘(ℝ, ℝ).prod JF) Y v p =
      μ p • Y p := by
    have : IsManifold (𝓘(ℝ, ℝ).prod JF) 2 (U × F) := IsManifold.of_le (n := ∞) (by simp)
    have ht := (gw.leviCivitaConnection.torsion_eq_zero_iff.mp
      gw.isLeviCivitaConnection_leviCivitaConnection.torsion)
      ((hY p).mdifferentiableAt (by simp)) ((hv p).mdifferentiableAt (by simp))
    rw [show gw.leviCivitaConnection v p (Y p) = μ p • Y p from
      leviCivitaConnection_grwCanonicalField U f hf hf_pos gF p (Y p)] at ht
    exact ((sub_eq_iff_eq_add.mp ht).trans (add_comm _ _)).symm
  have hRv : gw.leviCivitaConnection.curvatureOperator Y v v p =
      -(f p.1 * timeDeriv U (timeDeriv U f) p.1) • Y p := by
    rw [curvatureOperator_apply, hconc v, hconc Y,
      show gw.leviCivitaConnection v p (mlieBracket (𝓘(ℝ, ℝ).prod JF) Y v p) =
        μ p • mlieBracket (𝓘(ℝ, ℝ).prod JF) Y v p from
        leviCivitaConnection_grwCanonicalField U f hf hf_pos gF p _,
      gw.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz
        ((hv p).mdifferentiableAt (by simp)) ((hμ p).mdifferentiableAt (by simp)),
      gw.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz
        ((hY p).mdifferentiableAt (by simp)) ((hμ p).mdifferentiableAt (by simp))]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hdμY, hdμv, zero_smul,
      add_zero]
    rw [show gw.leviCivitaConnection v p (Y p) = μ p • Y p from
      leviCivitaConnection_grwCanonicalField U f hf hf_pos gF p (Y p)]
    have hsub : μ p • gw.leviCivitaConnection Y p (v p) +
        μ p • mlieBracket (𝓘(ℝ, ℝ).prod JF) Y v p = μ p • (μ p • Y p) := by rw [← smul_add, htf]
    calc μ p • (μ p • Y p) - (μ p • gw.leviCivitaConnection Y p (v p) +
            (f p.1 * timeDeriv U (timeDeriv U f) p.1) • Y p) -
          μ p • mlieBracket (𝓘(ℝ, ℝ).prod JF) Y v p
        = μ p • (μ p • Y p) - (μ p • gw.leviCivitaConnection Y p (v p) +
            μ p • mlieBracket (𝓘(ℝ, ℝ).prod JF) Y v p) -
          (f p.1 * timeDeriv U (timeDeriv U f) p.1) • Y p := by abel
      _ = -(f p.1 * timeDeriv U (timeDeriv U f) p.1) • Y p := by
          rw [hsub, sub_self, zero_sub, neg_smul]
  have hv_smul :
      v = ((f ∘ (Prod.fst : U × F → U)) : U × F → ℝ) • grwUnitTimeField (JF := JF) U F := by
    funext q
    change grwCanonicalField (JF := JF) U F f q = f q.1 • grwUnitTimeField (JF := JF) U F q
    exact grwCanonicalField_eq_smul_grwUnitTimeField (JF := JF) U f q
  have hf_fst : ContMDiff (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ) ∞ (f ∘ (Prod.fst : U × F → U)) :=
    hf.comp contMDiff_fst
  rw [hv_smul, curvatureOperator_smul_second hf_fst hE₁ (hf_fst.smul_section hE₁),
    curvatureOperator_smul_section hf_fst hY hE₁ hE₁] at hRv
  simp only [Pi.smul_apply', Function.comp_apply, smul_smul] at hRv
  have hf₀ : f p.1 ≠ 0 := (hf_pos p.1).ne'
  have hmul := congr_arg ((f p.1 * f p.1)⁻¹ • ·) hRv
  rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero hf₀ hf₀), one_smul, smul_smul] at hmul
  rw [hmul]; congr 1; field_simp [hf₀]

end WarpedCurvature

section WarpedHausdorff

variable [T2Space F] (U : Opens ℝ) (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f)
  (hf_pos : ∀ t : U, 0 < f t)
  (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))

/-- **Vertical curvature tensor of `grwWarpedMetric`**: on three vertical tangent vectors at `p`,
the horizontal component vanishes and the vertical component equals
$R^F(u_2, v_2) w_2 + f'(t)^2 \bigl(g_F(v_2, w_2)\,u_2 - g_F(u_2, w_2)\,v_2\bigr)$. -/
theorem curvatureTensor_grwWarpedMetric_vertical (p : U × F) (u₂ v₂ w₂ : TangentSpace JF p.2) :
    tangentSpaceProdEquiv p
        ((grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.curvatureTensor p
          ((tangentSpaceProdEquiv p).symm (0, u₂)) ((tangentSpaceProdEquiv p).symm (0, v₂))
          ((tangentSpaceProdEquiv p).symm (0, w₂))) =
      (0, gF.toNondegenerateMetric.leviCivitaConnection.curvatureTensor p.2 u₂ v₂ w₂ +
        timeDeriv U f p.1 ^ 2 •
          (gF.inner p.2 v₂ w₂ • u₂ - gF.inner p.2 u₂ w₂ • v₂)) := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq JF EF ∞ u₂
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq JF EF ∞ v₂
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq JF EF ∞ w₂
  have hzero : CMDiff ∞ (T% (0 : Π t : U, TangentSpace 𝓘(ℝ, ℝ) t)) :=
    contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))
  have hp (W : Π y : F, TangentSpace JF y) : (tangentSpaceProdEquiv p).symm (0, W p.2) =
      prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) W p := by
    apply (tangentSpaceProdEquiv p).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, tangentSpaceProdEquiv_prodVectorField]; rfl
  rw [hp, hp, hp, curvatureTensor_apply _ p (contMDiff_prodVectorField hzero hX)
      (contMDiff_prodVectorField hzero hY) (contMDiff_prodVectorField hzero hZ),
    curvatureOperator_grwWarpedMetric_vertical U f hf hf_pos gF hX hY hZ p,
    curvatureTensor_apply _ p.2 hX hY hZ]

private lemma curvatureTensor_grwWarpedMetric_vertical_horizontal_horizontal
    (p : U × F) (w₂ : TangentSpace JF p.2) (u₁ v₁ : TangentSpace 𝓘(ℝ, ℝ) p.1) :
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.curvatureTensor p
        ((tangentSpaceProdEquiv p).symm (0, w₂)) ((tangentSpaceProdEquiv p).symm (u₁, 0))
        ((tangentSpaceProdEquiv p).symm (v₁, 0)) =
      -(NormedSpace.fromTangentSpace p.1.val (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 u₁) *
          NormedSpace.fromTangentSpace p.1.val (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 v₁) *
          (timeDeriv U (timeDeriv U f) p.1 / f p.1)) •
        (tangentSpaceProdEquiv p).symm (0, w₂) := by
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq JF EF ∞ w₂
  have hzero : CMDiff ∞ (T% (0 : Π t : U, TangentSpace 𝓘(ℝ, ℝ) t)) :=
    contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))
  have hpW : (tangentSpaceProdEquiv p).symm (0, W p.2) =
      prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) W p := by
    apply (tangentSpaceProdEquiv p).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, tangentSpaceProdEquiv_prodVectorField]; rfl
  rw [symm_horizontal_eq_smul_grwUnitTimeField U p u₁,
    symm_horizontal_eq_smul_grwUnitTimeField U p v₁]; simp only [map_smul, LinearMap.smul_apply]
  rw [hpW, curvatureTensor_apply _ p (contMDiff_prodVectorField hzero hW)
      (contMDiff_grwUnitTimeField U) (contMDiff_grwUnitTimeField U),
    curvatureOperator_grwWarpedMetric_vertical_unitTime U f hf hf_pos gF hW p, smul_smul, smul_smul]
  congr 1; ring

private lemma curvatureTensor_grwWarpedMetric_horizontal_first_two
    (p : U × F) (w₁ u₁ : TangentSpace 𝓘(ℝ, ℝ) p.1) (z : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.curvatureTensor p
        ((tangentSpaceProdEquiv p).symm (w₁, 0))
        ((tangentSpaceProdEquiv p).symm (u₁, 0)) z = 0 := by
  rw [symm_horizontal_eq_smul_grwUnitTimeField U p w₁,
    symm_horizontal_eq_smul_grwUnitTimeField U p u₁]; simp only [map_smul, LinearMap.smul_apply]
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq (𝓘(ℝ, ℝ).prod JF) (ℝ × EF) ∞ z
  rw [curvatureTensor_apply _ p (contMDiff_grwUnitTimeField U) (contMDiff_grwUnitTimeField U) hZ,
    curvatureOperator_self, Pi.zero_apply, smul_zero, smul_zero]

private lemma ricciTensor_grwWarpedMetric_eq_sum_orthonormal (p : U × F)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (bF : Module.Basis κ ℝ (TangentSpace JF p.2))
    (hbF : ∀ i j, gF.inner p.2 (bF i) (bF j) = if i = j then 1 else 0)
    (u v : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.ricciTensor p u v =
      -grwWarpedMetric U f hf hf_pos gF p
          ((grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.curvatureTensor p
            ((tangentSpaceProdEquiv p).symm (openRealUnitField U p.1, 0)) u v)
          ((tangentSpaceProdEquiv p).symm (openRealUnitField U p.1, 0)) +
        ∑ i : κ, grwWarpedMetric U f hf hf_pos gF p
          ((grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.curvatureTensor p
            ((tangentSpaceProdEquiv p).symm (0, (f p.1)⁻¹ • bF i)) u v)
          ((tangentSpaceProdEquiv p).symm (0, (f p.1)⁻¹ • bF i)) := by
  let B := grwPseudoOrthonormalBasis U f hf_pos p bF
  let ε := grwSign κ
  have hB := grwWarpedMetric_grwPseudoOrthonormalBasis U f hf hf_pos gF p bF hbF
  rw [(grwWarpedMetric U f hf hf_pos gF).ricciTensor_eq_sum_pseudoOrthonormal
      (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection p B ε (grwSign_sq _) hB,
    Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
  have hB0 : B (Sum.inl ()) = (tangentSpaceProdEquiv p).symm (openRealUnitField U p.1, 0) := by
    change grwPseudoOrthonormalBasis U f hf_pos p bF (Sum.inl ()) = _
    rw [grwPseudoOrthonormalBasis_inl]; apply (tangentSpaceProdEquiv p).injective
    rw [tangentSpaceProdEquiv_grwUnitTimeField, ContinuousLinearEquiv.apply_symm_apply]
  have hBi (i : κ) : B (Sum.inr i) = (tangentSpaceProdEquiv p).symm (0, (f p.1)⁻¹ • bF i) :=
    grwPseudoOrthonormalBasis_inr U f hf_pos p bF i
  have hε0 : ε (Sum.inl ()) = -1 := rfl
  have hεi (i : κ) : ε (Sum.inr i) = 1 := rfl
  rw [hB0, hε0, neg_one_mul]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hBi i, hεi i, one_mul]

/-- **Horizontal Ricci tensor of `grwWarpedMetric`**:
$\overline{\mathrm{Ric}}_p((u_1, 0), (v_1, 0)) = -m\,(f''(t)/f(t))\,\dot{u}_1 \dot{v}_1$. -/
theorem ricciTensor_grwWarpedMetric_horizontal (p : U × F) (u₁ v₁ : TangentSpace 𝓘(ℝ, ℝ) p.1) :
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.ricciTensor p
        ((tangentSpaceProdEquiv p).symm (u₁, 0)) ((tangentSpaceProdEquiv p).symm (v₁, 0)) =
      -(Module.finrank ℝ EF : ℝ) * (timeDeriv U (timeDeriv U f) p.1 / f p.1) *
        (NormedSpace.fromTangentSpace p.1.val (tangentSpaceOpenEquiv p.1 u₁) *
          NormedSpace.fromTangentSpace p.1.val (tangentSpaceOpenEquiv p.1 v₁)) := by
  have hf₀ : f p.1 ≠ 0 := (hf_pos p.1).ne'
  obtain ⟨bF, hbF⟩ := exists_orthonormal_basis_gF gF p.2
  rw [ricciTensor_grwWarpedMetric_eq_sum_orthonormal U f hf hf_pos gF p bF hbF,
    curvatureTensor_grwWarpedMetric_horizontal_first_two, map_zero, zero_apply, neg_zero, zero_add]
  have hi (i : Fin (Module.finrank ℝ EF)) :
      grwWarpedMetric U f hf hf_pos gF p
        ((grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.curvatureTensor p
          ((tangentSpaceProdEquiv p).symm (0, (f p.1)⁻¹ • bF i))
          ((tangentSpaceProdEquiv p).symm (u₁, 0)) ((tangentSpaceProdEquiv p).symm (v₁, 0)))
        ((tangentSpaceProdEquiv p).symm (0, (f p.1)⁻¹ • bF i)) =
      -(NormedSpace.fromTangentSpace p.1.val (tangentSpaceOpenEquiv p.1 u₁) *
        NormedSpace.fromTangentSpace p.1.val (tangentSpaceOpenEquiv p.1 v₁) *
        (timeDeriv U (timeDeriv U f) p.1 / f p.1)) := by
    rw [curvatureTensor_grwWarpedMetric_vertical_horizontal_horizontal, map_smul, smul_apply,
      smul_eq_mul, grwWarpedMetric_apply, ContinuousLinearEquiv.apply_symm_apply]
    simp only [map_zero, mul_zero, neg_zero, zero_add, map_smul, smul_apply, smul_eq_mul,
      hbF i i, ↓reduceIte, mul_one]; field_simp [hf₀]
  simp_rw [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Horizontal Ricci tensor in terms of `negTimeMetric U`**:
$\overline{\mathrm{Ric}}_p((u_1, 0), (v_1, 0)) = m\,(f''(t)/f(t))\,(-dt^2)_t(u_1, v_1)$. -/
theorem ricciTensor_grwWarpedMetric_horizontal_eq_negTimeMetric
    (p : U × F) (u₁ v₁ : TangentSpace 𝓘(ℝ, ℝ) p.1) :
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.ricciTensor p
        ((tangentSpaceProdEquiv p).symm (u₁, 0)) ((tangentSpaceProdEquiv p).symm (v₁, 0)) =
      (Module.finrank ℝ EF : ℝ) * (timeDeriv U (timeDeriv U f) p.1 / f p.1) *
        negTimeMetric U p.1 u₁ v₁ := by
  rw [ricciTensor_grwWarpedMetric_horizontal, negTimeMetric_apply]; ring

/-- **Mixed horizontal–vertical Ricci block of `grwWarpedMetric` vanishes**:
$\overline{\mathrm{Ric}}_p((u_1, 0), (0, v_2)) = 0$. -/
theorem ricciTensor_grwWarpedMetric_horizontal_vertical
    (p : U × F) (u₁ : TangentSpace 𝓘(ℝ, ℝ) p.1) (v₂ : TangentSpace JF p.2) :
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.ricciTensor p
        ((tangentSpaceProdEquiv p).symm (u₁, 0)) ((tangentSpaceProdEquiv p).symm (0, v₂)) = 0 := by
  obtain ⟨bF, hbF⟩ := exists_orthonormal_basis_gF gF p.2
  rw [ricciTensor_grwWarpedMetric_eq_sum_orthonormal U f hf hf_pos gF p bF hbF,
    curvatureTensor_grwWarpedMetric_horizontal_first_two, map_zero, zero_apply, neg_zero, zero_add]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [(grwWarpedMetric U f hf hf_pos gF).isLeviCivitaConnection_leviCivitaConnection
      |>.apply_curvatureTensor_swap_pairs p,
    grwWarpedMetric_apply, curvatureTensor_grwWarpedMetric_vertical U f hf hf_pos gF p,
    ContinuousLinearEquiv.apply_symm_apply]
  simp [map_zero]

/-- **Mixed vertical–horizontal Ricci block of `grwWarpedMetric` vanishes**:
$\overline{\mathrm{Ric}}_p((0, u_2), (v_1, 0)) = 0$. -/
theorem ricciTensor_grwWarpedMetric_vertical_horizontal
    (p : U × F) (u₂ : TangentSpace JF p.2) (v₁ : TangentSpace 𝓘(ℝ, ℝ) p.1) :
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.ricciTensor p
        ((tangentSpaceProdEquiv p).symm (0, u₂)) ((tangentSpaceProdEquiv p).symm (v₁, 0)) = 0 := by
  rw [(grwWarpedMetric U f hf hf_pos gF).isLeviCivitaConnection_leviCivitaConnection
    |>.ricciTensor_comm]
  exact ricciTensor_grwWarpedMetric_horizontal_vertical U f hf hf_pos gF p v₁ u₂

/-- **Vertical Ricci tensor of `grwWarpedMetric`**:
$\overline{\mathrm{Ric}}_p((0, u_2), (0, v_2)) = \mathrm{Ric}^F_y(u_2, v_2) +
\bigl(f(t) f''(t) + (m - 1) f'(t)^2\bigr) (g_F)_y(u_2, v_2)$. -/
theorem ricciTensor_grwWarpedMetric_vertical (p : U × F) (u₂ v₂ : TangentSpace JF p.2) :
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.ricciTensor p
        ((tangentSpaceProdEquiv p).symm (0, u₂)) ((tangentSpaceProdEquiv p).symm (0, v₂)) =
      gF.toNondegenerateMetric.leviCivitaConnection.ricciTensor p.2 u₂ v₂ +
        (f p.1 * timeDeriv U (timeDeriv U f) p.1 +
          ((Module.finrank ℝ EF : ℝ) - 1) * timeDeriv U f p.1 ^ 2) *
          gF.inner p.2 u₂ v₂ := by
  have hf₀ : f p.1 ≠ 0 := (hf_pos p.1).ne'
  obtain ⟨bF, hbF⟩ := exists_orthonormal_basis_gF gF p.2
  rw [ricciTensor_grwWarpedMetric_eq_sum_orthonormal U f hf hf_pos gF p bF hbF]
  have hB0_term : -grwWarpedMetric U f hf hf_pos gF p
        ((grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.curvatureTensor p
          ((tangentSpaceProdEquiv p).symm (openRealUnitField U p.1, 0))
          ((tangentSpaceProdEquiv p).symm (0, u₂)) ((tangentSpaceProdEquiv p).symm (0, v₂)))
        ((tangentSpaceProdEquiv p).symm (openRealUnitField U p.1, 0)) =
      f p.1 * timeDeriv U (timeDeriv U f) p.1 * gF.inner p.2 u₂ v₂ := by
    rw [(grwWarpedMetric U f hf hf_pos gF).isLeviCivitaConnection_leviCivitaConnection
        |>.apply_curvatureTensor_eq_neg,
      (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.curvatureTensor_antisymm p
        ((tangentSpaceProdEquiv p).symm (openRealUnitField U p.1, 0)),
      LinearMap.neg_apply, map_neg, neg_neg,
      curvatureTensor_grwWarpedMetric_vertical_horizontal_horizontal,
      fromTangentSpace_openRealUnitField, map_smul, smul_eq_mul, grwWarpedMetric_apply,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
      gF.symm p.2 v₂ u₂]
    simp only [map_zero, mul_zero, neg_zero, zero_add]; field_simp [hf₀]
  have hBi_term (i : Fin (Module.finrank ℝ EF)) :
      grwWarpedMetric U f hf hf_pos gF p
        ((grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.curvatureTensor p
          ((tangentSpaceProdEquiv p).symm (0, (f p.1)⁻¹ • bF i))
          ((tangentSpaceProdEquiv p).symm (0, u₂)) ((tangentSpaceProdEquiv p).symm (0, v₂)))
        ((tangentSpaceProdEquiv p).symm (0, (f p.1)⁻¹ • bF i)) =
      gF.inner p.2 (gF.toNondegenerateMetric.leviCivitaConnection.curvatureTensor p.2
          (bF i) u₂ v₂) (bF i) +
        timeDeriv U f p.1 ^ 2 *
          (gF.inner p.2 u₂ v₂ - gF.inner p.2 (bF i) v₂ * gF.inner p.2 u₂ (bF i)) := by
    have hBi : (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p).symm (0, (f p.1)⁻¹ • bF i) =
        (f p.1)⁻¹ • (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p).symm (0, bF i) := by
      apply (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p).injective
      rw [map_smul, ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.apply_symm_apply, Prod.smul_mk, smul_zero]
    simp only [hBi, map_smul, LinearMap.smul_apply, smul_apply, smul_eq_mul]
    rw [grwWarpedMetric_apply, curvatureTensor_grwWarpedMetric_vertical U f hf hf_pos gF p,
      ContinuousLinearEquiv.apply_symm_apply]
    simp only [map_zero, mul_zero, neg_zero, zero_add, map_add, map_sub, map_smul,
      add_apply, sub_apply, smul_apply, smul_eq_mul, hbF i i, ↓reduceIte, mul_one]
    field_simp [hf₀]
  have hricF : gF.toNondegenerateMetric.leviCivitaConnection.ricciTensor p.2 u₂ v₂ =
      ∑ i, gF.inner p.2 (gF.toNondegenerateMetric.leviCivitaConnection.curvatureTensor p.2
        (bF i) u₂ v₂) (bF i) := by
    rw [gF.toNondegenerateMetric.ricciTensor_eq_sum_pseudoOrthonormal
      gF.toNondegenerateMetric.leviCivitaConnection p.2 bF (fun _ ↦ 1) (fun _ ↦ one_pow 2)
      (fun i j ↦ by simpa using hbF i j)]
    simp [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply]
  rw [hB0_term]
  simp_rw [hBi_term, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    sum_inner_mul_inner_of_orthonormal_basis gF p.2 bF hbF u₂ v₂, ← hricF,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Full O'Neill Ricci tensor of `grwWarpedMetric`** on arbitrary tangent vectors `u, v` at
`p = (t, y) : U × F`. -/
theorem ricciTensor_grwWarpedMetric (p : U × F) (u v : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.ricciTensor p u v =
      -(Module.finrank ℝ EF : ℝ) * (timeDeriv U (timeDeriv U f) p.1 / f p.1) *
          (NormedSpace.fromTangentSpace p.1.val
              (tangentSpaceOpenEquiv p.1 (tangentSpaceProdEquiv p u).1) *
            NormedSpace.fromTangentSpace p.1.val
              (tangentSpaceOpenEquiv p.1 (tangentSpaceProdEquiv p v).1)) +
        gF.toNondegenerateMetric.leviCivitaConnection.ricciTensor p.2
          (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 +
        (f p.1 * timeDeriv U (timeDeriv U f) p.1 +
          ((Module.finrank ℝ EF : ℝ) - 1) * timeDeriv U f p.1 ^ 2) *
          gF.inner p.2 (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 := by
  let e := tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p
  have hsplit (w : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
      w = e.symm ((e w).1, 0) + e.symm (0, (e w).2) := by
    apply e.injective; rw [map_add, e.apply_symm_apply, e.apply_symm_apply]; ext <;> simp
  conv_lhs => rw [hsplit u, hsplit v]
  simp only [map_add, LinearMap.add_apply, e,
    ricciTensor_grwWarpedMetric_horizontal U f hf hf_pos gF p,
    ricciTensor_grwWarpedMetric_horizontal_vertical U f hf hf_pos gF p,
    ricciTensor_grwWarpedMetric_vertical_horizontal U f hf hf_pos gF p,
    ricciTensor_grwWarpedMetric_vertical U f hf hf_pos gF p, add_zero, zero_add]
  ring

/-- **O'Neill scalar curvature of `grwWarpedMetric`** on `U ×_f F`:
$\overline{\mathcal{R}}(t, y) = \mathcal{R}^F(y)/f(t)^2 + 2 m\,(f''(t)/f(t)) +
m(m - 1)\,(f'(t)^2 / f(t)^2)$. -/
theorem scalarCurvature_grwWarpedMetric (p : U × F) :
    (grwWarpedMetric U f hf hf_pos gF).scalarCurvature
        (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection p =
      gF.toNondegenerateMetric.scalarCurvature
          gF.toNondegenerateMetric.leviCivitaConnection p.2 / f p.1 ^ 2 +
        2 * (Module.finrank ℝ EF : ℝ) * (timeDeriv U (timeDeriv U f) p.1 / f p.1) +
        (Module.finrank ℝ EF : ℝ) * ((Module.finrank ℝ EF : ℝ) - 1) *
          (timeDeriv U f p.1 ^ 2 / f p.1 ^ 2) := by
  have hf₀ : f p.1 ≠ 0 := (hf_pos p.1).ne'
  obtain ⟨bF, hbF⟩ := exists_orthonormal_basis_gF gF p.2
  let B := grwPseudoOrthonormalBasis U f hf_pos p bF
  let ε := grwSign (Fin (Module.finrank ℝ EF))
  have hB := grwWarpedMetric_grwPseudoOrthonormalBasis U f hf hf_pos gF p bF hbF
  rw [(grwWarpedMetric U f hf hf_pos gF).scalarCurvature_eq_sum_pseudoOrthonormal
      (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection p B ε (grwSign_sq _) hB,
    Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
  have hB0 : B (Sum.inl ()) = (tangentSpaceProdEquiv p).symm (openRealUnitField U p.1, 0) := by
    change grwPseudoOrthonormalBasis U f hf_pos p bF (Sum.inl ()) = _
    rw [grwPseudoOrthonormalBasis_inl]; apply (tangentSpaceProdEquiv p).injective
    rw [tangentSpaceProdEquiv_grwUnitTimeField, ContinuousLinearEquiv.apply_symm_apply]
  have h0 : ε (Sum.inl ()) * (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.ricciTensor p
        (B (Sum.inl ())) (B (Sum.inl ())) =
      (Module.finrank ℝ EF : ℝ) * (timeDeriv U (timeDeriv U f) p.1 / f p.1) := by
    rw [hB0, ricciTensor_grwWarpedMetric_horizontal, fromTangentSpace_openRealUnitField]
    change (-1 : ℝ) * _ = _; ring
  have hi (i : Fin (Module.finrank ℝ EF)) :
      ε (Sum.inr i) * (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.ricciTensor p
          (B (Sum.inr i)) (B (Sum.inr i)) =
      gF.toNondegenerateMetric.leviCivitaConnection.ricciTensor p.2 (bF i) (bF i) / f p.1 ^ 2 +
        (f p.1 * timeDeriv U (timeDeriv U f) p.1 +
          ((Module.finrank ℝ EF : ℝ) - 1) * timeDeriv U f p.1 ^ 2) / f p.1 ^ 2 := by
    have hBinr : B (Sum.inr i) = (tangentSpaceProdEquiv p).symm (0, (f p.1)⁻¹ • bF i) :=
      grwPseudoOrthonormalBasis_inr U f hf_pos p bF i
    rw [hBinr, ricciTensor_grwWarpedMetric_vertical]
    simp only [ε, grwSign, Sum.elim_inr, one_mul, map_smul, LinearMap.smul_apply, smul_apply,
      smul_eq_mul, hbF i i, ↓reduceIte, mul_one]; field_simp [hf₀]
  have hscalF : gF.toNondegenerateMetric.scalarCurvature
      gF.toNondegenerateMetric.leviCivitaConnection p.2 =
      ∑ i, gF.toNondegenerateMetric.leviCivitaConnection.ricciTensor p.2 (bF i) (bF i) := by
    rw [gF.toNondegenerateMetric.scalarCurvature_eq_sum_pseudoOrthonormal
      gF.toNondegenerateMetric.leviCivitaConnection p.2 bF (fun _ ↦ 1) (fun _ ↦ one_pow 2)
      (fun i j ↦ by simpa using hbF i j)]; simp
  rw [h0]
  simp_rw [hi, Finset.sum_add_distrib, ← Finset.sum_div, ← hscalF,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hf₀]; ring

end WarpedHausdorff

section StaticCorollaries

variable [T2Space F]

/-- On a static Lorentzian product $U \times_1 F$ (`f = fun _ ↦ 1`), the Ricci tensor equals the
pullback of the fiber Ricci tensor $\mathrm{Ric}^F$. -/
@[grind =]
theorem ricciTensor_grwWarpedMetric_const_one (U : Opens ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (fun _ : U ↦ (1 : ℝ)))
    (hf_pos : ∀ t : U, 0 < (fun _ : U ↦ (1 : ℝ)) t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (p : U × F) (u v : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    (grwWarpedMetric U (fun _ ↦ 1) hf hf_pos gF).leviCivitaConnection.ricciTensor p u v =
      gF.toNondegenerateMetric.leviCivitaConnection.ricciTensor p.2
        (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 := by
  have htd1 : timeDeriv U (fun _ : U ↦ (1 : ℝ)) = fun _ ↦ 0 := by
    funext t; rw [timeDeriv_def, mvfderiv_const]; rfl
  have htd0 : timeDeriv U (fun _ : U ↦ (0 : ℝ)) p.1 = 0 := by
    rw [timeDeriv_def, mvfderiv_const]; rfl
  rw [ricciTensor_grwWarpedMetric, htd1, htd0]; simp

/-- On a static Lorentzian product $U \times_1 F$ (`f = fun _ ↦ 1`), the scalar curvature equals
the fiber scalar curvature $\mathcal{R}^F$. -/
@[simp, grind =]
theorem scalarCurvature_grwWarpedMetric_const_one (U : Opens ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (fun _ : U ↦ (1 : ℝ)))
    (hf_pos : ∀ t : U, 0 < (fun _ : U ↦ (1 : ℝ)) t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y)) (p : U × F) :
    (grwWarpedMetric U (fun _ ↦ 1) hf hf_pos gF).scalarCurvature
        (grwWarpedMetric U (fun _ ↦ 1) hf hf_pos gF).leviCivitaConnection p =
      gF.toNondegenerateMetric.scalarCurvature
        gF.toNondegenerateMetric.leviCivitaConnection p.2 := by
  have htd1 : timeDeriv U (fun _ : U ↦ (1 : ℝ)) = fun _ ↦ 0 := by
    funext t; rw [timeDeriv_def, mvfderiv_const]; rfl
  have htd0 : timeDeriv U (fun _ : U ↦ (0 : ℝ)) p.1 = 0 := by
    rw [timeDeriv_def, mvfderiv_const]; rfl
  rw [scalarCurvature_grwWarpedMetric, htd1, htd0]; simp

end StaticCorollaries
end GRWRicciAndScalar

/-! ### 4. Flat-Fiber Exponential de Sitter Specialization -/

section FlatDeSitter

/-- Smoothness of the exponential warping function `t ↦ Real.exp (c * t.1)` on `U : Opens ℝ`. -/
theorem contMDiff_exp_warping (U : Opens ℝ) (c : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (fun t : U ↦ Real.exp (c * t.val)) :=
  ((contDiff_const.mul contDiff_id).exp.contMDiff).comp contMDiff_subtypeVal

private lemma timeDeriv_exp_warping (U : Opens ℝ) (c : ℝ) :
    timeDeriv U (fun t : U ↦ Real.exp (c * t.val)) = fun t : U ↦ c * Real.exp (c * t.val) := by
  funext t
  have hcomp : (fun r : U ↦ Real.exp (c * r.val)) = (fun s : ℝ ↦ Real.exp (c * s)) ∘ Subtype.val :=
    rfl
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (c * Real.exp (c * t.val)) t.val := by
    simpa [mul_comm] using ((hasDerivAt_id' t.val).const_mul c).exp
  rw [hcomp, timeDeriv_comp_subtypeVal U hd.differentiableAt, hd.deriv]

private lemma timeDeriv_timeDeriv_exp_warping (U : Opens ℝ) (c : ℝ) (t : U) :
    timeDeriv U (timeDeriv U (fun r : U ↦ Real.exp (c * r.val))) t =
        c ^ 2 * Real.exp (c * t.val) := by
  rw [timeDeriv_exp_warping]
  have hcomp : (fun r : U ↦ c * Real.exp (c * r.val)) =
      (fun s : ℝ ↦ c * Real.exp (c * s)) ∘ Subtype.val := rfl
  have hd : HasDerivAt (fun s : ℝ ↦ c * Real.exp (c * s)) (c ^ 2 * Real.exp (c * t.val)) t.val := by
    convert (((hasDerivAt_id' t.val).const_mul c).exp).const_mul c using 1; ring
  rw [hcomp, timeDeriv_comp_subtypeVal U hd.differentiableAt, hd.deriv]

private lemma inner_euclidean_ofLE (m : ℕ) (y : EuclideanSpace ℝ (Fin m))
    (a b : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) y) :
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin m))).ofLE (m := ∞) le_top).inner y a b =
      inner ℝ a b := by
  rw [Bundle.ContMDiffRiemannianMetric.ofLE_inner]; rfl

/-- **Einstein Ricci equation for the flat-fiber exponential de Sitter GRW metric** on
`(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin m)`:
$\overline{\mathrm{Ric}}_p(u, v) = m c^2\,\bar{g}_p(u, v)$. -/
theorem ricciTensor_grwWarpedMetric_exp_euclidean (m : ℕ) (c : ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (fun t : (⊤ : Opens ℝ) ↦ Real.exp (c * t.val)))
    (hf_pos : ∀ t : (⊤ : Opens ℝ), 0 < Real.exp (c * t.val))
    (p : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin m))
    (u v : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) p) :
    (grwWarpedMetric (⊤ : Opens ℝ) (fun t ↦ Real.exp (c * t.val)) hf hf_pos
        ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin m))).ofLE le_top)
      |>.leviCivitaConnection).ricciTensor p u v =
      (m : ℝ) * c ^ 2 *
        grwWarpedMetric (⊤ : Opens ℝ) (fun t ↦ Real.exp (c * t.val)) hf hf_pos
          ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin m))).ofLE le_top) p u v := by
  let gE := (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin m))).ofLE (m := ∞) le_top
  have hricE : gE.toNondegenerateMetric.leviCivitaConnection.ricciTensor p.2 = 0 := by
    rw [ricciTensor_toNondegenerateMetric_eq_of_inner_eq gE (inner_euclidean_ofLE m) p.2]
    exact ricciTensor_leviCivitaConnection_model_space p.2
  have hexp_ne : Real.exp (c * p.1.val) ≠ 0 := (Real.exp_pos _).ne'
  rw [ricciTensor_grwWarpedMetric, grwWarpedMetric_apply, hricE,
    timeDeriv_timeDeriv_exp_warping, timeDeriv_exp_warping, finrank_euclideanSpace_fin]
  simp only [LinearMap.zero_apply]; field_simp [hexp_ne]; ring

/-- **Constant scalar curvature of the flat-fiber exponential de Sitter GRW metric** on
`(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin m)`: $\overline{\mathcal{R}}(p) = m (m + 1) c^2$. -/
theorem scalarCurvature_grwWarpedMetric_exp_euclidean (m : ℕ) (c : ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (fun t : (⊤ : Opens ℝ) ↦ Real.exp (c * t.val)))
    (hf_pos : ∀ t : (⊤ : Opens ℝ), 0 < Real.exp (c * t.val))
    (p : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin m)) :
    (grwWarpedMetric (⊤ : Opens ℝ) (fun t ↦ Real.exp (c * t.val)) hf hf_pos
        ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin m))).ofLE le_top)).scalarCurvature
      (grwWarpedMetric (⊤ : Opens ℝ) (fun t ↦ Real.exp (c * t.val)) hf hf_pos
        ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin m))).ofLE le_top)
        |>.leviCivitaConnection) p =
      (m : ℝ) * ((m : ℝ) + 1) * c ^ 2 := by
  let gE := (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin m))).ofLE (m := ∞) le_top
  have hscalE : gE.toNondegenerateMetric.scalarCurvature
      gE.toNondegenerateMetric.leviCivitaConnection p.2 = 0 := by
    rw [scalarCurvature_toNondegenerateMetric_eq_of_inner_eq gE (inner_euclidean_ofLE m) p.2]
    exact scalarCurvature_leviCivitaConnection_model_space p.2
  have hexp_ne : Real.exp (c * p.1.val) ≠ 0 := (Real.exp_pos _).ne'
  rw [scalarCurvature_grwWarpedMetric, hscalE, timeDeriv_timeDeriv_exp_warping,
    timeDeriv_exp_warping, finrank_euclideanSpace_fin]
  field_simp [hexp_ne]; ring

/-- **Constant expansion (divergence of $\partial_t$) of the flat-fiber exponential de Sitter GRW
metric** on `(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin m)`:
$\mathrm{div}_{\bar{\nabla}}(\partial_t)(p) = m c$. -/
theorem divVec_grwUnitTimeField_exp_euclidean (m : ℕ) (c : ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (fun t : (⊤ : Opens ℝ) ↦ Real.exp (c * t.val)))
    (hf_pos : ∀ t : (⊤ : Opens ℝ), 0 < Real.exp (c * t.val))
    (p : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin m)) :
    divVec
        (grwWarpedMetric (⊤ : Opens ℝ) (fun t ↦ Real.exp (c * t.val)) hf hf_pos
          ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin m))).ofLE le_top)
          |>.leviCivitaConnection)
        (grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
          (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin m))) p = (m : ℝ) * c := by
  have hexp_ne : Real.exp (c * p.1.val) ≠ 0 := (Real.exp_pos _).ne'
  rw [divVec_grwUnitTimeField, timeDeriv_exp_warping, finrank_euclideanSpace_fin]
  field_simp [hexp_ne]

/-- **Flat-sliced exponential de Sitter metric** $-dt^2 + e^{2 c t} g_{\mathbb{R}^m}$ on
`(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin m)` for spatial dimension `m : ℕ` and Hubble parameter
`c : ℝ`. -/
def flatDeSitterMetric (m : ℕ) (c : ℝ) :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
      (M := ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin m)) :=
  grwWarpedMetric (⊤ : Opens ℝ) (fun t ↦ Real.exp (c * t.val))
    (contMDiff_exp_warping (⊤ : Opens ℝ) c) (fun t ↦ Real.exp_pos (c * t.val))
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin m))).ofLE le_top)

/-- Propositional unfolding of `flatDeSitterMetric`. -/
lemma flatDeSitterMetric_def (m : ℕ) (c : ℝ) :
    flatDeSitterMetric m c =
      grwWarpedMetric (⊤ : Opens ℝ) (fun t ↦ Real.exp (c * t.val))
        (contMDiff_exp_warping (⊤ : Opens ℝ) c) (fun t ↦ Real.exp_pos (c * t.val))
        ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin m))).ofLE le_top) := by rfl

/-- Pointwise evaluation of `flatDeSitterMetric`. -/
@[simp, grind =]
lemma flatDeSitterMetric_apply (m : ℕ) (c : ℝ)
    (p : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin m))
    (u v : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) p) :
    flatDeSitterMetric m c p u v =
      -(NormedSpace.fromTangentSpace p.1.val
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p u).1) *
        NormedSpace.fromTangentSpace p.1.val
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p v).1)) +
        Real.exp (c * p.1.val) ^ 2 *
          inner ℝ (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 := by
  rw [flatDeSitterMetric_def, grwWarpedMetric_apply, Bundle.ContMDiffRiemannianMetric.ofLE_inner]
  rfl

/-- Einstein bilinear-form identity $\overline{\mathrm{Ric}}_p = (m c^2) \bullet \bar{g}_p$ for
`flatDeSitterMetric m c`. -/
theorem ricciTensor_flatDeSitterMetric (m : ℕ) (c : ℝ)
    (p : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin m)) :
    (flatDeSitterMetric m c).leviCivitaConnection.ricciTensor p =
      ((m : ℝ) * c ^ 2) • (flatDeSitterMetric m c p).toBilinForm := by
  ext u v; rw [flatDeSitterMetric_def, ricciTensor_grwWarpedMetric_exp_euclidean]; rfl

/-- Pointwise Einstein Ricci equation $\overline{\mathrm{Ric}}_p(u, v) = m c^2\,\bar{g}_p(u, v)$
for `flatDeSitterMetric m c`. -/
theorem ricciTensor_flatDeSitterMetric_apply (m : ℕ) (c : ℝ)
    (p : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin m))
    (u v : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) p) :
    (flatDeSitterMetric m c).leviCivitaConnection.ricciTensor p u v =
      (m : ℝ) * c ^ 2 * flatDeSitterMetric m c p u v := by
  rw [ricciTensor_flatDeSitterMetric]; rfl

/-- Scalar curvature $\overline{\mathcal{R}}(p) = m(m + 1)c^2$ of `flatDeSitterMetric m c`. -/
@[simp, grind =]
theorem scalarCurvature_flatDeSitterMetric (m : ℕ) (c : ℝ)
    (p : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin m)) :
    (flatDeSitterMetric m c).scalarCurvature (flatDeSitterMetric m c).leviCivitaConnection p =
      (m : ℝ) * ((m : ℝ) + 1) * c ^ 2 :=
  scalarCurvature_grwWarpedMetric_exp_euclidean m c _ _ p

/-- Divergence $\mathrm{div}_{\bar{\nabla}}(\partial_t)(p) = m c$ for `flatDeSitterMetric m c`. -/
@[simp, grind =]
theorem divVec_grwUnitTimeField_flatDeSitterMetric (m : ℕ) (c : ℝ)
    (p : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin m)) :
    divVec (flatDeSitterMetric m c).leviCivitaConnection
        (grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
          (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin m))) p = (m : ℝ) * c :=
  divVec_grwUnitTimeField_exp_euclidean m c _ _ p

/-- **Four-dimensional flat-sliced de Sitter Einstein equation** ($m = 3$, $c = 1$):
$\overline{\mathrm{Ric}} = 3\,\bar{g}$. -/
theorem ricciTensor_flatDeSitterMetric_three_one
    (p : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) :
    (flatDeSitterMetric 3 1).leviCivitaConnection.ricciTensor p =
      (3 : ℝ) • (flatDeSitterMetric 3 1 p).toBilinForm := by
  rw [ricciTensor_flatDeSitterMetric]; norm_num

/-- Pointwise form of $\overline{\mathrm{Ric}}_p(u, v) = 3\,\bar{g}_p(u, v)$ on $4$-dimensional
flat-sliced de Sitter spacetime ($m = 3$, $c = 1$). -/
theorem ricciTensor_flatDeSitterMetric_three_one_apply
    (p : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3))
    (u v : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) p) :
    (flatDeSitterMetric 3 1).leviCivitaConnection.ricciTensor p u v =
      3 * flatDeSitterMetric 3 1 p u v := by
  rw [ricciTensor_flatDeSitterMetric_three_one]; rfl

/-- **Four-dimensional flat-sliced de Sitter scalar curvature** ($m = 3$, $c = 1$):
$\overline{\mathcal{R}} = 12$. -/
theorem scalarCurvature_flatDeSitterMetric_three_one
    (p : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) :
    (flatDeSitterMetric 3 1).scalarCurvature (flatDeSitterMetric 3 1).leviCivitaConnection p =
      12 := by
  rw [scalarCurvature_flatDeSitterMetric]; norm_num

/-- **Four-dimensional flat-sliced de Sitter expansion** ($m = 3$, $c = 1$):
$\mathrm{div}_{\bar{\nabla}}(\partial_t) = 3$. -/
theorem divVec_grwUnitTimeField_flatDeSitterMetric_three_one
    (p : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) :
    divVec (flatDeSitterMetric 3 1).leviCivitaConnection
        (grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin 3))) p = 3 := by
  rw [divVec_grwUnitTimeField_flatDeSitterMetric]; norm_num

end FlatDeSitter

end TauCeti.Manifold

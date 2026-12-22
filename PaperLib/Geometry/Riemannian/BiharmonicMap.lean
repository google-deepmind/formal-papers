/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.PullbackConnection

import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Jacobi Operator, Bitension Field, Biharmonic Maps, and Submanifold Splitting

Riemannian foundations for the curvature trace operator, Jacobi operator, bitension field,
biharmonic and biminimal maps, normal connection, shape operator, Weingarten and Codazzi
equations, and tangential/normal biharmonicity splitting for isometric immersions.

## Main declarations

- `TauCeti.Manifold.mapCurvatureOperator`, `mapCurvatureOperator_def`, `mapCurvatureOperator_eq_sum`
- `TauCeti.Manifold.pullbackCovDeriv`, `pullbackSecondCovDeriv`, `pullbackRoughLaplacian`,
  `jacobiOperator`, `bitensionField`, `IsBiharmonicMapAt`, `IsBiharmonicMap`,
  `IsProperBiharmonicMap`, `IsBiminimalImmersion`, `jacobiOperator_eq_sum`, `jacobiOperator_smul`,
  `IsHarmonicMap.isBiharmonicMap`, `IsHarmonicMap.isBiminimalImmersion`
- `TauCeti.Manifold.normalCovDeriv`, `immersionShapeOperator`, `inner_immersionShapeOperator_apply`,
  `inner_immersionShapeOperator_comm`, `mapSecondFundamentalForm_eq_manifoldSecondFundamentalForm`,
  `pullback_leviCivitaConnection_normal_eq_weingarten`, `covDerivSecondFundamentalForm`,
  `codazzi_equation`, `inner_curvatureTensor_eq_inner_codazzi`
- `TauCeti.Manifold.normalRoughLaplacian`, `shapeOperatorDiv`, `meanCurvatureVector`,
  `starProjection_jacobiOperator_normal`, `starProjection_orthogonal_jacobiOperator_normal`,
  `isBiharmonicMapAt_iff_tangential_and_normal`,
  `isBiharmonicMapAt_iff_meanCurvature_tangential_and_normal`, `isBiminimalImmersion_iff_normal`
- `TauCeti.Manifold.isBiharmonicMap_id`, `isBiminimalImmersion_id`,
  `isProperBiharmonicMap_sq_real`, `not_isBiharmonicMap_pow_four_real`
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set VectorField
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace TauCeti.Manifold

private lemma sum_bilin_eq_canonical {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] [AddCommGroup W] [Module ℝ W] (B : U →ₗ[ℝ] U →ₗ[ℝ] W)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ U) :
    ∑ i, B (b i) (b i) =
      TensorProduct.lift.equiv (.id ℝ) U U W B (InnerProductSpace.canonicalCovariantTensor U) := by
  rw [InnerProductSpace.canonicalCovariantTensor_eq_sum _ b, map_sum]
  simp only [TensorProduct.lift.equiv_apply]

private lemma starProjection_eq_zero_of_mem_orth {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {K : Submodule ℝ V} [K.HasOrthogonalProjection] {v : V} (hv : v ∈ Kᗮ) :
    K.starProjection v = 0 :=
  Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem K) fun w hw ↦ by
    rw [sub_zero]; exact (Submodule.mem_orthogonal' K v).mp hv w hw

/-! ### 1. Curvature trace operator `mapCurvatureOperator` -/

section CurvatureTrace

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ F H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

private def mapCurvatureBilin (φ : M → N) (x : M) (v : TangentSpace J (φ x)) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace J (φ x) :=
  LinearMap.mk₂ ℝ
    (fun u₁ u₂ ↦ (leviCivitaConnection J N).curvatureTensor (φ x) v
      (mfderiv I J φ x u₁) (mfderiv I J φ x u₂))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
    (fun _ _ _ ↦ by simp only [map_add]) (fun _ _ _ ↦ by simp only [map_smul])

/-- The **curvature trace operator** $\mathcal{R}_\varphi(x) : T_{\varphi(x)} N \to_{\mathbb{R}}
T_{\varphi(x)} N$, satisfying
$\mathcal{R}_\varphi(x)(v) = \sum_i R^N_{\varphi(x)}(v, d\varphi_x e_i) d\varphi_x e_i$. -/
def mapCurvatureOperator (φ : M → N) (x : M) :
    TangentSpace J (φ x) →ₗ[ℝ] TangentSpace J (φ x) where
  toFun v :=
    TensorProduct.lift.equiv (.id ℝ) (TangentSpace I x) (TangentSpace I x) (TangentSpace J (φ x))
      (mapCurvatureBilin I J φ x v)
      (InnerProductSpace.canonicalCovariantTensor (TangentSpace I x))
  map_add' v₁ v₂ := by
    have h : mapCurvatureBilin I J φ x (v₁ + v₂) =
        mapCurvatureBilin I J φ x v₁ + mapCurvatureBilin I J φ x v₂ := by
      ext u₁ u₂; simp [mapCurvatureBilin]
    rw [h, map_add, LinearMap.add_apply]
  map_smul' c v := by
    have h : mapCurvatureBilin I J φ x (c • v) = c • mapCurvatureBilin I J φ x v := by
      ext u₁ u₂; simp [mapCurvatureBilin]
    rw [h, map_smul, LinearMap.smul_apply, RingHom.id_apply]

variable {I J}

theorem mapCurvatureOperator_def (φ : M → N) (x : M) (v : TangentSpace J (φ x)) :
    mapCurvatureOperator I J φ x v =
      TensorProduct.lift.equiv (.id ℝ) (TangentSpace I x) (TangentSpace I x) (TangentSpace J (φ x))
        (LinearMap.mk₂ ℝ
          (fun u₁ u₂ ↦ (leviCivitaConnection J N).curvatureTensor (φ x) v
            (mfderiv I J φ x u₁) (mfderiv I J φ x u₂))
          (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
          (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
          (fun _ _ _ ↦ by simp only [map_add]) (fun _ _ _ ↦ by simp only [map_smul]))
        (InnerProductSpace.canonicalCovariantTensor (TangentSpace I x)) := by rfl

/-- Orthonormal-basis expansion of `mapCurvatureOperator`. -/
theorem mapCurvatureOperator_eq_sum (φ : M → N) (x : M) (v : TangentSpace J (φ x))
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    mapCurvatureOperator I J φ x v =
      ∑ i, (leviCivitaConnection J N).curvatureTensor (φ x) v
        (mfderiv I J φ x (b i)) (mfderiv I J φ x (b i)) :=
  (sum_bilin_eq_canonical (mapCurvatureBilin I J φ x v) b).symm

private lemma mapCurvatureOperator_add (φ : M → N) (x : M) (v w : TangentSpace J (φ x)) :
    mapCurvatureOperator I J φ x (v + w) =
      mapCurvatureOperator I J φ x v + mapCurvatureOperator I J φ x w := map_add _ v w
private lemma mapCurvatureOperator_smul (φ : M → N) (x : M) (c : ℝ) (v : TangentSpace J (φ x)) :
    mapCurvatureOperator I J φ x (c • v) = c • mapCurvatureOperator I J φ x v := map_smul _ c v
private lemma mapCurvatureOperator_zero (φ : M → N) (x : M) :
    mapCurvatureOperator I J φ x 0 = 0 := map_zero _
end CurvatureTrace

/-! ### 2. Pullback covariant calculus, Jacobi operator, bitension field, and biharmonic maps -/

section PullbackAndNormal

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ F H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- The **pullback Levi-Civita covariant derivative** $\bar{\nabla}_u V \in T_{\varphi(x)} N$ of
a section $V \in \Gamma(\varphi^* TN)$ along a continuous map $\varphi : M \to N$. -/
def pullbackCovDeriv {K : Type*} [FunLike K M N] [ContinuousMapClass K M N] (φ : K)
    (V : Π y : M, TangentSpace J (φ y)) (x : M) (u : TangentSpace I x) : TangentSpace J (φ x) :=
  ((leviCivitaConnection J N).pullback I φ) V x u

/-- The **normal covariant derivative** $\nabla^\perp_u V = (\bar{\nabla}_u V)^\perp$ of a section
$V$ of $\varphi^* TN$ along a continuous map $\varphi : M \to N$. -/
def normalCovDeriv {K : Type*} [FunLike K M N] [ContinuousMapClass K M N] (φ : K)
    (V : Π y : M, TangentSpace J (φ y)) (x : M) (u : TangentSpace I x) : TangentSpace J (φ x) :=
  (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ.starProjection (pullbackCovDeriv I J φ V x u)

variable {I J}

omit [FiniteDimensional ℝ E] in
theorem pullbackCovDeriv_def {K : Type*} [FunLike K M N] [ContinuousMapClass K M N] (φ : K)
    (V : Π y : M, TangentSpace J (φ y)) (x : M) (u : TangentSpace I x) :
    pullbackCovDeriv I J φ V x u = ((leviCivitaConnection J N).pullback I φ) V x u := by rfl
omit [FiniteDimensional ℝ E] in
@[simp] theorem pullbackCovDeriv_add_dir {K : Type*} [FunLike K M N] [ContinuousMapClass K M N]
    (φ : K) (V : Π y : M, TangentSpace J (φ y)) (x : M) (u₁ u₂ : TangentSpace I x) :
    pullbackCovDeriv I J φ V x (u₁ + u₂) =
      pullbackCovDeriv I J φ V x u₁ + pullbackCovDeriv I J φ V x u₂ :=
  map_add (((leviCivitaConnection J N).pullback I φ) V x) u₁ u₂
omit [FiniteDimensional ℝ E] in
@[simp] theorem pullbackCovDeriv_smul_dir {K : Type*} [FunLike K M N] [ContinuousMapClass K M N]
    (φ : K) (V : Π y : M, TangentSpace J (φ y)) (x : M) (c : ℝ) (u : TangentSpace I x) :
    pullbackCovDeriv I J φ V x (c • u) = c • pullbackCovDeriv I J φ V x u :=
  map_smul (((leviCivitaConnection J N).pullback I φ) V x) c u
omit [FiniteDimensional ℝ E] in
@[simp] theorem pullbackCovDeriv_zero_dir {K : Type*} [FunLike K M N] [ContinuousMapClass K M N]
    (φ : K) (V : Π y : M, TangentSpace J (φ y)) (x : M) :
    pullbackCovDeriv I J φ V x 0 = 0 := map_zero (((leviCivitaConnection J N).pullback I φ) V x)
theorem normalCovDeriv_def {K : Type*} [FunLike K M N] [ContinuousMapClass K M N] (φ : K)
    (V : Π y : M, TangentSpace J (φ y)) (x : M) (u : TangentSpace I x) :
    normalCovDeriv I J φ V x u =
      (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ.starProjection
        (pullbackCovDeriv I J φ V x u) := by rfl
/-- Normal covariant derivatives $\nabla^\perp_u V$ lie in $(d\varphi_x(T_x M))^\perp$. -/
theorem normalCovDeriv_mem_orthogonal {K : Type*} [FunLike K M N] [ContinuousMapClass K M N]
    (φ : K) (V : Π y : M, TangentSpace J (φ y)) (x : M) (u : TangentSpace I x) :
    normalCovDeriv I J φ V x u ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ :=
  Submodule.starProjection_apply_mem _ _
@[simp] theorem inner_normalCovDeriv_mfderiv_eq_zero {K : Type*} [FunLike K M N]
    [ContinuousMapClass K M N] (φ : K) (V : Π y : M, TangentSpace J (φ y)) (x : M)
    (u w : TangentSpace I x) :
    inner ℝ (normalCovDeriv I J φ V x u) (mfderiv I J φ x w) = 0 := by
  rw [real_inner_comm]
  exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ w)
    (normalCovDeriv_mem_orthogonal φ V x u)
@[simp] theorem normalCovDeriv_add_dir {K : Type*} [FunLike K M N] [ContinuousMapClass K M N]
    (φ : K) (V : Π y : M, TangentSpace J (φ y)) (x : M) (u₁ u₂ : TangentSpace I x) :
    normalCovDeriv I J φ V x (u₁ + u₂) =
      normalCovDeriv I J φ V x u₁ + normalCovDeriv I J φ V x u₂ := by
  rw [normalCovDeriv_def, pullbackCovDeriv_add_dir, map_add]; rfl
@[simp] theorem normalCovDeriv_smul_dir {K : Type*} [FunLike K M N] [ContinuousMapClass K M N]
    (φ : K) (V : Π y : M, TangentSpace J (φ y)) (x : M) (c : ℝ) (u : TangentSpace I x) :
    normalCovDeriv I J φ V x (c • u) = c • normalCovDeriv I J φ V x u := by
  rw [normalCovDeriv_def, pullbackCovDeriv_smul_dir, map_smul]; rfl
@[simp] theorem normalCovDeriv_zero_dir {K : Type*} [FunLike K M N] [ContinuousMapClass K M N]
    (φ : K) (V : Π y : M, TangentSpace J (φ y)) (x : M) : normalCovDeriv I J φ V x 0 = 0 := by
  rw [normalCovDeriv_def, pullbackCovDeriv_zero_dir, map_zero]

omit [FiniteDimensional ℝ F] [IsManifold J ∞ N]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] in
private lemma starProjection_orth_mfderiv (φ : M → N) (x : M) (v : TangentSpace I x) :
    (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ.starProjection (mfderiv I J φ x v) = 0 :=
  Submodule.starProjection_orthogonal_apply_eq_zero ⟨v, rfl⟩
omit [FiniteDimensional ℝ F] [IsManifold J ∞ N]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] in
private lemma starProjection_mfderiv (φ : M → N) (x : M) (v : TangentSpace I x) :
    (LinearMap.range (mfderiv I J φ x).toLinearMap).starProjection (mfderiv I J φ x v) =
      mfderiv I J φ x v := Submodule.starProjection_eq_self_iff.mpr ⟨v, rfl⟩

variable (I J) [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Pullback second covariant derivative $(\bar{\nabla}^2 V)_x(u, v) \in T_{\varphi(x)} N$. -/
def pullbackSecondCovDeriv (φ : C^∞⟮I, M; J, N⟯) (V : Π y : M, TangentSpace J (φ y))
    (x : M) (u v : TangentSpace I x) : TangentSpace J (φ x) :=
  ((leviCivitaConnection J N).pullback I φ).secondCovariantDerivative
    (leviCivitaConnection I M) V x u v
/-- Pullback rough Laplacian $\bar{\Delta} V(x) \in T_{\varphi(x)} N$. -/
def pullbackRoughLaplacian (φ : C^∞⟮I, M; J, N⟯) (V : Π y : M, TangentSpace J (φ y)) (x : M) :
    TangentSpace J (φ x) :=
  ((leviCivitaConnection J N).pullback I φ).roughLaplacian (leviCivitaConnection I M) V x
variable {I J} in
theorem pullbackSecondCovDeriv_def (φ : C^∞⟮I, M; J, N⟯) (V : Π y : M, TangentSpace J (φ y))
    (x : M) (u v : TangentSpace I x) :
    pullbackSecondCovDeriv I J φ V x u v =
      ((leviCivitaConnection J N).pullback I φ).secondCovariantDerivative
        (leviCivitaConnection I M) V x u v := by rfl
variable {I J} in
theorem pullbackRoughLaplacian_def (φ : C^∞⟮I, M; J, N⟯) (V : Π y : M, TangentSpace J (φ y))
    (x : M) : pullbackRoughLaplacian I J φ V x =
      ((leviCivitaConnection J N).pullback I φ).roughLaplacian (leviCivitaConnection I M) V x := by
  rfl
variable {I J} in
/-- Orthonormal-basis formula for `pullbackRoughLaplacian`. -/
theorem pullbackRoughLaplacian_eq_sum (φ : C^∞⟮I, M; J, N⟯) (V : Π y : M, TangentSpace J (φ y))
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    pullbackRoughLaplacian I J φ V x = -∑ i, pullbackSecondCovDeriv I J φ V x (b i) (b i) :=
  roughLaplacian_eq_sum ((leviCivitaConnection J N).pullback I φ) (leviCivitaConnection I M)
    (V : Π y : M, ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y) x b

variable [T2Space N]

/-- The **Jacobi operator** $J_\varphi(V) = \bar{\Delta} V - \mathcal{R}_\varphi(V)$. -/
def jacobiOperator (φ : C^∞⟮I, M; J, N⟯) (V : Π y : M, TangentSpace J (φ y)) (x : M) :
    TangentSpace J (φ x) :=
  pullbackRoughLaplacian I J φ V x - mapCurvatureOperator I J φ x (V x)
/-- The **bitension field** $\tau_2(\varphi) = J_\varphi(\tau(\varphi))$. -/
def bitensionField (φ : C^∞⟮I, M; J, N⟯) (x : M) : TangentSpace J (φ x) :=
  jacobiOperator I J φ (tensionField I J φ) x
/-- A smooth map $\varphi : M \to N$ is **biharmonic at $x \in M$** if $\tau_2(\varphi)(x) = 0$. -/
def IsBiharmonicMapAt (φ : C^∞⟮I, M; J, N⟯) (x : M) : Prop := bitensionField I J φ x = 0
/-- A smooth map $\varphi : M \to N$ is a **biharmonic map** if $\tau_2(\varphi) \equiv 0$. -/
def IsBiharmonicMap (φ : C^∞⟮I, M; J, N⟯) : Prop := ∀ x : M, bitensionField I J φ x = 0
/-- A smooth map $\varphi : M \to N$ is **proper biharmonic** if biharmonic and not harmonic. -/
def IsProperBiharmonicMap (φ : C^∞⟮I, M; J, N⟯) : Prop :=
  IsBiharmonicMap I J φ ∧ ¬IsHarmonicMap I J φ
/-- A smooth map $\varphi : M \to N$ is a **biminimal immersion** if it is a $C^\infty$ isometric
immersion whose bitension field has vanishing normal component $(\tau_2(\varphi))^\perp = 0$. -/
def IsBiminimalImmersion (φ : C^∞⟮I, M; J, N⟯) : Prop :=
  IsIsometricImmersion I J ∞ φ ∧
    ∀ x : M, (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ.starProjection
      (bitensionField I J φ x) = 0

variable {I J}

theorem jacobiOperator_def (φ : C^∞⟮I, M; J, N⟯) (V : Π y : M, TangentSpace J (φ y)) (x : M) :
    jacobiOperator I J φ V x =
      pullbackRoughLaplacian I J φ V x - mapCurvatureOperator I J φ x (V x) := by rfl
theorem bitensionField_def (φ : C^∞⟮I, M; J, N⟯) (x : M) :
    bitensionField I J φ x = jacobiOperator I J φ (tensionField I J φ) x := by rfl
@[simp, grind =] theorem isBiharmonicMapAt_iff {φ : C^∞⟮I, M; J, N⟯} {x : M} :
    IsBiharmonicMapAt I J φ x ↔ bitensionField I J φ x = 0 := by rfl
@[simp, grind =] theorem isBiharmonicMap_iff {φ : C^∞⟮I, M; J, N⟯} :
    IsBiharmonicMap I J φ ↔ ∀ x : M, bitensionField I J φ x = 0 := by rfl
/-- Global biharmonicity is equivalent to pointwise biharmonicity at every $x \in M$. -/
theorem isBiharmonicMap_iff_forall_isBiharmonicMapAt {φ : C^∞⟮I, M; J, N⟯} :
    IsBiharmonicMap I J φ ↔ ∀ x : M, IsBiharmonicMapAt I J φ x := by rfl
@[simp, grind =] theorem isProperBiharmonicMap_iff {φ : C^∞⟮I, M; J, N⟯} :
    IsProperBiharmonicMap I J φ ↔ IsBiharmonicMap I J φ ∧ ¬IsHarmonicMap I J φ := by rfl
@[simp, grind =] theorem isBiminimalImmersion_iff {φ : C^∞⟮I, M; J, N⟯} :
    IsBiminimalImmersion I J φ ↔
      IsIsometricImmersion I J ∞ φ ∧
        ∀ x : M, (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ.starProjection
          (bitensionField I J φ x) = 0 := by rfl

/-- Orthonormal-basis formula for the Jacobi operator:
$J_\varphi(V)(x) = -\sum_i (\bar{\nabla}^2 V)(b_i, b_i)
  - \sum_i R^N_{\varphi(x)}(V(x), d\varphi_x(b_i)) d\varphi_x(b_i)$. -/
theorem jacobiOperator_eq_sum (φ : C^∞⟮I, M; J, N⟯) (V : Π y : M, TangentSpace J (φ y)) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    jacobiOperator I J φ V x =
      (-∑ i, pullbackSecondCovDeriv I J φ V x (b i) (b i)) -
        ∑ i, (leviCivitaConnection J N).curvatureTensor (φ x) (V x)
          (mfderiv I J φ x (b i)) (mfderiv I J φ x (b i)) := by
  rw [jacobiOperator_def, pullbackRoughLaplacian_eq_sum _ _ _ b,
    mapCurvatureOperator_eq_sum _ _ _ b]

@[simp] theorem jacobiOperator_zero (φ : C^∞⟮I, M; J, N⟯) (x : M) :
    jacobiOperator I J φ (0 : Π y : M, TangentSpace J (φ y)) x = 0 := by
  have hrl : pullbackRoughLaplacian I J φ (0 : Π y : M, TangentSpace J (φ y)) x = 0 :=
    roughLaplacian_zero ((leviCivitaConnection J N).pullback I φ) (leviCivitaConnection I M) x
  rw [jacobiOperator_def, hrl, Pi.zero_apply, mapCurvatureOperator_zero, sub_self]
/-- Additivity of `jacobiOperator` on smooth pullback sections. -/
theorem jacobiOperator_add (φ : C^∞⟮I, M; J, N⟯) {V W : Π y : M, TangentSpace J (φ y)}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)))
    (hW : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (W y)))
    (x : M) :
    jacobiOperator I J φ (V + W) x = jacobiOperator I J φ V x + jacobiOperator I J φ W x := by
  have hrl : pullbackRoughLaplacian I J φ (V + W) x =
      pullbackRoughLaplacian I J φ V x + pullbackRoughLaplacian I J φ W x :=
    roughLaplacian_add _ _ hV hW x
  rw [jacobiOperator_def, jacobiOperator_def, jacobiOperator_def, hrl, Pi.add_apply,
    mapCurvatureOperator_add]; abel
/-- `jacobiOperator` commutes with constant scalar multiplication. -/
@[simp] theorem jacobiOperator_smul_const (φ : C^∞⟮I, M; J, N⟯) (c : ℝ)
    (V : Π y : M, TangentSpace J (φ y)) (x : M) :
    jacobiOperator I J φ (c • V) x = c • jacobiOperator I J φ V x := by
  have hrl : pullbackRoughLaplacian I J φ (c • V) x = c • pullbackRoughLaplacian I J φ V x :=
    roughLaplacian_const_smul _ _ c x
  rw [jacobiOperator_def, jacobiOperator_def, hrl, Pi.smul_apply, mapCurvatureOperator_smul,
    smul_sub]
/-- `jacobiOperator` commutes with negation. -/
@[simp] theorem jacobiOperator_neg (φ : C^∞⟮I, M; J, N⟯) (V : Π y : M, TangentSpace J (φ y))
    (x : M) : jacobiOperator I J φ (-V) x = -jacobiOperator I J φ V x := by
  rw [← neg_one_smul ℝ V, jacobiOperator_smul_const, neg_one_smul]
/-- `jacobiOperator` commutes with subtraction on smooth pullback sections. -/
theorem jacobiOperator_sub (φ : C^∞⟮I, M; J, N⟯) {V W : Π y : M, TangentSpace J (φ y)}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)))
    (hW : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (W y)))
    (x : M) :
    jacobiOperator I J φ (V - W) x = jacobiOperator I J φ V x - jacobiOperator I J φ W x := by
  have hW' : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y ((-W) y)) :=
    (hW.const_smul_section (a := (-1 : ℝ))).congr fun y ↦
      congrArg (TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y)
        (neg_one_smul ℝ (W y)).symm
  rw [sub_eq_add_neg, jacobiOperator_add φ hV hW' x, jacobiOperator_neg, sub_eq_add_neg]
/-- **Leibniz rule for the Jacobi operator**:
$J_\varphi(f V) = f J_\varphi(V) - 2 \bar{\nabla}_{\nabla f} V - (\Delta_M f) V$. -/
theorem jacobiOperator_smul (φ : C^∞⟮I, M; J, N⟯) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {V : Π y : M, TangentSpace J (φ y)}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)))
    (x : M) :
    jacobiOperator I J φ (f • V) x =
      f x • jacobiOperator I J φ V x -
        (2 : ℝ) • pullbackCovDeriv I J φ V x (mgradient I f x) -
        laplaceBeltrami I f x • V x := by
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hrl : pullbackRoughLaplacian I J φ (f • V) x =
      f x • pullbackRoughLaplacian I J φ V x -
        (2 : ℝ) • pullbackCovDeriv I J φ V x (mgradient I f x) -
        laplaceBeltrami I f x • V x := roughLaplacian_smul _ hf hV x
  rw [jacobiOperator_def, jacobiOperator_def, hrl, Pi.smul_apply', mapCurvatureOperator_smul,
    smul_sub]; abel
/-- Every smooth harmonic map is biharmonic: $\tau(\varphi) = 0 \implies \tau_2(\varphi) = 0$. -/
theorem IsHarmonicMap.isBiharmonicMap {φ : C^∞⟮I, M; J, N⟯} (hφ : IsHarmonicMap I J φ) :
    IsBiharmonicMap I J φ := fun x ↦ by
  have hτ : tensionField I J φ = 0 := funext fun y ↦ (isHarmonicMap_iff.mp hφ).2 y
  rw [bitensionField_def, hτ, jacobiOperator_zero]
/-- Every biharmonic isometric immersion is biminimal. -/
theorem IsBiharmonicMap.isBiminimalImmersion {φ : C^∞⟮I, M; J, N⟯}
    (hbi : IsBiharmonicMap I J φ) (hiso : IsIsometricImmersion I J ∞ φ) :
    IsBiminimalImmersion I J φ := ⟨hiso, fun x ↦ by rw [hbi x, map_zero]⟩
/-- Every harmonic isometric immersion is biminimal. -/
theorem IsHarmonicMap.isBiminimalImmersion {φ : C^∞⟮I, M; J, N⟯}
    (hφ : IsHarmonicMap I J φ) (hiso : IsIsometricImmersion I J ∞ φ) :
    IsBiminimalImmersion I J φ := hφ.isBiharmonicMap.isBiminimalImmersion hiso
end PullbackAndNormal

/-! ### 3. Shape operator, Weingarten formula, Codazzi equation, and tangential–normal splitting -/

section ShapeAndSplitting

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [I.Boundaryless] [T2Space M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ F H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- The **shape operator** $A_\nu : T_x M \to_{\mathbb{R}} T_x M$ characterized by
$\langle A_\nu u, w \rangle = \langle \mathrm{II}_\varphi(x)(u, w), \nu \rangle$ when $\varphi$ is
$C^2$ at $x$ (and $0$ otherwise). -/
def immersionShapeOperator (φ : M → N) (x : M) (ν : TangentSpace J (φ x)) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x := by
  classical
  exact if hφ : ContMDiffAt I J 2 φ x then
    let _ : FiniteDimensional ℝ (TangentSpace I x) :=
      VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
    { toFun := fun u ↦ (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm
        (((innerₗ (TangentSpace J (φ x)) ν).comp
          (manifoldSecondFundamentalFormBilin I J hφ u)).toContinuousLinearMap)
      map_add' := fun u₁ u₂ ↦ by
        apply (InnerProductSpace.toDual ℝ (TangentSpace I x)).injective
        ext w; simp [inner_add_right]
      map_smul' := fun c u ↦ by
        apply (InnerProductSpace.toDual ℝ (TangentSpace I x)).injective; ext w; simp }
  else 0
variable {I J}

/-- Riesz-duality characterization:
$\langle A_\nu u, w \rangle = \langle \mathrm{II}_\varphi(x)(u, w), \nu \rangle$. -/
theorem inner_immersionShapeOperator_apply {φ : M → N} {x : M} (hφ : ContMDiffAt I J 2 φ x)
    (ν : TangentSpace J (φ x)) (u w : TangentSpace I x) :
    inner ℝ (immersionShapeOperator I J φ x ν u) w =
      inner ℝ (manifoldSecondFundamentalForm I J φ x u w) ν := by
  classical
  have h1 : immersionShapeOperator I J φ x ν u =
      (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm
        (((innerₗ (TangentSpace J (φ x)) ν).comp
          (manifoldSecondFundamentalFormBilin I J hφ u)).toContinuousLinearMap) := by
    simp [immersionShapeOperator, hφ]
  rw [h1, InnerProductSpace.toDual_symm_apply]; simp [real_inner_comm]

/-- Junk-value guard: `immersionShapeOperator` vanishes when $\varphi$ is not $C^2$ at $x$. -/
theorem immersionShapeOperator_of_not_contMDiffAt {φ : M → N} {x : M}
    (hφ : ¬ContMDiffAt I J 2 φ x) (ν : TangentSpace J (φ x)) :
    immersionShapeOperator I J φ x ν = 0 := by classical simp [immersionShapeOperator, hφ]

/-- Uniqueness characterization of `immersionShapeOperator`. -/
theorem eq_immersionShapeOperator_iff {φ : M → N} {x : M} (hφ : ContMDiffAt I J 2 φ x)
    {ν : TangentSpace J (φ x)} {A : TangentSpace I x →ₗ[ℝ] TangentSpace I x} :
    A = immersionShapeOperator I J φ x ν ↔
      ∀ u w : TangentSpace I x,
        inner ℝ (A u) w = inner ℝ (manifoldSecondFundamentalForm I J φ x u w) ν := by
  refine ⟨fun h u w ↦ h ▸ inner_immersionShapeOperator_apply hφ ν u w, fun h ↦ ?_⟩
  ext u; refine ext_inner_right ℝ fun w ↦ ?_
  rw [h u w, inner_immersionShapeOperator_apply hφ ν u w]

/-- Self-adjointness of `immersionShapeOperator`. -/
theorem inner_immersionShapeOperator_comm {φ : M → N} {x : M} (hφ : ContMDiffAt I J 2 φ x)
    (ν : TangentSpace J (φ x)) (u w : TangentSpace I x) :
    inner ℝ (immersionShapeOperator I J φ x ν u) w =
      inner ℝ u (immersionShapeOperator I J φ x ν w) := by
  rw [inner_immersionShapeOperator_apply hφ,
    real_inner_comm (immersionShapeOperator I J φ x ν w) u,
    inner_immersionShapeOperator_apply hφ, manifoldSecondFundamentalForm_symm hφ]

@[simp] theorem immersionShapeOperator_add (φ : M → N) (x : M) (ν₁ ν₂ : TangentSpace J (φ x)) :
    immersionShapeOperator I J φ x (ν₁ + ν₂) =
      immersionShapeOperator I J φ x ν₁ + immersionShapeOperator I J φ x ν₂ := by
  by_cases hφ : ContMDiffAt I J 2 φ x
  · refine ((eq_immersionShapeOperator_iff hφ).2 fun u w ↦ ?_).symm
    simp [inner_add_left, inner_add_right, inner_immersionShapeOperator_apply hφ]
  · simp [immersionShapeOperator_of_not_contMDiffAt hφ]
@[simp] theorem immersionShapeOperator_smul (φ : M → N) (x : M) (c : ℝ) (ν : TangentSpace J (φ x)) :
    immersionShapeOperator I J φ x (c • ν) = c • immersionShapeOperator I J φ x ν := by
  by_cases hφ : ContMDiffAt I J 2 φ x
  · refine ((eq_immersionShapeOperator_iff hφ).2 fun u w ↦ ?_).symm
    simp [inner_smul_left, inner_smul_right, inner_immersionShapeOperator_apply hφ]
  · simp [immersionShapeOperator_of_not_contMDiffAt hφ]
@[simp] theorem immersionShapeOperator_zero (φ : M → N) (x : M) :
    immersionShapeOperator I J φ x 0 = 0 := by
  simpa using immersionShapeOperator_smul (I := I) (J := J) φ x 0 0
@[simp] theorem immersionShapeOperator_neg (φ : M → N) (x : M) (ν : TangentSpace J (φ x)) :
    immersionShapeOperator I J φ x (-ν) = -immersionShapeOperator I J φ x ν := by
  simpa using immersionShapeOperator_smul (I := I) (J := J) φ x (-1) ν
@[simp] theorem immersionShapeOperator_sub (φ : M → N) (x : M) (ν₁ ν₂ : TangentSpace J (φ x)) :
    immersionShapeOperator I J φ x (ν₁ - ν₂) =
      immersionShapeOperator I J φ x ν₁ - immersionShapeOperator I J φ x ν₂ := by
  rw [sub_eq_add_neg, immersionShapeOperator_add, immersionShapeOperator_neg, sub_eq_add_neg]
/-- Tangential vectors lie in the kernel of $\nu \mapsto A_\nu$. -/
theorem immersionShapeOperator_of_mem_range {φ : M → N} {x : M} {ν : TangentSpace J (φ x)}
    (hν : ν ∈ LinearMap.range (mfderiv I J φ x).toLinearMap) :
    immersionShapeOperator I J φ x ν = 0 := by
  by_cases hφ : ContMDiffAt I J 2 φ x
  · refine ((eq_immersionShapeOperator_iff hφ).2 fun u w ↦ ?_).symm
    rcases hν with ⟨z, rfl⟩; simp [inner_manifoldSecondFundamentalForm_mfderiv_eq_zero]
  · exact immersionShapeOperator_of_not_contMDiffAt hφ ν

/-- **Bridge between map and submanifold second fundamental forms** for a $C^2$ isometric
immersion $\varphi : M \to N$. -/
theorem mapSecondFundamentalForm_eq_manifoldSecondFundamentalForm [J.Boundaryless]
    {φ : M → N} (hφ : IsIsometricImmersion I J 2 φ) (x : M) (u w : TangentSpace I x) :
    mapSecondFundamentalForm I J φ x u w = manifoldSecondFundamentalForm I J φ x u w := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let fc : C(M, N) := ⟨φ, hφ.contMDiff.continuous⟩
  let W : Π y : M, TangentSpace I y := FiberBundle.extend E w
  have hW : MDiffAt (T% W) x := FiberBundle.mdifferentiableAt_extend I E w
  have hWx : W x = w := FiberBundle.extend_apply_self E w
  have h1 := pullback_leviCivitaConnection_mfderiv_eq_ambientCovDerivAlong (I_M := I) (I_N := J)
    fc hφ.contMDiff.contMDiffAt hW u
  have h2 := pullback_leviCivitaConnection_mfderiv_eq_add_mapSecondFundamentalForm (I := I) (J := J)
    fc hφ.contMDiff.contMDiffAt hW u
  have h3 := ambientCovDerivAlong_eq_mfderiv_add_secondFundamentalForm (I_M := I) (I_N := J)
    hφ hW u
  rw [hWx] at h2 h3; exact add_left_cancel (h2.symm.trans (h1.trans h3))

/-- For a $C^2$ isometric immersion,
$\tau(\varphi)(x) = \sum_i \mathrm{II}_\varphi(x)(b_i, b_i)$. -/
theorem tensionField_eq_sum_secondFundamentalForm [J.Boundaryless]
    {φ : M → N} (hφ : IsIsometricImmersion I J 2 φ) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    tensionField I J φ x = ∑ i, manifoldSecondFundamentalForm I J φ x (b i) (b i) := by
  rw [tensionField_eq_sum b]
  exact Finset.sum_congr rfl fun i _ ↦
    mapSecondFundamentalForm_eq_manifoldSecondFundamentalForm hφ x (b i) (b i)

/-- For a $C^2$ isometric immersion, $\tau(\varphi)(x)$ is normal to $d\varphi_x(T_x M)$. -/
theorem tensionField_mem_orthogonal [J.Boundaryless]
    {φ : M → N} (hφ : IsIsometricImmersion I J 2 φ) (x : M) :
    tensionField I J φ x ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ := by
  rw [tensionField_eq_sum_secondFundamentalForm hφ x
    (stdOrthonormalBasis ℝ (TangentSpace I x))]
  exact Submodule.sum_mem _ fun i _ ↦ manifoldSecondFundamentalForm_mem_orthogonal φ x _ _

/-- **Curved-ambient Gauss formula for the pullback Levi-Civita connection**:
$\bar{\nabla}_u(d\varphi(W)) = d\varphi_x(\nabla^M_u W) + \mathrm{II}_\varphi(x)(u, W_x)$. -/
theorem pullback_leviCivitaConnection_mfderiv_eq_add_manifoldSecondFundamentalForm
    {K : Type*} [FunLike K M N] [ContinuousMapClass K M N] {φ : K}
    (hφ : IsIsometricImmersion I J 2 φ) {x : M}
    {W : Π y : M, TangentSpace I y} (hW : MDiffAt (T% W) x) (u : TangentSpace I x) :
    pullbackCovDeriv I J φ (fun y ↦ mfderiv I J φ y (W y)) x u =
      mfderiv I J φ x (leviCivitaConnection I M W x u) +
        manifoldSecondFundamentalForm I J φ x u (W x) := by
  rw [pullbackCovDeriv_def,
    pullback_leviCivitaConnection_mfderiv_eq_ambientCovDerivAlong φ hφ.contMDiff.contMDiffAt hW u,
    ambientCovDerivAlong_eq_mfderiv_add_secondFundamentalForm hφ hW u]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [FiniteDimensional ℝ F]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] in
private lemma contMDiffOn_mk_pullback_tangentMap (φ : C^∞⟮I, M; J, N⟯)
    {U : Set M} (hU : IsOpen U) {W : Π y : M, TangentSpace I y} (hW : CMDiff[U] ∞ (T% W)) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y
        (mfderiv I J φ y (W y))) U := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have htan := (φ.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp_contMDiffOn hW
  intro y hy
  exact ((Bundle.Pullback.contMDiffAt_iff φ φ.contMDiff.contMDiffAt).mpr
    ⟨contMDiffAt_id, (htan y hy).contMDiffAt (hU.mem_nhds hy)⟩).contMDiffWithinAt

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [FiniteDimensional ℝ F] in
private lemma contMDiffOn_inner_pullback (φ : C^∞⟮I, M; J, N⟯) {U : Set M}
    {s₁ s₂ : Π y : M, TangentSpace J (φ y)}
    (hs₁ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (s₁ y)) U)
    (hs₂ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (s₂ y)) U) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ inner ℝ (s₁ y) (s₂ y)) U :=
  ContMDiffOn.inner_bundle (IB := J) (n := ∞) (F := F) (E := fun y : N ↦ TangentSpace J y)
    ((Bundle.Pullback.contMDiff_lift φ φ.contMDiff).comp_contMDiffOn hs₁)
    ((Bundle.Pullback.contMDiff_lift φ φ.contMDiff).comp_contMDiffOn hs₂)

/-- **Weingarten splitting formula**: for a $C^\infty$ isometric immersion $\varphi : M \to N$ and
a section $V$ of $\varphi^* TN$ differentiable at $x$ and normal near $x$,
$$\bar{\nabla}_u V = -d\varphi_x\bigl(A_{V(x)} u\bigr) + \nabla^\perp_u V.$$ -/
theorem pullback_leviCivitaConnection_normal_eq_weingarten
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ) {x : M}
    {V : Π y : M, TangentSpace J (φ y)}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) x)
    (hV_norm : ∀ᶠ y in 𝓝 x, V y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ)
    (u : TangentSpace I x) :
    pullbackCovDeriv I J φ V x u =
      -mfderiv I J φ x (immersionShapeOperator I J φ x (V x) u) + normalCovDeriv I J φ V x u := by
  have : ContMDiffVectorBundle 1 F ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) I :=
    ContMDiffVectorBundle.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I 1 F ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hmetric := (isMetricCompatible_leviCivitaConnection J).pullback φ
    (φ.contMDiff.mdifferentiable (by simp))
  have hdiff_orth :
      pullbackCovDeriv I J φ V x u + mfderiv I J φ x (immersionShapeOperator I J φ x (V x) u) ∈
        (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]; rintro _ ⟨w, rfl⟩
    obtain ⟨W, hW_inf, hWx⟩ := exists_contMDiff_section_eq I E ∞ w
    let dφW : Π y : M, TangentSpace J (φ y) := fun y ↦ mfderiv I J φ y (W y)
    have hdφW := ((contMDiffOn_mk_pullback_tangentMap φ isOpen_univ hW_inf.contMDiffOn x
      (Set.mem_univ x)).contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp)
    have hzero_ev : (fun y : M ↦ inner ℝ (V y) (dφW y)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hV_norm] with y hy
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ (W y)) hy
    have hderiv0 : mvfderiv I (fun y : M ↦ inner ℝ (V y) (dφW y)) x u = 0 := by
      rw [hzero_ev.mvfderiv_eq, mvfderiv_const, zero_apply]
    have hmet : inner ℝ (pullbackCovDeriv I J φ V x u) (dφW x) +
        inner ℝ (V x) (pullbackCovDeriv I J φ dφW x u) = 0 :=
      (hmetric.mvfderiv_inner_eq (fun _ ↦ u) hV hdφW).symm.trans hderiv0
    have hV_tan0 : inner ℝ (V x) (mfderiv I J φ x (leviCivitaConnection I M W x u)) = 0 := by
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ _)
        hV_norm.self_of_nhds
    rw [pullback_leviCivitaConnection_mfderiv_eq_add_manifoldSecondFundamentalForm
      (hφ.of_le (by simp)) (hW_inf.mdifferentiable (by simp) x) u, inner_add_right, hV_tan0,
      zero_add] at hmet
    simp only [dφW, hWx] at hmet
    change inner ℝ (mfderiv I J φ x w)
      (pullbackCovDeriv I J φ V x u + mfderiv I J φ x (immersionShapeOperator I J φ x (V x) u)) = 0
    rw [inner_add_right, real_inner_comm (pullbackCovDeriv I J φ V x u),
      real_inner_comm _ (mfderiv I J φ x w), hφ.inner_mfderiv x,
      inner_immersionShapeOperator_apply (hφ.contMDiff.contMDiffAt.of_le (by simp)),
      real_inner_comm (V x)]
    exact hmet
  have hproj := Submodule.starProjection_eq_self_iff.mpr hdiff_orth
  rw [map_add, starProjection_orth_mfderiv, add_zero] at hproj
  rw [normalCovDeriv_def, hproj]; abel

/-- Smoothness of `(y ↦ II_φ(y)(X y, Y y))` on an open set `U`. -/
theorem contMDiffOn_manifoldSecondFundamentalForm_apply
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ)
    {U : Set M} (hU : IsOpen U) {X Y : Π y : M, TangentSpace I y}
    (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y)) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y
        (manifoldSecondFundamentalForm I J φ y (X y) (Y y))) U := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : IsManifold I (∞ + 2) M := IsManifold.of_le (n := ∞) (by norm_cast)
  have : IsContMDiffRiemannianBundle I (∞ + 1) E (fun x : M ↦ TangentSpace I x) := by
    simpa using ‹IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)›
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle (∞ + 1) E (TangentSpace I : M → Type _) I :=
    ContMDiffVectorBundle.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle ∞ F ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) I :=
    ContMDiffVectorBundle.pullback F (TangentSpace J : N → Type _) I φ
  have : ContMDiffVectorBundle (∞ + 1) F ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) I :=
    ContMDiffVectorBundle.of_le (n := ∞) (by simp)
  have hcovM : ContMDiffCovariantDerivativeOn E ∞ (leviCivitaConnection I M).toFun U :=
    contMDiffCovariantDerivativeOn_leviCivitaConnection (m := ∞) (k := ∞) hU (by simp) (by simp)
  have hcovPb := ((leviCivitaConnection J N).pullback I φ).contMDiffCovariantDerivativeOn_of_isOpen
    (n := (⊤ : ℕ∞)) hU
  have hdφY := contMDiffOn_mk_pullback_tangentMap φ hU hY
  have hterm1 := (hcovPb.contMDiff (by simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using hdφY))
    |>.clm_bundle_apply hX
  have hnablaY := (hcovM.contMDiff (by simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using hY))
    |>.clm_bundle_apply hX
  refine (hterm1.sub_section (contMDiffOn_mk_pullback_tangentMap φ hU hnablaY)).congr fun y hy ↦ ?_
  apply congrArg (TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y)
  exact eq_sub_of_add_eq'
    (pullback_leviCivitaConnection_mfderiv_eq_add_manifoldSecondFundamentalForm
      (hφ.of_le (by simp)) (((hY y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
      (X y)).symm

/-- Smoothness of `(y ↦ A_{V y}(W y))` on an open set `U`. -/
theorem contMDiffOn_immersionShapeOperator_apply
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ) {U : Set M} (hU : IsOpen U)
    {V : Π y : M, TangentSpace J (φ y)}
    (hV : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) U)
    {W : Π y : M, TangentSpace I y} (hW : CMDiff[U] ∞ (T% W)) :
    CMDiff[U] ∞ (T% (fun y ↦ immersionShapeOperator I J φ y (V y) (W y))) := by
  classical
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  intro x₀ hx₀
  let eM := trivializationAt E (TangentSpace I : M → Type _) x₀
  let U' : Set M := U ∩ eM.baseSet
  have hU'_open : IsOpen U' := hU.inter eM.open_baseSet
  have hx₀' : x₀ ∈ U' := ⟨hx₀, FiberBundle.mem_baseSet_trivializationAt' x₀⟩
  let bM := Module.finBasis ℝ E
  let E_frame : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y :=
    fun i y ↦ if hy : y ∈ eM.baseSet then eM.orthonormalBasis bM ⟨y, hy⟩ i else 0
  have hE_smooth (i) : CMDiff[U'] ∞ (T% (E_frame i)) :=
    (eM.contMDiffOn_orthonormalBasis bM i).mono inter_subset_right
  have hterm (i) : CMDiff[U'] ∞
      (T% (fun y ↦ inner ℝ (manifoldSecondFundamentalForm I J φ y (W y) (E_frame i y)) (V y) •
        E_frame i y)) :=
    (contMDiffOn_inner_pullback φ
      (contMDiffOn_manifoldSecondFundamentalForm_apply hφ hU'_open
        (hW.mono inter_subset_left) (hE_smooth i))
      (hV.mono inter_subset_left)).smul_section (hE_smooth i)
  refine ((ContMDiffOn.sum_section (s := Finset.univ) fun i _ ↦ hterm i).contMDiffAt
    (hU'_open.mem_nhds hx₀')).congr_of_eventuallyEq ?_ |>.contMDiffWithinAt
  filter_upwards [hU'_open.mem_nhds hx₀'] with y hy
  have hy_base : y ∈ eM.baseSet := hy.2
  apply congrArg (TotalSpace.mk' E (E := TangentSpace I) y)
  let b := eM.orthonormalBasis bM ⟨y, hy_base⟩
  rw [(b.sum_repr' (immersionShapeOperator I J φ y (V y) (W y))).symm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hEi : E_frame i y = b i := by simp only [E_frame, hy_base, ↓reduceDIte, b]
  rw [hEi, real_inner_comm (immersionShapeOperator I J φ y (V y) (W y)) (b i),
    inner_immersionShapeOperator_apply (φ.contMDiff.contMDiffAt.of_le (by simp))]

/-- Smoothness of `(y ↦ ∇^⊥_{W y} V)` on an open set `U` for a smooth normal section `V`. -/
theorem contMDiffOn_normalCovDeriv_apply
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ) {U : Set M} (hU : IsOpen U)
    {V : Π y : M, TangentSpace J (φ y)}
    (hV : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) U)
    (hV_norm : ∀ y ∈ U, V y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ)
    {W : Π y : M, TangentSpace I y} (hW : CMDiff[U] ∞ (T% W)) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y
        (normalCovDeriv I J φ V y (W y))) U := by
  have : ContMDiffVectorBundle ∞ F ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) I :=
    ContMDiffVectorBundle.pullback F (TangentSpace J : N → Type _) I φ
  have hcovPb := ((leviCivitaConnection J N).pullback I φ).contMDiffCovariantDerivativeOn_of_isOpen
    (n := (⊤ : ℕ∞)) hU
  have hterm1 := (hcovPb.contMDiff (by simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using hV))
    |>.clm_bundle_apply hW
  have hterm2 := contMDiffOn_mk_pullback_tangentMap φ hU
    (contMDiffOn_immersionShapeOperator_apply hφ hU hV hW)
  refine (hterm1.add_section hterm2).congr fun y hy ↦ ?_
  apply congrArg (TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y)
  have hw := pullback_leviCivitaConnection_normal_eq_weingarten hφ
    (((hV y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
    (Filter.eventually_of_mem (hU.mem_nhds hy) hV_norm) (W y)
  change normalCovDeriv I J φ V y (W y) =
    pullbackCovDeriv I J φ V y (W y) +
      mfderiv I J φ y (immersionShapeOperator I J φ y (V y) (W y))
  rw [hw]; abel

/-! #### Codazzi equation for isometric immersions -/

variable (I J) in
/-- The **normal covariant derivative of the second fundamental form**
$(\nabla^\perp_X B)(Y, Z) := \nabla^\perp_X(B(Y, Z)) - B(\nabla^M_X Y, Z) - B(Y, \nabla^M_X Z)$. -/
def covDerivSecondFundamentalForm (φ : C^∞⟮I, M; J, N⟯)
    (X Y Z : Π y : M, TangentSpace I y) (x : M) : TangentSpace J (φ x) :=
  normalCovDeriv I J φ (fun y ↦ manifoldSecondFundamentalForm I J φ y (Y y) (Z y)) x (X x) -
    manifoldSecondFundamentalForm I J φ x (leviCivitaConnection I M Y x (X x)) (Z x) -
    manifoldSecondFundamentalForm I J φ x (Y x) (leviCivitaConnection I M Z x (X x))

omit [I.Boundaryless] [T2Space M] in
theorem covDerivSecondFundamentalForm_def (φ : C^∞⟮I, M; J, N⟯)
    (X Y Z : Π y : M, TangentSpace I y) (x : M) :
    covDerivSecondFundamentalForm I J φ X Y Z x =
      normalCovDeriv I J φ (fun y ↦ manifoldSecondFundamentalForm I J φ y (Y y) (Z y)) x (X x) -
        manifoldSecondFundamentalForm I J φ x (leviCivitaConnection I M Y x (X x)) (Z x) -
        manifoldSecondFundamentalForm I J φ x (Y x) (leviCivitaConnection I M Z x (X x)) := by
  rfl

/-- **Codazzi equation** for a $C^\infty$ isometric immersion $\varphi : M \to N$:
$(R^N_{\varphi(x)}(d\varphi_x X_x, d\varphi_x Y_x) d\varphi_x Z_x)^\perp
  = (\nabla^\perp_X \mathrm{II}_\varphi)(Y, Z)(x)
    - (\nabla^\perp_Y \mathrm{II}_\varphi)(X, Z)(x)$. -/
theorem codazzi_equation [T2Space N]
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ)
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    {X Y Z : Π y : M, TangentSpace I y}
    (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y)) (hZ : CMDiff[U] ∞ (T% Z)) :
    (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ.starProjection
        ((leviCivitaConnection J N).curvatureTensor (φ x)
          (mfderiv I J φ x (X x)) (mfderiv I J φ x (Y x)) (mfderiv I J φ x (Z x))) =
      covDerivSecondFundamentalForm I J φ X Y Z x -
        covDerivSecondFundamentalForm I J φ Y X Z x := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : IsManifold I (∞ + 2) M := IsManifold.of_le (n := ∞) (by norm_cast)
  have : IsContMDiffRiemannianBundle I (∞ + 1) E (fun x : M ↦ TangentSpace I x) := by
    simpa using ‹IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)›
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle (∞ + 1) E (TangentSpace I : M → Type _) I :=
    ContMDiffVectorBundle.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle ∞ F ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) I :=
    ContMDiffVectorBundle.pullback F (TangentSpace J : N → Type _) I φ
  have hφ2 : IsIsometricImmersion I J 2 φ := hφ.of_le (by simp)
  let cov := (leviCivitaConnection J N).pullback I φ
  let dφZ : Π y : M, TangentSpace J (φ y) := fun y ↦ mfderiv I J φ y (Z y)
  have hdφZ := contMDiffOn_mk_pullback_tangentMap φ hU hZ
  have hcovM : ContMDiffCovariantDerivativeOn E ∞ (leviCivitaConnection I M).toFun U :=
    contMDiffCovariantDerivativeOn_leviCivitaConnection (m := ∞) (k := ∞) hU (by simp) (by simp)
  have hcovPb := cov.contMDiffCovariantDerivativeOn_of_isOpen (n := (⊤ : ℕ∞)) hU
  have hstep (A B : Π y : M, TangentSpace I y) (hB : CMDiff[U] ∞ (T% B)) :
      (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ.starProjection
          (pullbackCovDeriv I J φ (fun y ↦ pullbackCovDeriv I J φ dφZ y (B y)) x (A x)) =
        manifoldSecondFundamentalForm I J φ x (A x) (leviCivitaConnection I M Z x (B x)) +
          normalCovDeriv I J φ (fun y ↦ manifoldSecondFundamentalForm I J φ y (B y) (Z y))
            x (A x) := by
    let s1 : Π y : M, TangentSpace J (φ y) :=
      fun y ↦ mfderiv I J φ y (leviCivitaConnection I M Z y (B y))
    let s2 : Π y : M, TangentSpace J (φ y) :=
      fun y ↦ manifoldSecondFundamentalForm I J φ y (B y) (Z y)
    have hBZ := (hcovM.contMDiff (by simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using hZ))
      |>.clm_bundle_apply hB
    have hs1 := contMDiffOn_mk_pullback_tangentMap φ hU hBZ
    have hs2 := contMDiffOn_manifoldSecondFundamentalForm_apply hφ hU hB hZ
    have hcovB := (hcovPb.contMDiff (by simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using hdφZ))
      |>.clm_bundle_apply hB
    have hs1_d := ((hs1 x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have hs2_d := ((hs2 x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have hsum_d := (((hs1.add_section hs2) x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt
      (by simp)
    have hcovB_d := ((hcovB x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have hev : ∀ᶠ y in 𝓝 x, pullbackCovDeriv I J φ dφZ y (B y) = (s1 + s2) y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact pullback_leviCivitaConnection_mfderiv_eq_add_manifoldSecondFundamentalForm hφ2
        (((hZ y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)) (B y)
    have hsum_eq : pullbackCovDeriv I J φ (fun y ↦ pullbackCovDeriv I J φ dφZ y (B y)) x (A x) =
        pullbackCovDeriv I J φ s1 x (A x) + pullbackCovDeriv I J φ s2 x (A x) :=
      congrArg (fun L ↦ (L (A x) : TangentSpace J (φ x)))
        ((cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hcovB_d hsum_d
          Filter.univ_mem hev).trans (cov.isCovariantDerivativeOnUniv.add hs1_d hs2_d))
    have hgauss := pullback_leviCivitaConnection_mfderiv_eq_add_manifoldSecondFundamentalForm hφ2
      (((hBZ x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) (A x)
    have hwein := pullback_leviCivitaConnection_normal_eq_weingarten hφ hs2_d
      (Filter.Eventually.of_forall fun y ↦ manifoldSecondFundamentalForm_mem_orthogonal φ y _ _)
      (A x)
    rw [hsum_eq, hgauss, hwein, map_add, map_add, map_add, map_neg,
      starProjection_orth_mfderiv, starProjection_orth_mfderiv,
      Submodule.starProjection_eq_self_iff.mpr
        (manifoldSecondFundamentalForm_mem_orthogonal _ _ _ _),
      Submodule.starProjection_eq_self_iff.mpr (normalCovDeriv_mem_orthogonal _ _ _ _)]; abel
  have hcurv : (leviCivitaConnection J N).curvatureTensor (φ x)
      (mfderiv I J φ x (X x)) (mfderiv I J φ x (Y x)) (mfderiv I J φ x (Z x)) =
      pullbackCovDeriv I J φ (fun y ↦ pullbackCovDeriv I J φ dφZ y (Y y)) x (X x) -
        pullbackCovDeriv I J φ (fun y ↦ pullbackCovDeriv I J φ dφZ y (X y)) x (Y x) -
        pullbackCovDeriv I J φ dφZ x (mlieBracket I X Y x) := by
    let dφZ' : Π y : M, ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y := dφZ
    rw [← curvatureTensor_pullback_apply (leviCivitaConnection J N) φ x (X x) (Y x) (dφZ' x),
      cov.curvatureTensor_apply_of_contMDiffOn x hU hx hX hY hdφZ]
    exact cov.curvatureOperator_apply X Y dφZ' x
  have hbr_proj : (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ.starProjection
      (pullbackCovDeriv I J φ dφZ x (mlieBracket I X Y x)) =
      manifoldSecondFundamentalForm I J φ x (mlieBracket I X Y x) (Z x) := by
    rw [pullback_leviCivitaConnection_mfderiv_eq_add_manifoldSecondFundamentalForm hφ2
        (((hZ x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)), map_add,
      starProjection_orth_mfderiv, zero_add,
      Submodule.starProjection_eq_self_iff.mpr
        (manifoldSecondFundamentalForm_mem_orthogonal _ _ _ _)]
  have htor : mlieBracket I X Y x =
      leviCivitaConnection I M Y x (X x) - leviCivitaConnection I M X x (Y x) :=
    (((CovariantDerivative.torsion_eq_zero_iff _).mp
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I))
      (((hX x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      (((hY x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))).symm
  have hφ2x : ContMDiffAt I J 2 φ x := φ.contMDiff.contMDiffAt.of_le (by simp)
  have hII_br : manifoldSecondFundamentalForm I J φ x (mlieBracket I X Y x) (Z x) =
      manifoldSecondFundamentalForm I J φ x (leviCivitaConnection I M Y x (X x)) (Z x) -
        manifoldSecondFundamentalForm I J φ x (leviCivitaConnection I M X x (Y x)) (Z x) := by
    rw [htor, sub_eq_add_neg, manifoldSecondFundamentalForm_add_left hφ2x,
      ← neg_one_smul ℝ (leviCivitaConnection I M X x (Y x)),
      manifoldSecondFundamentalForm_smul_left hφ2x, neg_one_smul, sub_eq_add_neg]
  rw [hcurv, map_sub, map_sub, hstep X Y hY, hstep Y X hX, hbr_proj, hII_br,
    covDerivSecondFundamentalForm_def, covDerivSecondFundamentalForm_def]; abel

/-- Inner-product form of the Codazzi equation against any normal vector $\nu$. -/
theorem inner_curvatureTensor_eq_inner_codazzi [T2Space N]
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ)
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    {X Y Z : Π y : M, TangentSpace I y}
    (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y)) (hZ : CMDiff[U] ∞ (T% Z))
    {ν : TangentSpace J (φ x)}
    (hν : ν ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ) :
    inner ℝ ((leviCivitaConnection J N).curvatureTensor (φ x)
          (mfderiv I J φ x (X x)) (mfderiv I J φ x (Y x)) (mfderiv I J φ x (Z x))) ν =
      inner ℝ (covDerivSecondFundamentalForm I J φ X Y Z x -
        covDerivSecondFundamentalForm I J φ Y X Z x) ν := by
  rw [← codazzi_equation hφ hU hx hX hY hZ, Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hν]

/-! ### 4. Normal rough Laplacian, shape-operator divergence, and Jacobi splitting -/

omit [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [FiniteDimensional ℝ F]
  [IsManifold J ∞ N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] in
private theorem secondCovariantDerivative_apply_of_contMDiffOn
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
    [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
    (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    {σ : Π y : M, V y} (hσ : CMDiff ∞ (T% σ))
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    {Y : Π y : M, TangentSpace I y} (hY : CMDiff[U] ∞ (T% Y)) (u : TangentSpace I x) :
    cov.secondCovariantDerivative covT σ x u (Y x) =
      cov (fun y ↦ cov σ y (Y y)) x u - cov σ x (covT Y x u) := by
  obtain ⟨ρ, hρ, -⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I) (hU.mem_nhds hx)).mem_iff.mp (hU.mem_nhds hx)
  let Y' : Π y : M, TangentSpace I y := (ρ : M → ℝ) • Y
  have hY' : CMDiff ∞ (T% Y') := ρ.contMDiff.contMDiffOn.smul_section_of_tsupport hU hρ hY
  have hY'x : Y' x = Y x := by simp [Y']
  have hYY' : ∀ᶠ y in 𝓝 x, Y y = Y' y := ρ.eventuallyEq_one.mono fun y hy ↦ by simp [Y', hy]
  have hcov_ev : ∀ᶠ y in 𝓝 x, cov σ y (Y y) = cov σ y (Y' y) :=
    hYY'.mono fun y hy ↦ congrArg (cov σ y) hy
  have hY'_d := hY'.mdifferentiable (by simp) x
  have hY_d := ((hY x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hcovY'_d := (cov.contMDiff_apply hY' hσ).mdifferentiable (by simp) x
  have hcovY_d : MDiffAt (T% (fun y ↦ cov σ y (Y y))) x :=
    hcovY'_d.congr_of_eventuallyEq (hcov_ev.mono fun z hz ↦ congrArg (TotalSpace.mk' F z) hz)
  rw [← hY'x, cov.secondCovariantDerivative_apply covT hσ x hY' u,
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hcovY_d hcovY'_d Filter.univ_mem hcov_ev,
    covT.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hY_d hY'_d Filter.univ_mem hYY']

variable (I J)
/-- The **normal rough Laplacian** $\Delta^\perp V(x)$. -/
def normalRoughLaplacian (φ : C^∞⟮I, M; J, N⟯) (V : Π y : M, TangentSpace J (φ y)) (x : M) :
    TangentSpace J (φ x) :=
  -∑ i,
    let e_i := stdOrthonormalBasis ℝ (TangentSpace I x) i
    let Y_i := Classical.choose (exists_contMDiff_section_eq I E ∞ e_i)
    (normalCovDeriv I J φ (fun y ↦ normalCovDeriv I J φ V y (Y_i y)) x e_i -
      normalCovDeriv I J φ V x (leviCivitaConnection I M Y_i x e_i))
/-- The **covariant divergence of the shape operator** $\sum_i (\nabla_{e_i} A_V)(e_i)$. -/
def shapeOperatorDiv (φ : C^∞⟮I, M; J, N⟯) (V : Π y : M, TangentSpace J (φ y)) (x : M) :
    TangentSpace I x :=
  ∑ i,
    let e_i := stdOrthonormalBasis ℝ (TangentSpace I x) i
    let Y_i := Classical.choose (exists_contMDiff_section_eq I E ∞ e_i)
    (leviCivitaConnection I M (fun y ↦ immersionShapeOperator I J φ y (V y) (Y_i y)) x e_i -
      immersionShapeOperator I J φ x (V x) (leviCivitaConnection I M Y_i x e_i))
/-- The **mean curvature vector field** $\mathbf{H}(x) = \frac{1}{m}\tau(\varphi)(x)$. -/
def meanCurvatureVector (φ : M → N) (x : M) : TangentSpace J (φ x) :=
  (Module.finrank ℝ E : ℝ)⁻¹ • tensionField I J φ x
variable {I J}
omit [I.Boundaryless] [T2Space M] in
theorem meanCurvatureVector_def (φ : M → N) (x : M) :
    meanCurvatureVector I J φ x = (Module.finrank ℝ E : ℝ)⁻¹ • tensionField I J φ x := by rfl
omit [I.Boundaryless] in
/-- The normal rough Laplacian $\Delta^\perp V(x)$ takes values in $(d\varphi_x(T_x M))^\perp$. -/
theorem normalRoughLaplacian_mem_orthogonal (φ : C^∞⟮I, M; J, N⟯)
    (V : Π y : M, TangentSpace J (φ y)) (x : M) :
    normalRoughLaplacian I J φ V x ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ :=
  Submodule.neg_mem _ (Submodule.sum_mem _ fun _ _ ↦ Submodule.sub_mem _
    (normalCovDeriv_mem_orthogonal _ _ _ _) (normalCovDeriv_mem_orthogonal _ _ _ _))

/-- **Pointwise second-covariant-derivative splitting on a smooth normal section**. -/
theorem secondCovariantDerivative_normal_eq_tangential_add_normal
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ)
    {V : Π y : M, TangentSpace J (φ y)}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)))
    (hV_norm : ∀ y : M, V y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ)
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    {Y : Π y : M, TangentSpace I y} (hY : CMDiff[U] ∞ (T% Y)) (u : TangentSpace I x) :
    pullbackSecondCovDeriv I J φ V x u (Y x) =
      -mfderiv I J φ x
          ((leviCivitaConnection I M
              (fun y ↦ immersionShapeOperator I J φ y (V y) (Y y)) x u -
              immersionShapeOperator I J φ x (V x) (leviCivitaConnection I M Y x u)) +
            immersionShapeOperator I J φ x (normalCovDeriv I J φ V x (Y x)) u) +
        ((normalCovDeriv I J φ (fun y ↦ normalCovDeriv I J φ V y (Y y)) x u -
            normalCovDeriv I J φ V x (leviCivitaConnection I M Y x u)) -
          manifoldSecondFundamentalForm I J φ x u
            (immersionShapeOperator I J φ x (V x) (Y x))) := by
  have : ContMDiffVectorBundle ∞ F ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) I :=
    ContMDiffVectorBundle.pullback F (TangentSpace J : N → Type _) I φ
  let cov := (leviCivitaConnection J N).pullback I φ
  have hcovPb := cov.contMDiffCovariantDerivativeOn_of_isOpen (n := (⊤ : ℕ∞)) hU
  let s1p : Π y : M, TangentSpace J (φ y) :=
    fun y ↦ mfderiv I J φ y (immersionShapeOperator I J φ y (V y) (Y y))
  let s1 : Π y : M, TangentSpace J (φ y) := fun y ↦ -s1p y
  let s2 : Π y : M, TangentSpace J (φ y) := fun y ↦ normalCovDeriv I J φ V y (Y y)
  have hAY := contMDiffOn_immersionShapeOperator_apply hφ hU hV.contMDiffOn hY
  have hs1p := contMDiffOn_mk_pullback_tangentMap φ hU hAY
  have hs1 : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (s1 y)) U :=
    (hs1p.const_smul_section (a := (-1 : ℝ))).congr fun y _ ↦
      congrArg (TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y)
        (neg_one_smul ℝ (s1p y)).symm
  have hs2 := contMDiffOn_normalCovDeriv_apply hφ hU hV.contMDiffOn (fun y _ ↦ hV_norm y) hY
  have hcovVY := (hcovPb.contMDiff
    (by simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using hV.contMDiffOn)).clm_bundle_apply hY
  have hs1_d := ((hs1 x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hs1p_d := ((hs1p x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hs2_d := ((hs2 x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hsum_d := (((hs1.add_section hs2) x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt
    (by simp)
  have hcovVY_d := ((hcovVY x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hev : ∀ᶠ y in 𝓝 x, pullbackCovDeriv I J φ V y (Y y) = (s1 + s2) y :=
    Filter.Eventually.of_forall fun y ↦
      pullback_leviCivitaConnection_normal_eq_weingarten hφ
        (hV.mdifferentiable (by simp) y) (Filter.Eventually.of_forall hV_norm) (Y y)
  have hterm1 : pullbackCovDeriv I J φ (fun y ↦ pullbackCovDeriv I J φ V y (Y y)) x u =
      -pullbackCovDeriv I J φ s1p x u + pullbackCovDeriv I J φ s2 x u := by
    have h1 : pullbackCovDeriv I J φ (fun y ↦ pullbackCovDeriv I J φ V y (Y y)) x u =
        pullbackCovDeriv I J φ s1 x u + pullbackCovDeriv I J φ s2 x u :=
      congrArg (fun L ↦ (L u : TangentSpace J (φ x)))
        ((cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hcovVY_d hsum_d
          Filter.univ_mem hev).trans (cov.isCovariantDerivativeOnUniv.add hs1_d hs2_d))
    have h2 : pullbackCovDeriv I J φ s1 x u = -pullbackCovDeriv I J φ s1p x u :=
      congrArg (fun L ↦ (L u : TangentSpace J (φ x))) (cov.isCovariantDerivativeOnUniv.neg hs1p_d)
    rw [h1, h2]
  have hgauss := pullback_leviCivitaConnection_mfderiv_eq_add_manifoldSecondFundamentalForm
    (hφ.of_le (by simp)) (((hAY x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) u
  have hwein_s2 := pullback_leviCivitaConnection_normal_eq_weingarten hφ hs2_d
    (Filter.Eventually.of_forall fun y ↦ normalCovDeriv_mem_orthogonal φ V y (Y y)) u
  have hwein_nab := pullback_leviCivitaConnection_normal_eq_weingarten hφ
    (hV.mdifferentiable (by simp) x) (Filter.Eventually.of_forall hV_norm)
    (leviCivitaConnection I M Y x u)
  have hsec : pullbackSecondCovDeriv I J φ V x u (Y x) =
      pullbackCovDeriv I J φ (fun y ↦ pullbackCovDeriv I J φ V y (Y y)) x u -
        pullbackCovDeriv I J φ V x (leviCivitaConnection I M Y x u) :=
    secondCovariantDerivative_apply_of_contMDiffOn cov (leviCivitaConnection I M) hV hU hx hY u
  rw [hsec, hterm1, hgauss, hwein_s2, hwein_nab, map_add, map_sub]; abel

private theorem neg_sum_normalCovDeriv_eq_proj_sub_trace
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ)
    {V : Π y : M, TangentSpace J (φ y)}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)))
    (hV_norm : ∀ y : M, V y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ)
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    {Y : ι → Π y : M, TangentSpace I y} (hY : ∀ i, CMDiff[U] ∞ (T% (Y i)))
    (hYx : ∀ i, Y i x = b i) :
    -∑ i, (normalCovDeriv I J φ (fun y ↦ normalCovDeriv I J φ V y (Y i y)) x (b i) -
        normalCovDeriv I J φ V x (leviCivitaConnection I M (Y i) x (b i))) =
      (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ.starProjection
          (pullbackRoughLaplacian I J φ V x) -
        ∑ i, manifoldSecondFundamentalForm I J φ x
          (immersionShapeOperator I J φ x (V x) (b i)) (b i) := by
  have hφ2x : ContMDiffAt I J 2 φ x := φ.contMDiff.contMDiffAt.of_le (by simp)
  have hterm (i : ι) :
      normalCovDeriv I J φ (fun y ↦ normalCovDeriv I J φ V y (Y i y)) x (b i) -
          normalCovDeriv I J φ V x (leviCivitaConnection I M (Y i) x (b i)) =
        (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ.starProjection
            (pullbackSecondCovDeriv I J φ V x (b i) (b i)) +
          manifoldSecondFundamentalForm I J φ x
            (immersionShapeOperator I J φ x (V x) (b i)) (b i) := by
    have hraw := secondCovariantDerivative_normal_eq_tangential_add_normal hφ hV hV_norm hU hx
      (hY i) (b i)
    rw [hYx i] at hraw
    have hsplit := congrArg (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ.starProjection hraw
    rw [map_add, map_neg, starProjection_orth_mfderiv, neg_zero, zero_add, map_sub, map_sub,
      Submodule.starProjection_eq_self_iff.mpr (normalCovDeriv_mem_orthogonal _ _ _ _),
      Submodule.starProjection_eq_self_iff.mpr (normalCovDeriv_mem_orthogonal _ _ _ _),
      Submodule.starProjection_eq_self_iff.mpr
        (manifoldSecondFundamentalForm_mem_orthogonal _ _ _ _),
      manifoldSecondFundamentalForm_symm hφ2x (b i)] at hsplit
    exact eq_add_of_sub_eq hsplit.symm
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← map_sum _ _ Finset.univ,
    pullbackRoughLaplacian_eq_sum φ V x b, map_neg]; abel

/-- Basis- and extension-independence of `normalRoughLaplacian` on smooth normal sections. -/
theorem normalRoughLaplacian_eq_sum
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ)
    {V : Π y : M, TangentSpace J (φ y)}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)))
    (hV_norm : ∀ y : M, V y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ)
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    {Y : ι → Π y : M, TangentSpace I y} (hY : ∀ i, CMDiff[U] ∞ (T% (Y i)))
    (hYx : ∀ i, Y i x = b i) :
    normalRoughLaplacian I J φ V x =
      -∑ i, (normalCovDeriv I J φ (fun y ↦ normalCovDeriv I J φ V y (Y i y)) x (b i) -
        normalCovDeriv I J φ V x (leviCivitaConnection I M (Y i) x (b i))) := by
  have hφ2x : ContMDiffAt I J 2 φ x := φ.contMDiff.contMDiffAt.of_le (by simp)
  let B_II : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace J (φ x) :=
    LinearMap.mk₂ ℝ
      (fun u w ↦ manifoldSecondFundamentalForm I J φ x (immersionShapeOperator I J φ x (V x) u) w)
      (fun _ _ _ ↦ by rw [map_add, manifoldSecondFundamentalForm_add_left hφ2x])
      (fun _ _ _ ↦ by rw [map_smul, manifoldSecondFundamentalForm_smul_left hφ2x])
      (fun _ _ _ ↦ manifoldSecondFundamentalForm_add_right hφ2x _ _ _)
      (fun _ _ _ ↦ manifoldSecondFundamentalForm_smul_right hφ2x _ _ _)
  let b0 := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hL := neg_sum_normalCovDeriv_eq_proj_sub_trace hφ hV hV_norm isOpen_univ (Set.mem_univ x) b0
    (fun i ↦ (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (b0 i))).1.contMDiffOn)
    (fun i ↦ (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (b0 i))).2)
  have hR := neg_sum_normalCovDeriv_eq_proj_sub_trace hφ hV hV_norm hU hx b hY hYx
  have hsum_eq : ∑ i, B_II (b0 i) (b0 i) = ∑ i, B_II (b i) (b i) :=
    (sum_bilin_eq_canonical B_II b0).trans (sum_bilin_eq_canonical B_II b).symm
  change _ = _ at hL
  rw [show (∑ i, manifoldSecondFundamentalForm I J φ x
      (immersionShapeOperator I J φ x (V x) (b0 i)) (b0 i)) =
      ∑ i, manifoldSecondFundamentalForm I J φ x
        (immersionShapeOperator I J φ x (V x) (b i)) (b i) from hsum_eq] at hL
  exact hL.trans hR.symm

/-- **Normal component of the Jacobi operator on a smooth normal section**:
$$(J_\varphi(V)(x))^\perp = \Delta^\perp V(x)
  + \sum_i \mathrm{II}_\varphi(x)\bigl(A_{V(x)} b_i, b_i\bigr)
  - \bigl(\mathcal{R}_\varphi(x)(V(x))\bigr)^\perp.$$ -/
theorem starProjection_orthogonal_jacobiOperator_normal [T2Space N]
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ)
    {V : Π y : M, TangentSpace J (φ y)}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)))
    (hV_norm : ∀ y : M, V y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ)
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ.starProjection (jacobiOperator I J φ V x) =
      normalRoughLaplacian I J φ V x +
        ∑ i, manifoldSecondFundamentalForm I J φ x
          (immersionShapeOperator I J φ x (V x) (b i)) (b i) -
        (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ.starProjection
          (mapCurvatureOperator I J φ x (V x)) := by
  let Y : ι → Π y : M, TangentSpace I y :=
    fun i ↦ Classical.choose (exists_contMDiff_section_eq I E ∞ (b i))
  have hY : ∀ i, CMDiff[Set.univ] ∞ (T% (Y i)) := fun i ↦
    (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (b i))).1.contMDiffOn
  have hYx : ∀ i, Y i x = b i := fun i ↦
    (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (b i))).2
  rw [jacobiOperator_def, map_sub,
    normalRoughLaplacian_eq_sum hφ hV hV_norm isOpen_univ (Set.mem_univ x) b hY hYx,
    neg_sum_normalCovDeriv_eq_proj_sub_trace hφ hV hV_norm isOpen_univ (Set.mem_univ x) b hY hYx,
    sub_add_cancel]

private theorem mfderiv_sum_shapeOperatorDiv_eq_proj_sub_trace
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ)
    {V : Π y : M, TangentSpace J (φ y)}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)))
    (hV_norm : ∀ y : M, V y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ)
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    {Y : ι → Π y : M, TangentSpace I y} (hY : ∀ i, CMDiff[U] ∞ (T% (Y i)))
    (hYx : ∀ i, Y i x = b i) :
    mfderiv I J φ x (∑ i, (leviCivitaConnection I M
          (fun y ↦ immersionShapeOperator I J φ y (V y) (Y i y)) x (b i) -
        immersionShapeOperator I J φ x (V x) (leviCivitaConnection I M (Y i) x (b i)))) =
      (LinearMap.range (mfderiv I J φ x).toLinearMap).starProjection
          (pullbackRoughLaplacian I J φ V x) -
        mfderiv I J φ x
          (∑ i, immersionShapeOperator I J φ x (normalCovDeriv I J φ V x (b i)) (b i)) := by
  have hterm (i : ι) :
      mfderiv I J φ x (leviCivitaConnection I M
            (fun y ↦ immersionShapeOperator I J φ y (V y) (Y i y)) x (b i) -
          immersionShapeOperator I J φ x (V x) (leviCivitaConnection I M (Y i) x (b i))) =
        -(LinearMap.range (mfderiv I J φ x).toLinearMap).starProjection
            (pullbackSecondCovDeriv I J φ V x (b i) (b i)) -
          mfderiv I J φ x
            (immersionShapeOperator I J φ x (normalCovDeriv I J φ V x (b i)) (b i)) := by
    have hraw := secondCovariantDerivative_normal_eq_tangential_add_normal hφ hV hV_norm hU hx
      (hY i) (b i)
    rw [hYx i] at hraw
    have hsplit := congrArg (LinearMap.range (mfderiv I J φ x).toLinearMap).starProjection hraw
    have hnorm0 : (LinearMap.range (mfderiv I J φ x).toLinearMap).starProjection
        ((normalCovDeriv I J φ (fun y ↦ normalCovDeriv I J φ V y (Y i y)) x (b i) -
            normalCovDeriv I J φ V x (leviCivitaConnection I M (Y i) x (b i))) -
          manifoldSecondFundamentalForm I J φ x (b i)
            (immersionShapeOperator I J φ x (V x) (b i))) = 0 :=
      starProjection_eq_zero_of_mem_orth <| Submodule.sub_mem _
        (Submodule.sub_mem _ (normalCovDeriv_mem_orthogonal _ _ _ _)
          (normalCovDeriv_mem_orthogonal _ _ _ _))
        (manifoldSecondFundamentalForm_mem_orthogonal _ _ _ _)
    rw [map_add, hnorm0, add_zero, map_neg, starProjection_mfderiv, map_add] at hsplit
    exact eq_sub_of_add_eq (neg_eq_iff_eq_neg.mp hsplit.symm)
  rw [map_sum]; simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← map_sum _ _ Finset.univ,
    ← map_sum (mfderiv I J φ x), ← map_neg, pullbackRoughLaplacian_eq_sum φ V x b]

/-- Basis- and extension-independence of `shapeOperatorDiv` on smooth normal sections. -/
theorem shapeOperatorDiv_eq_sum
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ)
    {V : Π y : M, TangentSpace J (φ y)}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)))
    (hV_norm : ∀ y : M, V y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ)
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    {Y : ι → Π y : M, TangentSpace I y} (hY : ∀ i, CMDiff[U] ∞ (T% (Y i)))
    (hYx : ∀ i, Y i x = b i) :
    shapeOperatorDiv I J φ V x =
      ∑ i, (leviCivitaConnection I M
          (fun y ↦ immersionShapeOperator I J φ y (V y) (Y i y)) x (b i) -
        immersionShapeOperator I J φ x (V x) (leviCivitaConnection I M (Y i) x (b i))) := by
  let B_A : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    LinearMap.mk₂ ℝ
      (fun u w ↦ immersionShapeOperator I J φ x (normalCovDeriv I J φ V x w) u)
      (fun _ _ _ ↦ map_add _ _ _) (fun _ _ _ ↦ map_smul _ _ _)
      (fun _ _ _ ↦ by rw [normalCovDeriv_add_dir, immersionShapeOperator_add, LinearMap.add_apply])
      (fun _ _ _ ↦ by
        rw [normalCovDeriv_smul_dir, immersionShapeOperator_smul, LinearMap.smul_apply])
  apply hφ.mfderiv_injective x
  let b0 := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hL := mfderiv_sum_shapeOperatorDiv_eq_proj_sub_trace hφ hV hV_norm isOpen_univ
    (Set.mem_univ x) b0
    (fun i ↦ (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (b0 i))).1.contMDiffOn)
    (fun i ↦ (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (b0 i))).2)
  have hR := mfderiv_sum_shapeOperatorDiv_eq_proj_sub_trace hφ hV hV_norm hU hx b hY hYx
  have hsum_eq : ∑ i, B_A (b0 i) (b0 i) = ∑ i, B_A (b i) (b i) :=
    (sum_bilin_eq_canonical B_A b0).trans (sum_bilin_eq_canonical B_A b).symm
  rw [show (∑ i, immersionShapeOperator I J φ x (normalCovDeriv I J φ V x (b0 i)) (b0 i)) =
      ∑ i, immersionShapeOperator I J φ x (normalCovDeriv I J φ V x (b i)) (b i) from hsum_eq] at hL
  exact hL.trans hR.symm

/-- **Tangential component of the Jacobi operator on a smooth normal section**. -/
theorem starProjection_jacobiOperator_normal [T2Space N]
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ)
    {V : Π y : M, TangentSpace J (φ y)}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)))
    (hV_norm : ∀ y : M, V y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ)
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (LinearMap.range (mfderiv I J φ x).toLinearMap).starProjection (jacobiOperator I J φ V x) =
      mfderiv I J φ x
          (shapeOperatorDiv I J φ V x +
            ∑ i, immersionShapeOperator I J φ x (normalCovDeriv I J φ V x (b i)) (b i)) -
        (LinearMap.range (mfderiv I J φ x).toLinearMap).starProjection
          (mapCurvatureOperator I J φ x (V x)) := by
  let Y : ι → Π y : M, TangentSpace I y :=
    fun i ↦ Classical.choose (exists_contMDiff_section_eq I E ∞ (b i))
  have hY : ∀ i, CMDiff[Set.univ] ∞ (T% (Y i)) := fun i ↦
    (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (b i))).1.contMDiffOn
  have hYx : ∀ i, Y i x = b i := fun i ↦
    (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (b i))).2
  rw [jacobiOperator_def, map_sub, map_add,
    shapeOperatorDiv_eq_sum hφ hV hV_norm isOpen_univ (Set.mem_univ x) b hY hYx,
    mfderiv_sum_shapeOperatorDiv_eq_proj_sub_trace hφ hV hV_norm isOpen_univ (Set.mem_univ x) b
      hY hYx, sub_add_cancel]

/-- **Tangential–normal biharmonicity criterion (tension-field form)**: a smooth isometric
immersion `φ : (M, g) → (N, h)` is biharmonic at `x` iff the tangential and normal components of
its bitension field vanish. -/
theorem isBiharmonicMapAt_iff_tangential_and_normal [T2Space N] [J.Boundaryless]
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    IsBiharmonicMapAt I J φ x ↔
      (mfderiv I J φ x
          (shapeOperatorDiv I J φ (tensionField I J φ) x +
            ∑ i, immersionShapeOperator I J φ x
              (normalCovDeriv I J φ (tensionField I J φ) x (b i)) (b i)) -
        (LinearMap.range (mfderiv I J φ x).toLinearMap).starProjection
          (mapCurvatureOperator I J φ x (tensionField I J φ x)) = 0) ∧
      (normalRoughLaplacian I J φ (tensionField I J φ) x +
        ∑ i, manifoldSecondFundamentalForm I J φ x
          (immersionShapeOperator I J φ x (tensionField I J φ x) (b i)) (b i) -
        (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ.starProjection
          (mapCurvatureOperator I J φ x (tensionField I J φ x)) = 0) := by
  have hτ_smooth := contMDiff_tensionField φ φ.contMDiff
  have hτ_norm : ∀ y : M, tensionField I J φ y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ :=
    fun y ↦ tensionField_mem_orthogonal (hφ.of_le (by simp)) y
  rw [isBiharmonicMapAt_iff, bitensionField_def,
    ← starProjection_jacobiOperator_normal hφ hτ_smooth hτ_norm x b,
    ← starProjection_orthogonal_jacobiOperator_normal hφ hτ_smooth hτ_norm x b]
  refine ⟨fun h ↦ ⟨by rw [h, map_zero], by rw [h, map_zero]⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  let Kx := LinearMap.range (mfderiv I J φ x).toLinearMap
  have hsum := Kx.starProjection_add_starProjection_orthogonal
    (jacobiOperator I J φ (tensionField I J φ) x)
  rw [h1, h2, add_zero] at hsum; exact hsum.symm

/-- **Tangential–normal biharmonicity criterion (mean-curvature form)** for
$m = \dim_{\mathbb{R}} E > 0$ and $\mathbf{H} = \frac{1}{m}\tau(\varphi)$. -/
theorem isBiharmonicMapAt_iff_meanCurvature_tangential_and_normal [T2Space N] [J.Boundaryless]
    (hm : 0 < Module.finrank ℝ E)
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    IsBiharmonicMapAt I J φ x ↔
      (mfderiv I J φ x
          (shapeOperatorDiv I J φ (meanCurvatureVector I J φ) x +
            ∑ i, immersionShapeOperator I J φ x
              (normalCovDeriv I J φ (meanCurvatureVector I J φ) x (b i)) (b i)) -
        (LinearMap.range (mfderiv I J φ x).toLinearMap).starProjection
          (mapCurvatureOperator I J φ x (meanCurvatureVector I J φ x)) = 0) ∧
      (normalRoughLaplacian I J φ (meanCurvatureVector I J φ) x +
        ∑ i, manifoldSecondFundamentalForm I J φ x
          (immersionShapeOperator I J φ x (meanCurvatureVector I J φ x) (b i)) (b i) -
        (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ.starProjection
          (mapCurvatureOperator I J φ x (meanCurvatureVector I J φ x)) = 0) := by
  have hm_ne : ((Module.finrank ℝ E : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hm.ne')
  have hH_eq : meanCurvatureVector I J φ =
      ((Module.finrank ℝ E : ℝ)⁻¹) • tensionField I J φ := rfl
  have hH_smooth : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y
        (meanCurvatureVector I J φ y)) :=
    (contMDiff_tensionField φ φ.contMDiff).const_smul_section
  have hH_norm : ∀ y : M, meanCurvatureVector I J φ y ∈
      (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ := fun y ↦
    Submodule.smul_mem _ _ (tensionField_mem_orthogonal (hφ.of_le (by simp)) y)
  rw [← starProjection_jacobiOperator_normal hφ hH_smooth hH_norm x b,
    ← starProjection_orthogonal_jacobiOperator_normal hφ hH_smooth hH_norm x b,
    hH_eq, jacobiOperator_smul_const, isBiharmonicMapAt_iff, bitensionField_def]
  constructor
  · intro h; rw [h, smul_zero, map_zero, map_zero]; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    let Kx := LinearMap.range (mfderiv I J φ x).toLinearMap
    have hsum := Kx.starProjection_add_starProjection_orthogonal
      ((Module.finrank ℝ E : ℝ)⁻¹ • jacobiOperator I J φ (tensionField I J φ) x)
    rw [h1, h2, add_zero] at hsum
    exact (smul_eq_zero.mp hsum.symm).resolve_left hm_ne

/-- **Normal equation characterization of biminimal immersions**. -/
theorem isBiminimalImmersion_iff_normal [T2Space N] [J.Boundaryless]
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ) :
    IsBiminimalImmersion I J φ ↔
      ∀ x : M,
        normalRoughLaplacian I J φ (tensionField I J φ) x +
          ∑ i, manifoldSecondFundamentalForm I J φ x
            (immersionShapeOperator I J φ x (tensionField I J φ x)
              (stdOrthonormalBasis ℝ (TangentSpace I x) i))
            (stdOrthonormalBasis ℝ (TangentSpace I x) i) -
          (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ.starProjection
            (mapCurvatureOperator I J φ x (tensionField I J φ x)) = 0 := by
  have hτ_smooth := contMDiff_tensionField φ φ.contMDiff
  have hτ_norm : ∀ y : M, tensionField I J φ y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ :=
    fun y ↦ tensionField_mem_orthogonal (hφ.of_le (by simp)) y
  rw [isBiminimalImmersion_iff, and_iff_right hφ]
  refine forall_congr' fun x ↦ ?_
  rw [bitensionField_def, starProjection_orthogonal_jacobiOperator_normal hφ hτ_smooth hτ_norm x
    (stdOrthonormalBasis ℝ (TangentSpace I x))]

end ShapeAndSplitting

/-! ### 5. Concrete non-vacuity witnesses -/

section Witnesses

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The identity map on any $C^\infty$ Riemannian manifold is biharmonic. -/
theorem isBiharmonicMap_id :
    IsBiharmonicMap I I (ContMDiffMap.id : C^∞⟮I, M; I, M⟯) :=
  (isHarmonicMap_id (I := I) (M := M)).isBiharmonicMap

/-- The identity map on any boundaryless $C^\infty$ Riemannian manifold is biminimal. -/
theorem isBiminimalImmersion_id [I.Boundaryless] :
    IsBiminimalImmersion I I (ContMDiffMap.id : C^∞⟮I, M; I, M⟯) := by
  have hiso : IsIsometricImmersion I I ∞ (ContMDiffMap.id : C^∞⟮I, M; I, M⟯) := by
    refine isIsometricImmersion_iff.mpr
      ⟨contMDiff_id.isImmersion_of_leftInverse (g := id) (by simp) (fun _ ↦ mdifferentiableAt_id)
        (fun _ ↦ rfl), fun x v w ↦ ?_⟩
    change inner ℝ (mfderiv I I id x v) (mfderiv I I id x w) = inner ℝ v w
    rw [mfderiv_id]; rfl
  exact (isBiharmonicMap_id I).isBiminimalImmersion hiso

private lemma laplaceBeltrami_real_eq_deriv_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (x : ℝ) :
    laplaceBeltrami 𝓘(ℝ, ℝ) g x = deriv (deriv g) x := by
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, ℝ) x)
  rw [laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, ℝ) g x b]
  have hgrad_eq : gradient g = deriv g := funext fun y ↦ by
    have hgy : HasGradientAt g (deriv g y) y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert (hg.differentiable (by norm_num) y).hasDerivAt.hasFDerivAt using 1
      ext; simp [mul_comm]
    exact hgy.gradient
  have hg1 : ContDiff ℝ 1 (deriv g) := by
    have hco : deriv g = fun y ↦ fderiv ℝ g y (1 : ℝ) := funext fun y ↦ by
      rw [(hg.differentiable (by norm_num) y).hasDerivAt.hasFDerivAt.fderiv]; simp
    rw [hco]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
      (hg.fderiv_right (m := 1) (by norm_num))
  have hgrad : DifferentiableAt ℝ (gradient g) x := by
    rw [hgrad_eq]; exact hg1.differentiable (by norm_num) x
  have hf1 : fderiv ℝ g = fun y ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv g y) :=
    funext fun y ↦ (hg.differentiable (by norm_num) y).hasDerivAt.hasFDerivAt.fderiv
  have hf2 : HasFDerivAt (fun y ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv g y))
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).comp
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (deriv g) x))) x :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).hasFDerivAt.comp x
      ((hg1.differentiable (by norm_num) x).hasDerivAt).hasFDerivAt
  have hterm (i) : hessian 𝓘(ℝ, ℝ) g x (b i) (b i) = deriv (deriv g) x := by
    rw [hessian_eq_iteratedFDeriv_model_space hgrad, iteratedFDeriv_two_apply]
    let v : ℝ := b i
    have hv_sq : v * v = 1 := by
      have hn : inner ℝ (b i) (b i) = 1 := by
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
      exact hn
    change fderiv ℝ (fderiv ℝ g) x v v = deriv (deriv g) x
    rw [hf1, hf2.fderiv]
    change v * (v * deriv (deriv g) x) = deriv (deriv g) x
    rw [← mul_assoc, hv_sq, one_mul]
  have hcard : Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℝ) x) = 1 := by
    change Module.finrank ℝ ℝ = 1; simp
  simp [hterm, hcard]

private lemma pullbackCovDeriv_const_real (φ : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (a z : ℝ)
    (u : TangentSpace 𝓘(ℝ, ℝ) z) :
    pullbackCovDeriv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ (fun _ : ℝ ↦ (a : ℝ)) z u = 0 := by
  let C : Π y : ℝ, TangentSpace 𝓘(ℝ, ℝ) y := fun _ ↦ a
  have hC : MDiffAt (T% C) (φ z) :=
    ((contMDiffAt_vectorSpace_iff_contDiffAt (n := (1 : ℕ∞ω))
      (V := fun _ : ℝ ↦ a)).2 contDiffAt_const).mdifferentiableAt one_ne_zero
  change ((leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).pullback 𝓘(ℝ, ℝ) φ) (fun y ↦ C (φ y)) z u = 0
  rw [pullback_comp_apply (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ) φ
    (φ.contMDiff.mdifferentiable (by simp) z) hC u]
  simp [C, leviCivitaConnection_const_model_space]; rfl

private lemma pullbackRoughLaplacian_const_real (φ : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (a x : ℝ) :
    pullbackRoughLaplacian 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ (fun _ : ℝ ↦ (a : ℝ)) x = 0 := by
  let cov := (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).pullback 𝓘(ℝ, ℝ) φ
  let Cpb (c : ℝ) : Π y : ℝ, ((φ : ℝ → ℝ) *ᵖ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)) y := fun _ ↦ c
  have hCsmooth : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun y : ℝ ↦ TotalSpace.mk' ℝ y (Cpb a y)) :=
    (Bundle.Pullback.contMDiff_iff φ φ.contMDiff).mpr
      ⟨contMDiff_id, ((contMDiff_vectorSpace_iff_contDiff (V := fun _ : ℝ ↦ a)).2
        contDiff_const).comp φ.contMDiff⟩
  have hcovC (c z : ℝ) : cov (Cpb c) z = 0 :=
    ContinuousLinearMap.ext fun u ↦ pullbackCovDeriv_const_real φ c z u
  have hsec : cov.secondCovariantDerivative (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ) (Cpb a) x = 0 := by
    refine ((eq_secondCovariantDerivative_iff cov (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ) hCsmooth x
      0).2 fun Y _ u ↦ ?_).symm
    simp only [hcovC, zero_apply, LinearMap.zero_apply, sub_zero]
    exact (pullbackCovDeriv_const_real φ 0 x u).symm
  change cov.roughLaplacian (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ) (Cpb a) x = 0
  rw [cov.roughLaplacian_eq_sum _ _ _ (stdOrthonormalBasis ℝ _), hsec]; simp

private lemma mapCurvatureOperator_real_eq_zero (φ : ℝ → ℝ) (x : ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ) (φ x)) : mapCurvatureOperator 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ x v = 0 := by
  rw [mapCurvatureOperator_eq_sum _ _ _ (stdOrthonormalBasis ℝ _)]
  refine Finset.sum_eq_zero fun _ _ ↦ ?_
  rw [curvatureTensor_eq_zero_of_finrank_le_one (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ) (φ x)
    (by change Module.finrank ℝ ℝ ≤ 1; simp)]; rfl

/-- **Positive proper-biharmonic witness on `ℝ`**: $f(x) = x^2$ is proper biharmonic. -/
theorem isProperBiharmonicMap_sq_real :
    IsProperBiharmonicMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (⟨fun x : ℝ ↦ x ^ 2, (contDiff_id.pow 2).contMDiff⟩ : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) := by
  set f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨fun x ↦ x ^ 2, (contDiff_id.pow 2).contMDiff⟩
  have hsq : (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ ‖x‖ ^ 2 := funext fun x ↦ by simp
  have hτ (x : ℝ) : tensionField 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f x = (2 : ℝ) := by
    have hsc := tensionField_scalar (I := 𝓘(ℝ, ℝ)) (f := (f : ℝ → ℝ)) (x := x)
      (f.contMDiff.contMDiffAt.of_le (by simp))
    have hlap : laplaceBeltrami 𝓘(ℝ, ℝ) f x = 2 := by simp [f, hsq, laplaceBeltrami_norm_sq]
    rwa [hlap] at hsc
  refine ⟨fun x ↦ ?_, fun hharm ↦ ?_⟩
  · rw [bitensionField_def, jacobiOperator_def, mapCurvatureOperator_real_eq_zero, sub_zero]
    rw [show tensionField 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f = fun _ : ℝ ↦ (2 : ℝ) from funext hτ]
    exact pullbackRoughLaplacian_const_real f 2 x
  · have h2 : (2 : ℝ) = 0 := (hτ 0).symm.trans ((isHarmonicMap_iff.mp hharm).2 0); norm_num at h2

/-- **Negative non-biharmonic witness on `ℝ`**: $g(x) = x^4$ is not biharmonic. -/
theorem not_isBiharmonicMap_pow_four_real :
    ¬IsBiharmonicMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (⟨fun x : ℝ ↦ x ^ 4, (contDiff_id.pow 4).contMDiff⟩ : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) := by
  set g : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨fun x ↦ x ^ 4, (contDiff_id.pow 4).contMDiff⟩
  let h : ℝ → ℝ := fun x ↦ 12 * x ^ 2
  have hh_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ h := (contDiff_const.mul (contDiff_id.pow 2)).contMDiff
  have hd1 : deriv (fun x : ℝ ↦ x ^ 4) = fun x ↦ 4 * x ^ 3 :=
    funext fun x ↦ ((hasDerivAt_pow 4 x).deriv).trans (by norm_num)
  have hd2 : deriv (fun x : ℝ ↦ 4 * x ^ 3) = h := funext fun x ↦
    (((hasDerivAt_pow 3 x).const_mul 4).deriv).trans (by ring)
  have hτ (x : ℝ) : tensionField 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g x = h x := by
    have hsc := tensionField_scalar (I := 𝓘(ℝ, ℝ)) (f := (g : ℝ → ℝ)) (x := x)
      (g.contMDiff.contMDiffAt.of_le (by simp))
    have hpow : ContDiff ℝ 2 (fun y : ℝ ↦ y ^ 4) := contDiff_id.pow 4
    have hlap : laplaceBeltrami 𝓘(ℝ, ℝ) g x = h x := by
      change laplaceBeltrami 𝓘(ℝ, ℝ) (fun y : ℝ ↦ y ^ 4) x = h x
      rw [laplaceBeltrami_real_eq_deriv_deriv hpow x, hd1, hd2]
    rwa [hlap] at hsc
  let C1 : Π y : ℝ, TangentSpace 𝓘(ℝ, ℝ) (g y) := fun _ ↦ (1 : ℝ)
  have hC1_smooth : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun y : ℝ ↦ TotalSpace.mk' ℝ (E := (g : ℝ → ℝ) *ᵖ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)) y
        (C1 y)) :=
    (Bundle.Pullback.contMDiff_iff g g.contMDiff).mpr
      ⟨contMDiff_id, ((contMDiff_vectorSpace_iff_contDiff (V := fun _ : ℝ ↦ (1 : ℝ))).2
        contDiff_const).comp g.contMDiff⟩
  have hτ_eq : tensionField 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g = h • C1 := funext fun y ↦ by
    change tensionField 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g y = h y • (1 : ℝ); rw [hτ y, smul_eq_mul, mul_one]
  have hlap_h : laplaceBeltrami 𝓘(ℝ, ℝ) h 0 = 24 := by
    have hh_cd : ContDiff ℝ 2 h := contDiff_const.mul (contDiff_id.pow 2)
    rw [laplaceBeltrami_real_eq_deriv_deriv hh_cd 0,
      show deriv h = fun x ↦ 24 * x from
        funext fun x ↦ (((hasDerivAt_pow 2 x).const_mul 12).deriv).trans (by ring)]
    have h0 := ((hasDerivAt_id (0 : ℝ)).const_mul 24).deriv
    change deriv (fun x : ℝ ↦ 24 * x) 0 = 24 * 1 at h0; linarith
  intro hbi; have h0 := hbi 0
  rw [bitensionField_def, hτ_eq, jacobiOperator_smul g hh_smooth hC1_smooth 0,
    jacobiOperator_def, pullbackRoughLaplacian_const_real g 1 0,
    mapCurvatureOperator_real_eq_zero, sub_zero, smul_zero, pullbackCovDeriv_const_real g 1 0,
    smul_zero, sub_zero, zero_sub, hlap_h] at h0
  have h24 : -((24 : ℝ) * 1) = 0 := h0; norm_num at h24
end Witnesses
end TauCeti.Manifold

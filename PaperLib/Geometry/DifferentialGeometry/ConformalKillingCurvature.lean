module

public import PaperLib.Geometry.DifferentialGeometry.ConformalKilling
public import PaperLib.Geometry.DifferentialGeometry.RicciSolitonCalculus
public import PaperLib.Geometry.Riemannian.CurvatureDecomposition
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom

import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Bochner.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Hessian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Curvature Identities for Conformal Killing Vector Fields and Bochner–Rellich–Pohozaev Calculus

This module develops the skew-symmetric covariant derivative endomorphism, closed conformal vector
fields, Yano's conformal Lie–Ricci formula, the conformal-factor Laplacian and Einstein–Obata
equations, and the Rellich–Pohozaev and third-order Bochner–conformal pointwise identities on smooth
Riemannian manifolds.

## Main declarations

- `TauCeti.Manifold.skewCovariantDeriv`, `TauCeti.Manifold.IsClosedConformalFieldWith`,
  `TauCeti.Manifold.IsClosedConformalField`, `TauCeti.Manifold.divSkewCovariantDeriv`
- `TauCeti.Manifold.IsConformalKillingFieldWith.lieDerivConnTensor_eq`,
  `TauCeti.Manifold.IsConformalKillingFieldWith.hom_skewCovariantDeriv_eq`,
  `TauCeti.Manifold.IsConformalKillingFieldWith.ricciTensor_eq`,
  `TauCeti.Manifold.IsConformalKillingFieldWith.lieDerivRicci_eq`,
  `TauCeti.Manifold.IsConformalKillingFieldWith.laplaceBeltrami_conformalFactor_eq`,
  `TauCeti.Manifold.IsConformalKillingFieldWith.divergence_divSkewCovariantDeriv_eq_zero`
- `TauCeti.Manifold.IsConformalKillingFieldWith.laplaceBeltrami_conformalFactor_of_einstein`,
  `TauCeti.Manifold.IsConformalKillingFieldWith.hessian_conformalFactor_of_einstein`
- `TauCeti.Manifold.IsConformalKillingFieldWith.divergence_rellichPohozaev`,
  `TauCeti.Manifold.IsConformalKillingFieldWith.mgradient_inner_mgradient`,
  `TauCeti.Manifold.IsConformalKillingFieldWith.laplaceBeltrami_inner_mgradient`,
  `TauCeti.Manifold.IsConformalKillingFieldWith.laplaceBeltrami_inner_mgradient_of_serrin`

## Source correspondence

- all declarations in this module.
- `skewCovariantDeriv`,
  `skewCovariantDeriv_def`, `skewCovariantDeriv_apply`, `inner_skewCovariantDeriv_left`,
  `inner_skewCovariantDeriv_right`, `inner_skewCovariantDeriv_self`, `skewCovariantDeriv_zero`,
  `IsConformalKillingFieldWith.leviCivitaConnection_eq_smul_add_skewCovariantDeriv`,
  `IsClosedConformalFieldWith`, `isClosedConformalFieldWith_iff`,
  `IsClosedConformalFieldWith.congr`, `isClosedConformalFieldWith_congr`,
  `IsClosedConformalField`, `isClosedConformalField_def`, `isClosedConformalField_iff`,
  `IsClosedConformalFieldWith.isClosedConformalField`, `IsClosedConformalField.contMDiff`
-
  `IsClosedConformalFieldWith.isConformalKillingFieldWith`,
  `IsClosedConformalField.isConformalKillingField`,
  `IsClosedConformalFieldWith.skewCovariantDeriv_eq_zero`,
  `isClosedConformalFieldWith_iff_conformal_and_skew_eq_zero`,
  `isClosedConformalFieldWith_mgradient_iff`,
  `isClosedConformalFieldWith_mgradient_iff_isConformalKillingFieldWith`,
  `contMDiff_skewCovariantDeriv`, `isClosedConformalFieldWith_model_space_iff`,
  `isClosedConformalFieldWith_euclideanRadial`, `isClosedConformalField_euclideanRadial`,
  `euclideanRotCLM`, `isConformalKillingFieldWith_euclideanRotation`,
  `isKillingField_euclideanRotation`, `isConformalKillingField_euclideanRotation`,
  `skewCovariantDeriv_euclideanRotation_ne_zero`,
  `not_isClosedConformalField_euclideanRotation`,
  `exists_isConformalKillingField_not_isClosedConformalField_euclideanSpace`
- `divSkewCovariantDeriv`,
  `divSkewCovariantDeriv_eq_sum`, `IsConformalKillingFieldWith.contMDiff_divSkewCovariantDeriv`
-
  `IsConformalKillingFieldWith.lieDerivConnTensor_eq`,
  `IsConformalKillingFieldWith.hom_skewCovariantDeriv_eq`,
  `IsConformalKillingFieldWith.ricciTensor_eq`, `IsConformalKillingFieldWith.lieDerivRicci_eq`,
  `IsConformalKillingFieldWith.laplaceBeltrami_conformalFactor_eq`,
  `IsConformalKillingFieldWith.divergence_divSkewCovariantDeriv_eq_zero`,
  `scalarCurvature_eq_of_ricciTensor_eq_finrank_sub_one_mul`,
  `IsConformalKillingFieldWith.laplaceBeltrami_conformalFactor_of_einstein`,
  `IsConformalKillingFieldWith.hessian_conformalFactor_of_einstein`
-
  `IsConformalKillingFieldWith.divergence_rellichPohozaev`,
  `IsConformalKillingFieldWith.divergence_smul_field`,
  `IsConformalKillingFieldWith.divergence_sq_smul_field`,
  `IsConformalKillingFieldWith.divergence_conformalFactor_mul_mgradient_sub`,
  `IsConformalKillingFieldWith.mgradient_inner_mgradient`,
  `IsClosedConformalFieldWith.divergence_cov_mgradient`,
  `IsConformalKillingFieldWith.laplaceBeltrami_inner_mgradient`,
  `IsConformalKillingFieldWith.laplaceBeltrami_inner_mgradient_of_serrin`

## References

* Maria Andrade, Allan Freitas, Diego A. Marín, *Rigidity results for Serrin's overdetermined
  problems in Riemannian manifolds*, arXiv:2405.17312 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bundle CovariantDerivative FiberBundle VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Skew-symmetric covariant derivative endomorphism and closed conformal vector fields -/

section SkewEndomorphismAndClosedConformal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The **skew-symmetric covariant derivative endomorphism**
$\varphi_x = \frac{1}{2}(\nabla X_x - (\nabla X_x)^\dagger)$. -/
def skewCovariantDeriv (X : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let _ := FiniteDimensional.completeSpace ℝ (TangentSpace I x)
  (1 / 2 : ℝ) • (leviCivitaConnection I M X x - (leviCivitaConnection I M X x).adjoint)

/-- Definitional unfolding of `skewCovariantDeriv`. -/
theorem skewCovariantDeriv_def (X : Π x : M, TangentSpace I x) (x : M) :
    skewCovariantDeriv I X x =
      (let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
        let _ := FiniteDimensional.completeSpace ℝ (TangentSpace I x)
        (1 / 2 : ℝ) • (leviCivitaConnection I M X x - (leviCivitaConnection I M X x).adjoint)) :=
  rfl

/-- Metric evaluation: `⟪skewCovariantDeriv I X x u, v⟫ = (1 / 2) * (⟪∇_u X, v⟫ - ⟪u, ∇_v X⟫)`. -/
@[simp, grind =]
theorem skewCovariantDeriv_apply (X : Π x : M, TangentSpace I x) (x : M)
    (u v : TangentSpace I x) :
    inner ℝ (skewCovariantDeriv I X x u) v =
      (1 / 2 : ℝ) * (inner ℝ (leviCivitaConnection I M X x u) v -
        inner ℝ u (leviCivitaConnection I M X x v)) := by
  let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let _ := FiniteDimensional.completeSpace ℝ (TangentSpace I x)
  rw [skewCovariantDeriv_def]
  simp only [smul_apply, sub_apply, real_inner_smul_left, inner_sub_left,
    ContinuousLinearMap.adjoint_inner_left]

/-- Skew-symmetry of `skewCovariantDeriv` in its left argument. -/
theorem inner_skewCovariantDeriv_left (X : Π x : M, TangentSpace I x) (x : M)
    (u v : TangentSpace I x) :
    inner ℝ (skewCovariantDeriv I X x u) v = -inner ℝ u (skewCovariantDeriv I X x v) := by
  rw [skewCovariantDeriv_apply, real_inner_comm (skewCovariantDeriv I X x v) u,
    skewCovariantDeriv_apply, real_inner_comm v, real_inner_comm u]; ring

/-- Skew-symmetry of `skewCovariantDeriv` in its right argument. -/
theorem inner_skewCovariantDeriv_right (X : Π x : M, TangentSpace I x) (x : M)
    (u v : TangentSpace I x) :
    inner ℝ u (skewCovariantDeriv I X x v) = -inner ℝ (skewCovariantDeriv I X x u) v := by
  rw [inner_skewCovariantDeriv_left, neg_neg]

/-- Diagonal pairing vanishes: `⟪φ_x u, u⟫ = 0`. -/
theorem inner_skewCovariantDeriv_self (X : Π x : M, TangentSpace I x) (x : M)
    (u : TangentSpace I x) : inner ℝ (skewCovariantDeriv I X x u) u = 0 := by
  have h := inner_skewCovariantDeriv_left X x u u
  rw [real_inner_comm (skewCovariantDeriv I X x u) u] at h; linarith

/-- The skew-symmetric covariant derivative endomorphism of `0` is `0`. -/
@[simp]
theorem skewCovariantDeriv_zero (x : M) :
    skewCovariantDeriv I (0 : Π y : M, TangentSpace I y) x = 0 := by
  ext u; apply ext_inner_right ℝ; intro v; simp [CovariantDerivative.zero]

end SkewEndomorphismAndClosedConformal

section ConformalAndClosed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- **Covariant decomposition**: `∇_v X = σ(x) v + skewCovariantDeriv I X x v`. -/
theorem IsConformalKillingFieldWith.leviCivitaConnection_eq_smul_add_skewCovariantDeriv [T2Space M]
    {σ : M → ℝ} {X : Π x : M, TangentSpace I x} (hX : IsConformalKillingFieldWith I σ X)
    (x : M) (v : TangentSpace I x) :
    leviCivitaConnection I M X x v = σ x • v + skewCovariantDeriv I X x v := by
  apply ext_inner_right ℝ; intro w
  have hc := hX.add_inner_covariantDerivative_eq
    (isMetricCompatible_leviCivitaConnection (M := M) I)
    (torsion_leviCivitaConnection_eq_zero (M := M) I) x v w
  rw [inner_add_left, real_inner_smul_left, skewCovariantDeriv_apply]; linarith

variable (I) in
/-- A **closed conformal vector field** with conformal factor `σ`: smooth `X` with `∇_v X = σ v`. -/
structure IsClosedConformalFieldWith (σ : M → ℝ) (X : Π x : M, TangentSpace I x) : Prop where
  /-- A closed conformal vector field is smooth. -/
  contMDiff : CMDiff ∞ (T% X)
  /-- `∇_v X = σ(x) v` for all `x` and `v`. -/
  leviCivitaConnection_eq : ∀ (x : M) (v : TangentSpace I x),
    leviCivitaConnection I M X x v = σ x • v

/-- Unpacked characterization of `IsClosedConformalFieldWith`. -/
@[grind =]
theorem isClosedConformalFieldWith_iff {σ : M → ℝ} {X : Π x : M, TangentSpace I x} :
    IsClosedConformalFieldWith I σ X ↔
      CMDiff ∞ (T% X) ∧ ∀ (x : M) (v : TangentSpace I x),
        leviCivitaConnection I M X x v = σ x • v :=
  ⟨fun h ↦ ⟨h.contMDiff, h.leviCivitaConnection_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Pointwise congruence of conformal factors preserves `IsClosedConformalFieldWith`. -/
theorem IsClosedConformalFieldWith.congr {σ σ' : M → ℝ} {X : Π x : M, TangentSpace I x}
    (h : IsClosedConformalFieldWith I σ X) (hσ : ∀ x, σ x = σ' x) :
    IsClosedConformalFieldWith I σ' X :=
  ⟨h.contMDiff, fun x v ↦ by rw [h.leviCivitaConnection_eq x v, hσ x]⟩

/-- Congruence equivalence for `IsClosedConformalFieldWith`. -/
theorem isClosedConformalFieldWith_congr {σ σ' : M → ℝ} {X : Π x : M, TangentSpace I x}
    (hσ : ∀ x, σ x = σ' x) :
    IsClosedConformalFieldWith I σ X ↔ IsClosedConformalFieldWith I σ' X :=
  ⟨fun h ↦ h.congr hσ, fun h ↦ h.congr fun x ↦ (hσ x).symm⟩

variable (I) in
/-- A **closed conformal vector field**: `∃ σ, IsClosedConformalFieldWith I σ X`. -/
def IsClosedConformalField (X : Π x : M, TangentSpace I x) : Prop :=
  ∃ σ : M → ℝ, IsClosedConformalFieldWith I σ X

/-- Definitional unfolding of `IsClosedConformalField`. -/
theorem isClosedConformalField_def (X : Π x : M, TangentSpace I x) :
    IsClosedConformalField I X = ∃ σ : M → ℝ, IsClosedConformalFieldWith I σ X := rfl

/-- Existential characterization of `IsClosedConformalField`. -/
@[simp, grind =]
theorem isClosedConformalField_iff {X : Π x : M, TangentSpace I x} :
    IsClosedConformalField I X ↔ ∃ σ : M → ℝ, IsClosedConformalFieldWith I σ X := Iff.rfl

/-- Forgetting the conformal factor yields `IsClosedConformalField`. -/
theorem IsClosedConformalFieldWith.isClosedConformalField {σ : M → ℝ}
    {X : Π x : M, TangentSpace I x} (h : IsClosedConformalFieldWith I σ X) :
    IsClosedConformalField I X := ⟨σ, h⟩

/-- Every closed conformal vector field is smooth. -/
theorem IsClosedConformalField.contMDiff {X : Π x : M, TangentSpace I x}
    (h : IsClosedConformalField I X) : CMDiff ∞ (T% X) :=
  let ⟨_, hσ⟩ := h; hσ.contMDiff

/-- Every closed conformal field with factor `σ` is conformal Killing with factor `σ`. -/
theorem IsClosedConformalFieldWith.isConformalKillingFieldWith [T2Space M] {σ : M → ℝ}
    {X : Π x : M, TangentSpace I x} (h : IsClosedConformalFieldWith I σ X) :
    IsConformalKillingFieldWith I σ X := by
  have hcov := isMetricCompatible_leviCivitaConnection (M := M) I
  rw [hcov.isConformalKillingFieldWith_iff (torsion_leviCivitaConnection_eq_zero (M := M) I)]
  refine ⟨h.contMDiff, fun x u v ↦ ?_⟩
  rw [h.leviCivitaConnection_eq x u, h.leviCivitaConnection_eq x v, real_inner_smul_left,
    real_inner_smul_right]; ring

/-- Every closed conformal vector field is conformal Killing. -/
theorem IsClosedConformalField.isConformalKillingField [T2Space M]
    {X : Π x : M, TangentSpace I x} (h : IsClosedConformalField I X) :
    IsConformalKillingField I X :=
  let ⟨_, hσ⟩ := h; hσ.isConformalKillingFieldWith.isConformalKillingField

/-- `skewCovariantDeriv` vanishes for a closed conformal vector field. -/
theorem IsClosedConformalFieldWith.skewCovariantDeriv_eq_zero {σ : M → ℝ}
    {X : Π x : M, TangentSpace I x} (h : IsClosedConformalFieldWith I σ X) (x : M) :
    skewCovariantDeriv I X x = 0 := by
  ext u; apply ext_inner_right ℝ; intro v
  rw [skewCovariantDeriv_apply, h.leviCivitaConnection_eq x u, h.leviCivitaConnection_eq x v,
    real_inner_smul_left, real_inner_smul_right]; simp

/-- `X` is closed conformal with factor `σ` iff it is conformal Killing with `σ` and `φ = 0`. -/
theorem isClosedConformalFieldWith_iff_conformal_and_skew_eq_zero
    [T2Space M] {σ : M → ℝ} {X : Π x : M, TangentSpace I x} :
    IsClosedConformalFieldWith I σ X ↔
      IsConformalKillingFieldWith I σ X ∧ ∀ x : M, skewCovariantDeriv I X x = 0 := by
  refine ⟨fun h ↦ ⟨h.isConformalKillingFieldWith, h.skewCovariantDeriv_eq_zero⟩,
    fun ⟨hX, hφ⟩ ↦ ⟨hX.contMDiff, fun x v ↦ ?_⟩⟩
  rw [hX.leviCivitaConnection_eq_smul_add_skewCovariantDeriv x v, hφ x, zero_apply, add_zero]

end ConformalAndClosed

section ClosedConformalGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Gradient characterization**: `grad f` is closed conformal with `σ` iff `Hess f = σ g`. -/
theorem isClosedConformalFieldWith_mgradient_iff [T2Space M]
    {f σ : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    IsClosedConformalFieldWith I σ (mgradient I f) ↔
      ∀ (x : M) (u v : TangentSpace I x), hessian I f x u v = σ x * inner ℝ u v := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hf2 : ContMDiff I 𝓘(ℝ) 2 f := hf.of_le (by simp)
  rw [isClosedConformalFieldWith_iff_conformal_and_skew_eq_zero,
    isConformalKillingFieldWith_mgradient_iff hf]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun x ↦ ?_⟩⟩
  ext u; apply ext_inner_right ℝ; intro v
  rw [skewCovariantDeriv_apply, ← I.hessian_eq_inner_leviCivitaConnection_mgradient,
    real_inner_comm (leviCivitaConnection I M (mgradient I f) x v) u,
    ← I.hessian_eq_inner_leviCivitaConnection_mgradient,
    hessian_symm x hf2.contMDiffAt v u]; simp

/-- A gradient conformal Killing field is automatically closed conformal. -/
theorem isClosedConformalFieldWith_mgradient_iff_isConformalKillingFieldWith [T2Space M]
    {f σ : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    IsClosedConformalFieldWith I σ (mgradient I f) ↔
      IsConformalKillingFieldWith I σ (mgradient I f) := by
  rw [isClosedConformalFieldWith_mgradient_iff hf, isConformalKillingFieldWith_mgradient_iff hf]

end ClosedConformalGradient

section SmoothSkewAndWitnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem contMDiffAt_chartLocalFrame_self (x : M) (j : Fin (Module.finrank ℝ E)) :
    let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
    ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
      (fun y ↦ TotalSpace.mk' E y (Riemannian.Tensor.chartLocalFrame (I := I) x j y)) x := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  exact (Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I) (n := ∞) x j).contMDiffAt
    ((trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x))

/-- Smoothness of `skewCovariantDeriv I X` as a section of `Hom(TM, TM)` for smooth `X`. -/
theorem contMDiff_skewCovariantDeriv {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (skewCovariantDeriv I X x)) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  set cov := leviCivitaConnection I M
  have hcovX : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (cov X y)) := by
    rw [← contMDiffOn_univ]
    exact (inferInstance : ContMDiffCovariantDerivative cov ∞).contMDiff.contMDiff hX.contMDiffOn
  refine (contMDiff_hom_iff _).2 fun s hs x ↦ ?_
  let Φ : (y : M) → TangentSpace I y →L[ℝ] ℝ := fun y ↦
    (1 / 2 : ℝ) • (innerSL ℝ (cov X y (s y)) - (innerSL ℝ (s y)).comp (cov X y))
  have heq (y : M) :
      skewCovariantDeriv I X y (s y) = Riemannian.Tensor.rieszDual (I := I) y (Φ y) := by
    refine Riemannian.Tensor.eq_rieszDual_iff_inner_eq.mpr fun v ↦ ?_
    rw [skewCovariantDeriv_apply]; simp [Φ, cov]
  simp_rw [heq]
  refine Riemannian.Tensor.contMDiffAt_rieszDual x (mem_chart_source H x) fun j ↦ ?_
  have hf := contMDiffAt_chartLocalFrame_self (I := I) (M := M) x j
  have h1 := ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
    (b := id) ((hcovX.clm_bundle_apply hs) x) hf
  have h2 := ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
    (b := id) (hs x) ((hcovX x).clm_bundle_apply hf)
  have hΦeq : (fun y ↦ Φ y (Riemannian.Tensor.chartLocalFrame (I := I) x j y)) =
      fun y ↦ (1 / 2 : ℝ) * (inner ℝ (cov X y (s y))
        (Riemannian.Tensor.chartLocalFrame (I := I) x j y) -
        inner ℝ (s y) (cov X y (Riemannian.Tensor.chartLocalFrame (I := I) x j y))) := by
    funext y; simp [Φ]
  rw [hΦeq]; exact contMDiffAt_const.mul (h1.sub h2)

/-- Characterization of closed conformal vector fields on a flat inner-product space `F`. -/
theorem isClosedConformalFieldWith_model_space_iff
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {σ : F → ℝ} {V : ∀ y : F, TangentSpace 𝓘(ℝ, F) y} :
    IsClosedConformalFieldWith 𝓘(ℝ, F) σ V ↔
      ContDiff ℝ ∞ (fun y ↦ tangentSpaceCastModel 𝓘(ℝ, F) y (V y)) ∧
        ∀ x u : F, fderiv ℝ (fun y ↦ tangentSpaceCastModel 𝓘(ℝ, F) y (V y)) x u = σ x • u := by
  rw [isClosedConformalFieldWith_iff]
  have hcmd : CMDiff ∞ (T% V) ↔
      ContDiff ℝ ∞ (fun y ↦ tangentSpaceCastModel 𝓘(ℝ, F) y (V y)) := by
    rw [contMDiff_vectorSpace_iff_contDiff]; rfl
  rw [hcmd]
  refine and_congr_right fun hV ↦ ⟨fun h x u ↦ ?_, fun h x v ↦ ?_⟩
  · have hu := congrArg (tangentSpaceCastModel 𝓘(ℝ, F) x)
      (h x ((tangentSpaceCastModel 𝓘(ℝ, F) x).symm u))
    have hconn := leviCivitaConnection_eq_fderiv_model_space (V := V)
      (hV.differentiable (by simp) x) u
    change NormedSpace.fromTangentSpace x (leviCivitaConnection 𝓘(ℝ, F) F V x
      ((tangentSpaceCastModel 𝓘(ℝ, F) x).symm u)) = fderiv ℝ (V : F → F) x u at hconn
    change (fderiv ℝ (V : F → F) x) u = σ x • u
    rw [← hconn]; simpa [NormedSpace.fromTangentSpace] using hu
  · have hconn := leviCivitaConnection_eq_fderiv_model_space (V := V)
      (hV.differentiable (by simp) x) (tangentSpaceCastModel 𝓘(ℝ, F) x v)
    rw [ContinuousLinearEquiv.symm_apply_apply] at hconn
    apply (tangentSpaceCastModel 𝓘(ℝ, F) x).injective
    change NormedSpace.fromTangentSpace x (leviCivitaConnection 𝓘(ℝ, F) F V x v) =
      tangentSpaceCastModel 𝓘(ℝ, F) x (σ x • v)
    rw [map_smul]; exact hconn.trans (h x (tangentSpaceCastModel 𝓘(ℝ, F) x v))

/-- Positive witness: `X(x) = x` on `EuclideanSpace ℝ (Fin 2)` is closed conformal with `σ = 1`. -/
theorem isClosedConformalFieldWith_euclideanRadial :
    IsClosedConformalFieldWith 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm x) := by
  rw [isClosedConformalFieldWith_model_space_iff]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨contDiff_id, fun x u ↦ by simp⟩

/-- Positive witness: `X(x) = x` on `EuclideanSpace ℝ (Fin 2)` is closed conformal. -/
theorem isClosedConformalField_euclideanRadial :
    IsClosedConformalField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm x) :=
  isClosedConformalFieldWith_euclideanRadial.isClosedConformalField

/-- The skew-adjoint 90-degree rotation `(x₀, x₁) ↦ (-x₁, x₀)` on `EuclideanSpace ℝ (Fin 2)`. -/
def euclideanRotCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  -(EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 2) 1) +
    (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 2) 1)

/-- The rotational field on `EuclideanSpace ℝ (Fin 2)` is conformal Killing with factor `0`. -/
theorem isConformalKillingFieldWith_euclideanRotation :
    IsConformalKillingFieldWith 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm (euclideanRotCLM x)) := by
  rw [isConformalKillingFieldWith_model_space_iff]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨euclideanRotCLM.contDiff, fun x u ↦ ?_⟩
  rw [euclideanRotCLM.fderiv, Pi.zero_apply, zero_mul]
  simp only [euclideanRotCLM, add_apply, neg_apply, ContinuousLinearMap.smulRight_apply,
    inner_add_left, inner_neg_left, real_inner_smul_left, EuclideanSpace.inner_single_left,
    Fin.isValue, conj_trivial, one_mul]
  change -(u 1 * u 0) + u 0 * u 1 = 0; ring

/-- The rotational vector field on `EuclideanSpace ℝ (Fin 2)` is a Killing vector field. -/
theorem isKillingField_euclideanRotation :
    IsKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm (euclideanRotCLM x)) :=
  isConformalKillingFieldWith_zero_iff.1 isConformalKillingFieldWith_euclideanRotation

/-- The rotational vector field on `EuclideanSpace ℝ (Fin 2)` is conformal Killing. -/
theorem isConformalKillingField_euclideanRotation :
    IsConformalKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm (euclideanRotCLM x)) :=
  isConformalKillingFieldWith_euclideanRotation.isConformalKillingField

/-- `skewCovariantDeriv` of the Euclidean rotational Killing field is nonzero at `0`. -/
theorem skewCovariantDeriv_euclideanRotation_ne_zero :
    skewCovariantDeriv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm
          (euclideanRotCLM x)) 0 ≠ 0 := by
  let F := EuclideanSpace ℝ (Fin 2)
  let V : Π x : F, TangentSpace 𝓘(ℝ, F) x :=
    fun x ↦ (tangentSpaceCastModel 𝓘(ℝ, F) x).symm (euclideanRotCLM x)
  intro hzero
  have hV := isConformalKillingFieldWith_euclideanRotation
    |>.leviCivitaConnection_eq_smul_add_skewCovariantDeriv 0
      ((tangentSpaceCastModel 𝓘(ℝ, F) 0).symm (EuclideanSpace.single 0 1))
  rw [hzero, zero_apply, Pi.zero_apply, zero_smul, zero_add] at hV
  have hconn := leviCivitaConnection_eq_fderiv_model_space (V := V)
    (x := (0 : F)) euclideanRotCLM.differentiableAt (EuclideanSpace.single (0 : Fin 2) 1)
  have hfderiv : fderiv ℝ (fun y : F ↦ V y) 0 = euclideanRotCLM :=
    euclideanRotCLM.hasFDerivAt.fderiv
  have hV0 : leviCivitaConnection 𝓘(ℝ, F) F V 0
      ((tangentSpaceCastModel 𝓘(ℝ, F) 0).symm (EuclideanSpace.single 0 1)) = 0 := hV
  rw [hV0, map_zero] at hconn
  have hconn' : (0 : F) = euclideanRotCLM (EuclideanSpace.single (0 : Fin 2) 1) := by
    simpa [NormedSpace.fromTangentSpace, V, hfderiv] using hconn
  have h01 : euclideanRotCLM (EuclideanSpace.single (0 : Fin 2) 1) =
      EuclideanSpace.single (1 : Fin 2) 1 := by
    ext i; fin_cases i <;> simp [euclideanRotCLM]
  rw [h01] at hconn'
  have h1 := congrFun (congrArg (fun v : F ↦ (v : Fin 2 → ℝ)) hconn') 1
  simp at h1

/-- Negative witness: the Euclidean rotational Killing field is NOT closed conformal. -/
theorem not_isClosedConformalField_euclideanRotation :
    ¬ IsClosedConformalField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm (euclideanRotCLM x)) := by
  rintro ⟨σ, hσ⟩
  exact skewCovariantDeriv_euclideanRotation_ne_zero (hσ.skewCovariantDeriv_eq_zero 0)

/-- Separation witness: there is a conformal Killing field on `ℝ²` that is not closed conformal. -/
theorem exists_isConformalKillingField_not_isClosedConformalField_euclideanSpace :
    ∃ X : Π x : EuclideanSpace ℝ (Fin 2), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x,
      IsConformalKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) X ∧
        ¬ IsClosedConformalField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) X :=
  ⟨_, isConformalKillingField_euclideanRotation, not_isClosedConformalField_euclideanRotation⟩

end SmoothSkewAndWitnesses

/-! ### 2. Curvature identities, Yano's Lie–Ricci formula, and conformal factor Laplacian -/

section Helpers

private theorem subsingleton_of_finrank_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (hdim : Module.finrank ℝ E = 0) (x : M) : Subsingleton (TangentSpace I x) :=
  Module.finrank_zero_iff.mp (by rw [TauCeti.finrank_tangentSpace, hdim])

private theorem laplaceBeltrami_eq_zero_of_finrank_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (hdim : Module.finrank ℝ E = 0) (f : M → ℝ) (x : M) : laplaceBeltrami I f x = 0 := by
  have hsub := subsingleton_of_finrank_eq_zero I hdim x
  have hb := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [laplaceBeltrami_eq_sum_hessian I f x hb]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hsub.elim (hb i) 0]; simp

private theorem divergence_eq_zero_of_finrank_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (hdim : Module.finrank ℝ E = 0) (V : Π y : M, TangentSpace I y) (x : M) :
    divergence I V x = 0 := by
  have hsub := subsingleton_of_finrank_eq_zero I hdim x
  have hb := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [divergence_eq_sum_inner I V x hb]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hsub.elim (hb i) 0]; simp

private theorem mvfderiv_mul_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {f g : M → ℝ} {x : M} (hf : MDiffAt f x) (hg : MDiffAt g x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ f y * g y) x v =
      f x * mvfderiv I g x v + g x * mvfderiv I f x v := by
  have h := mvfderiv_fun_mul hf hg
  have hv := congrArg (fun L ↦ L v) h
  simpa only [add_apply, smul_apply, smul_eq_mul] using hv

private theorem mvfderiv_const_mul_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (c : ℝ) {f : M → ℝ} {x : M} (hf : MDiffAt f x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ c * f y) x v = c * mvfderiv I f x v := by
  rw [mvfderiv_mul_apply mdifferentiableAt_const hf v, mvfderiv_const, zero_apply, mul_zero,
    add_zero]

private theorem mdifferentiableAt_sub_section
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F G : Π y : M, TangentSpace I y} {x : M}
    (hF : MDiffAt (T% F) x) (hG : MDiffAt (T% G) x) : MDiffAt (T% (F - G)) x := by
  rw [sub_eq_add_neg]; exact mdifferentiableAt_add_section hF (mdifferentiableAt_neg_section hG)

private theorem divergence_sub_section
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {F G : Π y : M, TangentSpace I y} {x : M}
    (hF : MDiffAt (T% F) x) (hG : MDiffAt (T% G) x) :
    divergence I (F - G) x = divergence I F x - divergence I G x := by
  rw [sub_eq_add_neg, divergence_add I F (-G) x hF (mdifferentiableAt_neg_section hG),
    ← neg_one_smul ℝ G, divergence_smul I (-1) G x hG]; ring

private theorem sum_inner_skew_mul_symm {ι : Type*} [Fintype ι] {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (b : ι → W)
    {φ : W → W} (hφ : ∀ u v, inner ℝ (φ u) v = -inner ℝ u (φ v))
    {S : W → W → ℝ} (hS : ∀ u v, S u v = S v u) :
    ∑ i, ∑ j, inner ℝ (φ (b i)) (b j) * S (b j) (b i) = 0 := by
  have hneg : ∑ i, ∑ j, inner ℝ (φ (b i)) (b j) * S (b j) (b i) =
      -(∑ i, ∑ j, inner ℝ (φ (b i)) (b j) * S (b j) (b i)) := by
    calc ∑ i, ∑ j, inner ℝ (φ (b i)) (b j) * S (b j) (b i)
        = ∑ j, ∑ i, inner ℝ (φ (b i)) (b j) * S (b j) (b i) := Finset.sum_comm
      _ = ∑ j, ∑ i, -(inner ℝ (φ (b j)) (b i) * S (b i) (b j)) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hφ (b i) (b j), real_inner_comm (φ (b j)) (b i), hS (b j) (b i)]; ring
      _ = -(∑ i, ∑ j, inner ℝ (φ (b i)) (b j) * S (b j) (b i)) := by
          simp only [Finset.sum_neg_distrib]
  linarith

end Helpers

section CurvatureAndYano

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem sum_ricciTensor_skewCovariantDeriv_self_eq_zero
    (X : Π x : M, TangentSpace I x) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, (leviCivitaConnection I M).ricciTensor x
        (skewCovariantDeriv I X x (b i)) (b i) = 0 := by
  set cov := leviCivitaConnection I M
  have hcov := isMetricCompatible_leviCivitaConnection (M := M) I
  have ht := torsion_leviCivitaConnection_eq_zero (M := M) I
  have hexp (i) : cov.ricciTensor x (skewCovariantDeriv I X x (b i)) (b i) =
      ∑ j, inner ℝ (skewCovariantDeriv I X x (b i)) (b j) * cov.ricciTensor x (b j) (b i) := by
    conv_lhs => rw [← b.sum_repr' (skewCovariantDeriv I X x (b i))]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      real_inner_comm (skewCovariantDeriv I X x (b i)) (b _)]
  rw [Finset.sum_congr rfl fun i _ ↦ hexp i]
  exact sum_inner_skew_mul_symm b (inner_skewCovariantDeriv_left X x)
    (IsMetricCompatible.ricciTensor_comm (cov := cov) hcov ht x)

private theorem derivBilinearTensor_lieDerivMetric_conformal
    {σ : M → ℝ} {X : Π x : M, TangentSpace I x}
    (hX : IsConformalKillingFieldWith I σ X) (hdim : 0 < Module.finrank ℝ E)
    (x : M) (u v w : TangentSpace I x) :
    (leviCivitaConnection I M).derivBilinearTensor (lieDerivMetric I X) x u v w =
      2 * mvfderiv I σ x w * inner ℝ u v := by
  set cov := leviCivitaConnection I M
  have hcov := isMetricCompatible_leviCivitaConnection (M := M) I
  have hσd : MDiffAt σ x := (hX.contMDiff_conformalFactor hdim).mdifferentiableAt (by simp)
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hUd : MDiffAt (T% U) x := hU.mdifferentiableAt (by simp)
  have hVd : MDiffAt (T% V) x := hV.mdifferentiableAt (by simp)
  have hfun : (fun y ↦ lieDerivMetric I X y (U y) (V y)) =
      fun y ↦ (2 * σ y) * inner ℝ (U y) (V y) :=
    funext fun y ↦ (isConformalKillingFieldWith_iff_lieDerivMetric_eq.1 hX).2 y (U y) (V y)
  have hm := hcov.mvfderiv_inner_eq (FiberBundle.extend E w) hUd hVd
  simp only [FiberBundle.extend_apply_self] at hm
  have hd : mvfderiv I (fun y ↦ (2 * σ y) * inner ℝ (U y) (V y)) x w =
      2 * mvfderiv I σ x w * inner ℝ (U x) (V x) +
        2 * σ x * (inner ℝ (cov U x w) (V x) + inner ℝ (U x) (cov V x w)) := by
    rw [mvfderiv_mul_apply (f := fun y ↦ 2 * σ y) (g := fun y ↦ inner ℝ (U y) (V y))
        (mdifferentiableAt_const.mul hσd) (mdifferentiableAt_inner hUd hVd) w,
      mvfderiv_const_mul_apply 2 hσd w, hm]; ring
  rw [cov.derivBilinearTensor_apply
      (fun _ _ h₁ h₂ ↦ mdifferentiableAt_lieDerivMetric_apply hX.contMDiff h₁ h₂) hUd hVd w,
    hfun, hd, (isConformalKillingFieldWith_iff_lieDerivMetric_eq.1 hX).2 x (cov U x w) (V x),
    (isConformalKillingFieldWith_iff_lieDerivMetric_eq.1 hX).2 x (U x) (cov V x w)]; ring

/-- **Yano connection Lie-derivative formula**:
`(ℒ_X ∇)(u, v) = dσ_x(u) v + dσ_x(v) u - ⟪u, v⟫ grad σ(x)`. -/
theorem IsConformalKillingFieldWith.lieDerivConnTensor_eq
    {σ : M → ℝ} {X : Π x : M, TangentSpace I x} (hX : IsConformalKillingFieldWith I σ X)
    (x : M) (u v : TangentSpace I x) :
    lieDerivConnTensor I X x u v =
      mvfderiv I σ x u • v + mvfderiv I σ x v • u - inner ℝ u v • mgradient I σ x := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hzero | hdim
  · exact (subsingleton_of_finrank_eq_zero I hzero x).elim _ _
  apply ext_inner_right ℝ; intro w
  have h2 := two_mul_inner_lieDerivConnTensor hX.contMDiff x u v w
  rw [derivBilinearTensor_lieDerivMetric_conformal hX hdim x v w u,
    derivBilinearTensor_lieDerivMetric_conformal hX hdim x w u v,
    derivBilinearTensor_lieDerivMetric_conformal hX hdim x u v w] at h2
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, inner_mgradient,
    real_inner_comm u w] at h2 ⊢
  linarith

/-- **Covariant derivative of `φ`**: `(∇_u φ)(v) = R(u, X) v + ⟪grad σ, v⟫ u - ⟪u, v⟫ grad σ`. -/
theorem IsConformalKillingFieldWith.hom_skewCovariantDeriv_eq
    {σ : M → ℝ} {X : Π x : M, TangentSpace I x} (hX : IsConformalKillingFieldWith I σ X)
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).hom (leviCivitaConnection I M) (skewCovariantDeriv I X) x u v =
      (leviCivitaConnection I M).curvatureTensor x u (X x) v +
        inner ℝ (mgradient I σ x) v • u - inner ℝ u v • mgradient I σ x := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hzero | hdim
  · exact (subsingleton_of_finrank_eq_zero I hzero x).elim _ _
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  set cov := leviCivitaConnection I M
  have hσd : MDiffAt σ x := (hX.contMDiff_conformalFactor hdim).mdifferentiableAt (by simp)
  have hφd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (skewCovariantDeriv I X y)) x :=
    (contMDiff_skewCovariantDeriv hX.contMDiff).mdifferentiableAt (by simp)
  obtain ⟨V, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hVd : MDiffAt (T% V) x := hV.mdifferentiableAt (by simp)
  have hdecomp : (fun y ↦ cov X y (V y)) =
      (σ • V) + fun y ↦ skewCovariantDeriv I X y (V y) :=
    funext fun y ↦ hX.leviCivitaConnection_eq_smul_add_skewCovariantDeriv y (V y)
  have h2X : cov.secondCovariantDerivative cov X x u (V x) =
      mvfderiv I σ x u • V x + cov.hom cov (skewCovariantDeriv I X) x u (V x) := by
    rw [cov.secondCovariantDerivative_apply cov hX.contMDiff x hV u, hdecomp,
      cov.isCovariantDerivativeOnUniv.add (hσd.smul_section hVd) (hφd.clm_bundle_apply hVd),
      add_apply, cov.isCovariantDerivativeOnUniv.leibniz hVd hσd, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply,
      hX.leviCivitaConnection_eq_smul_add_skewCovariantDeriv x (cov V x u),
      hom_apply cov cov hφd hVd u]; abel
  have hL := hX.lieDerivConnTensor_eq x u (V x)
  rw [lieDerivConnTensor_def, h2X, cov.curvatureTensor_antisymm x (X x) u,
    LinearMap.neg_apply] at hL
  rw [inner_mgradient]
  calc cov.hom cov (skewCovariantDeriv I X) x u (V x)
      = (mvfderiv I σ x u • V x + cov.hom cov (skewCovariantDeriv I X) x u (V x) +
          -cov.curvatureTensor x u (X x) (V x)) -
          mvfderiv I σ x u • V x + cov.curvatureTensor x u (X x) (V x) := by abel
    _ = (mvfderiv I σ x u • V x + mvfderiv I σ x (V x) • u -
          inner ℝ u (V x) • mgradient I σ x) -
          mvfderiv I σ x u • V x + cov.curvatureTensor x u (X x) (V x) := by rw [hL]
    _ = cov.curvatureTensor x u (X x) (V x) + mvfderiv I σ x (V x) • u -
          inner ℝ u (V x) • mgradient I σ x := by abel

variable (I) in
/-- The **metric trace of $\nabla\varphi$** at $x$: $\sum_i (\nabla_{e_i} \varphi)(e_i)$. -/
def divSkewCovariantDeriv (X : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let cov := leviCivitaConnection I M
  ∑ i, cov.hom cov (skewCovariantDeriv I X) x (b i) (b i)

omit [T2Space M] in
/-- Basis-independent orthonormal-basis evaluation of `divSkewCovariantDeriv`. -/
theorem divSkewCovariantDeriv_eq_sum {ι : Type*} [Fintype ι]
    (X : Π x : M, TangentSpace I x) (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    divSkewCovariantDeriv I X x =
      ∑ i, (leviCivitaConnection I M).hom (leviCivitaConnection I M)
        (skewCovariantDeriv I X) x (b i) (b i) := by
  set cov := leviCivitaConnection I M
  apply ext_inner_right ℝ; intro w
  let B : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun u v ↦ inner ℝ (cov.hom cov (skewCovariantDeriv I X) x u v) w)
      (fun _ _ _ ↦ by simp only [map_add, add_apply, inner_add_left])
      (fun _ _ _ ↦ by simp only [map_smul, smul_apply, real_inner_smul_left, smul_eq_mul])
      (fun _ _ _ ↦ by simp only [map_add, inner_add_left])
      (fun _ _ _ ↦ by simp only [map_smul, real_inner_smul_left, smul_eq_mul])
  have h1 : inner ℝ (divSkewCovariantDeriv I X x) w = LinearMap.BilinMap.metricTrace B := by
    rw [LinearMap.BilinMap.metricTrace_eq_sum B (stdOrthonormalBasis ℝ (TangentSpace I x)),
      divSkewCovariantDeriv, sum_inner]; simp only [B, LinearMap.mk₂_apply, cov]
  have h2 : inner ℝ (∑ i, cov.hom cov (skewCovariantDeriv I X) x (b i) (b i)) w =
      LinearMap.BilinMap.metricTrace B := by
    rw [LinearMap.BilinMap.metricTrace_eq_sum B b, sum_inner]; simp only [B, LinearMap.mk₂_apply]
  exact h1.trans h2.symm

/-- **Conformal Ricci contraction**:
`Ric(X, v) = -(n - 1) ⟪grad σ, v⟫ - ⟪divSkewCovariantDeriv I X x, v⟫`. -/
theorem IsConformalKillingFieldWith.ricciTensor_eq
    {σ : M → ℝ} {X : Π x : M, TangentSpace I x} (hX : IsConformalKillingFieldWith I σ X)
    (x : M) (v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x (X x) v =
      -((Module.finrank ℝ E : ℝ) - 1) * inner ℝ (mgradient I σ x) v -
        inner ℝ (divSkewCovariantDeriv I X x) v := by
  set cov := leviCivitaConnection I M
  have hcov := isMetricCompatible_leviCivitaConnection (M := M) I
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      inner ℝ (cov.hom cov (skewCovariantDeriv I X) x (b i) (b i)) v =
        -inner ℝ (b i) (cov.curvatureTensor x (b i) (X x) v) +
          inner ℝ (mgradient I σ x) (b i) * inner ℝ (b i) v - inner ℝ (mgradient I σ x) v := by
    rw [hX.hom_skewCovariantDeriv_eq x (b i) (b i), inner_sub_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, b.inner_eq_one, one_mul,
      hcov.inner_curvatureTensor_eq_neg x (b i) (X x) (b i) v]
  have hsum : inner ℝ (divSkewCovariantDeriv I X x) v =
      -cov.ricciTensor x (X x) v -
        ((Module.finrank ℝ E : ℝ) - 1) * inner ℝ (mgradient I σ x) v := by
    rw [divSkewCovariantDeriv, sum_inner, Finset.sum_congr rfl fun i _ ↦ hterm i]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [← cov.ricciTensor_eq_sum_inner x b (X x) v, b.sum_inner_mul_inner, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, TauCeti.finrank_tangentSpace, nsmul_eq_mul]; ring
  linarith

private theorem contMDiff_rieszDual_ricciTensor_apply
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% (fun y ↦ Riemannian.Tensor.rieszDual (I := I) y
      (((leviCivitaConnection I M).ricciTensor y (X y)).toContinuousLinearMap))) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  intro y
  refine Riemannian.Tensor.contMDiffAt_rieszDual y (mem_chart_source H y) fun j ↦ ?_
  simpa [LinearMap.coe_toContinuousLinearMap'] using
    (leviCivitaConnection I M).contMDiffAt_ricciTensor_apply (hX y)
      (contMDiffAt_chartLocalFrame_self (M := M) y j)

/-- Smoothness of `divSkewCovariantDeriv I X` for a conformal Killing vector field `X`. -/
theorem IsConformalKillingFieldWith.contMDiff_divSkewCovariantDeriv
    {σ : M → ℝ} {X : Π x : M, TangentSpace I x} (hX : IsConformalKillingFieldWith I σ X) :
    CMDiff ∞ (T% (divSkewCovariantDeriv I X)) := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hzero | hdim
  · have hEq : divSkewCovariantDeriv I X = 0 := funext fun y ↦
      (subsingleton_of_finrank_eq_zero I hzero y).elim _ _
    rw [hEq]; exact contMDiff_zeroSection ℝ (TangentSpace I)
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hG : CMDiff ∞ (T% (mgradient I σ)) := contMDiff_mgradient (hX.contMDiff_conformalFactor hdim)
  let R_vec : Π y : M, TangentSpace I y := fun y ↦ Riemannian.Tensor.rieszDual (I := I) y
    (((leviCivitaConnection I M).ricciTensor y (X y)).toContinuousLinearMap)
  have hsplit : divSkewCovariantDeriv I X =
      (-((Module.finrank ℝ E : ℝ) - 1) : ℝ) • mgradient I σ - R_vec := by
    funext y; apply ext_inner_right ℝ; intro v
    have hr := hX.ricciTensor_eq y v
    simp only [Pi.sub_apply, Pi.smul_apply, inner_sub_left, real_inner_smul_left, R_vec,
      Riemannian.Tensor.inner_rieszDual, LinearMap.coe_toContinuousLinearMap']; linarith
  rw [hsplit]
  exact (contMDiff_const.smul_section hG).sub_section
    (contMDiff_rieszDual_ricciTensor_apply hX.contMDiff)

private theorem covDerivLieDerivConn_conformal
    {σ : M → ℝ} {X A B C : Π x : M, TangentSpace I x}
    (hX : IsConformalKillingFieldWith I σ X) (hdim : 0 < Module.finrank ℝ E)
    (hB : CMDiff ∞ (T% B)) (hC : CMDiff ∞ (T% C)) (x : M) :
    let cov := leviCivitaConnection I M
    covDerivLieDerivConn I X A B C x =
      hessian I σ x (A x) (B x) • C x + hessian I σ x (A x) (C x) • B x -
        inner ℝ (B x) (C x) • cov (mgradient I σ) x (A x) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  set cov := leviCivitaConnection I M
  have hcov := isMetricCompatible_leviCivitaConnection (M := M) I
  have hσ : ContMDiff I 𝓘(ℝ) ∞ σ := hX.contMDiff_conformalFactor hdim
  have hσ2 : ContMDiffAt I 𝓘(ℝ) 2 σ x := (hσ.of_le (by simp)).contMDiffAt
  have hGd : MDiffAt (T% (mgradient I σ)) x :=
    (contMDiff_mgradient (n := ∞) hσ).mdifferentiableAt (by simp)
  have hBd : MDiffAt (T% B) x := hB.mdifferentiableAt (by simp)
  have hCd : MDiffAt (T% C) x := hC.mdifferentiableAt (by simp)
  have hfun : (fun y ↦ lieDerivConnTensor I X y (B y) (C y)) =
      ((fun y ↦ mvfderiv I σ y (B y)) • C + (fun y ↦ mvfderiv I σ y (C y)) • B) -
        (fun y ↦ inner ℝ (B y) (C y)) • mgradient I σ :=
    funext fun y ↦ hX.lieDerivConnTensor_eq y (B y) (C y)
  have hfB := mdifferentiableAt_mvfderiv_apply (n := 2) hσ2 (by simp) hBd
  have hfC := mdifferentiableAt_mvfderiv_apply (n := 2) hσ2 (by simp) hCd
  have hHB := eq_add_of_sub_eq (hessian_apply_eq_mvfderiv_sub x hσ2 A B hBd).symm
  have hHC := eq_add_of_sub_eq (hessian_apply_eq_mvfderiv_sub x hσ2 A C hCd).symm
  rw [covDerivLieDerivConn_def, hfun, cov.isCovariantDerivativeOnUniv.sub
      (mdifferentiableAt_add_section (hfB.smul_section hCd) (hfC.smul_section hBd))
      ((mdifferentiableAt_inner hBd hCd).smul_section hGd),
    sub_apply, cov.isCovariantDerivativeOnUniv.add (hfB.smul_section hCd) (hfC.smul_section hBd),
    add_apply, cov.isCovariantDerivativeOnUniv.leibniz hCd hfB,
    cov.isCovariantDerivativeOnUniv.leibniz hBd hfC,
    cov.isCovariantDerivativeOnUniv.leibniz hGd (mdifferentiableAt_inner hBd hCd)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  rw [hHB, hHC, hcov.mvfderiv_inner_eq A hBd hCd,
    hX.lieDerivConnTensor_eq x (cov B x (A x)) (C x),
    hX.lieDerivConnTensor_eq x (B x) (cov C x (A x))]
  simp only [add_smul]; abel

/-- **Yano's conformal Lie–Ricci formula**:
`(ℒ_X Ric)(U, V) = -(n - 2) Hess σ(U, V) - Δσ ⟪U, V⟫`. -/
theorem IsConformalKillingFieldWith.lieDerivRicci_eq
    {σ : M → ℝ} {X U V : Π x : M, TangentSpace I x} (hX : IsConformalKillingFieldWith I σ X)
    (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V)) (x : M) :
    lieDerivRicci I X U V x =
      -((Module.finrank ℝ E : ℝ) - 2) * hessian I σ x (U x) (V x) -
        laplaceBeltrami I σ x * inner ℝ (U x) (V x) := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hzero | hdim
  · have hsub := subsingleton_of_finrank_eq_zero I hzero x
    have hb := stdOrthonormalBasis ℝ (TangentSpace I x)
    have hL0 : lieDerivRicci I X U V x = 0 := by
      rw [lieDerivRicci_eq_sum_lieDerivCurvature hX.contMDiff hU hV x hb (fun _ _ ↦ 0)
        (fun _ ↦ contMDiff_zeroSection ℝ (TangentSpace I)) (fun i ↦ (hsub.elim _ _).symm)]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hsub.elim (hb i) 0, inner_zero_right]
    rw [hL0, hsub.elim (U x) 0, laplaceBeltrami_eq_zero_of_finrank_eq_zero hzero σ x]; simp
  have hσ2 : ContMDiffAt I 𝓘(ℝ) 2 σ x :=
    ((hX.contMDiff_conformalFactor hdim).of_le (by simp)).contMDiffAt
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  choose F_ext hF_ext hF_eq using fun i ↦ FiberBundle.exists_contMDiff_section_eq I E ∞ (b i)
  rw [lieDerivRicci_eq_sum_lieDerivCurvature hX.contMDiff hU hV x b F_ext hF_ext hF_eq]
  have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      inner ℝ (lieDerivCurvature I X (F_ext i) U V x) (b i) =
        hessian I σ x (b i) (V x) * inner ℝ (U x) (b i) -
          inner ℝ (U x) (V x) * hessian I σ x (b i) (b i) -
          hessian I σ x (U x) (V x) +
          inner ℝ (b i) (V x) * hessian I σ x (U x) (b i) := by
    rw [lieDerivCurvature_eq_sub_covDerivLieDerivConn hX.contMDiff (hF_ext i) hU hV x,
      covDerivLieDerivConn_conformal hX hdim hU hV x,
      covDerivLieDerivConn_conformal hX hdim (hF_ext i) hV x, hF_eq i,
      inner_sub_left, inner_sub_left, inner_add_left, inner_sub_left, inner_add_left]
    simp only [real_inner_smul_left, ← I.hessian_eq_inner_leviCivitaConnection_mgradient]
    rw [hessian_symm x hσ2 (b i) (U x), hessian_symm x hσ2 (b i) (V x),
      hessian_symm x hσ2 (U x) (b i), b.inner_eq_one, mul_one]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hs1 : ∑ i, hessian I σ x (b i) (V x) * inner ℝ (U x) (b i) =
      hessian I σ x (V x) (U x) := by
    conv_rhs => rw [← b.sum_repr' (U x)]
    rw [I.hessian_eq_inner_leviCivitaConnection_mgradient, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_right, ← I.hessian_eq_inner_leviCivitaConnection_mgradient,
      hessian_symm x hσ2 (b i) (V x), real_inner_comm (U x) (b i), mul_comm]
  have hs2 : ∑ i, inner ℝ (b i) (V x) * hessian I σ x (U x) (b i) =
      hessian I σ x (U x) (V x) := by
    conv_rhs => rw [← b.sum_repr' (V x)]
    simp only [I.hessian_eq_inner_leviCivitaConnection_mgradient, inner_sum, real_inner_smul_right]
  rw [hs1, hs2, ← laplaceBeltrami_eq_sum_hessian I σ x b, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, TauCeti.finrank_tangentSpace, nsmul_eq_mul, hessian_symm x hσ2 (V x) (U x)]
  ring

/-- **Conformal factor Laplacian identity**: `-(n - 1) Δσ = (1 / 2) X(Scal) + σ Scal`. -/
theorem IsConformalKillingFieldWith.laplaceBeltrami_conformalFactor_eq
    {σ : M → ℝ} {X : Π x : M, TangentSpace I x} (hX : IsConformalKillingFieldWith I σ X)
    (x : M) :
    -((Module.finrank ℝ E : ℝ) - 1) * laplaceBeltrami I σ x =
      (1 / 2 : ℝ) * mvfderiv I (leviCivitaConnection I M).scalarCurvature x (X x) +
        σ x * (leviCivitaConnection I M).scalarCurvature x := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hzero | hdim
  · have hsub := subsingleton_of_finrank_eq_zero I hzero x
    have hb := stdOrthonormalBasis ℝ (TangentSpace I x)
    have hScal0 : (leviCivitaConnection I M).scalarCurvature x = 0 := by
      rw [(leviCivitaConnection I M).scalarCurvature_eq_sum x hb]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hsub.elim (hb i) 0]; simp
    rw [laplaceBeltrami_eq_zero_of_finrank_eq_zero hzero σ x, hsub.elim (X x) 0, map_zero,
      hScal0]; ring
  set cov := leviCivitaConnection I M
  have hcov := isMetricCompatible_leviCivitaConnection (M := M) I
  have ht := torsion_leviCivitaConnection_eq_zero (M := M) I
  have ht' : cov.IsTorsionFree := (isTorsionFree_iff_torsion_eq_zero cov).2 ht
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  choose F_ext hF_ext hF_eq using fun i ↦ FiberBundle.exists_contMDiff_section_eq I E ∞ (b i)
  have hYano : ∑ i, lieDerivRicci I X (F_ext i) (F_ext i) x =
      -2 * ((Module.finrank ℝ E : ℝ) - 1) * laplaceBeltrami I σ x := by
    have hterm (i) : lieDerivRicci I X (F_ext i) (F_ext i) x =
        -((Module.finrank ℝ E : ℝ) - 2) * hessian I σ x (b i) (b i) - laplaceBeltrami I σ x := by
      rw [hX.lieDerivRicci_eq (hF_ext i) (hF_ext i) x, hF_eq i, b.inner_eq_one, mul_one]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← laplaceBeltrami_eq_sum_hessian I σ x b, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, TauCeti.finrank_tangentSpace, nsmul_eq_mul]; ring
  have hLie_direct : ∑ i, lieDerivRicci I X (F_ext i) (F_ext i) x =
      mvfderiv I cov.scalarCurvature x (X x) + 2 * σ x * cov.scalarCurvature x := by
    have hterm (i) : lieDerivRicci I X (F_ext i) (F_ext i) x =
        cov.derivRicciTensor x (b i) (b i) (X x) +
          2 * σ x * cov.ricciTensor x (b i) (b i) +
          2 * cov.ricciTensor x (skewCovariantDeriv I X x (b i)) (b i) := by
      have hD := cov.derivRicciTensor_apply
        ((hF_ext i).mdifferentiableAt (by simp)) ((hF_ext i).mdifferentiableAt (by simp)) (X x)
      have hbr : VectorField.mlieBracket I X (F_ext i) x =
          cov (F_ext i) x (X x) - cov X x (F_ext i x) :=
        ((isTorsionFree_iff cov).1 ht' (hX.contMDiff.mdifferentiableAt (by simp))
          ((hF_ext i).mdifferentiableAt (by simp))).symm
      rw [lieDerivRicci_def, hbr, hF_eq i]; rw [hF_eq i] at hD
      simp only [map_sub, LinearMap.sub_apply]
      rw [IsMetricCompatible.ricciTensor_comm (cov := cov) hcov ht x (b i) (cov (F_ext i) x (X x)),
        IsMetricCompatible.ricciTensor_comm (cov := cov) hcov ht x (b i) (cov X x (b i)),
        hX.leviCivitaConnection_eq_smul_add_skewCovariantDeriv x (b i),
        map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [IsMetricCompatible.ricciTensor_comm (cov := cov) hcov ht x (b i) (cov (F_ext i) x (X x))]
        at hD
      dsimp only [cov] at hD ⊢; linarith
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hcov.sum_derivRicciTensor_self_eq_mvfderiv_scalarCurvature x b (X x),
      ← cov.scalarCurvature_eq_sum x b, sum_ricciTensor_skewCovariantDeriv_self_eq_zero X x b,
      mul_zero, add_zero]
  linarith

/-- **Divergence-free identity**: `div(divSkewCovariantDeriv I X) = 0`. -/
theorem IsConformalKillingFieldWith.divergence_divSkewCovariantDeriv_eq_zero
    {σ : M → ℝ} {X : Π x : M, TangentSpace I x} (hX : IsConformalKillingFieldWith I σ X)
    (x : M) : divergence I (divSkewCovariantDeriv I X) x = 0 := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hzero | hdim
  · exact divergence_eq_zero_of_finrank_eq_zero hzero (divSkewCovariantDeriv I X) x
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  set cov := leviCivitaConnection I M
  have hcov := isMetricCompatible_leviCivitaConnection (M := M) I
  have ht := torsion_leviCivitaConnection_eq_zero (M := M) I
  have hG : CMDiff ∞ (T% (mgradient I σ)) :=
    contMDiff_mgradient (n := ∞) (hX.contMDiff_conformalFactor hdim)
  let R_vec : Π y : M, TangentSpace I y := fun y ↦
    Riemannian.Tensor.rieszDual (I := I) y ((cov.ricciTensor y (X y)).toContinuousLinearMap)
  have hR_vec : CMDiff ∞ (T% R_vec) := contMDiff_rieszDual_ricciTensor_apply hX.contMDiff
  have hsplit : divSkewCovariantDeriv I X =
      (-((Module.finrank ℝ E : ℝ) - 1) : ℝ) • mgradient I σ - R_vec := by
    funext y; apply ext_inner_right ℝ; intro v
    have hr := hX.ricciTensor_eq y v
    simp only [Pi.sub_apply, Pi.smul_apply, inner_sub_left, real_inner_smul_left, R_vec,
      Riemannian.Tensor.inner_rieszDual, LinearMap.coe_toContinuousLinearMap']; linarith
  have hdivR : divergence I R_vec x =
      (1 / 2 : ℝ) * mvfderiv I cov.scalarCurvature x (X x) + σ x * cov.scalarCurvature x := by
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    choose F_ext hF_ext hF_eq using fun i ↦ FiberBundle.exists_contMDiff_section_eq I E ∞ (b i)
    have hterm (i) : inner ℝ (cov R_vec x (b i)) (b i) =
        cov.derivRicciTensor x (b i) (X x) (b i) +
          σ x * cov.ricciTensor x (b i) (b i) +
          cov.ricciTensor x (skewCovariantDeriv I X x (b i)) (b i) := by
      have hm := hcov.mvfderiv_inner_eq (x := x) (F_ext i)
        (hR_vec.mdifferentiableAt (by simp)) ((hF_ext i).mdifferentiableAt (by simp))
      have hpair : (fun y ↦ inner ℝ (R_vec y) (F_ext i y)) =
          fun y ↦ cov.ricciTensor y (X y) (F_ext i y) :=
        funext fun y ↦ by simp [R_vec, Riemannian.Tensor.inner_rieszDual]
      have hD := cov.derivRicciTensor_apply
        (hX.contMDiff.mdifferentiableAt (by simp)) ((hF_ext i).mdifferentiableAt (by simp)) (b i)
      dsimp only [R_vec] at hm
      rw [hpair, Riemannian.Tensor.inner_rieszDual, LinearMap.coe_toContinuousLinearMap'] at hm
      simp only [hF_eq i] at hm hD
      rw [hX.leviCivitaConnection_eq_smul_add_skewCovariantDeriv x (b i), map_add, map_smul,
        LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hD
      rw [hcov.derivRicciTensor_comm ht x (b i) (X x)]
      dsimp only [cov] at hm hD ⊢; linarith
    rw [divergence_eq_sum_inner I R_vec x b, Finset.sum_congr rfl fun i _ ↦ hterm i]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← cov.scalarCurvature_eq_sum x b, sum_ricciTensor_skewCovariantDeriv_self_eq_zero X x b,
      add_zero]
    have hbi := hcov.two_mul_sum_derivRicciTensor_eq_mvfderiv_scalarCurvature ht x b (X x); linarith
  have hGd : MDiffAt (T% (mgradient I σ)) x := hG.mdifferentiableAt (by simp)
  have hRd : MDiffAt (T% R_vec) x := hR_vec.mdifferentiableAt (by simp)
  rw [hsplit,
    divergence_sub_section (F := (-((Module.finrank ℝ E : ℝ) - 1) : ℝ) • mgradient I σ)
      (mdifferentiableAt_const.smul_section hGd) hRd,
    divergence_smul I _ (mgradient I σ) x hGd, ← laplaceBeltrami_def, hdivR,
    hX.laplaceBeltrami_conformalFactor_eq x]; ring

/-- On an Einstein manifold with `Ric = (n - 1) k g`, `Scal = n (n - 1) k`. -/
theorem scalarCurvature_eq_of_ricciTensor_eq_finrank_sub_one_mul {k : ℝ}
    (hRic : ∀ (x : M) (u v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x u v =
        ((Module.finrank ℝ E : ℝ) - 1) * k * inner ℝ u v) (x : M) :
    (leviCivitaConnection I M).scalarCurvature x =
      (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * k := by
  rw [(leviCivitaConnection I M).scalarCurvature_eq_of_ricciTensor_eq_smul_inner x
    (((Module.finrank ℝ E : ℝ) - 1) * k)]
  · rw [TauCeti.finrank_tangentSpace]; ring
  · ext u v; simpa [innerₗ_apply_apply] using hRic x u v

/-- **Einstein conformal factor eigenvalue equation**: if `Ric = (n - 1) k g` (`2 ≤ dim E`), then
`Δσ = -n k σ`. -/
theorem IsConformalKillingFieldWith.laplaceBeltrami_conformalFactor_of_einstein
    {σ : M → ℝ} {X : Π x : M, TangentSpace I x} (hX : IsConformalKillingFieldWith I σ X)
    {k : ℝ} (hdim : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ (x : M) (u v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x u v =
        ((Module.finrank ℝ E : ℝ) - 1) * k * inner ℝ u v) (x : M) :
    laplaceBeltrami I σ x = -(Module.finrank ℝ E : ℝ) * k * σ x := by
  have hScal : (leviCivitaConnection I M).scalarCurvature =
      fun _ ↦ (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * k :=
    funext (scalarCurvature_eq_of_ricciTensor_eq_finrank_sub_one_mul hRic)
  have hL := hX.laplaceBeltrami_conformalFactor_eq x
  rw [hScal, mvfderiv_const, zero_apply, mul_zero, zero_add] at hL
  have hn1 : ((Module.finrank ℝ E : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 1 < Module.finrank ℝ E)
    linarith
  exact mul_left_cancel₀ hn1 (by linarith)

/-- **Obata's Hessian equation on Einstein manifolds**: if `Ric = (n - 1) k g` (`3 ≤ dim E`), then
`Hess σ(u, v) = -k σ(x) ⟪u, v⟫` everywhere. -/
theorem IsConformalKillingFieldWith.hessian_conformalFactor_of_einstein
    {σ : M → ℝ} {X : Π x : M, TangentSpace I x} (hX : IsConformalKillingFieldWith I σ X)
    {k : ℝ} (hdim : 3 ≤ Module.finrank ℝ E)
    (hRic : ∀ (x : M) (u v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x u v =
        ((Module.finrank ℝ E : ℝ) - 1) * k * inner ℝ u v)
    (x : M) (u v : TangentSpace I x) :
    hessian I σ x u v = -k * σ x * inner ℝ u v := by
  set cov := leviCivitaConnection I M
  have hcov := isMetricCompatible_leviCivitaConnection (M := M) I
  have ht := torsion_leviCivitaConnection_eq_zero (M := M) I
  have ht' : cov.IsTorsionFree := (isTorsionFree_iff_torsion_eq_zero cov).2 ht
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hLie_einstein : lieDerivRicci I X U V x =
      2 * ((Module.finrank ℝ E : ℝ) - 1) * k * σ x * inner ℝ (U x) (V x) := by
    have hfun : (fun y ↦ cov.ricciTensor y (U y) (V y)) =
        fun y ↦ ((Module.finrank ℝ E : ℝ) - 1) * k * inner ℝ (U y) (V y) :=
      funext fun y ↦ hRic y (U y) (V y)
    have hbr {W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W)) :
        VectorField.mlieBracket I X W x = cov W x (X x) - cov X x (W x) :=
      ((isTorsionFree_iff cov).1 ht' (hX.contMDiff.mdifferentiableAt (by simp))
        (hW.mdifferentiableAt (by simp))).symm
    have hUd : MDiffAt (T% U) x := hU.mdifferentiableAt (by simp)
    have hVd : MDiffAt (T% V) x := hV.mdifferentiableAt (by simp)
    rw [lieDerivRicci_def, hfun,
      mvfderiv_const_mul_apply (((Module.finrank ℝ E : ℝ) - 1) * k)
        (mdifferentiableAt_inner hUd hVd) (X x),
      hcov.mvfderiv_inner_eq X hUd hVd, hRic x (VectorField.mlieBracket I X U x) (V x),
      hRic x (U x) (VectorField.mlieBracket I X V x), hbr hU, hbr hV,
      inner_sub_left, inner_sub_right]
    have hconf := congrArg (fun t ↦ (((Module.finrank ℝ E : ℝ) - 1) * k) * t)
      (hX.add_inner_covariantDerivative_eq hcov ht x (U x) (V x))
    dsimp only [cov] at hconf ⊢; linarith
  have hYano := hX.lieDerivRicci_eq hU hV x
  rw [hLie_einstein, hX.laplaceBeltrami_conformalFactor_of_einstein (by omega) hRic x] at hYano
  have hn2 : ((Module.finrank ℝ E : ℝ) - 2) ≠ 0 := by
    have : (2 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 2 < Module.finrank ℝ E)
    linarith
  exact mul_left_cancel₀ hn2 (by linarith)

end CurvatureAndYano

/-! ### 3. Rellich–Pohozaev and Bochner–conformal pointwise identities -/

section RellichPohozaevAndBochnerConformal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem mdifferentiableAt_mgradient_of_two {u : M → ℝ} {x : M}
    (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) : MDiffAt (T% (mgradient I u)) x := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hu1 : ContMDiffAt I 𝓘(ℝ) ((1 : ℕ∞ω) + 1) u x := by simpa only [one_add_one_eq_two] using hu
  exact (contMDiffAt_mgradient (I := I) (n := 1) hu1).mdifferentiableAt (by simp)

/-- **First-order Rellich–Pohozaev divergence identity**:
`div(⟪X, grad u⟫ grad u - (1 / 2) ‖grad u‖² X) = ⟪X, grad u⟫ Δu - ((n - 2) / 2) σ ‖grad u‖²`. -/
theorem IsConformalKillingFieldWith.divergence_rellichPohozaev [T2Space M]
    {σ : M → ℝ} {X : Π x : M, TangentSpace I x} (hX : IsConformalKillingFieldWith I σ X)
    {u : M → ℝ} {x : M} (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) :
    divergence I (fun y ↦
        inner ℝ (X y) (mgradient I u y) • mgradient I u y -
          ((1 / 2 : ℝ) * ‖mgradient I u y‖ ^ 2) • X y) x =
      inner ℝ (X x) (mgradient I u x) * laplaceBeltrami I u x -
        (((Module.finrank ℝ E : ℝ) - 2) / 2) * σ x * ‖mgradient I u x‖ ^ 2 := by
  set cov := leviCivitaConnection I M
  have hcov := isMetricCompatible_leviCivitaConnection (M := M) I
  have ht := torsion_leviCivitaConnection_eq_zero (M := M) I
  have hXd : MDiffAt (T% X) x := hX.contMDiff.mdifferentiableAt (by simp)
  have hGd : MDiffAt (T% (mgradient I u)) x := mdifferentiableAt_mgradient_of_two hu
  have hf1 : MDiffAt (fun y ↦ inner ℝ (X y) (mgradient I u y)) x := mdifferentiableAt_inner hXd hGd
  have hnorm : (fun y ↦ (1 / 2 : ℝ) * ‖mgradient I u y‖ ^ 2) =
      fun y ↦ (1 / 2 : ℝ) * inner ℝ (mgradient I u y) (mgradient I u y) :=
    funext fun y ↦ by rw [real_inner_self_eq_norm_sq]
  have hf2 : MDiffAt (fun y ↦ (1 / 2 : ℝ) * ‖mgradient I u y‖ ^ 2) x := by
    rw [hnorm]; exact mdifferentiableAt_const.mul (mdifferentiableAt_inner hGd hGd)
  have hd1 : mvfderiv I (fun y ↦ inner ℝ (X y) (mgradient I u y)) x (mgradient I u x) =
      σ x * ‖mgradient I u x‖ ^ 2 + hessian I u x (mgradient I u x) (X x) := by
    have hm := hcov.mvfderiv_inner_eq (mgradient I u) hXd hGd
    dsimp only at hm
    rw [hm, hX.inner_covariantDerivative_self hcov ht x (mgradient I u x),
      real_inner_comm (cov (mgradient I u) x (mgradient I u x)) (X x),
      ← I.hessian_eq_inner_leviCivitaConnection_mgradient]
  have hd2 : mvfderiv I (fun y ↦ (1 / 2 : ℝ) * ‖mgradient I u y‖ ^ 2) x (X x) =
      hessian I u x (X x) (mgradient I u x) := by
    have hm := hcov.mvfderiv_inner_eq X hGd hGd
    dsimp only at hm
    rw [hnorm, mvfderiv_const_mul_apply (1 / 2) (mdifferentiableAt_inner hGd hGd) (X x), hm,
      real_inner_comm (cov (mgradient I u) x (X x)) (mgradient I u x),
      ← I.hessian_eq_inner_leviCivitaConnection_mgradient]; ring
  have hsub : (fun y ↦ inner ℝ (X y) (mgradient I u y) • mgradient I u y -
        ((1 / 2 : ℝ) * ‖mgradient I u y‖ ^ 2) • X y) =
      ((fun y ↦ inner ℝ (X y) (mgradient I u y)) • mgradient I u) -
        ((fun y ↦ (1 / 2 : ℝ) * ‖mgradient I u y‖ ^ 2) • X) := rfl
  rw [hsub, divergence_sub_section (hf1.smul_section hGd) (hf2.smul_section hXd),
    divergence_smul_function I _ (mgradient I u) x hf1 hGd,
    divergence_smul_function I _ X x hf2 hXd, ← laplaceBeltrami_def, hX.divergence_eq x,
    hd1, hd2, hessian_symm x hu (mgradient I u x) (X x)]; ring

/-- Auxiliary divergence identity: `div(u • X) = n σ u + ⟪X, grad u⟫`. -/
theorem IsConformalKillingFieldWith.divergence_smul_field [T2Space M]
    {σ : M → ℝ} {X : Π x : M, TangentSpace I x} (hX : IsConformalKillingFieldWith I σ X)
    {u : M → ℝ} {x : M} (hu : MDiffAt u x) :
    divergence I (fun y ↦ u y • X y) x =
      (Module.finrank ℝ E : ℝ) * σ x * u x + inner ℝ (X x) (mgradient I u x) := by
  have hXd : MDiffAt (T% X) x := hX.contMDiff.mdifferentiableAt (by simp)
  rw [show (fun y ↦ u y • X y) = u • X from rfl,
    divergence_smul_function I u X x hu hXd, hX.divergence_eq x,
    ← inner_mgradient, real_inner_comm (X x) (mgradient I u x)]; ring

/-- Auxiliary divergence identity: `div((u²) • X) = n σ u² + 2 u ⟪X, grad u⟫`. -/
theorem IsConformalKillingFieldWith.divergence_sq_smul_field [T2Space M]
    {σ : M → ℝ} {X : Π x : M, TangentSpace I x} (hX : IsConformalKillingFieldWith I σ X)
    {u : M → ℝ} {x : M} (hu : MDiffAt u x) :
    divergence I (fun y ↦ (u y ^ 2) • X y) x =
      (Module.finrank ℝ E : ℝ) * σ x * u x ^ 2 + 2 * u x * inner ℝ (X x) (mgradient I u x) := by
  have hXd : MDiffAt (T% X) x := hX.contMDiff.mdifferentiableAt (by simp)
  have hdu2 : mvfderiv I (fun y ↦ u y ^ 2) x (X x) = 2 * u x * mvfderiv I u x (X x) := by
    rw [show (fun y ↦ u y ^ 2) = fun y ↦ u y * u y from funext fun y ↦ sq (u y),
      mvfderiv_mul_apply hu hu (X x)]; ring
  rw [show (fun y ↦ (u y ^ 2) • X y) = (fun y ↦ u y ^ 2) • X from rfl,
    divergence_smul_function I (fun y ↦ u y ^ 2) X x (hu.pow 2) hXd, hX.divergence_eq x,
    hdu2, ← inner_mgradient, real_inner_comm (X x) (mgradient I u x)]; ring

/-- Auxiliary divergence identity:
`div((σ u) • grad u - ((1 / 2) * u²) • grad σ) = σ ‖grad u‖² + σ u Δu - (1 / 2) u² Δσ`. -/
theorem IsConformalKillingFieldWith.divergence_conformalFactor_mul_mgradient_sub [T2Space M]
    {σ : M → ℝ} {X : Π x : M, TangentSpace I x} (hX : IsConformalKillingFieldWith I σ X)
    {u : M → ℝ} {x : M} (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) :
    divergence I (fun y ↦ (σ y * u y) • mgradient I u y -
        ((1 / 2 : ℝ) * u y ^ 2) • mgradient I σ y) x =
      σ x * ‖mgradient I u x‖ ^ 2 + σ x * u x * laplaceBeltrami I u x -
        (1 / 2 : ℝ) * u x ^ 2 * laplaceBeltrami I σ x := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hzero | hdim
  · have hG0 : mgradient I u x = 0 := (subsingleton_of_finrank_eq_zero I hzero x).elim _ _
    rw [divergence_eq_zero_of_finrank_eq_zero hzero _ x,
      laplaceBeltrami_eq_zero_of_finrank_eq_zero hzero u x,
      laplaceBeltrami_eq_zero_of_finrank_eq_zero hzero σ x, hG0, norm_zero]; ring
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hσ := hX.contMDiff_conformalFactor hdim
  have hσd : MDiffAt σ x := hσ.mdifferentiableAt (by simp)
  have hud : MDiffAt u x := hu.mdifferentiableAt (by simp)
  have hGu : MDiffAt (T% (mgradient I u)) x := mdifferentiableAt_mgradient_of_two hu
  have hGσ : MDiffAt (T% (mgradient I σ)) x :=
    (contMDiff_mgradient (n := ∞) hσ).mdifferentiableAt (by simp)
  have hf1 : MDiffAt (fun y ↦ σ y * u y) x := hσd.mul hud
  have hf2 : MDiffAt (fun y ↦ (1 / 2 : ℝ) * u y ^ 2) x := mdifferentiableAt_const.mul (hud.pow 2)
  have hd2 : mvfderiv I (fun y ↦ (1 / 2 : ℝ) * u y ^ 2) x (mgradient I σ x) =
      u x * inner ℝ (mgradient I u x) (mgradient I σ x) := by
    have hsq : (fun y ↦ (1 / 2 : ℝ) * u y ^ 2) = fun y ↦ (1 / 2 : ℝ) * (u y * u y) :=
      funext fun y ↦ by rw [sq]
    rw [hsq, mvfderiv_const_mul_apply (1 / 2) (f := fun y ↦ u y * u y) (hud.mul hud)
        (mgradient I σ x),
      mvfderiv_mul_apply hud hud (mgradient I σ x), ← inner_mgradient]; ring
  have hsub : (fun y ↦ (σ y * u y) • mgradient I u y -
        ((1 / 2 : ℝ) * u y ^ 2) • mgradient I σ y) =
      ((fun y ↦ σ y * u y) • mgradient I u) -
        ((fun y ↦ (1 / 2 : ℝ) * u y ^ 2) • mgradient I σ) := rfl
  rw [hsub, divergence_sub_section (hf1.smul_section hGu) (hf2.smul_section hGσ),
    divergence_smul_function I _ (mgradient I u) x hf1 hGu,
    divergence_smul_function I _ (mgradient I σ) x hf2 hGσ,
    mvfderiv_mul_apply hσd hud (mgradient I u x), ← laplaceBeltrami_def, ← laplaceBeltrami_def,
    ← inner_mgradient, ← inner_mgradient, real_inner_self_eq_norm_sq, hd2,
    real_inner_comm (mgradient I u x) (mgradient I σ x)]; ring

/-- **Gradient of `⟪X, grad u⟫`**:
`grad ⟪X, grad u⟫(x) = (2 σ(x)) • grad u(x) - ∇_{grad u} X + ∇_X (grad u)`. -/
theorem IsConformalKillingFieldWith.mgradient_inner_mgradient [T2Space M]
    {σ : M → ℝ} {X : Π x : M, TangentSpace I x} (hX : IsConformalKillingFieldWith I σ X)
    {u : M → ℝ} {x : M} (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) :
    mgradient I (fun y ↦ inner ℝ (X y) (mgradient I u y)) x =
      (2 * σ x) • mgradient I u x -
        leviCivitaConnection I M X x (mgradient I u x) +
        leviCivitaConnection I M (mgradient I u) x (X x) := by
  set cov := leviCivitaConnection I M
  have hcov := isMetricCompatible_leviCivitaConnection (M := M) I
  have ht := torsion_leviCivitaConnection_eq_zero (M := M) I
  have hXd : MDiffAt (T% X) x := hX.contMDiff.mdifferentiableAt (by simp)
  have hGd : MDiffAt (T% (mgradient I u)) x := mdifferentiableAt_mgradient_of_two hu
  apply ext_inner_right ℝ; intro v
  have hm := hcov.mvfderiv_inner_eq (FiberBundle.extend E v) hXd hGd
  simp only [FiberBundle.extend_apply_self] at hm
  have hconf := hX.add_inner_covariantDerivative_eq hcov ht x v (mgradient I u x)
  have hhess : inner ℝ (X x) (cov (mgradient I u) x v) =
      inner ℝ (cov (mgradient I u) x (X x)) v := by
    rw [real_inner_comm (cov (mgradient I u) x v) (X x),
      ← I.hessian_eq_inner_leviCivitaConnection_mgradient,
      hessian_symm x hu v (X x), I.hessian_eq_inner_leviCivitaConnection_mgradient]
  rw [real_inner_comm (cov X x (mgradient I u x)) v,
    real_inner_comm (mgradient I u x) v] at hconf
  rw [inner_mgradient, hm, inner_add_left, inner_sub_left, real_inner_smul_left, hhess]
  dsimp only [cov] at hconf ⊢; linarith

/-- **Closed conformal divergence of `∇_{grad u} X`**:
`div(∇_{grad u} X)(x) = ⟪grad σ(x), grad u(x)⟫ + σ(x) Δu(x)`. -/
theorem IsClosedConformalFieldWith.divergence_cov_mgradient [T2Space M]
    {σ : M → ℝ} {X : Π x : M, TangentSpace I x} (hX : IsClosedConformalFieldWith I σ X)
    {u : M → ℝ} {x : M} (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) :
    divergence I (fun y ↦ leviCivitaConnection I M X y (mgradient I u y)) x =
      inner ℝ (mgradient I σ x) (mgradient I u x) + σ x * laplaceBeltrami I u x := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hzero | hdim
  · have hG0 : mgradient I u x = 0 := (subsingleton_of_finrank_eq_zero I hzero x).elim _ _
    rw [divergence_eq_zero_of_finrank_eq_zero hzero _ x,
      laplaceBeltrami_eq_zero_of_finrank_eq_zero hzero u x, hG0, inner_zero_right, mul_zero,
      add_zero]
  have hσ := hX.isConformalKillingFieldWith.contMDiff_conformalFactor hdim
  have hσd : MDiffAt σ x := hσ.mdifferentiableAt (by simp)
  have hGd : MDiffAt (T% (mgradient I u)) x := mdifferentiableAt_mgradient_of_two hu
  have hfun : (fun y ↦ leviCivitaConnection I M X y (mgradient I u y)) = σ • mgradient I u :=
    funext fun y ↦ hX.leviCivitaConnection_eq y (mgradient I u y)
  rw [hfun, divergence_smul_function I σ (mgradient I u) x hσd hGd, ← laplaceBeltrami_def,
    ← inner_mgradient, add_comm]

/-- **Third-order Bochner–conformal identity**:
`Δ ⟪X, grad u⟫(x) = 3 σ(x) Δu(x) + (3 - n) ⟪grad σ, grad u⟫ - div(∇_{grad u} X) +
X(Δu) - ⟪divSkewCovariantDeriv I X x, grad u x⟫`. -/
theorem IsConformalKillingFieldWith.laplaceBeltrami_inner_mgradient [T2Space M]
    {σ : M → ℝ} {X : Π x : M, TangentSpace I x} (hX : IsConformalKillingFieldWith I σ X)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M) :
    laplaceBeltrami I (fun y ↦ inner ℝ (X y) (mgradient I u y)) x =
      3 * σ x * laplaceBeltrami I u x +
        (3 - (Module.finrank ℝ E : ℝ)) * inner ℝ (mgradient I σ x) (mgradient I u x) -
        divergence I (fun y ↦ leviCivitaConnection I M X y (mgradient I u y)) x +
        mvfderiv I (laplaceBeltrami I u) x (X x) -
        inner ℝ (divSkewCovariantDeriv I X x) (mgradient I u x) := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hzero | hdim
  · have hsub := subsingleton_of_finrank_eq_zero I hzero x
    rw [laplaceBeltrami_eq_zero_of_finrank_eq_zero hzero _ x,
      laplaceBeltrami_eq_zero_of_finrank_eq_zero hzero u x,
      divergence_eq_zero_of_finrank_eq_zero hzero _ x, hsub.elim (X x) 0,
      hsub.elim (mgradient I u x) 0, map_zero, inner_zero_right, inner_zero_right]; ring
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  set cov := leviCivitaConnection I M
  have hu2 : ContMDiff I 𝓘(ℝ) 2 u := hu.of_le (by simp)
  have hG : CMDiff ∞ (T% (mgradient I u)) := contMDiff_mgradient (n := ∞) hu
  have hGd : MDiffAt (T% (mgradient I u)) x := hG.mdifferentiableAt (by simp)
  have hσ : ContMDiff I 𝓘(ℝ) ∞ σ := hX.contMDiff_conformalFactor hdim
  have hσd : MDiffAt σ x := hσ.mdifferentiableAt (by simp)
  have hcovX : CMDiff ∞ (T% (fun y ↦ cov X y (mgradient I u y))) :=
    cov.contMDiff_apply hG hX.contMDiff
  have hcovG : CMDiff ∞ (T% (fun y ↦ cov (mgradient I u) y (X y))) :=
    cov.contMDiff_apply hX.contMDiff hG
  have hgrad_eq : mgradient I (fun y ↦ inner ℝ (X y) (mgradient I u y)) =
      (fun y ↦ (2 * σ y) • mgradient I u y) - (fun y ↦ cov X y (mgradient I u y)) +
        fun y ↦ cov (mgradient I u) y (X y) :=
    funext fun y ↦ hX.mgradient_inner_mgradient hu2.contMDiffAt
  have ht1 : MDiffAt (T% (fun y ↦ (2 * σ y) • mgradient I u y)) x :=
    (mdifferentiableAt_const.mul hσd).smul_section hGd
  have ht2 : MDiffAt (T% (fun y ↦ cov X y (mgradient I u y))) x := hcovX.mdifferentiableAt (by simp)
  have ht3 : MDiffAt (T% (fun y ↦ cov (mgradient I u) y (X y))) x :=
    hcovG.mdifferentiableAt (by simp)
  have hdiv_split :
      laplaceBeltrami I (fun y ↦ inner ℝ (X y) (mgradient I u y)) x =
        divergence I (fun y ↦ (2 * σ y) • mgradient I u y) x -
          divergence I (fun y ↦ cov X y (mgradient I u y)) x +
          divergence I (fun y ↦ cov (mgradient I u) y (X y)) x := by
    rw [laplaceBeltrami_def, hgrad_eq,
      divergence_add I _ _ x (mdifferentiableAt_sub_section ht1 ht2) ht3,
      divergence_sub_section ht1 ht2]
  have hdiv1 : divergence I (fun y ↦ (2 * σ y) • mgradient I u y) x =
      2 * σ x * laplaceBeltrami I u x + 2 * inner ℝ (mgradient I σ x) (mgradient I u x) := by
    rw [show (fun y ↦ (2 * σ y) • mgradient I u y) = (fun y ↦ 2 * σ y) • mgradient I u from rfl,
      divergence_smul_function I (fun y ↦ 2 * σ y) (mgradient I u) x
        (mdifferentiableAt_const.mul hσd) hGd,
      mvfderiv_const_mul_apply 2 hσd (mgradient I u x), ← laplaceBeltrami_def, ← inner_mgradient]
  have hdiv3 : divergence I (fun y ↦ cov (mgradient I u) y (X y)) x =
      σ x * laplaceBeltrami I u x + mvfderiv I (laplaceBeltrami I u) x (X x) +
        cov.ricciTensor x (X x) (mgradient I u x) := by
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    have hterm (i) : inner ℝ (cov (fun y ↦ cov (mgradient I u) y (X y)) x (b i)) (b i) =
        inner ℝ (cov.secondCovariantDerivative cov (mgradient I u) x (b i) (b i)) (X x) +
          σ x * hessian I u x (b i) (b i) +
          hessian I u x (skewCovariantDeriv I X x (b i)) (b i) := by
      have h2G := cov.secondCovariantDerivative_apply cov hG x hX.contMDiff (b i)
      have hsub2 : cov (fun y ↦ cov (mgradient I u) y (X y)) x (b i) =
          cov.secondCovariantDerivative cov (mgradient I u) x (b i) (X x) +
            cov (mgradient I u) x (cov X x (b i)) := by rw [h2G]; abel
      rw [hsub2, inner_add_left,
        inner_secondCovariantDerivative_mgradient_comm hu x (b i) (X x) (b i),
        hX.leviCivitaConnection_eq_smul_add_skewCovariantDeriv x (b i), map_add, map_smul,
        inner_add_left, real_inner_smul_left,
        ← I.hessian_eq_inner_leviCivitaConnection_mgradient,
        ← I.hessian_eq_inner_leviCivitaConnection_mgradient]; ring
    have hSkew : ∑ i, hessian I u x (skewCovariantDeriv I X x (b i)) (b i) = 0 := by
      have hexp (i) : hessian I u x (skewCovariantDeriv I X x (b i)) (b i) =
          ∑ j, inner ℝ (skewCovariantDeriv I X x (b i)) (b j) * hessian I u x (b j) (b i) := by
        conv_lhs => rw [← b.sum_repr' (skewCovariantDeriv I X x (b i))]
        simp only [I.hessian_eq_inner_leviCivitaConnection_mgradient, map_sum, map_smul,
          sum_inner, real_inner_smul_left,
          real_inner_comm (skewCovariantDeriv I X x (b i)) (b _)]
      rw [Finset.sum_congr rfl fun i _ ↦ hexp i]
      exact sum_inner_skew_mul_symm b (inner_skewCovariantDeriv_left X x)
        (hessian_symm x hu2.contMDiffAt)
    rw [divergence_eq_sum_inner I _ x b, Finset.sum_congr rfl fun i _ ↦ hterm i]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_inner_secondCovariantDerivative_mgradient_self hu x b (X x),
      ← laplaceBeltrami_eq_sum_hessian I u x b, hSkew, add_zero]; ring
  rw [hdiv_split, hdiv1, hdiv3, hX.ricciTensor_eq x (mgradient I u x)]; ring

/-- **Serrin PDE specialization of the Bochner–conformal identity**: if `Δu = -1 - n k u` near `x`,
then `Δ ⟪X, grad u⟫(x) = (3 - n) ⟪grad σ, grad u⟫ - 3 σ(x) (1 + n k u(x)) - div(∇_{grad u} X) -
⟪divSkewCovariantDeriv I X x, grad u x⟫ - n k ⟪grad u x, X x⟫`. -/
theorem IsConformalKillingFieldWith.laplaceBeltrami_inner_mgradient_of_serrin [T2Space M]
    {σ : M → ℝ} {X : Π x : M, TangentSpace I x} (hX : IsConformalKillingFieldWith I σ X)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) {k : ℝ} {x : M}
    (hpde : ∀ᶠ y in 𝓝 x, laplaceBeltrami I u y = -1 - (Module.finrank ℝ E : ℝ) * k * u y) :
    laplaceBeltrami I (fun y ↦ inner ℝ (X y) (mgradient I u y)) x =
      (3 - (Module.finrank ℝ E : ℝ)) * inner ℝ (mgradient I σ x) (mgradient I u x) -
        3 * σ x * (1 + (Module.finrank ℝ E : ℝ) * k * u x) -
        divergence I (fun y ↦ leviCivitaConnection I M X y (mgradient I u y)) x -
        inner ℝ (divSkewCovariantDeriv I X x) (mgradient I u x) -
        (Module.finrank ℝ E : ℝ) * k * inner ℝ (mgradient I u x) (X x) := by
  have hud : MDiffAt u x := hu.mdifferentiableAt (by simp)
  have hd : mvfderiv I (laplaceBeltrami I u) x (X x) =
      -((Module.finrank ℝ E : ℝ) * k) * inner ℝ (mgradient I u x) (X x) := by
    have hev := congrArg (fun L ↦ L (X x)) (Filter.EventuallyEq.mvfderiv_eq (I := I) hpde)
    rw [mvfderiv_fun_sub (g := fun _ ↦ (-1 : ℝ))
        (g' := fun y ↦ (Module.finrank ℝ E : ℝ) * k * u y)
        mdifferentiableAt_const (mdifferentiableAt_const.mul hud),
      mvfderiv_const, sub_apply, zero_apply, zero_sub,
      mvfderiv_const_mul_apply ((Module.finrank ℝ E : ℝ) * k) hud (X x)] at hev
    rw [inner_mgradient]; linarith
  rw [hX.laplaceBeltrami_inner_mgradient hu x, hpde.self_of_nhds, hd]; ring

end RellichPohozaevAndBochnerConformal

end TauCeti.Manifold

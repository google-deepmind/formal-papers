module

public import PaperLib.Geometry.Riemannian.Pseudosymmetry
public import PaperLib.Geometry.Riemannian.SemiSymmetricConnection
public import TauCeti.Analysis.InnerProductSpace.BilinearForm.End
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Weyl.Basic

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Affine
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Semi-Symmetric Non-Metric Connections and `(1, 3)` Conformal Curvature

This module develops the intrinsic Riemannian geometry of the `(1, 3)` Weyl conformal curvature
tensor `C` and the Agashe–Chafle semi-symmetric non-metric connection
`∇̂_X Y = ∇_X Y + ⟪Y, P⟫ X` on genuine smooth Riemannian manifolds, directly over Mathlib and
TauCeti's `CovariantDerivative`, `RiemannianBundle`, `TauCeti.bilinFormToEnd`, `curvatureTensor`,
`ricciTensor`, `scalarCurvature`, `weylTensor`, `projectiveCurvature`, `derivMetricTensor`, and
`TauCeti.Manifold.divergence`.

Given a Riemannian manifold `(M, g)` and a vector field `P`, the endomorphism-valued one-form
`A(y₀, x₀) = ⟪y₀, P x⟫ x₀` perturbs the Levi-Civita connection `∇` to the Agashe–Chafle
semi-symmetric non-metric connection `∇̂ = ∇ + A`. Its torsion agrees with that of the Hayden–Yano
semi-symmetric metric connection (`T̂(u, v) = ⟪v, P x⟫ u - ⟪u, P x⟫ v`), while its metric defect is
`(∇̂_u g)(v, w) = -⟪v, P x⟫ ⟪u, w⟫ - ⟪w, P x⟫ ⟪u, v⟫`. In every dimension `n ≠ 1`, the Weyl
projective curvature tensor is invariant under passing from `∇` to `∇̂`.

## Main declarations

* `CovariantDerivative.conformalCurvature`, `CovariantDerivative.conformalCurvature_def`,
  `CovariantDerivative.conformalCurvature_apply`,
  `CovariantDerivative.inner_conformalCurvature_eq_weylTensor`,
  `CovariantDerivative.conformalCurvature_leviCivita_eq_zero_of_finrank_eq_three`.
* `CovariantDerivative.semiSymmetricNonMetricOneForm`,
  `CovariantDerivative.semiSymmetricNonMetricConnection`,
  `CovariantDerivative.contMDiffCovariantDerivative_semiSymmetricNonMetricConnection`.
* `CovariantDerivative.semiSymmetricNonMetricConnection_torsion`,
  `CovariantDerivative.semiSymmetricNonMetricConnection_isSemiSymmetric`,
  `CovariantDerivative.derivMetricTensor_semiSymmetricNonMetricConnection`,
  `CovariantDerivative.isMetricCompatible_semiSymmetricNonMetricConnection_iff`.
* `CovariantDerivative.semiSymmetricNonMetricAlpha`,
  `CovariantDerivative.curvatureTensor_semiSymmetricNonMetricConnection`,
  `CovariantDerivative.ricciTensor_semiSymmetricNonMetricConnection`,
  `CovariantDerivative.bilinFormToEnd_ricciTensor_semiSymmetricNonMetricConnection`,
  `CovariantDerivative.scalarCurvature_semiSymmetricNonMetricConnection`,
  `CovariantDerivative.projectiveCurvature_semiSymmetricNonMetricConnection`.
* `CovariantDerivative.curvatureTensor_leviCivita_apply_parallel`,
  `CovariantDerivative.curvatureTensor_leviCivita_parallel_right`,
  `CovariantDerivative.ricciTensor_leviCivita_apply_parallel`,
  `CovariantDerivative.curvatureTensor_semiSymmetricNonMetricConnection_of_parallel`,
  `CovariantDerivative.ricciTensor_semiSymmetricNonMetricConnection_of_parallel`,
  `CovariantDerivative.bilinFormToEnd_ricciTensor_semiSymmetricNonMetricConnection_of_parallel`,
  `CovariantDerivative.scalarCurvature_semiSymmetricNonMetricConnection_of_parallel`,
  `CovariantDerivative.inner_curvatureTensor_semiSymmetricNonMetricConnection_parallel`,
  `CovariantDerivative.not_constantCurvature_semiSymmetricNonMetricConnection_of_parallel`.
* `CovariantDerivative.instContMDiffCovariantDerivativeNonMetricConstEuclid3`,
  `CovariantDerivative.semiSymmetricNonMetricConnection_const_euclid3_isSemiSymmetric`,
  `CovariantDerivative.semiSymmetricNonMetricConnection_const_euclid3_not_isMetricCompatible`,
  `CovariantDerivative.semiSymmetricNonMetricConnection_const_euclid3_scalarCurvature`,
  `CovariantDerivative.semiSymmetricNonMetricConnection_const_euclid3_ricci_zero`,
  `CovariantDerivative.semiSymmetricNonMetricConnection_const_euclid3_ricci_one`,
  `CovariantDerivative.semiSymmetricNonMetricConnection_const_euclid3_projectiveCurvature`,
  `CovariantDerivative.semiSymmetricNonMetricConnection_const_euclid3_not_constantCurvature`.

## References

* N. S. Agashe and M. R. Chafle, *A semi-symmetric non-metric connection on a Riemannian manifold*,
  Indian J. Pure Appl. Math. 23 (1992), 399–409.
* N. S. Agashe and M. R. Chafle, *On submanifolds of a Riemannian manifold with a semi-symmetric
  non-metric connection*, Tensor (N.S.) 55 (1994), 120–130.
* K. Yano, *On semi-symmetric metric connection*, Rev. Roumaine Math. Pures Appl. 15 (1970),
  1579–1586.
* Krishnendu De, Uday Chand De, Aydin Gezer, *Investigations on a Riemannian manifold with a
  semi-symmetric non-metric connection and gradient solitons*, arXiv:2402.15846 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Bundle FiberBundle Manifold Module
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace CovariantDerivative

/-! ### Section 1: `(1, 3)` Weyl conformal curvature tensor -/

section RicciAndConformal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- The `(1, 3)` **Weyl conformal curvature tensor** of a smooth connection `cov` on an
`n`-dimensional Riemannian manifold:
`C(u, v) w = R(u, v) w - (n - 2)⁻¹ (Ric(v, w) u - Ric(u, w) v + ⟪v, w⟫ Q u - ⟪u, w⟫ Q v)`
`  + (r / ((n - 1) (n - 2))) (⟪v, w⟫ u - ⟪u, w⟫ v)`,
where `Q = TauCeti.bilinFormToEnd (cov.ricciTensor x)` is the metric-raised Ricci operator. -/
def conformalCurvature (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  LinearMap.mk₂ ℝ
    (fun u v ↦
      { toFun w :=
          cov.curvatureTensor x u v w -
            ((Module.finrank ℝ E : ℝ) - 2)⁻¹ •
              (cov.ricciTensor x v w • u - cov.ricciTensor x u w • v +
                ⟪v, w⟫_ℝ • TauCeti.bilinFormToEnd (cov.ricciTensor x) u -
                ⟪u, w⟫_ℝ • TauCeti.bilinFormToEnd (cov.ricciTensor x) v) +
            (cov.scalarCurvature x /
              (((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 2))) •
              (⟪v, w⟫_ℝ • u - ⟪u, w⟫_ℝ • v)
        map_add' w₁ w₂ := by simp only [map_add, inner_add_right, add_smul]; module
        map_smul' c w := by
          simp only [map_smul, real_inner_smul_right, RingHom.id_apply, smul_eq_mul]; module })
    (fun u₁ u₂ v ↦ by
      ext w
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply,
        inner_add_left, add_smul, smul_add]; module)
    (fun c u v ↦ by
      ext w
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply,
        real_inner_smul_left, smul_eq_mul]; module)
    (fun u v₁ v₂ ↦ by
      ext w
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply,
        inner_add_left, add_smul, smul_add]; module)
    (fun c u v ↦ by
      ext w
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply,
        real_inner_smul_left, smul_eq_mul]; module)

/-- Unfolding identity for `CovariantDerivative.conformalCurvature`. -/
theorem conformalCurvature_def (x : M) (u v w : TangentSpace I x) :
    cov.conformalCurvature x u v w =
      cov.curvatureTensor x u v w -
        ((Module.finrank ℝ E : ℝ) - 2)⁻¹ •
          (cov.ricciTensor x v w • u - cov.ricciTensor x u w • v +
            ⟪v, w⟫_ℝ • TauCeti.bilinFormToEnd (cov.ricciTensor x) u -
            ⟪u, w⟫_ℝ • TauCeti.bilinFormToEnd (cov.ricciTensor x) v) +
        (cov.scalarCurvature x /
          (((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 2))) •
          (⟪v, w⟫_ℝ • u - ⟪u, w⟫_ℝ • v) :=
  (rfl)

/-- Pointwise evaluation of `CovariantDerivative.conformalCurvature`. -/
@[simp, grind =]
theorem conformalCurvature_apply (x : M) (u v w : TangentSpace I x) :
    cov.conformalCurvature x u v w =
      cov.curvatureTensor x u v w -
        ((Module.finrank ℝ E : ℝ) - 2)⁻¹ •
          (cov.ricciTensor x v w • u - cov.ricciTensor x u w • v +
            ⟪v, w⟫_ℝ • TauCeti.bilinFormToEnd (cov.ricciTensor x) u -
            ⟪u, w⟫_ℝ • TauCeti.bilinFormToEnd (cov.ricciTensor x) v) +
        (cov.scalarCurvature x /
          (((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 2))) •
          (⟪v, w⟫_ℝ • u - ⟪u, w⟫_ℝ • v) :=
  (rfl)

/-- Metric lowering of the `(1, 3)` conformal curvature tensor agrees with TauCeti's `(0, 4)` Weyl
tensor: `⟪C(u, v) w, z⟫ = W(u, v, w, z)`. -/
theorem inner_conformalCurvature_eq_weylTensor (x : M) (u v w z : TangentSpace I x) :
    ⟪cov.conformalCurvature x u v w, z⟫_ℝ = cov.weylTensor x u v w z := by
  have hcoeff :
      cov.scalarCurvature x / (((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 2)) =
        2 * (((Module.finrank ℝ E : ℝ) - 2)⁻¹ *
          (cov.scalarCurvature x / (2 * ((Module.finrank ℝ E : ℝ) - 1)))) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
    ring
  simp only [conformalCurvature_apply, weylTensor_apply, riemannCurvatureTensor_apply,
    LinearMap.BilinForm.kulkarniNomizu_apply, schoutenTensor_apply, innerₗ_apply_apply,
    TauCeti.finrank_tangentSpace, inner_add_left, inner_sub_left, real_inner_smul_left,
    LinearMap.BilinForm.inner_bilinFormToEnd_left, hcoeff]
  ring

private theorem weylTensor_leviCivita_eq_zero_of_finrank_eq_three
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hdim : Module.finrank ℝ E = 3) (x : M) :
    (leviCivitaConnection I M).weylTensor x = 0 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  exact IsMetricCompatible.weylTensor_eq_zero_of_finrank_eq_three
    (cov := leviCivitaConnection I M) (isMetricCompatible_leviCivitaConnection I) x
    (by simpa only [TauCeti.finrank_tangentSpace] using hdim)

/-- In dimension `3`, the `(1, 3)` conformal curvature tensor of the Levi-Civita connection vanishes
identically. -/
theorem conformalCurvature_leviCivita_eq_zero_of_finrank_eq_three
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hdim : Module.finrank ℝ E = 3) (x : M) :
    (leviCivitaConnection I M).conformalCurvature x = 0 := by
  have hW := weylTensor_leviCivita_eq_zero_of_finrank_eq_three (I := I) (M := M) hdim x
  ext u v w
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [inner_conformalCurvature_eq_weylTensor, hW]; simp

end RicciAndConformal

/-! ### Section 2: Agashe–Chafle semi-symmetric non-metric connection -/

section NonMetricOneForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The endomorphism-valued one-form `A(y₀, x₀) = ⟪y₀, P x⟫ x₀` associated to a vector field `P`
on a Riemannian manifold. Adding this one-form to the Levi-Civita connection yields the
Agashe–Chafle semi-symmetric non-metric connection generated by `P`. -/
def semiSymmetricNonMetricOneForm (P : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  ((innerSL ℝ (E := TangentSpace I x)).flip (P x)).smulRight
    (ContinuousLinearMap.id ℝ (TangentSpace I x))

/-- Unfolding identity for `CovariantDerivative.semiSymmetricNonMetricOneForm`. -/
theorem semiSymmetricNonMetricOneForm_def (P : Π x : M, TangentSpace I x) (x : M) :
    semiSymmetricNonMetricOneForm I P x =
      ((innerSL ℝ (E := TangentSpace I x)).flip (P x)).smulRight
        (ContinuousLinearMap.id ℝ (TangentSpace I x)) :=
  (rfl)

/-- Pointwise evaluation of `semiSymmetricNonMetricOneForm`. -/
@[simp, grind =]
theorem semiSymmetricNonMetricOneForm_apply (P : Π x : M, TangentSpace I x) (x : M)
    (y₀ x₀ : TangentSpace I x) :
    semiSymmetricNonMetricOneForm I P x y₀ x₀ = ⟪y₀, P x⟫_ℝ • x₀ := by
  simp only [semiSymmetricNonMetricOneForm, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.flip_apply, smul_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, real_inner_comm (P x) y₀]

/-- The Agashe–Chafle one-form of the zero vector field vanishes identically. -/
@[simp, grind =]
theorem semiSymmetricNonMetricOneForm_zero (x : M) :
    semiSymmetricNonMetricOneForm I (0 : Π y : M, TangentSpace I y) x = 0 := by
  ext y₀ x₀; simp

end NonMetricOneForm

section NonMetricConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The **Agashe–Chafle semi-symmetric non-metric connection** generated by a vector field `P` on
a Riemannian manifold `(M, g)`: `∇̂_X Y = ∇_X Y + ⟪Y, P⟫ X`. -/
def semiSymmetricNonMetricConnection (P : Π x : M, TangentSpace I x) :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  (leviCivitaConnection I M).addOneForm (semiSymmetricNonMetricOneForm I P)

/-- Unfolding identity for `CovariantDerivative.semiSymmetricNonMetricConnection`. -/
theorem semiSymmetricNonMetricConnection_def (P : Π x : M, TangentSpace I x) :
    semiSymmetricNonMetricConnection I M P =
      (leviCivitaConnection I M).addOneForm (semiSymmetricNonMetricOneForm I P) :=
  (rfl)

/-- Pointwise evaluation of `semiSymmetricNonMetricConnection` on a vector field and direction. -/
@[simp, grind =]
theorem semiSymmetricNonMetricConnection_apply (P Y : Π x : M, TangentSpace I x) (x : M)
    (v : TangentSpace I x) :
    semiSymmetricNonMetricConnection I M P Y x v =
      leviCivitaConnection I M Y x v + ⟪Y x, P x⟫_ℝ • v := by
  simp only [semiSymmetricNonMetricConnection, addOneForm_apply, add_apply,
    semiSymmetricNonMetricOneForm_apply]

/-- For the zero generator field, `semiSymmetricNonMetricConnection` reduces to the Levi-Civita
connection. -/
@[simp, grind =]
theorem semiSymmetricNonMetricConnection_zero :
    semiSymmetricNonMetricConnection I M (0 : Π x : M, TangentSpace I x) =
      leviCivitaConnection I M := by
  ext Y x v; simp

end NonMetricConnection

section NonMetricSmoothness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The Agashe–Chafle semi-symmetric non-metric connection generated by a smooth vector field `P`
is a smooth covariant derivative. -/
theorem contMDiffCovariantDerivative_semiSymmetricNonMetricConnection
    {P : Π x : M, TangentSpace I x} (hP : CMDiff ∞ (T% P)) :
    ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M P) ∞ := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  refine ⟨⟨fun {σ} hσ ↦ ?_⟩⟩
  have hσ' : CMDiff ∞ (T% σ) := contMDiffOn_univ.mp (by simpa using hσ)
  rw [contMDiffOn_univ]
  refine (TauCeti.Manifold.contMDiff_hom_iff
    (fun x ↦ semiSymmetricNonMetricConnection I M P σ x)).2 fun X hX ↦ ?_
  have hLC : CMDiff ∞ (T% (fun x ↦ leviCivitaConnection I M σ x (X x))) :=
    (leviCivitaConnection I M).contMDiff_apply hX (by simpa using hσ')
  have hσP : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ ⟪σ x, P x⟫_ℝ) :=
    ContMDiff.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := id) hσ' hP
  refine (hLC.add_section (hσP.smul_section hX)).congr fun x ↦ ?_
  change TotalSpace.mk' E x _ = TotalSpace.mk' E x _
  congr 1

end NonMetricSmoothness

/-! ### Section 3: Torsion and non-metricity -/

section TorsionAndNonMetricity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The torsion tensor of `semiSymmetricNonMetricConnection I M P` is
`T̂(u, v) = ⟪v, P x⟫ u - ⟪u, P x⟫ v`. -/
theorem semiSymmetricNonMetricConnection_torsion
    (P : Π x : M, TangentSpace I x) (x : M) (u v : TangentSpace I x) :
    (semiSymmetricNonMetricConnection I M P).torsion x u v =
      ⟪v, P x⟫_ℝ • u - ⟪u, P x⟫_ℝ • v := by
  have hLC : (leviCivitaConnection I M).torsion x u v = 0 := by
    rw [torsion_leviCivitaConnection_eq_zero I]; simp
  rw [torsion_apply_eq_extend] at hLC ⊢
  simp only [FiberBundle.extend_apply_self, semiSymmetricNonMetricConnection_apply] at hLC ⊢
  calc
    leviCivitaConnection I M (extend E v) x u + ⟪v, P x⟫_ℝ • u -
        (leviCivitaConnection I M (extend E u) x v + ⟪u, P x⟫_ℝ • v) -
        VectorField.mlieBracket I (extend E u) (extend E v) x
      = (leviCivitaConnection I M (extend E v) x u -
          leviCivitaConnection I M (extend E u) x v -
          VectorField.mlieBracket I (extend E u) (extend E v) x) +
          (⟪v, P x⟫_ℝ • u - ⟪u, P x⟫_ℝ • v) := by abel
    _ = ⟪v, P x⟫_ℝ • u - ⟪u, P x⟫_ℝ • v := by rw [hLC, zero_add]

/-- `semiSymmetricNonMetricConnection I M P` is semi-symmetric with generator `P`. -/
theorem semiSymmetricNonMetricConnection_isSemiSymmetric (P : Π x : M, TangentSpace I x) :
    (semiSymmetricNonMetricConnection I M P).IsSemiSymmetric P :=
  (isSemiSymmetric_iff _ P).mpr (semiSymmetricNonMetricConnection_torsion P)

/-- The metric defect of the Agashe–Chafle semi-symmetric non-metric connection:
`(∇̂_u g)(v, w) = -⟪v, P x⟫ ⟪u, w⟫ - ⟪w, P x⟫ ⟪u, v⟫` (recall Mathlib's `derivMetricTensor` places
the two metric slots `v, w` first and the differentiation direction `u` last). -/
theorem derivMetricTensor_semiSymmetricNonMetricConnection
    (P : Π x : M, TangentSpace I x) (x : M) (v w u : TangentSpace I x) :
    (semiSymmetricNonMetricConnection I M P).derivMetricTensor x v w u =
      -(⟪v, P x⟫_ℝ * ⟪u, w⟫_ℝ) - ⟪w, P x⟫_ℝ * ⟪u, v⟫_ℝ := by
  have hLC : (leviCivitaConnection I M).derivMetricTensor = fun _ ↦ 0 :=
    (isMetricCompatible_iff_derivMetricTensor_eq_zero
      (V := fun y : M ↦ TangentSpace I y)).mp (isMetricCompatible_leviCivitaConnection I)
  rw [semiSymmetricNonMetricConnection_def, derivMetricTensor_addOneForm, hLC]
  simp only [zero_apply, zero_sub, semiSymmetricNonMetricOneForm_apply,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm v u]

/-- **Strict non-metricity criterion**: on a Riemannian manifold of dimension at least `1`, the
Agashe–Chafle connection generated by `P` is metric-compatible if and only if `P = 0`. -/
theorem isMetricCompatible_semiSymmetricNonMetricConnection_iff
    (hdim : 1 ≤ Module.finrank ℝ E) (P : Π x : M, TangentSpace I x) :
    CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x)
      (semiSymmetricNonMetricConnection I M P) ↔ P = 0 := by
  constructor
  · intro hmet
    rw [isMetricCompatible_iff_derivMetricTensor_eq_zero] at hmet
    funext x
    have hdim' : 1 ≤ Module.finrank ℝ (TangentSpace I x) := by
      simpa only [TauCeti.finrank_tangentSpace] using hdim
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    let e : TangentSpace I x := b ⟨0, by omega⟩
    have he : ⟪e, e⟫_ℝ = 1 := b.inner_eq_one ⟨0, by omega⟩
    have hdiag : ∀ u : TangentSpace I x, ⟪u, P x⟫_ℝ * ⟪u, u⟫_ℝ = 0 := fun u ↦ by
      have hu := congrArg (fun T ↦ T x u u u) hmet
      rw [derivMetricTensor_semiSymmetricNonMetricConnection] at hu
      simp only [zero_apply] at hu; linarith
    have heP : ⟪e, P x⟫_ℝ = 0 := by
      have h0 := hdiag e; rw [he, mul_one] at h0; exact h0
    refine ext_inner_left ℝ fun w ↦ ?_
    rw [Pi.zero_apply, inner_zero_right]
    have h0 := congrArg (fun T ↦ T x w e e) hmet
    rw [derivMetricTensor_semiSymmetricNonMetricConnection] at h0
    simp only [zero_apply, he, heP, mul_one, zero_mul, sub_zero, neg_eq_zero] at h0; exact h0
  · rintro rfl
    rw [semiSymmetricNonMetricConnection_zero]
    exact isMetricCompatible_leviCivitaConnection I

end TorsionAndNonMetricity

/-! ### Section 4: Agashe–Chafle curvature, Ricci, scalar curvature, and projective invariance -/

section CurvatureFormulas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The Agashe–Chafle `(0, 2)` tensor `α*(u, v) = ⟪v, ∇_u P⟫ - ⟪u, P⟫ ⟪v, P⟫` governing the
curvature shift of the semi-symmetric non-metric connection `∇̂`. -/
def semiSymmetricNonMetricAlpha (P : Π x : M, TangentSpace I x) (x : M)
    (u v : TangentSpace I x) : ℝ :=
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  ⟪v, leviCivitaConnection I M P x u⟫_ℝ - ⟪u, P x⟫_ℝ * ⟪v, P x⟫_ℝ

/-- Unfolding identity for `CovariantDerivative.semiSymmetricNonMetricAlpha`. -/
theorem semiSymmetricNonMetricAlpha_def (P : Π x : M, TangentSpace I x) (x : M)
    (u v : TangentSpace I x) :
    semiSymmetricNonMetricAlpha (I := I) P x u v =
      let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
      let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      ⟪v, leviCivitaConnection I M P x u⟫_ℝ - ⟪u, P x⟫_ℝ * ⟪v, P x⟫_ℝ :=
  (rfl)

private theorem leviCivitaConnection_semiSymmetricNonMetricOneForm
    {P X Y Z : Π x : M, TangentSpace I x}
    (hP : CMDiff ∞ (T% P)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    leviCivitaConnection I M (fun y ↦ semiSymmetricNonMetricOneForm I P y (Z y) (Y y)) x (X x) -
        semiSymmetricNonMetricOneForm I P x (leviCivitaConnection I M Z x (X x)) (Y x) -
        semiSymmetricNonMetricOneForm I P x (Z x) (leviCivitaConnection I M Y x (X x)) =
      ⟪Z x, leviCivitaConnection I M P x (X x)⟫_ℝ • Y x := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let cov := leviCivitaConnection I M
  have hPd : MDiffAt (T% P) x := hP.mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% Y) x := hY.mdifferentiableAt (by simp)
  have hZd : MDiffAt (T% Z) x := hZ.mdifferentiableAt (by simp)
  have hf : MDiffAt (fun y ↦ ⟪Z y, P y⟫_ℝ) x :=
    (ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
      hZ hP : ContMDiff I 𝓘(ℝ) ∞ _).mdifferentiableAt (by simp)
  have hfun : (fun y ↦ semiSymmetricNonMetricOneForm I P y (Z y) (Y y)) =
      (fun y ↦ ⟪Z y, P y⟫_ℝ) • Y := by
    funext y; simp [semiSymmetricNonMetricOneForm_apply]
  rw [hfun]
  change cov ((fun y ↦ ⟪Z y, P y⟫_ℝ) • Y) x (X x) - _ - _ = _
  rw [(cov.isCovariantDerivativeOn (s := Set.univ)).leibniz_apply hYd hf (X x),
    (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq X hZd hPd]
  simp only [semiSymmetricNonMetricOneForm_apply, add_smul]
  abel

variable [T2Space M]

/-- **Agashe–Chafle curvature relation**: the `(1, 3)` curvature tensor of the semi-symmetric
non-metric connection `∇̂` generated by a smooth vector field `P` satisfies
`R̂(u, v) w = R(u, v) w - α*(v, w) u + α*(u, w) v`. -/
theorem curvatureTensor_semiSymmetricNonMetricConnection
    {P : Π x : M, TangentSpace I x} (hP : CMDiff ∞ (T% P))
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M P) ∞]
    (x : M) (u v w : TangentSpace I x) :
    (semiSymmetricNonMetricConnection I M P).curvatureTensor x u v w =
      (leviCivitaConnection I M).curvatureTensor x u v w -
        semiSymmetricNonMetricAlpha (I := I) P x v w • u +
        semiSymmetricNonMetricAlpha (I := I) P x u w • v := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hA {U : Π y : M, TangentSpace I y} (hU : CMDiff ∞ (T% U)) :
      MDiffAt (T% (fun y ↦ semiSymmetricNonMetricOneForm I P y (Z y) (U y))) x := by
    have h1 : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ⟪Z y, P y⟫_ℝ) :=
      ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id) hZ hP
    exact ((h1.smul_section hU).congr fun y ↦ by
      change TotalSpace.mk' E y _ = TotalSpace.mk' E y _
      congr 1).mdifferentiableAt (by simp)
  have hXZ : MDiffAt (T% (fun y ↦ leviCivitaConnection I M Z y (X y))) x :=
    ((leviCivitaConnection I M).contMDiff_apply hX (by simpa using hZ)).mdifferentiableAt (by simp)
  have hYZ : MDiffAt (T% (fun y ↦ leviCivitaConnection I M Z y (Y y))) x :=
    ((leviCivitaConnection I M).contMDiff_apply hY (by simpa using hZ)).mdifferentiableAt (by simp)
  rw [(semiSymmetricNonMetricConnection I M P).curvatureTensor_apply x hX hY hZ,
    (leviCivitaConnection I M).curvatureTensor_apply x hX hY hZ,
    semiSymmetricNonMetricConnection_def,
    curvatureOperator_addOneForm_of_torsion_eq_zero (leviCivitaConnection I M)
      (torsion_leviCivitaConnection_eq_zero I) (semiSymmetricNonMetricOneForm I P)
      (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp)) hXZ hYZ (hA hX) (hA hY),
    leviCivitaConnection_semiSymmetricNonMetricOneForm hP hY hZ x,
    leviCivitaConnection_semiSymmetricNonMetricOneForm hP hX hZ x]
  simp only [semiSymmetricNonMetricOneForm_apply, semiSymmetricNonMetricAlpha_def,
    real_inner_smul_left, sub_smul]
  module

/-- **Agashe–Chafle Ricci tensor formula**: the Ricci tensor of `∇̂` on an `n`-dimensional
Riemannian manifold satisfies `Riĉ(u, v) = Ric(u, v) - (n - 1) α*(u, v)`. -/
theorem ricciTensor_semiSymmetricNonMetricConnection
    {P : Π x : M, TangentSpace I x} (hP : CMDiff ∞ (T% P))
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M P) ∞]
    (x : M) (u v : TangentSpace I x) :
    (semiSymmetricNonMetricConnection I M P).ricciTensor x u v =
      (leviCivitaConnection I M).ricciTensor x u v -
        ((Module.finrank ℝ E : ℝ) - 1) * semiSymmetricNonMetricAlpha (I := I) P x u v := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hsum_alpha :
      ∑ i, semiSymmetricNonMetricAlpha (I := I) P x (b i) v * ⟪b i, u⟫_ℝ =
        semiSymmetricNonMetricAlpha (I := I) P x u v := by
    have hgrad :
        ∑ i, ⟪v, leviCivitaConnection I M P x (b i)⟫_ℝ * ⟪b i, u⟫_ℝ =
          ⟪v, leviCivitaConnection I M P x u⟫_ℝ := by
      calc
        ∑ i, ⟪v, leviCivitaConnection I M P x (b i)⟫_ℝ * ⟪b i, u⟫_ℝ
          = ⟪v, leviCivitaConnection I M P x (∑ i, ⟪b i, u⟫_ℝ • b i)⟫_ℝ := by
            simp only [map_sum, map_smul, inner_sum, real_inner_smul_right, mul_comm]
        _ = ⟪v, leviCivitaConnection I M P x u⟫_ℝ := by rw [b.sum_repr' u]
    have hPsum : ∑ i, ⟪b i, P x⟫_ℝ * ⟪b i, u⟫_ℝ = ⟪u, P x⟫_ℝ := by
      simpa only [real_inner_comm (b _), real_inner_comm (P x) u] using
        b.sum_inner_mul_inner (P x) u
    simp only [semiSymmetricNonMetricAlpha_def, sub_mul, Finset.sum_sub_distrib, hgrad]
    congr 1
    calc
      ∑ i, ⟪b i, P x⟫_ℝ * ⟪v, P x⟫_ℝ * ⟪b i, u⟫_ℝ
        = (∑ i, ⟪b i, P x⟫_ℝ * ⟪b i, u⟫_ℝ) * ⟪v, P x⟫_ℝ := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ⟪u, P x⟫_ℝ * ⟪v, P x⟫_ℝ := by rw [hPsum]
  rw [(semiSymmetricNonMetricConnection I M P).ricciTensor_eq_sum_inner x b u v,
    (leviCivitaConnection I M).ricciTensor_eq_sum_inner x b u v]
  simp only [curvatureTensor_semiSymmetricNonMetricConnection hP x,
    inner_add_right, inner_sub_right, real_inner_smul_right,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, b.inner_eq_one, mul_one,
    hsum_alpha, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    TauCeti.finrank_tangentSpace]; ring

/-- **Agashe–Chafle Ricci operator formula**: the metric-raised Ricci operator of `∇̂` satisfies
`Q̂ u = Q u - (n - 1) (∇_u P - ⟪u, P x⟫ P x)`. -/
theorem bilinFormToEnd_ricciTensor_semiSymmetricNonMetricConnection
    {P : Π x : M, TangentSpace I x} (hP : CMDiff ∞ (T% P))
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M P) ∞]
    (x : M) (u : TangentSpace I x) :
    TauCeti.bilinFormToEnd ((semiSymmetricNonMetricConnection I M P).ricciTensor x) u =
      TauCeti.bilinFormToEnd ((leviCivitaConnection I M).ricciTensor x) u -
        ((Module.finrank ℝ E : ℝ) - 1) •
          (leviCivitaConnection I M P x u - ⟪u, P x⟫_ℝ • P x) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [LinearMap.BilinForm.inner_bilinFormToEnd_left,
    ricciTensor_semiSymmetricNonMetricConnection hP x u v, semiSymmetricNonMetricAlpha_def,
    inner_sub_left, LinearMap.BilinForm.inner_bilinFormToEnd_left, real_inner_smul_left,
    inner_sub_left, real_inner_smul_left, real_inner_comm v (leviCivitaConnection I M P x u),
    real_inner_comm (P x) v]

/-- **Agashe–Chafle scalar curvature formula**: the scalar curvature of `∇̂` on an `n`-dimensional
Riemannian manifold is `r̂(x) = r(x) - (n - 1) (div P(x) - ‖P(x)‖²)`. -/
theorem scalarCurvature_semiSymmetricNonMetricConnection
    {P : Π x : M, TangentSpace I x} (hP : CMDiff ∞ (T% P))
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M P) ∞]
    (x : M) :
    (semiSymmetricNonMetricConnection I M P).scalarCurvature x =
      (leviCivitaConnection I M).scalarCurvature x -
        ((Module.finrank ℝ E : ℝ) - 1) * (TauCeti.Manifold.divergence I P x - ‖P x‖ ^ 2) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hdiv :
      ∑ i, ⟪b i, leviCivitaConnection I M P x (b i)⟫_ℝ = TauCeti.Manifold.divergence I P x := by
    rw [TauCeti.Manifold.divergence_eq_sum_inner I P x b]
    exact Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _
  have hnorm : ∑ i, ⟪b i, P x⟫_ℝ * ⟪b i, P x⟫_ℝ = ‖P x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simpa only [real_inner_comm (b _)] using b.sum_inner_mul_inner (P x) (P x)
  rw [(semiSymmetricNonMetricConnection I M P).scalarCurvature_eq_sum x b,
    (leviCivitaConnection I M).scalarCurvature_eq_sum x b]
  simp only [ricciTensor_semiSymmetricNonMetricConnection hP x, semiSymmetricNonMetricAlpha_def,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hdiv, hnorm]

/-- **Agashe–Chafle projective invariance**: in every dimension `n ≠ 1`, the Weyl projective
curvature tensor of the semi-symmetric non-metric connection `∇̂` coincides with that of the
Levi-Civita connection `∇`. -/
theorem projectiveCurvature_semiSymmetricNonMetricConnection
    {P : Π x : M, TangentSpace I x} (hP : CMDiff ∞ (T% P))
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M P) ∞]
    (hdim : Module.finrank ℝ E ≠ 1) (x : M) :
    (semiSymmetricNonMetricConnection I M P).projectiveCurvature x =
      (leviCivitaConnection I M).projectiveCurvature x := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hn1 : ((Module.finrank ℝ E : ℝ) - 1) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hdim)
  ext u v w
  rw [projectiveCurvature_apply, projectiveCurvature_apply,
    curvatureTensor_semiSymmetricNonMetricConnection hP x u v w,
    ricciTensor_semiSymmetricNonMetricConnection hP x v w,
    ricciTensor_semiSymmetricNonMetricConnection hP x u w]
  have hcancel (a : ℝ) :
      (((Module.finrank ℝ E : ℝ) - 1)⁻¹ * (((Module.finrank ℝ E : ℝ) - 1) * a)) = a := by
    rw [← mul_assoc, inv_mul_cancel₀ hn1, one_mul]
  simp only [sub_smul, smul_sub, smul_smul, hcancel]
  abel

end CurvatureFormulas

/-! ### Section 5: Parallel generator specializations -/

section ParallelGenerator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem inner_curvatureTensor_leviCivita_eq_neg
    (x : M) (u v w z : TangentSpace I x) :
    ⟪(leviCivitaConnection I M).curvatureTensor x u v w, z⟫_ℝ =
      -⟪(leviCivitaConnection I M).curvatureTensor x u v z, w⟫_ℝ := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [(isMetricCompatible_leviCivitaConnection I).inner_curvatureTensor_eq_neg x u v w z,
    real_inner_comm]

private theorem inner_curvatureTensor_leviCivita_swap_pairs
    (x : M) (u v w z : TangentSpace I x) :
    ⟪(leviCivitaConnection I M).curvatureTensor x u v w, z⟫_ℝ =
      ⟪(leviCivitaConnection I M).curvatureTensor x w z u, v⟫_ℝ := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  exact (isMetricCompatible_leviCivitaConnection I).inner_curvatureTensor_swap_pairs
    (torsion_leviCivitaConnection_eq_zero I) x u v w z

omit [T2Space M] in
private theorem semiSymmetricNonMetricAlpha_of_parallel
    {P : Π x : M, TangentSpace I x}
    (hpar : ∀ y : M, leviCivitaConnection I M P y = 0)
    (x : M) (u v : TangentSpace I x) :
    semiSymmetricNonMetricAlpha (I := I) P x u v = -(⟪u, P x⟫_ℝ * ⟪v, P x⟫_ℝ) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  change ⟪v, leviCivitaConnection I M P x u⟫_ℝ - ⟪u, P x⟫_ℝ * ⟪v, P x⟫_ℝ = _
  rw [hpar x, zero_apply, inner_zero_right, zero_sub]

/-- A parallel smooth vector field lies in the kernel of the Levi-Civita curvature operator:
`R(u, v) (P x) = 0`. -/
theorem curvatureTensor_leviCivita_apply_parallel
    {P : Π x : M, TangentSpace I x} (hP : CMDiff ∞ (T% P))
    (hpar : ∀ y : M, leviCivitaConnection I M P y = 0)
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (P x) = 0 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  rw [(leviCivitaConnection I M).curvatureTensor_apply x hX hY hP, curvatureOperator_apply]
  have hfun (Z : Π y : M, TangentSpace I y) :
      (fun y ↦ leviCivitaConnection I M P y (Z y)) = 0 := by
    funext y; simp [hpar y]
  rw [hfun Y, hfun X, hpar x, (leviCivitaConnection I M).zero]
  simp

/-- By pair-interchange symmetry, a parallel smooth vector field also annihilates the second slot
of the Levi-Civita curvature tensor: `R(u, P x) v = 0`. -/
theorem curvatureTensor_leviCivita_parallel_right
    {P : Π x : M, TangentSpace I x} (hP : CMDiff ∞ (T% P))
    (hpar : ∀ y : M, leviCivitaConnection I M P y = 0)
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u (P x) v = 0 := by
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [inner_zero_left, inner_curvatureTensor_leviCivita_swap_pairs,
    inner_curvatureTensor_leviCivita_eq_neg,
    curvatureTensor_leviCivita_apply_parallel hP hpar x v z, inner_zero_left, neg_zero]

/-- A parallel smooth vector field lies in the kernel of the Levi-Civita Ricci tensor:
`Ric(u, P x) = 0`. -/
theorem ricciTensor_leviCivita_apply_parallel
    {P : Π x : M, TangentSpace I x} (hP : CMDiff ∞ (T% P))
    (hpar : ∀ y : M, leviCivitaConnection I M P y = 0)
    (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u (P x) = 0 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [(leviCivitaConnection I M).ricciTensor_eq_sum_inner x b u (P x)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [curvatureTensor_leviCivita_apply_parallel hP hpar x (b i) u, inner_zero_right]

/-- Curvature tensor of `∇̂` for a parallel generator `P`:
`R̂(u, v) w = R(u, v) w + ⟪v, P x⟫ ⟪w, P x⟫ u - ⟪u, P x⟫ ⟪w, P x⟫ v`. -/
theorem curvatureTensor_semiSymmetricNonMetricConnection_of_parallel
    {P : Π x : M, TangentSpace I x} (hP : CMDiff ∞ (T% P))
    (hpar : ∀ y : M, leviCivitaConnection I M P y = 0)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M P) ∞]
    (x : M) (u v w : TangentSpace I x) :
    (semiSymmetricNonMetricConnection I M P).curvatureTensor x u v w =
      (leviCivitaConnection I M).curvatureTensor x u v w +
        (⟪v, P x⟫_ℝ * ⟪w, P x⟫_ℝ) • u - (⟪u, P x⟫_ℝ * ⟪w, P x⟫_ℝ) • v := by
  rw [curvatureTensor_semiSymmetricNonMetricConnection hP x u v w,
    semiSymmetricNonMetricAlpha_of_parallel hpar, semiSymmetricNonMetricAlpha_of_parallel hpar]
  simp only [neg_smul, sub_neg_eq_add, ← sub_eq_add_neg]

/-- Ricci tensor of `∇̂` for a parallel generator `P`:
`Riĉ(u, v) = Ric(u, v) + (n - 1) ⟪u, P x⟫ ⟪v, P x⟫`. -/
theorem ricciTensor_semiSymmetricNonMetricConnection_of_parallel
    {P : Π x : M, TangentSpace I x} (hP : CMDiff ∞ (T% P))
    (hpar : ∀ y : M, leviCivitaConnection I M P y = 0)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M P) ∞]
    (x : M) (u v : TangentSpace I x) :
    (semiSymmetricNonMetricConnection I M P).ricciTensor x u v =
      (leviCivitaConnection I M).ricciTensor x u v +
        ((Module.finrank ℝ E : ℝ) - 1) * (⟪u, P x⟫_ℝ * ⟪v, P x⟫_ℝ) := by
  rw [ricciTensor_semiSymmetricNonMetricConnection hP x u v,
    semiSymmetricNonMetricAlpha_of_parallel hpar]; ring

/-- Metric-raised Ricci operator of `∇̂` for a parallel generator `P`:
`Q̂ u = Q u + (n - 1) ⟪u, P x⟫ P x`. -/
theorem bilinFormToEnd_ricciTensor_semiSymmetricNonMetricConnection_of_parallel
    {P : Π x : M, TangentSpace I x} (hP : CMDiff ∞ (T% P))
    (hpar : ∀ y : M, leviCivitaConnection I M P y = 0)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M P) ∞]
    (x : M) (u : TangentSpace I x) :
    TauCeti.bilinFormToEnd ((semiSymmetricNonMetricConnection I M P).ricciTensor x) u =
      TauCeti.bilinFormToEnd ((leviCivitaConnection I M).ricciTensor x) u +
        (((Module.finrank ℝ E : ℝ) - 1) * ⟪u, P x⟫_ℝ) • P x := by
  rw [bilinFormToEnd_ricciTensor_semiSymmetricNonMetricConnection hP x u, hpar x]
  simp only [zero_apply, zero_sub, smul_neg, sub_neg_eq_add, smul_smul]

/-- Scalar curvature of `∇̂` for a parallel generator `P`:
`r̂(x) = r(x) + (n - 1) ‖P(x)‖²`. -/
theorem scalarCurvature_semiSymmetricNonMetricConnection_of_parallel
    {P : Π x : M, TangentSpace I x} (hP : CMDiff ∞ (T% P))
    (hpar : ∀ y : M, leviCivitaConnection I M P y = 0)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M P) ∞]
    (x : M) :
    (semiSymmetricNonMetricConnection I M P).scalarCurvature x =
      (leviCivitaConnection I M).scalarCurvature x +
        ((Module.finrank ℝ E : ℝ) - 1) * ‖P x‖ ^ 2 := by
  have hdiv : TauCeti.Manifold.divergence I P x = 0 := by
    rw [TauCeti.Manifold.divergence_def, hpar x]; simp
  rw [scalarCurvature_semiSymmetricNonMetricConnection hP x, hdiv]; ring

/-- For a parallel generator `P`, every curvature value `R̂(u, v) w` is orthogonal to `P x`:
`⟪R̂(u, v) w, P x⟫ = 0`. -/
theorem inner_curvatureTensor_semiSymmetricNonMetricConnection_parallel
    {P : Π x : M, TangentSpace I x} (hP : CMDiff ∞ (T% P))
    (hpar : ∀ y : M, leviCivitaConnection I M P y = 0)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M P) ∞]
    (x : M) (u v w : TangentSpace I x) :
    ⟪(semiSymmetricNonMetricConnection I M P).curvatureTensor x u v w, P x⟫_ℝ = 0 := by
  have hR : ⟪(leviCivitaConnection I M).curvatureTensor x u v w, P x⟫_ℝ = 0 := by
    rw [inner_curvatureTensor_leviCivita_eq_neg,
      curvatureTensor_leviCivita_apply_parallel hP hpar x u v, inner_zero_left, neg_zero]
  rw [curvatureTensor_semiSymmetricNonMetricConnection_of_parallel hP hpar x u v w,
    inner_sub_left, inner_add_left, hR, real_inner_smul_left, real_inner_smul_left]; ring

/-- **No constant-curvature form for parallel non-metric connections**: in dimension at least `2`,
if `P` is parallel and `P x ≠ 0`, then the curvature tensor `R̂` of `∇̂` at `x` cannot have the
constant-curvature form `κ (⟪v, w⟫ u - ⟪u, w⟫ v)` for any scalar `κ : ℝ`. -/
theorem not_constantCurvature_semiSymmetricNonMetricConnection_of_parallel
    {P : Π x : M, TangentSpace I x} (hP : CMDiff ∞ (T% P))
    (hpar : ∀ y : M, leviCivitaConnection I M P y = 0)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M P) ∞]
    (hdim : 2 ≤ Module.finrank ℝ E) {x : M} (hPx : P x ≠ 0) :
    ¬ ∃ κ : ℝ, ∀ u v w : TangentSpace I x,
      (semiSymmetricNonMetricConnection I M P).curvatureTensor x u v w =
        κ • (⟪v, w⟫_ℝ • u - ⟪u, w⟫_ℝ • v) := by
  rintro ⟨κ, hκ⟩
  have hPpos : 0 < ⟪P x, P x⟫_ℝ := real_inner_self_pos.mpr hPx
  have hdim' : 2 ≤ Module.finrank ℝ (TangentSpace I x) := by
    simpa only [TauCeti.finrank_tangentSpace] using hdim
  -- Pick a nonzero vector `e` orthogonal to `P x` using two distinct orthonormal basis vectors.
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let b₀ : TangentSpace I x := b ⟨0, by omega⟩
  let b₁ : TangentSpace I x := b ⟨1, by omega⟩
  have hb01 : ⟪b₀, b₁⟫_ℝ = 0 := by
    have hne : (⟨0, by omega⟩ : Fin (Module.finrank ℝ (TangentSpace I x))) ≠ ⟨1, by omega⟩ :=
      fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
    simp only [b₀, b₁, orthonormal_iff_ite.mp b.orthonormal, hne, ↓reduceIte]
  have hb00 : ⟪b₀, b₀⟫_ℝ = 1 := b.inner_eq_one ⟨0, by omega⟩
  have hb11 : ⟪b₁, b₁⟫_ℝ = 1 := b.inner_eq_one ⟨1, by omega⟩
  have hex : ∃ w : TangentSpace I x, ⟪w, P x⟫_ℝ = 0 ∧ w ≠ 0 := by
    let c₀ : ℝ := ⟪b₀, P x⟫_ℝ / ⟪P x, P x⟫_ℝ
    let c₁ : ℝ := ⟪b₁, P x⟫_ℝ / ⟪P x, P x⟫_ℝ
    have horth (u : TangentSpace I x) :
        ⟪u - (⟪u, P x⟫_ℝ / ⟪P x, P x⟫_ℝ) • P x, P x⟫_ℝ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hPpos.ne', sub_self]
    by_cases h0 : b₀ - c₀ • P x ≠ 0
    · exact ⟨b₀ - c₀ • P x, horth b₀, h0⟩
    · refine ⟨b₁ - c₁ • P x, horth b₁, fun h1 ↦ ?_⟩
      push Not at h0
      have hb0eq : b₀ = c₀ • P x := sub_eq_zero.mp h0
      have hb1eq : b₁ = c₁ • P x := sub_eq_zero.mp h1
      have h0sq : c₀ ^ 2 * ⟪P x, P x⟫_ℝ = 1 := by
        have h := hb00; rw [hb0eq, real_inner_smul_left, real_inner_smul_right] at h; nlinarith
      have h1sq : c₁ ^ 2 * ⟪P x, P x⟫_ℝ = 1 := by
        have h := hb11; rw [hb1eq, real_inner_smul_left, real_inner_smul_right] at h; nlinarith
      have hprod : c₀ * c₁ * ⟪P x, P x⟫_ℝ = 0 := by
        have h := hb01; rw [hb0eq, hb1eq, real_inner_smul_left, real_inner_smul_right] at h
        linarith
      nlinarith
  obtain ⟨e, heP, he0⟩ := hex
  have hepos : 0 < ⟪e, e⟫_ℝ := real_inner_self_pos.mpr he0
  -- Step 1: `⟪R̂(P x, e) e, P x⟫ = 0` forces `κ = 0`.
  have heP' : ⟪P x, e⟫_ℝ = 0 := by rw [real_inner_comm]; exact heP
  have h1 := inner_curvatureTensor_semiSymmetricNonMetricConnection_parallel hP hpar x (P x) e e
  rw [hκ (P x) e e, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, heP', zero_mul, sub_zero] at h1
  have hκ0 : κ = 0 :=
    (mul_eq_zero.mp h1).resolve_right (mul_ne_zero hepos.ne' hPpos.ne')
  -- Step 2: Evaluating `R̂(e, P x) (P x)` with `κ = 0` contradicts `P x ≠ 0` and `e ≠ 0`.
  have h2 := hκ e (P x) (P x)
  rw [hκ0, zero_smul, curvatureTensor_semiSymmetricNonMetricConnection_of_parallel hP hpar,
    curvatureTensor_leviCivita_apply_parallel hP hpar, zero_add, heP, zero_mul, zero_smul,
    sub_zero] at h2
  have h2' := congrArg (fun z ↦ ⟪z, e⟫_ℝ) h2
  rw [real_inner_smul_left, inner_zero_left] at h2'
  have hpos : 0 < ⟪P x, P x⟫_ℝ * ⟪P x, P x⟫_ℝ * ⟪e, e⟫_ℝ :=
    mul_pos (mul_pos hPpos hPpos) hepos
  linarith

end ParallelGenerator

/-! ### Section 6: Concrete witnesses on Euclidean `ℝ³` -/

section EuclideanWitnesses

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "e3Vec" =>
  fun (x : E3) (i : Fin 3) ↦ @id (TangentSpace 𝓘(ℝ, E3) x) (EuclideanSpace.single i (1 : ℝ))
local notation "e3Unit0" => fun (x : E3) ↦ e3Vec x 0

private theorem inner_e3Vec (x : E3) (i j : Fin 3) :
    ⟪e3Vec x i, e3Vec x j⟫_ℝ = if i = j then 1 else 0 := by
  change ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ = _
  rw [EuclideanSpace.inner_single_left]; simp [PiLp.single_apply]

private theorem norm_sq_e3Vec (x : E3) (i : Fin 3) :
    ‖e3Vec x i‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_e3Vec]; simp

private theorem contMDiff_e3Vec (i : Fin 3) : CMDiff ∞ (T% (fun x : E3 ↦ e3Vec x i)) :=
  (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const

private theorem leviCivita_e3Vec (i : Fin 3) (x : E3) :
    leviCivitaConnection 𝓘(ℝ, E3) E3 (fun y ↦ e3Vec y i) x = 0 :=
  TauCeti.Manifold.leviCivitaConnection_const_model_space (EuclideanSpace.single i (1 : ℝ)) x

private theorem finrank_euclid3_local : Module.finrank ℝ E3 = 3 := by simp

private theorem contMDiff_constUnitFieldEuclid3_local : CMDiff ∞ (T% constUnitFieldEuclid3) := by
  let _ : IsManifold 𝓘(ℝ, E3) 2 E3 := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : E3 ↦ TangentSpace 𝓘(ℝ, E3) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hcoord (i : Fin 3) :
      ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ (fun x : E3 ↦ ⟪e3Vec x i, constUnitFieldEuclid3 x⟫_ℝ) := by
    let j : Fin 3 := i + 1
    have hji : j ≠ i := by fin_cases i <;> decide
    have happly : CMDiff ∞ (T% (fun x : E3 ↦
        semiSymmetricMetricConnection 𝓘(ℝ, E3) E3 constUnitFieldEuclid3
          (fun y ↦ e3Vec y i) x (e3Vec x j))) :=
      (semiSymmetricMetricConnection 𝓘(ℝ, E3) E3 constUnitFieldEuclid3).contMDiff_apply
        (contMDiff_e3Vec j) (contMDiff_e3Vec i)
    have hinner : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ (fun x : E3 ↦
        ⟪semiSymmetricMetricConnection 𝓘(ℝ, E3) E3 constUnitFieldEuclid3
          (fun y ↦ e3Vec y i) x (e3Vec x j), e3Vec x j⟫_ℝ) :=
      ContMDiff.inner_bundle (IB := 𝓘(ℝ, E3)) (F := E3)
        (E := fun x : E3 ↦ TangentSpace 𝓘(ℝ, E3) x) (b := id) happly (contMDiff_e3Vec j)
    refine hinner.congr fun x ↦ ?_
    rw [semiSymmetricMetricConnection_apply, leviCivita_e3Vec i x, zero_apply, zero_add,
      inner_e3Vec x j i, ite_eq_right hji, zero_smul, sub_zero, real_inner_smul_left,
      inner_e3Vec x j j, ite_eq_left rfl, mul_one]
  have hsum : CMDiff ∞ (T% (fun x : E3 ↦
      (⟪e3Vec x 0, constUnitFieldEuclid3 x⟫_ℝ • e3Vec x 0 +
        ⟪e3Vec x 1, constUnitFieldEuclid3 x⟫_ℝ • e3Vec x 1) +
        ⟪e3Vec x 2, constUnitFieldEuclid3 x⟫_ℝ • e3Vec x 2)) :=
    (((hcoord 0).smul_section (contMDiff_e3Vec 0)).add_section
      ((hcoord 1).smul_section (contMDiff_e3Vec 1))).add_section
      ((hcoord 2).smul_section (contMDiff_e3Vec 2))
  refine hsum.congr fun x ↦ ?_
  congr 1
  have hv (v : E3) :
      v = (⟪EuclideanSpace.single (0 : Fin 3) (1 : ℝ), v⟫_ℝ •
            EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          ⟪EuclideanSpace.single (1 : Fin 3) (1 : ℝ), v⟫_ℝ •
            EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
          ⟪EuclideanSpace.single (2 : Fin 3) (1 : ℝ), v⟫_ℝ •
            EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    ext k
    fin_cases k <;>
      simp [EuclideanSpace.inner_single_left, Fin.isValue]
  exact hv (constUnitFieldEuclid3 x)

/-- Smoothness of the Agashe–Chafle semi-symmetric non-metric connection generated by
`constUnitFieldEuclid3`. -/
instance instContMDiffCovariantDerivativeNonMetricConstEuclid3 :
    ContMDiffCovariantDerivative
      (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 constUnitFieldEuclid3) ∞ :=
  contMDiffCovariantDerivative_semiSymmetricNonMetricConnection
    contMDiff_constUnitFieldEuclid3_local

/-- Smoothness of the Agashe–Chafle semi-symmetric non-metric connection generated by the constant
unit coordinate field `e₀` on `EuclideanSpace ℝ (Fin 3)`. -/
instance instContMDiffCovariantDerivativeNonMetricUnit0Euclid3 :
    ContMDiffCovariantDerivative
      (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 e3Unit0) ∞ :=
  contMDiffCovariantDerivative_semiSymmetricNonMetricConnection (contMDiff_e3Vec 0)

/-- On `EuclideanSpace ℝ (Fin 3)`, the Agashe–Chafle connection generated by `e₀` is
semi-symmetric with generator `e₀`. -/
theorem semiSymmetricNonMetricConnection_const_euclid3_isSemiSymmetric :
    (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 constUnitFieldEuclid3).IsSemiSymmetric
      constUnitFieldEuclid3 :=
  semiSymmetricNonMetricConnection_isSemiSymmetric constUnitFieldEuclid3

/-- On `EuclideanSpace ℝ (Fin 3)`, the Agashe–Chafle connection generated by `e₀` is not
metric-compatible. -/
theorem semiSymmetricNonMetricConnection_const_euclid3_not_isMetricCompatible :
    ¬ CovariantDerivative.IsMetricCompatible (V := fun x : E3 ↦ TangentSpace 𝓘(ℝ, E3) x)
      (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 constUnitFieldEuclid3) := by
  rw [isMetricCompatible_semiSymmetricNonMetricConnection_iff
    (by rw [finrank_euclid3_local]; decide)]
  exact (isHaydenConnection_semiSymmetricMetricConnection_iff
    (by rw [finrank_euclid3_local]; decide) constUnitFieldEuclid3).mp
    semiSymmetricMetricConnection_const_euclid3_isHayden

/-- On `EuclideanSpace ℝ (Fin 3)` with `P = e₀`, the Agashe–Chafle scalar curvature equals `2`. -/
theorem semiSymmetricNonMetricConnection_const_euclid3_scalarCurvature (x : E3) :
    (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 e3Unit0).scalarCurvature x = 2 := by
  rw [scalarCurvature_semiSymmetricNonMetricConnection_of_parallel
      (contMDiff_e3Vec 0) (leviCivita_e3Vec 0) x,
    TauCeti.Manifold.scalarCurvature_leviCivitaConnection_model_space, finrank_euclid3_local,
    norm_sq_e3Vec]
  norm_num

/-- On `EuclideanSpace ℝ (Fin 3)` with `P = e₀`, `Riĉ(e₀, e₀) = 2`. -/
theorem semiSymmetricNonMetricConnection_const_euclid3_ricci_zero (x : E3) :
    (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 e3Unit0).ricciTensor x
        (e3Vec x 0) (e3Vec x 0) = 2 := by
  rw [ricciTensor_semiSymmetricNonMetricConnection_of_parallel
      (contMDiff_e3Vec 0) (leviCivita_e3Vec 0) x,
    TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space, finrank_euclid3_local,
    inner_e3Vec]
  norm_num

/-- On `EuclideanSpace ℝ (Fin 3)` with `P = e₀`, `Riĉ(e₁, e₁) = 0`. -/
theorem semiSymmetricNonMetricConnection_const_euclid3_ricci_one (x : E3) :
    (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 e3Unit0).ricciTensor x
        (e3Vec x 1) (e3Vec x 1) = 0 := by
  rw [ricciTensor_semiSymmetricNonMetricConnection_of_parallel
      (contMDiff_e3Vec 0) (leviCivita_e3Vec 0) x,
    TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space, finrank_euclid3_local,
    inner_e3Vec]
  norm_num

/-- On `EuclideanSpace ℝ (Fin 3)` with `P = e₀`, the Agashe–Chafle connection is projectively
flat: `P̂_x = 0`. -/
theorem semiSymmetricNonMetricConnection_const_euclid3_projectiveCurvature (x : E3) :
    (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 constUnitFieldEuclid3).projectiveCurvature x =
      0 := by
  rw [projectiveCurvature_semiSymmetricNonMetricConnection contMDiff_constUnitFieldEuclid3_local
    (by rw [finrank_euclid3_local]; decide) x]
  ext u v w
  simp [projectiveCurvature_apply,
    TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space]

/-- On `EuclideanSpace ℝ (Fin 3)` with `P = e₀`, the Agashe–Chafle connection does not have
constant-curvature form at any point `x`. -/
theorem semiSymmetricNonMetricConnection_const_euclid3_not_constantCurvature (x : E3) :
    ¬ ∃ κ : ℝ, ∀ u v w : TangentSpace 𝓘(ℝ, E3) x,
      (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 constUnitFieldEuclid3).curvatureTensor x
          u v w =
        κ • (⟪v, w⟫_ℝ • u - ⟪u, w⟫_ℝ • v) := by
  rintro ⟨κ, hκ⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E3) x)
  have hric_const (u v : TangentSpace 𝓘(ℝ, E3) x) :
      (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 constUnitFieldEuclid3).ricciTensor x u v =
        2 * κ * ⟪u, v⟫_ℝ := by
    rw [(semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3
      constUnitFieldEuclid3).ricciTensor_eq_sum_inner x b u v]
    have hsum : ∑ i, ⟪b i, v⟫_ℝ * ⟪b i, u⟫_ℝ = ⟪u, v⟫_ℝ := by
      simpa only [real_inner_comm (b _) v, real_inner_comm u v] using
        b.sum_inner_mul_inner v u
    simp only [hκ, real_inner_smul_right, inner_sub_right, b.inner_eq_one,
      mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, TauCeti.finrank_tangentSpace, finrank_euclid3_local, hsum]
    ring
  have halpha (u v : TangentSpace 𝓘(ℝ, E3) x) :
      semiSymmetricNonMetricAlpha (I := 𝓘(ℝ, E3)) constUnitFieldEuclid3 x u v =
        -(κ * ⟪u, v⟫_ℝ) := by
    have h := ricciTensor_semiSymmetricNonMetricConnection
      contMDiff_constUnitFieldEuclid3_local x u v
    rw [hric_const u v, TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space,
      finrank_euclid3_local] at h
    norm_num at h
    linarith
  let c : ℝ := κ - (TauCeti.Manifold.divergence 𝓘(ℝ, E3) constUnitFieldEuclid3 x +
    ⟪constUnitFieldEuclid3 x, constUnitFieldEuclid3 x⟫_ℝ)
  have hric_met (u v : TangentSpace 𝓘(ℝ, E3) x) :
      (semiSymmetricMetricConnection 𝓘(ℝ, E3) E3 constUnitFieldEuclid3).ricciTensor x u v =
        c * ⟪u, v⟫_ℝ := by
    have h := ricciTensor_semiSymmetricMetricConnection
      contMDiff_constUnitFieldEuclid3_local x u v
    have ha :
        ⟪leviCivitaConnection 𝓘(ℝ, E3) E3 constUnitFieldEuclid3 x u, v⟫_ℝ -
          ⟪u, constUnitFieldEuclid3 x⟫_ℝ * ⟪v, constUnitFieldEuclid3 x⟫_ℝ = -(κ * ⟪u, v⟫_ℝ) := by
      have ha' := halpha u v
      rw [semiSymmetricNonMetricAlpha_def] at ha'
      dsimp only at ha'
      rwa [real_inner_comm (leviCivitaConnection 𝓘(ℝ, E3) E3 constUnitFieldEuclid3 x u) v] at ha'
    rw [TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space, finrank_euclid3_local,
      LinearMap.zero_apply, LinearMap.zero_apply] at h
    have h32 : ((3 : ℕ) : ℝ) - 2 = 1 := by norm_num
    rw [h32] at h
    dsimp only [c]
    linarith
  have hc_ne : c ≠ 0 := by
    intro hc0
    have h1 := semiSymmetricMetricConnection_const_euclid3_ricci_one x
    rw [hric_met, hc0, zero_mul] at h1
    norm_num at h1
  have he0_inner : ⟪euclid3BasisVec x 0, euclid3BasisVec x 0⟫_ℝ = 0 := by
    have h0 := semiSymmetricMetricConnection_const_euclid3_ricci_zero x
    rw [hric_met] at h0
    exact (mul_eq_zero.mp h0).resolve_left hc_ne
  have he0 : euclid3BasisVec x 0 = 0 := inner_self_eq_zero.mp he0_inner
  have hrot := semiSymmetricMetricConnection_rot_euclid3_ricci_ne_swap x
  rw [he0] at hrot
  simp at hrot

end EuclideanWitnesses

end CovariantDerivative

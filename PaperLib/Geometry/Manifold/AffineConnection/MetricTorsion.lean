module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Surface
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Affine
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting

/-!
# Metric Connections with Prescribed Torsion and Surface Commutation

This module develops the general Hayden–Cartan theory of metric-compatible affine connections with
prescribed skew-symmetric torsion on smooth Riemannian manifolds, together with the torsion
commutation identity for covariant derivatives along parametrized surfaces.

Given a finite-dimensional Riemannian manifold `(M, g)` and a fiberwise bilinear tangent bundle
field `τ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x`, the
**contorsion one-form** `contorsionForm I M τ` is characterized against the metric by
`2 ⟪K(y₀, x₀), z₀⟫ = ⟪τ(z₀, x₀), y₀⟫ - ⟪τ(y₀, z₀), x₀⟫ + ⟪τ(x₀, y₀), z₀⟫` whenever `τ` is
skew-symmetric. Adding `contorsionForm I M τ` to the Levi-Civita connection produces the unique
metric-compatible connection `connectionWithTorsion I M τ` whose torsion tensor equals `τ`.
On a Hausdorff `C^∞` Riemannian manifold, this establishes an explicit affine bijection
`metricConnectionEquivSkewTorsion` between smooth metric-compatible connections (modulo agreement on
differentiable vector fields) and smooth skew-symmetric `(1, 2)`-tensor fields.

For an arbitrary affine connection `∇` (with no metric assumption) and a `C²` parametrized surface
`f : ℝ → ℝ → M`, the commutator of mixed covariant derivatives along the coordinate curves equals
the torsion evaluated on the coordinate velocities:
`D_v (∂_u f) - D_u (∂_v f) = T(∂_v f, ∂_u f)`.

## Main declarations

* `PaperLib.CovariantDerivative.contorsionForm`,
  `PaperLib.CovariantDerivative.contorsionForm_apply`,
  `PaperLib.CovariantDerivative.contorsionForm_zero`,
  `PaperLib.CovariantDerivative.two_mul_inner_contorsionForm`.
* `PaperLib.CovariantDerivative.connectionWithTorsion`,
  `PaperLib.CovariantDerivative.connectionWithTorsion_def`,
  `PaperLib.CovariantDerivative.connectionWithTorsion_apply`,
  `PaperLib.CovariantDerivative.connectionWithTorsion_zero`,
  `PaperLib.CovariantDerivative.isMetricCompatible_connectionWithTorsion`,
  `PaperLib.CovariantDerivative.torsion_connectionWithTorsion`,
  `PaperLib.CovariantDerivative.two_inner_connectionWithTorsion_apply`,
  `PaperLib.CovariantDerivative.difference_connectionWithTorsion_eq_zero`,
  `PaperLib.CovariantDerivative.eq_connectionWithTorsion_of_isMetricCompatible`.
* `PaperLib.CovariantDerivative.torsion_affineCombination`,
  `PaperLib.CovariantDerivative.contMDiff_contorsionForm`,
  `PaperLib.CovariantDerivative.contMDiffCovariantDerivative_connectionWithTorsion`,
  `PaperLib.CovariantDerivative.contMDiff_torsion`.
* `PaperLib.CovariantDerivative.ContMDiffSkewTwoTensor`,
  `PaperLib.CovariantDerivative.SmoothMetricConnection`,
  `PaperLib.CovariantDerivative.SmoothMetricConnection.agreeOnDiffSetoid`,
  `PaperLib.CovariantDerivative.metricConnectionEquivSkewTorsion`,
  `PaperLib.CovariantDerivative.metricConnectionEquivSkewTorsion_affineCombination`.
* `PaperLib.CovariantDerivative.torsion_eq_christoffelMap_sub`,
  `PaperLib.CovariantDerivative.alongCurve_curveVelocity_fst_sub_snd`.
* `PaperLib.CovariantDerivative.euclid3SkewTwoTensor`,
  `PaperLib.CovariantDerivative.euclid3SkewTwoTensor_apply`,
  `PaperLib.CovariantDerivative.alongCurve_curveVelocity_euclid3_ne_zero`.

## References

* É. Cartan, *Sur les variétés à connexion affine et la théorie de la relativité généralisée*,
  Ann. Sci. École Norm. Sup. (3) 40 (1923), 325–412.
* H. A. Hayden, *Sub-spaces of a space with torsion*, Proc. London Math. Soc. (2) 34 (1932),
  27–50.
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapters II–III.
* I. Agricola, *The Srní lectures on non-integrable geometries with torsion*, Arch. Math. (Brno)
  42 (2006), suppl., 5–84.
* Chengjie Yu, *Canonical connection and a geometric proof of the Frobenius theorem*,
  arXiv:2504.19092 (2025) (source licensed under CC BY 4.0).
-/

public section

open Bundle FiberBundle Manifold Module Riemannian.Tensor VectorField
open _root_.CovariantDerivative TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace PaperLib.CovariantDerivative

/-! ### Section 1: The contorsion endomorphism-valued one-form -/

section ContorsionForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The **contorsion one-form** associated to a `(1, 2)`-tensor `τ` on the tangent bundle of a
Riemannian manifold `(M, g)`. Following Mathlib's `CovariantDerivative` argument convention (where
the differentiated vector precedes the tangent direction), `contorsionForm I M τ x y₀ x₀` is the
contorsion applied to section value `y₀` in direction `x₀`:
`K(y₀, x₀) = (1 / 2) • (τ(x₀, y₀) - ♯(⟨y₀, τ(x₀, ·)⟩ + ⟨x₀, τ(y₀, ·)⟩))`. -/
def contorsionForm
    (τ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  exact
    (LinearMap.mk₂ ℝ
      (fun y₀ x₀ ↦ (1 / 2 : ℝ) •
        (τ x x₀ y₀ -
          rieszDual (I := I) x
            (((innerSL ℝ (E := TangentSpace I x) y₀).comp (τ x x₀)) +
              ((innerSL ℝ (E := TangentSpace I x) x₀).comp (τ x y₀)))))
      (fun y₁ y₂ x₀ ↦ by
        simp only [map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
          smul_sub, smul_add]
        abel)
      (fun c y₀ x₀ ↦ by
        have hlin (w₁ w₂ : TangentSpace I x) :
            (innerSL ℝ (E := TangentSpace I x) (c • w₁)).comp (τ x w₂) =
              c • (innerSL ℝ (E := TangentSpace I x) w₁).comp (τ x w₂) := by ext z; simp
        rw [hlin]
        simp only [map_smul, ContinuousLinearMap.comp_smul, ← smul_add, smul_sub,
          smul_comm (1 / 2 : ℝ) c])
      (fun y₀ x₁ x₂ ↦ by
        simp only [map_add, add_apply, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
          smul_sub, smul_add]
        abel)
      (fun c y₀ x₀ ↦ by
        have hlin (w₁ w₂ : TangentSpace I x) :
            (innerSL ℝ (E := TangentSpace I x) (c • w₁)).comp (τ x w₂) =
              c • (innerSL ℝ (E := TangentSpace I x) w₁).comp (τ x w₂) := by ext z; simp
        rw [hlin]
        simp only [map_smul, smul_apply, ContinuousLinearMap.comp_smul, ← smul_add, smul_sub,
          smul_comm (1 / 2 : ℝ) c])).toContinuousBilinearMap

/-- Pointwise evaluation of `contorsionForm` in terms of `Riemannian.Tensor.rieszDual`. -/
theorem contorsionForm_apply
    (τ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) (x : M)
    (y₀ x₀ : TangentSpace I x) :
    contorsionForm I M τ x y₀ x₀ = (1 / 2 : ℝ) • (τ x x₀ y₀ - rieszDual (I := I) x
      (((innerSL ℝ (E := TangentSpace I x) y₀).comp (τ x x₀)) +
        ((innerSL ℝ (E := TangentSpace I x) x₀).comp (τ x y₀)))) := (rfl)

/-- The contorsion form of the zero tensor vanishes identically. -/
@[simp]
theorem contorsionForm_zero :
    contorsionForm I M (0 : Π x : M,
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) = 0 := by
  ext x y₀ x₀
  rw [contorsionForm_apply]
  simp only [Pi.zero_apply, zero_apply, ContinuousLinearMap.comp_zero,
    add_zero, (rieszDual (I := I) x).map_zero, sub_self, smul_zero]

variable {I M}

/-- **Metric pairing identity for the contorsion form**: when `τ x` is skew-symmetric, twice the
inner product `⟪contorsionForm I M τ x y₀ x₀, z₀⟫` equals
`⟪τ x z₀ x₀, y₀⟫ - ⟪τ x y₀ z₀, x₀⟫ + ⟪τ x x₀ y₀, z₀⟫`. -/
theorem two_mul_inner_contorsionForm
    {τ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x} {x : M}
    (hτ : ∀ u v : TangentSpace I x, τ x u v = -τ x v u)
    (y₀ x₀ z₀ : TangentSpace I x) :
    2 * ⟪contorsionForm I M τ x y₀ x₀, z₀⟫_ℝ =
      ⟪τ x z₀ x₀, y₀⟫_ℝ - ⟪τ x y₀ z₀, x₀⟫_ℝ + ⟪τ x x₀ y₀, z₀⟫_ℝ := by
  rw [contorsionForm_apply, real_inner_smul_left, inner_sub_left, inner_rieszDual]
  simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [hτ x₀ z₀, inner_neg_right, real_inner_comm y₀ (τ x z₀ x₀), real_inner_comm x₀ (τ x y₀ z₀)]
  ring

/-- When `τ x` is skew-symmetric, `contorsionForm I M τ x` is skew-adjoint in its fiber argument
for every fixed tangent direction `x₀`. -/
theorem inner_contorsionForm_add_inner_contorsionForm_eq_zero
    {τ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x} {x : M}
    (hτ : ∀ u v : TangentSpace I x, τ x u v = -τ x v u)
    (x₀ u v : TangentSpace I x) :
    ⟪contorsionForm I M τ x u x₀, v⟫_ℝ + ⟪u, contorsionForm I M τ x v x₀⟫_ℝ = 0 := by
  have h1 := two_mul_inner_contorsionForm hτ u x₀ v
  have h2 := two_mul_inner_contorsionForm hτ v x₀ u
  rw [real_inner_comm (contorsionForm I M τ x v x₀) u]
  rw [hτ v x₀, hτ u v] at h1
  rw [hτ u x₀] at h2
  simp only [inner_neg_left] at h1 h2
  linarith

end ContorsionForm

/-! ### Section 2: Metric connection with prescribed torsion and uniqueness -/

section ConnectionWithTorsion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The **metric connection with prescribed torsion** `τ` on `(M, g)`, obtained by adding the
contorsion form `contorsionForm I M τ` to the Levi-Civita connection. -/
def connectionWithTorsion
    (τ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  (leviCivitaConnection I M).addOneForm (contorsionForm I M τ)

/-- Unfolding identity for `connectionWithTorsion`. -/
theorem connectionWithTorsion_def
    (τ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :
    connectionWithTorsion I M τ = (leviCivitaConnection I M).addOneForm (contorsionForm I M τ) :=
  (rfl)

/-- Pointwise evaluation of `connectionWithTorsion` on a vector field `Y` at `x` along `v`. -/
@[simp]
theorem connectionWithTorsion_apply
    (τ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (Y : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    connectionWithTorsion I M τ Y x v =
      leviCivitaConnection I M Y x v + contorsionForm I M τ x (Y x) v := (rfl)

/-- For the zero torsion tensor, `connectionWithTorsion` reduces to `leviCivitaConnection`. -/
@[simp]
theorem connectionWithTorsion_zero :
    connectionWithTorsion I M
      (0 : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) =
      leviCivitaConnection I M := by ext Y x v; simp

/-- For any skew-symmetric `(1, 2)`-tensor `τ`, `connectionWithTorsion I M τ` is compatible with
the Riemannian metric. -/
theorem isMetricCompatible_connectionWithTorsion
    {τ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
    (hτ : ∀ (x : M) (u v : TangentSpace I x), τ x u v = -τ x v u) :
    CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x)
      (connectionWithTorsion I M τ) := by
  rw [connectionWithTorsion, (isMetricCompatible_leviCivitaConnection I).addOneForm_iff]
  intro x x₀ u v
  exact inner_contorsionForm_add_inner_contorsionForm_eq_zero (hτ x) x₀ u v

/-- For any skew-symmetric `(1, 2)`-tensor `τ`, the torsion tensor of `connectionWithTorsion I M τ`
is `τ`. -/
theorem torsion_connectionWithTorsion
    {τ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
    (hτ : ∀ (x : M) (u v : TangentSpace I x), τ x u v = -τ x v u) :
    (connectionWithTorsion I M τ).torsion = τ := by
  ext x u v
  have hLC : (leviCivitaConnection I M).torsion x u v = 0 := by
    rw [torsion_leviCivitaConnection_eq_zero I]
    simp
  rw [torsion_apply_eq_extend] at hLC ⊢
  simp only [FiberBundle.extend_apply_self, connectionWithTorsion_apply] at hLC ⊢
  have hsub :
      leviCivitaConnection I M (extend E v) x u + contorsionForm I M τ x v u -
        (leviCivitaConnection I M (extend E u) x v + contorsionForm I M τ x u v) -
        mlieBracket I (extend E u) (extend E v) x =
      (leviCivitaConnection I M (extend E v) x u -
        leviCivitaConnection I M (extend E u) x v -
        mlieBracket I (extend E u) (extend E v) x) +
        (contorsionForm I M τ x v u - contorsionForm I M τ x u v) := by
    abel
  rw [hsub, hLC, zero_add, contorsionForm_apply, contorsionForm_apply]
  have hcomm :
      ((innerSL ℝ (E := TangentSpace I x) v).comp (τ x u)) +
        ((innerSL ℝ (E := TangentSpace I x) u).comp (τ x v)) =
      ((innerSL ℝ (E := TangentSpace I x) u).comp (τ x v)) +
        ((innerSL ℝ (E := TangentSpace I x) v).comp (τ x u)) :=
    add_comm _ _
  rw [hcomm, ← smul_sub, sub_sub_sub_cancel_right, hτ x v u, sub_neg_eq_add, ← two_smul ℝ,
    smul_smul]
  norm_num

/-- Pointwise evaluation of `torsion_connectionWithTorsion`. -/
theorem torsion_connectionWithTorsion_apply
    {τ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
    (hτ : ∀ (x : M) (u v : TangentSpace I x), τ x u v = -τ x v u)
    (x : M) (u v : TangentSpace I x) :
    (connectionWithTorsion I M τ).torsion x u v = τ x u v := by
  rw [torsion_connectionWithTorsion I M hτ]

variable {I M}

/-- **Koszul-with-torsion formula**: for differentiable vector fields `X, Y, Z` at `x` and
skew-symmetric `τ x`, `2 ⟪connectionWithTorsion I M τ Y x (X x), Z x⟫` equals the Riemannian
Koszul expression plus `⟪τ(Z, X), Y⟫ - ⟪τ(Y, Z), X⟫ + ⟪τ(X, Y), Z⟫`. -/
theorem two_inner_connectionWithTorsion_apply
    {τ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
    {X Y Z : Π x : M, TangentSpace I x} {x : M}
    (hτ : ∀ u v : TangentSpace I x, τ x u v = -τ x v u)
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    2 * ⟪connectionWithTorsion I M τ Y x (X x), Z x⟫_ℝ =
      TauCeti.Manifold.koszul I X Y Z x +
        ⟪τ x (Z x) (X x), Y x⟫_ℝ - ⟪τ x (Y x) (Z x), X x⟫_ℝ + ⟪τ x (X x) (Y x), Z x⟫_ℝ := by
  rw [connectionWithTorsion_apply, inner_add_left, mul_add,
    two_inner_leviCivitaConnection_eq_koszul hX hY hZ,
    two_mul_inner_contorsionForm hτ (Y x) (X x) (Z x)]
  ring

/-- **Uniqueness of metric connections with prescribed torsion (difference form)**: if a
metric-compatible connection `cov` has torsion `τ`, then its difference one-form from
`connectionWithTorsion I M τ` vanishes identically. -/
theorem difference_connectionWithTorsion_eq_zero
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {τ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (htors : ∀ (x : M) (u v : TangentSpace I x), cov.torsion x u v = τ x u v) :
    cov.difference (connectionWithTorsion I M τ) = 0 := by
  have hτ : ∀ (x : M) (u v : TangentSpace I x), τ x u v = -τ x v u := fun x u v ↦ by
    rw [← htors x u v, ← htors x v u]
    exact cov.torsion_antisymm u v
  have hmetric' := isMetricCompatible_connectionWithTorsion I M hτ
  have htors' := torsion_connectionWithTorsion_apply I M hτ
  ext x y₀ x₀
  let D := cov.difference (connectionWithTorsion I M τ) x
  change D y₀ x₀ = 0
  have hskew (w u v : TangentSpace I x) : ⟪D u w, v⟫_ℝ + ⟪u, D v w⟫_ℝ = 0 :=
    hcov.inner_difference_add_inner_difference_eq_zero hmetric' x w u v
  have hsymm (u v : TangentSpace I x) : D v u = D u v := by
    rw [← sub_eq_zero]
    have hT₁ := htors x u v
    have hT₂ := htors' x u v
    rw [torsion_apply_eq_extend] at hT₁ hT₂
    simp only [FiberBundle.extend_apply_self] at hT₁ hT₂
    calc
      D v u - D u v
        = (cov (extend E v) x u - connectionWithTorsion I M τ (extend E v) x u) -
            (cov (extend E u) x v - connectionWithTorsion I M τ (extend E u) x v) := by
          simp only [D, difference_apply_eq_extend, sub_apply]
      _ = (cov (extend E v) x u - cov (extend E u) x v -
            mlieBracket I (extend E u) (extend E v) x) -
          (connectionWithTorsion I M τ (extend E v) x u -
            connectionWithTorsion I M τ (extend E u) x v -
            mlieBracket I (extend E u) (extend E v) x) := by
          abel
      _ = τ x u v - τ x u v := by rw [hT₁, hT₂]
      _ = 0 := sub_self _
  rw [← inner_self_eq_zero (𝕜 := ℝ)]
  suffices ∀ z : TangentSpace I x, ⟪D y₀ x₀, z⟫_ℝ = 0 from this (D y₀ x₀)
  intro z
  have hs₁ := hskew x₀ y₀ z
  have hs₂ := hskew z x₀ y₀
  have hs₃ := hskew y₀ z x₀
  rw [hsymm x₀ z, real_inner_comm (D x₀ z) y₀] at hs₁
  rw [hsymm z y₀, real_inner_comm (D z y₀) x₀] at hs₂
  rw [hsymm y₀ x₀, real_inner_comm (D y₀ x₀) z] at hs₃
  linarith

/-- **Uniqueness of metric connections with prescribed torsion (section form)**: any
metric-compatible connection `cov` with torsion `τ` agrees with `connectionWithTorsion I M τ` on
every vector field `Y` differentiable at `x`. -/
theorem eq_connectionWithTorsion_of_isMetricCompatible
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {τ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (htors : ∀ (x : M) (u v : TangentSpace I x), cov.torsion x u v = τ x u v)
    {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    cov Y x v = connectionWithTorsion I M τ Y x v := by
  have hd := congrArg (fun A ↦ A x (Y x) v) (difference_connectionWithTorsion_eq_zero hcov htors)
  simp only [cov.difference_apply (connectionWithTorsion I M τ) hY,
    sub_apply, Pi.zero_apply, zero_apply] at hd
  exact sub_eq_zero.mp hd

end ConnectionWithTorsion

/-! ### Section 3: Affine combinations of torsion, smoothness, and the affine bijection -/

section TorsionAffine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- The torsion of a point-dependent affine combination of two connections is the corresponding
pointwise affine combination of their torsions. -/
theorem torsion_affineCombination_fun
    (cov₀ cov₁ : CovariantDerivative I E (TangentSpace I : M → Type _))
    (f : M → ℝ) (x : M) (u v : TangentSpace I x) :
    (cov₀.affineCombination cov₁ f).torsion x u v =
      f x • cov₀.torsion x u v + (1 - f x) • cov₁.torsion x u v := by
  simp only [torsion_apply_eq_extend, affineCombination_toFun, Pi.add_apply, Pi.smul_apply',
    Pi.sub_apply, Pi.one_apply, add_apply, smul_apply, FiberBundle.extend_apply_self]
  module

/-- For scalar weights `t₀ + t₁ = 1`, the torsion of `cov₀.affineCombination cov₁ (fun _ ↦ t₀)` is
`t₀ • cov₀.torsion + t₁ • cov₁.torsion`. -/
theorem torsion_affineCombination
    (cov₀ cov₁ : CovariantDerivative I E (TangentSpace I : M → Type _))
    {t₀ t₁ : ℝ} (ht : t₀ + t₁ = 1) (x : M) (u v : TangentSpace I x) :
    (cov₀.affineCombination cov₁ (fun _ ↦ t₀)).torsion x u v =
      t₀ • cov₀.torsion x u v + t₁ • cov₁.torsion x u v := by
  have h1 : 1 - t₀ = t₁ := by linarith
  rw [torsion_affineCombination_fun, h1]

end TorsionAffine

section Smoothness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- The torsion tensor of any smooth (`C^∞`) covariant derivative on the tangent bundle of a
Hausdorff smooth manifold is a `C^∞` section of the bilinear endomorphism bundle. -/
theorem contMDiff_torsion
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E) x (cov.torsion x)) := by
  refine (TauCeti.Manifold.contMDiff_hom_iff (fun x ↦ cov.torsion x)).2 fun X hX ↦ ?_
  refine (TauCeti.Manifold.contMDiff_hom_iff (fun x ↦ cov.torsion x (X x))).2 fun Y hY ↦ ?_
  have hYX : CMDiff ∞ (T% (fun x ↦ cov Y x (X x))) :=
    cov.contMDiff_apply hX (by simpa using hY)
  have hXY : CMDiff ∞ (T% (fun x ↦ cov X x (Y x))) :=
    cov.contMDiff_apply hY (by simpa using hX)
  have hbr : CMDiff ∞ (T% (mlieBracket I X Y)) := contMDiff_mlieBracket hX hY
  refine ((hYX.sub_section hXY).sub_section hbr).congr fun x ↦ ?_
  change TotalSpace.mk' E x _ = TotalSpace.mk' E x _
  congr 1
  exact cov.torsion_apply (hX.mdifferentiable (by simp) x) (hY.mdifferentiable (by simp) x)

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- If `τ` is a `C^∞` `(1, 2)`-tensor field on a Hausdorff smooth Riemannian manifold, then its
contorsion one-form `contorsionForm I M τ` is also `C^∞`. -/
theorem contMDiff_contorsionForm
    {τ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
    (hτ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E) x (τ x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E) x (contorsionForm I M τ x)) := by
  let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  refine (TauCeti.Manifold.contMDiff_hom_iff (fun x ↦ contorsionForm I M τ x)).2 fun Y hY ↦ ?_
  refine (TauCeti.Manifold.contMDiff_hom_iff (fun x ↦ contorsionForm I M τ x (Y x))).2
    fun X hX ↦ ?_
  have hτXY : CMDiff ∞ (T% (fun x ↦ τ x (X x) (Y x))) :=
    (hτ.clm_bundle_apply hX).clm_bundle_apply hY
  let Φ : Π x : M, TangentSpace I x →L[ℝ] ℝ := fun x ↦
    ((innerSL ℝ (E := TangentSpace I x) (Y x)).comp (τ x (X x))) +
      ((innerSL ℝ (E := TangentSpace I x) (X x)).comp (τ x (Y x)))
  have hriesz : CMDiff ∞ (T% (fun x ↦ rieszDual (I := I) x (Φ x))) := by
    intro x
    refine contMDiffAt_rieszDual (I := I) (n := ∞) x (mem_chart_source H x) fun j ↦ ?_
    have hframe : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
        (fun y ↦ TotalSpace.mk' E y (chartLocalFrame (I := I) x j y)) x :=
      (contMDiffOn_chartLocalFrame (I := I) (n := ∞) x j).contMDiffAt
        ((trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x))
    have hτXE : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
        (fun y ↦ TotalSpace.mk' E y (τ y (X y) (chartLocalFrame (I := I) x j y))) x :=
      ((hτ x).clm_bundle_apply (hX x)).clm_bundle_apply hframe
    have hτYE : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
        (fun y ↦ TotalSpace.mk' E y (τ y (Y y) (chartLocalFrame (I := I) x j y))) x :=
      ((hτ x).clm_bundle_apply (hY x)).clm_bundle_apply hframe
    have h₁ : ContMDiffAt I 𝓘(ℝ) ∞
        (fun y ↦ ⟪Y y, τ y (X y) (chartLocalFrame (I := I) x j y)⟫_ℝ) x :=
      ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
        (hY x) hτXE
    have h₂ : ContMDiffAt I 𝓘(ℝ) ∞
        (fun y ↦ ⟪X y, τ y (Y y) (chartLocalFrame (I := I) x j y)⟫_ℝ) x :=
      ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
        (hX x) hτYE
    exact h₁.add h₂
  have hconst : ContMDiff I 𝓘(ℝ) ∞ (fun _ : M ↦ (1 / 2 : ℝ)) := contMDiff_const
  refine (hconst.smul_section (hτXY.sub_section hriesz)).congr fun x ↦ ?_
  change TotalSpace.mk' E x _ = TotalSpace.mk' E x _
  congr 1

/-- If `τ` is a `C^∞` `(1, 2)`-tensor field on a Hausdorff smooth Riemannian manifold, then
`connectionWithTorsion I M τ` is a smooth (`C^∞`) covariant derivative. -/
theorem contMDiffCovariantDerivative_connectionWithTorsion
    {τ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
    (hτ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E) x (τ x))) :
    ContMDiffCovariantDerivative (connectionWithTorsion I M τ) ∞ := by
  have hK := contMDiff_contorsionForm hτ
  refine ⟨⟨fun {σ} hσ ↦ ?_⟩⟩
  have hσ' : CMDiff ∞ (T% σ) := contMDiffOn_univ.mp (by simpa using hσ)
  rw [contMDiffOn_univ]
  refine (TauCeti.Manifold.contMDiff_hom_iff
    (fun x ↦ connectionWithTorsion I M τ σ x)).2 fun X hX ↦ ?_
  have hLC : CMDiff ∞ (T% (fun x ↦ leviCivitaConnection I M σ x (X x))) :=
    (leviCivitaConnection I M).contMDiff_apply hX (by simpa using hσ')
  have hKσX : CMDiff ∞ (T% (fun x ↦ contorsionForm I M τ x (σ x) (X x))) :=
    (hK.clm_bundle_apply hσ').clm_bundle_apply hX
  refine (hLC.add_section hKσX).congr fun x ↦ ?_
  change TotalSpace.mk' E x _ = TotalSpace.mk' E x _
  congr 1

end Smoothness

section SkewTwoTensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Bundled smooth (`C^∞`) skew-symmetric `(1, 2)`-tensor fields on the tangent bundle of `M`. -/
@[ext]
structure ContMDiffSkewTwoTensor where
  /-- Pointwise continuous bilinear map on tangent fibers. -/
  toFun : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x
  /-- Smoothness (`C^∞`) as a section of the bilinear endomorphism bundle. -/
  contMDiff' : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E) x (toFun x))
  /-- Pointwise skew-symmetry in the two tangent vector arguments. -/
  antisymm' : ∀ (x : M) (u v : TangentSpace I x), toFun x u v = -toFun x v u

namespace ContMDiffSkewTwoTensor

variable {I M}

attribute [coe] toFun

/-- Coercion of a `ContMDiffSkewTwoTensor` to its underlying fiberwise bilinear map. -/
instance instCoeFun : CoeFun (ContMDiffSkewTwoTensor I M)
    (fun _ ↦ Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) := ⟨toFun⟩

/-- Coercion of an explicit constructor of `ContMDiffSkewTwoTensor`. -/
@[simp]
theorem coe_mk (f : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (hf ha) :
    ((⟨f, hf, ha⟩ : ContMDiffSkewTwoTensor I M) :
      Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) = f := (rfl)

/-- Smoothness (`C^∞`) of a `ContMDiffSkewTwoTensor` as a hom-bundle section. -/
theorem contMDiff (τ : ContMDiffSkewTwoTensor I M) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E) x (τ x)) := τ.contMDiff'

/-- Pointwise skew-symmetry of a `ContMDiffSkewTwoTensor`. -/
theorem antisymm (τ : ContMDiffSkewTwoTensor I M) (x : M) (u v : TangentSpace I x) :
    τ x u v = -τ x v u := τ.antisymm' x u v

/-- A skew-symmetric `(1, 2)`-tensor vanishes on repeated tangent vector arguments. -/
@[simp]
theorem apply_self (τ : ContMDiffSkewTwoTensor I M) (x : M) (u : TangentSpace I x) :
    τ x u u = 0 := by
  have h2 : (2 : ℝ) • τ x u u = 0 := by
    rw [two_smul]; nth_rw 1 [τ.antisymm x u u]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Zero smooth skew-symmetric `(1, 2)`-tensor. -/
instance instZero : Zero (ContMDiffSkewTwoTensor I M) where
  zero :=
    { toFun := 0
      contMDiff' := by
        exact contMDiff_zeroSection ℝ
          (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
      antisymm' := fun _ _ _ ↦ by simp }

/-- Addition of smooth skew-symmetric `(1, 2)`-tensors. -/
instance instAdd : Add (ContMDiffSkewTwoTensor I M) where
  add τ₁ τ₂ :=
    { toFun := τ₁.toFun + τ₂.toFun
      contMDiff' := by exact ContMDiff.add_section τ₁.contMDiff' τ₂.contMDiff'
      antisymm' := fun x u v ↦ by
        simp only [Pi.add_apply, add_apply, τ₁.antisymm x u v, τ₂.antisymm x u v, neg_add_rev]
        abel }

/-- Negation of a smooth skew-symmetric `(1, 2)`-tensor. -/
instance instNeg : Neg (ContMDiffSkewTwoTensor I M) where
  neg τ :=
    { toFun := -τ.toFun
      contMDiff' := by exact ContMDiff.neg_section τ.contMDiff'
      antisymm' := fun x u v ↦ by
        simp only [Pi.neg_apply, neg_apply]; rw [τ.antisymm x u v, neg_neg] }

/-- Subtraction of smooth skew-symmetric `(1, 2)`-tensors. -/
instance instSub : Sub (ContMDiffSkewTwoTensor I M) where
  sub τ₁ τ₂ :=
    { toFun := τ₁.toFun - τ₂.toFun
      contMDiff' := by exact ContMDiff.sub_section τ₁.contMDiff' τ₂.contMDiff'
      antisymm' := fun x u v ↦ by
        simp only [Pi.sub_apply, sub_apply, τ₁.antisymm x u v, τ₂.antisymm x u v]; abel }

/-- Scalar multiplication on smooth skew-symmetric `(1, 2)`-tensors by real numbers. -/
instance instSMulReal : SMul ℝ (ContMDiffSkewTwoTensor I M) where
  smul c τ :=
    { toFun := (fun _ : M ↦ c) • τ.toFun
      contMDiff' :=
        ContMDiff.smul_section
          (F := E →L[ℝ] E →L[ℝ] E)
          (V := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
          (f := fun _ : M ↦ c) (s := τ.toFun) contMDiff_const τ.contMDiff'
      antisymm' := fun x u v ↦ by
        simp only [Pi.smul_apply', smul_apply, τ.antisymm x u v, smul_neg] }

/-- Coercion of the zero `ContMDiffSkewTwoTensor`. -/
@[simp] theorem coe_zero :
    ((0 : ContMDiffSkewTwoTensor I M) :
      Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) = 0 := (rfl)

/-- Pointwise evaluation of the zero `ContMDiffSkewTwoTensor`. -/
@[simp] theorem zero_apply (x : M) : (0 : ContMDiffSkewTwoTensor I M) x = 0 := (rfl)

/-- Pointwise evaluation of the sum of two `ContMDiffSkewTwoTensor`s. -/
@[simp]
theorem add_apply (τ₁ τ₂ : ContMDiffSkewTwoTensor I M) (x : M) : (τ₁ + τ₂) x = τ₁ x + τ₂ x := (rfl)

/-- Pointwise evaluation of the negation of a `ContMDiffSkewTwoTensor`. -/
@[simp] theorem neg_apply (τ : ContMDiffSkewTwoTensor I M) (x : M) : (-τ) x = -τ x := (rfl)

/-- Pointwise evaluation of the difference of two `ContMDiffSkewTwoTensor`s. -/
@[simp]
theorem sub_apply (τ₁ τ₂ : ContMDiffSkewTwoTensor I M) (x : M) : (τ₁ - τ₂) x = τ₁ x - τ₂ x := (rfl)

/-- Pointwise evaluation of a real scalar multiple of a `ContMDiffSkewTwoTensor`. -/
@[simp]
theorem smul_apply (c : ℝ) (τ : ContMDiffSkewTwoTensor I M) (x : M) : (c • τ) x = c • τ x := (rfl)

/-- Additive commutative group structure on `ContMDiffSkewTwoTensor I M`. -/
instance instAddCommGroup : AddCommGroup (ContMDiffSkewTwoTensor I M) where
  add_assoc a b c := by ext x u v; exact add_assoc _ _ _
  zero_add a := by ext x u v; exact zero_add _
  add_zero a := by ext x u v; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext x u v; exact neg_add_cancel _
  sub_eq_add_neg a b := by ext x u v; exact sub_eq_add_neg _ _
  add_comm a b := by ext x u v; exact add_comm _ _

/-- Real vector space structure on `ContMDiffSkewTwoTensor I M`. -/
instance instModuleReal : Module ℝ (ContMDiffSkewTwoTensor I M) where
  one_smul a := by ext x u v; exact one_smul ℝ _
  mul_smul r s a := by ext x u v; exact mul_smul r s _
  smul_zero r := by ext x u v; simp
  smul_add r a b := by ext x u v; exact smul_add r _ _
  add_smul r s a := by ext x u v; exact add_smul r s _
  zero_smul a := by ext x u v; exact zero_smul ℝ _

end ContMDiffSkewTwoTensor

end SkewTwoTensor

section SmoothMetricConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Bundled smooth (`C^∞`) metric-compatible connections on the tangent bundle of `(M, g)`. -/
@[ext]
structure SmoothMetricConnection where
  /-- Underlying covariant derivative on the tangent bundle. -/
  cov : CovariantDerivative I E (TangentSpace I : M → Type _)
  /-- Compatibility of `cov` with the Riemannian metric. -/
  isMetricCompatible' :
    CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov
  /-- Smoothness (`C^∞`) of `cov`. -/
  contMDiff' : ContMDiffCovariantDerivative cov ∞

namespace SmoothMetricConnection

/-- Typeclass instance registering smoothness of `c.cov` for `c : SmoothMetricConnection I M`. -/
instance instContMDiffCovariantDerivative (c : SmoothMetricConnection I M) :
    ContMDiffCovariantDerivative c.cov ∞ := c.contMDiff'

variable {I M} in
/-- Metric compatibility of `c.cov`. -/
theorem isMetricCompatible (c : SmoothMetricConnection I M) :
    CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) c.cov :=
  c.isMetricCompatible'

/-- The Levi-Civita connection packaged as a `SmoothMetricConnection`. -/
def leviCivita : SmoothMetricConnection I M :=
  ⟨leviCivitaConnection I M, isMetricCompatible_leviCivitaConnection I, inferInstance⟩

/-- Underlying covariant derivative of `SmoothMetricConnection.leviCivita`. -/
@[simp] theorem leviCivita_cov : (leviCivita I M).cov = leviCivitaConnection I M := (rfl)

variable {I M} in
/-- Scalar-weight affine combination `t₀ • c₀ + (1 - t₀) • c₁` of two smooth metric connections. -/
def affineCombination (c₀ c₁ : SmoothMetricConnection I M) (t₀ : ℝ) :
    SmoothMetricConnection I M where
  cov := c₀.cov.affineCombination c₁.cov (fun _ ↦ t₀)
  isMetricCompatible' := c₀.isMetricCompatible'.affineCombination c₁.isMetricCompatible' _
  contMDiff' := ContMDiffCovariantDerivative.affineCombination c₀.cov c₁.cov contMDiff_const
    c₀.contMDiff' c₁.contMDiff'

variable {I M} in
/-- Underlying covariant derivative of `SmoothMetricConnection.affineCombination`. -/
@[simp]
theorem affineCombination_cov (c₀ c₁ : SmoothMetricConnection I M) (t₀ : ℝ) :
    (c₀.affineCombination c₁ t₀).cov = c₀.cov.affineCombination c₁.cov (fun _ ↦ t₀) := (rfl)

/-- Equivalence relation identifying two `SmoothMetricConnection`s when their covariant derivatives
agree on every vector field differentiable at the base point. -/
def agreeOnDiffSetoid : Setoid (SmoothMetricConnection I M) where
  r c₁ c₂ := ∀ (σ : Π x : M, TangentSpace I x) (x : M),
    MDiffAt (T% σ) x → c₁.cov σ x = c₂.cov σ x
  iseqv :=
    { refl := fun _ _ _ _ ↦ rfl
      symm := fun h σ x hσ ↦ (h σ x hσ).symm
      trans := fun h₁₂ h₂₃ σ x hσ ↦ (h₁₂ σ x hσ).trans (h₂₃ σ x hσ) }

/-- Unfolding characterization of `SmoothMetricConnection.agreeOnDiffSetoid`. -/
theorem agreeOnDiffSetoid_rel (c₁ c₂ : SmoothMetricConnection I M) :
    @HasEquiv.Equiv (SmoothMetricConnection I M)
        (@instHasEquivOfSetoid _ (agreeOnDiffSetoid I M)) c₁ c₂ ↔
      ∀ (σ : Π x : M, TangentSpace I x) (x : M),
        MDiffAt (T% σ) x → c₁.cov σ x = c₂.cov σ x := Iff.rfl

/-- Scalar-weight affine combination descended to `Quotient (agreeOnDiffSetoid I M)`. -/
def quotientAffineCombination
    (q₀ q₁ : Quotient (agreeOnDiffSetoid I M)) (t₀ : ℝ) :
    Quotient (agreeOnDiffSetoid I M) :=
  Quotient.map₂ (fun c₀ c₁ ↦ c₀.affineCombination c₁ t₀)
    (fun c₀ c₀' h₀ c₁ c₁' h₁ σ x hσ ↦ by
      simp only [affineCombination_cov, affineCombination_toFun, Pi.add_apply, Pi.smul_apply',
        Pi.sub_apply, Pi.one_apply, h₀ σ x hσ, h₁ σ x hσ])
    q₀ q₁

/-- Evaluation of `quotientAffineCombination` on quotient representatives. -/
@[simp]
theorem quotientAffineCombination_mk (c₀ c₁ : SmoothMetricConnection I M) (t₀ : ℝ) :
    quotientAffineCombination I M (Quotient.mk (agreeOnDiffSetoid I M) c₀)
        (Quotient.mk (agreeOnDiffSetoid I M) c₁) t₀ =
      Quotient.mk (agreeOnDiffSetoid I M) (c₀.affineCombination c₁ t₀) := (rfl)

variable [T2Space M]

/-- The smooth metric connection with prescribed smooth skew-symmetric torsion `τ`. -/
def ofSkewTorsion (τ : ContMDiffSkewTwoTensor I M) : SmoothMetricConnection I M :=
  ⟨connectionWithTorsion I M τ, isMetricCompatible_connectionWithTorsion I M τ.antisymm,
    contMDiffCovariantDerivative_connectionWithTorsion τ.contMDiff⟩

/-- Underlying covariant derivative of `SmoothMetricConnection.ofSkewTorsion`. -/
@[simp]
theorem ofSkewTorsion_cov (τ : ContMDiffSkewTwoTensor I M) :
    (ofSkewTorsion I M τ).cov = connectionWithTorsion I M τ := (rfl)

variable {I M} in
/-- The bundled smooth skew-symmetric torsion tensor of a `SmoothMetricConnection`. -/
def skewTorsion (c : SmoothMetricConnection I M) : ContMDiffSkewTwoTensor I M :=
  ⟨c.cov.torsion, contMDiff_torsion c.cov, fun _ u v ↦ c.cov.torsion_antisymm u v⟩

variable {I M} in
/-- Pointwise evaluation of `SmoothMetricConnection.skewTorsion`. -/
@[simp]
theorem skewTorsion_apply (c : SmoothMetricConnection I M) (x : M) :
    c.skewTorsion x = c.cov.torsion x := (rfl)

end SmoothMetricConnection

variable [T2Space M]

/-- **Hayden–Cartan affine bijection**: smooth metric-compatible connections on `(M, g)` modulo
agreement on differentiable vector fields are in canonical bijection with smooth skew-symmetric
`(1, 2)`-tensor fields via the torsion tensor and `connectionWithTorsion`. -/
def metricConnectionEquivSkewTorsion :
    Quotient (SmoothMetricConnection.agreeOnDiffSetoid I M) ≃ ContMDiffSkewTwoTensor I M where
  toFun := Quotient.lift SmoothMetricConnection.skewTorsion fun c₁ c₂ h ↦ by
    ext x u v
    simp only [SmoothMetricConnection.skewTorsion_apply, torsion_apply_eq_extend,
      h (extend E v) x (mdifferentiableAt_extend I E v),
      h (extend E u) x (mdifferentiableAt_extend I E u)]
  invFun τ := Quotient.mk (SmoothMetricConnection.agreeOnDiffSetoid I M)
    (SmoothMetricConnection.ofSkewTorsion I M τ)
  left_inv := Quotient.ind fun c ↦ Quotient.sound fun σ x hσ ↦ by
    ext v
    exact (eq_connectionWithTorsion_of_isMetricCompatible c.isMetricCompatible
      (fun _ _ _ ↦ rfl) hσ v).symm
  right_inv τ := by ext x u v; exact torsion_connectionWithTorsion_apply I M τ.antisymm x u v

variable {I M}

/-- Forward evaluation of `metricConnectionEquivSkewTorsion` on a quotient representative. -/
@[simp]
theorem metricConnectionEquivSkewTorsion_mk (c : SmoothMetricConnection I M) :
    metricConnectionEquivSkewTorsion I M
      (Quotient.mk (SmoothMetricConnection.agreeOnDiffSetoid I M) c) = c.skewTorsion := (rfl)

/-- Inverse evaluation of `metricConnectionEquivSkewTorsion` on a smooth skew 2-tensor. -/
@[simp]
theorem metricConnectionEquivSkewTorsion_symm_apply (τ : ContMDiffSkewTwoTensor I M) :
    (metricConnectionEquivSkewTorsion I M).symm τ =
      Quotient.mk (SmoothMetricConnection.agreeOnDiffSetoid I M)
        (SmoothMetricConnection.ofSkewTorsion I M τ) := (rfl)

variable (I M) in
/-- The Levi-Civita connection corresponds to the zero torsion tensor under
`metricConnectionEquivSkewTorsion`. -/
theorem metricConnectionEquivSkewTorsion_leviCivita :
    metricConnectionEquivSkewTorsion I M
      (Quotient.mk (SmoothMetricConnection.agreeOnDiffSetoid I M)
        (SmoothMetricConnection.leviCivita I M)) = 0 := by
  ext x u v; simp [torsion_leviCivitaConnection_eq_zero I]

/-- **Affine-linearity of `metricConnectionEquivSkewTorsion`**: for `t₀ + t₁ = 1`, the equivalence
carries affine combinations of smooth metric connections to the corresponding linear combinations
of their skew-symmetric torsion tensors. -/
theorem metricConnectionEquivSkewTorsion_affineCombination
    (q₀ q₁ : Quotient (SmoothMetricConnection.agreeOnDiffSetoid I M))
    {t₀ t₁ : ℝ} (ht : t₀ + t₁ = 1) :
    metricConnectionEquivSkewTorsion I M
        (SmoothMetricConnection.quotientAffineCombination I M q₀ q₁ t₀) =
      t₀ • metricConnectionEquivSkewTorsion I M q₀ +
        t₁ • metricConnectionEquivSkewTorsion I M q₁ := by
  induction q₀ using Quotient.inductionOn with | h c₀ =>
  induction q₁ using Quotient.inductionOn with | h c₁ =>
  ext x u v
  simp only [SmoothMetricConnection.quotientAffineCombination_mk,
    metricConnectionEquivSkewTorsion_mk, SmoothMetricConnection.skewTorsion_apply,
    SmoothMetricConnection.affineCombination_cov, ContMDiffSkewTwoTensor.add_apply,
    ContMDiffSkewTwoTensor.smul_apply, add_apply, smul_apply]
  exact torsion_affineCombination c₀.cov c₁.cov ht x u v

end SmoothMetricConnection

/-! ### Section 4: Parametrized-surface torsion commutation identity -/

section SurfaceCommutation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (minSmoothness ℝ 2) M]

/-- At any point `x`, the torsion tensor of a covariant derivative `cov` equals the
antisymmetrization of its model-space Christoffel map in the canonical chart at `x`:
`T(w₁, w₂) = Γ(w₂, w₁) - Γ(w₁, w₂)`. -/
theorem torsion_eq_christoffelMap_sub {ι : Type*} [Fintype ι] (b : Basis ι ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (w₁ w₂ : TangentSpace I x) :
    cov.torsion x w₁ w₂ =
      TauCeti.Manifold.christoffelMap b
        (cov.isCovariantDerivativeOn (s := (trivializationAt E (TangentSpace I) x).baseSet))
        x w₂ w₁ -
      TauCeti.Manifold.christoffelMap b
        (cov.isCovariantDerivativeOn (s := (trivializationAt E (TangentSpace I) x).baseSet))
        x w₁ w₂ := by
  rw [cov.torsion_apply_eq_extend w₁ w₂]
  simp only [FiberBundle.extend_apply_self]
  rw [TauCeti.Manifold.covariantDerivative_extend_eq_christoffelMap b w₁ w₂,
    TauCeti.Manifold.covariantDerivative_extend_eq_christoffelMap b w₂ w₁,
    TauCeti.Manifold.extend_eq_trivializationAt_symm w₁,
    TauCeti.Manifold.extend_eq_trivializationAt_symm w₂,
    TauCeti.Manifold.mlieBracket_symm_trivializationAt (E := E) x (mem_extChartAt_source x) w₁ w₂,
    sub_zero]
  rfl

/-- **Parametrized-surface torsion commutation identity**: for any affine connection `cov` on the
tangent bundle (with no metric or torsion-free assumption) and any surface `f : ℝ → ℝ → M` of class
`C²` at `(u, v)`, the difference of mixed covariant derivatives along the coordinate curves equals
the torsion applied to the two coordinate velocities:
`D_v (∂_u f) - D_u (∂_v f) = cov.torsion (f u v) (∂_v f) (∂_u f)`. -/
theorem alongCurve_curveVelocity_fst_sub_snd
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {f : ℝ → ℝ → M} {u v : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I (minSmoothness ℝ 2)
      (fun z : ℝ × ℝ ↦ f z.1 z.2) (u, v)) :
    alongCurve cov (f u) (fun r ↦ TauCeti.Manifold.curveVelocity I (fun q ↦ f q r) u) v -
      alongCurve cov (fun q ↦ f q v) (fun q ↦ TauCeti.Manifold.curveVelocity I (f q) v) u =
      cov.torsion (f u v) (TauCeti.Manifold.curveVelocity I (f u) v)
        (TauCeti.Manifold.curveVelocity I (fun q ↦ f q v) u) := by
  have hone : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 (fun z : ℝ × ℝ ↦ f z.1 z.2) (u, v) :=
    hf.of_le (le_trans (by norm_num) le_minSmoothness)
  have hbase : f u v ∈ (trivializationAt E (TangentSpace I) (f u v)).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (f u v)
  have hxsrc : f u v ∈ (chartAt H (f u v)).source := mem_chart_source H (f u v)
  have hchart : ContDiffAt ℝ (minSmoothness ℝ 2)
      (fun z : ℝ × ℝ ↦ extChartAt I (f u v) (f z.1 z.2)) (u, v) := by
    have hcomp : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (minSmoothness ℝ 2)
        (extChartAt I (f u v) ∘ fun z : ℝ × ℝ ↦ f z.1 z.2) (u, v) :=
      (contMDiffAt_extChartAt' (I := I) (n := minSmoothness ℝ 2) hxsrc).comp (u, v) hf
    exact contMDiffAt_iff_contDiffAt.mp hcomp
  have hdu : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun q ↦ f q v) u :=
    (hone.comp u (contMDiff_iff_contDiff.mpr
      (contDiff_prodMk_left (n := 1) v)).contMDiffAt).mdifferentiableAt one_ne_zero
  have hdv : MDifferentiableAt 𝓘(ℝ, ℝ) I (f u) v :=
    (hone.comp v (contMDiff_iff_contDiff.mpr
      (contDiff_prodMk_right (n := 1) u)).contMDiffAt).mdifferentiableAt one_ne_zero
  have hvel_u : deriv (fun q ↦ extChartAt I (f u v) (f q v)) u =
      TauCeti.Manifold.curveVelocity I (fun q ↦ f q v) u := by
    have hr := TauCeti.Manifold.derivWithin_extChartAt_comp (x := f u v) (s := Set.univ)
      (fun q ↦ f q v) hbase uniqueDiffWithinAt_univ
      (TauCeti.Manifold.hasMFDerivAt_curveVelocity hdu).hasMFDerivWithinAt
    rwa [derivWithin_univ, TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self,
      Function.comp_def] at hr
  have hvel_v : deriv (fun r ↦ extChartAt I (f u v) (f u r)) v =
      TauCeti.Manifold.curveVelocity I (f u) v := by
    have hr := TauCeti.Manifold.derivWithin_extChartAt_comp (x := f u v) (s := Set.univ)
      (f u) hbase uniqueDiffWithinAt_univ
      (TauCeti.Manifold.hasMFDerivAt_curveVelocity hdv).hasMFDerivWithinAt
    rwa [derivWithin_univ, TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self,
      Function.comp_def] at hr
  rw [alongCurve_apply, alongCurve_apply,
    TauCeti.Manifold.symmL_trivializationAt_self, TauCeti.Manifold.symmL_trivializationAt_self,
    alongCurveInChartWithin_curveVelocity_fst cov hone hbase,
    alongCurveInChartWithin_curveVelocity_snd cov hone hbase,
    deriv_deriv_comm hchart, hvel_u, hvel_v,
    torsion_eq_christoffelMap_sub (finBasis ℝ E) cov (f u v)]
  abel

end SurfaceCommutation

/-! ### Section 5: Non-vacuity and sharpness witnesses on Euclidean 3-space -/

section EuclideanWitnesses

private def euclid3StdVec (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x :=
  (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x).symm (EuclideanSpace.single i (1 : ℝ))

private theorem contMDiff_euclid3StdVec (i : Fin 3) :
    CMDiff ∞ (T% (fun x : EuclideanSpace ℝ (Fin 3) ↦ euclid3StdVec x i)) :=
  (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const

private def euclid3SkewBilinearAt (x : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x := by
  let _ : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :=
    VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin 3))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x
  exact (LinearMap.mk₂ ℝ
    (fun u v ↦ (⟪u, euclid3StdVec x 0⟫_ℝ * ⟪v, euclid3StdVec x 1⟫_ℝ -
      ⟪u, euclid3StdVec x 1⟫_ℝ * ⟪v, euclid3StdVec x 0⟫_ℝ) • euclid3StdVec x 2)
    (fun u₁ u₂ v ↦ by simp only [inner_add_left]; module)
    (fun c u v ↦ by simp only [real_inner_smul_left]; module)
    (fun u v₁ v₂ ↦ by simp only [inner_add_left]; module)
    (fun c u v ↦ by simp only [real_inner_smul_left]; module)).toContinuousBilinearMap

private theorem euclid3SkewBilinearAt_apply (x : EuclideanSpace ℝ (Fin 3))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
    euclid3SkewBilinearAt x u v =
      (⟪u, euclid3StdVec x 0⟫_ℝ * ⟪v, euclid3StdVec x 1⟫_ℝ -
        ⟪u, euclid3StdVec x 1⟫_ℝ * ⟪v, euclid3StdVec x 0⟫_ℝ) • euclid3StdVec x 2 := rfl

/-- Concrete nonzero `ContMDiffSkewTwoTensor` on `EuclideanSpace ℝ (Fin 3)`. -/
def euclid3SkewTwoTensor :
    ContMDiffSkewTwoTensor 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) where
  toFun := euclid3SkewBilinearAt
  contMDiff' := by
    refine (TauCeti.Manifold.contMDiff_hom_iff euclid3SkewBilinearAt).2 fun X hX ↦ ?_
    refine (TauCeti.Manifold.contMDiff_hom_iff (fun x ↦ euclid3SkewBilinearAt x (X x))).2
      fun Y hY ↦ ?_
    have hinner {U : Π x : EuclideanSpace ℝ (Fin 3),
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x}
        (hU : CMDiff ∞ (T% U)) (i : Fin 3) :
        ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞ (fun x ↦ ⟪U x, euclid3StdVec x i⟫_ℝ) :=
      ContMDiff.inner_bundle (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (F := EuclideanSpace ℝ (Fin 3))
        (E := fun x ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) (b := id)
        hU (contMDiff_euclid3StdVec i)
    exact ContMDiff.smul_section
      (((hinner hX 0).mul (hinner hY 1)).sub ((hinner hX 1).mul (hinner hY 0)))
      (contMDiff_euclid3StdVec 2)
  antisymm' := fun x u v ↦ by
    rw [euclid3SkewBilinearAt_apply, euclid3SkewBilinearAt_apply, ← neg_smul]
    congr 1; ring

/-- Pointwise evaluation of `euclid3SkewTwoTensor` in the standard Euclidean basis. -/
theorem euclid3SkewTwoTensor_apply (x : EuclideanSpace ℝ (Fin 3))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
    euclid3SkewTwoTensor x u v =
      (⟪u, (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x).symm
          (EuclideanSpace.single 0 (1 : ℝ))⟫_ℝ *
        ⟪v, (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x).symm
          (EuclideanSpace.single 1 (1 : ℝ))⟫_ℝ -
        ⟪u, (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x).symm
          (EuclideanSpace.single 1 (1 : ℝ))⟫_ℝ *
        ⟪v, (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x).symm
          (EuclideanSpace.single 0 (1 : ℝ))⟫_ℝ) •
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x).symm
        (EuclideanSpace.single 2 (1 : ℝ)) := by
  exact euclid3SkewBilinearAt_apply x u v

/-- **Hypothesis-sharpness and non-vacuity witness**: on `EuclideanSpace ℝ (Fin 3)`, the smooth
metric connection associated to `euclid3SkewTwoTensor` has non-commuting mixed covariant
derivatives along the coordinate plane `f u v = u • e₀ + v • e₁`. -/
theorem alongCurve_curveVelocity_euclid3_ne_zero :
    let cov := (SmoothMetricConnection.ofSkewTorsion
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) euclid3SkewTwoTensor).cov
    let f : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun u v ↦
      u • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        v • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
    alongCurve cov (f 0)
        (fun r ↦ TauCeti.Manifold.curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (fun q ↦ f q r) 0) 0 -
      alongCurve cov (fun q ↦ f q 0)
        (fun q ↦ TauCeti.Manifold.curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (f q) 0) 0 ≠ 0 := by
  intro cov f
  have hf_diff : ContDiff ℝ 2 (fun z : ℝ × ℝ ↦ f z.1 z.2) := by dsimp [f]; fun_prop
  have hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (minSmoothness ℝ 2)
      (fun z : ℝ × ℝ ↦ f z.1 z.2) (0, 0) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact (contMDiff_iff_contDiff.mpr hf_diff).contMDiffAt
  rw [alongCurve_curveVelocity_fst_sub_snd cov hf]
  dsimp only [cov]
  rw [SmoothMetricConnection.ofSkewTorsion_cov,
    torsion_connectionWithTorsion 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
      euclid3SkewTwoTensor.antisymm]
  have hvel (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin 3)
      (hd : HasDerivAt γ (EuclideanSpace.single i (1 : ℝ)) 0) :
      TauCeti.Manifold.curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ 0 =
        euclid3StdVec (γ 0) i := by
    have hm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ 0 :=
      mdifferentiableAt_iff_differentiableAt.mpr hd.differentiableAt
    have hr := TauCeti.Manifold.derivWithin_extChartAt_comp (x := γ 0) (s := Set.univ) γ
      (FiberBundle.mem_baseSet_trivializationAt _ _ (γ 0)) uniqueDiffWithinAt_univ
      (TauCeti.Manifold.hasMFDerivAt_curveVelocity hm).hasMFDerivWithinAt
    rw [derivWithin_univ, TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self,
      extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at hr
    exact hr.symm.trans hd.deriv
  have hvel₀ := hvel (f 0) 1 (by dsimp [f]; simpa using (hasDerivAt_id (0 : ℝ)).smul_const _)
  have hvel₁ := hvel (fun q ↦ f q 0) 0
    (by dsimp [f]; simpa using (hasDerivAt_id (0 : ℝ)).smul_const _)
  rw [hvel₀, hvel₁]
  change euclid3SkewBilinearAt (f 0 0) (euclid3StdVec (f 0 0) 1) (euclid3StdVec (f 0 0) 0) ≠ 0
  rw [euclid3SkewBilinearAt_apply]
  have hij (i j : Fin 3) :
      ⟪euclid3StdVec (f 0 0) i, euclid3StdVec (f 0 0) j⟫_ℝ = if i = j then 1 else 0 := by
    change ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ = _
    rw [EuclideanSpace.inner_single_left]; simp [PiLp.single_apply]
  rw [hij, hij, hij, hij]
  simp only [Fin.isValue, one_ne_zero, ↓reduceIte, zero_mul, zero_sub, mul_one, neg_smul, one_smul]
  intro h0
  have h2 := congrArg
    (fun w ↦ tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (f 0 0) w 2) h0
  simp [euclid3StdVec] at h2

end EuclideanWitnesses

end PaperLib.CovariantDerivative

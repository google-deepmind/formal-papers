module

public import PaperLib.Geometry.DifferentialGeometry.ConformalKilling
public import PaperLib.Geometry.DifferentialGeometry.RicciSoliton
public import PaperLib.Geometry.Riemannian.CurvatureDecomposition
public import TauCeti.Geometry.Manifold.IsManifold.Basic

import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Metric Lie Derivatives, Yano Commutation Calculus, and Generalized Ricci Solitons

This module develops Yano's Riemannian Lie-derivative commutation calculus together with general
(non-gradient) Ricci solitons, conformal and $*$-Ricci solitons, $\eta$-Ricci solitons, and
geometric flow families on smooth Riemannian manifolds:

1. **Metric Lie derivative tensor** $\mathcal{L}_V g$: defined covariantly as
   $(\mathcal{L}_V g)(u, v) = \langle \nabla_u V, v \rangle + \langle u, \nabla_v V \rangle$,
   bridged to the intrinsic Lie-bracket expression, Killing fields, conformal Killing fields,
   Riemannian Hessians ($\mathcal{L}_{\nabla f} g = 2\,\mathrm{Hess}\,f$), and divergence
   ($\mathrm{tr}_g(\mathcal{L}_V g) = 2\,\mathrm{div}\,V$).
2. **Yano Lie-derivative commutation calculus**: the Lie derivative of the Levi-Civita connection
   $(\mathcal{L}_V \nabla)(u, v) = \nabla^2 V(u, v) + R(V, u)v$, its intrinsic bracket formula,
   symmetry, smoothness, metric commutation identity
   $(\nabla_w \mathcal{L}_V g)(u, v) = \langle (\mathcal{L}_V \nabla)(w, u), v \rangle +
   \langle u, (\mathcal{L}_V \nabla)(w, v) \rangle$, Koszul inversion formula, Yano's Palatini
   curvature identity $(\mathcal{L}_V R)(X, Y)Z = (\nabla_X \mathcal{L}_V \nabla)(Y, Z) -
   (\nabla_Y \mathcal{L}_V \nabla)(X, Z)$, and the Ricci contraction
   $(\mathcal{L}_V \mathrm{Ric})(Y, Z) = \sum_i \langle (\mathcal{L}_V R)(e_i, Y)Z, e_i \rangle$.
3. **General Ricci solitons, conformal/$*$-Ricci solitons, $\eta$-solitons, and geometric flows**:
   both sign conventions `IsRicciSoliton` and `IsRicciSolitonPlus`, conformal Ricci solitons,
   abstract $*$-Ricci, almost $*$-Ricci, $*$-conformal Ricci, and $\eta$-Ricci solitons, together
   with Hamilton's Ricci flow and Fischer's conformal Ricci flow predicates and stationary
   witnesses.
4. **Euclidean witnesses**: radial solitons $V(x) = \lambda x$ on `EuclideanSpace ℝ (Fin d)` and an
   anisotropic linear non-soliton on `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

- `TauCeti.Manifold.lieDerivMetric`, `TauCeti.Manifold.lieDerivMetric_eq_mvfderiv_inner`,
  `TauCeti.Manifold.isKillingField_iff_lieDerivMetric_eq_zero`,
  `TauCeti.Manifold.isConformalKillingFieldWith_iff_lieDerivMetric_eq`,
  `TauCeti.Manifold.lieDerivMetric_mgradient_eq_two_mul_hessian`,
  `TauCeti.Manifold.sum_lieDerivMetric_eq_two_mul_divergence`: metric Lie derivative tensor and
  bridges.
- `TauCeti.Manifold.lieDerivConnTensor`, `TauCeti.Manifold.lieDerivConnTensor_eq_mlieBracket`,
  `TauCeti.Manifold.lieDerivConnTensor_comm`, `TauCeti.Manifold.contMDiff_lieDerivConnTensor_apply`,
  `TauCeti.Manifold.derivBilinearTensor_lieDerivMetric`,
  `TauCeti.Manifold.two_mul_inner_lieDerivConnTensor`,
  `TauCeti.Manifold.covDerivLieDerivConn`, `TauCeti.Manifold.lieDerivCurvature`,
  `TauCeti.Manifold.lieDerivCurvature_eq_sub_covDerivLieDerivConn`,
  `TauCeti.Manifold.lieDerivRicci`, `TauCeti.Manifold.lieDerivRicci_eq_sum_lieDerivCurvature`:
  Yano commutation calculus.
- `TauCeti.Manifold.IsRicciSoliton`, `TauCeti.Manifold.IsRicciSolitonPlus`,
  `TauCeti.Manifold.IsConformalRicciSoliton`, `TauCeti.Manifold.IsStarRicciSolitonWith`,
  `TauCeti.Manifold.IsAlmostStarRicciSolitonWith`,
  `TauCeti.Manifold.IsStarConformalRicciSolitonWith`, `TauCeti.Manifold.IsStarEinsteinWith`,
  `TauCeti.Manifold.IsEtaEinstein`, `TauCeti.Manifold.IsEtaRicciSoliton`,
  `TauCeti.Manifold.IsRicciFlowFamily`, `TauCeti.Manifold.IsConformalRicciFlowFamily`: soliton and
  geometric flow predicates with reduction and trace theorems.
- `TauCeti.Manifold.isRicciSoliton_euclideanRadial`,
  `TauCeti.Manifold.isRicciSolitonPlus_euclideanRadial`,
  `TauCeti.Manifold.not_isRicciSoliton_euclideanAnisotropic`: Euclidean soliton and non-soliton
  witnesses.

## References

* Sumanjit Sarkar, Santu Dey, Arindam Bhattacharyya, *Ricci solitons and certain related metrics
  on 3-dimensional trans-Sasakian manifold*, arXiv:2106.10722 (2021) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Bundle CovariantDerivative FiberBundle VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Metric Lie derivative tensor -/

section LieDerivMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

variable (I : ModelWithCorners ℝ E H) in
/-- The **Lie derivative of the Riemannian metric** along a vector field `V` at `x`, expressed
covariantly via the Levi-Civita connection `∇` as the continuous bilinear form
`(u, v) ↦ ⟪∇_u V, v⟫ + ⟪u, ∇_v V⟫`. -/
def lieDerivMetric {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (V : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  let cov := CovariantDerivative.leviCivitaConnection I M
  let g : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := innerSL ℝ
  g.comp (cov V x) + (g.comp (cov V x)).flip

variable {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Definitional evaluation formula for `lieDerivMetric`:
`(𝓛_V g)_x(u, v) = ⟪∇_u V, v⟫ + ⟪u, ∇_v V⟫`. -/
@[simp, grind =]
theorem lieDerivMetric_apply (V : Π x : M, TangentSpace I x) (x : M) (u v : TangentSpace I x) :
    lieDerivMetric I V x u v =
      inner ℝ (CovariantDerivative.leviCivitaConnection I M V x u) v +
        inner ℝ u (CovariantDerivative.leviCivitaConnection I M V x v) := by
  simp only [lieDerivMetric, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  change inner ℝ _ v + inner ℝ _ u = _
  rw [real_inner_comm _ u]

/-- Symmetry of the metric Lie derivative tensor: `(𝓛_V g)_x(u, v) = (𝓛_V g)_x(v, u)`. -/
theorem lieDerivMetric_comm (V : Π x : M, TangentSpace I x) (x : M) (u v : TangentSpace I x) :
    lieDerivMetric I V x u v = lieDerivMetric I V x v u := by
  simp only [lieDerivMetric_apply, real_inner_comm]; ring

/-- The metric Lie derivative along the zero vector field vanishes identically. -/
@[simp, grind =]
theorem lieDerivMetric_zero (x : M) : lieDerivMetric I (0 : Π y : M, TangentSpace I y) x = 0 := by
  ext u v; simp [CovariantDerivative.zero]

/-- For a smooth vector field `V`, pairing `lieDerivMetric I V` with sections smooth at `x`
produces a function smooth at `x`. -/
theorem contMDiffAt_lieDerivMetric_apply {V Y Z : Π x : M, TangentSpace I x} {x : M}
    (hV : CMDiff ∞ (T% V)) (hY : CMDiffAt ∞ (T% Y) x) (hZ : CMDiffAt ∞ (T% Z) x) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ lieDerivMetric I V y (Y y) (Z y)) x := by
  set cov := CovariantDerivative.leviCivitaConnection I M
  have hhom : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (cov V y)) x :=
    ((inferInstance : ContMDiffCovariantDerivative cov ∞).contMDiff.contMDiff
      hV.contMDiffOn).contMDiffAt Filter.univ_mem
  have h1 := ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
    (b := id) (hhom.clm_bundle_apply hY) hZ
  have h2 := ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
    (b := id) hY (hhom.clm_bundle_apply hZ)
  have hfun : (fun y ↦ lieDerivMetric I V y (Y y) (Z y)) =
      (fun y ↦ inner ℝ (cov V y (Y y)) (Z y)) + fun y ↦ inner ℝ (Y y) (cov V y (Z y)) :=
    funext fun y ↦ lieDerivMetric_apply V y (Y y) (Z y)
  rw [hfun]; exact h1.add h2

/-- For a smooth vector field `V`, pairing `lieDerivMetric I V` with sections differentiable at `x`
produces a function differentiable at `x`. -/
theorem mdifferentiableAt_lieDerivMetric_apply {V Y Z : Π x : M, TangentSpace I x} {x : M}
    (hV : CMDiff ∞ (T% V)) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    MDiffAt (fun y ↦ lieDerivMetric I V y (Y y) (Z y)) x := by
  set cov := CovariantDerivative.leviCivitaConnection I M
  have hhom : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (cov V y)) Set.univ :=
    (inferInstance : ContMDiffCovariantDerivative cov ∞).contMDiff.contMDiff hV.contMDiffOn
  have hVY : MDiffAt (T% (fun y ↦ cov V y (Y y))) x :=
    ((hhom.contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp)).clm_bundle_apply hY
  have hVZ : MDiffAt (T% (fun y ↦ cov V y (Z y))) x :=
    ((hhom.contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp)).clm_bundle_apply hZ
  have hfun : (fun y ↦ lieDerivMetric I V y (Y y) (Z y)) =
      (fun y ↦ inner ℝ (cov V y (Y y)) (Z y)) + fun y ↦ inner ℝ (Y y) (cov V y (Z y)) :=
    funext fun y ↦ lieDerivMetric_apply V y (Y y) (Z y)
  rw [hfun]; exact (mdifferentiableAt_inner hVY hZ).add (mdifferentiableAt_inner hY hVZ)

/-- **Intrinsic Lie-bracket formula for the metric Lie derivative.** For smooth vector fields
`V`, `Y`, `Z`, `(𝓛_V g)_x(Y x, Z x) = V(⟪Y, Z⟫) - ⟪[V, Y], Z⟫ - ⟪Y, [V, Z]⟫`. -/
theorem lieDerivMetric_eq_mvfderiv_inner {V Y Z : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    lieDerivMetric I V x (Y x) (Z x) =
      mvfderiv I (fun y ↦ inner ℝ (Y y) (Z y)) x (V x) -
        inner ℝ (mlieBracket I V Y x) (Z x) - inner ℝ (Y x) (mlieBracket I V Z x) := by
  have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection (M := M) I
  have ht := CovariantDerivative.torsion_leviCivitaConnection_eq_zero (M := M) I
  rw [lieDerivMetric_apply, ← hcov.mvfderiv_inner_sub_inner_mlieBracket ht (x := x)
    (hV.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
    (hZ.mdifferentiableAt (by simp))]

/-- A vector field `V` is Killing if and only if it is smooth and `lieDerivMetric I V` vanishes
everywhere. -/
theorem isKillingField_iff_lieDerivMetric_eq_zero [T2Space M] {V : Π x : M, TangentSpace I x} :
    IsKillingField I V ↔ CMDiff ∞ (T% V) ∧ ∀ x : M, lieDerivMetric I V x = 0 := by
  have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection (M := M) I
  have ht := CovariantDerivative.torsion_leviCivitaConnection_eq_zero (M := M) I
  rw [hcov.isKillingField_iff ht]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h x u v ↦ ?_⟩
  · ext u v; rw [lieDerivMetric_apply, h x u v]; simp
  · have huv := congr($(h x) u v); rw [lieDerivMetric_apply, zero_apply, zero_apply] at huv
    linarith

/-- A vector field `V` is conformal Killing with factor `σ` if and only if it is smooth and
`(𝓛_V g)_x(u, v) = 2 σ(x) ⟪u, v⟫` for all `x, u, v`. -/
theorem isConformalKillingFieldWith_iff_lieDerivMetric_eq [T2Space M] {σ : M → ℝ}
    {V : Π x : M, TangentSpace I x} :
    IsConformalKillingFieldWith I σ V ↔
      CMDiff ∞ (T% V) ∧ ∀ (x : M) (u v : TangentSpace I x),
        lieDerivMetric I V x u v = 2 * σ x * inner ℝ u v := by
  have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection (M := M) I
  have ht := CovariantDerivative.torsion_leviCivitaConnection_eq_zero (M := M) I
  rw [hcov.isConformalKillingFieldWith_iff ht]
  refine and_congr_right fun _ ↦ ⟨fun h x u v ↦ ?_, fun h x u v ↦ ?_⟩ <;>
    simpa only [lieDerivMetric_apply, real_inner_comm _ u] using h x u v

/-- **Gradient Lie derivative equals twice the Hessian**: for a smooth function `f : M → ℝ`,
`𝓛_{grad f} g = 2 Hess f`. -/
theorem lieDerivMetric_mgradient_eq_two_mul_hessian {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (x : M) (u v : TangentSpace I x) :
    lieDerivMetric I (mgradient I f) x u v = 2 * hessian I f x u v := by
  have hf2 : ContMDiff I 𝓘(ℝ) 2 f := hf.of_le (by simp)
  rw [lieDerivMetric_apply, ← I.hessian_eq_inner_leviCivitaConnection_mgradient,
    real_inner_comm (CovariantDerivative.leviCivitaConnection I M (mgradient I f) x v) u,
    ← I.hessian_eq_inner_leviCivitaConnection_mgradient,
    hessian_symm x hf2.contMDiffAt v u]
  ring

/-- **Trace of the metric Lie derivative equals twice the divergence**: for any orthonormal basis
`b` of `T_x M`, `∑ i, (𝓛_V g)_x(b i, b i) = 2 * div V(x)`. -/
theorem sum_lieDerivMetric_eq_two_mul_divergence {ι : Type*} [Fintype ι]
    (V : Π x : M, TangentSpace I x) (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, lieDerivMetric I V x (b i) (b i) = 2 * divergence I V x := by
  rw [divergence_eq_sum_inner I V x b, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [lieDerivMetric_apply, real_inner_comm (b i)]; ring

end LieDerivMetric

/-! ### 2. Yano Lie-derivative commutation calculus -/

section YanoCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

section YanoDefs

variable (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Yano's connection Lie-derivative tensor** `(𝓛_V ∇)(u, v) = ∇²V(u, v) + R(V, u) v` for the
Levi-Civita connection `∇`. -/
def lieDerivConnTensor (V : Π x : M, TangentSpace I x) (x : M)
    (u v : TangentSpace I x) : TangentSpace I x :=
  let cov := CovariantDerivative.leviCivitaConnection I M
  cov.secondCovariantDerivative cov V x u v + cov.curvatureTensor x (V x) u v

/-- The covariant derivative `(∇_X (𝓛_V ∇))(Y, Z)` of Yano's connection Lie-derivative tensor. -/
def covDerivLieDerivConn (V X Y Z : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  let cov := CovariantDerivative.leviCivitaConnection I M
  cov (fun y ↦ lieDerivConnTensor I V y (Y y) (Z y)) x (X x) -
    lieDerivConnTensor I V x (cov Y x (X x)) (Z x) -
    lieDerivConnTensor I V x (Y x) (cov Z x (X x))

/-- The Lie derivative `(𝓛_V R)(X, Y) Z` of the `(1, 3)` Riemannian curvature tensor along `V`. -/
def lieDerivCurvature (V X Y Z : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  let cov := CovariantDerivative.leviCivitaConnection I M
  mlieBracket I V (fun y ↦ cov.curvatureTensor y (X y) (Y y) (Z y)) x -
    cov.curvatureTensor x (mlieBracket I V X x) (Y x) (Z x) -
    cov.curvatureTensor x (X x) (mlieBracket I V Y x) (Z x) -
    cov.curvatureTensor x (X x) (Y x) (mlieBracket I V Z x)

/-- The **Lie derivative of the Ricci tensor** along a vector field `V`:
`(𝓛_V Ric)(Y, Z) = V(Ric(Y, Z)) - Ric([V, Y], Z) - Ric(Y, [V, Z])`. -/
def lieDerivRicci (V Y Z : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  let cov := CovariantDerivative.leviCivitaConnection I M
  mvfderiv I (fun y ↦ cov.ricciTensor y (Y y) (Z y)) x (V x) -
    cov.ricciTensor x (mlieBracket I V Y x) (Z x) -
    cov.ricciTensor x (Y x) (mlieBracket I V Z x)

end YanoDefs

variable {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Definitional unfolding of `lieDerivConnTensor`. -/
theorem lieDerivConnTensor_def (V : Π x : M, TangentSpace I x) (x : M) (u v : TangentSpace I x) :
    lieDerivConnTensor I V x u v =
      (CovariantDerivative.leviCivitaConnection I M).secondCovariantDerivative
          (CovariantDerivative.leviCivitaConnection I M) V x u v +
        (CovariantDerivative.leviCivitaConnection I M).curvatureTensor x (V x) u v := rfl

/-- Definitional unfolding of `covDerivLieDerivConn`. -/
theorem covDerivLieDerivConn_def (V X Y Z : Π x : M, TangentSpace I x) (x : M) :
    covDerivLieDerivConn I V X Y Z x =
      CovariantDerivative.leviCivitaConnection I M
          (fun y ↦ lieDerivConnTensor I V y (Y y) (Z y)) x (X x) -
        lieDerivConnTensor I V x (CovariantDerivative.leviCivitaConnection I M Y x (X x)) (Z x) -
        lieDerivConnTensor I V x (Y x) (CovariantDerivative.leviCivitaConnection I M Z x (X x)) :=
  rfl

/-- Definitional unfolding of `lieDerivCurvature`. -/
theorem lieDerivCurvature_def (V X Y Z : Π x : M, TangentSpace I x) (x : M) :
    lieDerivCurvature I V X Y Z x =
      mlieBracket I V
          (fun y ↦ (CovariantDerivative.leviCivitaConnection I M).curvatureTensor y
            (X y) (Y y) (Z y)) x -
        (CovariantDerivative.leviCivitaConnection I M).curvatureTensor x
          (mlieBracket I V X x) (Y x) (Z x) -
        (CovariantDerivative.leviCivitaConnection I M).curvatureTensor x
          (X x) (mlieBracket I V Y x) (Z x) -
        (CovariantDerivative.leviCivitaConnection I M).curvatureTensor x
          (X x) (Y x) (mlieBracket I V Z x) := rfl

/-- Definitional unfolding of `lieDerivRicci`. -/
theorem lieDerivRicci_def (V Y Z : Π x : M, TangentSpace I x) (x : M) :
    lieDerivRicci I V Y Z x =
      mvfderiv I
          (fun y ↦ (CovariantDerivative.leviCivitaConnection I M).ricciTensor y (Y y) (Z y))
          x (V x) -
        (CovariantDerivative.leviCivitaConnection I M).ricciTensor x (mlieBracket I V Y x) (Z x) -
        (CovariantDerivative.leviCivitaConnection I M).ricciTensor x (Y x) (mlieBracket I V Z x) :=
  rfl

/-- Additivity of `lieDerivConnTensor` in its first tangent argument. -/
@[simp]
theorem lieDerivConnTensor_add_left (V : Π x : M, TangentSpace I x) (x : M)
    (u₁ u₂ v : TangentSpace I x) :
    lieDerivConnTensor I V x (u₁ + u₂) v =
      lieDerivConnTensor I V x u₁ v + lieDerivConnTensor I V x u₂ v := by
  simp only [lieDerivConnTensor_def, map_add, LinearMap.add_apply]; abel

/-- Scalar linearity of `lieDerivConnTensor` in its first tangent argument. -/
@[simp]
theorem lieDerivConnTensor_smul_left (V : Π x : M, TangentSpace I x) (x : M)
    (c : ℝ) (u v : TangentSpace I x) :
    lieDerivConnTensor I V x (c • u) v = c • lieDerivConnTensor I V x u v := by
  simp only [lieDerivConnTensor_def, map_smul, LinearMap.smul_apply, smul_add]

/-- Zero in the first tangent argument of `lieDerivConnTensor`. -/
@[simp]
theorem lieDerivConnTensor_zero_left (V : Π x : M, TangentSpace I x) (x : M)
    (v : TangentSpace I x) : lieDerivConnTensor I V x 0 v = 0 := by
  simp [lieDerivConnTensor_def]

/-- Subtraction in the first tangent argument of `lieDerivConnTensor`. -/
theorem lieDerivConnTensor_sub_left (V : Π x : M, TangentSpace I x) (x : M)
    (u₁ u₂ v : TangentSpace I x) :
    lieDerivConnTensor I V x (u₁ - u₂) v =
      lieDerivConnTensor I V x u₁ v - lieDerivConnTensor I V x u₂ v := by
  simp only [lieDerivConnTensor_def, map_sub, LinearMap.sub_apply]; abel

/-- Additivity of `lieDerivConnTensor` in its second tangent argument. -/
@[simp]
theorem lieDerivConnTensor_add_right (V : Π x : M, TangentSpace I x) (x : M)
    (u v₁ v₂ : TangentSpace I x) :
    lieDerivConnTensor I V x u (v₁ + v₂) =
      lieDerivConnTensor I V x u v₁ + lieDerivConnTensor I V x u v₂ := by
  simp only [lieDerivConnTensor_def, map_add]; abel

/-- Scalar linearity of `lieDerivConnTensor` in its second tangent argument. -/
@[simp]
theorem lieDerivConnTensor_smul_right (V : Π x : M, TangentSpace I x) (x : M)
    (c : ℝ) (u v : TangentSpace I x) :
    lieDerivConnTensor I V x u (c • v) = c • lieDerivConnTensor I V x u v := by
  simp only [lieDerivConnTensor_def, map_smul, smul_add]

/-- Zero in the second tangent argument of `lieDerivConnTensor`. -/
@[simp]
theorem lieDerivConnTensor_zero_right (V : Π x : M, TangentSpace I x) (x : M)
    (u : TangentSpace I x) : lieDerivConnTensor I V x u 0 = 0 := by
  simp [lieDerivConnTensor_def]

/-- Subtraction in the second tangent argument of `lieDerivConnTensor`. -/
theorem lieDerivConnTensor_sub_right (V : Π x : M, TangentSpace I x) (x : M)
    (u v₁ v₂ : TangentSpace I x) :
    lieDerivConnTensor I V x u (v₁ - v₂) =
      lieDerivConnTensor I V x u v₁ - lieDerivConnTensor I V x u v₂ := by
  simp only [lieDerivConnTensor_def, map_sub]; abel

/-- Sum linearity of `lieDerivConnTensor` in its first tangent argument. -/
theorem lieDerivConnTensor_sum_left {ι : Type*} (s : Finset ι)
    (V : Π x : M, TangentSpace I x) (x : M)
    (u : ι → TangentSpace I x) (v : TangentSpace I x) :
    lieDerivConnTensor I V x (∑ i ∈ s, u i) v = ∑ i ∈ s, lieDerivConnTensor I V x (u i) v := by
  let L : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    { toFun := fun w ↦ lieDerivConnTensor I V x w v
      map_add' := fun a b ↦ lieDerivConnTensor_add_left V x a b v
      map_smul' := fun r a ↦ lieDerivConnTensor_smul_left V x r a v }
  exact map_sum L u s

/-- **Intrinsic Lie-bracket formula for `𝓛_V ∇`**: for smooth vector fields `V`, `X`, `Y`,
`(𝓛_V ∇)(X, Y) = [V, ∇_X Y] - ∇_X [V, Y] - ∇_{[V, X]} Y`. -/
theorem lieDerivConnTensor_eq_mlieBracket {V X Y : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    lieDerivConnTensor I V x (X x) (Y x) =
      mlieBracket I V (fun y ↦ CovariantDerivative.leviCivitaConnection I M Y y (X y)) x -
        CovariantDerivative.leviCivitaConnection I M (mlieBracket I V Y) x (X x) -
        CovariantDerivative.leviCivitaConnection I M Y x (mlieBracket I V X x) := by
  set cov := CovariantDerivative.leviCivitaConnection I M
  have ht : cov.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).2
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (M := M) I)
  have hXY : CMDiff ∞ (T% (fun y ↦ cov Y y (X y))) := cov.contMDiff_apply hX hY
  have hbr1 : mlieBracket I V (fun y ↦ cov Y y (X y)) x =
      cov (fun y ↦ cov Y y (X y)) x (V x) - cov V x (cov Y x (X x)) :=
    ((isTorsionFree_iff cov).1 ht (hV.mdifferentiableAt (by simp))
      (hXY.mdifferentiableAt (by simp))).symm
  have hbr2 : cov (mlieBracket I V Y) x (X x) =
      cov (fun y ↦ cov Y y (V y)) x (X x) - cov (fun y ↦ cov V y (Y y)) x (X x) :=
    cov.covariantDerivative_mlieBracket_apply_eq_sub_of_torsion_free ht hV hY x (X x)
  rw [lieDerivConnTensor_def, cov.secondCovariantDerivative_apply cov hV x hY (X x),
    cov.curvatureTensor_apply x hV hX hY, curvatureOperator_apply, hbr1, hbr2]
  abel

/-- **Symmetry of `𝓛_V ∇`**: `(𝓛_V ∇)(u, v) = (𝓛_V ∇)(v, u)` for every smooth vector field `V`. -/
theorem lieDerivConnTensor_comm {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (x : M) (u v : TangentSpace I x) :
    lieDerivConnTensor I V x u v = lieDerivConnTensor I V x v u := by
  set cov := CovariantDerivative.leviCivitaConnection I M
  have ht0 : cov.torsion = 0 := CovariantDerivative.torsion_leviCivitaConnection_eq_zero (M := M) I
  have ht : cov.IsTorsionFree := (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).2 ht0
  have hricci := cov.secondCovariantDerivative_sub_swap_of_isTorsionFree cov ht hV x u v
  have hbianchi := cov.curvatureTensor_cyclic_eq_zero ht0 x u v (V x)
  have hanti : cov.curvatureTensor x v (V x) u = -cov.curvatureTensor x (V x) v u := by
    rw [cov.curvatureTensor_antisymm x v (V x), LinearMap.neg_apply]
  apply sub_eq_zero.mp
  calc
    lieDerivConnTensor I V x u v - lieDerivConnTensor I V x v u
      = (cov.secondCovariantDerivative cov V x u v -
          cov.secondCovariantDerivative cov V x v u) +
          cov.curvatureTensor x (V x) u v - cov.curvatureTensor x (V x) v u := by
        simp only [lieDerivConnTensor_def]; abel
    _ = cov.curvatureTensor x u v (V x) + cov.curvatureTensor x v (V x) u +
          cov.curvatureTensor x (V x) u v := by
        rw [hricci, hanti]; abel
    _ = 0 := hbianchi

/-- Smoothness of `(𝓛_V ∇)(X, Y)` for smooth vector fields `V`, `X`, `Y`. -/
theorem contMDiff_lieDerivConnTensor_apply {V X Y : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    CMDiff ∞ (T% (fun y ↦ lieDerivConnTensor I V y (X y) (Y y))) := by
  set cov := CovariantDerivative.leviCivitaConnection I M
  refine (((contMDiff_mlieBracket hV (cov.contMDiff_apply hX hY)).sub_section
    (cov.contMDiff_apply hX (contMDiff_mlieBracket hV hY))).sub_section
    (cov.contMDiff_apply (contMDiff_mlieBracket hV hX) hY)).congr fun y ↦ ?_
  exact TotalSpace.ext rfl (heq_of_eq (lieDerivConnTensor_eq_mlieBracket hV hX hY y))

/-- **Yano metric commutation identity**: for a smooth vector field `V`,
`(∇_w (𝓛_V g))(u, v) = ⟪(𝓛_V ∇)(w, u), v⟫ + ⟪u, (𝓛_V ∇)(w, v)⟫`. -/
theorem derivBilinearTensor_lieDerivMetric {V : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (x : M) (u v w : TangentSpace I x) :
    (CovariantDerivative.leviCivitaConnection I M).derivBilinearTensor
        (lieDerivMetric I V) x u v w =
      inner ℝ (lieDerivConnTensor I V x w u) v + inner ℝ u (lieDerivConnTensor I V x w v) := by
  set cov := CovariantDerivative.leviCivitaConnection I M
  have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection (M := M) I
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨W, hW, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hUd : MDiffAt (T% U) x := hU.mdifferentiableAt (by simp)
  have hWd : MDiffAt (T% W) x := hW.mdifferentiableAt (by simp)
  have hVUd : MDiffAt (T% (fun y ↦ cov V y (U y))) x :=
    (cov.contMDiff_apply hU hV).mdifferentiableAt (by simp)
  have hVWd : MDiffAt (T% (fun y ↦ cov V y (W y))) x :=
    (cov.contMDiff_apply hW hV).mdifferentiableAt (by simp)
  have hsum : (fun y ↦ lieDerivMetric I V y (U y) (W y)) =
      (fun y ↦ inner ℝ (cov V y (U y)) (W y)) + fun y ↦ inner ℝ (U y) (cov V y (W y)) :=
    funext fun y ↦ lieDerivMetric_apply V y (U y) (W y)
  have hm1 := hcov.mvfderiv_inner_eq (FiberBundle.extend E w) hVUd hWd
  have hm2 := hcov.mvfderiv_inner_eq (FiberBundle.extend E w) hUd hVWd
  simp only [FiberBundle.extend_apply_self] at hm1 hm2
  rw [cov.derivBilinearTensor_apply
      (fun _ _ hσ hτ ↦ mdifferentiableAt_lieDerivMetric_apply hV hσ hτ) hUd hWd w,
    hsum, mvfderiv_add (mdifferentiableAt_inner hVUd hWd) (mdifferentiableAt_inner hUd hVWd),
    add_apply, hm1, hm2, lieDerivMetric_apply, lieDerivMetric_apply,
    lieDerivConnTensor_def, lieDerivConnTensor_def,
    cov.secondCovariantDerivative_apply cov hV x hU w,
    cov.secondCovariantDerivative_apply cov hV x hW w,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
  have hskew := hcov.inner_curvatureTensor_eq_neg x (V x) w (U x) (W x)
  linarith

/-- **Yano Koszul inversion formula**: for a smooth vector field `V`,
`2 ⟪(𝓛_V ∇)(u, v), w⟫ = (∇_u (𝓛_V g))(v, w) + (∇_v (𝓛_V g))(w, u) - (∇_w (𝓛_V g))(u, v)`. -/
theorem two_mul_inner_lieDerivConnTensor {V : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (x : M) (u v w : TangentSpace I x) :
    2 * inner ℝ (lieDerivConnTensor I V x u v) w =
      (CovariantDerivative.leviCivitaConnection I M).derivBilinearTensor
          (lieDerivMetric I V) x v w u +
        (CovariantDerivative.leviCivitaConnection I M).derivBilinearTensor
          (lieDerivMetric I V) x w u v -
        (CovariantDerivative.leviCivitaConnection I M).derivBilinearTensor
          (lieDerivMetric I V) x u v w := by
  rw [derivBilinearTensor_lieDerivMetric hV x v w u,
    derivBilinearTensor_lieDerivMetric hV x w u v,
    derivBilinearTensor_lieDerivMetric hV x u v w,
    lieDerivConnTensor_comm hV x v u, lieDerivConnTensor_comm hV x w u,
    lieDerivConnTensor_comm hV x w v,
    real_inner_comm v, real_inner_comm w, real_inner_comm u]
  ring

/-- **Yano Palatini curvature identity**: for smooth vector fields `V`, `X`, `Y`, `Z`,
`(𝓛_V R)(X, Y) Z = (∇_X (𝓛_V ∇))(Y, Z) - (∇_Y (𝓛_V ∇))(X, Z)`. -/
theorem lieDerivCurvature_eq_sub_covDerivLieDerivConn {V X Y Z : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (hX : CMDiff ∞ (T% X))
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    lieDerivCurvature I V X Y Z x =
      covDerivLieDerivConn I V X Y Z x - covDerivLieDerivConn I V Y X Z x := by
  set cov := CovariantDerivative.leviCivitaConnection I M
  have ht : cov.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).2
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (M := M) I)
  have hcovL {A B : Π y : M, TangentSpace I y} (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
      cov (fun y ↦ lieDerivConnTensor I V y (B y) (Z y)) x (A x) =
        mlieBracket I V (fun y ↦ cov (fun z ↦ cov Z z (B z)) y (A y)) x -
          lieDerivConnTensor I V x (A x) (cov Z x (B x)) -
          cov (fun y ↦ cov Z y (B y)) x (mlieBracket I V A x) -
          cov (fun y ↦ cov (mlieBracket I V Z) y (B y)) x (A x) -
          cov (fun y ↦ cov Z y (mlieBracket I V B y)) x (A x) := by
    have hBZ : CMDiff ∞ (T% (fun y ↦ cov Z y (B y))) := cov.contMDiff_apply hB hZ
    have h1 : CMDiff ∞ (T% (mlieBracket I V (fun y ↦ cov Z y (B y)))) :=
      contMDiff_mlieBracket hV hBZ
    have h2 : CMDiff ∞ (T% (fun y ↦ cov (mlieBracket I V Z) y (B y))) :=
      cov.contMDiff_apply hB (contMDiff_mlieBracket hV hZ)
    have h3 : CMDiff ∞ (T% (fun y ↦ cov Z y (mlieBracket I V B y))) :=
      cov.contMDiff_apply (contMDiff_mlieBracket hV hB) hZ
    have hfun : (fun y ↦ lieDerivConnTensor I V y (B y) (Z y)) =
        (mlieBracket I V (fun y ↦ cov Z y (B y)) -
          fun y ↦ cov (mlieBracket I V Z) y (B y)) -
        fun y ↦ cov Z y (mlieBracket I V B y) :=
      funext fun y ↦ lieDerivConnTensor_eq_mlieBracket hV hB hZ y
    have hsub1 := cov.isCovariantDerivativeOnUniv.sub (x := x)
      ((h1.sub_section h2).mdifferentiableAt (x := x) (by simp))
      (h3.mdifferentiableAt (x := x) (by simp))
    have hsub2 := cov.isCovariantDerivativeOnUniv.sub (x := x)
      (h1.mdifferentiableAt (x := x) (by simp)) (h2.mdifferentiableAt (x := x) (by simp))
    have hL_ABZ := lieDerivConnTensor_eq_mlieBracket hV hA hBZ x
    rw [hfun, hsub1, sub_apply, hsub2, sub_apply]
    have hsolve : cov (mlieBracket I V (fun y ↦ cov Z y (B y))) x (A x) =
        mlieBracket I V (fun y ↦ cov (fun z ↦ cov Z z (B z)) y (A y)) x -
          lieDerivConnTensor I V x (A x) (cov Z x (B x)) -
          cov (fun y ↦ cov Z y (B y)) x (mlieBracket I V A x) := by
      rw [hL_ABZ]; abel
    rw [hsolve]
  have hYZ : CMDiff ∞ (T% (fun y ↦ cov Z y (Y y))) := cov.contMDiff_apply hY hZ
  have hXZ : CMDiff ∞ (T% (fun y ↦ cov Z y (X y))) := cov.contMDiff_apply hX hZ
  have hX_YZ : CMDiff ∞ (T% (fun y ↦ cov (fun z ↦ cov Z z (Y z)) y (X y))) :=
    cov.contMDiff_apply hX hYZ
  have hY_XZ : CMDiff ∞ (T% (fun y ↦ cov (fun z ↦ cov Z z (X z)) y (Y y))) :=
    cov.contMDiff_apply hY hXZ
  have hbrXY : CMDiff ∞ (T% (mlieBracket I X Y)) := contMDiff_mlieBracket hX hY
  have hXY_Z : CMDiff ∞ (T% (fun y ↦ cov Z y (mlieBracket I X Y y))) :=
    cov.contMDiff_apply hbrXY hZ
  have hRfun : (fun y ↦ cov.curvatureTensor y (X y) (Y y) (Z y)) =
      ((fun y ↦ cov (fun z ↦ cov Z z (Y z)) y (X y)) -
        fun y ↦ cov (fun z ↦ cov Z z (X z)) y (Y y)) -
      fun y ↦ cov Z y (mlieBracket I X Y y) := by
    funext y; rw [cov.curvatureTensor_apply y hX hY hZ, curvatureOperator_apply]; rfl
  have hbrR : mlieBracket I V (fun y ↦ cov.curvatureTensor y (X y) (Y y) (Z y)) x =
      mlieBracket I V (fun y ↦ cov (fun z ↦ cov Z z (Y z)) y (X y)) x -
        mlieBracket I V (fun y ↦ cov (fun z ↦ cov Z z (X z)) y (Y y)) x -
        mlieBracket I V (fun y ↦ cov Z y (mlieBracket I X Y y)) x := by
    rw [hRfun, sub_eq_add_neg, mlieBracket_add_right
        ((hX_YZ.sub_section hY_XZ).mdifferentiableAt (by simp))
        (hXY_Z.neg_section.mdifferentiableAt (by simp)),
      mlieBracket_neg_right, sub_eq_add_neg, mlieBracket_add_right
        (hX_YZ.mdifferentiableAt (by simp)) (hY_XZ.neg_section.mdifferentiableAt (by simp)),
      mlieBracket_neg_right]
    abel
  have hR1 := cov.curvatureTensor_apply x (contMDiff_mlieBracket hV hX) hY hZ
  have hR2 := cov.curvatureTensor_apply x hX (contMDiff_mlieBracket hV hY) hZ
  have hR3 := cov.curvatureTensor_apply x hX hY (contMDiff_mlieBracket hV hZ)
  have hLbr : lieDerivConnTensor I V x (cov Y x (X x)) (Z x) -
      lieDerivConnTensor I V x (cov X x (Y x)) (Z x) =
      lieDerivConnTensor I V x (mlieBracket I X Y x) (Z x) := by
    rw [← lieDerivConnTensor_sub_left,
      (isTorsionFree_iff cov).1 ht (hX.mdifferentiableAt (by simp))
        (hY.mdifferentiableAt (by simp))]
  let _ : IsManifold I (minSmoothness ℝ 3) M :=
    IsManifold.of_le (m := minSmoothness ℝ 3) (n := ∞) (by simp)
  have hleib : mlieBracket I V (mlieBracket I X Y) x =
      mlieBracket I (mlieBracket I V X) Y x + mlieBracket I X (mlieBracket I V Y) x :=
    leibniz_identity_mlieBracket_apply
      (hV.of_le (by simp [minSmoothness_of_isRCLikeNormedField])).contMDiffAt
      (hX.of_le (by simp [minSmoothness_of_isRCLikeNormedField])).contMDiffAt
      (hY.of_le (by simp [minSmoothness_of_isRCLikeNormedField])).contMDiffAt
  have hLbr_eq := lieDerivConnTensor_eq_mlieBracket hV hbrXY hZ x
  rw [hleib, map_add] at hLbr_eq
  rw [lieDerivCurvature_def, covDerivLieDerivConn_def, covDerivLieDerivConn_def,
    hcovL hX hY, hcovL hY hX, hbrR, hR1, hR2, hR3,
    curvatureOperator_apply, curvatureOperator_apply, curvatureOperator_apply]
  have hLsub : lieDerivConnTensor I V x (cov Y x (X x)) (Z x) =
      lieDerivConnTensor I V x (cov X x (Y x)) (Z x) +
        lieDerivConnTensor I V x (mlieBracket I X Y x) (Z x) := by
    rw [← hLbr]; abel
  rw [hLsub, hLbr_eq]; abel

omit [FiniteDimensional ℝ E] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Expanding a smooth vector field `S` in a local frame `F` agreeing with `e.localFrame b` near
`x`. -/
private theorem eventuallyEq_sum_localFrameCoeff
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas e]
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) {x : M} (hx : x ∈ e.baseSet)
    {F : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y}
    (hFeq : ∀ᶠ y in 𝓝 x, ∀ k, F k y = e.localFrame b k y)
    (S : Π y : M, TangentSpace I y) :
    S =ᶠ[𝓝 x] fun y ↦ ∑ k, e.localFrameCoeff I b k y (S y) • F k y := by
  filter_upwards [e.open_baseSet.mem_nhds hx, hFeq] with y hy hFy
  refine ((e.basisAt b hy).sum_repr (S y)).symm.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [hFy k, e.localFrame_apply_of_mem_baseSet b hy,
    e.localFrameCoeff_apply_of_mem_baseSet b hy S k]

/-- `covDerivLieDerivConn I V Y X Z x` depends linearly on `X x` for fixed `Y` and smooth `V, Z`. -/
private theorem covDerivLieDerivConn_second_tensorial {V Y Z : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    ∃ L : TangentSpace I x →ₗ[ℝ] TangentSpace I x,
      ∀ {X : Π y : M, TangentSpace I y}, CMDiff ∞ (T% X) →
        covDerivLieDerivConn I V Y X Z x = L (X x) := by
  classical
  set cov := CovariantDerivative.leviCivitaConnection I M
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  let b := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  obtain ⟨F, hF, hFeq⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) b le_rfl hx
  let c (k : Fin (Module.finrank ℝ E)) : TangentSpace I x →ₗ[ℝ] ℝ := e.localFrameCoeff I b k x
  refine ⟨∑ k, (c k).smulRight (covDerivLieDerivConn I V Y (F k) Z x), fun {X} hX ↦ ?_⟩
  let f (k : Fin (Module.finrank ℝ E)) (y : M) : ℝ := e.localFrameCoeff I b k y (X y)
  have hf_diff (k : Fin (Module.finrank ℝ E)) : MDiffAt (f k) x :=
    mdifferentiableAt_localFrameCoeff b hx (hX.mdifferentiableAt (by simp)) k
  have hX_ev : X =ᶠ[𝓝 x] fun y ↦ ∑ k, f k y • F k y :=
    eventuallyEq_sum_localFrameCoeff e b hx hFeq X
  have hLX_ev : (fun y ↦ lieDerivConnTensor I V y (X y) (Z y)) =ᶠ[𝓝 x]
      fun y ↦ ∑ k, f k y • lieDerivConnTensor I V y (F k y) (Z y) := by
    filter_upwards [hX_ev] with y hy
    calc
      lieDerivConnTensor I V y (X y) (Z y)
        = lieDerivConnTensor I V y (∑ k, f k y • F k y) (Z y) := congrArg (fun w ↦
            lieDerivConnTensor I V y w (Z y)) hy
      _ = ∑ k, lieDerivConnTensor I V y (f k y • F k y) (Z y) :=
          lieDerivConnTensor_sum_left Finset.univ V y (fun k ↦ f k y • F k y) (Z y)
      _ = ∑ k, f k y • lieDerivConnTensor I V y (F k y) (Z y) :=
          Finset.sum_congr rfl fun k _ ↦ lieDerivConnTensor_smul_left V y (f k y) (F k y) (Z y)
  have hLF_cmd (k : Fin (Module.finrank ℝ E)) :
      CMDiff ∞ (T% (fun y ↦ lieDerivConnTensor I V y (F k y) (Z y))) :=
    contMDiff_lieDerivConnTensor_apply hV (hF k) hZ
  have hcov_smul_sum : ∀ (s : Finset (Fin (Module.finrank ℝ E)))
      (S : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y),
      (∀ k, MDiffAt (T% (S k)) x) →
      MDiffAt (T% (fun y ↦ ∑ k ∈ s, f k y • S k y)) x ∧
      cov (fun y ↦ ∑ k ∈ s, f k y • S k y) x (Y x) =
        ∑ k ∈ s, (mvfderiv I (f k) x (Y x) • S k x + f k x • cov (S k) x (Y x)) := by
    intro s S hS
    induction s using Finset.cons_induction with
    | empty =>
      refine ⟨(mdifferentiableAt_zeroSection (IB := I) (F := E) (E := TangentSpace I)
        (x := x)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
          TotalSpace.ext rfl (by simp only [Finset.sum_empty]; exact HEq.rfl)), ?_⟩
      change cov (0 : Π y : M, TangentSpace I y) x (Y x) = 0
      rw [cov.zero]; simp
    | cons a s ha ih =>
      have ha_md : MDiffAt (T% (f a • S a)) x := (hf_diff a).smul_section (hS a)
      have hfun : (fun y ↦ ∑ k ∈ Finset.cons a s ha, f k y • S k y) =
          (f a • S a) + fun y ↦ ∑ k ∈ s, f k y • S k y := by
        funext y; exact Finset.sum_cons ha
      refine ⟨(mdifferentiableAt_add_section ha_md ih.1).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ TotalSpace.ext rfl (heq_of_eq (Finset.sum_cons ha))),
        ?_⟩
      rw [hfun, cov.isCovariantDerivativeOnUniv.add ha_md ih.1, add_apply,
        cov.isCovariantDerivativeOnUniv.leibniz (hS a) (hf_diff a), add_apply,
        smul_apply, ContinuousLinearMap.smulRight_apply, ih.2,
        Finset.sum_cons, add_comm (f a x • cov (S a) x (Y x))]
  have h1 := hcov_smul_sum Finset.univ (fun k y ↦ lieDerivConnTensor I V y (F k y) (Z y))
    (fun k ↦ (hLF_cmd k).mdifferentiableAt (by simp))
  have h2 := hcov_smul_sum Finset.univ F (fun k ↦ (hF k).mdifferentiableAt (by simp))
  have hcovLX : cov (fun y ↦ lieDerivConnTensor I V y (X y) (Z y)) x (Y x) =
      ∑ k, (mvfderiv I (f k) x (Y x) • lieDerivConnTensor I V x (F k x) (Z x) +
        f k x • cov (fun y ↦ lieDerivConnTensor I V y (F k y) (Z y)) x (Y x)) := by
    have hcongr := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((contMDiff_lieDerivConnTensor_apply hV hX hZ).mdifferentiableAt (by simp))
      h1.1 Filter.univ_mem hLX_ev
    rw [hcongr, h1.2]
  have hcovX : cov X x (Y x) =
      ∑ k, (mvfderiv I (f k) x (Y x) • F k x + f k x • cov (F k) x (Y x)) := by
    have hcongr := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hX.mdifferentiableAt (by simp)) h2.1 Filter.univ_mem hX_ev
    rw [hcongr, h2.2]
  have hLX_x : lieDerivConnTensor I V x (cov X x (Y x)) (Z x) =
      ∑ k, (mvfderiv I (f k) x (Y x) • lieDerivConnTensor I V x (F k x) (Z x) +
        f k x • lieDerivConnTensor I V x (cov (F k) x (Y x)) (Z x)) := by
    rw [hcovX]
    simpa only [lieDerivConnTensor_add_left, lieDerivConnTensor_smul_left] using
      lieDerivConnTensor_sum_left Finset.univ V x
        (fun k ↦ mvfderiv I (f k) x (Y x) • F k x + f k x • cov (F k) x (Y x)) (Z x)
  have hX_Z : lieDerivConnTensor I V x (X x) (cov Z x (Y x)) =
      ∑ k, f k x • lieDerivConnTensor I V x (F k x) (cov Z x (Y x)) := by
    have hx_eq : X x = ∑ k, f k x • F k x := hX_ev.self_of_nhds
    rw [hx_eq]
    simpa only [lieDerivConnTensor_smul_left] using
      lieDerivConnTensor_sum_left Finset.univ V x (fun k ↦ f k x • F k x) (cov Z x (Y x))
  rw [covDerivLieDerivConn_def, hcovLX, hLX_x, hX_Z]
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
    covDerivLieDerivConn_def]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change _ = f k x • _
  rw [smul_sub, smul_sub]; abel

/-- `lieDerivCurvature I V X Y Z x` is represented by a linear endomorphism in its `X`-slot for
fixed smooth `V`, `Y`, `Z`. -/
private theorem exists_linearMap_lieDerivCurvature {V Y Z : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    ∃ T : TangentSpace I x →ₗ[ℝ] TangentSpace I x,
      ∀ {X : Π y : M, TangentSpace I y}, CMDiff ∞ (T% X) →
        lieDerivCurvature I V X Y Z x = T (X x) := by
  set cov := CovariantDerivative.leviCivitaConnection I M
  obtain ⟨L₂, hL₂⟩ := covDerivLieDerivConn_second_tensorial (Y := Y) hV hZ x
  let L₁ : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    (cov (fun y ↦ lieDerivConnTensor I V y (Y y) (Z y)) x).toLinearMap -
      { toFun := fun u ↦ lieDerivConnTensor I V x (cov Y x u) (Z x)
        map_add' := fun u₁ u₂ ↦ by simp
        map_smul' := fun r u ↦ by simp } -
      { toFun := fun u ↦ lieDerivConnTensor I V x (Y x) (cov Z x u)
        map_add' := fun u₁ u₂ ↦ by simp
        map_smul' := fun r u ↦ by simp }
  refine ⟨L₁ - L₂, fun {X} hX ↦ ?_⟩
  rw [lieDerivCurvature_eq_sub_covDerivLieDerivConn hV hX hY hZ x, hL₂ hX]
  simp only [LinearMap.sub_apply, L₁, ContinuousLinearMap.coe_coe, LinearMap.coe_mk,
    AddHom.coe_mk, covDerivLieDerivConn_def, cov]

/-- **Contraction of `𝓛_V R` equals `𝓛_V Ric`**: for smooth vector fields `V`, `Y`, `Z`, any
orthonormal basis `b` of `T_x M`, and any family of smooth vector fields `F_ext i` extending `b i`
at `x`, `(𝓛_V Ric)(Y, Z) = ∑ i, ⟪(𝓛_V R)(F_ext i, Y) Z, b i⟫`. -/
theorem lieDerivRicci_eq_sum_lieDerivCurvature {ι : Type*} [Fintype ι]
    {V Y Z : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (F_ext : ι → Π y : M, TangentSpace I y) (hF_ext : ∀ i, CMDiff ∞ (T% (F_ext i)))
    (hF_eq : ∀ i, F_ext i x = b i) :
    lieDerivRicci I V Y Z x = ∑ i, inner ℝ (lieDerivCurvature I V (F_ext i) Y Z x) (b i) := by
  classical
  set cov := CovariantDerivative.leviCivitaConnection I M
  obtain ⟨T, hT⟩ := exists_linearMap_lieDerivCurvature hV hY hZ x
  have hRHS : ∑ i, inner ℝ (lieDerivCurvature I V (F_ext i) Y Z x) (b i) =
      LinearMap.trace ℝ (TangentSpace I x) T := by
    rw [LinearMap.trace_eq_sum_inner T b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hT (hF_ext i), hF_eq i, real_inner_comm]
  rw [hRHS]
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  let fb := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  obtain ⟨F, hF, hFeq⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) fb le_rfl hx
  let c (k : Fin (Module.finrank ℝ E)) : TangentSpace I x →ₗ[ℝ] ℝ := e.localFrameCoeff I fb k x
  have hFx (k : Fin (Module.finrank ℝ E)) : F k x = e.localFrame fb k x := hFeq.self_of_nhds k
  have hdual (i j : Fin (Module.finrank ℝ E)) : c i (F j x) = if i = j then 1 else 0 := by
    rw [hFx j, localFrameCoeff_localFrame fb hx]
  have htrace : LinearMap.trace ℝ (TangentSpace I x) T =
      ∑ k, c k (lieDerivCurvature I V (F k) Y Z x) := by
    rw [trace_eq_sum_localFrameCoeff I fb hx T]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← hFx k, ← hT (hF k)]
  rw [htrace]
  have hbr_coeff {S : Π y : M, TangentSpace I y} (hS : CMDiff ∞ (T% S))
      (k : Fin (Module.finrank ℝ E)) :
      c k (mlieBracket I V S x) =
        mvfderiv I (fun y ↦ e.localFrameCoeff I fb k y (S y)) x (V x) +
          ∑ j, c j (S x) * c k (mlieBracket I V (F j) x) := by
    let a (j : Fin (Module.finrank ℝ E)) (y : M) : ℝ := e.localFrameCoeff I fb j y (S y)
    have ha_diff (j : Fin (Module.finrank ℝ E)) : MDiffAt (a j) x :=
      mdifferentiableAt_localFrameCoeff fb hx (hS.mdifferentiableAt (by simp)) j
    have hS_ev : S =ᶠ[𝓝 x] fun y ↦ ∑ j, a j y • F j y :=
      eventuallyEq_sum_localFrameCoeff e fb hx hFeq S
    have hbr_sum : ∀ (s : Finset (Fin (Module.finrank ℝ E))),
        MDiffAt (T% (fun y ↦ ∑ j ∈ s, a j y • F j y)) x ∧
        mlieBracket I V (fun y ↦ ∑ j ∈ s, a j y • F j y) x =
          ∑ j ∈ s, (mvfderiv I (a j) x (V x) • F j x + a j x • mlieBracket I V (F j) x) := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        refine ⟨(mdifferentiableAt_zeroSection (IB := I) (F := E) (E := TangentSpace I)
          (x := x)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
            TotalSpace.ext rfl (by simp only [Finset.sum_empty]; exact HEq.rfl)), ?_⟩
        change mlieBracket I V (0 : Π y : M, TangentSpace I y) x = 0
        rw [mlieBracket_zero_right]; rfl
      | cons i s hi ih =>
        have hi_md : MDiffAt (T% (a i • F i)) x :=
          (ha_diff i).smul_section ((hF i).mdifferentiableAt (by simp))
        have hfun : (fun y ↦ ∑ j ∈ Finset.cons i s hi, a j y • F j y) =
            (a i • F i) + fun y ↦ ∑ j ∈ s, a j y • F j y := by
          funext y; exact Finset.sum_cons hi
        refine ⟨(mdifferentiableAt_add_section hi_md ih.1).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ TotalSpace.ext rfl (heq_of_eq (Finset.sum_cons hi))),
          ?_⟩
        rw [hfun, mlieBracket_add_right hi_md ih.1,
          mlieBracket_smul_right (ha_diff i) ((hF i).mdifferentiableAt (by simp)), ih.2,
          Finset.sum_cons]
    have hbr_eq : mlieBracket I V S x =
        ∑ j, (mvfderiv I (a j) x (V x) • F j x + a j x • mlieBracket I V (F j) x) := by
      have hcongr : mlieBracket I V S x = mlieBracket I V (fun y ↦ ∑ j, a j y • F j y) x :=
        Filter.EventuallyEq.mlieBracket_vectorField_eq (I := I) Filter.EventuallyEq.rfl hS_ev
      rw [hcongr, (hbr_sum Finset.univ).2]
    rw [hbr_eq, map_sum]
    simp only [map_add, map_smul, smul_eq_mul, hdual, mul_ite, mul_one, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl
  have hS_cmd (k : Fin (Module.finrank ℝ E)) :
      CMDiff ∞ (T% (fun y ↦ cov.curvatureTensor y (F k y) (Y y) (Z y))) :=
    (cov.contMDiff_curvatureOperator (hF k) hY hZ).congr fun y ↦
      TotalSpace.ext rfl (heq_of_eq (cov.curvatureTensor_apply y (hF k) hY hZ))
  have hRic_ev : (fun y ↦ cov.ricciTensor y (Y y) (Z y)) =ᶠ[𝓝 x]
      fun y ↦ ∑ k, e.localFrameCoeff I fb k y (cov.curvatureTensor y (F k y) (Y y) (Z y)) := by
    filter_upwards [e.open_baseSet.mem_nhds hx, hFeq] with y hy hFy
    rw [cov.ricciTensor_eq_sum y (e.basisAt fb hy)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [e.localFrameCoeff_apply_of_mem_baseSet fb hy
        (fun z ↦ cov.curvatureTensor z (F k z) (Y z) (Z z)) k,
      ← e.localFrame_apply_of_mem_baseSet fb hy, ← hFy k]
  have hV_ric : mvfderiv I (fun y ↦ cov.ricciTensor y (Y y) (Z y)) x (V x) =
      ∑ k, mvfderiv I (fun y ↦ e.localFrameCoeff I fb k y
        (cov.curvatureTensor y (F k y) (Y y) (Z y))) x (V x) := by
    have hcoeff (k : Fin (Module.finrank ℝ E)) :
        MDiffAt (fun y ↦ e.localFrameCoeff I fb k y
          (cov.curvatureTensor y (F k y) (Y y) (Z y))) x :=
      mdifferentiableAt_localFrameCoeff fb hx ((hS_cmd k).mdifferentiableAt (by simp)) k
    rw [hRic_ev.mvfderiv_eq, TauCeti.mvfderiv_fun_sum fun k _ ↦ hcoeff k]
    exact _root_.sum_apply ..
  have hRic_sum (u v : TangentSpace I x) :
      cov.ricciTensor x u v = ∑ k, c k (cov.curvatureTensor x (F k x) u v) := by
    rw [cov.ricciTensor_eq_sum x (e.basisAt fb hx)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hFk : F k x = e.basisAt fb hx k := by rw [hFx k, e.localFrame_apply_of_mem_baseSet fb hx]
    rw [hFk]
    obtain ⟨s, -, hs⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞
      (cov.curvatureTensor x (e.basisAt fb hx k) u v)
    rw [← hs, e.localFrameCoeff_apply_of_mem_baseSet fb hx s k]
  have hFbr_sum : ∑ k, c k (cov.curvatureTensor x (mlieBracket I V (F k) x) (Y x) (Z x)) =
      ∑ k, ∑ j, c j (cov.curvatureTensor x (F k x) (Y x) (Z x)) *
        c k (mlieBracket I V (F j) x) := by
    have hrep (w : TangentSpace I x) : w = ∑ j, c j w • F j x := by
      refine ((e.basisAt fb hx).sum_repr w).symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      have hFj : F j x = e.basisAt fb hx j := by rw [hFx j, e.localFrame_apply_of_mem_baseSet fb hx]
      obtain ⟨s, -, hs⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
      rw [hFj, ← hs, e.localFrameCoeff_apply_of_mem_baseSet fb hx s j]
    have hstep (k : Fin (Module.finrank ℝ E)) :
        c k (cov.curvatureTensor x (mlieBracket I V (F k) x) (Y x) (Z x)) =
          ∑ j, c j (mlieBracket I V (F k) x) *
            c k (cov.curvatureTensor x (F j x) (Y x) (Z x)) := by
      conv_lhs => rw [hrep (mlieBracket I V (F k) x)]
      simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul]
    simp_rw [hstep]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hterm (k : Fin (Module.finrank ℝ E)) :
      c k (lieDerivCurvature I V (F k) Y Z x) =
        mvfderiv I (fun y ↦ e.localFrameCoeff I fb k y
            (cov.curvatureTensor y (F k y) (Y y) (Z y))) x (V x) +
          ∑ j, c j (cov.curvatureTensor x (F k x) (Y x) (Z x)) *
            c k (mlieBracket I V (F j) x) -
          c k (cov.curvatureTensor x (mlieBracket I V (F k) x) (Y x) (Z x)) -
          c k (cov.curvatureTensor x (F k x) (mlieBracket I V Y x) (Z x)) -
          c k (cov.curvatureTensor x (F k x) (Y x) (mlieBracket I V Z x)) := by
    rw [lieDerivCurvature_def, map_sub, map_sub, map_sub, hbr_coeff (hS_cmd k) k]
  simp_rw [hterm]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [lieDerivRicci_def, hV_ric, hRic_sum (mlieBracket I V Y x) (Z x),
    hRic_sum (Y x) (mlieBracket I V Z x), hFbr_sum]
  ring

end YanoCalculus

/-! ### 3. General Ricci solitons, conformal/$*$-Ricci solitons, $\eta$-solitons, and flows -/

section SolitonsAndFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

section Definitions

variable (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A **$*$-Einstein manifold** with respect to `Sstar` and constant `c : ℝ`: `S* = c g`. -/
def IsStarEinsteinWith (Sstar : (x : M) → TangentSpace I x → TangentSpace I x → ℝ)
    (c : ℝ) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x), Sstar x u v = c * inner ℝ u v

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A **general (non-gradient) Ricci soliton** (Hamilton–Perelman sign convention): a smooth vector
field `V` and constant `λ : ℝ` solving `(1 / 2) 𝓛_V g + Ric = λ g` (`λ > 0` shrinking, `λ = 0`
steady, `λ < 0` expanding). -/
structure IsRicciSoliton (V : Π x : M, TangentSpace I x) (lam : ℝ) : Prop where
  /-- The potential vector field `V` is smooth. -/
  contMDiff : CMDiff ∞ (T% V)
  /-- Pointwise soliton equation `(1 / 2) 𝓛_V g + Ric = λ g`. -/
  soliton_eq : ∀ (x : M) (u v : TangentSpace I x),
    (1 / 2 : ℝ) * lieDerivMetric I V x u v +
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v = lam * inner ℝ u v

/-- A **general Ricci soliton** in the plus-sign contact-geometry convention: a smooth vector field
`V` and constant `λ : ℝ` solving `(1 / 2) 𝓛_V g + Ric + λ g = 0` (`λ < 0` shrinking, `λ = 0`
steady, `λ > 0` expanding). -/
structure IsRicciSolitonPlus (V : Π x : M, TangentSpace I x) (lam : ℝ) : Prop where
  /-- The potential vector field `V` is smooth. -/
  contMDiff : CMDiff ∞ (T% V)
  /-- Pointwise soliton equation `(1 / 2) 𝓛_V g + Ric + λ g = 0`. -/
  soliton_eq : ∀ (x : M) (u v : TangentSpace I x),
    (1 / 2 : ℝ) * lieDerivMetric I V x u v +
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v + lam * inner ℝ u v = 0

/-- A **conformal Ricci soliton** (Basu–Bhattacharyya): a smooth vector field `V`, constant
`λ : ℝ`, and scalar non-dynamical field `p : M → ℝ` solving
`𝓛_V g + 2 Ric + (2 λ - (p + 2 / n)) g = 0`. -/
structure IsConformalRicciSoliton (V : Π x : M, TangentSpace I x) (lam : ℝ)
    (p : M → ℝ) : Prop where
  /-- The potential vector field `V` is smooth. -/
  contMDiff : CMDiff ∞ (T% V)
  /-- Pointwise conformal Ricci soliton equation. -/
  soliton_eq : ∀ (x : M) (u v : TangentSpace I x),
    lieDerivMetric I V x u v +
      2 * (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v +
      (2 * lam - (p x + 2 / (Module.finrank ℝ E : ℝ))) * inner ℝ u v = 0

/-- A **$*$-Ricci soliton** with respect to a given `$*$-Ricci` bilinear field `Sstar`:
`𝓛_V g + 2 S* + 2 λ g = 0` (Kaimakamis–Panagiotidou convention). -/
structure IsStarRicciSolitonWith (Sstar : (x : M) → TangentSpace I x → TangentSpace I x → ℝ)
    (V : Π x : M, TangentSpace I x) (lam : ℝ) : Prop where
  /-- The potential vector field `V` is smooth. -/
  contMDiff : CMDiff ∞ (T% V)
  /-- Pointwise $*$-Ricci soliton equation `𝓛_V g + 2 S* + 2 λ g = 0`. -/
  soliton_eq : ∀ (x : M) (u v : TangentSpace I x),
    lieDerivMetric I V x u v + 2 * Sstar x u v + 2 * lam * inner ℝ u v = 0

/-- An **almost $*$-Ricci soliton** with respect to `Sstar` and a smooth scalar `λ : M → ℝ`:
`𝓛_V g + 2 S* + 2 λ(x) g = 0`. -/
structure IsAlmostStarRicciSolitonWith
    (Sstar : (x : M) → TangentSpace I x → TangentSpace I x → ℝ)
    (V : Π x : M, TangentSpace I x) (lam : M → ℝ) : Prop where
  /-- The potential vector field `V` is smooth. -/
  contMDiff : CMDiff ∞ (T% V)
  /-- The soliton function `λ` is smooth. -/
  contMDiff_lam : ContMDiff I 𝓘(ℝ) ∞ lam
  /-- Pointwise almost $*$-Ricci soliton equation `𝓛_V g + 2 S* + 2 λ(x) g = 0`. -/
  soliton_eq : ∀ (x : M) (u v : TangentSpace I x),
    lieDerivMetric I V x u v + 2 * Sstar x u v + 2 * lam x * inner ℝ u v = 0

/-- A **$*$-conformal Ricci soliton** (Majhi–Dey) with respect to `Sstar`, constant `λ : ℝ`, and
pressure field `p : M → ℝ`: `𝓛_V g + 2 S* + (2 λ - (p + 2 / n)) g = 0`. -/
structure IsStarConformalRicciSolitonWith
    (Sstar : (x : M) → TangentSpace I x → TangentSpace I x → ℝ)
    (V : Π x : M, TangentSpace I x) (lam : ℝ) (p : M → ℝ) : Prop where
  /-- The potential vector field `V` is smooth. -/
  contMDiff : CMDiff ∞ (T% V)
  /-- Pointwise $*$-conformal Ricci soliton equation. -/
  soliton_eq : ∀ (x : M) (u v : TangentSpace I x),
    lieDerivMetric I V x u v + 2 * Sstar x u v +
      (2 * lam - (p x + 2 / (Module.finrank ℝ E : ℝ))) * inner ℝ u v = 0

/-- An **$\eta$-Einstein manifold** with respect to a 1-form `η` and scalars `a, b : M → ℝ`:
`Ric(u, v) = a(x) ⟪u, v⟫ + b(x) η(u) η(v)`. -/
def IsEtaEinstein (η : (x : M) → TangentSpace I x → ℝ) (a b : M → ℝ) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x),
    (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v =
      a x * inner ℝ u v + b x * η x u * η x v

/-- An **$\eta$-Ricci soliton** with respect to a 1-form `η`, vector field `V`, and constants
`λ, μ : ℝ`: `(1 / 2) 𝓛_V g + Ric + λ g + μ (η ⊗ η) = 0`. -/
structure IsEtaRicciSoliton (η : (x : M) → TangentSpace I x → ℝ)
    (V : Π x : M, TangentSpace I x) (lam mu : ℝ) : Prop where
  /-- The potential vector field `V` is smooth. -/
  contMDiff : CMDiff ∞ (T% V)
  /-- Pointwise $\eta$-Ricci soliton equation `(1 / 2) 𝓛_V g + Ric + λ g + μ (η ⊗ η) = 0`. -/
  soliton_eq : ∀ (x : M) (u v : TangentSpace I x),
    (1 / 2 : ℝ) * lieDerivMetric I V x u v +
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v +
      lam * inner ℝ u v + mu * η x u * η x v = 0

end Definitions

variable {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Unpacked characterization of `IsRicciSoliton`. -/
@[simp, grind =]
theorem isRicciSoliton_iff {V : Π x : M, TangentSpace I x} {lam : ℝ} :
    IsRicciSoliton I V lam ↔
      CMDiff ∞ (T% V) ∧ ∀ (x : M) (u v : TangentSpace I x),
        (1 / 2 : ℝ) * lieDerivMetric I V x u v +
          (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v = lam * inner ℝ u v :=
  ⟨fun h ↦ ⟨h.contMDiff, h.soliton_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Unpacked characterization of `IsRicciSolitonPlus`. -/
@[simp, grind =]
theorem isRicciSolitonPlus_iff {V : Π x : M, TangentSpace I x} {lam : ℝ} :
    IsRicciSolitonPlus I V lam ↔
      CMDiff ∞ (T% V) ∧ ∀ (x : M) (u v : TangentSpace I x),
        (1 / 2 : ℝ) * lieDerivMetric I V x u v +
          (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v +
            lam * inner ℝ u v = 0 :=
  ⟨fun h ↦ ⟨h.contMDiff, h.soliton_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Sign-convention bridge: `IsRicciSolitonPlus I V lam ↔ IsRicciSoliton I V (-lam)`. -/
theorem isRicciSolitonPlus_iff_isRicciSoliton_neg {V : Π x : M, TangentSpace I x} {lam : ℝ} :
    IsRicciSolitonPlus I V lam ↔ IsRicciSoliton I V (-lam) := by
  simp only [isRicciSolitonPlus_iff, isRicciSoliton_iff]
  refine and_congr_right fun _ ↦ forall₃_congr fun x u v ↦ ?_
  constructor <;> intro h <;> linarith

/-- **Gradient soliton bridge**: a smooth function `f` defines a gradient Ricci soliton
`IsGradientRicciSoliton I f lam` iff `IsRicciSoliton I (mgradient I f) lam`. -/
theorem isGradientRicciSoliton_iff_isRicciSoliton_mgradient {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {lam : ℝ} :
    IsGradientRicciSoliton I f lam ↔ IsRicciSoliton I (mgradient I f) lam := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hG : CMDiff ∞ (T% (mgradient I f)) := contMDiff_mgradient hf
  rw [isGradientRicciSoliton_iff, isRicciSoliton_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨hG, fun x u v ↦ ?_⟩, fun ⟨_, h⟩ ↦ ⟨hf, fun x u v ↦ ?_⟩⟩
  · rw [lieDerivMetric_mgradient_eq_two_mul_hessian hf x u v]; have hx := h x u v; linarith
  · have hx := h x u v; rw [lieDerivMetric_mgradient_eq_two_mul_hessian hf x u v] at hx; linarith

/-- If a Ricci soliton `(V, λ)` has a Killing potential field `V`, then `Ric = λ g`. -/
theorem IsRicciSoliton.ricciTensor_eq_of_isKillingField {V : Π x : M, TangentSpace I x} {lam : ℝ}
    (hsol : IsRicciSoliton I V lam) (hK : IsKillingField I V) (x : M) (u v : TangentSpace I x) :
    (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v = lam * inner ℝ u v := by
  have hzero := (isKillingField_iff_lieDerivMetric_eq_zero.1 hK).2 x
  have h := hsol.soliton_eq x u v
  rw [hzero, zero_apply, zero_apply] at h; linarith

/-- If a Ricci soliton `(V, λ)` has a Killing potential field `V`, then the Levi-Civita connection
is Einstein (`CovariantDerivative.IsEinstein`). -/
theorem IsRicciSoliton.isEinstein_of_isKillingField {V : Π x : M, TangentSpace I x} {lam : ℝ}
    (hsol : IsRicciSoliton I V lam) (hK : IsKillingField I V) :
    (CovariantDerivative.leviCivitaConnection I M).IsEinstein := by
  set cov := CovariantDerivative.leviCivitaConnection I M
  rw [cov.isEinstein_iff]
  intro x
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ (TangentSpace I x)) with hn | hn
  · rw [cov.isEinsteinAt_iff]
    ext u v
    have hsub : Subsingleton (TangentSpace I x) := Module.finrank_zero_iff.mp hn
    rw [hsub.elim u 0]; simp
  · rw [cov.isEinsteinAt_iff_exists_ricciTensor_eq_smul x hn]
    exact ⟨lam, by ext u v; exact hsol.ricciTensor_eq_of_isKillingField hK x u v⟩

/-- If a plus-convention Ricci soliton `(V, λ)` has a Killing potential field `V`, then
`Ric = (-λ) g`. -/
theorem IsRicciSolitonPlus.ricciTensor_eq_of_isKillingField {V : Π x : M, TangentSpace I x}
    {lam : ℝ} (hsol : IsRicciSolitonPlus I V lam) (hK : IsKillingField I V) (x : M)
    (u v : TangentSpace I x) :
    (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v = (-lam) * inner ℝ u v :=
  (isRicciSolitonPlus_iff_isRicciSoliton_neg.1 hsol).ricciTensor_eq_of_isKillingField hK x u v

/-- If a plus-convention Ricci soliton `(V, λ)` has a Killing potential field `V`, then the
Levi-Civita connection is Einstein (`CovariantDerivative.IsEinstein`). -/
theorem IsRicciSolitonPlus.isEinstein_of_isKillingField {V : Π x : M, TangentSpace I x} {lam : ℝ}
    (hsol : IsRicciSolitonPlus I V lam) (hK : IsKillingField I V) :
    (CovariantDerivative.leviCivitaConnection I M).IsEinstein :=
  (isRicciSolitonPlus_iff_isRicciSoliton_neg.1 hsol).isEinstein_of_isKillingField hK

/-- **Trace identity for `IsRicciSoliton`**: `div V(x) + Scal(x) = n λ`. -/
theorem IsRicciSoliton.divergence_add_scalarCurvature {V : Π x : M, TangentSpace I x} {lam : ℝ}
    (hsol : IsRicciSoliton I V lam) (x : M) :
    divergence I V x + (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x =
      (Module.finrank ℝ E : ℝ) * lam := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have htr : ∑ i, ((1 / 2 : ℝ) * lieDerivMetric I V x (b i) (b i) +
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x (b i) (b i)) =
      (Module.finrank ℝ E : ℝ) * lam := by
    have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
        (1 / 2 : ℝ) * lieDerivMetric I V x (b i) (b i) +
          (CovariantDerivative.leviCivitaConnection I M).ricciTensor x (b i) (b i) = lam := by
      have h := hsol.soliton_eq x (b i) (b i); rw [b.inner_eq_one, mul_one] at h; exact h
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq, nsmul_eq_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_lieDerivMetric_eq_two_mul_divergence V x b,
    ← (CovariantDerivative.leviCivitaConnection I M).scalarCurvature_eq_sum x b] at htr
  linarith

/-- **Trace identity for `IsRicciSolitonPlus`**: `div V(x) + Scal(x) + n λ = 0`. -/
theorem IsRicciSolitonPlus.divergence_add_scalarCurvature {V : Π x : M, TangentSpace I x} {lam : ℝ}
    (hsol : IsRicciSolitonPlus I V lam) (x : M) :
    divergence I V x + (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x +
      (Module.finrank ℝ E : ℝ) * lam = 0 := by
  have h := (isRicciSolitonPlus_iff_isRicciSoliton_neg.1 hsol).divergence_add_scalarCurvature x
  linarith

/-- Unpacked characterization of `IsConformalRicciSoliton`. -/
@[simp, grind =]
theorem isConformalRicciSoliton_iff {V : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ} :
    IsConformalRicciSoliton I V lam p ↔
      CMDiff ∞ (T% V) ∧ ∀ (x : M) (u v : TangentSpace I x),
        lieDerivMetric I V x u v +
          2 * (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v +
          (2 * lam - (p x + 2 / (Module.finrank ℝ E : ℝ))) * inner ℝ u v = 0 :=
  ⟨fun h ↦ ⟨h.contMDiff, h.soliton_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Specialization of a conformal Ricci soliton at the constant pressure `p = -2 / n` recovers
`IsRicciSolitonPlus I V lam`. -/
theorem isConformalRicciSoliton_neg_two_div_finrank_iff {V : Π x : M, TangentSpace I x} {lam : ℝ} :
    IsConformalRicciSoliton I V lam (fun _ ↦ -(2 / (Module.finrank ℝ E : ℝ))) ↔
      IsRicciSolitonPlus I V lam := by
  simp only [isConformalRicciSoliton_iff, isRicciSolitonPlus_iff, neg_add_cancel, sub_zero]
  refine and_congr_right fun _ ↦ forall₃_congr fun x u v ↦ ?_
  constructor <;> intro h <;> linarith

omit [T2Space M] in
/-- Unpacked characterization of `IsStarRicciSolitonWith`. -/
@[simp, grind =]
theorem isStarRicciSolitonWith_iff
    {Sstar : (x : M) → TangentSpace I x → TangentSpace I x → ℝ}
    {V : Π x : M, TangentSpace I x} {lam : ℝ} :
    IsStarRicciSolitonWith I Sstar V lam ↔
      CMDiff ∞ (T% V) ∧ ∀ (x : M) (u v : TangentSpace I x),
        lieDerivMetric I V x u v + 2 * Sstar x u v + 2 * lam * inner ℝ u v = 0 :=
  ⟨fun h ↦ ⟨h.contMDiff, h.soliton_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

omit [T2Space M] in
/-- Unpacked characterization of `IsAlmostStarRicciSolitonWith`. -/
@[simp, grind =]
theorem isAlmostStarRicciSolitonWith_iff
    {Sstar : (x : M) → TangentSpace I x → TangentSpace I x → ℝ}
    {V : Π x : M, TangentSpace I x} {lam : M → ℝ} :
    IsAlmostStarRicciSolitonWith I Sstar V lam ↔
      CMDiff ∞ (T% V) ∧ ContMDiff I 𝓘(ℝ) ∞ lam ∧ ∀ (x : M) (u v : TangentSpace I x),
        lieDerivMetric I V x u v + 2 * Sstar x u v + 2 * lam x * inner ℝ u v = 0 :=
  ⟨fun h ↦ ⟨h.contMDiff, h.contMDiff_lam, h.soliton_eq⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

omit [T2Space M] in
/-- Unpacked characterization of `IsStarConformalRicciSolitonWith`. -/
@[simp, grind =]
theorem isStarConformalRicciSolitonWith_iff
    {Sstar : (x : M) → TangentSpace I x → TangentSpace I x → ℝ}
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ} :
    IsStarConformalRicciSolitonWith I Sstar V lam p ↔
      CMDiff ∞ (T% V) ∧ ∀ (x : M) (u v : TangentSpace I x),
        lieDerivMetric I V x u v + 2 * Sstar x u v +
          (2 * lam - (p x + 2 / (Module.finrank ℝ E : ℝ))) * inner ℝ u v = 0 :=
  ⟨fun h ↦ ⟨h.contMDiff, h.soliton_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Definitional characterization of `IsStarEinsteinWith`. -/
@[simp, grind =]
theorem isStarEinsteinWith_iff
    {Sstar : (x : M) → TangentSpace I x → TangentSpace I x → ℝ} {c : ℝ} :
    IsStarEinsteinWith I Sstar c ↔
      ∀ (x : M) (u v : TangentSpace I x), Sstar x u v = c * inner ℝ u v :=
  Iff.rfl

/-- Definitional characterization of `IsEtaEinstein`. -/
@[simp, grind =]
theorem isEtaEinstein_iff {η : (x : M) → TangentSpace I x → ℝ} {a b : M → ℝ} :
    IsEtaEinstein I η a b ↔
      ∀ (x : M) (u v : TangentSpace I x),
        (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v =
          a x * inner ℝ u v + b x * η x u * η x v :=
  Iff.rfl

/-- Unpacked characterization of `IsEtaRicciSoliton`. -/
@[simp, grind =]
theorem isEtaRicciSoliton_iff {η : (x : M) → TangentSpace I x → ℝ}
    {V : Π x : M, TangentSpace I x} {lam mu : ℝ} :
    IsEtaRicciSoliton I η V lam mu ↔
      CMDiff ∞ (T% V) ∧ ∀ (x : M) (u v : TangentSpace I x),
        (1 / 2 : ℝ) * lieDerivMetric I V x u v +
          (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v +
          lam * inner ℝ u v + mu * η x u * η x v = 0 :=
  ⟨fun h ↦ ⟨h.contMDiff, h.soliton_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- If `V` is Killing and `(V, λ)` is a `$*$-Ricci` soliton, then the manifold is `$*$-Einstein`
with constant `-λ`. -/
theorem IsStarRicciSolitonWith.isStarEinsteinWith_of_isKillingField
    {Sstar : (x : M) → TangentSpace I x → TangentSpace I x → ℝ}
    {V : Π x : M, TangentSpace I x} {lam : ℝ}
    (hsol : IsStarRicciSolitonWith I Sstar V lam) (hK : IsKillingField I V) :
    IsStarEinsteinWith I Sstar (-lam) := by
  intro x u v
  have hzero := (isKillingField_iff_lieDerivMetric_eq_zero.1 hK).2 x
  have h := hsol.soliton_eq x u v
  rw [hzero, zero_apply, zero_apply] at h; linarith

omit [T2Space M] in
/-- An almost `$*$-Ricci` soliton with constant function `fun _ ↦ λ` is equivalent to a
`$*$-Ricci` soliton with constant `λ`. -/
theorem isAlmostStarRicciSolitonWith_const_iff
    {Sstar : (x : M) → TangentSpace I x → TangentSpace I x → ℝ}
    {V : Π x : M, TangentSpace I x} {lam : ℝ} :
    IsAlmostStarRicciSolitonWith I Sstar V (fun _ ↦ lam) ↔
      IsStarRicciSolitonWith I Sstar V lam := by
  simp [contMDiff_const]

omit [T2Space M] in
/-- A `$*$-conformal Ricci soliton` with constant pressure `p = -2 / n` reduces to a `$*$-Ricci`
soliton. -/
theorem isStarConformalRicciSolitonWith_neg_two_div_finrank_iff
    {Sstar : (x : M) → TangentSpace I x → TangentSpace I x → ℝ}
    {V : Π x : M, TangentSpace I x} {lam : ℝ} :
    IsStarConformalRicciSolitonWith I Sstar V lam (fun _ ↦ -(2 / (Module.finrank ℝ E : ℝ))) ↔
      IsStarRicciSolitonWith I Sstar V lam := by
  simp [neg_add_cancel, sub_zero]

/-- An `η`-Ricci soliton with `μ = 0` is a plus-convention Ricci soliton. -/
theorem isEtaRicciSoliton_zero_iff {η : (x : M) → TangentSpace I x → ℝ}
    {V : Π x : M, TangentSpace I x} {lam : ℝ} :
    IsEtaRicciSoliton I η V lam 0 ↔ IsRicciSolitonPlus I V lam := by
  simp

/-- If `V` is Killing and `(V, λ, μ)` is an `η`-Ricci soliton, then the manifold is `η`-Einstein
with constant coefficients `(-λ, -μ)`. -/
theorem IsEtaRicciSoliton.isEtaEinstein_of_isKillingField {η : (x : M) → TangentSpace I x → ℝ}
    {V : Π x : M, TangentSpace I x} {lam mu : ℝ}
    (hsol : IsEtaRicciSoliton I η V lam mu) (hK : IsKillingField I V) :
    IsEtaEinstein I η (fun _ ↦ -lam) (fun _ ↦ -mu) := by
  intro x u v
  have hzero := (isKillingField_iff_lieDerivMetric_eq_zero.1 hK).2 x
  have h := hsol.soliton_eq x u v
  rw [hzero, zero_apply, zero_apply] at h; linarith

section GeometricFlows

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [T2Space N] [IsManifold I ∞ N]

/-- **Hamilton's Ricci flow** on a time set `s : Set ℝ`: a one-parameter family
`g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I)` solving `∂_t g(t) = -2 Ric_{g(t)}`
pointwise on `s`. -/
def IsRicciFlowFamily
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ∀ (x : N) (u v : TangentSpace I x),
    HasDerivAt (fun τ ↦ (g τ).inner x u v)
      (-2 * (let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩;
        (CovariantDerivative.leviCivitaConnection I N).ricciTensor x u v)) t

/-- Definitional characterization of `IsRicciFlowFamily`. -/
@[simp, grind =]
theorem isRicciFlowFamily_iff
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x)} {s : Set ℝ} :
    IsRicciFlowFamily g s ↔
      ∀ t ∈ s, ∀ (x : N) (u v : TangentSpace I x),
        HasDerivAt (fun τ ↦ (g τ).inner x u v)
          (-2 * (let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) :=
              ⟨(g t).toRiemannianMetric⟩;
            (CovariantDerivative.leviCivitaConnection I N).ricciTensor x u v)) t :=
  Iff.rfl

/-- **Fischer's conformal Ricci flow** on a time set `s : Set ℝ`: a one-parameter family
`g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I)` and scalar pressure field
`p : ℝ → N → ℝ` solving `∂_t g(t) + 2 (Ric_{g(t)} + g(t) / n) = -p(t) g(t)` and
`Scal(g(t)) = -1` on `s`. -/
structure IsConformalRicciFlowFamily
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (p : ℝ → N → ℝ) (s : Set ℝ) : Prop where
  /-- Evolution equation `∂_t g(t) = -2 (Ric_{g(t)} + g(t) / n) - p(t) g(t)`. -/
  hasDerivAt_inner : ∀ t ∈ s, ∀ (x : N) (u v : TangentSpace I x),
    HasDerivAt (fun τ ↦ (g τ).inner x u v)
      (-2 * ((let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) :=
          ⟨(g t).toRiemannianMetric⟩;
        (CovariantDerivative.leviCivitaConnection I N).ricciTensor x u v) +
        (g t).inner x u v / (Module.finrank ℝ E : ℝ)) - p t x * (g t).inner x u v) t
  /-- Scalar curvature constraint `Scal(g(t))(x) = -1` for all `t ∈ s` and `x ∈ N`. -/
  scalarCurvature_eq : ∀ t ∈ s, ∀ x : N, (g t).scalarCurvature x = -1

/-- Unpacked characterization of `IsConformalRicciFlowFamily`. -/
@[simp, grind =]
theorem isConformalRicciFlowFamily_iff
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x)}
    {p : ℝ → N → ℝ} {s : Set ℝ} :
    IsConformalRicciFlowFamily g p s ↔
      (∀ t ∈ s, ∀ (x : N) (u v : TangentSpace I x),
        HasDerivAt (fun τ ↦ (g τ).inner x u v)
          (-2 * ((let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) :=
              ⟨(g t).toRiemannianMetric⟩;
            (CovariantDerivative.leviCivitaConnection I N).ricciTensor x u v) +
            (g t).inner x u v / (Module.finrank ℝ E : ℝ)) - p t x * (g t).inner x u v) t) ∧
      (∀ t ∈ s, ∀ x : N, (g t).scalarCurvature x = -1) :=
  ⟨fun h ↦ ⟨h.hasDerivAt_inner, h.scalarCurvature_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- **Stationary Ricci-flow witness**: a constant family `t ↦ g₀` solves `IsRicciFlowFamily` on
`Set.univ` iff `g₀` is Ricci-flat. -/
theorem isRicciFlowFamily_const_iff
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x)) :
    IsRicciFlowFamily (fun _ ↦ g₀) Set.univ ↔
      ∀ (x : N) (u v : TangentSpace I x),
        (let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩;
          (CovariantDerivative.leviCivitaConnection I N).ricciTensor x u v) = 0 := by
  rw [isRicciFlowFamily_iff]
  refine ⟨fun h x u v ↦ ?_, fun h t _ x u v ↦ ?_⟩
  · have h0 := (hasDerivAt_const (0 : ℝ) (g₀.inner x u v)).unique (h 0 (Set.mem_univ 0) x u v)
    linarith
  · rw [h x u v, mul_zero]; exact hasDerivAt_const t (g₀.inner x u v)

/-- **Stationary conformal Ricci-flow witness**: if `g₀` is Einstein with `Ric_{g₀} = (-1 / n) g₀`
and `Scal(g₀) = -1`, then the constant family `t ↦ g₀` with zero pressure `p = 0` solves
`IsConformalRicciFlowFamily` on `Set.univ`. -/
theorem isConformalRicciFlowFamily_const_zero_of_einstein
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x))
    (hRic : ∀ (x : N) (u v : TangentSpace I x),
      (let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩;
        (CovariantDerivative.leviCivitaConnection I N).ricciTensor x u v) =
        -(g₀.inner x u v / (Module.finrank ℝ E : ℝ)))
    (hScal : ∀ x : N, g₀.scalarCurvature x = -1) :
    IsConformalRicciFlowFamily (fun _ ↦ g₀) (fun _ _ ↦ 0) Set.univ where
  hasDerivAt_inner t _ x u v := by
    have hval : -2 * ((let _ : RiemannianBundle (fun y : N ↦ TangentSpace I y) :=
          ⟨g₀.toRiemannianMetric⟩;
        (CovariantDerivative.leviCivitaConnection I N).ricciTensor x u v) +
        g₀.inner x u v / (Module.finrank ℝ E : ℝ)) - 0 * g₀.inner x u v = 0 := by
      rw [hRic x u v]; ring
    rw [hval]; exact hasDerivAt_const t (g₀.inner x u v)
  scalarCurvature_eq _ _ x := hScal x

end GeometricFlows

end SolitonsAndFlows

/-! ### 4. Smooth-manifold witnesses on Euclidean space -/

section EuclideanWitnesses

/-- Flat-space evaluation of `lieDerivMetric` on a finite-dimensional real inner-product space `F`.
-/
private theorem lieDerivMetric_model_space
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {V : Π y : F, TangentSpace 𝓘(ℝ, F) y} {x : F} (hV : DifferentiableAt ℝ V x)
    (u v : TangentSpace 𝓘(ℝ, F) x) :
    lieDerivMetric 𝓘(ℝ, F) V x u v =
      inner ℝ (fderiv ℝ V x (tangentSpaceCastModel 𝓘(ℝ, F) x u))
          (tangentSpaceCastModel 𝓘(ℝ, F) x v) +
        inner ℝ (tangentSpaceCastModel 𝓘(ℝ, F) x u)
          (fderiv ℝ V x (tangentSpaceCastModel 𝓘(ℝ, F) x v)) := by
  rw [lieDerivMetric_apply, inner_tangentSpace_vectorSpace, inner_tangentSpace_vectorSpace]
  have hu := leviCivitaConnection_eq_fderiv_model_space (V := V) hV
    (tangentSpaceCastModel 𝓘(ℝ, F) x u)
  have hv := leviCivitaConnection_eq_fderiv_model_space (V := V) hV
    (tangentSpaceCastModel 𝓘(ℝ, F) x v)
  simp only [ContinuousLinearEquiv.symm_apply_apply] at hu hv
  change inner ℝ (tangentSpaceCastModel 𝓘(ℝ, F) x _) (tangentSpaceCastModel 𝓘(ℝ, F) x v) +
      inner ℝ (tangentSpaceCastModel 𝓘(ℝ, F) x u) (tangentSpaceCastModel 𝓘(ℝ, F) x _) = _
  rw [hu, hv]

/-- **Euclidean radial Ricci soliton**: on `EuclideanSpace ℝ (Fin d)`, the radial vector field
`V(x) = λ • x` satisfies `IsRicciSoliton` with constant `λ`. -/
theorem isRicciSoliton_euclideanRadial (d : ℕ) (lam : ℝ) :
    IsRicciSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x).symm (lam • x)) lam where
  contMDiff := by
    rw [contMDiff_vectorSpace_iff_contDiff]
    change ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin d) ↦
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x)
        ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x).symm (lam • x))
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    exact (contDiff_const (c := lam)).smul contDiff_id
  soliton_eq x u v := by
    let F := EuclideanSpace ℝ (Fin d)
    let V : Π y : F, TangentSpace 𝓘(ℝ, F) y :=
      fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, F) y).symm (lam • y)
    have hhas : HasFDerivAt (V : F → F) (lam • ContinuousLinearMap.id ℝ F) x :=
      (hasFDerivAt_id x).const_smul lam
    change (1 / 2 : ℝ) * lieDerivMetric 𝓘(ℝ, F) V x u v +
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, F) F).ricciTensor x u v =
      lam * inner ℝ u v
    rw [lieDerivMetric_model_space hhas.differentiableAt u v, hhas.fderiv,
      ricciTensor_leviCivitaConnection_model_space x, LinearMap.zero_apply, LinearMap.zero_apply,
      add_zero]
    simp only [smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_left, real_inner_smul_right]
    have hin : inner ℝ (tangentSpaceCastModel 𝓘(ℝ, F) x u) (tangentSpaceCastModel 𝓘(ℝ, F) x v) =
        inner ℝ u v := by rw [inner_tangentSpace_vectorSpace]; rfl
    rw [hin]; ring

/-- **Euclidean radial Ricci soliton (plus convention)**: on `EuclideanSpace ℝ (Fin d)`, the
radial vector field `V(x) = λ • x` satisfies `IsRicciSolitonPlus` with constant `-λ`. -/
theorem isRicciSolitonPlus_euclideanRadial (d : ℕ) (lam : ℝ) :
    IsRicciSolitonPlus 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x).symm (lam • x)) (-lam) := by
  rw [isRicciSolitonPlus_iff_isRicciSoliton_neg, neg_neg]
  exact isRicciSoliton_euclideanRadial d lam

/-- **Stationary Euclidean Ricci flow witness**: the constant Euclidean metric on
`EuclideanSpace ℝ (Fin d)` is a stationary solution to `IsRicciFlowFamily` on `Set.univ`. -/
theorem isRicciFlowFamily_const_euclideanSpace (d : ℕ) :
    IsRicciFlowFamily (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
      (fun _ ↦ ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
        (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) (n := ∞) (F := EuclideanSpace ℝ (Fin d))
        (V := fun x : EuclideanSpace ℝ (Fin d) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x))
      Set.univ := by
  rw [isRicciFlowFamily_const_iff]
  intro x u v
  let F := EuclideanSpace ℝ (Fin d)
  let g₀ : ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (fun y : F ↦ TangentSpace 𝓘(ℝ, F) y) :=
    ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
  have hg₀ : (RiemannianBundle.g (E := fun y : F ↦ TangentSpace 𝓘(ℝ, F) y)) =
      g₀.toRiemannianMetric := by
    cases h : (RiemannianBundle.g (E := fun y : F ↦ TangentSpace 𝓘(ℝ, F) y)) with
    | mk i s p c b =>
      cases h2 : g₀.toRiemannianMetric with
      | mk i2 s2 p2 c2 b2 =>
        congr 1; funext y; ext w₁ w₂
        have heq := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner
          (IB := 𝓘(ℝ, F)) (n := ∞) (F := F) (V := fun z : F ↦ TangentSpace 𝓘(ℝ, F) z) y w₁ w₂
        change (g₀.toRiemannianMetric).inner y w₁ w₂ =
          (RiemannianBundle.g (E := fun z : F ↦ TangentSpace 𝓘(ℝ, F) z)).inner y w₁ w₂ at heq
        rw [h, h2] at heq; exact heq.symm
  have hcurv (w : TangentSpace 𝓘(ℝ, F) x) :
      (let _ : RiemannianBundle (fun y : F ↦ TangentSpace 𝓘(ℝ, F) y) := ⟨g₀.toRiemannianMetric⟩;
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, F) F).curvatureTensor x w u v) = 0 := by
    have htr :=
      ContMDiffRiemannianMetric.curvatureTensor_leviCivitaConnection_eq_of_riemannianBundle_eq
        (I := 𝓘(ℝ, F)) (M := F) hg₀ x
    rw [congr($(htr) w u v)]; simp [curvatureTensor_leviCivitaConnection_model_space]
  let _ : RiemannianBundle (fun y : F ↦ TangentSpace 𝓘(ℝ, F) y) := ⟨g₀.toRiemannianMetric⟩
  rw [CovariantDerivative.ricciTensor_apply]
  have hzero :
      (((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, F) F).curvatureTensor x).flip u).flip v =
        0 := by ext w; exact hcurv w
  rw [hzero, map_zero]

/-- **Anisotropic linear non-soliton witness**: on `EuclideanSpace ℝ (Fin 3)`, the anisotropic
linear vector field `V(x) = (x 0) • e₀` fails to be a Ricci soliton for every `λ : ℝ`. -/
theorem not_isRicciSoliton_euclideanAnisotropic (lam : ℝ) :
    ¬ IsRicciSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x).symm
          (x 0 • EuclideanSpace.single 0 1)) lam := by
  intro hsol
  let F := EuclideanSpace ℝ (Fin 3)
  let e₀ : F := EuclideanSpace.single 0 1
  let e₁ : F := EuclideanSpace.single 1 1
  let A : F →L[ℝ] F := (EuclideanSpace.proj (0 : Fin 3)).smulRight e₀
  let V : Π y : F, TangentSpace 𝓘(ℝ, F) y :=
    fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, F) y).symm (y 0 • e₀)
  have hhas : HasFDerivAt (V : F → F) A (0 : F) := A.hasFDerivAt
  have heval (w : F) : inner ℝ (A w) w = lam * inner ℝ w w := by
    let wT : TangentSpace 𝓘(ℝ, F) (0 : F) := (tangentSpaceCastModel 𝓘(ℝ, F) (0 : F)).symm w
    have h := hsol.soliton_eq (0 : F) wT wT
    change (1 / 2 : ℝ) * lieDerivMetric 𝓘(ℝ, F) V (0 : F) wT wT +
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, F) F).ricciTensor (0 : F) wT wT =
      lam * inner ℝ wT wT at h
    rw [lieDerivMetric_model_space hhas.differentiableAt, hhas.fderiv,
      ricciTensor_leviCivitaConnection_model_space (0 : F),
      LinearMap.zero_apply, LinearMap.zero_apply, add_zero] at h
    have hin : inner ℝ wT wT = inner ℝ w w := by
      rw [inner_tangentSpace_vectorSpace]
      change inner ℝ (tangentSpaceCastModel 𝓘(ℝ, F) (0 : F) wT)
        (tangentSpaceCastModel 𝓘(ℝ, F) (0 : F) wT) = _
      simp only [wT, ContinuousLinearEquiv.apply_symm_apply]
    rw [hin] at h
    simp only [wT, ContinuousLinearEquiv.apply_symm_apply] at h
    have hcomm := real_inner_comm (A w) w
    linarith
  have h0 := heval e₀
  have h1 := heval e₁
  have hAe0 : A e₀ = e₀ := by change e₀ 0 • e₀ = e₀; rw [show e₀ 0 = 1 by simp [e₀], one_smul]
  have hAe1 : A e₁ = 0 := by change e₁ 0 • e₀ = 0; rw [show e₁ 0 = 0 by simp [e₁], zero_smul]
  have he0_inner : inner ℝ e₀ e₀ = (1 : ℝ) := by rw [EuclideanSpace.inner_single_left]; simp [e₀]
  have he1_inner : inner ℝ e₁ e₁ = (1 : ℝ) := by rw [EuclideanSpace.inner_single_left]; simp [e₁]
  rw [hAe0, he0_inner, mul_one] at h0
  rw [hAe1, inner_zero_left, he1_inner, mul_one] at h1
  linarith

/-- Non-tautology witness on `EuclideanSpace ℝ (Fin 3)`: there exists a smooth vector field that is
not a Ricci soliton for any `λ : ℝ`. -/
theorem exists_contMDiff_not_isRicciSoliton_euclideanSpace :
    ∃ V : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x,
      CMDiff ∞ (T% V) ∧ ∀ lam : ℝ, ¬ IsRicciSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) V lam := by
  refine ⟨fun x ↦ (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x).symm
      (x 0 • EuclideanSpace.single 0 1), ?_, not_isRicciSoliton_euclideanAnisotropic⟩
  rw [contMDiff_vectorSpace_iff_contDiff]
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.proj (0 : Fin 3)).smulRight (EuclideanSpace.single 0 1)
  change ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) ↦
    (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x)
      ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x).symm (A x))
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  exact A.contDiff

end EuclideanWitnesses

end TauCeti.Manifold

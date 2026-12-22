/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Topology.Covering.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import PaperLib.Geometry.Riemannian.ComparisonFunction
import PaperLib.Geometry.Riemannian.HessianComparison
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Covering.Criterion
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Comparison
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Homotopy.Covering

/-!
# The Cartan–Hadamard Theorem and Global Squared-Distance Geometry

This module deduces from `TauCeti.Manifold.isCoveringMap_of_norm_le_norm_mfderiv` and
`TauCeti.Manifold.norm_le_norm_mfderiv_riemannianExp_of_sectionalCurvature_nonpos` that the
exponential map of a complete Riemannian manifold of nonpositive sectional curvature is a covering
map, and establishes the **Cartan–Hadamard theorem** together with global smoothness, eikonal
gradient, and Hessian comparison estimates for the squared distance function on Hadamard manifolds.

## Main declarations
* `RiemannianGeometry.isCoveringMap_riemannianExp_of_sectionalCurvature_nonpos`:
  on a complete Riemannian manifold of nonpositive sectional curvature, the exponential map at
  every basepoint is a covering map.
* `RiemannianGeometry.bijective_riemannianExp_of_sectionalCurvature_nonpos`,
  `RiemannianGeometry.isNormalDomain_univ_of_sectionalCurvature_nonpos`,
  `RiemannianGeometry.isNormalDomain_ball_of_sectionalCurvature_nonpos`,
  `RiemannianGeometry.cartanHadamardDiffeomorph`:
  the **Cartan–Hadamard theorem** on complete simply connected nonpositively curved Riemannian
  manifolds.
* `RiemannianGeometry.dist_eq_norm_cartanHadamardDiffeomorph_symm`,
  `RiemannianGeometry.contMDiff_dist_sq_of_sectionalCurvature_nonpos`,
  `RiemannianGeometry.norm_mgradient_dist_sq_of_sectionalCurvature_nonpos`,
  `RiemannianGeometry.hessian_dist_sq_self_of_sectionalCurvature_nonpos`,
  `RiemannianGeometry.hessian_dist_sq_ge_two_mul_norm_sq`:
  global smoothness, exact gradient norm `2 * dist p x`, center Hessian `2 * ‖v‖ ^ 2`, and global
  Hessian lower bound `2 * ‖v‖ ^ 2 ≤ Hess (dist p · ^ 2) x v v` on Hadamard manifolds.
* `RiemannianGeometry.sectionalCurvature_nonpos_euclideanSpace`,
  `RiemannianGeometry.cartanHadamardDiffeomorph_euclideanSpace_apply`,
  `RiemannianGeometry.hessian_dist_sq_euclideanSpace_eq`:
  concrete flat-space witness on `EuclideanSpace ℝ (Fin 2)` attaining equality in the global
  squared-distance Hessian bound.

## References
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Theorem 12.6 and Theorem 12.8.
* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser (1992), Chapter 7, Lemma 3.3 and
  Theorem 3.1.
* Dan Cristofaro-Gardiner, *The symplectic Hadamard question*, arXiv:2607.12940 (2026) (source
  licensed under CC BY 4.0).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Manifold Metric Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace RiemannianGeometry

/-! ### 1. Covering property of the exponential map in nonpositive curvature -/

section NonpositiveCurvatureCovering

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- Helper: on a complete Riemannian manifold with nonpositive sectional curvature, `exp_p` is
everywhere a local diffeomorphism. -/
private theorem isLocalDiffeomorph_riemannianExp_of_sectionalCurvature_nonpos
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    IsLocalDiffeomorph 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) := by
  have hexp_dom : expDomain I M p = univ := expDomain_eq_univ_of_completeSpace (I := I) p
  have hexp_smooth : ContMDiffOn 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) univ :=
    hexp_dom ▸ contMDiffOn_riemannianExp p
  intro v
  have hnorm : ∀ w : TangentSpace I p,
      ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ :=
    norm_le_norm_mfderiv_riemannianExp_of_sectionalCurvature_nonpos
      (hexp_dom.symm ▸ mem_univ v) (fun _ _ u z hli ↦ hK _ u z hli)
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have h0 := hnorm w
    rw [hw, norm_zero] at h0
    exact norm_le_zero_iff.mp h0
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, TangentSpace I p) v) =
      Module.finrank ℝ (TangentSpace I (riemannianExp I M p v)) := rfl
  have hsurj : Function.Surjective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  let e : TangentSpace 𝓘(ℝ, TangentSpace I p) v ≃L[ℝ]
      TangentSpace I (riemannianExp I M p v) :=
    (LinearEquiv.ofBijective
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v).toLinearMap
      ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  exact (isLocalDiffeomorphAt_iff_exists_mfderiv_eq hexp_smooth isOpen_univ (mem_univ v)
    BoundarylessManifold.isInteriorPoint (by simp)).mpr ⟨e, by ext; rfl⟩

/-- **The exponential map in nonpositive sectional curvature is a covering map.** On a complete
boundaryless finite-dimensional smooth Riemannian manifold `M` with everywhere nonpositive
sectional curvature, `exp_p : T_p M → M` is a covering map for every `p ∈ M`. -/
theorem isCoveringMap_riemannianExp_of_sectionalCurvature_nonpos
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    IsCoveringMap (riemannianExp I M p) :=
  isCoveringMap_of_norm_le_norm_mfderiv
    (isLocalDiffeomorph_riemannianExp_of_sectionalCurvature_nonpos hK p) fun v w ↦
    norm_le_norm_mfderiv_riemannianExp_of_sectionalCurvature_nonpos
      ((expDomain_eq_univ_of_completeSpace (I := I) p).symm ▸ mem_univ v)
      (fun _ _ u z hli ↦ hK _ u z hli) w

end NonpositiveCurvatureCovering

/-! ### 2. Cartan–Hadamard theorem and global squared-distance properties -/

section CartanHadamard

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [SimplyConnectedSpace M]

/-- **Cartan–Hadamard theorem (bijectivity).** On a complete simply connected Riemannian manifold
of nonpositive sectional curvature, the exponential map `exp_p : T_p M → M` is bijective at every
basepoint `p`. -/
theorem bijective_riemannianExp_of_sectionalCurvature_nonpos
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    Function.Bijective (riemannianExp I M p) := by
  have hcov := isCoveringMap_riemannianExp_of_sectionalCurvature_nonpos hK p
  exact ⟨hcov.injective, hcov.surjective⟩

/-- On a complete simply connected Riemannian manifold of nonpositive sectional curvature, the
entire tangent space `Set.univ` is a normal domain at every point `p`. -/
theorem isNormalDomain_univ_of_sectionalCurvature_nonpos
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    IsNormalDomain I M p Set.univ where
  isOpen := isOpen_univ
  zero_mem := mem_univ 0
  starConvex := starConvex_univ 0
  subset_expDomain := (expDomain_eq_univ_of_completeSpace (I := I) p).symm.subset
  injOn := (bijective_riemannianExp_of_sectionalCurvature_nonpos hK p).1.injOn
  isLocalDiffeomorphOn v :=
    isLocalDiffeomorph_riemannianExp_of_sectionalCurvature_nonpos hK p v.val

/-- On a complete simply connected Riemannian manifold of nonpositive sectional curvature, every
tangent ball `Metric.ball 0 r` of positive radius `r > 0` is a normal domain at `p`. -/
theorem isNormalDomain_ball_of_sectionalCurvature_nonpos
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) {r : ℝ} (hr : 0 < r) :
    IsNormalDomain I M p (Metric.ball 0 r) :=
  (isNormalDomain_univ_of_sectionalCurvature_nonpos hK p).ball (subset_univ _) hr

/-- **Cartan–Hadamard diffeomorphism.** On a complete simply connected Riemannian manifold of
nonpositive sectional curvature, the exponential map at `p` upgrades to a global `C^∞`
diffeomorphism `T_p M ≃ₘ M`. -/
def cartanHadamardDiffeomorph
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    TangentSpace I p ≃ₘ⟮𝓘(ℝ, TangentSpace I p), I⟯ M :=
  (isLocalDiffeomorph_riemannianExp_of_sectionalCurvature_nonpos hK p).diffeomorphOfBijective
    (bijective_riemannianExp_of_sectionalCurvature_nonpos hK p)

/-- The forward map of `cartanHadamardDiffeomorph` is the exponential map `riemannianExp I M p`. -/
@[simp]
theorem cartanHadamardDiffeomorph_apply
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) (v : TangentSpace I p) :
    cartanHadamardDiffeomorph hK p v = riemannianExp I M p v :=
  congrFun (IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _) v

/-- Applying `riemannianExp I M p` to the inverse Cartan–Hadamard diffeomorphism recovers `x`. -/
@[simp]
theorem riemannianExp_cartanHadamardDiffeomorph_symm
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p x : M) :
    riemannianExp I M p ((cartanHadamardDiffeomorph hK p).symm x) = x := by
  rw [← cartanHadamardDiffeomorph_apply hK p]
  exact (cartanHadamardDiffeomorph hK p).apply_symm_apply x

/-- Applying the inverse Cartan–Hadamard diffeomorphism to `riemannianExp I M p v` recovers `v`. -/
@[simp]
theorem cartanHadamardDiffeomorph_symm_riemannianExp
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) (v : TangentSpace I p) :
    (cartanHadamardDiffeomorph hK p).symm (riemannianExp I M p v) = v := by
  rw [← cartanHadamardDiffeomorph_apply hK p]
  exact (cartanHadamardDiffeomorph hK p).symm_apply_apply v

/-- The Cartan–Hadamard diffeomorphism at `p` maps the origin of `T_p M` to `p`. -/
theorem cartanHadamardDiffeomorph_zero
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    cartanHadamardDiffeomorph hK p 0 = p := by
  simp

/-- The inverse Cartan–Hadamard diffeomorphism at `p` maps `p` to the origin of `T_p M`. -/
@[simp]
theorem cartanHadamardDiffeomorph_symm_self
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    (cartanHadamardDiffeomorph hK p).symm p = 0 := by
  simpa only [riemannianExp_zero] using
    cartanHadamardDiffeomorph_symm_riemannianExp hK p 0

/-- **Global radial distance identity on Hadamard manifolds.** For every `x ∈ M`, `dist p x`
equals the Riemannian norm of `(cartanHadamardDiffeomorph hK p).symm x`. -/
theorem dist_eq_norm_cartanHadamardDiffeomorph_symm
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p x : M) :
    dist p x = ‖(cartanHadamardDiffeomorph hK p).symm x‖ := by
  set v : TangentSpace I p := (cartanHadamardDiffeomorph hK p).symm x
  have hU := isNormalDomain_univ_of_sectionalCurvature_nonpos hK p
  have hv : v ∈ Metric.ball (0 : TangentSpace I p) (‖v‖ + 1) := by
    rw [mem_ball_zero_iff]; linarith
  have hdist := hU.dist_riemannianExp_eq_of_mem_ball (subset_univ _) hv
  simpa only [v, riemannianExp_cartanHadamardDiffeomorph_symm] using hdist

/-- **Global smoothness of squared distance on Hadamard manifolds.** On a complete simply connected
Riemannian manifold of nonpositive sectional curvature, `x ↦ dist p x ^ 2` is `C^∞` everywhere,
including at `p`. -/
theorem contMDiff_dist_sq_of_sectionalCurvature_nonpos
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ dist p x ^ 2) := by
  have heq : (fun x ↦ dist p x ^ 2) =
      (fun v : TangentSpace I p ↦ ‖v‖ ^ 2) ∘ (cartanHadamardDiffeomorph hK p).symm := by
    funext x
    simp only [Function.comp_apply, dist_eq_norm_cartanHadamardDiffeomorph_symm hK p x]
  rw [heq]
  exact (contDiff_norm_sq ℝ).contMDiff.comp (cartanHadamardDiffeomorph hK p).symm.contMDiff

omit [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M] [SimplyConnectedSpace M] in
/-- Helper: local equality of the Riemannian Hessian for two functions agreeing near `q`, when
the first is `C²` at `q`. -/
private theorem hessian_eq_of_eventuallyEq {f g : M → ℝ} {q : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f q)
    (hfg : f =ᶠ[𝓝 q] g) (v w : TangentSpace I q) :
    hessian I f q v w = hessian I g q v w := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hGf : MDiffAt (T% (mgradient I f)) q :=
    (contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hf)).mdifferentiableAt
      one_ne_zero
  rw [← I.hessianForm_apply, ← I.hessianForm_apply,
    I.hessianForm_congr_of_eventuallyEq hGf hfg]

/-- **Gradient norm of squared distance on Hadamard manifolds.** At every point `x ∈ M`,
`‖∇ (dist p · ^ 2)(x)‖ = 2 * dist p x`. -/
theorem norm_mgradient_dist_sq_of_sectionalCurvature_nonpos
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p x : M) :
    ‖mgradient I (fun y ↦ dist p y ^ 2) x‖ = 2 * dist p x := by
  let r : ℝ := dist p x + 1
  have hr : 0 < r := by positivity
  have hx : x ∈ Metric.ball p r := by rw [Metric.mem_ball, dist_comm]; linarith
  have hU := isNormalDomain_ball_of_sectionalCurvature_nonpos hK p hr
  have hr_dom : InRadialComparisonDomain 0 r := InRadialComparisonDomain.of_nonpos le_rfl hr
  have hev : (fun y ↦ dist p y ^ 2) =ᶠ[𝓝 x] radialPotentialOnNormalBall I M 0 p r := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    rw [radialPotentialOnNormalBall_eq_radialDistancePotential hU hy,
      radialDistancePotential_zero_left]
  have hgrad_eq : mgradient I (fun y ↦ dist p y ^ 2) x =
      mgradient I (radialPotentialOnNormalBall I M 0 p r) x := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_mgradient, inner_mgradient, hev.mvfderiv_eq]
  rw [hgrad_eq, norm_mgradient_radialPotentialOnNormalBall hU hr_dom hx,
    radialDistancePotentialDeriv_zero_left]

/-- **Center Hessian of squared distance on Hadamard manifolds.** At the basepoint `p`,
`Hess (dist p · ^ 2) p v v = 2 * ‖v‖ ^ 2` for every `v ∈ T_p M`. -/
theorem hessian_dist_sq_self_of_sectionalCurvature_nonpos
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) (v : TangentSpace I p) :
    hessian I (fun x ↦ dist p x ^ 2) p v v = 2 * ‖v‖ ^ 2 := by
  have hU := isNormalDomain_ball_of_sectionalCurvature_nonpos hK p zero_lt_one
  have hp : p ∈ Metric.ball p 1 := Metric.mem_ball_self zero_lt_one
  have hev : (fun x ↦ dist p x ^ 2) =ᶠ[𝓝 p] radialPotentialOnNormalBall I M 0 p 1 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hp] with y hy
    rw [radialPotentialOnNormalBall_eq_radialDistancePotential hU hy,
      radialDistancePotential_zero_left]
  have hf_c2 : ContMDiffAt I 𝓘(ℝ) 2 (fun x ↦ dist p x ^ 2) p :=
    ((contMDiff_dist_sq_of_sectionalCurvature_nonpos hK p).contMDiffAt).of_le (by simp)
  rw [hessian_eq_of_eventuallyEq hf_c2 hev v v,
    hessian_radialPotentialOnNormalBall_self hU v, radialDistancePotentialSecondDeriv_zero_left]

/-- **Global Hessian lower bound for squared distance on Hadamard manifolds.** On a complete simply
connected Riemannian manifold of nonpositive sectional curvature,
`2 * ‖v‖ ^ 2 ≤ Hess (dist p · ^ 2) x v v` for all `p, x ∈ M` and all `v ∈ T_x M`. -/
theorem hessian_dist_sq_ge_two_mul_norm_sq
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p x : M) (v : TangentSpace I x) :
    2 * ‖v‖ ^ 2 ≤ hessian I (fun y ↦ dist p y ^ 2) x v v := by
  let r : ℝ := dist p x + 1
  have hr : 0 < r := by positivity
  have hx : x ∈ Metric.ball p r := by rw [Metric.mem_ball, dist_comm]; linarith
  have hU := isNormalDomain_ball_of_sectionalCurvature_nonpos hK p hr
  have hr_dom : InRadialComparisonDomain 0 r := InRadialComparisonDomain.of_nonpos le_rfl hr
  have hev : (fun y ↦ dist p y ^ 2) =ᶠ[𝓝 x] radialPotentialOnNormalBall I M 0 p r := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    rw [radialPotentialOnNormalBall_eq_radialDistancePotential hU hy,
      radialDistancePotential_zero_left]
  have hf_c2 : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ dist p y ^ 2) x :=
    ((contMDiff_dist_sq_of_sectionalCurvature_nonpos hK p).contMDiffAt).of_le (by simp)
  rw [hessian_eq_of_eventuallyEq hf_c2 hev v v]
  simpa only [radialDistancePotentialSecondDeriv_zero_left] using
    hessian_radialPotentialOnNormalBall_ge hU hr_dom
      (fun _ _ _ _ w hli ↦ hK _ w _ hli) hx v

end CartanHadamard

/-! ### 3. Concrete flat witness on `EuclideanSpace ℝ (Fin 2)` -/

section FlatWitness

/-- `EuclideanSpace ℝ (Fin 2)` has identically vanishing (hence nonpositive) sectional curvature. -/
theorem sectionalCurvature_nonpos_euclideanSpace
    (x : EuclideanSpace ℝ (Fin 2))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) x u v ≤ 0 := by
  rw [CovariantDerivative.sectionalCurvature_apply,
    curvatureTensor_leviCivitaConnection_model_space x]
  simp

/-- **Concrete witness on `EuclideanSpace ℝ (Fin 2)`.** The Cartan–Hadamard diffeomorphism at `0`
agrees with the canonical identification `T_0 ℝ² ≃ ℝ²`. -/
theorem cartanHadamardDiffeomorph_euclideanSpace_apply
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (0 : EuclideanSpace ℝ (Fin 2))) :
    cartanHadamardDiffeomorph (fun x u w _ ↦ sectionalCurvature_nonpos_euclideanSpace x u w)
      (0 : EuclideanSpace ℝ (Fin 2)) v = NormedSpace.fromTangentSpace 0 v := by
  rw [cartanHadamardDiffeomorph_apply, riemannianExp_model_space, zero_add]

/-- **Sharpness witness on `EuclideanSpace ℝ (Fin 2)`.** The global Hessian lower bound
`hessian_dist_sq_ge_two_mul_norm_sq` attains exact equality `2 * ‖v‖ ^ 2` everywhere on flat
`ℝ²`. -/
theorem hessian_dist_sq_euclideanSpace_eq (x : EuclideanSpace ℝ (Fin 2))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    hessian 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ dist (0 : EuclideanSpace ℝ (Fin 2)) y ^ 2) x v v =
      2 * ‖v‖ ^ 2 := by
  let r : ℝ := dist (0 : EuclideanSpace ℝ (Fin 2)) x + 1
  have hr : 0 < r := by positivity
  have hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
    rw [Metric.mem_ball, dist_comm]; linarith
  have hU := isNormalDomain_ball_model_space (F := EuclideanSpace ℝ (Fin 2)) 0 hr
  have hev : (fun y : EuclideanSpace ℝ (Fin 2) ↦ dist (0 : EuclideanSpace ℝ (Fin 2)) y ^ 2) =ᶠ[𝓝 x]
      radialPotentialOnNormalBall 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        0 0 r := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    rw [radialPotentialOnNormalBall_eq_radialDistancePotential hU hy,
      radialDistancePotential_zero_left]
  have hf_c2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) 2
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ dist (0 : EuclideanSpace ℝ (Fin 2)) y ^ 2) x :=
    ((contMDiff_dist_sq_of_sectionalCurvature_nonpos
      (fun y u w _ ↦ sectionalCurvature_nonpos_euclideanSpace y u w) 0).contMDiffAt).of_le
      (by simp)
  rw [hessian_eq_of_eventuallyEq hf_c2 hev v v,
    hessian_radialPotentialOnNormalBall_euclideanSpace_eq hx v]

end FlatWitness

end RiemannianGeometry

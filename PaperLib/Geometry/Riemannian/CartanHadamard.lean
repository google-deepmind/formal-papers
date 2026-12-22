/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RiemannianCovering
public import PaperLib.Geometry.Metric.Hadamard
public import PaperLib.Geometry.Riemannian.ParallelTransport
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic

import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import TauCeti.Geometry.Manifold.Riemannian.FirstVariation.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Corner
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.VariableBase
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.MetricSegment
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Comparison
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Topology.VectorBundle.Section

/-!
# Cartan–Hadamard Manifolds: Global Exponential Diffeomorphism, CAT(0), and Parallel Transport

This module develops the Riemannian geometry of Hadamard manifolds
(`Manifold.IsHadamardManifold`): complete, connected, simply connected, boundaryless
`C^∞` Riemannian manifolds of nonpositive sectional curvature.

## Main declarations

* `Manifold.IsHadamardManifold`: `Prop` mixin recording nonpositive sectional curvature
  on a complete, connected, simply connected, boundaryless `C^∞` Riemannian manifold.
* `Manifold.hadamardExpDiffeomorph`, `Manifold.isNormalDomain_univ`,
  `Manifold.hadamardLog`, `Manifold.norm_hadamardLog`,
  `Manifold.isGeodesicSegment_riemannianExp_hadamardLog`: the global exponential
  diffeomorphism, global normal domain, Riemannian logarithm, and geodesic segments (with
  `ProperSpace M` supplied by `TauCeti.Manifold.properSpace_of_completeSpace`).
* `Manifold.norm_hadamardLog_sub_le_dist`, `Manifold.hinge_ineq`,
  `Manifold.dist_sq_le_inner_hadamardLog_add`,
  `Manifold.isCATZeroSpace_of_isHadamardManifold`,
  `Manifold.riemannianExp_hadamardLog_eq_catZeroGeodesic`,
  `Manifold.catZeroGeodesic_eq_riemannianExp_hadamardLog`: hinge comparison
  inequalities, CAT(0) structure, and uniqueness of minimizing geodesic segments.
* `Manifold.tangentExpDiffeomorph`, `Manifold.contMDiff_hadamardLogTangent`,
  `Manifold.continuous_hadamardLog_right`,
  `Manifold.continuous_inner_hadamardLog_left`,
  `Manifold.continuous_inner_hadamardLog_right`,
  `Manifold.contMDiff_half_dist_sq`, `Manifold.mgradient_half_dist_sq`:
  joint smoothness of `(x, y) ↦ (x, log_x y)` via `(x, v) ↦ (x, exp_x v)` and the gradient of
  `½ d(·, y)²`.
* `Manifold.hadamardParallelTransport`,
  `Manifold.hadamardParallelTransport_self`,
  `Manifold.hadamardParallelTransport_symm`,
  `Manifold.hadamardParallelTransport_hadamardLog`,
  `Manifold.inner_hadamardParallelTransport_hadamardLog`,
  `Manifold.continuous_hadamardParallelTransport`:
  parallel transport along Hadamard geodesics and its continuity in the endpoint.
* `Manifold.hadamardExpRiemannianIsometryOfFlat`,
  `Manifold.instIsHadamardManifoldInnerProductSpace`,
  `Manifold.isHadamardManifold_upperHalfSpace`,
  `Manifold.upperHalfSpace_fin_one_hadamard_curved_witness`:
  flat Hadamard rigidity and concrete flat (`E`) and strictly negatively curved (`ℍ²`, `K = -1`)
  Hadamard manifold instances and witnesses.

## References

* Shikher Sharma, Simeon Reich, *A Bregman Regularized Proximal Point Method for Solving
  Equilibrium Problems on Hadamard Manifolds*, arXiv:2601.13959 (2026) (source licensed under CC
  BY 4.0).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Metric Set TauCeti TauCeti.Manifold
open Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Manifold

/-! ### 1. Hadamard manifolds -/

section Class

/-- A **Hadamard manifold** is a complete, connected, simply connected, boundaryless `C^∞`
Riemannian manifold of nonpositive sectional curvature (`⟨R(u, v)v, u⟩ ≤ 0` everywhere). -/
class IsHadamardManifold
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
    [CompleteSpace M] : Prop where
  /-- Nonpositive curvature numerator `⟨R(u, v)v, u⟩ ≤ 0` at every point and tangent pair. -/
  nonpos_sectionalCurvature : ∀ (p : M) (u v : TangentSpace I p),
    inner ℝ ((leviCivitaConnection I M).curvatureTensor p u v v) u ≤ 0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M] [CompleteSpace M]

/-- Characterization of `IsHadamardManifold` via nonpositive sectional curvature on linearly
independent tangent pairs. -/
theorem isHadamardManifold_iff_sectionalCurvature_nonpos :
    IsHadamardManifold I M ↔
      ∀ (p : M) (u v : TangentSpace I p), LinearIndependent ℝ ![u, v] →
        (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) p u v ≤ 0 := by
  refine ⟨fun h p ↦ ((leviCivitaConnection I M).forall_sectionalCurvature_le_iff
      (isMetricCompatible_leviCivitaConnection I) p 0).2 (fun u v ↦ by
        simpa only [zero_mul] using h.nonpos_sectionalCurvature p u v),
    fun h ↦ ⟨fun p u v ↦ by
      simpa only [zero_mul] using ((leviCivitaConnection I M).forall_sectionalCurvature_le_iff
        (isMetricCompatible_leviCivitaConnection I) p 0).1 (h p) u v⟩⟩

/-- On a Hadamard manifold, every tangent two-plane has nonpositive sectional curvature. -/
theorem IsHadamardManifold.sectionalCurvature_nonpos [h : IsHadamardManifold I M]
    (p : M) (u v : TangentSpace I p) (huv : LinearIndependent ℝ ![u, v]) :
    (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) p u v ≤ 0 :=
  (isHadamardManifold_iff_sectionalCurvature_nonpos I).1 h p u v huv

end Class

/-! ### 2. Cartan–Hadamard exponential diffeomorphism and logarithm -/

section ExponentialDiffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M] [CompleteSpace M]

omit [ConnectedSpace M] [SimplyConnectedSpace M] in
private lemma contMDiff_riemannianExp_of_complete (p : M) :
    ContMDiff 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) := by
  rw [← contMDiffOn_univ, ← expDomain_eq_univ_of_completeSpace (I := I) p]
  exact contMDiffOn_riemannianExp p

variable [IsHadamardManifold I M]

private lemma norm_le_norm_mfderiv_riemannianExp_of_hadamard (p : M)
    (v w : TangentSpace I p) :
    ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ :=
  norm_le_norm_mfderiv_riemannianExp_of_sectionalCurvature_nonpos
    (expDomain_eq_univ_of_completeSpace (I := I) p ▸ mem_univ v)
    (fun _ _ u z huz ↦ IsHadamardManifold.sectionalCurvature_nonpos I _ u z huz) w

/-- **Cartan–Hadamard global exponential diffeomorphism**: on a Hadamard manifold `M`, for every
base point `p : M`, `exp_p : T_p M → M` is a global `C^∞` diffeomorphism. -/
def hadamardExpDiffeomorph (p : M) :
    TangentSpace I p ≃ₘ^∞⟮𝓘(ℝ, TangentSpace I p), I⟯ M :=
  expandingDiffeomorph
    (contMDiff_riemannianExp_of_complete I p)
    (norm_le_norm_mfderiv_riemannianExp_of_hadamard I p)
    (TauCeti.finrank_tangentSpace (I := I) p)

/-- Evaluating `hadamardExpDiffeomorph` returns the Riemannian exponential map. -/
@[simp]
theorem coe_hadamardExpDiffeomorph (p : M) (v : TangentSpace I p) :
    hadamardExpDiffeomorph I p v = riemannianExp I M p v :=
  coe_expandingDiffeomorph
    (contMDiff_riemannianExp_of_complete I p)
    (norm_le_norm_mfderiv_riemannianExp_of_hadamard I p)
    (TauCeti.finrank_tangentSpace (I := I) p) v

/-- On a Hadamard manifold, the entire tangent space at every point is a normal domain. -/
theorem isNormalDomain_univ (p : M) : IsNormalDomain I M p Set.univ where
  isOpen := isOpen_univ
  zero_mem := mem_univ 0
  starConvex := convex_univ.starConvex (mem_univ 0)
  subset_expDomain := (expDomain_eq_univ_of_completeSpace (I := I) p).symm ▸ subset_univ _
  injOn v _ w _ h := (hadamardExpDiffeomorph I p).injective (by simpa using h)
  isLocalDiffeomorphOn := by
    have hfun : ⇑(hadamardExpDiffeomorph I p) = riemannianExp I M p :=
      funext (coe_hadamardExpDiffeomorph I p)
    rw [← hfun]
    exact (hadamardExpDiffeomorph I p).isLocalDiffeomorph.isLocalDiffeomorphOn Set.univ

/-- The global **Riemannian logarithm** on a Hadamard manifold, sending `(p, q)` to the unique
tangent vector `v ∈ T_p M` with `exp_p v = q`. -/
def hadamardLog (p q : M) : TangentSpace I p :=
  (hadamardExpDiffeomorph I p).symm q

/-- Definitional formula for `hadamardLog`. -/
theorem hadamardLog_def (p q : M) :
    hadamardLog I p q = (hadamardExpDiffeomorph I p).symm q := by rfl

@[simp, grind =]
theorem riemannianExp_hadamardLog (p q : M) :
    riemannianExp I M p (hadamardLog I p q) = q := by
  rw [hadamardLog_def, ← coe_hadamardExpDiffeomorph, Diffeomorph.apply_symm_apply]

@[simp, grind =]
theorem hadamardLog_riemannianExp (p : M) (v : TangentSpace I p) :
    hadamardLog I p (riemannianExp I M p v) = v := by
  rw [hadamardLog_def, ← coe_hadamardExpDiffeomorph, Diffeomorph.symm_apply_apply]

@[simp, grind =]
theorem hadamardLog_self (p : M) : hadamardLog I p p = 0 := by
  simpa only [riemannianExp_zero] using hadamardLog_riemannianExp I p 0

/-- `hadamardLog` agrees with the normal-domain `riemannianLog` over `Set.univ`. -/
theorem hadamardLog_eq_riemannianLog (p q : M) :
    hadamardLog I p q = riemannianLog I M p Set.univ q := by
  have h := (isNormalDomain_univ I p).riemannianLog_riemannianExp (mem_univ (hadamardLog I p q))
  rw [riemannianExp_hadamardLog] at h
  exact h.symm

/-- On a Hadamard manifold, `‖hadamardLog I p q‖ = dist p q`. -/
theorem norm_hadamardLog (p q : M) : ‖hadamardLog I p q‖ = dist p q := by
  set r := ‖hadamardLog I p q‖ + 1
  have hr : hadamardLog I p q ∈ Metric.ball (0 : TangentSpace I p) r := by
    simp [r]
  have hd := (isNormalDomain_univ I p).dist_riemannianExp_eq_of_mem_ball (subset_univ _) hr
  rwa [riemannianExp_hadamardLog, eq_comm] at hd

/-- `hadamardLog I p q = 0` if and only if `p = q`. -/
@[simp, grind =]
theorem hadamardLog_eq_zero_iff (p q : M) : hadamardLog I p q = 0 ↔ p = q := by
  rw [← norm_eq_zero, norm_hadamardLog, dist_eq_zero]

/-- On a Hadamard manifold, `t ↦ exp_p (t • hadamardLog p q)` is a metric geodesic segment from
`p` to `q`. -/
theorem isGeodesicSegment_riemannianExp_hadamardLog (p q : M) :
    IsGeodesicSegment (fun t : ℝ ↦ riemannianExp I M p (t • hadamardLog I p q)) p q := by
  have hmin : ‖hadamardLog I p q‖ ≤ dist p (riemannianExp I M p (hadamardLog I p q)) := by
    rw [riemannianExp_hadamardLog, norm_hadamardLog]
  have hseg := isGeodesicSegment_maximalGeodesic hmin
  rw [riemannianExp_hadamardLog] at hseg
  exact hseg.congr fun t _ ↦ riemannianExp_smul p (hadamardLog I p q) t

end ExponentialDiffeomorph

/-! ### 3. Hinge comparison inequalities and CAT(0) structure -/

section CATZero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M] [CompleteSpace M]
  [IsHadamardManifold I M]

/-- The inverse of `hadamardExpDiffeomorph` is `1`-Lipschitz:
`‖hadamardLog I y x - hadamardLog I y z‖ ≤ dist x z`. -/
theorem norm_hadamardLog_sub_le_dist (y x z : M) :
    ‖hadamardLog I y x - hadamardLog I y z‖ ≤ dist x z := by
  let V := TangentSpace I y
  let f : V → M := riemannianExp I M y
  have hf : ContMDiff 𝓘(ℝ, V) I ∞ f := contMDiff_riemannianExp_of_complete I y
  have hexp : ∀ v w : V, ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, V) I f v w‖ :=
    norm_le_norm_mfderiv_riemannianExp_of_hadamard I y
  let g := expandingPullbackMetric f hf hexp
  have _ : T3Space (WithMetric g) := (WithMetric.homeomorph g).symm.t3Space
  have _ : ConnectedSpace (WithMetric g) :=
    (WithMetric.homeomorph g).symm.surjective.connectedSpace
      (WithMetric.homeomorph g).symm.continuous
  have _ : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun p : M ↦ TangentSpace I p)
  let _ : MetricSpace (WithMetric g) := MetricSpace.ofRiemannianMetric 𝓘(ℝ, V) (WithMetric g)
  have _ : CompleteSpace (WithMetric g) := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    have hdist_le : ∀ a b : WithMetric g, dist a.ofWithMetric b.ofWithMetric ≤ dist a b :=
      fun a b ↦ by
        rw [dist_edist, dist_edist]
        refine ENNReal.toReal_mono (edist_ne_top a b) ?_
        rw [IsRiemannianManifold.out (I := 𝓘(ℝ, V)) a b]
        exact edist_le_riemannianEDist_expandingPullback hf hexp a b
    have hu_euc : CauchySeq (fun n ↦ (u n).ofWithMetric) := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := hu ε hε
      exact ⟨N₀, fun m hm n hn ↦ (hdist_le (u m) (u n)).trans_lt (hN₀ m hm n hn)⟩
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hu_euc
    refine ⟨WithMetric.toWithMetric g v, ?_⟩
    have hcont : Continuous (WithMetric.toWithMetric g) := by
      rw [← WithMetric.coe_homeomorph_symm (g := g)]
      exact (WithMetric.homeomorph g).symm.continuous
    exact (hcont.tendsto v).comp hv
  let Φ : RiemannianIsometry 𝓘(ℝ, V) I (WithMetric g) M :=
    (isLocalRiemannianIsometry_expandingPullback hf hexp
      (TauCeti.finrank_tangentSpace (I := I) y)).toRiemannianIsometry
  let u : WithMetric g := WithMetric.toWithMetric g (hadamardLog I y x)
  let w : WithMetric g := WithMetric.toWithMetric g (hadamardLog I y z)
  have h1 : edist u.ofWithMetric w.ofWithMetric ≤ Manifold.riemannianEDist 𝓘(ℝ, V) u w :=
    edist_le_riemannianEDist_expandingPullback hf hexp u w
  have h2 : Manifold.riemannianEDist I (Φ u) (Φ w) = Manifold.riemannianEDist 𝓘(ℝ, V) u w :=
    Φ.riemannianEDist_eq u w
  have hΦu : Φ u = x := by simp [Φ, u, f]
  have hΦw : Φ w = z := by simp [Φ, w, f]
  rw [← h2, hΦu, hΦw, ← IsRiemannianManifold.out (I := I) x z] at h1
  have hd : dist u.ofWithMetric w.ofWithMetric ≤ dist x z := by
    rw [dist_edist, dist_edist]
    exact ENNReal.toReal_mono (edist_ne_top x z) h1
  simpa only [u, w, WithMetric.ofWithMetric_toWithMetric, dist_eq_norm] using hd

/-- **Hinge comparison inequality on a Hadamard manifold**:
`d(x, y)² + d(y, z)² - 2 ⟨log_y x, log_y z⟩ ≤ d(z, x)²`. -/
theorem hinge_ineq (x y z : M) :
    dist x y ^ 2 + dist y z ^ 2 - 2 * inner ℝ (hadamardLog I y x) (hadamardLog I y z) ≤
      dist z x ^ 2 := by
  have h := norm_hadamardLog_sub_le_dist I y x z
  have hsq : ‖hadamardLog I y x - hadamardLog I y z‖ ^ 2 ≤ dist x z ^ 2 := by
    nlinarith [norm_nonneg (hadamardLog I y x - hadamardLog I y z), dist_nonneg (x := x) (y := z)]
  rw [norm_sub_sq_real, norm_hadamardLog, norm_hadamardLog, dist_comm y x, dist_comm x z] at hsq
  linarith

/-- Symmetric inner-product comparison inequality on a Hadamard manifold:
`d(x, y)² ≤ ⟨log_x z, log_x y⟩ + ⟨log_y z, log_y x⟩`. -/
theorem dist_sq_le_inner_hadamardLog_add (x y z : M) :
    dist x y ^ 2 ≤
      inner ℝ (hadamardLog I x z) (hadamardLog I x y) +
        inner ℝ (hadamardLog I y z) (hadamardLog I y x) := by
  have h1 := hinge_ineq I x y z
  have h2 := hinge_ineq I z x y
  have hcomm : inner ℝ (hadamardLog I y x) (hadamardLog I y z) =
      inner ℝ (hadamardLog I y z) (hadamardLog I y x) := real_inner_comm _ _
  linarith

/-- At any metric midpoint `m` of `x` and `y`, the logarithms `log_m x` and `log_m y` are
opposite: `hadamardLog I m x + hadamardLog I m y = 0`. -/
theorem hadamardLog_add_eq_zero_of_dist_eq_half {x y m : M} (hx : dist x m = dist x y / 2)
    (hy : dist m y = dist x y / 2) :
    hadamardLog I m x + hadamardLog I m y = 0 := by
  have hsame : SameRay ℝ (hadamardLog I m x) (-hadamardLog I m y) := by
    by_contra hnot
    have hlt := dist_riemannianExp_lt_norm_add_norm
      (expDomain_eq_univ_of_completeSpace (I := I) m ▸ mem_univ _)
      (expDomain_eq_univ_of_completeSpace (I := I) m ▸ mem_univ _) hnot
    rw [riemannianExp_hadamardLog, riemannianExp_hadamardLog, norm_hadamardLog,
      norm_hadamardLog, dist_comm m x, hx, hy] at hlt
    linarith
  have hnorm : ‖hadamardLog I m x‖ = ‖-hadamardLog I m y‖ := by
    rw [norm_neg, norm_hadamardLog, norm_hadamardLog, dist_comm m x, hx, hy]
  exact add_eq_zero_iff_eq_neg.mpr (hsame.eq_of_norm_eq hnorm)

variable (M) in
include I in
/-- **Every Hadamard manifold is a CAT(0) metric space.**
Kept as a theorem rather than a global instance so it does not collide with
`TauCeti.instIsCATZeroSpace` on inner product spaces. -/
theorem isCATZeroSpace_of_isHadamardManifold : IsCATZeroSpace M where
  toIsGeodesicSpace := isGeodesicSpace_of_completeSpace I
  dist_sq_le_of_dist_eq_half {x y m} hx hy z := by
    have h1 := hinge_ineq I x m z
    have h2 := hinge_ineq I y m z
    have hmid := hadamardLog_add_eq_zero_of_dist_eq_half I hx hy
    have hsum : inner ℝ (hadamardLog I m x) (hadamardLog I m z) +
        inner ℝ (hadamardLog I m y) (hadamardLog I m z) = 0 := by
      rw [← inner_add_left, hmid, inner_zero_left]
    rw [dist_comm m y] at hy
    rw [hx] at h1
    rw [hy] at h2
    rw [dist_comm m z] at h1 h2
    linarith

/-- On a Hadamard manifold, every metric geodesic segment from `p` to `q` coincides on `[0, 1]`
with `t ↦ exp_p (t • hadamardLog p q)`. -/
theorem riemannianExp_hadamardLog_eq_catZeroGeodesic {γ : ℝ → M} {p q : M}
    (hγ : IsGeodesicSegment γ p q) :
    EqOn γ (fun t : ℝ ↦ riemannianExp I M p (t • hadamardLog I p q)) (Icc 0 1) := by
  let _ : IsCATZeroSpace M := isCATZeroSpace_of_isHadamardManifold I M
  exact hγ.eqOn (isGeodesicSegment_riemannianExp_hadamardLog I p q)

/-- On a Hadamard manifold, the canonical `CAT(0)` geodesic segment from `p` to `q` agrees on
`[0, 1]` with `t ↦ exp_p (t • hadamardLog p q)`. -/
theorem catZeroGeodesic_eq_riemannianExp_hadamardLog (p q : M) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let _ : IsCATZeroSpace M := isCATZeroSpace_of_isHadamardManifold I M
    TauCeti.catZeroGeodesic p q t = riemannianExp I M p (t • hadamardLog I p q) := by
  intro _
  exact (TauCeti.isGeodesicSegment_catZeroGeodesic p q).eqOn
    (isGeodesicSegment_riemannianExp_hadamardLog I p q) ht

end CATZero

/-! ### 4. Joint smoothness of `hadamardLog` and gradient of `½ d²` -/

section SmoothnessAndGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M] [CompleteSpace M]
  [IsHadamardManifold I M]

private lemma injective_mfderiv_prodMk_proj_riemannianExp (z : TangentBundle I M) :
    Function.Injective (mfderiv I.tangent (I.prod I)
      (fun w : TangentBundle I M ↦ (w.proj, riemannianExp I M w.proj w.snd)) z) := by
  let F : TangentBundle I M → M × M := fun w ↦ (w.proj, riemannianExp I M w.proj w.snd)
  let e := trivializationAt E (TangentSpace I) z.proj
  have hz_base : z.proj ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) z.proj
  have hz_src : z ∈ e.source := e.mem_source.mpr hz_base
  have _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have he_loc : IsLocalDiffeomorphAt I.tangent (I.prod 𝓘(ℝ, E)) ∞ e z :=
    Bundle.Trivialization.isLocalDiffeomorphAt hz_src
  have hF_smooth : ContMDiff I.tangent (I.prod I) ∞ F := by
    rw [← contMDiffOn_univ]
    refine contMDiffOn_prodMk_proj_riemannianExp.mono fun w _ ↦ ?_
    change w.snd ∈ expDomain I M w.proj
    rw [expDomain_eq_univ_of_completeSpace (I := I)]
    trivial
  have hFd : MDifferentiableAt I.tangent (I.prod I) F z :=
    hF_smooth.mdifferentiableAt (by simp)
  have hproj_eq : TotalSpace.proj = Prod.fst ∘ F := rfl
  have he_fst : TotalSpace.proj =ᶠ[𝓝 z] Prod.fst ∘ e := by
    filter_upwards [e.open_source.mem_nhds hz_src] with w hw
    exact (e.coe_fst hw).symm
  let ι : TangentSpace I z.proj → TangentBundle I M := TotalSpace.mk z.proj
  have hιd : MDifferentiableAt 𝓘(ℝ, TangentSpace I z.proj) I.tangent ι z.snd :=
    (contMDiff_totalSpaceMk (IB := I) (n := 1) z.proj).mdifferentiableAt one_ne_zero
  have heι : e ∘ ι = fun w : TangentSpace I z.proj ↦
      (z.proj, tangentSpaceCastModel I z.proj w) := by
    funext w
    have hw_src : ι w ∈ e.source := e.mem_source.mpr hz_base
    apply Prod.ext
    · exact e.coe_fst hw_src
    · change (e ⟨z.proj, w⟩).2 = w
      rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hz_base w]
      exact continuousLinearMapAt_trivializationAt_self z.proj w
  have he_diff : MDiffAt (e : TangentBundle I M → M × E) z :=
    he_loc.mdifferentiableAt (by simp)
  refine (injective_iff_map_eq_zero _).2 fun ξ hξ ↦ ?_
  have hbase0 : mfderiv I.tangent I TotalSpace.proj z ξ = 0 := by
    rw [hproj_eq, mfderiv_comp_apply z mdifferentiableAt_fst hFd ξ, hξ, map_zero]
  have he1 : (mfderiv I.tangent (I.prod 𝓘(ℝ, E)) e z ξ).1 = 0 := by
    have hcomp := he_fst.mfderiv_eq (I := I.tangent) (I' := I)
    have hcast0 : tangentSpaceCast I ((Prod.fst ∘ e) z) z.proj
        (mfderiv I.tangent I (Prod.fst ∘ e) z ξ) = 0 :=
      (DFunLike.congr_fun hcomp.symm ξ).trans hbase0
    have hfst0 : mfderiv I.tangent I (Prod.fst ∘ e) z ξ = 0 :=
      (tangentSpaceCast I ((Prod.fst ∘ e) z) z.proj).injective (hcast0.trans (map_zero _).symm)
    have hpf : mfderiv I.tangent I (Prod.fst ∘ e) z ξ =
        (mfderiv I.tangent (I.prod 𝓘(ℝ, E)) e z ξ).1 := by
      rw [mfderiv_comp_apply z mdifferentiableAt_fst he_diff ξ, mfderiv_fst]
      rfl
    exact (hpf.symm.trans hfst0)
  let w₀ : TangentSpace I z.proj := (mfderiv I.tangent (I.prod 𝓘(ℝ, E)) e z ξ).2
  have hvert : mfderiv I.tangent (I.prod 𝓘(ℝ, E)) e z
      (mfderiv 𝓘(ℝ, TangentSpace I z.proj) I.tangent ι z.snd w₀) =
      mfderiv I.tangent (I.prod 𝓘(ℝ, E)) e z ξ := by
    rw [← mfderiv_comp_apply z.snd he_diff hιd w₀, heι]
    have hpair : mfderiv 𝓘(ℝ, TangentSpace I z.proj) (I.prod 𝓘(ℝ, E))
        (fun w : TangentSpace I z.proj ↦ (z.proj, tangentSpaceCastModel I z.proj w)) z.snd w₀ =
        (0, tangentSpaceCastModel I z.proj w₀) := by
      have hT : HasMFDerivAt 𝓘(ℝ, TangentSpace I z.proj) 𝓘(ℝ, E)
          (tangentSpaceCastModel I z.proj) z.snd
          (tangentSpaceCastModel I z.proj).toContinuousLinearMap :=
        (tangentSpaceCastModel I z.proj).toContinuousLinearMap.hasMFDerivAt
      rw [mfderiv_prodMk mdifferentiableAt_const hT.mdifferentiableAt, mfderiv_const, hT.mfderiv]
      rfl
    rw [hpair]
    exact Prod.ext he1.symm rfl
  have hξ_eq : ξ = mfderiv 𝓘(ℝ, TangentSpace I z.proj) I.tangent ι z.snd w₀ :=
    ((he_loc.isInvertible_mfderiv (by simp)).injective hvert).symm
  have hFw : mfderiv 𝓘(ℝ, TangentSpace I z.proj) I (riemannianExp I M z.proj) z.snd w₀ = 0 := by
    have hSndF : MDifferentiableAt I.tangent I (Prod.snd ∘ F) z :=
      mdifferentiableAt_snd.comp z hFd
    have h1 : mfderiv I.tangent I (Prod.snd ∘ F) z ξ = 0 := by
      rw [mfderiv_comp_apply z mdifferentiableAt_snd hFd ξ, hξ, map_zero]
    have h2 := mfderiv_comp_apply z.snd hSndF hιd w₀
    have hSndFι : (Prod.snd ∘ F) ∘ ι = riemannianExp I M z.proj := rfl
    rw [hSndFι, ← hξ_eq, h1] at h2
    exact h2
  have hw₀ : w₀ = 0 := by
    have hn := norm_le_norm_mfderiv_riemannianExp_of_hadamard I z.proj z.snd w₀
    rw [hFw, norm_zero] at hn
    exact norm_le_zero_iff.mp hn
  rw [hξ_eq, hw₀]
  exact (mfderiv 𝓘(ℝ, TangentSpace I z.proj) I.tangent ι z.snd).map_zero

variable (M) in
/-- **Global tangent-exponential diffeomorphism**: on a Hadamard manifold `M`, the map
`⟨x, v⟩ ↦ (x, exp_x v)` is a global `C^∞` diffeomorphism `TM ≃ₘ^∞ (M × M)`. -/
def tangentExpDiffeomorph :
    TangentBundle I M ≃ₘ^∞⟮I.tangent, I.prod I⟯ (M × M) :=
  let F : TangentBundle I M → M × M := fun z ↦ (z.proj, riemannianExp I M z.proj z.snd)
  have hF_smooth : ContMDiff I.tangent (I.prod I) ∞ F := by
    rw [← contMDiffOn_univ]
    refine contMDiffOn_prodMk_proj_riemannianExp.mono fun z _ ↦ ?_
    change z.snd ∈ expDomain I M z.proj
    rw [expDomain_eq_univ_of_completeSpace (I := I)]
    trivial
  have hF_loc : IsLocalDiffeomorph I.tangent (I.prod I) ∞ F :=
    isLocalDiffeomorph_of_mfderiv_eq hF_smooth (by simp) fun z ↦
      (TauCeti.isInvertible_mfderiv_iff_injective (by rfl)).mpr
        (injective_mfderiv_prodMk_proj_riemannianExp I z)
  have hF_bij : Function.Bijective F := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun p ↦ TotalSpace.mk' E p.1 (hadamardLog I p.1 p.2), ?_, ?_⟩
    · rintro ⟨x, v⟩
      exact TotalSpace.ext rfl (heq_of_eq (hadamardLog_riemannianExp I x v))
    · rintro ⟨x, y⟩
      exact Prod.ext rfl (riemannianExp_hadamardLog I x y)
  hF_loc.diffeomorphOfBijective hF_bij

/-- Evaluating `tangentExpDiffeomorph` sends `⟨x, v⟩` to `(x, exp_x v)`. -/
@[simp]
theorem coe_tangentExpDiffeomorph (z : TangentBundle I M) :
    tangentExpDiffeomorph I M z = (z.proj, riemannianExp I M z.proj z.snd) := by
  exact congrFun (IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _) z

/-- Evaluating the inverse of `tangentExpDiffeomorph` sends `(x, y)` to `⟨x, log_x y⟩`. -/
@[simp]
theorem coe_tangentExpDiffeomorph_symm (p : M × M) :
    (tangentExpDiffeomorph I M).symm p = TotalSpace.mk' E p.1 (hadamardLog I p.1 p.2) := by
  apply (tangentExpDiffeomorph I M).injective
  change (tangentExpDiffeomorph I M) ((tangentExpDiffeomorph I M).symm p) =
      (tangentExpDiffeomorph I M) _
  rw [Diffeomorph.apply_symm_apply, coe_tangentExpDiffeomorph]
  exact Prod.ext rfl (riemannianExp_hadamardLog I p.1 p.2).symm

/-- **Joint smoothness of the Hadamard logarithm**: `(x, y) ↦ ⟨x, hadamardLog x y⟩` is `C^∞`
as a map `M × M → TM`. -/
theorem contMDiff_hadamardLogTangent :
    ContMDiff (I.prod I) I.tangent ∞
      (fun p : M × M ↦ TotalSpace.mk' E p.1 (hadamardLog I p.1 p.2)) := by
  have h : (fun p : M × M ↦ TotalSpace.mk' E p.1 (hadamardLog I p.1 p.2)) =
      (tangentExpDiffeomorph I M).symm :=
    funext fun p ↦ (coe_tangentExpDiffeomorph_symm I p).symm
  rw [h]
  exact (tangentExpDiffeomorph I M).symm.contMDiff

/-- For fixed basepoint `y`, `x ↦ hadamardLog y x` is continuous. -/
theorem continuous_hadamardLog_right (y : M) : Continuous (hadamardLog I y) :=
  (hadamardExpDiffeomorph I y).symm.continuous

/-- Joint continuity of pairing `hadamardLog p.1 p.2` with a continuous tangent bundle section. -/
theorem continuous_inner_hadamardLog_prod {V : Π x : M, TangentSpace I x}
    (hV : Continuous (fun x ↦ (TotalSpace.mk' E x (V x) : TangentBundle I M))) :
    Continuous (fun p : M × M ↦ inner ℝ (hadamardLog I p.1 p.2) (V p.1)) := by
  have _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  exact (contMDiff_hadamardLogTangent I).continuous.inner_bundle_of_continuousFiberNorm
    (hV.comp continuous_fst)

/-- Pairing `hadamardLog x y` on the left with any continuous tangent bundle section `V` is
continuous in `x`. -/
theorem continuous_inner_hadamardLog_left {V : Π x : M, TangentSpace I x}
    (hV : Continuous (fun x ↦ (TotalSpace.mk' E x (V x) : TangentBundle I M))) (y : M) :
    Continuous (fun x ↦ inner ℝ (hadamardLog I x y) (V x)) := by
  have _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have hlog : Continuous (fun x ↦ (TotalSpace.mk' E x (hadamardLog I x y) : TangentBundle I M)) :=
    (contMDiff_hadamardLogTangent I).continuous.comp (continuous_id.prodMk continuous_const)
  exact hlog.inner_bundle_of_continuousFiberNorm hV

/-- Pairing `hadamardLog x y` on the right with a fixed tangent vector `v : T_x M` is continuous
in `y`. -/
theorem continuous_inner_hadamardLog_right (x : M) (v : TangentSpace I x) :
    Continuous (fun y ↦ inner ℝ (hadamardLog I x y) v) :=
  (continuous_hadamardLog_right I x).inner continuous_const

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M]
  [SimplyConnectedSpace M] [CompleteSpace M] [IsHadamardManifold I M] in
private lemma contMDiff_inner_bundle_self {V : Π x : M, TangentSpace I x}
    (hV : ContMDiff I I.tangent ∞ (fun x ↦ TotalSpace.mk' E x (V x))) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ inner ℝ (V x) (V x)) :=
  ContMDiff.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x)
    (b := id) hV hV

/-- On a Hadamard manifold, `x ↦ ½ d(x, y)²` is `C^∞` everywhere. -/
theorem contMDiff_half_dist_sq (y : M) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ (1 / 2 : ℝ) * dist x y ^ 2) := by
  have hlog : ContMDiff I I.tangent ∞ (fun x ↦ TotalSpace.mk' E x (hadamardLog I x y)) :=
    (contMDiff_hadamardLogTangent I).comp (contMDiff_id.prodMk contMDiff_const)
  have hinner : ContMDiff I 𝓘(ℝ) ∞
      (fun x ↦ inner ℝ (hadamardLog I x y) (hadamardLog I x y)) :=
    contMDiff_inner_bundle_self I hlog
  have heq : (fun x ↦ (1 / 2 : ℝ) * dist x y ^ 2) =
      fun x ↦ (1 / 2 : ℝ) * inner ℝ (hadamardLog I x y) (hadamardLog I x y) := by
    funext x
    rw [real_inner_self_eq_norm_sq, norm_hadamardLog]
  rw [heq]
  exact contMDiff_const.mul hinner

/-- **Gradient of the half-squared distance**: on a Hadamard manifold,
`mgradient I (fun z ↦ ½ d(z, y)²) x = -hadamardLog I x y`. -/
theorem mgradient_half_dist_sq (y x : M) :
    mgradient I (fun z ↦ (1 / 2 : ℝ) * dist z y ^ 2) x = -hadamardLog I x y := by
  refine (eq_mgradient_iff.mpr fun v ↦ ?_).symm
  let γ : ℝ → M := fun s ↦ riemannianExp I M x (s • v)
  let F : ℝ → ℝ → M := fun s t ↦ riemannianExp I M (γ s) (t • hadamardLog I (γ s) y)
  have hF_smooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ F z.1 z.2) := by
    have hγ_smooth : ContMDiff 𝓘(ℝ) I ∞ γ :=
      (contMDiff_riemannianExp_of_complete I x).comp
        ((contDiff_id.smul contDiff_const).contMDiff)
    have hlog_s : ContMDiff 𝓘(ℝ) I.tangent ∞
        (fun s ↦ TotalSpace.mk' E (γ s) (hadamardLog I (γ s) y)) :=
      (contMDiff_hadamardLogTangent I).comp (hγ_smooth.prodMk contMDiff_const)
    have hvec : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞
        (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (γ z.1) (z.2 • hadamardLog I (γ z.1) y)) :=
      contDiff_snd.contMDiff.smul_totalSpace (hlog_s.comp contDiff_fst.contMDiff)
    have hexp : ContMDiff I.tangent I ∞
        (fun w : TangentBundle I M ↦ riemannianExp I M w.proj w.snd) := by
      rw [← contMDiffOn_univ]
      refine contMDiffOn_riemannianExp_tangentBundle.mono fun w _ ↦ ?_
      change w.snd ∈ expDomain I M w.proj
      rw [expDomain_eq_univ_of_completeSpace (I := I)]
      trivial
    exact hexp.comp hvec
  have hF2 : ∀ t ∈ uIcc (0 : ℝ) 1,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t) :=
    fun t _ ↦ (hF_smooth (0, t)).of_le (by simp)
  have hvar := TauCeti.Manifold.hasDerivAt_energy (I := I) (F := F) hF2
  have hγ0 : γ 0 = x := by simp [γ]
  have hF00 : F 0 0 = x := by simp [F, γ]
  have hF0_eq : F 0 = fun t : ℝ ↦ riemannianExp I M x (t • hadamardLog I x y) := funext fun t ↦ by
    dsimp only [F]
    rw [hγ0]
  have hF0 : F 0 = maximalGeodesic I M x (hadamardLog I x y) := by
    rw [hF0_eq]
    funext t
    exact riemannianExp_smul x (hadamardLog I x y) t
  have hacc : ∀ t ∈ uIcc (0 : ℝ) 1,
      acceleration (leviCivitaConnection I M) (F 0) t = 0 := fun t _ ↦ by
    rw [hF0]
    exact acceleration_maximalGeodesic_eq_zero (by
      rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_completeSpace (I := I)]
      trivial)
  have hvar1 : variationField I F 1 = 0 := by
    rw [variationField_apply]
    have hconst : (fun s : ℝ ↦ F s 1) = fun _ ↦ F 0 1 := funext fun s ↦ by
      simp [F]
    rw [hconst, curveVelocity_const]
  have hvar0 : variationField I F 0 = v := by
    rw [variationField_apply]
    have hγ0' : (fun s : ℝ ↦ F s 0) = γ := funext fun s ↦ by
      simp [F]
    rw [hγ0']
    exact curveVelocity_riemannianExp_smul_zero x v
  have hvel0 : curveVelocity I (F 0) 0 = hadamardLog I x y := by
    rw [hF0_eq]
    exact curveVelocity_riemannianExp_smul_zero x (hadamardLog I x y)
  have hboundary0 : inner ℝ (variationField I F 0) (curveVelocity I (F 0) 0) =
      inner ℝ v (hadamardLog I x y) := by
    have hcast_inner : ∀ (q : M) (hq : x = q) (a b : TangentSpace I x),
        inner ℝ (tangentSpaceCast I x q a) (tangentSpaceCast I x q b) = inner ℝ a b :=
      fun q hq a b ↦ by subst hq; rfl
    have h1 : variationField I F 0 = tangentSpaceCast I x (F 0 0) v :=
      eq_of_heq ((heq_of_eq hvar0).trans (TauCeti.heq_tangentSpaceCast hF00.symm v).symm)
    have h2 : curveVelocity I (F 0) 0 = tangentSpaceCast I x (F 0 0) (hadamardLog I x y) :=
      eq_of_heq ((heq_of_eq hvel0).trans
        (TauCeti.heq_tangentSpaceCast hF00.symm (hadamardLog I x y)).symm)
    rw [h1, h2, hcast_inner _ hF00.symm]
  have hF_energy : (fun s : ℝ ↦ energy I (F s) 0 1) =
      fun s : ℝ ↦ (1 / 2 : ℝ) * dist (γ s) y ^ 2 := by
    funext s
    have hFs : F s = maximalGeodesic I M (γ s) (hadamardLog I (γ s) y) := funext fun t ↦
      riemannianExp_smul (γ s) (hadamardLog I (γ s) y) t
    have hdom : ∀ r : ℝ, r ∈ geodesicInterval I M (γ s) (hadamardLog I (γ s) y) := fun r ↦ by
      rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_completeSpace (I := I)]
      trivial
    rw [hFs, energy_maximalGeodesic (hdom 0) (hdom 1), norm_hadamardLog]
    ring
  rw [hF_energy, hvar1, hboundary0, inner_zero_left, zero_sub,
    intervalIntegral.integral_congr fun t ht ↦ by rw [hacc t ht, inner_zero_right],
    intervalIntegral.integral_zero, sub_zero] at hvar
  have hf_md : MDifferentiableAt I 𝓘(ℝ) (fun z : M ↦ (1 / 2 : ℝ) * dist z y ^ 2) (γ 0) :=
    (contMDiff_half_dist_sq I y (γ 0)).mdifferentiableAt (by simp)
  have hγ_md : HasMFDerivAt 𝓘(ℝ) I γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v) := by
    have hd : MDifferentiableAt 𝓘(ℝ) I γ 0 :=
      ((contMDiff_riemannianExp_of_complete I x).comp
        (contDiff_id.smul contDiff_const).contMDiff).mdifferentiableAt (by simp)
    simpa only [γ, zero_smul, riemannianExp_zero, curveVelocity_riemannianExp_smul_zero] using
      hasMFDerivAt_curveVelocity hd
  have hchain := hasDerivAt_comp_curve hf_md hγ_md
  have heq_deriv := hvar.unique hchain
  rw [hγ0, real_inner_comm] at heq_deriv
  rwa [inner_neg_left]

end SmoothnessAndGradient

/-! ### 5. Parallel transport along Hadamard geodesics and joint continuity -/

section CastHelper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private def tangentSpaceCastIsometry {x y : M} (h : x = y) :
    TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I y :=
  LinearEquiv.isometryOfInner (tangentSpaceCast I x y).toLinearEquiv fun _ _ ↦ by
    subst h
    rfl

private lemma tangentSpaceCastIsometry_apply {x y : M} (h : x = y) (v : TangentSpace I x) :
    tangentSpaceCastIsometry I h v = tangentSpaceCast I x y v := rfl

end CastHelper

section ParallelTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M] [CompleteSpace M]
  [IsHadamardManifold I M]

private lemma isGeodesicCurveOn_hadamardGeodesic (x y : M) :
    IsGeodesicCurveOn I (fun t : ℝ ↦ riemannianExp I M x (t • hadamardLog I x y)) (Icc 0 1) :=
  ((isGeodesicCurveOnFrom_maximalGeodesic_univ x (hadamardLog I x y)).isGeodesicCurveOn.mono
    (uniqueDiffOn_Icc zero_lt_one) (subset_univ _)).congr
    fun t _ ↦ riemannianExp_smul x (hadamardLog I x y) t

/-- **Parallel transport along the unique Hadamard geodesic** from `x` to `y`. -/
def hadamardParallelTransport (x y : M) :
    TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I y :=
  let hγ := isGeodesicCurveOn_hadamardGeodesic I x y
  (tangentSpaceCastIsometry I
      (by simp : x = riemannianExp I M x ((0 : ℝ) • hadamardLog I x y))).trans
    ((geodesicParallelTransport hγ zero_le_one).trans
      (tangentSpaceCastIsometry I
        (by simp : riemannianExp I M x ((1 : ℝ) • hadamardLog I x y) = y)))

private lemma hadamardParallelTransport_apply (x y : M) (v : TangentSpace I x) :
    hadamardParallelTransport I x y v =
      tangentSpaceCast I (riemannianExp I M x ((1 : ℝ) • hadamardLog I x y)) y
        (geodesicParallelSection (isGeodesicCurveOn_hadamardGeodesic I x y) zero_le_one
          (tangentSpaceCast I x (riemannianExp I M x ((0 : ℝ) • hadamardLog I x y)) v) 1) := by
  dsimp only [hadamardParallelTransport]
  simp only [LinearIsometryEquiv.trans_apply, tangentSpaceCastIsometry_apply,
    geodesicParallelTransport_apply]

/-- Parallel transport from `x` to `x` is the identity isometry. -/
@[simp]
theorem hadamardParallelTransport_self (x : M) :
    hadamardParallelTransport I x x = LinearIsometryEquiv.refl ℝ (TangentSpace I x) := by
  ext v
  let γ : ℝ → M := fun t ↦ riemannianExp I M x (t • hadamardLog I x x)
  have hγ_const : γ = fun _ ↦ x := funext fun t ↦ by simp [γ]
  have hγ := isGeodesicCurveOn_hadamardGeodesic I x x
  let W : ∀ t, TangentSpace I (γ t) := fun t ↦ tangentSpaceCast I x (γ t) v
  have hW_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (W t)) (Icc 0 1) := by
    have heq : (fun t : ℝ ↦ TotalSpace.mk' E (γ t) (W t)) =
        fun _ ↦ TotalSpace.mk' E x v := funext fun t ↦
      TotalSpace.ext (congrFun hγ_const t)
        (TauCeti.heq_tangentSpaceCast (congrFun hγ_const t) v).symm
    rw [heq]
    exact contMDiffOn_const
  have hW_coord : ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) (Icc 0 1) t := fun t ht ↦
    differentiableWithinAt_sectionCoord γ W ((hW_smooth t ht).mdifferentiableWithinAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  have hW_par : ∀ t ∈ Icc (0 : ℝ) 1,
      alongCurveWithin (leviCivitaConnection I M) γ W (Icc 0 1) t = 0 := fun t ht ↦ by
    rw [alongCurveWithin_apply, alongCurveInChartWithin_apply]
    have heq_coord : sectionCoord ℝ (F := E) γ W (γ t) =
        fun _ ↦ (trivializationAt E (TangentSpace I) (γ t) ⟨x, v⟩).2 := funext fun s ↦ by
      have hs_mem : γ s ∈ (trivializationAt E (TangentSpace I) (γ t)).baseSet := by
        rw [congrFun hγ_const s, ← congrFun hγ_const t]
        exact FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
      rw [sectionCoord_apply,
        (trivializationAt E (TangentSpace I) (γ t)).continuousLinearMapAt_apply_of_mem (R := ℝ)
          hs_mem]
      exact congrArg (fun p : TangentBundle I M ↦
        (trivializationAt E (TangentSpace I) (γ t) p).2)
        (TotalSpace.ext (congrFun hγ_const s)
          (TauCeti.heq_tangentSpaceCast (congrFun hγ_const s) v).symm)
    have heq_chart : extChartAt I (γ t) ∘ γ = fun _ ↦ extChartAt I (γ t) x :=
      funext fun s ↦ congrArg (extChartAt I (γ t)) (congrFun hγ_const s)
    rw [heq_coord, heq_chart, derivWithin_fun_const, derivWithin_fun_const]
    dsimp only
    rw [map_zero, add_zero, map_zero]
  have h0 : W 0 = tangentSpaceCast I x (γ 0) v := rfl
  have heq := eq_geodesicParallelSection_of_alongCurveWithin_eq_zero hγ zero_le_one
    hW_coord hW_par h0 ⟨zero_le_one, le_rfl⟩
  rw [hadamardParallelTransport_apply, ← heq]
  have hγ1 : γ 1 = x := by simp only [γ, one_smul, hadamardLog_self, riemannianExp_zero]
  exact eq_of_heq ((TauCeti.heq_tangentSpaceCast (I := I) hγ1 (W 1)).trans
    (TauCeti.heq_tangentSpaceCast (I := I) (congrFun hγ_const 1) v))

private lemma riemannianExp_hadamardLog_one_sub (x y : M) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    riemannianExp I M x ((1 - t) • hadamardLog I x y) =
      riemannianExp I M y (t • hadamardLog I y x) := by
  have hrev := (isGeodesicSegment_riemannianExp_hadamardLog I x y).reverse
  exact riemannianExp_hadamardLog_eq_catZeroGeodesic I hrev ht

omit [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
private lemma alongCurveWithin_eq_zero_of_eqOn_Icc
    {γ₁ γ₂ : ℝ → M} {V₁ : ∀ t, TangentSpace I (γ₁ t)} {t : ℝ}
    (heq : EqOn γ₁ γ₂ (Icc 0 1)) (ht : t ∈ Icc (0 : ℝ) 1)
    (hzero : alongCurveWithin (leviCivitaConnection I M) γ₁ V₁ (Icc 0 1) t = 0) :
    alongCurveWithin (leviCivitaConnection I M) γ₂
      (fun u ↦ tangentSpaceCast I (γ₁ u) (γ₂ u) (V₁ u)) (Icc 0 1) t = 0 := by
  have hpt : γ₁ t = γ₂ t := heq ht
  have hev_sec : EqOn (sectionCoord ℝ (F := E) γ₁ V₁ (γ₂ t))
      (sectionCoord ℝ (F := E) γ₂ (fun u ↦ tangentSpaceCast I (γ₁ u) (γ₂ u) (V₁ u)) (γ₂ t))
      (Icc 0 1) := fun u hu ↦ by
    have htot : TotalSpace.mk' E (γ₁ u) (V₁ u) =
        TotalSpace.mk' E (γ₂ u) (tangentSpaceCast I (γ₁ u) (γ₂ u) (V₁ u)) :=
      TotalSpace.ext (heq hu) (TauCeti.heq_tangentSpaceCast (heq hu) (V₁ u)).symm
    rw [sectionCoord_apply, sectionCoord_apply]
    exact congrArg (fun z : TangentBundle I M ↦
      (trivializationAt E (TangentSpace I) (γ₂ t)).continuousLinearMapAt ℝ z.proj z.snd) htot
  have hinchart : alongCurveInChartWithin (leviCivitaConnection I M) γ₁ V₁ (Icc 0 1) (γ₂ t) t =
      alongCurveInChartWithin (leviCivitaConnection I M) γ₂
        (fun u ↦ tangentSpaceCast I (γ₁ u) (γ₂ u) (V₁ u)) (Icc 0 1) (γ₂ t) t := by
    have hchart : EqOn (extChartAt I (γ₂ t) ∘ γ₁) (extChartAt I (γ₂ t) ∘ γ₂) (Icc 0 1) :=
      fun u hu ↦ congrArg (extChartAt I (γ₂ t)) (heq hu)
    rw [alongCurveInChartWithin_apply, alongCurveInChartWithin_apply,
      derivWithin_congr hev_sec (hev_sec ht), hev_sec ht,
      derivWithin_congr hchart (hchart ht), hpt]
  rw [alongCurveWithin_apply, ← hinchart]
  rw [alongCurveWithin_apply] at hzero
  have h1 : alongCurveInChartWithin (leviCivitaConnection I M) γ₁ V₁ (Icc 0 1) (γ₁ t) t =
      alongCurveInChartWithin (leviCivitaConnection I M) γ₁ V₁ (Icc 0 1) (γ₂ t) t := by
    rw [hpt]
  rw [h1] at hzero
  have hsymm : ∀ (q : M), q = γ₂ t → ∀ z : E,
      HEq ((trivializationAt E (TangentSpace I) q).symmL ℝ q z)
        ((trivializationAt E (TangentSpace I) (γ₂ t)).symmL ℝ (γ₂ t) z) := by
    intro q hq z
    subst hq
    rfl
  exact eq_of_heq ((hsymm (γ₁ t) hpt _).symm.trans (heq_of_eq hzero))

/-- Reversing the Hadamard geodesic inverts parallel transport:
`(hadamardParallelTransport I x y).symm = hadamardParallelTransport I y x`. -/
@[simp]
theorem hadamardParallelTransport_symm (x y : M) :
    (hadamardParallelTransport I x y).symm = hadamardParallelTransport I y x := by
  ext v
  rw [LinearIsometryEquiv.symm_apply_eq]
  let γ : ℝ → M := fun t ↦ riemannianExp I M x (t • hadamardLog I x y)
  let σ : ℝ → M := fun t ↦ riemannianExp I M y (t • hadamardLog I y x)
  have hγ := isGeodesicCurveOn_hadamardGeodesic I x y
  have hσ := isGeodesicCurveOn_hadamardGeodesic I y x
  let V := geodesicParallelSection hσ zero_le_one (tangentSpaceCast I y (σ 0) v)
  have hV_smooth := contMDiffOn_geodesicParallelSection hσ zero_le_one
    (tangentSpaceCast I y (σ 0) v)
  have hrev_eq : EqOn (fun t ↦ σ (1 - t)) γ (Icc 0 1) :=
    fun t ht ↦ riemannianExp_hadamardLog_one_sub I y x ht
  let W : ∀ t, TangentSpace I (γ t) :=
    fun t ↦ tangentSpaceCast I (σ (1 - t)) (γ t) (V (1 - t))
  have hmaps : MapsTo (fun t : ℝ ↦ 1 - t) (Icc 0 1) (Icc 0 1) :=
    fun t ht ↦ ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  have hrev_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (W t)) (Icc 0 1) := by
    have hcomp : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t ↦ TotalSpace.mk' E (σ (1 - t)) (V (1 - t))) (Icc 0 1) :=
      hV_smooth.comp (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn hmaps
    exact hcomp.congr fun t ht ↦ TotalSpace.ext (hrev_eq ht).symm
      (TauCeti.heq_tangentSpaceCast (hrev_eq ht) (V (1 - t)))
  have hW_coord : ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) (Icc 0 1) t := fun t ht ↦
    differentiableWithinAt_sectionCoord γ W ((hrev_smooth t ht).mdifferentiableWithinAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  have hW_par : ∀ t ∈ Icc (0 : ℝ) 1,
      alongCurveWithin (leviCivitaConnection I M) γ W (Icc 0 1) t = 0 := fun t ht ↦ by
    have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := hmaps ht
    have hφ : DifferentiableWithinAt ℝ (fun r : ℝ ↦ 1 - r) (Icc 0 1) t :=
      (differentiableAt_const (1 : ℝ)).sub differentiableAt_id |>.differentiableWithinAt
    have hσc : DifferentiableWithinAt ℝ (extChartAt I (σ (1 - t)) ∘ σ) (Icc 0 1) (1 - t) := by
      simpa [writtenInExtChartAt] using
        (hσ.mdifferentiableOn (1 - t) h1t).differentiableWithinAt_writtenInExtChartAt
    have hVc : DifferentiableWithinAt ℝ
        (sectionCoord ℝ (F := E) σ V (σ (1 - t))) (Icc 0 1) (1 - t) :=
      differentiableWithinAt_sectionCoord σ V
        ((hV_smooth (1 - t) h1t).mdifferentiableWithinAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (σ (1 - t)))
    have hcomp := alongCurveWithin_comp (leviCivitaConnection I M) (fun r ↦ 1 - r)
      (γ := σ) (V := V) (s := Icc 0 1) (s' := Icc 0 1) (t := t) hφ hmaps hσc hVc
    rw [alongCurveWithin_geodesicParallelSection hσ zero_le_one _ h1t, smul_zero] at hcomp
    exact alongCurveWithin_eq_zero_of_eqOn_Icc I hrev_eq ht hcomp
  have hσ0 : σ 0 = y := by simp only [σ, zero_smul, riemannianExp_zero]
  have hσ1 : σ 1 = x := by simp only [σ, one_smul, riemannianExp_hadamardLog]
  have hγ0 : γ 0 = x := by simp only [γ, zero_smul, riemannianExp_zero]
  have hγ1 : γ 1 = y := by simp only [γ, one_smul, riemannianExp_hadamardLog]
  have hW0 : W 0 = tangentSpaceCast I x (γ 0) (hadamardParallelTransport I y x v) := by
    rw [hadamardParallelTransport_apply I y x v]
    have hV_cast (t₁ t₂ : ℝ) (ht : t₁ = t₂) : HEq (V t₁) (V t₂) := by
      subst ht
      rfl
    dsimp only [W]
    exact eq_of_heq ((TauCeti.heq_tangentSpaceCast (I := I) (hrev_eq ⟨le_rfl, zero_le_one⟩) _).trans
      ((hV_cast ((1 : ℝ) - 0) 1 (sub_zero 1)).trans
        ((TauCeti.heq_tangentSpaceCast (I := I) hσ1 _).trans
          (TauCeti.heq_tangentSpaceCast (I := I) hγ0 _).symm)))
  have heq := eq_geodesicParallelSection_of_alongCurveWithin_eq_zero hγ zero_le_one
    hW_coord hW_par hW0 ⟨zero_le_one, le_rfl⟩
  rw [hadamardParallelTransport_apply I x y, ← heq]
  have hV0 : V 0 = tangentSpaceCast I y (σ 0) v :=
    geodesicParallelSection_apply_left hσ zero_le_one _
  dsimp only [W]
  rw [sub_self, hV0]
  exact eq_of_heq ((TauCeti.heq_tangentSpaceCast (I := I) hγ1 _).trans
    ((TauCeti.heq_tangentSpaceCast (I := I) (hrev_eq ⟨zero_le_one, le_rfl⟩) _).trans
      ((TauCeti.heq_tangentSpaceCast (I := I) hσ0 _)))).symm

/-- Parallel transport along the Hadamard geodesic from `x` to `y` maps `log_x y` to
`-log_y x`. -/
theorem hadamardParallelTransport_hadamardLog (x y : M) :
    hadamardParallelTransport I x y (hadamardLog I x y) = -hadamardLog I y x := by
  let γ : ℝ → M := fun t ↦ riemannianExp I M x (t • hadamardLog I x y)
  let σ : ℝ → M := fun t ↦ riemannianExp I M y (t • hadamardLog I y x)
  have hγ := isGeodesicCurveOn_hadamardGeodesic I x y
  have hrev : EqOn γ (fun t ↦ σ (1 - t)) (Icc 0 1) := fun t ht ↦ by
    have h := riemannianExp_hadamardLog_one_sub I x y
      ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
    rw [sub_sub_cancel] at h
    exact h
  have hγ_diff : ∀ t : ℝ, MDifferentiableAt 𝓘(ℝ) I γ t := fun t ↦
    ((contMDiff_riemannianExp_of_complete I x).comp
      (contDiff_id.smul contDiff_const).contMDiff).mdifferentiableAt (by simp)
  have hσ_diff : ∀ t : ℝ, MDifferentiableAt 𝓘(ℝ) I σ t := fun t ↦
    ((contMDiff_riemannianExp_of_complete I y).comp
      (contDiff_id.smul contDiff_const).contMDiff).mdifferentiableAt (by simp)
  have hvel0 : curveVelocityWithin I γ (Icc 0 1) 0 =
      tangentSpaceCast I x (γ 0) (hadamardLog I x y) := by
    rw [curveVelocityWithin_subset (subset_univ _) (uniqueDiffOn_Icc zero_lt_one 0
        ⟨le_rfl, zero_le_one⟩) (hγ_diff 0).mdifferentiableWithinAt,
      curveVelocityWithin_univ]
    have h0 := curveVelocity_riemannianExp_smul_zero x (hadamardLog I x y)
    exact eq_of_heq ((TauCeti.heq_tangentSpaceCast (by simp [γ]) _).symm.trans (heq_of_eq h0))
  have hvel1 : curveVelocityWithin I γ (Icc 0 1) 1 =
      tangentSpaceCast I y (γ 1) (-hadamardLog I y x) := by
    have hcongr : curveVelocityWithin I γ (Icc 0 1) 1 =
        curveVelocityWithin I (fun t ↦ σ (1 - t)) (Icc 0 1) 1 := by
      rw [curveVelocityWithin_apply, curveVelocityWithin_apply]
      have hev : γ =ᶠ[𝓝[Icc 0 1] 1] fun t ↦ σ (1 - t) :=
        Filter.eventuallyEq_of_mem self_mem_nhdsWithin hrev
      have hd1 : γ 1 = σ (1 - 1) := hrev ⟨zero_le_one, le_rfl⟩
      have hmf := hev.mfderivWithin_eq (I := 𝓘(ℝ)) (I' := I) hd1
      exact congrArg (fun L : TangentSpace 𝓘(ℝ) 1 →L[ℝ] TangentSpace I (γ 1) ↦ L (1 : ℝ)) hmf
    have hcomp : curveVelocityWithin I (fun t ↦ σ (1 - t)) (Icc 0 1) 1 =
        (-1 : ℝ) • curveVelocityWithin I σ (Icc 0 1) (1 - 1) := by
      have hφ : HasDerivWithinAt (fun t : ℝ ↦ 1 - t) (-1) (Icc 0 1) 1 :=
        ((hasDerivWithinAt_id (1 : ℝ) (Icc 0 1)).const_sub (1 : ℝ)).congr_deriv (by ring)
      have hmaps : MapsTo (fun t : ℝ ↦ 1 - t) (Icc 0 1) (Icc 0 1) :=
        fun t ht ↦ ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
      exact curveVelocityWithin_comp (I := I) (γ := σ) (s := Icc 0 1) (t := 1)
        hφ hmaps (hσ_diff _).mdifferentiableWithinAt
        (uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩)
    have hσ0 : curveVelocityWithin I σ (Icc 0 1) 0 =
        tangentSpaceCast I y (σ 0) (hadamardLog I y x) := by
      rw [curveVelocityWithin_subset (subset_univ _) (uniqueDiffOn_Icc zero_lt_one 0
          ⟨le_rfl, zero_le_one⟩) (hσ_diff 0).mdifferentiableWithinAt,
        curveVelocityWithin_univ]
      have h0 := curveVelocity_riemannianExp_smul_zero y (hadamardLog I y x)
      exact eq_of_heq ((TauCeti.heq_tangentSpaceCast (by simp [σ]) _).symm.trans (heq_of_eq h0))
    have hsub1 : (1 : ℝ) - 1 = 0 := sub_self 1
    have h11 : σ ((1 : ℝ) - 1) = σ 0 := congrArg σ hsub1
    have hv_cast (t₁ t₂ : ℝ) (ht : t₁ = t₂) :
        HEq (curveVelocityWithin I σ (Icc 0 1) t₁) (curveVelocityWithin I σ (Icc 0 1) t₂) := by
      subst ht
      rfl
    have hcast1 : curveVelocityWithin I σ (Icc 0 1) (1 - 1) =
        tangentSpaceCast I (σ 0) (σ (1 - 1)) (curveVelocityWithin I σ (Icc 0 1) 0) :=
      eq_of_heq ((hv_cast _ 0 hsub1).trans (TauCeti.heq_tangentSpaceCast (I := I) h11.symm _).symm)
    rw [hcongr, hcomp, hcast1, hσ0, neg_one_smul]
    exact eq_of_heq (by
      have h_eq : σ (1 - 1) = γ 1 := (hrev ⟨zero_le_one, le_rfl⟩).symm
      have h_sig : σ 0 = y := by simp only [σ, zero_smul, riemannianExp_zero]
      have h_gam : γ 1 = y := by simp only [γ, one_smul, riemannianExp_hadamardLog]
      have ht1 : HEq (-tangentSpaceCast I (σ 0) (σ (1 - 1)) (tangentSpaceCast I y (σ 0)
          (hadamardLog I y x))) (-hadamardLog I y x) := by
        rw [← map_neg]
        exact (TauCeti.heq_tangentSpaceCast (I := I) h11 _).trans
          (TauCeti.heq_tangentSpaceCast (I := I) h_sig (-hadamardLog I y x))
      exact ht1.trans (TauCeti.heq_tangentSpaceCast (I := I) h_gam.symm (-hadamardLog I y x)).symm)
  have htr := geodesicParallelTransport_curveVelocityWithin hγ zero_le_one
  rw [hvel0, hvel1] at htr
  dsimp only [hadamardParallelTransport]
  simp only [LinearIsometryEquiv.trans_apply, tangentSpaceCastIsometry_apply]
  have hin0 : (tangentSpaceCast I x (riemannianExp I M x ((0 : ℝ) • hadamardLog I x y)))
      (hadamardLog I x y) = tangentSpaceCast I x (γ 0) (hadamardLog I x y) := rfl
  rw [hin0, htr]
  have h_gam : γ 1 = y := by simp only [γ, one_smul, riemannianExp_hadamardLog]
  exact eq_of_heq ((TauCeti.heq_tangentSpaceCast (I := I) h_gam _).trans
    (TauCeti.heq_tangentSpaceCast (I := I) h_gam (-hadamardLog I y x)).symm)

/-- Inner-product identity relating `hadamardParallelTransport` and `hadamardLog`:
`⟨v, -log_y x⟩ = ⟨v, hadamardParallelTransport x y (log_x y)⟩`. -/
theorem inner_hadamardParallelTransport_hadamardLog (x y : M) (v : TangentSpace I y) :
    inner ℝ v (-hadamardLog I y x) =
      inner ℝ v (hadamardParallelTransport I x y (hadamardLog I x y)) := by
  rw [hadamardParallelTransport_hadamardLog]

/-- Adjoint inner-product identity relating `hadamardParallelTransport` and `hadamardLog`:
`⟨v, -log_y x⟩ = ⟨hadamardParallelTransport y x v, log_x y⟩`. -/
theorem inner_hadamardParallelTransport_hadamardLog_left (x y : M) (v : TangentSpace I y) :
    inner ℝ v (-hadamardLog I y x) =
      inner ℝ (hadamardParallelTransport I y x v) (hadamardLog I x y) := by
  rw [← hadamardParallelTransport_hadamardLog I x y, ← hadamardParallelTransport_symm I y x,
    ← (hadamardParallelTransport I y x).inner_map_map v
      ((hadamardParallelTransport I y x).symm (hadamardLog I x y)),
    LinearIsometryEquiv.apply_symm_apply]

omit [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
private lemma normalFrameConnectionOperator_sum_basis {p : M} {ι : Type*} [Fintype ι]
    [LinearOrder ι] [LocallyFiniteOrderBot ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (v : TangentSpace I p) (q : M) :
    b.normalFrameConnectionOperator (U := Set.univ) v q =
      ∑ k, ⟪b k, v⟫_ℝ • b.normalFrameConnectionOperator (U := Set.univ) (b k) q := by
  classical
  have hrep : v = ∑ k, ⟪b k, v⟫_ℝ • b k := (b.sum_repr' v).symm
  suffices h : ∀ s : Finset ι,
      b.normalFrameConnectionOperator (U := Set.univ) (∑ k ∈ s, ⟪b k, v⟫_ℝ • b k) q =
        ∑ k ∈ s, ⟪b k, v⟫_ℝ • b.normalFrameConnectionOperator (U := Set.univ) (b k) q by
    conv_lhs => rw [hrep]
    exact h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, b.normalFrameConnectionOperator_zero]
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk,
      b.normalFrameConnectionOperator_add, ih,
      b.normalFrameConnectionOperator_smul]

/-- **Continuity of Hadamard parallel transport in the target point**: for fixed `x₀ : M` and
`u : T_{x₀} M`, `x ↦ ⟨x, hadamardParallelTransport x₀ x u⟩` is continuous as a map `M → TM`. -/
theorem continuous_hadamardParallelTransport (x₀ : M) (u : TangentSpace I x₀) :
    Continuous (fun x : M ↦
      (TotalSpace.mk' E x (hadamardParallelTransport I x₀ x u) : TangentBundle I M)) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x₀)
  let hU := isNormalDomain_univ I x₀
  let A : M → ℝ → (TangentSpace I x₀ →L[ℝ] TangentSpace I x₀) := fun x t ↦
    -b.normalFrameConnectionOperator (U := Set.univ) (hadamardLog I x₀ x)
      (riemannianExp I M x₀ (t • hadamardLog I x₀ x))
  have himg : (univ : Set M) = riemannianExp I M x₀ '' univ := by
    ext z
    simp only [mem_univ, mem_image, true_and, true_iff]
    exact ⟨hadamardLog I x₀ z, riemannianExp_hadamardLog I x₀ z⟩
  have hA_cont : Continuous (Function.uncurry A) := by
    have heq : Function.uncurry A = fun p : M × ℝ ↦
        -∑ k, ⟪b k, hadamardLog I x₀ p.1⟫_ℝ •
          b.normalFrameConnectionOperator (U := Set.univ) (b k)
            (riemannianExp I M x₀ (p.2 • hadamardLog I x₀ p.1)) := by
      funext ⟨x, t⟩
      exact congrArg Neg.neg (normalFrameConnectionOperator_sum_basis I b _ _)
    rw [heq]
    refine Continuous.neg (continuous_finsetSum _ fun k _ ↦ ?_)
    have hcoeff : Continuous (fun p : M × ℝ ↦ ⟪b k, hadamardLog I x₀ p.1⟫_ℝ) :=
      continuous_const.inner ((continuous_hadamardLog_right I x₀).comp continuous_fst)
    have hexp_cont : Continuous (riemannianExp I M x₀) := by
      rw [← funext (coe_hadamardExpDiffeomorph I x₀)]
      exact (hadamardExpDiffeomorph I x₀).continuous
    have hpt : Continuous (fun p : M × ℝ ↦
        riemannianExp I M x₀ (p.2 • hadamardLog I x₀ p.1)) :=
      hexp_cont.comp
        (continuous_snd.smul ((continuous_hadamardLog_right I x₀).comp continuous_fst))
    have hop : Continuous (b.normalFrameConnectionOperator (U := Set.univ) (b k)) := by
      rw [← continuousOn_univ, himg]
      exact (hU.contMDiffOn_normalFrameConnectionOperator b (b k)).continuousOn
    exact hcoeff.smul (hop.comp hpt)
  have hDyson : Continuous (fun x : M ↦ TauCeti.dysonSeriesLeft (A x) 1 u) :=
    ((TauCeti.continuous_parametric_dysonSeriesLeft hA_cont).comp
      (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  have htr_eq : ∀ x : M, hadamardParallelTransport I x₀ x u =
      b.normalFrameExpansion (U := Set.univ) x (TauCeti.dysonSeriesLeft (A x) 1 u) := by
    intro x
    let v := hadamardLog I x₀ x
    let γ : ℝ → M := fun t ↦ riemannianExp I M x₀ (t • v)
    let y : ℝ → TangentSpace I x₀ := fun t ↦ TauCeti.dysonSeriesLeft (A x) t u
    let W : ∀ t, TangentSpace I (γ t) :=
      fun t ↦ b.normalFrameExpansion (U := Set.univ) (γ t) (y t)
    have hAx_cont : Continuous (A x) := hA_cont.comp (continuous_const.prodMk continuous_id)
    have hy_deriv : ∀ t : ℝ, HasDerivAt y
        (-b.normalFrameConnectionOperator (U := Set.univ) v (γ t) (y t)) t := fun t ↦
      TauCeti.hasDerivAt_dysonSeriesLeft_apply hAx_cont u t
    have hW_par : ∀ t ∈ Icc (0 : ℝ) 1,
        alongCurveWithin (leviCivitaConnection I M) γ W (Icc 0 1) t = 0 := fun t ht ↦ by
      have hpar := hU.alongCurve_normalFrameExpansion_eq_zero b v (hy_deriv t) (mem_univ _)
      have hcoord := hU.differentiableAt_sectionCoord_normalFrameExpansion b v
        (hy_deriv t).differentiableAt (mem_univ _)
      have hγt : MDifferentiableAt 𝓘(ℝ) I γ t :=
        ((contMDiff_riemannianExp_of_complete I x₀).comp
          (contDiff_id.smul contDiff_const).contMDiff).mdifferentiableAt (by simp)
      rw [alongCurveWithin_subset _ γ W (subset_univ _)
          (uniqueDiffOn_Icc zero_lt_one t ht) hcoord.differentiableWithinAt
          ((mdifferentiableAt_extChartAt (I := I) (mem_chart_source H (γ t))).comp t
            hγt).differentiableAt.differentiableWithinAt,
        alongCurveWithin_univ, hpar]
    have hW_coord : ∀ t ∈ Icc (0 : ℝ) 1,
        DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) (Icc 0 1) t := fun t _ ↦
      (hU.differentiableAt_sectionCoord_normalFrameExpansion b v
        (hy_deriv t).differentiableAt (mem_univ _)).differentiableWithinAt
    have hW0 : W 0 = tangentSpaceCast I x₀ (γ 0) u := by
      have h0 : γ 0 = x₀ := by simp [γ]
      have hy0 : y 0 = u := by simp [y]
      have hself : b.normalFrameExpansion (U := Set.univ) x₀ u = u :=
        hU.normalFrameExpansion_self b u
      have hcast_w : HEq (b.normalFrameExpansion (U := Set.univ) (γ 0) u) u :=
        (heq_of_eq (congrArg (fun q ↦ b.normalFrameExpansion (U := Set.univ) q u) h0)).trans
          (heq_of_eq hself)
      dsimp only [W]
      rw [hy0]
      exact eq_of_heq (hcast_w.trans (TauCeti.heq_tangentSpaceCast (I := I) h0 u).symm)
    have heq := eq_geodesicParallelSection_of_alongCurveWithin_eq_zero
      (isGeodesicCurveOn_hadamardGeodesic I x₀ x) zero_le_one hW_coord hW_par hW0
      ⟨zero_le_one, le_rfl⟩
    rw [hadamardParallelTransport_apply I x₀ x, ← heq]
    have h1 : γ 1 = x := by simp [γ, v]
    have hcast1 : HEq (W 1) (b.normalFrameExpansion (U := Set.univ) x (y 1)) := by
      dsimp only [W]
      rw [h1]
    exact eq_of_heq ((TauCeti.heq_tangentSpaceCast h1 (W 1)).trans hcast1)
  have hsum : Continuous (fun x : M ↦ (TotalSpace.mk' E x
      (∑ i, ⟪b i, TauCeti.dysonSeriesLeft (A x) 1 u⟫_ℝ •
        normalOrthonormalFrame I M x₀ Set.univ b i x) : TangentBundle I M)) := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ContinuousAt.sum_section ℝ fun i _ ↦ ?_
    have hci : ContinuousAt (fun z : M ↦ ⟪b i, TauCeti.dysonSeriesLeft (A z) 1 u⟫_ℝ) x :=
      (continuous_const.inner hDyson).continuousAt
    have hfi : Continuous (fun z : M ↦
        (TotalSpace.mk' E z (normalOrthonormalFrame I M x₀ Set.univ b i z) :
          TangentBundle I M)) := by
      rw [← continuousOn_univ, himg]
      exact (hU.contMDiffOn_normalOrthonormalFrame b i).continuousOn
    exact hci.smul_section hfi.continuousAt
  exact hsum.congr fun x ↦ congrArg (TotalSpace.mk' E x)
    ((b.normalFrameExpansion_apply x _).symm.trans (htr_eq x).symm)

end ParallelTransport

/-! ### 6. Flat Hadamard rigidity and concrete model instances -/

section RigidityAndWitnesses

section FlatRigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M] [CompleteSpace M]
  [IsHadamardManifold I M]

omit [ConnectedSpace M] [SimplyConnectedSpace M] [IsHadamardManifold I M] in
private lemma inner_mfderiv_riemannianExp_of_flat
    (hflat : ∀ q : M, (leviCivitaConnection I M).curvatureTensor q = 0)
    (p : M) (v w₁ w₂ : TangentSpace I p) :
    inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w₁)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w₂) =
      inner ℝ w₁ w₂ := by
  let γ : ℝ → M := fun t ↦ riemannianExp I M p (t • v)
  have hγ_univ : IsGeodesicCurveOn I γ Set.univ :=
    (isGeodesicCurveOnFrom_maximalGeodesic_univ p v).isGeodesicCurveOn.congr
      fun t _ ↦ riemannianExp_smul p v t
  have hγ : IsGeodesicCurve I γ := isGeodesicCurveOn_univ.mp hγ_univ
  have h0 : γ 0 = p := by simp [γ]
  obtain ⟨V₁, hV₁_0, hV₁_sm, hV₁_par, hV₁_seg⟩ :=
    hγ.exists_parallelSection_univ 0 (tangentSpaceCast I p (γ 0) w₁)
  obtain ⟨V₂, hV₂_0, hV₂_sm, hV₂_par, hV₂_seg⟩ :=
    hγ.exists_parallelSection_univ 0 (tangentSpaceCast I p (γ 0) w₂)
  have hJacobi : ∀ (V : ∀ t, TangentSpace I (γ t)) (w : TangentSpace I p),
      V 0 = tangentSpaceCast I p (γ 0) w →
      ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) →
      (∀ t, alongCurve (leviCivitaConnection I M) γ V t = 0) →
      V 1 = tangentSpaceCast I (riemannianExp I M p v) (γ 1)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w) := by
    intro V w hV0 hVsm hVpar
    let X : ∀ t, TangentSpace I (γ t) := fun t ↦ t • V t
    have hX_sm : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (X t)) :=
      contMDiff_id.smul_totalSpace hVsm
    have hV_coord (r : ℝ) : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ V (γ r)) r :=
      differentiableAt_sectionCoord γ V ((hVsm r).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ r))
    have hDX : ∀ r : ℝ, alongCurve (leviCivitaConnection I M) γ X r = V r := fun r ↦ by
      have hX_eq : X = fun t ↦ (id : ℝ → ℝ) t • V t := rfl
      rw [hX_eq, alongCurve_smul (leviCivitaConnection I M) γ V id
        differentiableAt_id (hV_coord r), deriv_id r, one_smul, hVpar r, smul_zero, add_zero]
    have hDX_within : (leviCivitaConnection I M).alongCurveWithin γ X Set.univ = V :=
      funext fun r ↦ (alongCurveWithin_univ _ _ _ r).trans (hDX r)
    have hJ : IsJacobiFieldOn I γ X Set.univ := by
      refine ⟨hγ_univ, hX_sm.contMDiffOn.of_le (by simp), fun r _ ↦ ?_⟩
      rw [alongCurveWithin_univ, hDX_within, hVpar r, hflat (γ r)]
      simp
    have hw : tangentSpaceCast I p (γ 0) w = w := eq_of_heq (TauCeti.heq_tangentSpaceCast h0 w)
    have hDX0 : alongCurveWithin (leviCivitaConnection I M) γ X Set.univ 0 = w := by
      rw [alongCurveWithin_univ, hDX 0, hV0, hw]
    have heq := hJ.eq_mfderiv_riemannianExp isPreconnected_univ
      (by rw [geodesicInterval_eq_preimage_expDomain,
        expDomain_eq_univ_of_completeSpace (I := I)]; exact subset_univ _)
      (mem_univ 0) (by simp [X]) hDX0 (mem_univ 1)
    have hX1 : X 1 = V 1 := one_smul ℝ (V 1)
    have h_mf (u : TangentSpace I p) (hu : u = v) :
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) u w =
          tangentSpaceCast I (riemannianExp I M p v) (riemannianExp I M p u)
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w) := by
      subst hu
      rfl
    have hcast :
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((1 : ℝ) • v) ((1 : ℝ) • w) =
          tangentSpaceCast I (riemannianExp I M p v) (γ 1)
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w) := by
      rw [one_smul ℝ w]
      exact h_mf ((1 : ℝ) • v) (one_smul ℝ v)
    rw [← hX1, heq, hcast]
  have h1 := hJacobi V₁ w₁ hV₁_0 hV₁_sm hV₁_par
  have h2 := hJacobi V₂ w₂ hV₂_0 hV₂_sm hV₂_par
  have hinner := inner_geodesicParallelSection
    ((isGeodesicCurveOn_univ.mpr hγ).mono (uniqueDiffOn_Icc zero_lt_one) (subset_univ _))
    zero_le_one (tangentSpaceCast I p (γ 0) w₁) (tangentSpaceCast I p (γ 0) w₂)
    ⟨zero_le_one, le_rfl⟩
  rw [← hV₁_seg zero_lt_one ⟨zero_le_one, le_rfl⟩,
    ← hV₂_seg zero_lt_one ⟨zero_le_one, le_rfl⟩] at hinner
  rw [h1, h2] at hinner
  have hcast_inner : ∀ (q₁ q₂ : M) (hq : q₁ = q₂) (a b : TangentSpace I q₁),
      inner ℝ (tangentSpaceCast I q₁ q₂ a) (tangentSpaceCast I q₁ q₂ b) = inner ℝ a b :=
    fun q₁ q₂ hq a b ↦ by subst hq; rfl
  have h1eq : riemannianExp I M p v = γ 1 := by simp [γ]
  rw [hcast_inner _ _ h1eq, hcast_inner _ _ h0.symm] at hinner
  exact hinner

/-- **Flat Hadamard rigidity**: on a Hadamard manifold with vanishing curvature tensor,
`hadamardExpDiffeomorph p` is a global smooth Riemannian isometry `T_p M ≃ M`. -/
def hadamardExpRiemannianIsometryOfFlat
    (hflat : ∀ q : M, (leviCivitaConnection I M).curvatureTensor q = 0) (p : M) :
    RiemannianIsometry 𝓘(ℝ, TangentSpace I p) I (TangentSpace I p) M where
  toDiffeomorph := hadamardExpDiffeomorph I p
  inner_mfderiv' v w₁ w₂ := by
    have hfun : ⇑(hadamardExpDiffeomorph I p) = riemannianExp I M p :=
      funext (coe_hadamardExpDiffeomorph I p)
    rw [hfun]
    exact inner_mfderiv_riemannianExp_of_flat I hflat p v w₁ w₂

/-- Evaluating the flat-rigidity Riemannian isometry recovers `riemannianExp`. -/
@[simp]
theorem coe_hadamardExpRiemannianIsometryOfFlat
    (hflat : ∀ q : M, (leviCivitaConnection I M).curvatureTensor q = 0) (p : M)
    (v : TangentSpace I p) :
    hadamardExpRiemannianIsometryOfFlat I hflat p v = riemannianExp I M p v := by
  exact coe_hadamardExpDiffeomorph I p v

end FlatRigidity

section Witnesses

/-- Every finite-dimensional real inner product space `E` is a Hadamard manifold (covering
`EuclideanSpace ℝ (Fin n)` and `ℝ` uniformly). -/
instance instIsHadamardManifoldInnerProductSpace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsHadamardManifold 𝓘(ℝ, E) E where
  nonpos_sectionalCurvature p u v := by
    rw [curvatureTensor_leviCivitaConnection_model_space]
    simp

/-- Upper half-space `UpperHalfSpace E` endowed with its hyperbolic Riemannian distance
`MetricSpace.ofRiemannianMetric` is a Hadamard manifold for every finite-dimensional real inner
product space `E`. -/
theorem isHadamardManifold_upperHalfSpace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    let _ : MetricSpace (UpperHalfSpace E) :=
      MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)
    let _ : CompleteSpace (UpperHalfSpace E) :=
      UpperHalfSpace.completeSpace_of_riemannianMetric
    IsHadamardManifold 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E) := by
  intro hMS hCS
  refine ⟨fun p u v ↦ ?_⟩
  rw [UpperHalfSpace.curvatureTensor_eq]
  simp only [neg_smul, one_smul, inner_neg_left, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, Left.neg_nonpos_iff]
  have hcs := real_inner_mul_inner_self_le u v
  have hcomm : inner ℝ v u = inner ℝ u v := real_inner_comm (x := u) (y := v)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hcs
  rw [hcomm]
  nlinarith [hcs]

/-- **Curved Hadamard witness**: the hyperbolic plane `UpperHalfSpace (EuclideanSpace ℝ (Fin 1))`
is a Hadamard manifold admitting a tangent two-plane of strictly negative sectional curvature
`K = -1 < 0`. -/
theorem upperHalfSpace_fin_one_hadamard_curved_witness :
    let J := 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
    let _ : MetricSpace (UpperHalfSpace (EuclideanSpace ℝ (Fin 1))) :=
      MetricSpace.ofRiemannianMetric J (UpperHalfSpace (EuclideanSpace ℝ (Fin 1)))
    let _ : CompleteSpace (UpperHalfSpace (EuclideanSpace ℝ (Fin 1))) :=
      UpperHalfSpace.completeSpace_of_riemannianMetric
    IsHadamardManifold J (UpperHalfSpace (EuclideanSpace ℝ (Fin 1))) ∧
      ∃ (p : UpperHalfSpace (EuclideanSpace ℝ (Fin 1))) (u v : TangentSpace J p),
        LinearIndependent ℝ ![u, v] ∧
        (leviCivitaConnection J (UpperHalfSpace (EuclideanSpace ℝ (Fin 1)))).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection J) p u v = -1 ∧
        (leviCivitaConnection J (UpperHalfSpace (EuclideanSpace ℝ (Fin 1)))).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection J) p u v < 0 := by
  intro J hMS hCS
  refine ⟨isHadamardManifold_upperHalfSpace, ?_⟩
  let p : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) :=
    UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) zero_lt_one
  have hdim : Module.finrank ℝ (TangentSpace J p) = 2 := by
    rw [TauCeti.finrank_tangentSpace,
      (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 1) × ℝ)).finrank_eq,
      Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  let b := stdOrthonormalBasis ℝ (TangentSpace J p)
  let u : TangentSpace J p := b ⟨0, by omega⟩
  let v : TangentSpace J p := b ⟨1, by omega⟩
  have hli : LinearIndependent ℝ ![u, v] := by
    let idx : Fin 2 → Fin (Module.finrank ℝ (TangentSpace J p)) := fun i ↦ ⟨i.val, by omega⟩
    have hinj : Function.Injective idx := fun i j h ↦
      Fin.ext (by simpa [idx] using congrArg Fin.val h)
    have hcomp : b ∘ idx = ![u, v] := by
      ext i
      fin_cases i <;> rfl
    rw [← hcomp]
    exact b.orthonormal.linearIndependent.comp idx hinj
  have hcurv := ((UpperHalfSpace.hasConstantSectionalCurvature
    (E := EuclideanSpace ℝ (Fin 1))).hasSectionalCurvatureAt p).sectionalCurvature_eq u v hli
  exact ⟨p, u, v, hli, hcurv, by linarith⟩

end Witnesses

end RigidityAndWitnesses

end Manifold

end

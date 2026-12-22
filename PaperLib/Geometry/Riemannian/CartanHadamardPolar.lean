/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RiemannianCovering
public import PaperLib.Geometry.Riemannian.JacobianRigidity
public import PaperLib.Topology.GeometricManifolds.HyperboloidModel
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Comparison
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Convexity
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.ExpKernel
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables

/-!
# Cartan--Hadamard Global Exponential Diffeomorphism and Polar Integration

Develops the global geometry and polar measure-theoretic consequences of the Cartan--Hadamard
theorem on complete, simply connected Riemannian manifolds of nonpositive sectional curvature:
the expanding derivative estimate, the global smooth diffeomorphism `exp_p : T_p M ≃ₘ^∞ M`,
normal-domain and radial distance identities (`dist p (exp_p v) = ‖v‖`), infinite cut/conjugate
times and empty cut locus, global polar `lintegral` and Bochner integration against the
exponential Jacobian density `expJacobianDensity I M p ρ v ≥ 1`, measure-zero geodesic spheres,
constant nonpositive curvature (`-b`, `b ≥ 0`) Jacobian evaluations, and concrete model witnesses
(`EuclideanSpace`, `HypSpace`, `UpperHalfSpace`, and `WithMetric (hyperbolicModelMetric d hb)`).

## Main declarations

* `TauCeti.Manifold.IsCartanHadamard`: mixin class characterizing complete, simply connected,
  smooth finite-dimensional Riemannian manifolds of nonpositive sectional curvature.
* `TauCeti.Manifold.expJacobianDensity`: the exponential Jacobian density
  `J_p(ρ, v) = |det d(exp_p)_{ρ • v}|`.
* `TauCeti.Manifold.norm_le_norm_mfderiv_riemannianExp_of_isCartanHadamard`,
  `TauCeti.Manifold.cartanHadamardExpDiffeomorph`,
  `TauCeti.Manifold.isNormalDomain_univ_of_isCartanHadamard`,
  `TauCeti.Manifold.dist_riemannianExp_eq_norm_of_isCartanHadamard`,
  `TauCeti.Manifold.cutTime_eq_top_of_isCartanHadamard`,
  `TauCeti.Manifold.cutDomain_eq_univ_of_isCartanHadamard`,
  `TauCeti.Manifold.cutLocus_eq_empty_of_isCartanHadamard`,
  `TauCeti.Manifold.firstConjugateTime_eq_top_of_isCartanHadamard`:
  global exponential diffeomorphism, radial distance identity, and vanishing of cut/conjugate loci.
* `TauCeti.Manifold.one_le_expJacobianDensity_of_isCartanHadamard`,
  `TauCeti.Manifold.map_withDensity_expJacobianDensity_riemannianExp`,
  `TauCeti.Manifold.lintegral_riemannianVolume_eq_polar_of_isCartanHadamard`,
  `TauCeti.Manifold.lintegral_riemannianVolume_eq_polar_Ioi_of_isCartanHadamard`,
  `TauCeti.Manifold.integral_riemannianVolume_eq_polar_of_isCartanHadamard`,
  `TauCeti.Manifold.riemannianVolume_sphere_eq_zero_of_isCartanHadamard`,
  `TauCeti.Manifold.riemannianVolume_singleton_eq_zero_of_isCartanHadamard`:
  global Lebesgue and Bochner polar integration and nullity of geodesic spheres.
* `TauCeti.Manifold.expJacobianDensity_eq_one_of_hasConstantSectionalCurvature`,
  `TauCeti.Manifold.expJacobianDensity_eq_sinh_div_pow_of_hasConstantSectionalCurvature`,
  `TauCeti.Manifold.lintegral_compl_closedBall_radial_of_hasConstantSectionalCurvature`,
  `TauCeti.Manifold.isCartanHadamard_euclideanSpace`,
  `TauCeti.Manifold.isCartanHadamard_hypSpace`,
  `TauCeti.Manifold.isCartanHadamard_upperHalfSpace`,
  `TauCeti.Manifold.isCartanHadamard_hyperbolicModel`:
  constant nonpositive curvature Jacobian formulas, exterior radial integrals, and concrete
  witnesses.

## References

* Michael Ruzhansky, Anjali Shriwastawa, Bankteshwar Tiwari, *Hardy inequalities on metric
  measure spaces, IV: The case $p=1$*, arXiv:2212.07236 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Real Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Cartan--Hadamard Manifolds and Exponential Jacobian Density -/

section CastHelper

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private def tCastIso {q₁ q₂ : M} (hq : q₁ = q₂) :
    TangentSpace I q₁ ≃ₗᵢ[ℝ] TangentSpace I q₂ := by
  subst hq; exact LinearIsometryEquiv.refl ℝ _

private theorem tCastIso_apply {q₁ q₂ : M} (hq : q₁ = q₂) (u : TangentSpace I q₁) :
    tCastIso (I := I) hq u = u := by
  subst hq; rfl

end CastHelper

section Definitions

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A **Cartan--Hadamard manifold** is a metrically complete, simply connected, smooth
finite-dimensional Riemannian manifold whose sectional curvature is everywhere nonpositive. -/
class IsCartanHadamard : Prop where
  /-- The Riemannian metric space is complete. -/
  complete : CompleteSpace M
  /-- The underlying topological manifold is simply connected. -/
  simplyConnected : SimplyConnectedSpace M
  /-- Every tangent `2`-plane at every point has nonpositive sectional curvature. -/
  sectionalCurvature_nonpos :
    ∀ (q : M) (u w : TangentSpace I q), LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) q u w ≤ 0

variable {I M}

/-- Characterization of `IsCartanHadamard I M` by metric completeness, simple connectedness, and
everywhere nonpositive sectional curvature. -/
theorem isCartanHadamard_iff :
    IsCartanHadamard I M ↔
      CompleteSpace M ∧ SimplyConnectedSpace M ∧
        ∀ (q : M) (u w : TangentSpace I q), LinearIndependent ℝ ![u, w] →
          (leviCivitaConnection I M).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection I) q u w ≤ 0 :=
  ⟨fun h ↦ ⟨h.complete, h.simplyConnected, h.sectionalCurvature_nonpos⟩,
    fun ⟨hc, hs, hK⟩ ↦ ⟨hc, hs, hK⟩⟩

/-- Unnormalized nonpositive sectional curvature on a Cartan--Hadamard manifold:
`⟪R(u, w)w, u⟫ ≤ 0` for all `q : M` and all `u, w : T_q M`. -/
theorem IsCartanHadamard.inner_curvatureTensor_nonpos [h : IsCartanHadamard I M]
    (q : M) (u w : TangentSpace I q) :
    ⟪(leviCivitaConnection I M).curvatureTensor q u w w, u⟫_ℝ ≤ 0 := by
  have hle := ((leviCivitaConnection I M).forall_sectionalCurvature_le_iff
    (isMetricCompatible_leviCivitaConnection I) q 0).1 (h.sectionalCurvature_nonpos q) u w
  simpa only [zero_mul] using hle

/-- Construct an `IsCartanHadamard` instance from metric completeness, simple connectedness, and
the unnormalized curvature condition `⟪R(u, w)w, u⟫ ≤ 0`. -/
theorem isCartanHadamard_of_inner_curvatureTensor_nonpos
    (hc : CompleteSpace M) (hs : SimplyConnectedSpace M)
    (hR : ∀ (q : M) (u w : TangentSpace I q),
      ⟪(leviCivitaConnection I M).curvatureTensor q u w w, u⟫_ℝ ≤ 0) :
    IsCartanHadamard I M :=
  ⟨hc, hs, fun q ↦ ((leviCivitaConnection I M).forall_sectionalCurvature_le_iff
    (isMetricCompatible_leviCivitaConnection I) q 0).2 fun u w ↦ by
      simpa only [zero_mul] using hR q u w⟩

variable (I M) in
/-- The **exponential Jacobian density** `J_p(ρ, v) = |det d(exp_p)_{ρ • v}|` along the ray
through `v : T_p M` at parameter `ρ : ℝ`. -/
def expJacobianDensity (p : M) (ρ : ℝ) (v : TangentSpace I p) : ℝ :=
  LinearMap.normDet
    (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (ρ • v)).toLinearMap

/-- Definitional formula for `expJacobianDensity`. -/
theorem expJacobianDensity_def (p : M) (ρ : ℝ) (v : TangentSpace I p) :
    expJacobianDensity I M p ρ v =
      LinearMap.normDet
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (ρ • v)).toLinearMap :=
  rfl

/-- `expJacobianDensity` is nonnegative everywhere. -/
theorem expJacobianDensity_nonneg (p : M) (ρ : ℝ) (v : TangentSpace I p) :
    0 ≤ expJacobianDensity I M p ρ v :=
  LinearMap.normDet_nonneg _

/-- `expJacobianDensity I M p (a * b) v = expJacobianDensity I M p a (b • v)`. -/
theorem expJacobianDensity_mul (p : M) (a b : ℝ) (v : TangentSpace I p) :
    expJacobianDensity I M p (a * b) v = expJacobianDensity I M p a (b • v) := by
  rw [expJacobianDensity_def, expJacobianDensity_def, mul_smul]

/-- Relationship between `radialAreaDensity` and `expJacobianDensity`:
`radialAreaDensity I M p v ρ = ρ ^ (n - 1) * expJacobianDensity I M p ρ v`. -/
@[simp]
theorem radialAreaDensity_eq_pow_mul_expJacobianDensity (p : M) (v : TangentSpace I p) (ρ : ℝ) :
    radialAreaDensity I M p v ρ =
      ρ ^ (Module.finrank ℝ E - 1) * expJacobianDensity I M p ρ v := by
  rw [radialAreaDensity_def, expJacobianDensity_def]

/-- At `ρ = 0`, `expJacobianDensity I M p 0 v = 1`. -/
@[simp]
theorem expJacobianDensity_zero [I.Boundaryless] (p : M) (v : TangentSpace I p) :
    expJacobianDensity I M p 0 v = 1 := by
  rw [expJacobianDensity_def, zero_smul]
  let f : TangentSpace 𝓘(ℝ, TangentSpace I p) (0 : TangentSpace I p) →ₗᵢ[ℝ]
      TangentSpace I (riemannianExp I M p 0) :=
    { toLinearMap := (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0).toLinearMap
      norm_map' := fun u ↦ by
        have hu : (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0) u =
            NormedSpace.fromTangentSpace (0 : TangentSpace I p) u :=
          DFunLike.congr_fun (mfderiv_riemannianExp_zero p) u
        change ‖(mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0) u‖ = ‖u‖
        rw [hu, ← tCastIso_apply (I := I) (riemannianExp_zero p).symm
          (NormedSpace.fromTangentSpace (0 : TangentSpace I p) u),
          (tCastIso (I := I) (riemannianExp_zero p).symm).norm_map,
          ← norm_tangentSpace_vectorSpace] }
  exact f.normDet_eq_one

private theorem cutDomain_eq_setOf_of (p : M) :
    cutDomain I M p = {w | w = 0 ∨ ENNReal.ofReal ‖w‖ < cutTime I M p (‖w‖⁻¹ • w)} :=
  rfl

private theorem cutLocus_eq_compl_of (p : M) :
    cutLocus I M p = (riemannianExp I M p '' cutDomain I M p)ᶜ :=
  rfl

end Definitions

/-! ### 2. Global Exponential Diffeomorphism, Radial Distance, and Empty Cut Locus -/

section GlobalExpDiffeomorph

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsCartanHadamard I M] [IsRiemannianManifold I M]

/-- On a Cartan--Hadamard manifold, the exponential map at any base point `p` is defined on the
entire tangent space `T_p M`. -/
theorem expDomain_eq_univ_of_isCartanHadamard (p : M) : expDomain I M p = Set.univ := by
  let _ : CompleteSpace M := IsCartanHadamard.complete (I := I)
  exact expDomain_eq_univ_of_completeSpace p

/-- On a Cartan--Hadamard manifold, the exponential map `exp_p : T_p M → M` is `C^∞` everywhere. -/
theorem contMDiff_riemannianExp_of_isCartanHadamard (p : M) :
    ContMDiff 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) := by
  rw [← contMDiffOn_univ, ← expDomain_eq_univ_of_isCartanHadamard p]
  exact contMDiffOn_riemannianExp p

/-- **Cartan--Hadamard derivative expansion estimate:** on a Cartan--Hadamard manifold, the
differential of `exp_p` at any vector `v ∈ T_p M` does not decrease tangent norms:
`‖w‖ ≤ ‖d(exp_p)_v(w)‖` for all `v, w ∈ T_p M`. -/
theorem norm_le_norm_mfderiv_riemannianExp_of_isCartanHadamard (p : M)
    (v w : TangentSpace I p) :
    ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ :=
  norm_le_norm_mfderiv_riemannianExp_of_sectionalCurvature_nonpos
    (expDomain_eq_univ_of_isCartanHadamard (I := I) p ▸ Set.mem_univ v)
    (fun _ _ u z huz ↦ IsCartanHadamard.sectionalCurvature_nonpos (I := I) _ u z huz) w

variable (I M) in
/-- **Cartan--Hadamard global exponential diffeomorphism:** for any base point `p` of a
Cartan--Hadamard manifold, `exp_p : T_p M ≃ₘ^∞ M` is a global smooth diffeomorphism onto `M`. -/
def cartanHadamardExpDiffeomorph (p : M) :
    TangentSpace I p ≃ₘ^∞⟮𝓘(ℝ, TangentSpace I p), I⟯ M :=
  let _ : SimplyConnectedSpace M := IsCartanHadamard.simplyConnected (I := I)
  TauCeti.expandingDiffeomorph
    (contMDiff_riemannianExp_of_isCartanHadamard p)
    (norm_le_norm_mfderiv_riemannianExp_of_isCartanHadamard p)
    (TauCeti.finrank_tangentSpace (I := I) p)

/-- The underlying function of `cartanHadamardExpDiffeomorph I M p` is `riemannianExp I M p`. -/
@[simp]
theorem coe_cartanHadamardExpDiffeomorph (p : M) :
    ⇑(cartanHadamardExpDiffeomorph I M p) = riemannianExp I M p := by
  let _ : SimplyConnectedSpace M := IsCartanHadamard.simplyConnected (I := I)
  exact funext fun v ↦ TauCeti.coe_expandingDiffeomorph
    (contMDiff_riemannianExp_of_isCartanHadamard p)
    (norm_le_norm_mfderiv_riemannianExp_of_isCartanHadamard p)
    (TauCeti.finrank_tangentSpace (I := I) p) v

end GlobalExpDiffeomorph

section TopologicalProperties

/-- Any Cartan--Hadamard manifold is second-countable (via the global exponential homeomorphism
from `T_p M`). -/
theorem secondCountableTopology_of_isCartanHadamard
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsCartanHadamard I M] [IsRiemannianManifold I M] [Nonempty M] :
    SecondCountableTopology M := by
  obtain ⟨p⟩ := ‹Nonempty M›
  have _ : SecondCountableTopology (TangentSpace I p) :=
    inferInstanceAs (SecondCountableTopology E)
  exact (cartanHadamardExpDiffeomorph I M p).toHomeomorph.symm.secondCountableTopology

/-- Any Cartan--Hadamard manifold is Lindelöf. -/
theorem lindelofSpace_of_isCartanHadamard
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsCartanHadamard I M] [IsRiemannianManifold I M] :
    LindelofSpace M := by
  by_cases hne : Nonempty M
  · let _ : SecondCountableTopology M := secondCountableTopology_of_isCartanHadamard (I := I)
    infer_instance
  · let _ : IsEmpty M := not_nonempty_iff.mp hne
    infer_instance

end TopologicalProperties

section NormalDomainAndCutLocus

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsCartanHadamard I M] [IsRiemannianManifold I M]

/-- On a Cartan--Hadamard manifold, the entire tangent space `T_p M` is a normal domain at `p`. -/
theorem isNormalDomain_univ_of_isCartanHadamard (p : M) :
    IsNormalDomain I M p Set.univ := by
  refine ⟨isOpen_univ, mem_univ 0, starConvex_univ 0,
    (expDomain_eq_univ_of_isCartanHadamard p).symm.subset, ?_, ?_⟩
  · intro v _ w _ h
    apply (cartanHadamardExpDiffeomorph I M p).injective
    simpa only [Diffeomorph.coe_toEquiv, coe_cartanHadamardExpDiffeomorph] using h
  · intro ⟨v, _⟩
    have h := (cartanHadamardExpDiffeomorph I M p).isLocalDiffeomorph v
    rwa [coe_cartanHadamardExpDiffeomorph] at h

/-- Every open tangent ball `Metric.ball 0 r` (`r > 0`) at `p` is a normal domain on a
Cartan--Hadamard manifold. -/
theorem isNormalDomain_ball_of_isCartanHadamard (p : M) {r : ℝ} (hr : 0 < r) :
    IsNormalDomain I M p (Metric.ball 0 r) :=
  (isNormalDomain_univ_of_isCartanHadamard p).ball (subset_univ _) hr

/-- On a Cartan--Hadamard manifold, radial geodesics minimize globally:
`dist p (exp_p v) = ‖v‖` for every `v ∈ T_p M`. -/
theorem dist_riemannianExp_eq_norm_of_isCartanHadamard (p : M) (v : TangentSpace I p) :
    dist p (riemannianExp I M p v) = ‖v‖ :=
  (isNormalDomain_univ_of_isCartanHadamard p).dist_riemannianExp_eq_of_mem_ball
    (r := ‖v‖ + 1) (subset_univ _) (mem_ball_zero_iff.mpr (lt_add_one ‖v‖))

/-- On a Cartan--Hadamard manifold, `edist p (exp_p v) = ‖v‖ₑ` for every `v ∈ T_p M`. -/
theorem edist_riemannianExp_eq_enorm_of_isCartanHadamard (p : M) (v : TangentSpace I p) :
    edist p (riemannianExp I M p v) = ‖v‖ₑ := by
  rw [edist_dist, dist_riemannianExp_eq_norm_of_isCartanHadamard p v, ofReal_norm]

/-- On a Cartan--Hadamard manifold, every unit tangent vector `v` has infinite cut time:
`cutTime I M p v = ⊤`. -/
@[simp]
theorem cutTime_eq_top_of_isCartanHadamard {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) :
    cutTime I M p v = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt fun a ha ↦ ?_
  obtain ⟨r, hr0, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ ENNReal.ofReal r = a :=
    ⟨a.toReal, ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha.ne⟩
  have hr1 : 0 < r + 1 := add_pos_of_nonneg_of_pos hr0 zero_lt_one
  have hlt : ENNReal.ofReal r < ENNReal.ofReal (r + 1) :=
    (ENNReal.ofReal_lt_ofReal_iff hr1).mpr (lt_add_one r)
  have hdist : dist p (riemannianExp I M p ((r + 1) • v)) = r + 1 := by
    rw [dist_riemannianExp_eq_norm_of_isCartanHadamard (I := I) p ((r + 1) • v), norm_smul,
      Real.norm_of_nonneg hr1.le, hv, mul_one]
  exact hlt.trans_le (le_cutTime_of_dist_eq hr1.le hdist)

/-- On a Cartan--Hadamard manifold, the cut domain at every point is the entire tangent space. -/
@[simp]
theorem cutDomain_eq_univ_of_isCartanHadamard (p : M) :
    cutDomain I M p = Set.univ := by
  rw [cutDomain_eq_setOf_of, eq_univ_iff_forall]
  intro w
  rcases eq_or_ne w 0 with rfl | hw
  · exact Or.inl rfl
  · refine Or.inr ?_
    have hunit : ‖‖w‖⁻¹ • w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    rw [cutTime_eq_top_of_isCartanHadamard hunit]
    exact ENNReal.ofReal_lt_top

/-- On a Cartan--Hadamard manifold, every base point has empty cut locus. -/
@[simp]
theorem cutLocus_eq_empty_of_isCartanHadamard (p : M) :
    cutLocus I M p = ∅ := by
  rw [cutLocus_eq_compl_of, cutDomain_eq_univ_of_isCartanHadamard p, Set.image_univ,
    ← coe_cartanHadamardExpDiffeomorph (I := I) (M := M) p]
  have hsurj : Function.Surjective (cartanHadamardExpDiffeomorph I M p) :=
    (cartanHadamardExpDiffeomorph I M p).surjective
  rw [Set.range_eq_univ.mpr hsurj, compl_univ]

/-- On a Cartan--Hadamard manifold, every geodesic ray has infinite first conjugate time. -/
@[simp]
theorem firstConjugateTime_eq_top_of_isCartanHadamard (p : M) (v : TangentSpace I p) :
    firstConjugateTime I M p v = ⊤ := by
  rw [firstConjugateTime_def, iInf₂_eq_top]
  intro t ⟨ht, hconj⟩
  have hsub : Icc 0 t ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr
        (expDomain_eq_univ_of_isCartanHadamard (I := I) p ▸ mem_univ (t • v)))
  have hγ : IsGeodesicCurveOn I (fun s ↦ riemannianExp I M p (s • v)) (Icc 0 t) :=
    ((isGeodesicCurveOnFrom_maximalGeodesic (I := I) (p := p) (v := v)).isGeodesicCurveOn.congr
      (fun s _ ↦ riemannianExp_smul p v s)).mono (uniqueDiffOn_Icc ht) hsub
  have hinj : Function.Injective
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v)) := by
    rw [← coe_cartanHadamardExpDiffeomorph (I := I) (M := M) p]
    exact ((cartanHadamardExpDiffeomorph I M p).isInvertible_mfderiv (by simp)
      (x := t • v)).injective
  exact False.elim <| (isConjugateOn_iff_not_injective_mfderiv_riemannianExp hγ isPreconnected_Icc
    hsub (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht.ne').mp hconj hinj

end NormalDomainAndCutLocus

/-! ### 3. Polar Integration and Measure-Zero Geodesic Spheres -/

section PolarIntegration

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsCartanHadamard I M] [IsRiemannianManifold I M]

private theorem one_le_normDet_of_norm_le {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (T : U →ₗ[ℝ] V) (hT : ∀ w : U, ‖w‖ ≤ ‖T w‖) :
    1 ≤ T.normDet := by
  rw [T.normDet_eq_prod_singularValues]
  refine Finset.one_le_prod₀ fun i hi ↦ ?_
  have hi_lt : i < Module.finrank ℝ U := Finset.mem_range.mp hi
  obtain ⟨w, hw⟩ :=
    (T.hasEigenvalue_adjoint_comp_self_sq_singularValues hi_lt).exists_hasEigenvector
  have hnorm_sq : ‖T w‖ ^ 2 = (T.singularValues i ^ 2) * ‖w‖ ^ 2 := by
    calc
      ‖T w‖ ^ 2 = ⟪T w, T w⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪(T.adjoint ∘ₗ T) w, w⟫_ℝ := by
        simpa [LinearMap.comp_apply] using (T.adjoint_inner_left w (T w)).symm
      _ = ⟪(T.singularValues i ^ 2) • w, w⟫_ℝ := by
        simpa using congrArg (fun z : U ↦ ⟪z, w⟫_ℝ) hw.apply_eq_smul
      _ = (T.singularValues i ^ 2) * ‖w‖ ^ 2 := by
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hw_pos : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.mpr hw.2) 2
  have hsq_le : 1 ≤ T.singularValues i ^ 2 := by
    have h1 : ‖w‖ ^ 2 ≤ ‖T w‖ ^ 2 := by
      nlinarith [hT w, norm_nonneg w, norm_nonneg (T w)]
    rw [hnorm_sq] at h1
    nlinarith
  nlinarith [T.singularValues_nonneg i]

/-- **Jacobian expansion bound:** on a Cartan--Hadamard manifold, the exponential Jacobian density
satisfies `1 ≤ expJacobianDensity I M p ρ v` for every `p : M`, `ρ : ℝ`, and `v : T_p M`. -/
theorem one_le_expJacobianDensity_of_isCartanHadamard (p : M) (ρ : ℝ)
    (v : TangentSpace I p) :
    1 ≤ expJacobianDensity I M p ρ v :=
  one_le_normDet_of_norm_le _ fun w ↦
    norm_le_norm_mfderiv_riemannianExp_of_isCartanHadamard p (ρ • v) w

private lemma expJacobianDensity_one_comp_isometry (p : M)
    (ι : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₗᵢ[ℝ] TangentSpace I p)
    (x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    LinearMap.normDet (U := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I
        (fun z ↦ riemannianExp I M p (ι z)) x).toLinearMap =
      expJacobianDensity I M p 1 (ι x) := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hmd1 : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (ι x) :=
    (contMDiff_riemannianExp_of_isCartanHadamard p).mdifferentiableAt (by simp)
  have hmd2 : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, TangentSpace I p) ι x :=
    (ι.toContinuousLinearEquiv.contDiff : ContDiff ℝ ∞
      (ι.toContinuousLinearEquiv : F → TangentSpace I p)).contMDiff.mdifferentiableAt (by simp)
  let Jι : F →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, TangentSpace I p) (ι x) :=
    { toFun := fun w ↦ (NormedSpace.fromTangentSpace (ι x)).symm (ι w)
      map_add' := fun u v ↦ by simp
      map_smul' := fun c u ↦ by simp
      norm_map' := fun w ↦ by
        change ‖(NormedSpace.fromTangentSpace (ι x)).symm (ι w)‖ = ‖w‖
        rw [norm_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply, ι.norm_map] }
  let D₁ : TangentSpace 𝓘(ℝ, TangentSpace I p) (ι x) →ₗ[ℝ]
      TangentSpace I (riemannianExp I M p (ι x)) :=
    (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (ι x)).toLinearMap
  have hcomp :
      ((mfderiv 𝓘(ℝ, F) I (fun z ↦ riemannianExp I M p (ι z)) x).toLinearMap :
        F →ₗ[ℝ] TangentSpace I (riemannianExp I M p (ι x))) = D₁.comp Jι.toLinearMap := by
    ext w
    have hmf := mfderiv_comp_apply (f := ι) (g := riemannianExp I M p) x hmd1 hmd2 w
    have hι : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, TangentSpace I p) ι x w = ι w := by
      change mfderiv 𝓘(ℝ, F) 𝓘(ℝ, TangentSpace I p) ι.toContinuousLinearEquiv x w = ι w
      rw [ContinuousLinearEquiv.mfderiv_eq]
      rfl
    change mfderiv 𝓘(ℝ, F) I (riemannianExp I M p ∘ ι) x w =
      D₁ ((NormedSpace.fromTangentSpace (ι x)).symm (ι w))
    rw [hmf, hι]
    rfl
  have hdim : Module.finrank ℝ F =
      Module.finrank ℝ (TangentSpace 𝓘(ℝ, TangentSpace I p) (ι x)) := by
    rw [finrank_euclideanSpace_fin]
    exact (TauCeti.finrank_tangentSpace (I := I) p).symm
  rw [hcomp, LinearMap.normDet_comp_of_finrank_eq _ _ hdim, Jι.normDet_eq_one, mul_one,
    expJacobianDensity_def, one_smul]

private lemma continuous_expJacobianDensity_comp (p : M)
    (ι : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₗᵢ[ℝ] TangentSpace I p) :
    Continuous (fun x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦
      expJacobianDensity I M p 1 (ι x)) := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let b := EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ
  have _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hcont_jac : Continuous (riemannianJacobian (I := I) b.toBasis
      (fun x : F ↦ riemannianExp I M p (ι x))) := by
    rw [← continuousOn_univ]
    refine continuousOn_riemannianJacobian b.toBasis ?_ isOpen_univ
    exact ((contMDiff_riemannianExp_of_isCartanHadamard p).comp
      ι.toContinuousLinearEquiv.contDiff.contMDiff).of_le (by simp) |>.contMDiffOn
  have heq : (fun x : F ↦ expJacobianDensity I M p 1 (ι x)) =
      riemannianJacobian (I := I) b.toBasis (fun x : F ↦ riemannianExp I M p (ι x)) := by
    ext x
    rw [riemannianJacobian_eq_normDet (V := F), expJacobianDensity_one_comp_isometry p ι x]
  rw [heq]
  exact hcont_jac

/-- **Pushforward volume identity on Cartan--Hadamard manifolds:** for any linear isometry
`ι : ℝⁿ ≃ₗᵢ[ℝ] T_p M`, the map `x ↦ exp_p(ι x)` pushes forward Lebesgue measure weighted by the
exponential Jacobian density `J_p(1, ι x)` onto the Riemannian volume measure
`riemannianVolume I M`. -/
theorem map_withDensity_expJacobianDensity_riemannianExp
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] (p : M)
    (ι : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₗᵢ[ℝ] TangentSpace I p) :
    Measure.map (fun x ↦ riemannianExp I M p (ι x))
      (volume.withDensity fun x ↦ ENNReal.ofReal (expJacobianDensity I M p 1 (ι x))) =
      riemannianVolume I M := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let b := EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ
  let Φ₀ : F ≃ₘ^∞⟮𝓘(ℝ, F), I⟯ M :=
    (ι.toContinuousLinearEquiv.toDiffeomorph).trans (cartanHadamardExpDiffeomorph I M p)
  have hΦ₀ : ⇑Φ₀ = fun x : F ↦ riemannianExp I M p (ι x) := by
    ext x
    simp [Φ₀]
  let Φ : PartialDiffeomorph 𝓘(ℝ, F) I F M 1 :=
    { toPartialEquiv := Φ₀.toEquiv.toPartialEquiv
      open_source := isOpen_univ
      open_target := isOpen_univ
      contMDiffOn_toFun := (Φ₀.contMDiff.of_le (by simp)).contMDiffOn
      contMDiffOn_invFun := (Φ₀.symm.contMDiff.of_le (by simp)).contMDiffOn }
  have hmap := Φ.map_withDensity_riemannianJacobian one_ne_zero b.toBasis
  have hb : b.toBasis.addHaar = (volume : Measure F) := b.addHaar_eq_volume
  have hjac : ∀ x : F, riemannianJacobian (I := I) b.toBasis Φ x =
      expJacobianDensity I M p 1 (ι x) := fun x ↦ by
    rw [riemannianJacobian_eq_normDet (V := F)]
    change LinearMap.normDet (U := F) (mfderiv 𝓘(ℝ, F) I Φ₀ x).toLinearMap = _
    rw [hΦ₀]
    exact expJacobianDensity_one_comp_isometry p ι x
  have hsrc : Φ.source = Set.univ := rfl
  have htgt : Φ.target = Set.univ := rfl
  have hΦ_coe : (⇑Φ : F → M) = fun x ↦ riemannianExp I M p (ι x) := hΦ₀
  rw [hsrc, htgt, Measure.restrict_univ, Measure.restrict_univ, hb] at hmap
  simp_rw [hjac] at hmap
  rwa [hΦ_coe] at hmap

/-- **Global polar integration (sphere outer, radius inner)** on a Cartan--Hadamard manifold of
dimension `n ≥ 1`, for any Borel measurable function `φ : M → ℝ≥0∞` and any linear isometry
`ι : ℝⁿ ≃ₗᵢ[ℝ] T_p M`. -/
theorem lintegral_riemannianVolume_eq_polar_of_isCartanHadamard
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    (hdim : 1 ≤ Module.finrank ℝ E) (p : M)
    (ι : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₗᵢ[ℝ] TangentSpace I p)
    {φ : M → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x, φ x ∂riemannianVolume I M =
      ∫⁻ (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1),
        ∫⁻ ρ in Ioi (0 : ℝ),
          ENNReal.ofReal
              (expJacobianDensity I M p ρ (ι θ) * ρ ^ (Module.finrank ℝ E - 1)) *
            φ (riemannianExp I M p (ρ • ι θ))
        ∂volume ∂(volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have : Nontrivial F :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let J : F → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (expJacobianDensity I M p 1 (ι x))
  have hJ_meas : Measurable J :=
    ENNReal.continuous_ofReal.measurable.comp (continuous_expJacobianDensity_comp p ι).measurable
  have hmap_exp : AEMeasurable (fun x : F ↦ riemannianExp I M p (ι x)) (volume.withDensity J) :=
    ((contMDiff_riemannianExp_of_isCartanHadamard p).continuous.comp
      ι.continuous).measurable.aemeasurable
  have hφ_map : AEMeasurable φ
      (Measure.map (fun x : F ↦ riemannianExp I M p (ι x)) (volume.withDensity J)) :=
    hφ.aemeasurable
  rw [← map_withDensity_expJacobianDensity_riemannianExp p ι,
    lintegral_map' hφ_map hmap_exp,
    lintegral_withDensity_eq_lintegral_mul₀' (μ := volume) hJ_meas.aemeasurable
      (g := fun x : F ↦ φ (riemannianExp I M p (ι x)))
      (hφ.comp (((contMDiff_riemannianExp_of_isCartanHadamard p).continuous.comp
        ι.continuous).measurable)).aemeasurable]
  simp_rw [Pi.mul_apply]
  have hf_meas : Measurable fun x : F ↦ J x * φ (riemannianExp I M p (ι x)) :=
    hJ_meas.mul (hφ.comp ((contMDiff_riemannianExp_of_isCartanHadamard p).continuous.comp
      ι.continuous).measurable)
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := volume) hf_meas]
  refine lintegral_congr fun θ ↦ setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
  have hρ_nn : 0 ≤ ρ := le_of_lt hρ
  have hdim_F : Module.finrank ℝ F = Module.finrank ℝ E := finrank_euclideanSpace_fin
  dsimp only [J]
  rw [hdim_F, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hρ_nn _), mul_comm (ρ ^ _),
    map_smul, expJacobianDensity_def, expJacobianDensity_def, one_smul]

/-- **Global polar integration (radius outer, sphere inner)** on a Cartan--Hadamard manifold of
dimension `n ≥ 1`, for any Borel measurable function `φ : M → ℝ≥0∞` and any linear isometry
`ι : ℝⁿ ≃ₗᵢ[ℝ] T_p M`. -/
theorem lintegral_riemannianVolume_eq_polar_Ioi_of_isCartanHadamard
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    (hdim : 1 ≤ Module.finrank ℝ E) (p : M)
    (ι : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₗᵢ[ℝ] TangentSpace I p)
    {φ : M → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x, φ x ∂riemannianVolume I M =
      ∫⁻ ρ in Ioi (0 : ℝ),
        ∫⁻ (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1),
          ENNReal.ofReal
              (expJacobianDensity I M p ρ (ι θ) * ρ ^ (Module.finrank ℝ E - 1)) *
            φ (riemannianExp I M p (ρ • ι θ))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere ∂volume := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have : Nontrivial F :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  rw [lintegral_riemannianVolume_eq_polar_of_isCartanHadamard hdim p ι hφ]
  have hcont_smul : Continuous (fun z : Metric.sphere (0 : F) 1 × ℝ ↦ z.2 • z.1.val) :=
    continuous_snd.smul (continuous_subtypeVal.comp continuous_fst)
  have hmeas_int : Measurable (fun z : Metric.sphere (0 : F) 1 × ℝ ↦
      ENNReal.ofReal (expJacobianDensity I M p z.2 (ι z.1) * z.2 ^ (Module.finrank ℝ E - 1)) *
        φ (riemannianExp I M p (z.2 • ι z.1))) := by
    have hjac : Continuous (fun z : Metric.sphere (0 : F) 1 × ℝ ↦
        expJacobianDensity I M p z.2 (ι z.1)) := by
      have heq : (fun z : Metric.sphere (0 : F) 1 × ℝ ↦ expJacobianDensity I M p z.2 (ι z.1)) =
          fun z ↦ expJacobianDensity I M p 1 (ι (z.2 • z.1.val)) := by
        ext z
        rw [map_smul, expJacobianDensity_def, expJacobianDensity_def, one_smul]
      rw [heq]
      exact (continuous_expJacobianDensity_comp p ι).comp hcont_smul
    have hpow : Continuous (fun z : Metric.sphere (0 : F) 1 × ℝ ↦
        z.2 ^ (Module.finrank ℝ E - 1)) :=
      continuous_snd.pow _
    have hφc : Measurable (fun z : Metric.sphere (0 : F) 1 × ℝ ↦
        φ (riemannianExp I M p (z.2 • ι z.1))) := by
      have heq : (fun z : Metric.sphere (0 : F) 1 × ℝ ↦
          φ (riemannianExp I M p (z.2 • ι z.1))) =
          fun z ↦ φ (riemannianExp I M p (ι (z.2 • z.1.val))) := by
        ext z
        rw [map_smul]
      rw [heq]
      exact hφ.comp (((contMDiff_riemannianExp_of_isCartanHadamard p).continuous.comp
        ι.continuous).comp hcont_smul).measurable
    exact (ENNReal.continuous_ofReal.measurable.comp (hjac.mul hpow).measurable).mul hφc
  exact lintegral_lintegral_swap hmeas_int.aemeasurable

/-- **Global Bochner polar integration (radius outer, sphere inner)** on a Cartan--Hadamard
manifold of dimension `n ≥ 1`: for any normed space `G`, any integrable function `f : M → G`, and
any linear isometry `ι : ℝⁿ ≃ₗᵢ[ℝ] T_p M`,
`∫ x, f x ∂vol_g = ∫ ρ in Ioi 0, ∫ ω ∈ S^{n-1}, (J_p(ρ, ι ω) * ρ^(n-1)) • f(exp_p(ρ • ι ω))`. -/
theorem integral_riemannianVolume_eq_polar_of_isCartanHadamard
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    (hdim : 1 ≤ Module.finrank ℝ E) (p : M)
    (ι : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₗᵢ[ℝ] TangentSpace I p)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : M → G} (hf : Integrable f (riemannianVolume I M)) :
    ∫ x, f x ∂riemannianVolume I M =
      ∫ ρ in Ioi (0 : ℝ),
        ∫ (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1),
          (expJacobianDensity I M p ρ (ι θ) * ρ ^ (Module.finrank ℝ E - 1)) •
            f (riemannianExp I M p (ρ • ι θ))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have : Nontrivial F :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let J : F → ℝ := fun x ↦ expJacobianDensity I M p 1 (ι x)
  let μ := (volume : Measure F).withDensity fun x ↦ ENNReal.ofReal (J x)
  have hJ_meas : Measurable J := (continuous_expJacobianDensity_comp p ι).measurable
  have hmap : Measure.map (fun x ↦ riemannianExp I M p (ι x)) μ = riemannianVolume I M :=
    map_withDensity_expJacobianDensity_riemannianExp p ι
  have hcont_Φ : Continuous (fun x : F ↦ riemannianExp I M p (ι x)) :=
    (contMDiff_riemannianExp_of_isCartanHadamard p).continuous.comp ι.continuous
  have hf_map : Integrable f (Measure.map (fun x ↦ riemannianExp I M p (ι x)) μ) :=
    hmap.symm ▸ hf
  have hcomp_int : Integrable (fun x : F ↦ f (riemannianExp I M p (ι x))) μ :=
    (integrable_map_measure hf_map.aestronglyMeasurable
      hcont_Φ.measurable.aemeasurable).mp hf_map
  have hsmul_int : Integrable (fun x : F ↦ J x • f (riemannianExp I M p (ι x))) volume := by
    have h1 := (integrable_withDensity_iff_integrable_smul' (μ := (volume : Measure F))
      (f := fun x ↦ ENNReal.ofReal (J x)) hJ_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp hcomp_int
    refine h1.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [J]
    rw [ENNReal.toReal_ofReal (expJacobianDensity_nonneg p 1 (ι x))]
  have hI : ∫ x, f x ∂riemannianVolume I M =
      ∫ x : F, J x • f (riemannianExp I M p (ι x)) ∂volume := by
    rw [← hmap, integral_map hcont_Φ.measurable.aemeasurable hf_map.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hJ_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [J]
    rw [ENNReal.toReal_ofReal (expJacobianDensity_nonneg p 1 (ι x))]
  rw [hI, TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hsmul_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ ?_
  rw [← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  have hdim_F : Module.finrank ℝ F = Module.finrank ℝ E := finrank_euclideanSpace_fin
  dsimp only [J]
  rw [hdim_F, smul_smul, mul_comm (ρ ^ _), map_smul, expJacobianDensity_def,
    expJacobianDensity_def, one_smul]

/-- Every geodesic sphere `{x : M | dist x p = r}` (`r : ℝ`) in a Cartan--Hadamard manifold of
dimension `n ≥ 1` has `riemannianVolume`-measure zero. -/
theorem riemannianVolume_sphere_eq_zero_of_isCartanHadamard
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    (hdim : 1 ≤ Module.finrank ℝ E) (p : M) (r : ℝ) :
    riemannianVolume I M (Metric.sphere p r) = 0 := by
  let ι : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₗᵢ[ℝ] TangentSpace I p :=
    tangentEquivEuclidean (I := I) p
  have hpol := lintegral_riemannianVolume_eq_polar_of_isCartanHadamard hdim p ι
    (φ := (Metric.sphere p r).indicator 1)
    (measurable_const.indicator isClosed_sphere.measurableSet)
  rw [lintegral_indicator_one isClosed_sphere.measurableSet] at hpol
  rw [hpol]
  refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun θ ↦ ?_)
  have hnot : ∀ᵐ ρ ∂volume.restrict (Ioi (0 : ℝ)), ρ ≠ r :=
    (volume.restrict (Ioi (0 : ℝ))).ae_ne r
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [hnot, ae_restrict_mem measurableSet_Ioi] with ρ hρ_ne hρ_pos
  have hdist : dist (riemannianExp I M p (ρ • ι θ)) p = ρ := by
    rw [dist_comm, dist_riemannianExp_eq_norm_of_isCartanHadamard p (ρ • ι θ),
      norm_smul, Real.norm_of_nonneg (le_of_lt hρ_pos), ι.norm_map,
      mem_sphere_zero_iff_norm.mp θ.property, mul_one]
  have hnotmem : riemannianExp I M p (ρ • ι θ) ∉ Metric.sphere p r := by
    simpa [mem_sphere, hdist] using hρ_ne
  simp [hnotmem]

/-- In a Cartan--Hadamard manifold of dimension `n ≥ 1`, every singleton `{p}` has
`riemannianVolume`-measure zero. -/
theorem riemannianVolume_singleton_eq_zero_of_isCartanHadamard
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    (hdim : 1 ≤ Module.finrank ℝ E) (p : M) :
    riemannianVolume I M ({p} : Set M) = 0 := by
  simpa only [Metric.sphere_zero] using
    riemannianVolume_sphere_eq_zero_of_isCartanHadamard hdim p 0

end PolarIntegration

/-! ### 4. Constant Nonpositive Curvature Jacobian Formulas and Concrete Witnesses -/

section ConstantCurvature

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsCartanHadamard I M] [IsRiemannianManifold I M]

/-- In a flat (`K ≡ 0`) Cartan--Hadamard manifold of dimension `n ≥ 1`, the radial area density
along a unit ray is `ρ^(n - 1)` for every `ρ > 0`. -/
theorem radialAreaDensity_eq_pow_of_hasConstantSectionalCurvature_zero
    (hdim : 1 ≤ Module.finrank ℝ E)
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) 0)
    (p : M) {u : TangentSpace I p} (hu : ‖u‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    radialAreaDensity I M p u ρ = ρ ^ (Module.finrank ℝ E - 1) := by
  have hrad := radialAreaDensity_eq_modelSine_pow_of_hasSectionalCurvatureAt hdim hu hρ
    (expDomain_eq_univ_of_isCartanHadamard (I := I) p ▸ Set.mem_univ _)
    (fun hk ↦ absurd hk (lt_irrefl 0))
    (fun t _ ↦ hK.hasSectionalCurvatureAt _)
  simpa only [modelSine_zero_left] using hrad

/-- In a flat (`K ≡ 0`) Cartan--Hadamard manifold of dimension `n ≥ 1`, the exponential Jacobian
density along a unit ray is identically `1` for every `ρ > 0`. -/
theorem expJacobianDensity_eq_one_of_hasConstantSectionalCurvature_zero
    (hdim : 1 ≤ Module.finrank ℝ E)
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) 0)
    (p : M) {u : TangentSpace I p} (hu : ‖u‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    expJacobianDensity I M p ρ u = 1 := by
  have hrad := radialAreaDensity_eq_pow_of_hasConstantSectionalCurvature_zero hdim hK p hu hρ
  rw [radialAreaDensity_eq_pow_mul_expJacobianDensity] at hrad
  exact mul_left_cancel₀ (pow_ne_zero _ hρ.ne') (hrad.trans (mul_one _).symm)

/-- In a Cartan--Hadamard manifold of dimension `n ≥ 1` and constant negative sectional curvature
`K ≡ -b` (`b > 0`), the radial area density along a unit ray is `(sinh(√b · ρ) / √b)^(n - 1)`. -/
theorem radialAreaDensity_eq_sinh_div_pow_of_hasConstantSectionalCurvature
    (hdim : 1 ≤ Module.finrank ℝ E) {b : ℝ} (hb : 0 < b)
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) (-b))
    (p : M) {u : TangentSpace I p} (hu : ‖u‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    radialAreaDensity I M p u ρ =
      (Real.sinh (Real.sqrt b * ρ) / Real.sqrt b) ^ (Module.finrank ℝ E - 1) := by
  have hrad := radialAreaDensity_eq_modelSine_pow_of_hasSectionalCurvatureAt hdim hu hρ
    (expDomain_eq_univ_of_isCartanHadamard (I := I) p ▸ Set.mem_univ _)
    (fun hk ↦ absurd hk (by linarith))
    (fun t _ ↦ hK.hasSectionalCurvatureAt _)
  simpa only [modelSine_of_neg (neg_lt_zero.mpr hb), neg_neg] using hrad

/-- In a Cartan--Hadamard manifold of dimension `n ≥ 1` and constant negative sectional curvature
`K ≡ -b` (`b > 0`), the exponential Jacobian density along a unit ray is
`(sinh(√b · ρ) / (√b · ρ))^(n - 1)`. -/
theorem expJacobianDensity_eq_sinh_div_pow_of_hasConstantSectionalCurvature
    (hdim : 1 ≤ Module.finrank ℝ E) {b : ℝ} (hb : 0 < b)
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) (-b))
    (p : M) {u : TangentSpace I p} (hu : ‖u‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    expJacobianDensity I M p ρ u =
      (Real.sinh (Real.sqrt b * ρ) / (Real.sqrt b * ρ)) ^ (Module.finrank ℝ E - 1) := by
  have hrad := radialAreaDensity_eq_sinh_div_pow_of_hasConstantSectionalCurvature hdim hb hK p hu hρ
  rw [radialAreaDensity_eq_pow_mul_expJacobianDensity] at hrad
  have hrhs : (Real.sinh (Real.sqrt b * ρ) / Real.sqrt b) ^ (Module.finrank ℝ E - 1) =
      ρ ^ (Module.finrank ℝ E - 1) *
        (Real.sinh (Real.sqrt b * ρ) / (Real.sqrt b * ρ)) ^ (Module.finrank ℝ E - 1) := by
    rw [← mul_pow]
    congr 1
    field_simp [hρ.ne']
  rw [hrhs] at hrad
  exact mul_left_cancel₀ (pow_ne_zero _ hρ.ne') hrad

/-- **Exterior radial integral in constant nonpositive curvature:** on a Cartan--Hadamard
manifold of dimension `n ≥ 1` with constant sectional curvature `K ≡ -b` (`b ≥ 0`), integrating a
measurable radial function `x ↦ ψ (dist x p)` over `M \ closedBall p R` (`R ≥ 0`) yields
`σ_{S^{n-1}}(S^{n-1}) * ∫⁻ ρ in Ioi R, ψ ρ * ENNReal.ofReal (modelSine (-b) ρ ^ (n - 1))`. -/
theorem lintegral_compl_closedBall_radial_of_hasConstantSectionalCurvature
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    (hdim : 1 ≤ Module.finrank ℝ E) {b : ℝ} (hb : 0 ≤ b)
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) (-b))
    (p : M) {R : ℝ} (hR : 0 ≤ R) {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ x in (Metric.closedBall p R)ᶜ, ψ (dist x p) ∂riemannianVolume I M =
      (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere Set.univ *
        ∫⁻ ρ in Ioi R,
          ψ ρ * ENNReal.ofReal (modelSine (-b) ρ ^ (Module.finrank ℝ E - 1)) ∂volume := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have : Nontrivial F :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let ι : F ≃ₗᵢ[ℝ] TangentSpace I p := tangentEquivEuclidean (I := I) p
  let s : Set M := (Metric.closedBall p R)ᶜ
  have hs_meas : MeasurableSet s := Metric.isClosed_closedBall.measurableSet.compl
  let φ : M → ℝ≥0∞ := s.indicator fun x ↦ ψ (dist x p)
  have hφ_meas : Measurable φ :=
    (hψ.comp (continuous_dist.comp (continuous_id.prodMk continuous_const)).measurable).indicator
      hs_meas
  have hpol := lintegral_riemannianVolume_eq_polar_Ioi_of_isCartanHadamard hdim p ι hφ_meas
  rw [← lintegral_indicator hs_meas]
  change ∫⁻ x, φ x ∂riemannianVolume I M = _
  rw [hpol]
  have hcongr_Ioi :
      (∫⁻ ρ in Ioi (0 : ℝ),
        ∫⁻ (θ : Metric.sphere (0 : F) 1),
          ENNReal.ofReal (expJacobianDensity I M p ρ (ι θ) * ρ ^ (Module.finrank ℝ E - 1)) *
            φ (riemannianExp I M p (ρ • ι θ)) ∂volume.toSphere ∂volume) =
      ∫⁻ ρ in Ioi (0 : ℝ),
        (Ioi R).indicator (fun r ↦ (volume : Measure F).toSphere Set.univ *
          (ψ r * ENNReal.ofReal (modelSine (-b) r ^ (Module.finrank ℝ E - 1)))) ρ ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
    have hρ_pos : 0 < ρ := hρ
    by_cases hRρ : R < ρ
    · rw [indicator_of_mem (mem_Ioi.mpr hRρ)]
      have hconst : ∀ θ : Metric.sphere (0 : F) 1,
          ENNReal.ofReal (expJacobianDensity I M p ρ (ι θ) * ρ ^ (Module.finrank ℝ E - 1)) *
            φ (riemannianExp I M p (ρ • ι θ)) =
          ψ ρ * ENNReal.ofReal (modelSine (-b) ρ ^ (Module.finrank ℝ E - 1)) := fun θ ↦ by
        have hu : ‖ι θ‖ = 1 := by
          rw [ι.norm_map, mem_sphere_zero_iff_norm.mp θ.property]
        have hdist : dist (riemannianExp I M p (ρ • ι θ)) p = ρ := by
          rw [dist_comm, dist_riemannianExp_eq_norm_of_isCartanHadamard p (ρ • ι θ),
            norm_smul, Real.norm_of_nonneg hρ_pos.le, hu, mul_one]
        have hmem : riemannianExp I M p (ρ • ι θ) ∈ s := by
          simpa [s, Metric.mem_closedBall, hdist] using hRρ
        have hrad := radialAreaDensity_eq_modelSine_pow_of_hasSectionalCurvatureAt hdim hu hρ_pos
          (expDomain_eq_univ_of_isCartanHadamard (I := I) p ▸ Set.mem_univ _)
          (fun hk ↦ absurd hk (by linarith))
          (fun _ _ ↦ hK.hasSectionalCurvatureAt _)
        rw [radialAreaDensity_eq_pow_mul_expJacobianDensity, mul_comm (ρ ^ _)] at hrad
        dsimp only [φ]
        rw [indicator_of_mem hmem, hdist, hrad, mul_comm]
      simp_rw [hconst, lintegral_const, mul_comm _ (volume.toSphere Set.univ)]
    · rw [indicator_of_notMem (by simpa [mem_Ioi] using hRρ)]
      have hzero : ∀ θ : Metric.sphere (0 : F) 1,
          ENNReal.ofReal (expJacobianDensity I M p ρ (ι θ) * ρ ^ (Module.finrank ℝ E - 1)) *
            φ (riemannianExp I M p (ρ • ι θ)) = 0 := fun θ ↦ by
        have hu : ‖ι θ‖ = 1 := by
          rw [ι.norm_map, mem_sphere_zero_iff_norm.mp θ.property]
        have hdist : dist (riemannianExp I M p (ρ • ι θ)) p = ρ := by
          rw [dist_comm, dist_riemannianExp_eq_norm_of_isCartanHadamard p (ρ • ι θ),
            norm_smul, Real.norm_of_nonneg hρ_pos.le, hu, mul_one]
        have hnotmem : riemannianExp I M p (ρ • ι θ) ∉ s := by
          simpa [s, Metric.mem_closedBall, hdist] using hRρ
        dsimp only [φ]
        rw [indicator_of_notMem hnotmem, mul_zero]
      simp_rw [hzero, lintegral_zero]
  have hmeas_mul : Measurable fun ρ : ℝ ↦
      ψ ρ * ENNReal.ofReal (modelSine (-b) ρ ^ (Module.finrank ℝ E - 1)) :=
    hψ.mul (ENNReal.continuous_ofReal.measurable.comp
      ((continuous_modelSine (-b)).measurable.pow_const _))
  rw [hcongr_Ioi, lintegral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_left hR,
    lintegral_const_mul _ hmeas_mul]

end ConstantCurvature

section ConcreteWitnesses

/-- Euclidean space `ℝ^(d + 1)` is a Cartan--Hadamard manifold for every `d : ℕ`. -/
instance isCartanHadamard_euclideanSpace (d : ℕ) :
    IsCartanHadamard 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
      (EuclideanSpace ℝ (Fin (d + 1))) where
  complete := inferInstance
  simplyConnected := SimplyConnectedSpace.ofContractible _
  sectionalCurvature_nonpos q u w huw := by
    rw [(hasConstantSectionalCurvature_euclideanSpace d).hasSectionalCurvatureAt q
      |>.sectionalCurvature_eq u w huw]

/-- **Concrete flat Cartan--Hadamard witness:** for every `d : ℕ`, `EuclideanSpace ℝ (Fin (d + 1))`
is a nontrivial `(d + 1)`-dimensional Cartan--Hadamard manifold of constant sectional curvature `0`.
-/
theorem euclideanSpace_cartanHadamard_witness (d : ℕ) :
    IsCartanHadamard 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) (EuclideanSpace ℝ (Fin (d + 1))) ∧
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
      (EuclideanSpace ℝ (Fin (d + 1)))).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))) 0 ∧
    Nontrivial (EuclideanSpace ℝ (Fin (d + 1))) :=
  ⟨inferInstance, hasConstantSectionalCurvature_euclideanSpace d,
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)⟩

/-- **Concrete hyperboloid Cartan--Hadamard witness:** for every `m : ℕ`,
`TauCeti.Mostow.HypSpace m` with its Riemannian metric distance is a nontrivial
`(m + 1)`-dimensional Cartan--Hadamard manifold of constant sectional curvature `-1`. -/
theorem isCartanHadamard_hypSpace (m : ℕ) :
    let _ : MetricSpace (TauCeti.Mostow.HypSpace m) :=
      MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m)
    IsCartanHadamard (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m) ∧
    (leviCivitaConnection (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m)).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓡 (m + 1))) (-1) ∧
    Nontrivial (TauCeti.Mostow.HypSpace m) := by
  let _ : MetricSpace (TauCeti.Mostow.HypSpace m) :=
    MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m)
  have hcomp : CompleteSpace (TauCeti.Mostow.HypSpace m) :=
    TauCeti.Mostow.hypSpace_completeSpace_of_riemannianMetric m
  have hcurv := TauCeti.Mostow.hypSpace_hasConstantSectionalCurvature m
  have hne : Nontrivial (TauCeti.Mostow.HypSpace m) :=
    ⟨⟨WithMetric.toWithMetric (TauCeti.Mostow.hypMetric m) 0,
      WithMetric.toWithMetric (TauCeti.Mostow.hypMetric m) (EuclideanSpace.single 0 1),
      fun h ↦ by
        have h' := congrArg WithMetric.ofWithMetric h
        have h0 : (0 : EuclideanSpace ℝ (Fin (m + 1))) ≠ EuclideanSpace.single 0 1 := by
          intro heq
          have := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦ v 0) heq
          simp at this
        exact h0 h'⟩⟩
  refine ⟨⟨hcomp, inferInstance, fun q u w huw ↦ ?_⟩, hcurv, hne⟩
  rw [(hcurv.hasSectionalCurvatureAt q).sectionalCurvature_eq u w huw]
  norm_num

/-- **Concrete upper half-space Cartan--Hadamard witness (`b = 1`):** for every `d : ℕ`,
`UpperHalfSpace (EuclideanSpace ℝ (Fin d))` with its hyperbolic metric distance is a nontrivial
`(d + 1)`-dimensional Cartan--Hadamard manifold of constant sectional curvature `-1`. -/
theorem isCartanHadamard_upperHalfSpace (d : ℕ) :
    let F := WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)
    let _ : MetricSpace (UpperHalfSpace (EuclideanSpace ℝ (Fin d))) :=
      MetricSpace.ofRiemannianMetric 𝓘(ℝ, F) (UpperHalfSpace (EuclideanSpace ℝ (Fin d)))
    IsCartanHadamard 𝓘(ℝ, F) (UpperHalfSpace (EuclideanSpace ℝ (Fin d))) ∧
    (leviCivitaConnection 𝓘(ℝ, F)
      (UpperHalfSpace (EuclideanSpace ℝ (Fin d)))).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, F)) (-1) ∧
    Nontrivial (UpperHalfSpace (EuclideanSpace ℝ (Fin d))) := by
  let F := WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)
  let _ : MetricSpace (UpperHalfSpace (EuclideanSpace ℝ (Fin d))) :=
    MetricSpace.ofRiemannianMetric 𝓘(ℝ, F) (UpperHalfSpace (EuclideanSpace ℝ (Fin d)))
  have hcomp : CompleteSpace (UpperHalfSpace (EuclideanSpace ℝ (Fin d))) :=
    UpperHalfSpace.completeSpace_of_riemannianMetric
  have hsc : SimplyConnectedSpace (UpperHalfSpace (EuclideanSpace ℝ (Fin d))) :=
    SimplyConnectedSpace.ofContractible _
  have hcurv := UpperHalfSpace.hasConstantSectionalCurvature (E := EuclideanSpace ℝ (Fin d))
  have hne : Nontrivial (UpperHalfSpace (EuclideanSpace ℝ (Fin d))) :=
    ⟨⟨UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) (by norm_num),
      UpperHalfSpace.mk (WithLp.toLp 2 (0, 2)) (by norm_num),
      fun h ↦ by
        have h12 := congrArg UpperHalfSpace.height h
        rw [UpperHalfSpace.height_mk, UpperHalfSpace.height_mk] at h12
        norm_num at h12⟩⟩
  refine ⟨⟨hcomp, hsc, fun q u w huw ↦ ?_⟩, hcurv, hne⟩
  rw [(hcurv.hasSectionalCurvatureAt q).sectionalCurvature_eq u w huw]
  norm_num

/-- **Concrete rescaled hyperbolic Cartan--Hadamard witness (`-b`, `b > 0`):** for every `d : ℕ`
and `b > 0`, `WithMetric (hyperbolicModelMetric d (neg_lt_zero.mpr hb))` is a nontrivial
`(d + 1)`-dimensional Cartan--Hadamard manifold of constant sectional curvature `-b`. -/
theorem isCartanHadamard_hyperbolicModel (d : ℕ) {b : ℝ} (hb : 0 < b) :
    let F := WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)
    let gH := hyperbolicModelMetric d (neg_lt_zero.mpr hb)
    let N := WithMetric gH
    let _ : MetricSpace N :=
      let _ : T3Space N := (WithMetric.homeomorph gH).isEmbedding.t3Space
      let _ : PreconnectedSpace N :=
        DenseRange.preconnectedSpace (WithMetric.homeomorph gH).symm.surjective.denseRange
          (WithMetric.homeomorph gH).symm.continuous
      MetricSpace.ofRiemannianMetric 𝓘(ℝ, F) N
    Module.finrank ℝ F = d + 1 ∧
    IsCartanHadamard 𝓘(ℝ, F) N ∧
    (leviCivitaConnection 𝓘(ℝ, F) N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, F)) (-b) ∧
    Nontrivial N := by
  let F := WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)
  let gH := hyperbolicModelMetric d (neg_lt_zero.mpr hb)
  let N := WithMetric gH
  have hdim : Module.finrank ℝ F = d + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d) × ℝ)).finrank_eq,
      Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  have hT3 : T3Space N := (WithMetric.homeomorph gH).isEmbedding.t3Space
  have hPre : PreconnectedSpace N :=
    DenseRange.preconnectedSpace (WithMetric.homeomorph gH).symm.surjective.denseRange
      (WithMetric.homeomorph gH).symm.continuous
  have hcontract : ContractibleSpace N := (WithMetric.homeomorph gH).contractibleSpace
  let _ : MetricSpace N := MetricSpace.ofRiemannianMetric 𝓘(ℝ, F) N
  let _ : RiemannianBundle (fun x : UpperHalfSpace (EuclideanSpace ℝ (Fin d)) ↦
      TangentSpace 𝓘(ℝ, F) x) := ⟨gH.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F
      (fun x : UpperHalfSpace (EuclideanSpace ℝ (Fin d)) ↦ TangentSpace 𝓘(ℝ, F) x) :=
    Bundle.instIsContMDiffRiemannianBundle gH
  let _ : IsContinuousRiemannianBundle F
      (fun x : UpperHalfSpace (EuclideanSpace ℝ (Fin d)) ↦ TangentSpace 𝓘(ℝ, F) x) :=
    Bundle.instIsContinuousRiemannianBundle gH.toContinuousRiemannianMetric
  let Φ : RiemannianIsometry 𝓘(ℝ, F) 𝓘(ℝ, F) N (UpperHalfSpace (EuclideanSpace ℝ (Fin d))) :=
    { toDiffeomorph := WithMetric.diffeomorph gH ∞
      inner_mfderiv' := fun x v w ↦ by
        rw [show ⇑(WithMetric.diffeomorph gH ∞) = WithMetric.ofWithMetric from
          WithMetric.coe_diffeomorph ∞, WithMetric.inner_def]
        rfl }
  have hcomp : CompleteSpace N := by
    let _ : MetricSpace (UpperHalfSpace (EuclideanSpace ℝ (Fin d))) :=
      MetricSpace.ofRiemannianMetric 𝓘(ℝ, F) (UpperHalfSpace (EuclideanSpace ℝ (Fin d)))
    exact (IsometryClass.toIsometryEquiv Φ).completeSpace_iff.2
      (completeSpace_hyperbolicModel d (neg_lt_zero.mpr hb))
  have hsc : SimplyConnectedSpace N := SimplyConnectedSpace.ofContractible N
  have hcurv : (leviCivitaConnection 𝓘(ℝ, F) N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, F)) (-b) :=
    (Φ.hasConstantSectionalCurvature_iff (-b)).1
      (hasConstantSectionalCurvature_hyperbolicModel d (neg_lt_zero.mpr hb))
  have hne : Nontrivial N :=
    ⟨⟨WithMetric.toWithMetric gH (UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) (by norm_num)),
      WithMetric.toWithMetric gH (UpperHalfSpace.mk (WithLp.toLp 2 (0, 2)) (by norm_num)),
      fun h ↦ by
        have h12 := congrArg (fun z : N ↦ UpperHalfSpace.height z.ofWithMetric) h
        dsimp only [WithMetric.ofWithMetric_toWithMetric] at h12
        rw [UpperHalfSpace.height_mk, UpperHalfSpace.height_mk] at h12
        norm_num at h12⟩⟩
  refine ⟨hdim, ⟨hcomp, hsc, fun q u w huw ↦ ?_⟩, hcurv, hne⟩
  rw [(hcurv.hasSectionalCurvatureAt q).sectionalCurvature_eq u w huw]
  linarith

end ConcreteWitnesses

end TauCeti.Manifold

end

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.ParallelTransport
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Bounds
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Family
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.OperatorTrace
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.RicciBounds
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Trace
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import PaperLib.Geometry.Riemannian.SpaceForm
import PaperLib.Geometry.Riemannian.SphericalRigidity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Metric.Basic
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Metric.Jets
import TauCeti.Geometry.Manifold.Riemannian.Lichnerowicz.Equality
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Surface
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization

/-!
# Obata's Sphere Rigidity and the Lichnerowicz–Obata Eigenvalue Rigidity Theorem

Formalizes Obata's Hessian sphere rigidity theorem (Obata 1962), the Lichnerowicz–Obata
first-eigenvalue rigidity theorem (Lichnerowicz 1958; Obata 1962), and the two-dimensional
constant-scalar-curvature eigenfunction characterization (Bishop–Goldberg 1966) on compact,
connected, boundaryless smooth Riemannian `n`-manifolds (`2 ≤ n`), under standard Lean axioms,
together with a private `S² ⊂ ℝ³` realization and sharpness witnesses on `ℝ²` and `ℝ`.

## Main declarations

* `TauCeti.Manifold.exists_max_min_eq_neg_of_hessian_eq`: Obata energy conservation and extrema.
* `TauCeti.Manifold.apply_riemannianExp_eq_cos_norm_of_hessian_eq`,
  `TauCeti.Manifold.inner_mfderiv_riemannianExp_of_hessian_eq`,
  `TauCeti.Manifold.hasSectionalCurvatureAt_on_ball_of_hessian_eq`,
  `TauCeti.Manifold.exists_antipode_and_hasSectionalCurvatureAt_of_hessian_eq`: radial cosine law,
  pullback metric, normal hemisphere, and antipode.
* `TauCeti.Manifold.exists_riemannianIsometry_sphereRoundMetricOfRadius_of_hessian_eq`,
  `TauCeti.Manifold.exists_riemannianIsometry_sphereRoundMetricOfRadius_of_laplaceBeltrami_eq`,
  `TauCeti.Manifold.exists_sphereIsometry_of_finrank_eq_two_of_eigenfunction`: Obata,
  Lichnerowicz–Obata, and Bishop–Goldberg spherical rigidity theorems.
* `Riemannian.euclideanPlane_coordZero_hessian_eq_zero_not_compactSpace`,
  `Riemannian.real_cos_hessian_eq_neg_not_compactSpace`: `ℝ²` and `ℝ` sharpness witnesses.

## References

* M. Obata, J. Math. Soc. Japan 14 (1962), 333–340; A. Lichnerowicz, Dunod, Paris, 1958;
  R. L. Bishop and S. I. Goldberg, Bull. Amer. Math. Soc. 72 (1966), 122–124;
  I. Chavel, *Eigenvalues in Riemannian Geometry*, Elsevier, 1984.
* Absos Ali Shaikh, Chandan Kumar Mondal, *Some results on $\eta$-Ricci Soliton and gradient
  $\rho$-Einstein soliton in a complete Riemannian manifold*, arXiv:1808.04789 (2018) (source
  licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative Filter Function Manifold Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal EuclideanSpace Gradient InnerProductSpace Manifold
  RealInnerProductSpace TauCeti Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. First Integral, Extremal Symmetry, and Normalization -/

section Helpers

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private def tCastIso {q₁ q₂ : M} (hq : q₁ = q₂) :
    TangentSpace I q₁ ≃ₗᵢ[ℝ] TangentSpace I q₂ := by subst hq; exact LinearIsometryEquiv.refl ℝ _

private theorem tCastIso_apply {q₁ q₂ : M} (hq : q₁ = q₂) (u : TangentSpace I q₁) :
    tCastIso (I := I) hq u = u := by subst hq; rfl

private theorem isLocalRiemannianIsometry_subtypeVal_open (U : Opens M) :
    IsLocalRiemannianIsometry I I (Subtype.val : U → M) :=
  ⟨contMDiff_subtypeVal,
    fun x ↦ ⟨tangentSpaceOpenEquiv (I := I) x, (mfderiv_subtype_val x).symm⟩,
    fun x _ _ ↦ by rw [mfderiv_subtype_val, inner_tangentSpace_open]; rfl⟩

end

private theorem norm_inv_smul_unit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {v : V} (hv : 0 < ‖v‖) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv.le), inv_mul_cancel₀ hv.ne']

private theorem norm_cos_sin_unit {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {v w : V} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : ⟪v, w⟫_ℝ = 0)
    (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) : ‖a • v + b • w‖ = 1 :=
  (sq_eq_one_iff.mp <| by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      real_inner_smul_left, real_inner_smul_right, hvw, hv, hw]
    simp only [mul_one, mul_zero, add_zero, sq_abs]; nlinarith).resolve_right
    (by linarith [norm_nonneg (a • v + b • w)])

end Helpers

section CurvatureTransfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem hasSectionalCurvatureAt_iff_of_isLocalRiemannianIsometry
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    {g : M → N} (hg : IsLocalRiemannianIsometry I J g) (x : M) (k : ℝ) :
    (leviCivitaConnection J N).HasSectionalCurvatureAt
        (isMetricCompatible_leviCivitaConnection J) (g x) k ↔
      (leviCivitaConnection I M).HasSectionalCurvatureAt
        (isMetricCompatible_leviCivitaConnection I) x k := by
  obtain ⟨e0, he0⟩ := hg.exists_linearIsometryEquiv_eq_mfderiv x; let e := e0.toLinearEquiv
  have he (u : TangentSpace I x) : e u = mfderiv I J g x u := he0 u
  have hli (u v : TangentSpace I x) :
      LinearIndependent ℝ ![e u, e v] ↔ LinearIndependent ℝ ![u, v] := by
    rw [← show e ∘ ![u, v] = ![e u, e v] by ext i; fin_cases i <;> simp]
    exact e.toLinearMap.linearIndependent_iff (LinearEquiv.ker e)
  rw [CovariantDerivative.hasSectionalCurvatureAt_iff,
    CovariantDerivative.hasSectionalCurvatureAt_iff]
  refine ⟨fun h u v huv ↦ ?_, fun h u' v' huv ↦ ?_⟩
  · rw [← hg.sectionalCurvature_mfderiv, ← he, ← he]; exact h _ _ ((hli u v).2 huv)
  · obtain ⟨u, rfl⟩ := e.surjective u'; obtain ⟨v, rfl⟩ := e.surjective v'
    rw [he, he, hg.sectionalCurvature_mfderiv]; exact h u v ((hli u v).1 huv)

end CurvatureTransfer

section ConservationAndExtrema

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem mfderiv_norm_sq_mgradient_add_mul_sq_eq_zero {k : ℝ} {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hhess : ∀ (x : M) (v w : TangentSpace I x), hessian I u x v w = -k * u x * ⟪v, w⟫_ℝ)
    (x : M) : mfderiv I 𝓘(ℝ) (fun y ↦ ‖mgradient I u y‖ ^ 2 + k * u y ^ 2) x = 0 := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hGu : MDiffAt (T% (mgradient I u)) x :=
    (contMDiff_mgradient (n := (∞ : ℕ∞ω)) (by simpa using hu) x).mdifferentiableAt (by simp)
  let g₁ : M → ℝ := fun y ↦ ⟪mgradient I u y, mgradient I u y⟫_ℝ
  let g₂ : M → ℝ := (fun _ ↦ k) * (u * u)
  have hg₁ : MDiffAt g₁ x := (contMDiff_inner_mgradient (n := (∞ : ℕ∞ω))
    (by simpa using hu) (by simpa using hu) x).mdifferentiableAt (by simp)
  have hu_md : MDiffAt u x := (hu x).mdifferentiableAt (by simp)
  ext v; change mvfderiv I (fun y ↦ ‖mgradient I u y‖ ^ 2 + k * u y ^ 2) x v = 0
  rw [show (fun y ↦ ‖mgradient I u y‖ ^ 2 + k * u y ^ 2) = g₁ + g₂ from
      funext fun y ↦ by dsimp [g₁, g₂]; rw [real_inner_self_eq_norm_sq]; ring,
    mvfderiv_add hg₁ (mdifferentiableAt_const.mul (hu_md.mul hu_md))]
  have hm := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
    (FiberBundle.extend E v) hGu hGu
  simp only [FiberBundle.extend_apply_self] at hm
  rw [leviCivitaConnection_mgradient_of_hessian_eq_mul_inner (hhess x) v, real_inner_smul_left,
    real_inner_smul_right, inner_mgradient_right, inner_mgradient] at hm
  have hm2 : mvfderiv I g₂ x v = k * (mvfderiv I u x v * u x + u x * mvfderiv I u x v) := by
    dsimp [g₂]; rw [mvfderiv_mul mdifferentiableAt_const (hu_md.mul hu_md), mvfderiv_const,
      smul_zero, add_zero, mvfderiv_mul hu_md hu_md]
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  change mvfderiv I g₁ x v + mvfderiv I g₂ x v = 0; rw [hm, hm2]; ring

/-- **Obata energy gradient vanishing**: if `u : M → ℝ` is smooth and `Hess u = -k u g`, then
`mgradient I (fun x ↦ ‖mgradient I u x‖ ^ 2 + k * u x ^ 2) = 0`. -/
theorem mgradient_norm_sq_add_mul_sq_eq_zero_of_hessian_eq {k : ℝ} {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hhess : ∀ (x : M) (v w : TangentSpace I x), hessian I u x v w = -k * u x * ⟪v, w⟫_ℝ) :
    mgradient I (fun x ↦ ‖mgradient I u x‖ ^ 2 + k * u x ^ 2) = 0 :=
  funext fun x ↦ by
    rw [Pi.zero_apply, mgradient_eq_zero_iff]
    exact mfderiv_norm_sq_mgradient_add_mul_sq_eq_zero hu hhess x

/-- **Obata energy conservation**: on a preconnected smooth Riemannian manifold, any smooth solution
`u : M → ℝ` of `Hess u = -k u g` has constant energy `‖∇u(x)‖² + k * u(x)²`. -/
theorem norm_sq_mgradient_add_mul_sq_eq_of_hessian_eq [PreconnectedSpace M] {k : ℝ} {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hhess : ∀ (x : M) (v w : TangentSpace I x), hessian I u x v w = -k * u x * ⟪v, w⟫_ℝ)
    (x y : M) : ‖mgradient I u x‖ ^ 2 + k * u x ^ 2 = ‖mgradient I u y‖ ^ 2 + k * u y ^ 2 := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hE_sm : ContMDiff I 𝓘(ℝ) ∞ (fun z ↦ ‖mgradient I u z‖ ^ 2 + k * u z ^ 2) := by
    rw [show (fun z ↦ ‖mgradient I u z‖ ^ 2 + k * u z ^ 2) =
        fun z ↦ ⟪mgradient I u z, mgradient I u z⟫_ℝ + k * u z ^ 2 from
      funext fun z ↦ by rw [real_inner_self_eq_norm_sq]]
    exact (contMDiff_inner_mgradient (n := (∞ : ℕ∞ω))
      (by simpa using hu) (by simpa using hu)).add (contMDiff_const.mul (hu.pow 2))
  exact (hE_sm.mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero
    (mfderiv_norm_sq_mgradient_add_mul_sq_eq_zero hu hhess) x y

private theorem mgradient_eq_zero_of_forall_le [I.Boundaryless] [T2Space M]
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) {p : M} (hmax : ∀ x : M, u x ≤ u p) :
    mgradient I u p = 0 := by
  refine ext_inner_right ℝ fun v ↦ ?_; rw [inner_zero_left, inner_mgradient]
  let φ : ℝ → ℝ := fun t ↦ u (riemannianExp I M p (t • v))
  have hloc : IsLocalMax φ 0 := Eventually.of_forall fun t ↦ by
    dsimp [φ]; rw [zero_smul, riemannianExp_zero]; exact hmax _
  have hγ := hasMFDerivAt_curveVelocity
    ((contMDiffAt_riemannianExp_smul_zero (I := I) p v).mdifferentiableAt (by simp))
  rw [curveVelocity_riemannianExp_smul_zero] at hγ
  have h0 : riemannianExp I M p ((0 : ℝ) • v) = p := by simp
  have heq : mvfderiv I u (riemannianExp I M p ((0 : ℝ) • v)) (tCastIso h0.symm v) =
      mvfderiv I u p v := by
    generalize hq : riemannianExp I M p ((0 : ℝ) • v) = q at h0 ⊢; subst h0; rfl
  rw [tCastIso_apply] at heq
  exact hloc.hasDerivAt_eq_zero
    ((hasDerivAt_comp_curve ((hu _).mdifferentiableAt (by simp)) hγ).congr_deriv heq)

/-- **Obata extremal symmetry**: on a compact, connected, boundaryless, Hausdorff smooth Riemannian
manifold with `k > 0`, any non-constant smooth solution `u` of `Hess u = -k u g` attains a global
maximum `u p > 0` and global minimum `u q = -u p < 0` with `∇u(p) = 0`, `∇u(q) = 0`, and
`‖∇u(x)‖² + k * u(x)² = k * u(p)²` everywhere. -/
theorem exists_max_min_eq_neg_of_hessian_eq [I.Boundaryless] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] {k : ℝ} (hk : 0 < k) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hnc : ∃ x y : M, u x ≠ u y)
    (hhess : ∀ (x : M) (v w : TangentSpace I x), hessian I u x v w = -k * u x * ⟪v, w⟫_ℝ) :
    ∃ p q : M, (∀ x : M, u q ≤ u x ∧ u x ≤ u p) ∧ mgradient I u p = 0 ∧ mgradient I u q = 0 ∧
      0 < u p ∧ u q = -u p ∧ ∀ x : M, ‖mgradient I u x‖ ^ 2 + k * u x ^ 2 = k * u p ^ 2 := by
  have _ : Nonempty M := ‹ConnectedSpace M›.toNonempty
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hu.continuous.continuousOn
  obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMinOn univ_nonempty hu.continuous.continuousOn
  have hp_le (x : M) : u x ≤ u p := hp (mem_univ x)
  have hq_le (x : M) : u q ≤ u x := hq (mem_univ x)
  have hgp := mgradient_eq_zero_of_forall_le hu hp_le
  have hgq : mgradient I u q = 0 := by
    have hneg : mgradient I (-u) q = 0 :=
      mgradient_eq_zero_of_forall_le hu.neg fun x ↦ neg_le_neg (hq_le x)
    rwa [mgradient_neg, neg_eq_zero] at hneg
  have hE (x : M) : ‖mgradient I u x‖ ^ 2 + k * u x ^ 2 = k * u p ^ 2 := by
    have h := norm_sq_mgradient_add_mul_sq_eq_of_hessian_eq hu hhess x p
    rwa [hgp, norm_zero, zero_pow two_ne_zero, zero_add] at h
  have hsq : u q ^ 2 = u p ^ 2 := mul_left_cancel₀ hk.ne' <| by
    have hEq := hE q; rwa [hgq, norm_zero, zero_pow two_ne_zero, zero_add] at hEq
  have hne_pq : u q ≠ u p := fun heq ↦ by
    obtain ⟨x, y, hxy⟩ := hnc
    exact hxy (le_antisymm ((hp_le x).trans (heq ▸ hq_le y)) ((hp_le y).trans (heq ▸ hq_le x)))
  have hq_eq : u q = -u p := (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left hne_pq
  exact ⟨p, q, fun x ↦ ⟨hq_le x, hp_le x⟩, hgp, hgq, by linarith [lt_of_le_of_ne (hq_le p) hne_pq],
    hq_eq, hE⟩

end ConservationAndExtrema

/-! ### 2. Radial Cosine Law and Parallelized Gradient Vector Field -/

section RadialODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem isGeodesicCurve_expRay (p : M) (v : TangentSpace I p) :
    IsGeodesicCurve I (fun t : ℝ ↦ riemannianExp I M p (t • v)) :=
  isGeodesicCurveOn_univ.mp
    ((isGeodesicCurveOnFrom_maximalGeodesic_univ_of_compactSpace (I := I) p v).isGeodesicCurveOn
      |>.congr fun t _ ↦ riemannianExp_smul p v t)

private theorem norm_curveVelocity_expRay (p : M) (v : TangentSpace I p) (t : ℝ) :
    ‖curveVelocity I (fun s : ℝ ↦ riemannianExp I M p (s • v)) t‖ = ‖v‖ := by
  have h0 : riemannianExp I M p ((0 : ℝ) • v) = p := by simp
  have hv' : ∀ (q : M) (hq : q = p) (u : TangentSpace I q), (u : E) = (v : E) → ‖u‖ = ‖v‖ := by
    rintro q rfl u rfl; rfl
  exact ((isGeodesicCurve_expRay (I := I) p v).norm_curveVelocity_eq t 0).trans <| by
    rw [curveVelocity_riemannianExp_smul_zero]; exact hv' _ h0 _ rfl

private theorem alongCurve_mgradient_expRay {k : ℝ} {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hhess : ∀ (x : M) (u w : TangentSpace I x), hessian I f x u w = -k * f x * ⟪u, w⟫_ℝ)
    (p : M) (v : TangentSpace I p) (s : ℝ) :
    let γ : ℝ → M := fun r ↦ riemannianExp I M p (r • v)
    alongCurve (leviCivitaConnection I M) γ (fun r ↦ mgradient I f (γ r)) s =
      (-k * f (γ s)) • curveVelocity I γ s := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  dsimp only; let γ : ℝ → M := fun r ↦ riemannianExp I M p (r • v)
  rw [alongCurve_pullback (leviCivitaConnection I M) γ (mgradient I f)
      (hasMFDerivAt_curveVelocity
        (((isGeodesicCurve_expRay p v).contMDiff_infty s).mdifferentiableAt (by simp)))
      ((contMDiff_mgradient (n := (∞ : ℕ∞ω)) (by simpa using hf) (γ s)).mdifferentiableAt
        (by simp)),
    leviCivitaConnection_mgradient_of_hessian_eq_mul_inner (hhess _)]

/-- **Obata radial cosine law**: if `f : M → ℝ` is smooth on a compact boundaryless Riemannian
manifold with `f p = 1`, `mgradient I f p = 0`, and `Hess f = -k f g` (`k > 0`), then along every
unit-speed radial geodesic, `f(exp_p(t • v)) = Real.cos (Real.sqrt k * t)` for all `t : ℝ`. -/
theorem apply_riemannianExp_smul_eq_cos_of_hessian_eq {k : ℝ} (hk : 0 < k) {p : M} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfp : f p = 1) (hgp : mgradient I f p = 0)
    (hhess : ∀ (x : M) (u w : TangentSpace I x), hessian I f x u w = -k * f x * ⟪u, w⟫_ℝ)
    {v : TangentSpace I p} (hv : ‖v‖ = 1) (t : ℝ) :
    f (riemannianExp I M p (t • v)) = Real.cos (Real.sqrt k * t) := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let γ : ℝ → M := fun s ↦ riemannianExp I M p (s • v)
  have hγ_geo := isGeodesicCurve_expRay p v; have hγ_sm := hγ_geo.contMDiff_infty
  let φ : ℝ → ℝ := fun s ↦ f (γ s)
  let φ' : ℝ → ℝ := fun s ↦ ⟪mgradient I f (γ s), curveVelocity I γ s⟫_ℝ
  have hφ_d (s : ℝ) : HasDerivAt φ (φ' s) s :=
    (hasDerivAt_comp_curve ((hf (γ s)).mdifferentiableAt (by simp))
      (hasMFDerivAt_curveVelocity ((hγ_sm s).mdifferentiableAt (by simp)))).congr_deriv
      (by rw [← inner_mgradient])
  have hφ'_d (s : ℝ) : HasDerivAt φ' (-k * φ s) s := by
    have hV := differentiableAt_sectionCoord γ (fun r ↦ mgradient I f (γ r))
      (((contMDiff_mgradient (n := (∞ : ℕ∞ω)) (by simpa using hf) (γ s)).comp s
        (hγ_sm s)).mdifferentiableAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
    have hW := differentiableAt_sectionCoord_curveVelocity γ
      (hγ_sm.of_le (by simp)).contMDiffOn isOpen_univ (mem_univ s)
    have hacc : alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) s = 0 := by
      rw [← acceleration_def]; exact (isGeodesicCurve_iff.mp hγ_geo).2 s
    refine ((isMetricCompatible_leviCivitaConnection I).hasDerivAt_inner_alongCurve
      ((hγ_sm s).mdifferentiableAt (by simp)) hV hW).congr_deriv ?_
    rw [alongCurve_mgradient_expRay hf hhess p v s, hacc, inner_zero_right, add_zero,
      real_inner_smul_left, real_inner_self_eq_norm_sq, norm_curveVelocity_expRay, hv, one_pow,
      mul_one]
  let c : ℝ → ℝ := fun s ↦ Real.cos (Real.sqrt k * s)
  let c' : ℝ → ℝ := fun s ↦ -Real.sqrt k * Real.sin (Real.sqrt k * s)
  have hc_d (s : ℝ) : HasDerivAt c (c' s) s := by
    simpa [c, c', mul_comm, mul_assoc] using ((hasDerivAt_id s).const_mul (Real.sqrt k)).cos
  have hc'_d (s : ℝ) : HasDerivAt c' (-k * c s) s :=
    ((((hasDerivAt_id s).const_mul (Real.sqrt k)).sin).const_mul (-Real.sqrt k)).congr_deriv <| by
      dsimp only [id, c]; rw [show -Real.sqrt k * (Real.cos (Real.sqrt k * s) * (Real.sqrt k * 1)) =
        -(Real.sqrt k * Real.sqrt k) * Real.cos (Real.sqrt k * s) by ring, Real.mul_self_sqrt hk.le]
  let E_ode : ℝ → ℝ := fun s ↦ (φ' s - c' s) ^ 2 + k * (φ s - c s) ^ 2
  have hE_d (s : ℝ) : HasDerivAt E_ode 0 s := (((hφ'_d s).sub (hc'_d s)).pow 2 |>.add
    (((hφ_d s).sub (hc_d s)).pow 2 |>.const_mul k)).congr_deriv (by simp only [Pi.sub_apply]; ring)
  have hE0 : E_ode 0 = 0 := by
    have hγ0 : γ 0 = p := by simp [γ]
    have hφ'0 : φ' 0 = 0 := by
      change ⟪mgradient I f (γ 0), curveVelocity I γ 0⟫_ℝ = 0
      have h0 : mgradient I f (γ 0) = 0 := by generalize hq : γ 0 = q at hγ0 ⊢; subst hγ0; exact hgp
      rw [h0, inner_zero_left]
    simp [E_ode, φ, hγ0, hfp, hφ'0, c, c']
  have hEt := (is_const_of_deriv_eq_zero (fun s ↦ (hE_d s).differentiableAt)
    (fun s ↦ (hE_d s).deriv) t 0).trans hE0
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (φ' t - c' t)]))

/-- **Norm-radial cosine formula**: under the normalized Obata hypotheses at `p`, every tangent
vector `z ∈ T_p M` satisfies `f(exp_p z) = Real.cos (Real.sqrt k * ‖z‖)`. -/
theorem apply_riemannianExp_eq_cos_norm_of_hessian_eq {k : ℝ} (hk : 0 < k) {p : M} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfp : f p = 1) (hgp : mgradient I f p = 0)
    (hhess : ∀ (x : M) (u w : TangentSpace I x), hessian I f x u w = -k * f x * ⟪u, w⟫_ℝ)
    (z : TangentSpace I p) : f (riemannianExp I M p z) = Real.cos (Real.sqrt k * ‖z‖) := by
  by_cases hz : z = 0
  · subst hz; rw [riemannianExp_zero, hfp, norm_zero, mul_zero, Real.cos_zero]
  · have hpos := norm_pos_iff.mpr hz; have hv := norm_inv_smul_unit hpos
    rw [← smul_inv_smul₀ hpos.ne' z,
      apply_riemannianExp_smul_eq_cos_of_hessian_eq hk hf hfp hgp hhess hv ‖z‖,
      norm_smul, Real.norm_of_nonneg hpos.le, hv, mul_one]

/-- **Vanishing of the parallelized radial gradient field `W_v(t)`**: along `γ_v(t) = exp_p(t • v)`
(`‖v‖ = 1`), `mgradient I f (γ_v t) + (√k * sin(√k * t)) • curveVelocity I γ_v t = 0`. -/
theorem mgradient_riemannianExp_smul_add_sin_smul_eq_zero_of_hessian_eq
    {k : ℝ} (hk : 0 < k) {p : M} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfp : f p = 1) (hgp : mgradient I f p = 0)
    (hhess : ∀ (x : M) (u w : TangentSpace I x), hessian I f x u w = -k * f x * ⟪u, w⟫_ℝ)
    {v : TangentSpace I p} (hv : ‖v‖ = 1) (t : ℝ) :
    mgradient I f (riemannianExp I M p (t • v)) +
      (Real.sqrt k * Real.sin (Real.sqrt k * t)) •
        curveVelocity I (fun s : ℝ ↦ riemannianExp I M p (s • v)) t = 0 := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let γ : ℝ → M := fun s ↦ riemannianExp I M p (s • v)
  have hγ_geo := isGeodesicCurve_expRay p v; have hγ_sm := hγ_geo.contMDiff_infty
  let α : ℝ → ℝ := fun s ↦ Real.sqrt k * Real.sin (Real.sqrt k * s)
  let V₁ : ∀ s : ℝ, TangentSpace I (γ s) := fun s ↦ mgradient I f (γ s)
  let V₂ : ∀ s : ℝ, TangentSpace I (γ s) := fun s ↦ α s • curveVelocity I γ s
  let W : ∀ s : ℝ, TangentSpace I (γ s) := fun s ↦ V₁ s + V₂ s
  have hV₁ (s : ℝ) := differentiableAt_sectionCoord γ V₁
    (((contMDiff_mgradient (n := (∞ : ℕ∞ω)) (by simpa using hf) (γ s)).comp s
      (hγ_sm s)).mdifferentiableAt (by simp))
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
  have hvel (s : ℝ) := differentiableAt_sectionCoord_curveVelocity γ
    (hγ_sm.of_le (by simp)).contMDiffOn isOpen_univ (mem_univ s)
  have hα (s : ℝ) : HasDerivAt α (k * Real.cos (Real.sqrt k * s)) s :=
    ((((hasDerivAt_id s).const_mul (Real.sqrt k)).sin).const_mul (Real.sqrt k)).congr_deriv <| by
      dsimp only [id]; rw [show Real.sqrt k * (Real.cos (Real.sqrt k * s) * (Real.sqrt k * 1)) =
        (Real.sqrt k * Real.sqrt k) * Real.cos (Real.sqrt k * s) by ring, Real.mul_self_sqrt hk.le]
  have hV₂ (s : ℝ) : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ V₂ (γ s)) s := by
    dsimp only [V₂]; rw [sectionCoord_fun_smul]
    exact (hα s).differentiableAt.smul (hvel s)
  have hW_par (s : ℝ) : alongCurve (leviCivitaConnection I M) γ W s = 0 := by
    rw [alongCurve_add _ γ V₁ V₂ (hV₁ s) (hV₂ s), alongCurve_mgradient_expRay hf hhess p v s,
      apply_riemannianExp_smul_eq_cos_of_hessian_eq hk hf hfp hgp hhess hv s,
      alongCurve_smul _ γ (curveVelocity I γ) α (hα s).differentiableAt (hvel s), (hα s).deriv,
      show alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) s = 0 from by
        rw [← acceleration_def]; exact (isGeodesicCurve_iff.mp hγ_geo).2 s,
      smul_zero, add_zero, ← add_smul]
    simp
  have hW0 : W 0 = 0 := by
    have hγ0 : γ 0 = p := by simp [γ]
    have h0 : V₁ 0 = 0 := by dsimp [V₁]; generalize hq : γ 0 = q at hγ0 ⊢; subst hγ0; exact hgp
    simp [W, h0, V₂, α]
  exact (isMetricCompatible_leviCivitaConnection I).eq_of_alongCurve_eq_zero
    isPreconnected_univ (fun s _ ↦ (hγ_sm s).mdifferentiableAt (by simp))
    (fun s _ ↦ by dsimp only [W]; rw [sectionCoord_fun_add]; exact (hV₁ s).add (hV₂ s))
    (fun s _ ↦ by rw [sectionCoord_fun_zero]; exact differentiableAt_const 0)
    (fun s _ ↦ hW_par s) (fun s _ ↦ alongCurve_zero _ γ s) (mem_univ 0) (mem_univ t) hW0

end RadialODE

/-! ### 3. Transverse Exponential Differential, Pullback Metric, and Normal Hemispheres -/

section PullbackAndNormalBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem curveVelocity_riemannianExp_circle (p : M) (v w : TangentSpace I p) (r θ : ℝ) :
    curveVelocity I (fun s : ℝ ↦ riemannianExp I M p
        (r • (Real.cos s • v + Real.sin s • w))) θ =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p)
        (r • (Real.cos θ • v + Real.sin θ • w)) (r • (-Real.sin θ • v + Real.cos θ • w)) := by
  let vE : E := v; let wE : E := w
  have h1 : HasDerivAt (fun s : ℝ ↦ r • (Real.cos s • vE + Real.sin s • wE))
      (r • (-Real.sin θ • vE + Real.cos θ • wE)) θ :=
    ((((Real.hasDerivAt_cos θ).smul_const vE).add
      ((Real.hasDerivAt_sin θ).smul_const wE)).const_smul r).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp only [Pi.smul_apply, Pi.add_apply]) |>.congr_deriv
      (by simp only [neg_smul])
  exact curveVelocity_riemannianExp_comp h1
    (by rw [expDomain_eq_univ_of_compactSpace]; exact mem_univ _)

private theorem sin_smul_alongCurve_mfderiv_riemannianExp_eq
    {k : ℝ} (hk : 0 < k) {p : M} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfp : f p = 1) (hgp : mgradient I f p = 0)
    (hhess : ∀ (x : M) (u w : TangentSpace I x), hessian I f x u w = -k * f x * ⟪u, w⟫_ℝ)
    {v w : TangentSpace I p} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : ⟪w, v⟫_ℝ = 0) (t : ℝ) :
    Real.sin (Real.sqrt k * t) •
        alongCurve (leviCivitaConnection I M) (fun r : ℝ ↦ riemannianExp I M p (r • v))
          (fun r : ℝ ↦ mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) (r • w)) t =
      (Real.sqrt k * Real.cos (Real.sqrt k * t)) •
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) (t • w) := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  rw [real_inner_comm] at hvw
  let u : ℝ → TangentSpace I p := fun s ↦ Real.cos s • v + Real.sin s • w
  have hu_norm (s : ℝ) :=
    norm_cos_sin_unit hv hw hvw (Real.cos s) (Real.sin s) (Real.cos_sq_add_sin_sq s)
  let F : ℝ → ℝ → M := fun s r ↦ riemannianExp I M p (r • u s)
  have hF0 : F 0 = fun r : ℝ ↦ riemannianExp I M p (r • v) := funext fun r ↦ by simp [F, u]
  have hF_sm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ F z.1 z.2) :=
    (contMDiffOn_univ.mp (expDomain_eq_univ_of_compactSpace (I := I) (M := M) p ▸
      contMDiffOn_riemannianExp (I := I) (M := M) p)).comp
      (contMDiff_iff_contDiff.mpr (by fun_prop))
  have hvel_s (r : ℝ) : (curveVelocity I (fun s ↦ F s r) 0 : TangentSpace I (F 0 r)) =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) (r • w) := by
    have hc := curveVelocity_riemannianExp_circle p v w r 0
    rw [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, neg_zero, zero_smul,
      zero_add, one_smul] at hc; exact hc
  have hW_eq (s : ℝ) : mgradient I f (F s t) =
      (-(Real.sqrt k * Real.sin (Real.sqrt k * t))) • curveVelocity I (F s) t := by
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left
      (mgradient_riemannianExp_smul_add_sin_smul_eq_zero_of_hessian_eq
        hk hf hfp hgp hhess (hu_norm s) t)
  let σ : ℝ → M := fun s ↦ F s t
  have hσ_md : MDiffAt σ 0 := ((hF_sm.comp (contMDiff_iff_contDiff.mpr
    (contDiff_prodMk_left t))) 0).mdifferentiableAt (by simp)
  have hlhs : alongCurve (leviCivitaConnection I M) σ (fun s ↦ mgradient I f (σ s)) 0 =
      (-k * Real.cos (Real.sqrt k * t)) • curveVelocity I σ 0 := by
    rw [alongCurve_pullback (leviCivitaConnection I M) σ (mgradient I f)
        (hasMFDerivAt_curveVelocity hσ_md)
        ((contMDiff_mgradient (n := (∞ : ℕ∞ω)) (by simpa using hf) (σ 0)).mdifferentiableAt
          (by simp)),
      leviCivitaConnection_mgradient_of_hessian_eq_mul_inner (hhess _),
      show f (σ 0) = Real.cos (Real.sqrt k * t) from by
        change f (F 0 t) = _; rw [hF0]
        exact apply_riemannianExp_smul_eq_cos_of_hessian_eq hk hf hfp hgp hhess hv t]
  have hrhs : alongCurve (leviCivitaConnection I M) σ (fun s ↦ mgradient I f (σ s)) 0 =
      (-(Real.sqrt k * Real.sin (Real.sqrt k * t))) •
        alongCurve (leviCivitaConnection I M) (F 0)
          (fun r ↦ curveVelocity I (fun s ↦ F s r) 0) t := by
    let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    rw [show (fun s ↦ mgradient I f (σ s)) = fun s ↦ (-(Real.sqrt k * Real.sin (Real.sqrt k * t))) •
        curveVelocity I (F s) t from funext hW_eq, alongCurve_const_smul]
    congr 1; exact (alongCurve_curveVelocity_comm (leviCivitaConnection I M)
      ((isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero I))
      (f := F) (u := 0) (v := t) ((hF_sm (0, t)).of_le (by simp))).symm
  let J_field : ∀ r : ℝ, TangentSpace I (riemannianExp I M p (r • v)) := fun r ↦
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) (r • w)
  have hJ_congr : alongCurve (leviCivitaConnection I M) (F 0)
      (fun r ↦ curveVelocity I (fun s ↦ F s r) 0) t =
      alongCurve (leviCivitaConnection I M) (fun r : ℝ ↦ riemannianExp I M p (r • v))
        J_field t := by
    refine (alongCurve_congr (leviCivitaConnection I M) (F 0)
      (V := fun r ↦ curveVelocity I (fun s ↦ F s r) 0)
      (W := fun r : ℝ ↦ (J_field r : TangentSpace I (F 0 r)))
      (Eventually.of_forall hvel_s)).trans ?_
    generalize hδ : F 0 = δ at hF0 ⊢; subst hF0; rfl
  have heqE : (-k * Real.cos (Real.sqrt k * t)) • (J_field t : E) =
      (-(Real.sqrt k * Real.sin (Real.sqrt k * t))) •
        (alongCurve (leviCivitaConnection I M) (fun r : ℝ ↦ riemannianExp I M p (r • v))
          J_field t : E) := by
    have hE := congrArg (fun x : TangentSpace I (σ 0) ↦ (x : E)) (hlhs.symm.trans hrhs)
    change (-k * Real.cos (Real.sqrt k * t)) • (curveVelocity I σ 0 : E) =
      (-(Real.sqrt k * Real.sin (Real.sqrt k * t))) •
        (alongCurve (leviCivitaConnection I M) (F 0)
          (fun r ↦ curveVelocity I (fun s ↦ F s r) 0) t : E) at hE
    rwa [show (curveVelocity I σ 0 : E) = J_field t from hvel_s t, hJ_congr] at hE
  apply smul_right_injective (TangentSpace I (riemannianExp I M p (t • v)))
    (neg_ne_zero.mpr (Real.sqrt_pos.mpr hk).ne'); dsimp only
  rw [smul_smul, smul_smul, show -Real.sqrt k * Real.sin (Real.sqrt k * t) =
      -(Real.sqrt k * Real.sin (Real.sqrt k * t)) by ring,
    show -Real.sqrt k * (Real.sqrt k * Real.cos (Real.sqrt k * t)) =
      -k * Real.cos (Real.sqrt k * t) by rw [← mul_assoc, neg_mul, Real.mul_self_sqrt hk.le]]
  exact heqE.symm

/-- **Transverse exponential differential under Obata's Hessian equation**: for unit orthogonal
vectors `v, w ∈ T_p M` (`‖v‖ = ‖w‖ = 1`, `⟪w, v⟫ = 0`) and `r = π / √k`, every `t ∈ [0, r]`
satisfies `d(exp_p)_{t • v}(t • w) = (sin(√k * t) / √k) • geodesicParallelSection hγ hr.le w t`. -/
theorem mfderiv_riemannianExp_smul_eq_sin_div_sqrt_smul_of_hessian_eq
    {k : ℝ} (hk : 0 < k) {p : M} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfp : f p = 1) (hgp : mgradient I f p = 0)
    (hhess : ∀ (x : M) (u w : TangentSpace I x), hessian I f x u w = -k * f x * ⟪u, w⟫_ℝ)
    {v w : TangentSpace I p} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : ⟪w, v⟫_ℝ = 0)
    (hγ : IsGeodesicCurveOn I (fun s : ℝ ↦ riemannianExp I M p (s • v))
      (Icc 0 (Real.pi / Real.sqrt k)))
    {t : ℝ} (ht : t ∈ Icc 0 (Real.pi / Real.sqrt k)) :
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) (t • w) =
      (Real.sin (Real.sqrt k * t) / Real.sqrt k) •
        geodesicParallelSection hγ (div_pos Real.pi_pos (Real.sqrt_pos.mpr hk)).le w t := by
  have _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := (∞ : ℕ∞ω))
  set r : ℝ := Real.pi / Real.sqrt k
  have hsqrt_pos := Real.sqrt_pos.mpr hk; have hr_pos := div_pos Real.pi_pos hsqrt_pos
  let γ : ℝ → M := fun s ↦ riemannianExp I M p (s • v)
  have hγ_md (s : ℝ) : MDiffAt γ s :=
    ((isGeodesicCurve_expRay p v).contMDiff_infty s).mdifferentiableAt (by simp)
  let L : ∀ s : ℝ, TangentSpace I (γ s) :=
    fun s ↦ mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (s • v) w
  let J : ∀ s : ℝ, TangentSpace I (γ s) :=
    fun s ↦ mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (s • v) (s • w)
  have hJ_eq (s : ℝ) : J s = s • L s :=
    (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (s • v)).map_smul s w
  have hL_lift : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun s ↦ TotalSpace.mk' E (γ s) (L s)) :=
    (contMDiffOn_univ.mp ((expDomain_eq_univ_of_compactSpace (I := I) (M := M) p ▸
      contMDiffOn_riemannianExp (I := I) (M := M) p).contMDiffOn_totalSpaceMk_mfderiv_apply
      (m := ∞) (by simp) isOpen_univ w)).comp (contMDiff_iff_contDiff.mpr (by fun_prop))
  have hJ_lift : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun s ↦ TotalSpace.mk' E (γ s) (J s)) :=
    ((contMDiff_iff_contDiff.mpr contDiff_id).smul_totalSpace hL_lift).congr fun s ↦ by
      change TotalSpace.mk' E (γ s) (J s) = TotalSpace.mk' E (γ s) (s • L s); rw [hJ_eq s]
  have hJ_coord (s : ℝ) := differentiableAt_sectionCoord γ J
    ((hJ_lift s).mdifferentiableAt (by simp))
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
  have hγ0 : riemannianExp I M p ((0 : ℝ) • v) = p := by simp
  let w₀ : TangentSpace I (riemannianExp I M p ((0 : ℝ) • v)) := hγ0.symm ▸ w
  let P := geodesicParallelSection hγ hr_pos.le
  have hIoo : ∀ s ∈ Ioo 0 r, J s = (Real.sin (Real.sqrt k * s) / Real.sqrt k) • P w₀ s := by
    intro s₀ hs₀; let β : ℝ → ℝ := fun s ↦ (Real.sin (Real.sqrt k * s))⁻¹
    let Z : ∀ s : ℝ, TangentSpace I (γ s) := fun s ↦ β s • J s
    have hsin_pos (s : ℝ) (hs : s ∈ Ioo 0 r) : 0 < Real.sin (Real.sqrt k * s) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hsqrt_pos hs.1) ((lt_div_iff₀' hsqrt_pos).mp hs.2)
    have hβ_d (s : ℝ) (hs : s ∈ Ioo 0 r) : HasDerivAt β
        (-(Real.sqrt k * Real.cos (Real.sqrt k * s)) / Real.sin (Real.sqrt k * s) ^ 2) s :=
      ((by simpa using ((hasDerivAt_id s).const_mul (Real.sqrt k)).sin :
        HasDerivAt (fun q ↦ Real.sin (Real.sqrt k * q))
          (Real.cos (Real.sqrt k * s) * Real.sqrt k) s).inv (hsin_pos s hs).ne').congr_deriv
        (by ring)
    have hZ_coord (s : ℝ) (hs : s ∈ Ioo 0 r) :
        DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ Z (γ s)) s := by
      dsimp only [Z]; rw [sectionCoord_fun_smul]
      exact (hβ_d s hs).differentiableAt.smul (hJ_coord s)
    have hZ_par (s : ℝ) (hs : s ∈ Ioo 0 r) : alongCurve (leviCivitaConnection I M) γ Z s = 0 := by
      have hs_ne := (hsin_pos s hs).ne'
      rw [alongCurve_smul _ γ J β (hβ_d s hs).differentiableAt (hJ_coord s), (hβ_d s hs).deriv]
      have hode := sin_smul_alongCurve_mfderiv_riemannianExp_eq hk hf hfp hgp hhess hv hw hvw s
      apply smul_right_injective (TangentSpace I (γ s)) hs_ne; dsimp only
      rw [smul_zero, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hs_ne, one_smul]
      apply smul_right_injective (TangentSpace I (γ s)) hs_ne; dsimp only
      rw [smul_zero, smul_add, smul_smul, hode, show Real.sin (Real.sqrt k * s) *
          (Real.sin (Real.sqrt k * s) * (-(Real.sqrt k * Real.cos (Real.sqrt k * s)) /
            Real.sin (Real.sqrt k * s) ^ 2)) = -(Real.sqrt k * Real.cos (Real.sqrt k * s)) by
          field_simp [hs_ne], neg_smul, neg_add_cancel]
    have hZ_inner (u₀ : TangentSpace I (riemannianExp I M p ((0 : ℝ) • v))) :
        ⟪Z s₀, P u₀ s₀⟫_ℝ = (Real.sqrt k)⁻¹ * ⟪w₀, u₀⟫_ℝ := by
      have hconst (s : ℝ) (hs : s ∈ Ioo 0 r) : ⟪Z s, P u₀ s⟫_ℝ = ⟪Z s₀, P u₀ s₀⟫_ℝ :=
        (isMetricCompatible_leviCivitaConnection I).inner_eq_of_alongCurveWithin_eq_zero
          isPreconnected_Ioo (fun q _ ↦ (hγ_md q).mdifferentiableWithinAt)
          (fun q hq ↦ (hZ_coord q hq).differentiableWithinAt)
          (fun q hq ↦ (differentiableWithinAt_sectionCoord γ (P u₀)
            ((contMDiffOn_geodesicParallelSection hγ hr_pos.le u₀ q
              (Ioo_subset_Icc_self hq)).mdifferentiableWithinAt (by simp))
            (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)).mono
            Ioo_subset_Icc_self)
          (fun q hq ↦ (alongCurveWithin_of_mem_nhds _ _ _ (isOpen_Ioo.mem_nhds hq)).trans
            (hZ_par q hq))
          (fun q hq ↦ by
            rw [alongCurveWithin_of_mem_nhds _ _ _ (isOpen_Ioo.mem_nhds hq),
              ← alongCurveWithin_of_mem_nhds _ _ _ (Icc_mem_nhds hq.1 hq.2)]
            exact alongCurveWithin_geodesicParallelSection hγ hr_pos.le u₀
              (Ioo_subset_Icc_self hq)) hs hs₀
      have hL0 : ⟪L 0, P u₀ 0⟫_ℝ = ⟪w₀, u₀⟫_ℝ := by
        dsimp only [P]; rw [geodesicParallelSection_apply_left]
        rw [show L 0 = w₀ from (congrArg (fun x : TangentSpace I _ ↦ (x : E)) <|
          (DFunLike.congr_fun (mfderiv_congr_point (I := 𝓘(ℝ, TangentSpace I p)) (I' := I)
            (f := riemannianExp I M p) (zero_smul ℝ v)) w).trans
            (mfderiv_riemannianExp_apply_zero p w)).trans <| by
          dsimp only [w₀]; generalize hq : riemannianExp I M p ((0 : ℝ) • v) = q at hγ0 ⊢
          subst hγ0; rfl]
      have hsin_slope : Tendsto (fun s : ℝ ↦ s * β s) (𝓝[>] 0) (𝓝 (Real.sqrt k)⁻¹) := by
        have hder : HasDerivAt (fun s : ℝ ↦ Real.sin (Real.sqrt k * s)) (Real.sqrt k) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (Real.sqrt k)).sin
        exact ((hder.tendsto_slope.mono_left (nhdsWithin_mono 0 fun _ (hs : _ ∈ Ioi (0 : ℝ)) ↦
          ne_of_gt hs)).inv₀ hsqrt_pos.ne').congr' (Eventually.of_forall fun s ↦ by
            simp only [slope_def_field, mul_zero, Real.sin_zero, sub_zero, β]
            rw [inv_div, div_eq_mul_inv])
      have hL_cont : ContinuousOn (fun s : ℝ ↦ ⟪L s, P u₀ s⟫_ℝ) (Icc 0 r) :=
        ContinuousOn.inner_bundle (E := fun x : M ↦ TangentSpace I x) (F := E)
          hL_lift.continuous.continuousOn
          (contMDiffOn_geodesicParallelSection hγ hr_pos.le u₀).continuousOn
      have htend_lhs := hsin_slope.mul ((hL_cont 0 (left_mem_Icc.mpr hr_pos.le)).tendsto.mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hr_pos) Ioo_subset_Icc_self)))
      rw [hL0] at htend_lhs
      exact tendsto_nhds_unique (tendsto_const_nhds.congr' <| by
          filter_upwards [Ioo_mem_nhdsGT hr_pos] with s hs; exact (hconst s hs).symm)
        (htend_lhs.congr fun s ↦ by
          simp only [Z, hJ_eq s, smul_smul, real_inner_smul_left, mul_comm s (β s)])
    have hZ_eq : Z s₀ = (Real.sqrt k)⁻¹ • P w₀ s₀ := by
      let Φ : TangentSpace I (riemannianExp I M p ((0 : ℝ) • v)) →ₗᵢ[ℝ] TangentSpace I (γ s₀) :=
        { toFun := fun u₀ ↦ P u₀ s₀
          map_add' := fun u₁ u₂ ↦ geodesicParallelSection_add hγ hr_pos.le u₁ u₂
            (Ioo_subset_Icc_self hs₀)
          map_smul' := fun c u₀ ↦ geodesicParallelSection_smul hγ hr_pos.le c u₀
            (Ioo_subset_Icc_self hs₀)
          norm_map' := fun u₀ ↦ norm_geodesicParallelSection hγ hr_pos.le u₀
            (Ioo_subset_Icc_self hs₀) }
      have hΦ_surj : Surjective Φ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := Φ.toLinearMap) ((TauCeti.finrank_tangentSpace (I := I) _).trans
          (TauCeti.finrank_tangentSpace (I := I) (γ s₀)).symm)).mp Φ.injective
      refine ext_inner_right ℝ fun y ↦ ?_; obtain ⟨u₀, hu₀⟩ := hΦ_surj y; change P u₀ s₀ = y at hu₀
      rw [← hu₀, hZ_inner u₀, real_inner_smul_left,
        inner_geodesicParallelSection hγ hr_pos.le _ _ (Ioo_subset_Icc_self hs₀)]
    rw [show J s₀ = Real.sin (Real.sqrt k * s₀) • Z s₀ from by
        dsimp [Z]; rw [smul_smul, mul_inv_cancel₀ (hsin_pos s₀ hs₀).ne', one_smul],
      hZ_eq, smul_smul, div_eq_mul_inv]
  have hJ_t : J t = (Real.sin (Real.sqrt k * t) / Real.sqrt k) • P w₀ t := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [hJ_eq 0, zero_smul, mul_zero, Real.sin_zero, zero_div, zero_smul]
    · rcases eq_or_lt_of_le ht.2 with rfl | htr
      · let Q : ∀ s : ℝ, TangentSpace I (γ s) :=
          fun s ↦ (Real.sin (Real.sqrt k * s) / Real.sqrt k) • P w₀ s
        have hQ_lift : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
            (fun s ↦ TotalSpace.mk' E (γ s) (Q s)) (Icc 0 r) :=
          ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const
            (Real.sqrt k)).contMDiff.contMDiffOn.smul_totalSpace
            (contMDiffOn_geodesicParallelSection hγ hr_pos.le _)
        have hQ_cont := (differentiableWithinAt_sectionCoord γ Q
          ((hQ_lift r (right_mem_Icc.mpr hr_pos.le)).mdifferentiableWithinAt (by simp))
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)).continuousWithinAt
        have hev : sectionCoord ℝ (F := E) γ J (γ r) =ᶠ[𝓝[<] r]
            sectionCoord ℝ (F := E) γ Q (γ r) := by
          filter_upwards [Ioo_mem_nhdsLT hr_pos] with s hs
          simp only [sectionCoord_apply, Q, hIoo s hs]
        have hcoord_eq := tendsto_nhds_unique
          (((hJ_coord r).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
          (hQ_cont.tendsto.mono_left (nhdsWithin_le_iff.mpr
            (mem_of_superset (Ioo_mem_nhdsLT hr_pos) Ioo_subset_Icc_self)))
        have hmem := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ r)
        apply ((trivializationAt E (TangentSpace I) (γ r)).continuousLinearEquivAt
          ℝ (γ r) hmem).injective
        simpa only [Trivialization.continuousLinearEquivAt_apply, sectionCoord_apply,
          Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hmem] using hcoord_eq
      · exact hIoo t ⟨ht0, htr⟩
  have hw_heq : w₀ ≍ w := by
    dsimp only [w₀]; generalize hq : riemannianExp I M p ((0 : ℝ) • v) = q at hγ0 ⊢; subst hγ0; rfl
  exact hJ_t.trans (congrArg (fun x ↦ (Real.sin (Real.sqrt k * t) / Real.sqrt k) •
    geodesicParallelSection hγ hr_pos.le x t) (eq_of_heq hw_heq))

private theorem inner_mfderiv_riemannianExp_of_inner_eq_zero_of_hessian_eq
    {k : ℝ} (hk : 0 < k) {p : M} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfp : f p = 1) (hgp : mgradient I f p = 0)
    (hhess : ∀ (x : M) (u w : TangentSpace I x), hessian I f x u w = -k * f x * ⟪u, w⟫_ℝ)
    {v : TangentSpace I p} (hv : ‖v‖ = 1) {t : ℝ} (ht : t ∈ Ioc 0 (Real.pi / Real.sqrt k))
    {w₁ w₂ : TangentSpace I p} (hw₁ : ⟪w₁, v⟫_ℝ = 0) (hw₂ : ⟪w₂, v⟫_ℝ = 0) :
    ⟪mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) w₁,
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) w₂⟫_ℝ =
      (Real.sin (Real.sqrt k * t) / (Real.sqrt k * t)) ^ 2 * ⟪w₁, w₂⟫_ℝ := by
  have hsqrt_pos := Real.sqrt_pos.mpr hk; have hr_pos := div_pos Real.pi_pos hsqrt_pos
  have hγ : IsGeodesicCurveOn I (fun s : ℝ ↦ riemannianExp I M p (s • v))
      (Icc 0 (Real.pi / Real.sqrt k)) :=
    (isGeodesicCurveOn_univ.mpr (isGeodesicCurve_expRay p v)).mono
      (uniqueDiffOn_Icc hr_pos) (subset_univ _)
  have htI : t ∈ Icc 0 (Real.pi / Real.sqrt k) := ⟨ht.1.le, ht.2⟩
  let L : TangentSpace I p →L[ℝ] TangentSpace I (riemannianExp I M p (t • v)) :=
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v)
  have hmap (w : TangentSpace I p) (hw : ⟪w, v⟫_ℝ = 0) :
      L w = (Real.sin (Real.sqrt k * t) / (Real.sqrt k * t)) •
        geodesicParallelSection hγ hr_pos.le w t := by
    by_cases hw0 : w = 0
    · subst hw0; rw [L.map_zero,
        show (0 : TangentSpace I p) = (0 : TangentSpace I (riemannianExp I M p ((0 : ℝ) • v))) from
          rfl, geodesicParallelSection_zero hγ hr_pos.le htI, smul_zero]
    · have hwn := norm_pos_iff.mpr hw0; let u : TangentSpace I p := ‖w‖⁻¹ • w
      have hu : ‖u‖ = 1 := norm_inv_smul_unit hwn
      have hunit : L (t • u) = (Real.sin (Real.sqrt k * t) / Real.sqrt k) •
          geodesicParallelSection hγ hr_pos.le u t :=
        mfderiv_riemannianExp_smul_eq_sin_div_sqrt_smul_of_hessian_eq
          hk hf hfp hgp hhess hv hu (by rw [real_inner_smul_left, hw, mul_zero]) hγ htI
      have hwu : ‖w‖ • u = w := smul_inv_smul₀ hwn.ne' w
      have hw' : t • w = ‖w‖ • (t • u) := by conv_lhs => rw [← hwu]; rw [smul_comm]
      have hpar := geodesicParallelSection_smul hγ hr_pos.le ‖w‖ (u : TangentSpace I _) htI
      have hL_w : L (t • w) = (Real.sin (Real.sqrt k * t) / Real.sqrt k) •
          geodesicParallelSection hγ hr_pos.le w t := by
        rw [hw', L.map_smul, hunit, smul_comm, ← hpar]; congr 2
      rw [L.map_smul] at hL_w; rw [← inv_smul_smul₀ ht.1.ne' (L w), hL_w, smul_smul]
      congr 1; field_simp [ht.1.ne', hsqrt_pos.ne']
  have hγ0 : riemannianExp I M p ((0 : ℝ) • v) = p := by simp
  let u₁ : TangentSpace I (riemannianExp I M p ((0 : ℝ) • v)) := w₁
  let u₂ : TangentSpace I (riemannianExp I M p ((0 : ℝ) • v)) := w₂
  change ⟪L w₁, L w₂⟫_ℝ = _
  rw [hmap w₁ hw₁, hmap w₂ hw₂, real_inner_smul_left, real_inner_smul_right,
    inner_geodesicParallelSection hγ hr_pos.le u₁ u₂ htI,
    ← (tCastIso (I := I) hγ0).inner_map_map, tCastIso_apply, tCastIso_apply]; ring

/-- **Exponential pullback metric on `closedBall 0 (π / √k)` under Obata's equation**:
for all `z` with `‖z‖ ≤ π / √k`, `d(exp_p)_z` pulls back the metric to the constant-curvature-`k`
space-form metric. -/
theorem inner_mfderiv_riemannianExp_of_hessian_eq
    {k : ℝ} (hk : 0 < k) {p : M} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfp : f p = 1) (hgp : mgradient I f p = 0)
    (hhess : ∀ (x : M) (u w : TangentSpace I x), hessian I f x u w = -k * f x * ⟪u, w⟫_ℝ)
    {z : TangentSpace I p}
    (hz : z ∈ Metric.closedBall (0 : TangentSpace I p) (Real.pi / Real.sqrt k))
    (w₁ w₂ : TangentSpace I p) :
    ⟪mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z w₁,
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z w₂⟫_ℝ =
      ⟪(ℝ ∙ z).starProjection w₁, (ℝ ∙ z).starProjection w₂⟫_ℝ +
        curvatureSine (k * ‖z‖ ^ 2) 1 ^ 2 *
          ⟪w₁ - (ℝ ∙ z).starProjection w₁, w₂ - (ℝ ∙ z).starProjection w₂⟫_ℝ := by
  by_cases hz0 : z = 0
  · subst hz0; have h0 := riemannianExp_zero (I := I) p
    have hproj (w : TangentSpace I p) : (ℝ ∙ (0 : TangentSpace I p)).starProjection w = 0 := by
      rw [Submodule.starProjection_singleton]; simp
    rw [hproj w₁, hproj w₂, norm_zero, zero_pow two_ne_zero, mul_zero, curvatureSine_zero_left,
      one_pow, one_mul, inner_zero_left, zero_add, sub_zero, sub_zero,
      ← (tCastIso (I := I) h0).inner_map_map, tCastIso_apply, tCastIso_apply]
    simp only [mfderiv_riemannianExp_apply_zero]
  · have ht_pos := norm_pos_iff.mpr hz0; let v : TangentSpace I p := ‖z‖⁻¹ • z
    have hv : ‖v‖ = 1 := norm_inv_smul_unit ht_pos
    have hzv : ‖z‖ • v = z := smul_inv_smul₀ ht_pos.ne' z
    let L : TangentSpace I p →L[ℝ] TangentSpace I (riemannianExp I M p z) :=
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z
    let p₁ := (ℝ ∙ z).starProjection w₁; let p₂ := (ℝ ∙ z).starProjection w₂
    let u₁ := w₁ - p₁; let u₂ := w₂ - p₂
    have hperp (w : TangentSpace I p) : ⟪w - (ℝ ∙ z).starProjection w, z⟫_ℝ = 0 :=
      Submodule.starProjection_inner_eq_zero _ _ (Submodule.mem_span_singleton_self z)
    have hproj (w : TangentSpace I p) : (ℝ ∙ z).starProjection w = (⟪z, w⟫_ℝ / ‖z‖ ^ 2) • z := by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using
        Submodule.starProjection_singleton (𝕜 := ℝ) (v := z) w
    have hrad (u : TangentSpace I p) : ⟪L z, L u⟫_ℝ = ⟪z, u⟫_ℝ :=
      inner_mfderiv_riemannianExp_radial
        (by rw [expDomain_eq_univ_of_compactSpace]; exact mem_univ z)
    have hLu : ⟪L u₁, L u₂⟫_ℝ = curvatureSine (k * ‖z‖ ^ 2) 1 ^ 2 * ⟪u₁, u₂⟫_ℝ := by
      rw [curvatureSine_of_pos (mul_pos hk (pow_pos ht_pos 2)), Real.sqrt_mul hk.le,
        Real.sqrt_sq ht_pos.le, mul_one]
      have h := inner_mfderiv_riemannianExp_of_inner_eq_zero_of_hessian_eq
        hk hf hfp hgp hhess hv ⟨ht_pos, by simpa [mem_closedBall_zero_iff] using hz⟩
        (by dsimp [v]; rw [real_inner_smul_right, hperp w₁, mul_zero])
        (by dsimp [v]; rw [real_inner_smul_right, hperp w₂, mul_zero])
      dsimp only [L]; generalize hq : ‖z‖ • v = q at hzv h ⊢; subst hzv; exact h
    have hLp₁₂ : ⟪L p₁, L p₂⟫_ℝ = ⟪p₁, p₂⟫_ℝ := by
      change ⟪L ((ℝ ∙ z).starProjection w₁), L ((ℝ ∙ z).starProjection w₂)⟫_ℝ =
        ⟪(ℝ ∙ z).starProjection w₁, (ℝ ∙ z).starProjection w₂⟫_ℝ
      rw [hproj w₁, hproj w₂, L.map_smul, L.map_smul, real_inner_smul_left, real_inner_smul_right,
        hrad, real_inner_smul_left, real_inner_smul_right]
    have hLp₁u₂ : ⟪L p₁, L u₂⟫_ℝ = 0 := by
      change ⟪L ((ℝ ∙ z).starProjection w₁), L u₂⟫_ℝ = 0
      rw [hproj w₁, L.map_smul, real_inner_smul_left, hrad, real_inner_comm u₂ z, hperp w₂,
        mul_zero]
    have hLu₁p₂ : ⟪L u₁, L p₂⟫_ℝ = 0 := by
      change ⟪L u₁, L ((ℝ ∙ z).starProjection w₂)⟫_ℝ = 0
      rw [hproj w₂, L.map_smul, real_inner_smul_right, real_inner_comm (L z) (L u₁), hrad,
        real_inner_comm u₁ z, hperp w₁, mul_zero]
    change ⟪L w₁, L w₂⟫_ℝ = ⟪p₁, p₂⟫_ℝ + curvatureSine (k * ‖z‖ ^ 2) 1 ^ 2 * ⟪u₁, u₂⟫_ℝ
    conv_lhs => rw [(add_sub_cancel p₁ w₁).symm, (add_sub_cancel p₂ w₂).symm, L.map_add, L.map_add]
    rw [inner_add_left, inner_add_right, inner_add_right, hLp₁₂, hLp₁u₂, hLu₁p₂, hLu,
      add_zero, zero_add]

/-- **Normal hemisphere domain**: under the normalized Obata hypotheses at `p`, the open tangent
ball `Metric.ball 0 (Real.pi / Real.sqrt k)` is a normal domain for `riemannianExp I M p`. -/
theorem isNormalDomain_ball_pi_div_sqrt_of_hessian_eq
    {k : ℝ} (hk : 0 < k) {p : M} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfp : f p = 1) (hgp : mgradient I f p = 0)
    (hhess : ∀ (x : M) (u w : TangentSpace I x), hessian I f x u w = -k * f x * ⟪u, w⟫_ℝ) :
    IsNormalDomain I M p (Metric.ball 0 (Real.pi / Real.sqrt k)) := by
  have hsqrt_pos := Real.sqrt_pos.mpr hk; have hr_pos := div_pos Real.pi_pos hsqrt_pos
  have hdom : Metric.ball (0 : TangentSpace I p) (Real.pi / Real.sqrt k) ⊆ expDomain I M p := by
    rw [expDomain_eq_univ_of_compactSpace]; exact subset_univ _
  have hinj : InjOn (riemannianExp I M p)
      (Metric.ball (0 : TangentSpace I p) (Real.pi / Real.sqrt k)) := by
    intro z₁ hz₁ z₂ hz₂ hzeq; have hz₁_lt := mem_ball_zero_iff.mp hz₁
    have hcos : Real.cos (Real.sqrt k * ‖z₁‖) = Real.cos (Real.sqrt k * ‖z₂‖) := by
      rw [← apply_riemannianExp_eq_cos_norm_of_hessian_eq hk hf hfp hgp hhess z₁,
        ← apply_riemannianExp_eq_cos_norm_of_hessian_eq hk hf hfp hgp hhess z₂, hzeq]
    have hnorm_eq : ‖z₁‖ = ‖z₂‖ := mul_left_cancel₀ hsqrt_pos.ne' (Real.strictAntiOn_cos.injOn
      ⟨mul_nonneg hsqrt_pos.le (norm_nonneg _), ((lt_div_iff₀' hsqrt_pos).mp hz₁_lt).le⟩
      ⟨mul_nonneg hsqrt_pos.le (norm_nonneg _),
        ((lt_div_iff₀' hsqrt_pos).mp (mem_ball_zero_iff.mp hz₂)).le⟩ hcos)
    by_cases h0 : ‖z₁‖ = 0
    · rw [norm_eq_zero.mp h0, norm_eq_zero.mp (hnorm_eq.symm.trans h0)]
    · have ht_pos : 0 < ‖z₁‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      let t := ‖z₁‖; let v₁ : TangentSpace I p := t⁻¹ • z₁; let v₂ : TangentSpace I p := t⁻¹ • z₂
      have hv₁ : ‖v₁‖ = 1 := norm_inv_smul_unit ht_pos
      have hv₂ : ‖v₂‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), ← hnorm_eq,
          inv_mul_cancel₀ ht_pos.ne']
      have htv₁ : t • v₁ = z₁ := smul_inv_smul₀ ht_pos.ne' z₁
      have htv₂ : t • v₂ = z₂ := smul_inv_smul₀ ht_pos.ne' z₂
      have hW₁ := mgradient_riemannianExp_smul_add_sin_smul_eq_zero_of_hessian_eq
        hk hf hfp hgp hhess hv₁ t
      have hW₂ := mgradient_riemannianExp_smul_add_sin_smul_eq_zero_of_hessian_eq
        hk hf hfp hgp hhess hv₂ t
      have hsin_ne := mul_ne_zero hsqrt_pos.ne' (Real.sin_pos_of_pos_of_lt_pi
        (mul_pos hsqrt_pos ht_pos) ((lt_div_iff₀' hsqrt_pos).mp hz₁_lt)).ne'
      let γ₁ : ℝ → M := fun s ↦ riemannianExp I M p (s • v₁)
      let γ₂ : ℝ → M := fun s ↦ riemannianExp I M p (s • v₂)
      have hpt : γ₁ t = γ₂ t := by simpa only [γ₁, γ₂, htv₁, htv₂] using hzeq
      have heq_E : (curveVelocity I γ₁ t : E) = curveVelocity I γ₂ t := by
        apply smul_right_injective E hsin_ne; dsimp only
        change ((Real.sqrt k * Real.sin (Real.sqrt k * t)) • curveVelocity I γ₁ t : E) =
          ((Real.sqrt k * Real.sin (Real.sqrt k * t)) • curveVelocity I γ₂ t : E)
        rw [eq_neg_of_add_eq_zero_right hW₁, eq_neg_of_add_eq_zero_right hW₂]
        change -mgradient I f (γ₁ t) = -mgradient I f (γ₂ t); rw [hpt]
      have hlift_t : curveVelocityLiftWithin I γ₁ univ t = curveVelocityLiftWithin I γ₂ univ t := by
        rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply, curveVelocityWithin_univ,
          curveVelocityWithin_univ]; exact TotalSpace.ext hpt (heq_of_eq heq_E)
      have hlift_0 := ((isGeodesicCurveOn_univ.mpr (isGeodesicCurve_expRay p v₁))
        |>.curveVelocityLiftWithin_eqOn (isGeodesicCurveOn_univ.mpr (isGeodesicCurve_expRay p v₂))
        isPreconnected_univ (mem_univ t) hlift_t) (mem_univ 0)
      have hv_eq : (curveVelocity I γ₁ 0 : E) = curveVelocity I γ₂ 0 := by
        have h0' := congrArg (fun z : TangentBundle I M ↦ (z.snd : E)) hlift_0
        rwa [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply,
          curveVelocityWithin_univ, curveVelocityWithin_univ] at h0'
      rw [curveVelocity_riemannianExp_smul_zero, curveVelocity_riemannianExp_smul_zero] at hv_eq
      rw [← htv₁, ← htv₂, show (v₁ : TangentSpace I p) = v₂ from hv_eq]
  refine ⟨Metric.isOpen_ball, Metric.mem_ball_self hr_pos,
    (convex_ball (0 : TangentSpace I p) (Real.pi / Real.sqrt k)).starConvex
      (Metric.mem_ball_self hr_pos), hdom, hinj, fun ⟨z, hz⟩ ↦ ?_⟩
  have hinj_d : Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_; let w' : TangentSpace I p := w
    have hinner := inner_mfderiv_riemannianExp_of_hessian_eq hk hf hfp hgp hhess
      (Metric.ball_subset_closedBall hz) w' w'
    rw [show mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z w' = 0 from hw,
      inner_zero_left] at hinner
    have hs_pos : 0 < curvatureSine (k * ‖z‖ ^ 2) 1 := by
      refine curvatureSine_pos zero_lt_one fun hpos ↦ ?_
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hpos
      rw [Real.sqrt_mul hk.le, Real.sqrt_sq hz_pos.le, one_lt_div (mul_pos hsqrt_pos hz_pos)]
      exact (lt_div_iff₀' hsqrt_pos).mp (mem_ball_zero_iff.mp hz)
    have hnn₁ := real_inner_self_nonneg (x := (ℝ ∙ z).starProjection w')
    have hnn₂ := real_inner_self_nonneg (x := w' - (ℝ ∙ z).starProjection w')
    have ha0 : ⟪(ℝ ∙ z).starProjection w', (ℝ ∙ z).starProjection w'⟫_ℝ = 0 := by
      nlinarith [pow_pos hs_pos 2]
    have hb0 : ⟪w' - (ℝ ∙ z).starProjection w', w' - (ℝ ∙ z).starProjection w'⟫_ℝ = 0 := by
      nlinarith [pow_pos hs_pos 2]
    exact (sub_eq_zero.1 ((inner_self_eq_zero (𝕜 := ℝ)).1 hb0)).trans
      ((inner_self_eq_zero (𝕜 := ℝ)).1 ha0)
  let e := (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z).toLinearMap
    |>.linearEquivOfInjective hinj_d (by simp [TauCeti.finrank_tangentSpace])
  exact isLocalDiffeomorphAt_of_mfderiv_eq (contMDiffOn_riemannianExp p)
    (isOpen_expDomain p) (hdom hz) BoundarylessManifold.isInteriorPoint (by simp)
    (e := e.toContinuousLinearEquiv) (by ext; simp [e])

omit [CompactSpace M] in
private theorem exists_riemannianIsometry_normalBall_of_pullback
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    {p : M} {p₀ : N} {r k : ℝ} (hfin : Module.finrank ℝ E = Module.finrank ℝ F)
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hU₀ : IsNormalDomain J N p₀ (Metric.ball 0 r))
    (hK₀ : (leviCivitaConnection J N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection J) k)
    (hpull : ∀ z ∈ Metric.ball (0 : TangentSpace I p) r, ∀ w₁ w₂ : TangentSpace I p,
      ⟪mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z w₁,
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z w₂⟫_ℝ =
        ⟪(ℝ ∙ z).starProjection w₁, (ℝ ∙ z).starProjection w₂⟫_ℝ +
          curvatureSine (k * ‖z‖ ^ 2) 1 ^ 2 *
            ⟪w₁ - (ℝ ∙ z).starProjection w₁, w₂ - (ℝ ∙ z).starProjection w₂⟫_ℝ) :
    Nonempty (RiemannianIsometry I J
      (⟨riemannianExp I M p '' Metric.ball 0 r, hU.isOpen_image⟩ : Opens M)
      (⟨riemannianExp J N p₀ '' Metric.ball 0 r, hU₀.isOpen_image⟩ : Opens N)) := by
  have hfin_ts : Module.finrank ℝ (TangentSpace I p) = Module.finrank ℝ (TangentSpace J p₀) := by
    rw [TauCeti.finrank_tangentSpace (I := I), TauCeti.finrank_tangentSpace (I := J), hfin]
  let L : TangentSpace I p ≃ₗᵢ[ℝ] TangentSpace J p₀ :=
    ((stdOrthonormalBasis ℝ (TangentSpace I p)).reindex (finCongr hfin_ts)).repr.trans
      (stdOrthonormalBasis ℝ (TangentSpace J p₀)).repr.symm
  let φL : TangentSpace I p →L[ℝ] TangentSpace J p₀ := L.toContinuousLinearEquiv
  let U_M : Opens M := ⟨riemannianExp I M p '' Metric.ball 0 r, hU.isOpen_image⟩
  let U_N : Opens N := ⟨riemannianExp J N p₀ '' Metric.ball 0 r, hU₀.isOpen_image⟩
  have hL_ball : MapsTo L (Metric.ball (0 : TangentSpace I p) r)
      (Metric.ball (0 : TangentSpace J p₀) r) :=
    fun v hv ↦ by rw [mem_ball_zero_iff, L.norm_map]; exact mem_ball_zero_iff.mp hv
  have hLs_ball : MapsTo L.symm (Metric.ball (0 : TangentSpace J p₀) r)
      (Metric.ball (0 : TangentSpace I p) r) :=
    fun v hv ↦ by rw [mem_ball_zero_iff, L.symm.norm_map]; exact mem_ball_zero_iff.mp hv
  let fMap : U_M → U_N := fun x ↦ ⟨riemannianExp J N p₀
    (φL (riemannianLog I M p (Metric.ball 0 r) x.val)),
    mem_image_of_mem _ (hL_ball (riemannianLog_mem x.property))⟩
  let gMap : U_N → U_M := fun y ↦ ⟨riemannianExp I M p
    (L.symm (riemannianLog J N p₀ (Metric.ball 0 r) y.val)),
    mem_image_of_mem _ (hLs_ball (riemannianLog_mem y.property))⟩
  have hf_sm : ContMDiff I J ∞ fMap := (ContMDiff.subtypeVal_comp_iff U_N fMap).1 <|
    ((contMDiffOn_riemannianExp p₀).mono hU₀.subset_expDomain).comp_contMDiff
      (φL.contMDiff.comp (hU.contMDiffOn_riemannianLog.comp_contMDiff contMDiff_subtypeVal
        fun x ↦ x.property)) fun x ↦ hL_ball (riemannianLog_mem x.property)
  have hg_sm : ContMDiff J I ∞ gMap := (ContMDiff.subtypeVal_comp_iff U_M gMap).1 <|
    ((contMDiffOn_riemannianExp p).mono hU.subset_expDomain).comp_contMDiff
      (L.symm.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.comp
        (hU₀.contMDiffOn_riemannianLog.comp_contMDiff contMDiff_subtypeVal fun y ↦ y.property))
      fun y ↦ hLs_ball (riemannianLog_mem y.property)
  have hleft (x : U_M) : gMap (fMap x) = x := Subtype.ext <| by
    change riemannianExp I M p (L.symm (riemannianLog J N p₀ (Metric.ball 0 r)
      (riemannianExp J N p₀ (L (riemannianLog I M p (Metric.ball 0 r) x.val))))) = x.val
    rw [hU₀.riemannianLog_riemannianExp (hL_ball
        (riemannianLog_mem x.property)), L.symm_apply_apply,
      riemannianExp_riemannianLog x.property]
  have hright (y : U_N) : fMap (gMap y) = y := Subtype.ext <| by
    change riemannianExp J N p₀ (L (riemannianLog I M p (Metric.ball 0 r)
      (riemannianExp I M p (L.symm (riemannianLog J N p₀ (Metric.ball 0 r) y.val))))) = y.val
    rw [hU.riemannianLog_riemannianExp (hLs_ball
        (riemannianLog_mem y.property)), L.apply_symm_apply,
      riemannianExp_riemannianLog y.property]
  refine ⟨⟨⟨⟨fMap, gMap, hleft, hright⟩, hf_sm, hg_sm⟩, fun x u₁ u₂ ↦ ?_⟩⟩
  set v := riemannianLog I M p (Metric.ball 0 r) x.val
  have hv := riemannianLog_mem x.property; have hv_exp := riemannianExp_riemannianLog x.property
  have hLv := hL_ball hv
  let w : TangentSpace I x → TangentSpace I p := fun u ↦
    mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p (Metric.ball 0 r)) x.val
      (mfderiv I I (Subtype.val : U_M → M) x u)
  have hval_M (u : TangentSpace I x) : tCastIso (I := I) hv_exp
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v (w u)) =
      mfderiv I I (Subtype.val : U_M → M) x u := by
    have hw_eq : (w u : TangentSpace 𝓘(ℝ, TangentSpace I p) v) =
        mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p (Metric.ball 0 r))
          (riemannianExp I M p v)
          ((tCastIso (I := I) hv_exp).symm (mfderiv I I (Subtype.val : U_M → M) x u)) := by
      dsimp only [w]; generalize hq : riemannianExp I M p v = q at hv_exp ⊢; subst hv_exp; rfl
    have h1 : mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v (w u) =
        (tCastIso (I := I) hv_exp).symm (mfderiv I I (Subtype.val : U_M → M) x u) := by
      rw [hw_eq]; exact DFunLike.congr_fun
        (hU.mfderiv_riemannianExp_comp_mfderiv_riemannianLog hv) _
    exact (congrArg (tCastIso (I := I) hv_exp) h1).trans
      (LinearIsometryEquiv.apply_symm_apply _ _)
  have hval_N (u : TangentSpace I x) :
      mfderiv J J (Subtype.val : U_N → N) (fMap x) (mfderiv I J fMap x u) =
        mfderiv 𝓘(ℝ, TangentSpace J p₀) J (riemannianExp J N p₀) (L v) (L (w u)) := by
    have hd1 : MDifferentiableAt I I (Subtype.val : U_M → M) x :=
      (contMDiff_subtypeVal (n := ∞)).mdifferentiableAt (by simp)
    have hd2 := hU.mdifferentiableAt_riemannianLog x.property
    have hd3 : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace J p₀) φL v :=
      (φL.contMDiff (n := ∞)).mdifferentiableAt (by simp)
    have hd4 : MDifferentiableAt 𝓘(ℝ, TangentSpace J p₀) J (riemannianExp J N p₀) (φL v) :=
      ((contMDiffOn_riemannianExp p₀).contMDiffAt
        ((isOpen_expDomain p₀).mem_nhds (hU₀.subset_expDomain hLv))).mdifferentiableAt (by simp)
    have hL_d : mfderiv 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace J p₀) φL v (w u) = L (w u) := by
      rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]; rfl
    exact (mfderiv_comp_apply x ((contMDiff_subtypeVal (n := ∞)).mdifferentiableAt (by simp))
        (hf_sm.mdifferentiableAt (by simp)) u).symm.trans
      ((mfderiv_comp_apply x hd4 (hd3.comp x (hd2.comp x hd1)) u).trans (by
        rw [mfderiv_comp_apply x hd3 (hd2.comp x hd1) u, mfderiv_comp_apply x hd2 hd1 u]
        exact congrArg (mfderiv 𝓘(ℝ, TangentSpace J p₀) J (riemannianExp J N p₀) (L v)) hL_d))
  have hproj (z : TangentSpace I p) :
      (ℝ ∙ L v).starProjection (L z) = L ((ℝ ∙ v).starProjection z) := by
    rw [Submodule.starProjection_singleton, Submodule.starProjection_singleton]
    simp only [RCLike.ofReal_real_eq_id, id_eq, L.inner_map_map, L.norm_map, map_smul]
  have hN := inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt (hU₀.subset_expDomain hLv)
    (fun _ _ ↦ hK₀.hasSectionalCurvatureAt _) (L (w u₁)) (L (w u₂))
  change ⟪mfderiv I J fMap x u₁, mfderiv I J fMap x u₂⟫_ℝ = ⟪u₁, u₂⟫_ℝ
  rw [inner_tangentSpace_open, inner_tangentSpace_open]
  change ⟪tangentSpaceOpenEquiv (I := J) (fMap x) (mfderiv I J fMap x u₁),
      tangentSpaceOpenEquiv (I := J) (fMap x) (mfderiv I J fMap x u₂)⟫_ℝ =
    ⟪tangentSpaceOpenEquiv (I := I) x u₁, tangentSpaceOpenEquiv (I := I) x u₂⟫_ℝ
  have hsub_N (u) : tangentSpaceOpenEquiv (I := J) (fMap x) u =
      mfderiv J J (Subtype.val : U_N → N) (fMap x) u := by rw [mfderiv_subtype_val]; rfl
  have hsub_M (u) : tangentSpaceOpenEquiv (I := I) x u =
      mfderiv I I (Subtype.val : U_M → M) x u := by rw [mfderiv_subtype_val]; rfl
  rw [hsub_N, hsub_N, hsub_M, hsub_M, hval_N, hval_N]
  change ⟪mfderiv 𝓘(ℝ, TangentSpace J p₀) J (riemannianExp J N p₀) (L v) (L (w u₁)),
      mfderiv 𝓘(ℝ, TangentSpace J p₀) J (riemannianExp J N p₀) (L v) (L (w u₂))⟫_ℝ = _
  rw [hN, hproj (w u₁), hproj (w u₂), ← map_sub, ← map_sub, L.inner_map_map, L.inner_map_map,
    L.norm_map, ← hpull v hv (w u₁) (w u₂), ← (tCastIso (I := I) hv_exp).inner_map_map,
    hval_M u₁, hval_M u₂]

/-- **Constant sectional curvature on the normal hemisphere `U_p = exp_p '' B(0, π / √k)`**:
if `1 ≤ finrank ℝ E`, `f p = 1`, `∇f(p) = 0`, and `Hess f = -k f g` (`k > 0`), then `(M, g)` has
constant sectional curvature `k` at every point of `exp_p '' Metric.ball 0 (Real.pi / Real.sqrt k)`.
-/
theorem hasSectionalCurvatureAt_on_ball_of_hessian_eq
    (hdim : 1 ≤ Module.finrank ℝ E) {k : ℝ} (hk : 0 < k) {p : M} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfp : f p = 1) (hgp : mgradient I f p = 0)
    (hhess : ∀ (x : M) (u w : TangentSpace I x), hessian I f x u w = -k * f x * ⟪u, w⟫_ℝ)
    {q : M} (hq : q ∈ riemannianExp I M p '' Metric.ball 0 (Real.pi / Real.sqrt k)) :
    (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) q k := by
  set d := Module.finrank ℝ E - 1; have hd_succ : d + 1 = Module.finrank ℝ E := by omega
  set r : ℝ := Real.pi / Real.sqrt k
  have hU := isNormalDomain_ball_pi_div_sqrt_of_hessian_eq hk hf hfp hgp hhess
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) = d + 1 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let gS := TauCeti.sphereModelMetric d hk
  let _ : RiemannianBundle (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
      TangentSpace (𝓡 (d + 1)) x) := ⟨gS.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 (d + 1)) ∞ (EuclideanSpace ℝ (Fin (d + 1)))
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
        TangentSpace (𝓡 (d + 1)) x) := Bundle.instIsContMDiffRiemannianBundle gS
  let p₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have hK₀ := TauCeti.hasConstantSectionalCurvature_sphereModel d hk
  have hU₀ := TauCeti.isNormalDomain_ball_sphereModel d hk
    (div_pos Real.pi_pos (Real.sqrt_pos.mpr hk)) le_rfl p₀
  obtain ⟨Φ⟩ := exists_riemannianIsometry_normalBall_of_pullback
    (by rw [finrank_euclideanSpace_fin, hd_succ]) hU hU₀ hK₀ fun _ hz w₁ w₂ ↦
      inner_mfderiv_riemannianExp_of_hessian_eq hk hf hfp hgp hhess
        (Metric.ball_subset_closedBall hz) w₁ w₂
  let U_M : Opens M := ⟨riemannianExp I M p '' Metric.ball 0 r, hU.isOpen_image⟩
  let U_N : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :=
    ⟨riemannianExp (𝓡 (d + 1)) _ p₀ '' Metric.ball 0 r, hU₀.isOpen_image⟩
  have h1 := (hasSectionalCurvatureAt_iff_of_isLocalRiemannianIsometry
    (isLocalRiemannianIsometry_subtypeVal_open U_N) (Φ ⟨q, hq⟩) k).mp
    (hK₀.hasSectionalCurvatureAt (Φ ⟨q, hq⟩).val)
  exact (hasSectionalCurvatureAt_iff_of_isLocalRiemannianIsometry
    (isLocalRiemannianIsometry_subtypeVal_open U_M) ⟨q, hq⟩ k).mpr
    ((Φ.hasSectionalCurvatureAt_map_iff ⟨q, hq⟩ k).mp h1)

end PullbackAndNormalBall

/-! ### 4. Single Antipode, Clopen Hemisphere Cover, and Obata / Lichnerowicz–Obata Theorems -/

section GlobalRigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [CompactSpace M] [ConnectedSpace M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [ConnectedSpace M] in
private theorem riemannianExp_sphere_const_of_hessian_eq
    (hn : 2 ≤ Module.finrank ℝ E) {k : ℝ} (hk : 0 < k) {p : M} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfp : f p = 1) (hgp : mgradient I f p = 0)
    (hhess : ∀ (x : M) (u w : TangentSpace I x), hessian I f x u w = -k * f x * ⟪u, w⟫_ℝ) :
    ∃ q₀ : M, (∀ z ∈ Metric.sphere (0 : TangentSpace I p) (Real.pi / Real.sqrt k),
        riemannianExp I M p z = q₀) ∧ f q₀ = -1 ∧ mgradient I f q₀ = 0 ∧
      ∀ v : TangentSpace I p, ‖v‖ = 1 →
        ∃ w₀ : TangentSpace I q₀, ‖w₀‖ = 1 ∧
          riemannianExp I M q₀ ((Real.pi / Real.sqrt k) • w₀) = p := by
  have hsqrt_pos := Real.sqrt_pos.mpr hk; set r : ℝ := Real.pi / Real.sqrt k
  have hr_pos := div_pos Real.pi_pos hsqrt_pos
  have hnt : Nontrivial (TangentSpace I p) :=
    (Module.finrank_pos_iff (R := ℝ)).mp (by rw [TauCeti.finrank_tangentSpace]; omega)
  obtain ⟨v₀, hv₀⟩ := (NormedSpace.sphere_nonempty (E := TangentSpace I p) (x := 0) (r := 1)).2
    zero_le_one
  have hv₀' : ‖v₀‖ = 1 := mem_sphere_zero_iff_norm.mp hv₀
  set q₀ : M := riemannianExp I M p (r • v₀)
  have hconst_circle (v w : TangentSpace I p) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
      (hvw : ⟪w, v⟫_ℝ = 0) (s : ℝ) :
      riemannianExp I M p (r • (Real.cos s • v + Real.sin s • w)) =
        riemannianExp I M p (r • v) := by
    let u : ℝ → TangentSpace I p := fun θ ↦ Real.cos θ • v + Real.sin θ • w
    let σ : ℝ → M := fun θ ↦ riemannianExp I M p (r • u θ)
    have hσ_md : MDifferentiable 𝓘(ℝ, ℝ) I σ := fun θ ↦ by
      have hexp := contMDiffOn_univ.mp (expDomain_eq_univ_of_compactSpace (I := I) (M := M) p ▸
        contMDiffOn_riemannianExp (I := I) (M := M) p)
      exact ((hexp.comp (contMDiff_iff_contDiff.mpr (by fun_prop))) θ).mdifferentiableAt (by simp)
    have hmf_zero (θ : ℝ) : mfderiv 𝓘(ℝ, ℝ) I σ θ = 0 := by
      let u' : TangentSpace I p := -Real.sin θ • v + Real.cos θ • w
      have hvw' : ⟪v, w⟫_ℝ = 0 := by rwa [real_inner_comm]
      have hu_norm :=
        norm_cos_sin_unit hv hw hvw' (Real.cos θ) (Real.sin θ) (Real.cos_sq_add_sin_sq θ)
      have hu'_norm : ‖u'‖ = 1 := norm_cos_sin_unit hv hw hvw' (-Real.sin θ) (Real.cos θ)
        (by rw [neg_sq, Real.sin_sq_add_cos_sq])
      have hu'u : ⟪u', u θ⟫_ℝ = 0 := by
        dsimp [u', u]; simp only [inner_add_left, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_self_eq_norm_sq, hv, hw, hvw', hvw]; ring
      have hγ := (isGeodesicCurveOn_univ.mpr (isGeodesicCurve_expRay p (u θ))).mono
        (uniqueDiffOn_Icc hr_pos) (subset_univ _)
      have hJ_pi := mfderiv_riemannianExp_smul_eq_sin_div_sqrt_smul_of_hessian_eq
        hk hf hfp hgp hhess hu_norm hu'_norm hu'u hγ ⟨hr_pos.le, le_rfl⟩
      rw [show Real.sqrt k * r = Real.pi from mul_div_cancel₀ _ hsqrt_pos.ne', Real.sin_pi,
        zero_div, zero_smul] at hJ_pi
      have hvel := curveVelocity_riemannianExp_circle p v w r θ
      change curveVelocity I σ θ =
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • u θ) (r • u') at hvel
      rw [(hasMFDerivAt_curveVelocity (hσ_md θ)).mfderiv, hvel, hJ_pi,
        ContinuousLinearMap.smulRight_zero]; rfl
    simpa [σ, u] using hσ_md.apply_eq_of_mfderiv_eq_zero hmf_zero s 0
  have hunit_const (v : TangentSpace I p) (hv : ‖v‖ = 1) : riemannianExp I M p (r • v) = q₀ := by
    set c : ℝ := ⟪v₀, v⟫_ℝ with hc_def; let z_orth : TangentSpace I p := v - c • v₀
    have hz_v₀ : ⟪z_orth, v₀⟫_ℝ = 0 := by
      dsimp [z_orth]; rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        hv₀', one_pow, mul_one, real_inner_comm v₀ v, ← hc_def, sub_self]
    by_cases hz0 : z_orth = 0
    · obtain ⟨w, hw, hwv₀⟩ : ∃ w : TangentSpace I p, ‖w‖ = 1 ∧ ⟪w, v₀⟫_ℝ = 0 := by
        have hbot : (ℝ ∙ v₀)ᗮ ≠ ⊥ := fun hbot ↦ by
          have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v₀)
          rw [hbot, finrank_bot, add_zero, TauCeti.finrank_tangentSpace] at hadd
          have hle :=
            finrank_span_singleton (K := ℝ) ((norm_ne_zero_iff (a := v₀)).mp (by simp [hv₀']))
          omega
        obtain ⟨u, hu_mem, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        exact ⟨‖u‖⁻¹ • u, norm_inv_smul_unit (norm_pos_iff.mpr hu0),
          by rw [real_inner_smul_left, Submodule.mem_orthogonal_singleton_iff_inner_left.mp hu_mem,
            mul_zero]⟩
      have hvc : v = c • v₀ := sub_eq_zero.mp hz0
      have hc_sq : c ^ 2 = 1 := by
        have h1 : ‖v‖ ^ 2 = c ^ 2 * ‖v₀‖ ^ 2 := by
          rw [hvc, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        rw [hv, hv₀', one_pow, mul_one] at h1; exact h1.symm
      rcases sq_eq_one_iff.mp hc_sq with hc1 | hc1
      · rw [hvc, hc1, one_smul]
      · simpa [hvc, hc1] using hconst_circle v₀ w hv₀' hw hwv₀ Real.pi
    · have hc_abs : |c| ≤ 1 := by
        have h1 := abs_real_inner_le_norm v₀ v; rwa [hv₀', hv, mul_one] at h1
      let θ : ℝ := Real.arccos c
      have hcosθ : Real.cos θ = c := Real.cos_arccos (abs_le.mp hc_abs).1 (abs_le.mp hc_abs).2
      have hz_sq : ‖z_orth‖ ^ 2 = Real.sin θ ^ 2 := by
        dsimp [z_orth]; rw [norm_sub_sq_real, hv, norm_smul, Real.norm_eq_abs, hv₀', mul_one,
          sq_abs, real_inner_smul_right, real_inner_comm v₀ v, ← hc_def]
        have hsc := Real.sin_sq_add_cos_sq θ; rw [hcosθ] at hsc; nlinarith
      have hz_pos := norm_pos_iff.mpr hz0; let w : TangentSpace I p := ‖z_orth‖⁻¹ • z_orth
      have hw := norm_inv_smul_unit hz_pos
      have hv_eq : Real.cos θ • v₀ + Real.sin θ • w = v := by
        rw [hcosθ, ← (sq_eq_sq₀ (norm_nonneg _) (Real.sin_nonneg_of_mem_Icc
          ⟨Real.arccos_nonneg c, Real.arccos_le_pi c⟩)).mp hz_sq]
        dsimp [w]; rw [smul_inv_smul₀ hz_pos.ne']; dsimp [z_orth]; abel
      rw [← hv_eq]
      exact hconst_circle v₀ w hv₀' hw (by rw [real_inner_smul_left, hz_v₀, mul_zero]) θ
  have hsphere : ∀ z ∈ Metric.sphere (0 : TangentSpace I p) r, riemannianExp I M p z = q₀ :=
    fun z hz ↦ by
      rw [← smul_inv_smul₀ hr_pos.ne' z]; exact hunit_const (r⁻¹ • z) (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
          mem_sphere_zero_iff_norm.mp hz, inv_mul_cancel₀ hr_pos.ne'])
  have hfq₀ : f q₀ = -1 := by
    change f (riemannianExp I M p (r • v₀)) = -1
    rw [apply_riemannianExp_smul_eq_cos_of_hessian_eq hk hf hfp hgp hhess hv₀' r,
      show Real.sqrt k * r = Real.pi from mul_div_cancel₀ _ hsqrt_pos.ne', Real.cos_pi]
  have hgq₀ : mgradient I f q₀ = 0 := by
    have hW := mgradient_riemannianExp_smul_add_sin_smul_eq_zero_of_hessian_eq
      hk hf hfp hgp hhess hv₀' r
    rwa [show Real.sqrt k * r = Real.pi from mul_div_cancel₀ _ hsqrt_pos.ne',
      Real.sin_pi, mul_zero, zero_smul, add_zero] at hW
  refine ⟨q₀, hsphere, hfq₀, hgq₀, fun v hv ↦ ?_⟩
  let γ : ℝ → M := fun s ↦ riemannianExp I M p (s • v)
  have hγr : γ r = q₀ := hunit_const v hv
  let w₀ : TangentSpace I q₀ := -(hγr ▸ curveVelocity I γ r)
  have hw₀ : ‖w₀‖ = 1 := by
    dsimp [w₀]; rw [norm_neg]
    have hcast : ∀ (q' : M) (hq' : q' = q₀) (u : TangentSpace I q'),
        ‖(hq' ▸ u : TangentSpace I q₀)‖ = ‖u‖ := fun q' hq' u ↦ by subst hq'; rfl
    rw [hcast (γ r) hγr, norm_curveVelocity_expRay, hv]
  refine ⟨w₀, hw₀, ?_⟩
  have hdom : expDomain I M p = univ := expDomain_eq_univ_of_compactSpace p
  have hflow := maximalGeodesic_add (I := I) (M := M) (p := p) (v := v) (t := r) (s := -r)
    (by rw [geodesicInterval_eq_preimage_expDomain, hdom]; exact mem_univ _)
    (by rw [geodesicInterval_eq_preimage_expDomain, hdom]; exact mem_univ _)
  rw [add_neg_cancel, ← riemannianExp_smul, zero_smul, riemannianExp_zero] at hflow
  have hvel_cast : curveVelocityWithin I (maximalGeodesic I M p v) (geodesicInterval I M p v) r =
      curveVelocity I γ r := by
    rw [curveVelocityWithin_of_mem_nhds (isOpen_geodesicInterval.mem_nhds
      (by rw [geodesicInterval_eq_preimage_expDomain, hdom]; exact mem_univ _))]
    congr 1; funext s; exact (riemannianExp_smul p v s).symm
  rw [hvel_cast] at hflow
  have hcast_exp : maximalGeodesic I M (maximalGeodesic I M p v r) (curveVelocity I γ r) (-r) =
      maximalGeodesic I M q₀ (-w₀) (-r) := by
    dsimp [w₀]; rw [neg_neg]
    have s1 : ∀ {x y : M}, x = y → ∀ u : TangentSpace I y,
        maximalGeodesic I M x u (-r) = maximalGeodesic I M y u (-r) := fun h _ ↦ by cases h; rfl
    have s2 : ∀ {x y : M} (h : x = y) (u : TangentSpace I x), maximalGeodesic I M x u (-r) =
        maximalGeodesic I M y (h ▸ u) (-r) := fun h _ ↦ by cases h; rfl
    exact (s1 (riemannianExp_smul p v r).symm _).trans (s2 hγr _)
  rw [hcast_exp] at hflow
  have hexp_neg : riemannianExp I M q₀ (r • w₀) = maximalGeodesic I M q₀ (-w₀) (-r) := by
    rw [riemannianExp_smul, show maximalGeodesic I M q₀ w₀ r =
        maximalGeodesic I M q₀ ((-1 : ℝ) • (-w₀)) r by rw [neg_one_smul, neg_neg],
      maximalGeodesic_smul (by simp only [geodesicInterval_eq_preimage_expDomain,
        expDomain_eq_univ_of_compactSpace, preimage_univ, mem_univ]), neg_one_mul]
  exact hexp_neg.trans hflow.symm

/-- **Antipode and global constant sectional curvature under Obata's Hessian equation**:
under the normalized Obata hypotheses (`f p = 1`, `∇f(p) = 0`, `Hess f = -k f g`, `k > 0`,
`2 ≤ finrank ℝ E`), there exists a unique antipode `q₀` of `p` with `f q₀ = -1`, `M` has constant
sectional curvature `k` everywhere, and `π / √k ≤ dist p q₀`. -/
theorem exists_antipode_and_hasSectionalCurvatureAt_of_hessian_eq [IsRiemannianManifold I M]
    (hn : 2 ≤ Module.finrank ℝ E) {k : ℝ} (hk : 0 < k) {p : M} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfp : f p = 1) (hgp : mgradient I f p = 0)
    (hhess : ∀ (x : M) (u w : TangentSpace I x), hessian I f x u w = -k * f x * ⟪u, w⟫_ℝ) :
    ∃ q₀ : M, f q₀ = -1 ∧ Real.pi / Real.sqrt k ≤ dist p q₀ ∧
      ∀ x : M, (leviCivitaConnection I M).HasSectionalCurvatureAt
        (isMetricCompatible_leviCivitaConnection I) x k := by
  have hdim : 1 ≤ Module.finrank ℝ E := by omega
  have hsqrt_pos := Real.sqrt_pos.mpr hk; set r : ℝ := Real.pi / Real.sqrt k
  have hr_pos := div_pos Real.pi_pos hsqrt_pos
  obtain ⟨q₀, hSp, hfq₀, hgq₀, hret⟩ :=
    riemannianExp_sphere_const_of_hessian_eq hn hk hf hfp hgp hhess
  have hneg_fp : (-f) q₀ = 1 := by simp [hfq₀]
  have hneg_gp : mgradient I (-f) q₀ = 0 := by simp [hgq₀]
  have hneg_hess (x : M) (u w : TangentSpace I x) :
      hessian I (-f) x u w = -k * (-f) x * ⟪u, w⟫_ℝ := by
    rw [show -f = (-1 : ℝ) • f from (neg_one_smul ℝ f).symm,
      hessian_smul I (-1) (hf.of_le (by simp)), hhess x u w]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  obtain ⟨p', hSq₀, -, -, -⟩ :=
    riemannianExp_sphere_const_of_hessian_eq hn hk hf.neg hneg_fp hneg_gp hneg_hess
  have hnt : Nontrivial (TangentSpace I p) :=
    (Module.finrank_pos_iff (R := ℝ)).mp (by rw [TauCeti.finrank_tangentSpace]; omega)
  obtain ⟨v₀, hv₀⟩ := (NormedSpace.sphere_nonempty (E := TangentSpace I p) (x := 0) (r := 1)).2
    zero_le_one
  obtain ⟨w₀, hw₀, hret₀⟩ := hret v₀ (mem_sphere_zero_iff_norm.mp hv₀)
  have hp'_eq : p' = p := (hSq₀ (r • w₀) (by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hr_pos.le,
      hw₀, mul_one])).symm.trans hret₀
  rw [hp'_eq] at hSq₀
  let Up : Set M := riemannianExp I M p '' Metric.ball 0 r
  let Uq₀ : Set M := riemannianExp I M q₀ '' Metric.ball 0 r
  have hp_mem : p ∈ Up := ⟨0, Metric.mem_ball_self hr_pos, riemannianExp_zero p⟩
  have hq₀_mem : q₀ ∈ Uq₀ := ⟨0, Metric.mem_ball_self hr_pos, riemannianExp_zero q₀⟩
  have hunion_eq : Up ∪ Uq₀ = (riemannianExp I M p '' Metric.closedBall 0 r) ∪
      (riemannianExp I M q₀ '' Metric.closedBall 0 r) := by
    refine Subset.antisymm (union_subset_union
        (image_mono Metric.ball_subset_closedBall) (image_mono Metric.ball_subset_closedBall))
      (union_subset ?_ ?_)
    · rw [← Metric.ball_union_sphere, image_union]; exact union_subset subset_union_left
        (image_subset_iff.mpr fun z hz ↦ Or.inr (hSp z hz ▸ hq₀_mem))
    · rw [← Metric.ball_union_sphere, image_union]; exact union_subset subset_union_right
        (image_subset_iff.mpr fun z hz ↦ Or.inl (hSq₀ z hz ▸ hp_mem))
  have hunion_open : IsOpen (Up ∪ Uq₀) :=
    (isNormalDomain_ball_pi_div_sqrt_of_hessian_eq hk hf hfp hgp hhess).isOpen_image.union
      ((isNormalDomain_ball_pi_div_sqrt_of_hessian_eq hk
        hf.neg hneg_fp hneg_gp hneg_hess).isOpen_image)
  have hunion_closed : IsClosed (Up ∪ Uq₀) := by
    rw [hunion_eq]
    exact ((isCompact_riemannianExp_image_closedBall p
      (by rw [expDomain_eq_univ_of_compactSpace]; exact subset_univ _)).union
      (isCompact_riemannianExp_image_closedBall q₀
        (by rw [expDomain_eq_univ_of_compactSpace]; exact subset_univ _))).isClosed
  have hunion_univ : Up ∪ Uq₀ = Set.univ :=
    IsClopen.eq_univ ⟨hunion_closed, hunion_open⟩ ⟨p, Or.inl hp_mem⟩
  have hK (x : M) : (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) x k := by
    rcases (hunion_univ ▸ mem_univ x : x ∈ Up ∪ Uq₀) with hxp | hxq
    · exact hasSectionalCurvatureAt_on_ball_of_hessian_eq hdim hk hf hfp hgp hhess hxp
    · exact hasSectionalCurvatureAt_on_ball_of_hessian_eq
        hdim hk hf.neg hneg_fp hneg_gp hneg_hess hxq
  have hdist : r ≤ dist p q₀ := by
    obtain ⟨w, hw_exp, hw_edist⟩ :=
      exists_riemannianExp_eq_and_enorm_eq_riemannianEDist_of_compactSpace (I := I) p q₀
    have hw_norm : ‖w‖ = dist p q₀ := by
      rw [← IsRiemannianManifold.out (I := I) p q₀, edist_dist, ← ofReal_norm] at hw_edist
      exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg w) dist_nonneg).mp hw_edist
    have hcos_dist : Real.cos (Real.sqrt k * dist p q₀) = -1 := by
      rw [← hw_norm, ← apply_riemannianExp_eq_cos_norm_of_hessian_eq hk hf hfp hgp hhess w,
        hw_exp, hfq₀]
    by_contra hlt; push Not at hlt
    have heq_pi := Real.strictAntiOn_cos.injOn
      ⟨mul_nonneg hsqrt_pos.le dist_nonneg, ((lt_div_iff₀' hsqrt_pos).mp hlt).le⟩
      ⟨Real.pi_pos.le, le_rfl⟩ (hcos_dist.trans Real.cos_pi.symm)
    have hdist_eq : dist p q₀ = r := (eq_div_iff hsqrt_pos.ne').mpr (by rw [mul_comm]; exact heq_pi)
    linarith
  exact ⟨q₀, hfq₀, hdist, hK⟩

/-- **Obata's Sphere Rigidity Theorem (1962)**: if `(M, g)` is a compact, connected, boundaryless
smooth Riemannian `n`-manifold (`2 ≤ n = Module.finrank ℝ E`) admitting a non-constant smooth
function `u : M → ℝ` with `hessian I u x v w = -k * u x * ⟪v, w⟫` for some `k > 0`, then `(M, g)`
is globally smoothly isometric to the round `n`-sphere of radius `1 / √k`. -/
theorem exists_riemannianIsometry_sphereRoundMetricOfRadius_of_hessian_eq
    [IsRiemannianManifold I M]
    (hn : 2 ≤ Module.finrank ℝ E) {k : ℝ} (hk : 0 < k) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hnc : ∃ x y : M, u x ≠ u y)
    (hhess : ∀ (x : M) (v w : TangentSpace I x), hessian I u x v w = -k * u x * ⟪v, w⟫_ℝ) :
    Nonempty (RiemannianIsometry I (𝓡 (Module.finrank ℝ E)) M
      (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) (n := Module.finrank ℝ E)
        (1 / Real.sqrt k) (one_div_pos.mpr (Real.sqrt_pos.mpr hk))))) := by
  obtain ⟨p, -, -, hgp, _, hup_pos, _, _⟩ := exists_max_min_eq_neg_of_hessian_eq hk hu hnc hhess
  let f : M → ℝ := fun x ↦ (u p)⁻¹ * u x
  have hgp_f : mgradient I f p = 0 := by
    change mgradient I ((u p)⁻¹ • u) p = 0; rw [mgradient_smul, Pi.smul_apply, hgp, smul_zero]
  have hhess_f (x : M) (v w : TangentSpace I x) : hessian I f x v w = -k * f x * ⟪v, w⟫_ℝ := by
    rw [show f = (u p)⁻¹ • u from rfl, hessian_smul I (u p)⁻¹ (hu.of_le (by simp)), hhess x v w]
    dsimp [f]; ring
  obtain ⟨q₀, -, hdist, hK⟩ := exists_antipode_and_hasSectionalCurvatureAt_of_hessian_eq hn hk
    (contMDiff_const.mul hu) (inv_mul_cancel₀ hup_pos.ne') hgp_f hhess_f
  exact exists_riemannianIsometry_sphereRoundMetricOfRadius_of_dist_ge hn hk hK ⟨p, q₀, hdist⟩

/-- **Lichnerowicz–Obata Eigenvalue Rigidity Theorem**: if `(M, g)` is a compact, connected,
boundaryless smooth Riemannian `n`-manifold (`2 ≤ n = Module.finrank ℝ E`) satisfying
`Ric(v, v) ≥ (n - 1) * k * ‖v‖²` (`k > 0`) and admitting a non-constant smooth eigenfunction
`u : M → ℝ` with `Δu = -n * k * u`, then `(M, g)` is globally smoothly isometric to the round
`n`-sphere of radius `1 / √k`. -/
theorem exists_riemannianIsometry_sphereRoundMetricOfRadius_of_laplaceBeltrami_eq
    [IsRiemannianManifold I M]
    (hn : 2 ≤ Module.finrank ℝ E) {k : ℝ} (hk : 0 < k)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * k * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x v v)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hnc : ∃ x y : M, u x ≠ u y)
    (heig : ∀ x : M, laplaceBeltrami I u x = -(Module.finrank ℝ E : ℝ) * k * u x) :
    Nonempty (RiemannianIsometry I (𝓡 (Module.finrank ℝ E)) M
      (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) (n := Module.finrank ℝ E)
        (1 / Real.sqrt k) (one_div_pos.mpr (Real.sqrt_pos.mpr hk))))) := by
  let _ : MeasurableSpace M := borel M; have _ : BorelSpace M := ⟨rfl⟩
  exact exists_riemannianIsometry_sphereRoundMetricOfRadius_of_hessian_eq hn hk hu hnc
    (hessian_eq_neg_mul_inner_of_laplaceBeltrami_eq_neg_mul hu heig hRic)

end GlobalRigidity

/-- **Two-dimensional constant-scalar-curvature eigenfunction rigidity (Bishop–Goldberg 1966).**
If a closed, connected, boundaryless smooth Riemannian surface (`dim M = 2`) has constant positive
scalar curvature `R > 0` and admits a non-constant smooth eigenfunction with `Δ f = -R f`, then
`(M, g)` is globally smoothly isometric to the round `2`-sphere of radius `1 / √(R / 2)`. -/
theorem exists_sphereIsometry_of_finrank_eq_two_of_eigenfunction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hdim : Module.finrank ℝ E = 2) {R : ℝ} (hR : 0 < R) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hnc : ∃ x y : M, f x ≠ f y)
    (hScal : ∀ x : M, (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x = R)
    (heig : ∀ x : M, laplaceBeltrami I f x = -R * f x) :
    Nonempty (RiemannianIsometry I (𝓡 2) M
      (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
        (1 / Real.sqrt (R / 2)) (one_div_pos.mpr (Real.sqrt_pos.mpr (half_pos hR)))))) := by
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hRic : ∀ (x : M) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * (R / 2) * ‖v‖ ^ 2 ≤
        (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v v := fun x v ↦ by
    have hx : Module.finrank ℝ (TangentSpace I x) = 2 := by
      rw [TauCeti.finrank_tangentSpace, hdim]
    have hsec := (leviCivitaConnection I M).hasSectionalCurvatureAt_scalarCurvature_div_two
      (isMetricCompatible_leviCivitaConnection I) hx
    rw [hScal x] at hsec
    have happ := LinearMap.congr_fun
      (LinearMap.congr_fun (hsec.ricciTensor_eq (torsion_leviCivitaConnection_eq_zero I)) v) v
    simp only [LinearMap.smul_apply, smul_eq_mul, innerₗ_apply_apply,
      real_inner_self_eq_norm_sq, hx] at happ
    rw [happ, hdim]
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  have hres := exists_riemannianIsometry_sphereRoundMetricOfRadius_of_laplaceBeltrami_eq
    hdim.ge (half_pos hR) hRic hf hnc (fun x ↦ by rw [heig x, hdim]; push_cast; ring)
  generalize Module.finrank ℝ E = n at hres hdim; subst hdim; exact hres

end TauCeti.Manifold

/-! ### 5. Concrete Realization on `S²` and Sharpness Witnesses -/

namespace Riemannian

open TauCeti TauCeti.Manifold

private theorem unitTwoSphere_coordZero_obata_witness :
    let u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
      fun x ↦ (x : EuclideanSpace ℝ (Fin 3)) 0
    ContMDiff (𝓡 2) 𝓘(ℝ) ∞ u ∧
    (∃ x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, u x ≠ u y) ∧
    (∀ (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v w : TangentSpace (𝓡 2) x),
      hessian (𝓡 2) u x v w = -1 * u x * ⟪v, w⟫_ℝ) ∧
    (∀ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, laplaceBeltrami (𝓡 2) u x = -2 * u x) ∧
    Nonempty (RiemannianIsometry (𝓡 2) (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
        (1 / Real.sqrt 1) (one_div_pos.mpr (Real.sqrt_pos.mpr one_pos))))) := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ := fun x ↦ (x : EuclideanSpace ℝ (Fin 3)) 0
  have hu_sm : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ u :=
    (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0).contDiff.contMDiff.comp contMDiff_coe_sphere
  have hnc : ∃ x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, u x ≠ u y :=
    ⟨⟨b 0, mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 0)⟩,
      ⟨-(b 0), mem_sphere_zero_iff_norm.mpr (by rw [norm_neg]; exact b.orthonormal.1 0)⟩,
      by simp [u, b]; norm_num⟩
  have hhess (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v₁ v₂ : TangentSpace (𝓡 2) p) :
      hessian (𝓡 2) u p v₁ v₂ = -1 * u p * ⟪v₁, v₂⟫_ℝ := by
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0
    rw [show u = L ∘ Subtype.val from rfl,
      TauCeti.hessian_comp_coe_sphere (n := 2) (L.contDiff (n := 2)).contDiffAt]
    have hD2F : fderiv ℝ (fderiv ℝ L) (p : EuclideanSpace ℝ (Fin 3)) = 0 := by
      rw [show (fderiv ℝ L : EuclideanSpace ℝ (Fin 3) → _) = fun _ ↦ L from
        funext fun _ ↦ L.fderiv, fderiv_const_apply]
    rw [iteratedFDeriv_two_apply, hD2F, zero_apply, zero_apply, zero_sub,
      inner_gradient_left, L.fderiv]
    change -(u p * ⟪v₁, v₂⟫_ℝ) = -1 * u p * ⟪v₁, v₂⟫_ℝ; ring
  have hΔ (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : laplaceBeltrami (𝓡 2) u x = -2 * u x := by
    have heq := laplaceBeltrami_eq_finrank_mul_of_hessian_eq_mul_inner (I := 𝓡 2) (f := u)
      (x := x) (c := -1 * u x) (hhess x)
    rw [finrank_euclideanSpace_fin] at heq; push_cast at heq; linarith
  let _ : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.connectedSpace_euclideanSphere (by decide)
  let _ : MetricSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.MetricSpace.ofRiemannianMetric (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hisom := exists_riemannianIsometry_sphereRoundMetricOfRadius_of_hessian_eq (I := 𝓡 2)
    (E := EuclideanSpace ℝ (Fin 2)) (by rw [finrank_euclideanSpace_fin]) one_pos hu_sm hnc hhess
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  generalize hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = n at hisom hfin
  subst hfin; exact ⟨hu_sm, hnc, hhess, hΔ, hisom⟩

/-- **Sharpness witness for `0 < k` and compactness on `ℝ²`**: on `EuclideanSpace ℝ (Fin 2)`,
the coordinate projection `x ↦ x 0` is smooth, non-constant, and satisfies `Hess u = 0` (`k = 0`),
while `EuclideanSpace ℝ (Fin 2)` is non-compact. -/
theorem euclideanPlane_coordZero_hessian_eq_zero_not_compactSpace :
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    ContMDiff (𝓡 2) 𝓘(ℝ) ∞ u ∧ (∃ x y : EuclideanSpace ℝ (Fin 2), u x ≠ u y) ∧
    (∀ (x : EuclideanSpace ℝ (Fin 2)) (v w : TangentSpace (𝓡 2) x),
      hessian (𝓡 2) u x v w = -0 * u x * ⟪v, w⟫_ℝ) ∧
    ¬ CompactSpace (EuclideanSpace ℝ (Fin 2)) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
  have hhess (x : EuclideanSpace ℝ (Fin 2)) (v w : TangentSpace (𝓡 2) x) :
      hessian (𝓡 2) u x v w = -0 * u x * ⟪v, w⟫_ℝ := by
    have hgrad : ∇ u = fun _ : EuclideanSpace ℝ (Fin 2) ↦ EuclideanSpace.single 0 (1 : ℝ) := by
      funext y; refine ext_inner_right ℝ fun z ↦ ?_
      rw [inner_gradient_left, show u = L from rfl, L.hasFDerivAt.fderiv, real_inner_comm]
      change z 0 = ⟪z, EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ
      rw [EuclideanSpace.inner_single_right]; simp
    rw [hessian_eq_iteratedFDeriv_model_space (by rw [hgrad]; exact differentiableAt_const _)]
    have hD2 : iteratedFDeriv ℝ 2 u x = 0 := by
      have h1 : fderiv ℝ u = fun _ ↦ L := funext fun _ ↦ by rw [show u = L from rfl, L.fderiv]
      ext m; rw [iteratedFDeriv_two_apply, h1, fderiv_const_apply]; simp
    rw [hD2]; simp
  exact ⟨L.contDiff.contMDiff, ⟨0, EuclideanSpace.single 0 1, by simp⟩, hhess,
    fun _ ↦ noncompact_univ (EuclideanSpace ℝ (Fin 2)) isCompact_univ⟩

/-- **Sharpness witness for compactness and `2 ≤ finrank` on `ℝ`**: on `ℝ` (`dim = 1`),
`u(x) = Real.cos x` is smooth, non-constant, and satisfies `Hess u = -u g` (`k = 1`), while `ℝ`
is non-compact. -/
theorem real_cos_hessian_eq_neg_not_compactSpace :
    Module.finrank ℝ ℝ = 1 ∧ ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ Real.cos ∧
    (∃ x y : ℝ, Real.cos x ≠ Real.cos y) ∧
    (∀ (x : ℝ) (v w : TangentSpace 𝓘(ℝ, ℝ) x),
      hessian 𝓘(ℝ, ℝ) Real.cos x v w = -1 * Real.cos x * ⟪v, w⟫_ℝ) ∧
    ¬ CompactSpace ℝ := by
  have hhess (x : ℝ) (v w : TangentSpace 𝓘(ℝ, ℝ) x) :
      hessian 𝓘(ℝ, ℝ) Real.cos x v w = -1 * Real.cos x * ⟪v, w⟫_ℝ := by
    have hgrad : ∇ Real.cos = fun y ↦ -Real.sin y :=
      funext fun y ↦ by simp [gradient_eq_deriv, Real.deriv_cos]
    rw [hessian_eq_iteratedFDeriv_model_space
      (by rw [hgrad]; exact Real.differentiable_sin.neg.differentiableAt), iteratedFDeriv_two_apply]
    have hf1 : fderiv ℝ Real.cos = fun y ↦ (-Real.sin y) • ContinuousLinearMap.id ℝ ℝ := by
      funext y; ext; simp [fderiv_eq_smul_deriv, Real.deriv_cos, mul_comm]
    have hf2 : HasFDerivAt (fderiv ℝ Real.cos)
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          ((-Real.cos x) • ContinuousLinearMap.id ℝ ℝ)) x := by
      rw [hf1]; exact (((Real.hasDerivAt_sin x).neg).hasFDerivAt.smul_const
        (ContinuousLinearMap.id ℝ ℝ)).congr_fderiv (by ext; simp [mul_comm])
    rw [hf2.fderiv, inner_tangentSpace_vectorSpace v w]; simp [NormedSpace.fromTangentSpace]; ring
  exact ⟨Module.finrank_self ℝ, Real.contDiff_cos.contMDiff, ⟨0, Real.pi, by norm_num⟩,
    hhess, fun _ ↦ noncompact_univ ℝ isCompact_univ⟩

end Riemannian
end

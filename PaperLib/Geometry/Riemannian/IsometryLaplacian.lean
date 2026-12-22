module

public import PaperLib.Topology.GeometricManifolds.LorentzGeometry
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Hessian.WithMetric

/-!
# Naturality of Divergence, Hessian, and Laplace–Beltrami Operators and Hyperbolic Coordinates

This module establishes two reusable pieces of Riemannian differential-operator infrastructure:

1. **Naturality under local and global Riemannian isometries** (`namespace TauCeti`):
   For a local Riemannian isometry `f : M → N`, pulling back a vector field `X` preserves its
   Riemannian divergence at every differentiability point
   (`IsLocalRiemannianIsometry.divergence_mpullback`) and pulling back the Riemannian gradient of
   `φ` recovers the gradient of `φ ∘ f` (`IsLocalRiemannianIsometry.mpullback_mgradient_comp`),
   along with the corresponding global `RiemannianIsometry` specializations (including
   `RiemannianIsometry.hessian_comp` and `RiemannianIsometry.laplaceBeltrami_comp`, complementing
   TauCeti's `IsLocalRiemannianIsometry.hessian_comp` and
   `IsLocalRiemannianIsometry.laplaceBeltrami_comp`).
2. **Explicit Lorentz boosts and coordinate Hessian/Laplace–Beltrami formulas on `HypSpace m`**
   (`namespace TauCeti.Mostow`):
   We construct the canonical pure Lorentz boost `LorentzGroup.boostTo z ∈ O⁺(m + 1, 1)` taking
   `hypOrigin m` to `WithMetric.toWithMetric (hypMetric m) z`, together with its algebraic and
   action API (`boostTo_apply`, `boostTo_zero`, `boostTo_inv`, `boostTo_smul_hypOrigin`,
   `ofWithMetric_boostTo_smul`). We then compute the Christoffel symbols of `hypMetric m`
   (`Γ_v(u, w) = -g_v(u, w) · v`), the coordinate Hessian formula
   `hypSpace_hessian_comp_ofWithMetric`, and the explicit Laplace–Beltrami formula
   `Δ_H (g ∘ ofWithMetric) v = Δ g v + D²g(v)(v, v) + (m + 1) Dg(v)(v)`
   (`hypSpace_laplaceBeltrami_comp_ofWithMetric`), together with its specialization at the origin
   `hypOrigin m` where it agrees with the flat Euclidean Laplacian `Δ g 0`.

## Main declarations

* `TauCeti.IsLocalRiemannianIsometry.divergence_mpullback`: local Riemannian isometries preserve
  the divergence of pulled-back differentiable vector fields.
* `TauCeti.IsLocalRiemannianIsometry.mpullback_mgradient_comp`: the pullback of `mgradient J φ`
  along a local Riemannian isometry `f` equals `mgradient I (φ ∘ f)`.
* `TauCeti.RiemannianIsometry.divergence_mpullback`,
  `TauCeti.RiemannianIsometry.mpullback_mgradient_comp`,
  `TauCeti.RiemannianIsometry.hessian_comp`,
  `TauCeti.RiemannianIsometry.laplaceBeltrami_comp`: global Riemannian isometry specializations.
* `TauCeti.Mostow.LorentzGroup.boostTo`: explicit pure Lorentz boost mapping the hyperboloid
  origin to any prescribed point `z ∈ ℝ^{m+1}`, with `@[simp]` evaluation, zero, inverse, and
  action formulas.
* `TauCeti.Mostow.hypSpace_hessian_comp_ofWithMetric`: coordinate Hessian of `g ∘ ofWithMetric`
  on `HypSpace m`.
* `TauCeti.Mostow.hypSpace_laplaceBeltrami_comp_ofWithMetric`: explicit coordinate formula
  `Δ_H (g ∘ ofWithMetric) v = Δ g v + D²g(v)(v, v) + (m + 1) Dg(v)(v)` on `HypSpace m`.
* `TauCeti.Mostow.hypSpace_laplaceBeltrami_comp_ofWithMetric_hypOrigin`: specialization at
  `hypOrigin m`, where the hyperbolic and Euclidean Laplacians coincide.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176, 2018, Ch. 2, 3, 5.
* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, 3rd ed., Springer GTM 149, 2019, Ch. 3.
-/

public section

open Bundle CovariantDerivative Manifold TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Laplacian Manifold Real Topology

noncomputable section

/-! ### Part A: Naturality under Local and Global Riemannian Isometries -/

namespace TauCeti

section GradientNaturality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- Pulling back the Riemannian gradient of `φ` along a local Riemannian isometry `f` yields the
gradient of `φ ∘ f` at every point `x` where `φ` is differentiable at `f x`. -/
@[simp]
theorem IsLocalRiemannianIsometry.mpullback_mgradient_comp {f : M → N}
    (hf : IsLocalRiemannianIsometry I J f) {φ : N → ℝ} {x : M}
    (hφ : MDifferentiableAt J 𝓘(ℝ) φ (f x)) :
    mpullback I J f (mgradient J φ) x = mgradient I (φ ∘ f) x :=
  (hf.mpullback_apply_eq_iff (mgradient J φ) (mgradient I (φ ∘ f) x)).2
    (hf.mfderiv_mgradient_comp hφ).symm

/-- Pulling back the Riemannian gradient of `φ` along a smooth Riemannian isometry `Φ` yields the
gradient of `φ ∘ Φ` at every point `x` where `φ` is differentiable at `Φ x`. -/
theorem RiemannianIsometry.mpullback_mgradient_comp (Φ : RiemannianIsometry I J M N)
    {φ : N → ℝ} {x : M} (hφ : MDifferentiableAt J 𝓘(ℝ) φ (Φ x)) :
    mpullback I J Φ (mgradient J φ) x = mgradient I (φ ∘ Φ) x :=
  Φ.isLocalRiemannianIsometry.mpullback_mgradient_comp hφ

end GradientNaturality

section SecondOrderNaturality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]

/-- **Naturality of Riemannian divergence.** For a local Riemannian isometry `f : M → N` and a
vector field `X` on `N` differentiable at `f x`, the divergence of the pullback `f^* X` at `x`
equals the divergence of `X` at `f x`. -/
theorem IsLocalRiemannianIsometry.divergence_mpullback {f : M → N}
    (hf : IsLocalRiemannianIsometry I J f) {X : (y : N) → TangentSpace J y} {x : M}
    (hX : MDiffAt (T% X) (f x)) :
    divergence I (mpullback I J f X) x = divergence J X (f x) := by
  obtain ⟨e, he⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv x
  let b := stdOrthonormalBasis ℝ (TangentSpace J (f x))
  rw [divergence_eq_sum_inner I (mpullback I J f X) x (b.map e.symm),
    divergence_eq_sum_inner J X (f x) b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hf.inner_mfderiv x, hf.mfderiv_leviCivitaConnection_mpullback hX,
    OrthonormalBasis.map_apply, ← he, e.apply_symm_apply]

/-- A smooth Riemannian isometry preserves the divergence of pulled-back differentiable vector
fields. -/
theorem RiemannianIsometry.divergence_mpullback (Φ : RiemannianIsometry I J M N)
    {X : (y : N) → TangentSpace J y} {x : M} (hX : MDiffAt (T% X) (Φ x)) :
    divergence I (mpullback I J Φ X) x = divergence J X (Φ x) :=
  Φ.isLocalRiemannianIsometry.divergence_mpullback hX

/-- A smooth Riemannian isometry pulls back the scalar Hessian at every `C²` point. -/
theorem RiemannianIsometry.hessian_comp (Φ : RiemannianIsometry I J M N) {φ : N → ℝ} {x : M}
    (hφ : ContMDiffAt J 𝓘(ℝ) 2 φ (Φ x)) (v w : TangentSpace I x) :
    hessian I (φ ∘ Φ) x v w =
      hessian J φ (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w) :=
  Φ.isLocalRiemannianIsometry.hessian_comp hφ v w

/-- A smooth Riemannian isometry intertwines the Laplace–Beltrami operator at every `C²` point. -/
theorem RiemannianIsometry.laplaceBeltrami_comp (Φ : RiemannianIsometry I J M N)
    {φ : N → ℝ} {x : M} (hφ : ContMDiffAt J 𝓘(ℝ) 2 φ (Φ x)) :
    laplaceBeltrami I (φ ∘ Φ) x = laplaceBeltrami J φ (Φ x) :=
  Φ.isLocalRiemannianIsometry.laplaceBeltrami_comp hφ

end SecondOrderNaturality

end TauCeti

/-! ### Part B: Explicit Lorentz Boosts and `HypSpace m` Coordinate Formulas -/

namespace TauCeti.Mostow

section ExplicitBoost

variable {m : ℕ}

/-- Linear formula underlying the pure Lorentz boost `LorentzGroup.boostTo z`. -/
private def boostToFun (z : EuclideanSpace ℝ (Fin (m + 1)))
    (v : ℝ × EuclideanSpace ℝ (Fin (m + 1))) : ℝ × EuclideanSpace ℝ (Fin (m + 1)) :=
  (hypTime z * v.1 + ⟪z, v.2⟫_ℝ, v.2 + (v.1 + ⟪z, v.2⟫_ℝ / (1 + hypTime z)) • z)

private lemma one_add_hypTime_pos (z : EuclideanSpace ℝ (Fin (m + 1))) : 0 < 1 + hypTime z :=
  add_pos zero_lt_one (hypTime_pos z)

private lemma boostToFun_neg_comp (z : EuclideanSpace ℝ (Fin (m + 1)))
    (v : ℝ × EuclideanSpace ℝ (Fin (m + 1))) :
    boostToFun (-z) (boostToFun z v) = v := by
  have htneg : hypTime (-z) = hypTime z := by simp [hypTime_def]
  have hden : 1 + hypTime z ≠ 0 := (one_add_hypTime_pos z).ne'
  have hsq : hypTime z ^ 2 = 1 + ‖z‖ ^ 2 := hypTime_sq z
  have hinner : ⟪z, v.2 + (v.1 + ⟪z, v.2⟫_ℝ / (1 + hypTime z)) • z⟫_ℝ =
      hypTime z * ⟪z, v.2⟫_ℝ + ‖z‖ ^ 2 * v.1 := by
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hden]
    linear_combination -⟪z, v.2⟫_ℝ * hsq
  refine Prod.ext ?_ ?_
  · simp only [boostToFun, htneg, inner_neg_left, hinner]
    linear_combination v.1 * hsq
  · simp only [boostToFun, htneg, inner_neg_left, smul_neg, hinner]
    have hcoeff :
        (v.1 + ⟪z, v.2⟫_ℝ / (1 + hypTime z)) -
          (hypTime z * v.1 + ⟪z, v.2⟫_ℝ + -(hypTime z * ⟪z, v.2⟫_ℝ + ‖z‖ ^ 2 * v.1) /
            (1 + hypTime z)) = 0 := by
      field_simp [hden]
      linear_combination -v.1 * hsq
    calc v.2 + (v.1 + ⟪z, v.2⟫_ℝ / (1 + hypTime z)) • z +
          -((hypTime z * v.1 + ⟪z, v.2⟫_ℝ +
              -(hypTime z * ⟪z, v.2⟫_ℝ + ‖z‖ ^ 2 * v.1) / (1 + hypTime z)) • z)
        = v.2 + ((v.1 + ⟪z, v.2⟫_ℝ / (1 + hypTime z)) -
            (hypTime z * v.1 + ⟪z, v.2⟫_ℝ + -(hypTime z * ⟪z, v.2⟫_ℝ + ‖z‖ ^ 2 * v.1) /
              (1 + hypTime z))) • z := by
          rw [add_assoc, ← sub_eq_add_neg, ← sub_smul]
      _ = v.2 := by rw [hcoeff, zero_smul, add_zero]

private lemma lorentzForm_boostToFun (z : EuclideanSpace ℝ (Fin (m + 1)))
    (u v : ℝ × EuclideanSpace ℝ (Fin (m + 1))) :
    lorentzForm (boostToFun z u) (boostToFun z v) = lorentzForm u v := by
  have hden : 1 + hypTime z ≠ 0 := (one_add_hypTime_pos z).ne'
  have hsq : hypTime z ^ 2 = 1 + ‖z‖ ^ 2 := hypTime_sq z
  simp only [boostToFun, lorentzForm_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq, real_inner_comm u.2 z,
    real_inner_comm v.2 z]
  field_simp [hden]
  linear_combination
    -(u.1 * v.1 * (1 + hypTime z) ^ 2 +
      (u.1 * ⟪v.2, z⟫_ℝ + v.1 * ⟪u.2, z⟫_ℝ) * (1 + hypTime z) +
      ⟪u.2, z⟫_ℝ * ⟪v.2, z⟫_ℝ) * hsq

namespace LorentzGroup

/-- The explicit pure Lorentz boost in `O⁺(m + 1, 1)` sending `(1, 0)` to `(√(1 + ‖z‖²), z)` and
hence translating `hypOrigin m` to `WithMetric.toWithMetric (hypMetric m) z`. -/
def boostTo (z : EuclideanSpace ℝ (Fin (m + 1))) : LorentzGroup m where
  toLinearEquiv :=
    { toFun := boostToFun z
      invFun := boostToFun (-z)
      map_add' := fun u v ↦ by
        refine Prod.ext ?_ ?_
        · simp only [boostToFun, Prod.fst_add, Prod.snd_add, inner_add_right]
          ring
        · simp only [boostToFun, Prod.fst_add, Prod.snd_add, inner_add_right, add_div]
          module
      map_smul' := fun c v ↦ by
        refine Prod.ext ?_ ?_
        · simp only [boostToFun, Prod.smul_fst, Prod.smul_snd, inner_smul_right, smul_eq_mul,
            RingHom.id_apply]
          ring
        · simp only [boostToFun, Prod.smul_fst, Prod.smul_snd, inner_smul_right, smul_eq_mul,
            RingHom.id_apply, mul_div_assoc]
          module
      left_inv := boostToFun_neg_comp z
      right_inv := fun v ↦ by simpa only [neg_neg] using boostToFun_neg_comp (-z) v }
  map_lorentzForm' := lorentzForm_boostToFun z
  time_pos' := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, boostToFun, inner_zero_right,
      mul_one, add_zero]
    exact hypTime_pos z

/-- Evaluation of the explicit pure Lorentz boost `boostTo z` on `(s, u) ∈ ℝ × ℝ^{m+1}`. -/
@[simp]
theorem boostTo_apply (z : EuclideanSpace ℝ (Fin (m + 1))) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin (m + 1))) :
    boostTo z (s, u) =
      (hypTime z * s + ⟪z, u⟫_ℝ, u + (s + ⟪z, u⟫_ℝ / (1 + hypTime z)) • z) :=
  (rfl)

/-- The pure Lorentz boost to the origin is the identity transformation. -/
@[simp]
theorem boostTo_zero : boostTo (0 : EuclideanSpace ℝ (Fin (m + 1))) = 1 := by
  apply LorentzGroup.ext
  refine LinearEquiv.ext fun ⟨s, u⟩ ↦ Prod.ext ?_ ?_ <;> simp

/-- The inverse of `boostTo z` is `boostTo (-z)`. -/
@[simp]
theorem boostTo_inv (z : EuclideanSpace ℝ (Fin (m + 1))) :
    (boostTo z)⁻¹ = boostTo (-z) := by
  apply LorentzGroup.ext
  exact LinearEquiv.ext fun _ ↦ rfl

/-- `boostTo z` translates `hypOrigin m` to the point of `HypSpace m` with coordinate `z`. -/
@[simp]
theorem boostTo_smul_hypOrigin (z : EuclideanSpace ℝ (Fin (m + 1))) :
    boostTo z • hypOrigin m = WithMetric.toWithMetric (hypMetric m) z := by
  apply WithMetric.ofWithMetric_injective
  rw [ofWithMetric_smul, ofWithMetric_hypOrigin, hypLift_zero, boostTo_apply]
  simp

/-- Coordinate formula for the action of `boostTo z` on a point of `HypSpace m`. -/
theorem ofWithMetric_boostTo_smul (z w : EuclideanSpace ℝ (Fin (m + 1))) :
    (boostTo z • WithMetric.toWithMetric (hypMetric m) w).ofWithMetric =
      w + (hypTime w + ⟪z, w⟫_ℝ / (1 + hypTime z)) • z := by
  rw [ofWithMetric_smul, WithMetric.ofWithMetric_toWithMetric, ← Prod.eta (hypLift w),
    hypLift_fst, hypLift_snd, boostTo_apply]

end LorentzGroup

end ExplicitBoost

section HypSpaceLaplacian

variable {m : ℕ}

/-- The real inner product on `ℝ^{m+1}` as a continuous bilinear map (with `RingHom.id ℝ`). -/
private def euclidInnerCLM (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
  innerSL ℝ

@[simp]
private lemma euclidInnerCLM_apply (u w : EuclideanSpace ℝ (Fin (m + 1))) :
    euclidInnerCLM m u w = ⟪u, w⟫_ℝ := rfl

/-- The hyperboloid metric tensor on `ℝ^{m+1}` as a field of continuous bilinear forms
`x ↦ (u, w ↦ ⟪u, w⟫ - ⟪x, u⟫ ⟪x, w⟫ / (1 + ‖x‖²))`. -/
private def hypMetricBilin (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
  euclidInnerCLM m -
    (1 + ‖x‖ ^ 2)⁻¹ •
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ (Fin (m + 1)))
        (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)) (euclidInnerCLM m x) (euclidInnerCLM m x))

private lemma hypMetricBilin_apply (x u w : EuclideanSpace ℝ (Fin (m + 1))) :
    hypMetricBilin m x u w = ⟪u, w⟫_ℝ - ⟪x, u⟫_ℝ * ⟪x, w⟫_ℝ / (1 + ‖x‖ ^ 2) := by
  simp only [hypMetricBilin, sub_apply, smul_apply, ContinuousLinearMap.smulRightL_apply_apply,
    ContinuousLinearMap.smulRight_apply, euclidInnerCLM_apply, smul_eq_mul, div_eq_mul_inv]
  ring

private lemma hypMetricBilin_symm (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (hypMetricBilin m x).toBilinForm.IsSymm := by
  rw [LinearMap.BilinForm.isSymm_def]
  intro u w
  change hypMetricBilin m x u w = hypMetricBilin m x w u
  rw [hypMetricBilin_apply, hypMetricBilin_apply, real_inner_comm u w, mul_comm ⟪x, u⟫_ℝ]

private lemma hypMetricBilin_nondegenerate (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (hypMetricBilin m x).toBilinForm.Nondegenerate := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft (hypMetricBilin_symm x).isRefl).2 ?_
  intro u hu
  have h0 : hypMetricBilin m x u u = 0 := by
    simpa only [ContinuousLinearMap.toBilinForm_apply] using hu u
  have hinner : (hypMetric m).inner x u u = 0 := by
    rw [hypMetric_inner, ← hypMetricBilin_apply]
    exact h0
  by_contra hne
  exact (hypMetric m).pos x u hne |>.ne' hinner

private lemma hasFDerivAt_hypMetricBilin (v : EuclideanSpace ℝ (Fin (m + 1))) :
    ∃ L : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ,
      HasFDerivAt (hypMetricBilin m) L v ∧
      ∀ h u w, L h u w =
        2 * ⟪v, h⟫_ℝ * ⟪v, u⟫_ℝ * ⟪v, w⟫_ℝ / (1 + ‖v‖ ^ 2) ^ 2 -
          (⟪h, u⟫_ℝ * ⟪v, w⟫_ℝ + ⟪v, u⟫_ℝ * ⟪h, w⟫_ℝ) / (1 + ‖v‖ ^ 2) := by
  have hden : 1 + ‖v‖ ^ 2 ≠ 0 := by positivity
  have hnorm : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ 1 + ‖x‖ ^ 2)
      ((2 : ℝ) • euclidInnerCLM m v) v := by
    have hadd := (hasFDerivAt_const (1 : ℝ) v).add (hasStrictFDerivAt_norm_sq v).hasFDerivAt
    refine hadd.congr_fderiv ?_
    ext h
    simp [euclidInnerCLM_apply, two_smul]
  have hinv := (hasDerivAt_inv hden).comp_hasFDerivAt v hnorm
  let S := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ (Fin (m + 1)))
    (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
  have hL : HasFDerivAt (fun x ↦ S (euclidInnerCLM m x)) (S.comp (euclidInnerCLM m)) v :=
    (S.comp (euclidInnerCLM m)).hasFDerivAt
  have hR : HasFDerivAt (fun x ↦ euclidInnerCLM m x) (euclidInnerCLM m) v :=
    (euclidInnerCLM m).hasFDerivAt
  have hsub := (hasFDerivAt_const (euclidInnerCLM m) v).sub (hinv.smul (hL.clm_apply hR))
  refine ⟨_, hsub, fun h u w ↦ ?_⟩
  simp only [S, Function.comp_apply, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply,
    zero_apply, euclidInnerCLM_apply, smul_eq_mul, div_eq_mul_inv]
  ring

private lemma fderiv_hypMetricBilin_apply (v h u w : EuclideanSpace ℝ (Fin (m + 1))) :
    fderiv ℝ (hypMetricBilin m) v h u w =
      2 * ⟪v, h⟫_ℝ * ⟪v, u⟫_ℝ * ⟪v, w⟫_ℝ / (1 + ‖v‖ ^ 2) ^ 2 -
        (⟪h, u⟫_ℝ * ⟪v, w⟫_ℝ + ⟪v, u⟫_ℝ * ⟪h, w⟫_ℝ) / (1 + ‖v‖ ^ 2) := by
  obtain ⟨L, hL, hL_apply⟩ := hasFDerivAt_hypMetricBilin v
  rw [hL.fderiv]
  exact hL_apply h u w

/-- The Christoffel symbols of the second kind for `hypMetric m` in hyperboloid graph coordinates
satisfy `Γ_v(u, w) = -g_v(u, w) • v`. -/
private lemma christoffelSecondKind_hypMetricBilin (v u w : EuclideanSpace ℝ (Fin (m + 1))) :
    christoffelSecondKind (hypMetricBilin m) v u w = -(hypMetricBilin m v u w) • v := by
  let A : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    -((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ (Fin (m + 1)))
        (EuclideanSpace ℝ (Fin (m + 1)))).flip v |>.comp (hypMetricBilin m v))
  have hA_apply : ∀ a b, A a b = -(hypMetricBilin m v a b) • v := fun a b ↦ by
    simp [A]
  have hA_eq : A = christoffelSecondKind (hypMetricBilin m) v := by
    rw [eq_christoffelSecondKind_iff (Filter.Eventually.of_forall hypMetricBilin_symm)
      (hypMetricBilin_nondegenerate v)]
    refine ⟨fun a b ↦ ?_, fun a b c ↦ ?_⟩
    · have hcomm : hypMetricBilin m v a b = hypMetricBilin m v b a :=
        (LinearMap.BilinForm.isSymm_def.1 (hypMetricBilin_symm v)) a b
      rw [hA_apply, hA_apply, hcomm]
    · rw [fderiv_hypMetricBilin_apply, hA_apply, hA_apply, map_smul, smul_apply,
        map_smul, smul_eq_mul, smul_eq_mul, hypMetricBilin_apply, hypMetricBilin_apply,
        hypMetricBilin_apply, hypMetricBilin_apply]
      simp only [real_inner_self_eq_norm_sq, real_inner_comm v b, real_inner_comm c a,
        real_inner_comm b a]
      have hden : 1 + ‖v‖ ^ 2 ≠ 0 := by positivity
      field_simp [hden]
      ring
  simpa [hA_apply] using congrArg (fun T ↦ T u w) hA_eq.symm

/-- Linear square-root of the inverse metric at `v`: `x ↦ x + (⟪v, x⟫ / (1 + √(1 + ‖v‖²))) • v`,
which pulls `hypMetricBilin m v` back to the standard Euclidean inner product. -/
private def hypMetricOrthonormalMap (v : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun x := x + (⟪v, x⟫_ℝ / (1 + hypTime v)) • v
  map_add' x y := by
    rw [inner_add_right, add_div]
    module
  map_smul' c x := by
    rw [inner_smul_right, mul_div_assoc, RingHom.id_apply]
    module

private lemma hypMetricBilin_hypMetricOrthonormalMap (v x y : EuclideanSpace ℝ (Fin (m + 1))) :
    hypMetricBilin m v (hypMetricOrthonormalMap v x) (hypMetricOrthonormalMap v y) = ⟪x, y⟫_ℝ := by
  have hden : 1 + hypTime v ≠ 0 := (one_add_hypTime_pos v).ne'
  have hden2 : 1 + ‖v‖ ^ 2 ≠ 0 := by positivity
  have hsq : hypTime v ^ 2 = 1 + ‖v‖ ^ 2 := hypTime_sq v
  simp only [hypMetricBilin_apply, hypMetricOrthonormalMap, LinearMap.coe_mk, AddHom.coe_mk,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
    real_inner_self_eq_norm_sq, real_inner_comm x v, real_inner_comm y v]
  field_simp [hden, hden2]
  rw [show ‖v‖ ^ 2 = hypTime v ^ 2 - 1 by linarith]
  ring

private lemma sum_bilin_hypMetricOrthonormalMap (v : EuclideanSpace ℝ (Fin (m + 1)))
    (B : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
    (hB : ∀ a b, B a b = B b a) :
    ∑ i, B (hypMetricOrthonormalMap v (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (m + 1))) i))
        (hypMetricOrthonormalMap v (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (m + 1))) i)) =
      (∑ i, B (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (m + 1))) i)
        (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (m + 1))) i)) + B v v := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (m + 1)))
  have hden : 1 + hypTime v ≠ 0 := (one_add_hypTime_pos v).ne'
  have hsq : hypTime v ^ 2 = 1 + ‖v‖ ^ 2 := hypTime_sq v
  have hexpand : ∀ i,
      B (hypMetricOrthonormalMap v (b i)) (hypMetricOrthonormalMap v (b i)) =
        B (b i) (b i) + (2 / (1 + hypTime v)) * B (⟪b i, v⟫_ℝ • b i) v +
          (1 / (1 + hypTime v) ^ 2) * (⟪b i, v⟫_ℝ * ⟪b i, v⟫_ℝ) * B v v := by
    intro i
    simp only [hypMetricOrthonormalMap, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
      add_apply, smul_apply, smul_eq_mul, hB v (b i), real_inner_comm v (b i)]
    field_simp [hden]
    ring
  have hsum_eq :
      ∑ i, B (hypMetricOrthonormalMap v (b i)) (hypMetricOrthonormalMap v (b i)) =
        ∑ i, (B (b i) (b i) + (2 / (1 + hypTime v)) * B (⟪b i, v⟫_ℝ • b i) v +
          (1 / (1 + hypTime v) ^ 2) * (⟪b i, v⟫_ℝ * ⟪b i, v⟫_ℝ) * B v v) :=
    Finset.sum_congr rfl fun i _ ↦ hexpand i
  rw [hsum_eq, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    ← Finset.mul_sum]
  have hsum1 : ∑ i, B (⟪b i, v⟫_ℝ • b i) v = B v v := by
    rw [← sum_apply, ← map_sum, b.sum_repr' v]
  have hsum2 : ∑ i, ⟪b i, v⟫_ℝ * ⟪b i, v⟫_ℝ = ‖v‖ ^ 2 := by
    have h := b.sum_inner_mul_inner v v
    simpa only [real_inner_self_eq_norm_sq, real_inner_comm v] using h
  rw [hsum1, hsum2]
  have hcoeff : 2 / (1 + hypTime v) + 1 / (1 + hypTime v) ^ 2 * ‖v‖ ^ 2 = 1 := by
    field_simp [hden]
    linear_combination -hsq
  linear_combination B v v * hcoeff

/-- **Coordinate Hessian formula on `HypSpace m`.** For any `C²` function `g` at `v ∈ ℝ^{m+1}`,
the Riemannian Hessian of `g ∘ ofWithMetric` at `toWithMetric (hypMetric m) v` is
`D²g(v)(u, w) + (⟪u, w⟫ - ⟪v, u⟫ ⟪v, w⟫ / (1 + ‖v‖²)) · Dg(v)(v)`. -/
theorem hypSpace_hessian_comp_ofWithMetric {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {v : EuclideanSpace ℝ (Fin (m + 1))} (hg : ContDiffAt ℝ 2 g v)
    (u w : EuclideanSpace ℝ (Fin (m + 1))) :
    hessian (𝓡 (m + 1)) (g ∘ WithMetric.ofWithMetric) (WithMetric.toWithMetric (hypMetric m) v)
        ((tangentSpaceCastModel (𝓡 (m + 1)) (WithMetric.toWithMetric (hypMetric m) v)).symm u)
        ((tangentSpaceCastModel (𝓡 (m + 1)) (WithMetric.toWithMetric (hypMetric m) v)).symm w) =
      fderiv ℝ (fderiv ℝ g) v u w +
        (⟪u, w⟫_ℝ - ⟪v, u⟫_ℝ * ⟪v, w⟫_ℝ / (1 + ‖v‖ ^ 2)) * fderiv ℝ g v v := by
  have htrans := WithMetric.hessian_comp_ofWithMetric (I := 𝓡 (m + 1)) (g := hypMetric m)
    (by simp : (1 : ℕ∞ω) ≤ ∞) (contMDiffAt_iff_contDiffAt.2 hg)
    ((tangentSpaceCastModel (𝓡 (m + 1)) v).symm u)
    ((tangentSpaceCastModel (𝓡 (m + 1)) v).symm w)
  have hcast : ∀ a : EuclideanSpace ℝ (Fin (m + 1)),
      mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (WithMetric.toWithMetric (hypMetric m)) v
          ((tangentSpaceCastModel (𝓡 (m + 1)) v).symm a) =
        (tangentSpaceCastModel (𝓡 (m + 1)) (WithMetric.toWithMetric (hypMetric m) v)).symm a := by
    intro a
    rw [WithMetric.mfderiv_toWithMetric_apply]
    rfl
  rw [hcast u, hcast w] at htrans
  rw [htrans]
  let _ : RiemannianBundle (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ TangentSpace (𝓡 (m + 1)) x) :=
    ⟨(hypMetric m).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 (m + 1)) 1 (EuclideanSpace ℝ (Fin (m + 1)))
      (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ TangentSpace (𝓡 (m + 1)) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hmetric : ∀ y (a b : TangentSpace (𝓡 (m + 1)) y),
      inner ℝ a b =
        hypMetricBilin m y (tangentSpaceCastModel (𝓡 (m + 1)) y a)
          (tangentSpaceCastModel (𝓡 (m + 1)) y b) := by
    intro y a b
    rw [hypMetricBilin_apply]
    exact hypMetric_inner y a b
  have hhess := hessian_model_space_eq_fderiv_sub_christoffelSecondKind hmetric hg u w
  rw [hhess, christoffelSecondKind_hypMetricBilin, map_smul, smul_eq_mul, hypMetricBilin_apply]
  ring

/-- **Coordinate Laplace–Beltrami formula on `HypSpace m`.** For any function `g` that is `C²` at
`v ∈ ℝ^{m+1}`, the hyperbolic Laplace–Beltrami operator in global hyperboloid graph coordinates
satisfies `Δ_H (g ∘ ofWithMetric) v = Δ g v + D²g(v)(v, v) + (m + 1) Dg(v)(v)`. -/
theorem hypSpace_laplaceBeltrami_comp_ofWithMetric {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {v : EuclideanSpace ℝ (Fin (m + 1))} (hg : ContDiffAt ℝ 2 g v) :
    laplaceBeltrami (𝓡 (m + 1)) (g ∘ WithMetric.ofWithMetric)
        (WithMetric.toWithMetric (hypMetric m) v) =
      Δ g v + fderiv ℝ (fderiv ℝ g) v v v + ((m + 1 : ℕ) : ℝ) * fderiv ℝ g v v := by
  let p : HypSpace m := WithMetric.toWithMetric (hypMetric m) v
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let Llin : E →ₗ[ℝ] TangentSpace (𝓡 (m + 1)) p :=
    (tangentSpaceCastModel (𝓡 (m + 1)) p).symm.toLinearEquiv.toLinearMap.comp
      (hypMetricOrthonormalMap v)
  let Liso : E →ₗᵢ[ℝ] TangentSpace (𝓡 (m + 1)) p :=
    LinearMap.isometryOfInner Llin fun x y ↦ by
      change inner ℝ ((tangentSpaceCastModel (𝓡 (m + 1)) p).symm (hypMetricOrthonormalMap v x))
          ((tangentSpaceCastModel (𝓡 (m + 1)) p).symm (hypMetricOrthonormalMap v y)) = ⟪x, y⟫_ℝ
      rw [hypSpace_inner_def, ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.apply_symm_apply]
      change ⟪hypMetricOrthonormalMap v x, hypMetricOrthonormalMap v y⟫_ℝ -
        ⟪v, hypMetricOrthonormalMap v x⟫_ℝ * ⟪v, hypMetricOrthonormalMap v y⟫_ℝ /
          (1 + ‖v‖ ^ 2) = ⟪x, y⟫_ℝ
      rw [← hypMetricBilin_apply]
      exact hypMetricBilin_hypMetricOrthonormalMap v x y
  let e : E ≃ₗᵢ[ℝ] TangentSpace (𝓡 (m + 1)) p :=
    Liso.toLinearIsometryEquiv (tangentSpaceCastModel (𝓡 (m + 1)) p).symm.toLinearEquiv.finrank_eq
  let bE := stdOrthonormalBasis ℝ E
  rw [laplaceBeltrami_eq_sum_hessian (𝓡 (m + 1)) (g ∘ WithMetric.ofWithMetric) p (bE.map e)]
  have hterm : ∀ i,
      hessian (𝓡 (m + 1)) (g ∘ WithMetric.ofWithMetric) p ((bE.map e) i) ((bE.map e) i) =
        fderiv ℝ (fderiv ℝ g) v (hypMetricOrthonormalMap v (bE i))
            (hypMetricOrthonormalMap v (bE i)) + fderiv ℝ g v v := by
    intro i
    have hei : (bE.map e) i =
        (tangentSpaceCastModel (𝓡 (m + 1)) p).symm (hypMetricOrthonormalMap v (bE i)) := rfl
    rw [hei, hypSpace_hessian_comp_ofWithMetric hg, ← hypMetricBilin_apply,
      hypMetricBilin_hypMetricOrthonormalMap, bE.inner_eq_one, one_mul]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hsymm : ∀ a b, fderiv ℝ (fderiv ℝ g) v a b = fderiv ℝ (fderiv ℝ g) v b a :=
    hg.isSymmSndFDerivAt (by simp)
  rw [sum_bilin_hypMetricOrthonormalMap v (fderiv ℝ (fderiv ℝ g) v) hsymm]
  have hlap : Δ g v = ∑ i, fderiv ℝ (fderiv ℝ g) v (bE i) (bE i) := by
    rw [TauCeti.laplacian_eq_traceL, ContinuousLinearMap.traceL_apply]
  have hdim : Module.finrank ℝ E = m + 1 := finrank_euclideanSpace_fin
  rw [← hlap, hdim]

/-- At the hyperboloid origin `hypOrigin m`, the hyperbolic Laplace–Beltrami operator coincides
with the flat Euclidean Laplacian `Δ g 0`. -/
@[simp]
theorem hypSpace_laplaceBeltrami_comp_ofWithMetric_hypOrigin
    {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hg : ContDiffAt ℝ 2 g 0) :
    laplaceBeltrami (𝓡 (m + 1)) (g ∘ WithMetric.ofWithMetric) (hypOrigin m) = Δ g 0 := by
  have horig : hypOrigin m = WithMetric.toWithMetric (hypMetric m) 0 :=
    WithMetric.ofWithMetric_injective (ofWithMetric_hypOrigin m)
  rw [horig, hypSpace_laplaceBeltrami_comp_ofWithMetric hg]
  simp only [map_zero, add_zero, mul_zero]

end HypSpaceLaplacian

end TauCeti.Mostow

end

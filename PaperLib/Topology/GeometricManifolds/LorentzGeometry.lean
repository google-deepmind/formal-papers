module

public import PaperLib.Topology.GeometricManifolds.HyperboloidModel
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.MetricSegment

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Action
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Comparison

/-!
# Orthochronous Lorentz Group, Hyperbolic Distance, and Metric Isometry Rigidity

This module constructs the orthochronous Lorentz group `LorentzGroup m` (`O⁺(m + 1, 1)`), its
action on `HypSpace m` by smooth Riemannian isometries, its Cartan decomposition
`O(m + 1) · boost(t) · O(m + 1)`, its conformal action on the boundary sphere `HypSphere m`, the
Busemann function and its Lipschitz property, the exact hyperbolic distance formula
`cosh(hypDist x y) = -lorentzForm (hypLift x) (hypLift y)`, the global exponential diffeomorphism
at the origin, and global metric isometry rigidity.
-/

public section

open Bundle Manifold Set Filter Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Real

noncomputable section

namespace TauCeti.Mostow

/-- For any differentiable curve `γ : ℝ → HypSpace m`, its manifold velocity in Euclidean
coordinates equals the ordinary derivative of `s ↦ (γ s).ofWithMetric`. -/
theorem tangentSpaceCastModel_curveVelocity {m : ℕ} {γ : ℝ → HypSpace m} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 (m + 1)) γ t) :
    tangentSpaceCastModel (𝓡 (m + 1)) (γ t) (Manifold.curveVelocity (𝓡 (m + 1)) γ t) =
      deriv (fun s ↦ (γ s).ofWithMetric) t := by
  set c : ℝ → EuclideanSpace ℝ (Fin (m + 1)) := fun s ↦ (γ s).ofWithMetric
  have hc : DifferentiableAt ℝ c t :=
    mdifferentiableAt_iff_differentiableAt.mp
      ((WithMetric.hasMFDerivAt_ofWithMetric (γ t)).mdifferentiableAt.comp t hγ)
  let e1 : TangentSpace 𝓘(ℝ, ℝ) t := (NormedSpace.fromTangentSpace t).symm 1
  have hcomp := mfderiv_comp_apply t
    (WithMetric.hasMFDerivAt_ofWithMetric (γ t)).mdifferentiableAt hγ e1
  rw [WithMetric.mfderiv_ofWithMetric_apply] at hcomp
  have h1 : NormedSpace.fromTangentSpace (c t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) c t e1) =
      deriv c t := by
    rw [← mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, mvfderiv_eq_fderiv_apply,
      hc.hasDerivAt.hasFDerivAt.fderiv]
    simp [e1, NormedSpace.fromTangentSpace_symm_apply]
  rw [Manifold.curveVelocity_apply]
  exact (congrArg (NormedSpace.fromTangentSpace (c t)) hcomp).symm.trans h1

/-! ### Part 3: The Orthochronous Lorentz Group `O⁺(m + 1, 1)` -/

/-- Elements of the orthochronous Lorentz group `O⁺(m + 1, 1)`: linear automorphisms of
`ℝ × ℝ^{m+1}` preserving the Lorentz form and the future time orientation. -/
@[ext]
structure LorentzGroup (m : ℕ) where
  /-- Underlying linear automorphism of `ℝ × ℝ^{m+1}`. -/
  toLinearEquiv :
    (ℝ × EuclideanSpace ℝ (Fin (m + 1))) ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin (m + 1)))
  /-- Preservation of the Lorentz bilinear form. -/
  map_lorentzForm' : ∀ u v, lorentzForm (toLinearEquiv u) (toLinearEquiv v) = lorentzForm u v
  /-- Orthochronous condition: the future unit timelike vector `(1, 0)` stays future-directed. -/
  time_pos' : 0 < (toLinearEquiv (1, 0)).1

namespace LorentzGroup

variable {m : ℕ}

instance : CoeFun (LorentzGroup m)
    (fun _ ↦ (ℝ × EuclideanSpace ℝ (Fin (m + 1))) → (ℝ × EuclideanSpace ℝ (Fin (m + 1)))) :=
  ⟨fun A ↦ A.toLinearEquiv⟩

/-- Continuous linear equivalence underlying a Lorentz transformation. -/
def toContinuousLinearEquiv (A : LorentzGroup m) :
    (ℝ × EuclideanSpace ℝ (Fin (m + 1))) ≃L[ℝ] (ℝ × EuclideanSpace ℝ (Fin (m + 1))) :=
  A.toLinearEquiv.toContinuousLinearEquiv

@[simp]
theorem coe_toContinuousLinearEquiv (A : LorentzGroup m) :
    ⇑A.toContinuousLinearEquiv = A := (rfl)

theorem map_lorentzForm (A : LorentzGroup m) (u v : ℝ × EuclideanSpace ℝ (Fin (m + 1))) :
    lorentzForm (A u) (A v) = lorentzForm u v :=
  A.map_lorentzForm' u v

theorem map_minkowskiNormSq (A : LorentzGroup m) (u : ℝ × EuclideanSpace ℝ (Fin (m + 1))) :
    minkowskiNormSq (A u) = minkowskiNormSq u := by
  have h := A.map_lorentzForm u u
  rw [lorentzForm_self, lorentzForm_self] at h
  linarith

/-- Any orthochronous Lorentz transformation maps future-pointing causal nonzero vectors to
vectors with positive time coordinate. -/
theorem time_pos_of_norm_le {A : LorentzGroup m} {v : ℝ × EuclideanSpace ℝ (Fin (m + 1))}
    (hv1 : 0 < v.1) (hv2 : ‖v.2‖ ≤ v.1) : 0 < (A v).1 := by
  set a := (A (1, 0)).1
  set b := (A (1, 0)).2
  have ha : 0 < a := A.time_pos'
  have hab : a ^ 2 - ‖b‖ ^ 2 = 1 := by
    have h := A.map_minkowskiNormSq (1, 0)
    simpa [minkowskiNormSq_def, a, b] using h
  have hba : ‖b‖ < a := by
    have : ‖b‖ ^ 2 < a ^ 2 := by linarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg b) ha.le two_ne_zero).1 this
  have hlor : ⟪b, (A v).2⟫_ℝ - a * (A v).1 = -v.1 := by
    have h := A.map_lorentzForm (1, 0) v
    simpa [lorentzForm_apply, a, b] using h
  have hnorm : ‖(A v).2‖ ≤ |(A v).1| := by
    have h := A.map_minkowskiNormSq v
    rw [minkowskiNormSq_def, minkowskiNormSq_def] at h
    have hvsq : 0 ≤ v.1 ^ 2 - ‖v.2‖ ^ 2 := by nlinarith [norm_nonneg v.2]
    have havsq : ‖(A v).2‖ ^ 2 ≤ |(A v).1| ^ 2 := by rw [sq_abs]; linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (abs_nonneg _) two_ne_zero).1 havsq
  by_contra hle
  push Not at hle
  have hcs : -⟪b, (A v).2⟫_ℝ ≤ ‖b‖ * ‖(A v).2‖ := by
    simpa [inner_neg_right] using real_inner_le_norm b (-(A v).2)
  have hmul : ‖b‖ * ‖(A v).2‖ ≤ a * (-(A v).1) := by
    have habs : |(A v).1| = -(A v).1 := abs_of_nonpos hle
    rw [← habs]
    exact mul_le_mul hba.le hnorm (norm_nonneg _) ha.le
  linarith

theorem mapsTo_futureCone (A : LorentzGroup m) :
    MapsTo A (futureCone (EuclideanSpace ℝ (Fin (m + 1))))
      (futureCone (EuclideanSpace ℝ (Fin (m + 1)))) := by
  intro v hv
  have hq : 0 < (A v).1 ^ 2 - ‖(A v).2‖ ^ 2 := by
    rw [← minkowskiNormSq_def, A.map_minkowskiNormSq]
    exact minkowskiNormSq_pos hv
  rw [mem_futureCone] at hv ⊢
  have hv1 : 0 < v.1 := (norm_nonneg _).trans_lt hv
  have hpos := A.time_pos_of_norm_le hv1 hv.le
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hpos.le two_ne_zero).1 (by linarith)

instance : Group (LorentzGroup m) where
  one :=
    { toLinearEquiv := LinearEquiv.refl ℝ _
      map_lorentzForm' := fun _ _ ↦ rfl
      time_pos' := zero_lt_one }
  mul A B :=
    { toLinearEquiv := B.toLinearEquiv.trans A.toLinearEquiv
      map_lorentzForm' := fun u v ↦ by simp [A.map_lorentzForm, B.map_lorentzForm]
      time_pos' := A.time_pos_of_norm_le B.time_pos' (by
        have h : B (1, 0) ∈ futureCone (EuclideanSpace ℝ (Fin (m + 1))) :=
          B.mapsTo_futureCone (by simp [mem_futureCone])
        exact (mem_futureCone.mp h).le) }
  inv A :=
    { toLinearEquiv := A.toLinearEquiv.symm
      map_lorentzForm' := fun u v ↦ by
        have h := A.map_lorentzForm (A.toLinearEquiv.symm u) (A.toLinearEquiv.symm v)
        simpa using h.symm
      time_pos' := by
        have h := A.map_lorentzForm (1, 0) (A.toLinearEquiv.symm (1, 0))
        simp only [LinearEquiv.apply_symm_apply, lorentzForm_apply, inner_zero_right,
          zero_sub, mul_one, inner_zero_left, one_mul] at h
        have : (A.toLinearEquiv.symm (1, 0)).1 = (A (1, 0)).1 := by linarith
        rw [this]
        exact A.time_pos' }
  mul_assoc A B C := LorentzGroup.ext (LinearEquiv.ext fun _ ↦ rfl)
  one_mul A := LorentzGroup.ext (LinearEquiv.ext fun _ ↦ rfl)
  mul_one A := LorentzGroup.ext (LinearEquiv.ext fun _ ↦ rfl)
  inv_mul_cancel A := LorentzGroup.ext (LinearEquiv.ext fun v ↦ A.toLinearEquiv.symm_apply_apply v)

@[simp]
theorem one_apply (v : ℝ × EuclideanSpace ℝ (Fin (m + 1))) : (1 : LorentzGroup m) v = v := (rfl)

@[simp]
theorem mul_apply (A B : LorentzGroup m) (v : ℝ × EuclideanSpace ℝ (Fin (m + 1))) :
    (A * B) v = A (B v) := (rfl)

@[simp]
theorem inv_apply_apply (A : LorentzGroup m) (v : ℝ × EuclideanSpace ℝ (Fin (m + 1))) :
    A⁻¹ (A v) = v := A.toLinearEquiv.symm_apply_apply v

@[simp]
theorem apply_inv_apply (A : LorentzGroup m) (v : ℝ × EuclideanSpace ℝ (Fin (m + 1))) :
    A (A⁻¹ v) = v := A.toLinearEquiv.apply_symm_apply v

theorem map_hypLift_mem_hyperboloid (A : LorentzGroup m) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    A (hypLift x) ∈ hyperboloid (EuclideanSpace ℝ (Fin (m + 1))) := by
  rw [mem_hyperboloid]
  refine ⟨A.time_pos_of_norm_le (by rw [hypLift_fst]; exact hypTime_pos x)
    (by rw [hypLift_fst, hypLift_snd]; exact (norm_lt_hypTime x).le), ?_⟩
  rw [A.map_minkowskiNormSq]
  exact (mem_hyperboloid.mp (hypLift_mem_hyperboloid x)).2

/-- Action of `LorentzGroup m` on `HypSpace m`. -/
instance : MulAction (LorentzGroup m) (HypSpace m) where
  smul A x := WithMetric.toWithMetric (hypMetric m) (A (hypLift x.ofWithMetric)).2
  one_smul x := by
    apply WithMetric.ofWithMetric_injective
    change ((1 : LorentzGroup m) (hypLift x.ofWithMetric)).2 = x.ofWithMetric
    rw [one_apply, hypLift_snd]
  mul_smul A B x := by
    apply WithMetric.ofWithMetric_injective
    have hB : hypLift (B (hypLift x.ofWithMetric)).2 = B (hypLift x.ofWithMetric) := by
      have hmem := B.map_hypLift_mem_hyperboloid x.ofWithMetric
      exact Prod.ext (by
        rw [hypLift_fst, hypTime_def, ← Hyperboloid.time_sq ⟨B (hypLift x.ofWithMetric), hmem⟩,
          Real.sqrt_sq (mem_hyperboloid.mp hmem).1.le]) (hypLift_snd _)
    change ((A * B) (hypLift x.ofWithMetric)).2 =
      (A (hypLift (B (hypLift x.ofWithMetric)).2)).2
    rw [mul_apply, hB]

theorem ofWithMetric_smul (A : LorentzGroup m) (x : HypSpace m) :
    (A • x).ofWithMetric = (A (hypLift x.ofWithMetric)).2 := (rfl)

@[simp]
theorem hypLift_smul (A : LorentzGroup m) (x : HypSpace m) :
    hypLift (A • x).ofWithMetric = A (hypLift x.ofWithMetric) := by
  have hmem := A.map_hypLift_mem_hyperboloid x.ofWithMetric
  apply Prod.ext
  · rw [hypLift_fst, ofWithMetric_smul, hypTime_def,
      ← Hyperboloid.time_sq ⟨A (hypLift x.ofWithMetric), hmem⟩,
      Real.sqrt_sq (mem_hyperboloid.mp hmem).1.le]
  · rw [hypLift_snd, ofWithMetric_smul]

/-- The action of `A : LorentzGroup m` on `HypSpace m` is a smooth Riemannian isometry. -/
def toIsom (A : LorentzGroup m) : Isom (𝓡 (m + 1)) (HypSpace m) where
  toFun x := A • x
  invFun x := A⁻¹ • x
  left_inv x := by dsimp only; rw [← mul_smul, inv_mul_cancel, one_smul]
  right_inv x := by dsimp only; rw [← mul_smul, mul_inv_cancel, one_smul]
  contMDiff_toFun := by
    have hmap : (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ (A (hypLift x)).2) =
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin (m + 1)))).comp
          (A.toContinuousLinearEquiv.toContinuousLinearMap) ∘
          (fun x ↦ (hypTime x, x)) := by
      funext x
      exact congrArg (fun p ↦ (A p).2) (Prod.ext (hypLift_fst x) (hypLift_snd x))
    have hsmooth : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ (A (hypLift x)).2) := by
      rw [hmap]
      exact (ContinuousLinearMap.snd ℝ ℝ _ |>.comp
        A.toContinuousLinearEquiv.toContinuousLinearMap).contDiff.comp
        (contDiff_hypTime.prodMk contDiff_id)
    exact (WithMetric.contMDiff_toWithMetric.comp hsmooth.contMDiff).comp
      WithMetric.contMDiff_ofWithMetric
  contMDiff_invFun := by
    have hmap : (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ (A⁻¹ (hypLift x)).2) =
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin (m + 1)))).comp
          (A⁻¹.toContinuousLinearEquiv.toContinuousLinearMap) ∘
          (fun x ↦ (hypTime x, x)) := by
      funext x
      exact congrArg (fun p ↦ (A⁻¹ p).2) (Prod.ext (hypLift_fst x) (hypLift_snd x))
    have hsmooth : ContDiff ℝ ∞
        (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ (A⁻¹ (hypLift x)).2) := by
      rw [hmap]
      exact (ContinuousLinearMap.snd ℝ ℝ _ |>.comp
        A⁻¹.toContinuousLinearEquiv.toContinuousLinearMap).contDiff.comp
        (contDiff_hypTime.prodMk contDiff_id)
    exact (WithMetric.contMDiff_toWithMetric.comp hsmooth.contMDiff).comp
      WithMetric.contMDiff_ofWithMetric
  inner_mfderiv' x u v := by
    -- Compute the differential in Euclidean coordinates via `hypLift (A • x) = A (hypLift x)`.
    let f : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
      fun y ↦ (A (hypLift y)).2
    have hF : (fun y ↦ hypLift (f y)) = (fun y ↦ A (hypLift y)) := by
      funext y
      exact hypLift_smul A (WithMetric.toWithMetric (hypMetric m) y)
    have hderiv_lift : ∀ z : EuclideanSpace ℝ (Fin (m + 1)),
        HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ hypLift y)
          (Hyperboloid.tangentLift (Hyperboloid.parametrization z)) z := fun z ↦
      (Hyperboloid.hasFDerivAt_parametrization z).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ hypLift_eq_parametrization y)
    have hderiv_f : HasFDerivAt f
        ((ContinuousLinearMap.snd ℝ ℝ _).comp
          (A.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (Hyperboloid.tangentLift (Hyperboloid.parametrization x.ofWithMetric))))
        x.ofWithMetric :=
      ((ContinuousLinearMap.snd ℝ ℝ _).hasFDerivAt.comp x.ofWithMetric
        (A.toContinuousLinearEquiv.hasFDerivAt.comp x.ofWithMetric
          (hderiv_lift x.ofWithMetric))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by simp [f])
    have hderiv_comp : HasFDerivAt (fun y ↦ hypLift (f y))
        ((Hyperboloid.tangentLift (Hyperboloid.parametrization (f x.ofWithMetric))).comp
          (fderiv ℝ f x.ofWithMetric)) x.ofWithMetric :=
      (hderiv_lift (f x.ofWithMetric)).comp x.ofWithMetric hderiv_f.differentiableAt.hasFDerivAt
    have hderiv_rhs : HasFDerivAt (fun y ↦ A (hypLift y))
        (A.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (Hyperboloid.tangentLift (Hyperboloid.parametrization x.ofWithMetric)))
        x.ofWithMetric :=
      (A.toContinuousLinearEquiv.hasFDerivAt.comp x.ofWithMetric
        (hderiv_lift x.ofWithMetric)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by simp)
    rw [hF] at hderiv_comp
    have hLiftEq := hderiv_comp.unique hderiv_rhs
    have hmf : ∀ w : TangentSpace (𝓡 (m + 1)) x,
        tangentSpaceCastModel (𝓡 (m + 1)) (A • x)
          (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (fun y : HypSpace m ↦ A • y) x w) =
          fderiv ℝ f x.ofWithMetric (tangentSpaceCastModel (𝓡 (m + 1)) x w) := by
      intro w
      have hcomp : (fun y : HypSpace m ↦ A • y) =
          WithMetric.toWithMetric (hypMetric m) ∘ f ∘ WithMetric.ofWithMetric := rfl
      change mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (fun y : HypSpace m ↦ A • y) x w =
        fderiv ℝ f x.ofWithMetric (tangentSpaceCastModel (𝓡 (m + 1)) x w)
      rw [hcomp, mfderiv_comp_apply x (WithMetric.hasMFDerivAt_toWithMetric _).mdifferentiableAt
          (hderiv_f.differentiableAt.mdifferentiableAt.comp x
            (WithMetric.hasMFDerivAt_ofWithMetric x).mdifferentiableAt),
        mfderiv_comp_apply x hderiv_f.differentiableAt.mdifferentiableAt
          (WithMetric.hasMFDerivAt_ofWithMetric x).mdifferentiableAt,
        WithMetric.mfderiv_toWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply,
        mfderiv_eq_fderiv]
      rfl
    change ⟪mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (fun y : HypSpace m ↦ A • y) x u,
      mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (fun y : HypSpace m ↦ A • y) x v⟫_ℝ = ⟪u, v⟫_ℝ
    rw [hypSpace_inner_eq_lorentzForm, hypSpace_inner_eq_lorentzForm, hmf u, hmf v]
    have hu' := DFunLike.congr_fun hLiftEq (tangentSpaceCastModel (𝓡 (m + 1)) x u)
    have hv' := DFunLike.congr_fun hLiftEq (tangentSpaceCastModel (𝓡 (m + 1)) x v)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      coe_toContinuousLinearEquiv] at hu' hv'
    change lorentzForm
        (Hyperboloid.tangentLift (Hyperboloid.parametrization (f x.ofWithMetric))
          (fderiv ℝ f x.ofWithMetric (tangentSpaceCastModel (𝓡 (m + 1)) x u)))
        (Hyperboloid.tangentLift (Hyperboloid.parametrization (f x.ofWithMetric))
          (fderiv ℝ f x.ofWithMetric (tangentSpaceCastModel (𝓡 (m + 1)) x v))) = _
    rw [hu', hv', A.map_lorentzForm]

@[simp]
theorem toIsom_apply (A : LorentzGroup m) (x : HypSpace m) : A.toIsom x = A • x := (rfl)

/-- Embed an orthogonal transformation `U ∈ O(m + 1)` into `LorentzGroup m`. -/
def ofOrthogonal (U : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))) :
    LorentzGroup m where
  toLinearEquiv := LinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ) U.toLinearEquiv
  map_lorentzForm' u v := by
    simp [lorentzForm_apply, U.inner_map_map]
  time_pos' := zero_lt_one

@[simp]
theorem ofOrthogonal_apply
    (U : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ofOrthogonal U (t, x) = (t, U x) := (rfl)

@[simp]
theorem ofOrthogonal_smul
    (U : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (x : HypSpace m) :
    (ofOrthogonal U • x).ofWithMetric = U x.ofWithMetric := by
  rw [ofWithMetric_smul, ← Prod.eta (hypLift x.ofWithMetric), ofOrthogonal_apply, hypLift_snd]

/-- Hyperbolic boost by parameter `t ∈ ℝ` in coordinate `0`. -/
def boost (t : ℝ) : LorentzGroup m where
  toLinearEquiv :=
    { toFun := fun v ↦
        (Real.cosh t * v.1 + Real.sinh t * v.2 0,
          hypConsCLM m (Real.sinh t * v.1 + Real.cosh t * v.2 0, hypTailCLM m v.2))
      invFun := fun v ↦
        (Real.cosh t * v.1 - Real.sinh t * v.2 0,
          hypConsCLM m (-Real.sinh t * v.1 + Real.cosh t * v.2 0, hypTailCLM m v.2))
      map_add' := fun u v ↦ by
        refine Prod.ext (by simp; ring) ?_
        ext i; refine Fin.cases ?_ ?_ i <;> simp; ring
      map_smul' := fun c v ↦ by
        refine Prod.ext (by simp; ring) ?_
        ext i; refine Fin.cases ?_ ?_ i <;> simp; ring
      left_inv := fun v ↦ by
        have hch : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
        refine Prod.ext ?_ ?_
        · dsimp only
          rw [hypConsCLM_zero]
          linear_combination v.1 * hch
        · ext i
          refine Fin.cases ?_ ?_ i
          · dsimp only
            rw [hypConsCLM_zero, hypConsCLM_zero]
            linear_combination v.2 0 * hch
          · intro j
            dsimp only
            rw [hypConsCLM_succ, hypTailCLM_apply, hypConsCLM_succ, hypTailCLM_apply]
      right_inv := fun v ↦ by
        have hch : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
        refine Prod.ext ?_ ?_
        · dsimp only
          rw [hypConsCLM_zero]
          linear_combination v.1 * hch
        · ext i
          refine Fin.cases ?_ ?_ i
          · dsimp only
            rw [hypConsCLM_zero, hypConsCLM_zero]
            linear_combination v.2 0 * hch
          · intro j
            dsimp only
            rw [hypConsCLM_succ, hypTailCLM_apply, hypConsCLM_succ, hypTailCLM_apply] }
  map_lorentzForm' u v := by
    have hch : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
    simp only [lorentzForm_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      inner_hypConsCLM, inner_split u.2 v.2]
    linear_combination (u.2 0 * v.2 0 - u.1 * v.1) * hch
  time_pos' := by
    simp [Real.cosh_pos t]

@[simp]
theorem boost_apply (t : ℝ) (s : ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    boost t (s, x) =
      (Real.cosh t * s + Real.sinh t * x 0,
        hypConsCLM m (Real.sinh t * s + Real.cosh t * x 0, hypTailCLM m x)) := (rfl)

@[simp]
theorem boost_zero : (boost (m := m) 0) = 1 := by
  apply LorentzGroup.ext
  refine LinearEquiv.ext fun ⟨s, x⟩ ↦ Prod.ext ?_ ?_
  · simp
  · ext i
    refine Fin.cases ?_ ?_ i <;> simp

theorem boost_add (s t : ℝ) : boost (m := m) (s + t) = boost s * boost t := by
  apply LorentzGroup.ext
  refine LinearEquiv.ext fun ⟨a, x⟩ ↦ Prod.ext ?_ ?_
  · simp [Real.cosh_add, Real.sinh_add]
    ring
  · ext i
    refine Fin.cases ?_ ?_ i
    · simp [Real.cosh_add, Real.sinh_add]
      ring
    · intro j
      simp

theorem boost_neg (t : ℝ) : boost (m := m) (-t) = (boost t)⁻¹ :=
  (inv_eq_of_mul_eq_one_left (by rw [← boost_add, neg_add_cancel, boost_zero])).symm

/-- Existence of an orthogonal transformation mapping `e₀` to any given unit vector `u`. -/
theorem exists_linearIsometryEquiv_single_zero {u : EuclideanSpace ℝ (Fin (m + 1))}
    (hu : ‖u‖ = 1) :
    ∃ U : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)),
      U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = u := by
  set e0 : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  by_cases h : u = e0
  · exact ⟨LinearIsometryEquiv.refl ℝ _, by simp [e0, h]⟩
  · -- Reflect across the hyperplane orthogonal to `u - e0`.
    have hne : u - e0 ≠ 0 := sub_ne_zero.mpr h
    refine ⟨(ℝ ∙ (u - e0))ᗮ.reflection, ?_⟩
    have hinner : ⟪u - e0, e0⟫_ℝ = -(‖u - e0‖ ^ 2 / 2) := by
      have hsq : ‖u - e0‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, e0⟫_ℝ + ‖e0‖ ^ 2 := norm_sub_sq_real u e0
      rw [hu, he0] at hsq
      rw [inner_sub_left, real_inner_self_eq_norm_sq, he0]
      linarith
    have hpos : ‖u - e0‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    simp only [hinner, RCLike.ofReal_real_eq_id, id_eq]
    have hcoeff : -(‖u - e0‖ ^ 2 / 2) / ‖u - e0‖ ^ 2 = -((2 : ℝ)⁻¹) := by
      field_simp [hpos]
    rw [hcoeff]
    module

/-- `LorentzGroup m` acts transitively on `HypSpace m`. -/
theorem exists_smul_hypOrigin_eq (p : HypSpace m) :
    ∃ A : LorentzGroup m, A • hypOrigin m = p := by
  by_cases hp : p.ofWithMetric = 0
  · refine ⟨1, ?_⟩
    apply WithMetric.ofWithMetric_injective
    simpa [ofWithMetric_hypOrigin] using hp.symm
  · set r := Real.arsinh ‖p.ofWithMetric‖
    set u := ‖p.ofWithMetric‖⁻¹ • p.ofWithMetric
    have hnorm : ‖p.ofWithMetric‖ ≠ 0 := norm_ne_zero_iff.mpr hp
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hp)),
        inv_mul_cancel₀ hnorm]
    obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_single_zero hu
    refine ⟨ofOrthogonal U * boost r, ?_⟩
    apply WithMetric.ofWithMetric_injective
    have hboost : (boost (m := m) r • hypOrigin m).ofWithMetric =
        Real.sinh r • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [ofWithMetric_smul]
      · intro j
        simp [ofWithMetric_smul]
    rw [mul_smul, ofOrthogonal_smul, hboost, map_smul, hU, Real.sinh_arsinh,
      smul_smul, mul_inv_cancel₀ hnorm, one_smul]

/-- Any element of `LorentzGroup m` fixing the origin is an orthogonal transformation. -/
theorem exists_ofOrthogonal_of_smul_hypOrigin {A : LorentzGroup m}
    (hA : A • hypOrigin m = hypOrigin m) :
    ∃ U : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)),
      A = ofOrthogonal U := by
  have h10 : A (1, 0) = (1, 0) := by
    have := hypLift_smul A (hypOrigin m)
    simpa [hA] using this.symm
  have hfst : ∀ x : EuclideanSpace ℝ (Fin (m + 1)), (A (0, x)).1 = 0 := by
    intro x
    have h := A.map_lorentzForm (1, 0) (0, x)
    rw [h10] at h
    simpa [lorentzForm_apply] using h
  have hlin : ∀ x y : EuclideanSpace ℝ (Fin (m + 1)),
      ⟪(A (0, x)).2, (A (0, y)).2⟫_ℝ = ⟪x, y⟫_ℝ := by
    intro x y
    have h := A.map_lorentzForm (0, x) (0, y)
    simpa [lorentzForm_apply, hfst x, hfst y] using h
  let f : EuclideanSpace ℝ (Fin (m + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    LinearMap.isometryOfInner
      { toFun := fun x ↦ (A (0, x)).2
        map_add' := fun x y ↦ by
          have : ((0 : ℝ), x + y) = (0, x) + (0, y) := by simp
          rw [this, map_add]; rfl
        map_smul' := fun c x ↦ by
          have : ((0 : ℝ), c • x) = c • (0, x) := by simp
          rw [this, map_smul]; rfl }
      hlin
  let U := f.toLinearIsometryEquiv rfl
  refine ⟨U, ?_⟩
  apply LorentzGroup.ext
  refine LinearEquiv.ext fun ⟨t, x⟩ ↦ Prod.ext ?_ ?_
  · have hsplit : (t, x) = t • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (m + 1)))) + (0, x) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, h10]
    simp [hfst x]
  · have hsplit : (t, x) = t • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (m + 1)))) + (0, x) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, h10]
    simp [U, f]

/-- **Cartan decomposition** of `O⁺(m + 1, 1)`: every `A` factors as `U₁ * boost t * U₂`. -/
theorem cartan_decomposition (A : LorentzGroup m) :
    ∃ (U₁ U₂ : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))) (t : ℝ),
      A = ofOrthogonal U₁ * boost t * ofOrthogonal U₂ := by
  set p := A • hypOrigin m
  by_cases hp : p.ofWithMetric = 0
  · have hfix : A • hypOrigin m = hypOrigin m :=
      WithMetric.ofWithMetric_injective (by rwa [ofWithMetric_hypOrigin])
    obtain ⟨U, rfl⟩ := exists_ofOrthogonal_of_smul_hypOrigin hfix
    refine ⟨U, LinearIsometryEquiv.refl ℝ _, 0, ?_⟩
    apply LorentzGroup.ext
    refine LinearEquiv.ext fun ⟨s, x⟩ ↦ Prod.ext (by simp) (by simp)
  · set t := Real.arsinh ‖p.ofWithMetric‖
    set u := ‖p.ofWithMetric‖⁻¹ • p.ofWithMetric
    have hnorm : ‖p.ofWithMetric‖ ≠ 0 := norm_ne_zero_iff.mpr hp
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hp)),
        inv_mul_cancel₀ hnorm]
    obtain ⟨U₁, hU₁⟩ := exists_linearIsometryEquiv_single_zero hu
    have hU1p : (ofOrthogonal U₁ * boost t) • hypOrigin m = p := by
      apply WithMetric.ofWithMetric_injective
      have hboost : (boost (m := m) t • hypOrigin m).ofWithMetric =
          Real.sinh t • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) := by
        ext i; refine Fin.cases ?_ ?_ i
        · simp [ofWithMetric_smul]
        · intro j; simp [ofWithMetric_smul]
      rw [mul_smul, ofOrthogonal_smul, hboost, map_smul, hU₁, Real.sinh_arsinh,
        smul_smul, mul_inv_cancel₀ hnorm, one_smul]
    have hfix : ((ofOrthogonal U₁ * boost t)⁻¹ * A) • hypOrigin m = hypOrigin m := by
      rw [mul_smul, show A • hypOrigin m = p from rfl, ← hU1p, ← mul_smul, inv_mul_cancel,
        one_smul]
    obtain ⟨U₂, hU₂⟩ := exists_ofOrthogonal_of_smul_hypOrigin hfix
    refine ⟨U₁, U₂, t, ?_⟩
    rw [← hU₂, ← mul_assoc, mul_inv_cancel, one_mul]

/-! ### Part 4: Boundary Sphere Action, Conformal Factor, and Busemann Function -/

/-- The visual boundary sphere `S^m ⊂ ℝ^{m+1}` of `HypSpace m`. -/
abbrev HypSphere (m : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1

theorem hypSphere_norm (θ : HypSphere m) : ‖(θ : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 :=
  mem_sphere_zero_iff_norm.mp θ.property

/-- The conformal factor `c(A, θ) = (A (1, θ))_0 > 0` for `A ∈ O⁺(m + 1, 1)` and `θ ∈ S^m`. -/
def lorentzFactor (A : LorentzGroup m) (θ : HypSphere m) : ℝ :=
  (A (1, (θ : EuclideanSpace ℝ (Fin (m + 1))))).1

theorem lorentzFactor_pos (A : LorentzGroup m) (θ : HypSphere m) :
    0 < lorentzFactor A θ :=
  A.time_pos_of_norm_le zero_lt_one (by simp)

/-- Raw boundary action of `LorentzGroup m` on `S^m = ∂ℍ^{m+1}`. -/
def smulSphere (A : LorentzGroup m) (θ : HypSphere m) : HypSphere m :=
  ⟨(lorentzFactor A θ)⁻¹ • (A (1, (θ : EuclideanSpace ℝ (Fin (m + 1))))).2, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (lorentzFactor_pos A θ))]
    have hq : minkowskiNormSq (A (1, (θ : EuclideanSpace ℝ (Fin (m + 1))))) = 0 := by
      rw [A.map_minkowskiNormSq, minkowskiNormSq_def]
      simp
    rw [minkowskiNormSq_def] at hq
    have hnorm : ‖(A (1, (θ : EuclideanSpace ℝ (Fin (m + 1))))).2‖ = lorentzFactor A θ := by
      have hsq : ‖(A (1, (θ : EuclideanSpace ℝ (Fin (m + 1))))).2‖ ^ 2 =
          lorentzFactor A θ ^ 2 := by
        change _ = (A (1, (θ : EuclideanSpace ℝ (Fin (m + 1))))).1 ^ 2
        linarith
      nlinarith [norm_nonneg (A (1, (θ : EuclideanSpace ℝ (Fin (m + 1))))).2,
        lorentzFactor_pos A θ]
    rw [hnorm, inv_mul_cancel₀ (lorentzFactor_pos A θ).ne']⟩

/-- Boundary action of `LorentzGroup m` on `S^m = ∂ℍ^{m+1}`. -/
instance : MulAction (LorentzGroup m) (HypSphere m) where
  smul := smulSphere
  one_smul θ := by
    apply Subtype.ext
    change (lorentzFactor (1 : LorentzGroup m) θ)⁻¹ •
      ((1 : LorentzGroup m) (1, (θ : EuclideanSpace ℝ (Fin (m + 1))))).2 = _
    simp [lorentzFactor]
  mul_smul A B θ := by
    apply Subtype.ext
    have hB : ((1 : ℝ), ((smulSphere B θ : HypSphere m) : EuclideanSpace ℝ (Fin (m + 1)))) =
        (lorentzFactor B θ)⁻¹ • B (1, (θ : EuclideanSpace ℝ (Fin (m + 1)))) := by
      refine Prod.ext ?_ rfl
      change (1 : ℝ) = (lorentzFactor B θ)⁻¹ * lorentzFactor B θ
      exact (inv_mul_cancel₀ (lorentzFactor_pos B θ).ne').symm
    have hB' : B (1, (θ : EuclideanSpace ℝ (Fin (m + 1)))) =
        lorentzFactor B θ •
          ((1 : ℝ), ((smulSphere B θ : HypSphere m) : EuclideanSpace ℝ (Fin (m + 1)))) := by
      rw [hB, smul_smul, mul_inv_cancel₀ (lorentzFactor_pos B θ).ne', one_smul]
    have hfac : lorentzFactor (A * B) θ =
        lorentzFactor A (smulSphere B θ) * lorentzFactor B θ := by
      change ((A * B) (1, (θ : EuclideanSpace ℝ (Fin (m + 1))))).1 =
        lorentzFactor A (smulSphere B θ) * lorentzFactor B θ
      rw [mul_apply, hB', map_smul, Prod.smul_fst, smul_eq_mul, mul_comm]
      rfl
    change (lorentzFactor (A * B) θ)⁻¹ •
        ((A * B) (1, (θ : EuclideanSpace ℝ (Fin (m + 1))))).2 =
      (lorentzFactor A (smulSphere B θ))⁻¹ •
        (A (1, ((smulSphere B θ : HypSphere m) : EuclideanSpace ℝ (Fin (m + 1))))).2
    rw [mul_apply, hB', map_smul, Prod.smul_snd, smul_smul, hfac, mul_inv_rev,
      mul_assoc, mul_left_comm, inv_mul_cancel₀ (lorentzFactor_pos B θ).ne', mul_one]

theorem smul_sphere_coe (A : LorentzGroup m) (θ : HypSphere m) :
    ((A • θ : HypSphere m) : EuclideanSpace ℝ (Fin (m + 1))) =
      (lorentzFactor A θ)⁻¹ • (A (1, (θ : EuclideanSpace ℝ (Fin (m + 1))))).2 := (rfl)

theorem lorentz_apply_null (A : LorentzGroup m) (θ : HypSphere m) :
    A (1, (θ : EuclideanSpace ℝ (Fin (m + 1)))) =
      lorentzFactor A θ • ((1 : ℝ), ((A • θ : HypSphere m) : EuclideanSpace ℝ (Fin (m + 1)))) := by
  refine Prod.ext (by simp [lorentzFactor]) ?_
  rw [Prod.smul_snd, smul_sphere_coe, smul_smul, mul_inv_cancel₀ (lorentzFactor_pos A θ).ne',
    one_smul]

theorem lorentzFactor_mul (A B : LorentzGroup m) (θ : HypSphere m) :
    lorentzFactor (A * B) θ = lorentzFactor A (B • θ) * lorentzFactor B θ := by
  change ((A * B) (1, (θ : EuclideanSpace ℝ (Fin (m + 1))))).1 =
    lorentzFactor A (B • θ) * lorentzFactor B θ
  rw [mul_apply, lorentz_apply_null B θ, map_smul, Prod.smul_fst, smul_eq_mul, mul_comm]
  rfl

@[simp]
theorem lorentzFactor_ofOrthogonal
    (U : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (θ : HypSphere m) :
    lorentzFactor (ofOrthogonal U) θ = 1 := (rfl)

@[simp]
theorem ofOrthogonal_smul_sphere
    (U : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (θ : HypSphere m) :
    ((ofOrthogonal U • θ : HypSphere m) : EuclideanSpace ℝ (Fin (m + 1))) =
      U (θ : EuclideanSpace ℝ (Fin (m + 1))) := by
  rw [smul_sphere_coe, lorentzFactor_ofOrthogonal, inv_one, one_smul, ofOrthogonal_apply]

@[simp]
theorem lorentzFactor_boost (t : ℝ) (θ : HypSphere m) :
    lorentzFactor (boost t) θ =
      Real.cosh t + Real.sinh t * (θ : EuclideanSpace ℝ (Fin (m + 1))) 0 := by
  simp [lorentzFactor, boost_apply]

/-- The Busemann function `B(x, θ) = log(√(1 + ‖x‖²) - ⟪x, θ⟫)` normalized at `hypOrigin m`. -/
def busemann (x : HypSpace m) (θ : HypSphere m) : ℝ :=
  Real.log (hypTime x.ofWithMetric - ⟪x.ofWithMetric, (θ : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ)

theorem hypTime_sub_inner_pos (x : HypSpace m) (θ : HypSphere m) :
    0 < hypTime x.ofWithMetric - ⟪x.ofWithMetric, (θ : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ := by
  have hcs : ⟪x.ofWithMetric, (θ : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ ≤ ‖x.ofWithMetric‖ := by
    simpa [hypSphere_norm] using
      real_inner_le_norm x.ofWithMetric (θ : EuclideanSpace ℝ (Fin (m + 1)))
  linarith [norm_lt_hypTime x.ofWithMetric]

theorem exp_busemann (x : HypSpace m) (θ : HypSphere m) :
    Real.exp (busemann x θ) =
      hypTime x.ofWithMetric - ⟪x.ofWithMetric, (θ : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ :=
  Real.exp_log (hypTime_sub_inner_pos x θ)

theorem exp_busemann_eq_neg_lorentzForm (x : HypSpace m) (θ : HypSphere m) :
    Real.exp (busemann x θ) =
      -lorentzForm (hypLift x.ofWithMetric) (1, (θ : EuclideanSpace ℝ (Fin (m + 1)))) := by
  rw [exp_busemann, lorentzForm_apply, hypLift_fst, hypLift_snd, mul_one, neg_sub]

@[simp]
theorem busemann_hypOrigin (θ : HypSphere m) : busemann (hypOrigin m) θ = 0 := by
  simp [busemann]

/-- Transformation law of the Busemann function under `LorentzGroup m`. -/
theorem busemann_smul (A : LorentzGroup m) (x : HypSpace m) (θ : HypSphere m) :
    busemann (A • x) (A • θ) = busemann x θ - Real.log (lorentzFactor A θ) := by
  apply Real.exp_injective
  rw [Real.exp_sub, Real.exp_log (lorentzFactor_pos A θ),
    exp_busemann_eq_neg_lorentzForm, exp_busemann_eq_neg_lorentzForm, hypLift_smul]
  have hnull : ((1 : ℝ), ((A • θ : HypSphere m) : EuclideanSpace ℝ (Fin (m + 1)))) =
      (lorentzFactor A θ)⁻¹ • A (1, (θ : EuclideanSpace ℝ (Fin (m + 1)))) := by
    rw [lorentz_apply_null A θ, smul_smul, inv_mul_cancel₀ (lorentzFactor_pos A θ).ne', one_smul]
  rw [hnull, map_smul, A.map_lorentzForm, smul_eq_mul, div_eq_inv_mul, mul_neg]

/-- Along any `C¹` curve in `HypSpace m`, the derivative of `busemann (γ t) θ` is bounded in
absolute value by the hyperbolic speed `‖curveVelocity γ t‖`. -/
theorem abs_deriv_busemann_le (θ : HypSphere m) {γ : ℝ → HypSpace m} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 (m + 1)) γ t) :
    HasDerivAt (fun s ↦ busemann (γ s) θ)
      (lorentzForm (1, (θ : EuclideanSpace ℝ (Fin (m + 1))))
          (Hyperboloid.tangentLift (Hyperboloid.parametrization (γ t).ofWithMetric)
            (tangentSpaceCastModel (𝓡 (m + 1)) (γ t) (Manifold.curveVelocity (𝓡 (m + 1)) γ t))) /
        lorentzForm (hypLift (γ t).ofWithMetric) (1, (θ : EuclideanSpace ℝ (Fin (m + 1))))) t ∧
    |lorentzForm (1, (θ : EuclideanSpace ℝ (Fin (m + 1))))
          (Hyperboloid.tangentLift (Hyperboloid.parametrization (γ t).ofWithMetric)
            (tangentSpaceCastModel (𝓡 (m + 1)) (γ t) (Manifold.curveVelocity (𝓡 (m + 1)) γ t))) /
        lorentzForm (hypLift (γ t).ofWithMetric) (1, (θ : EuclideanSpace ℝ (Fin (m + 1))))| ≤
      ‖Manifold.curveVelocity (𝓡 (m + 1)) γ t‖ := by
  set c : ℝ → EuclideanSpace ℝ (Fin (m + 1)) := fun s ↦ (γ s).ofWithMetric
  have hc : DifferentiableAt ℝ c t := by
    have h := (WithMetric.hasMFDerivAt_ofWithMetric (γ t)).mdifferentiableAt.comp t hγ
    exact mdifferentiableAt_iff_differentiableAt.mp h
  have hvel : deriv c t =
      tangentSpaceCastModel (𝓡 (m + 1)) (γ t) (Manifold.curveVelocity (𝓡 (m + 1)) γ t) :=
    (tangentSpaceCastModel_curveVelocity hγ).symm
  have hlift : HasDerivAt (fun s ↦ hypLift (c s))
      (Hyperboloid.tangentLift (Hyperboloid.parametrization (c t)) (deriv c t)) t := by
    have hpar : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ hypLift y)
        (Hyperboloid.tangentLift (Hyperboloid.parametrization (c t))) (c t) :=
      (Hyperboloid.hasFDerivAt_parametrization (c t)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ hypLift_eq_parametrization y)
    exact hpar.comp_hasDerivAt t hc.hasDerivAt
  have harg : HasDerivAt
      (fun s ↦ -lorentzForm (hypLift (c s)) (1, (θ : EuclideanSpace ℝ (Fin (m + 1)))))
      (-lorentzForm (Hyperboloid.tangentLift (Hyperboloid.parametrization (c t)) (deriv c t))
        (1, (θ : EuclideanSpace ℝ (Fin (m + 1))))) t := by
    let L : (ℝ × EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ] ℝ :=
      -(ContinuousLinearMap.flip lorentzForm (1, (θ : EuclideanSpace ℝ (Fin (m + 1)))))
    have hL : HasDerivAt (L ∘ fun s ↦ hypLift (c s))
        (L (Hyperboloid.tangentLift (Hyperboloid.parametrization (c t)) (deriv c t))) t :=
      L.hasFDerivAt.comp_hasDerivAt t hlift
    exact hL
  have hneg : -lorentzForm (hypLift (c t)) (1, (θ : EuclideanSpace ℝ (Fin (m + 1)))) ≠ 0 := by
    rw [← exp_busemann_eq_neg_lorentzForm]
    exact (Real.exp_pos _).ne'
  refine ⟨?_, ?_⟩
  · have heq : (fun s ↦ busemann (γ s) θ) = fun s ↦
        Real.log (-lorentzForm (hypLift (c s))
          (1, (θ : EuclideanSpace ℝ (Fin (m + 1))))) := by
      funext s
      rw [← exp_busemann_eq_neg_lorentzForm, Real.log_exp]
    rw [heq]
    refine (harg.log hneg).congr_deriv ?_
    rw [hvel, neg_div_neg_eq, lorentzForm_comm]
  -- Lorentz Cauchy-Schwarz on the tangent hyperplane `T_p H`.
  set p := Hyperboloid.parametrization (c t)
  set ξ : ℝ × EuclideanSpace ℝ (Fin (m + 1)) := (1, (θ : EuclideanSpace ℝ (Fin (m + 1))))
  set w := Hyperboloid.tangentLift p
    (tangentSpaceCastModel (𝓡 (m + 1)) (γ t) (Manifold.curveVelocity (𝓡 (m + 1)) γ t))
  set q := Hyperboloid.tangentProjection p ξ
  have hqself : lorentzForm (q : ℝ × EuclideanSpace ℝ (Fin (m + 1))) q =
      lorentzForm (p : ℝ × EuclideanSpace ℝ (Fin (m + 1))) ξ ^ 2 := by
    have hξ : lorentzForm ξ ξ = 0 := by simp [ξ, lorentzForm_apply]
    simp only [q, Hyperboloid.coe_tangentProjection, map_add, map_smulₛₗ, add_apply,
      smul_apply, smul_eq_mul, hξ, Hyperboloid.lorentzForm_self_eq_neg_one,
      lorentzForm_comm ξ p, RingHom.id_apply]
    ring
  have hqw : lorentzForm (q : ℝ × EuclideanSpace ℝ (Fin (m + 1))) w = lorentzForm ξ w :=
    Hyperboloid.lorentzForm_tangentProjection p ξ ⟨w, Hyperboloid.tangentLift_mem p _⟩
  have hww : lorentzForm w w = ‖Manifold.curveVelocity (𝓡 (m + 1)) γ t‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (x := Manifold.curveVelocity (𝓡 (m + 1)) γ t),
      hypSpace_inner_eq_lorentzForm]
  -- Positivity of `lorentzForm (a • q + b • w) (a • q + b • w)` yields Cauchy-Schwarz.
  have hcs : lorentzForm ξ w ^ 2 ≤
      lorentzForm (p : ℝ × EuclideanSpace ℝ (Fin (m + 1))) ξ ^ 2 *
        ‖Manifold.curveVelocity (𝓡 (m + 1)) γ t‖ ^ 2 := by
    rw [← hqw, ← hqself, ← hww]
    by_cases hqq : lorentzForm (q : ℝ × EuclideanSpace ℝ (Fin (m + 1))) q = 0
    · have hq0 : q = 0 := by
        by_contra hne
        exact (Hyperboloid.lorentzForm_self_pos p q hne).ne' hqq
      simp [hq0]
    · set a := lorentzForm (q : ℝ × EuclideanSpace ℝ (Fin (m + 1))) q
      set b := lorentzForm (q : ℝ × EuclideanSpace ℝ (Fin (m + 1))) w
      have ha : 0 < a := lt_of_le_of_ne
        (by rw [hqself]; exact sq_nonneg _) (Ne.symm hqq)
      have hv : (-b) • (q : ℝ × EuclideanSpace ℝ (Fin (m + 1))) + a • w ∈ Hyperboloid.tangent p :=
        Submodule.add_mem _ (Submodule.smul_mem _ _ q.property)
          (Submodule.smul_mem _ _ (Hyperboloid.tangentLift_mem p _))
      have hnonneg : 0 ≤ lorentzForm
          ((-b) • (q : ℝ × EuclideanSpace ℝ (Fin (m + 1))) + a • w)
          ((-b) • (q : ℝ × EuclideanSpace ℝ (Fin (m + 1))) + a • w) := by
        by_cases hz : (⟨(-b) • (q : ℝ × EuclideanSpace ℝ (Fin (m + 1))) + a • w, hv⟩ :
            Hyperboloid.tangent p) = 0
        · have hz' : (-b) • (q : ℝ × EuclideanSpace ℝ (Fin (m + 1))) + a • w = 0 :=
            congrArg Subtype.val hz
          rw [hz', map_zero]
        · exact (Hyperboloid.lorentzForm_self_pos p _ hz).le
      simp only [map_add, map_smulₛₗ, add_apply, smul_apply, smul_eq_mul, RingHom.id_apply,
        lorentzForm_comm w q] at hnonneg
      have hquad : 0 ≤ a * (a * lorentzForm w w - b ^ 2) := by
        have : a * (a * lorentzForm w w - b ^ 2) =
            -b * (-b * a + a * b) + a * (-b * b + a * lorentzForm w w) := by ring
        linarith
      nlinarith
  have hden_ne : lorentzForm (hypLift (γ t).ofWithMetric) ξ ≠ 0 := by
    intro h0
    apply hneg
    simp [c, ξ, h0]
  rw [abs_div]
  rw [div_le_iff₀ (abs_pos.mpr hden_ne)]
  have hsq : |lorentzForm ξ w| ^ 2 ≤
      (‖Manifold.curveVelocity (𝓡 (m + 1)) γ t‖ *
        |lorentzForm (hypLift (γ t).ofWithMetric) ξ|) ^ 2 := by
    rw [mul_pow, sq_abs, sq_abs]
    simpa [p, c, hypLift_eq_parametrization, mul_comm] using hcs
  nlinarith [abs_nonneg (lorentzForm ξ w),
    mul_nonneg (norm_nonneg (Manifold.curveVelocity (𝓡 (m + 1)) γ t))
      (abs_nonneg (lorentzForm (hypLift (γ t).ofWithMetric) ξ))]

end LorentzGroup

/-! ### Part 5: Exact Hyperbolic Distance Formula, Radial Geodesics, and Metric Rigidity -/

/-- Exact hyperbolic distance on `HypSpace m` via
`arcosh (-lorentzForm (hypLift x) (hypLift y))`. -/
def hypDist {m : ℕ} (x y : HypSpace m) : ℝ :=
  Real.arcosh (-lorentzForm (hypLift x.ofWithMetric) (hypLift y.ofWithMetric))

theorem cosh_hypDist {m : ℕ} (x y : HypSpace m) :
    Real.cosh (hypDist x y) = -lorentzForm (hypLift x.ofWithMetric) (hypLift y.ofWithMetric) :=
  Real.cosh_arcosh (one_le_neg_lorentzForm_hypLift x.ofWithMetric y.ofWithMetric)

theorem cosh_hypDist_eq {m : ℕ} (x y : HypSpace m) :
    Real.cosh (hypDist x y) =
      hypTime x.ofWithMetric * hypTime y.ofWithMetric - ⟪x.ofWithMetric, y.ofWithMetric⟫_ℝ := by
  rw [cosh_hypDist, lorentzForm_apply, hypLift_fst, hypLift_snd, hypLift_fst, hypLift_snd, neg_sub]

theorem hypDist_nonneg {m : ℕ} (x y : HypSpace m) : 0 ≤ hypDist x y :=
  Real.arcosh_nonneg (one_le_neg_lorentzForm_hypLift x.ofWithMetric y.ofWithMetric)

@[simp]
theorem hypDist_self {m : ℕ} (x : HypSpace m) : hypDist x x = 0 := by
  rw [hypDist, lorentzForm_hypLift_self, neg_neg, Real.arcosh_zero]

theorem hypDist_comm {m : ℕ} (x y : HypSpace m) : hypDist x y = hypDist y x := by
  rw [hypDist, hypDist, lorentzForm_comm]

@[simp]
theorem hypDist_smul {m : ℕ} (A : LorentzGroup m) (x y : HypSpace m) :
    hypDist (A • x) (A • y) = hypDist x y := by
  rw [hypDist, hypDist, LorentzGroup.hypLift_smul, LorentzGroup.hypLift_smul, A.map_lorentzForm]

theorem hypDist_hypOrigin {m : ℕ} (x : HypSpace m) :
    hypDist (hypOrigin m) x = Real.arsinh ‖x.ofWithMetric‖ := by
  have h1 : Real.cosh (hypDist (hypOrigin m) x) = Real.cosh (Real.arsinh ‖x.ofWithMetric‖) := by
    rw [cosh_hypDist_eq, Real.cosh_arsinh, ofWithMetric_hypOrigin, hypTime_zero, one_mul,
      inner_zero_left, sub_zero, hypTime_def]
  exact Real.cosh_injOn (hypDist_nonneg _ _) (Real.arsinh_nonneg_iff.mpr (norm_nonneg _)) h1

theorem sinh_hypDist_hypOrigin {m : ℕ} (x : HypSpace m) :
    Real.sinh (hypDist (hypOrigin m) x) = ‖x.ofWithMetric‖ := by
  rw [hypDist_hypOrigin, Real.sinh_arsinh]

theorem busemann_sub_le_riemannianEDist {m : ℕ} (θ : LorentzGroup.HypSphere m)
    (x y : HypSpace m) :
    ENNReal.ofReal (LorentzGroup.busemann y θ - LorentzGroup.busemann x θ) ≤
      Manifold.riemannianEDist (𝓡 (m + 1)) x y := by
  apply Manifold.le_riemannianEDist_of_forall_le_pathELength
  intro γ h0 h1 hγ
  let f : ℝ → ℝ := fun s ↦ LorentzGroup.busemann (γ s) θ
  have hcont : ContinuousOn f (Icc 0 1) := by
    have hcomp : f = (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
        Real.log (hypTime z - ⟪z, (θ : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ)) ∘
        WithMetric.ofWithMetric ∘ γ := rfl
    rw [hcomp]
    refine Continuous.comp_continuousOn ?_
      (WithMetric.continuous_ofWithMetric.comp_continuousOn hγ.continuousOn)
    refine Continuous.log (contDiff_hypTime.continuous.sub
      (continuous_id.inner continuous_const)) fun z ↦ ?_
    exact (LorentzGroup.hypTime_sub_inner_pos (WithMetric.toWithMetric (hypMetric m) z) θ).ne'
  let σ : ℝ → ℝ := fun s ↦ ‖Manifold.curveVelocityWithin (𝓡 (m + 1)) γ (Icc 0 1) s‖
  have hσ : ContinuousOn σ (Icc 0 1) :=
    hγ.continuousOn_norm_curveVelocityWithin (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ d : ℝ, HasDerivAt f d s ∧ |d| ≤ σ s := by
    intro s hs
    have hd := LorentzGroup.abs_deriv_busemann_le θ
      (((hγ s (Ioo_subset_Icc_self hs)).contMDiffAt
        (Icc_mem_nhds hs.1 hs.2)).mdifferentiableAt (by simp))
    refine ⟨_, hd.1, ?_⟩
    simpa only [σ, Manifold.curveVelocityWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)] using hd.2
  choose! d hd hdb using hderiv
  have hbound : f 1 - f 0 ≤ ∫ s in (0 : ℝ)..1, σ s := by
    have hderiv_le : ∀ s ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun t ↦ f t - ∫ u in (0 : ℝ)..t, σ u) (d s - σ s) s := by
      intro s hs
      have hN : Icc (0 : ℝ) 1 ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
      have hftc : HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..t, σ u) (σ s) s :=
        intervalIntegral.integral_hasDerivAt_right
          ((hσ.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
          ((hσ.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
          (hσ.continuousAt hN)
      exact (hd s hs).sub hftc
    have hcont_sub : ContinuousOn (fun t ↦ f t - ∫ u in (0 : ℝ)..t, σ u) (Icc 0 1) := by
      refine hcont.sub ?_
      have hprim := intervalIntegral.continuousOn_primitive_interval' (μ := MeasureTheory.volume)
        (hσ.intervalIntegrable_of_Icc zero_le_one) left_mem_uIcc
      simpa only [uIcc_of_le zero_le_one] using hprim
    have hanti : AntitoneOn (fun t ↦ f t - ∫ u in (0 : ℝ)..t, σ u) (Icc 0 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont_sub
        (fun s hs ↦ (hderiv_le s
          (by simpa [interior_Icc] using hs)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          have hs' : s ∈ Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hs
          rw [(hderiv_le s hs').deriv]
          linarith [(abs_le.mp (hdb s hs')).2])
    have hle := hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
    simp only [intervalIntegral.integral_same, sub_zero] at hle
    linarith
  have hlen : pathELength (𝓡 (m + 1)) γ 0 1 = ENNReal.ofReal (∫ s in (0 : ℝ)..1, σ s) :=
    hγ.pathELength_eq_ofReal_integral_norm_curveVelocityWithin subset_rfl
  rw [hlen, ← h0, ← h1]
  exact ENNReal.ofReal_le_ofReal hbound

/-- The Riemannian extended distance on `HypSpace m` equals `ENNReal.ofReal (hypDist x y)`. -/
theorem riemannianEDist_eq_ofReal_hypDist {m : ℕ} (x y : HypSpace m) :
    Manifold.riemannianEDist (𝓡 (m + 1)) x y = ENNReal.ofReal (hypDist x y) := by
  -- Reduce to `x = hypOrigin m` using transitivity of `LorentzGroup m`.
  obtain ⟨A, hA⟩ := LorentzGroup.exists_smul_hypOrigin_eq x
  suffices h0 : ∀ z : HypSpace m,
      Manifold.riemannianEDist (𝓡 (m + 1)) (hypOrigin m) z =
        ENNReal.ofReal (hypDist (hypOrigin m) z) by
    have h1 := A.toIsom.riemannianEDist_eq (hypOrigin m) (A⁻¹ • y)
    simp only [LorentzGroup.toIsom_apply, hA, smul_inv_smul] at h1
    rw [h1, h0 (A⁻¹ • y), ← hypDist_smul A (hypOrigin m) (A⁻¹ • y), hA, smul_inv_smul]
  intro z
  apply le_antisymm
  · -- Upper bound: radial hyperbolic curve `s ↦ (sinh (s * r)) • u`.
    by_cases hz : z.ofWithMetric = 0
    · have hz0 : z = hypOrigin m :=
        WithMetric.ofWithMetric_injective (by rwa [ofWithMetric_hypOrigin])
      subst hz0
      simp [Manifold.riemannianEDist_self]
    · set r := Real.arsinh ‖z.ofWithMetric‖
      have hr : 0 < r := Real.arsinh_pos_iff.mpr (norm_pos_iff.mpr hz)
      set u := ‖z.ofWithMetric‖⁻¹ • z.ofWithMetric
      have hnorm : ‖z.ofWithMetric‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hz)),
          inv_mul_cancel₀ hnorm]
      let γ : ℝ → HypSpace m := fun s ↦
        WithMetric.toWithMetric (hypMetric m) (Real.sinh (s * r) • u)
      have hγc : ContDiff ℝ ∞ (fun s : ℝ ↦ Real.sinh (s * r) • u) :=
        (Real.contDiff_sinh.comp (contDiff_id.mul contDiff_const)).smul contDiff_const
      have hγm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (m + 1)) ∞ γ :=
        WithMetric.contMDiff_toWithMetric.comp hγc.contMDiff
      have hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 (m + 1)) 1 γ (Icc 0 1) :=
        hγm.contMDiffOn.of_le (by simp)
      have hγ0 : γ 0 = hypOrigin m := by
        apply WithMetric.ofWithMetric_injective
        simp [γ]
      have hγ1 : γ 1 = z := by
        apply WithMetric.ofWithMetric_injective
        simp [γ, r, u, Real.sinh_arsinh, smul_smul, mul_inv_cancel₀ hnorm]
      have hspeed : ∀ s : ℝ, ‖Manifold.curveVelocity (𝓡 (m + 1)) γ s‖ = r := by
        intro s
        have hd : HasDerivAt (fun t : ℝ ↦ Real.sinh (t * r) • u)
            ((Real.cosh (s * r) * r) • u) s := by
          have h1 : HasDerivAt (fun t : ℝ ↦ Real.sinh (t * r)) (Real.cosh (s * r) * r) s := by
            simpa [mul_comm] using ((hasDerivAt_id s).mul_const r).sinh
          exact h1.smul_const u
        have hvel : tangentSpaceCastModel (𝓡 (m + 1)) (γ s)
            (Manifold.curveVelocity (𝓡 (m + 1)) γ s) = (Real.cosh (s * r) * r) • u := by
          rw [tangentSpaceCastModel_curveVelocity (hγm.mdifferentiable (by simp) s)]
          exact hd.deriv
        have hsq : ‖Manifold.curveVelocity (𝓡 (m + 1)) γ s‖ ^ 2 = r ^ 2 := by
          rw [← real_inner_self_eq_norm_sq (x := Manifold.curveVelocity (𝓡 (m + 1)) γ s),
            hypSpace_inner_def, hvel]
          change ⟪(Real.cosh (s * r) * r) • u, (Real.cosh (s * r) * r) • u⟫_ℝ -
            ⟪Real.sinh (s * r) • u, (Real.cosh (s * r) * r) • u⟫_ℝ *
              ⟪Real.sinh (s * r) • u, (Real.cosh (s * r) * r) • u⟫_ℝ /
                (1 + ‖Real.sinh (s * r) • u‖ ^ 2) = r ^ 2
          simp only [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow,
            mul_one, conj_trivial, norm_smul, Real.norm_eq_abs, sq_abs]
          have hch : 1 + Real.sinh (s * r) ^ 2 = Real.cosh (s * r) ^ 2 := by
            linarith [Real.cosh_sq_sub_sinh_sq (s * r)]
          rw [hch]
          have hpos : Real.cosh (s * r) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos _).ne'
          field_simp [hpos]
          linarith [Real.cosh_sq_sub_sinh_sq (s * r)]
        nlinarith [norm_nonneg (Manifold.curveVelocity (𝓡 (m + 1)) γ s), hr]
      calc Manifold.riemannianEDist (𝓡 (m + 1)) (hypOrigin m) z
          ≤ pathELength (𝓡 (m + 1)) γ 0 1 :=
            Manifold.riemannianEDist_le_pathELength hγ hγ0 hγ1 zero_le_one
        _ = ∫⁻ s in Ioo (0 : ℝ) 1, ‖Manifold.curveVelocity (𝓡 (m + 1)) γ s‖ₑ := by
            rw [pathELength_eq_lintegral_mfderiv_Ioo]
            refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
            rw [Manifold.curveVelocity_apply]
            rfl
        _ = ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal r := by
            refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
            rw [← ofReal_norm, hspeed s]
        _ = ENNReal.ofReal (hypDist (hypOrigin m) z) := by
            simp [hypDist_hypOrigin, r]
  · -- Lower bound: evaluate Busemann function in direction `-z / ‖z‖`.
    by_cases hz : z.ofWithMetric = 0
    · have hz0 : z = hypOrigin m :=
        WithMetric.ofWithMetric_injective (by rwa [ofWithMetric_hypOrigin])
      subst hz0
      simp
    · set u := ‖z.ofWithMetric‖⁻¹ • z.ofWithMetric
      have hnorm : ‖z.ofWithMetric‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      let θ : LorentzGroup.HypSphere m := ⟨-u, by
        rw [mem_sphere_zero_iff_norm, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hz)), inv_mul_cancel₀ hnorm]⟩
      have hbus : LorentzGroup.busemann z θ - LorentzGroup.busemann (hypOrigin m) θ =
          hypDist (hypOrigin m) z := by
        rw [LorentzGroup.busemann_hypOrigin, sub_zero, hypDist_hypOrigin, LorentzGroup.busemann,
          Real.arsinh]
        congr 1
        have hinner : ⟪z.ofWithMetric, (θ : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ =
            -‖z.ofWithMetric‖ := by
          change ⟪z.ofWithMetric, -(‖z.ofWithMetric‖⁻¹ • z.ofWithMetric)⟫_ℝ = _
          rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, sq,
            ← mul_assoc, inv_mul_cancel₀ hnorm, one_mul]
        rw [hinner, sub_neg_eq_add, hypTime_def, add_comm, add_comm (1 : ℝ)]
      rw [← hbus]
      exact busemann_sub_le_riemannianEDist θ (hypOrigin m) z

theorem hypDist_eq_dist {m : ℕ} (x y : HypSpace m) :
    let _ : MetricSpace (HypSpace m) := MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
    dist x y = hypDist x y := by
  dsimp only
  let _ : MetricSpace (HypSpace m) := MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
  rw [IsRiemannianManifold.dist_eq_toReal_riemannianEDist (𝓡 (m + 1)),
    riemannianEDist_eq_ofReal_hypDist, ENNReal.toReal_ofReal (hypDist_nonneg x y)]

theorem hypDist_triangle {m : ℕ} (x y z : HypSpace m) :
    hypDist x z ≤ hypDist x y + hypDist y z := by
  let _ : MetricSpace (HypSpace m) := MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
  simpa only [hypDist_eq_dist] using dist_triangle x y z

theorem hypDist_eq_zero {m : ℕ} {x y : HypSpace m} : hypDist x y = 0 ↔ x = y := by
  let _ : MetricSpace (HypSpace m) := MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
  simpa only [hypDist_eq_dist] using dist_eq_zero (x := x) (y := y)

/-- The Busemann function is `1`-Lipschitz for `hypDist`. -/
theorem abs_busemann_sub_le_hypDist {m : ℕ} (θ : LorentzGroup.HypSphere m) (x y : HypSpace m) :
    |LorentzGroup.busemann y θ - LorentzGroup.busemann x θ| ≤ hypDist x y := by
  have h1 : LorentzGroup.busemann y θ - LorentzGroup.busemann x θ ≤ hypDist x y := by
    have h := busemann_sub_le_riemannianEDist θ x y
    rw [riemannianEDist_eq_ofReal_hypDist] at h
    by_cases hpos : 0 ≤ LorentzGroup.busemann y θ - LorentzGroup.busemann x θ
    · exact (ENNReal.ofReal_le_ofReal_iff (hypDist_nonneg x y)).1 h
    · linarith [hypDist_nonneg x y]
  have h2 : LorentzGroup.busemann x θ - LorentzGroup.busemann y θ ≤ hypDist y x := by
    have h := busemann_sub_le_riemannianEDist θ y x
    rw [riemannianEDist_eq_ofReal_hypDist] at h
    by_cases hpos : 0 ≤ LorentzGroup.busemann x θ - LorentzGroup.busemann y θ
    · exact (ENNReal.ofReal_le_ofReal_iff (hypDist_nonneg y x)).1 h
    · linarith [hypDist_nonneg y x]
  rw [hypDist_comm] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- Explicit formula for `riemannianExp` at `hypOrigin m`: `v ↦ (sinh ‖v‖ / ‖v‖) • v`. -/
theorem riemannianExp_hypOrigin {m : ℕ} (v : TangentSpace (𝓡 (m + 1)) (hypOrigin m)) :
    Manifold.riemannianExp (𝓡 (m + 1)) (HypSpace m) (hypOrigin m) v =
      WithMetric.toWithMetric (hypMetric m)
        (if tangentSpaceCastModel (𝓡 (m + 1)) (hypOrigin m) v = 0 then 0
          else (Real.sinh ‖tangentSpaceCastModel (𝓡 (m + 1)) (hypOrigin m) v‖ /
            ‖tangentSpaceCastModel (𝓡 (m + 1)) (hypOrigin m) v‖) •
              tangentSpaceCastModel (𝓡 (m + 1)) (hypOrigin m) v) := by
  set vE : EuclideanSpace ℝ (Fin (m + 1)) := tangentSpaceCastModel (𝓡 (m + 1)) (hypOrigin m) v
  by_cases hv : vE = 0
  · have hv0 : v = 0 := (tangentSpaceCastModel (𝓡 (m + 1)) (hypOrigin m)).injective
      (by simpa [vE] using hv)
    rw [hv0, Manifold.riemannianExp_zero]
    apply WithMetric.ofWithMetric_injective
    simp [ofWithMetric_hypOrigin, hv]
  · simp only [hv, ↓reduceIte]
    let _ : MetricSpace (HypSpace m) := MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
    let _ : CompleteSpace (HypSpace m) := hypSpace_completeSpace_of_riemannianMetric m
    set r := ‖vE‖
    have hr : 0 < r := norm_pos_iff.mpr hv
    set u : EuclideanSpace ℝ (Fin (m + 1)) := r⁻¹ • vE
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
    let γ : ℝ → HypSpace m := fun t ↦ WithMetric.toWithMetric (hypMetric m) (Real.sinh t • u)
    -- Verify `dist (γ s) (γ t) = |s - t|` for all `s, t`.
    have hdist : ∀ s t : ℝ, dist (γ s) (γ t) = |s - t| := by
      intro s t
      rw [hypDist_eq_dist]
      have hcosh : Real.cosh (hypDist (γ s) (γ t)) = Real.cosh |s - t| := by
        rw [cosh_hypDist_eq, Real.cosh_abs, Real.cosh_sub]
        change hypTime (Real.sinh s • u) * hypTime (Real.sinh t • u) -
          ⟪Real.sinh s • u, Real.sinh t • u⟫_ℝ = _
        have ht : ∀ a : ℝ, hypTime (Real.sinh a • u) = Real.cosh a := fun a ↦ by
          rw [hypTime_def, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
          have : 1 + Real.sinh a ^ 2 = Real.cosh a ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq a]
          rw [this, Real.sqrt_sq (Real.cosh_pos a).le]
        rw [ht s, ht t, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hu]
        simp
      exact Real.cosh_injOn (hypDist_nonneg _ _) (abs_nonneg _) hcosh
    -- `γ` is smooth everywhere and locally a geodesic around every `t₀ ∈ ℝ`.
    have hγsmooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (m + 1)) ∞ γ :=
      WithMetric.contMDiff_toWithMetric.comp
        ((Real.contDiff_sinh.smul contDiff_const).contMDiff)
    have hgeod : Manifold.IsGeodesicCurve (𝓡 (m + 1)) γ := by
      rw [Manifold.isGeodesicCurve_iff]
      refine ⟨hγsmooth.of_le (by simp), fun t₀ ↦ ?_⟩
      let η : ℝ → HypSpace m := fun s ↦ γ (t₀ + s)
      obtain ⟨w, -, heq⟩ :=
        Manifold.exists_eventuallyEq_riemannianExp_smul_of_dist_eq_abs (I := 𝓡 (m + 1))
          zero_lt_one fun s _ s' _ ↦ by
            simpa [η, add_sub_add_left_eq_sub] using hdist (t₀ + s) (t₀ + s')
      have hrad_geod : Manifold.IsGeodesicCurve (𝓡 (m + 1))
          (fun s ↦ Manifold.riemannianExp (𝓡 (m + 1)) (HypSpace m) (η 0) (s • w)) := by
        have hmg := (Manifold.isGeodesicCurveOnFrom_maximalGeodesic_univ
          (I := 𝓡 (m + 1)) (M := HypSpace m) (η 0) w).isGeodesicCurveOn
        exact Manifold.isGeodesicCurveOn_univ.1
          (hmg.congr fun s _ ↦ Manifold.riemannianExp_smul (η 0) w s)
      have hshift_geod : Manifold.IsGeodesicCurve (𝓡 (m + 1))
          (fun t ↦ Manifold.riemannianExp (𝓡 (m + 1)) (HypSpace m) (η 0) ((t - t₀) • w)) := by
        have h := hrad_geod.comp_affine 1 (-t₀)
        exact Manifold.isGeodesicCurveOn_univ.1
          ((Manifold.isGeodesicCurveOn_univ.2 h).congr fun t _ ↦ by
            simp [sub_eq_add_neg])
      have heq_shift : γ =ᶠ[𝓝 t₀]
          (fun t ↦ Manifold.riemannianExp (𝓡 (m + 1)) (HypSpace m) (η 0) ((t - t₀) • w)) := by
        have hcont_sub : Tendsto (fun t : ℝ ↦ t - t₀) (𝓝 t₀) (𝓝 0) := by
          simpa using (continuous_sub_right t₀).tendsto t₀
        filter_upwards [hcont_sub.eventually heq] with t ht
        simpa [η] using ht
      obtain ⟨U, hU_sub, hU_open, ht₀U⟩ := eventually_nhds_iff.mp heq_shift
      have hγU : Manifold.IsGeodesicCurveOn (𝓡 (m + 1)) γ U :=
        ((Manifold.isGeodesicCurveOn_univ.2 hshift_geod).mono hU_open.uniqueDiffOn
          (subset_univ _)).congr (fun t ht ↦ hU_sub t ht)
      exact ((Manifold.isGeodesicCurveOn_iff_of_isOpen hU_open).1 hγU).2 t₀ ht₀U
    -- Compute initial data `γ 0 = hypOrigin m` and `curveVelocity γ 0 = u`.
    have hγ0 : γ 0 = hypOrigin m := by
      apply WithMetric.ofWithMetric_injective
      simp [γ]
    have hvel0 : tangentSpaceCastModel (𝓡 (m + 1)) (γ 0) (Manifold.curveVelocity (𝓡 (m + 1)) γ 0) =
        u := by
      have hd : HasDerivAt (fun t : ℝ ↦ Real.sinh t • u) u 0 := by
        simpa using (Real.hasDerivAt_sinh 0).smul_const u
      rw [tangentSpaceCastModel_curveVelocity (hγsmooth.mdifferentiable (by simp) 0)]
      exact hd.deriv
    -- Match `γ r` with `riemannianExp (hypOrigin m) (r • u) = riemannianExp (hypOrigin m) v`.
    let uT : TangentSpace (𝓡 (m + 1)) (hypOrigin m) :=
      (tangentSpaceCastModel (𝓡 (m + 1)) (hypOrigin m)).symm u
    have hvel_heq : HEq (Manifold.curveVelocityWithin (𝓡 (m + 1)) γ univ 0) uT := by
      rw [Manifold.curveVelocityWithin_univ]
      generalize hq : γ 0 = q at hγ0 hvel0 ⊢
      subst hγ0
      exact heq_of_eq ((tangentSpaceCastModel (𝓡 (m + 1)) (hypOrigin m)).injective
        (by simpa [uT] using hvel0))
    have hfrom : Manifold.IsGeodesicCurveOnFrom (𝓡 (m + 1)) γ univ (hypOrigin m) uT :=
      ⟨Manifold.isGeodesicCurveOn_univ.2 hgeod, mem_univ 0, TotalSpace.ext hγ0 hvel_heq⟩
    have hmax := hfrom.eq_maximalGeodesic_of_univ r
    have hv_eq : v = r • uT := by
      apply (tangentSpaceCastModel (𝓡 (m + 1)) (hypOrigin m)).injective
      rw [map_smul, ContinuousLinearEquiv.apply_symm_apply]
      change vE = r • (r⁻¹ • vE)
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    rw [hv_eq, Manifold.riemannianExp_smul, hmax]
    apply WithMetric.ofWithMetric_injective
    simp [γ, u, smul_smul, div_eq_mul_inv]

/-- Global smooth diffeomorphism `exp_0 : T_0(HypSpace m) ≃ₘ^∞ HypSpace m`. -/
def hypExpOriginDiffeo (m : ℕ) :
    TangentSpace (𝓡 (m + 1)) (hypOrigin m) ≃ₘ^∞⟮
      𝓘(ℝ, TangentSpace (𝓡 (m + 1)) (hypOrigin m)), 𝓡 (m + 1)⟯ HypSpace m := by
  let _ : MetricSpace (HypSpace m) := MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
  let _ : CompleteSpace (HypSpace m) := hypSpace_completeSpace_of_riemannianMetric m
  have hdom : Manifold.expDomain (𝓡 (m + 1)) (HypSpace m) (hypOrigin m) = univ :=
    Manifold.expDomain_eq_univ_of_completeSpace (hypOrigin m)
  have hcurv := hypSpace_hasConstantSectionalCurvature m
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, TangentSpace (𝓡 (m + 1)) (hypOrigin m)) (𝓡 (m + 1)) ∞
      (Manifold.riemannianExp (𝓡 (m + 1)) (HypSpace m) (hypOrigin m)) := by
    intro v
    have hv : v ∈ Manifold.expDomain (𝓡 (m + 1)) (HypSpace m) (hypOrigin m) := by
      rw [hdom]; trivial
    have hnorm := Manifold.norm_le_norm_mfderiv_riemannianExp_of_sectionalCurvature_nonpos hv
      (fun _ _ u w hli ↦ by
        rw [CovariantDerivative.hasConstantSectionalCurvature_iff] at hcurv
        rw [(CovariantDerivative.hasSectionalCurvatureAt_iff _ _ _ _).1 (hcurv _) u w hli]
        norm_num)
    have hinj : Function.Injective
        (mfderiv 𝓘(ℝ, TangentSpace (𝓡 (m + 1)) (hypOrigin m)) (𝓡 (m + 1))
          (Manifold.riemannianExp (𝓡 (m + 1)) (HypSpace m) (hypOrigin m)) v) := by
      intro w₁ w₂ hw
      let v₁ : TangentSpace (𝓡 (m + 1)) (hypOrigin m) := w₁
      let v₂ : TangentSpace (𝓡 (m + 1)) (hypOrigin m) := w₂
      have h : ‖v₁ - v₂‖ ≤ 0 := by
        calc ‖v₁ - v₂‖
            ≤ ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 (m + 1)) (hypOrigin m)) (𝓡 (m + 1))
                (Manifold.riemannianExp (𝓡 (m + 1)) (HypSpace m) (hypOrigin m)) v (v₁ - v₂)‖ :=
              hnorm (v₁ - v₂)
          _ = ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 (m + 1)) (hypOrigin m)) (𝓡 (m + 1))
                (Manifold.riemannianExp (𝓡 (m + 1)) (HypSpace m) (hypOrigin m)) v w₁ -
              mfderiv 𝓘(ℝ, TangentSpace (𝓡 (m + 1)) (hypOrigin m)) (𝓡 (m + 1))
                (Manifold.riemannianExp (𝓡 (m + 1)) (HypSpace m) (hypOrigin m)) v w₂‖ := by
              rw [← map_sub]; rfl
          _ = 0 := by rw [hw, sub_self, norm_zero]
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
    exact isLocalDiffeomorphAt_of_injective_mfderiv
      (Manifold.contMDiffOn_riemannianExp (hypOrigin m))
      (Manifold.isOpen_expDomain (hypOrigin m))
      hv BoundarylessManifold.isInteriorPoint (by simp) hinj rfl
  let invF : HypSpace m → TangentSpace (𝓡 (m + 1)) (hypOrigin m) := fun x ↦
    (tangentSpaceCastModel (𝓡 (m + 1)) (hypOrigin m)).symm
      (if x.ofWithMetric = 0 then 0
        else (Real.arsinh ‖x.ofWithMetric‖ / ‖x.ofWithMetric‖) • x.ofWithMetric)
  have hbij : Function.Bijective
      (Manifold.riemannianExp (𝓡 (m + 1)) (HypSpace m) (hypOrigin m)) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨invF, ?_, ?_⟩
    · intro v
      set vE := tangentSpaceCastModel (𝓡 (m + 1)) (hypOrigin m) v
      rw [riemannianExp_hypOrigin]
      apply (tangentSpaceCastModel (𝓡 (m + 1)) (hypOrigin m)).injective
      simp only [invF, ContinuousLinearEquiv.apply_symm_apply]
      change (if (if vE = 0 then 0 else (Real.sinh ‖vE‖ / ‖vE‖) • vE) = 0 then 0
        else (Real.arsinh ‖if vE = 0 then 0 else (Real.sinh ‖vE‖ / ‖vE‖) • vE‖ /
          ‖if vE = 0 then 0 else (Real.sinh ‖vE‖ / ‖vE‖) • vE‖) •
            (if vE = 0 then 0 else (Real.sinh ‖vE‖ / ‖vE‖) • vE)) = vE
      by_cases hv : vE = 0
      · simp [hv]
      · simp only [hv, ↓reduceIte]
        have hpos : 0 < ‖vE‖ := norm_pos_iff.mpr hv
        have hsinh : 0 < Real.sinh ‖vE‖ := Real.sinh_pos_iff.mpr hpos
        have hne : (Real.sinh ‖vE‖ / ‖vE‖) • vE ≠ 0 :=
          smul_ne_zero (div_pos hsinh hpos).ne' hv
        simp only [hne, ↓reduceIte, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hsinh hpos), div_mul_cancel₀ _ hpos.ne', Real.arsinh_sinh,
          smul_smul]
        rw [show ‖vE‖ / Real.sinh ‖vE‖ * (Real.sinh ‖vE‖ / ‖vE‖) = 1 by
          field_simp [hpos.ne', hsinh.ne'], one_smul]
    · intro x
      rw [riemannianExp_hypOrigin]
      apply WithMetric.ofWithMetric_injective
      simp only [invF, ContinuousLinearEquiv.apply_symm_apply]
      by_cases hx : x.ofWithMetric = 0
      · simp [hx]
      · simp only [hx, ↓reduceIte]
        have hpos : 0 < ‖x.ofWithMetric‖ := norm_pos_iff.mpr hx
        have harsinh : 0 < Real.arsinh ‖x.ofWithMetric‖ := Real.arsinh_pos_iff.mpr hpos
        have hne : (Real.arsinh ‖x.ofWithMetric‖ / ‖x.ofWithMetric‖) • x.ofWithMetric ≠ 0 :=
          smul_ne_zero (div_pos harsinh hpos).ne' hx
        simp only [hne, ↓reduceIte, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos harsinh hpos), div_mul_cancel₀ _ hpos.ne', Real.sinh_arsinh,
          smul_smul]
        rw [show ‖x.ofWithMetric‖ / Real.arsinh ‖x.ofWithMetric‖ *
            (Real.arsinh ‖x.ofWithMetric‖ / ‖x.ofWithMetric‖) = 1 by
          field_simp [hpos.ne', harsinh.ne'], one_smul]
  exact hloc.diffeomorphOfBijective hbij

@[simp]
theorem coe_hypExpOriginDiffeo (m : ℕ) :
    ⇑(hypExpOriginDiffeo m) =
      Manifold.riemannianExp (𝓡 (m + 1)) (HypSpace m) (hypOrigin m) := by
  unfold hypExpOriginDiffeo
  exact IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _

/-! ### Part 6: Global Metric Isometry Rigidity -/

/-- **Global metric isometry rigidity of hyperbolic space:** every distance-preserving self-map of
`HypSpace m` (not assumed smooth or surjective!) is the action of an element of `LorentzGroup m`. -/
theorem exists_lorentzGroup_of_hypDist_eq {m : ℕ} (H : HypSpace m → HypSpace m)
    (hH : ∀ x y, hypDist (H x) (H y) = hypDist x y) :
    ∃ A : LorentzGroup m, ∀ x, H x = A • x := by
  obtain ⟨B, hB⟩ := LorentzGroup.exists_smul_hypOrigin_eq (H (hypOrigin m))
  let K : HypSpace m → HypSpace m := fun x ↦ B⁻¹ • H x
  have hK0 : K (hypOrigin m) = hypOrigin m := by
    simp [K, ← hB]
  have hKdist : ∀ x y, hypDist (K x) (K y) = hypDist x y := fun x y ↦ by
    simp [K, hH]
  have hKtime : ∀ x : HypSpace m, hypTime (K x).ofWithMetric = hypTime x.ofWithMetric := by
    intro x
    have h := congrArg Real.cosh (hKdist (hypOrigin m) x)
    rw [hK0, cosh_hypDist_eq, cosh_hypDist_eq] at h
    simpa [ofWithMetric_hypOrigin] using h
  have hKinner : ∀ x y : HypSpace m,
      ⟪(K x).ofWithMetric, (K y).ofWithMetric⟫_ℝ = ⟪x.ofWithMetric, y.ofWithMetric⟫_ℝ := by
    intro x y
    have h := congrArg Real.cosh (hKdist x y)
    rw [cosh_hypDist_eq, cosh_hypDist_eq, hKtime x, hKtime y] at h
    linarith
  let f : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun x ↦ (K (WithMetric.toWithMetric (hypMetric m) x)).ofWithMetric
  have hf_inner : ∀ x y, ⟪f x, f y⟫_ℝ = ⟪x, y⟫_ℝ := fun x y ↦
    hKinner (WithMetric.toWithMetric (hypMetric m) x) (WithMetric.toWithMetric (hypMetric m) y)
  have hf_add : ∀ x y, f (x + y) = f x + f y := by
    intro x y
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, hf_inner]
    ring
  have hf_smul : ∀ (c : ℝ) x, f (c • x) = c • f x := by
    intro c x
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      hf_inner, conj_trivial]
    ring
  let lin : EuclideanSpace ℝ (Fin (m + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    LinearMap.isometryOfInner ⟨⟨f, hf_add⟩, hf_smul⟩ hf_inner
  let U := lin.toLinearIsometryEquiv rfl
  refine ⟨B * LorentzGroup.ofOrthogonal U, fun x ↦ ?_⟩
  have hKx : K x = LorentzGroup.ofOrthogonal U • x := by
    apply WithMetric.ofWithMetric_injective
    rw [LorentzGroup.ofOrthogonal_smul]
    change (K x).ofWithMetric = f x.ofWithMetric
    simp [f]
  calc H x = B • K x := by simp [K]
    _ = (B * LorentzGroup.ofOrthogonal U) • x := by rw [hKx, mul_smul]

end TauCeti.Mostow

end

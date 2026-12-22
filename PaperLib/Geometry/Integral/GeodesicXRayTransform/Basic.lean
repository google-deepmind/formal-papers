module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Conjugate.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Geodesic Calculus, Strictly Convex Boundary Domains, Foliations, and Simple Domains

Intrinsic geometric foundations of the geodesic X-ray transform on smooth finite-dimensional
Riemannian manifolds:
1. Unit-speed geodesics
   `PaperLib.Geometry.Integral.GeodesicXRayTransform.IsUnitSpeedGeodesicOn`, first and second
   derivatives of $C^2$ scalar functions along geodesics via the Riemannian gradient and covariant
   Hessian, conjugate-free subsets
   `PaperLib.Geometry.Integral.GeodesicXRayTransform.IsConjugateFreeOn`, and the Cartan–Hadamard
   nonpositive-sectional-curvature criterion.
2. Phase-space unit-sphere bundle subsets
   `PaperLib.Geometry.Integral.GeodesicXRayTransform.unitSphereBundleSet`, compactness over
   compact base sets, set-level non-trapping
   `PaperLib.Geometry.Integral.GeodesicXRayTransform.IsNonTrappingSet`, and uniform exit-time
   bounds from $C^2$ functions with strictly positive definite Hessian.
3. Smooth Riemannian boundary domains
   `PaperLib.Geometry.Integral.GeodesicXRayTransform.RiemannianBoundaryDomain`, incoming, outgoing,
   and glancing boundary sphere sets, strict boundary convexity
   `PaperLib.Geometry.Integral.GeodesicXRayTransform.IsStrictConvexBoundaryDomain`, global strictly
   convex foliations
   `PaperLib.Geometry.Integral.GeodesicXRayTransform.AdmitsStrictConvexFoliation`, and simple
   Riemannian domains `PaperLib.Geometry.Integral.GeodesicXRayTransform.IsSimpleRiemannianDomain`.
4. Non-vacuity and non-tautology witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

All declarations below live in `namespace PaperLib.Geometry.Integral.GeodesicXRayTransform`:

* `IsUnitSpeedGeodesicOn`, `derivWithin_comp_geodesic`,
  `hasDerivWithinAt_derivWithin_comp_geodesic`, `derivWithin_derivWithin_comp_geodesic`,
  `deriv_deriv_comp_geodesic`, `derivWithin_derivWithin_pos_of_hessian_pos`
* `IsConjugateFreeOn`, `isConjugateFreeOn_of_sectionalCurvature_nonpos`
* `unitSphereBundleSet`, `IsNonTrappingSet`, `isCompact_unitSphereBundleSet`,
  `isCompact_unitSphereSet`, `isNonTrappingSet_of_hessian_pos`
* `RiemannianBoundaryDomain`, `IsStrictConvexBoundaryDomain`, `IsNonTrappingDomain`,
  `IsStrictConvexFoliationOn`, `AdmitsStrictConvexFoliation`,
  `AdmitsStrictConvexFoliation.isNonTrappingDomain`, `IsSimpleRiemannianDomain`
* `exists_unitSpeedGeodesic_and_not_unitSpeedGeodesic_euclidean2`,
  `exists_isNonTrappingSet_and_not_isNonTrappingSet_euclidean2`

## References

* V. A. Sharafutdinov, *Integral Geometry of Tensor Fields*, De Gruyter, 1994.
* G. P. Paternain, M. Salo, and G. Uhlmann, *Geometric Inverse Problems*,
  Cambridge University Press, 2023.
* L. Pestov and G. Uhlmann, *Two dimensional compact simple Riemannian manifolds are boundary
  distance rigid*, Ann. of Math. **161** (2005), 1093–1110.
* G. Uhlmann and A. Vasy, *The inverse problem for the local geodesic ray transform*,
  Invent. Math. **205** (2016), 83–120.
-/

public noncomputable section

open Bundle CovariantDerivative Metric Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

namespace PaperLib.Geometry.Integral.GeodesicXRayTransform

/-! ### Unit-Speed Geodesics, Hessian Second Derivative, Conjugate-Free Sets -/

section GeodesicHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- `γ` is a **unit-speed geodesic** on `s` when it is a geodesic on `s` of unit velocity norm. -/
@[expose] def IsUnitSpeedGeodesicOn (γ : ℝ → M) (s : Set ℝ) : Prop :=
  IsGeodesicCurveOn I γ s ∧ ∀ t ∈ s, ‖curveVelocityWithin I γ s t‖ = 1

/-- Definitional formula for `isUnitSpeedGeodesicOn`. -/
theorem isUnitSpeedGeodesicOn_def (γ : ℝ → M) (s : Set ℝ) :
    IsUnitSpeedGeodesicOn I γ s =
      (IsGeodesicCurveOn I γ s ∧ ∀ t ∈ s, ‖curveVelocityWithin I γ s t‖ = 1) := rfl

@[grind =]
theorem isUnitSpeedGeodesicOn_iff {γ : ℝ → M} {s : Set ℝ} :
    IsUnitSpeedGeodesicOn I γ s ↔
      IsGeodesicCurveOn I γ s ∧ ∀ t ∈ s, ‖curveVelocityWithin I γ s t‖ = 1 := Iff.rfl

section GeodesicProjections
variable {I} {γ : ℝ → M} {s : Set ℝ}

/-- Underlying geodesic curve property of a unit-speed geodesic on `s`. -/
theorem IsUnitSpeedGeodesicOn.isGeodesicCurveOn (h : IsUnitSpeedGeodesicOn I γ s) :
    IsGeodesicCurveOn I γ s := h.1

/-- Unit-norm velocity along `s` for a unit-speed geodesic on `s`. -/
theorem IsUnitSpeedGeodesicOn.norm_curveVelocityWithin (h : IsUnitSpeedGeodesicOn I γ s)
    {t : ℝ} (ht : t ∈ s) : ‖curveVelocityWithin I γ s t‖ = 1 := h.2 t ht

/-- Unit self-inner-product of the velocity along `s` for a unit-speed geodesic on `s`. -/
theorem IsUnitSpeedGeodesicOn.inner_curveVelocityWithin_self (h : IsUnitSpeedGeodesicOn I γ s)
    {t : ℝ} (ht : t ∈ s) : ⟪curveVelocityWithin I γ s t, curveVelocityWithin I γ s t⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, h.norm_curveVelocityWithin ht, one_pow]

/-- Velocity vectors of a unit-speed geodesic on `s` are nonzero at every parameter in `s`. -/
theorem IsUnitSpeedGeodesicOn.curveVelocityWithin_ne_zero (h : IsUnitSpeedGeodesicOn I γ s)
    {t : ℝ} (ht : t ∈ s) : curveVelocityWithin I γ s t ≠ 0 := by
  intro h0
  have h1 := h.norm_curveVelocityWithin ht
  simp [h0] at h1

/-- Restricting a unit-speed geodesic from `s` to a subset `u ⊆ s` with unique differentials. -/
theorem IsUnitSpeedGeodesicOn.mono {u : Set ℝ} (h : IsUnitSpeedGeodesicOn I γ s)
    (hu : UniqueDiffOn ℝ u) (hus : u ⊆ s) : IsUnitSpeedGeodesicOn I γ u := by
  refine ⟨h.isGeodesicCurveOn.mono hu hus, fun t ht ↦ ?_⟩
  rw [curveVelocityWithin_subset hus (hu t ht) (h.isGeodesicCurveOn.mdifferentiableOn t (hus ht))]
  exact h.norm_curveVelocityWithin (hus ht)

/-- On a preconnected set `s`, unit speed at one parameter `t₀ ∈ s` forces unit speed on `s`. -/
theorem isUnitSpeedGeodesicOn_of_norm_eq_one (hγ : IsGeodesicCurveOn I γ s)
    (hs : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hnorm : ‖curveVelocityWithin I γ s t₀‖ = 1) : IsUnitSpeedGeodesicOn I γ s :=
  ⟨hγ, fun _ ht ↦ (hγ.norm_curveVelocityWithin_eq hs ht ht₀).trans hnorm⟩

/-- **First within-set derivative of a differentiable scalar function along a geodesic.** -/
theorem derivWithin_comp_geodesic {ψ : M → ℝ} {t : ℝ}
    (hγ : IsGeodesicCurveOn I γ s) (hψ : MDifferentiableAt I 𝓘(ℝ, ℝ) ψ (γ t)) (ht : t ∈ s) :
    derivWithin (ψ ∘ γ) s t =
      inner ℝ (mgradient I ψ (γ t)) (curveVelocityWithin I γ s t) := by
  rw [inner_mgradient]
  exact (hasDerivWithinAt_comp_curve hψ
    (hasMFDerivWithinAt_curveVelocityWithin (hγ.mdifferentiableOn t ht))).derivWithin
    (hγ.uniqueDiffOn t ht)

/-- **First derivative of a differentiable scalar function along an all-time geodesic.** -/
theorem deriv_comp_geodesic {ψ : M → ℝ} {t : ℝ}
    (hγ : IsGeodesicCurve I γ) (hψ : MDifferentiableAt I 𝓘(ℝ, ℝ) ψ (γ t)) :
    deriv (ψ ∘ γ) t = inner ℝ (mgradient I ψ (γ t)) (curveVelocity I γ t) := by
  simpa only [derivWithin_univ, curveVelocityWithin_univ] using
    derivWithin_comp_geodesic ((isGeodesicCurveOn_univ (I := I) (γ := γ)).mpr hγ) hψ (mem_univ t)

/-- **Intrinsic second derivative of a $C^2$ function along a geodesic (within-set form).** -/
theorem hasDerivWithinAt_derivWithin_comp_geodesic {ψ : M → ℝ} {t : ℝ}
    (hγ : IsGeodesicCurveOn I γ s) (hψ : ∀ r ∈ s, ContMDiffAt I 𝓘(ℝ, ℝ) 2 ψ (γ r)) (ht : t ∈ s) :
    HasDerivWithinAt (derivWithin (ψ ∘ γ) s)
      (hessian I ψ (γ t) (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t)) s t := by
  let _ : IsManifold I (1 + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  have hG : ContMDiffAt I I.tangent 1
      (fun y ↦ (⟨y, mgradient I ψ y⟩ : TangentBundle I M)) (γ t) := by
    simpa only [one_add_one_eq_two] using
      contMDiffAt_mgradient (I := I) (f := ψ) (x := γ t) (n := 1)
        (by simpa only [one_add_one_eq_two] using hψ t ht)
  have hG' : MDiffAt (T% (mgradient I ψ)) (γ t) := hG.mdifferentiableAt (by simp)
  have hbase := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  have hV := differentiableWithinAt_sectionCoord γ (fun r ↦ mgradient I ψ (γ r))
    (hG'.comp_mdifferentiableWithinAt t (hγ.mdifferentiableOn t ht)) hbase
  have hW := differentiableWithinAt_sectionCoord_curveVelocityWithin γ hγ.uniqueDiffOn
    hγ.contMDiffOn ht hbase
  have hprod := (isMetricCompatible_leviCivitaConnection (I := I) (M := M))
    |>.hasDerivWithinAt_inner_alongCurveWithin (hγ.mdifferentiableOn t ht) hV hW
  have hfirst : ∀ r ∈ s, derivWithin (ψ ∘ γ) s r =
      inner ℝ (mgradient I ψ (γ r)) (curveVelocityWithin I γ s r) :=
    fun r hr ↦ derivWithin_comp_geodesic hγ ((hψ r hr).mdifferentiableAt (by simp)) hr
  refine (hprod.congr hfirst (hfirst t ht)).congr_deriv ?_
  rw [alongCurveWithin_pullback_curveVelocityWithin (leviCivitaConnection I M) γ (mgradient I ψ)
      (hγ.uniqueDiffOn t ht) (hγ.mdifferentiableOn t ht) hG',
    ← accelerationWithin_def, hγ.accelerationWithin_eq_zero t ht, inner_zero_right, add_zero,
    ← ModelWithCorners.hessianForm_apply, ModelWithCorners.hessianForm_def]
  rfl

/-- **Second within-set derivative of a $C^2$ scalar function along a geodesic.** -/
theorem derivWithin_derivWithin_comp_geodesic {ψ : M → ℝ} {t : ℝ}
    (hγ : IsGeodesicCurveOn I γ s) (hψ : ∀ r ∈ s, ContMDiffAt I 𝓘(ℝ, ℝ) 2 ψ (γ r)) (ht : t ∈ s) :
    derivWithin (derivWithin (ψ ∘ γ) s) s t =
      hessian I ψ (γ t) (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) :=
  (hasDerivWithinAt_derivWithin_comp_geodesic hγ hψ ht).derivWithin (hγ.uniqueDiffOn t ht)

/-- **Unrestricted second derivative of a $C^2$ scalar function along an all-time geodesic.** -/
theorem deriv_deriv_comp_geodesic {ψ : M → ℝ}
    (hγ : IsGeodesicCurve I γ) (hψ : ∀ r, ContMDiffAt I 𝓘(ℝ, ℝ) 2 ψ (γ r)) (t : ℝ) :
    deriv (deriv (ψ ∘ γ)) t = hessian I ψ (γ t) (curveVelocity I γ t) (curveVelocity I γ t) := by
  simpa only [derivWithin_univ, curveVelocityWithin_univ] using
    derivWithin_derivWithin_comp_geodesic ((isGeodesicCurveOn_univ (I := I) (γ := γ)).mpr hγ)
      (fun r _ ↦ hψ r) (mem_univ t)

/-- Positive definiteness of `hessian I ψ (γ t)` forces strict positivity of `(ψ ∘ γ)''` on `s`. -/
theorem derivWithin_derivWithin_pos_of_hessian_pos {ψ : M → ℝ} {t : ℝ}
    (hγ : IsUnitSpeedGeodesicOn I γ s) (hψ : ∀ r ∈ s, ContMDiffAt I 𝓘(ℝ, ℝ) 2 ψ (γ r)) (ht : t ∈ s)
    (hpos : ∀ w : TangentSpace I (γ t), w ≠ 0 → 0 < hessian I ψ (γ t) w w) :
    0 < derivWithin (derivWithin (ψ ∘ γ) s) s t :=
  (derivWithin_derivWithin_comp_geodesic hγ.isGeodesicCurveOn hψ ht).symm ▸
    hpos _ (hγ.curveVelocityWithin_ne_zero ht)

end GeodesicProjections
end GeodesicHessian

section ConjugateFree
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- `K : Set M` is **free of conjugate points** when no nontrivial unit-speed geodesic segment in
`K` has conjugate endpoints. -/
@[expose] def IsConjugateFreeOn (K : Set M) : Prop :=
  ∀ (γ : ℝ → M) (a b : ℝ), a < b → IsUnitSpeedGeodesicOn I γ (Icc a b) →
    (∀ t ∈ Icc a b, γ t ∈ K) → ¬ IsConjugateOn I γ (Icc a b) a b

/-- Definitional formula for `isConjugateFreeOn`. -/
theorem isConjugateFreeOn_def (K : Set M) :
    IsConjugateFreeOn I K =
      (∀ (γ : ℝ → M) (a b : ℝ), a < b → IsUnitSpeedGeodesicOn I γ (Icc a b) →
        (∀ t ∈ Icc a b, γ t ∈ K) → ¬ IsConjugateOn I γ (Icc a b) a b) := rfl

@[grind =]
theorem isConjugateFreeOn_iff {K : Set M} :
    IsConjugateFreeOn I K ↔
      ∀ (γ : ℝ → M) (a b : ℝ), a < b → IsUnitSpeedGeodesicOn I γ (Icc a b) →
        (∀ t ∈ Icc a b, γ t ∈ K) → ¬ IsConjugateOn I γ (Icc a b) a b := Iff.rfl

section ConjugateFreeProps
variable {I}

/-- Monotonicity of conjugate-freeness under subset inclusion `K₁ ⊆ K₂`. -/
theorem IsConjugateFreeOn.mono {K₁ K₂ : Set M} (h : IsConjugateFreeOn I K₂) (hsub : K₁ ⊆ K₂) :
    IsConjugateFreeOn I K₁ :=
  fun γ a b hab hγ hmem ↦ h γ a b hab hγ fun t ht ↦ hsub (hmem t ht)

/-- The empty subset is vacuously free of conjugate points. -/
theorem isConjugateFreeOn_empty : IsConjugateFreeOn I (∅ : Set M) :=
  fun _ a _ hab _ hmem ↦ False.elim (hmem a (left_mem_Icc.mpr hab.le))

/-- **Cartan–Hadamard conjugate-point criterion.** Nonpositive sectional curvature on `K` rules out
conjugate points along unit-speed geodesic segments in `K`. -/
theorem isConjugateFreeOn_of_sectionalCurvature_nonpos {K : Set M}
    (hsec : ∀ x ∈ K, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u v ≤ 0) : IsConjugateFreeOn I K :=
  fun _ _ _ _ _ hmem ↦ not_isConjugateOn_of_sectionalCurvature_nonpos isPreconnected_Icc
    fun r hr u v hli ↦ hsec _ (hmem r hr) u v hli

end ConjugateFreeProps
end ConjugateFree

/-! ### Unit-Sphere Bundle Subsets and Set-Level Non-Trapping -/

section UnitSphereBundleSet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The **unit sphere bundle over a subset** `K ⊆ M`, `{z ∈ TM | z.proj ∈ K ∧ ‖z.2‖ = 1}`. -/
@[expose] def unitSphereBundleSet (K : Set M) : Set (TangentBundle I M) :=
  {z | z.proj ∈ K ∧ ‖z.snd‖ = 1}

/-- Definitional formula for `unitSphereBundleSet`. -/
theorem unitSphereBundleSet_def (K : Set M) :
    unitSphereBundleSet I K = {z | z.proj ∈ K ∧ ‖z.snd‖ = 1} := rfl

@[grind =]
theorem mem_unitSphereBundleSet_iff {K : Set M} {z : TangentBundle I M} :
    z ∈ unitSphereBundleSet I K ↔ z.proj ∈ K ∧ ‖z.snd‖ = 1 := Iff.rfl

@[simp]
theorem unitSphereBundleSet_empty :
    unitSphereBundleSet I (∅ : Set M) = ∅ := by
  ext z
  simp [mem_unitSphereBundleSet_iff]

/-- Monotonicity of `unitSphereBundleSet` with respect to subset inclusion. -/
theorem unitSphereBundleSet_mono {K₁ K₂ : Set M} (hsub : K₁ ⊆ K₂) :
    unitSphereBundleSet I K₁ ⊆ unitSphereBundleSet I K₂ :=
  fun _ ⟨h1, h2⟩ ↦ ⟨hsub h1, h2⟩

end UnitSphereBundleSet

section NonTrappingSet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- A subset `K : Set M` is **non-trapping** if there exists a uniform finite bound `L > 0` on the
parameter length `b - a` of every unit-speed geodesic segment in `K`. -/
@[expose] def IsNonTrappingSet (K : Set M) : Prop :=
  ∃ L > (0 : ℝ), ∀ (γ : ℝ → M) (a b : ℝ), a < b → IsUnitSpeedGeodesicOn I γ (Icc a b) →
    (∀ t ∈ Icc a b, γ t ∈ K) → b - a ≤ L

/-- Definitional formula for `isNonTrappingSet`. -/
theorem isNonTrappingSet_def (K : Set M) :
    IsNonTrappingSet I K =
      (∃ L > (0 : ℝ), ∀ (γ : ℝ → M) (a b : ℝ), a < b → IsUnitSpeedGeodesicOn I γ (Icc a b) →
        (∀ t ∈ Icc a b, γ t ∈ K) → b - a ≤ L) := rfl

@[grind =]
theorem isNonTrappingSet_iff {K : Set M} :
    IsNonTrappingSet I K ↔
      ∃ L > (0 : ℝ), ∀ (γ : ℝ → M) (a b : ℝ), a < b → IsUnitSpeedGeodesicOn I γ (Icc a b) →
        (∀ t ∈ Icc a b, γ t ∈ K) → b - a ≤ L := Iff.rfl

section NonTrappingSetProps
variable {I}

/-- Monotonicity of `IsNonTrappingSet` under subset inclusion `K₁ ⊆ K₂`. -/
theorem IsNonTrappingSet.mono {K₁ K₂ : Set M} (h : IsNonTrappingSet I K₂) (hsub : K₁ ⊆ K₂) :
    IsNonTrappingSet I K₁ := by
  obtain ⟨L, hL, hbound⟩ := h
  exact ⟨L, hL, fun γ a b hab hγ hmem ↦ hbound γ a b hab hγ fun t ht ↦ hsub (hmem t ht)⟩

/-- The empty subset is vacuously non-trapping. -/
theorem isNonTrappingSet_empty : IsNonTrappingSet I (∅ : Set M) :=
  ⟨1, zero_lt_one, fun _ a _ hab _ hmem ↦ False.elim (hmem a (left_mem_Icc.mpr hab.le))⟩

section
variable (I)

/-- **Compactness of the unit sphere bundle over a compact subset.** -/
theorem isCompact_unitSphereBundleSet {K : Set M} (hK : IsCompact K) :
    IsCompact (unitSphereBundleSet I K) := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
    (n := (1 : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have hle : IsCompact {z : TangentBundle I M | z.proj ∈ K ∧ ‖z.snd‖ ≤ 1} :=
    hK.norm_le_bundle (F := E) (E := fun x : M ↦ TangentSpace I x) 1
  have hcl : IsClosed {z : TangentBundle I M | (1 : ℝ) ≤ ‖z.snd‖} :=
    isClosed_le continuous_const (TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x))
  have heq : unitSphereBundleSet I K =
      {z : TangentBundle I M | z.proj ∈ K ∧ ‖z.snd‖ ≤ 1} ∩
        {z : TangentBundle I M | (1 : ℝ) ≤ ‖z.snd‖} := by
    ext z
    simp only [mem_unitSphereBundleSet_iff, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le⟩, h2.ge⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, le_antisymm h2 h3⟩⟩
  rw [heq]
  exact hle.inter_right hcl

end

private lemma continuous_hessian_self_of_contMDiff_two {ψ : M → ℝ}
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) 2 ψ) :
    Continuous (fun z : TangentBundle I M ↦ hessian I ψ z.proj z.snd z.snd) := by
  let _ : IsManifold I ((0 : ℕ∞ω) + 1 + 1) M := by
    simpa only [zero_add, one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  let _ : IsContMDiffRiemannianBundle I ((0 : ℕ∞ω) + 1) E (fun x : M ↦ TangentSpace I x) := by
    simpa only [zero_add] using
      (inferInstance : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x))
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  have hgrad := contMDiff_mgradient (I := I) (n := (1 : ℕ∞ω))
    (by simpa only [one_add_one_eq_two] using hψ)
  have hconn := contMDiffOn_leviCivitaConnection (I := I) (n := 0) (m := 2) (k := 1) isOpen_univ
    (by norm_num) (by norm_num) hgrad.contMDiffOn
  have hconn' := (contMDiffOn_univ.mp hconn).comp
    (Bundle.contMDiff_proj (n := 0) (IB := I) (F := E) (TangentSpace I))
  have hid : ContMDiff (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E)) 0
      (fun z : TangentBundle I M ↦ TotalSpace.mk' E (E := TangentSpace I) z.proj z.snd) :=
    contMDiff_id.congr fun z ↦ (TotalSpace.eta z).symm
  have hinner : ContMDiff (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) 0
      (fun z : TangentBundle I M ↦
        inner ℝ (leviCivitaConnection I M (mgradient I ψ) z.proj z.snd) z.snd) :=
    ContMDiff.inner_bundle (E := fun x : M ↦ TangentSpace I x)
      (ContMDiff.clm_bundle_apply hconn' hid) hid
  have heq : (fun z : TangentBundle I M ↦ hessian I ψ z.proj z.snd z.snd) =
      fun z : TangentBundle I M ↦
        inner ℝ (leviCivitaConnection I M (mgradient I ψ) z.proj z.snd) z.snd := by
    funext z
    rw [← ModelWithCorners.hessianForm_apply, ModelWithCorners.hessianForm_def]
    rfl
  exact heq ▸ hinner.continuous

/-- **Uniform non-trapping from a $C^2$ strictly convex function on a compact subset.** -/
theorem isNonTrappingSet_of_hessian_pos {K : Set M} (hK : IsCompact K)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) 2 ψ)
    (hpos : ∀ x ∈ K, ∀ v : TangentSpace I x, v ≠ 0 → 0 < hessian I ψ x v v) :
    IsNonTrappingSet I K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact isNonTrappingSet_empty
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hdim0 | hdim_pos
  · refine ⟨1, zero_lt_one, fun γ a _ hab hγ _ ↦ ?_⟩
    have hfin0 : Module.finrank ℝ (TangentSpace I (γ a)) = 0 := by
      rw [TauCeti.finrank_tangentSpace (I := I) (γ a), hdim0]
    have hsub : Subsingleton (TangentSpace I (γ a)) := Module.finrank_zero_iff.mp hfin0
    exact False.elim (hγ.curveVelocityWithin_ne_zero (left_mem_Icc.mpr hab.le)
      (Subsingleton.elim _ _))
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
    (n := (1 : ℕ∞ω)) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let _ : IsManifold I 1 M := IsManifold.of_le (n := 2) one_le_two
  have hdim_x₀ : 0 < Module.finrank ℝ (TangentSpace I x₀) := by
    rwa [TauCeti.finrank_tangentSpace (I := I) x₀]
  have : Nontrivial (TangentSpace I x₀) := Module.nontrivial_of_finrank_pos hdim_x₀
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : TangentSpace I x₀)
  let u₀ : TangentSpace I x₀ := ‖v₀‖⁻¹ • v₀
  have hu₀ : ‖u₀‖ = 1 := by simp [u₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  obtain ⟨z_min, hz_min, hmin⟩ :=
    (isCompact_unitSphereBundleSet I hK).exists_isMinOn ⟨⟨x₀, u₀⟩, hx₀, hu₀⟩
      (continuous_hessian_self_of_contMDiff_two hψ).continuousOn
  set c := hessian I ψ z_min.proj z_min.snd z_min.snd
  have hc : 0 < c := hpos z_min.proj hz_min.1 z_min.snd fun h0 ↦ by
    have h1 := hz_min.2
    simp [h0] at h1
  have hGcont : Continuous (fun x : M ↦ ‖mgradient I ψ x‖) :=
    continuous_norm_mgradient (I := I) (hψ.of_le one_le_two)
  obtain ⟨x_max, _, hmax⟩ := hK.exists_isMaxOn ⟨x₀, hx₀⟩ hGcont.continuousOn
  set B := ‖mgradient I ψ x_max‖
  have hBnonneg : 0 ≤ B := norm_nonneg _
  refine ⟨2 * B / c + 1, by positivity, fun γ a b hab hγ hγK ↦ ?_⟩
  let g := derivWithin (ψ ∘ γ) (Icc a b)
  let g' := fun t : ℝ ↦ hessian I ψ (γ t) (curveVelocityWithin I γ (Icc a b) t)
    (curveVelocityWithin I γ (Icc a b) t)
  have hg_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt g (g' t) (Icc a b) t :=
    fun t ht ↦ hasDerivWithinAt_derivWithin_comp_geodesic hγ.isGeodesicCurveOn
      (fun r _ ↦ hψ (γ r)) ht
  obtain ⟨t_mvt, ht_mvt, hslope⟩ := exists_hasDerivAt_eq_slope g g' hab
    (fun t ht ↦ (hg_deriv t ht).continuousWithinAt)
    (fun t ht ↦ (hg_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have ht_cc : t_mvt ∈ Icc a b := Ioo_subset_Icc_self ht_mvt
  have hc_slope : c ≤ (g b - g a) / (b - a) := by
    rw [← hslope]
    exact @hmin ⟨γ t_mvt, curveVelocityWithin I γ (Icc a b) t_mvt⟩
      ⟨hγK t_mvt ht_cc, hγ.norm_curveVelocityWithin ht_cc⟩
  have hmvt : c * (b - a) ≤ g b - g a := (le_div_iff₀ (sub_pos.mpr hab)).mp hc_slope
  have hg_bound : ∀ t ∈ Icc a b, |g t| ≤ B := fun t ht ↦ by
    have hgt : g t = inner ℝ (mgradient I ψ (γ t)) (curveVelocityWithin I γ (Icc a b) t) :=
      derivWithin_comp_geodesic hγ.isGeodesicCurveOn
        ((hψ (γ t)).mdifferentiableAt two_ne_zero) ht
    rw [hgt]
    calc |inner ℝ (mgradient I ψ (γ t)) (curveVelocityWithin I γ (Icc a b) t)|
        ≤ ‖mgradient I ψ (γ t)‖ * ‖curveVelocityWithin I γ (Icc a b) t‖ :=
          abs_real_inner_le_norm _ _
      _ = ‖mgradient I ψ (γ t)‖ := by rw [hγ.norm_curveVelocityWithin ht, mul_one]
      _ ≤ B := hmax (hγK t ht)
  have hga := abs_le.mp (hg_bound a (left_mem_Icc.mpr hab.le))
  have hgb := abs_le.mp (hg_bound b (right_mem_Icc.mpr hab.le))
  have hdiv : b - a ≤ 2 * B / c := by
    rw [le_div_iff₀ hc]
    linarith
  linarith

end NonTrappingSetProps
end NonTrappingSet

/-! ### Boundary Domains, Foliations, and Simple Riemannian Domains -/

/-- A **Riemannian boundary domain** packages `interiorSet : Set M` and `definingFun : M → ℝ`. -/
@[ext, grind]
structure RiemannianBoundaryDomain (M : Type*) where
  /-- The open interior subset of the domain inside `M`. -/
  interiorSet : Set M
  /-- The ambient boundary-defining scalar function. -/
  definingFun : M → ℝ

namespace RiemannianBoundaryDomain

section TopologicalSets
variable {M : Type*}

@[simp]
theorem mk_interiorSet (s : Set M) (ρ : M → ℝ) : (mk s ρ).interiorSet = s := rfl

@[simp]
theorem mk_definingFun (s : Set M) (ρ : M → ℝ) : (mk s ρ).definingFun = ρ := rfl

variable [TopologicalSpace M] (D : RiemannianBoundaryDomain M)

/-- The topological closure `M̄ = closure D.interiorSet` of the boundary domain. -/
@[expose] def closureSet : Set M := closure D.interiorSet

/-- Definitional formula for `closureSet`. -/
theorem closureSet_def : D.closureSet = closure D.interiorSet := rfl

@[simp, grind =]
theorem mem_closureSet_iff {D : RiemannianBoundaryDomain M} {x : M} :
    x ∈ D.closureSet ↔ x ∈ closure D.interiorSet := Iff.rfl

/-- The topological boundary `∂M = frontier D.interiorSet` of the boundary domain. -/
@[expose] def boundarySet : Set M := frontier D.interiorSet

/-- Definitional formula for `boundarySet`. -/
theorem boundarySet_def : D.boundarySet = frontier D.interiorSet := rfl

@[simp, grind =]
theorem mem_boundarySet_iff {D : RiemannianBoundaryDomain M} {x : M} :
    x ∈ D.boundarySet ↔ x ∈ frontier D.interiorSet := Iff.rfl

/-- Inclusion of `D.interiorSet` in `D.closureSet`. -/
theorem interiorSet_subset_closureSet : D.interiorSet ⊆ D.closureSet := subset_closure

/-- Inclusion of `D.boundarySet` in `D.closureSet`. -/
theorem boundarySet_subset_closureSet : D.boundarySet ⊆ D.closureSet := frontier_subset_closure

end TopologicalSets

section PhaseSpaceSets
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The **closed unit sphere bundle** `SM̄ = unitSphereBundleSet I D.closureSet`. -/
@[expose] def unitSphereSet (D : RiemannianBoundaryDomain M) : Set (TangentBundle I M) :=
  unitSphereBundleSet I D.closureSet

/-- Definitional formula for `unitSphereSet`. -/
theorem unitSphereSet_def (D : RiemannianBoundaryDomain M) :
    D.unitSphereSet I = {z | z.proj ∈ D.closureSet ∧ ‖z.snd‖ = 1} := rfl

@[grind =]
theorem mem_unitSphereSet_iff {D : RiemannianBoundaryDomain M} {z : TangentBundle I M} :
    z ∈ D.unitSphereSet I ↔ z.proj ∈ D.closureSet ∧ ‖z.snd‖ = 1 := Iff.rfl

/-- The **open unit sphere bundle** `SM = unitSphereBundleSet I D.interiorSet`. -/
@[expose] def openUnitSphereSet (D : RiemannianBoundaryDomain M) : Set (TangentBundle I M) :=
  unitSphereBundleSet I D.interiorSet

/-- Definitional formula for `openUnitSphereSet`. -/
theorem openUnitSphereSet_def (D : RiemannianBoundaryDomain M) :
    D.openUnitSphereSet I = {z | z.proj ∈ D.interiorSet ∧ ‖z.snd‖ = 1} := rfl

@[grind =]
theorem mem_openUnitSphereSet_iff {D : RiemannianBoundaryDomain M} {z : TangentBundle I M} :
    z ∈ D.openUnitSphereSet I ↔ z.proj ∈ D.interiorSet ∧ ‖z.snd‖ = 1 := Iff.rfl

/-- The **incoming boundary sphere bundle** `∂_- SM` (`mvfderiv I D.definingFun z.proj z.2 < 0`). -/
@[expose] def inwardBoundarySet (D : RiemannianBoundaryDomain M) : Set (TangentBundle I M) :=
  {z | z.proj ∈ D.boundarySet ∧ ‖z.snd‖ = 1 ∧ mvfderiv I D.definingFun z.proj z.snd < 0}

/-- Definitional formula for `inwardBoundarySet`. -/
theorem inwardBoundarySet_def (D : RiemannianBoundaryDomain M) :
    D.inwardBoundarySet I =
      {z | z.proj ∈ D.boundarySet ∧ ‖z.snd‖ = 1 ∧ mvfderiv I D.definingFun z.proj z.snd < 0} := rfl

@[grind =]
theorem mem_inwardBoundarySet_iff {D : RiemannianBoundaryDomain M} {z : TangentBundle I M} :
    z ∈ D.inwardBoundarySet I ↔
      z.proj ∈ D.boundarySet ∧ ‖z.snd‖ = 1 ∧ mvfderiv I D.definingFun z.proj z.snd < 0 := Iff.rfl

/-- The **outgoing boundary sphere bundle** `∂_+ SM` (`0 < mvfderiv I D.definingFun z.proj z.2`). -/
@[expose] def outwardBoundarySet (D : RiemannianBoundaryDomain M) : Set (TangentBundle I M) :=
  {z | z.proj ∈ D.boundarySet ∧ ‖z.snd‖ = 1 ∧ 0 < mvfderiv I D.definingFun z.proj z.snd}

/-- Definitional formula for `outwardBoundarySet`. -/
theorem outwardBoundarySet_def (D : RiemannianBoundaryDomain M) :
    D.outwardBoundarySet I =
      {z | z.proj ∈ D.boundarySet ∧ ‖z.snd‖ = 1 ∧ 0 < mvfderiv I D.definingFun z.proj z.snd} := rfl

@[grind =]
theorem mem_outwardBoundarySet_iff {D : RiemannianBoundaryDomain M} {z : TangentBundle I M} :
    z ∈ D.outwardBoundarySet I ↔
      z.proj ∈ D.boundarySet ∧ ‖z.snd‖ = 1 ∧ 0 < mvfderiv I D.definingFun z.proj z.snd := Iff.rfl

/-- The **glancing boundary sphere bundle** `∂_0 SM` (`mvfderiv I D.definingFun z.proj z.2 = 0`). -/
@[expose] def glancingBoundarySet (D : RiemannianBoundaryDomain M) : Set (TangentBundle I M) :=
  {z | z.proj ∈ D.boundarySet ∧ ‖z.snd‖ = 1 ∧ mvfderiv I D.definingFun z.proj z.snd = 0}

/-- Definitional formula for `glancingBoundarySet`. -/
theorem glancingBoundarySet_def (D : RiemannianBoundaryDomain M) :
    D.glancingBoundarySet I =
      {z | z.proj ∈ D.boundarySet ∧ ‖z.snd‖ = 1 ∧ mvfderiv I D.definingFun z.proj z.snd = 0} := rfl

@[grind =]
theorem mem_glancingBoundarySet_iff {D : RiemannianBoundaryDomain M} {z : TangentBundle I M} :
    z ∈ D.glancingBoundarySet I ↔
      z.proj ∈ D.boundarySet ∧ ‖z.snd‖ = 1 ∧ mvfderiv I D.definingFun z.proj z.snd = 0 := Iff.rfl

/-- `D.openUnitSphereSet I` lies inside `D.unitSphereSet I`. -/
theorem openUnitSphereSet_subset_unitSphereSet (D : RiemannianBoundaryDomain M) :
    D.openUnitSphereSet I ⊆ D.unitSphereSet I :=
  unitSphereBundleSet_mono I D.interiorSet_subset_closureSet

/-- `D.inwardBoundarySet I` lies inside `D.unitSphereSet I`. -/
theorem inwardBoundarySet_subset_unitSphereSet (D : RiemannianBoundaryDomain M) :
    D.inwardBoundarySet I ⊆ D.unitSphereSet I :=
  fun _ ⟨h1, h2, _⟩ ↦ ⟨D.boundarySet_subset_closureSet h1, h2⟩

/-- `D.outwardBoundarySet I` lies inside `D.unitSphereSet I`. -/
theorem outwardBoundarySet_subset_unitSphereSet (D : RiemannianBoundaryDomain M) :
    D.outwardBoundarySet I ⊆ D.unitSphereSet I :=
  fun _ ⟨h1, h2, _⟩ ↦ ⟨D.boundarySet_subset_closureSet h1, h2⟩

/-- `D.glancingBoundarySet I` lies inside `D.unitSphereSet I`. -/
theorem glancingBoundarySet_subset_unitSphereSet (D : RiemannianBoundaryDomain M) :
    D.glancingBoundarySet I ⊆ D.unitSphereSet I :=
  fun _ ⟨h1, h2, _⟩ ↦ ⟨D.boundarySet_subset_closureSet h1, h2⟩

/-- Incoming and outgoing boundary sphere sets are disjoint. -/
theorem disjoint_inwardBoundarySet_outwardBoundarySet (D : RiemannianBoundaryDomain M) :
    Disjoint (D.inwardBoundarySet I) (D.outwardBoundarySet I) :=
  disjoint_left.mpr fun _ ⟨_, _, hin⟩ ⟨_, _, hout⟩ ↦ (hin.trans hout).false

/-- Incoming and glancing boundary sphere sets are disjoint. -/
theorem disjoint_inwardBoundarySet_glancingBoundarySet (D : RiemannianBoundaryDomain M) :
    Disjoint (D.inwardBoundarySet I) (D.glancingBoundarySet I) :=
  disjoint_left.mpr fun _ ⟨_, _, hin⟩ ⟨_, _, hgl⟩ ↦ hin.ne hgl

/-- Outgoing and glancing boundary sphere sets are disjoint. -/
theorem disjoint_outwardBoundarySet_glancingBoundarySet (D : RiemannianBoundaryDomain M) :
    Disjoint (D.outwardBoundarySet I) (D.glancingBoundarySet I) :=
  disjoint_left.mpr fun _ ⟨_, _, hout⟩ ⟨_, _, hgl⟩ ↦ hout.ne' hgl

end PhaseSpaceSets
end RiemannianBoundaryDomain

section BoundaryDomainPredicates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- `D` is a **smooth Riemannian domain with strictly convex boundary** in dimension `≥ 2`. -/
@[expose] def IsStrictConvexBoundaryDomain (D : RiemannianBoundaryDomain M) : Prop :=
  2 ≤ Module.finrank ℝ E ∧ IsOpen D.interiorSet ∧ D.interiorSet.Nonempty ∧
    IsCompact D.closureSet ∧ IsConnected D.closureSet ∧ ContMDiff I 𝓘(ℝ, ℝ) ∞ D.definingFun ∧
    D.interiorSet = {x | D.definingFun x < 0} ∧ D.boundarySet = {x | D.definingFun x = 0} ∧
    (∀ x ∈ D.boundarySet, mvfderiv I D.definingFun x ≠ 0) ∧
    ∀ x ∈ D.boundarySet, ∀ w : TangentSpace I x,
      w ≠ 0 → mvfderiv I D.definingFun x w = 0 → 0 < hessian I D.definingFun x w w

/-- Definitional formula for `isStrictConvexBoundaryDomain`. -/
theorem isStrictConvexBoundaryDomain_def (D : RiemannianBoundaryDomain M) :
    IsStrictConvexBoundaryDomain I D = (2 ≤ Module.finrank ℝ E ∧ IsOpen D.interiorSet ∧
      D.interiorSet.Nonempty ∧ IsCompact D.closureSet ∧ IsConnected D.closureSet ∧
      ContMDiff I 𝓘(ℝ, ℝ) ∞ D.definingFun ∧ D.interiorSet = {x | D.definingFun x < 0} ∧
      D.boundarySet = {x | D.definingFun x = 0} ∧
      (∀ x ∈ D.boundarySet, mvfderiv I D.definingFun x ≠ 0) ∧
      ∀ x ∈ D.boundarySet, ∀ w : TangentSpace I x,
        w ≠ 0 → mvfderiv I D.definingFun x w = 0 → 0 < hessian I D.definingFun x w w) := rfl

@[grind =]
theorem isStrictConvexBoundaryDomain_iff {D : RiemannianBoundaryDomain M} :
    IsStrictConvexBoundaryDomain I D ↔ 2 ≤ Module.finrank ℝ E ∧ IsOpen D.interiorSet ∧
      D.interiorSet.Nonempty ∧ IsCompact D.closureSet ∧ IsConnected D.closureSet ∧
      ContMDiff I 𝓘(ℝ, ℝ) ∞ D.definingFun ∧ D.interiorSet = {x | D.definingFun x < 0} ∧
      D.boundarySet = {x | D.definingFun x = 0} ∧
      (∀ x ∈ D.boundarySet, mvfderiv I D.definingFun x ≠ 0) ∧
      ∀ x ∈ D.boundarySet, ∀ w : TangentSpace I x,
        w ≠ 0 → mvfderiv I D.definingFun x w = 0 → 0 < hessian I D.definingFun x w w := Iff.rfl

/-- `D` is **non-trapping** if `D.closureSet` is a non-trapping subset (`IsNonTrappingSet`). -/
@[expose] def IsNonTrappingDomain (D : RiemannianBoundaryDomain M) : Prop :=
  IsNonTrappingSet I D.closureSet

/-- Definitional formula for `isNonTrappingDomain`. -/
theorem isNonTrappingDomain_def (D : RiemannianBoundaryDomain M) :
    IsNonTrappingDomain I D = IsNonTrappingSet I D.closureSet := rfl

@[grind =]
theorem isNonTrappingDomain_iff {D : RiemannianBoundaryDomain M} :
    IsNonTrappingDomain I D ↔
      ∃ L > (0 : ℝ), ∀ (γ : ℝ → M) (a b : ℝ), a < b → IsUnitSpeedGeodesicOn I γ (Icc a b) →
        (∀ t ∈ Icc a b, γ t ∈ D.closureSet) → b - a ≤ L := Iff.rfl

/-- `ψ : M → ℝ` is a **smooth strictly convex foliation function** on `K : Set M` when `ψ` is
`C^∞` and its covariant Hessian is strictly positive definite at every point of `K`. -/
@[expose] def IsStrictConvexFoliationOn (K : Set M) (ψ : M → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ ∧ ∀ x ∈ K, ∀ v : TangentSpace I x, v ≠ 0 → 0 < hessian I ψ x v v

/-- Definitional formula for
`PaperLib.Geometry.Integral.GeodesicXRayTransform.IsStrictConvexFoliationOn`. -/
theorem isStrictConvexFoliationOn_def (K : Set M) (ψ : M → ℝ) :
    IsStrictConvexFoliationOn I K ψ =
      (ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ ∧
        ∀ x ∈ K, ∀ v : TangentSpace I x, v ≠ 0 → 0 < hessian I ψ x v v) := rfl

@[grind =]
theorem isStrictConvexFoliationOn_iff {K : Set M} {ψ : M → ℝ} :
    IsStrictConvexFoliationOn I K ψ ↔
      ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ ∧
        ∀ x ∈ K, ∀ v : TangentSpace I x, v ≠ 0 → 0 < hessian I ψ x v v := Iff.rfl

/-- `D` **admits a global strictly convex foliation** when `D.closureSet` is compact and admits a
smooth function `ψ : M → ℝ` with strictly positive definite covariant Hessian on `D.closureSet`. -/
@[expose] def AdmitsStrictConvexFoliation (D : RiemannianBoundaryDomain M) : Prop :=
  IsCompact D.closureSet ∧ ∃ ψ : M → ℝ, IsStrictConvexFoliationOn I D.closureSet ψ

/-- Definitional formula for
`PaperLib.Geometry.Integral.GeodesicXRayTransform.AdmitsStrictConvexFoliation`. -/
theorem admitsStrictConvexFoliation_def (D : RiemannianBoundaryDomain M) :
    AdmitsStrictConvexFoliation I D =
      (IsCompact D.closureSet ∧ ∃ ψ : M → ℝ, IsStrictConvexFoliationOn I D.closureSet ψ) := rfl

@[grind =]
theorem admitsStrictConvexFoliation_iff {D : RiemannianBoundaryDomain M} :
    AdmitsStrictConvexFoliation I D ↔
      IsCompact D.closureSet ∧ ∃ ψ : M → ℝ, IsStrictConvexFoliationOn I D.closureSet ψ := Iff.rfl

section BoundaryDomainTheorems
variable {I} {D : RiemannianBoundaryDomain M}

/-- Dimension lower bound `2 ≤ finrank ℝ E` for a strictly convex boundary domain. -/
theorem IsStrictConvexBoundaryDomain.two_le_finrank
    (h : IsStrictConvexBoundaryDomain I D) : 2 ≤ Module.finrank ℝ E := h.1

/-- Openness of `D.interiorSet` for a strictly convex boundary domain. -/
theorem IsStrictConvexBoundaryDomain.isOpen_interiorSet
    (h : IsStrictConvexBoundaryDomain I D) : IsOpen D.interiorSet := h.2.1

/-- Nonemptiness of `D.interiorSet` for a strictly convex boundary domain. -/
theorem IsStrictConvexBoundaryDomain.interiorSet_nonempty
    (h : IsStrictConvexBoundaryDomain I D) : D.interiorSet.Nonempty := h.2.2.1

/-- Compactness of `D.closureSet` for a strictly convex boundary domain. -/
theorem IsStrictConvexBoundaryDomain.isCompact_closureSet
    (h : IsStrictConvexBoundaryDomain I D) : IsCompact D.closureSet := h.2.2.2.1

/-- Connectedness of `D.closureSet` for a strictly convex boundary domain. -/
theorem IsStrictConvexBoundaryDomain.isConnected_closureSet
    (h : IsStrictConvexBoundaryDomain I D) : IsConnected D.closureSet := h.2.2.2.2.1

/-- Smoothness (`C^∞`) of `D.definingFun` for a strictly convex boundary domain. -/
theorem IsStrictConvexBoundaryDomain.contMDiff_definingFun
    (h : IsStrictConvexBoundaryDomain I D) : ContMDiff I 𝓘(ℝ, ℝ) ∞ D.definingFun := h.2.2.2.2.2.1

/-- Strict sublevel presentation `D.interiorSet = {x | D.definingFun x < 0}`. -/
theorem IsStrictConvexBoundaryDomain.interiorSet_eq_lt_zero
    (h : IsStrictConvexBoundaryDomain I D) : D.interiorSet = {x | D.definingFun x < 0} :=
  h.2.2.2.2.2.2.1

/-- Zero-set presentation `D.boundarySet = {x | D.definingFun x = 0}`. -/
theorem IsStrictConvexBoundaryDomain.boundarySet_eq_zero
    (h : IsStrictConvexBoundaryDomain I D) : D.boundarySet = {x | D.definingFun x = 0} :=
  h.2.2.2.2.2.2.2.1

/-- Nonvanishing differential `mvfderiv I D.definingFun x ≠ 0` along `D.boundarySet`. -/
theorem IsStrictConvexBoundaryDomain.mvfderiv_definingFun_ne_zero
    (h : IsStrictConvexBoundaryDomain I D) {x : M} (hx : x ∈ D.boundarySet) :
    mvfderiv I D.definingFun x ≠ 0 := h.2.2.2.2.2.2.2.2.1 x hx

/-- Strict tangential Hessian positivity of `D.definingFun` along `D.boundarySet`. -/
theorem IsStrictConvexBoundaryDomain.hessian_definingFun_pos
    (h : IsStrictConvexBoundaryDomain I D) {x : M} (hx : x ∈ D.boundarySet)
    {w : TangentSpace I x} (hw : w ≠ 0) (htan : mvfderiv I D.definingFun x w = 0) :
    0 < hessian I D.definingFun x w w := h.2.2.2.2.2.2.2.2.2 x hx w hw htan

/-- On a strictly convex boundary domain, `D.closureSet = {x | D.definingFun x ≤ 0}`. -/
theorem IsStrictConvexBoundaryDomain.closureSet_eq_le_zero
    (h : IsStrictConvexBoundaryDomain I D) :
    D.closureSet = {x | D.definingFun x ≤ 0} := by
  have hunion : D.closureSet = D.interiorSet ∪ D.boundarySet := by
    rw [RiemannianBoundaryDomain.closureSet_def, RiemannianBoundaryDomain.boundarySet_def,
      frontier, h.isOpen_interiorSet.interior_eq, Set.union_sdiff_cancel subset_closure]
  rw [hunion, h.interiorSet_eq_lt_zero, h.boundarySet_eq_zero]
  ext x
  simp only [mem_union, mem_ofPred_eq, le_iff_lt_or_eq]

/-- Nonemptiness of `D.closureSet` for a strictly convex boundary domain. -/
theorem IsStrictConvexBoundaryDomain.closureSet_nonempty
    (h : IsStrictConvexBoundaryDomain I D) : D.closureSet.Nonempty :=
  h.interiorSet_nonempty.mono D.interiorSet_subset_closureSet

end BoundaryDomainTheorems

section FoliationTheorems
variable {I} {D : RiemannianBoundaryDomain M}

/-- Smoothness (`C^∞`) of `ψ` from `IsStrictConvexFoliationOn`. -/
theorem IsStrictConvexFoliationOn.contMDiff {K : Set M} {ψ : M → ℝ}
    (h : IsStrictConvexFoliationOn I K ψ) : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ := h.1

/-- Strict Hessian positivity of `ψ` on `K` from `IsStrictConvexFoliationOn`. -/
theorem IsStrictConvexFoliationOn.hessian_pos {K : Set M} {ψ : M → ℝ}
    (h : IsStrictConvexFoliationOn I K ψ) {x : M} (hx : x ∈ K) {v : TangentSpace I x}
    (hv : v ≠ 0) : 0 < hessian I ψ x v v := h.2 x hx v hv

/-- Monotonicity of `IsStrictConvexFoliationOn` under subset inclusion `K₁ ⊆ K₂`. -/
theorem IsStrictConvexFoliationOn.mono {K₁ K₂ : Set M} {ψ : M → ℝ}
    (h : IsStrictConvexFoliationOn I K₂ ψ) (hsub : K₁ ⊆ K₂) :
    IsStrictConvexFoliationOn I K₁ ψ :=
  ⟨h.1, fun x hx ↦ h.2 x (hsub hx)⟩

/-- Compactness of `D.closureSet` from `AdmitsStrictConvexFoliation`. -/
theorem AdmitsStrictConvexFoliation.isCompact_closureSet
    (h : AdmitsStrictConvexFoliation I D) : IsCompact D.closureSet := h.1

section
variable (I)

/-- **Compactness of the closed unit sphere bundle of a boundary domain.** -/
theorem isCompact_unitSphereSet (hK : IsCompact D.closureSet) :
    IsCompact (D.unitSphereSet I) :=
  isCompact_unitSphereBundleSet I hK

end

/-- **Global strictly convex foliations imply non-trapping.** -/
theorem AdmitsStrictConvexFoliation.isNonTrappingDomain
    (h : AdmitsStrictConvexFoliation I D) : IsNonTrappingDomain I D := by
  obtain ⟨hK, ψ, hψ, hpos⟩ := h
  exact isNonTrappingSet_of_hessian_pos hK (hψ.of_le (by simp)) hpos

end FoliationTheorems
end BoundaryDomainPredicates

section SimpleDomain
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- `D` is a **simple Riemannian domain**: strictly convex boundary, non-trapping, simply connected
closure, and conjugate-free closure. -/
@[expose] def IsSimpleRiemannianDomain (D : RiemannianBoundaryDomain M) : Prop :=
  IsStrictConvexBoundaryDomain I D ∧ IsNonTrappingDomain I D ∧
    SimplyConnectedSpace ↥D.closureSet ∧ IsConjugateFreeOn I D.closureSet

/-- Definitional formula for `isSimpleRiemannianDomain`. -/
theorem isSimpleRiemannianDomain_def (D : RiemannianBoundaryDomain M) :
    IsSimpleRiemannianDomain I D = (IsStrictConvexBoundaryDomain I D ∧ IsNonTrappingDomain I D ∧
      SimplyConnectedSpace ↥D.closureSet ∧ IsConjugateFreeOn I D.closureSet) := rfl

@[grind =]
theorem isSimpleRiemannianDomain_iff {D : RiemannianBoundaryDomain M} :
    IsSimpleRiemannianDomain I D ↔ IsStrictConvexBoundaryDomain I D ∧ IsNonTrappingDomain I D ∧
      SimplyConnectedSpace ↥D.closureSet ∧ IsConjugateFreeOn I D.closureSet := Iff.rfl

section SimpleProjections
variable {I} {D : RiemannianBoundaryDomain M}

/-- Underlying strictly convex boundary domain property of a simple Riemannian domain. -/
theorem IsSimpleRiemannianDomain.isStrictConvexBoundaryDomain
    (h : IsSimpleRiemannianDomain I D) : IsStrictConvexBoundaryDomain I D := h.1

/-- Non-trapping property of a simple Riemannian domain. -/
theorem IsSimpleRiemannianDomain.isNonTrappingDomain
    (h : IsSimpleRiemannianDomain I D) : IsNonTrappingDomain I D := h.2.1

/-- Simple connectedness of `D.closureSet` for a simple Riemannian domain. -/
theorem IsSimpleRiemannianDomain.simplyConnectedSpace_closureSet
    (h : IsSimpleRiemannianDomain I D) : SimplyConnectedSpace ↥D.closureSet := h.2.2.1

/-- Absence of conjugate points on `D.closureSet` for a simple Riemannian domain. -/
theorem IsSimpleRiemannianDomain.isConjugateFreeOn_closureSet
    (h : IsSimpleRiemannianDomain I D) : IsConjugateFreeOn I D.closureSet := h.2.2.2

end SimpleProjections
end SimpleDomain

/-! ### Non-Vacuity and Non-Tautology Witnesses on the Euclidean Plane -/

section Witnesses

private lemma isUnitSpeedGeodesicOn_smul_single_euclidean2 {b : ℝ} (hb : 0 < b) :
    let V := EuclideanSpace ℝ (Fin 2)
    let e₀ : V := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    IsUnitSpeedGeodesicOn 𝓘(ℝ, V) (fun t ↦ t • e₀) (Icc 0 b) := by
  intro V e₀
  have hall : IsGeodesicCurveOn 𝓘(ℝ, V) (fun t : ℝ ↦ t • e₀) univ :=
    (isGeodesicCurveOnFrom_add_smul (0 : V) e₀).isGeodesicCurveOn.congr
      fun r _ ↦ (zero_add (r • e₀)).symm
  refine ⟨hall.mono (uniqueDiffOn_Icc hb) (subset_univ _), fun t ht ↦ ?_⟩
  rw [curveVelocityWithin_subset (subset_univ _) (uniqueDiffOn_Icc hb t ht)
      (hall.mdifferentiableOn t trivial), curveVelocityWithin_univ]
  have hderiv : HasDerivAt (fun r : ℝ ↦ r • e₀) e₀ t := by
    simpa using (hasDerivAt_id t).smul_const e₀
  rw [norm_tangentSpace_vectorSpace]
  have hcv : NormedSpace.fromTangentSpace (t • e₀)
      (curveVelocity 𝓘(ℝ, V) (fun r ↦ r • e₀) t) = e₀ := by
    change curveVelocity 𝓘(ℝ, V) (fun r ↦ r • e₀) t = e₀
    rw [curveVelocity_apply, mfderiv_eq_fderiv]
    exact hderiv.deriv
  rw [hcv]
  dsimp only [V, e₀]
  simp

/-- Positive and negative unit-speed geodesic witnesses and closed-disk conjugate-freeness on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_unitSpeedGeodesic_and_not_unitSpeedGeodesic_euclidean2 :
    let V := EuclideanSpace ℝ (Fin 2)
    (∃ γ : ℝ → V, IsUnitSpeedGeodesicOn 𝓘(ℝ, V) γ (Icc 0 1)) ∧
      (∃ γ : ℝ → V, ¬ IsUnitSpeedGeodesicOn 𝓘(ℝ, V) γ (Icc 0 1)) ∧
      IsConjugateFreeOn 𝓘(ℝ, V) (Metric.closedBall (0 : V) 1) := by
  intro V
  refine ⟨⟨_, isUnitSpeedGeodesicOn_smul_single_euclidean2 zero_lt_one⟩, ⟨fun _ ↦ 0, ?_⟩, ?_⟩
  · intro h
    have h0 := h.norm_curveVelocityWithin (left_mem_Icc.mpr zero_le_one)
    have hmd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (fun _ : ℝ ↦ (0 : V)) univ 0 :=
      ((contMDiff_const (n := (1 : ℕ∞ω)).mdifferentiable one_ne_zero) 0).mdifferentiableWithinAt
    have hzero : curveVelocityWithin 𝓘(ℝ, V) (fun _ : ℝ ↦ (0 : V)) (Icc 0 1) 0 = 0 := by
      rw [curveVelocityWithin_subset (subset_univ _)
        (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one)) hmd,
        curveVelocityWithin_univ, curveVelocity_const]
    rw [hzero, norm_zero] at h0
    norm_num at h0
  · apply isConjugateFreeOn_of_sectionalCurvature_nonpos
    intro x _ u v _
    simp

/-- Positive and negative `IsNonTrappingSet` witnesses on `EuclideanSpace ℝ (Fin 2)`: the closed
unit disk is non-trapping, whereas the full plane `univ` traps arbitrarily long straight-line
geodesic segments. -/
theorem exists_isNonTrappingSet_and_not_isNonTrappingSet_euclidean2 :
    let V := EuclideanSpace ℝ (Fin 2)
    IsNonTrappingSet 𝓘(ℝ, V) (Metric.closedBall (0 : V) 1) ∧
      ¬ IsNonTrappingSet 𝓘(ℝ, V) (univ : Set V) := by
  intro V
  refine ⟨?_, ?_⟩
  · refine isNonTrappingSet_of_hessian_pos (isCompact_closedBall (0 : V) 1)
      (contDiff_norm_sq ℝ (E := V) (n := 2)).contMDiff fun x _ v hv ↦ ?_
    have hfd : ∀ y : V, HasFDerivAt (fun z : V ↦ ‖z‖ ^ 2)
        ((InnerProductSpace.toDual ℝ V) ((2 : ℝ) • y)) y := by
      intro y
      refine (hasStrictFDerivAt_norm_sq y).hasFDerivAt.congr_fderiv ?_
      ext w
      simp
    have hgrad_eq : gradient (fun y : V ↦ ‖y‖ ^ 2) = fun y : V ↦ (2 : ℝ) • y := by
      ext y i
      rw [(hasGradientAt_iff_hasFDerivAt.mpr (hfd y)).gradient]
    have hgrad : DifferentiableAt ℝ (gradient (fun y : V ↦ ‖y‖ ^ 2)) x := by
      rw [hgrad_eq]
      exact differentiableAt_id.const_smul (2 : ℝ)
    rw [hessian_eq_iteratedFDeriv_model_space hgrad, iteratedFDeriv_two_apply]
    have hfd_eq : fderiv ℝ (fun z : V ↦ ‖z‖ ^ 2) =
        ((InnerProductSpace.toDual ℝ V).toContinuousLinearMap) ∘ (fun y : V ↦ (2 : ℝ) • y) := by
      ext y w
      exact DFunLike.congr_fun (hfd y).fderiv w
    have hfd2 : fderiv ℝ (fderiv ℝ (fun z : V ↦ ‖z‖ ^ 2)) x =
        ((InnerProductSpace.toDual ℝ V).toContinuousLinearMap).comp
          ((2 : ℝ) • ContinuousLinearMap.id ℝ V) := by
      rw [hfd_eq]
      exact (((InnerProductSpace.toDual ℝ V).toContinuousLinearMap.hasFDerivAt).comp x
        ((hasFDerivAt_id x).const_smul (2 : ℝ))).fderiv
    have heval : fderiv ℝ (fderiv ℝ (fun z : V ↦ ‖z‖ ^ 2)) x
        (NormedSpace.fromTangentSpace x v) (NormedSpace.fromTangentSpace x v) =
        2 * ⟪NormedSpace.fromTangentSpace x v, NormedSpace.fromTangentSpace x v⟫_ℝ := by
      rw [hfd2]
      change (InnerProductSpace.toDual ℝ V ((2 : ℝ) • NormedSpace.fromTangentSpace x v))
        (NormedSpace.fromTangentSpace x v) = _
      rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, heval]
    have hv' : NormedSpace.fromTangentSpace x v ≠ 0 :=
      (NormedSpace.fromTangentSpace x).map_ne_zero_iff.mpr hv
    exact mul_pos zero_lt_two (real_inner_self_pos.mpr hv')
  · rintro ⟨L, hL, hbound⟩
    have hpos : (0 : ℝ) < L + 1 := by linarith
    have hle := hbound _ 0 (L + 1) hpos (isUnitSpeedGeodesicOn_smul_single_euclidean2 hpos)
      fun _ _ ↦ trivial
    linarith

end Witnesses

end PaperLib.Geometry.Integral.GeodesicXRayTransform

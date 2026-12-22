module

public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.ExactBarriers
public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.ParameterRescaling
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import TauCeti.Geometry.Manifold.Riemannian.Section
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.Convex.MongeAmpere.Linearization
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting

/-!
# Radial-Potential Construction of Hyperbolic Affine Spheres

Given a smooth strictly convex negative potential `u` on an open subset `Ω ⊆ ℝⁿ` solving the
Cheng–Yau Monge–Ampère equation `(-u(x)) ^ (n + 2) * det (D² u(x)) = 1` with `u = 0` on
`frontier Ω`, this file constructs:

1. The Blaschke Riemannian metric `g_x(X, Y) = (-u x)⁻¹ ⟪D²u(x) X, Y⟫` on `Ω` via
   `Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection` and `TauCeti.WithMetric`.
2. The radial graph immersion `f(x) = (-u x)⁻¹ • (x, 1)` and conormal map
   `ν(x)(w, c) = (⟪x, ∇u(x)⟫ - u(x)) c - ⟪∇u(x), w⟫`, together with explicit torsion-free smooth
   primal and dual Blaschke connections satisfying the Gauss equations and trace-zero apolarity.

Blaschke normalization, cone asymptoticity, `ULift` transport, and the master existence reduction
live in `RadialAsymptotics.lean`.

## Main declarations

- `TauCeti.IsChengYauPotential`, `TauCeti.cyOpenVec`, `TauCeti.blaschkeBilinear`,
  `TauCeti.blaschkeMetric`, `TauCeti.radialImm`, `TauCeti.radialConormal`.
- `TauCeti.fderiv_radialImm_apply`, `TauCeti.fderiv_radialConormal_apply`.
- `TauCeti.isHyperbolicAffineSphere_radialPotential`.
-/

@[expose] public section

open Bundle Filter Function Manifold Metric Module Set TopologicalSpace Topology InnerProductSpace
open scoped Bundle ContDiff Gradient Manifold Matrix RealInnerProductSpace Submodule

namespace TauCeti

universe u

section PotentialPredicate

variable {n : ℕ}

/-- A classical Cheng–Yau Monge–Ampère potential on a domain `Ω ⊆ ℝⁿ`: continuous on `closure Ω`,
`C^∞` on `Ω`, strictly negative on `Ω`, vanishing on `frontier Ω`, with positive-definite Hessian
solving `(-u(x)) ^ (n + 2) * det (D² u(x)) = 1` on `Ω`. -/
structure IsChengYauPotential (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  /-- Continuity up to the closure of `Ω`. -/
  continuousOn : ContinuousOn u (closure Ω)
  /-- Interior `C^∞` regularity. -/
  contDiffOn : ContDiffOn ℝ ∞ u Ω
  /-- Strict negativity in the interior. -/
  neg_on : ∀ x ∈ Ω, u x < 0
  /-- Zero Dirichlet boundary condition on `frontier Ω`. -/
  zero_on_frontier : ∀ x ∈ frontier Ω, u x = 0
  /-- Strict convexity via positive-definite Hessian on `Ω`. -/
  posDef_hessian : ∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 →
    0 < ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ
  /-- The Cheng–Yau Monge–Ampère equation `(-u) ^ (n + 2) * det (D²u) = 1`. -/
  pde : ∀ x ∈ Ω, (-u x) ^ (n + 2) * (fderiv ℝ (∇ u) x).det = 1

lemma IsChengYauPotential.nonpos_on_closure {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsChengYauPotential Ω u) (hΩ : IsOpen Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Ω) : u x ≤ 0 := by
  by_cases hxΩ : x ∈ Ω
  · exact (hu.neg_on x hxΩ).le
  · have hfr : x ∈ frontier Ω := ⟨hx, by rwa [hΩ.interior_eq]⟩
    exact (hu.zero_on_frontier x hfr).le

lemma IsChengYauPotential.isSymmetric_hessian {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsChengYauPotential Ω u) (hΩ : IsOpen Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    (fderiv ℝ (∇ u) x).toLinearMap.IsSymmetric :=
  isSymmetric_fderiv_gradient_of_contDiffOn hΩ (hu.contDiffOn.of_le (by simp)) hx

lemma IsChengYauPotential.det_hessian_pos {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsChengYauPotential Ω u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    0 < (fderiv ℝ (∇ u) x).det := by
  have hneg : 0 < -u x := neg_pos.mpr (hu.neg_on x hx)
  have hpow : 0 < (-u x) ^ (n + 2) := pow_pos hneg (n + 2)
  have hpde := hu.pde x hx
  nlinarith

lemma IsChengYauPotential.isUnit_hessian {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsChengYauPotential Ω u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    IsUnit (fderiv ℝ (∇ u) x) := by
  have hinj : Injective (fderiv ℝ (∇ u) x).toLinearMap := fun v w hvw ↦ by
    by_contra hne
    have hsub : v - w ≠ 0 := sub_ne_zero.mpr hne
    have hpos := hu.posDef_hessian x hx (v - w) hsub
    have h0 : fderiv ℝ (∇ u) x (v - w) = 0 := by
      rw [map_sub]; exact sub_eq_zero.mpr hvw
    rw [h0, inner_zero_left] at hpos
    exact lt_irrefl 0 hpos
  have hbij : Bijective (fderiv ℝ (∇ u) x).toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.ofBijective (fderiv ℝ (∇ u) x).toLinearMap hbij).toContinuousLinearEquiv
  refine ⟨⟨e.toContinuousLinearMap, e.symm.toContinuousLinearMap,
    ContinuousLinearMap.ext fun v ↦ e.apply_symm_apply v,
    ContinuousLinearMap.ext fun v ↦ e.symm_apply_apply v⟩,
    ContinuousLinearMap.ext fun _ ↦ rfl⟩

lemma IsChengYauPotential.contDiffOn_gradient {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsChengYauPotential Ω u) (hΩ : IsOpen Ω) :
    ContDiffOn ℝ ∞ (∇ u) Ω := by
  have hgrad_eq : ∇ u = fun y ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      (fderiv ℝ u y) := rfl
  rw [hgrad_eq]
  exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp_contDiffOn
    (hu.contDiffOn.fderiv_of_isOpen hΩ (by simp)))

lemma IsChengYauPotential.contDiffOn_hessian {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsChengYauPotential Ω u) (hΩ : IsOpen Ω) :
    ContDiffOn ℝ ∞ (fderiv ℝ (∇ u)) Ω :=
  (hu.contDiffOn_gradient hΩ).fderiv_of_isOpen hΩ (by simp)

lemma IsChengYauPotential.contDiffOn_hessianInv {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsChengYauPotential Ω u) (hΩ : IsOpen Ω) :
    ContDiffOn ℝ ∞ (fun x ↦ Ring.inverse (fderiv ℝ (∇ u) x)) Ω := fun _ hx ↦
  (((hu.contDiffOn_hessian hΩ).contDiffAt (hΩ.mem_nhds hx)).inverse
    (hu.isUnit_hessian hx)).contDiffWithinAt

end PotentialPredicate

/-! ### Open-submanifold framing, Blaschke metric, and flat Euclidean connection -/

section OpenSubmanifoldMetric

variable {n : ℕ}

/-- Canonical identification of the tangent space of an open subset `Ω ⊆ ℝⁿ` with `ℝⁿ`. -/
noncomputable def cyOpenVec {Ω : Opens (EuclideanSpace ℝ (Fin n))} (p : Ω) :
    TangentSpace (𝓡 n) p ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) p).trans
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.val)

lemma openToVec_symm_apply_apply {Ω : Opens (EuclideanSpace ℝ (Fin n))} (p : Ω)
    (v : EuclideanSpace ℝ (Fin n)) :
    cyOpenVec p ((cyOpenVec p).symm v) = v :=
  (cyOpenVec p).apply_symm_apply v

lemma cyMvfderiv_comp_open {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (g : EuclideanSpace ℝ (Fin n) → W) (p : Ω) (X : TangentSpace (𝓡 n) p) :
    mvfderiv (𝓡 n) (g ∘ Subtype.val) p X = fderiv ℝ g p.val (cyOpenVec p X) := by
  calc mvfderiv (𝓡 n) (g ∘ Subtype.val) p X
      = NormedSpace.fromTangentSpace (𝕜 := ℝ) (g p.val)
          (mfderiv (𝓡 n) 𝓘(ℝ, W) (g ∘ Subtype.val) p X) := rfl
    _ = NormedSpace.fromTangentSpace (𝕜 := ℝ) (g p.val)
          (mfderiv (𝓡 n) 𝓘(ℝ, W) g p.val
            (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) p X)) := by
        rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply (I := 𝓘(ℝ, W)) (J := 𝓡 n) X,
          TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
    _ = mvfderiv (𝓡 n) g p.val (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) p X) := rfl
    _ = fderiv ℝ g p.val (cyOpenVec p X) := by rw [mvfderiv_eq_fderiv]; rfl

lemma mvfderiv_open_val {Ω : Opens (EuclideanSpace ℝ (Fin n))} (q : Ω)
    (v : TangentSpace (𝓡 n) q) :
    mvfderiv (𝓡 n) (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) q v = cyOpenVec q v := by
  change NormedSpace.fromTangentSpace (𝕜 := ℝ) q.val
    (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) q v) = _
  rw [TauCeti.Manifold.mfderiv_subtype_val]
  rfl

lemma contMDiff_comp_subtype_val_of_contDiffOn {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : EuclideanSpace ℝ (Fin n) → W} (hg : ContDiffOn ℝ ∞ g Ω.carrier) :
    ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ (g ∘ (Subtype.val : Ω → EuclideanSpace ℝ (Fin n))) := fun x ↦ by
  have hca : ContDiffAt ℝ ∞ g x.val := hg.contDiffAt (Ω.isOpen.mem_nhds x.property)
  exact hca.contMDiffAt.comp x contMDiff_subtypeVal.contMDiffAt

private lemma eventually_openToVec_symmL_trivializationAt {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (x : Ω) :
    ∀ᶠ y in 𝓝 x, ∀ z : EuclideanSpace ℝ (Fin n),
      cyOpenVec y
          ((trivializationAt (EuclideanSpace ℝ (Fin n))
            (TangentSpace (𝓡 n) : Ω → Type _) x).symmL ℝ y z) = z := by
  filter_upwards [TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
      (I := 𝓡 n) x] with y hy z
  change NormedSpace.fromTangentSpace (𝕜 := ℝ) y.val
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) y
      ((trivializationAt (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : Ω → Type _) x).symmL ℝ y z)) = z
  rw [hy z]
  rw [TangentBundle.symmL_trivializationAt_eq_core (by simp)]
  exact tangentCoordChange_self (I := 𝓡 n) (x := y.val) (by simp)

private lemma eventually_trivializationAt_continuousLinearMapAt_eq_openToVec
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (x : Ω) :
    ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace (𝓡 n) y,
      (trivializationAt (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : Ω → Type _) x).continuousLinearMapAt ℝ y v = cyOpenVec y v := by
  filter_upwards [
    (trivializationAt (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : Ω → Type _) x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt _ _ x),
    eventually_openToVec_symmL_trivializationAt x] with y hy hsymm v
  let t := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : Ω → Type _) x
  have h1 : t.symmL ℝ y (t.continuousLinearMapAt ℝ y v) = v :=
    t.symmL_continuousLinearMapAt hy v
  rw [← hsymm (t.continuousLinearMapAt ℝ y v), h1]

/-- Transporting a `C^∞` field of bilinear forms `B : E → E →L[ℝ] E →L[ℝ] ℝ` on `Ω` to a
`C^∞` bilinear section on `T Ω`. -/
noncomputable def openBilinearSection {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hB : ContDiffOn ℝ ∞ B Ω.carrier) :
    TauCeti.Manifold.BilinearSection (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (fun x : Ω ↦ TangentSpace (𝓡 n) x) ℝ ∞ where
  toFun x :=
    let e := cyOpenVec x
    e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (B x.val)
  contMDiff_toFun := fun x ↦ by
    rw [contMDiffAt_section_iff]
    have hBx : ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ∞ (B ∘ Subtype.val) x :=
      (contMDiff_comp_subtype_val_of_contDiffOn hB) x
    refine hBx.congr_of_eventuallyEq ?_
    filter_upwards [
      (trivializationAt (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : Ω → Type _) x).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt _ _ x),
      eventually_openToVec_symmL_trivializationAt x] with y hy hsymm
    ext v w
    simp only [hom_trivializationAt_apply]
    rw [inCoordinates_apply_eq₂ hy hy (by simp)]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.refl_apply,
      ContinuousLinearEquiv.symm_symm, ← Trivialization.symmL_apply (R := ℝ) _ hy, hsymm]
    rfl

/-- The Blaschke bilinear form `x ↦ (-u x)⁻¹ ⟪D²u(x) ·, ·⟫` on `ℝⁿ`. -/
noncomputable def blaschkeBilinear (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (-u x)⁻¹ • ((innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ]
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp (fderiv ℝ (∇ u) x))

@[simp]
lemma blaschkeBilinear_apply (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v w : EuclideanSpace ℝ (Fin n)) :
    blaschkeBilinear u x v w = (-u x)⁻¹ * ⟪fderiv ℝ (∇ u) x v, w⟫_ℝ := rfl

lemma contDiffOn_blaschkeBilinear {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsChengYauPotential Ω.carrier u) :
    ContDiffOn ℝ ∞ (blaschkeBilinear u) Ω.carrier := by
  have h1 : ContDiffOn ℝ ∞ (fun x ↦ (-u x)⁻¹) Ω.carrier :=
    (hu.contDiffOn.neg).inv fun x hx ↦ (neg_pos.mpr (hu.neg_on x hx)).ne'
  have h2 : ContDiffOn ℝ ∞ (fun x ↦ ((innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp (fderiv ℝ (∇ u) x))) Ω.carrier :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (innerSL ℝ)).contDiff.comp_contDiffOn
      (hu.contDiffOn_hessian Ω.isOpen)
  exact h1.smul h2

/-- The smooth Blaschke Riemannian metric `g_x(X, Y) = (-u x)⁻¹ ⟪D²u(x) X, Y⟫` on `Ω`. -/
noncomputable def blaschkeMetric (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : IsChengYauPotential Ω.carrier u) :
    Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : Ω ↦ TangentSpace (𝓡 n) x) :=
  Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection
    (openBilinearSection (blaschkeBilinear u) (contDiffOn_blaschkeBilinear hu))
    ((TauCeti.Manifold.mem_positiveDefiniteBilinearSections _).2 ⟨by
      rw [TauCeti.Manifold.mem_symmetricBilinearSections]
      intro x v w
      change (-u x.val)⁻¹ * ⟪fderiv ℝ (∇ u) x.val (cyOpenVec x v), cyOpenVec x w⟫_ℝ =
        (-u x.val)⁻¹ * ⟪fderiv ℝ (∇ u) x.val (cyOpenVec x w), cyOpenVec x v⟫_ℝ
      congr 1
      have hsym : ∀ a b, ⟪fderiv ℝ (∇ u) x.val a, b⟫_ℝ = ⟪a, fderiv ℝ (∇ u) x.val b⟫_ℝ :=
        hu.isSymmetric_hessian Ω.isOpen x.property
      rw [hsym, real_inner_comm],
    fun x v hv ↦ by
      change 0 < (-u x.val)⁻¹ * ⟪fderiv ℝ (∇ u) x.val (cyOpenVec x v), cyOpenVec x v⟫_ℝ
      refine mul_pos (inv_pos.mpr (neg_pos.mpr (hu.neg_on x.val x.property))) ?_
      exact hu.posDef_hessian x.val x.property (cyOpenVec x v)
        (fun h0 ↦ hv ((cyOpenVec x).injective (by simpa using h0)))⟩)

@[simp]
lemma blaschkeMetric_inner (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : IsChengYauPotential Ω.carrier u)
    (x : Ω) (v w : TangentSpace (𝓡 n) x) :
    (blaschkeMetric Ω u hu).inner x v w =
      (-u x.val)⁻¹ * ⟪fderiv ℝ (∇ u) x.val (cyOpenVec x v), cyOpenVec x w⟫_ℝ := by
  rw [blaschkeMetric, Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner]
  rfl

section FlatConnection

open scoped TauCeti

/-- On an open subset `Ω ⊆ ℝⁿ` with the restricted Euclidean metric, the Levi-Civita covariant
derivative computes the Euclidean directional derivative under `cyOpenVec`. -/
private lemma openToVec_leviCivita_open {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {Y : Π x : Ω, TangentSpace (𝓡 n) x} (hY : CMDiff ∞ (T% Y))
    (p : Ω) (X : TangentSpace (𝓡 n) p) :
    cyOpenVec p (CovariantDerivative.leviCivitaConnection (𝓡 n) Ω Y p X) =
      mvfderiv (𝓡 n) (fun q : Ω ↦ cyOpenVec q (Y q)) p X := by
  let _ : IsContMDiffRiemannianBundle (𝓡 n) ω (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.vectorSpace
  have hG := (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (𝓡 n)
    (M := Ω)).inner_apply_eq_inner_mvfderiv
    (f := (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)))
    (contMDiff_subtypeVal.contMDiffAt.of_le le_top)
    (Filter.Eventually.of_forall fun y v w ↦ by
      rw [mvfderiv_open_val, mvfderiv_open_val, TauCeti.Manifold.inner_tangentSpace_open]
      rfl)
    (FiberBundle.mdifferentiableAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) X)
    (hY.mdifferentiable (by simp) p)
  rw [FiberBundle.extend_apply_self,
    show (fun q : Ω ↦ mvfderiv (𝓡 n) (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) q (Y q)) =
        fun q ↦ cyOpenVec q (Y q) from funext fun q ↦ mvfderiv_open_val q (Y q)] at hG
  refine ext_inner_right ℝ fun w ↦ ?_
  have hw := hG ((cyOpenVec p).symm w)
  rw [mvfderiv_open_val, ContinuousLinearEquiv.apply_symm_apply,
    TauCeti.Manifold.inner_tangentSpace_open,
    show TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) p ((cyOpenVec p).symm w) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.val).symm w by
      simp only [cyOpenVec, ContinuousLinearEquiv.symm_trans_apply,
        ContinuousLinearEquiv.apply_symm_apply]] at hw
  exact hw

/-- Transport a smooth `(1, 2)` tensor `A : E → E →L[ℝ] E →L[ℝ] E` to `T Ω`. -/
private noncomputable def openOneForm {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : Ω) :
    TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x :=
  let e := cyOpenVec x
  e.symm.arrowCongr (e.symm.arrowCongr e.symm) (A x.val)

private lemma openToVec_openOneForm {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : Ω) (v w : TangentSpace (𝓡 n) x) :
    cyOpenVec x (openOneForm A x v w) = A x.val (cyOpenVec x v) (cyOpenVec x w) := by
  simp [openOneForm]

/-- Adding a smooth endomorphism-valued one-form `openOneForm A` to the Euclidean Levi-Civita
connection on `Ω` yields a `C^∞` covariant derivative. -/
private lemma contMDiffCovariantDerivative_openAddOneForm
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : ContDiffOn ℝ ∞ A Ω.carrier) :
    CovariantDerivative.ContMDiffCovariantDerivative
      ((CovariantDerivative.leviCivitaConnection (𝓡 n) Ω).addOneForm (openOneForm A)) ∞ := by
  let _ : IsContMDiffRiemannianBundle (𝓡 n) ω (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.vectorSpace
  let cov₀ := CovariantDerivative.leviCivitaConnection (𝓡 n) Ω
  have hcov₀ : CovariantDerivative.ContMDiffCovariantDerivative cov₀ ∞ := inferInstance
  refine ⟨⟨fun {σ} hσ ↦ contMDiffOn_univ.mpr fun x ↦ ?_⟩⟩
  have h1 : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n))) ∞
      (fun y : Ω ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
        y (cov₀ σ y)) x :=
    (contMDiffOn_univ.mp (hcov₀.contMDiff.contMDiff hσ)) x
  have hσ_inf : CMDiff ∞ (T% σ) := by
    have h := contMDiffOn_univ.mp hσ
    rwa [show (∞ + 1 : ℕ∞ω) = ∞ by simp] at h
  have hσ_vec : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (fun y : Ω ↦ cyOpenVec y (σ y)) := by
    have hm := (contMDiff_subtypeVal (I := 𝓡 n) (U := Ω)).contMDiff_mvfderiv_apply
      (m := ∞) (n := ∞) (by simp) |>.comp hσ_inf
    exact hm.congr fun y ↦ (mvfderiv_open_val y (σ y)).symm
  have h2 : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n))) ∞
      (fun y : Ω ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
        y (openOneForm A y (σ y))) x := by
    rw [contMDiffAt_section_iff]
    have hA_md : ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ∞ (A ∘ Subtype.val) x :=
      (contMDiff_comp_subtype_val_of_contDiffOn hA) x
    have happ : ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)) ∞ (fun y : Ω ↦ A y.val (cyOpenVec y (σ y))) x :=
      hA_md.clm_apply (hσ_vec x)
    refine happ.congr_of_eventuallyEq ?_
    filter_upwards [
      (trivializationAt (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : Ω → Type _) x).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt _ _ x),
      eventually_openToVec_symmL_trivializationAt x,
      eventually_trivializationAt_continuousLinearMapAt_eq_openToVec x] with y hy hsymm hclm
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [hom_trivializationAt_apply]
    rw [ContinuousLinearMap.inCoordinates_eq hy hy]
    simp only [ContinuousLinearMap.comp_apply,
      Trivialization.coe_continuousLinearEquivAt_eq' _ hy,
      Trivialization.symm_continuousLinearEquivAt_eq' _ hy,
      hclm, openToVec_openOneForm, hsymm]
  rw [contMDiffAt_section_iff] at h1 h2 ⊢
  refine (h1.add h2).congr_of_eventuallyEq ?_
  filter_upwards [
    (trivializationAt (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : Ω → Type _) x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt _ _ x)] with y hy
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [hom_trivializationAt_apply, Pi.add_apply, add_apply]
  rw [ContinuousLinearMap.inCoordinates_eq hy hy, ContinuousLinearMap.inCoordinates_eq hy hy,
    ContinuousLinearMap.inCoordinates_eq hy hy]
  simp only [ContinuousLinearMap.comp_apply, CovariantDerivative.addOneForm_apply, map_add,
    add_apply]
  rfl

end FlatConnection

end OpenSubmanifoldMetric

/-! ### Radial immersion, conormal map, Gauss equations, and Blaschke normalization -/

section RadialSphere

variable {n : ℕ}

/-- Radial graph immersion `f(x) = (-u x)⁻¹ • (x, 1)` into `ℝⁿ × ℝ`. -/
noncomputable def radialImm (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) × ℝ :=
  (-u x)⁻¹ • (x, (1 : ℝ))

@[simp]
lemma radialImm_fst (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (radialImm u x).1 = (-u x)⁻¹ • x := rfl

@[simp]
lemma radialImm_snd (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (radialImm u x).2 = (-u x)⁻¹ := by simp [radialImm]

/-- Conormal map `ν(x)(w, c) = (⟪x, ∇u(x)⟫ - u(x)) c - ⟪∇u(x), w⟫` into `(ℝⁿ × ℝ)*`. -/
noncomputable def radialConormal (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : StrongDual ℝ (EuclideanSpace ℝ (Fin n) × ℝ) :=
  (⟪x, ∇ u x⟫_ℝ - u x) • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ -
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ u x)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ)

@[simp]
lemma radialConormal_apply (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x w : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    radialConormal u x (w, c) = (⟪x, ∇ u x⟫_ℝ - u x) * c - ⟪∇ u x, w⟫_ℝ := by
  simp [radialConormal]

lemma contDiffOn_radialImm {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsChengYauPotential Ω u) :
    ContDiffOn ℝ ∞ (radialImm u) Ω := by
  have hinv : ContDiffOn ℝ ∞ (fun x ↦ (-u x)⁻¹) Ω :=
    hu.contDiffOn.neg.inv fun x hx ↦ (neg_pos.mpr (hu.neg_on x hx)).ne'
  exact hinv.smul (contDiffOn_id.prodMk contDiffOn_const)

lemma contDiffOn_radialConormal {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsChengYauPotential Ω u) :
    ContDiffOn ℝ ∞ (radialConormal u) Ω := by
  have hg := hu.contDiffOn_gradient hΩ
  have h1 : ContDiffOn ℝ ∞ (fun x ↦ ⟪x, ∇ u x⟫_ℝ - u x) Ω :=
    (contDiffOn_id.inner ℝ hg).sub hu.contDiffOn
  have h2 : ContDiffOn ℝ ∞ (fun x ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ u x)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) Ω :=
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n) × ℝ)
      (EuclideanSpace ℝ (Fin n)) ℝ).flip
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ)).contDiff.comp_contDiffOn
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).contDiff.comp_contDiffOn hg)
  exact (h1.smul contDiffOn_const).sub h2

lemma fderiv_radialImm_apply {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsChengYauPotential Ω u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (radialImm u) x v =
      (-u x)⁻¹ • (v, (0 : ℝ)) + ((-u x)⁻¹ * fderiv ℝ u x v) • radialImm u x := by
  have hu_diff : HasFDerivAt u (fderiv ℝ u x) x :=
    ((hu.contDiffOn.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hneg_ne : -u x ≠ 0 := (neg_pos.mpr (hu.neg_on x hx)).ne'
  have hinv : HasFDerivAt (fun y ↦ (-u y)⁻¹) (((-u x) ^ 2)⁻¹ • fderiv ℝ u x) x := by
    have h := (hasDerivAt_inv hneg_ne).comp_hasFDerivAt x hu_diff.neg
    refine h.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp
  have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y, (1 : ℝ)))
      ((ContinuousLinearMap.id ℝ _).prod (0 : _ →L[ℝ] ℝ)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const _ x)
  have htot := hinv.smul hp
  conv_lhs => rw [show radialImm u = (fun y ↦ (-u y)⁻¹) • fun y ↦ (y, (1 : ℝ)) from rfl,
    htot.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply]
  congr 1
  rw [show radialImm u x = (-u x)⁻¹ • (x, (1 : ℝ)) from rfl, smul_smul]
  congr 1
  simp only [sq, mul_inv]
  ring

lemma fderiv_radialConormal_apply {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsChengYauPotential Ω u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (v w : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    (fderiv ℝ (radialConormal u) x v) (w, c) =
      ⟪fderiv ℝ (∇ u) x v, c • x - w⟫_ℝ := by
  have hu_cd : ContDiffAt ℝ ∞ u x := hu.contDiffOn.contDiffAt (hΩ.mem_nhds hx)
  have hg_cd : ContDiffAt ℝ ∞ (∇ u) x := (hu.contDiffOn_gradient hΩ).contDiffAt (hΩ.mem_nhds hx)
  have hu_diff : HasFDerivAt u (fderiv ℝ u x) x :=
    (hu_cd.differentiableAt (by simp)).hasFDerivAt
  have hg_diff : HasFDerivAt (∇ u) (fderiv ℝ (∇ u) x) x :=
    (hg_cd.differentiableAt (by simp)).hasFDerivAt
  have heval : HasFDerivAt (fun y ↦ radialConormal u y (w, c))
      (ContinuousLinearMap.apply ℝ ℝ (w, c) ∘L fderiv ℝ (radialConormal u) x) x :=
    (ContinuousLinearMap.apply ℝ ℝ (w, c)).hasFDerivAt.comp x
      (((contDiffOn_radialConormal hΩ hu).contDiffAt
        (hΩ.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasFDerivAt (fun y ↦ ⟪y, ∇ u y⟫_ℝ)
      ((innerSL ℝ (∇ u x)).comp (ContinuousLinearMap.id ℝ _) +
        (innerSL ℝ x).comp (fderiv ℝ (∇ u) x)) x := by
    have h := (hasFDerivAt_id x).inner ℝ hg_diff
    refine h.congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
    simp [fderivInnerCLM_apply, add_comm]
  have h2 : HasFDerivAt (fun y ↦ (⟪y, ∇ u y⟫_ℝ - u y) * c - ⟪∇ u y, w⟫_ℝ)
      (c • (((innerSL ℝ (∇ u x)).comp (ContinuousLinearMap.id ℝ _) +
        (innerSL ℝ x).comp (fderiv ℝ (∇ u) x)) - fderiv ℝ u x) -
        (innerSL ℝ w).comp (fderiv ℝ (∇ u) x)) x := by
    have ha := ((h1.sub hu_diff).mul_const c).sub (hg_diff.inner ℝ (hasFDerivAt_const w x))
    refine ha.congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
    simp [real_inner_comm]
  have hfun : (fun y ↦ radialConormal u y (w, c)) =
      fun y ↦ (⟪y, ∇ u y⟫_ℝ - u y) * c - ⟪∇ u y, w⟫_ℝ :=
    funext fun y ↦ radialConormal_apply u y w c
  have hfd := heval.unique (hfun ▸ h2)
  have hv := congrArg (fun L : _ →L[ℝ] ℝ ↦ L v) hfd
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    sub_apply, smul_apply, add_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    smul_eq_mul] at hv
  have hdu : fderiv ℝ u x v = ⟪∇ u x, v⟫_ℝ :=
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)).symm
  rw [hv, hdu, add_sub_cancel_left, inner_sub_right, inner_smul_right,
    real_inner_comm x (fderiv ℝ (∇ u) x v), real_inner_comm w (fderiv ℝ (∇ u) x v)]

/-- Primal connection one-form `A_x(y, v) = (-u x)⁻¹ (du_x(v) • y + du_x(y) • v)`. -/
private noncomputable def primalOneForm (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (-u x)⁻¹ • (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n)) (fderiv ℝ u x) +
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) (fderiv ℝ u x)).flip)

private lemma primalOneForm_apply (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y v : EuclideanSpace ℝ (Fin n)) :
    primalOneForm u x y v =
      (-u x)⁻¹ • (fderiv ℝ u x v • y + fderiv ℝ u x y • v) := by
  simp [primalOneForm, add_comm]

private lemma contDiffOn_primalOneForm {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsChengYauPotential Ω u) :
    ContDiffOn ℝ ∞ (primalOneForm u) Ω := by
  have hinv : ContDiffOn ℝ ∞ (fun x ↦ (-u x)⁻¹) Ω :=
    hu.contDiffOn.neg.inv fun x hx ↦ (neg_pos.mpr (hu.neg_on x hx)).ne'
  have hdu : ContDiffOn ℝ ∞ (fderiv ℝ u) Ω := hu.contDiffOn.fderiv_of_isOpen hΩ (by simp)
  have hsr : ContDiffOn ℝ ∞ (fun x ↦ ContinuousLinearMap.smulRightL ℝ ℝ ℝ
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) (fderiv ℝ u x)) Ω :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).contDiff.comp_contDiffOn hdu
  have hfl : ContDiffOn ℝ ∞ (fun x ↦ (ContinuousLinearMap.smulRightL ℝ ℝ ℝ
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) (fderiv ℝ u x)).flip) Ω :=
    (ContinuousLinearMap.flipₗᵢ ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).toContinuousLinearEquiv.contDiff.comp_contDiffOn hsr
  exact hinv.smul (hsr.add hfl)

/-- Dual connection one-form
`B_x(y, v) = (D²u(x))⁻¹ ((D³u(x) v) y) - (-u x)⁻¹ ⟪D²u(x) y, v⟫ (D²u(x))⁻¹ (∇u(x))`. -/
private noncomputable def dualOneForm (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) (Ring.inverse (fderiv ℝ (∇ u) x))).comp
      (fderiv ℝ (fderiv ℝ (∇ u)) x)).flip -
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).flip (Ring.inverse (fderiv ℝ (∇ u) x) (∇ u x))).comp
      (blaschkeBilinear u x)

private lemma dualOneForm_apply (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y v : EuclideanSpace ℝ (Fin n)) :
    dualOneForm u x y v =
      Ring.inverse (fderiv ℝ (∇ u) x) ((fderiv ℝ (fderiv ℝ (∇ u)) x v) y) -
        ((-u x)⁻¹ * ⟪fderiv ℝ (∇ u) x y, v⟫_ℝ) • Ring.inverse (fderiv ℝ (∇ u) x) (∇ u x) := by
  simp [dualOneForm]

private lemma contDiffOn_dualOneForm {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsChengYauPotential Ω u) :
    ContDiffOn ℝ ∞ (dualOneForm u) Ω := by
  have hHinv := hu.contDiffOn_hessianInv hΩ
  have hD3 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ (∇ u))) Ω :=
    (hu.contDiffOn_hessian hΩ).fderiv_of_isOpen hΩ (by simp)
  have hcomp : ContDiffOn ℝ ∞ (fun x ↦
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n)) (Ring.inverse (fderiv ℝ (∇ u) x))).comp
        (fderiv ℝ (fderiv ℝ (∇ u)) x)) Ω := by
    have hL : ContDiffOn ℝ ∞ (fun x ↦
        ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n)) (Ring.inverse (fderiv ℝ (∇ u) x))) Ω :=
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n))).contDiff.comp_contDiffOn hHinv
    exact hL.clm_comp hD3
  have hterm1 : ContDiffOn ℝ ∞ (fun x ↦
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n)) (Ring.inverse (fderiv ℝ (∇ u) x))).comp
        (fderiv ℝ (fderiv ℝ (∇ u)) x)).flip) Ω :=
    (ContinuousLinearMap.flipₗᵢ ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).toContinuousLinearEquiv.contDiff.comp_contDiffOn hcomp
  have hvec : ContDiffOn ℝ ∞ (fun x ↦ Ring.inverse (fderiv ℝ (∇ u) x) (∇ u x)) Ω :=
    hHinv.clm_apply (hu.contDiffOn_gradient hΩ)
  have hB : ContDiffOn ℝ ∞ (blaschkeBilinear u) Ω :=
    contDiffOn_blaschkeBilinear (Ω := ⟨Ω, hΩ⟩) hu
  have hsm : ContDiffOn ℝ ∞ (fun x ↦
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n))).flip (Ring.inverse (fderiv ℝ (∇ u) x) (∇ u x))) Ω :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).flip).contDiff.comp_contDiffOn hvec
  exact hterm1.sub (hsm.clm_comp hB)

private lemma dualOneForm_symm {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsChengYauPotential Ω u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (y v : EuclideanSpace ℝ (Fin n)) :
    dualOneForm u x y v = dualOneForm u x v y := by
  rw [dualOneForm_apply, dualOneForm_apply]
  have hsym3 := ((hu.contDiffOn_gradient hΩ).contDiffAt (hΩ.mem_nhds hx)).isSymmSndFDerivAt
    (by simp)
  have hsym2 : ∀ a b, ⟪fderiv ℝ (∇ u) x a, b⟫_ℝ = ⟪a, fderiv ℝ (∇ u) x b⟫_ℝ :=
    hu.isSymmetric_hessian hΩ hx
  rw [hsym3.eq v y, hsym2 y v, real_inner_comm]

private lemma trace_smulRight_eq (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (L.smulRight v).toLinearMap = L v := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply, map_smul,
    smul_apply, smul_eq_mul]
  have hsum : ∑ i : Fin n, L (b i) * b.repr v i = L (∑ i : Fin n, b.repr v i • b i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [hsum, b.sum_repr]

private lemma trace_primalOneForm_sub_dualOneForm {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsChengYauPotential Ω u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (v : EuclideanSpace ℝ (Fin n)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      (((primalOneForm u x).flip v - (dualOneForm u x).flip v).toLinearMap) = 0 := by
  have hneg : 0 < -u x := neg_pos.mpr (hu.neg_on x hx)
  -- Trace of `(primalOneForm u x).flip v`
  have htrA : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      (((primalOneForm u x).flip v).toLinearMap) =
      ((n : ℝ) + 1) * ((-u x)⁻¹ * fderiv ℝ u x v) := by
    have heq : ((primalOneForm u x).flip v).toLinearMap =
        ((-u x)⁻¹ * fderiv ℝ u x v) • LinearMap.id +
        ((-u x)⁻¹ • (fderiv ℝ u x).smulRight v).toLinearMap := by
      refine LinearMap.ext fun y ↦ ?_
      simp [primalOneForm_apply, smul_add, smul_smul]
    rw [heq, map_add, map_smul, LinearMap.trace_id, finrank_euclideanSpace_fin,
      show (((-u x)⁻¹ • (fderiv ℝ u x).smulRight v).toLinearMap) =
        (-u x)⁻¹ • ((fderiv ℝ u x).smulRight v).toLinearMap from rfl,
      map_smul, trace_smulRight_eq]
    simp only [smul_eq_mul]
    ring
  -- Trace of `(dualOneForm u x).flip v` via `TauCeti.trace_ringInverse_hessian_directional_eq`
  have htrB : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      (((dualOneForm u x).flip v).toLinearMap) =
      ((n : ℝ) + 1) * ((-u x)⁻¹ * fderiv ℝ u x v) := by
    have hu3 : ContDiffAt ℝ 3 u x :=
      (hu.contDiffOn.contDiffAt (hΩ.mem_nhds hx)).of_le (by simp)
    let fdet : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ((-u y) ^ (n + 2))⁻¹
    have heq_fdet : (fun y ↦ (fderiv ℝ (∇ u) y).det) =ᶠ[𝓝 x] fdet := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      have hp := hu.pde y hy
      exact eq_inv_of_mul_eq_one_right hp
    have hlin := TauCeti.trace_ringInverse_hessian_directional_eq hu3 heq_fdet v
    -- Compute `fderiv ℝ fdet x v / fdet x = (n + 2) * (-u x)⁻¹ * fderiv ℝ u x v`
    have hfdet_ratio : fderiv ℝ fdet x v / fdet x =
        ((n : ℝ) + 2) * ((-u x)⁻¹ * fderiv ℝ u x v) := by
      have hu_diff : HasFDerivAt u (fderiv ℝ u x) x :=
        ((hu.contDiffOn.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
      have hpow : HasFDerivAt (fun y ↦ (-u y) ^ (n + 2))
          ((((n + 2 : ℕ) : ℝ) * (-u x) ^ (n + 1)) • (-fderiv ℝ u x)) x := by
        simpa [Nat.add_sub_cancel] using (hu_diff.neg).pow (n + 2)
      have hpow_ne : (-u x) ^ (n + 2) ≠ 0 := (pow_pos hneg _).ne'
      have hinv := (hasDerivAt_inv hpow_ne).comp_hasFDerivAt x hpow
      rw [show fdet = (fun t : ℝ ↦ t⁻¹) ∘ fun y ↦ (-u y) ^ (n + 2) from rfl, hinv.fderiv]
      simp only [neg_apply, smul_apply, smul_eq_mul, neg_mul, comp_apply]
      have hu_ne : u x ≠ 0 := (hu.neg_on x hx).ne
      have h1 : ((((-u x) ^ (n + 2)) ^ 2)⁻¹ *
          (((n + 2 : ℕ) : ℝ) * (-u x) ^ (n + 1) * fderiv ℝ u x v)) / ((-u x) ^ (n + 2))⁻¹ =
          ((n + 2 : ℕ) : ℝ) * ((-u x)⁻¹ * fderiv ℝ u x v) := by
        field_simp [hneg.ne', hu_ne]
        ring
      simpa [Nat.cast_add] using h1
    -- Identify the two terms of `(dualOneForm u x).flip v`
    have hsym3 : fderiv ℝ (fderiv ℝ (∇ u)) x v = fderiv ℝ (∇ fun y ↦ fderiv ℝ u y v) x := by
      have heq : fderiv ℝ (∇ u) = hessianOperator u := funext fun z ↦ fderiv_gradient u z
      rw [heq, hu3.fderiv_hessianOperator_apply v, ← fderiv_gradient]
    have hinv_lm : Ring.inverse (fderiv ℝ (∇ u) x).toLinearMap =
        (Ring.inverse (fderiv ℝ (∇ u) x)).toLinearMap := by
      have huH := hu.isUnit_hessian hx
      have hL : (fderiv ℝ (∇ u) x).toLinearMap * (Ring.inverse (fderiv ℝ (∇ u) x)).toLinearMap =
          1 := LinearMap.ext fun w ↦ by
        simpa using congrArg (fun L : _ →L[ℝ] _ ↦ L w) (Ring.mul_inverse_cancel _ huH)
      have hR : (Ring.inverse (fderiv ℝ (∇ u) x)).toLinearMap * (fderiv ℝ (∇ u) x).toLinearMap =
          1 := LinearMap.ext fun w ↦ by
        simpa using congrArg (fun L : _ →L[ℝ] _ ↦ L w) (Ring.inverse_mul_cancel _ huH)
      let U : Units (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :=
        ⟨(fderiv ℝ (∇ u) x).toLinearMap, (Ring.inverse (fderiv ℝ (∇ u) x)).toLinearMap, hL, hR⟩
      exact Ring.inverse_unit U
    have hterm1 : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        ((Ring.inverse (fderiv ℝ (∇ u) x)).comp (fderiv ℝ (fderiv ℝ (∇ u)) x v)).toLinearMap =
        ((n : ℝ) + 2) * ((-u x)⁻¹ * fderiv ℝ u x v) := by
      rw [hsym3, ← hfdet_ratio, ← hlin, hinv_lm]
      rfl
    have hsym2 : ∀ a b, ⟪fderiv ℝ (∇ u) x a, b⟫_ℝ = ⟪a, fderiv ℝ (∇ u) x b⟫_ℝ :=
      hu.isSymmetric_hessian hΩ hx
    have hterm2 : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (((-u x)⁻¹ • (innerSL ℝ (fderiv ℝ (∇ u) x v))).smulRight
          (Ring.inverse (fderiv ℝ (∇ u) x) (∇ u x))).toLinearMap =
        (-u x)⁻¹ * fderiv ℝ u x v := by
      rw [trace_smulRight_eq]
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      congr 1
      rw [hsym2]
      have hcancel : fderiv ℝ (∇ u) x (Ring.inverse (fderiv ℝ (∇ u) x) (∇ u x)) = ∇ u x := by
        simpa using congrArg (fun L : _ →L[ℝ] _ ↦ L (∇ u x))
          (Ring.mul_inverse_cancel _ (hu.isUnit_hessian hx))
      rw [hcancel, real_inner_comm]
      exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
    have hdecomp : ((dualOneForm u x).flip v).toLinearMap =
        ((Ring.inverse (fderiv ℝ (∇ u) x)).comp (fderiv ℝ (fderiv ℝ (∇ u)) x v)).toLinearMap -
        (((-u x)⁻¹ • (innerSL ℝ (fderiv ℝ (∇ u) x v))).smulRight
          (Ring.inverse (fderiv ℝ (∇ u) x) (∇ u x))).toLinearMap := by
      refine LinearMap.ext fun y ↦ ?_
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.flip_apply, dualOneForm_apply,
        LinearMap.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
        smul_apply, innerSL_apply_apply, smul_eq_mul]
      rw [hsym2 y v, real_inner_comm]
    rw [hdecomp, map_sub, hterm1, hterm2]
    ring
  rw [ContinuousLinearMap.toLinearMap_sub, map_sub, htrA, htrB, sub_self]

section OpenGauss

open scoped TauCeti

private lemma mvfderiv_prodMk_apply {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {W₁ W₂ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
    {f : Ω → W₁} {g : Ω → W₂} {p : Ω}
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, W₁) f p)
    (hg : MDifferentiableAt (𝓡 n) 𝓘(ℝ, W₂) g p)
    (X : TangentSpace (𝓡 n) p) :
    mvfderiv (𝓡 n) (fun q : Ω ↦ (f q, g q)) p X =
      (mvfderiv (𝓡 n) f p X, mvfderiv (𝓡 n) g p X) := by
  refine Prod.ext ?_ ?_
  · exact ((ContinuousLinearMap.fst ℝ W₁ W₂).mvfderiv_comp_apply (hf.prodMk_space hg) X).symm
  · exact ((ContinuousLinearMap.snd ℝ W₁ W₂).mvfderiv_comp_apply (hf.prodMk_space hg) X).symm

private lemma mvfderiv_clm_apply_apply {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {W₁ W₂ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
    {A : Ω → W₁ →L[ℝ] W₂} {f : Ω → W₁} {p : Ω}
    (hA : MDifferentiableAt (𝓡 n) 𝓘(ℝ, W₁ →L[ℝ] W₂) A p)
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, W₁) f p)
    (X : TangentSpace (𝓡 n) p) :
    mvfderiv (𝓡 n) (fun q : Ω ↦ A q (f q)) p X =
      (mvfderiv (𝓡 n) A p X) (f p) + A p (mvfderiv (𝓡 n) f p X) := by
  have hB := isBoundedBilinearMap_apply.hasFDerivAt (A p, f p)
  have h := TauCeti.mvfderiv_comp_apply_of_differentiableAt (I := 𝓡 n)
    (g := fun q : Ω ↦ (A q, f q)) (φ := fun z : (W₁ →L[ℝ] W₂) × W₁ ↦ z.1 z.2)
    hB.differentiableAt (hA.prodMk_space hf) X
  change mvfderiv (𝓡 n) ((fun z : (W₁ →L[ℝ] W₂) × W₁ ↦ z.1 z.2) ∘ fun q ↦ (A q, f q)) p X = _
  rw [h, hB.fderiv, mvfderiv_prodMk_apply hA hf]
  simp [add_comm]

private lemma mvfderiv_inner_apply {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {f g : Ω → W} {p : Ω}
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, W) f p)
    (hg : MDifferentiableAt (𝓡 n) 𝓘(ℝ, W) g p)
    (X : TangentSpace (𝓡 n) p) :
    mvfderiv (𝓡 n) (fun q : Ω ↦ ⟪f q, g q⟫_ℝ) p X =
      ⟪mvfderiv (𝓡 n) f p X, g p⟫_ℝ + ⟪f p, mvfderiv (𝓡 n) g p X⟫_ℝ := by
  have hB := (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := W)).hasFDerivAt (f p, g p)
  have h := TauCeti.mvfderiv_comp_apply_of_differentiableAt (I := 𝓡 n)
    (g := fun q : Ω ↦ (f q, g q)) (φ := fun z : W × W ↦ ⟪z.1, z.2⟫_ℝ)
    hB.differentiableAt (hf.prodMk_space hg) X
  change mvfderiv (𝓡 n) ((fun z : W × W ↦ ⟪z.1, z.2⟫_ℝ) ∘ fun q ↦ (f q, g q)) p X = _
  rw [h, hB.fderiv, mvfderiv_prodMk_apply hf hg]
  simp [add_comm]

private lemma cyMvfderiv_smul {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a : Ω → ℝ} {f : Ω → W} {p : Ω}
    (ha : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) a p)
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, W) f p)
    (X : TangentSpace (𝓡 n) p) :
    mvfderiv (𝓡 n) (fun q : Ω ↦ a q • f q) p X =
      a p • mvfderiv (𝓡 n) f p X + mvfderiv (𝓡 n) a p X • f p := by
  have hB := (isBoundedBilinearMap_smul (𝕜 := ℝ) (E := W)).hasFDerivAt (a p, f p)
  have h := TauCeti.mvfderiv_comp_apply_of_differentiableAt (I := 𝓡 n)
    (g := fun q : Ω ↦ (a q, f q)) (φ := fun z : ℝ × W ↦ z.1 • z.2)
    hB.differentiableAt (ha.prodMk_space hf) X
  change mvfderiv (𝓡 n) ((fun z : ℝ × W ↦ z.1 • z.2) ∘ fun q ↦ (a q, f q)) p X = _
  rw [h, hB.fderiv, mvfderiv_prodMk_apply ha hf]
  simp

/-- Primal Gauss equation on `Ω` for `radialImm u` and
`cov₀.addOneForm (openOneForm (primalOneForm u))`. -/
private lemma radialImm_primal_gauss {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsChengYauPotential Ω.carrier u)
    {Y : Π x : Ω, TangentSpace (𝓡 n) x} (hY : CMDiff ∞ (T% Y))
    (p : Ω) (X : TangentSpace (𝓡 n) p) :
    mvfderiv (𝓡 n) (fun q : Ω ↦ mvfderiv (𝓡 n) (radialImm u ∘ Subtype.val) q (Y q)) p X =
      mvfderiv (𝓡 n) (radialImm u ∘ Subtype.val) p
        (((CovariantDerivative.leviCivitaConnection (𝓡 n) Ω).addOneForm
          (openOneForm (primalOneForm u))) Y p X) +
      (blaschkeMetric Ω u hu).inner p X (Y p) • ((1 : ℝ) • radialImm u p.val) := by
  let y : Ω → EuclideanSpace ℝ (Fin n) := fun q ↦ cyOpenVec q (Y q)
  have hy_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y p := by
    have hm := TauCeti.mdifferentiableAt_mvfderiv_apply
      (contMDiff_subtypeVal.contMDiffAt.of_le le_top :
        ContMDiffAt (𝓡 n) (𝓡 n) 2 (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) p)
      (by simp) (hY.mdifferentiable (by simp) p)
    simpa only [show (fun q : Ω ↦ mvfderiv (𝓡 n) (Subtype.val : Ω → _) q (Y q)) = y from
      funext fun q ↦ mvfderiv_open_val q (Y q)] using hm
  have hfun : (fun q : Ω ↦ mvfderiv (𝓡 n) (radialImm u ∘ Subtype.val) q (Y q)) =
      (fun q : Ω ↦ (-u q.val)⁻¹ • (y q, (0 : ℝ))) +
      (fun q : Ω ↦ ((-u q.val)⁻¹ * fderiv ℝ u q.val (y q)) • radialImm u q.val) := by
    funext q
    rw [Pi.add_apply, cyMvfderiv_comp_open, fderiv_radialImm_apply Ω.isOpen hu q.property]
  have hinv_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun q : Ω ↦ (-u q.val)⁻¹) p :=
    ((contMDiff_comp_subtype_val_of_contDiffOn (hu.contDiffOn.neg.inv fun x hx ↦
      (neg_pos.mpr (hu.neg_on x hx)).ne')).mdifferentiable (by simp) p)
  have hdu_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ, StrongDual ℝ (EuclideanSpace ℝ (Fin n)))
      (fun q : Ω ↦ fderiv ℝ u q.val) p :=
    ((contMDiff_comp_subtype_val_of_contDiffOn
      (hu.contDiffOn.fderiv_of_isOpen Ω.isOpen (by simp))).mdifferentiable (by simp) p)
  have hduy_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun q : Ω ↦ fderiv ℝ u q.val (y q)) p :=
    hdu_md.clm_apply hy_md
  have hf_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ)
      (radialImm u ∘ (Subtype.val : Ω → _)) p :=
    (contMDiff_comp_subtype_val_of_contDiffOn (contDiffOn_radialImm hu)).mdifferentiable (by simp) p
  have hy0_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ)
      (fun q : Ω ↦ (y q, (0 : ℝ))) p :=
    hy_md.prodMk_space (mdifferentiableAt_const (c := (0 : ℝ)))
  have hterm1_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ)
      (fun q : Ω ↦ (-u q.val)⁻¹ • (y q, (0 : ℝ))) p :=
    hinv_md.smul hy0_md
  have hterm2_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ)
      (fun q : Ω ↦ ((-u q.val)⁻¹ * fderiv ℝ u q.val (y q)) • radialImm u q.val) p :=
    (hinv_md.mul hduy_md).smul hf_md
  rw [hfun, mvfderiv_add hterm1_md hterm2_md, add_apply]
  -- Derivative of `q ↦ (-u q.1)⁻¹` at `p` along `X`
  have hd_inv : mvfderiv (𝓡 n) (fun q : Ω ↦ (-u q.val)⁻¹) p X =
      ((-u p.val) ^ 2)⁻¹ * fderiv ℝ u p.val (cyOpenVec p X) := by
    rw [show (fun q : Ω ↦ (-u q.val)⁻¹) = (fun x ↦ (-u x)⁻¹) ∘ Subtype.val from rfl,
      cyMvfderiv_comp_open]
    have hu_diff : HasFDerivAt u (fderiv ℝ u p.val) p.val :=
      ((hu.contDiffOn.contDiffAt (Ω.isOpen.mem_nhds p.property)).differentiableAt
          (by simp)).hasFDerivAt
    have h := (hasDerivAt_inv (neg_pos.mpr (hu.neg_on p.val p.property)).ne').comp_hasFDerivAt p.val
      hu_diff.neg
    rw [show (fun x ↦ (-u x)⁻¹) = (fun t : ℝ ↦ t⁻¹) ∘ (-u) from rfl, h.fderiv]
    simp
  -- Derivative of `q ↦ fderiv ℝ u q.1 (y q)` at `p` along `X`
  have hd_duy : mvfderiv (𝓡 n) (fun q : Ω ↦ fderiv ℝ u q.val (y q)) p X =
      ⟪fderiv ℝ (∇ u) p.val (cyOpenVec p X), y p⟫_ℝ +
        fderiv ℝ u p.val (mvfderiv (𝓡 n) y p X) := by
    rw [mvfderiv_clm_apply_apply hdu_md hy_md]
    congr 1
    rw [show (fun q : Ω ↦ fderiv ℝ u q.val) = (fderiv ℝ u) ∘ Subtype.val from rfl,
      cyMvfderiv_comp_open]
    have hg_eq : fderiv ℝ u =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap ∘ (∇ u) :=
      funext fun z ↦ ContinuousLinearMap.ext fun w ↦
        (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)).symm
    have hgd := (InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap.hasFDerivAt.comp p.val
      (((hu.contDiffOn_gradient Ω.isOpen).contDiffAt
        (Ω.isOpen.mem_nhds p.property)).differentiableAt (by simp)).hasFDerivAt
    rw [hg_eq, hgd.fderiv]
    simp
  -- Expand both terms via `cyMvfderiv_smul`
  have h1_eq : mvfderiv (𝓡 n) (fun q : Ω ↦ (-u q.val)⁻¹ • (y q, (0 : ℝ))) p X =
      (-u p.val)⁻¹ • (mvfderiv (𝓡 n) y p X, (0 : ℝ)) +
        (((-u p.val) ^ 2)⁻¹ * fderiv ℝ u p.val (cyOpenVec p X)) • (y p, (0 : ℝ)) := by
    rw [cyMvfderiv_smul hinv_md hy0_md, hd_inv,
      mvfderiv_prodMk_apply hy_md (mdifferentiableAt_const (c := (0 : ℝ))), mvfderiv_const,
      zero_apply]
  have h2_eq : mvfderiv (𝓡 n)
        (fun q : Ω ↦ ((-u q.val)⁻¹ * fderiv ℝ u q.val (y q)) • radialImm u q.val) p X =
      ((-u p.val)⁻¹ * fderiv ℝ u p.val (y p)) •
        ((-u p.val)⁻¹ • (cyOpenVec p X, (0 : ℝ)) +
          ((-u p.val)⁻¹ * fderiv ℝ u p.val (cyOpenVec p X)) • radialImm u p.val) +
      ((((-u p.val) ^ 2)⁻¹ * fderiv ℝ u p.val (cyOpenVec p X)) * fderiv ℝ u p.val (y p) +
        (-u p.val)⁻¹ * (⟪fderiv ℝ (∇ u) p.val (cyOpenVec p X), y p⟫_ℝ +
          fderiv ℝ u p.val (mvfderiv (𝓡 n) y p X))) • radialImm u p.val := by
    have hprod_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ)
        (fun q : Ω ↦ (-u q.val)⁻¹ * fderiv ℝ u q.val (y q)) p := hinv_md.mul hduy_md
    have hsm := cyMvfderiv_smul hprod_md hf_md X
    change mvfderiv (𝓡 n)
      (fun q : Ω ↦ ((-u q.val)⁻¹ * fderiv ℝ u q.val (y q)) • (radialImm u ∘ Subtype.val) q) p X = _
    rw [hsm, cyMvfderiv_comp_open, fderiv_radialImm_apply Ω.isOpen hu p.property]
    simp only [comp_apply]
    congr 2
    have hmul := cyMvfderiv_smul hinv_md hduy_md X
    simp only [smul_eq_mul] at hmul
    rw [hmul, hd_inv, hd_duy]
    ring
  rw [h1_eq, h2_eq]
  -- Expand the RHS
  rw [cyMvfderiv_comp_open, fderiv_radialImm_apply Ω.isOpen hu p.property]
  have hcov_vec : cyOpenVec p
      (((CovariantDerivative.leviCivitaConnection (𝓡 n) Ω).addOneForm
        (openOneForm (primalOneForm u))) Y p X) =
      mvfderiv (𝓡 n) y p X +
        (-u p.val)⁻¹ • (fderiv ℝ u p.val (cyOpenVec p X) • y p +
          fderiv ℝ u p.val (y p) • cyOpenVec p X) := by
    rw [CovariantDerivative.addOneForm_apply, add_apply, map_add,
      openToVec_leviCivita_open hY p X, openToVec_openOneForm, primalOneForm_apply]
  rw [hcov_vec, blaschkeMetric_inner, one_smul]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, radialImm_fst, map_add, map_smul, smul_eq_mul,
      smul_add, smul_smul, sq, mul_inv]
    module
  · simp only [Prod.snd_add, Prod.smul_snd, radialImm_snd, map_add, map_smul, smul_eq_mul,
      mul_zero, add_zero, zero_add]
    ring

/-- Dual Gauss equation on `Ω` for `radialConormal u` and
`cov₀.addOneForm (openOneForm (dualOneForm u))`. -/
private lemma radialConormal_dual_gauss {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsChengYauPotential Ω.carrier u)
    {Y : Π x : Ω, TangentSpace (𝓡 n) x} (hY : CMDiff ∞ (T% Y))
    (p : Ω) (X : TangentSpace (𝓡 n) p) :
    mvfderiv (𝓡 n) (fun q : Ω ↦ mvfderiv (𝓡 n) (radialConormal u ∘ Subtype.val) q (Y q)) p X =
      mvfderiv (𝓡 n) (radialConormal u ∘ Subtype.val) p
        (((CovariantDerivative.leviCivitaConnection (𝓡 n) Ω).addOneForm
          (openOneForm (dualOneForm u))) Y p X) +
      ((1 : ℝ) * (blaschkeMetric Ω u hu).inner p X (Y p)) • radialConormal u p.val := by
  let y : Ω → EuclideanSpace ℝ (Fin n) := fun q ↦ cyOpenVec q (Y q)
  have hy_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y p := by
    have hm := TauCeti.mdifferentiableAt_mvfderiv_apply
      (contMDiff_subtypeVal.contMDiffAt.of_le le_top :
        ContMDiffAt (𝓡 n) (𝓡 n) 2 (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) p)
      (by simp) (hY.mdifferentiable (by simp) p)
    simpa only [show (fun q : Ω ↦ mvfderiv (𝓡 n) (Subtype.val : Ω → _) q (Y q)) = y from
      funext fun q ↦ mvfderiv_open_val q (Y q)] using hm
  have hdν_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ, StrongDual ℝ (EuclideanSpace ℝ (Fin n) × ℝ))
      (fun q : Ω ↦ mvfderiv (𝓡 n) (radialConormal u ∘ Subtype.val) q (Y q)) p := by
    have hsm : ContMDiff (𝓡 n) 𝓘(ℝ, StrongDual ℝ (EuclideanSpace ℝ (Fin n) × ℝ)) ∞
        (radialConormal u ∘ (Subtype.val : Ω → _)) :=
      contMDiff_comp_subtype_val_of_contDiffOn (contDiffOn_radialConormal Ω.isOpen hu)
    exact ((hsm.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hY).mdifferentiable (by simp) p
  refine ContinuousLinearMap.ext fun ⟨w, c⟩ ↦ ?_
  have heval_lhs : (mvfderiv (𝓡 n)
        (fun q : Ω ↦ mvfderiv (𝓡 n) (radialConormal u ∘ Subtype.val) q (Y q)) p X) (w, c) =
      mvfderiv (𝓡 n) (fun q : Ω ↦ ⟪fderiv ℝ (∇ u) q.val (y q), c • q.val - w⟫_ℝ) p X := by
    have hL := (ContinuousLinearMap.apply ℝ ℝ (w, c)).mvfderiv_comp_apply hdν_md X
    rw [← ContinuousLinearMap.apply_apply (𝕜 := ℝ) (v := (w, c)), ← hL]
    congr 2
    funext q
    simp only [comp_apply, ContinuousLinearMap.apply_apply, cyMvfderiv_comp_open,
      fderiv_radialConormal_apply Ω.isOpen hu q.property]
    rfl
  rw [heval_lhs]
  have hH_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n)) (fun q : Ω ↦ fderiv ℝ (∇ u) q.val) p :=
    (contMDiff_comp_subtype_val_of_contDiffOn
      (hu.contDiffOn_hessian Ω.isOpen)).mdifferentiable (by simp) p
  have hHy_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (fun q : Ω ↦ fderiv ℝ (∇ u) q.val (y q)) p :=
    hH_md.clm_apply hy_md
  have hval_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) p :=
    (contMDiff_subtypeVal (I := 𝓡 n) (U := Ω) (n := ∞)).mdifferentiable (by simp) p
  have hcw_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (fun q : Ω ↦ c • q.val - w) p :=
    (hval_md.const_smul c).sub (mdifferentiableAt_const (c := w))
  rw [mvfderiv_inner_apply hHy_md hcw_md]
  have hdHy : mvfderiv (𝓡 n) (fun q : Ω ↦ fderiv ℝ (∇ u) q.val (y q)) p X =
      (fderiv ℝ (fderiv ℝ (∇ u)) p.val (cyOpenVec p X)) (y p) +
        fderiv ℝ (∇ u) p.val (mvfderiv (𝓡 n) y p X) := by
    rw [mvfderiv_clm_apply_apply hH_md hy_md]
    congr 1
    rw [show (fun q : Ω ↦ fderiv ℝ (∇ u) q.val) = (fderiv ℝ (∇ u)) ∘ Subtype.val from rfl,
      cyMvfderiv_comp_open]
  have hdcw : mvfderiv (𝓡 n) (fun q : Ω ↦ c • q.val - w) p X = c • cyOpenVec p X := by
    have hs := congrArg (fun L : TangentSpace (𝓡 n) p →L[ℝ] _ ↦ L X)
      (mvfderiv_sub (I := 𝓡 n) (hval_md.const_smul c) (mdifferentiableAt_const (c := w)))
    change mvfderiv (𝓡 n) (c • (Subtype.val : Ω → _) - fun _ : Ω ↦ w) p X = _
    rw [hs]
    simp only [mvfderiv_const, sub_zero]
    change mvfderiv (𝓡 n) (fun y : Ω ↦ c • y.val) p X = _
    have hcs := congrArg (fun L : TangentSpace (𝓡 n) p →L[ℝ] _ ↦ L X)
      (mvfderiv_const_smul (I := 𝓡 n) hval_md c)
    rw [hcs, smul_apply, mvfderiv_open_val]
  rw [hdHy, hdcw]
  -- Evaluate the RHS at `(w, c)`
  simp only [add_apply, smul_apply, smul_eq_mul,
    one_mul, blaschkeMetric_inner, radialConormal_apply, cyMvfderiv_comp_open,
    fderiv_radialConormal_apply Ω.isOpen hu p.property]
  have hcov_vec : cyOpenVec p
      (((CovariantDerivative.leviCivitaConnection (𝓡 n) Ω).addOneForm
        (openOneForm (dualOneForm u))) Y p X) =
      mvfderiv (𝓡 n) y p X +
        Ring.inverse (fderiv ℝ (∇ u) p.val) ((fderiv ℝ (fderiv ℝ (∇ u)) p.val (cyOpenVec p X))
            (y p)) -
        ((-u p.val)⁻¹ * ⟪fderiv ℝ (∇ u) p.val (y p), cyOpenVec p X⟫_ℝ) •
          Ring.inverse (fderiv ℝ (∇ u) p.val) (∇ u p.val) := by
    rw [CovariantDerivative.addOneForm_apply, add_apply, map_add,
      openToVec_leviCivita_open hY p X, openToVec_openOneForm, dualOneForm_apply, add_sub_assoc]
  rw [hcov_vec, map_sub, map_add, map_smul]
  have hcancel : ∀ z : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (∇ u) p.val (Ring.inverse (fderiv ℝ (∇ u) p.val) z) = z := fun z ↦ by
    simpa using congrArg (fun L : _ →L[ℝ] _ ↦ L z)
      (Ring.mul_inverse_cancel _ (hu.isUnit_hessian p.property))
  have hsym2 : ∀ a b, ⟪fderiv ℝ (∇ u) p.val a, b⟫_ℝ = ⟪a, fderiv ℝ (∇ u) p.val b⟫_ℝ :=
    hu.isSymmetric_hessian Ω.isOpen p.property
  rw [hcancel, hcancel, inner_sub_left, inner_add_left, inner_smul_left,
    inner_add_left, inner_smul_right,
    hsym2 (y p) (cyOpenVec p X),
    real_inner_comm (y p) (fderiv ℝ (∇ u) p.val (cyOpenVec p X))]
  simp only [inner_sub_right, inner_smul_right, conj_trivial]
  rw [real_inner_comm (∇ u p.val) p.val]
  have hneg_ne : -u p.val ≠ 0 := (neg_pos.mpr (hu.neg_on p.val p.property)).ne'
  have hu_ne : u p.val ≠ 0 := (hu.neg_on p.val p.property).ne
  field_simp [hneg_ne, hu_ne]
  ring

end OpenGauss

private lemma radialConormal_radialImm {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsChengYauPotential Ω u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    radialConormal u x (radialImm u x) = 1 := by
  have hu_ne : u x ≠ 0 := (hu.neg_on x hx).ne
  rw [show radialImm u x = ((-u x)⁻¹ • x, (-u x)⁻¹) by simp [radialImm],
    radialConormal_apply, inner_smul_right, real_inner_comm (∇ u x) x]
  field_simp [hu_ne]
  ring

private lemma radialConormal_fderiv_radialImm {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsChengYauPotential Ω u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (v : EuclideanSpace ℝ (Fin n)) :
    radialConormal u x (fderiv ℝ (radialImm u) x v) = 0 := by
  rw [fderiv_radialImm_apply hΩ hu hx, map_add, map_smul, map_smul,
    radialConormal_apply, mul_zero, zero_sub, radialConormal_radialImm hu hx,
    smul_eq_mul, smul_eq_mul, mul_one,
    show fderiv ℝ u x v = ⟪∇ u x, v⟫_ℝ from (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)).symm]
  ring

private lemma fderiv_radialConormal_radialImm {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsChengYauPotential Ω u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (v : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (radialConormal u) x v) (radialImm u x) = 0 := by
  rw [show radialImm u x = ((-u x)⁻¹ • x, (-u x)⁻¹) by simp [radialImm],
    fderiv_radialConormal_apply hΩ hu hx, sub_self, inner_zero_right]

private lemma fderiv_radialConormal_fderiv_radialImm {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsChengYauPotential Ω u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (v w : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (radialConormal u) x v) (fderiv ℝ (radialImm u) x w) =
      -((-u x)⁻¹ * ⟪fderiv ℝ (∇ u) x v, w⟫_ℝ) := by
  rw [fderiv_radialImm_apply hΩ hu hx, map_add, map_smul, map_smul,
    fderiv_radialConormal_radialImm hΩ hu hx, smul_zero, add_zero,
    fderiv_radialConormal_apply hΩ hu hx, zero_smul, zero_sub, inner_neg_right, smul_eq_mul]
  ring

private lemma radialImm_decomp_eq {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsChengYauPotential Ω u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (w : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    fderiv ℝ (radialImm u) x ((-u x) • (w - c • x)) +
      (radialConormal u x (w, c)) • ((1 : ℝ) • radialImm u x) = (w, c) := by
  have hu_ne : u x ≠ 0 := (hu.neg_on x hx).ne
  have hneg_ne : -u x ≠ 0 := (neg_pos.mpr (hu.neg_on x hx)).ne'
  have hdu : fderiv ℝ u x ((-u x) • (w - c • x)) = ⟪∇ u x, (-u x) • (w - c • x)⟫_ℝ :=
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)).symm
  rw [fderiv_radialImm_apply hΩ hu hx, hdu, one_smul]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, radialImm_fst, radialConormal_apply,
      inner_smul_right, inner_sub_right, real_inner_comm (∇ u x) x, smul_smul, smul_sub]
    have hc1 : (-u x)⁻¹ * (-u x) = 1 := inv_mul_cancel₀ hneg_ne
    have hc2 : (-u x)⁻¹ * ((-u x) * c) = c := by field_simp [hu_ne]
    have hcoeff : (-u x)⁻¹ * (-u x * ⟪∇ u x, w⟫_ℝ - -u x * c * ⟪∇ u x, x⟫_ℝ) * (-u x)⁻¹ +
        ((⟪∇ u x, x⟫_ℝ - u x) * c - ⟪∇ u x, w⟫_ℝ) * (-u x)⁻¹ = c := by
      field_simp [hu_ne]; ring
    rw [hc1, one_smul, hc2, add_assoc, ← add_smul, hcoeff, sub_add_cancel]
  · simp only [Prod.snd_add, Prod.smul_snd, radialImm_snd, smul_eq_mul, mul_zero, zero_add,
      radialConormal_apply, inner_smul_right, inner_sub_right, real_inner_comm (∇ u x) x]
    field_simp [hu_ne]
    ring

private lemma pullback_gauss_withMetric
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace (𝓡 n) x))
    (h : M → W) (cM : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)) (r : M → W)
    (hG : ∀ (Y' : Π x : M, TangentSpace (𝓡 n) x), ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (T% Y') →
      ∀ (q : M) (Z : TangentSpace (𝓡 n) q),
        mvfderiv (𝓡 n) (fun s ↦ mvfderiv (𝓡 n) h s (Y' s)) q Z =
          mvfderiv (𝓡 n) h q (cM Y' q Z) + g.inner q Z (Y' q) • r q)
    (Y : Π x : WithMetric g, TangentSpace (𝓡 n) x)
    (hY : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (T% Y))
    (p : WithMetric g) (X : TangentSpace (𝓡 n) p) :
    mvfderiv (𝓡 n) (fun q : WithMetric g ↦ mvfderiv (𝓡 n) (h ∘ WithMetric.ofWithMetric) q
      (Y q)) p X =
      mvfderiv (𝓡 n) (h ∘ WithMetric.ofWithMetric) p
        (pullbackCovariantDerivative (WithMetric.diffeomorph g ∞) cM Y p X) +
        inner ℝ X (Y p) • r p.ofWithMetric := by
  let Φ : WithMetric g ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M := WithMetric.diffeomorph g ∞
  have hΦ_coe : (Φ : WithMetric g → M) = WithMetric.ofWithMetric :=
    WithMetric.coe_diffeomorph (g := g) ∞
  let Y' := VectorField.mpullback (𝓡 n) (𝓡 n) Φ.symm Y
  have hY' : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (T% Y') := hY.mpullback_vectorField Φ.symm.contMDiff
    (fun _ ↦ Φ.symm.isInvertible_mfderiv (by simp)) (by simp)
  have hY'_eq : ∀ q : WithMetric g, Y' (Φ q) = mfderiv (𝓡 n) (𝓡 n) Φ q (Y q) :=
    mpullback_diffeo_symm_apply Φ Y
  have hdh : ∀ (q : WithMetric g) (Z : TangentSpace (𝓡 n) q),
      mvfderiv (𝓡 n) (h ∘ WithMetric.ofWithMetric) q Z =
        mvfderiv (𝓡 n) h (Φ q) (mfderiv (𝓡 n) (𝓡 n) Φ q Z) := fun q Z ↦ by
    rw [hΦ_coe]
    exact WithMetric.mvfderiv_comp_ofWithMetric_apply h q Z
  have hfun : (fun q : WithMetric g ↦
        mvfderiv (𝓡 n) (h ∘ WithMetric.ofWithMetric) q (Y q)) =
      (fun s : M ↦ mvfderiv (𝓡 n) h s (Y' s)) ∘ Φ :=
    funext fun q ↦ by rw [comp_apply, hdh, hY'_eq q]
  have hcomp : mvfderiv (𝓡 n) ((fun s : M ↦ mvfderiv (𝓡 n) h s (Y' s)) ∘ Φ) p X =
      mvfderiv (𝓡 n) (fun s : M ↦ mvfderiv (𝓡 n) h s (Y' s)) (Φ p)
        (mfderiv (𝓡 n) (𝓡 n) Φ p X) := by
    rw [hΦ_coe]
    exact WithMetric.mvfderiv_comp_ofWithMetric_apply _ p X
  have hinner : inner ℝ X (Y p) = g.inner (Φ p) (mfderiv (𝓡 n) (𝓡 n) Φ p X) (Y' (Φ p)) := by
    rw [hY'_eq p, WithMetric.inner_def, hΦ_coe]
  have hr : r (Φ p) = r p.ofWithMetric := congrArg r (congrFun hΦ_coe p)
  rw [hfun, hcomp, hG Y' hY' (Φ p), hdh, pullbackCovariantDerivative_apply,
    Diffeomorph.mfderiv_apply_mfderiv_symm_apply Φ (by simp), hinner, hr]

private lemma radialPotential_exists_connections
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsChengYauPotential Ω.carrier u) :
    let g := blaschkeMetric Ω u hu
    let f : WithMetric g → EuclideanSpace ℝ (Fin n) × ℝ := fun p ↦ radialImm u p.ofWithMetric.val
    let ν : WithMetric g → StrongDual ℝ (EuclideanSpace ℝ (Fin n) × ℝ) :=
      fun p ↦ radialConormal u p.ofWithMetric.val
    ∃ (cov covBar : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n))),
      cov.ContMDiffCovariantDerivative ∞ ∧ covBar.ContMDiffCovariantDerivative ∞ ∧
      cov.IsTorsionFree ∧ covBar.IsTorsionFree ∧
      (∀ (Y : Π x : WithMetric g, TangentSpace (𝓡 n) x),
        ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (T% Y) →
        ∀ (p : WithMetric g) (X : TangentSpace (𝓡 n) p),
          mvfderiv (𝓡 n) (fun q : WithMetric g ↦ mvfderiv (𝓡 n) f q (Y q)) p X =
            mvfderiv (𝓡 n) f p (cov Y p X) + inner ℝ X (Y p) • ((1 : ℝ) • f p)) ∧
      (∀ (Y : Π x : WithMetric g, TangentSpace (𝓡 n) x),
        ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (T% Y) →
        ∀ (p : WithMetric g) (X : TangentSpace (𝓡 n) p),
          mvfderiv (𝓡 n) (fun q : WithMetric g ↦ mvfderiv (𝓡 n) ν q (Y q)) p X =
            mvfderiv (𝓡 n) ν p (covBar Y p X) + ((1 : ℝ) * inner ℝ X (Y p)) • ν p) ∧
      (∀ (p : WithMetric g) (X : TangentSpace (𝓡 n) p),
        LinearMap.trace ℝ (TangentSpace (𝓡 n) p)
          ((cov.difference covBar p).flip X).toLinearMap = 0) := by
  intro g f ν
  let Φ : WithMetric g ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ Ω := WithMetric.diffeomorph g ∞
  open scoped TauCeti in
  let _ : IsContMDiffRiemannianBundle (𝓡 n) ω (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.vectorSpace
  open scoped TauCeti in
  let cov₀ := CovariantDerivative.leviCivitaConnection (𝓡 n) Ω
  open scoped TauCeti in
  let covΩ := cov₀.addOneForm (openOneForm (primalOneForm u))
  open scoped TauCeti in
  let covBarΩ := cov₀.addOneForm (openOneForm (dualOneForm u))
  open scoped TauCeti in
  have hcovΩ_sm : CovariantDerivative.ContMDiffCovariantDerivative covΩ ∞ :=
    contMDiffCovariantDerivative_openAddOneForm (primalOneForm u)
      (contDiffOn_primalOneForm Ω.isOpen hu)
  open scoped TauCeti in
  have hcovBarΩ_sm : CovariantDerivative.ContMDiffCovariantDerivative covBarΩ ∞ :=
    contMDiffCovariantDerivative_openAddOneForm (dualOneForm u)
      (contDiffOn_dualOneForm Ω.isOpen hu)
  open scoped TauCeti in
  have hcov₀_tf : cov₀.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov₀).mpr
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (𝓡 n))
  open scoped TauCeti in
  have hcovΩ_tf : covΩ.IsTorsionFree :=
    CovariantDerivative.isTorsionFree_addOneForm hcov₀_tf fun x v w ↦
      (cyOpenVec x).injective (by
        rw [openToVec_openOneForm, openToVec_openOneForm, primalOneForm_apply,
          primalOneForm_apply, add_comm])
  open scoped TauCeti in
  have hcovBarΩ_tf : covBarΩ.IsTorsionFree :=
    CovariantDerivative.isTorsionFree_addOneForm hcov₀_tf fun x v w ↦
      (cyOpenVec x).injective (by
        rw [openToVec_openOneForm, openToVec_openOneForm]
        exact dualOneForm_symm Ω.isOpen hu x.property _ _)
  refine ⟨pullbackCovariantDerivative Φ covΩ, pullbackCovariantDerivative Φ covBarΩ,
    contMDiff_pullbackCovariantDerivative Φ covΩ,
    contMDiff_pullbackCovariantDerivative Φ covBarΩ,
    isTorsionFree_pullbackCovariantDerivative Φ covΩ hcovΩ_tf,
    isTorsionFree_pullbackCovariantDerivative Φ covBarΩ hcovBarΩ_tf, ?_, ?_, ?_⟩
  · exact fun Y hY p X ↦
      pullback_gauss_withMetric g (radialImm u ∘ Subtype.val) covΩ
        (fun q ↦ (1 : ℝ) • radialImm u q.val)
        (fun Y' hY' q Z ↦ radialImm_primal_gauss hu hY' q Z) Y hY p X
  · intro Y hY p X
    rw [one_mul]
    exact pullback_gauss_withMetric g (radialConormal u ∘ Subtype.val) covBarΩ
      (fun q ↦ radialConormal u q.val)
      (fun Y' hY' q Z ↦ by
        have h := radialConormal_dual_gauss hu hY' q Z
        rwa [one_mul] at h) Y hY p X
  · intro p X
    rw [trace_pullbackCovariantDerivative_difference Φ covΩ covBarΩ p X]
    let q : Ω := Φ p
    let Z : TangentSpace (𝓡 n) q := mfderiv (𝓡 n) (𝓡 n) Φ p X
    let e := (cyOpenVec q).toLinearEquiv
    have hdiff : ((covΩ.difference covBarΩ q).flip Z).toLinearMap =
        e.symm.conj (((primalOneForm u q.val).flip (cyOpenVec q Z) -
          (dualOneForm u q.val).flip (cyOpenVec q Z)).toLinearMap) := by
      refine LinearMap.ext fun v ↦ ?_
      change covΩ.difference covBarΩ q v Z =
        (cyOpenVec q).symm (primalOneForm u q.val (cyOpenVec q v) (cyOpenVec q Z) -
          dualOneForm u q.val (cyOpenVec q v) (cyOpenVec q Z))
      rw [covΩ.difference_apply_eq_extend covBarΩ q v]
      simp only [sub_apply]
      apply (cyOpenVec q).injective
      rw [map_sub, cov₀.addOneForm_apply, cov₀.addOneForm_apply, add_apply, add_apply,
        map_add, map_add, FiberBundle.extend_apply_self, add_sub_add_left_eq_sub,
        openToVec_openOneForm, openToVec_openOneForm, openToVec_symm_apply_apply]
    rw [hdiff, LinearMap.trace_conj']
    exact trace_primalOneForm_sub_dualOneForm Ω.isOpen hu q.property (cyOpenVec q Z)

/-- The radial graph immersion `(radialImm u, radialConormal u, 1)` on
`WithMetric (blaschkeMetric Ω u hu)` is a hyperbolic affine sphere with curvature parameter `1`. -/
theorem isHyperbolicAffineSphere_radialPotential
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsChengYauPotential Ω.carrier u) :
    let g := blaschkeMetric Ω u hu
    IsHyperbolicAffineSphere n (fun p : WithMetric g ↦ radialImm u p.ofWithMetric.val)
      (fun p : WithMetric g ↦ radialConormal u p.ofWithMetric.val) 1 := by
  intro g
  have hf_sm : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) ∞
      (radialImm u ∘ (Subtype.val : Ω → _)) :=
    contMDiff_comp_subtype_val_of_contDiffOn (contDiffOn_radialImm hu)
  have hν_sm : ContMDiff (𝓡 n) 𝓘(ℝ, StrongDual ℝ (EuclideanSpace ℝ (Fin n) × ℝ)) ∞
      (radialConormal u ∘ (Subtype.val : Ω → _)) :=
    contMDiff_comp_subtype_val_of_contDiffOn (contDiffOn_radialConormal Ω.isOpen hu)
  have hdf : ∀ (p : WithMetric g) (X : TangentSpace (𝓡 n) p),
      mvfderiv (𝓡 n) (fun q : WithMetric g ↦ radialImm u q.ofWithMetric.val) p X =
        fderiv ℝ (radialImm u) p.ofWithMetric.val
          (cyOpenVec p.ofWithMetric (mfderiv (𝓡 n) (𝓡 n) WithMetric.ofWithMetric p X)) :=
    fun p X ↦ by
      change mvfderiv (𝓡 n) ((radialImm u ∘ Subtype.val) ∘ WithMetric.ofWithMetric) p X = _
      rw [WithMetric.mvfderiv_comp_ofWithMetric_apply, cyMvfderiv_comp_open]
  have hdν : ∀ (p : WithMetric g) (X : TangentSpace (𝓡 n) p),
      mvfderiv (𝓡 n) (fun q : WithMetric g ↦ radialConormal u q.ofWithMetric.val) p X =
        fderiv ℝ (radialConormal u) p.ofWithMetric.val
          (cyOpenVec p.ofWithMetric (mfderiv (𝓡 n) (𝓡 n) WithMetric.ofWithMetric p X)) :=
    fun p X ↦ by
      change mvfderiv (𝓡 n) ((radialConormal u ∘ Subtype.val) ∘ WithMetric.ofWithMetric) p X = _
      rw [WithMetric.mvfderiv_comp_ofWithMetric_apply, cyMvfderiv_comp_open]
  have hinner_eq : ∀ (p : WithMetric g) (X Y : TangentSpace (𝓡 n) p),
      inner ℝ X Y =
        (-u p.ofWithMetric.val)⁻¹ *
          ⟪fderiv ℝ (∇ u) p.ofWithMetric.val
              (cyOpenVec p.ofWithMetric (mfderiv (𝓡 n) (𝓡 n) WithMetric.ofWithMetric p X)),
            cyOpenVec p.ofWithMetric (mfderiv (𝓡 n) (𝓡 n) WithMetric.ofWithMetric p Y)⟫_ℝ :=
    fun p X Y ↦ by
      rw [WithMetric.inner_def]
      exact blaschkeMetric_inner Ω u hu p.ofWithMetric _ _
  have hν_f : ∀ p : WithMetric g, radialConormal u p.ofWithMetric.val
      ((1 : ℝ) • radialImm u p.ofWithMetric.val) = 1 := fun p ↦ by
    rw [one_smul]; exact radialConormal_radialImm hu p.ofWithMetric.property
  have hν_df : ∀ (p : WithMetric g) (X : TangentSpace (𝓡 n) p),
      radialConormal u p.ofWithMetric.val
        (mvfderiv (𝓡 n) (fun q : WithMetric g ↦ radialImm u q.ofWithMetric.val) p X) = 0 :=
    fun p X ↦ by
      rw [hdf]; exact radialConormal_fderiv_radialImm Ω.isOpen hu p.ofWithMetric.property _
  have hdν_f : ∀ (p : WithMetric g) (X : TangentSpace (𝓡 n) p),
      (mvfderiv (𝓡 n) (fun q : WithMetric g ↦ radialConormal u q.ofWithMetric.val) p X)
        ((1 : ℝ) • radialImm u p.ofWithMetric.val) = 0 := fun p X ↦ by
    rw [hdν, one_smul]
    exact fderiv_radialConormal_radialImm Ω.isOpen hu p.ofWithMetric.property _
  have hdν_df : ∀ (p : WithMetric g) (X Y : TangentSpace (𝓡 n) p),
      (mvfderiv (𝓡 n) (fun q : WithMetric g ↦ radialConormal u q.ofWithMetric.val) p X)
        (mvfderiv (𝓡 n) (fun q : WithMetric g ↦ radialImm u q.ofWithMetric.val) p Y) =
        -inner ℝ X Y := fun p X Y ↦ by
    rw [hdf, hdν, hinner_eq, fderiv_radialConormal_fderiv_radialImm Ω.isOpen hu
        p.ofWithMetric.property]
  refine ⟨zero_lt_one, hf_sm.comp WithMetric.contMDiff_ofWithMetric,
    hν_sm.comp WithMetric.contMDiff_ofWithMetric,
    fun p X₁ X₂ h ↦ by
      have h0 := hdν_df p (X₁ - X₂) (X₁ - X₂)
      rw [map_sub, map_sub, h, sub_self, map_zero] at h0
      exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp (by linarith)),
    fun p ↦ ?_, hν_df, hν_f, hdν_df, hdν_f, radialPotential_exists_connections hu⟩
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, eq_bot_iff, eq_top_iff]
  refine ⟨fun v ⟨⟨X, hX⟩, hspan⟩ ↦ ?_, fun ⟨w, c⟩ _ ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hspan
    have h0 : radialConormal u p.ofWithMetric.val (a • ((1 : ℝ) • radialImm u p.ofWithMetric.val)) =
        0 := by
      rw [← hX]; exact hν_df p X
    rw [map_smul, hν_f p, smul_eq_mul, mul_one] at h0
    simp [h0]
  · let z : EuclideanSpace ℝ (Fin n) := (-u p.ofWithMetric.val) • (w - c • p.ofWithMetric.val)
    let X : TangentSpace (𝓡 n) p :=
      mfderiv (𝓡 n) (𝓡 n) (WithMetric.toWithMetric g) p.ofWithMetric
        ((cyOpenVec p.ofWithMetric).symm z)
    have hX_vec :
        cyOpenVec p.ofWithMetric (mfderiv (𝓡 n) (𝓡 n) WithMetric.ofWithMetric p X) = z := by
      simp only [X]
      rw [WithMetric.mfderiv_ofWithMetric_apply, WithMetric.mfderiv_toWithMetric_apply,
        openToVec_symm_apply_apply]
    let a : ℝ := radialConormal u p.ofWithMetric.val (w, c)
    refine Submodule.mem_sup.mpr ⟨mvfderiv (𝓡 n) _ p X, ⟨X, rfl⟩,
      a • ((1 : ℝ) • radialImm u p.ofWithMetric.val),
      Submodule.mem_span_singleton.mpr ⟨a, rfl⟩, ?_⟩
    rw [hdf, hX_vec]
    exact radialImm_decomp_eq Ω.isOpen hu p.ofWithMetric.property w c

end RadialSphere

end TauCeti

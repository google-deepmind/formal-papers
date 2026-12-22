module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Connection
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Divergence
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.SMul
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Second
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Trace
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Coordinate Metrics, Christoffel Maps, and Curvature on Open Subsets of Normed Spaces

For an open subset `U : TopologicalSpace.Opens E` of a real normed vector space `E`, every tangent
fibre `TangentSpace 𝓘(ℝ, E) x` (`x : U`) is canonically identified with `E` via
`tangentSpaceCastModel 𝓘(ℝ, E) x`. This module develops the coordinate calculus of smooth
symmetric nondegenerate metrics of arbitrary semi-Riemannian signature, their Levi-Civita
connections, and their curvature and covariant-derivative tensors on `U`, together with a concrete
Lorentzian Poincaré upper half-plane benchmark of signature `(1, 1)` and non-zero curvature. All
declarations hold under standard Lean axioms.

## Main declarations

* `TopologicalSpace.Opens.constantField`, `TopologicalSpace.Opens.coordField`,
  `TopologicalSpace.Opens.mlieBracket_constantField`,
  `TopologicalSpace.Opens.mvfderiv_comp_subtype`
* `TopologicalSpace.Opens.openBilinField`, `TopologicalSpace.Opens.nondegenerateMetric`,
  `TopologicalSpace.Opens.signature_nondegenerateMetric`,
  `TopologicalSpace.Opens.instContMDiffCovariantDerivativeNondegenerateMetric`
* `TopologicalSpace.Opens.IsChristoffelOn`, `TopologicalSpace.Opens.leviCivita_constantField`,
  `TopologicalSpace.Opens.leviCivita_coordField`
* `TopologicalSpace.Opens.curvatureTensor_constantField`,
  `TopologicalSpace.Opens.curvatureTensor_constantField_of_contDiffOn`,
  `TopologicalSpace.Opens.derivBilinearTensor_constantField`,
  `TopologicalSpace.Opens.derivCurvatureTensor_constantField`
* `TopologicalSpace.Opens.poincareHalfPlane`, `TopologicalSpace.Opens.poincareHalfPlaneMetric`,
  `TopologicalSpace.Opens.signature_poincareHalfPlaneMetric`,
  `TopologicalSpace.Opens.isChristoffelOn_poincareHalfPlane`,
  `TopologicalSpace.Opens.curvatureTensor_poincareHalfPlane_ne_zero`

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer, 2018, Chapters 5 and 7.
* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Chapter 3.
* Absos Ali Shaikh, Haradhan Kundu, Musavvir Ali, Zafar Ahsan, *Curvature properties of a
  special type of pure radiation metrics*, arXiv:1703.10734 (2017) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Manifold Set TauCeti.Manifold VectorField
open scoped BigOperators ContDiff Manifold Topology

namespace TopologicalSpace.Opens

section Fields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Constant coordinate tangent vector field on an open subset `U : Opens E` with constant model
value `v : E`. -/
def constantField (U : Opens E) (v : E) (x : U) : TangentSpace 𝓘(ℝ, E) x :=
  (tangentSpaceCastModel 𝓘(ℝ, E) x).symm v

theorem constantField_def (U : Opens E) (v : E) :
    U.constantField v = fun x ↦ (tangentSpaceCastModel 𝓘(ℝ, E) x).symm v := by rfl

theorem constantField_apply (U : Opens E) (v : E) (x : U) :
    U.constantField v x = (tangentSpaceCastModel 𝓘(ℝ, E) x).symm v := by rfl

@[simp, grind =] theorem tangentSpaceCastModel_constantField (U : Opens E) (v : E) (x : U) :
    tangentSpaceCastModel 𝓘(ℝ, E) x (U.constantField v x) = v := by
  exact (tangentSpaceCastModel 𝓘(ℝ, E) x).apply_symm_apply v

@[simp] theorem constantField_tangentSpaceCastModel (U : Opens E) (x : U)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    U.constantField (tangentSpaceCastModel 𝓘(ℝ, E) x v) x = v := by
  exact (tangentSpaceCastModel 𝓘(ℝ, E) x).symm_apply_apply v

@[simp] theorem constantField_zero (U : Opens E) : U.constantField (0 : E) = 0 := by
  funext x; exact map_zero _

theorem constantField_add (U : Opens E) (u v : E) :
    U.constantField (u + v) = U.constantField u + U.constantField v := by
  funext x; exact map_add _ u v

theorem constantField_sub (U : Opens E) (u v : E) :
    U.constantField (u - v) = U.constantField u - U.constantField v := by
  funext x; exact map_sub _ u v

theorem constantField_neg (U : Opens E) (v : E) :
    U.constantField (-v) = -U.constantField v := by funext x; exact map_neg _ v

theorem constantField_smul (U : Opens E) (c : ℝ) (v : E) :
    U.constantField (c • v) = c • U.constantField v := by funext x; exact map_smul _ c v

private theorem eventually_symmL_trivializationAt_eq_constantField (U : Opens E) (x : U) :
    ∀ᶠ y in 𝓝 x, ∀ z : E,
      (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x).symmL ℝ y z =
        U.constantField z y := by
  filter_upwards [eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := 𝓘(ℝ, E)) x]
    with y hy z
  have h := hy z
  rw [TangentBundle.symmL_model_space] at h
  have h2 : tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) y (U.constantField z y) = (1 : E →L[ℝ] E) z := by
    rw [constantField_apply, tangentSpaceOpenEquiv_apply]; rfl
  exact (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) y).injective (h.trans h2.symm)

private theorem eventually_trivializationAt_snd_eq_cast (U : Opens E) (x : U) :
    ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace 𝓘(ℝ, E) y,
      (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x ⟨y, v⟩).2 =
        tangentSpaceCastModel 𝓘(ℝ, E) y v := by
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x
  filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ x),
    U.eventually_symmL_trivializationAt_eq_constantField x] with y hy hsymm v
  have h1 : e.symmL ℝ y (e.continuousLinearMapAt ℝ y v) = v := e.symmL_continuousLinearMapAt hy v
  rw [hsymm, Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply] at h1
  simpa [constantField_apply, hy] using congrArg (tangentSpaceCastModel 𝓘(ℝ, E) y) h1

private theorem contMDiffAt_section_iff_cast (U : Opens E) {n : ℕ∞ω}
    {σ : Π y : U, TangentSpace 𝓘(ℝ, E) y} {x : U} :
    CMDiffAt n (T% σ) x ↔
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) n (fun y : U ↦ tangentSpaceCastModel 𝓘(ℝ, E) y (σ y)) x :=
  (Bundle.contMDiffAt_section_iff x).trans <| Filter.EventuallyEq.contMDiffAt_iff <|
    (U.eventually_trivializationAt_snd_eq_cast x).mono fun _ hy ↦ hy _

private theorem mdifferentiableAt_section_iff_cast (U : Opens E)
    {σ : Π y : U, TangentSpace 𝓘(ℝ, E) y} {x : U} :
    MDiffAt (T% σ) x ↔ MDiffAt (fun y : U ↦ tangentSpaceCastModel 𝓘(ℝ, E) y (σ y)) x := by
  rw [mdifferentiableAt_section_iff]
  exact Filter.EventuallyEq.mdifferentiableAt_iff
    ((U.eventually_trivializationAt_snd_eq_cast x).mono fun _ hy ↦ hy _)

private theorem mpullback_const (U : Opens E) (v : E) :
    mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) Subtype.val
      (fun _ : E ↦ v : ∀ y : E, TangentSpace 𝓘(ℝ, E) y) = U.constantField v := by
  let A : ∀ y : E, TangentSpace 𝓘(ℝ, E) y := fun _ ↦ v
  change mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) Subtype.val A = U.constantField v
  funext x
  rw [mpullback_apply, TauCeti.Manifold.mfderiv_subtype_val (I := 𝓘(ℝ, E)) x,
    ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe,
    tangentSpaceOpenEquiv_symm_apply]
  rfl

/-- A constant coordinate vector field on `U : Opens E` is smooth as a tangent-bundle section. -/
theorem contMDiff_constantField (U : Opens E) (v : E) : CMDiff ∞ (T% (U.constantField v)) := by
  intro x; rw [U.contMDiffAt_section_iff_cast]; simpa using contMDiffAt_const (c := v)

/-- A constant coordinate vector field on `U : Opens E` is differentiable at every `x : U`. -/
theorem mdifferentiableAt_constantField (U : Opens E) (v : E) (x : U) :
    MDiffAt (T% (U.constantField v)) x :=
  (U.contMDiff_constantField v x).mdifferentiableAt (by simp)

/-- Constant coordinate vector fields on `U : Opens E` have vanishing manifold Lie bracket. -/
@[simp] theorem mlieBracket_constantField [CompleteSpace E] (U : Opens E) (u v : E) (x : U) :
    VectorField.mlieBracket 𝓘(ℝ, E) (U.constantField u) (U.constantField v) x = 0 := by
  rw [← U.mpullback_const u, ← U.mpullback_const v]
  have h := mpullback_mlieBracket (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (f := (Subtype.val : U → E))
    (V := fun _ : E ↦ u) (W := fun _ : E ↦ v)
    (((contMDiffAt_vectorSpace_iff_contDiffAt (n := 1)).2
      contDiffAt_const).mdifferentiableAt one_ne_zero)
    (((contMDiffAt_vectorSpace_iff_contDiffAt (n := 1)).2
      contDiffAt_const).mdifferentiableAt one_ne_zero)
    (contMDiff_subtypeVal (n := 2) x) (by simp)
  rw [← h]
  simp only [mpullback, mlieBracket_const_model_space, map_zero]

/-- Differentiating the restriction `φ ∘ Subtype.val` of an ambient map `φ : E → F` along a
constant coordinate field `U.constantField u` gives the Fréchet derivative `fderiv ℝ φ x.1 u`. -/
theorem mvfderiv_comp_subtype {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Opens E) {φ : E → F} {x : U} (hφ : DifferentiableAt ℝ φ x.val) (u : E) :
    mvfderiv 𝓘(ℝ, E) (φ ∘ Subtype.val) x (U.constantField u x) = fderiv ℝ φ x.val u := by
  rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt hφ
    (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero),
    TauCeti.Manifold.mvfderiv_subtype_val_apply]
  rfl

/-- Tangent vector field on `U : Opens E` with coordinate representation `V : E → E`. -/
def coordField (U : Opens E) (V : E → E) (x : U) : TangentSpace 𝓘(ℝ, E) x :=
  U.constantField (V x.val) x

theorem coordField_def (U : Opens E) (V : E → E) :
    U.coordField V = fun x ↦ U.constantField (V x.val) x := by rfl

@[simp, grind =] theorem coordField_apply (U : Opens E) (V : E → E) (x : U) :
    U.coordField V x = U.constantField (V x.val) x := by rfl

@[grind =] theorem tangentSpaceCastModel_coordField (U : Opens E) (V : E → E) (x : U) :
    tangentSpaceCastModel 𝓘(ℝ, E) x (U.coordField V x) = V x.val := by simp

/-- If `V : E → E` is smooth on `U`, its coordinate tangent field `U.coordField V` is smooth. -/
theorem contMDiff_coordField (U : Opens E) {V : E → E} (hV : ContDiffOn ℝ ∞ V U) :
    CMDiff ∞ (T% (U.coordField V)) := by
  intro x; rw [U.contMDiffAt_section_iff_cast]
  simpa [Function.comp_def] using
    (hV.contDiffAt (U.isOpen.mem_nhds x.property)).contMDiffAt.comp x (contMDiff_subtypeVal x)

/-- If `V : E → E` is differentiable at `x.1`, `U.coordField V` is differentiable at `x`. -/
theorem mdifferentiableAt_coordField (U : Opens E) {V : E → E} {x : U}
    (hV : DifferentiableAt ℝ V x.val) : MDiffAt (T% (U.coordField V)) x := by
  rw [U.mdifferentiableAt_section_iff_cast]
  simpa [Function.comp_def] using
    hV.mdifferentiableAt.comp x (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero)

private theorem coordField_eq_sum_finBasis [FiniteDimensional ℝ E] (U : Opens E) (V : E → E) :
    U.coordField V = ∑ i : Fin (Module.finrank ℝ E),
      ((fun z ↦ (Module.finBasis ℝ E).repr (V z) i) ∘ (Subtype.val : U → E)) •
        U.constantField (Module.finBasis ℝ E i) := by
  let b := Module.finBasis ℝ E
  funext x
  apply (tangentSpaceCastModel 𝓘(ℝ, E) x).injective
  simp only [coordField_apply, tangentSpaceCastModel_constantField, Finset.sum_apply,
    Pi.smul_apply', Function.comp_apply, map_sum, map_smul]
  exact (b.sum_repr (V x.val)).symm

end Fields

section Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Field of continuous bilinear forms on the tangent bundle of `U : Opens E` induced by an
ambient bilinear-form map `B : E → E →L[ℝ] E →L[ℝ] ℝ`. -/
def openBilinField (U : Opens E) (B : E → E →L[ℝ] E →L[ℝ] ℝ) (x : U) :
    TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ :=
  let e := tangentSpaceCastModel 𝓘(ℝ, E) x
  e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (B x.val)

theorem openBilinField_def (U : Opens E) (B : E → E →L[ℝ] E →L[ℝ] ℝ) :
    U.openBilinField B = fun x ↦
      let e := tangentSpaceCastModel 𝓘(ℝ, E) x
      e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (B x.val) := by rfl

@[simp, grind =] theorem openBilinField_apply (U : Opens E) (B : E → E →L[ℝ] E →L[ℝ] ℝ) (x : U)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    U.openBilinField B x v w =
      B x.val (tangentSpaceCastModel 𝓘(ℝ, E) x v) (tangentSpaceCastModel 𝓘(ℝ, E) x w) := by rfl

@[grind =] theorem openBilinField_constantField (U : Opens E) (B : E → E →L[ℝ] E →L[ℝ] ℝ) (x : U)
    (v w : E) :
    U.openBilinField B x (U.constantField v x) (U.constantField w x) = B x.val v w := by simp

private def ambientBilinField (B : E → E →L[ℝ] E →L[ℝ] ℝ) (y : E) :
    TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ :=
  let e := tangentSpaceCastModel 𝓘(ℝ, E) y
  e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (B y)

private theorem openBilinField_eq_restrict (U : Opens E) (B : E → E →L[ℝ] E →L[ℝ] ℝ) :
    U.openBilinField B = restrictOpenTangentSpaceBilinear (ambientBilinField B) U := by
  ext x v w
  rw [openBilinField_apply, restrictOpenTangentSpaceBilinear_apply]
  dsimp [ambientBilinField]
  rw [tangentSpaceOpenEquiv_apply, tangentSpaceOpenEquiv_apply]
  rfl

/-- Package a smooth family `G : E → E →L[ℝ] E →L[ℝ] ℝ` of symmetric nondegenerate bilinear forms
on `U : Opens E` into a `ContMDiffNondegenerateMetric` on the open submanifold `U`. -/
def nondegenerateMetric (U : Opens E) (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hG : ContDiffOn ℝ ∞ G U) (hsym : ∀ x ∈ U, (G x).toBilinForm.IsSymm)
    (hnd : ∀ x ∈ U, (G x).toBilinForm.Nondegenerate) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := U) where
  toContMDiffSection :=
    ⟨U.openBilinField G, fun x ↦ by
      rw [U.openBilinField_eq_restrict G]
      apply contMDiffAt_restrictOpenTangentSpaceBilinear
      rw [Bundle.contMDiffAt_section_iff]
      refine (hG.contDiffAt (U.isOpen.mem_nhds x.property)).contMDiffAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ ?_)
      have hyE : y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E) : E → Type _) x.val).baseSet := by
        simp
      ext u v
      simp only [hom_trivializationAt_apply, ← tangentBilinFormInCoordinates_def]
      rw [tangentBilinFormInCoordinates_apply x.val hyE,
        ← (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x.val).symmL_apply (R := ℝ) hyE,
        ← (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x.val).symmL_apply (R := ℝ) hyE,
        TangentBundle.symmL_model_space]
      rfl⟩
  symm x := ⟨fun v w ↦ (hsym x.val x.property).eq _ _⟩
  nondegenerate x := by
    convert (hnd x.val x.property).congr (tangentSpaceCastModel 𝓘(ℝ,
      E) x).symm.toLinearEquiv using 1
    ext v w; rfl

@[simp] theorem coe_nondegenerateMetric (U : Opens E) (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hG : ContDiffOn ℝ ∞ G U) (hsym : ∀ x ∈ U, (G x).toBilinForm.IsSymm)
    (hnd : ∀ x ∈ U, (G x).toBilinForm.Nondegenerate) :
    ⇑(U.nondegenerateMetric G hG hsym hnd) = U.openBilinField G := by rfl

@[grind =] theorem nondegenerateMetric_apply (U : Opens E) (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hG : ContDiffOn ℝ ∞ G U) (hsym : ∀ x ∈ U, (G x).toBilinForm.IsSymm)
    (hnd : ∀ x ∈ U, (G x).toBilinForm.Nondegenerate) (x : U) (v w : TangentSpace 𝓘(ℝ, E) x) :
    U.nondegenerateMetric G hG hsym hnd x v w =
      G x.val (tangentSpaceCastModel 𝓘(ℝ, E) x v) (tangentSpaceCastModel 𝓘(ℝ, E) x w) := by rfl

@[grind =] theorem nondegenerateMetric_constantField (U : Opens E) (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hG : ContDiffOn ℝ ∞ G U) (hsym : ∀ x ∈ U, (G x).toBilinForm.IsSymm)
    (hnd : ∀ x ∈ U, (G x).toBilinForm.Nondegenerate) (x : U) (v w : E) :
    U.nondegenerateMetric G hG hsym hnd x (U.constantField v x) (U.constantField w x) =
      G x.val v w := by simp

/-- The signature of `U.nondegenerateMetric G hG hsym hnd` at `x : U` equals the signature pair
`(sigPos, sigNeg)` of the quadratic form associated to `G x.1` on `E`. -/
theorem signature_nondegenerateMetric (U : Opens E) (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hG : ContDiffOn ℝ ∞ G U) (hsym : ∀ x ∈ U, (G x).toBilinForm.IsSymm)
    (hnd : ∀ x ∈ U, (G x).toBilinForm.Nondegenerate) (x : U) :
    (U.nondegenerateMetric G hG hsym hnd).signature x =
      (sigPos (G x.val).toBilinForm.toQuadraticMap,
        sigNeg (G x.val).toBilinForm.toQuadraticMap) := by
  let g := U.nondegenerateMetric G hG hsym hnd
  have hequiv : QuadraticMap.Equivalent (g x).toBilinForm.toQuadraticMap
      (G x.val).toBilinForm.toQuadraticMap :=
    ⟨{ toLinearEquiv := (tangentSpaceCastModel 𝓘(ℝ, E) x).toLinearEquiv
       map_app' := fun v ↦ by simp [g] }⟩
  exact Prod.ext ((g.signature_fst x).trans hequiv.sigPos_eq)
    ((g.signature_snd x).trans hequiv.sigNeg_eq)

/-- Smoothness (`C^∞`) of the Levi-Civita connection of `U.nondegenerateMetric G hG hsym hnd`. -/
instance instContMDiffCovariantDerivativeNondegenerateMetric [FiniteDimensional ℝ E]
    (U : Opens E) (G : E → E →L[ℝ] E →L[ℝ] ℝ) (hG : ContDiffOn ℝ ∞ G U)
    (hsym : ∀ x ∈ U, (G x).toBilinForm.IsSymm)
    (hnd : ∀ x ∈ U, (G x).toBilinForm.Nondegenerate) :
    ContMDiffCovariantDerivative (U.nondegenerateMetric G hG hsym hnd).leviCivitaConnection ∞ :=
  (U.nondegenerateMetric G hG hsym hnd).isLeviCivitaConnection_leviCivitaConnection
    |>.contMDiffCovariantDerivative le_rfl

end Metric

section ConnectionAndCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `U.IsChristoffelOn G Γ` states that `Γ : E → E →L[ℝ] E →L[ℝ] E` is symmetric in its two
vector arguments on `U` and satisfies the coordinate Koszul identity for `G` at every point of
`U`, expressed via scalar directional derivatives `fderiv ℝ (fun z ↦ G z a b) x c`. -/
def IsChristoffelOn (U : Opens E) (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (Γ : E → E →L[ℝ] E →L[ℝ] E) : Prop :=
  (∀ x ∈ U, ∀ u v, Γ x u v = Γ x v u) ∧
    ∀ x ∈ U, ∀ u v w, 2 * G x (Γ x u v) w =
      fderiv ℝ (fun z ↦ G z v w) x u + fderiv ℝ (fun z ↦ G z u w) x v -
        fderiv ℝ (fun z ↦ G z u v) x w

theorem isChristoffelOn_def (U : Opens E) (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (Γ : E → E →L[ℝ] E →L[ℝ] E) :
    U.IsChristoffelOn G Γ = ((∀ x ∈ U, ∀ u v, Γ x u v = Γ x v u) ∧
      ∀ x ∈ U, ∀ u v w, 2 * G x (Γ x u v) w =
        fderiv ℝ (fun z ↦ G z v w) x u + fderiv ℝ (fun z ↦ G z u w) x v -
          fderiv ℝ (fun z ↦ G z u v) x w) := by rfl

@[simp, grind =] theorem isChristoffelOn_iff (U : Opens E) (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (Γ : E → E →L[ℝ] E →L[ℝ] E) :
    U.IsChristoffelOn G Γ ↔ (∀ x ∈ U, ∀ u v, Γ x u v = Γ x v u) ∧
      ∀ x ∈ U, ∀ u v w, 2 * G x (Γ x u v) w =
        fderiv ℝ (fun z ↦ G z v w) x u + fderiv ℝ (fun z ↦ G z u w) x v -
          fderiv ℝ (fun z ↦ G z u v) x w := by rfl

private theorem differentiableAt_entry {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Opens E} {A : E → E →L[ℝ] E →L[ℝ] F} (hA : ContDiffOn ℝ ∞ A U) (x : U) (a b : E) :
    DifferentiableAt ℝ (fun z ↦ A z a b) x.val :=
  (ContinuousLinearMap.apply ℝ F b).differentiableAt.comp x.val
    ((ContinuousLinearMap.apply ℝ (E →L[ℝ] F) a).differentiableAt.comp x.val
      ((hA.contDiffAt (U.isOpen.mem_nhds x.property)).differentiableAt (by simp)))

variable [FiniteDimensional ℝ E]

/-- On an open subset `U : Opens E`, the Levi-Civita connection of `U.nondegenerateMetric`
differentiates a constant coordinate field `U.constantField v` in direction `U.constantField u x`
to `U.constantField (Γ x.1 u v) x` whenever `U.IsChristoffelOn G Γ` holds. -/
theorem leviCivita_constantField (U : Opens E) {G : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hG : ContDiffOn ℝ ∞ G U) (hsym : ∀ x ∈ U, (G x).toBilinForm.IsSymm)
    (hnd : ∀ x ∈ U, (G x).toBilinForm.Nondegenerate) {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (hΓ : U.IsChristoffelOn G Γ) (x : U) (u v : E) :
    (U.nondegenerateMetric G hG hsym hnd).leviCivitaConnection
        (U.constantField v) x (U.constantField u x) =
      U.constantField (Γ x.val u v) x := by
  let g := U.nondegenerateMetric G hG hsym hnd
  apply (g.flat x).injective
  ext w'
  let w := tangentSpaceCastModel 𝓘(ℝ, E) x w'
  rw [g.flat_apply_apply, g.flat_apply_apply, ← U.constantField_tangentSpaceCastModel x w']
  have hkos := g.two_apply_leviCivitaConnection_eq_koszul
    (U.mdifferentiableAt_constantField u x) (U.mdifferentiableAt_constantField v x)
    (U.mdifferentiableAt_constantField w x)
  rw [g.koszul_apply] at hkos
  simp only [mlieBracket_constantField, map_zero, zero_apply, add_zero, sub_zero] at hkos
  have hvw : (fun y : U ↦ g y (U.constantField v y) (U.constantField w y)) =
      (fun z ↦ G z v w) ∘ Subtype.val := by funext y; simp [g]
  have hwu : (fun y : U ↦ g y (U.constantField w y) (U.constantField u y)) =
      (fun z ↦ G z u w) ∘ Subtype.val := by funext y; rw [g.apply_comm]; simp [g]
  have huv : (fun y : U ↦ g y (U.constantField u y) (U.constantField v y)) =
      (fun z ↦ G z u v) ∘ Subtype.val := by funext y; simp [g]
  rw [hvw, hwu, huv, U.mvfderiv_comp_subtype (differentiableAt_entry hG x v w) u,
    U.mvfderiv_comp_subtype (differentiableAt_entry hG x u w) v,
    U.mvfderiv_comp_subtype (differentiableAt_entry hG x u v) w,
      ← hΓ.2 x.val x.property u v w] at hkos
  have hΓg : g x (U.constantField (Γ x.val u v) x) (U.constantField w x) =
    G x.val (Γ x.val u v) w := by
    simp [g]
  linarith

/-- On `U : Opens E`, the Levi-Civita connection differentiates a coordinate vector field
`U.coordField V` (for `V : E → E` differentiable at `x.1`) along `U.constantField u x` via
`fderiv ℝ V x.1 u + Γ x.1 u (V x.1)`. -/
theorem leviCivita_coordField (U : Opens E) {G : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hG : ContDiffOn ℝ ∞ G U) (hsym : ∀ x ∈ U, (G x).toBilinForm.IsSymm)
    (hnd : ∀ x ∈ U, (G x).toBilinForm.Nondegenerate) {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (hΓ : U.IsChristoffelOn G Γ) {V : E → E} {x : U} (hV : DifferentiableAt ℝ V x.val) (u : E) :
    (U.nondegenerateMetric G hG hsym hnd).leviCivitaConnection
        (U.coordField V) x (U.constantField u x) =
      U.constantField (fderiv ℝ V x.val u + Γ x.val u (V x.val)) x := by
  let g := U.nondegenerateMetric G hG hsym hnd
  let b := Module.finBasis ℝ E
  let ℓ : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ := fun i ↦ (b.coord i).toContinuousLinearMap
  rw [coordField_eq_sum_finBasis U V]
  have hmdiff : ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))),
      MDiffAt (T% (((fun z ↦ b.repr (V z) i) ∘ (Subtype.val : U → E)) •
        U.constantField (b i))) x := fun i _ ↦
    (((ℓ i).differentiableAt.comp x.val hV).mdifferentiableAt.comp x
      (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero)).smul_section
      (U.mdifferentiableAt_constantField (b i) x)
  rw [g.leviCivitaConnection.isCovariantDerivativeOnUniv.sum hmdiff (Set.mem_univ x), sum_apply]
  apply (tangentSpaceCastModel 𝓘(ℝ, E) x).injective
  rw [tangentSpaceCastModel_constantField, map_sum]
  have hterm : ∀ i : Fin (Module.finrank ℝ E),
      tangentSpaceCastModel 𝓘(ℝ, E) x (g.leviCivitaConnection
        (((fun z ↦ b.repr (V z) i) ∘ (Subtype.val : U → E)) • U.constantField (b i))
        x (U.constantField u x)) =
      b.repr (fderiv ℝ V x.val u) i • b i + b.repr (V x.val) i • Γ x.val u (b i) := fun i ↦ by
    have hfi : DifferentiableAt ℝ (ℓ i ∘ V) x.val := (ℓ i).differentiableAt.comp x.val hV
    have hf_mdiff : MDiffAt ((ℓ i ∘ V) ∘ (Subtype.val : U → E)) x :=
      hfi.mdifferentiableAt.comp x (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero)
    change tangentSpaceCastModel 𝓘(ℝ, E) x (g.leviCivitaConnection
      (((ℓ i ∘ V) ∘ (Subtype.val : U → E)) • U.constantField (b i)) x (U.constantField u x)) = _
    rw [g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz_apply
      (U.mdifferentiableAt_constantField (b i) x) hf_mdiff (U.constantField u x) (Set.mem_univ x),
      U.mvfderiv_comp_subtype hfi u, fderiv_comp x.val (ℓ i).differentiableAt hV, (ℓ i).fderiv,
      ContinuousLinearMap.comp_apply, U.leviCivita_constantField hG hsym hnd hΓ x u (b i),
      map_add, map_smul, map_smul, tangentSpaceCastModel_constantField,
      tangentSpaceCastModel_constantField]
    exact add_comm _ _
  simp_rw [hterm, Finset.sum_add_distrib]
  have hsum2 : ∑ i, b.repr (V x.val) i • Γ x.val u (b i) = Γ x.val u (V x.val) := by
    simp_rw [← map_smul (Γ x.val u)]; rw [← map_sum (Γ x.val u), b.sum_repr]
  rw [b.sum_repr, hsum2]

/-- Coordinate formula for the `(1, 3)` Riemann curvature tensor of `U.nondegenerateMetric` on
constant coordinate vector fields, assuming directional differentiability of `z ↦ Γ z a b` at
`x.1`. -/
theorem curvatureTensor_constantField (U : Opens E) {G : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hG : ContDiffOn ℝ ∞ G U) (hsym : ∀ x ∈ U, (G x).toBilinForm.IsSymm)
    (hnd : ∀ x ∈ U, (G x).toBilinForm.Nondegenerate) {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (hΓ : U.IsChristoffelOn G Γ) {x : U}
    (hΓ_diff : ∀ a b, DifferentiableAt ℝ (fun z ↦ Γ z a b) x.val) (u v w : E) :
    (U.nondegenerateMetric G hG hsym hnd).leviCivitaConnection.curvatureTensor x
        (U.constantField u x) (U.constantField v x) (U.constantField w x) =
      U.constantField (fderiv ℝ (fun z ↦ Γ z v w) x.val u - fderiv ℝ (fun z ↦ Γ z u w) x.val v +
        Γ x.val u (Γ x.val v w) - Γ x.val v (Γ x.val u w)) x := by
  let g := U.nondegenerateMetric G hG hsym hnd
  rw [g.leviCivitaConnection.curvatureTensor_apply x
    (U.contMDiff_constantField u) (U.contMDiff_constantField v) (U.contMDiff_constantField w),
    g.leviCivitaConnection.curvatureOperator_apply, mlieBracket_constantField, map_zero, sub_zero]
  have hvw : (fun y : U ↦ g.leviCivitaConnection (U.constantField w) y (U.constantField v y)) =
      U.coordField (fun z ↦ Γ z v w) :=
    funext fun y ↦ U.leviCivita_constantField hG hsym hnd hΓ y v w
  have huw : (fun y : U ↦ g.leviCivitaConnection (U.constantField w) y (U.constantField u y)) =
      U.coordField (fun z ↦ Γ z u w) :=
    funext fun y ↦ U.leviCivita_constantField hG hsym hnd hΓ y u w
  rw [hvw, huw, U.leviCivita_coordField hG hsym hnd hΓ (hΓ_diff v w) u,
    U.leviCivita_coordField hG hsym hnd hΓ (hΓ_diff u w) v]
  apply (tangentSpaceCastModel 𝓘(ℝ, E) x).injective
  simp only [map_sub, tangentSpaceCastModel_constantField]; abel

/-- Coordinate formula for the `(1, 3)` Riemann curvature tensor of `U.nondegenerateMetric` on
constant coordinate vector fields when `Γ` is smooth on `U`. -/
theorem curvatureTensor_constantField_of_contDiffOn (U : Opens E) {G : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hG : ContDiffOn ℝ ∞ G U) (hsym : ∀ x ∈ U, (G x).toBilinForm.IsSymm)
    (hnd : ∀ x ∈ U, (G x).toBilinForm.Nondegenerate) {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (hΓ : U.IsChristoffelOn G Γ) (hΓ_smooth : ContDiffOn ℝ ∞ Γ U) (x : U) (u v w : E) :
    (U.nondegenerateMetric G hG hsym hnd).leviCivitaConnection.curvatureTensor x
        (U.constantField u x) (U.constantField v x) (U.constantField w x) =
      U.constantField (fderiv ℝ (fun z ↦ Γ z v w) x.val u - fderiv ℝ (fun z ↦ Γ z u w) x.val v +
        Γ x.val u (Γ x.val v w) - Γ x.val v (Γ x.val u w)) x :=
  U.curvatureTensor_constantField hG hsym hnd hΓ (differentiableAt_entry hΓ_smooth x) u v w

private theorem mdifferentiableAt_openBilinField_pair (U : Opens E)
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {x : U}
    (hB : ∀ a b, DifferentiableAt ℝ (fun z ↦ B z a b) x.val)
    {σ τ : Π y : U, TangentSpace 𝓘(ℝ, E) y} (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    MDiffAt (fun y : U ↦ U.openBilinField B y (σ y) (τ y)) x := by
  let e := Module.finBasis ℝ E
  let ℓ : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ := fun i ↦ (e.coord i).toContinuousLinearMap
  have hσc := (U.mdifferentiableAt_section_iff_cast).mp hσ
  have hτc := (U.mdifferentiableAt_section_iff_cast).mp hτ
  have heq : (fun y : U ↦ U.openBilinField B y (σ y) (τ y)) =
      ∑ i, ∑ j, fun y : U ↦ ℓ i (tangentSpaceCastModel 𝓘(ℝ, E) y (σ y)) *
        (ℓ j (tangentSpaceCastModel 𝓘(ℝ, E) y (τ y)) * B y.val (e i) (e j)) := by
    funext y
    let u₁ := tangentSpaceCastModel 𝓘(ℝ, E) y (σ y)
    let u₂ := tangentSpaceCastModel 𝓘(ℝ, E) y (τ y)
    have h1 : B y.val u₁ u₂ = ∑ i, e.repr u₁ i * B y.val (e i) u₂ := by
      conv_lhs => rw [← e.sum_repr u₁]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
    have h2 : ∀ i, B y.val (e i) u₂ = ∑ j, e.repr u₂ j * B y.val (e i) (e j) := fun i ↦ by
      conv_lhs => rw [← e.sum_repr u₂]; simp only [map_sum, map_smul, smul_eq_mul]
    simp only [openBilinField_apply, Finset.sum_apply]; change B y.val u₁ u₂ = _; rw [h1]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [h2 i, Finset.mul_sum]; rfl
  rw [heq]
  refine MDifferentiableAt.sum fun i _ ↦ MDifferentiableAt.sum fun j _ ↦ ?_
  exact ((ℓ i).differentiableAt.mdifferentiableAt.comp x hσc).mul
    (((ℓ j).differentiableAt.mdifferentiableAt.comp x hτc).mul
      ((hB (e i) (e j)).mdifferentiableAt.comp x
        (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero)))

/-- Coordinate formula for the covariant derivative `∇_u B(v, w)` of an open bilinear tensor field
`U.openBilinField B` with respect to the Levi-Civita connection of `U.nondegenerateMetric`. -/
theorem derivBilinearTensor_constantField (U : Opens E) {G : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hG : ContDiffOn ℝ ∞ G U) (hsym : ∀ x ∈ U, (G x).toBilinForm.IsSymm)
    (hnd : ∀ x ∈ U, (G x).toBilinForm.Nondegenerate) {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (hΓ : U.IsChristoffelOn G Γ) {B : E → E →L[ℝ] E →L[ℝ] ℝ} {x : U}
    (hB : ∀ a b, DifferentiableAt ℝ (fun z ↦ B z a b) x.val) (u v w : E) :
    (U.nondegenerateMetric G hG hsym hnd).leviCivitaConnection.derivBilinearTensor
        (U.openBilinField B) x (U.constantField v x) (U.constantField w x) (U.constantField u x) =
      fderiv ℝ (fun z ↦ B z v w) x.val u - B x.val (Γ x.val u v) w - B x.val v (Γ x.val u w) := by
  let g := U.nondegenerateMetric G hG hsym hnd
  rw [g.leviCivitaConnection.derivBilinearTensor_apply
    (fun _ _ hσ hτ ↦ U.mdifferentiableAt_openBilinField_pair hB hσ hτ)
    (U.mdifferentiableAt_constantField v x) (U.mdifferentiableAt_constantField w x)
    (U.constantField u x)]
  have hpair : (fun y : U ↦ U.openBilinField B y (U.constantField v y) (U.constantField w y)) =
      (fun z ↦ B z v w) ∘ Subtype.val := by funext y; simp
  rw [hpair, U.mvfderiv_comp_subtype (hB v w) u, U.leviCivita_constantField hG hsym hnd hΓ x u v,
    U.leviCivita_constantField hG hsym hnd hΓ x u w]
  simp

/-- Coordinate formula for the covariant derivative `(∇_u R)(v, w) s` of the Riemann curvature
tensor of `U.nondegenerateMetric`, given a coordinate representation `R₀` of the curvature tensor
on `U`. -/
theorem derivCurvatureTensor_constantField (U : Opens E) {G : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hG : ContDiffOn ℝ ∞ G U) (hsym : ∀ x ∈ U, (G x).toBilinForm.IsSymm)
    (hnd : ∀ x ∈ U, (G x).toBilinForm.Nondegenerate) {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (hΓ : U.IsChristoffelOn G Γ) {R₀ : E → E → E → E → E}
    (hR₀ : ∀ y : U, ∀ a b c,
      (U.nondegenerateMetric G hG hsym hnd).leviCivitaConnection.curvatureTensor y
        (U.constantField a y) (U.constantField b y) (U.constantField c y) =
        U.constantField (R₀ y.val a b c) y)
    {x : U} {v w s : E} (hR₀_diff : DifferentiableAt ℝ (fun z ↦ R₀ z v w s) x.val) (u : E) :
    (U.nondegenerateMetric G hG hsym hnd).leviCivitaConnection.derivCurvatureTensor
        (U.nondegenerateMetric G hG hsym hnd).leviCivitaConnection x
        (U.constantField u x) (U.constantField v x) (U.constantField w x) (U.constantField s x) =
      U.constantField (fderiv ℝ (fun z ↦ R₀ z v w s) x.val u + Γ x.val u (R₀ x.val v w s) -
        R₀ x.val (Γ x.val u v) w s - R₀ x.val v (Γ x.val u w) s -
          R₀ x.val v w (Γ x.val u s)) x := by
  let g := U.nondegenerateMetric G hG hsym hnd
  let cov := g.leviCivitaConnection
  rw [cov.derivCurvatureTensor_apply cov x (U.constantField u x)
    (U.contMDiff_constantField v) (U.contMDiff_constantField w) (U.contMDiff_constantField s)]
  have hop : cov.curvatureOperator (U.constantField v) (U.constantField w) (U.constantField s) =
      U.coordField (fun z ↦ R₀ z v w s) := funext fun y ↦ by
    rw [← cov.curvatureTensor_apply y (U.contMDiff_constantField v)
      (U.contMDiff_constantField w) (U.contMDiff_constantField s), hR₀ y v w s, coordField_apply]
  rw [hop, U.leviCivita_coordField hG hsym hnd hΓ hR₀_diff u,
    U.leviCivita_constantField hG hsym hnd hΓ x u v,
    U.leviCivita_constantField hG hsym hnd hΓ x u w,
    U.leviCivita_constantField hG hsym hnd hΓ x u s,
    hR₀ x (Γ x.val u v) w s, hR₀ x v (Γ x.val u w) s, hR₀ x v w (Γ x.val u s)]
  apply (tangentSpaceCastModel 𝓘(ℝ, E) x).injective; simp

end ConnectionAndCurvature

section PoincareHalfPlane

private def minkowski2DBilin : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) -
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)

private def christoffel2DBase : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let π₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let π₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  ((ContinuousLinearMap.inl ℝ ℝ ℝ).postcomp (ℝ × ℝ)).comp (π₁.smulRight π₂ + π₂.smulRight π₁) +
    ((ContinuousLinearMap.inr ℝ ℝ ℝ).postcomp (ℝ × ℝ)).comp (π₁.smulRight π₁ + π₂.smulRight π₂)

/-- The open upper half-plane `{p : ℝ × ℝ | 0 < p.2}` as an open subset of `ℝ × ℝ`. -/
def poincareHalfPlane : Opens (ℝ × ℝ) :=
  ⟨{p : ℝ × ℝ | 0 < p.2}, isOpen_lt continuous_const continuous_snd⟩

@[simp, grind =] theorem mem_poincareHalfPlane_iff {p : ℝ × ℝ} :
    p ∈ poincareHalfPlane ↔ 0 < p.2 := by rfl

/-- Ambient bilinear-form family `(dx² - dy²) / y²` for the Lorentzian Poincaré half-plane. -/
def poincareHalfPlaneMetricVal (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  (p.2 ^ 2)⁻¹ • minkowski2DBilin

@[simp, grind =] theorem poincareHalfPlaneMetricVal_apply (p u v : ℝ × ℝ) :
    poincareHalfPlaneMetricVal p u v = (p.2 ^ 2)⁻¹ * (u.1 * v.1 - u.2 * v.2) := by
  simp [poincareHalfPlaneMetricVal, minkowski2DBilin]

private theorem contDiffOn_poincareHalfPlaneMetricVal :
    ContDiffOn ℝ ∞ poincareHalfPlaneMetricVal poincareHalfPlane :=
  ((contDiff_snd.contDiffOn.pow 2).inv fun _ hp ↦ pow_ne_zero 2 (ne_of_gt hp)).smul
    contDiffOn_const

private theorem isSymm_poincareHalfPlaneMetricVal (p : ℝ × ℝ) (_ : p ∈ poincareHalfPlane) :
    (poincareHalfPlaneMetricVal p).toBilinForm.IsSymm :=
  ⟨fun u v ↦ by
    simp only [ContinuousLinearMap.toBilinForm_apply, poincareHalfPlaneMetricVal_apply]; ring⟩

private theorem nondegenerate_poincareHalfPlaneMetricVal (p : ℝ × ℝ)
    (hp : p ∈ poincareHalfPlane) :
    (poincareHalfPlaneMetricVal p).toBilinForm.Nondegenerate := by
  have hp2 : (p.2 ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 (ne_of_gt hp))
  have hsep : ∀ u : ℝ × ℝ, (∀ v, poincareHalfPlaneMetricVal p u v = 0) → u = 0 := fun u hu ↦ by
    have h1 := hu (1, 0); have h2 := hu (0, 1)
    simp only [poincareHalfPlaneMetricVal_apply, mul_one, mul_zero, sub_zero, zero_sub, mul_neg,
      neg_eq_zero, mul_eq_zero] at h1 h2
    exact Prod.ext (h1.resolve_left hp2) (h2.resolve_left hp2)
  refine ⟨fun u hu ↦ hsep u hu, fun v hv ↦ hsep v fun u ↦ ?_⟩
  have hvu := (isSymm_poincareHalfPlaneMetricVal p hp).eq u v
  simpa only [ContinuousLinearMap.toBilinForm_apply] using hvu.symm.trans (hv u)

/-- The Lorentzian Poincaré half-plane metric `(dx² - dy²) / y²` packaged as a smooth
nondegenerate metric on `poincareHalfPlane`. -/
def poincareHalfPlaneMetric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := poincareHalfPlane) :=
  poincareHalfPlane.nondegenerateMetric poincareHalfPlaneMetricVal
    contDiffOn_poincareHalfPlaneMetricVal isSymm_poincareHalfPlaneMetricVal
    nondegenerate_poincareHalfPlaneMetricVal

/-- Smoothness (`C^∞`) of the Levi-Civita connection of `poincareHalfPlaneMetric`. -/
instance instContMDiffCovariantDerivativePoincareHalfPlaneMetric :
    ContMDiffCovariantDerivative poincareHalfPlaneMetric.leviCivitaConnection ∞ :=
  poincareHalfPlaneMetric.isLeviCivitaConnection_leviCivitaConnection
    |>.contMDiffCovariantDerivative le_rfl

/-- Christoffel bilinear map `Γ(p)(u, v) = -p.2⁻¹ • (u₁ v₂ + u₂ v₁, u₁ v₁ + u₂ v₂)` for the
Lorentzian Poincaré half-plane metric. -/
def poincareHalfPlaneChristoffel (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (-p.2⁻¹) • christoffel2DBase

@[simp, grind =] theorem poincareHalfPlaneChristoffel_apply (p u v : ℝ × ℝ) :
    poincareHalfPlaneChristoffel p u v =
      (-p.2⁻¹ * (u.1 * v.2 + u.2 * v.1), -p.2⁻¹ * (u.1 * v.1 + u.2 * v.2)) := by
  ext <;> simp [poincareHalfPlaneChristoffel, christoffel2DBase] <;> ring

private theorem contDiffOn_poincareHalfPlaneChristoffel :
    ContDiffOn ℝ ∞ poincareHalfPlaneChristoffel poincareHalfPlane :=
  (contDiff_snd.contDiffOn.inv fun _ hp ↦ ne_of_gt hp).neg.smul contDiffOn_const

private theorem fderiv_poincareHalfPlaneMetricVal {p : ℝ × ℝ} (hp : 0 < p.2) (u v w : ℝ × ℝ) :
    fderiv ℝ (fun z : ℝ × ℝ ↦ poincareHalfPlaneMetricVal z v w) p u =
      -2 * u.2 * (v.1 * w.1 - v.2 * w.2) / p.2 ^ 3 := by
  have hpow : HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹ * (v.1 * w.1 - v.2 * w.2))
      (-(2 * p.2 ^ (2 - 1)) / (p.2 ^ 2) ^ 2 * (v.1 * w.1 - v.2 * w.2)) p.2 :=
    ((hasDerivAt_pow 2 p.2).inv (pow_ne_zero 2 (ne_of_gt hp))).mul_const _
  have hf := hpow.comp_hasFDerivAt p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hfun : (fun z : ℝ × ℝ ↦ poincareHalfPlaneMetricVal z v w) =
      (fun t : ℝ ↦ (t ^ 2)⁻¹ * (v.1 * w.1 - v.2 * w.2)) ∘ Prod.snd := by funext z; simp
  rw [hfun, hf.fderiv]
  simp only [smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
  have hp0 : p.2 ≠ 0 := ne_of_gt hp
  field_simp [hp0]; ring

/-- The Lorentzian Poincaré half-plane Christoffel map satisfies `IsChristoffelOn` on
`poincareHalfPlane`. -/
theorem isChristoffelOn_poincareHalfPlane :
    poincareHalfPlane.IsChristoffelOn
      poincareHalfPlaneMetricVal poincareHalfPlaneChristoffel := by
  refine ⟨fun p _ u v ↦ ?_, fun p hp u v w ↦ ?_⟩
  · ext <;> simp only [poincareHalfPlaneChristoffel_apply] <;> ring
  · rw [fderiv_poincareHalfPlaneMetricVal hp u v w, fderiv_poincareHalfPlaneMetricVal hp v u w,
      fderiv_poincareHalfPlaneMetricVal hp w u v, poincareHalfPlaneMetricVal_apply,
      poincareHalfPlaneChristoffel_apply]
    have hp0 : p.2 ≠ 0 := ne_of_gt hp
    field_simp [hp0]; ring

/-- The Lorentzian Poincaré half-plane metric has signature `(1, 1)` at every point. -/
theorem signature_poincareHalfPlaneMetric (x : poincareHalfPlane) :
    poincareHalfPlaneMetric.signature x = (1, 1) := by
  rw [poincareHalfPlaneMetric, signature_nondegenerateMetric]
  have hp0 : x.val.2 ≠ 0 := ne_of_gt x.property
  let w : Fin 2 → ℝ := ![1, -1]
  have hequiv : QuadraticMap.Equivalent
      (poincareHalfPlaneMetricVal x.val).toBilinForm.toQuadraticMap
      (QuadraticMap.weightedSumSquares ℝ w) := by
    refine ⟨{ toLinearEquiv :=
                { toFun := fun u ↦ ![u.1 / x.val.2, u.2 / x.val.2]
                  invFun := fun f ↦ (x.val.2 * f 0, x.val.2 * f 1)
                  map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [add_div]
                  map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_div_assoc]
                  left_inv := fun _ ↦ by ext <;> simp [mul_div_cancel₀ _ hp0]
                  right_inv := fun _ ↦ by
                    ext i; fin_cases i <;> simp [mul_div_cancel_left₀ _ hp0] }
              map_app' := fun u ↦ ?_ }⟩
    simp only [LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply,
      poincareHalfPlaneMetricVal_apply, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, w, smul_eq_mul]
    field_simp [hp0]; ring
  rw [hequiv.sigPos_eq, hequiv.sigNeg_eq,
    QuadraticForm.sigPos_weightedSumSquares, QuadraticForm.sigNeg_weightedSumSquares]
  have hpos : {i : Fin 2 | 0 < w i} = {(0 : Fin 2)} := by ext i; fin_cases i <;> simp [w]
  have hneg : {i : Fin 2 | w i < 0} = {(1 : Fin 2)} := by ext i; fin_cases i <;> simp [w]
  simp [hpos, hneg]

/-- The `(1, 3)` Riemann curvature tensor of `poincareHalfPlaneMetric` is non-zero at every point
of `poincareHalfPlane` (evaluating `R(e₁, e₂) e₂ = (-y⁻², 0)`). -/
theorem curvatureTensor_poincareHalfPlane_ne_zero (x : poincareHalfPlane) :
    poincareHalfPlaneMetric.leviCivitaConnection.curvatureTensor x
        (poincareHalfPlane.constantField (1, 0) x) (poincareHalfPlane.constantField (0, 1) x)
        (poincareHalfPlane.constantField (0, 1) x) ≠ 0 := by
  have hR : poincareHalfPlaneMetric.leviCivitaConnection.curvatureTensor x
      (poincareHalfPlane.constantField (1, 0) x) (poincareHalfPlane.constantField (0, 1) x)
      (poincareHalfPlane.constantField (0, 1) x) = _ :=
    poincareHalfPlane.curvatureTensor_constantField_of_contDiffOn
      contDiffOn_poincareHalfPlaneMetricVal isSymm_poincareHalfPlaneMetricVal
      nondegenerate_poincareHalfPlaneMetricVal isChristoffelOn_poincareHalfPlane
      contDiffOn_poincareHalfPlaneChristoffel x (1, 0) (0, 1) (0, 1)
  rw [hR]; intro hzero
  have hcast := congrArg (Prod.fst ∘ tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) x) hzero
  simp only [Function.comp_apply, tangentSpaceCastModel_constantField, map_zero,
    Prod.fst_zero] at hcast
  have hp0 : x.val.2 ≠ 0 := ne_of_gt x.property
  have hinv := ((hasDerivAt_inv hp0).fun_neg).comp_hasFDerivAt x.val
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hd1 : fderiv ℝ (fun z : ℝ × ℝ ↦ poincareHalfPlaneChristoffel z (0, 1) (0, 1))
      x.val (1, 0) = (0, 0) := by
    have hfun : (fun z : ℝ × ℝ ↦ poincareHalfPlaneChristoffel z (0, 1) (0, 1)) =
        fun z : ℝ × ℝ ↦ ((0 : ℝ), ((fun t ↦ -t⁻¹) ∘ Prod.snd) z) := by funext z; simp
    rw [hfun, ((hasFDerivAt_const (0 : ℝ) x.val).prodMk hinv).fderiv]; simp
  have hd2 : fderiv ℝ (fun z : ℝ × ℝ ↦ poincareHalfPlaneChristoffel z (1, 0) (0, 1))
      x.val (0, 1) = (- -(x.val.2 ^ 2)⁻¹, 0) := by
    have hfun : (fun z : ℝ × ℝ ↦ poincareHalfPlaneChristoffel z (1, 0) (0, 1)) =
        fun z : ℝ × ℝ ↦ (((fun t ↦ -t⁻¹) ∘ Prod.snd) z, (0 : ℝ)) := by funext z; simp
    rw [hfun, (hinv.prodMk (hasFDerivAt_const (0 : ℝ) x.val)).fderiv]; simp
  rw [hd1, hd2] at hcast
  simp only [poincareHalfPlaneChristoffel_apply, mul_zero, mul_one, add_zero, zero_add,
    Prod.fst_sub, Prod.fst_add, neg_neg] at hcast
  field_simp [hp0] at hcast
  linarith [sq_pos_of_ne_zero hp0]

end PoincareHalfPlane

end TopologicalSpace.Opens

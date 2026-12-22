/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.WickMetric
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Geodesic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Coordinates
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence

import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Open-Chart Pseudo-Riemannian Calculus, Basis Signature, and Poincaré Half-Plane Witness

This module develops explicit coordinate calculus for smooth nondegenerate metrics on open subsets
`U : TopologicalSpace.Opens E` of finite-dimensional real normed spaces, connects pointwise
pseudo-orthonormal tangent frames on general smooth manifolds to Lorentzian signature `(n, 1)`,
and establishes a non-vacuous curved Lorentzian witness on the 2D Poincaré half-plane.

## Main declarations

- `TauCeti.Manifold.ContMDiffNondegenerateMetric.ofOpen`, `ofOpen_def`, `ofOpen_apply`,
  `ofOpenMatrix`, `ofOpenMatrix_apply`, `inCoordinates_open_apply`, `ofOpen_inCoordinates_eq`,
  `chartMetric_open_apply`, `ofOpen_chartMetric_eq`:
  smooth nondegenerate metrics on `U : Opens E` from smooth bilinear form or matrix fields.
- `PseudoRiemannian.openVectorField`, `openVectorField_def`, `openVectorField_apply`,
  `mdifferentiableAt_openVectorField`, `contMDiffAt_openVectorField`, `contMDiff_openVectorField`,
  `mvfderiv_open`, `mvfderiv_openScalar`, `mlieBracket_openVectorField`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.apply_lorentzGrad_open`, `eq_lorentzGrad_open_iff`:
  vector fields, differentials, Lie brackets, and Lorentzian gradients on `U : Opens E`.
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.christoffelMap_ofOpen_eq`,
  `christoffelMap_ofOpen_eq_of_koszul`, `leviCivitaConnection_openVectorField_eq`,
  `curvatureTensor_ofOpen_eq`, `lieDerivMetric_openVectorField_eq`,
  `isKillingField_openVectorField_iff`, `isPseudoGeodesicCurveOn_ofOpen_iff`:
  uniqueness of coordinate Christoffel maps, Levi-Civita derivative, curvature tensor,
  Lie derivative of the metric, Killing characterization, and geodesic ODE on `U : Opens E`.
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_eq_of_ortho_basis`,
  `signature_eq_lorentzian_of_basis`, `PseudoRiemannian.isLorentzianMetric_of_forall_basis`,
  `PseudoRiemannian.isLorentzianMetric_of_basis`:
  signature computation from a pseudo-orthonormal basis on general manifolds.
- `PseudoRiemannian.poincareHalfPlaneOpens`, `poincareHalfPlaneMatrix`,
  `poincareHalfPlaneMetric`, `isLorentzianMetric_poincareHalfPlaneMetric`,
  `isKillingField_poincareHalfPlaneMetric_coord0`,
  `not_isKillingField_poincareHalfPlaneMetric_coord1`,
  `curvatureTensor_poincareHalfPlaneMetric`, `scalarCurvature_poincareHalfPlaneMetric`:
  2D Lorentzian Poincaré half-plane witness with signature `(1, 1)`, Killing/non-Killing
  coordinate vector fields, and constant scalar curvature `-2`.

## References

* Konstantin Osetrin, Altair Filippov, Evgeny Osetrin, *Exact models of pure radiation in R^2
  gravity for spatially homogeneous Shapovalov spacetimes type II*, arXiv:2012.08470 (2020)
  (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set TopologicalSpace
  VectorField
open scoped BigOperators ContDiff Manifold Matrix Topology

noncomputable section

namespace PseudoRiemannian

open TauCeti.Manifold

/-! ### 1. Open-Submanifold Charts and Trivializations on `Opens E` -/

section OpenHelpers

variable {E : Type*} [NormedAddCommGroup E] {U : Opens E}

private theorem open_chartAt_source (x : U) : (chartAt E x).source = Set.univ := by
  ext y
  simp [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]

variable [NormedSpace ℝ E]

private theorem open_extChartAt_source (x : U) :
    (extChartAt 𝓘(ℝ, E) x).source = Set.univ := by
  rw [extChartAt_source, open_chartAt_source]

private theorem open_extChartAt_apply (x y : U) :
    extChartAt 𝓘(ℝ, E) x y = (y : E) := rfl

private theorem open_extChartAt_symm_coe (x : U) {z : E} (hz : z ∈ U) :
    ((extChartAt 𝓘(ℝ, E) x).symm z : E) = z :=
  Opens.coe_extChartAt_symm_apply U x (by rwa [Opens.extChartAt_opens_target])

private theorem open_extChartAt_symm_eq (x : U) {z : E} (hz : z ∈ U) :
    (extChartAt 𝓘(ℝ, E) x).symm z = ⟨z, hz⟩ :=
  Subtype.ext (open_extChartAt_symm_coe x hz)

private theorem open_tangentCoordChange_eq_id (x y z : U) :
    tangentCoordChange 𝓘(ℝ, E) x y z = ContinuousLinearMap.id ℝ E := by
  have hev : (extChartAt 𝓘(ℝ, E) y ∘ (extChartAt 𝓘(ℝ, E) x).symm) =ᶠ[𝓝 (z : E)] id := by
    filter_upwards [U.isOpen.mem_nhds z.property] with w hw
    simp only [Function.comp_apply, id_eq]
    exact open_extChartAt_symm_coe x hw
  rw [tangentCoordChange_def, ModelWithCorners.range_eq_univ 𝓘(ℝ, E), fderivWithin_univ,
    open_extChartAt_apply, hev.fderiv_eq]
  exact (hasFDerivAt_id (z : E)).fderiv

private theorem open_trivializationAt_baseSet (x : U) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet = Set.univ := by
  rw [TangentBundle.trivializationAt_baseSet, open_chartAt_source]

private theorem open_trivializationAt_symmL (x y : U) (v : E) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL ℝ y v = v := by
  have hy : y ∈ (chartAt E x).source := by rw [open_chartAt_source]; exact Set.mem_univ y
  rw [TangentBundle.symmL_trivializationAt_eq_core hy, tangentBundleCore_coordChange_achart]
  exact DFunLike.congr_fun (open_tangentCoordChange_eq_id x y y) v

private theorem open_trivializationAt_symm (x y : U) (v : E) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symm y v = v := by
  have hy : y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet := by
    rw [open_trivializationAt_baseSet]; exact Set.mem_univ y
  rw [← (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL_apply (R := ℝ) hy v]
  exact open_trivializationAt_symmL x y v

private theorem open_trivializationAt_continuousLinearMapAt (x y : U)
    (v : TangentSpace 𝓘(ℝ, E) y) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).continuousLinearMapAt ℝ y v = v := by
  have hy : y ∈ (chartAt E x).source := by rw [open_chartAt_source]; exact Set.mem_univ y
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hy,
    tangentBundleCore_coordChange_achart]
  exact DFunLike.congr_fun (open_tangentCoordChange_eq_id y x y) v

end OpenHelpers

end PseudoRiemannian

/-! ### 2. Smooth Nondegenerate Metrics on `Opens E` -/

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

open PseudoRiemannian

section OfOpen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Construct a smooth symmetric nondegenerate metric on an open subset `U : Opens E` from a
smooth field `G : E → E →L[ℝ] E →L[ℝ] ℝ` of symmetric nondegenerate continuous bilinear forms
on `E`. -/
@[expose] def ofOpen (U : Opens E) (G : E → E →L[ℝ] E →L[ℝ] ℝ) (hG : ContDiffOn ℝ ∞ G U)
    (hsym : ∀ x ∈ U, (G x).toBilinForm.IsSymm)
    (hnd : ∀ x ∈ U, (G x).toBilinForm.Nondegenerate) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := U) where
  toContMDiffSection :=
    ⟨fun x ↦ G (x : E), by
      intro x₀
      rw [contMDiffAt_hom_bundle]
      refine ⟨contMDiffAt_id, ?_⟩
      let G' : (y : U) → TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ :=
        fun y ↦ G (y : E)
      have heq : (fun y : U ↦ ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℝ, E))
          (E →L[ℝ] ℝ) (fun z : U ↦ TangentSpace 𝓘(ℝ, E) z →L[ℝ] ℝ) x₀ y x₀ y (G' y)) =
          fun y : U ↦ G (y : E) := by
        funext y
        ext u v
        have hy : y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet := by
          rw [open_trivializationAt_baseSet]; exact Set.mem_univ y
        have hy_triv : y ∈ (trivializationAt ℝ (Trivial U ℝ) x₀).baseSet := by simp
        rw [inCoordinates_apply_eq₂ hy hy hy_triv, open_trivializationAt_symm,
          open_trivializationAt_symm]
        simp [Trivial.eq_trivialization, G']
        rfl
      rw [heq]
      exact (hG.contDiffAt (U.isOpen.mem_nhds x₀.property)).contMDiffAt.comp x₀
        contMDiff_subtypeVal.contMDiffAt⟩
  symm x := hsym (x : E) x.property
  nondegenerate x := hnd (x : E) x.property

theorem ofOpen_def (U : Opens E) (G : E → E →L[ℝ] E →L[ℝ] ℝ) (hG : ContDiffOn ℝ ∞ G U)
    (hsym : ∀ x ∈ U, (G x).toBilinForm.IsSymm)
    (hnd : ∀ x ∈ U, (G x).toBilinForm.Nondegenerate) (x : U) :
    ofOpen U G hG hsym hnd x = G (x : E) := rfl

@[simp, grind =]
theorem ofOpen_apply (U : Opens E) (G : E → E →L[ℝ] E →L[ℝ] ℝ) (hG : ContDiffOn ℝ ∞ G U)
    (hsym : ∀ x ∈ U, (G x).toBilinForm.IsSymm)
    (hnd : ∀ x ∈ U, (G x).toBilinForm.Nondegenerate) (x : U)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    ofOpen U G hG hsym hnd x u v = G (x : E) u v := rfl

/-- In any tangent-bundle trivialization on `U : Opens E`, reading a metric `g` changes nothing. -/
theorem inCoordinates_open_apply {U : Opens E}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := U))
    (a x : U) (u v : E) : g.inCoordinates a x u v = g x u v := by
  have hx : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) a).baseSet := by
    rw [open_trivializationAt_baseSet]; exact Set.mem_univ x
  rw [g.inCoordinates_apply a hx, open_trivializationAt_symm, open_trivializationAt_symm]

theorem ofOpen_inCoordinates_eq (U : Opens E) (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hG : ContDiffOn ℝ ∞ G U) (hsym : ∀ x ∈ U, (G x).toBilinForm.IsSymm)
    (hnd : ∀ x ∈ U, (G x).toBilinForm.Nondegenerate) (a x : U) :
    (ofOpen U G hG hsym hnd).inCoordinates a x = G (x : E) := by
  ext u v; exact (ofOpen U G hG hsym hnd).inCoordinates_open_apply a x u v

/-- On `U : Opens E`, `g.chartMetric x₀ z` evaluates `g` at `⟨z, hz⟩` for all `z ∈ U`. -/
theorem chartMetric_open_apply {U : Opens E}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := U))
    (x₀ : U) {z : E} (hz : z ∈ U) (u v : E) :
    g.chartMetric x₀ z u v = g ⟨z, hz⟩ u v := by
  rw [g.chartMetric_def, open_extChartAt_symm_eq x₀ hz, g.inCoordinates_open_apply]

theorem ofOpen_chartMetric_eq (U : Opens E) (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hG : ContDiffOn ℝ ∞ G U) (hsym : ∀ x ∈ U, (G x).toBilinForm.IsSymm)
    (hnd : ∀ x ∈ U, (G x).toBilinForm.Nondegenerate) (x₀ : U) {z : E} (hz : z ∈ U) :
    (ofOpen U G hG hsym hnd).chartMetric x₀ z = G z := by
  ext u v; exact (ofOpen U G hG hsym hnd).chartMetric_open_apply x₀ hz u v

private theorem matrixBilinSum_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (u v : Fin d → ℝ) :
    (∑ i : Fin d, ∑ j : Fin d,
      M i j • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).smulRight
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j)) u v =
      ∑ i : Fin d, ∑ j : Fin d, M i j * u i * v j := by
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, mul_assoc]

private theorem matrixBilinSum_toBilinForm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    (∑ i : Fin d, ∑ j : Fin d,
      M i j • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).smulRight
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j)).toBilinForm =
      Matrix.toBilin' M := by
  refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply, matrixBilinSum_apply, Matrix.toBilin'_apply']
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Construct a smooth symmetric nondegenerate metric on an open subset `U : Opens (Fin d → ℝ)`
from a smooth matrix-valued field `Gmat` of symmetric invertible matrices. -/
@[expose] def ofOpenMatrix {d : ℕ} (U : Opens (Fin d → ℝ))
    (Gmat : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ Gmat x i j) U)
    (hsym : ∀ x ∈ U, (Gmat x).IsSymm) (hdet : ∀ x ∈ U, (Gmat x).det ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin d → ℝ)) (M := U) :=
  ofOpen U
    (fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
      Gmat x i j • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).smulRight
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j))
    (ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ (hG i j).smul contDiffOn_const)
    (fun x hx ↦ ⟨fun u v ↦ by
      simp only [ContinuousLinearMap.toBilinForm_apply, matrixBilinSum_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(hsym x hx).apply j i]
      ring⟩)
    (fun x hx ↦ by
      rw [matrixBilinSum_toBilinForm, Matrix.nondegenerate_toBilin'_iff,
        Matrix.nondegenerate_iff_det_ne_zero]
      exact hdet x hx)

@[simp, grind =]
theorem ofOpenMatrix_apply {d : ℕ} (U : Opens (Fin d → ℝ))
    (Gmat : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ Gmat x i j) U)
    (hsym : ∀ x ∈ U, (Gmat x).IsSymm) (hdet : ∀ x ∈ U, (Gmat x).det ≠ 0) (x : U)
    (u v : TangentSpace 𝓘(ℝ, Fin d → ℝ) x) :
    ofOpenMatrix U Gmat hG hsym hdet x u v =
      ∑ i : Fin d, ∑ j : Fin d, Gmat (x : Fin d → ℝ) i j * u i * v j := by
  simp only [ofOpenMatrix, ofOpen_apply]
  exact matrixBilinSum_apply (Gmat (x : Fin d → ℝ)) u v

theorem ofOpenMatrix_apply_basis {d : ℕ} (U : Opens (Fin d → ℝ))
    (Gmat : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ Gmat x i j) U)
    (hsym : ∀ x ∈ U, (Gmat x).IsSymm) (hdet : ∀ x ∈ U, (Gmat x).det ≠ 0) (x : U)
    (i j : Fin d) :
    ofOpenMatrix U Gmat hG hsym hdet x (Pi.single i 1) (Pi.single j 1) =
      Gmat (x : Fin d → ℝ) i j := by
  let ei : TangentSpace 𝓘(ℝ, Fin d → ℝ) x := Pi.single i 1
  let ej : TangentSpace 𝓘(ℝ, Fin d → ℝ) x := Pi.single j 1
  change ofOpenMatrix U Gmat hG hsym hdet x ei ej = Gmat (x : Fin d → ℝ) i j
  rw [ofOpenMatrix_apply]
  simp [ei, ej, Pi.single_apply]

end OfOpen

end TauCeti.Manifold.ContMDiffNondegenerateMetric

/-! ### 3. Vector Fields, Differentials, `lorentzGrad`, and Lie Brackets on `Opens E` -/

namespace PseudoRiemannian

open TauCeti.Manifold

section OpenVectorCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- View a vector-valued map `V : E → E` as a tangent vector field on an open subset
`U : Opens E`. -/
@[expose] def openVectorField (U : Opens E) (V : E → E) : Π x : U, TangentSpace 𝓘(ℝ, E) x :=
  fun x ↦ V (x : E)

theorem openVectorField_def (U : Opens E) (V : E → E) (x : U) :
    openVectorField U V x = V (x : E) := rfl

@[simp, grind =]
theorem openVectorField_apply (U : Opens E) (V : E → E) (x : U) :
    openVectorField U V x = V (x : E) := rfl

/-- `openVectorField U V` is manifold-differentiable at `x : U` whenever `V` is Fréchet
differentiable at `(x : E)`. -/
theorem mdifferentiableAt_openVectorField {U : Opens E} {V : E → E} {x : U}
    (hV : DifferentiableAt ℝ V (x : E)) : MDiffAt (T% (openVectorField U V)) x := by
  have hx : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet := by
    rw [open_trivializationAt_baseSet]; exact Set.mem_univ x
  rw [(trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).mdifferentiableAt_section_iff 𝓘(ℝ, E) _ hx]
  have heq : (fun y : U ↦ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x
      ⟨y, openVectorField U V y⟩).2) = fun y : U ↦ V (y : E) := by
    funext y
    have hy : y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet := by
      rw [open_trivializationAt_baseSet]; exact Set.mem_univ y
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hy]
    exact open_trivializationAt_continuousLinearMapAt x y (openVectorField U V y)
  rw [heq]
  exact hV.mdifferentiableAt.comp x (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero)

/-- `openVectorField U V` is `C^n` at `x : U` whenever `V` is `C^n` at `(x : E)`. -/
theorem contMDiffAt_openVectorField {U : Opens E} {V : E → E} {n : ℕ∞ω} {x : U}
    (hV : ContDiffAt ℝ n V (x : E)) : CMDiffAt n (T% (openVectorField U V)) x := by
  rw [contMDiffAt_section_iff]
  have heq : (fun y : U ↦ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x
      ⟨y, openVectorField U V y⟩).2) = fun y : U ↦ V (y : E) := by
    funext y
    have hy : y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet := by
      rw [open_trivializationAt_baseSet]; exact Set.mem_univ y
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hy]
    exact open_trivializationAt_continuousLinearMapAt x y (openVectorField U V y)
  rw [heq]
  exact hV.contMDiffAt.comp x contMDiff_subtypeVal.contMDiffAt

/-- `openVectorField U V` is smooth (`C^∞`) on `U` whenever `V` is smooth on `U`. -/
theorem contMDiff_openVectorField {U : Opens E} {V : E → E} (hV : ContDiffOn ℝ ∞ V U) :
    CMDiff ∞ (T% (openVectorField U V)) := fun x ↦
  contMDiffAt_openVectorField (hV.contDiffAt (U.isOpen.mem_nhds x.property))

/-- The vector-valued differential `mvfderiv` on `U : Opens E` of `f ∘ Subtype.val` equals the
ambient Fréchet derivative `fderiv ℝ f (x : E)`. -/
theorem mvfderiv_open {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Opens E} (f : E → F) (x : U) (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (fun y : U ↦ f (y : E)) x v = fderiv ℝ f (x : E) v := by
  let v' : TangentSpace 𝓘(ℝ, E) (x : E) := v
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply]
  change NormedSpace.fromTangentSpace (𝕜 := ℝ) (f (x : E))
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (f ∘ (Subtype.val : U → E)) x v) = _
  rw [mfderiv_comp_subtype_val_apply]
  change NormedSpace.fromTangentSpace (𝕜 := ℝ) (f (x : E))
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (x : E) v') = _
  rw [← mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply]

/-- Scalar specialization of `mvfderiv_open` on `U : Opens E`. -/
theorem mvfderiv_openScalar {U : Opens E} (f : E → ℝ) (x : U) (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (fun y : U ↦ f (y : E)) x v = fderiv ℝ f (x : E) v :=
  mvfderiv_open f x v

/-- The manifold Lie bracket of `openVectorField U X` and `openVectorField U Y` at `x : U` equals
the Euclidean Lie bracket `DY_x(X(x)) - DX_x(Y(x))`. -/
theorem mlieBracket_openVectorField [CompleteSpace E] {U : Opens E} {X Y : E → E} {x : U}
    (hX : DifferentiableAt ℝ X (x : E)) (hY : DifferentiableAt ℝ Y (x : E)) :
    mlieBracket 𝓘(ℝ, E) (openVectorField U X) (openVectorField U Y) x =
      fderiv ℝ Y (x : E) (X (x : E)) - fderiv ℝ X (x : E) (Y (x : E)) := by
  symm
  refine TauCeti.eq_mlieBracket_of_mvfderiv_extChartAt
    (mdifferentiableAt_openVectorField hX) (mdifferentiableAt_openVectorField hY) ?_
  have hex (Z : E → E) : (fun y : U ↦ mvfderiv 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) y
      (openVectorField U Z y)) = fun y : U ↦ Z (y : E) := funext fun y ↦ by
    change mvfderiv 𝓘(ℝ, E) (Subtype.val : U → E) y (Z (y : E)) = Z (y : E)
    exact mvfderiv_subtype_val_apply y _
  rw [hex Y, hex X, mvfderiv_open, mvfderiv_open]
  let w : TangentSpace 𝓘(ℝ, E) x :=
    fderiv ℝ Y (x : E) (X (x : E)) - fderiv ℝ X (x : E) (Y (x : E))
  change mvfderiv 𝓘(ℝ, E) (Subtype.val : U → E) x w = _
  rw [mvfderiv_subtype_val_apply]
  rfl

end OpenVectorCalculus

end PseudoRiemannian

/-! ### 4. Coordinate Christoffel Symbols, Curvature, Killing Fields, and Geodesics on `Opens E` -/

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

open PseudoRiemannian

section LorentzGradOpen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pairing a vector with `lorentzGrad g (f ∘ Subtype.val) x` computes `fderiv ℝ f (x : E) v`. -/
theorem apply_lorentzGrad_open {U : Opens E}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := U))
    (f : E → ℝ) (x : U) (v : TangentSpace 𝓘(ℝ, E) x) :
    g x (lorentzGrad g (fun y : U ↦ f (y : E)) x) v = fderiv ℝ f (x : E) v := by
  rw [apply_lorentzGrad_apply, mvfderiv_openScalar]

/-- Characterization of `lorentzGrad` on an open subset `U : Opens E` via `fderiv ℝ f`. -/
theorem eq_lorentzGrad_open_iff {U : Opens E}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := U))
    (f : E → ℝ) (x : U) (w : TangentSpace 𝓘(ℝ, E) x) :
    w = lorentzGrad g (fun y : U ↦ f (y : E)) x ↔
      ∀ v : TangentSpace 𝓘(ℝ, E) x, g x w v = fderiv ℝ f (x : E) v := by
  rw [eq_lorentzGrad_iff]
  refine forall_congr' fun v ↦ ?_
  rw [mvfderiv_openScalar]

end LorentzGradOpen

section OpenLeviCivita

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem chartMetric_eventuallyEq_of_open {U : Opens E}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := U))
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : ∀ x : U, ∀ u v : E, g x u v = G (x : E) u v)
    (x₀ y : U) : g.chartMetric x₀ =ᶠ[𝓝 (y : E)] G := by
  filter_upwards [U.isOpen.mem_nhds y.property] with z hz
  ext u v
  rw [g.chartMetric_open_apply x₀ hz u v, hg ⟨z, hz⟩ u v]

omit [FiniteDimensional ℝ E] in
private theorem isSymm_of_open {U : Opens E}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := U))
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : ∀ x : U, ∀ u v : E, g x u v = G (x : E) u v)
    (x : U) : (G (x : E)).toBilinForm.IsSymm :=
  ⟨fun u v ↦ by
    let u' : TangentSpace 𝓘(ℝ, E) x := u
    let v' : TangentSpace 𝓘(ℝ, E) x := v
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      ← hg x u v, ← hg x v u]
    exact g.apply_comm x u' v'⟩

omit [FiniteDimensional ℝ E] in
private theorem nondegenerate_of_open {U : Opens E}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := U))
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : ∀ x : U, ∀ u v : E, g x u v = G (x : E) u v)
    (x : U) : (G (x : E)).toBilinForm.Nondegenerate := by
  have heq : (G (x : E)).toBilinForm = (g x).toBilinForm := by
    ext u v; exact (hg x u v).symm
  rw [heq]; exact g.nondegenerate x

omit [FiniteDimensional ℝ E] in
private theorem christoffelSecondKind_chartMetric_eq_of_open {U : Opens E}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := U))
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : ∀ x : U, ∀ u v : E, g x u v = G (x : E) u v)
    (x₀ y : U) :
    christoffelSecondKind (g.chartMetric x₀) (extChartAt 𝓘(ℝ, E) x₀ y) =
      christoffelSecondKind G (y : E) := by
  have hev := g.chartMetric_eventuallyEq_of_open hg x₀ y
  rw [christoffelSecondKind_def, christoffelSecondKind_def, open_extChartAt_apply,
    hev.self_of_nhds, hev.fderiv_eq]

/-- Uniqueness of the coordinate Christoffel symbols from the Koszul identity at a point of
`U : Opens E`. -/
theorem christoffelSecondKind_eq_of_koszul {U : Opens E}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := U))
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : ∀ x : U, ∀ u v : E, g x u v = G (x : E) u v)
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {x : U}
    (hkos : ∀ u v w : E, 2 * G (x : E) (Γ (x : E) u v) w =
      fderiv ℝ G (x : E) u v w + fderiv ℝ G (x : E) v u w - fderiv ℝ G (x : E) w u v) :
    christoffelSecondKind G (x : E) = Γ (x : E) := by
  have hnd := g.nondegenerate_of_open hg x
  ext u v : 2
  refine (ContinuousLinearMap.isInvertible_of_separatingLeft hnd.1).injective
    (ContinuousLinearMap.ext fun w ↦ ?_)
  change G (x : E) (christoffelSecondKind G (x : E) u v) w = G (x : E) (Γ (x : E) u v) w
  rw [apply_christoffelSecondKind hnd, christoffelFirstKind_apply]
  linarith [hkos u v w]

/-- On `U : Opens E`, the chart `christoffelMap` of `g.leviCivitaConnection` equals
`christoffelSecondKind G`. -/
theorem christoffelMap_ofOpen_eq_christoffelSecondKind {U : Opens E}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := U))
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : ∀ x : U, ∀ u v : E, g x u v = G (x : E) u v)
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) (x₀ x : U) (v u : E) :
    christoffelMap b
      (g.leviCivitaConnection.isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet)) x v u =
      christoffelSecondKind G (x : E) v u := by
  have hx : x ∈ (extChartAt 𝓘(ℝ, E) x₀).source := by
    rw [open_extChartAt_source]; exact Set.mem_univ x
  have hint : extChartAt 𝓘(ℝ, E) x₀ x ∈ interior (Set.range 𝓘(ℝ, E)) := by
    rw [ModelWithCorners.range_eq_univ, interior_univ]; exact Set.mem_univ _
  have hsymm : ∀ᶠ y in 𝓝 (x : E), (G y).toBilinForm.IsSymm :=
    eventually_of_mem (U.isOpen.mem_nhds x.property) fun y hy ↦ g.isSymm_of_open hg ⟨y, hy⟩
  rw [g.isLeviCivitaConnection_leviCivitaConnection.christoffelMap_apply_eq_christoffelSecondKind
    b hx hint, g.christoffelSecondKind_chartMetric_eq_of_open hg x₀ x,
    christoffelSecondKind_comm hsymm]

/-- On `U : Opens E`, any symmetric bilinear `Γ` satisfying coordinate metric compatibility at `x`
agrees with the chart `christoffelMap` of `g.leviCivitaConnection`. -/
theorem christoffelMap_ofOpen_eq {U : Opens E}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := U))
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : ∀ x : U, ∀ u v : E, g x u v = G (x : E) u v)
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {x₀ x : U}
    (hΓ_symm : ∀ u v : E, Γ (x : E) u v = Γ (x : E) v u)
    (hΓ_compat : ∀ u v w : E,
      fderiv ℝ G (x : E) u v w = G (x : E) (Γ (x : E) u v) w + G (x : E) v (Γ (x : E) u w))
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) (v u : E) :
    christoffelMap b
      (g.leviCivitaConnection.isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet)) x v u =
      Γ (x : E) v u := by
  have hEq : Γ (x : E) = christoffelSecondKind G (x : E) :=
    eq_christoffelSecondKind_of_fderiv_apply_eq
      (g.isSymm_of_open hg x) (g.nondegenerate_of_open hg x) hΓ_symm hΓ_compat
  rw [g.christoffelMap_ofOpen_eq_christoffelSecondKind hg b x₀ x v u, ← hEq]

/-- Koszul version of `christoffelMap_ofOpen_eq`. -/
theorem christoffelMap_ofOpen_eq_of_koszul {U : Opens E}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := U))
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : ∀ x : U, ∀ u v : E, g x u v = G (x : E) u v)
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {x₀ x : U}
    (hkos : ∀ u v w : E, 2 * G (x : E) (Γ (x : E) u v) w =
      fderiv ℝ G (x : E) u v w + fderiv ℝ G (x : E) v u w - fderiv ℝ G (x : E) w u v)
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) (v u : E) :
    christoffelMap b
      (g.leviCivitaConnection.isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet)) x v u =
      Γ (x : E) v u := by
  rw [g.christoffelMap_ofOpen_eq_christoffelSecondKind hg b x₀ x v u,
    g.christoffelSecondKind_eq_of_koszul hg hkos]

/-- Levi-Civita covariant derivative of `openVectorField U Y` in terms of
`christoffelSecondKind G`. -/
theorem leviCivitaConnection_openVectorField_eq_christoffelSecondKind {U : Opens E}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := U))
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : ∀ x : U, ∀ u v : E, g x u v = G (x : E) u v)
    {Y : E → E} {x : U} (hY : DifferentiableAt ℝ Y (x : E))
    (v : TangentSpace 𝓘(ℝ, E) x) :
    g.leviCivitaConnection (openVectorField U Y) x v =
      fderiv ℝ Y (x : E) v + christoffelSecondKind G (x : E) (Y (x : E)) v := by
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x
  let v' : E := v
  have hx : x ∈ e.baseSet := by rw [open_trivializationAt_baseSet]; exact Set.mem_univ x
  have hY' : MDiffAt (fun y : U ↦ Y (y : E)) x :=
    hY.mdifferentiableAt.comp x (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero)
  have hsymm_eq : (fun y : U ↦ e.symm y (Y (y : E))) = openVectorField U Y :=
    funext fun y ↦ open_trivializationAt_symm x y (Y (y : E))
  have hcov := covariantDerivative_symm_comp_apply_symm (I := 𝓘(ℝ, E)) (finBasis ℝ E)
    (g.leviCivitaConnection.isCovariantDerivativeOn (s := e.baseSet)) hx hY' v'
  rw [hsymm_eq, open_trivializationAt_symm, open_trivializationAt_symm] at hcov
  rw [hcov, mvfderiv_open, g.christoffelMap_ofOpen_eq_christoffelSecondKind hg (finBasis ℝ E) x x]

/-- Levi-Civita covariant derivative of `openVectorField U Y` using a symmetric compatible
Christoffel map `Γ`. -/
theorem leviCivitaConnection_openVectorField_eq {U : Opens E}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := U))
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : ∀ x : U, ∀ u v : E, g x u v = G (x : E) u v)
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {Y : E → E} {x : U}
    (hΓ_symm : ∀ u v : E, Γ (x : E) u v = Γ (x : E) v u)
    (hΓ_compat : ∀ u v w : E,
      fderiv ℝ G (x : E) u v w = G (x : E) (Γ (x : E) u v) w + G (x : E) v (Γ (x : E) u w))
    (hY : DifferentiableAt ℝ Y (x : E)) (v : TangentSpace 𝓘(ℝ, E) x) :
    g.leviCivitaConnection (openVectorField U Y) x v =
      fderiv ℝ Y (x : E) v + Γ (x : E) (Y (x : E)) v := by
  have hEq : Γ (x : E) = christoffelSecondKind G (x : E) :=
    eq_christoffelSecondKind_of_fderiv_apply_eq
      (g.isSymm_of_open hg x) (g.nondegenerate_of_open hg x) hΓ_symm hΓ_compat
  rw [g.leviCivitaConnection_openVectorField_eq_christoffelSecondKind hg hY v, ← hEq]

/-- Koszul version of `leviCivitaConnection_openVectorField_eq`. -/
theorem leviCivitaConnection_openVectorField_eq_of_koszul {U : Opens E}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := U))
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : ∀ x : U, ∀ u v : E, g x u v = G (x : E) u v)
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {Y : E → E} {x : U}
    (hkos : ∀ u v w : E, 2 * G (x : E) (Γ (x : E) u v) w =
      fderiv ℝ G (x : E) u v w + fderiv ℝ G (x : E) v u w - fderiv ℝ G (x : E) w u v)
    (hY : DifferentiableAt ℝ Y (x : E)) (v : TangentSpace 𝓘(ℝ, E) x) :
    g.leviCivitaConnection (openVectorField U Y) x v =
      fderiv ℝ Y (x : E) v + Γ (x : E) (Y (x : E)) v := by
  rw [g.leviCivitaConnection_openVectorField_eq_christoffelSecondKind hg hY v,
    g.christoffelSecondKind_eq_of_koszul hg hkos]

/-- Curvature tensor of `g.leviCivitaConnection` on `U : Opens E` in terms of
`christoffelSecondKind G`. -/
theorem curvatureTensor_ofOpen_eq_christoffelSecondKind {U : Opens E}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := U))
    [ContMDiffCovariantDerivative g.leviCivitaConnection ∞]
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : ∀ x : U, ∀ u v : E, g x u v = G (x : E) u v)
    (x : U) (a c w : E) :
    g.leviCivitaConnection.curvatureTensor x a c w =
      fderiv ℝ (christoffelSecondKind G) (x : E) a w c -
        fderiv ℝ (christoffelSecondKind G) (x : E) c w a +
        christoffelSecondKind G (x : E) (christoffelSecondKind G (x : E) w c) a -
        christoffelSecondKind G (x : E) (christoffelSecondKind G (x : E) w a) c := by
  have hx : x ∈ (extChartAt 𝓘(ℝ, E) x).source := by
    rw [open_extChartAt_source]; exact Set.mem_univ x
  have hcurv := g.leviCivitaConnection.curvatureTensor_symm_trivializationAt
    (finBasis ℝ E) x hx a c w
  rw [open_trivializationAt_symm, open_trivializationAt_symm, open_trivializationAt_symm,
    open_trivializationAt_symm] at hcurv
  have hΓ_eq : christoffelMap (finBasis ℝ E)
      (g.leviCivitaConnection.isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet)) =
      fun y : U ↦ christoffelSecondKind G (y : E) := by
    funext y; ext v u
    exact g.christoffelMap_ofOpen_eq_christoffelSecondKind hg (finBasis ℝ E) x y v u
  have hmv (d : E) : mvfderiv 𝓘(ℝ, E) (fun y : U ↦ christoffelSecondKind G (y : E)) x d =
      fderiv ℝ (christoffelSecondKind G) (x : E) d :=
    mvfderiv_open (christoffelSecondKind G) x d
  rw [hcurv, hΓ_eq, hmv a, hmv c]

/-- Curvature tensor of `g.leviCivitaConnection` on `U : Opens E` in terms of any symmetric
metric-compatible Christoffel map `Γ` on `U`. -/
theorem curvatureTensor_ofOpen_eq {U : Opens E}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := U))
    [ContMDiffCovariantDerivative g.leviCivitaConnection ∞]
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : ∀ x : U, ∀ u v : E, g x u v = G (x : E) u v)
    {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (hΓ_symm : ∀ y ∈ U, ∀ u v : E, Γ y u v = Γ y v u)
    (hΓ_compat : ∀ y ∈ U, ∀ u v w : E,
      fderiv ℝ G y u v w = G y (Γ y u v) w + G y v (Γ y u w))
    (x : U) (a c w : E) :
    g.leviCivitaConnection.curvatureTensor x a c w =
      fderiv ℝ Γ (x : E) a w c - fderiv ℝ Γ (x : E) c w a +
        Γ (x : E) (Γ (x : E) w c) a - Γ (x : E) (Γ (x : E) w a) c := by
  have hev : christoffelSecondKind G =ᶠ[𝓝 (x : E)] Γ := by
    filter_upwards [U.isOpen.mem_nhds x.property] with y hy
    exact (eq_christoffelSecondKind_of_fderiv_apply_eq
      (g.isSymm_of_open hg ⟨y, hy⟩) (g.nondegenerate_of_open hg ⟨y, hy⟩)
      (hΓ_symm y hy) (hΓ_compat y hy)).symm
  rw [g.curvatureTensor_ofOpen_eq_christoffelSecondKind hg x a c w,
    hev.self_of_nhds, hev.fderiv_eq]

/-- Koszul version of `curvatureTensor_ofOpen_eq`. -/
theorem curvatureTensor_ofOpen_eq_of_koszul {U : Opens E}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := U))
    [ContMDiffCovariantDerivative g.leviCivitaConnection ∞]
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : ∀ x : U, ∀ u v : E, g x u v = G (x : E) u v)
    {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (hkos : ∀ y ∈ U, ∀ u v w : E, 2 * G y (Γ y u v) w =
      fderiv ℝ G y u v w + fderiv ℝ G y v u w - fderiv ℝ G y w u v)
    (x : U) (a c w : E) :
    g.leviCivitaConnection.curvatureTensor x a c w =
      fderiv ℝ Γ (x : E) a w c - fderiv ℝ Γ (x : E) c w a +
        Γ (x : E) (Γ (x : E) w c) a - Γ (x : E) (Γ (x : E) w a) c := by
  have hev : christoffelSecondKind G =ᶠ[𝓝 (x : E)] Γ := by
    filter_upwards [U.isOpen.mem_nhds x.property] with y hy
    exact g.christoffelSecondKind_eq_of_koszul hg (x := ⟨y, hy⟩) (hkos y hy)
  rw [g.curvatureTensor_ofOpen_eq_christoffelSecondKind hg x a c w,
    hev.self_of_nhds, hev.fderiv_eq]

/-- Coordinate formula for the Lie derivative of a metric on `U : Opens E` along
`openVectorField U Y`. -/
theorem lieDerivMetric_openVectorField_eq {U : Opens E}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := U))
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : ∀ x : U, ∀ u v : E, g x u v = G (x : E) u v)
    {Y : E → E} {x : U} (hY : DifferentiableAt ℝ Y (x : E))
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    g.lieDerivMetric g.leviCivitaConnection (openVectorField U Y) x u v =
      fderiv ℝ G (x : E) (Y (x : E)) u v +
        G (x : E) (fderiv ℝ Y (x : E) u) v + G (x : E) u (fderiv ℝ Y (x : E) v) := by
  let u' : E := u
  let v' : E := v
  have hsymm : ∀ᶠ y in 𝓝 (x : E), (G y).toBilinForm.IsSymm :=
    eventually_of_mem (U.isOpen.mem_nhds x.property) fun y hy ↦ g.isSymm_of_open hg ⟨y, hy⟩
  have hnd := g.nondegenerate_of_open hg x
  have hcomp := fderiv_apply_eq_christoffelSecondKind_add hsymm hnd (Y (x : E)) u' v'
  have h1 : g x (fderiv ℝ Y (x : E) u' + christoffelSecondKind G (x : E) (Y (x : E)) u') v =
      G (x : E) (fderiv ℝ Y (x : E) u' + christoffelSecondKind G (x : E) (Y (x : E)) u') v' :=
    hg x _ _
  have h2 : g x u (fderiv ℝ Y (x : E) v' + christoffelSecondKind G (x : E) (Y (x : E)) v') =
      G (x : E) u' (fderiv ℝ Y (x : E) v' + christoffelSecondKind G (x : E) (Y (x : E)) v') :=
    hg x _ _
  rw [lieDerivMetric_apply,
    g.leviCivitaConnection_openVectorField_eq_christoffelSecondKind hg hY u,
    g.leviCivitaConnection_openVectorField_eq_christoffelSecondKind hg hY v]
  change g x (fderiv ℝ Y (x : E) u' + christoffelSecondKind G (x : E) (Y (x : E)) u') v +
      g x u (fderiv ℝ Y (x : E) v' + christoffelSecondKind G (x : E) (Y (x : E)) v') =
    fderiv ℝ G (x : E) (Y (x : E)) u' v' +
      G (x : E) (fderiv ℝ Y (x : E) u') v' + G (x : E) u' (fderiv ℝ Y (x : E) v')
  rw [h1, h2, map_add, map_add, add_apply, hcomp]
  ring

/-- Characterization of Killing vector fields on `U : Opens E` in coordinates. -/
theorem isKillingField_openVectorField_iff {U : Opens E}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := U))
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : ∀ x : U, ∀ u v : E, g x u v = G (x : E) u v)
    {Y : E → E} (hY : ∀ x ∈ U, DifferentiableAt ℝ Y x) :
    g.IsKillingField g.leviCivitaConnection (openVectorField U Y) ↔
      ∀ x ∈ U, ∀ u v : E,
        fderiv ℝ G x (Y x) u v + G x (fderiv ℝ Y x u) v + G x u (fderiv ℝ Y x v) = 0 := by
  rw [isKillingField_iff]
  constructor
  · intro h x hx u v
    let u' : TangentSpace 𝓘(ℝ, E) (⟨x, hx⟩ : U) := u
    let v' : TangentSpace 𝓘(ℝ, E) (⟨x, hx⟩ : U) := v
    have h0 := LinearMap.congr_fun₂ (h ⟨x, hx⟩) u' v'
    rw [g.lieDerivMetric_openVectorField_eq hg (hY x hx)] at h0
    exact h0
  · intro h x
    ext u v
    rw [g.lieDerivMetric_openVectorField_eq hg (hY (x : E) x.property)]
    exact h (x : E) x.property u v

/-- Geodesic equation on `U : Opens E` in terms of `christoffelSecondKind G`. -/
theorem isPseudoGeodesicCurveOn_ofOpen_iff_christoffelSecondKind {U : Opens E}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := U))
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : ∀ x : U, ∀ u v : E, g x u v = G (x : E) u v)
    {γ : ℝ → U} {s : Set ℝ} (hs : UniqueDiffOn ℝ s) :
    g.leviCivitaConnection.IsGeodesicOn γ s ↔
      ContDiffOn ℝ 2 (fun t ↦ (γ t : E)) s ∧
        ∀ r ∈ s,
          derivWithin (derivWithin (fun t ↦ (γ t : E)) s) s r +
            christoffelSecondKind G (γ r : E)
              (derivWithin (fun t ↦ (γ t : E)) s r)
              (derivWithin (fun t ↦ (γ t : E)) s r) = 0 := by
  rw [CovariantDerivative.isGeodesicOn_iff_chart hs]
  refine and_congr ?_ (forall₂_congr fun r _ ↦ ?_)
  · rw [← TauCeti.ContMDiffOn.subtypeVal_comp_iff U γ s, contMDiffOn_iff_contDiffOn]
    rfl
  · have hcomp : (extChartAt 𝓘(ℝ, E) (γ r) ∘ γ) = fun t ↦ (γ t : E) := rfl
    rw [hcomp, g.christoffelMap_ofOpen_eq_christoffelSecondKind hg (finBasis ℝ E) (γ r) (γ r)]

/-- Geodesic equation on `U : Opens E` using a symmetric compatible Christoffel map `Γ`. -/
theorem isPseudoGeodesicCurveOn_ofOpen_iff {U : Opens E}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := U))
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : ∀ x : U, ∀ u v : E, g x u v = G (x : E) u v)
    {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (hΓ_symm : ∀ y ∈ U, ∀ u v : E, Γ y u v = Γ y v u)
    (hΓ_compat : ∀ y ∈ U, ∀ u v w : E,
      fderiv ℝ G y u v w = G y (Γ y u v) w + G y v (Γ y u w))
    {γ : ℝ → U} {s : Set ℝ} (hs : UniqueDiffOn ℝ s) :
    g.leviCivitaConnection.IsGeodesicOn γ s ↔
      ContDiffOn ℝ 2 (fun t ↦ (γ t : E)) s ∧
        ∀ r ∈ s,
          derivWithin (derivWithin (fun t ↦ (γ t : E)) s) s r +
            Γ (γ r : E)
              (derivWithin (fun t ↦ (γ t : E)) s r)
              (derivWithin (fun t ↦ (γ t : E)) s r) = 0 := by
  rw [g.isPseudoGeodesicCurveOn_ofOpen_iff_christoffelSecondKind hg hs]
  refine and_congr_right fun _ ↦ forall₂_congr fun r _ ↦ ?_
  have hEq : Γ (γ r : E) = christoffelSecondKind G (γ r : E) :=
    eq_christoffelSecondKind_of_fderiv_apply_eq
      (g.isSymm_of_open hg (γ r)) (g.nondegenerate_of_open hg (γ r))
      (hΓ_symm (γ r : E) (γ r).property) (hΓ_compat (γ r : E) (γ r).property)
  rw [hEq]

/-- Koszul version of `isPseudoGeodesicCurveOn_ofOpen_iff`. -/
theorem isPseudoGeodesicCurveOn_ofOpen_iff_of_koszul {U : Opens E}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := U))
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : ∀ x : U, ∀ u v : E, g x u v = G (x : E) u v)
    {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (hkos : ∀ y ∈ U, ∀ u v w : E, 2 * G y (Γ y u v) w =
      fderiv ℝ G y u v w + fderiv ℝ G y v u w - fderiv ℝ G y w u v)
    {γ : ℝ → U} {s : Set ℝ} (hs : UniqueDiffOn ℝ s) :
    g.leviCivitaConnection.IsGeodesicOn γ s ↔
      ContDiffOn ℝ 2 (fun t ↦ (γ t : E)) s ∧
        ∀ r ∈ s,
          derivWithin (derivWithin (fun t ↦ (γ t : E)) s) s r +
            Γ (γ r : E)
              (derivWithin (fun t ↦ (γ t : E)) s r)
              (derivWithin (fun t ↦ (γ t : E)) s r) = 0 := by
  rw [g.isPseudoGeodesicCurveOn_ofOpen_iff_christoffelSecondKind hg hs]
  refine and_congr_right fun _ ↦ forall₂_congr fun r _ ↦ ?_
  rw [g.christoffelSecondKind_eq_of_koszul hg (x := γ r) (hkos (γ r : E) (γ r).property)]

end OpenLeviCivita

/-! ### 5. Basis Signature and Lorentzian `(n, 1)` Bridge -/

section BasisSignature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Signature of `g` at `x` from any `g`-pseudo-orthonormal basis of `TangentSpace I x`. -/
theorem signature_eq_of_ortho_basis
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x)) (ε : ι → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, g x (b i) (b j) = if i = j then ε i else 0) :
    g.signature x =
      ((Finset.univ.filter fun i ↦ 0 < ε i).card,
        (Finset.univ.filter fun i ↦ ε i < 0).card) := by
  classical
  have : FiniteDimensional ℝ (TangentSpace I x) := Module.Finite.of_basis b
  let B := (g x).toBilinForm
  let Q := B.toQuadraticMap
  let P : Finset ι := Finset.univ.filter fun i ↦ 0 < ε i
  let N : Finset ι := Finset.univ.filter fun i ↦ ε i < 0
  have hP_le : P.card ≤ sigPos Q := by
    rw [← Fintype.card_coe]
    refine LinearMap.BilinForm.card_le_sigPos_toQuadraticMap_of_iIsOrtho B (v :=
        fun i : P ↦ b i.val)
      (fun i j hij ↦ ?_) (fun i ↦ ?_)
    · have hij' : i.val ≠ j.val := fun h ↦ hij (Subtype.ext h)
      simp only [Function.onFun, B, ContinuousLinearMap.toBilinForm_apply]
      rw [hb, ite_eq_right_iff.2 fun h ↦ (hij' h).elim]
    · have hi : 0 < ε i.val := (Finset.mem_filter.mp i.property).2
      simpa only [B, ContinuousLinearMap.toBilinForm_apply, hb, ite_true] using hi
  have hN_le : N.card ≤ sigNeg Q := by
    rw [← Fintype.card_coe]
    refine LinearMap.BilinForm.card_le_sigNeg_toQuadraticMap_of_iIsOrtho B (v :=
        fun i : N ↦ b i.val)
      (fun i j hij ↦ ?_) (fun i ↦ ?_)
    · have hij' : i.val ≠ j.val := fun h ↦ hij (Subtype.ext h)
      simp only [Function.onFun, B, ContinuousLinearMap.toBilinForm_apply]
      rw [hb, ite_eq_right_iff.2 fun h ↦ (hij' h).elim]
    · have hi : ε i.val < 0 := (Finset.mem_filter.mp i.property).2
      simpa only [B, ContinuousLinearMap.toBilinForm_apply, hb, ite_true] using hi
  have hdisj : Disjoint P N := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ lt_asymm h1 h2
  have hunion : P ∪ N = Finset.univ := by
    ext i
    simp only [P, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hsq : ε i = 1 ∨ ε i = -1 := sq_eq_one_iff.mp (hε i)
    rcases hsq with h | h <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)]
  have hcard : P.card + N.card = Fintype.card ι := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hQnd : Q.Nondegenerate :=
    (g.nondegenerate x).toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp (g.symm x))
  have hsum : sigPos Q + sigNeg Q = Fintype.card ι := by
    rw [QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q hQnd, Module.finrank_eq_card_basis b]
  have hsig_pos : sigPos Q = P.card := by omega
  have hsig_neg : sigNeg Q = N.card := by omega
  exact Prod.ext
    (by rw [signature_fst]; exact hsig_pos)
    (by rw [signature_snd]; exact hsig_neg)

/-- Signature `(n, 1)` at `x` from an orthonormal tangent basis with one timelike vector `b i₀`
and `n` spacelike vectors. -/
theorem signature_eq_lorentzian_of_basis {n : ℕ}
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M}
    (b : Module.Basis (Fin (n + 1)) ℝ (TangentSpace I x)) (i₀ : Fin (n + 1))
    (hb : ∀ i j, g x (b i) (b j) = if i = j then (if i = i₀ then -1 else 1) else 0) :
    g.signature x = (n, 1) := by
  classical
  let ε : Fin (n + 1) → ℝ := fun i ↦ if i = i₀ then -1 else 1
  have hε : ∀ i, ε i ^ 2 = 1 := fun i ↦ by dsimp [ε]; split_ifs <;> norm_num
  rw [g.signature_eq_of_ortho_basis b ε hε hb]
  have hP : (Finset.univ.filter fun i : Fin (n + 1) ↦ 0 < ε i) = Finset.univ.erase i₀ := by
    ext i
    simp only [ε, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
    split_ifs with h <;> simp [h]
  have hN : (Finset.univ.filter fun i : Fin (n + 1) ↦ ε i < 0) = {i₀} := by
    ext i
    simp only [ε, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    split_ifs with h <;> simp [h]
  rw [hP, hN, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin,
    Nat.add_sub_cancel, Finset.card_singleton]

end BasisSignature

end TauCeti.Manifold.ContMDiffNondegenerateMetric

namespace PseudoRiemannian

open TauCeti.Manifold

section LorentzianBasisBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Pointwise basis criterion for a metric `g` to be Lorentzian of spatial dimension `n`. -/
theorem isLorentzianMetric_of_forall_basis {n : ℕ}
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hb : ∀ x : M, ∃ (b : Module.Basis (Fin (n + 1)) ℝ (TangentSpace I x)) (i₀ : Fin (n + 1)),
      ∀ i j, g x (b i) (b j) = if i = j then (if i = i₀ then -1 else 1) else 0) :
    IsLorentzianMetric n g := by
  rw [isLorentzianMetric_iff]
  intro x
  obtain ⟨b, i₀, hbx⟩ := hb x
  exact g.signature_eq_lorentzian_of_basis b i₀ hbx

/-- Connected-manifold basis criterion: a Lorentzian orthonormal basis at a single point `x₀`
forces `IsLorentzianMetric n g` everywhere on a preconnected manifold. -/
theorem isLorentzianMetric_of_basis [FiniteDimensional ℝ E] [PreconnectedSpace M] {n : ℕ}
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x₀ : M)
    (b : Module.Basis (Fin (n + 1)) ℝ (TangentSpace I x₀)) (i₀ : Fin (n + 1))
    (hb : ∀ i j, g x₀ (b i) (b j) = if i = j then (if i = i₀ then -1 else 1) else 0) :
    IsLorentzianMetric n g :=
  isLorentzianMetric_of_signature_eq (g.signature_eq_lorentzian_of_basis b i₀ hb)

end LorentzianBasisBridge

/-! ### 6. Genuine Non-Vacuity Witness: 2D Lorentzian Poincaré Half-Plane -/

section PoincareHalfPlane

/-- Upper half-plane `{x : Fin 2 → ℝ | 0 < x 1}` as an open subset of `Fin 2 → ℝ`. -/
@[expose] def poincareHalfPlaneOpens : Opens (Fin 2 → ℝ) :=
  ⟨{x : Fin 2 → ℝ | 0 < x 1}, isOpen_lt continuous_const (continuous_apply 1)⟩

@[simp, grind =]
theorem mem_poincareHalfPlaneOpens_iff {x : Fin 2 → ℝ} :
    x ∈ poincareHalfPlaneOpens ↔ 0 < x 1 := Iff.rfl

private theorem convex_poincareHalfPlaneOpens :
    Convex ℝ (poincareHalfPlaneOpens : Set (Fin 2 → ℝ)) := by
  intro x hx y hy a b ha hb hab
  simp only [SetLike.mem_coe, mem_poincareHalfPlaneOpens_iff] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab; rw [hab]; simp [hy]
  · have h1 : 0 < a * x 1 := mul_pos ha' hx
    have h2 : 0 ≤ b * y 1 := mul_nonneg hb hy.le
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith

/-- The upper half-plane `poincareHalfPlaneOpens` is preconnected (being convex). -/
instance instPreconnectedSpacePoincareHalfPlaneOpens :
    PreconnectedSpace poincareHalfPlaneOpens :=
  Subtype.preconnectedSpace convex_poincareHalfPlaneOpens.isPreconnected

/-- Coordinate matrix `diag(-(x¹)⁻², (x¹)⁻²)` of the 2D Lorentzian Poincaré half-plane metric
`ds² = (-(dx⁰)² + (dx¹)²) / (x¹)²`. -/
@[expose] def poincareHalfPlaneMatrix (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-(x 1 ^ 2)⁻¹, 0], ![0, (x 1 ^ 2)⁻¹]]

@[simp, grind =]
theorem poincareHalfPlaneMatrix_00 (x : Fin 2 → ℝ) :
    poincareHalfPlaneMatrix x 0 0 = -(x 1 ^ 2)⁻¹ := rfl

@[simp, grind =]
theorem poincareHalfPlaneMatrix_01 (x : Fin 2 → ℝ) : poincareHalfPlaneMatrix x 0 1 = 0 := rfl

@[simp, grind =]
theorem poincareHalfPlaneMatrix_10 (x : Fin 2 → ℝ) : poincareHalfPlaneMatrix x 1 0 = 0 := rfl

@[simp, grind =]
theorem poincareHalfPlaneMatrix_11 (x : Fin 2 → ℝ) :
    poincareHalfPlaneMatrix x 1 1 = (x 1 ^ 2)⁻¹ := rfl

private abbrev poincareProj (i : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i

private theorem contDiffOn_inv_sq_poincare :
    ContDiffOn ℝ ∞ (fun x : Fin 2 → ℝ ↦ (x 1 ^ 2)⁻¹) poincareHalfPlaneOpens := by
  have hsq : ContDiffOn ℝ ∞ (fun x : Fin 2 → ℝ ↦ x 1 ^ 2) poincareHalfPlaneOpens :=
    ((poincareProj 1).contDiff.pow 2).contDiffOn
  exact hsq.inv fun x hx ↦ pow_ne_zero 2 (ne_of_gt hx)

/-- The 2D Lorentzian Poincaré half-plane metric `ds² = (-(dx⁰)² + (dx¹)²) / (x¹)²`. -/
@[expose] def poincareHalfPlaneMetric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 2 → ℝ)) (M := poincareHalfPlaneOpens) :=
  ContMDiffNondegenerateMetric.ofOpenMatrix poincareHalfPlaneOpens poincareHalfPlaneMatrix
    (fun i j ↦ by
      fin_cases i <;> fin_cases j
      · exact contDiffOn_inv_sq_poincare.neg
      · exact contDiffOn_const
      · exact contDiffOn_const
      · exact contDiffOn_inv_sq_poincare)
    (fun x _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    (fun x hx ↦ by
      rw [Matrix.det_fin_two]
      have hx1 : x 1 ≠ 0 := ne_of_gt hx
      simp only [poincareHalfPlaneMatrix_00, poincareHalfPlaneMatrix_01,
        poincareHalfPlaneMatrix_10, poincareHalfPlaneMatrix_11, mul_zero, sub_zero,
        neg_mul, ne_eq, neg_eq_zero, mul_self_eq_zero, inv_eq_zero,
        pow_eq_zero_iff (by norm_num : 2 ≠ 0)]
      exact hx1)

/-- Smoothness instance for the Levi-Civita connection of `poincareHalfPlaneMetric`. -/
instance instContMDiffCovariantDerivativePoincareHalfPlaneMetric :
    ContMDiffCovariantDerivative poincareHalfPlaneMetric.leviCivitaConnection ∞ :=
  poincareHalfPlaneMetric.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative
    le_rfl

@[simp, grind =]
theorem poincareHalfPlaneMetric_apply (x : poincareHalfPlaneOpens)
    (u v : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x) :
    poincareHalfPlaneMetric x u v =
      ((x : Fin 2 → ℝ) 1 ^ 2)⁻¹ * (-u 0 * v 0 + u 1 * v 1) := by
  rw [poincareHalfPlaneMetric, ContMDiffNondegenerateMetric.ofOpenMatrix_apply]
  simp only [Fin.sum_univ_two, poincareHalfPlaneMatrix_00, poincareHalfPlaneMatrix_01,
    poincareHalfPlaneMatrix_10, poincareHalfPlaneMatrix_11, zero_mul, add_zero, zero_add]
  ring

private noncomputable def poincareOrthoBasis (x : poincareHalfPlaneOpens) :
    Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x) :=
  (Pi.basisFun ℝ (Fin 2)).unitsSMul
    (fun _ ↦ Units.mk0 ((x : Fin 2 → ℝ) 1) (ne_of_gt x.property))

private theorem poincareOrthoBasis_apply (x : poincareHalfPlaneOpens) (i j : Fin 2) :
    (poincareOrthoBasis x i : Fin 2 → ℝ) j = if j = i then (x : Fin 2 → ℝ) 1 else 0 := by
  let b₀ : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := Pi.basisFun ℝ (Fin 2)
  change (b₀.unitsSMul (fun _ ↦ Units.mk0 ((x : Fin 2 → ℝ) 1) (ne_of_gt x.property)) i) j = _
  rw [Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0, Pi.smul_apply, smul_eq_mul]
  simp [b₀, Pi.basisFun_apply, Pi.single_apply]

private theorem poincareHalfPlaneMetric_poincareOrthoBasis (x : poincareHalfPlaneOpens)
    (i j : Fin 2) :
    poincareHalfPlaneMetric x (poincareOrthoBasis x i) (poincareOrthoBasis x j) =
      if i = j then (![-1, 1] : Fin 2 → ℝ) i else 0 := by
  have hx1 : (x : Fin 2 → ℝ) 1 ≠ 0 := ne_of_gt x.property
  rw [poincareHalfPlaneMetric_apply, poincareOrthoBasis_apply, poincareOrthoBasis_apply,
    poincareOrthoBasis_apply, poincareOrthoBasis_apply]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hx1]

/-- The 2D Poincaré half-plane metric is Lorentzian of signature `(1, 1)`. -/
theorem isLorentzianMetric_poincareHalfPlaneMetric :
    IsLorentzianMetric 1 poincareHalfPlaneMetric :=
  isLorentzianMetric_of_forall_basis poincareHalfPlaneMetric fun x ↦
    ⟨poincareOrthoBasis x, 0, fun i j ↦ by
      rw [poincareHalfPlaneMetric_poincareOrthoBasis]
      fin_cases i <;> fin_cases j <;> simp⟩

private def poincareBilinCLM (x : Fin 2 → ℝ) :
    (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (x 1 ^ 2)⁻¹ •
    (-(poincareProj 0).smulRight (poincareProj 0) +
      (poincareProj 1).smulRight (poincareProj 1))

private theorem poincareHalfPlaneMetric_eq_poincareBilinCLM (x : poincareHalfPlaneOpens)
    (u v : Fin 2 → ℝ) : poincareHalfPlaneMetric x u v = poincareBilinCLM (x : Fin 2 → ℝ) u v := by
  let u' : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x := u
  let v' : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x := v
  change poincareHalfPlaneMetric x u' v' = poincareBilinCLM (x : Fin 2 → ℝ) u v
  rw [poincareHalfPlaneMetric_apply]
  simp [poincareBilinCLM, u', v']
  ring

private theorem fderiv_poincareBilinCLM {x : Fin 2 → ℝ} (hx : x 1 ≠ 0) (a u v : Fin 2 → ℝ) :
    fderiv ℝ poincareBilinCLM x a u v =
      -(2 * a 1 / x 1) * poincareBilinCLM x u v := by
  let c : (Fin 2 → ℝ) → ℝ := fun y ↦ (y 1 ^ 2)⁻¹
  let B₀ : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ :=
    -(poincareProj 0).smulRight (poincareProj 0) + (poincareProj 1).smulRight (poincareProj 1)
  have hc : HasFDerivAt c ((-2 * (x 1)⁻¹ ^ 3) • poincareProj 1) x := by
    have hsq : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1 ^ 2)
        ((2 * x 1) • poincareProj 1) x := by
      simpa [smul_smul] using (poincareProj 1).hasFDerivAt.pow 2
    have hinv : HasFDerivAt c (-((x 1 ^ 2) ^ 2)⁻¹ • ((2 * x 1) • poincareProj 1)) x :=
      (hasDerivAt_inv (pow_ne_zero 2 hx)).comp_hasFDerivAt x hsq
    convert hinv using 1
    ext w
    simp [smul_eq_mul]
    field_simp [hx]
  have hB : HasFDerivAt (fun y ↦ c y • B₀)
      (((-2 * (x 1)⁻¹ ^ 3) • poincareProj 1).smulRight B₀) x :=
    hc.smul_const B₀
  have hB' : poincareBilinCLM = fun y ↦ c y • B₀ := rfl
  rw [hB', hB.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, c, B₀]
  field_simp [hx]

/-- The coordinate vector field `∂₀ = fun _ ↦ ![1, 0]` is a Killing field of the 2D Lorentzian
Poincaré half-plane metric. -/
theorem isKillingField_poincareHalfPlaneMetric_coord0 :
    poincareHalfPlaneMetric.IsKillingField poincareHalfPlaneMetric.leviCivitaConnection
      (openVectorField poincareHalfPlaneOpens (fun _ ↦ ![1, 0])) := by
  rw [poincareHalfPlaneMetric.isKillingField_openVectorField_iff
    poincareHalfPlaneMetric_eq_poincareBilinCLM (fun _ _ ↦ differentiableAt_const _)]
  intro x hx u v
  rw [fderiv_poincareBilinCLM (ne_of_gt hx), fderiv_const_apply]
  simp

/-- The coordinate vector field `∂₁ = fun _ ↦ ![0, 1]` is NOT a Killing field of the 2D
Lorentzian Poincaré half-plane metric. -/
theorem not_isKillingField_poincareHalfPlaneMetric_coord1 :
    ¬ poincareHalfPlaneMetric.IsKillingField poincareHalfPlaneMetric.leviCivitaConnection
      (openVectorField poincareHalfPlaneOpens (fun _ ↦ ![0, 1])) := by
  intro hK
  have h0 := (poincareHalfPlaneMetric.isKillingField_openVectorField_iff
    poincareHalfPlaneMetric_eq_poincareBilinCLM (fun _ _ ↦ differentiableAt_const _)).1
    hK ![0, 1] (by simp) ![0, 1] ![0, 1]
  rw [fderiv_poincareBilinCLM (by norm_num), fderiv_const_apply] at h0
  simp [poincareBilinCLM] at h0

private def poincareGamma0 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  -((poincareProj 1).smulRight ((poincareProj 0).smulRight ![1, 0]) +
    (poincareProj 0).smulRight ((poincareProj 1).smulRight ![1, 0]) +
    (poincareProj 0).smulRight ((poincareProj 0).smulRight ![0, 1]) +
    (poincareProj 1).smulRight ((poincareProj 1).smulRight ![0, 1]))

@[simp]
private theorem poincareGamma0_apply (u v : Fin 2 → ℝ) :
    poincareGamma0 u v = ![-(u 1 * v 0 + u 0 * v 1), -(u 0 * v 0 + u 1 * v 1)] := by
  ext i; fin_cases i <;> simp [poincareGamma0]

private def poincareGamma (x : Fin 2 → ℝ) :
    (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  (x 1)⁻¹ • poincareGamma0

private theorem poincareGamma_apply (x u v : Fin 2 → ℝ) :
    poincareGamma x u v =
      ![-(u 1 * v 0 + u 0 * v 1) / x 1, -(u 0 * v 0 + u 1 * v 1) / x 1] := by
  ext i; fin_cases i <;> simp [poincareGamma, div_eq_inv_mul]

private theorem poincareGamma_symm (y : Fin 2 → ℝ) (u v : Fin 2 → ℝ) :
    poincareGamma y u v = poincareGamma y v u := by
  ext i
  rw [poincareGamma_apply, poincareGamma_apply]
  fin_cases i <;> simp <;> ring

private theorem poincareGamma_compat {y : Fin 2 → ℝ} (hy : y ∈ poincareHalfPlaneOpens)
    (u v w : Fin 2 → ℝ) :
    fderiv ℝ poincareBilinCLM y u v w =
      poincareBilinCLM y (poincareGamma y u v) w + poincareBilinCLM y v (poincareGamma y u w) := by
  have hy1 : y 1 ≠ 0 := ne_of_gt hy
  rw [fderiv_poincareBilinCLM hy1]
  simp only [poincareBilinCLM, poincareGamma_apply, smul_apply, add_apply, neg_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hy1]
  ring

private theorem fderiv_poincareGamma {x : Fin 2 → ℝ} (hx : x 1 ≠ 0) (a w c : Fin 2 → ℝ) :
    fderiv ℝ poincareGamma x a w c =
      ![(a 1 / x 1 ^ 2) * (w 1 * c 0 + w 0 * c 1),
        (a 1 / x 1 ^ 2) * (w 0 * c 0 + w 1 * c 1)] := by
  have hinv : HasFDerivAt (fun y : Fin 2 → ℝ ↦ (y 1)⁻¹)
      (-(x 1 ^ 2)⁻¹ • poincareProj 1) x := by
    change HasFDerivAt ((fun t : ℝ ↦ t⁻¹) ∘ poincareProj 1) _ x
    exact (hasDerivAt_inv hx).comp_hasFDerivAt x (poincareProj 1).hasFDerivAt
  have hG : HasFDerivAt poincareGamma
      ((-(x 1 ^ 2)⁻¹ • poincareProj 1).smulRight poincareGamma0) x :=
    hinv.smul_const poincareGamma0
  rw [hG.fderiv]
  ext i
  fin_cases i <;>
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, poincareGamma0_apply] <;>
    simp [div_eq_inv_mul] <;>
    ring

/-- Exact curvature tensor of the 2D Lorentzian Poincaré half-plane metric:
`R(a, c) w = -(g(c, w) a - g(a, w) c)` (constant sectional curvature `-1`). -/
theorem curvatureTensor_poincareHalfPlaneMetric (x : poincareHalfPlaneOpens)
    (a c w : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x) :
    poincareHalfPlaneMetric.leviCivitaConnection.curvatureTensor x a c w =
      -(poincareHalfPlaneMetric x c w • a - poincareHalfPlaneMetric x a w • c) := by
  have hx1 : (x : Fin 2 → ℝ) 1 ≠ 0 := ne_of_gt x.property
  let a' : Fin 2 → ℝ := a
  let c' : Fin 2 → ℝ := c
  let w' : Fin 2 → ℝ := w
  have hpcw : poincareHalfPlaneMetric x c w =
      ((x : Fin 2 → ℝ) 1 ^ 2)⁻¹ * (-c' 0 * w' 0 + c' 1 * w' 1) :=
    poincareHalfPlaneMetric_apply x c w
  have hpaw : poincareHalfPlaneMetric x a w =
      ((x : Fin 2 → ℝ) 1 ^ 2)⁻¹ * (-a' 0 * w' 0 + a' 1 * w' 1) :=
    poincareHalfPlaneMetric_apply x a w
  have hgoal :
      (poincareHalfPlaneMetric.leviCivitaConnection.curvatureTensor x a' c' w' : Fin 2 → ℝ) =
        -(poincareHalfPlaneMetric x c w • a' - poincareHalfPlaneMetric x a w • c') := by
    rw [poincareHalfPlaneMetric.curvatureTensor_ofOpen_eq
      poincareHalfPlaneMetric_eq_poincareBilinCLM (fun y _ ↦ poincareGamma_symm y)
      (fun y hy ↦ poincareGamma_compat hy) x a' c' w',
      fderiv_poincareGamma hx1, fderiv_poincareGamma hx1, poincareGamma_apply, poincareGamma_apply,
      poincareGamma_apply, poincareGamma_apply, hpcw, hpaw]
    refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hx1]
      ring
    · simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hx1]
      ring
  exact hgoal

/-- The 2D Lorentzian Poincaré half-plane metric has constant negative scalar curvature `-2`. -/
theorem scalarCurvature_poincareHalfPlaneMetric (x : poincareHalfPlaneOpens) :
    poincareHalfPlaneMetric.scalarCurvature
      poincareHalfPlaneMetric.leviCivitaConnection x = -2 := by
  let b := poincareOrthoBasis x
  let ε : Fin 2 → ℝ := ![-1, 1]
  have hε : ∀ i, ε i ^ 2 = 1 := fun i ↦ by fin_cases i <;> norm_num [ε]
  have hb : ∀ i j, poincareHalfPlaneMetric x (b i) (b j) = if i = j then ε i else 0 :=
    poincareHalfPlaneMetric_poincareOrthoBasis x
  rw [poincareHalfPlaneMetric.scalarCurvature_eq_sum_pseudoOrthonormal
    poincareHalfPlaneMetric.leviCivitaConnection x b ε hε hb]
  simp only [Fin.sum_univ_two,
    ContMDiffNondegenerateMetric.ricciTensor_eq_sum_pseudoOrthonormal
      poincareHalfPlaneMetric poincareHalfPlaneMetric.leviCivitaConnection x b ε hε hb,
    curvatureTensor_poincareHalfPlaneMetric]
  have h00 : poincareHalfPlaneMetric x (b 0) (b 0) = -1 := (hb 0 0).trans (by norm_num [ε])
  have h01 : poincareHalfPlaneMetric x (b 0) (b 1) = 0 := (hb 0 1).trans (by norm_num [ε])
  have h10 : poincareHalfPlaneMetric x (b 1) (b 0) = 0 := (hb 1 0).trans (by norm_num [ε])
  have h11 : poincareHalfPlaneMetric x (b 1) (b 1) = 1 := (hb 1 1).trans (by norm_num [ε])
  simp only [ε, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, map_sub, map_smul,
    neg_apply, sub_apply, smul_apply, smul_eq_mul]
  rw [h00, h01, h10, h11]
  ring

end PoincareHalfPlane

end PseudoRiemannian

end

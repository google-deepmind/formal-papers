module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerRicci.Basic
public import PaperLib.Geometry.Contact.SasakianSphere
public import PaperLib.Geometry.MinimalSurface.SubmanifoldMeanCurvature
public import PaperLib.Geometry.Riemannian.SecondFundamentalForm
public import PaperLib.Geometry.Riemannian.SubmersionCurvature
public import PaperLib.Geometry.Riemannian.SubmersionGeodesic
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
public import TauCeti.Geometry.Contact.Isotropic
public import TauCeti.Geometry.Contact.Pullback
public import TauCeti.Geometry.Contact.Sphere
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Submersion
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Chern
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Clutching
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Conjugation
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.FubiniStudy
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Generator
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.HolomorphicSphere
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Hopf.Basic
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Hopf.Principal
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Kahler
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Basic
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Class
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Contracted
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Homotopic
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Incidence
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Map
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.SphereModuli
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Tangent
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.ThreePointed
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Projectivization
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Symplectic
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Unitary
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
public import TauCeti.Geometry.Symplectic.CompatibleMetric
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Lagrangian.Immersion

import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Submersion.Integrability
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.Geometry.Manifold.Topology

/-!
# The Hopf Riemannian Submersion onto `ℂPⁿ(4)` and Horizontal Lift Geometry

Canonical Fubini–Study Kähler and Riemannian structure on `ComplexProjectiveSpace n` of constant
holomorphic sectional curvature `4` (`ℂPⁿ(4)`), Riemannian submersion structure of the Hopf
fibration `mk n : S²ⁿ⁺¹ → ℂPⁿ(4)` (plus real-model `hopfProjReal`), and horizontal lift geometry:
smooth horizontal lifts of isometric or Lagrangian immersions along `mk n` are isometric or
Legendrian immersions, respectively, with horizontal-lift formulas and norm preservation for the
second fundamental form and mean curvature.

## Main declarations

- `TauCeti.ComplexProjectiveSpace.complexSphereContactForm`,
  `TauCeti.ComplexProjectiveSpace.complexSphereSasakianStructure`.
- `TauCeti.ComplexProjectiveSpace.fubiniStudyKahlerFormFour`,
  `TauCeti.ComplexProjectiveSpace.isKahler_fubiniStudyKahlerFormFour`,
  `TauCeti.ComplexProjectiveSpace.mextDeriv_fubiniStudyKahlerFormFour`,
  `TauCeti.ComplexProjectiveSpace.isNondegenerate_fubiniStudyKahlerFormFour`,
  `TauCeti.ComplexProjectiveSpace.mpullback_mk_fubiniStudyKahlerFormFour`,
  `TauCeti.ComplexProjectiveSpace.instRiemannianBundle`,
  `TauCeti.ComplexProjectiveSpace.instIsContMDiffRiemannianBundle`.
- `TauCeti.ComplexProjectiveSpace.isRiemannianSubmersion_mk`,
  `TauCeti.ComplexProjectiveSpace.holomorphicSectionalCurvature_eq_four`.
- `TauCeti.ComplexProjectiveSpace.complexToRealSphereIsometry`,
  `TauCeti.ComplexProjectiveSpace.hopfProjReal`,
  `TauCeti.ComplexProjectiveSpace.isRiemannianSubmersion_hopfProjReal`.
- `TauCeti.ComplexProjectiveSpace.isIsometricImmersion_of_horizontalLift`,
  `TauCeti.ComplexProjectiveSpace.isLegendrianImmersion_of_horizontalLift`,
  `TauCeti.ComplexProjectiveSpace.manifoldSecondFundamentalForm_horizontalLift_mk`,
  `TauCeti.ComplexProjectiveSpace.norm_manifoldSecondFundamentalForm_horizontalLift_mk`,
  `TauCeti.ComplexProjectiveSpace.immersionMeanCurvature_horizontalLift_mk`,
  `TauCeti.ComplexProjectiveSpace.norm_immersionMeanCurvature_horizontalLift_mk`.
-/

public section

noncomputable section

open Bundle ComplexConjugate CovariantDerivative Filter Function Manifold Metric Module Set
open PaperLib.Geometry.MinimalSurface
  TauCeti.Manifold Topology
open PaperLib.Geometry.Riemannian
open scoped Bundle ContDiff InnerProductSpace Manifold Matrix TauCeti TauCeti.ComplexManifold
  Topology

namespace TauCeti.ComplexProjectiveSpace

/-! ### 1. Complex Euclidean Complex Structure, Sphere Contact Form, and Hopf Smooth Submersion -/

/-- Orthogonal linear complex structure `v ↦ i • v` on `EuclideanSpace ℂ (Fin (n + 1))`. -/
def complexMulI (n : ℕ) : EuclideanSpace ℂ (Fin (n + 1)) →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (n + 1)) where
  toLinearMap :=
    { toFun v := Complex.I • v
      map_add' u v := smul_add Complex.I u v
      map_smul' r v := by
        rw [RingHom.id_apply, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, mul_comm,
          ← smul_smul] }
  norm_map' v := by change ‖Complex.I • v‖ = ‖v‖; rw [norm_smul, Complex.norm_I, one_mul]

/-- Unfolding lemma for `complexMulI`. -/
@[simp, grind =]
theorem complexMulI_apply (n : ℕ) (v : EuclideanSpace ℂ (Fin (n + 1))) :
    complexMulI n v = Complex.I • v := by rfl

/-- `complexMulI` squares to `-id`. -/
@[grind =]
theorem complexMulI_sq (n : ℕ) (v : EuclideanSpace ℂ (Fin (n + 1))) :
    complexMulI n (complexMulI n v) = -v := by simp [smul_smul]

/-- Canonical Sasakian structure on `S²ⁿ⁺¹ ⊂ EuclideanSpace ℂ (Fin (n + 1))` induced by `i • ·`. -/
def complexSphereSasakianStructure (n : ℕ) :
    Manifold.AlmostContactMetricStructure (𝓡 (2 * n + 1))
      (sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :=
  Manifold.sphereSasakianStructure (n := n) (complexMulI n) (complexMulI_sq n)

/-- Unfolding lemma for `complexSphereSasakianStructure`. -/
theorem complexSphereSasakianStructure_def (n : ℕ) :
    complexSphereSasakianStructure n =
      Manifold.sphereSasakianStructure (n := n) (complexMulI n) (complexMulI_sq n) := by rfl

private theorem sphereContactForm_eq_neg_half_η {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ} [Fact (finrank ℝ F = 2 * n + 2)]
    (J : F →ₗᵢ[ℝ] F) (hJ : ∀ v, J (J v) = -v) (σ : SymplecticForm F)
    (hσ : ∀ u v, σ u v = inner ℝ (J u) v)
    (p : sphere (0 : F) 1) (u : TangentSpace (𝓡 (2 * n + 1)) p) :
    (σ.sphereContactForm (2 * n + 1)).val p ![u] =
      -(2⁻¹ : ℝ) * (Manifold.sphereSasakianStructure (n := n) J hJ).η p u := by
  let U : F := mvfderiv (𝓡 (2 * n + 1)) ((↑) : sphere (0 : F) 1 → F) p u
  rw [SymplecticForm.sphereContactForm_apply, hσ, Manifold.sphereSasakianStructure_η_apply]
  have h := J.inner_map_map (J (p : F)) U
  rw [hJ, inner_neg_left, real_inner_comm (J U) (p : F)] at h
  change 2⁻¹ * inner ℝ (J (p : F)) U = -(2⁻¹ : ℝ) * inner ℝ (J U) (p : F); linarith

private theorem imInnerSymplecticForm_euclideanSpace_eq_real_inner (n : ℕ)
    (u v : EuclideanSpace ℂ (Fin (n + 1))) :
    imInnerSymplecticForm (EuclideanSpace ℂ (Fin (n + 1))) u v = inner ℝ (Complex.I • u) v := by
  rw [imInnerSymplecticForm_apply, PiLp.inner_apply, PiLp.inner_apply, Complex.im_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [RCLike.inner_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- Standard contact `1`-form `α = -(1 / 2) η` on `S²ⁿ⁺¹ ⊂ EuclideanSpace ℂ (Fin (n + 1))`. -/
def complexSphereContactForm (n : ℕ) :
    SmoothForm (𝓡 (2 * n + 1)) (sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) ℝ 1 :=
  (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (n + 1)))).sphereContactForm (2 * n + 1)

/-- Unfolding lemma for `complexSphereContactForm`. -/
theorem complexSphereContactForm_def (n : ℕ) :
    complexSphereContactForm n =
      (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (n + 1)))).sphereContactForm (2 * n + 1) := by
  rfl

/-- `complexSphereContactForm n` is a contact form on `S²ⁿ⁺¹`. -/
theorem isContactForm_complexSphereContactForm (n : ℕ) :
    (complexSphereContactForm n).IsContactForm :=
  (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (n + 1)))).isContactForm_sphereContactForm
    (n := 2 * n + 1)

/-- Pointwise comparison `α_p(u) = -(1 / 2) * η_p(u)`. -/
theorem complexSphereContactForm_apply_eq_neg_half_η (n : ℕ)
    (p : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) (u : TangentSpace (𝓡 (2 * n + 1)) p) :
    (complexSphereContactForm n).val p ![u] =
      -(2⁻¹ : ℝ) * (complexSphereSasakianStructure n).η p u :=
  sphereContactForm_eq_neg_half_η (complexMulI n) (complexMulI_sq n)
    (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (n + 1))))
    (imInnerSymplecticForm_euclideanSpace_eq_real_inner n) p u

/-- Scalar multiplication by a unit complex number on `ℂⁿ⁺¹` as a real linear isometry
equivalence. -/
def circleMulEquiv (n : ℕ) (c : sphere (0 : ℂ) 1) :
    EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (n + 1)) where
  toFun v := (c : ℂ) • v
  map_add' := smul_add (c : ℂ)
  map_smul' r v := by
    rw [RingHom.id_apply, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, mul_comm, ← smul_smul]
  invFun v := ((c⁻¹ : sphere (0 : ℂ) 1) : ℂ) • v
  left_inv v := by
    change (c⁻¹ : ℂ) • ((c : ℂ) • v) = v
    rw [smul_smul, inv_mul_cancel₀ (ne_zero_of_mem_unit_sphere c), one_smul]
  right_inv v := by
    change (c : ℂ) • ((c⁻¹ : ℂ) • v) = v
    rw [smul_smul, mul_inv_cancel₀ (ne_zero_of_mem_unit_sphere c), one_smul]
  norm_map' v := by change ‖(c : ℂ) • v‖ = ‖v‖; rw [norm_smul, norm_eq_of_mem_sphere c, one_mul]

/-- Evaluation of `circleMulEquiv n c` as complex scalar multiplication by `(c : ℂ)`. -/
@[simp, grind =]
theorem circleMulEquiv_apply (n : ℕ) (c : sphere (0 : ℂ) 1)
    (v : EuclideanSpace ℂ (Fin (n + 1))) :
    circleMulEquiv n c v = (c : ℂ) • v := by
  rfl

private def projNonzero (n : ℕ) (v : EuclideanSpace ℂ (Fin (n + 1))) : ComplexProjectiveSpace n :=
  if hv : v = 0 then mk n ⟨EuclideanSpace.single 0 1, by simp⟩
  else mk n ⟨(‖v‖⁻¹ : ℝ) • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩

private theorem projNonzero_coe_sphere (n : ℕ) (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    projNonzero n (x : EuclideanSpace ℂ (Fin (n + 1))) = mk n x := by
  simp [projNonzero, ne_zero_of_mem_unit_sphere x, norm_eq_of_mem_sphere x]

private theorem contMDiffAt_projNonzero_complex (n : ℕ)
    {v : EuclideanSpace ℂ (Fin (n + 1))} (hv : v ≠ 0) :
    ContMDiffAt 𝓘(ℂ, EuclideanSpace ℂ (Fin (n + 1))) 𝓘(ℂ, Fin n → ℂ) ∞ (projNonzero n) v := by
  obtain ⟨k, hvk⟩ : ∃ k : Fin (n + 1), v k ≠ 0 := by
    by_contra h; exact hv (by ext k; exact not_ne_iff.mp fun hvk ↦ h ⟨k, hvk⟩)
  let g : EuclideanSpace ℂ (Fin (n + 1)) → (Fin n → ℂ) := fun w j ↦ w (k.succAbove j) / w k
  have hg : ContDiffAt ℂ ∞ g v := contDiffAt_pi.mpr fun j ↦
    ((EuclideanSpace.proj (𝕜 := ℂ) (k.succAbove j)).contDiff.contDiffAt).div
      ((EuclideanSpace.proj (𝕜 := ℂ) k).contDiff.contDiffAt) hvk
  refine ((contMDiff_affineChart_symm k ∞).contMDiffAt.comp v hg.contMDiffAt).congr_of_eventuallyEq
    ?_
  filter_upwards [(isOpen_ne_fun (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℂ) k)
    continuous_const).mem_nhds hvk] with w hwk
  have hw0 : w ≠ 0 := fun h0 ↦ hwk (by simp [h0])
  have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
  let u : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 := ⟨(‖w‖⁻¹ : ℝ) • w, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hwn]⟩
  rw [show projNonzero n w = mk n u by simp [projNonzero, u, hw0]]
  have hgw : g w = fun j ↦ ratio k (k.succAbove j) (mk n u) := by
    ext j; simp only [g, ratio_mk, u, PiLp.smul_apply, Complex.real_smul]
    rw [mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hwn))]
  change mk n u = (affineChart k).symm (g w)
  rw [affineChart_symm_apply, hgw,
    affineParam_ratio k (by rw [mk_mem_affineOpen_iff]; simp [u, hwn, hwk])]

private theorem mfderiv_projNonzero_self (n : ℕ)
    (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin (n + 1))) 𝓘(ℝ, Fin n → ℂ) (projNonzero n) (x : _)
      ((x : EuclideanSpace ℂ (Fin (n + 1))) : _) = 0 := by
  let E := EuclideanSpace ℂ (Fin (n + 1)); let γ : ℝ → E := fun t ↦ (1 + t) • (x : E)
  have hγ_has : HasDerivAt γ (x : E) 0 := by
    simpa [γ, one_smul] using ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const (x : E)
  have hγ0 : γ 0 = (x : E) := by simp [γ]
  have hproj_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℂ) (projNonzero n) (γ 0) := by
    rw [hγ0]; exact (by simpa only [modelWithCornersSelf_restrictScalars] using
      (contMDiffAt_projNonzero_complex n (ne_zero_of_mem_unit_sphere x)).restrictScalars ℝ :
        ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℂ) ∞ (projNonzero n) (x : E)).mdifferentiableAt (by simp)
  have hconst : (projNonzero n) ∘ γ =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ mk n x := by
    filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
    have hr : 0 < 1 + t := by linarith
    have hrx := smul_ne_zero hr.ne' (ne_zero_of_mem_unit_sphere x)
    change projNonzero n ((1 + t) • (x : E)) = mk n x
    rw [show projNonzero n ((1 + t) • (x : E)) = mk n ⟨(‖(1 + t) • (x : E)‖⁻¹ : ℝ) •
      ((1 + t) • (x : E)), by rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hrx)]⟩ by simp [projNonzero, hrx]]
    congr 1; ext1
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere x, smul_smul,
      inv_mul_cancel₀ hr.ne']
  have hm : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℂ) ((projNonzero n) ∘ γ) 0 = 0 := by
    rw [hconst.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero]
  have happ : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℂ) (projNonzero n) (γ 0)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0 (1 : ℝ)) = 0 :=
    (mfderiv_comp_apply (0 : ℝ) hproj_diff hγ_has.differentiableAt.mdifferentiableAt 1).symm.trans
      (by rw [hm]; rfl)
  have hdγ : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0 (1 : ℝ) = (x : E) := by
    rw [mfderiv_eq_fderiv, hγ_has.hasFDerivAt.fderiv]
    change ContinuousLinearMap.toSpanSingleton ℝ (x : E) 1 = (x : E); simp
  have hcast : ∀ (y : E), y = (x : E) → ∀ u : TangentSpace 𝓘(ℝ, E) y, (u : E) = (x : E) →
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℂ) (projNonzero n) y u = 0 →
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℂ) (projNonzero n) (x : E) ((x : E) : _) = 0 := by
    rintro y rfl u rfl h0; exact h0
  exact hcast (γ 0) hγ0 _ hdγ happ

private theorem mfderiv_projNonzero_complexMulI (n : ℕ)
    (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) (w : EuclideanSpace ℂ (Fin (n + 1))) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin (n + 1))) 𝓘(ℝ, Fin n → ℂ) (projNonzero n) (x : _)
      ((Complex.I • w : EuclideanSpace ℂ (Fin (n + 1))) : _) =
      SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) (ComplexProjectiveSpace n)
        (projNonzero n (x : _))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin (n + 1))) 𝓘(ℝ, Fin n → ℂ) (projNonzero n)
          (x : _) (w : _)) := by
  let E := EuclideanSpace ℂ (Fin (n + 1)); let wT : TangentSpace 𝓘(ℝ, E) (x : E) := w
  have hps := (isPseudoholomorphicAt_ofComplexManifold_iff (E := E) (E' := Fin n → ℂ)
    (f := projNonzero n) (x := (x : E))).mpr
    ((contMDiffAt_projNonzero_complex n (ne_zero_of_mem_unit_sphere x)).mdifferentiableAt (by simp))
  have hlin := (isComplexLinearMap_iff_apply _ _ _).mp hps.derivative_isComplexLinear wT
  have hsrc : ((SmoothAlmostComplexStructure.ofComplexManifold E E).almostComplexStructureAt
      (x : E)).toLinearMap wT = ((Complex.I • w : E) : TangentSpace 𝓘(ℝ, E) (x : E)) :=
    (SmoothAlmostComplexStructure.almostComplexStructureAt_apply _ (x : E) wT).trans
      (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) (x : E) w)
  rw [hps.hasMFDerivAt.mfderiv]
  exact (congrArg _ hsrc.symm).trans
    (hlin.trans (SmoothAlmostComplexStructure.almostComplexStructureAt_apply _ _ _))

private theorem mfderiv_mk_eq_mfderiv_projNonzero (n : ℕ)
    (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) (u : TangentSpace (𝓡 (2 * n + 1)) x) :
    mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) (mk n) x u =
      tangentSpaceCast 𝓘(ℝ, Fin n → ℂ) (projNonzero n (x : _)) (mk n x)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin (n + 1))) 𝓘(ℝ, Fin n → ℂ) (projNonzero n) (x : _)
          (mvfderiv (𝓡 (2 * n + 1))
            (Subtype.val : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 →
              EuclideanSpace ℂ (Fin (n + 1))) x u)) := by
  let E := EuclideanSpace ℂ (Fin (n + 1))
  have hproj_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℂ) (projNonzero n) (x : E) :=
    (by simpa only [modelWithCornersSelf_restrictScalars] using
      (contMDiffAt_projNonzero_complex n (ne_zero_of_mem_unit_sphere x)).restrictScalars ℝ :
        ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℂ) ∞ (projNonzero n) (x : E)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp_apply x hproj_diff
    ((contMDiff_coe_sphere (m := 1) x).mdifferentiableAt one_ne_zero) u
  have hmv : mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, E) (Subtype.val : sphere (0 : E) 1 → E) x u =
      mvfderiv (𝓡 (2 * n + 1)) (Subtype.val : sphere (0 : E) 1 → E) x u :=
    ((mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply (I := 𝓡 (2 * n + 1))
      (Subtype.val : sphere (0 : E) 1 → E) x u).trans (NormedSpace.fromTangentSpace_apply _ _)).symm
  rw [hmv] at hcomp
  have hcast : ∀ (f g : sphere (0 : E) 1 → ComplexProjectiveSpace n), f = g →
      mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) f x u =
        tangentSpaceCast 𝓘(ℝ, Fin n → ℂ) (g x) (f x) (mfderiv _ _ g x u) := by
    rintro f g rfl; simp [tangentSpaceCast]
  rw [hcast (mk n) ((projNonzero n) ∘ (↑)) (funext fun y ↦ (projNonzero_coe_sphere n y).symm)]
  exact congrArg (tangentSpaceCast 𝓘(ℝ, Fin n → ℂ) (projNonzero n (x : E)) (mk n x)) hcomp

/-- `mfderiv (mk n) x` annihilates `(complexSphereSasakianStructure n).ξ x`. -/
theorem mfderiv_mk_ξ_eq_zero (n : ℕ) (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) (mk n) x
      ((complexSphereSasakianStructure n).ξ x) = 0 := by
  change (complexSphereSasakianStructure n).ξ x ∈
    (mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) (mk n) x).ker
  rw [ker_mfderiv_mk, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
    complexSphereSasakianStructure_def, mvfderiv_coe_sphereSasakianStructure_ξ, complexMulI_apply]
  exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)

/-- `mfderiv (mk n) x` intertwines `(complexSphereSasakianStructure n).φ x` with
`ofComplexManifold`. -/
theorem mfderiv_mk_φ (n : ℕ) (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (u : TangentSpace (𝓡 (2 * n + 1)) x) :
    mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) (mk n) x ((complexSphereSasakianStructure n).φ x u) =
      SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) (ComplexProjectiveSpace n)
        (mk n x) (mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) (mk n) x u) := by
  let E := EuclideanSpace ℂ (Fin (n + 1))
  let dp := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℂ) (projNonzero n) (x : E)
  let U : E := mvfderiv (𝓡 (2 * n + 1)) ((↑) : sphere (0 : E) 1 → E) x u
  let ηu : ℝ := (sphereSasakianStructure (n := n) (complexMulI n) (complexMulI_sq n)).η x u
  let v1 : TangentSpace 𝓘(ℝ, E) (x : E) := (Complex.I • U : E)
  let v2 : TangentSpace 𝓘(ℝ, E) (x : E) := (x : E)
  rw [mfderiv_mk_eq_mfderiv_projNonzero, mfderiv_mk_eq_mfderiv_projNonzero,
    complexSphereSasakianStructure_def, mvfderiv_coe_sphereSasakianStructure_φ, complexMulI_apply]
  change tangentSpaceCast 𝓘(ℝ, Fin n → ℂ) (projNonzero n (x : E)) (mk n x) (dp (v1 - ηu • v2)) = _
  rw [dp.map_sub v1 (ηu • v2), dp.map_smul ηu v2]
  change tangentSpaceCast _ _ _ (dp ((Complex.I • U : E) : _) - ηu • dp ((x : E) : _)) = _
  rw [mfderiv_projNonzero_self, smul_zero, sub_zero, mfderiv_projNonzero_complexMulI]
  have hcast : ∀ (p q : ComplexProjectiveSpace n), p = q → ∀ v : TangentSpace 𝓘(ℝ, Fin n → ℂ) p,
      tangentSpaceCast _ p q (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) _ p v) =
      SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) _ q (tangentSpaceCast _ p q v) :=
    by rintro p q rfl v; rfl
  exact hcast _ _ (projNonzero_coe_sphere n x) _

/-- `ker (mfderiv (mk n) x) = ℝ ∙ (complexSphereSasakianStructure n).ξ x`. -/
theorem ker_mfderiv_mk_eq_span_ξ (n : ℕ) (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    (mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) (mk n) x).ker =
      ℝ ∙ (complexSphereSasakianStructure n).ξ x := by
  rw [ker_mfderiv_mk]
  ext v
  simp only [Submodule.mem_comap, Submodule.mem_span_singleton, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨-r, injective_mvfderiv_subtypeVal_sphere x ?_⟩
    rw [map_smul, complexSphereSasakianStructure_def, mvfderiv_coe_sphereSasakianStructure_ξ,
      complexMulI_apply, smul_neg, neg_smul, neg_neg, hr]
  · rintro ⟨r, rfl⟩
    refine ⟨-r, ?_⟩
    rw [map_smul, complexSphereSasakianStructure_def, mvfderiv_coe_sphereSasakianStructure_ξ,
      complexMulI_apply, smul_neg, neg_smul]

/-- `(ker (mfderiv (mk n) x))ᗮ = (complexSphereContactForm n).kerDistribution x`. -/
theorem orthogonal_ker_mfderiv_mk_eq_kerDistribution (n : ℕ)
    (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    (mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) (mk n) x).kerᗮ =
      (complexSphereContactForm n).kerDistribution x := by
  ext v; rw [ker_mfderiv_mk_eq_span_ξ, Submodule.mem_orthogonal_singleton_iff_inner_left,
    SmoothForm.mem_kerDistribution, complexSphereContactForm_apply_eq_neg_half_η,
    (complexSphereSasakianStructure n).inner_ξ_right]
  constructor <;> intro h <;> linarith

/-! ### 2. Fubini–Study `ℂPⁿ(4)` Kähler Structure, Hopf Submersion, and Curvature `4` -/

/-- Canonical Fubini–Study Kähler `2`-form `ω_FS(4) = π • ω_FS` on `ComplexProjectiveSpace n`,
normalized to constant holomorphic sectional curvature `4` so that `mk n : S²ⁿ⁺¹ → ℂPⁿ(4)` is a
Riemannian submersion. -/
def fubiniStudyKahlerFormFour (n : ℕ) : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) (ComplexProjectiveSpace n) :=
  Real.pi • fubiniStudyForm n

/-- Unfolding lemma for `fubiniStudyKahlerFormFour`. -/
theorem fubiniStudyKahlerFormFour_def (n : ℕ) :
    fubiniStudyKahlerFormFour n = Real.pi • fubiniStudyForm n := by rfl

/-- `mk n^* (fubiniStudyKahlerFormFour n) = d(complexSphereContactForm n)`. -/
@[simp]
theorem mpullback_mk_fubiniStudyKahlerFormFour (n : ℕ) :
    SmoothForm.mpullback (mk n) (contMDiff_mk ∞) (fubiniStudyKahlerFormFour n) =
      mextDerivₗ (𝓡 (2 * n + 1)) 1 (complexSphereContactForm n) := by
  rw [fubiniStudyKahlerFormFour_def, SmoothForm.mpullback_smul, mpullback_mk_fubiniStudyForm,
    smul_inv_smul₀ Real.pi_ne_zero]
  ext x v
  rw [show v = ![v 0, v 1] by ext i; fin_cases i <;> rfl, SmoothForm.mpullback_apply,
    mextDerivₗ_apply, complexSphereContactForm_def,
    SymplecticForm.mextDeriv_sphereContactForm_apply,
    show (fun i ↦ mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, EuclideanSpace ℂ (Fin (n + 1))) Subtype.val x
      (![v 0, v 1] i)) =
      ![mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, EuclideanSpace ℂ (Fin (n + 1))) Subtype.val x (v 0),
        mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, EuclideanSpace ℂ (Fin (n + 1))) Subtype.val x (v 1)] by
      ext i; fin_cases i <;> rfl,
    ← SmoothBundleForm.eval₂_apply]
  exact ((imInnerSymplecticForm (EuclideanSpace ℂ (Fin (n + 1)))).constSmooth_apply _ _ _).trans
    (congrArg₂ (fun a b ↦ imInnerSymplecticForm (EuclideanSpace ℂ (Fin (n + 1))) a b)
      ((mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply _ _ _).trans
        (NormedSpace.fromTangentSpace_apply _ _)).symm
      ((mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply _ _ _).trans
        (NormedSpace.fromTangentSpace_apply _ _)).symm)

/-- `d(complexSphereContactForm n)` is basic for the Hopf projection `mk n`. -/
theorem isBasic_mextDeriv_complexSphereContactForm (n : ℕ) :
    RoughForm.IsBasic (V := ℝ) 𝓘(ℝ, Fin n → ℂ) (mk n)
      (mextDerivₗ (𝓡 (2 * n + 1)) 1 (complexSphereContactForm n)).val := by
  rw [← mpullback_mk_fubiniStudyKahlerFormFour n, SmoothForm.coe_mpullback]
  exact RoughForm.isBasic_mpullback _

/-- Evaluation of `fubiniStudyKahlerFormFour n` on pushed-forward tangent vectors from `S²ⁿ⁺¹`. -/
theorem eval₂_fubiniStudyKahlerFormFour_mfderiv_mk (n : ℕ)
    (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) (u v : TangentSpace (𝓡 (2 * n + 1)) x) :
    (fubiniStudyKahlerFormFour n).eval₂ (mk n x)
        (mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) (mk n) x u)
        (mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) (mk n) x v) =
      inner ℝ (Complex.I • mvfderiv (𝓡 (2 * n + 1))
        (Subtype.val : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 →
          EuclideanSpace ℂ (Fin (n + 1))) x u)
        (mvfderiv (𝓡 (2 * n + 1))
          (Subtype.val : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 →
            EuclideanSpace ℂ (Fin (n + 1))) x v) := by
  rw [fubiniStudyKahlerFormFour_def, SmoothForm.eval₂_smul, eval₂_fubiniStudyForm_mfderiv_mk,
    smul_eq_mul, mul_div_cancel₀ _ Real.pi_ne_zero, ← imInnerSymplecticForm_apply,
    imInnerSymplecticForm_euclideanSpace_eq_real_inner]

/-- `fubiniStudyKahlerFormFour n` is a Kähler form on `ComplexProjectiveSpace n`. -/
theorem isKahler_fubiniStudyKahlerFormFour (n : ℕ) :
    (fubiniStudyKahlerFormFour n).IsKahlerForm (Fin n → ℂ) :=
  (isKahler_fubiniStudyForm n).smul_of_pos Real.pi_pos

/-- `fubiniStudyKahlerFormFour n` is `d`-closed (`mextDeriv = 0`). -/
@[simp]
theorem mextDeriv_fubiniStudyKahlerFormFour (n : ℕ) :
    mextDeriv (I := 𝓘(ℝ, Fin n → ℂ)) (fubiniStudyKahlerFormFour n).val = 0 :=
  (SmoothForm.isClosed_def _).mp (isKahler_fubiniStudyKahlerFormFour n).isClosed

/-- `fubiniStudyKahlerFormFour n` is fiberwise nondegenerate. -/
theorem isNondegenerate_fubiniStudyKahlerFormFour (n : ℕ) :
    (fubiniStudyKahlerFormFour n).IsNondegenerate :=
  (isKahler_fubiniStudyKahlerFormFour n).isSymplectic.isNondegenerate

/-- `fubiniStudyKahlerFormFour n` is a symplectic `2`-form on `ComplexProjectiveSpace n`. -/
theorem isSymplectic_fubiniStudyKahlerFormFour (n : ℕ) :
    (fubiniStudyKahlerFormFour n).IsSymplectic :=
  (isKahler_fubiniStudyKahlerFormFour n).isSymplectic

/-- Smooth Fubini–Study Riemannian metric on `ComplexProjectiveSpace n` (`ℂPⁿ(4)`). -/
def fubiniStudyRiemannianMetricFour (n : ℕ) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℂ) ∞ (Fin n → ℂ)
      (fun p : ComplexProjectiveSpace n ↦ TangentSpace 𝓘(ℝ, Fin n → ℂ) p) :=
  (isKahler_fubiniStudyKahlerFormFour n).toContMDiffRiemannianMetric

/-- `ComplexProjectiveSpace n` carries the Fubini–Study `ℂPⁿ(4)` `RiemannianBundle` instance. -/
instance instRiemannianBundle (n : ℕ) :
    RiemannianBundle (fun p : ComplexProjectiveSpace n ↦ TangentSpace 𝓘(ℝ, Fin n → ℂ) p) :=
  ⟨(fubiniStudyRiemannianMetricFour n).toRiemannianMetric⟩

/-- Smoothness instance for the Fubini–Study `ℂPⁿ(4)` Riemannian metric. -/
instance instIsContMDiffRiemannianBundle (n : ℕ) :
    IsContMDiffRiemannianBundle 𝓘(ℝ, Fin n → ℂ) ∞ (Fin n → ℂ)
      (fun p : ComplexProjectiveSpace n ↦ TangentSpace 𝓘(ℝ, Fin n → ℂ) p) :=
  Bundle.instIsContMDiffRiemannianBundle (fubiniStudyRiemannianMetricFour n)

/-- Pointwise inner product formula for `ℂPⁿ(4)`: `⟪u, v⟫ = ω_FS(4)(u, J v)`. -/
theorem inner_tangentSpace_eq_eval₂ (n : ℕ) (p : ComplexProjectiveSpace n)
    (u v : TangentSpace 𝓘(ℝ, Fin n → ℂ) p) :
    inner ℝ u v = (fubiniStudyKahlerFormFour n).eval₂ p u
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) _ p v) :=
  (isKahler_fubiniStudyKahlerFormFour n).toContMDiffRiemannianMetric_inner p u v

/-- `ofComplexManifold` on `ℂPⁿ(4)` is Riemannian-Hermitian. -/
theorem isRiemannianHermitian_ofComplexManifold (n : ℕ) :
    (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ)
      (ComplexProjectiveSpace n)).IsRiemannianHermitian := fun p u v ↦ by
  rw [inner_tangentSpace_eq_eval₂, inner_tangentSpace_eq_eval₂]
  exact SmoothTwoForm.invariant_iff.mp (isKahler_fubiniStudyKahlerFormFour n).invariant p u _

/-- **Hopf Riemannian Submersion Theorem.** `mk n : S²ⁿ⁺¹ → ℂPⁿ(4)` is a Riemannian submersion. -/
theorem isRiemannianSubmersion_mk (n : ℕ) :
    IsRiemannianSubmersion (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) (mk n) where
  isSubmersion := isSubmersion_mk ∞
  norm_mfderiv x v hv := by
    have hη : (complexSphereSasakianStructure n).η x v = 0 := by
      rw [orthogonal_ker_mfderiv_mk_eq_kerDistribution, SmoothForm.mem_kerDistribution,
        complexSphereContactForm_apply_eq_neg_half_η] at hv; linarith
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    rw [← real_inner_self_eq_norm_sq, inner_tangentSpace_eq_eval₂, ← mfderiv_mk_φ,
      eval₂_fubiniStudyKahlerFormFour_mfderiv_mk, complexSphereSasakianStructure_def,
      mvfderiv_coe_sphereSasakianStructure_φ]
    change inner ℝ _ (complexMulI n _ - (complexSphereSasakianStructure n).η x v • _) = ‖v‖ ^ 2
    rw [hη, zero_smul, sub_zero, complexMulI_apply, real_inner_self_eq_norm_sq, norm_smul,
      Complex.norm_I, one_mul, ← norm_tangentSpace_sphere]

/-- Horizontal lifting along `mk n` intertwines `ofComplexManifold` with `φ`. -/
theorem horizontalLift_ofComplexManifold (n : ℕ)
    (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (u : TangentSpace 𝓘(ℝ, Fin n → ℂ) (mk n x)) :
    (isRiemannianSubmersion_mk n).horizontalLift x
        (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) _ (mk n x) u) =
      (complexSphereSasakianStructure n).φ x
        ((isRiemannianSubmersion_mk n).horizontalLift x u) := by
  have hsub := isRiemannianSubmersion_mk n; set u' := hsub.horizontalLift x u
  refine ((hsub.eq_horizontalLift_iff x ((complexSphereSasakianStructure n).φ x u') _).mpr
    ⟨?_, by rw [mfderiv_mk_φ, hsub.mfderiv_horizontalLift]⟩).symm
  have h0 := (complexSphereSasakianStructure n).toAlmostContact x |>.η_φ u'
  change (complexSphereSasakianStructure n).η x ((complexSphereSasakianStructure n).φ x u') = 0
    at h0
  rw [orthogonal_ker_mfderiv_mk_eq_kerDistribution, SmoothForm.mem_kerDistribution,
    complexSphereContactForm_apply_eq_neg_half_η, h0, mul_zero]

/-- On `S²ⁿ⁺¹`, O'Neill's tensor satisfies `A_x(u, φ_x v) = ⟪u, v⟫_ℝ • ξ_x` on `(ker d(mk n))ᗮ`. -/
theorem oneillA_mk_φ (n : ℕ) (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    {u v : TangentSpace (𝓡 (2 * n + 1)) x}
    (hu : u ∈ (mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) (mk n) x).kerᗮ)
    (hv : v ∈ (mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) (mk n) x).kerᗮ) :
    (isRiemannianSubmersion_mk n).oneillA x u ((complexSphereSasakianStructure n).φ x v) =
      inner ℝ u v • (complexSphereSasakianStructure n).ξ x := by
  have hsub := isRiemannianSubmersion_mk n
  have hφ_mem (w : TangentSpace (𝓡 (2 * n + 1)) x) : (complexSphereSasakianStructure n).φ x w ∈
      (mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) (mk n) x).kerᗮ := by
    have h0 := (complexSphereSasakianStructure n).toAlmostContact x |>.η_φ w
    change (complexSphereSasakianStructure n).η x ((complexSphereSasakianStructure n).φ x w) = 0
      at h0
    rw [orthogonal_ker_mfderiv_mk_eq_kerDistribution, SmoothForm.mem_kerDistribution,
      complexSphereContactForm_apply_eq_neg_half_η, h0, mul_zero]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (ker_mfderiv_mk_eq_span_ξ n x ▸ hsub.oneillA_apply_mem_ker u (hφ_mem v))
  have hA_ξ : hsub.oneillA x u ((complexSphereSasakianStructure n).ξ x) =
      -(complexSphereSasakianStructure n).φ x u := by
    have h1 := hsub.oneillA_apply_of_eventually_mem_ker
      (V := (complexSphereSasakianStructure n).ξ)
      (((complexSphereSasakianStructure n).contMDiff_ξ x).mdifferentiableAt (by simp))
      (Eventually.of_forall (mfderiv_mk_ξ_eq_zero n)) u
    have hcov : (leviCivitaConnection (𝓡 (2 * n + 1)) (sphere (0 : _) 1))
        (complexSphereSasakianStructure n).ξ x u = -(complexSphereSasakianStructure n).φ x u := by
      rw [complexSphereSasakianStructure_def]
      exact covDeriv_ξ_sphereSasakianStructure (complexMulI n) (complexMulI_sq n) x u
    rwa [Submodule.starProjection_eq_self_iff.mpr hu, hcov,
      Submodule.starProjection_eq_self_iff.mpr (Submodule.neg_mem _ (hφ_mem u))] at h1
  have hηu : (complexSphereSasakianStructure n).η x u = 0 := by
    rw [orthogonal_ker_mfderiv_mk_eq_kerDistribution, SmoothForm.mem_kerDistribution,
      complexSphereContactForm_apply_eq_neg_half_η] at hu; linarith
  have hηv : (complexSphereSasakianStructure n).η x v = 0 := by
    rw [orthogonal_ker_mfderiv_mk_eq_kerDistribution, SmoothForm.mem_kerDistribution,
      complexSphereContactForm_apply_eq_neg_half_η] at hv; linarith
  have hcompat : inner ℝ ((complexSphereSasakianStructure n).φ x v)
      ((complexSphereSasakianStructure n).φ x u) = inner ℝ u v := by
    have h0 := (complexSphereSasakianStructure n).inner_φ_φ x v u
    change inner ℝ ((complexSphereSasakianStructure n).φ x v)
      ((complexSphereSasakianStructure n).φ x u) =
      inner ℝ v u - (complexSphereSasakianStructure n).η x v *
      (complexSphereSasakianStructure n).η x u at h0
    rw [h0, hηv, hηu, mul_zero, sub_zero, real_inner_comm]
  have hlhs : inner ℝ (hsub.oneillA x u ((complexSphereSasakianStructure n).φ x v))
      ((complexSphereSasakianStructure n).ξ x) = c := by
    rw [← hc, real_inner_smul_left, (complexSphereSasakianStructure n).inner_ξ_ξ x, mul_one]
  rw [← hc, hlhs.symm.trans ((hsub.inner_oneillA x u _ _).trans
    (by rw [hA_ξ, inner_neg_right, neg_neg, hcompat]))]

/-- **Constant Holomorphic Sectional Curvature `4` of `ℂPⁿ(4)`.** -/
theorem holomorphicSectionalCurvature_eq_four {n : ℕ} (p : ComplexProjectiveSpace n)
    {u : TangentSpace 𝓘(ℝ, Fin n → ℂ) p} (hu : u ≠ 0) :
    (leviCivitaConnection 𝓘(ℝ, Fin n → ℂ) (ComplexProjectiveSpace n)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, Fin n → ℂ)) p u
        (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ)
          (ComplexProjectiveSpace n) p u) = 4 := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) (ComplexProjectiveSpace n)
  have hJ_herm := isRiemannianHermitian_ofComplexManifold n
  obtain ⟨x, rfl⟩ := mk_surjective n p
  set r : ℝ := ‖u‖; have hr_ne : r ≠ 0 := norm_ne_zero_iff.mpr hu
  set u₀ : TangentSpace 𝓘(ℝ, Fin n → ℂ) (mk n x) := r⁻¹ • u
  have hu_eq : u = r • u₀ := by rw [smul_smul, mul_inv_cancel₀ hr_ne, one_smul]
  have hJu_eq : J (mk n x) u = r • J (mk n x) u₀ := by
    conv_lhs => rw [hu_eq]
    exact (J.toEndomorphism (mk n x)).map_smul r u₀
  have hscale :
      (leviCivitaConnection 𝓘(ℝ, Fin n → ℂ) (ComplexProjectiveSpace n)).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, Fin n → ℂ)) (mk n x) u (J (mk n x) u) =
        (leviCivitaConnection 𝓘(ℝ, Fin n → ℂ) (ComplexProjectiveSpace n)).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, Fin n → ℂ)) (mk n x) u₀
          (J (mk n x) u₀) := by
    rw [hJu_eq]; conv_lhs => rw [hu_eq]
    exact (leviCivitaConnection 𝓘(ℝ, Fin n → ℂ) _).sectionalCurvature_smul_smul
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, Fin n → ℂ)) (mk n x) u₀ (J (mk n x) u₀)
      r r hr_ne hr_ne
  rw [hscale]
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg u), inv_mul_cancel₀ hr_ne]
  have horth : Orthonormal ℝ ![u₀, J (mk n x) u₀] := orthonormal_iff_ite.mpr fun i j ↦ by
    have hself := hJ_herm.inner_apply_self (mk n x) u₀
    have hJnorm := (hJ_herm.norm_apply (mk n x) u₀).trans hu₀_norm
    fin_cases i <;> fin_cases j
    · change inner ℝ u₀ u₀ = if (0 : Fin 2) = 0 then 1 else 0
      simp only [↓reduceIte]; rw [real_inner_self_eq_norm_sq, hu₀_norm, one_pow]
    · change inner ℝ u₀ (J (mk n x) u₀) = if (0 : Fin 2) = 1 then 1 else 0
      simp only [Fin.reduceEq, ↓reduceIte]; rw [real_inner_comm, hself]
    · change inner ℝ (J (mk n x) u₀) u₀ = if (1 : Fin 2) = 0 then 1 else 0
      simp only [Fin.reduceEq, ↓reduceIte]; exact hself
    · change inner ℝ (J (mk n x) u₀) (J (mk n x) u₀) = if (1 : Fin 2) = 1 then 1 else 0
      simp only [↓reduceIte]; rw [real_inner_self_eq_norm_sq, hJnorm, one_pow]
  have hsub := isRiemannianSubmersion_mk n
  rw [(leviCivitaConnection 𝓘(ℝ, Fin n → ℂ) _).sectionalCurvature_eq_of_orthonormal
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, Fin n → ℂ)) (mk n x) u₀ (J (mk n x) u₀) horth,
    hsub.inner_curvatureTensor_eq_add_three_mul_norm_sq_horizontalLift x u₀ (J (mk n x) u₀),
    horizontalLift_ofComplexManifold]
  set ubar := hsub.horizontalLift x u₀
  have hubar_mem := hsub.horizontalLift_mem_orthogonal_ker x u₀
  have hubar_norm : ‖ubar‖ = 1 :=
    (LinearIsometry.norm_map (hsub.horizontalLift x) u₀).trans hu₀_norm
  have hη_ubar : (complexSphereSasakianStructure n).η x ubar = 0 := by
    rw [orthogonal_ker_mfderiv_mk_eq_kerDistribution, SmoothForm.mem_kerDistribution,
      complexSphereContactForm_apply_eq_neg_half_η] at hubar_mem; linarith
  have hφ_norm : ‖(complexSphereSasakianStructure n).φ x ubar‖ ^ 2 = 1 := by
    have h0 := (complexSphereSasakianStructure n).inner_φ_φ x ubar ubar
    change inner ℝ ((complexSphereSasakianStructure n).φ x ubar)
      ((complexSphereSasakianStructure n).φ x ubar) =
      inner ℝ ubar ubar - (complexSphereSasakianStructure n).η x ubar *
      (complexSphereSasakianStructure n).η x ubar at h0
    rw [← real_inner_self_eq_norm_sq, h0, hη_ubar, mul_zero, sub_zero, real_inner_self_eq_norm_sq,
      hubar_norm, one_pow]
  have hφ_orth : inner ℝ ubar ((complexSphereSasakianStructure n).φ x ubar) = 0 := by
    rw [real_inner_comm]; exact (complexSphereSasakianStructure n).inner_φ_self x ubar
  rw [curvatureTensor_sphere, real_inner_self_eq_norm_sq, hφ_norm, hφ_orth, one_smul, zero_smul,
    sub_zero, real_inner_self_eq_norm_sq, hubar_norm, one_pow,
    oneillA_mk_φ n x hubar_mem hubar_mem, real_inner_self_eq_norm_sq, hubar_norm, one_pow,
    one_smul, ← real_inner_self_eq_norm_sq, (complexSphereSasakianStructure n).inner_ξ_ξ]
  norm_num

/-! ### 3. Real Euclidean Sphere Model Bridge and Real-Model Hopf Submersion -/

section RealModelBridge

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- `complexEuclideanRealLinearIsometryEquiv (n + 1)` intertwines `complexMulI n` with
`standardComplexStructure n`. -/
theorem complexEuclideanRealLinearIsometryEquiv_complexMulI (n : ℕ)
    (v : EuclideanSpace ℂ (Fin (n + 1))) :
    complexEuclideanRealLinearIsometryEquiv (n + 1) (complexMulI n v) =
      Manifold.standardComplexStructure n
        (complexEuclideanRealLinearIsometryEquiv (n + 1) v) := by
  ext i
  rw [complexEuclideanRealLinearIsometryEquiv_apply, Manifold.standardComplexStructure_apply]
  by_cases hi : i.val % 2 = 0
  · simp only [hi, ↓reduceDIte, complexEuclideanRealLinearIsometryEquiv_apply, complexMulI_apply,
      PiLp.smul_apply, smul_eq_mul, Complex.I_mul]
    have hmod0 : (Fin.cast (Nat.mul_comm 2 (n + 1)) i).modNat = 0 :=
      Fin.ext (by simp [Fin.modNat, hi])
    have hmod1 : (Fin.cast (Nat.mul_comm 2 (n + 1))
        (⟨i.val + 1, by omega⟩ : Fin (2 * n + 2))).modNat = 1 :=
      Fin.ext (by simp [Fin.modNat]; omega)
    have hdiv : (Fin.cast (Nat.mul_comm 2 (n + 1)) i).divNat =
        (Fin.cast (Nat.mul_comm 2 (n + 1)) (⟨i.val + 1, by omega⟩ : Fin (2 * n + 2))).divNat :=
      Fin.ext (by simp [Fin.divNat]; omega)
    rw [hmod0, hmod1, hdiv]; rfl
  · simp only [hi, ↓reduceDIte, complexEuclideanRealLinearIsometryEquiv_apply, complexMulI_apply,
      PiLp.smul_apply, smul_eq_mul, Complex.I_mul]
    have hmod1 : (Fin.cast (Nat.mul_comm 2 (n + 1)) i).modNat = 1 :=
      Fin.ext (by simp [Fin.modNat]; omega)
    have hmod0 : (Fin.cast (Nat.mul_comm 2 (n + 1))
        (⟨i.val - 1, by omega⟩ : Fin (2 * n + 2))).modNat = 0 :=
      Fin.ext (by simp [Fin.modNat]; omega)
    have hdiv : (Fin.cast (Nat.mul_comm 2 (n + 1)) i).divNat =
        (Fin.cast (Nat.mul_comm 2 (n + 1)) (⟨i.val - 1, by omega⟩ : Fin (2 * n + 2))).divNat :=
      Fin.ext (by simp [Fin.divNat]; omega)
    rw [hmod1, hmod0, hdiv]; rfl

/-- Riemannian isometry between the complex and real models of the unit sphere `S²ⁿ⁺¹`. -/
def complexToRealSphereIsometry (n : ℕ) :
    RiemannianIsometry (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1))
      (sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1) :=
  (complexEuclideanRealLinearIsometryEquiv (n + 1)).unitSphereRiemannianIsometry

/-- Ambient action of `complexToRealSphereIsometry`. -/
@[simp]
theorem coe_complexToRealSphereIsometry_apply (n : ℕ)
    (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    ((complexToRealSphereIsometry n x : sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1) :
        EuclideanSpace ℝ (Fin (2 * n + 2))) =
      complexEuclideanRealLinearIsometryEquiv (n + 1) x :=
  (complexEuclideanRealLinearIsometryEquiv (n + 1)).coe_unitSphereRiemannianIsometry_apply x

/-- Ambient differential of `complexToRealSphereIsometry`. -/
theorem mvfderiv_coe_complexToRealSphereIsometry (n : ℕ)
    (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) (v : TangentSpace (𝓡 (2 * n + 1)) x) :
    mvfderiv (𝓡 (2 * n + 1))
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1 →
          EuclideanSpace ℝ (Fin (2 * n + 2)))
        (complexToRealSphereIsometry n x)
        (mfderiv (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1)) (complexToRealSphereIsometry n) x v) =
      complexEuclideanRealLinearIsometryEquiv (n + 1)
        (mvfderiv (𝓡 (2 * n + 1))
          (Subtype.val : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 →
            EuclideanSpace ℂ (Fin (n + 1))) x v) := by
  let ι := (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1 →
    EuclideanSpace ℝ (Fin (2 * n + 2)))
  have haux : ∀ (f g : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1), f = g →
      mvfderiv (𝓡 (2 * n + 1)) ι (f x) (mfderiv _ _ f x v) =
      mvfderiv (𝓡 (2 * n + 1)) ι (g x) (mfderiv _ _ g x v) := by rintro f g rfl; rfl
  rw [complexToRealSphereIsometry,
    haux _ _ (complexEuclideanRealLinearIsometryEquiv (n + 1)).coe_unitSphereRiemannianIsometry]
  exact LinearIsometryEquiv.mvfderiv_coe_sphere_unitSphereEquiv
    (n := 2 * n + 1) (k := 2 * n + 1) (complexEuclideanRealLinearIsometryEquiv (n + 1)) x v

/-- Standard linear symplectic form `ω_ℝ(u, v) = ⟪J₀ u, v⟫_ℝ` on `ℝ²ⁿ⁺²`. -/
def stdSphereLinearSymplecticForm (n : ℕ) : SymplecticForm (EuclideanSpace ℝ (Fin (2 * n + 2))) :=
  AlmostComplexStructure.symplecticForm
    (J := ⟨(Manifold.standardComplexStructure n).toLinearMap,
      LinearMap.ext (Manifold.standardComplexStructure_sq n)⟩)
    (Manifold.standardComplexStructure n).inner_map_map

/-- Evaluation of `stdSphereLinearSymplecticForm`. -/
@[simp]
theorem stdSphereLinearSymplecticForm_apply (n : ℕ) (u v : EuclideanSpace ℝ (Fin (2 * n + 2))) :
    stdSphereLinearSymplecticForm n u v = inner ℝ (Manifold.standardComplexStructure n u) v :=
  AlmostComplexStructure.symplecticForm_apply _ u v

/-- Standard contact `1`-form on `S²ⁿ⁺¹ ⊂ EuclideanSpace ℝ (Fin (2 * n + 2))`. -/
def stdSphereContactForm (n : ℕ) :
    SmoothForm (𝓡 (2 * n + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1) ℝ 1 :=
  (stdSphereLinearSymplecticForm n).sphereContactForm (2 * n + 1)

/-- `stdSphereContactForm n` is a contact form on `S²ⁿ⁺¹ ⊂ ℝ²ⁿ⁺²`. -/
theorem isContactForm_stdSphereContactForm (n : ℕ) : (stdSphereContactForm n).IsContactForm :=
  (stdSphereLinearSymplecticForm n).isContactForm_sphereContactForm (n := 2 * n + 1)

/-- Pointwise comparison `stdSphereContactForm = -(1/2) * (stdSphereSasakianStructure n).η`. -/
theorem stdSphereContactForm_apply_eq_neg_half_η (n : ℕ)
    (p : sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1) (u : TangentSpace (𝓡 (2 * n + 1)) p) :
    (stdSphereContactForm n).val p ![u] =
      -(2⁻¹ : ℝ) * (Manifold.stdSphereSasakianStructure n).η p u := by
  rw [stdSphereContactForm, Manifold.stdSphereSasakianStructure_def]
  exact sphereContactForm_eq_neg_half_η (Manifold.standardComplexStructure n)
    (Manifold.standardComplexStructure_sq n) (stdSphereLinearSymplecticForm n)
    (stdSphereLinearSymplecticForm_apply n) p u

/-- `complexToRealSphereIsometry n` pulls `stdSphereContactForm n` back to
`complexSphereContactForm n`. -/
@[simp]
theorem mpullback_complexToRealSphereIsometry_stdSphereContactForm (n : ℕ) :
    SmoothForm.mpullback (complexToRealSphereIsometry n)
        (complexToRealSphereIsometry n).contMDiff (stdSphereContactForm n) =
      complexSphereContactForm n := by
  ext x v
  rw [show v = ![v 0] by ext i; fin_cases i; rfl, SmoothForm.mpullback_apply,
    show (fun i ↦ mfderiv (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1))
      (complexToRealSphereIsometry n) x (![v 0] i)) =
      ![mfderiv (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1)) (complexToRealSphereIsometry n) x (v 0)] by
      ext i; fin_cases i; rfl,
    stdSphereContactForm, complexSphereContactForm_def, SymplecticForm.sphereContactForm_apply,
    SymplecticForm.sphereContactForm_apply, stdSphereLinearSymplecticForm_apply,
    imInnerSymplecticForm_euclideanSpace_eq_real_inner, coe_complexToRealSphereIsometry_apply,
    mvfderiv_coe_complexToRealSphereIsometry, ← complexEuclideanRealLinearIsometryEquiv_complexMulI,
    (complexEuclideanRealLinearIsometryEquiv (n + 1)).inner_map_map, complexMulI_apply]

/-- `complexToRealSphereIsometry n` intertwines the Sasakian Reeb vector fields. -/
@[simp]
theorem mfderiv_complexToRealSphereIsometry_ξ (n : ℕ)
    (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    mfderiv (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1)) (complexToRealSphereIsometry n) x
        ((complexSphereSasakianStructure n).ξ x) =
      (Manifold.stdSphereSasakianStructure n).ξ (complexToRealSphereIsometry n x) := by
  apply injective_mvfderiv_subtypeVal_sphere
  rw [mvfderiv_coe_complexToRealSphereIsometry, complexSphereSasakianStructure_def,
    Manifold.stdSphereSasakianStructure_def, Manifold.mvfderiv_coe_sphereSasakianStructure_ξ,
    Manifold.mvfderiv_coe_sphereSasakianStructure_ξ, map_neg,
    complexEuclideanRealLinearIsometryEquiv_complexMulI, coe_complexToRealSphereIsometry_apply]

/-- The Hopf projection `S²ⁿ⁺¹ ⊂ ℝ²ⁿ⁺² → ℂPⁿ(4)` from the real Euclidean model sphere. -/
def hopfProjReal (n : ℕ) :
    sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1 → ComplexProjectiveSpace n :=
  mk n ∘ (complexToRealSphereIsometry n).symm

/-- Definitional unfolding of `hopfProjReal n`. -/
theorem hopfProjReal_def (n : ℕ) :
    hopfProjReal n = mk n ∘ (complexToRealSphereIsometry n).symm := by
  rfl

/-- `hopfProjReal n` is smooth. -/
theorem contMDiff_hopfProjReal (n : ℕ) :
    ContMDiff (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) ∞ (hopfProjReal n) :=
  (contMDiff_mk ∞).comp (complexToRealSphereIsometry n).symm.contMDiff

/-- `hopfProjReal n` is a smooth Riemannian submersion onto `ℂPⁿ(4)`. -/
theorem isRiemannianSubmersion_hopfProjReal (n : ℕ) :
    IsRiemannianSubmersion (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) (hopfProjReal n) := by
  let Φ := (complexToRealSphereIsometry n).symm; have hsub_mk := isRiemannianSubmersion_mk n
  refine ⟨((contMDiff_hopfProjReal n).isSubmersionOfComplement_of_surjective_mfderiv (by simp)
    fun x v ↦ ?_).isSubmersion, fun x v hv ↦ ?_⟩
  · obtain ⟨w, hw⟩ := surjective_mfderiv_mk (Φ x) v
    obtain ⟨u, hu⟩ := Φ.isLocalRiemannianIsometry.mfderiv_surjective x w
    exact ⟨u, by rw [hopfProjReal, mfderiv_comp_apply x
      ((contMDiff_mk ∞ (Φ x)).mdifferentiableAt (by simp))
      (Φ.contMDiff.mdifferentiableAt (by simp)), hu, hw]⟩
  · have hcomp (w : TangentSpace (𝓡 (2 * n + 1)) x) := mfderiv_comp_apply x
      ((contMDiff_mk ∞ (Φ x)).mdifferentiableAt (by simp))
      (Φ.contMDiff.mdifferentiableAt (by simp)) w
    have hv' : mfderiv (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1)) Φ x v ∈
        (mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) (mk n) (Φ x)).kerᗮ := fun w hw ↦ by
      obtain ⟨u, rfl⟩ := Φ.isLocalRiemannianIsometry.mfderiv_surjective x w
      rw [Φ.inner_mfderiv]; refine hv u ?_
      rw [LinearMap.mem_ker]; change mfderiv _ _ (hopfProjReal n) x u = 0
      rw [hopfProjReal, hcomp u]; exact hw
    rw [hopfProjReal, congrArg norm (hcomp v), hsub_mk.norm_mfderiv (Φ x) _ hv', Φ.norm_mfderiv]

/-- Pullback of `fubiniStudyKahlerFormFour n` along `hopfProjReal n` equals
`d(stdSphereContactForm n)`. -/
@[simp]
theorem mpullback_hopfProjReal_fubiniStudyKahlerFormFour (n : ℕ) :
    SmoothForm.mpullback (hopfProjReal n) (contMDiff_hopfProjReal n)
        (fubiniStudyKahlerFormFour n) =
      mextDerivₗ (𝓡 (2 * n + 1)) 1 (stdSphereContactForm n) := by
  let Φ := complexToRealSphereIsometry n
  have hpull : SmoothForm.mpullback Φ Φ.contMDiff
      (SmoothForm.mpullback (hopfProjReal n) (contMDiff_hopfProjReal n)
        (fubiniStudyKahlerFormFour n)) =
      SmoothForm.mpullback Φ Φ.contMDiff
        (mextDerivₗ (𝓡 (2 * n + 1)) 1 (stdSphereContactForm n)) := by
    rw [SmoothForm.mpullback_mpullback]
    have haux : ∀ (f g : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → ComplexProjectiveSpace n)
        (hf : ContMDiff (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) ∞ f)
        (hg : ContMDiff (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) ∞ g), f = g →
        SmoothForm.mpullback f hf (fubiniStudyKahlerFormFour n) =
          SmoothForm.mpullback g hg (fubiniStudyKahlerFormFour n) := by
      rintro f g hf hg rfl; rfl
    rw [haux (hopfProjReal n ∘ Φ) (mk n) _ (contMDiff_mk ∞)
        (funext fun x ↦ congrArg (mk n) (Φ.symm_apply_apply x)),
      mpullback_mk_fubiniStudyKahlerFormFour,
      ← mpullback_complexToRealSphereIsometry_stdSphereContactForm, SmoothForm.mextDerivₗ_mpullback]
  exact SmoothForm.mpullback_injective_of_rightInverse (g := Φ.symm)
    Φ.contMDiff Φ.symm.contMDiff Φ.apply_symm_apply hpull

end RealModelBridge

/-! ### 4. Reckziegel's Horizontal Legendrian Lift and Second Fundamental Form Preservation -/

section HorizontalLiftGeometry

variable {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [I_M.Boundaryless] [IsManifold I_M ∞ M]

/-- Any smooth horizontal lift `F : M → S²ⁿ⁺¹` of a smooth isometric immersion
`φ : M → ComplexProjectiveSpace n` along `mk n` is a smooth isometric immersion. -/
theorem isIsometricImmersion_of_horizontalLift
    [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
    {n : ℕ} {φ : M → ComplexProjectiveSpace n} (hφ : IsIsometricImmersion I_M 𝓘(ℝ, Fin n → ℂ) ∞ φ)
    {F : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1}
    (hF : ContMDiff I_M (𝓡 (2 * n + 1)) ∞ F) (hproj : mk n ∘ F = φ)
    (hhor : IsHorizontalMap I_M (complexSphereContactForm n).kerDistribution F) :
    IsIsometricImmersion I_M (𝓡 (2 * n + 1)) ∞ F := by
  have hsub := isRiemannianSubmersion_mk n
  have hlift_eq (x : M) (v : TangentSpace I_M x) :
      mfderiv I_M (𝓡 (2 * n + 1)) F x v = hsub.horizontalLift (F x)
        (tangentSpaceCast 𝓘(ℝ, Fin n → ℂ) (φ x) (mk n (F x)) (mfderiv I_M _ φ x v)) := by
    have hv_orth : mfderiv I_M (𝓡 (2 * n + 1)) F x v ∈
        (mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) (mk n) (F x)).kerᗮ := by
      rw [orthogonal_ker_mfderiv_mk_eq_kerDistribution]; exact hhor.mfderiv_mem x v
    have hcomp := mfderiv_comp_apply x ((contMDiff_mk ∞ (F x)).mdifferentiableAt (by simp))
      ((hF x).mdifferentiableAt (by simp)) v
    have hcast : ∀ (f g : M → ComplexProjectiveSpace n), f = g →
        mfderiv I_M 𝓘(ℝ, Fin n → ℂ) f x v =
          tangentSpaceCast _ (g x) (f x) (mfderiv I_M _ g x v) := by
      rintro f g rfl; simp [tangentSpaceCast]
    exact (hsub.eq_horizontalLift_iff (F x) _ _).mpr
      ⟨hv_orth, hcomp.symm.trans (hcast (mk n ∘ F) φ hproj)⟩
  rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
  refine ⟨hF, fun x v w ↦ ?_⟩
  rw [hlift_eq x v, hlift_eq x w, (hsub.horizontalLift (F x)).inner_map_map]
  have hcast_inner : ∀ (p q : ComplexProjectiveSpace n) (hpq : p = q)
      (a b : TangentSpace 𝓘(ℝ, Fin n → ℂ) p),
      inner ℝ (tangentSpaceCast 𝓘(ℝ, Fin n → ℂ) p q a)
        (tangentSpaceCast 𝓘(ℝ, Fin n → ℂ) p q b) = inner ℝ a b := by
    rintro p q rfl a b; simp [tangentSpaceCast]
  rw [hcast_inner (φ x) (mk n (F x)) (congrFun hproj x).symm]; exact hφ.inner_mfderiv x v w

/-- Any smooth horizontal lift `F : M → S²ⁿ⁺¹` of a smooth Lagrangian immersion
`φ : M → ComplexProjectiveSpace n` along `mk n` is a Legendrian immersion. -/
theorem isLegendrianImmersion_of_horizontalLift {n : ℕ} {φ : M → ComplexProjectiveSpace n}
    (hφ : (isNondegenerate_fubiniStudyKahlerFormFour n).IsLagrangianImmersion I_M φ)
    {F : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1}
    (hF : ContMDiff I_M (𝓡 (2 * n + 1)) ∞ F) (hproj : mk n ∘ F = φ)
    (hhor : IsHorizontalMap I_M (complexSphereContactForm n).kerDistribution F) :
    IsLegendrianImmersion I_M (complexSphereContactForm n).kerDistribution F where
  isContactDistribution :=
    (isContactForm_complexSphereContactForm n).isContactDistribution_kerDistribution (n := 1)
  isImmersion := hF.isImmersion_of_injective_mfderiv (by simp) fun x v w hvw ↦ by
    have h0 : mfderiv I_M (𝓡 (2 * n + 1)) F x (v - w) = 0 := by rw [map_sub, hvw, sub_self]
    have hcomp := mfderiv_comp_apply x ((contMDiff_mk ∞ (F x)).mdifferentiableAt (by simp))
      ((hF x).mdifferentiableAt (by simp)) (v - w)
    rw [h0, map_zero] at hcomp
    have hcast : ∀ (f g : M → ComplexProjectiveSpace n), f = g →
        mfderiv I_M 𝓘(ℝ, Fin n → ℂ) f x (v - w) = 0 →
        mfderiv I_M 𝓘(ℝ, Fin n → ℂ) g x (v - w) = 0 := by rintro f g rfl h; exact h
    exact sub_eq_zero.mp (hφ.isImmersion.mfderiv_injective (by simp) x
      ((hcast (mk n ∘ F) φ hproj hcomp).trans (map_zero _).symm))
  isHorizontalMap := hhor
  two_mul_finrank_add_one := by
    have hdim := hφ.two_mul_finrank
    rw [finrank_real_of_complex, finrank_pi, Fintype.card_fin] at hdim
    rw [finrank_euclideanSpace_fin]; omega

section SecondFundamentalFormPreservation

private theorem starProjection_orthogonal_linearIsometry_eq
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (L : V →ₗᵢ[ℝ] W) (K_V : Submodule ℝ V) (K_W : Submodule ℝ W)
    (hmap : ∀ v ∈ K_V, L v ∈ K_W) (horth : ∀ v ∈ K_Vᗮ, L v ∈ K_Wᗮ) (a : V) :
    K_Wᗮ.starProjection (L a) = L (K_Vᗮ.starProjection a) := by
  have hdecomp := (K_V.starProjection_add_starProjection_orthogonal a).symm
  conv_lhs => rw [hdecomp, map_add, map_add]
  rw [Submodule.starProjection_orthogonal_apply_eq_zero
      (hmap _ (Submodule.starProjection_apply_mem K_V a)), zero_add,
    Submodule.starProjection_eq_self_iff.mpr (horth _ (Submodule.starProjection_apply_mem K_Vᗮ a))]

/-- Polarization identity for `manifoldSecondFundamentalForm` in terms of its diagonal. -/
theorem manifoldSecondFundamentalForm_two_smul
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₁ H₂ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂]
    (I₁ : ModelWithCorners ℝ E₁ H₁) (I₂ : ModelWithCorners ℝ E₂ H₂)
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [T2Space M₁]
    [I₁.Boundaryless] [IsManifold I₁ ∞ M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
    {f : M₁ → M₂} {x : M₁} (hf : ContMDiffAt I₁ I₂ 2 f x) (u v : TangentSpace I₁ x) :
    (2 : ℝ) • manifoldSecondFundamentalForm I₁ I₂ f x u v =
      immersionSecondFundamentalFormDiag I₁ I₂ f x (u + v) -
        immersionSecondFundamentalFormDiag I₁ I₂ f x u -
        immersionSecondFundamentalFormDiag I₁ I₂ f x v := by
  have hdiag (w : TangentSpace I₁ x) :
      manifoldSecondFundamentalForm I₁ I₂ f x w w =
        immersionSecondFundamentalFormDiag I₁ I₂ f x w := by
    rw [manifoldSecondFundamentalForm_self_eq_starProjection_acceleration hf,
      ← immersionSecondFundamentalFormDiag_def]
  rw [← hdiag (u + v), ← hdiag u, ← hdiag v, manifoldSecondFundamentalForm_add_left hf,
    manifoldSecondFundamentalForm_add_right hf, manifoldSecondFundamentalForm_add_right hf,
    manifoldSecondFundamentalForm_symm hf v u, two_smul]; abel

variable [FiniteDimensional ℝ E_M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]

/-- **Diagonal Second Fundamental Form Formula for Horizontal Hopf Lifts.** -/
theorem immersionSecondFundamentalFormDiag_horizontalLift_mk
    {n : ℕ} {F : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1}
    (hF : ContMDiff I_M (𝓡 (2 * n + 1)) ∞ F)
    (hhor : IsHorizontalMap I_M (complexSphereContactForm n).kerDistribution F)
    (x : M) (u : TangentSpace I_M x) :
    immersionSecondFundamentalFormDiag I_M (𝓡 (2 * n + 1)) F x u =
      (isRiemannianSubmersion_mk n).horizontalLift (F x)
        (immersionSecondFundamentalFormDiag I_M 𝓘(ℝ, Fin n → ℂ) (mk n ∘ F) x u) := by
  have hsub := isRiemannianSubmersion_mk n
  set γ := maximalGeodesic I_M M x u; set s := geodesicInterval I_M M x u
  have hs_open : IsOpen s := isOpen_geodesicInterval
  have hγ := (isGeodesicCurveOnFrom_maximalGeodesic x u).isGeodesicCurveOn.contMDiffOn
  have hhor_γ : ∀ r ∈ s, curveVelocity (𝓡 (2 * n + 1)) (F ∘ γ) r ∈
      (mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) (mk n) ((F ∘ γ) r)).kerᗮ := fun r hr ↦ by
    have hrd := ((hγ.mdifferentiableOn (by norm_num)) r hr).mdifferentiableAt (hs_open.mem_nhds hr)
    rw [curveVelocity_apply]
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 (2 * n + 1)) (F ∘ γ) r (1 : TangentSpace 𝓘(ℝ, ℝ) r) ∈ _
    rw [mfderiv_comp_apply r ((hF (γ r)).mdifferentiableAt (by simp)) hrd,
      orthogonal_ker_mfderiv_mk_eq_kerDistribution]
    exact hhor.mfderiv_mem (γ r) _
  have hacc := hsub.acceleration_eq_horizontalLift_of_isOpen hs_open
    ((hF.of_le (by simp)).comp_contMDiffOn hγ) hhor_γ zero_mem_geodesicInterval
  let nabS := leviCivitaConnection (𝓡 (2 * n + 1)) (sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
  let nabP := leviCivitaConnection 𝓘(ℝ, Fin n → ℂ) (ComplexProjectiveSpace n)
  have hacc0 : acceleration nabS (F ∘ γ) 0 =
      hsub.horizontalLift (F x) (acceleration nabP ((mk n ∘ F) ∘ γ) 0) := by
    have haux : ∀ y, γ 0 = y →
        acceleration nabS (F ∘ γ) 0 = hsub.horizontalLift (F (γ 0))
          (acceleration nabP (mk n ∘ (F ∘ γ)) 0) →
        acceleration nabS (F ∘ γ) 0 = hsub.horizontalLift (F y)
          (acceleration nabP ((mk n ∘ F) ∘ γ) 0) := by rintro y rfl h1; exact h1
    exact haux x (maximalGeodesic_zero x u) hacc
  have hdF_lift (w : TangentSpace I_M x) :
      hsub.horizontalLift (F x) (mfderiv I_M 𝓘(ℝ, Fin n → ℂ) (mk n ∘ F) x w) =
        mfderiv I_M (𝓡 (2 * n + 1)) F x w :=
    ((hsub.eq_horizontalLift_iff (F x) _ _).mpr
      ⟨(orthogonal_ker_mfderiv_mk_eq_kerDistribution n (F x)).symm ▸ hhor.mfderiv_mem x w,
        (mfderiv_comp_apply x ((contMDiff_mk ∞ (F x)).mdifferentiableAt (by simp))
          ((hF x).mdifferentiableAt (by simp)) w).symm⟩).symm
  rw [immersionSecondFundamentalFormDiag_def, immersionSecondFundamentalFormDiag_def, hacc0]
  refine starProjection_orthogonal_linearIsometry_eq (hsub.horizontalLift (F x))
    (LinearMap.range (mfderiv I_M 𝓘(ℝ, Fin n → ℂ) (mk n ∘ F) x).toLinearMap)
    (LinearMap.range (mfderiv I_M (𝓡 (2 * n + 1)) F x).toLinearMap)
    (by rintro _ ⟨w, rfl⟩; exact ⟨w, (hdF_lift w).symm⟩) (fun b hb ↦ ?_) _
  rw [Submodule.mem_orthogonal]; rintro _ ⟨w, rfl⟩
  change inner ℝ (mfderiv I_M (𝓡 (2 * n + 1)) F x w) (hsub.horizontalLift (F x) b) = 0
  rw [← hdF_lift w, (hsub.horizontalLift (F x)).inner_map_map]
  exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ w) hb

/-- **Full Bilinear Second Fundamental Form Formula for Horizontal Hopf Lifts.** -/
theorem manifoldSecondFundamentalForm_horizontalLift_mk
    {n : ℕ} {F : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1}
    (hF : ContMDiff I_M (𝓡 (2 * n + 1)) ∞ F)
    (hhor : IsHorizontalMap I_M (complexSphereContactForm n).kerDistribution F)
    (x : M) (u v : TangentSpace I_M x) :
    manifoldSecondFundamentalForm I_M (𝓡 (2 * n + 1)) F x u v =
      (isRiemannianSubmersion_mk n).horizontalLift (F x)
        (manifoldSecondFundamentalForm I_M 𝓘(ℝ, Fin n → ℂ) (mk n ∘ F) x u v) := by
  refine smul_right_injective (TangentSpace (𝓡 (2 * n + 1)) (F x)) (two_ne_zero (α := ℝ)) ?_
  dsimp only
  rw [manifoldSecondFundamentalForm_two_smul I_M (𝓡 (2 * n + 1)) ((hF x).of_le (by simp)),
    ← map_smul, manifoldSecondFundamentalForm_two_smul I_M 𝓘(ℝ, Fin n → ℂ)
      ((((contMDiff_mk ∞).comp hF) x).of_le (by simp)),
    map_sub, map_sub,
    immersionSecondFundamentalFormDiag_horizontalLift_mk I_M hF hhor x (u + v),
    immersionSecondFundamentalFormDiag_horizontalLift_mk I_M hF hhor x u,
    immersionSecondFundamentalFormDiag_horizontalLift_mk I_M hF hhor x v]

/-- Vanishing Reeb component `⟪B^F(u, v), ξ(F x)⟫ = 0` for horizontal Hopf lifts. -/
theorem inner_manifoldSecondFundamentalForm_ξ_eq_zero
    {n : ℕ} {F : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1}
    (hF : ContMDiff I_M (𝓡 (2 * n + 1)) ∞ F)
    (hhor : IsHorizontalMap I_M (complexSphereContactForm n).kerDistribution F)
    (x : M) (u v : TangentSpace I_M x) :
    inner ℝ (manifoldSecondFundamentalForm I_M (𝓡 (2 * n + 1)) F x u v)
      ((complexSphereSasakianStructure n).ξ (F x)) = 0 := by
  rw [manifoldSecondFundamentalForm_horizontalLift_mk I_M hF hhor, real_inner_comm]
  exact Submodule.inner_right_of_mem_orthogonal (mfderiv_mk_ξ_eq_zero n (F x))
    ((isRiemannianSubmersion_mk n).horizontalLift_mem_orthogonal_ker (F x) _)

/-- `mfderiv (mk n) (F x)` maps `manifoldSecondFundamentalForm` of `F` onto that of `mk n ∘ F`. -/
theorem mfderiv_mk_manifoldSecondFundamentalForm_horizontalLift
    {n : ℕ} {F : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1}
    (hF : ContMDiff I_M (𝓡 (2 * n + 1)) ∞ F)
    (hhor : IsHorizontalMap I_M (complexSphereContactForm n).kerDistribution F)
    (x : M) (u v : TangentSpace I_M x) :
    mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) (mk n) (F x)
        (manifoldSecondFundamentalForm I_M (𝓡 (2 * n + 1)) F x u v) =
      manifoldSecondFundamentalForm I_M 𝓘(ℝ, Fin n → ℂ) (mk n ∘ F) x u v := by
  rw [manifoldSecondFundamentalForm_horizontalLift_mk I_M hF hhor,
    (isRiemannianSubmersion_mk n).mfderiv_horizontalLift]

/-- Norm preservation of `manifoldSecondFundamentalForm` under horizontal Hopf lifting. -/
theorem norm_manifoldSecondFundamentalForm_horizontalLift_mk
    {n : ℕ} {F : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1}
    (hF : ContMDiff I_M (𝓡 (2 * n + 1)) ∞ F)
    (hhor : IsHorizontalMap I_M (complexSphereContactForm n).kerDistribution F)
    (x : M) (u v : TangentSpace I_M x) :
    ‖manifoldSecondFundamentalForm I_M (𝓡 (2 * n + 1)) F x u v‖ =
      ‖manifoldSecondFundamentalForm I_M 𝓘(ℝ, Fin n → ℂ) (mk n ∘ F) x u v‖ := by
  rw [manifoldSecondFundamentalForm_horizontalLift_mk I_M hF hhor]
  exact LinearIsometry.norm_map ((isRiemannianSubmersion_mk n).horizontalLift (F x)) _

/-- Preservation of `∑ i, ∑ j, ‖B(b i, b j)‖ ^ 2` along any finite family of tangent vectors. -/
theorem sum_norm_sq_manifoldSecondFundamentalForm_horizontalLift_mk
    {ι : Type*} [Fintype ι] {n : ℕ}
    {F : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1}
    (hF : ContMDiff I_M (𝓡 (2 * n + 1)) ∞ F)
    (hhor : IsHorizontalMap I_M (complexSphereContactForm n).kerDistribution F)
    (x : M) (b : ι → TangentSpace I_M x) :
    ∑ i, ∑ j, ‖manifoldSecondFundamentalForm I_M (𝓡 (2 * n + 1)) F x (b i) (b j)‖ ^ 2 =
      ∑ i, ∑ j, ‖manifoldSecondFundamentalForm I_M 𝓘(ℝ, Fin n → ℂ) (mk n ∘ F) x (b i) (b j)‖ ^ 2 :=
  Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [norm_manifoldSecondFundamentalForm_horizontalLift_mk I_M hF hhor]

/-- Ambient mean curvature vector formula for a horizontal Hopf lift. -/
theorem immersionMeanCurvature_horizontalLift_mk
    {n : ℕ} {F : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1}
    (hF : ContMDiff I_M (𝓡 (2 * n + 1)) ∞ F)
    (hhor : IsHorizontalMap I_M (complexSphereContactForm n).kerDistribution F) (x : M) :
    immersionMeanCurvature I_M (𝓡 (2 * n + 1)) F x =
      (isRiemannianSubmersion_mk n).horizontalLift (F x)
        (immersionMeanCurvature I_M 𝓘(ℝ, Fin n → ℂ) (mk n ∘ F) x) := by
  rw [immersionMeanCurvature_def, immersionMeanCurvature_def, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    immersionSecondFundamentalFormDiag_horizontalLift_mk I_M hF hhor x _

/-- Norm preservation of `immersionMeanCurvature` under horizontal Hopf lifting. -/
theorem norm_immersionMeanCurvature_horizontalLift_mk
    {n : ℕ} {F : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1}
    (hF : ContMDiff I_M (𝓡 (2 * n + 1)) ∞ F)
    (hhor : IsHorizontalMap I_M (complexSphereContactForm n).kerDistribution F) (x : M) :
    ‖immersionMeanCurvature I_M (𝓡 (2 * n + 1)) F x‖ =
      ‖immersionMeanCurvature I_M 𝓘(ℝ, Fin n → ℂ) (mk n ∘ F) x‖ := by
  rw [immersionMeanCurvature_horizontalLift_mk I_M hF hhor]
  exact LinearIsometry.norm_map ((isRiemannianSubmersion_mk n).horizontalLift (F x)) _

end SecondFundamentalFormPreservation

end HorizontalLiftGeometry

end TauCeti.ComplexProjectiveSpace

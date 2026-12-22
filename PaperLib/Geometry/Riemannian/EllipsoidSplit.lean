module
public import PaperLib.Analysis.Spectral.FormPerturbation
public import PaperLib.Geometry.Riemannian.EllipsoidGeometry
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
/-!
# Biaxial Ellipsoid Dihedral Symmetry, Variational Inertia Splitting, and Pair Degeneracy
`O(2)` isometries of `Ellipsoid hA hA hB`, Courant–Fischer threshold and orthogonal additivity for
`LinearMap.BilinForm.negInertiaIndex`, and discrete `D_{2 L + 1}` pairing of eigenvalues.

## References

* Anandateertha Mangasuli, Aditya Tiwari, *On the eigenvalues of the Laplacian on ellipsoids
  obtained as perturbation of unit sphere*, arXiv:2201.07015 (2022) (source licensed under CC0
  1.0).
-/
public section
noncomputable section
open Bundle Function LinearMap Manifold MeasureTheory Metric Module Set Topology
open PaperLib.Geometry.Riemannian
open LinearMap (BilinForm)
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace TauCeti
    TauCeti.WithMetric
namespace TauCeti.Manifold
attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact
private theorem ext_amb {x y : EllipsoidAmbient} (h0 : x.ofLp 0 = y.ofLp 0) (h1 : x.ofLp 1 = y.ofLp
    1) (h2 : x.ofLp 2 = y.ofLp 2) : x = y := by
  ext i
  fin_cases i
  exacts [h0, h1, h2]

private def pLin (a b c d : ℝ) : EllipsoidAmbient →ₗ[ℝ] EllipsoidAmbient where
  toFun x := WithLp.toLp 2 fun
    | 0 => x.ofLp 0 * a + x.ofLp 1 * b | 1 => x.ofLp 0 * c + x.ofLp 1 * d | 2 => x.ofLp 2
  map_add' x y := ext_amb (show (x.ofLp 0 + y.ofLp 0) * a + (x.ofLp 1 + y.ofLp 1) * b = (x.ofLp 0 *
    a + x.ofLp 1 * b) + (y.ofLp 0 * a + y.ofLp 1 * b) by ring) (show (x.ofLp 0 + y.ofLp 0) * c +
    (x.ofLp 1 + y.ofLp 1) * d = (x.ofLp 0 * c + x.ofLp 1 * d) + (y.ofLp 0 * c + y.ofLp 1 * d) by
    ring) rfl
  map_smul' r x := ext_amb (show (r * x.ofLp 0) * a + (r * x.ofLp 1) * b = r * (x.ofLp 0 * a +
    x.ofLp 1 * b) by ring) (show (r * x.ofLp 0) * c + (r * x.ofLp 1) * d = r * (x.ofLp 0 * c +
    x.ofLp 1 * d) by ring) rfl

private theorem pLin_id : pLin 1 0 0 1 = LinearMap.id := LinearMap.ext fun x ↦ ext_amb (show x.ofLp
    0 * 1 + x.ofLp 1 * 0 = x.ofLp 0 by ring) (show x.ofLp 0 * 0 + x.ofLp 1 * 1 = x.ofLp 1 by ring)
    rfl

private theorem pLin_eq {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
    (hd : d₁ = d₂) : pLin a₁ b₁ c₁ d₁ = pLin a₂ b₂ c₂ d₂ := ha ▸ hb ▸ hc ▸ hd ▸ rfl

private theorem pLin_comp (a₂ b₂ c₂ d₂ a₁ b₁ c₁ d₁ : ℝ) : (pLin a₂ b₂ c₂ d₂).comp (pLin a₁ b₁ c₁ d₁)
    = pLin (a₂ * a₁ + b₂ * c₁) (a₂ * b₁ + b₂ * d₁) (c₂ * a₁ + d₂ * c₁) (c₂ * b₁ + d₂ * d₁) :=
    LinearMap.ext fun x ↦ ext_amb (show (x.ofLp 0 * a₁ + x.ofLp 1 * b₁) * a₂ + (x.ofLp 0 * c₁ +
    x.ofLp 1 * d₁) * b₂ = x.ofLp 0 * _ + x.ofLp 1 * _ by ring) (show (x.ofLp 0 * a₁ + x.ofLp 1 * b₁)
    * c₂ + (x.ofLp 0 * c₁ + x.ofLp 1 * d₁) * d₂ = x.ofLp 0 * _ + x.ofLp 1 * _ by ring) rfl

private theorem norm_pLin {a b c d : ℝ} (hac : a ^ 2 + c ^ 2 = 1) (hbd : b ^ 2 + d ^ 2 = 1) (habcd :
    a * b + c * d = 0) (x : EllipsoidAmbient) : ‖pLin a b c d x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  change (x.ofLp 0 * a + x.ofLp 1 * b) ^ 2 + (x.ofLp 0 * c + x.ofLp 1 * d) ^ 2 + x.ofLp 2 ^ 2 =
    x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2
  linear_combination x.ofLp 0 ^ 2 * hac + x.ofLp 1 ^ 2 * hbd + 2 * x.ofLp 0 * x.ofLp 1 * habcd

private theorem scale_pLin (A B a b c d : ℝ) (v : EllipsoidAmbient) : ellipsoidScale A A B (pLin a b
    c d v) = pLin a b c d (ellipsoidScale A A B v) := ext_amb (show A * (v.ofLp 0 * a + v.ofLp 1 *
    b) = (A * v.ofLp 0) * a + (A * v.ofLp 1) * b by ring) (show A * (v.ofLp 0 * c + v.ofLp 1 * d) =
    (A * v.ofLp 0) * c + (A * v.ofLp 1) * d by ring) rfl

/-- Horizontal plane rotation `x ↦ (x₀ cos θ - x₁ sin θ, x₀ sin θ + x₁ cos θ, x₂)` on `ℝ³`. -/
def xyRotIso (θ : ℝ) : EllipsoidAmbient ≃ₗᵢ[ℝ] EllipsoidAmbient where
  toLinearEquiv := LinearEquiv.ofLinearMap (pLin (Real.cos θ) (-Real.sin θ) (Real.sin θ) (Real.cos
    θ)) (pLin (Real.cos θ) (Real.sin θ) (-Real.sin θ) (Real.cos θ)) ((pLin_comp _ _ _ _ _ _ _
    _).trans <| (pLin_eq (by linear_combination Real.cos_sq_add_sin_sq θ) (by ring) (by ring) (by
    linear_combination Real.cos_sq_add_sin_sq θ)).trans pLin_id) ((pLin_comp _ _ _ _ _ _ _ _).trans
    <| (pLin_eq (by linear_combination Real.cos_sq_add_sin_sq θ) (by ring) (by ring) (by
    linear_combination Real.cos_sq_add_sin_sq θ)).trans pLin_id)
  norm_map' := norm_pLin (Real.cos_sq_add_sin_sq θ) (by linear_combination Real.cos_sq_add_sin_sq θ)
    (by ring)

/-- Coordinate evaluation of `xyRotIso θ`. -/
theorem xyRotIso_apply (θ : ℝ) (x : EllipsoidAmbient) : xyRotIso θ x 0 = x 0 * Real.cos θ - x 1 *
    Real.sin θ ∧ xyRotIso θ x 1 = x 0 * Real.sin θ + x 1 * Real.cos θ ∧ xyRotIso θ x 2 = x 2 :=
    ⟨show x.ofLp 0 * Real.cos θ + x.ofLp 1 * -Real.sin θ = _ by ring, rfl, rfl⟩

private theorem xyRotIso_add_int_two_pi (θ : ℝ) (m : ℤ) : xyRotIso (θ + (m : ℝ) * (2 * Real.pi)) =
    xyRotIso θ := LinearIsometryEquiv.ext fun x ↦ show pLin _ _ _ _ x = pLin _ _ _ _ x by
    rw [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Identity, angle-addition, and `2π`-periodicity laws for `xyRotIso`. -/
theorem xyRotIso_group_laws (θ₁ θ₂ : ℝ) : xyRotIso 0 = LinearIsometryEquiv.refl ℝ EllipsoidAmbient ∧
    xyRotIso (θ₁ + θ₂) = (xyRotIso θ₁).trans (xyRotIso θ₂) ∧ xyRotIso (2 * Real.pi) =
    LinearIsometryEquiv.refl ℝ EllipsoidAmbient := by
  have hz : xyRotIso 0 = LinearIsometryEquiv.refl ℝ EllipsoidAmbient := LinearIsometryEquiv.ext fun
    x ↦ show pLin (Real.cos 0) (-Real.sin 0) _ _ x = x by
      rw [Real.cos_zero, Real.sin_zero, neg_zero, pLin_id, LinearMap.id_apply]
  refine ⟨hz, LinearIsometryEquiv.ext fun x ↦ ?_,
    by simpa using (xyRotIso_add_int_two_pi 0 1).trans hz⟩
  change pLin _ _ _ _ x = (pLin _ _ _ _).comp (pLin _ _ _ _) x
  rw [pLin_comp]
  exact DFunLike.congr_fun (pLin_eq (by linear_combination Real.cos_add θ₁ θ₂) (by
    linear_combination -Real.sin_add θ₁ θ₂) (by linear_combination Real.sin_add θ₁ θ₂) (by
    linear_combination Real.cos_add θ₁ θ₂)) x

/-- Inverse of `xyRotIso θ` is `xyRotIso (-θ)`. -/
@[scoped simp] theorem xyRotIso_symm (θ : ℝ) : (xyRotIso θ).symm = xyRotIso (-θ) := by
  refine LinearIsometryEquiv.ext fun x ↦ (xyRotIso θ).injective ?_
  rw [LinearIsometryEquiv.apply_symm_apply, ← LinearIsometryEquiv.trans_apply, ←
    (xyRotIso_group_laws (-θ) θ).2.1, neg_add_cancel, (xyRotIso_group_laws 0 0).1]
  rfl

/-- Ambient coordinate reflection `x ↦ (x₀, -x₁, x₂)` across the `(x₀, x₂)`-plane in `ℝ³`. -/
def yReflIso : EllipsoidAmbient ≃ₗᵢ[ℝ] EllipsoidAmbient where
  toLinearEquiv := LinearEquiv.ofLinearMap (pLin 1 0 0 (-1)) (pLin 1 0 0 (-1)) ((pLin_comp _ _ _ _ _
    _ _ _).trans <| (pLin_eq (by ring) (by ring) (by ring) (by ring)).trans pLin_id) ((pLin_comp _ _
    _ _ _ _ _ _).trans <| (pLin_eq (by ring) (by ring) (by ring) (by ring)).trans pLin_id)
  norm_map' := norm_pLin (by norm_num) (by norm_num) (by norm_num)

/-- Coordinate evaluation of `yReflIso`. -/
theorem yReflIso_apply (x : EllipsoidAmbient) : yReflIso x 0 = x 0 ∧ yReflIso x 1 = -x 1 ∧ yReflIso
    x 2 = x 2 :=
  ⟨show x.ofLp 0 * 1 + x.ofLp 1 * 0 = x.ofLp 0 by ring,
    show x.ofLp 0 * 0 + x.ofLp 1 * (-1) = -x.ofLp 1 by ring, rfl⟩

/-- Round unit-sphere Riemannian isometry induced by horizontal rotation `xyRotIso θ`. -/
def sphereRotIso (θ : ℝ) : TauCeti.RiemannianIsometry (𝓡 2) (𝓡 2) UnitSphereTwo UnitSphereTwo :=
    (xyRotIso θ).unitSphereRiemannianIsometry

/-- Round unit-sphere Riemannian isometry induced by reflection `yReflIso`. -/
def sphereReflIso : TauCeti.RiemannianIsometry (𝓡 2) (𝓡 2) UnitSphereTwo UnitSphereTwo :=
    yReflIso.unitSphereRiemannianIsometry

/-- Involution and dihedral conjugation laws for `yReflIso` and `sphereReflIso`. -/
theorem yReflIso_dihedral_laws (θ : ℝ) (x : EllipsoidAmbient) : yReflIso (yReflIso x) = x ∧
    (yReflIso.trans (xyRotIso θ)).trans yReflIso = xyRotIso (-θ) ∧ (sphereReflIso.trans
    (sphereRotIso θ)).trans sphereReflIso = sphereRotIso (-θ) := by
  have hc : (yReflIso.trans (xyRotIso θ)).trans yReflIso = xyRotIso (-θ) := by
    refine LinearIsometryEquiv.ext fun v ↦ ?_
    change (pLin 1 0 0 (-1)).comp ((pLin _ _ _ _).comp (pLin 1 0 0 (-1))) v = pLin _ _ _ _ v
    rw [pLin_comp, pLin_comp, Real.cos_neg, Real.sin_neg]
    exact DFunLike.congr_fun (pLin_eq (by ring) (by ring) (by ring) (by ring)) v
  exact ⟨yReflIso.symm_apply_apply x, hc, by simp only [sphereRotIso, sphereReflIso,
    LinearIsometryEquiv.unitSphereRiemannianIsometry_trans, hc]⟩

private def bDiffeo {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (e : EllipsoidAmbient ≃ₗᵢ[ℝ]
    EllipsoidAmbient) : Ellipsoid hA hA hB ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Ellipsoid hA hA hB :=
    (WithMetric.diffeomorph (ellipsoidMetric hA hA hB) ∞).trans ((e.unitSphereDiffeomorph (n := 2)
    (k := 2) ∞).trans (WithMetric.diffeomorph (ellipsoidMetric hA hA hB) ∞).symm)

private theorem coe_bDiffeo {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (e : EllipsoidAmbient ≃ₗᵢ[ℝ]
    EllipsoidAmbient) (hcomm : ∀ v, ellipsoidScale A A B (e v) = e (ellipsoidScale A A B v)) (p :
    Ellipsoid hA hA hB) : ellipsoidCoe (bDiffeo hA hB e p) = e (ellipsoidCoe p) := by
  have hcoe_us : ⇑(e.unitSphereDiffeomorph (n := 2) (k := 2) ∞) = e.unitSphereEquiv := by
    rw [← Diffeomorph.coe_toEquiv, LinearIsometryEquiv.unitSphereDiffeomorph_toEquiv]
  change ellipsoidScale A A B ((WithMetric.diffeomorph (ellipsoidMetric hA hA hB) ∞).symm
    (e.unitSphereDiffeomorph (n := 2) (k := 2) ∞ ((WithMetric.diffeomorph (ellipsoidMetric hA hA hB)
    ∞) p))).ofWithMetric = e (ellipsoidScale A A B p.ofWithMetric)
  rw [WithMetric.coe_diffeomorph_symm ∞, WithMetric.coe_diffeomorph ∞, hcoe_us,
    WithMetric.ofWithMetric_toWithMetric, LinearIsometryEquiv.coe_unitSphereEquiv_apply]
  exact hcomm p.ofWithMetric

private def biaxialLift {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (e : EllipsoidAmbient ≃ₗᵢ[ℝ]
    EllipsoidAmbient) (hcomm : ∀ v, ellipsoidScale A A B (e v) = e (ellipsoidScale A A B v)) :
    TauCeti.RiemannianIsometry (𝓡 2) (𝓡 2) (Ellipsoid hA hA hB) (Ellipsoid hA hA hB) where
  toDiffeomorph := bDiffeo hA hB e
  inner_mfderiv' p v w := by
    let ι : Ellipsoid hA hA hB → EllipsoidAmbient := ellipsoidCoe (hA := hA) (hB := hA) (hC := hB)
    let eL : EllipsoidAmbient →L[ℝ] EllipsoidAmbient := e.toLinearIsometry.toContinuousLinearMap
    obtain ⟨hι_sm, hι_iso⟩ := (isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)).mp
      (isIsometricImmersion_ellipsoidCoe hA hA hB)
    have himm (z : TangentSpace (𝓡 2) p) : mfderiv (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) ι (bDiffeo hA hB e
      p) (mfderiv (𝓡 2) (𝓡 2) ⇑(bDiffeo hA hB e) p z) = e (mfderiv (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) ι p
      z) := by
      rw [← mfderiv_comp_apply p ((hι_sm.mdifferentiable (by simp)) _) (((bDiffeo hA hB
        e).contMDiff.mdifferentiable (by simp)) p), show ι ∘ ⇑(bDiffeo hA hB e) = ⇑eL ∘ ι from
        funext (coe_bDiffeo hA hB e hcomm), mfderiv_comp_apply p (((eL.contDiff (n :=
        1)).contMDiff.mdifferentiable one_ne_zero) (ι p)) ((hι_sm.mdifferentiable (by simp)) p),
        mfderiv_eq_fderiv, eL.fderiv]
      rfl
    exact (hι_iso _ _ _).symm.trans ((congrArg₂ (inner ℝ) (himm v) (himm w)).trans ((e.inner_map_map
      _ _).trans (hι_iso p v w)))

/-- Axial `SO(2)` rotation of angle `θ` as a Riemannian self-isometry of `Ellipsoid hA hA hB`. -/
def biaxialRotIso {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (θ : ℝ) : TauCeti.RiemannianIsometry (𝓡 2) (𝓡
    2) (Ellipsoid hA hA hB) (Ellipsoid hA hA hB) := biaxialLift hA hB (xyRotIso θ) (scale_pLin A B
    (Real.cos θ) (-Real.sin θ) (Real.sin θ) (Real.cos θ))

/-- Meridional reflection `(x₀, x₁, x₂) ↦ (x₀, -x₁, x₂)` on `Ellipsoid hA hA hB`. -/
def biaxialReflIso {A B : ℝ} (hA : 0 < A) (hB : 0 < B) : TauCeti.RiemannianIsometry (𝓡 2) (𝓡 2)
    (Ellipsoid hA hA hB) (Ellipsoid hA hA hB) := biaxialLift hA hB yReflIso (scale_pLin A B 1 0 0
    (-1))

private theorem ellipsoidCoe_biaxial {A B : ℝ} {hA : 0 < A} {hB : 0 < B} (θ : ℝ) (p : Ellipsoid hA
    hA hB) : ellipsoidCoe (biaxialRotIso hA hB θ p) = xyRotIso θ (ellipsoidCoe p) ∧ ellipsoidCoe
    (biaxialReflIso hA hB p) = yReflIso (ellipsoidCoe p) := ⟨coe_bDiffeo hA hB (xyRotIso θ)
    (scale_pLin A B (Real.cos θ) (-Real.sin θ) (Real.sin θ) (Real.cos θ)) p, coe_bDiffeo hA hB
    yReflIso (scale_pLin A B 1 0 0 (-1)) p⟩

private theorem biaxialRotIso_add_int_two_pi {A B : ℝ} {hA : 0 < A} {hB : 0 < B} (θ : ℝ) (m : ℤ) :
    biaxialRotIso hA hB (θ + (m : ℝ) * (2 * Real.pi)) = biaxialRotIso hA hB θ :=
    TauCeti.RiemannianIsometry.ext fun p ↦ ellipsoidCoe_injective hA hA hB <| by
    rw [(ellipsoidCoe_biaxial _ p).1, (ellipsoidCoe_biaxial θ p).1, xyRotIso_add_int_two_pi]

private theorem biaxialReflIso_conj_apply {A B : ℝ} {hA : 0 < A} {hB : 0 < B} (θ : ℝ) (p : Ellipsoid
    hA hA hB) : biaxialReflIso hA hB (biaxialReflIso hA hB p) = p ∧ biaxialReflIso hA hB
    (biaxialRotIso hA hB θ (biaxialReflIso hA hB p)) = biaxialRotIso hA hB (-θ) p :=
    ⟨ellipsoidCoe_injective hA hA hB <| by
      rw [(ellipsoidCoe_biaxial 0 _).2, (ellipsoidCoe_biaxial 0 p).2, (yReflIso_dihedral_laws 0
        _).1],
    ellipsoidCoe_injective hA hA hB <| by
      rw [(ellipsoidCoe_biaxial 0 _).2, (ellipsoidCoe_biaxial θ _).1, (ellipsoidCoe_biaxial 0 p).2,
        (ellipsoidCoe_biaxial (-θ) p).1]
      exact DFunLike.congr_fun (yReflIso_dihedral_laws θ (ellipsoidCoe p)).2.1 (ellipsoidCoe p)⟩

private theorem closedForms_biaxialIso {A B : ℝ} {hA : 0 < A} {hB : 0 < B} (Φ :
    TauCeti.RiemannianIsometry (𝓡 2) (𝓡 2) (Ellipsoid hA hA hB) (Ellipsoid hA hA hB)) (u v :
    ContMDiffMap (𝓡 2) 𝓘(ℝ, ℝ) (Ellipsoid hA hA hB) ℝ ∞) : closedMassBilinForm (𝓡 2) (Ellipsoid hA
    hA hB) (smoothMapIsometryEquiv Φ u) (smoothMapIsometryEquiv Φ v) = closedMassBilinForm (𝓡 2)
    (Ellipsoid hA hA hB) u v ∧ closedDirichletBilinForm (𝓡 2) (Ellipsoid hA hA hB)
    (smoothMapIsometryEquiv Φ u) (smoothMapIsometryEquiv Φ v) = closedDirichletBilinForm (𝓡 2)
    (Ellipsoid hA hA hB) u v :=
  ⟨by
    simp only [closedMassBilinForm_apply, smoothMapIsometryEquiv_coe, Function.comp_apply]
    exact Φ.measurePreserving_riemannianVolume.integral_comp
      Φ.toDiffeomorph.toHomeomorph.measurableEmbedding (fun y ↦ u y * v y),
   by
    rw [closedDirichletBilinForm_apply, closedDirichletBilinForm_apply, integral_congr_ae
      (Filter.Eventually.of_forall fun x ↦ by
        rw [smoothMapIsometryEquiv_coe, smoothMapIsometryEquiv_coe, ← Φ.inner_mfderiv x,
          Φ.isLocalRiemannianIsometry.mfderiv_mgradient_comp ((u.contMDiff.of_le (by simp)
          |>.mdifferentiable one_ne_zero) (Φ x)), Φ.isLocalRiemannianIsometry.mfderiv_mgradient_comp
          ((v.contMDiff.of_le (by simp) |>.mdifferentiable one_ne_zero) (Φ x))])]
    exact Φ.measurePreserving_riemannianVolume.integral_comp
      Φ.toDiffeomorph.toHomeomorph.measurableEmbedding (fun y ↦ ⟪mgradient (𝓡 2) (u : _ → ℝ) y,
      mgradient (𝓡 2) (v : _ → ℝ) y⟫_ℝ)⟩
section BiaxialPullbackGroupLaws
variable {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
private theorem smoothIso_apply {Φ : TauCeti.RiemannianIsometry (𝓡 2) (𝓡 2) (Ellipsoid hA hA hB)
    (Ellipsoid hA hA hB)} (f : ContMDiffMap (𝓡 2) 𝓘(ℝ, ℝ) (Ellipsoid hA hA hB) ℝ ∞) (p : Ellipsoid
    hA hA hB) : smoothMapIsometryEquiv Φ f p = f (Φ p) := congr_fun (smoothMapIsometryEquiv_coe Φ f)
    p

/-- Identity, contravariant addition, and `2π`-periodicity of rotation pullbacks `T_θ`. -/
theorem smoothMapIsometryEquiv_biaxialRotIso_laws (θ₁ θ₂ : ℝ) (f : ContMDiffMap (𝓡 2) 𝓘(ℝ, ℝ)
    (Ellipsoid hA hA hB) ℝ ∞) : smoothMapIsometryEquiv (biaxialRotIso hA hB 0) = LinearEquiv.refl ℝ
    (ContMDiffMap (𝓡 2) 𝓘(ℝ, ℝ) (Ellipsoid hA hA hB) ℝ ∞) ∧ smoothMapIsometryEquiv (biaxialRotIso hA
    hB (θ₁ + θ₂)) f = smoothMapIsometryEquiv (biaxialRotIso hA hB θ₂) (smoothMapIsometryEquiv
    (biaxialRotIso hA hB θ₁) f) ∧ smoothMapIsometryEquiv (biaxialRotIso hA hB (2 * Real.pi)) =
    LinearEquiv.refl ℝ (ContMDiffMap (𝓡 2) 𝓘(ℝ, ℝ) (Ellipsoid hA hA hB) ℝ ∞) := by
  have hz : smoothMapIsometryEquiv (biaxialRotIso hA hB 0) = LinearEquiv.refl ℝ (ContMDiffMap (𝓡 2)
    𝓘(ℝ, ℝ) (Ellipsoid hA hA hB) ℝ ∞) := LinearEquiv.ext fun g ↦ DFunLike.ext _ _ fun p ↦
      (smoothIso_apply hA hB g p).trans (congrArg g (ellipsoidCoe_injective hA hA hB <|
        (ellipsoidCoe_biaxial 0 p).1.trans (DFunLike.congr_fun (xyRotIso_group_laws 0 0).1 _)))
  refine ⟨hz, DFunLike.ext _ _ fun p ↦ ?_, by
    simpa using (congrArg smoothMapIsometryEquiv (biaxialRotIso_add_int_two_pi (hA := hA) (hB := hB)
      0 1)).trans hz⟩
  rw [smoothIso_apply, smoothIso_apply, smoothIso_apply]
  exact congrArg f (ellipsoidCoe_injective hA hA hB <| by
    rw [(ellipsoidCoe_biaxial _ p).1, (ellipsoidCoe_biaxial θ₁ _).1, (ellipsoidCoe_biaxial θ₂ p).1,
      add_comm, (xyRotIso_group_laws θ₂ θ₁).2.1, LinearIsometryEquiv.trans_apply])

/-- Involution and dihedral conjugation laws for `smoothMapIsometryEquiv (biaxialReflIso hA hB)`. -/
theorem smoothMapIsometryEquiv_biaxialReflIso_laws (θ : ℝ) (f : ContMDiffMap (𝓡 2) 𝓘(ℝ, ℝ)
    (Ellipsoid hA hA hB) ℝ ∞) : smoothMapIsometryEquiv (biaxialReflIso hA hB)
    (smoothMapIsometryEquiv (biaxialReflIso hA hB) f) = f ∧ smoothMapIsometryEquiv (biaxialReflIso
    hA hB) (smoothMapIsometryEquiv (biaxialRotIso hA hB θ) (smoothMapIsometryEquiv (biaxialReflIso
    hA hB) f)) = smoothMapIsometryEquiv (biaxialRotIso hA hB (-θ)) f := ⟨DFunLike.ext _ _ fun p ↦ by
      rw [smoothIso_apply, smoothIso_apply, (biaxialReflIso_conj_apply 0 p).1],
    DFunLike.ext _ _ fun p ↦ by
      rw [smoothIso_apply, smoothIso_apply, smoothIso_apply, smoothIso_apply,
        (biaxialReflIso_conj_apply θ p).2]⟩

/-- Smooth pullback `T_θ` preserves both `closedMassBilinForm` and `closedDirichletBilinForm`. -/
theorem closedForms_biaxialRotIso (θ : ℝ) (f g : ContMDiffMap (𝓡 2) 𝓘(ℝ, ℝ) (Ellipsoid hA hA hB) ℝ
    ∞) : closedMassBilinForm (𝓡 2) (Ellipsoid hA hA hB) (smoothMapIsometryEquiv (biaxialRotIso hA hB
    θ) f) (smoothMapIsometryEquiv (biaxialRotIso hA hB θ) g) = closedMassBilinForm (𝓡 2) (Ellipsoid
    hA hA hB) f g ∧ closedDirichletBilinForm (𝓡 2) (Ellipsoid hA hA hB) (smoothMapIsometryEquiv
    (biaxialRotIso hA hB θ) f) (smoothMapIsometryEquiv (biaxialRotIso hA hB θ) g) =
    closedDirichletBilinForm (𝓡 2) (Ellipsoid hA hA hB) f g := closedForms_biaxialIso (biaxialRotIso
    hA hB θ) f g

/-- Smooth pullback `R_y` preserves both `closedMassBilinForm` and `closedDirichletBilinForm`. -/
theorem closedForms_biaxialReflIso (f g : ContMDiffMap (𝓡 2) 𝓘(ℝ, ℝ) (Ellipsoid hA hA hB) ℝ ∞) :
    closedMassBilinForm (𝓡 2) (Ellipsoid hA hA hB) (smoothMapIsometryEquiv (biaxialReflIso hA hB) f)
    (smoothMapIsometryEquiv (biaxialReflIso hA hB) g) = closedMassBilinForm (𝓡 2) (Ellipsoid hA hA
    hB) f g ∧ closedDirichletBilinForm (𝓡 2) (Ellipsoid hA hA hB) (smoothMapIsometryEquiv
    (biaxialReflIso hA hB) f) (smoothMapIsometryEquiv (biaxialReflIso hA hB) g) =
    closedDirichletBilinForm (𝓡 2) (Ellipsoid hA hA hB) f g := closedForms_biaxialIso
    (biaxialReflIso hA hB) f g
end BiaxialPullbackGroupLaws
section CourantFischerInertia
variable {X : Type*} [AddCommGroup X] [Module ℝ X]
private theorem rayleigh_lt {a b : BilinForm ℝ X} {W : Submodule ℝ X} [Module.Finite ℝ W] (hpos : 0
    < Module.finrank ℝ W) (hb : b.IsPosDefOn W) {μ : ℝ} (hneg : (a - μ • b).IsNegDefOn W) :
    a.subspaceRayleighSup b W < μ := by
  let c : BilinForm ℝ X := μ • b - a
  have hc : c.IsPosDefOn W := fun u huW hune ↦ by
    have hn := hneg u huW hune
    simp only [c, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hn ⊢
    linarith
  obtain ⟨M, hM⟩ := b.bddAbove_subspaceRayleighSet_of_finite hc
  let R : ℝ := max M 1
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right M 1)
  refine lt_of_le_of_lt (a.subspaceRayleighSup_le_of_forall_le hpos fun u huW hune ↦ ?_)
    (sub_lt_self μ (inv_pos.mpr hR_pos))
  have hmul : b u u ≤ R * (μ * b u u - a u u) := by
    simpa only [c, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] using (div_le_iff₀ (hc u
      huW hune)).mp ((hM ⟨u, ⟨huW, hune⟩, rfl⟩).trans (le_max_left M 1))
  rw [BilinForm.rayleighQuotient_le_iff (hb u huW hune)]
  by_contra hnot
  linarith [mul_lt_mul_of_pos_left (lt_of_not_ge hnot) hR_pos, show R * ((μ - R⁻¹) * b u u) = R * (μ
    * b u u) - b u u by
      linear_combination -b u u * mul_inv_cancel₀ hR_pos.ne']

/-- Courant–Fischer threshold equivalence `a.courantFischer b U k < μ ↔ k + 1 ≤ negInertiaIndex`. -/
theorem courantFischer_lt_iff_negInertiaIndex {a b : BilinForm ℝ X} {U : Submodule ℝ X} {k : ℕ} {μ :
    ℝ} (hb : b.IsPosDefOn U) (ha : a.IsNonnegOn U) (hne : (a.courantFischerSet b U k).Nonempty)
    (hbdd : BddAbove ((a - μ • b).negDefDims U)) : a.courantFischer b U k < μ ↔ k + 1 ≤ (a - μ •
    b).negInertiaIndex U := by
  refine ⟨fun hlt ↦ ?_, fun hle ↦ ?_⟩
  · rw [BilinForm.courantFischer_def] at hlt
    obtain ⟨r, ⟨W, ⟨hWU, _, hDim⟩, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt hne hlt
    exact hDim ▸ (a - μ • b).finrank_le_negInertiaIndex hbdd hWU fun u huW hune ↦ by
      have ha_lt := (div_lt_iff₀ (hb u (hWU huW) hune)).mp (lt_of_le_of_lt
        (a.le_subspaceRayleighSup_of_mem (hb.mono hWU) huW hune) hr_lt)
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      linarith
  · rw [BilinForm.negInertiaIndex_def] at hle
    obtain ⟨W, hWU, hFin, hNeg, hDim⟩ := Nat.sSup_mem ((a - μ • b).negDefDims_nonempty U) hbdd
    obtain ⟨W', hW'W, hFin', hDim'⟩ := @BilinForm.exists_submodule_le_finrank_eq X _ _ W hFin (k +
      1) (by omega)
    exact lt_of_le_of_lt (csInf_le (BilinForm.bddBelow_courantFischerSet_of_nonneg ha hb k) ⟨W',
      ⟨hW'W.trans hWU, hFin', hDim'⟩, rfl⟩) (@rayleigh_lt X _ _ a b W' hFin' (by omega) (hb.mono
      (hW'W.trans hWU)) μ (hNeg.mono hW'W))

/-- Upper bound on `(a - μ • b).negDefDims U` and `negInertiaIndex` when `μ ≤ courantFischer`. -/
theorem bddAbove_negDefDims_of_le_courantFischer {a b : BilinForm ℝ X} {U : Submodule ℝ X} {K : ℕ}
    {μ : ℝ} (hb : b.IsPosDefOn U) (ha : a.IsNonnegOn U) (hμ : μ ≤ a.courantFischer b U K) : BddAbove
    ((a - μ • b).negDefDims U) ∧ (a - μ • b).negInertiaIndex U ≤ K := by
  rw [BilinForm.courantFischer_def] at hμ
  have hall (W : Submodule ℝ X) (hWU : W ≤ U) (hFin : Module.Finite ℝ W) (hNeg : (a - μ •
    b).IsNegDefOn W) : Module.finrank ℝ W ≤ K := by
    by_contra hnot
    obtain ⟨W', hW'W, hFin', hDim'⟩ := @BilinForm.exists_submodule_le_finrank_eq X _ _ W hFin (K +
      1) (by omega)
    linarith [@rayleigh_lt X _ _ a b W' hFin' (by omega) (hb.mono (hW'W.trans hWU)) μ (hNeg.mono
      hW'W), csInf_le (BilinForm.bddBelow_courantFischerSet_of_nonneg ha hb K) ⟨W', ⟨hW'W.trans hWU,
      hFin', hDim'⟩, rfl⟩]
  exact ⟨(a - μ • b).bddAbove_negDefDims_of_forall_le K hall, (a - μ •
    b).negInertiaIndex_le_of_forall_le K hall⟩

private theorem negDefDims_shift_mono {a b : BilinForm ℝ X} {U : Submodule ℝ X} (hb : b.IsNonnegOn
    U) {μ₁ μ₂ : ℝ} (hμ : μ₁ ≤ μ₂) : (a - μ₁ • b).negDefDims U ⊆ (a - μ₂ • b).negDefDims U := fun _
    ⟨W, hWU, hFin, hNeg, hd⟩ ↦ ⟨W, hWU, hFin, fun u huW hune ↦ by
    have ⟨h1, hbu⟩ := (⟨hNeg u huW hune, hb u (hWU huW)⟩ : _ ∧ _)
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h1 ⊢
    nlinarith, hd⟩

private theorem exists_nonneg_codim {q : BilinForm ℝ X} (V₀ : Submodule ℝ X) [Module.Finite ℝ V₀] :
    ∃ P : Submodule ℝ X, P ≤ V₀ ∧ Module.Finite ℝ P ∧ q.IsNonnegOn P ∧ Module.finrank ℝ V₀ ≤
    Module.finrank ℝ P + q.negInertiaIndex V₀ := by
  have hBdd₀ := q.negDefDims_bddAbove_of_finite V₀
  obtain ⟨N, hNV₀, hNFin, hNNeg, hNDim⟩ := Nat.sSup_mem (q.negDefDims_nonempty V₀) hBdd₀
  let bN := Module.finBasis ℝ N
  let Φ : V₀ →ₗ[ℝ] (Fin (Module.finrank ℝ N) → ℝ) := LinearMap.pi fun i ↦ (q (bN i).val + q.flip (bN
    i).val).domRestrict V₀
  let P : Submodule ℝ X := (LinearMap.ker Φ).map V₀.subtype
  have hPV₀ : P ≤ V₀ := fun _ ⟨v, _, hv⟩ ↦ hv ▸ v.property
  let eKP : LinearMap.ker Φ ≃ₗ[ℝ] P := Submodule.equivMapOfInjective V₀.subtype
    Subtype.coe_injective (LinearMap.ker Φ)
  have horth_N : ∀ p ∈ P, ∀ n ∈ N, q n p + q p n = 0 := by
    rintro _ ⟨v, hvK, rfl⟩ n hn
    have hrep := congrArg N.subtype (bN.sum_repr ⟨n, hn⟩).symm
    rw [map_sum] at hrep
    simp_rw [map_smul, Submodule.coe_subtype] at hrep
    change (q.flip (V₀.subtype v) + q (V₀.subtype v)) n = 0
    rw [hrep, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [map_smul, smul_eq_mul, show (q.flip (V₀.subtype v) + q (V₀.subtype v)) (bN i).val = 0 from
        congr_fun (LinearMap.mem_ker.mp hvK) i, mul_zero]
  refine ⟨P, hPV₀, Module.Finite.equiv eKP, fun p hpP ↦ ?_, by
    have ⟨hrn, hran, hKP⟩ := (⟨LinearMap.finrank_range_add_finrank_ker Φ, Submodule.finrank_le
      (LinearMap.range Φ), eKP.finrank_eq⟩ : _ ∧ _ ∧ _)
    rw [Module.finrank_pi, Fintype.card_fin] at hran
    rw [BilinForm.negInertiaIndex_def]
    omega⟩
  by_contra hp_not
  have hp_neg : q p p < 0 := lt_of_not_ge hp_not
  have hp_ne : p ≠ 0 := fun h0 ↦ by simp [h0] at hp_neg
  have hp_not_N : p ∉ N := fun hpN ↦ by linarith [horth_N p hpP p hpN]
  let S_p : Submodule ℝ X := Submodule.span ℝ {p}
  have hDisj : N ⊓ S_p = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u ⟨huN, huSp⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp huSp
    by_cases hc : c = 0
    · simp [hc]
    · exact False.elim (hp_not_N (by simpa [hc] using N.smul_mem c⁻¹ huN))
  have hDim_N' := Submodule.finrank_sup_add_finrank_inf_eq N S_p
  rw [hDisj, finrank_bot, add_zero, finrank_span_singleton hp_ne] at hDim_N'
  have hle_idx := @BilinForm.finrank_le_negInertiaIndex X _ _ q V₀ (N ⊔ S_p) hBdd₀ (sup_le hNV₀
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hPV₀ hpP)))) (Submodule.finite_sup N S_p)
    fun u hu hune ↦ by
      obtain ⟨n, hnN, w, hwSp, rfl⟩ := Submodule.mem_sup.mp hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hwSp
      rw [show q (n + c • p) (n + c • p) = q n n + c ^ 2 * q p p by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        linear_combination c * horth_N p hpP n hnN]
      by_cases hn0 : n = 0
      · subst hn0
        have hc0 : c ≠ 0 := fun h0 ↦ hune (by simp [h0])
        nlinarith [sq_pos_of_ne_zero hc0, show q 0 0 = 0 from map_zero _]
      · linarith [hNNeg n hnN hn0, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hp_neg.le]
  rw [BilinForm.negInertiaIndex_def] at hle_idx
  omega

private theorem finrank_le_add_idx {q : BilinForm ℝ X} {Y Z W : Submodule ℝ X} (hOrtho :
    q.IsSubmoduleOrtho Y Z) (hBddY : BddAbove (q.negDefDims Y)) (hBddZ : BddAbove (q.negDefDims Z))
    (hW : W ≤ Y ⊔ Z) [Module.Finite ℝ W] (hNeg : q.IsNegDefOn W) : Module.finrank ℝ W ≤
    q.negInertiaIndex Y + q.negInertiaIndex Z := by
  let bW := Module.finBasis ℝ W
  choose y_fn hy_mem z_fn hz_mem hyz_eq using fun i ↦ Submodule.mem_sup.mp (hW (bW i).property)
  let Y₀ : Submodule ℝ X := Submodule.span ℝ (Set.range y_fn)
  let Z₀ : Submodule ℝ X := Submodule.span ℝ (Set.range z_fn)
  have ⟨hY₀Y, hZ₀Z⟩ : Y₀ ≤ Y ∧ Z₀ ≤ Z := ⟨Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ hy_mem i,
    Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ hz_mem i⟩
  have hFinY₀ : Module.Finite ℝ Y₀ := Module.Finite.span_of_finite ℝ (Set.finite_range y_fn)
  have hFinZ₀ : Module.Finite ℝ Z₀ := Module.Finite.span_of_finite ℝ (Set.finite_range z_fn)
  have hW_le_YZ₀ : W ≤ Y₀ ⊔ Z₀ := fun w hw ↦ by
    have hrep := congrArg W.subtype (bW.sum_repr ⟨w, hw⟩).symm
    rw [map_sum] at hrep
    simp_rw [map_smul, Submodule.coe_subtype] at hrep
    rw [hrep]
    refine Submodule.sum_mem (Y₀ ⊔ Z₀) fun i _ ↦ (Y₀ ⊔ Z₀).smul_mem _ ?_
    rw [← hyz_eq i]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨i, rfl⟩) (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨PY, hPYY₀, hPYFin, hPY_nn, hPY_dim⟩ := exists_nonneg_codim (q := q) Y₀
  obtain ⟨PZ, hPZZ₀, hPZFin, hPZ_nn, hPZ_dim⟩ := exists_nonneg_codim (q := q) Z₀
  have hFinPYZ : Module.Finite ℝ (PY ⊔ PZ : Submodule ℝ X) := Submodule.finite_sup PY PZ
  have hFinYZ₀ : Module.Finite ℝ (Y₀ ⊔ Z₀ : Submodule ℝ X) := Submodule.finite_sup Y₀ Z₀
  have hFinInf : Module.Finite ℝ (Y₀ ⊓ Z₀ : Submodule ℝ X) := Module.Finite.of_injective
    (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective inf_le_left)
  have hP_nn_q : q.IsNonnegOn (PY ⊔ PZ) := fun u huP ↦ by
    obtain ⟨py, hpy, pz, hpz, rfl⟩ := Submodule.mem_sup.mp huP
    rw [hOrtho.apply_add_self (hY₀Y (hPYY₀ hpy)) (hZ₀Z (hPZZ₀ hpz))]
    linarith [hPY_nn py hpy, hPZ_nn pz hpz]
  have hGrass_WP := Submodule.finrank_sup_add_finrank_inf_eq W (PY ⊔ PZ)
  rw [(hNeg.disjoint_of_isNonnegOn hP_nn_q).eq_bot, finrank_bot, add_zero] at hGrass_WP
  have ⟨hWP_le, hGrass_YZ₀, hGrass_P, hInf_mono, hdY_mono, hdZ_mono⟩ := (⟨Submodule.finrank_mono
    (sup_le hW_le_YZ₀ (sup_le_sup hPYY₀ hPZZ₀)), Submodule.finrank_sup_add_finrank_inf_eq Y₀ Z₀,
    Submodule.finrank_sup_add_finrank_inf_eq PY PZ, Submodule.finrank_mono (inf_le_inf hPYY₀ hPZZ₀),
    q.negInertiaIndex_mono hY₀Y hBddY, q.negInertiaIndex_mono hZ₀Z hBddZ⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  omega

/-- Additive splitting `q.negInertiaIndex U = q.negInertiaIndex Y + q.negInertiaIndex Z`. -/
theorem negInertiaIndex_sup_of_ortho {q : BilinForm ℝ X} {U Y Z : Submodule ℝ X} (hU : U = Y ⊔ Z)
    (hOrtho : q.IsSubmoduleOrtho Y Z) (hBddY : BddAbove (q.negDefDims Y)) (hBddZ : BddAbove
    (q.negDefDims Z)) : BddAbove (q.negDefDims U) ∧ q.negInertiaIndex U = q.negInertiaIndex Y +
    q.negInertiaIndex Z := by
  subst hU
  have hall (W : Submodule ℝ X) (hW : W ≤ Y ⊔ Z) (hFin : Module.Finite ℝ W) (hNeg : q.IsNegDefOn W)
    := @finrank_le_add_idx X _ _ q Y Z W hOrtho hBddY hBddZ hW hFin hNeg
  have hBddUZ := q.bddAbove_negDefDims_of_forall_le (q.negInertiaIndex Y + q.negInertiaIndex Z) hall
  refine ⟨hBddUZ, le_antisymm (q.negInertiaIndex_le_of_forall_le _ hall) ?_⟩
  obtain ⟨WY, hWYY, hWYFin, hWYNeg, hWYDim⟩ := Nat.sSup_mem (q.negDefDims_nonempty Y) hBddY
  obtain ⟨WZ, hWZZ, hWZFin, hWZNeg, hWZDim⟩ := Nat.sSup_mem (q.negDefDims_nonempty Z) hBddZ
  have hDisj : WY ⊓ WZ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    exact fun u ⟨huY, huZ⟩ ↦ hWYNeg.eq_zero_of_nonneg huY (le_of_eq (hOrtho.1 u (hWYY huY) u (hWZZ
      huZ)).symm)
  have hsup := @Submodule.finrank_sup_add_finrank_inf_eq ℝ X _ _ _ WY WZ hWYFin hWZFin
  rw [hDisj, finrank_bot, add_zero, hWYDim, hWZDim] at hsup
  refine hsup ▸ @BilinForm.finrank_le_negInertiaIndex X _ _ q (Y ⊔ Z) (WY ⊔ WZ) hBddUZ (sup_le_sup
    hWYY hWZZ) (@Submodule.finite_sup ℝ X _ _ _ WY WZ hWYFin hWZFin) fun u hu hune ↦ ?_
  obtain ⟨wy, hwy, wz, hwz, rfl⟩ := Submodule.mem_sup.mp hu
  rw [hOrtho.apply_add_self (hWYY hwy) (hWZZ hwz)]
  by_cases hy0 : wy = 0
  · subst hy0
    simpa only [map_zero, zero_add] using hWZNeg wz hwz fun hz0 ↦ hune (by simp [hz0])
  · by_cases hz0 : wz = 0
    · simpa [hz0] using hWYNeg wy hwy hy0
    · linarith [hWYNeg wy hwy hy0, hWZNeg wz hwz hz0]

private theorem ortho_finset_sup {q : BilinForm ℝ X} {Y : Submodule ℝ X} {V : ℕ → Submodule ℝ X}
    (s : Finset ℕ) (h : ∀ j ∈ s, q.IsSubmoduleOrtho Y (V j)) : q.IsSubmoduleOrtho Y (s.sup V) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    exact ⟨fun _ _ z hz ↦ by rw [(Submodule.mem_bot ℝ).mp hz, map_zero],
      fun z hz _ _ ↦ by rw [(Submodule.mem_bot ℝ).mp hz, map_zero, LinearMap.zero_apply]⟩
  | @insert j s _ ih =>
    rw [Finset.sup_insert]
    have ⟨hjO, hsO⟩ := (⟨h j (Finset.mem_insert_self j s), ih fun i hi ↦ h i
      (Finset.mem_insert_of_mem hi)⟩ : _ ∧ _)
    refine ⟨fun y hy z hz ↦ ?_, fun z hz y hy ↦ ?_⟩
    · obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
      rw [map_add, hjO.1 y hy u hu, hsO.1 y hy v hv, add_zero]
    · obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
      rw [map_add, LinearMap.add_apply, hjO.2 u hu y hy, hsO.2 v hv y hy, add_zero]

private theorem idx_finsetSup {q : BilinForm ℝ X} {V : ℕ → Submodule ℝ X} (s : Finset ℕ)
    (hOrtho : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → q.IsSubmoduleOrtho (V a) (V b))
    (hBdd : ∀ i ∈ s, BddAbove (q.negDefDims (V i))) : BddAbove (q.negDefDims (s.sup V)) ∧
    q.negInertiaIndex (s.sup V) = ∑ i ∈ s, q.negInertiaIndex (V i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, Finset.sum_empty, BilinForm.negInertiaIndex_bot]
    exact ⟨@BilinForm.negDefDims_bddAbove_of_finite X _ _ q ⊥ inferInstance, rfl⟩
  | @insert i s hi ih =>
    obtain ⟨hBdd_s, hEq_s⟩ := ih (fun a ha b hb ↦ hOrtho a (Finset.mem_insert_of_mem ha) b
      (Finset.mem_insert_of_mem hb)) (fun j hj ↦ hBdd j (Finset.mem_insert_of_mem hj))
    obtain ⟨hBSup, hISup⟩ := negInertiaIndex_sup_of_ortho rfl (ortho_finset_sup s fun j hj ↦ hOrtho
      i (Finset.mem_insert_self i s) j (Finset.mem_insert_of_mem hj) fun hEq ↦ hi (hEq ▸ hj)) (hBdd
      i (Finset.mem_insert_self i s)) hBdd_s
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact ⟨hBSup, hISup.trans (by rw [hEq_s])⟩
end CourantFischerInertia
private theorem comp_sum {X : Type*} [AddCommGroup X] [Module ℝ X] {ι : Type*} (A : X →ₗ[ℝ] X) (s :
    Finset ι) (F : ι → X →ₗ[ℝ] X) : A.comp (∑ i ∈ s, F i) = ∑ i ∈ s, A.comp (F i) :=
  LinearMap.ext fun _ ↦ by simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]

private theorem sum_comp {X : Type*} [AddCommGroup X] [Module ℝ X] {ι : Type*} (s : Finset ι) (F : ι
    → X →ₗ[ℝ] X) (A : X →ₗ[ℝ] X) : (∑ i ∈ s, F i).comp A = ∑ i ∈ s, (F i).comp A :=
  LinearMap.ext fun _ ↦ by simp only [LinearMap.comp_apply, LinearMap.sum_apply]

private theorem per_step {M : Type*} [AddCommGroup M] {N : ℕ} {g : ℤ → M} (hper : ∀ z : ℤ, g (z + (N
    : ℤ)) = g z) : ∑ r ∈ Finset.range N, g ((r : ℤ) + 1) = ∑ r ∈ Finset.range N, g (r : ℤ) :=
    sub_eq_zero.mp <| by
    rw [← Finset.sum_sub_distrib, show (∑ r ∈ Finset.range N, (g ((r : ℤ) + 1) - g (r : ℤ))) =
      g (N : ℤ) - g 0 by simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] using
        Finset.sum_range_sub (fun r : ℕ ↦ g (r : ℤ)) N,
      show (N : ℤ) = 0 + (N : ℤ) by ring, hper 0, sub_self]

private theorem per_shift {M : Type*} [AddCommGroup M] {N : ℕ} {g : ℤ → M} (hper : ∀ z : ℤ, g (z +
    (N : ℤ)) = g z) (s : ℤ) : ∑ r ∈ Finset.range N, g ((r : ℤ) + s) = ∑ r ∈ Finset.range N, g (r :
    ℤ) := by
  have hnat (m : ℕ) (h : ℤ → M) (hh : ∀ z : ℤ, h (z + (N : ℤ)) = h z) : ∑ r ∈ Finset.range N, h ((r
    : ℤ) + (m : ℤ)) = ∑ r ∈ Finset.range N, h (r : ℤ) := by
    induction m with
    | zero => simp
    | succ m ih => simpa only [Nat.cast_add, Nat.cast_one, add_right_comm, add_assoc] using
      (per_step (g := fun z ↦ h (z + (m : ℤ))) fun z ↦ by
          rw [show z + (N : ℤ) + (m : ℤ) = (z + (m : ℤ)) + (N : ℤ) by ring, hh]).trans ih
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg s
  · exact hnat m g hper
  · exact (hnat m (fun z ↦ g (z - (m : ℤ))) fun z ↦ by
      rw [show z + (N : ℤ) - (m : ℤ) = (z - (m : ℤ)) + (N : ℤ) by ring, hper]).symm.trans
      (Finset.sum_congr rfl fun r _ ↦ congrArg g (by ring))

private theorem per_neg {M : Type*} [AddCommGroup M] {N : ℕ} {g : ℤ → M} (hper : ∀ z : ℤ, g (z + (N
    : ℤ)) = g z) : ∑ r ∈ Finset.range N, g (-(r : ℤ)) = ∑ r ∈ Finset.range N, g (r : ℤ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [← Finset.sum_range_reflect (fun r : ℕ ↦ g (-(r : ℤ))) N]
    refine (Finset.sum_congr rfl fun r hr ↦ ?_).trans (per_step hper)
    have hrN := Finset.mem_range.mp hr
    rw [← hper (-((N - 1 - r : ℕ) : ℤ)), show -((N - 1 - r : ℕ) : ℤ) + (N : ℤ) = (r : ℤ) + 1 by
      omega]

private theorem sum_sin_zero (N : ℕ) (m : ℤ) : ∑ r ∈ Finset.range N, Real.sin ((m : ℝ) * (r : ℝ) *
    (2 * Real.pi / (N : ℝ))) = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    let g (z : ℤ) := Real.sin ((m : ℝ) * (z : ℝ) * (2 * Real.pi / (N : ℝ)))
    have href := per_neg (N := N) (g := g) fun z ↦ by
      dsimp only [g]
      rw [Int.cast_add, Int.cast_natCast, show (m : ℝ) * ((z : ℝ) + (N : ℝ)) * (2 * Real.pi / (N :
        ℝ)) = (m : ℝ) * (z : ℝ) * (2 * Real.pi / (N : ℝ)) + (m : ℝ) * (2 * Real.pi) by field_simp
        [hN0], Real.sin_add_int_mul_two_pi]
    have hodd : ∑ r ∈ Finset.range N, g (-(r : ℤ)) = -∑ r ∈ Finset.range N, g (r : ℤ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by
        dsimp only [g]
        rw [Int.cast_neg, Int.cast_natCast, show (m : ℝ) * -(r : ℝ) * (2 * Real.pi / (N : ℝ)) = -((m
          : ℝ) * (r : ℝ) * (2 * Real.pi / (N : ℝ))) by ring, Real.sin_neg]
    simpa only [g, Int.cast_natCast] using (show ∑ r ∈ Finset.range N, g (r : ℤ) = 0 by linarith)

private theorem sin_half_ne_zero {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m < N) : Real.sin ((m : ℝ) * (2 *
    Real.pi / (N : ℝ)) / 2) ≠ 0 := by
  have ⟨hN_pos, hm_pos, hm_lt⟩ : (0 : ℝ) < N ∧ (0 : ℝ) < m ∧ (m : ℝ) < N :=
    ⟨by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le m) hmN),
      by exact_mod_cast hm1, by exact_mod_cast hmN⟩
  refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
  rw [show (m : ℝ) * (2 * Real.pi / (N : ℝ)) / 2 = (m : ℝ) * Real.pi / (N : ℝ) by ring,
    div_lt_iff₀ hN_pos]
  linarith [mul_lt_mul_of_pos_right hm_lt Real.pi_pos]

private theorem sum_cos_zero {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m < N) : ∑ r ∈ Finset.range N, Real.cos
    ((m : ℝ) * (r : ℝ) * (2 * Real.pi / (N : ℝ))) = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_of_le_of_lt (Nat.zero_le m) hmN).ne'
  let α : ℝ := (m : ℝ) * (2 * Real.pi / (N : ℝ))
  have hmul : (∑ r ∈ Finset.range N, Real.cos ((r : ℝ) * α)) * (2 * Real.sin (α / 2)) = 0 := by
    rw [Finset.sum_mul]
    simp_rw [show ∀ r : ℕ, Real.cos ((r : ℝ) * α) * (2 * Real.sin (α / 2)) = Real.sin (((r + 1 : ℕ)
      : ℝ) * α - α / 2) - Real.sin ((r : ℝ) * α - α / 2) from fun r ↦ by
      rw [Nat.cast_add, Nat.cast_one, show ((r : ℝ) + 1) * α - α / 2 = (r : ℝ) * α + α / 2 by ring,
        Real.sin_add, Real.sin_sub]
      ring]
    have htel := Finset.sum_range_sub (fun r : ℕ ↦ Real.sin ((r : ℝ) * α - α / 2)) N
    dsimp only [α] at htel ⊢
    rw [Nat.cast_zero, zero_mul, zero_sub, show (N : ℝ) * ((m : ℝ) * (2 * Real.pi / (N : ℝ))) - (m :
      ℝ) * (2 * Real.pi / (N : ℝ)) / 2 = -((m : ℝ) * (2 * Real.pi / (N : ℝ)) / 2) + (m : ℝ) * (2 *
      Real.pi) by
      field_simp [hN0]
      ring, Real.sin_add_nat_mul_two_pi, sub_self] at htel
    exact htel
  refine (Finset.sum_congr rfl fun r _ ↦ congrArg Real.cos ?_).trans ((mul_eq_zero.mp
    hmul).resolve_right (mul_ne_zero two_ne_zero (sin_half_ne_zero hm1 hmN)))
  dsimp only [α]
  ring

private theorem dirichlet_zero {L r : ℕ} (hr1 : 1 ≤ r) (hrN : r < 2 * L + 1) : 1 + 2 * ∑ k ∈
    Finset.Icc 1 L, Real.cos ((k : ℝ) * (r : ℝ) * (2 * Real.pi / ((2 * L + 1 : ℕ) : ℝ))) = 0 := by
  let β : ℝ := (r : ℝ) * (2 * Real.pi / ((2 * L + 1 : ℕ) : ℝ))
  have hker (m : ℕ) : (1 + 2 * ∑ k ∈ Finset.Icc 1 m, Real.cos ((k : ℝ) * β)) * Real.sin (β / 2) =
    Real.sin ((2 * (m : ℝ) + 1) * (β / 2)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp), Nat.cast_add, Nat.cast_one, show (1 + 2 * (Real.cos
        (((m : ℝ) + 1) * β) + ∑ k ∈ Finset.Icc 1 m, Real.cos ((k : ℝ) * β))) * Real.sin (β / 2) = (1
        + 2 * ∑ k ∈ Finset.Icc 1 m, Real.cos ((k : ℝ) * β)) * Real.sin (β / 2) +
              2 * Real.cos (((m : ℝ) + 1) * β) * Real.sin (β / 2) by ring, ih,
        show (2 * ((m : ℝ) + 1) + 1) * (β / 2) = ((m : ℝ) + 1) * β + β / 2 by ring,
        show (2 * (m : ℝ) + 1) * (β / 2) = ((m : ℝ) + 1) * β - β / 2 by ring,
        Real.sin_add, Real.sin_sub]
      ring
  have hN0 : ((2 * L + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hL := hker L
  rw [show 2 * (L : ℝ) + 1 = ((2 * L + 1 : ℕ) : ℝ) by
      push_cast
      ring, show ((2 * L + 1 : ℕ) : ℝ) * (β / 2) = (r : ℝ) * Real.pi by
      dsimp only [β]
      field_simp [hN0], Real.sin_nat_mul_pi] at hL
  rw [← (mul_eq_zero.mp hL).resolve_right (sin_half_ne_zero hr1 hrN)]
  exact congrArg (1 + 2 * ·) (Finset.sum_congr rfl fun k _ ↦ congrArg Real.cos (by
    dsimp only [β]
    ring))

/-- Smooth functions on `Ellipsoid hA hA hB` fixed by the angle-`2π / (2 L + 1)` rotation `T`. -/
def biaxialAxisymSubmodule {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (L : ℕ) : Submodule ℝ (ContMDiffMap
    (𝓡 2) 𝓘(ℝ, ℝ) (Ellipsoid hA hA hB) ℝ ∞) where
  carrier := {f | smoothMapIsometryEquiv (biaxialRotIso hA hB (2 * Real.pi / ((2 * L + 1 : ℕ) : ℝ)))
    f = f}
  add_mem' {f g} hf hg := (map_add _ f g).trans (congrArg₂ (· + ·) hf hg)
  zero_mem' := map_zero _
  smul_mem' c {f} hf := (map_smul _ c f).trans (congrArg (c • ·) hf)

/-- Discrete rotational averaging projection `(2 L + 1)⁻¹ • ∑ r : Fin (2 L + 1), T ^ r.1`. -/
def biaxialAvgProj {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (L : ℕ) : Module.End ℝ (ContMDiffMap (𝓡 2)
    𝓘(ℝ, ℝ) (Ellipsoid hA hA hB) ℝ ∞) := (((2 * L + 1 : ℕ) : ℝ))⁻¹ • ∑ r : Fin (2 * L + 1),
    ((smoothMapIsometryEquiv (biaxialRotIso hA hB (2 * Real.pi / ((2 * L + 1 : ℕ) :
    ℝ)))).toLinearMap ^ r.val)

/-- Discrete `k`-th Fourier cosine projection `(2 / (2 L + 1)) • ∑ r, cos(k r ζ) • T ^ r.1`. -/
def biaxialModeProj {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (L k : ℕ) : Module.End ℝ (ContMDiffMap (𝓡 2)
    𝓘(ℝ, ℝ) (Ellipsoid hA hA hB) ℝ ∞) := (2 / ((2 * L + 1 : ℕ) : ℝ)) • ∑ r : Fin (2 * L + 1),
    Real.cos ((k : ℝ) * (r.val : ℝ) * (2 * Real.pi / ((2 * L + 1 : ℕ) : ℝ))) •
    ((smoothMapIsometryEquiv (biaxialRotIso hA hB (2 * Real.pi / ((2 * L + 1 : ℕ) :
    ℝ)))).toLinearMap ^ r.val)

/-- Normalized discrete skew-rotation operator `S_k := (2 sin(k ζ))⁻¹ • (T - T⁻¹)`. -/
def biaxialSkewMap {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (L k : ℕ) : Module.End ℝ (ContMDiffMap (𝓡 2)
    𝓘(ℝ, ℝ) (Ellipsoid hA hA hB) ℝ ∞) := (2 * Real.sin ((k : ℝ) * (2 * Real.pi / ((2 * L + 1 : ℕ) :
    ℝ))))⁻¹ • ((smoothMapIsometryEquiv (biaxialRotIso hA hB (2 * Real.pi / ((2 * L + 1 : ℕ) :
    ℝ)))).toLinearMap - (smoothMapIsometryEquiv (biaxialRotIso hA hB (-(2 * Real.pi / ((2 * L + 1 :
    ℕ) : ℝ))))).toLinearMap)

/-- Reflection-even dihedral mode submodule `V_k^+` inside `range (biaxialModeProj hA hB L k)`. -/
def biaxialCosMode {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (L k : ℕ) : Submodule ℝ (ContMDiffMap (𝓡 2)
    𝓘(ℝ, ℝ) (Ellipsoid hA hA hB) ℝ ∞) := BilinForm.evenSubmodule (smoothMapIsometryEquiv
    (biaxialReflIso hA hB)).toLinearMap (LinearMap.range (biaxialModeProj hA hB L k))

/-- Reflection-odd dihedral mode submodule `V_k^-` inside `range (biaxialModeProj hA hB L k)`. -/
def biaxialSinMode {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (L k : ℕ) : Submodule ℝ (ContMDiffMap (𝓡 2)
    𝓘(ℝ, ℝ) (Ellipsoid hA hA hB) ℝ ∞) := BilinForm.oddSubmodule (smoothMapIsometryEquiv
    (biaxialReflIso hA hB)).toLinearMap (LinearMap.range (biaxialModeProj hA hB L k))

private def ζL (L : ℕ) : ℝ := 2 * Real.pi / ((2 * L + 1 : ℕ) : ℝ)

private def rotL {A B : ℝ} {hA : 0 < A} {hB : 0 < B} (θ : ℝ) := (smoothMapIsometryEquiv
    (biaxialRotIso hA hB θ)).toLinearMap

private def reflL {A B : ℝ} {hA : 0 < A} {hB : 0 < B} := (smoothMapIsometryEquiv (biaxialReflIso hA
    hB)).toLinearMap

private theorem rotL_zero {A B : ℝ} {hA : 0 < A} {hB : 0 < B} : rotL (hA := hA) (hB := hB) 0 =
    LinearMap.id := congrArg LinearEquiv.toLinearMap (smoothMapIsometryEquiv_biaxialRotIso_laws hA
    hB 0 0 0).1

private theorem rotL_comp {A B : ℝ} {hA : 0 < A} {hB : 0 < B} (θ₁ θ₂ : ℝ) : (rotL (hA := hA) (hB :=
    hB) θ₁).comp (rotL θ₂) = rotL (θ₁ + θ₂) := LinearMap.ext fun f ↦ by
    simpa [rotL, add_comm] using (smoothMapIsometryEquiv_biaxialRotIso_laws hA hB θ₂ θ₁ f).2.1.symm

private theorem rotL_inv_apply {A B : ℝ} {hA : 0 < A} {hB : 0 < B} (θ : ℝ) (f : ContMDiffMap (𝓡 2)
    𝓘(ℝ, ℝ) (Ellipsoid hA hA hB) ℝ ∞) : rotL θ (rotL (-θ) f) = f := by
  have hc := DFunLike.congr_fun (rotL_comp (hA := hA) (hB := hB) θ (-θ)) f
  rwa [add_neg_cancel, rotL_zero] at hc

private theorem rotL_pow {A B : ℝ} {hA : 0 < A} {hB : 0 < B} (θ : ℝ) (r : ℕ) : (rotL (hA := hA) (hB
    := hB) θ) ^ r = rotL ((r : ℝ) * θ) := by
  induction r with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, rotL_zero]
    rfl
  | succ r ih =>
    rw [pow_succ', ih, Module.End.mul_eq_comp, rotL_comp, Nat.cast_add, Nat.cast_one]
    exact congrArg rotL (by ring)

private theorem reflL_comp_rot {A B : ℝ} {hA : 0 < A} {hB : 0 < B} (θ : ℝ) : (reflL (hA := hA) (hB
    := hB)).comp (rotL θ) = (rotL (-θ)).comp reflL := LinearMap.ext fun f ↦ by
    have ⟨_, hconj⟩ := smoothMapIsometryEquiv_biaxialReflIso_laws hA hB θ (smoothMapIsometryEquiv
      (biaxialReflIso hA hB) f)
    rwa [(smoothMapIsometryEquiv_biaxialReflIso_laws hA hB θ f).1] at hconj

private def stepZ {A B : ℝ} {hA : 0 < A} {hB : 0 < B} (L : ℕ) (z : ℤ) := rotL (hA := hA) (hB := hB)
    ((z : ℝ) * ζL L)

private theorem stepZ_periodic {A B : ℝ} {hA : 0 < A} {hB : 0 < B} (L : ℕ) (z : ℤ) : stepZ (hA :=
    hA) (hB := hB) L (z + (2 * L + 1 : ℕ)) = stepZ L z := by
  have hN0 : ((2 * L + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  dsimp only [stepZ, rotL, ζL]
  rw [Int.cast_add, Int.cast_natCast, show ((z : ℝ) + ((2 * L + 1 : ℕ) : ℝ)) * (2 * Real.pi / ((2 *
    L + 1 : ℕ) : ℝ)) = (z : ℝ) * (2 * Real.pi / ((2 * L + 1 : ℕ) : ℝ)) + ((1 : ℤ) : ℝ) * (2 *
    Real.pi) by
      push_cast
      field_simp [hN0], biaxialRotIso_add_int_two_pi]

private theorem stepZ_comp {A B : ℝ} {hA : 0 < A} {hB : 0 < B} (L : ℕ) (z₁ z₂ : ℤ) : (stepZ (hA :=
    hA) (hB := hB) L z₁).comp (stepZ L z₂) = stepZ L (z₁ + z₂) := by
  rw [stepZ, stepZ, stepZ, rotL_comp, Int.cast_add, add_mul]

private theorem avg_eq_half {A B : ℝ} {hA : 0 < A} {hB : 0 < B} (L : ℕ) : biaxialAvgProj hA hB L =
    (1 / 2 : ℝ) • biaxialModeProj hA hB L 0 := by
  simp only [biaxialAvgProj, biaxialModeProj, Nat.cast_zero, zero_mul, Real.cos_zero, one_smul,
    smul_smul]
  exact congrArg (· • _) (by ring)

private theorem mProj_sum {A B : ℝ} {hA : 0 < A} {hB : 0 < B} (L k : ℕ) : biaxialModeProj hA hB L k
    = (2 / ((2 * L + 1 : ℕ) : ℝ)) • ∑ r ∈ Finset.range (2 * L + 1), Real.cos ((k : ℝ) * (r : ℝ) * ζL
    L) • stepZ (hA := hA) (hB := hB) L (r : ℤ) := by
  dsimp only [biaxialModeProj, stepZ, ζL]
  refine congrArg (_ • ·) ((Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ Real.cos ((k : ℝ) * (r : ℝ) * (2
    * Real.pi / ((2 * L + 1 : ℕ) : ℝ))) • ((smoothMapIsometryEquiv (biaxialRotIso hA hB (2 * Real.pi
    / ((2 * L + 1 : ℕ) : ℝ)))).toLinearMap ^ r)) (2 * L + 1)).trans (Finset.sum_congr rfl fun r _ ↦
    ?_))
  rw [show (smoothMapIsometryEquiv (biaxialRotIso hA hB _)).toLinearMap = rotL _ from rfl, rotL_pow,
    Int.cast_natCast]

private def sinSum {A B : ℝ} {hA : 0 < A} {hB : 0 < B} (L k : ℕ) := (2 / ((2 * L + 1 : ℕ) : ℝ)) • ∑
    r ∈ Finset.range (2 * L + 1), Real.sin ((k : ℝ) * (r : ℝ) * ζL L) • stepZ (hA := hA) (hB := hB)
    L (r : ℤ)

private theorem cos_per (L k : ℕ) (s z : ℤ) : Real.cos ((k : ℝ) * (((z + (2 * L + 1 : ℕ) - s : ℤ) :
    ℝ)) * ζL L) = Real.cos ((k : ℝ) * (((z - s : ℤ) : ℝ)) * ζL L) := by
  have hN0 : ((2 * L + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [ζL, show (k : ℝ) * (((z + (2 * L + 1 : ℕ) - s : ℤ) : ℝ)) *
      (2 * Real.pi / ((2 * L + 1 : ℕ) : ℝ)) =
    (k : ℝ) * (((z - s : ℤ) : ℝ)) * (2 * Real.pi / ((2 * L + 1 : ℕ) : ℝ)) + (k : ℝ) * (2 * Real.pi)
    by
    push_cast
    field_simp [hN0]
    ring, Real.cos_add_nat_mul_two_pi]

private theorem stepZ_mProj {A B : ℝ} {hA : 0 < A} {hB : 0 < B} (L k : ℕ) (s : ℤ) : (stepZ (hA :=
    hA) (hB := hB) L s).comp (biaxialModeProj hA hB L k) = Real.cos ((k : ℝ) * (s : ℝ) * ζL L) •
    biaxialModeProj hA hB L k + Real.sin ((k : ℝ) * (s : ℝ) * ζL L) • sinSum L k := by
  rw [mProj_sum, sinSum, LinearMap.comp_smul, comp_sum, Finset.sum_congr rfl fun (r : ℕ) _ ↦ show
    (stepZ L s).comp (Real.cos ((k : ℝ) * (r : ℝ) * ζL L) • stepZ L (r : ℤ)) = Real.cos ((k : ℝ) *
    ((r : ℤ) : ℝ) * ζL L) • stepZ L ((r : ℤ) + s) by
      rw [LinearMap.comp_smul, stepZ_comp, add_comm, Int.cast_natCast]]
  let g (z : ℤ) := Real.cos ((k : ℝ) * ((z - s : ℤ) : ℝ) * ζL L) • stepZ (hA := hA) (hB := hB) L z
  have hshift : ∑ r ∈ Finset.range (2 * L + 1), Real.cos ((k : ℝ) * ((r : ℤ) : ℝ) * ζL L) • stepZ
    (hA := hA) (hB := hB) L ((r : ℤ) + s) = ∑ r ∈ Finset.range (2 * L + 1), g (r : ℤ) :=
    (Finset.sum_congr rfl fun r _ ↦ by
      dsimp only [g]
      rw [add_sub_cancel_right]).trans (per_shift (fun z ↦ by
        dsimp only [g]
        rw [stepZ_periodic, cos_per]) s)
  rw [hshift, Finset.sum_congr rfl fun (r : ℕ) _ ↦ show g (r : ℤ) = (Real.cos ((k : ℝ) * (s : ℝ) *
    ζL L) * Real.cos ((k : ℝ) * (r : ℝ) * ζL L)) • stepZ L (r : ℤ) + (Real.sin ((k : ℝ) * (s : ℝ) *
    ζL L) * Real.sin ((k : ℝ) * (r : ℝ) * ζL L)) • stepZ L (r : ℤ) by
    dsimp only [g]
    rw [Int.cast_sub, Int.cast_natCast, show (k : ℝ) * ((r : ℝ) - (s : ℝ)) * ζL L = (k : ℝ) * (r :
      ℝ) * ζL L - (k : ℝ) * (s : ℝ) * ζL L by ring, Real.cos_sub, ← add_smul]
    exact congrArg (· • _) (by ring), Finset.sum_add_distrib, smul_add]
  simp_rw [mul_smul, ← Finset.smul_sum]
  rw [smul_comm (2 / ((2 * L + 1 : ℕ) : ℝ)), smul_comm (2 / ((2 * L + 1 : ℕ) : ℝ))]

private theorem mProj_comp {A B : ℝ} {hA : 0 < A} {hB : 0 < B} (L i j : ℕ) : (biaxialModeProj hA hB
    L i).comp (biaxialModeProj hA hB L j) = ((2 / ((2 * L + 1 : ℕ) : ℝ)) * ∑ s ∈ Finset.range (2 * L
    + 1), Real.cos ((i : ℝ) * (s : ℝ) * ζL L) * Real.cos ((j : ℝ) * (s : ℝ) * ζL L)) •
    biaxialModeProj hA hB L j := by
  nth_rw 1 [mProj_sum]
  rw [LinearMap.smul_comp, sum_comp]
  simp_rw [LinearMap.smul_comp, stepZ_mProj, Int.cast_natCast, smul_add, smul_smul]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul, Finset.sum_congr rfl fun (s : ℕ)
    _ ↦ show Real.cos ((i : ℝ) * (s : ℝ) * ζL L) * Real.sin ((j : ℝ) * (s : ℝ) * ζL L) = (1 / 2 : ℝ)
    * (Real.sin ((((i : ℤ) + (j : ℤ) : ℤ) : ℝ) * (s : ℝ) * ζL L) - Real.sin ((((i : ℤ) - (j : ℤ) :
    ℤ) : ℝ) * (s : ℝ) * ζL L)) by
      rw [Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, show ((i : ℝ) + (j : ℝ)) *
        (s : ℝ) * ζL L =
          (i : ℝ) * (s : ℝ) * ζL L + (j : ℝ) * (s : ℝ) * ζL L by ring,
        show ((i : ℝ) - (j : ℝ)) * (s : ℝ) * ζL L = (i : ℝ) * (s : ℝ) * ζL L - (j : ℝ) * (s : ℝ) *
          ζL L by ring, Real.sin_add, Real.sin_sub]
      ring, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [ζL, sum_sin_zero (2 * L + 1) ((i : ℤ) + (j : ℤ)),
    sum_sin_zero (2 * L + 1) ((i : ℤ) - (j : ℤ)), sub_self, mul_zero, zero_smul, add_zero,
    smul_smul]

/-- Range `range biaxialAvgProj = biaxialAxisymSubmodule` and discrete partition of unity. -/
theorem biaxialAvgProj_range_and_sum {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (L : ℕ) : LinearMap.range
    (biaxialAvgProj hA hB L) = biaxialAxisymSubmodule hA hB L ∧ biaxialAvgProj hA hB L + ∑ k ∈
    Finset.Icc 1 L, biaxialModeProj hA hB L k = LinearMap.id := by
  have hN0 : ((2 * L + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  refine ⟨Submodule.ext fun f ↦ ⟨?_, fun hf ↦ ⟨f, ?_⟩⟩, ?_⟩
  · rintro ⟨g, rfl⟩
    have h1 := DFunLike.congr_fun (stepZ_mProj (hA := hA) (hB := hB) L 0 1) g
    rw [avg_eq_half]
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero,
      LinearMap.comp_apply] at h1
    change smoothMapIsometryEquiv _ (((1 / 2 : ℝ) • biaxialModeProj hA hB L 0) g) = _
    rw [LinearMap.smul_apply, map_smul]
    exact congrArg ((1 / 2 : ℝ) • ·) (by simpa [stepZ, rotL, ζL] using h1)
  · have hpow (r : ℕ) : ((smoothMapIsometryEquiv (biaxialRotIso hA hB (2 * Real.pi / ((2 * L + 1 :
      ℕ) : ℝ)))).toLinearMap ^ r) f = f := by
      induction r with
      | zero => rfl
      | succ r ih => rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, ih,
        LinearEquiv.coe_toLinearMap, show smoothMapIsometryEquiv _ f = f from hf]
    simp only [biaxialAvgProj, LinearMap.smul_apply, LinearMap.sum_apply, hpow, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hN0, one_smul]
  · rw [avg_eq_half]
    simp_rw [mProj_sum]
    rw [← Finset.smul_sum, Finset.sum_comm, smul_smul, show (1
      / 2 * (2 / ((2 * L + 1 : ℕ) : ℝ))) • ∑ r ∈ Finset.range (2 * L + 1), Real.cos ((0 : ℕ) * (r :
      ℝ) * ζL L) • stepZ L (r : ℤ) + (2 / ((2 * L + 1 : ℕ) : ℝ)) • ∑ r ∈ Finset.range (2 * L + 1), ∑
      k ∈ Finset.Icc 1 L, Real.cos ((k : ℝ) * (r : ℝ) * ζL L) • stepZ L (r : ℤ) = ∑ r ∈ Finset.range
      (2 * L + 1), (((2 * L + 1 : ℕ) : ℝ)⁻¹ * (1 + 2 * ∑ k ∈ Finset.Icc 1 L, Real.cos ((k : ℝ) * (r
      : ℝ) * ζL L))) • stepZ L (r : ℤ) by
        simp only [Nat.cast_zero, zero_mul, Real.cos_zero, one_smul]
        simp_rw [← Finset.sum_smul, Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul, ←
          add_smul]
        exact Finset.sum_congr rfl fun r _ ↦ congrArg (· • _) (by ring), Finset.sum_eq_single 0]
    · simp only [Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, Finset.sum_const, Nat.card_Icc 1
        L, nsmul_eq_mul, mul_one]
      rw [show L + 1 - 1 = L by omega, show 1 + 2 * (L : ℝ) = ((2 * L + 1 : ℕ) : ℝ) by
        push_cast
        ring, inv_mul_cancel₀ hN0, one_smul]
      rw [stepZ, Int.cast_zero, zero_mul, rotL_zero]
    · intro r hr hr0
      rw [ζL, dirichlet_zero (Nat.pos_of_ne_zero hr0) (Finset.mem_range.mp hr), mul_zero, zero_smul]
    · exact fun h0 ↦ absurd (Finset.mem_range.mpr (by omega : 0 < 2 * L + 1)) h0

private theorem modeProj_comp_ne {A B : ℝ} {hA : 0 < A} {hB : 0 < B} {L i j : ℕ} (hiL : i ≤ L) (hjL
    : j ≤ L) (hij : i ≠ j) : (biaxialModeProj hA hB L i).comp (biaxialModeProj hA hB L j) = 0 := by
  rw [mProj_comp]
  let d : ℕ := if j ≤ i then i - j else j - i
  have hd : 1 ≤ d ∧ d < 2 * L + 1 := by
    dsimp only [d]
    split_ifs
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
  rw [Finset.sum_congr rfl fun (s : ℕ) _ ↦ show Real.cos ((i : ℝ) * (s : ℝ) * ζL L) * Real.cos ((j :
    ℝ) * (s : ℝ) * ζL L) = (1 / 2 : ℝ) * (Real.cos (((i + j : ℕ) : ℝ) * (s : ℝ) * ζL L) + Real.cos
    ((d : ℝ) * (s : ℝ) * ζL L)) by
      have hdiff : Real.cos ((d : ℝ) * (s : ℝ) * ζL L) = Real.cos ((i : ℝ) * (s : ℝ) * ζL L - (j :
        ℝ) * (s : ℝ) * ζL L) := by
        dsimp only [d]
        split_ifs with hji
        · rw [Nat.cast_sub hji]
          exact congrArg Real.cos (by ring)
        · rw [← Real.cos_neg, Nat.cast_sub (le_of_not_ge hji)]
          exact congrArg Real.cos (by ring)
      rw [Nat.cast_add, show ((i : ℝ) + (j : ℝ)) * (s : ℝ) * ζL L =
        (i : ℝ) * (s : ℝ) * ζL L + (j : ℝ) * (s : ℝ) * ζL L by ring, hdiff, Real.cos_add,
        Real.cos_sub]
      ring, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [ζL, sum_cos_zero (by omega : 1 ≤ i + j) (by omega : i + j < 2 * L + 1),
    sum_cos_zero hd.1 hd.2,
    add_zero, mul_zero, mul_zero, zero_smul]

/-- Mutual annihilation among `biaxialAvgProj` and distinct `biaxialModeProj` up to `L`. -/
theorem biaxialProj_ortho {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {L i j k : ℕ} (hiL : i ≤ L) (hjL : j ≤
    L) (hij : i ≠ j) (hk1 : 1 ≤ k) (hkL : k ≤ L) : (biaxialModeProj hA hB L i).comp (biaxialModeProj
    hA hB L j) = 0 ∧ (biaxialAvgProj hA hB L).comp (biaxialModeProj hA hB L k) = 0 ∧
    (biaxialModeProj hA hB L k).comp (biaxialAvgProj hA hB L) = 0 := by
  rw [avg_eq_half, LinearMap.smul_comp, LinearMap.comp_smul, modeProj_comp_ne (Nat.zero_le L) hkL
    (by omega), modeProj_comp_ne hkL (Nat.zero_le L) (by omega), smul_zero]
  exact ⟨modeProj_comp_ne hiL hjL hij, rfl, rfl⟩

/-- Idempotence of `biaxialAvgProj` and of `biaxialModeProj k` (`1 ≤ k ≤ L`). -/
theorem biaxialProj_comp_self {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {L k : ℕ} (hk1 : 1 ≤ k) (hkL : k ≤
    L) : (biaxialAvgProj hA hB L).comp (biaxialAvgProj hA hB L) = biaxialAvgProj hA hB L ∧
    (biaxialModeProj hA hB L k).comp (biaxialModeProj hA hB L k) = biaxialModeProj hA hB L k := by
  have hN0 : ((2 * L + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  refine ⟨by
    rw [avg_eq_half, LinearMap.smul_comp, LinearMap.comp_smul, mProj_comp]
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, smul_smul]
    exact congrArg (· • _) (by field_simp [hN0]), ?_⟩
  rw [mProj_comp, Finset.sum_congr rfl fun (s : ℕ) _ ↦ show Real.cos ((k : ℝ) * (s : ℝ) * ζL L) *
    Real.cos ((k : ℝ) * (s : ℝ) * ζL L) = (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (((2 * k : ℕ) : ℝ) *
    (s : ℝ) * ζL L) by
      rw [Nat.cast_mul, Nat.cast_ofNat,
        show (2 : ℝ) * (k : ℝ) * (s : ℝ) * ζL L = 2 * ((k : ℝ) * (s : ℝ) * ζL L) by ring,
        Real.cos_two_mul]
      linarith [Real.cos_sq_add_sin_sq ((k : ℝ) * (s : ℝ) * ζL L)], Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rw [ζL, sum_cos_zero (by omega : 1 ≤ 2 * k) (by omega : 2 * k < 2 * L + 1), mul_zero, add_zero,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    show 2 / ((2 * L + 1 : ℕ) : ℝ) * (((2 * L + 1 : ℕ) : ℝ) * (1 / 2)) = 1 by field_simp [hN0],
    one_smul]

private theorem bilin_rotL_adj {A B : ℝ} {hA : 0 < A} {hB : 0 < B} {q : BilinForm ℝ (ContMDiffMap (𝓡
    2) 𝓘(ℝ, ℝ) (Ellipsoid hA hA hB) ℝ ∞)} (hq_rot : ∀ θ : ℝ, ∀ f g, q (rotL θ f) (rotL θ g) = q f g)
    (θ : ℝ) (f g) : q (rotL θ f) g = q f (rotL (-θ) g) := by
  conv_lhs => rw [← rotL_inv_apply θ g]
  exact hq_rot θ f (rotL (-θ) g)

private theorem bilin_mProj {A B : ℝ} {hA : 0 < A} {hB : 0 < B} (L k : ℕ) {q : BilinForm ℝ
    (ContMDiffMap (𝓡 2) 𝓘(ℝ, ℝ) (Ellipsoid hA hA hB) ℝ ∞)} (hq_rot : ∀ θ : ℝ, ∀ f g, q (rotL θ f)
    (rotL θ g) = q f g) (f g) : q (biaxialModeProj hA hB L k f) g = q f (biaxialModeProj hA hB L k
    g) := by
  rw [mProj_sum]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, smul_eq_mul]
  let h (z : ℤ) : ℝ := Real.cos ((k : ℝ) * (z : ℝ) * ζL L) * q f (stepZ (hA := hA) (hB := hB) L z g)
  refine congrArg ((2 / ((2 * L + 1 : ℕ) : ℝ)) * ·) ((Finset.sum_congr rfl fun r _ ↦ ?_).trans
    (per_neg (N := 2 * L + 1) (g := h) fun z ↦ by
      dsimp only [h]
      rw [stepZ_periodic, ← sub_zero (z + _), cos_per L k 0 z, sub_zero]))
  dsimp only [h, stepZ]
  rw [bilin_rotL_adj hq_rot, Int.cast_neg, Int.cast_natCast,
    show -((r : ℝ) * ζL L) = -(r : ℝ) * ζL L by ring,
    show (k : ℝ) * -(r : ℝ) * ζL L = -((k : ℝ) * (r : ℝ) * ζL L) by ring, Real.cos_neg]

/-- Symmetry of `biaxialModeProj` wrt `closedMassBilinForm` and `closedDirichletBilinForm`. -/
theorem closedForms_symm_biaxialModeProj {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (L k : ℕ) (f g :
    ContMDiffMap (𝓡 2) 𝓘(ℝ, ℝ) (Ellipsoid hA hA hB) ℝ ∞) : closedMassBilinForm (𝓡 2) (Ellipsoid hA
    hA hB) (biaxialModeProj hA hB L k f) g = closedMassBilinForm (𝓡 2) (Ellipsoid hA hA hB) f
    (biaxialModeProj hA hB L k g) ∧ closedDirichletBilinForm (𝓡 2) (Ellipsoid hA hA hB)
    (biaxialModeProj hA hB L k f) g = closedDirichletBilinForm (𝓡 2) (Ellipsoid hA hA hB) f
    (biaxialModeProj hA hB L k g) := ⟨bilin_mProj L k (fun θ u v ↦ (closedForms_biaxialRotIso hA hB
    θ u v).1) f g, bilin_mProj L k (fun θ u v ↦ (closedForms_biaxialRotIso hA hB θ u v).2) f g⟩

/-- Cosine-eigenvalue, `S_k² f = -f`, and reflection anticommutation for `biaxialSkewMap`. -/
theorem biaxialSkewMap_identities {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {L k : ℕ} (hk1 : 1 ≤ k) (hkL :
    k ≤ L) {f : ContMDiffMap (𝓡 2) 𝓘(ℝ, ℝ) (Ellipsoid hA hA hB) ℝ ∞} (hf : f ∈ LinearMap.range
    (biaxialModeProj hA hB L k)) (u : ContMDiffMap (𝓡 2) 𝓘(ℝ, ℝ) (Ellipsoid hA hA hB) ℝ ∞) :
    smoothMapIsometryEquiv (biaxialRotIso hA hB (2 * Real.pi / ((2 * L + 1 : ℕ) : ℝ))) f +
    smoothMapIsometryEquiv (biaxialRotIso hA hB (-(2 * Real.pi / ((2 * L + 1 : ℕ) : ℝ)))) f = (2 *
    Real.cos ((k : ℝ) * (2 * Real.pi / ((2 * L + 1 : ℕ) : ℝ)))) • f ∧ biaxialSkewMap hA hB L k
    (biaxialSkewMap hA hB L k f) = -f ∧ smoothMapIsometryEquiv (biaxialReflIso hA hB)
    (biaxialSkewMap hA hB L k u) = -biaxialSkewMap hA hB L k (smoothMapIsometryEquiv (biaxialReflIso
    hA hB) u) := by
  have hadd : ∀ {w : ContMDiffMap (𝓡 2) 𝓘(ℝ, ℝ) (Ellipsoid hA hA hB) ℝ ∞}, w ∈ LinearMap.range
    (biaxialModeProj hA hB L k) → (rotL (hA := hA) (hB := hB) (ζL L) + rotL (hA := hA) (hB := hB)
    (-ζL L)) w = (2 * Real.cos ((k : ℝ) * ζL L)) • w := by
    rintro _ ⟨g, rfl⟩
    have h1 := DFunLike.congr_fun (stepZ_mProj (hA := hA) (hB := hB) L k 1) g
    have hm1 := DFunLike.congr_fun (stepZ_mProj (hA := hA) (hB := hB) L k (-1)) g
    simp only [stepZ, Int.cast_one, Int.cast_neg, one_mul, neg_mul, LinearMap.comp_apply,
      LinearMap.add_apply, LinearMap.smul_apply, mul_one, mul_neg, Real.cos_neg,
      Real.sin_neg] at h1 hm1 ⊢
    rw [h1, hm1, add_add_add_comm, ← add_smul, ← add_smul, add_neg_cancel, zero_smul, add_zero,
      ← two_mul]
  let T₁ := rotL (hA := hA) (hB := hB) (ζL L)
  let T_inv := rotL (hA := hA) (hB := hB) (-ζL L)
  refine ⟨hadd hf, ?_, ?_⟩
  · have ⟨h1_inv, hinv_1⟩ : T₁ (T_inv f) = f ∧ T_inv (T₁ f) = f := ⟨rotL_inv_apply (ζL L) f, by
      simpa [T₁, T_inv] using rotL_inv_apply (-ζL L) f⟩
    have hsq_sum : (T₁ + T_inv) ((T₁ + T_inv) f) = (2 * Real.cos ((k : ℝ) * ζL L)) ^ 2 • f := by
      rw [hadd ((hadd hf) ▸ Submodule.smul_mem _ _ hf), hadd hf, smul_smul, sq]
    have halg : (T₁ - T_inv) ((T₁ - T_inv) f) = (T₁ + T_inv) ((T₁ + T_inv) f) - (4 : ℝ) • f := by
      simp only [LinearMap.sub_apply, LinearMap.add_apply, map_sub, map_add, h1_inv, hinv_1]
      module
    have hsin_ne : Real.sin ((k : ℝ) * ζL L) ≠ 0 := by
      have hs := sin_half_ne_zero (N := 2 * L + 1) (m := 2 * k) (by omega) (by omega)
      rwa [Nat.cast_mul, Nat.cast_ofNat, show (2 : ℝ) * (k : ℝ) * (2 * Real.pi / ((2 * L + 1 : ℕ) :
        ℝ)) / 2 = (k : ℝ) * ζL L by
          dsimp only [ζL]
          ring] at hs
    change ((2 * Real.sin ((k : ℝ) * ζL L))⁻¹ • (T₁ - T_inv)) (((2 * Real.sin ((k : ℝ) * ζL L))⁻¹ •
      (T₁ - T_inv)) f) = -f
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, halg, hsq_sum, smul_sub, smul_smul,
      smul_smul, ← sub_smul, smul_smul, show (2 * Real.sin ((k : ℝ) * ζL L))⁻¹ * ((2 * Real.sin ((k
      : ℝ) * ζL L))⁻¹ * (2 * Real.cos ((k : ℝ) * ζL L)) ^ 2 - (2 * Real.sin ((k : ℝ) * ζL L))⁻¹ * 4)
      = -1 by
      field_simp [hsin_ne]
      linear_combination 4 * Real.cos_sq_add_sin_sq ((k : ℝ) * ζL L), neg_one_smul]
  · have ⟨hc1, hc2⟩ := (⟨DFunLike.congr_fun (reflL_comp_rot (ζL L)) u,
        DFunLike.congr_fun (reflL_comp_rot (-ζL L)) u⟩ : _ ∧ _)
    rw [neg_neg] at hc2
    change reflL (((2 * Real.sin ((k : ℝ) * ζL L))⁻¹ • (T₁ - T_inv)) u) =
      -((2 * Real.sin ((k : ℝ) * ζL L))⁻¹ • (T₁ - T_inv)) (reflL u)
    rw [LinearMap.smul_apply, map_smul, LinearMap.sub_apply, map_sub, LinearMap.smul_apply,
      LinearMap.sub_apply]
    change (2 * Real.sin ((k : ℝ) * ζL L))⁻¹ •
      (reflL.comp (rotL (ζL L)) u - reflL.comp (rotL (-ζL L)) u) = _
    rw [hc1, hc2, LinearMap.comp_apply, LinearMap.comp_apply]
    module

private theorem reflL_mProj {A B : ℝ} {hA : 0 < A} {hB : 0 < B} (L k : ℕ) : (reflL (hA := hA) (hB :=
    hB)).comp (biaxialModeProj hA hB L k) = (biaxialModeProj hA hB L k).comp reflL := by
  rw [mProj_sum, LinearMap.comp_smul, LinearMap.smul_comp, comp_sum, sum_comp]
  let h (z : ℤ) := Real.cos ((k : ℝ) * (z : ℝ) * ζL L) • (stepZ (hA := hA) (hB := hB) L z).comp
    (reflL (hA := hA) (hB := hB))
  refine congrArg ((2 / ((2 * L + 1 : ℕ) : ℝ)) • ·) ((Finset.sum_congr rfl fun r _ ↦ ?_).trans
    ((per_neg (N := 2 * L + 1) (g := h) fun z ↦ by
      dsimp only [h]
      rw [stepZ_periodic, ← sub_zero (z + _), cos_per L k 0 z, sub_zero]).trans
      (Finset.sum_congr rfl fun r _ ↦ (LinearMap.smul_comp (Real.cos ((k : ℝ) * (r : ℝ) * ζL L))
        (stepZ (hA := hA) (hB := hB) L (r : ℤ)) reflL).symm)))
  rw [LinearMap.comp_smul]
  dsimp only [h, stepZ]
  rw [reflL_comp_rot, Int.cast_neg, Int.cast_natCast,
    show -((r : ℝ) * ζL L) = -(r : ℝ) * ζL L by ring,
    show (k : ℝ) * -(r : ℝ) * ζL L = -((k : ℝ) * (r : ℝ) * ζL L) by ring, Real.cos_neg]

private theorem bilin_skew_mem_range {A B : ℝ} {hA : 0 < A} {hB : 0 < B} {L k : ℕ} (hk1 : 1 ≤ k)
    (hkL : k ≤ L) {q : BilinForm ℝ (ContMDiffMap (𝓡 2) 𝓘(ℝ, ℝ) (Ellipsoid hA hA hB) ℝ ∞)} (hq_rot :
    ∀ θ : ℝ, ∀ u v, q (rotL θ u) (rotL θ v) = q u v) {f g} (hg : g ∈ LinearMap.range
    (biaxialModeProj hA hB L k)) : q (biaxialSkewMap hA hB L k f) (biaxialSkewMap hA hB L k g) = q f
    g := by
  let c := (2 * Real.sin ((k : ℝ) * ζL L))⁻¹
  have ⟨hp1, hm1⟩ := (⟨bilin_rotL_adj hq_rot (ζL L) f (biaxialSkewMap hA hB L k g), bilin_rotL_adj
    hq_rot (-ζL L) f (biaxialSkewMap hA hB L k g)⟩ : _ ∧ _)
  rw [neg_neg] at hm1
  have hskew : q (biaxialSkewMap hA hB L k f) (biaxialSkewMap hA hB L k g) = -q f (biaxialSkewMap hA
    hB L k (biaxialSkewMap hA hB L k g)) := by
    change q ((c • (rotL (hA := hA) (hB := hB) (ζL L) - rotL (hA := hA) (hB := hB) (-ζL L))) f) _ =
      -q f ((c • (rotL (hA := hA) (hB := hB) (ζL L) - rotL (hA := hA) (hB := hB) (-ζL L))) _)
    rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub, smul_eq_mul,
      smul_eq_mul, hp1, hm1]
    ring
  rw [hskew, (biaxialSkewMap_identities hA hB hk1 hkL hg 0).2.1, map_neg, neg_neg]

/-- `biaxialSkewMap` preserves `closedMassBilinForm` and `closedDirichletBilinForm` on `V_k`. -/
theorem closedForms_biaxialSkewMap_mem_range {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {L k : ℕ} (hk1 : 1
    ≤ k) (hkL : k ≤ L) {f g : ContMDiffMap (𝓡 2) 𝓘(ℝ, ℝ) (Ellipsoid hA hA hB) ℝ ∞} (hg : g ∈
    LinearMap.range (biaxialModeProj hA hB L k)) : closedMassBilinForm (𝓡 2) (Ellipsoid hA hA hB)
    (biaxialSkewMap hA hB L k f) (biaxialSkewMap hA hB L k g) = closedMassBilinForm (𝓡 2) (Ellipsoid
    hA hA hB) f g ∧ closedDirichletBilinForm (𝓡 2) (Ellipsoid hA hA hB) (biaxialSkewMap hA hB L k f)
    (biaxialSkewMap hA hB L k g) = closedDirichletBilinForm (𝓡 2) (Ellipsoid hA hA hB) f g :=
    ⟨bilin_skew_mem_range hk1 hkL (fun θ u v ↦ (closedForms_biaxialRotIso hA hB θ u v).1) hg,
    bilin_skew_mem_range hk1 hkL (fun θ u v ↦ (closedForms_biaxialRotIso hA hB θ u v).2) hg⟩

private theorem skew_mem_range {A B : ℝ} {hA : 0 < A} {hB : 0 < B} (L k : ℕ) {f} (hf : f ∈
    LinearMap.range (biaxialModeProj hA hB L k)) : biaxialSkewMap hA hB L k f ∈ LinearMap.range
    (biaxialModeProj hA hB L k) := by
  have hcomm_rot (θ : ℝ) : (rotL (hA := hA) (hB := hB) θ).comp (biaxialModeProj hA hB L k) =
    (biaxialModeProj hA hB L k).comp (rotL θ) := by
    rw [mProj_sum, LinearMap.comp_smul, LinearMap.smul_comp, comp_sum, sum_comp]
    refine congrArg (_ • ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
    rw [LinearMap.comp_smul, LinearMap.smul_comp, stepZ, rotL_comp, rotL_comp, add_comm]
  have hcomm : (biaxialSkewMap hA hB L k).comp (biaxialModeProj hA hB L k) = (biaxialModeProj hA hB
    L k).comp (biaxialSkewMap hA hB L k) := by
    change LinearMap.comp ((2 * Real.sin _)⁻¹ • (rotL _ - rotL _)) (biaxialModeProj hA hB L k) =
      LinearMap.comp (biaxialModeProj hA hB L k) ((2 * Real.sin _)⁻¹ • (rotL _ - rotL _))
    rw [LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.sub_comp, LinearMap.comp_sub, hcomm_rot
      _, hcomm_rot _]
  obtain ⟨g, rfl⟩ := LinearMap.mem_range.mp hf
  exact ⟨biaxialSkewMap hA hB L k g, (DFunLike.congr_fun hcomm g).symm⟩

/-- Linear equivalence `biaxialCosMode hA hB L k ≃ₗ[ℝ] biaxialSinMode hA hB L k` (`1 ≤ k ≤ L`). -/
def biaxialModeEquiv {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {L k : ℕ} (hk1 : 1 ≤ k) (hkL : k ≤ L) :
    biaxialCosMode hA hB L k ≃ₗ[ℝ] biaxialSinMode hA hB L k where
  toFun f := ⟨biaxialSkewMap hA hB L k f.val, skew_mem_range L k f.property.1,
    (biaxialSkewMap_identities hA hB hk1 hkL f.property.1 f.val).2.2.trans
      (congrArg (-biaxialSkewMap hA hB L k ·) f.property.2)⟩
  invFun g := ⟨-biaxialSkewMap hA hB L k g.val, Submodule.neg_mem _
      (skew_mem_range L k g.property.1), by
    change smoothMapIsometryEquiv (biaxialReflIso hA hB) (-biaxialSkewMap hA hB L k g.val) = _
    rw [map_neg, (biaxialSkewMap_identities hA hB hk1 hkL g.property.1 g.val).2.2, neg_neg]
    exact (congrArg (biaxialSkewMap hA hB L k) g.property.2).trans (map_neg _ _)⟩
  left_inv f := Subtype.ext <| (congrArg (-·) (biaxialSkewMap_identities hA hB hk1 hkL f.property.1
    0).2.1).trans (neg_neg f.val)
  right_inv g := Subtype.ext <| ((map_neg _ _).trans (congrArg (-·) (biaxialSkewMap_identities hA hB
    hk1 hkL g.property.1 0).2.1)).trans (neg_neg g.val)
  map_add' f₁ f₂ := Subtype.ext (map_add (biaxialSkewMap hA hB L k) f₁.val f₂.val)
  map_smul' c f := Subtype.ext (map_smul (biaxialSkewMap hA hB L k) c f.val)

private theorem negDefDims_subset_of_equiv {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {q : BilinForm
    ℝ Y} {U₁ U₂ : Submodule ℝ Y} (e : U₁ ≃ₗ[ℝ] U₂) (hq : ∀ x : U₁, q (e x).val (e x).val =
        q x.val x.val) :
    q.negDefDims U₁ ⊆ q.negDefDims U₂ := by
  rintro d ⟨W, hWU₁, hFin, hNeg, rfl⟩
  let f : W →ₗ[ℝ] Y := U₂.subtype.comp (e.toLinearMap.comp (Submodule.inclusion hWU₁))
  let eW : W ≃ₗ[ℝ] LinearMap.range f := LinearEquiv.ofInjective f (Subtype.coe_injective.comp
    (e.injective.comp (Submodule.inclusion_injective hWU₁)))
  refine ⟨LinearMap.range f, fun _ ⟨w, hw⟩ ↦ hw ▸
      (e ⟨w.val, hWU₁ w.property⟩).property, Module.Finite.equiv eW, fun
    _ ⟨w, hw⟩ hfw ↦ ?_, eW.symm.finrank_eq⟩
  subst hw
  change q (e ⟨w.val, hWU₁ w.property⟩).val (e ⟨w.val, hWU₁ w.property⟩).val < 0
  exact (hq _).trans_lt (hNeg w.val w.property fun h0 ↦ hfw (by
    rw [show w = 0 from Subtype.ext h0, map_zero]))

private theorem ortho_range_of_comp_zero {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {q : BilinForm ℝ
    Y} {P Q : Y →ₗ[ℝ] Y} (hP : ∀ u v, q (P u) v = q u (P v)) (hQ : ∀ u v, q (Q u) v = q u (Q v))
    (hPQ : P.comp Q = 0) (hQP : Q.comp P = 0) : q.IsSubmoduleOrtho (LinearMap.range P)
    (LinearMap.range Q) := ⟨by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    rw [hP, show P (Q v) = (P.comp Q) v from rfl, hPQ, LinearMap.zero_apply, map_zero],
   by
    rintro _ ⟨v, rfl⟩ _ ⟨u, rfl⟩
    rw [hQ, show Q (P u) = (Q.comp P) u from rfl, hQP, LinearMap.zero_apply, map_zero]⟩

/-- Even-jump decomposition: global `negInertiaIndex` equals axisymmetric plus `2 * m_even`. -/
theorem exists_negInertiaIndex_biaxial_even_jump {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (L : ℕ) {μ : ℝ}
    (hBdd : BddAbove (((closedDirichletBilinForm (𝓡 2) (Ellipsoid hA hA hB)) - μ •
    (closedMassBilinForm (𝓡 2) (Ellipsoid hA hA hB))).negDefDims ⊤)) : ∃ m_even : ℕ,
    ((closedDirichletBilinForm (𝓡 2) (Ellipsoid hA hA hB)) - μ • (closedMassBilinForm (𝓡 2)
    (Ellipsoid hA hA hB))).negInertiaIndex ⊤ = ((closedDirichletBilinForm (𝓡 2) (Ellipsoid hA hA
    hB)) - μ • (closedMassBilinForm (𝓡 2) (Ellipsoid hA hA hB))).negInertiaIndex
    (biaxialAxisymSubmodule hA hB L) + 2 * m_even := by
  let q := closedDirichletBilinForm (𝓡 2) (Ellipsoid hA hA hB) - μ • closedMassBilinForm (𝓡 2)
    (Ellipsoid hA hA hB)
  have hBdd_sub (V) : BddAbove (q.negDefDims V) := BddAbove.mono (q.negDefDims_mono le_top) hBdd
  have hq_rot (θ : ℝ) (u v) : q (rotL θ u) (rotL θ v) = q u v := by
    simp only [q, rotL, LinearEquiv.coe_toLinearMap, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, (closedForms_biaxialRotIso hA hB θ u v).1,
      (closedForms_biaxialRotIso hA hB θ u v).2]
  have hq_mode (k) := bilin_mProj (hA := hA) (hB := hB) L k hq_rot
  have hq_avg (u v) : q (biaxialAvgProj hA hB L u) v = q u (biaxialAvgProj hA hB L v) := by
    simp only [avg_eq_half, LinearMap.smul_apply, map_smul, smul_eq_mul, hq_mode 0 u v]
  let I := Finset.Icc 1 L
  let V_mode (k : ℕ) := LinearMap.range (biaxialModeProj hA hB L k)
  obtain ⟨hrange_avg, hsum_id⟩ := biaxialAvgProj_range_and_sum hA hB L
  have hOrtho_modes (a : ℕ) (ha : a ∈ I) (b : ℕ) (hb : b ∈ I) (hab : a ≠ b) : q.IsSubmoduleOrtho
    (V_mode a) (V_mode b) := ortho_range_of_comp_zero (hq_mode a) (hq_mode b) (modeProj_comp_ne
    (Finset.mem_Icc.mp ha).2 (Finset.mem_Icc.mp hb).2 hab) (modeProj_comp_ne (Finset.mem_Icc.mp
    hb).2 (Finset.mem_Icc.mp ha).2 hab.symm)
  have hOrtho_avg_sup : q.IsSubmoduleOrtho (biaxialAxisymSubmodule hA hB L) (I.sup V_mode) := by
    rw [← hrange_avg]
    refine ortho_finset_sup I fun k hk ↦ ?_
    obtain ⟨hk1, hkL⟩ := Finset.mem_Icc.mp hk
    obtain ⟨_, hc1, hc2⟩ := biaxialProj_ortho hA hB (Nat.zero_le L) hkL (by omega : 0 ≠ k) hk1 hkL
    exact ortho_range_of_comp_zero hq_avg (hq_mode k) hc1 hc2
  have hTop_eq : (⊤ : Submodule ℝ (ContMDiffMap (𝓡 2) 𝓘(ℝ, ℝ) (Ellipsoid hA hA hB) ℝ ∞)) =
    biaxialAxisymSubmodule hA hB L ⊔ I.sup V_mode := by
    refine le_antisymm (fun f _ ↦ ?_) le_top
    have hpu := DFunLike.congr_fun hsum_id f
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.id_apply] at hpu
    rw [← hpu]
    exact Submodule.add_mem_sup (hrange_avg ▸ ⟨f, rfl⟩) (Submodule.sum_mem _ fun k hk ↦
      Finset.le_sup (f := V_mode) hk ⟨f, rfl⟩)
  have hEach_double (k : ℕ) (hk : k ∈ I) : q.negInertiaIndex (V_mode k) = 2 * q.negInertiaIndex
    (biaxialCosMode hA hB L k) := by
    obtain ⟨hk1, hkL⟩ := Finset.mem_Icc.mp hk
    have hR_pres : ∀ f ∈ V_mode k, reflL f ∈ V_mode k := fun _ ⟨g, hg⟩ ↦ hg ▸ ⟨reflL g,
      (DFunLike.congr_fun (reflL_mProj L k) g).symm⟩
    have hq_R (u v) : q (reflL u) (reflL v) = q u v := by
      simp only [q, reflL, LinearEquiv.coe_toLinearMap, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul, (closedForms_biaxialReflIso hA hB u v).1,
        (closedForms_biaxialReflIso hA hB u v).2]
    let eMode := biaxialModeEquiv hA hB hk1 hkL
    have he_q (x : biaxialCosMode hA hB L k) : q (eMode x).val (eMode x).val = q x.val x.val :=
      bilin_skew_mem_range hk1 hkL hq_rot x.property.1
    have hEq_eo : q.negInertiaIndex (biaxialCosMode hA hB L k) = q.negInertiaIndex (biaxialSinMode
      hA hB L k) := by
      rw [BilinForm.negInertiaIndex_def, BilinForm.negInertiaIndex_def, Set.Subset.antisymm
        (negDefDims_subset_of_equiv eMode he_q) (negDefDims_subset_of_equiv eMode.symm fun y ↦ by
        simpa using (he_q (eMode.symm y)).symm)]
    rw [(negInertiaIndex_sup_of_ortho (BilinForm.evenSubmodule_sup_oddSubmodule_eq (fun f ↦
      (smoothMapIsometryEquiv_biaxialReflIso_laws hA hB 0 f).1) hR_pres).symm
      (BilinForm.isSubmoduleOrtho_evenSubmodule_oddSubmodule hq_R (V_mode k)) (hBdd_sub _) (hBdd_sub
      _)).2]
    change q.negInertiaIndex (biaxialCosMode hA hB L k) + q.negInertiaIndex (biaxialSinMode hA hB L
      k) = _
    rw [← hEq_eo, two_mul]
  refine ⟨∑ k ∈ I, q.negInertiaIndex (biaxialCosMode hA hB L k), ?_⟩
  rw [(negInertiaIndex_sup_of_ortho hTop_eq hOrtho_avg_sup (hBdd_sub _) (hBdd_sub _)).2,
    (idx_finsetSup I hOrtho_modes (fun k _ ↦ hBdd_sub (V_mode k))).2, Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl hEach_double)

private theorem poly_coeff_zero_of_vanish_Ioo {n : ℕ} {c : Fin n → ℝ} (hvan : ∀ s : ℝ, 0 < s → s < 1
    → ∑ j : Fin n, c j * s ^ j.val = 0) (j : Fin n) : c j = 0 := by
  let p : Polynomial ℝ := ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ i.val
  have hev (s : ℝ) (S : Finset (Fin n)) : (∑ i ∈ S, Polynomial.C
      (c i) * Polynomial.X ^ i.val).eval s
    = ∑ i ∈ S, c i * s ^ i.val :=
    Finset.induction_on S (by simp) fun i S hi ih ↦ by simp [Finset.sum_insert hi, ih]
  have hp0 : p = 0 := p.eq_zero_of_infinite_isRoot <| Set.Infinite.mono (fun s hs ↦ (hev s
    Finset.univ).trans (hvan s (Set.mem_Ioo.mp hs).1 (Set.mem_Ioo.mp hs).2)) (Set.Ioo_infinite
    (zero_lt_one : (0 : ℝ) < 1))
  simpa [p, Fin.val_inj] using congrArg (fun q : Polynomial ℝ ↦ q.coeff j.val) hp0

/-- Every smooth ellipsoid `Ellipsoid hA hB hC` has a nonempty `k`-th smooth Courant–Fischer set. -/
theorem nonempty_courantFischerSet_ellipsoid {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (k :
    ℕ) : ((closedDirichletBilinForm (𝓡 2) (Ellipsoid hA hB hC)).courantFischerSet
    (closedMassBilinForm (𝓡 2) (Ellipsoid hA hB hC)) ⊤ k).Nonempty := by
  let zSmooth : ContMDiffMap (𝓡 2) 𝓘(ℝ, ℝ) (Ellipsoid hA hB hC) ℝ ∞ := ⟨fun p ↦ (p.ofWithMetric :
    EllipsoidAmbient) 2, ((EuclideanSpace.proj (2 : Fin 3) : EllipsoidAmbient →L[ℝ]
    ℝ).contDiff.comp_contMDiff (contMDiff_coe_sphere.comp WithMetric.contMDiff_ofWithMetric)).congr
    fun _ ↦ rfl⟩
  let g (j : Fin (k + 1)) : ContMDiffMap (𝓡 2) 𝓘(ℝ, ℝ) (Ellipsoid hA hB hC) ℝ ∞ := ⟨fun p ↦ (zSmooth
    p) ^ j.val, zSmooth.contMDiff.pow j.val⟩
  have hli : LinearIndependent ℝ g := Fintype.linearIndependent_iff.mpr fun c hc ↦
    poly_coeff_zero_of_vanish_Ioo fun s hs0 hs1 ↦ by
      let u_s : UnitSphereTwo := ⟨WithLp.toLp 2 fun
        | 0 => Real.sqrt (1 - s ^ 2) | 1 => 0 | 2 => s, by
        rw [Metric.mem_sphere, dist_zero_right, ← Real.sqrt_sq (norm_nonneg _),
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        change Real.sqrt ((Real.sqrt (1 - s ^ 2)) ^ 2 + (0 : ℝ) ^ 2 + s ^ 2) = 1
        rw [Real.sq_sqrt (by nlinarith), show 1 - s ^ 2 + 0 ^ 2 + s ^ 2 = (1 : ℝ) by ring,
          Real.sqrt_one]⟩
      let p_s := WithMetric.toWithMetric (ellipsoidMetric hA hB hC) u_s
      have hp_z : zSmooth p_s = s := congrArg (fun u : UnitSphereTwo ↦ (u : EllipsoidAmbient) 2)
        (WithMetric.ofWithMetric_toWithMetric (ellipsoidMetric hA hB hC) u_s)
      have heval (S : Finset (Fin (k + 1))) : (∑ j ∈ S, c j • g j) p_s = ∑ j ∈ S, c j * s ^ j.val :=
        Finset.induction_on S rfl fun j S hj ih ↦ by
          rw [Finset.sum_insert hj, Finset.sum_insert hj]
          exact congrArg₂ (· + ·) (congrArg (c j * ·) (congrArg (· ^ j.val) hp_z)) ih
      exact (heval Finset.univ).symm.trans (DFunLike.congr_fun hc p_s)
  exact ⟨_, Submodule.span ℝ (Set.range g), ⟨le_top, Module.Finite.span_of_finite ℝ
    (Set.finite_range g), by rw [finrank_span_eq_card hli, Fintype.card_fin]⟩, rfl⟩

/-- Biaxial multiplicity-two pair equality across intervals of constant axisymmetric inertia. -/
theorem laplaceEigenvalue_biaxial_pair_eq {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (L i : ℕ) {α_lo α_hi :
    ℝ} (hBdd : BddAbove (((closedDirichletBilinForm (𝓡 2) (Ellipsoid hA hA hB)) - α_hi •
    (closedMassBilinForm (𝓡 2) (Ellipsoid hA hA hB))).negDefDims ⊤)) (h_prev : 0 < i →
    laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) (i - 1) ≤ α_lo) (h_lo : α_lo < laplaceEigenvalue (𝓡
    2) (Ellipsoid hA hA hB) i) (h_hi : laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) (i + 1) < α_hi)
    (h_axisym : ((closedDirichletBilinForm (𝓡 2) (Ellipsoid hA hA hB)) - α_lo • (closedMassBilinForm
    (𝓡 2) (Ellipsoid hA hA hB))).negInertiaIndex (biaxialAxisymSubmodule hA hB L) =
    ((closedDirichletBilinForm (𝓡 2) (Ellipsoid hA hA hB)) - α_hi • (closedMassBilinForm (𝓡 2)
    (Ellipsoid hA hA hB))).negInertiaIndex (biaxialAxisymSubmodule hA hB L)) : laplaceEigenvalue (𝓡
    2) (Ellipsoid hA hA hB) i = laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) (i + 1) := by
  let D := closedDirichletBilinForm (𝓡 2) (Ellipsoid hA hA hB)
  let M := closedMassBilinForm (𝓡 2) (Ellipsoid hA hA hB)
  obtain ⟨hM_pos, hD_nn, hM_nn, hne⟩ := (⟨isPosDefOn_closedMassBilinForm,
    closedDirichletBilinForm_isNonnegOn, closedMassBilinForm_isNonnegOn,
    nonempty_courantFischerSet_ellipsoid hA hA hB⟩ : M.IsPosDefOn ⊤ ∧ D.IsNonnegOn ⊤ ∧ M.IsNonnegOn
    ⊤ ∧ _)
  have hlam_eq (k) : laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) k = D.courantFischer M ⊤ k :=
    laplaceEigenvalue_eq_smooth (hne k)
  have hcf (k) {μ} (hBμ : BddAbove ((D - μ • M).negDefDims ⊤)) : laplaceEigenvalue (𝓡 2) (Ellipsoid
    hA hA hB) k < μ ↔ k + 1 ≤ (D - μ • M).negInertiaIndex ⊤ := hlam_eq k ▸
    courantFischer_lt_iff_negInertiaIndex hM_pos hD_nn (hne k) hBμ
  by_contra hne_pair
  set li := laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) i
  set li1 := laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) (i + 1)
  have hlt_pair : li < li1 := lt_of_le_of_ne (by
    rw [show li = _ from hlam_eq i, show li1 = _ from hlam_eq (i + 1)]
    exact D.courantFischer_le_succ (hne (i + 1)) (BilinForm.bddBelow_courantFischerSet_of_nonneg
      hD_nn hM_pos i) fun W' _ hFin' _ ↦ @BilinForm.bddAbove_subspaceRayleighSet_of_finite _ _ _ D M
      W' hFin' (hM_pos.mono le_top)) hne_pair
  let μ₁ : ℝ := (α_lo + li) / 2
  let μ₂ : ℝ := (li + li1) / 2
  obtain ⟨h2μ₁, h2μ₂⟩ : 2 * μ₁ = α_lo + li ∧ 2 * μ₂ = li + li1 := ⟨mul_div_cancel₀ _ two_ne_zero,
    mul_div_cancel₀ _ two_ne_zero⟩
  have ⟨hα_μ₁, hμ₁_li, hli_μ₂, hμ₂_li1⟩ : α_lo < μ₁ ∧ μ₁ < li ∧ li < μ₂ ∧ μ₂ < li1 := ⟨by linarith,
    by linarith, by linarith, by linarith⟩
  have ⟨hμ₁_μ₂, hμ₂_hi⟩ := (⟨lt_trans hμ₁_li hli_μ₂, lt_trans hμ₂_li1 h_hi⟩ : _ ∧ _)
  have hBdd₂ := BddAbove.mono (negDefDims_shift_mono hM_nn hμ₂_hi.le) hBdd
  have hBdd₁ := BddAbove.mono (negDefDims_shift_mono hM_nn hμ₁_μ₂.le) hBdd₂
  have hIdx₁_ge : i ≤ (D - μ₁ • M).negInertiaIndex ⊤ := by
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact Nat.zero_le _
    · exact Nat.sub_add_cancel hipos ▸ (hcf (i - 1) hBdd₁).mp ((h_prev hipos).trans_lt hα_μ₁)
  let V₀ := biaxialAxisymSubmodule hA hB L
  have hV₀_mono {a b : ℝ} (hab : a ≤ b) (hb_hi : b ≤ α_hi) : (D - a • M).negInertiaIndex V₀ ≤ (D - b
    • M).negInertiaIndex V₀ := csSup_le_csSup (BddAbove.mono (negDefDims_shift_mono (hM_nn.mono
    le_top) hb_hi) (BddAbove.mono ((D - α_hi • M).negDefDims_mono le_top) hBdd)) ((D - a •
    M).negDefDims_nonempty V₀) (negDefDims_shift_mono (hM_nn.mono le_top) hab)
  have hIdx₁_le : ¬(i + 1 ≤ (D - μ₁ • M).negInertiaIndex ⊤) := fun hgt ↦
    asymm hμ₁_li ((hcf i hBdd₁).mpr hgt)
  have hIdx₂_le : ¬(i + 1 + 1 ≤ (D - μ₂ • M).negInertiaIndex ⊤) := fun hgt ↦
    asymm hμ₂_li1 ((hcf (i + 1) hBdd₂).mpr hgt)
  have ⟨hIdx₂_ge, hm_lo_1, hm_1_2, hm_2_hi⟩ := (⟨(hcf i hBdd₂).mp hli_μ₂,
    hV₀_mono hα_μ₁.le (hμ₁_μ₂.trans hμ₂_hi).le, hV₀_mono hμ₁_μ₂.le hμ₂_hi.le,
    hV₀_mono hμ₂_hi.le le_rfl⟩ : _ ∧ _ ∧ _ ∧ _)
  change (D - α_lo • M).negInertiaIndex V₀ = (D - α_hi • M).negInertiaIndex V₀ at h_axisym
  obtain ⟨m₁, hm₁⟩ := exists_negInertiaIndex_biaxial_even_jump hA hB L hBdd₁
  obtain ⟨m₂, hm₂⟩ := exists_negInertiaIndex_biaxial_even_jump hA hB L hBdd₂
  change (D - μ₁ • M).negInertiaIndex ⊤ = (D - μ₁ • M).negInertiaIndex V₀ + 2 * m₁ at hm₁
  change (D - μ₂ • M).negInertiaIndex ⊤ = (D - μ₂ • M).negInertiaIndex V₀ + 2 * m₂ at hm₂
  omega

/-- Sphere-coordinate formula for `biaxialRotIso` and membership in `biaxialAxisymSubmodule`. -/
theorem biaxialRotIso_ofWithMetric_and_mem {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (θ : ℝ)
    (p : Ellipsoid hA hA hB) (L : ℕ)
    (f : ContMDiffMap (𝓡 2) 𝓘(ℝ, ℝ) (Ellipsoid hA hA hB) ℝ ∞) :
    ((biaxialRotIso hA hB θ p).ofWithMetric : EllipsoidAmbient) = xyRotIso θ p.ofWithMetric.val ∧
      (f ∈ biaxialAxisymSubmodule hA hB L ↔
        smoothMapIsometryEquiv (biaxialRotIso hA hB (2 * Real.pi / ((2 * L + 1 : ℕ) : ℝ))) f =
          f) :=
  ⟨by
    have hcoe_us :
        ⇑((xyRotIso θ).unitSphereDiffeomorph (n := 2) (k := 2) ∞) = (xyRotIso θ).unitSphereEquiv :=
      by rw [← Diffeomorph.coe_toEquiv, LinearIsometryEquiv.unitSphereDiffeomorph_toEquiv]
    change (((WithMetric.diffeomorph (ellipsoidMetric hA hA hB) ∞).symm
      ((xyRotIso θ).unitSphereDiffeomorph (n := 2) (k := 2) ∞
        ((WithMetric.diffeomorph (ellipsoidMetric hA hA hB) ∞) p))).ofWithMetric :
      EllipsoidAmbient) = _
    rw [WithMetric.coe_diffeomorph_symm ∞, WithMetric.coe_diffeomorph ∞, hcoe_us,
      WithMetric.ofWithMetric_toWithMetric, LinearIsometryEquiv.coe_unitSphereEquiv_apply],
   Iff.rfl⟩

/-- Vanishing of discrete `(2 L + 1)`-point cosine and sine sums for `1 ≤ k ≤ L`. -/
theorem sum_cos_sin_biaxial_eq_zero (L : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hkL : k ≤ L) :
    ∑ r ∈ Finset.range (2 * L + 1),
        Real.cos ((k : ℝ) * (r : ℝ) * (2 * Real.pi / ((2 * L + 1 : ℕ) : ℝ))) = 0 ∧
      ∑ r ∈ Finset.range (2 * L + 1),
        Real.sin ((k : ℝ) * (r : ℝ) * (2 * Real.pi / ((2 * L + 1 : ℕ) : ℝ))) = 0 :=
  ⟨sum_cos_zero hk1 (by omega), by simpa using sum_sin_zero (2 * L + 1) (k : ℤ)⟩

/-- Unit-radian ambient horizontal rotation on `EllipsoidAmbient`. -/
def unitRotIso : EllipsoidAmbient ≃ₗᵢ[ℝ] EllipsoidAmbient := xyRotIso 1

/-- Unit-radian rotation on the round unit `2`-sphere `UnitSphereTwo`. -/
def unitSphereRot : TauCeti.RiemannianIsometry (𝓡 2) (𝓡 2) UnitSphereTwo UnitSphereTwo :=
    sphereRotIso 1

/-- Unit-radian axial rotation on the non-spherical oblate spheroid `E_{2, 2, 1}`. -/
def oblateRotIso : TauCeti.RiemannianIsometry (𝓡 2) (𝓡 2) (Ellipsoid two_pos two_pos one_pos)
    (Ellipsoid two_pos two_pos one_pos) := biaxialRotIso two_pos one_pos 1

/-- Meridional reflection on the non-spherical oblate spheroid `E_{2, 2, 1}`. -/
def oblateReflIso : TauCeti.RiemannianIsometry (𝓡 2) (𝓡 2) (Ellipsoid two_pos two_pos one_pos)
    (Ellipsoid two_pos two_pos one_pos) := biaxialReflIso two_pos one_pos

/-- Order-`3` discrete axisymmetric submodule (`L = 1`) on `E_{2, 2, 1}`. -/
def oblateAxisymSubmodule : Submodule ℝ (ContMDiffMap (𝓡 2) 𝓘(ℝ, ℝ) (Ellipsoid two_pos two_pos
    one_pos) ℝ ∞) := biaxialAxisymSubmodule two_pos one_pos 1

/-- Order-`3` discrete rotational averaging projection (`L = 1`) on `E_{2, 2, 1}`. -/
def oblateAvgProj : Module.End ℝ (ContMDiffMap (𝓡 2) 𝓘(ℝ, ℝ) (Ellipsoid two_pos two_pos one_pos) ℝ
    ∞) := biaxialAvgProj two_pos one_pos 1

/-- First discrete Fourier mode projection (`L = 1`, `k = 1`) on `E_{2, 2, 1}`. -/
def oblateModeProj : Module.End ℝ (ContMDiffMap (𝓡 2) 𝓘(ℝ, ℝ) (Ellipsoid two_pos two_pos one_pos) ℝ
    ∞) := biaxialModeProj two_pos one_pos 1 1

/-- Normalized skew-rotation operator (`L = 1`, `k = 1`) on `E_{2, 2, 1}`. -/
def oblateSkewMap : Module.End ℝ (ContMDiffMap (𝓡 2) 𝓘(ℝ, ℝ) (Ellipsoid two_pos two_pos one_pos) ℝ
    ∞) := biaxialSkewMap two_pos one_pos 1 1

/-- Even (`cos`) dihedral mode submodule (`L = 1`, `k = 1`) on `E_{2, 2, 1}`. -/
def oblateCosMode : Submodule ℝ (ContMDiffMap (𝓡 2) 𝓘(ℝ, ℝ) (Ellipsoid two_pos two_pos one_pos) ℝ ∞)
    := biaxialCosMode two_pos one_pos 1 1

/-- Odd (`sin`) dihedral mode submodule (`L = 1`, `k = 1`) on `E_{2, 2, 1}`. -/
def oblateSinMode : Submodule ℝ (ContMDiffMap (𝓡 2) 𝓘(ℝ, ℝ) (Ellipsoid two_pos two_pos one_pos) ℝ ∞)
    := biaxialSinMode two_pos one_pos 1 1

/-- Dihedral mode equivalence `oblateCosMode ≃ₗ[ℝ] oblateSinMode` on `E_{2, 2, 1}`. -/
def oblateModeEquiv : oblateCosMode ≃ₗ[ℝ] oblateSinMode := biaxialModeEquiv two_pos one_pos le_rfl
    le_rfl

/-- Concrete dihedral identities for the ground producers on `ℝ³`, `S²`, and `E_{2, 2, 1}`. -/
theorem oblate_dihedral_producer_identities (p : Ellipsoid two_pos two_pos one_pos) :
    (yReflIso.trans unitRotIso).trans yReflIso = unitRotIso.symm ∧ (sphereReflIso.trans
    unitSphereRot).trans sphereReflIso = sphereRotIso (-1) ∧ oblateReflIso (oblateRotIso
    (oblateReflIso p)) = biaxialRotIso two_pos one_pos (-1) p := ⟨(yReflIso_dihedral_laws 1
    0).2.1.trans (xyRotIso_symm 1).symm, (yReflIso_dihedral_laws 1 0).2.2,
    (biaxialReflIso_conj_apply 1 p).2⟩

/-- Concrete partition-of-unity, range, and Dirichlet-preservation identities on `E_{2, 2, 1}`. -/
theorem oblate_mode_producer_identities (f : oblateCosMode) : oblateAvgProj + oblateModeProj =
    LinearMap.id ∧ LinearMap.range oblateAvgProj = oblateAxisymSubmodule ∧ closedDirichletBilinForm
    (𝓡 2) (Ellipsoid two_pos two_pos one_pos) (oblateSkewMap f.val) (oblateModeEquiv f).val =
    closedDirichletBilinForm (𝓡 2) (Ellipsoid two_pos two_pos one_pos) f.val f.val :=
  ⟨by simpa [oblateAvgProj, oblateModeProj] using
      (biaxialAvgProj_range_and_sum two_pos one_pos 1).2,
    (biaxialAvgProj_range_and_sum two_pos one_pos 1).1,
    (closedForms_biaxialSkewMap_mem_range two_pos one_pos le_rfl le_rfl f.property.1).2⟩
end TauCeti.Manifold
end

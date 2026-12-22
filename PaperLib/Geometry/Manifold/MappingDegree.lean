/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Geometry.Manifold.Degree.Integral
public import TauCeti.Geometry.Manifold.DeRham.Integration.Pullback
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.DegreeZero
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.DisjointUnion
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Duality
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.MayerVietoris
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.StarConvex
public import TauCeti.Geometry.Manifold.Instances.OnePoint.FubiniStudy
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Sphere
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Orientation.TopForm
public import TauCeti.Geometry.Symplectic.Manifold.Sphere
import TauCeti.Geometry.Diffeomorphism.Sphere
import TauCeti.Geometry.Manifold.DeRham.Circle
import TauCeti.Geometry.Manifold.DeRham.Map
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Parametrization
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Analysis.InnerProductSpace.Orientation
import TauCeti.Analysis.InnerProductSpace.Euclidean.CrossProduct
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Global Brouwer integral degree formula and standard sphere integrals

This module develops two standard differential-topological tools on smooth oriented manifolds:

1. **Global integral formula and regular-value independence of the Brouwer degree**: For a smooth
   map `f : M → N` from a compact Hausdorff boundaryless oriented manifold to a connected Hausdorff
   boundaryless oriented manifold of the same dimension, any compactly supported smooth top form `φ`
   on `N` satisfies
   `∫_M f^* φ = deg_y(f) · ∫_N φ`
   for every regular value `y ∈ N`, and consequently `deg_y(f)` is independent of the choice of
   regular value `y`.

2. **Total volume integrals of standard spheres**:
   - The Fubini–Study area form on the Riemann sphere `OnePoint ℂ` integrates to `1`.
   - The volume form of the unit two-sphere in any oriented three-dimensional real inner product
     space (and `TauCeti.sphereAreaForm` on `S² ⊂ ℝ³`) integrates to `4π`.
   - The volume form of the unit circle in any oriented two-dimensional real inner product space
     integrates to `2π`.

## References

* J. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965.
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Springer GTM 82, 1982.
* Pierre Delplace, *Berry-Chern monopoles and spectral flows*, arXiv:2110.13024 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Metric Module Set
open scoped Manifold ContDiff EuclideanSpace RealInnerProductSpace InnerProductSpace

namespace TauCeti.Manifold.Orientation

section GlobalDegree

variable {E H M H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] [T2Space M]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [BoundarylessManifold J N] [T2Space N] [ConnectedSpace N] [SigmaCompactSpace N]
  {k : ℕ}

/-- **Global Brouwer integral degree formula.** For a smooth map `f : M → N` from a compact
Hausdorff boundaryless manifold to a connected Hausdorff boundaryless manifold of the same model
space, every compactly supported smooth top form `φ` on `N` satisfies
`∫_M f^* φ = deg_y(f) · ∫_N φ` at every regular value `y : N`. -/
theorem integralTopForm_mpullback_eq_degreeAtRegularValue_mul
    (o : Manifold.Orientation I M (Fin k)) (o' : Manifold.Orientation J N (Fin k))
    {f : M → N} (hf : ContMDiff I J ∞ f) {y : N} (hy : IsRegularValue I J f y)
    (φ : SmoothForm J N ℝ k) (hφ : φ ∈ compactlySupportedForms J N k) :
    integralTopForm o (SmoothForm.mpullback f hf φ).val =
      (degreeAtRegularValue o o' f y : ℝ) * integralTopForm o' φ.val := by
  have hp : IsProperMap f := hf.continuous.isProperMap
  obtain ⟨V, hV, hdeg⟩ := exists_mem_nhds_integralTopForm_mpullback_eq_degreeAtRegularValue_mul
    o o' (hf.of_le (by simp)) hp hy
  obtain ⟨ψ, hψ_supp, hψ_int⟩ := exists_compactlySupportedClosedForms_integralTopForm_eq_one o' y hV
  let c : ℝ := integralTopForm o' φ.val
  have hk : Module.finrank ℝ E ≤ k := by simpa using o.card_eq.ge
  let φc : compactlySupportedClosedForms J N k :=
    compactlySupportedForms.toClosedOfFinrankLe J hk ⟨φ, hφ⟩
  let diff : compactlySupportedClosedForms J N k := φc - c • ψ
  let b := Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm)
  have hφ_i : IntegrableTopForm φ.val :=
    φ.isSmoothForm.integrableTopForm ((mem_compactlySupportedForms J).1 hφ) b
  have hψ_mem : ψ.val ∈ compactlySupportedForms J N k :=
    compactlySupportedClosedForms_le_compactlySupportedForms J k ψ.property
  have hψ_i : IntegrableTopForm ψ.val.val :=
    ψ.val.isSmoothForm.integrableTopForm ((mem_compactlySupportedForms J).1 hψ_mem) b
  have hdiff_coe : diff.val = φ + (-c) • ψ.val := by
    dsimp [diff, φc]
    change φc.val - (c • ψ).val = _
    rw [compactlySupportedForms.coe_toClosedOfFinrankLe]
    change φ - c • ψ.val = φ + (-c) • ψ.val
    rw [sub_eq_add_neg, ← neg_smul]
  have hdiff_int : integralTopForm o' diff.val.val = 0 := by
    have hcoe : diff.val.val = φ.val + (-c) • ψ.val.val := by rw [hdiff_coe]; rfl
    rw [hcoe, integralTopForm_add_of_integrable o' hφ_i (hψ_i.smul (-c)),
      integralTopForm_smul, hψ_int, mul_one]
    simp [c]
  have hdiff_exact : diff.val ∈ exactCompactlySupportedForms J N k :=
    (mem_exactCompactlySupportedForms_iff_integralTopForm_eq_zero o'
      (compactlySupportedClosedForms_le_compactlySupportedForms J k diff.property)).2 hdiff_int
  have hpull_exact : SmoothForm.mpullback f hf diff.val ∈ exactCompactlySupportedForms I M k :=
    SmoothForm.mpullback_mem_exactCompactlySupportedForms f hf hp hdiff_exact
  have hpull_int : integralTopForm o (SmoothForm.mpullback f hf diff.val).val = 0 :=
    integralTopForm_eq_zero_of_mem_exactCompactlySupportedForms o hpull_exact
  have hψ_pull := hdeg ψ.val.val hψ_i hψ_supp
  rw [hψ_int, mul_one, ← SmoothForm.coe_mpullback f hf ψ.val] at hψ_pull
  have hpull_φ : SmoothForm.mpullback f hf φ ∈ compactlySupportedForms I M k := by
    rw [← compactlySupportedForms.coe_mpullback f hf hp k ⟨φ, hφ⟩]
    exact (compactlySupportedForms.mpullback f hf hp k ⟨φ, hφ⟩).property
  have hpull_ψ : SmoothForm.mpullback f hf ψ.val ∈ compactlySupportedForms I M k := by
    rw [← compactlySupportedForms.coe_mpullback f hf hp k ⟨ψ.val, hψ_mem⟩]
    exact (compactlySupportedForms.mpullback f hf hp k ⟨ψ.val, hψ_mem⟩).property
  have hpull_φ_i : IntegrableTopForm (SmoothForm.mpullback f hf φ).val :=
    (SmoothForm.mpullback f hf φ).isSmoothForm.integrableTopForm
      ((mem_compactlySupportedForms I).1 hpull_φ) b
  have hpull_ψ_i : IntegrableTopForm (SmoothForm.mpullback f hf ψ.val).val :=
    (SmoothForm.mpullback f hf ψ.val).isSmoothForm.integrableTopForm
      ((mem_compactlySupportedForms I).1 hpull_ψ) b
  have hsplit : (SmoothForm.mpullback f hf diff.val).val =
      (SmoothForm.mpullback f hf φ).val + (-c) • (SmoothForm.mpullback f hf ψ.val).val := by
    rw [hdiff_coe, map_add, map_smul]
    rfl
  rw [hsplit, integralTopForm_add_of_integrable o hpull_φ_i (hpull_ψ_i.smul (-c)),
    integralTopForm_smul, hψ_pull] at hpull_int
  linarith [hpull_int]

/-- **Regular-value independence of the Brouwer degree.** If `N` is connected, the signed preimage
count `degreeAtRegularValue o o' f y` takes the same integer value at any two regular values `y₁`
and `y₂`. -/
theorem degreeAtRegularValue_eq_of_isRegularValue
    (o : Manifold.Orientation I M (Fin k)) (o' : Manifold.Orientation J N (Fin k))
    {f : M → N} (hf : ContMDiff I J ∞ f) {y₁ y₂ : N}
    (hy₁ : IsRegularValue I J f y₁) (hy₂ : IsRegularValue I J f y₂) :
    degreeAtRegularValue o o' f y₁ = degreeAtRegularValue o o' f y₂ := by
  obtain ⟨ψ, _, hψ_int⟩ :=
    exists_compactlySupportedClosedForms_integralTopForm_eq_one o' y₁ Filter.univ_mem
  have hmem := compactlySupportedClosedForms_le_compactlySupportedForms J k ψ.property
  have h1 := integralTopForm_mpullback_eq_degreeAtRegularValue_mul o o' hf hy₁ ψ.val hmem
  have h2 := integralTopForm_mpullback_eq_degreeAtRegularValue_mul o o' hf hy₂ ψ.val hmem
  rw [hψ_int, mul_one] at h1 h2
  exact Int.cast_injective (h1.symm.trans h2)

/-- A smooth map with nonzero Brouwer degree at some regular value is surjective. -/
theorem surjective_of_degreeAtRegularValue_ne_zero
    (o : Manifold.Orientation I M (Fin k)) (o' : Manifold.Orientation J N (Fin k))
    {f : M → N} (hf : ContMDiff I J ∞ f) {y : N} (hy : IsRegularValue I J f y)
    (hdeg : degreeAtRegularValue o o' f y ≠ 0) :
    Function.Surjective f := by
  obtain ⟨ψ, _, hψ_int⟩ :=
    exists_compactlySupportedClosedForms_integralTopForm_eq_one o' y Filter.univ_mem
  have hmem := compactlySupportedClosedForms_le_compactlySupportedForms J k ψ.property
  have hmul := integralTopForm_mpullback_eq_degreeAtRegularValue_mul o o' hf hy ψ.val hmem
  rw [hψ_int, mul_one] at hmul
  have hne : integralTopForm o (SmoothForm.mpullback f hf ψ.val).val ≠ 0 := by
    rw [hmul]
    exact Int.cast_ne_zero.2 hdeg
  exact surjective_of_integralTopForm_mpullback_ne_zero o o' hf hf.continuous.isProperMap
    hmem hne

end GlobalDegree

end TauCeti.Manifold.Orientation

/-! ### Standard sphere and Riemann sphere integrals -/

namespace Geometry.Manifold

open scoped TauCeti.ComplexManifold ComplexConjugate

private theorem hasMFDerivAt_onePointCoe (z : ℂ) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((↑) : ℂ → OnePoint ℂ) z
      ((ContinuousLinearEquiv.refl ℝ ℂ : TangentSpace 𝓘(ℝ, ℂ) z ≃L[ℝ]
          TangentSpace 𝓘(ℝ, ℂ) (z : OnePoint ℂ)).toContinuousLinearMap.comp
        (NormedSpace.fromTangentSpace z).toContinuousLinearMap) := by
  refine ⟨OnePoint.continuous_coe.continuousAt, ?_⟩
  rw [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ]
  have heq : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z ((↑) : ℂ → OnePoint ℂ) = id := by
    ext w
    simp [writtenInExtChartAt]
  have hder : (tangentSpaceCastModel 𝓘(ℝ, ℂ) (z : OnePoint ℂ)).toContinuousLinearMap ∘L
      ((ContinuousLinearEquiv.refl ℝ ℂ : TangentSpace 𝓘(ℝ, ℂ) z ≃L[ℝ]
          TangentSpace 𝓘(ℝ, ℂ) (z : OnePoint ℂ)).toContinuousLinearMap.comp
        (NormedSpace.fromTangentSpace z).toContinuousLinearMap) ∘L
      (tangentSpaceCastModel 𝓘(ℝ, ℂ) z).symm.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ ℂ := by
    ext v
    rfl
  rw [heq, hder]
  exact hasFDerivAt_id z

private theorem orientation_reindex_trans {R M ι₁ ι₂ ι₃ : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [AddCommGroup M] [Module R M]
    (e₁ : ι₁ ≃ ι₂) (e₂ : ι₂ ≃ ι₃) (o : _root_.Orientation R M ι₁) :
    _root_.Orientation.reindex R M e₂ (_root_.Orientation.reindex R M e₁ o) =
      _root_.Orientation.reindex R M (e₁.trans e₂) o := by
  induction o using Module.Ray.ind with | h v hv =>
  rfl

/-- The total integral of the Fubini–Study area form on the Riemann sphere `OnePoint ℂ`,
equipped with its canonical complex orientation, equals `1`. -/
theorem integralTopForm_fubiniStudyForm :
    TauCeti.integralTopForm
      ((TauCeti.complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr (by simp)))
      OnePoint.fubiniStudyForm.val = 1 := by
  let eℂ : Fin (finrank ℝ ℂ) ≃ Fin 2 := finCongr Complex.finrank_real_complex
  let l : TauCeti.Manifold.OrientationLift 𝓘(ℝ, ℂ) (OnePoint ℂ) (Fin 2) :=
    (TauCeti.complexOrientationLift ℂ (OnePoint ℂ)).reindex eℂ
  have ho : TauCeti.Manifold.Orientation.mk l =
      (TauCeti.complexManifoldOrientation ℂ (OnePoint ℂ)).reindex (finCongr (by simp)) := by
    ext x
    simp only [l, TauCeti.Manifold.Orientation.orientationAt_mk,
      TauCeti.Manifold.OrientationLift.orientationAt_reindex,
      TauCeti.orientationAt_complexOrientationLift,
      TauCeti.Manifold.Orientation.orientationAt_reindex,
      TauCeti.orientationAt_complexManifoldOrientation_eq_complexOrientation]
    change _root_.Orientation.reindex ℝ ℂ eℂ
        (_root_.Orientation.reindex ℝ ℂ (finCongr _) (TauCeti.complexOrientation ℂ)) =
      _root_.Orientation.reindex ℝ ℂ (finCongr _) (TauCeti.complexOrientation ℂ)
    rw [orientation_reindex_trans]
    congr 1
  let B : Module.Basis (Fin 2) ℝ ℂ := Complex.basisOneI
  have hi : TauCeti.IntegrableTopForm OnePoint.fubiniStudyForm.val :=
    (OnePoint.fubiniStudyForm.isSmoothForm.of_le zero_le).integrableTopForm
      (isClosed_tsupport _).isCompact B
  have himg : ((↑) : ℂ → OnePoint ℂ) '' Set.univ = {(OnePoint.infty : OnePoint ℂ)}ᶜ := by
    ext x
    induction x using OnePoint.rec <;> simp
  let e : ∀ z : ℂ, ℂ ≃L[ℝ] TangentSpace 𝓘(ℝ, ℂ) (z : OnePoint ℂ) :=
    fun _ ↦ ContinuousLinearEquiv.refl ℝ ℂ
  have hor (z : ℂ) (_ : z ∈ (Set.univ : Set ℂ)) :
      _root_.Orientation.map (Fin 2) (e z).toLinearEquiv B.orientation =
        l.orientationAt (z : OnePoint ℂ) := by
    simp only [l, e, TauCeti.Manifold.OrientationLift.orientationAt_reindex,
      TauCeti.orientationAt_complexOrientationLift]
    change _root_.Orientation.map (Fin 2) (LinearEquiv.refl ℝ ℂ) B.orientation =
      _root_.Orientation.reindex ℝ ℂ eℂ
        (_root_.Orientation.reindex ℝ ℂ (finCongr (finrank_real_of_complex ℂ).symm)
          (TauCeti.complexOrientation ℂ))
    rw [_root_.Orientation.map_refl, orientation_reindex_trans]
    have hre : ((finCongr (finrank_real_of_complex ℂ).symm).trans eℂ) =
        finCongr (by simp : 2 * Module.finrank ℂ ℂ = 2) := by
      ext i
      rfl
    rw [hre, TauCeti.reindex_complexOrientation_complex]
    rfl
  have hparam := TauCeti.integralTopForm_eq_oriented_parametrization l B
    OnePoint.fubiniStudyForm.val hi MeasurableSet.univ
    (Set.countable_singleton (OnePoint.infty : OnePoint ℂ)).isNullSet himg
    (OnePoint.coe_injective.injOn) e (fun z _ ↦ hasMFDerivAt_onePointCoe z) hor
  rw [← ho, hparam.2]
  have hhaar : B.addHaar = (volume : Measure ℂ) := by
    simpa [B] using Complex.orthonormalBasisOneI.addHaar_eq_volume
  have hint (z : ℂ) :
      OnePoint.fubiniStudyForm.val (z : OnePoint ℂ) (fun i ↦ e z (B i)) =
        OnePoint.fubiniStudyDensity z := by
    have hev := OnePoint.eval₂_fubiniStudyForm_coe z 1 Complex.I
    erw [TauCeti.SmoothBundleForm.eval₂_apply] at hev
    have hfun : (fun i ↦ e z (B i)) =
        ![((1 : ℂ) : TangentSpace 𝓘(ℝ, ℂ) (z : OnePoint ℂ)),
          (Complex.I : TangentSpace 𝓘(ℝ, ℂ) (z : OnePoint ℂ))] := by
      ext i
      fin_cases i <;> (simp [e, B]; rfl)
    rw [hfun]
    erw [hev]
    simp
  simp_rw [hint, hhaar, setIntegral_univ]
  exact OnePoint.integral_fubiniStudyDensity

private def northPoleVec : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.basisFun (Fin 3) ℝ 2

private def northPoleSphere : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨northPoleVec, by simp [northPoleVec]⟩

private noncomputable def planeOrthoNorthPole :
    ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (northPoleSphere : EuclideanSpace ℝ (Fin 3)))ᗮ where
  toFun z := ⟨!₂[z.re, -z.im, 0], by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [northPoleSphere, northPoleVec, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_three]⟩
  invFun w := ⟨WithLp.ofLp (w : EuclideanSpace ℝ (Fin 3)) 0,
    -WithLp.ofLp (w : EuclideanSpace ℝ (Fin 3)) 1⟩
  map_add' z w := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [Complex.add_re, Complex.add_im]; ring
  map_smul' c z := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp
  left_inv z := by
    apply Complex.ext <;> simp
  right_inv w := by
    have hw := w.property
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hw
    have hw2 : WithLp.ofLp (w : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
      simpa [northPoleSphere, northPoleVec, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_three] using hw
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [hw2]
  norm_map' z := by
    dsimp
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Fin.sum_univ_three]
    simp; ring

private theorem integralTopForm_sphereVolumeForm_std_two :
    TauCeti.integralTopForm
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereVolumeForm.val =
        4 * Real.pi := by
  let o₃ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation
  let o₁ : TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ) (OnePoint ℂ) (Fin 2) :=
    (TauCeti.complexManifoldOrientation ℂ (OnePoint ℂ)).reindex (finCongr (by simp))
  let o₂ : TauCeti.Manifold.Orientation (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (Fin 2) :=
    o₃.sphereOrientation
  let Φ := OnePoint.diffeomorphSphere northPoleSphere planeOrthoNorthPole
  let vstd : Fin 2 → ℂ := ![(1 : ℂ), Complex.I]
  let vt (x : OnePoint ℂ) : Fin 2 → TangentSpace 𝓘(ℝ, ℂ) x :=
    ![((1 : ℂ) : TangentSpace 𝓘(ℝ, ℂ) x), (Complex.I : TangentSpace 𝓘(ℝ, ℂ) x)]
  have hΦabs : ∀ x : OnePoint ℂ,
      |TauCeti.mpullback 𝓘(ℝ, ℂ) (𝓡 2) Φ o₃.sphereVolumeForm.val x (vt x)| =
        4 * Real.pi * OnePoint.fubiniStudyDensity (chartAt ℂ x x) := by
    intro x
    let p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := Φ x
    let v₁ : TangentSpace (𝓡 2) p := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ x (1 : ℂ)
    let v₂ : TangentSpace (𝓡 2) p := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ x Complex.I
    let w₁ : EuclideanSpace ℝ (Fin 3) :=
      mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        EuclideanSpace ℝ (Fin 3)) p v₁
    let w₂ : EuclideanSpace ℝ (Fin 3) :=
      mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        EuclideanSpace ℝ (Fin 3)) p v₂
    have hm1 : TauCeti.mpullback 𝓘(ℝ, ℂ) (𝓡 2) Φ o₃.sphereVolumeForm.val x (vt x) =
        o₃.volumeForm ![((p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3)), w₁, w₂] := by
      rw [TauCeti.mpullback_apply, Orientation.sphereVolumeForm_apply]
      congr 1
      ext i
      fin_cases i <;> rfl
    rw [hm1, o₃.abs_volumeForm_apply_eq_sqrt_det_gram]
    set ρ := OnePoint.fubiniStudyDensity (chartAt ℂ x x)
    have hρ : 0 ≤ ρ := (OnePoint.fubiniStudyDensity_pos _).le
    have hp : ⟪(p : EuclideanSpace ℝ (Fin 3)), (p : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p, one_pow]
    have hpw1 : ⟪(p : EuclideanSpace ℝ (Fin 3)), w₁⟫_ℝ = 0 :=
      TauCeti.inner_coe_mvfderiv_subtypeVal_sphere p v₁
    have hpw2 : ⟪(p : EuclideanSpace ℝ (Fin 3)), w₂⟫_ℝ = 0 :=
      TauCeti.inner_coe_mvfderiv_subtypeVal_sphere p v₂
    have hw11 : ⟪w₁, w₁⟫_ℝ = 4 * Real.pi * ρ := by
      rw [← TauCeti.inner_tangentSpace_sphere p v₁ v₁, OnePoint.inner_mfderiv_diffeomorphSphere,
        OnePoint.eval₂_fubiniStudyForm]
      simp [ρ]
    have hw22 : ⟪w₂, w₂⟫_ℝ = 4 * Real.pi * ρ := by
      rw [← TauCeti.inner_tangentSpace_sphere p v₂ v₂, OnePoint.inner_mfderiv_diffeomorphSphere,
        OnePoint.eval₂_fubiniStudyForm]
      simp [ρ]
    have hw12 : ⟪w₁, w₂⟫_ℝ = 0 := by
      rw [← TauCeti.inner_tangentSpace_sphere p v₁ v₂, OnePoint.inner_mfderiv_diffeomorphSphere,
        OnePoint.eval₂_fubiniStudyForm]
      simp
    have hgram : Matrix.gram ℝ ![((p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3)), w₁, w₂] =
        Matrix.of ![![1, 0, 0], ![0, 4 * Real.pi * ρ, 0], ![0, 0, 4 * Real.pi * ρ]] := by
      ext i j
      rw [Matrix.gram_apply]
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.of_apply]
      · exact hp
      · exact hpw1
      · exact hpw2
      · rw [real_inner_comm]; exact hpw1
      · exact hw11
      · exact hw12
      · rw [real_inner_comm]; exact hpw2
      · rw [real_inner_comm]; exact hw12
      · exact hw22
    rw [hgram, Matrix.det_fin_three]
    have hpos : 0 ≤ 4 * Real.pi * ρ := by positivity
    simpa [mul_assoc, sq] using Real.sqrt_sq hpos
  have hzero :
      0 < TauCeti.mpullback 𝓘(ℝ, ℂ) (𝓡 2) Φ o₃.sphereVolumeForm.val ((0 : ℂ) : OnePoint ℂ)
        (vt ((0 : ℂ) : OnePoint ℂ)) := by
    let g : ℂ → EuclideanSpace ℝ (Fin 3) :=
      fun z ↦ (Φ (z : OnePoint ℂ) : EuclideanSpace ℝ (Fin 3))
    have hg_eq (z : ℂ) :
        g z = (1 + ‖z‖ ^ 2)⁻¹ • ((2 : ℝ) • (planeOrthoNorthPole z : EuclideanSpace ℝ (Fin 3)) +
          (‖z‖ ^ 2 - 1) • (northPoleSphere : EuclideanSpace ℝ (Fin 3))) :=
      OnePoint.coe_diffeomorphSphere_coe northPoleSphere planeOrthoNorthPole z
    have hfderiv_g : HasFDerivAt g
        ((2 : ℝ) • ((ℝ ∙ (northPoleSphere : EuclideanSpace ℝ (Fin 3)))ᗮ.subtypeL.comp
          planeOrthoNorthPole.toContinuousLinearEquiv.toContinuousLinearMap)) (0 : ℂ) := by
      let L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        (ℝ ∙ (northPoleSphere : EuclideanSpace ℝ (Fin 3)))ᗮ.subtypeL.comp
          planeOrthoNorthPole.toContinuousLinearEquiv.toContinuousLinearMap
      have hsq (z : ℂ) : ‖z‖ ^ 2 = Complex.reCLM z ^ 2 + Complex.imCLM z ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
        rfl
      have hns0 : HasFDerivAt (fun z : ℂ ↦ ‖z‖ ^ 2) (0 : ℂ →L[ℝ] ℝ) (0 : ℂ) := by
        have hd := ((Complex.reCLM.hasFDerivAt (x := (0 : ℂ))).pow 2).add
          ((Complex.imCLM.hasFDerivAt (x := (0 : ℂ))).pow 2)
        have hsq' : (fun z : ℂ ↦ ‖z‖ ^ 2) = fun z ↦ Complex.reCLM z ^ 2 + Complex.imCLM z ^ 2 :=
          funext hsq
        rw [hsq']
        exact hd.congr_fderiv (by ext v; simp)
      have hnum : HasFDerivAt (fun z : ℂ ↦ (2 : ℝ) • L z + (‖z‖ ^ 2 - 1) •
          (northPoleSphere : EuclideanSpace ℝ (Fin 3))) ((2 : ℝ) • L) (0 : ℂ) := by
        have h1 : HasFDerivAt (fun z : ℂ ↦ (2 : ℝ) • L z) ((2 : ℝ) • L) (0 : ℂ) :=
          ((2 : ℝ) • L).hasFDerivAt
        have h2 : HasFDerivAt (fun z : ℂ ↦ (‖z‖ ^ 2 - 1) •
            (northPoleSphere : EuclideanSpace ℝ (Fin 3))) (0 : ℂ →L[ℝ] _) (0 : ℂ) := by
          convert (hns0.sub_const (1 : ℝ)).smul_const (northPoleSphere : EuclideanSpace ℝ (Fin 3))
            using 1
          simp
        convert h1.add h2 using 1
        simp
      have hden : HasFDerivAt (fun z : ℂ ↦ (1 + ‖z‖ ^ 2)⁻¹) (0 : ℂ →L[ℝ] ℝ) (0 : ℂ) := by
        have hns : HasFDerivAt (fun z : ℂ ↦ 1 + ‖z‖ ^ 2) (0 : ℂ →L[ℝ] ℝ) (0 : ℂ) := by
          simpa using hns0.const_add (1 : ℝ)
        have hinv : HasDerivAt Inv.inv (-((1 + ‖(0 : ℂ)‖ ^ 2) ^ 2)⁻¹)
            (1 + ‖(0 : ℂ)‖ ^ 2) := hasDerivAt_inv (by norm_num)
        exact (hinv.comp_hasFDerivAt (0 : ℂ) hns).congr_fderiv (by ext v; simp)
      have hprod := hden.smul hnum
      have hg_deriv : HasFDerivAt (fun z : ℂ ↦ (1 + ‖z‖ ^ 2)⁻¹ •
          ((2 : ℝ) • L z + (‖z‖ ^ 2 - 1) • (northPoleSphere : EuclideanSpace ℝ (Fin 3))))
          ((2 : ℝ) • L) (0 : ℂ) := by
        convert hprod using 1
        ext v
        simp
      exact hg_deriv.congr_of_eventuallyEq (Filter.Eventually.of_forall hg_eq)
    have hcomp_eq : (((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        EuclideanSpace ℝ (Fin 3)) ∘ Φ) ∘ ((↑) : ℂ → OnePoint ℂ) = g := rfl
    have hcoe : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
        (Φ ((0 : ℂ) : OnePoint ℂ)) :=
      (contMDiff_coe_sphere (n := 2) (m := 1)).mdifferentiableAt one_ne_zero
    have hΦd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) Φ ((0 : ℂ) : OnePoint ℂ) :=
      Φ.contMDiff.mdifferentiableAt (by simp)
    have hcoed : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((↑) : ℂ → OnePoint ℂ) 0 :=
      (hasMFDerivAt_onePointCoe 0).mdifferentiableAt
    have hderiv (a : ℂ) :
        mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
          EuclideanSpace ℝ (Fin 3)) (Φ ((0 : ℂ) : OnePoint ℂ))
          (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ ((0 : ℂ) : OnePoint ℂ)
            (a : TangentSpace 𝓘(ℝ, ℂ) ((0 : ℂ) : OnePoint ℂ))) =
          (2 : ℝ) • (planeOrthoNorthPole a : EuclideanSpace ℝ (Fin 3)) := by
      let a₀ : TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ) := a
      have ha_coe : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((↑) : ℂ → OnePoint ℂ) (0 : ℂ) a₀ =
          (a : TangentSpace 𝓘(ℝ, ℂ) ((0 : ℂ) : OnePoint ℂ)) := by
        rw [(hasMFDerivAt_onePointCoe 0).mfderiv]
        rfl
      have h1 := mvfderiv_comp_apply ((0 : ℂ) : OnePoint ℂ) hcoe hΦd
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((↑) : ℂ → OnePoint ℂ) (0 : ℂ) a₀)
      have h2 := mvfderiv_comp_apply (0 : ℂ) (hcoe.comp ((0 : ℂ) : OnePoint ℂ) hΦd) hcoed a₀
      rw [← h2, hcomp_eq, mvfderiv_eq_fderiv, hfderiv_g.fderiv] at h1
      rw [ha_coe] at h1
      rw [← h1]
      rfl
    rw [TauCeti.mpullback_apply]
    change o₃.sphereVolumeForm.val (Φ ((0 : ℂ) : OnePoint ℂ))
      (fun i ↦ mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ ((0 : ℂ) : OnePoint ℂ) (vstd i)) > 0
    rw [Orientation.sphereVolumeForm_apply]
    have hp0 : ((Φ ((0 : ℂ) : OnePoint ℂ) :
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) = -northPoleVec := by
      rw [OnePoint.diffeomorphSphere_zero]
      rfl
    have hvecs : (Fin.cons ((Φ ((0 : ℂ) : OnePoint ℂ) :
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3))
        fun i ↦ mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
          EuclideanSpace ℝ (Fin 3)) (Φ ((0 : ℂ) : OnePoint ℂ))
          (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ ((0 : ℂ) : OnePoint ℂ) (vstd i))) =
        ![-(EuclideanSpace.basisFun (Fin 3) ℝ 2),
          (2 : ℝ) • EuclideanSpace.basisFun (Fin 3) ℝ 0,
          (-2 : ℝ) • EuclideanSpace.basisFun (Fin 3) ℝ 1] := by
      ext i j
      fin_cases i
      · simp only [Fin.isValue, hp0, northPoleVec]
        rfl
      · change (mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
            EuclideanSpace ℝ (Fin 3)) (Φ ((0 : ℂ) : OnePoint ℂ))
          (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ ((0 : ℂ) : OnePoint ℂ)
            ((1 : ℂ) : TangentSpace 𝓘(ℝ, ℂ) ((0 : ℂ) : OnePoint ℂ)))).ofLp j = _
        rw [hderiv 1]
        fin_cases j <;> simp [planeOrthoNorthPole]
      · change (mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
            EuclideanSpace ℝ (Fin 3)) (Φ ((0 : ℂ) : OnePoint ℂ))
          (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ ((0 : ℂ) : OnePoint ℂ)
            (Complex.I : TangentSpace 𝓘(ℝ, ℂ) ((0 : ℂ) : OnePoint ℂ)))).ofLp j = _
        rw [hderiv Complex.I]
        fin_cases j <;> simp [planeOrthoNorthPole]
    have hnorm : o₃.volumeForm ![-EuclideanSpace.basisFun (Fin 3) ℝ 2,
        (2 : ℝ) • EuclideanSpace.basisFun (Fin 3) ℝ 0,
        (-2 : ℝ) • EuclideanSpace.basisFun (Fin 3) ℝ 1] = 4 := by
      let B3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      rw [show o₃ = B3.orientation from rfl, o₃.volumeForm_robust
        (EuclideanSpace.basisFun (Fin 3) ℝ) rfl, B3.det_apply]
      have hM : B3.toMatrix ![-EuclideanSpace.basisFun (Fin 3) ℝ 2,
          (2 : ℝ) • EuclideanSpace.basisFun (Fin 3) ℝ 0,
          (-2 : ℝ) • EuclideanSpace.basisFun (Fin 3) ℝ 1] =
          Matrix.of ![![0, 2, 0], ![0, 0, -2], ![-1, 0, 0]] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [B3, Module.Basis.toMatrix_apply]
      rw [hM, Matrix.det_fin_three]
      norm_num
    rw [hvecs, hnorm]
    norm_num
  have hpull_eq (x : OnePoint ℂ) :
      TauCeti.mpullback 𝓘(ℝ, ℂ) (𝓡 2) Φ o₃.sphereVolumeForm.val x =
        (4 * Real.pi) • OnePoint.fubiniStudyForm.val x ∨
      TauCeti.mpullback 𝓘(ℝ, ℂ) (𝓡 2) Φ o₃.sphereVolumeForm.val x =
        (-(4 * Real.pi)) • OnePoint.fubiniStudyForm.val x := by
    have hρpos : (0 : ℝ) ≤ 4 * Real.pi * OnePoint.fubiniStudyDensity (chartAt ℂ x x) :=
      mul_nonneg (by positivity) (OnePoint.fubiniStudyDensity_pos (chartAt ℂ x x)).le
    have hval := (abs_eq hρpos).1 (hΦabs x)
    have hfs : OnePoint.fubiniStudyForm.val x (vt x) =
        OnePoint.fubiniStudyDensity (chartAt ℂ x x) := by
      have hev := OnePoint.eval₂_fubiniStudyForm x 1 Complex.I
      erw [TauCeti.SmoothBundleForm.eval₂_apply] at hev
      simpa [vt, vstd] using hev
    have hcongr (c : ℝ)
        (hc : TauCeti.mpullback 𝓘(ℝ, ℂ) (𝓡 2) Φ o₃.sphereVolumeForm.val x (vt x) =
          c * OnePoint.fubiniStudyForm.val x (vt x)) :
        TauCeti.mpullback 𝓘(ℝ, ℂ) (𝓡 2) Φ o₃.sphereVolumeForm.val x =
          c • OnePoint.fubiniStudyForm.val x := by
      ext v
      let Bx : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) x) := Complex.basisOneI
      have hb : ⇑Bx = vt x := by
        change (Complex.basisOneI : Fin 2 → ℂ) = ![1, Complex.I]
        ext i
        fin_cases i <;> simp
      have h1 := ContinuousAlternatingMap.apply_eq_det_mul
        (TauCeti.mpullback 𝓘(ℝ, ℂ) (𝓡 2) Φ o₃.sphereVolumeForm.val x) Bx v
      have h2 := ContinuousAlternatingMap.apply_eq_det_mul
        (OnePoint.fubiniStudyForm.val x) Bx v
      change _ = c * OnePoint.fubiniStudyForm.val x v
      rw [h1, h2, hb, hc]
      ring
    rcases hval with h | h
    · left
      exact hcongr (4 * Real.pi) (by rw [h, hfs])
    · right
      exact hcongr (-(4 * Real.pi)) (by rw [h, hfs]; ring)
  have ho₁_eq : o₁ = TauCeti.Manifold.Orientation.ofTopForm Complex.finrank_real_complex
      OnePoint.fubiniStudyForm.val
      (OnePoint.fubiniStudyForm.isSmoothForm.of_le zero_le)
      OnePoint.fubiniStudyForm_apply_ne_zero := by
    ext z
    rw [TauCeti.Manifold.Orientation.orientationAt_ofTopForm,
      TauCeti.Manifold.Orientation.orientationAt_reindex,
      TauCeti.orientationAt_complexManifoldOrientation_eq_complexOrientation]
    let Bz : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) z) := Complex.basisOneI
    have hpos := (TauCeti.topFormOrientationAt_spec Complex.finrank_real_complex z
      (OnePoint.fubiniStudyForm_apply_ne_zero z) Bz).2 ?_
    · refine Eq.trans ?_ hpos
      change _root_.Orientation.reindex ℝ ℂ (finCongr (by simp))
          (TauCeti.complexOrientation ℂ) = Complex.basisOneI.orientation
      exact TauCeti.reindex_complexOrientation_complex
    · have hev := OnePoint.eval₂_fubiniStudyForm z 1 Complex.I
      erw [TauCeti.SmoothBundleForm.eval₂_apply] at hev
      have hbb : (Bz : Fin 2 → TangentSpace 𝓘(ℝ, ℂ) z) =
          ![((1 : ℂ) : TangentSpace 𝓘(ℝ, ℂ) z), (Complex.I : TangentSpace 𝓘(ℝ, ℂ) z)] := by
        change (Complex.basisOneI : Fin 2 → ℂ) = ![1, Complex.I]
        ext i
        fin_cases i <;> simp
      rw [hbb]
      erw [hev]
      simpa using OnePoint.fubiniStudyDensity_pos (chartAt ℂ z z)
  have ho₂_eq : o₂ = TauCeti.Manifold.Orientation.ofTopForm finrank_euclideanSpace_fin
      o₃.sphereVolumeForm.val
      (o₃.sphereVolumeForm.isSmoothForm.of_le zero_le) o₃.sphereVolumeForm_apply_ne_zero := by
    ext u
    rw [TauCeti.Manifold.Orientation.orientationAt_ofTopForm]
    let b := finBasisOfFinrankEq ℝ (TangentSpace (𝓡 2) u) finrank_euclideanSpace_fin
    rcases (o₂.orientationAt u).eq_or_eq_neg b.orientation
        (Nat.card_eq_fintype_card.trans (o₂.finrank_tangentSpace_eq u).symm) with
      h | h
    · have hp := (o₃.orientation_eq_orientationAt_sphereOrientation_iff b).1 h.symm
      rw [← Orientation.sphereVolumeForm_apply] at hp
      have hp' := (TauCeti.topFormOrientationAt_spec finrank_euclideanSpace_fin u
        (o₃.sphereVolumeForm_apply_ne_zero u) b).2 hp
      exact h.trans hp'
    · have hb_neg : b.orientation = -o₃.sphereOrientation.orientationAt u :=
        (neg_eq_iff_eq_neg (a := b.orientation) (b := o₂.orientationAt u)).1 h.symm
      have hp := (o₃.orientation_eq_neg_orientationAt_sphereOrientation_iff b).1 hb_neg
      rw [← Orientation.sphereVolumeForm_apply] at hp
      have hne : b.orientation ≠
          TauCeti.topFormOrientationAt finrank_euclideanSpace_fin o₃.sphereVolumeForm.val u := by
        rw [ne_eq, TauCeti.topFormOrientationAt_spec finrank_euclideanSpace_fin u
          (o₃.sphereVolumeForm_apply_ne_zero u) b]
        exact not_lt.2 hp.le
      have hn := (_root_.Orientation.ne_iff_eq_neg _ _
        (Nat.card_eq_fintype_card.trans (o₂.finrank_tangentSpace_eq u).symm)).1 hne
      rw [h, hn, neg_neg]
  have hsign (x : OnePoint ℂ) :
      TauCeti.Manifold.Orientation.orientationSign o₁ o₂ Φ x = 1 := by
    have hlc : IsLocallyConstant (TauCeti.Manifold.Orientation.orientationSign o₁ o₂ Φ) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro y
      have hd : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ y).IsInvertible := by
        have hinv := (Φ.isLocalDiffeomorph y).isInvertible_mfderiv (by simp)
        simpa using hinv
      exact TauCeti.Manifold.Orientation.eventually_orientationSign_eq
        ((Φ.contMDiff.of_le (by simp)).contMDiffAt) hd
    rw [hlc.apply_eq_of_preconnectedSpace x ((0 : ℂ) : OnePoint ℂ)]
    rw [TauCeti.Manifold.Orientation.orientationSign_eq_one_iff, ho₁_eq, ho₂_eq]
    refine TauCeti.Manifold.Orientation.isOrientationPreservingAt_ofTopForm_of_mpullback_eq_smul
      Complex.finrank_real_complex finrank_euclideanSpace_fin
      (OnePoint.fubiniStudyForm.isSmoothForm.of_le zero_le) OnePoint.fubiniStudyForm_apply_ne_zero
      (o₃.sphereVolumeForm.isSmoothForm.of_le zero_le) o₃.sphereVolumeForm_apply_ne_zero
      (by positivity : (0 : ℝ) < 4 * Real.pi) ?_
    rcases hpull_eq (0 : ℂ) with h | h
    · exact h
    · exfalso
      have hval := DFunLike.congr_fun h (vt ((0 : ℂ) : OnePoint ℂ))
      have hfs : OnePoint.fubiniStudyForm.val ((0 : ℂ) : OnePoint ℂ)
          (vt ((0 : ℂ) : OnePoint ℂ)) = Real.pi⁻¹ := by
        have hev := OnePoint.eval₂_fubiniStudyForm (0 : ℂ) 1 Complex.I
        erw [TauCeti.SmoothBundleForm.eval₂_apply] at hev
        simpa [vt, vstd] using hev
      simp only [smul_apply, smul_eq_mul, hfs] at hval
      rw [neg_mul, mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, mul_one] at hval
      linarith [hzero]
  have hpres : ∀ x : OnePoint ℂ,
      TauCeti.Manifold.Orientation.IsOrientationPreservingAt o₁ o₂ Φ x := fun x ↦
    TauCeti.Manifold.Orientation.orientationSign_eq_one_iff.1 (hsign x)
  have hpull_all : TauCeti.mpullback 𝓘(ℝ, ℂ) (𝓡 2) Φ o₃.sphereVolumeForm.val =
      (4 * Real.pi) • OnePoint.fubiniStudyForm.val := by
    funext x
    rcases hpull_eq x with h | h
    · exact h
    · exfalso
      have hx_or := hpres x
      have hrev : TauCeti.Manifold.Orientation.IsOrientationReversingAt o₁ o₂ Φ x := by
        rw [ho₁_eq, ho₂_eq]
        exact TauCeti.Manifold.Orientation.isOrientationReversingAt_ofTopForm_of_mpullback_eq_smul
          Complex.finrank_real_complex finrank_euclideanSpace_fin
          (OnePoint.fubiniStudyForm.isSmoothForm.of_le zero_le)
          OnePoint.fubiniStudyForm_apply_ne_zero
          (o₃.sphereVolumeForm.isSmoothForm.of_le zero_le) o₃.sphereVolumeForm_apply_ne_zero
          (neg_lt_zero.mpr (by positivity) : -(4 * Real.pi) < 0) h
      exact TauCeti.Manifold.Orientation.not_isOrientationPreservingAt_and_isOrientationReversingAt
        o₁ o₂ Φ x ⟨hx_or, hrev⟩
  have hsupp : _root_.tsupport (α := (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 2]→L[ℝ] ℝ)
      (o₃.sphereVolumeForm.val : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → _) ⊆ range ⇑Φ :=
    fun _ _ ↦ Φ.surjective _
  have hcov := Φ.toHomeomorph.isOpenEmbedding.integralTopForm_mpullback_of_isOrientationPreservingAt
    hpres hsupp
  rw [Diffeomorph.coe_toHomeomorph] at hcov
  rw [← hcov, hpull_all, TauCeti.integralTopForm_smul, integralTopForm_fubiniStudyForm, mul_one]

/-- The total integral of `TauCeti.sphereAreaForm` over the unit two-sphere `S² ⊂ ℝ³`, equipped
with the standard outward-normal orientation, equals `4π`. -/
theorem integralTopForm_sphereAreaForm :
    TauCeti.integralTopForm
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
      TauCeti.sphereAreaForm.val = 4 * Real.pi := by
  have hform : TauCeti.sphereAreaForm.val =
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereVolumeForm.val := by
    funext u
    ext v
    have hcons : (Fin.cons (u : EuclideanSpace ℝ (Fin 3)) fun i ↦
        mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
          EuclideanSpace ℝ (Fin 3)) u (v i)) =
        ![(u : EuclideanSpace ℝ (Fin 3)),
          mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
            EuclideanSpace ℝ (Fin 3)) u (v 0),
          mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
            EuclideanSpace ℝ (Fin 3)) u (v 1)] := by
      ext i
      fin_cases i <;> rfl
    have hev := TauCeti.eval₂_sphereAreaForm u (v 0) (v 1)
    erw [TauCeti.SmoothBundleForm.eval₂_apply] at hev
    have hv : ![v 0, v 1] = v := by
      ext i
      fin_cases i <;> rfl
    rw [hv] at hev
    rw [hev, ← EuclideanSpace.volumeForm_basisFun_orientation_three, ← hcons,
      ← Orientation.sphereVolumeForm_apply]
  rw [hform]
  exact integralTopForm_sphereVolumeForm_std_two

end Geometry.Manifold

namespace Orientation

private theorem integralTopForm_sphereVolumeForm_eq_of_orientation_map
    {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] {n : ℕ}
    [Fact (Module.finrank ℝ E = n + 1)] [Fact (Module.finrank ℝ E' = n + 1)]
    (o : Orientation ℝ E (Fin (n + 1))) (o' : Orientation ℝ E' (Fin (n + 1)))
    (e : E ≃ₗᵢ[ℝ] E') (he : Orientation.map (Fin (n + 1)) e.toLinearEquiv o = o') :
    TauCeti.integralTopForm o.sphereOrientation o.sphereVolumeForm.val =
      TauCeti.integralTopForm o'.sphereOrientation o'.sphereVolumeForm.val := by
  let Φ := LinearIsometryEquiv.unitSphereDiffeomorph (n := n) (k := n) e ∞
  have hpull : TauCeti.mpullback (𝓡 n) (𝓡 n) Φ o'.sphereVolumeForm.val =
    o.sphereVolumeForm.val := by
    funext u
    ext v
    rw [TauCeti.mpullback_apply, Orientation.sphereVolumeForm_apply,
      Orientation.sphereVolumeForm_apply, ← he, Orientation.volumeForm_map]
    congr 1
    ext i
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · rw [Function.comp_apply, Fin.cons_zero, Fin.cons_zero,
        LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply, e.symm_apply_apply]
    · rw [Function.comp_apply, Fin.cons_succ, Fin.cons_succ]
      have hΦ : (Φ : sphere (0 : E) 1 → sphere (0 : E') 1) = e.unitSphereEquiv := by
        rw [← Diffeomorph.coe_toEquiv, LinearIsometryEquiv.unitSphereDiffeomorph_toEquiv]
      rw [hΦ, LinearIsometryEquiv.mvfderiv_coe_sphere_unitSphereEquiv, e.symm_apply_apply]
  have hpres : ∀ u : sphere (0 : E) 1,
      TauCeti.Manifold.Orientation.IsOrientationPreservingAt
        o.sphereOrientation o'.sphereOrientation Φ u := fun u ↦ by
    let L : TangentSpace (𝓡 n) u ≃L[ℝ] TangentSpace (𝓡 n) (Φ u) :=
      (Φ.isLocalDiffeomorph u).mfderivToContinuousLinearEquiv (by simp)
    have hL : (L : TangentSpace (𝓡 n) u →L[ℝ] TangentSpace (𝓡 n) (Φ u)) =
        mfderiv (𝓡 n) (𝓡 n) Φ u :=
      (Φ.isLocalDiffeomorph u).mfderivToContinuousLinearEquiv_coe (by simp)
    let b := Module.finBasisOfFinrankEq ℝ (TangentSpace (𝓡 n) u) finrank_euclideanSpace_fin
    let b' := b.map L.toLinearEquiv
    have hbb' : ∀ i, mfderiv (𝓡 n) (𝓡 n) Φ u (b i) = b' i := fun i ↦ by
      rw [Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv]
      exact (DFunLike.congr_fun hL (b i)).symm
    rw [TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff_of_basis b b' hbb',
      o.orientation_eq_orientationAt_sphereOrientation_iff b,
      o'.orientation_eq_orientationAt_sphereOrientation_iff b']
    have hvol : o'.volumeForm (Fin.cons ((Φ u : sphere (0 : E') 1) : E')
        fun i ↦ mvfderiv (𝓡 n) ((↑) : sphere (0 : E') 1 → E') (Φ u) (b' i)) =
        o.volumeForm (Fin.cons (u : E)
          fun i ↦ mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) u (b i)) := by
      let vec : Fin (n + 1) → E :=
        Fin.cons (u : E) fun i ↦ mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) u (b i)
      have harg : (Fin.cons ((Φ u : sphere (0 : E') 1) : E') fun i ↦
          mvfderiv (𝓡 n) ((↑) : sphere (0 : E') 1 → E') (Φ u) (b' i)) =
          fun i ↦ e (vec i) := by
        ext i
        refine Fin.cases ?_ (fun i ↦ ?_) i
        · rw [Fin.cons_zero]
          dsimp only [vec]
          rw [Fin.cons_zero, LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply]
        · rw [Fin.cons_succ]
          dsimp only [vec]
          rw [Fin.cons_succ, ← hbb']
          have hΦ : (Φ : sphere (0 : E) 1 → sphere (0 : E') 1) = e.unitSphereEquiv := by
            rw [← Diffeomorph.coe_toEquiv, LinearIsometryEquiv.unitSphereDiffeomorph_toEquiv]
          rw [hΦ]
          exact LinearIsometryEquiv.mvfderiv_coe_sphere_unitSphereEquiv e u (b i)
      rw [harg, ← he, Orientation.volumeForm_map]
      congr 1
      ext i
      exact e.symm_apply_apply (vec i)
    rw [hvol]
  have hsupp : _root_.tsupport (α := (EuclideanSpace ℝ (Fin n)) [⋀^Fin n]→L[ℝ] ℝ)
      (o'.sphereVolumeForm.val : sphere (0 : E') 1 → _) ⊆ range ⇑Φ :=
    fun _ _ ↦ Φ.surjective _
  have hcov := Φ.toHomeomorph.isOpenEmbedding.integralTopForm_mpullback_of_isOrientationPreservingAt
    hpres hsupp
  rw [Diffeomorph.coe_toHomeomorph, hpull] at hcov
  exact hcov

/-- The total integral of `o.sphereVolumeForm` over the unit sphere of any oriented
three-dimensional real inner product space equals `4π`. -/
theorem integralTopForm_sphereVolumeForm_two
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 3)] (o : Orientation ℝ E (Fin 3)) :
    TauCeti.integralTopForm o.sphereOrientation o.sphereVolumeForm.val = 4 * Real.pi := by
  have hE : Module.finrank ℝ E = Fintype.card (Fin 3) := by
    simpa using (Fact.out : Module.finrank ℝ E = 3)
  have hR : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Fintype.card (Fin 3) :=
    finrank_euclideanSpace_fin
  let o₃ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation
  obtain ⟨e, he⟩ := exists_linearIsometryEquiv_map_eq hE hR o o₃
  exact (integralTopForm_sphereVolumeForm_eq_of_orientation_map o o₃ e he).trans
    Geometry.Manifold.integralTopForm_sphereVolumeForm_std_two

/-- The total integral of `o.sphereVolumeForm` over the unit circle of any oriented
two-dimensional real inner product space equals `2π`. -/
theorem integralTopForm_sphereVolumeForm_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2)] (o : Orientation ℝ E (Fin 2)) :
    TauCeti.integralTopForm o.sphereOrientation o.sphereVolumeForm.val = 2 * Real.pi := by
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hE : Module.finrank ℝ E = Fintype.card (Fin 2) := by
    simpa using (Fact.out : Module.finrank ℝ E = 2)
  have hC : Module.finrank ℝ ℂ = Fintype.card (Fin 2) := by simp
  obtain ⟨e, he⟩ := exists_linearIsometryEquiv_map_eq hE hC o Complex.orientation
  refine (integralTopForm_sphereVolumeForm_eq_of_orientation_map o Complex.orientation
    e he).trans ?_
  have hform_apply (z : Circle) (v : Fin 1 → TangentSpace (𝓡 1) z) :
      Complex.orientation.sphereVolumeForm.val z v = TauCeti.circleAngularForm z v := by
    have hsp : Complex.orientation.sphereVolumeForm.val (z : sphere (0 : ℂ) 1) v =
        Complex.orientation.volumeForm (Fin.cons (z : ℂ) fun i ↦
          mvfderiv (𝓡 1) ((↑) : sphere (0 : ℂ) 1 → ℂ) z (v i)) :=
      Orientation.sphereVolumeForm_apply Complex.orientation z v
    have hca : TauCeti.circleAngularForm z v =
        (z : ℂ).re * (mvfderiv (𝓡 1) (fun w : Circle ↦ (w : ℂ)) z (v 0)).im -
          (z : ℂ).im * (mvfderiv (𝓡 1) (fun w : Circle ↦ (w : ℂ)) z (v 0)).re := by
      rw [TauCeti.circleAngularForm_def, TauCeti.mpullback_apply]
      exact TauCeti.planeAngularForm_apply (z : ℂ) _
    rw [hsp, hca]
    have hcons : (Fin.cons (z : ℂ) fun i ↦
        mvfderiv (𝓡 1) ((↑) : sphere (0 : ℂ) 1 → ℂ) z (v i)) =
        ![(z : ℂ), mvfderiv (𝓡 1) (fun w : Circle ↦ (w : ℂ)) z (v 0)] := by
      ext i
      fin_cases i <;> rfl
    rw [hcons, ← Orientation.areaForm_to_volumeForm]
    simp only [Complex.areaForm, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hform : Complex.orientation.sphereVolumeForm.val = TauCeti.circleAngularForm := by
    funext z
    ext v
    exact hform_apply z v
  have hori : Complex.orientation.sphereOrientation = TauCeti.circleOrientation := by
    ext (z : sphere (0 : ℂ) 1)
    let c : Module.Basis (Fin 1) ℝ (TangentSpace (𝓡 1) z) := TauCeti.circleTangentBasis z
    have hc : c.orientation = Complex.orientation.sphereOrientation.orientationAt z :=
      TauCeti.orientation_circleTangentBasis z
    have hpos : 0 < TauCeti.circleAngularForm (z : Circle) c := by
      have h0 : Complex.orientation.sphereVolumeForm.val z c =
          TauCeti.circleAngularForm (z : Circle) c :=
        hform_apply z c
      rw [← h0, Orientation.sphereVolumeForm_apply]
      exact (Complex.orientation.orientation_eq_orientationAt_sphereOrientation_iff c).1 hc
    have hc2 : c.orientation = TauCeti.circleOrientation.orientationAt z :=
      (TauCeti.orientation_eq_orientationAt_circleOrientation_iff (z := (z : Circle)) c).2 hpos
    exact hc.symm.trans hc2
  rw [hori, hform]
  exact TauCeti.integralTopForm_circleOrientation_circleAngularForm

end Orientation

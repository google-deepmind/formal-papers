module

public import PaperLib.Geometry.Contact.GeneralizedContactProduct
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm

import all PaperLib.Geometry.Contact.GeneralizedContact
import PaperLib.Geometry.Manifold.CartanCalculus
import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Closed.CechClass
import TauCeti.Geometry.Manifold.DifferentialForm.Closed.CechDeRham
import TauCeti.Geometry.Manifold.DifferentialForm.Closed.ModPresheaf
import TauCeti.Geometry.Manifold.DifferentialForm.Closed.ShortExact
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Translate
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Geometry.Symplectic.Manifold.Flat
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Generalized Kähler Geometry and the Real Line Model

This module introduces:
1. The smooth canonical normal generalized almost contact metric structure on the real line
   `(𝓘(ℝ), ℝ)`: `lineAlmostGeneralizedContact`, `lineGeneralizedMetric`,
   `lineGeneralizedAlmostContactMetric`, and its normality proof
   `isNormal_lineAlmostGeneralizedContact`.
2. Smooth generalized Kähler structures (`IsGeneralizedKahler`, `GeneralizedKahlerStructure`),
   their induced smooth generalized metrics (`toGeneralizedMetricStructure`), invariance under
   closed `B`-field gauge transformations (`IsGeneralizedKahler.bFieldTransform`), and the
   symplectic-taming obstruction (`exists_isClosed_tames_of_isGeneralizedKahler_ofAlmostComplex`):
   whenever `(ofAlmostComplex J, 𝓙₂)` is generalized Kähler, the inverse of the anchor-cotangent
   map of `𝓙₂` defines a closed `2`-form taming `J`.

## Main declarations

- `PaperLib.GeneralizedContact.lineAlmostGeneralizedContact`,
  `PaperLib.GeneralizedContact.lineGeneralizedMetric`,
  `PaperLib.GeneralizedContact.lineGeneralizedAlmostContactMetric`,
  `PaperLib.GeneralizedContact.isNormal_lineAlmostGeneralizedContact`: smooth real line model.
- `PaperLib.GeneralizedContact.IsGeneralizedKahler`,
  `PaperLib.GeneralizedContact.GeneralizedKahlerStructure`,
  `PaperLib.GeneralizedContact.GeneralizedKahlerStructure.toGeneralizedMetricStructure`,
  `PaperLib.GeneralizedContact.IsGeneralizedKahler.bFieldTransform`: generalized Kähler pairs
  and gauge invariance.
- `PaperLib.GeneralizedContact.exists_isClosed_tames_of_isGeneralizedKahler_ofAlmostComplex`:
  existence of a closed `2`-form taming `J` when `(ofAlmostComplex J, 𝓙₂)` is generalized Kähler.

## References

* Janet Talvacchia, *CR structures, k-contact structures, and generalized Sasakian structures*,
  arXiv:2408.13835 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Manifold PaperLib TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold TensorProduct Topology

namespace PaperLib.GeneralizedContact

section PrivateBridge

private theorem lPlus_def' {V : Type*} [AddCommGroup V] [Module ℝ V]
    (𝓟 : LinearGeneralizedAlmostContact V) :
    𝓟.lPlus = Submodule.span ℂ {(1 : ℂ) ⊗ₜ[ℝ] 𝓟.ePlus} ⊔ 𝓟.eigOneZero := rfl

private theorem lMinus_def' {V : Type*} [AddCommGroup V] [Module ℝ V]
    (𝓟 : LinearGeneralizedAlmostContact V) :
    𝓟.lMinus = Submodule.span ℂ {(1 : ℂ) ⊗ₜ[ℝ] 𝓟.eMinus} ⊔ 𝓟.eigOneZero := rfl

private theorem evalAt_def' {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (s : ComplexGeneralizedSection I M) (x : M) :
    s.evalAt x =
      (1 : ℂ) ⊗ₜ[ℝ] (s.1.1 x, (SmoothForm.degreeOneEquiv s.1.2 x).toLinearMap) +
        Complex.I ⊗ₜ[ℝ] (s.2.1 x, (SmoothForm.degreeOneEquiv s.2.2 x).toLinearMap) := rfl

private theorem complexCourantBracket_def' {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (s₁ s₂ : ComplexGeneralizedSection I M) :
    complexCourantBracket s₁ s₂ =
      (courantBracket s₁.1 s₂.1 - courantBracket s₁.2 s₂.2,
        courantBracket s₁.1 s₂.2 + courantBracket s₁.2 s₂.1) := rfl

private theorem lineLinear_ePlus :
    lineLinearGeneralizedAlmostContact.ePlus = ((1 : ℝ), (0 : Module.Dual ℝ ℝ)) := rfl

private theorem lineLinear_eMinus :
    lineLinearGeneralizedAlmostContact.eMinus =
      ((0 : ℝ), (LinearMap.id : Module.Dual ℝ ℝ)) := rfl

end PrivateBridge

/-! ### Smooth Normal Generalized Almost Contact Metric Structure on `ℝ` -/

section RealLineModel

private def lineEPlusVec :
    Cₛ^∞⟮𝓘(ℝ); ℝ, (TangentSpace 𝓘(ℝ) : ℝ → Type _)⟯ :=
  ⟨fun _ : ℝ ↦ (1 : ℝ),
    (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (E := ℝ) (n := ∞)
      (V := fun _ : ℝ ↦ (1 : ℝ))).2 contDiff_const⟩

private lemma contMDiffAt_of_trivialReal {E' H' N : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace N] [ChartedSpace H' N] {b : N → ℝ} {f : N → ℝ} {p₀ : N}
    (hf : ContMDiffAt J (𝓘(ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : N ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial ℝ ℝ) (b p) (f p)) p₀) :
    ContMDiffAt J 𝓘(ℝ) ∞ f p₀ :=
  ((Bundle.TotalSpace.contMDiffAt_trivializationAt_snd (n := ∞) (TotalSpace.mk' ℝ
    (E := Bundle.Trivial ℝ ℝ) (b p₀) (f p₀))).comp p₀ hf).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by
      simp [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply])

/-- The canonical smooth generalized almost contact structure `(0, ∂_t, dt)` on `(𝓘(ℝ), ℝ)`. -/
def lineAlmostGeneralizedContact : AlmostGeneralizedContactStructure 𝓘(ℝ) ℝ where
  atPoint _ := lineLinearGeneralizedAlmostContact
  ePlusSection := (lineEPlusVec, 0)
  eMinusSection := (0, SmoothForm.realLineCoordForm)
  ePlus_eq x := Prod.ext rfl (LinearMap.ext fun t ↦ by
    change lineLinearGeneralizedAlmostContact.ePlus.2 t =
      (SmoothForm.degreeOneEquiv (0 : SmoothForm 𝓘(ℝ) ℝ ℝ 1) x) t
    rw [lineLinear_ePlus, map_zero]
    rfl)
  eMinus_eq x := Prod.ext rfl (LinearMap.ext fun t ↦ by
    change lineLinearGeneralizedAlmostContact.eMinus.2 t =
      (SmoothForm.degreeOneEquiv SmoothForm.realLineCoordForm x) t
    rw [lineLinear_eMinus, SmoothForm.degreeOneEquiv_apply_apply_vec,
      SmoothForm.realLineCoordForm_apply]
    rfl)
  contMDiff_toEndomorphism := by
    rw [TauCeti.contMDiff_hom_bundle_iff]
    intro q
    refine ((contMDiff_zeroSection ℝ (GeneralizedTangentFiber 𝓘(ℝ) ℝ) q.proj).comp q
      (contMDiff_proj _).contMDiffAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r ↦ TotalSpace.ext rfl (heq_of_eq ?_))
    refine Prod.ext rfl (ContinuousLinearMap.ext fun _ ↦ rfl)

@[simp]
theorem lineAlmostGeneralizedContact_atPoint (x : ℝ) :
    lineAlmostGeneralizedContact.atPoint x = lineLinearGeneralizedAlmostContact := by rfl

@[simp]
theorem lineAlmostGeneralizedContact_ePlusSection_fst (x : ℝ) :
    lineAlmostGeneralizedContact.ePlusSection.1 x = (1 : ℝ) := by rfl

@[simp]
theorem lineAlmostGeneralizedContact_ePlusSection_snd :
    lineAlmostGeneralizedContact.ePlusSection.2 = (0 : SmoothForm 𝓘(ℝ) ℝ ℝ 1) := by rfl

@[simp]
theorem lineAlmostGeneralizedContact_eMinusSection_fst :
    lineAlmostGeneralizedContact.eMinusSection.1 =
      (0 : Cₛ^∞⟮𝓘(ℝ); ℝ, (TangentSpace 𝓘(ℝ) : ℝ → Type _)⟯) := by rfl

@[simp]
theorem lineAlmostGeneralizedContact_eMinusSection_snd :
    lineAlmostGeneralizedContact.eMinusSection.2 = SmoothForm.realLineCoordForm := by rfl

/-- The canonical smooth generalized metric `(t, α) ↦ (α(1), t • dt)` on `(𝓘(ℝ), ℝ)`. -/
def lineGeneralizedMetric : GeneralizedMetricStructure 𝓘(ℝ) ℝ where
  atPoint _ := lineLinearGeneralizedMetric
  contMDiff_toEndomorphism := by
    rw [TauCeti.contMDiff_hom_bundle_iff]
    intro q
    let TI := 𝓘(ℝ).prod 𝓘(ℝ, ℝ × (ℝ →L[ℝ] ℝ))
    let Tot := TotalSpace (ℝ × (ℝ →L[ℝ] ℝ)) (GeneralizedTangentFiber 𝓘(ℝ) ℝ)
    have hq : ContMDiffAt TI (𝓘(ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun r : Tot ↦ TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ)) r.proj r.snd.1) q ∧
        ContMDiffAt TI (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) ∞
        (fun r : Tot ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ)
          (E := CotangentFiber 𝓘(ℝ) ℝ) r.proj r.snd.2) q :=
      (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace 𝓘(ℝ))
        (E₂ := CotangentFiber 𝓘(ℝ) ℝ)).mp contMDiffAt_id
    have hproj : ContMDiffAt TI 𝓘(ℝ) ∞ (fun r : Tot ↦ r.proj) q :=
      (contMDiff_proj _).contMDiffAt
    have he1 : ContMDiffAt TI (𝓘(ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun r : Tot ↦ TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ)) r.proj (lineEPlusVec r.proj)) q :=
      (lineEPlusVec.contMDiff q.proj).comp q hproj
    have hs1 : ContMDiffAt TI 𝓘(ℝ) ∞ (fun r : Tot ↦ r.snd.2 (lineEPlusVec r.proj)) q :=
      contMDiffAt_of_trivialReal (hq.2.clm_bundle_apply he1)
    have htan : ContMDiffAt TI (𝓘(ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun r : Tot ↦ TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ)) r.proj (r.snd.2 1 : ℝ)) q := by
      refine (hs1.smul_totalSpace he1).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r ↦ TotalSpace.ext rfl (heq_of_eq ?_))
      change r.snd.2 (1 : ℝ) = r.snd.2 (1 : ℝ) • (1 : ℝ)
      rw [smul_eq_mul, mul_one]
    have hdt : ContMDiffAt TI (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) ∞
        (fun r : Tot ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ) (E := CotangentFiber 𝓘(ℝ) ℝ) r.proj
          (SmoothForm.degreeOneEquiv SmoothForm.realLineCoordForm r.proj)) q :=
      ((SmoothForm.degreeOneEquiv SmoothForm.realLineCoordForm).contMDiff q.proj).comp q hproj
    have hs2_raw : ContMDiffAt TI (𝓘(ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun r : Tot ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial ℝ ℝ) r.proj
          (SmoothForm.degreeOneEquiv SmoothForm.realLineCoordForm r.proj r.snd.1)) q :=
      hdt.clm_bundle_apply hq.1
    have hs2 : ContMDiffAt TI 𝓘(ℝ) ∞ (fun r : Tot ↦ (r.snd.1 : ℝ)) q := by
      refine (contMDiffAt_of_trivialReal hs2_raw).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r ↦ ?_)
      exact ((SmoothForm.degreeOneEquiv_apply_apply_vec SmoothForm.realLineCoordForm r.proj
        r.snd.1).trans (SmoothForm.realLineCoordForm_apply r.proj ![r.snd.1])).symm
    have hcot : ContMDiffAt TI (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) ∞
        (fun r : Tot ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ) (E := CotangentFiber 𝓘(ℝ) ℝ) r.proj
          ((show ℝ from r.snd.1) • SmoothForm.degreeOneEquiv SmoothForm.realLineCoordForm r.proj))
        q :=
      hs2.smul_totalSpace hdt
    have hprod : ContMDiffAt TI (𝓘(ℝ).prod 𝓘(ℝ, ℝ × (ℝ →L[ℝ] ℝ))) ∞
        (fun r : Tot ↦ TotalSpace.mk' (ℝ × (ℝ →L[ℝ] ℝ))
          (E := GeneralizedTangentFiber 𝓘(ℝ) ℝ) r.proj
          ((r.snd.2 (1 : ℝ) : ℝ),
            ((show ℝ from r.snd.1) •
              SmoothForm.degreeOneEquiv SmoothForm.realLineCoordForm r.proj))) q :=
      (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace 𝓘(ℝ))
        (E₂ := CotangentFiber 𝓘(ℝ) ℝ)).mpr ⟨htan, hcot⟩
    refine hprod.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r ↦ TotalSpace.ext rfl (heq_of_eq ?_))
    refine Prod.ext rfl (ContinuousLinearMap.ext fun t ↦ ?_)
    have hsm : ((show ℝ from r.snd.1) •
        SmoothForm.degreeOneEquiv SmoothForm.realLineCoordForm r.proj) t =
        (show ℝ from r.snd.1) *
          (SmoothForm.degreeOneEquiv SmoothForm.realLineCoordForm r.proj t) := by
      rw [smul_apply, smul_eq_mul]
    rw [hsm, SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.realLineCoordForm_apply]
    rfl

/-- The canonical smooth generalized almost contact metric structure on `(𝓘(ℝ), ℝ)`. -/
def lineGeneralizedAlmostContactMetric : GeneralizedAlmostContactMetric 𝓘(ℝ) ℝ where
  toAlmostGeneralizedContactStructure := lineAlmostGeneralizedContact
  metric := lineGeneralizedMetric
  compatible _ := compatible_lineLinearGeneralized

private lemma mem_lPlus_line_iff (x : ℝ)
    (z : ℂ ⊗[ℝ] (TangentSpace 𝓘(ℝ) x × Module.Dual ℝ (TangentSpace 𝓘(ℝ) x))) :
    z ∈ (lineAlmostGeneralizedContact.atPoint x).lPlus ↔
      ∃ c : ℂ, z = c • ((1 : ℂ) ⊗ₜ[ℝ] ((1 : TangentSpace 𝓘(ℝ) x),
        (0 : Module.Dual ℝ (TangentSpace 𝓘(ℝ) x)))) := by
  constructor
  · intro hz
    rw [lPlus_def', Submodule.mem_sup] at hz
    rcases hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    rw [Submodule.mem_span_singleton] at hz₁
    rcases hz₁ with ⟨c, rfl⟩
    obtain ⟨u, hu, hz₂eq⟩ := ((lineAlmostGeneralizedContact.atPoint x).mem_eigOneZero_iff_exists
      _).mp hz₂
    have hu0 : u = 0 := by
      rw [LinearGeneralizedAlmostContact.mem_kerPair_iff] at hu
      have hu1 : u.2 (1 : ℝ) = 0 := by
        have h1 : generalizedPairing ((1 : ℝ), (0 : Module.Dual ℝ ℝ)) ((u.1 : ℝ), u.2) = 0 :=
          hu.1
        rw [generalizedPairing_apply, LinearMap.zero_apply, zero_add] at h1
        exact h1
      have hu2 : (show ℝ from u.1) = 0 := by
        have h2 : generalizedPairing ((0 : ℝ), (LinearMap.id : Module.Dual ℝ ℝ))
            ((u.1 : ℝ), u.2) = 0 := hu.2
        rw [generalizedPairing_apply, map_zero, add_zero, LinearMap.id_apply] at h2
        exact h2
      refine Prod.ext hu2 (LinearMap.ext fun t ↦ ?_)
      let oneT : TangentSpace 𝓘(ℝ) x := (1 : ℝ)
      have hts : (show ℝ from t) • oneT = t := by
        change (show ℝ from t) * (1 : ℝ) = show ℝ from t
        rw [mul_one]
      have hu1' : u.2 oneT = 0 := hu1
      change u.2 t = 0
      rw [← hts, map_smul, hu1', smul_zero]
    simp only [hu0, map_zero, TensorProduct.tmul_zero, sub_zero] at hz₂eq
    rw [hz₂eq, add_zero]
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    rw [lPlus_def']
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)

private lemma mem_lMinus_line_iff (x : ℝ)
    (z : ℂ ⊗[ℝ] (TangentSpace 𝓘(ℝ) x × Module.Dual ℝ (TangentSpace 𝓘(ℝ) x))) :
    z ∈ (lineAlmostGeneralizedContact.atPoint x).lMinus ↔
      ∃ c : ℂ, z = c • ((1 : ℂ) ⊗ₜ[ℝ] ((0 : TangentSpace 𝓘(ℝ) x),
        (LinearMap.id : Module.Dual ℝ (TangentSpace 𝓘(ℝ) x)))) := by
  constructor
  · intro hz
    rw [lMinus_def', Submodule.mem_sup] at hz
    rcases hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    rw [Submodule.mem_span_singleton] at hz₁
    rcases hz₁ with ⟨c, rfl⟩
    obtain ⟨u, hu, hz₂eq⟩ := ((lineAlmostGeneralizedContact.atPoint x).mem_eigOneZero_iff_exists
      _).mp hz₂
    have hu0 : u = 0 := by
      rw [LinearGeneralizedAlmostContact.mem_kerPair_iff] at hu
      have hu1 : u.2 (1 : ℝ) = 0 := by
        have h1 : generalizedPairing ((1 : ℝ), (0 : Module.Dual ℝ ℝ)) ((u.1 : ℝ), u.2) = 0 :=
          hu.1
        rw [generalizedPairing_apply, LinearMap.zero_apply, zero_add] at h1
        exact h1
      have hu2 : (show ℝ from u.1) = 0 := by
        have h2 : generalizedPairing ((0 : ℝ), (LinearMap.id : Module.Dual ℝ ℝ))
            ((u.1 : ℝ), u.2) = 0 := hu.2
        rw [generalizedPairing_apply, map_zero, add_zero, LinearMap.id_apply] at h2
        exact h2
      refine Prod.ext hu2 (LinearMap.ext fun t ↦ ?_)
      let oneT : TangentSpace 𝓘(ℝ) x := (1 : ℝ)
      have hts : (show ℝ from t) • oneT = t := by
        change (show ℝ from t) * (1 : ℝ) = show ℝ from t
        rw [mul_one]
      have hu1' : u.2 oneT = 0 := hu1
      change u.2 t = 0
      rw [← hts, map_smul, hu1', smul_zero]
    simp only [hu0, map_zero, TensorProduct.tmul_zero, sub_zero] at hz₂eq
    rw [hz₂eq, add_zero]
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    rw [lMinus_def']
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)

private lemma courantBracket_line_ePlus_eMinus_eq_zero :
    courantBracket lineAlmostGeneralizedContact.ePlusSection
      lineAlmostGeneralizedContact.eMinusSection = 0 := by
  have hp : courantPairing lineAlmostGeneralizedContact.ePlusSection
      lineAlmostGeneralizedContact.eMinusSection = 1 := by
    ext y
    simp [courantPairing_apply, SmoothForm.realLineCoordForm_apply,
      lineAlmostGeneralizedContact_ePlusSection_fst]
  have h1 : mextDerivₗ 𝓘(ℝ) 0 (SmoothForm.ofFunction (1 : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯)) = 0 :=
    SmoothForm.degreeOneEquiv.injective (by
      refine ContMDiffSection.ext fun y ↦ ContinuousLinearMap.ext fun v ↦ ?_
      rw [map_zero, ContMDiffSection.coe_zero, Pi.zero_apply,
        zero_apply, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction]
      change mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun _ : ℝ ↦ (1 : ℝ)) y v = 0
      simp)
  have hint : SmoothForm.realLineCoordForm.interior lineEPlusVec =
      SmoothForm.ofFunction (1 : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯) := by
    refine SmoothBundleForm.ext fun y v ↦ ?_
    rw [SmoothForm.interior_apply, SmoothForm.realLineCoordForm_apply, Subsingleton.elim v 0]
    change (1 : ℝ) = (SmoothForm.ofFunction (1 : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯)).val y 0
    rw [congrFun (SmoothForm.ofFunction_apply_zero (1 : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯)) y]
    rfl
  have hlift_fst : (courantDiffLift (I := 𝓘(ℝ)) (1 : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯)).1 = 0 := by
    rw [courantDiffLift_def]
  have hlift_snd : (courantDiffLift (I := 𝓘(ℝ)) (1 : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯)).2 = 0 := by
    rw [courantDiffLift_def, h1]
  refine Prod.ext ?_ ?_
  · rw [courantBracket_def, hp, Prod.fst_sub, Prod.smul_fst, hlift_fst, smul_zero, sub_zero,
      dorfmanBracket_def, twistedDorfmanBracket_fst]
    ext y
    rw [LieAlgebroid.tangent_bracket_apply]
    have hp1 : (⇑lineAlmostGeneralizedContact.ePlusSection.1 : ℝ → ℝ) = fun _ ↦ (1 : ℝ) :=
      funext lineAlmostGeneralizedContact_ePlusSection_fst
    have hp2 : (⇑lineAlmostGeneralizedContact.eMinusSection.1 : ℝ → ℝ) = fun _ ↦ (0 : ℝ) := by
      rw [lineAlmostGeneralizedContact_eMinusSection_fst]; rfl
    change mlieBracket 𝓘(ℝ) (⇑lineAlmostGeneralizedContact.ePlusSection.1)
      (⇑lineAlmostGeneralizedContact.eMinusSection.1) y = (0 : ℝ)
    rw [hp1, hp2]
    exact VectorField.mlieBracket_const_model_space (𝕜 := ℝ) (F := ℝ) (1 : ℝ) (0 : ℝ) y
  · have hdorf : (dorfmanBracket lineAlmostGeneralizedContact.ePlusSection
        lineAlmostGeneralizedContact.eMinusSection).2 = 0 := by
      have h1' : lineAlmostGeneralizedContact.ePlusSection.1 = lineEPlusVec := rfl
      rw [dorfmanBracket_def]
      simp only [twistedDorfmanBracket_snd,
        lineAlmostGeneralizedContact_ePlusSection_snd,
        lineAlmostGeneralizedContact_eMinusSection_fst,
        lineAlmostGeneralizedContact_eMinusSection_snd, h1',
        SmoothForm.interior_zero, SmoothForm.interior_zero_field, map_zero, sub_zero,
        add_zero, SmoothForm.lieDeriv_eq_interior_mextDeriv_add,
        (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mp SmoothForm.isClosed_realLineCoordForm]
      rw [zero_add]
      change mextDerivₗ 𝓘(ℝ) 0 (SmoothForm.realLineCoordForm.interior lineEPlusVec) = 0
      rw [hint, h1]
    rw [courantBracket_def, hp, Prod.snd_sub, Prod.smul_snd, hlift_snd, hdorf]
    refine SmoothBundleForm.ext fun y v ↦ ?_
    change (0 : ℝ) - (2⁻¹ : ℝ) * (0 : ℝ) = (0 : ℝ)
    ring

/-- `lineAlmostGeneralizedContact` on `(𝓘(ℝ), ℝ)` is normal. -/
theorem isNormal_lineAlmostGeneralizedContact : lineAlmostGeneralizedContact.IsNormal := by
  rw [AlmostGeneralizedContactStructure.isNormal_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro s₁ s₂ hs₁ hs₂ x
    have hform (s : ComplexGeneralizedSection 𝓘(ℝ) ℝ)
        (hs : ∀ y, s.evalAt y ∈ (lineAlmostGeneralizedContact.atPoint y).lPlus) :
        s.1.2 = 0 ∧ s.2.2 = 0 := by
      have hpt (y : ℝ) : s.1.2.val y = 0 ∧ s.2.2.val y = 0 := by
        obtain ⟨c, hc⟩ := (mem_lPlus_line_iff y _).mp (hs y)
        rw [evalAt_def'] at hc
        have hre := congrArg (fun z ↦ (TauCeti.realPart _ z).2) hc
        have him := congrArg (fun z ↦ (TauCeti.imaginaryPart _ z).2) hc
        simp only [map_add, TauCeti.realPart_smul, TauCeti.imaginaryPart_smul,
          TauCeti.realPart_tmul, TauCeti.imaginaryPart_tmul, Complex.one_re, Complex.one_im,
          Complex.I_re, Complex.I_im, one_smul, zero_smul, add_zero, zero_add, smul_zero]
          at hre him
        refine ⟨ContinuousAlternatingMap.ext fun v ↦ ?_, ContinuousAlternatingMap.ext fun v ↦ ?_⟩
        · have hv : v = ![v 0] := by ext i; fin_cases i; rfl
          have h0 := LinearMap.congr_fun hre (v 0)
          rw [hv]; simpa [SmoothForm.degreeOneEquiv_apply_apply_vec] using h0
        · have hv : v = ![v 0] := by ext i; fin_cases i; rfl
          have h0 := LinearMap.congr_fun him (v 0)
          rw [hv]; simpa [SmoothForm.degreeOneEquiv_apply_apply_vec] using h0
      exact ⟨SmoothBundleForm.ext fun y _ ↦ by rw [(hpt y).1]; rfl,
        SmoothBundleForm.ext fun y _ ↦ by rw [(hpt y).2]; rfl⟩
    have hz (a b : GeneralizedTangentSection 𝓘(ℝ) ℝ) (ha : a.2 = 0) (hb : b.2 = 0) :
        (courantBracket a b).2 = 0 := by
      have hp : courantPairing a b = 0 := by
        ext y; simp [courantPairing_apply, ha, hb]
      have hd : courantDiffLift (I := 𝓘(ℝ)) (0 : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯) = 0 := by
        rw [courantDiffLift_def, show SmoothForm.ofFunction (0 : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯) = 0 from by
          rw [← SmoothForm.ofFunctionLinearMap_apply, map_zero], map_zero]; rfl
      rw [courantBracket_def, hp, hd, smul_zero, sub_zero, dorfmanBracket_def]
      simp [twistedDorfmanBracket_snd, ha, hb]
    obtain ⟨h11, h12⟩ := hform s₁ hs₁
    obtain ⟨h21, h22⟩ := hform s₂ hs₂
    have hb1 : (complexCourantBracket s₁ s₂).1.2 = 0 := by
      rw [complexCourantBracket_def']
      change (courantBracket s₁.1 s₂.1 - courantBracket s₁.2 s₂.2).2 = 0
      rw [Prod.snd_sub, hz s₁.1 s₂.1 h11 h21, hz s₁.2 s₂.2 h12 h22, sub_zero]
    have hb2 : (complexCourantBracket s₁ s₂).2.2 = 0 := by
      rw [complexCourantBracket_def']
      change (courantBracket s₁.1 s₂.2 + courantBracket s₁.2 s₂.1).2 = 0
      rw [Prod.snd_add, hz s₁.1 s₂.2 h11 h22, hz s₁.2 s₂.1 h12 h21, add_zero]
    rw [mem_lPlus_line_iff x]
    let a : ℝ := (complexCourantBracket s₁ s₂).1.1 x
    let b : ℝ := (complexCourantBracket s₁ s₂).2.1 x
    refine ⟨(a : ℂ) + Complex.I * (b : ℂ), ?_⟩
    rw [evalAt_def']
    have hdeg1 : (SmoothForm.degreeOneEquiv (complexCourantBracket s₁ s₂).1.2 x).toLinearMap =
        0 := by
      rw [hb1, map_zero, ContMDiffSection.coe_zero, Pi.zero_apply,
        ContinuousLinearMap.toLinearMap_zero]
    have hdeg2 : (SmoothForm.degreeOneEquiv (complexCourantBracket s₁ s₂).2.2 x).toLinearMap =
        0 := by
      rw [hb2, map_zero, ContMDiffSection.coe_zero, Pi.zero_apply,
        ContinuousLinearMap.toLinearMap_zero]
    rw [hdeg1, hdeg2]
    apply TauCeti.complexification_ext
    · simp only [map_add, TauCeti.realPart_smul, TauCeti.realPart_tmul,
        TauCeti.imaginaryPart_tmul, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, one_smul, zero_smul, add_zero, sub_zero,
        zero_mul, mul_zero, Prod.smul_mk, smul_zero]
      exact Prod.ext (by change a = a • (1 : ℝ); rw [smul_eq_mul, mul_one]) rfl
    · simp only [map_add, TauCeti.imaginaryPart_smul, TauCeti.realPart_tmul,
        TauCeti.imaginaryPart_tmul, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, one_smul, zero_smul, zero_add,
        one_mul, zero_mul, Prod.smul_mk, smul_zero]
      exact Prod.ext (by change b = b • (1 : ℝ); rw [smul_eq_mul, mul_one]) rfl
  · intro s₁ s₂ hs₁ hs₂ x
    have hvec (s : ComplexGeneralizedSection 𝓘(ℝ) ℝ)
        (hs : ∀ y, s.evalAt y ∈ (lineAlmostGeneralizedContact.atPoint y).lMinus) :
        s.1.1 = 0 ∧ s.2.1 = 0 := by
      have hpt (y : ℝ) : s.1.1 y = 0 ∧ s.2.1 y = 0 := by
        obtain ⟨c, hc⟩ := (mem_lMinus_line_iff y _).mp (hs y)
        rw [evalAt_def'] at hc
        let e₀ : TangentSpace 𝓘(ℝ) y × Module.Dual ℝ (TangentSpace 𝓘(ℝ) y) :=
          ((0 : ℝ), (LinearMap.id : Module.Dual ℝ ℝ))
        have hc' : (1 : ℂ) ⊗ₜ[ℝ] (s.1.1 y, (SmoothForm.degreeOneEquiv s.1.2 y).toLinearMap) +
            Complex.I ⊗ₜ[ℝ] (s.2.1 y, (SmoothForm.degreeOneEquiv s.2.2 y).toLinearMap) =
          c • ((1 : ℂ) ⊗ₜ[ℝ] e₀) := hc
        have hre := congrArg (TauCeti.realPart
          (TangentSpace 𝓘(ℝ) y × Module.Dual ℝ (TangentSpace 𝓘(ℝ) y))) hc'
        have him := congrArg (TauCeti.imaginaryPart
          (TangentSpace 𝓘(ℝ) y × Module.Dual ℝ (TangentSpace 𝓘(ℝ) y))) hc'
        rw [map_add, TauCeti.realPart_tmul, TauCeti.realPart_tmul, Complex.one_re,
          Complex.I_re, one_smul, zero_smul, add_zero, TauCeti.realPart_smul,
          TauCeti.realPart_tmul, TauCeti.imaginaryPart_tmul, Complex.one_re, Complex.one_im,
          one_smul, zero_smul, smul_zero, sub_zero] at hre
        rw [map_add, TauCeti.imaginaryPart_tmul, TauCeti.imaginaryPart_tmul, Complex.one_im,
          Complex.I_im, zero_smul, one_smul, zero_add, TauCeti.imaginaryPart_smul,
          TauCeti.imaginaryPart_tmul, TauCeti.realPart_tmul, Complex.one_im, Complex.one_re,
          zero_smul, smul_zero, one_smul, zero_add] at him
        have hre_fst : s.1.1 y = 0 := by
          have h := congrArg Prod.fst hre
          dsimp only [e₀] at h
          change s.1.1 y = c.re * (0 : ℝ) at h
          rwa [mul_zero] at h
        have him_fst : s.2.1 y = 0 := by
          have h := congrArg Prod.fst him
          dsimp only [e₀] at h
          change s.2.1 y = c.im * (0 : ℝ) at h
          rwa [mul_zero] at h
        exact ⟨hre_fst, him_fst⟩
      exact ⟨ContMDiffSection.ext fun y ↦ (hpt y).1, ContMDiffSection.ext fun y ↦ (hpt y).2⟩
    have hz (a b : GeneralizedTangentSection 𝓘(ℝ) ℝ) (ha : a.1 = 0) (hb : b.1 = 0) :
        courantBracket a b = 0 := by
      have ha0 (y : ℝ) : a.1 y = 0 := by rw [ha]; rfl
      have hb0 (y : ℝ) : b.1 y = 0 := by rw [hb]; rfl
      have hp : courantPairing a b = 0 := by
        ext y
        simp only [courantPairing_apply, ha0, hb0, ContMDiffMap.coe_zero, Pi.zero_apply]
        rw [(a.2.val y).map_coord_zero 0 rfl, (b.2.val y).map_coord_zero 0 rfl, add_zero]
      have hd : courantDiffLift (I := 𝓘(ℝ)) (0 : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯) = 0 := by
        rw [courantDiffLift_def, show SmoothForm.ofFunction (0 : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯) = 0 from by
          rw [← SmoothForm.ofFunctionLinearMap_apply, map_zero], map_zero]; rfl
      rw [courantBracket_def, hp, hd, smul_zero, sub_zero, dorfmanBracket_def]
      refine Prod.ext (by ext y; simp [ha, hb]) ?_
      simp [twistedDorfmanBracket_snd, ha, hb, SmoothForm.lieDeriv_zero_field,
        SmoothForm.interior_zero_field]
    obtain ⟨h11, h12⟩ := hvec s₁ hs₁
    obtain ⟨h21, h22⟩ := hvec s₂ hs₂
    have hb0 : complexCourantBracket s₁ s₂ = 0 := by
      rw [complexCourantBracket_def']
      exact Prod.ext
        (by dsimp only; rw [hz s₁.1 s₂.1 h11 h21, hz s₁.2 s₂.2 h12 h22, sub_zero]; rfl)
        (by dsimp only; rw [hz s₁.1 s₂.2 h11 h22, hz s₁.2 s₂.1 h12 h21, add_zero]; rfl)
    rw [hb0, mem_lMinus_line_iff x]
    refine ⟨0, ?_⟩
    simp only [evalAt_def', Prod.fst_zero, Prod.snd_zero, ContMDiffSection.coe_zero, Pi.zero_apply,
      map_zero, ContinuousLinearMap.toLinearMap_zero, Prod.mk_zero_zero, TensorProduct.tmul_zero,
      add_zero, zero_smul]
    rfl
  · exact courantBracket_line_ePlus_eMinus_eq_zero

end RealLineModel

/-! ### Smooth Generalized Kähler Structures and Symplectic Taming Obstruction -/

section GeneralizedKahler

/-- A pair `(𝓙₁, 𝓙₂)` of smooth almost generalized complex structures on `M` is
**generalized Kähler** if both `𝓙₁` and `𝓙₂` are Courant integrable, they commute pointwise,
and `G = -𝓙₁ ∘ 𝓙₂` is positive definite for `generalizedPairing`. -/
def IsGeneralizedKahler {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (𝓙₁ 𝓙₂ : PaperLib.AlmostGeneralizedComplexStructure I M) : Prop :=
  IsIntegrableGeneralizedComplex 𝓙₁ ∧
    IsIntegrableGeneralizedComplex 𝓙₂ ∧
    (∀ (x : M) (u : TangentSpace I x × Module.Dual ℝ (TangentSpace I x)),
      𝓙₁.atPoint x (𝓙₂.atPoint x u) = 𝓙₂.atPoint x (𝓙₁.atPoint x u)) ∧
    ∀ (x : M) (u : TangentSpace I x × Module.Dual ℝ (TangentSpace I x)),
      u ≠ 0 → 0 < generalizedPairing (-(𝓙₁.atPoint x (𝓙₂.atPoint x u))) u

/-- Characterization of `IsGeneralizedKahler`. -/
@[grind =]
theorem isGeneralizedKahler_iff {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (𝓙₁ 𝓙₂ : PaperLib.AlmostGeneralizedComplexStructure I M) :
    IsGeneralizedKahler 𝓙₁ 𝓙₂ ↔
      IsIntegrableGeneralizedComplex 𝓙₁ ∧
        IsIntegrableGeneralizedComplex 𝓙₂ ∧
        (∀ (x : M) (u : TangentSpace I x × Module.Dual ℝ (TangentSpace I x)),
          𝓙₁.atPoint x (𝓙₂.atPoint x u) = 𝓙₂.atPoint x (𝓙₁.atPoint x u)) ∧
        ∀ (x : M) (u : TangentSpace I x × Module.Dual ℝ (TangentSpace I x)),
          u ≠ 0 → 0 < generalizedPairing (-(𝓙₁.atPoint x (𝓙₂.atPoint x u))) u :=
  Iff.rfl

/-- A bundled smooth generalized Kähler structure `(𝓙₁, 𝓙₂)` on `M`. -/
structure GeneralizedKahlerStructure {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] where
  /-- First generalized complex structure `𝓙₁`. -/
  j1 : PaperLib.AlmostGeneralizedComplexStructure I M
  /-- Second generalized complex structure `𝓙₂`. -/
  j2 : PaperLib.AlmostGeneralizedComplexStructure I M
  /-- Generalized Kähler compatibility (integrability, commutativity, positivity of `-𝓙₁ 𝓙₂`). -/
  isGeneralizedKahler : IsGeneralizedKahler j1 j2

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The smooth generalized metric `G = -𝓙₁ 𝓙₂` induced by a generalized Kähler structure. -/
def GeneralizedKahlerStructure.toGeneralizedMetricStructure
    (K : GeneralizedKahlerStructure I M) : GeneralizedMetricStructure I M where
  atPoint x :=
    { toLinearMap := -((K.j1.atPoint x).toLinearMap.comp (K.j2.atPoint x).toLinearMap)
      symm_pairing u v := by
        have hcomm := K.isGeneralizedKahler.2.2.1
        have h1 := (K.j1.atPoint x).skew_pairing ((K.j2.atPoint x) u) v
        have h2 := (K.j2.atPoint x).skew_pairing u ((K.j1.atPoint x) v)
        change generalizedPairing ((K.j1.atPoint x) ((K.j2.atPoint x) u)) v +
          generalizedPairing ((K.j2.atPoint x) u) ((K.j1.atPoint x) v) = 0 at h1
        change generalizedPairing ((K.j2.atPoint x) u) ((K.j1.atPoint x) v) +
          generalizedPairing u ((K.j2.atPoint x) ((K.j1.atPoint x) v)) = 0 at h2
        simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg]
        change -(generalizedPairing ((K.j1.atPoint x) ((K.j2.atPoint x) u)) v) =
          -(generalizedPairing u ((K.j1.atPoint x) ((K.j2.atPoint x) v)))
        rw [hcomm x v]
        linarith
      sq_eq_id u := by
        have hcomm := K.isGeneralizedKahler.2.2.1
        simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, neg_neg]
        change (K.j1.atPoint x) ((K.j2.atPoint x) ((K.j1.atPoint x) ((K.j2.atPoint x) u))) = u
        rw [hcomm x u, (K.j2.atPoint x).apply_apply, map_neg,
          (K.j1.atPoint x).apply_apply, neg_neg]
      pos_def u hu := by
        simpa using K.isGeneralizedKahler.2.2.2 x u hu }
  contMDiff_toEndomorphism := by
    have hcomp :=
      (K.j1.contMDiff_toEndomorphism.clm_bundle_comp K.j2.contMDiff_toEndomorphism).clm_bundle_neg
    refine hcomp.congr fun x ↦ TotalSpace.ext rfl (heq_of_eq ?_)
    refine ContinuousLinearMap.ext fun u ↦ ?_
    rfl

/-- Closed `B`-field gauge transformations preserve `IsGeneralizedKahler`. -/
theorem IsGeneralizedKahler.bFieldTransform {B : SmoothTwoForm I M} (hB : B.IsClosed)
    {𝓙₁ 𝓙₂ : PaperLib.AlmostGeneralizedComplexStructure I M}
    (h : IsGeneralizedKahler 𝓙₁ 𝓙₂) :
    IsGeneralizedKahler (𝓙₁.bFieldTransform B) (𝓙₂.bFieldTransform B) := by
  refine ⟨h.1.bFieldTransform hB, h.2.1.bFieldTransform hB, fun x u ↦ ?_, fun x u hu ↦ ?_⟩
  · have h1 (w) : linearBFieldGauge (-B.bilinFormAt x) (linearBFieldGauge (B.bilinFormAt x) w) =
        w := by simp
    simp only [AlmostGeneralizedComplexStructure.atPoint_bFieldTransform,
      LinearGeneralizedComplexStructure.bFieldTransform_apply, h1, h.2.2.1 x]
  · have h1 (w) : linearBFieldGauge (-B.bilinFormAt x) (linearBFieldGauge (B.bilinFormAt x) w) =
        w := by simp
    have hne : linearBFieldGauge (-B.bilinFormAt x) u ≠ 0 := fun h0 ↦ hu <| by
      have h2 := congrArg (linearBFieldGauge (B.bilinFormAt x)) h0
      rw [map_zero] at h2
      simpa using h2
    have hG : -(𝓙₁.bFieldTransform B |>.atPoint x)
          ((𝓙₂.bFieldTransform B |>.atPoint x) u) =
        linearBFieldGauge (B.bilinFormAt x)
          (-(𝓙₁.atPoint x (𝓙₂.atPoint x (linearBFieldGauge (-B.bilinFormAt x) u)))) := by
      simp only [AlmostGeneralizedComplexStructure.atPoint_bFieldTransform,
        LinearGeneralizedComplexStructure.bFieldTransform_apply, h1, map_neg]
    have adj : generalizedPairing (linearBFieldGauge (B.bilinFormAt x)
        (-(𝓙₁.atPoint x (𝓙₂.atPoint x (linearBFieldGauge (-B.bilinFormAt x) u))))) u =
        generalizedPairing (-(𝓙₁.atPoint x (𝓙₂.atPoint x (linearBFieldGauge (-B.bilinFormAt x) u))))
          (linearBFieldGauge (-B.bilinFormAt x) u) := by
      have hy : linearBFieldGauge (B.bilinFormAt x) (linearBFieldGauge (-B.bilinFormAt x) u) =
          u := by simp
      conv_lhs => rhs; rw [← hy]
      rw [generalizedPairing_linearBFieldGauge (SmoothForm.isAlt_bilinFormAt B x)]
    rw [hG, adj]
    exact h.2.2.2 x _ hne

omit [FiniteDimensional ℝ E] in
private def smoothSection_of_contMDiff_cotangent {V : Π x : M, CotangentFiber I M x}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := CotangentFiber I M) x (V x))) :
    SmoothForm I M ℝ 1 :=
  SmoothForm.degreeOneEquiv.symm ⟨V, hV⟩

private lemma gkTwoForm_isClosed [T2Space M]
    (𝓙₂ : PaperLib.AlmostGeneralizedComplexStructure I M)
    (hGK2 : IsIntegrableGeneralizedComplex 𝓙₂)
    (P : (x : M) → CotangentFiber I M x →L[ℝ] TangentSpace I x)
    (hP_apply : ∀ (x : M) (α : CotangentFiber I M x),
      P x α = (𝓙₂.atPoint x).anchorCotangent α.toLinearMap)
    (R : (x : M) → TangentSpace I x →L[ℝ] CotangentFiber I M x)
    (hRP : ∀ (x : M) (α : CotangentFiber I M x), R x (P x α) = α)
    (hPR : ∀ (x : M) (v : TangentSpace I x), P x (R x v) = v)
    (ωf : SmoothTwoForm I M)
    (hω_eval₂ : ∀ (x : M) (u v : TangentSpace I x), ωf.eval₂ x u v = R x u v) :
    ωf.IsClosed := by
  rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero]
  refine SmoothBundleForm.ext fun x v ↦ ?_
  have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  rw [hv, mextDerivₗ_apply]
  obtain ⟨U, hU, hUx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (v 0)
  obtain ⟨V, hV, hVx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (v 1)
  obtain ⟨W, hW, hWx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (v 2)
  let Us : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := ⟨U, hU⟩
  let Vs : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := ⟨V, hV⟩
  let Ws : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := ⟨W, hW⟩
  rw [← hUx, ← hVx, ← hWx]
  let mkSec (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
      ComplexGeneralizedSection I M :=
    let σ := ωf.interior X
    let η : SmoothForm I M ℝ 1 := smoothSection_of_contMDiff_cotangent (V := fun y ↦
        ((𝓙₂.atPoint y).toContinuousEndomorphism (0, SmoothForm.degreeOneEquiv σ y)).2)
      (fun y ↦
        have happ : ContMDiffAt I (I.prod 𝓘(ℝ, E × (E →L[ℝ] ℝ))) ∞
            (fun z : M ↦ TotalSpace.mk' (E × (E →L[ℝ] ℝ)) (E := GeneralizedTangentFiber I M)
              z ((𝓙₂.atPoint z).toContinuousEndomorphism
                (0, SmoothForm.degreeOneEquiv σ z))) y :=
          (𝓙₂.contMDiff_toEndomorphism y).clm_bundle_apply
            ((Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I)
              (E₂ := CotangentFiber I M)).mpr
              ⟨contMDiff_zeroSection ℝ (TangentSpace I) y,
                (SmoothForm.degreeOneEquiv σ).contMDiff y⟩)
        ((Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I)
          (E₂ := CotangentFiber I M)).mp happ).2)
    ((X, η), (0, σ))
  have hσ_eq (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (y : M) :
      SmoothForm.degreeOneEquiv (ωf.interior X) y = R y (X y) := by
    ext w
    rw [SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.interior_apply, ← hω_eval₂ y,
      SmoothBundleForm.eval₂_apply]
  have hmem (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (y : M) :
      (mkSec X).evalAt y ∈ (𝓙₂.atPoint y).complexPlusIEigenspace := by
    rw [PaperLib.LinearGeneralizedComplexStructure.mem_complexPlusIEigenspace_iff, evalAt_def']
    let u₀ : TangentSpace I y × Module.Dual ℝ (TangentSpace I y) :=
      (0, (SmoothForm.degreeOneEquiv (ωf.interior X) y).toLinearMap)
    have hJ2 : (𝓙₂.atPoint y) u₀ = ((mkSec X).1.1 y,
        (SmoothForm.degreeOneEquiv (mkSec X).1.2 y).toLinearMap) := by
      refine Prod.ext ?_ (LinearMap.ext fun w ↦ ?_)
      · change (𝓙₂.atPoint y).anchorCotangent _ = X y
        rw [← hP_apply y, hσ_eq X y, hPR y]
      · simp [mkSec, smoothSection_of_contMDiff_cotangent, u₀]
    have hJ1 : (𝓙₂.atPoint y)
        ((mkSec X).1.1 y, (SmoothForm.degreeOneEquiv (mkSec X).1.2 y).toLinearMap) = -u₀ := by
      rw [← hJ2, (𝓙₂.atPoint y).apply_apply]
    change (𝓙₂.atPoint y).toLinearMap.baseChange ℂ
        ((1 : ℂ) ⊗ₜ[ℝ] ((mkSec X).1.1 y,
            (SmoothForm.degreeOneEquiv (mkSec X).1.2 y).toLinearMap) +
          Complex.I ⊗ₜ[ℝ] (0, (SmoothForm.degreeOneEquiv (ωf.interior X) y).toLinearMap)) =
      Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] ((mkSec X).1.1 y,
            (SmoothForm.degreeOneEquiv (mkSec X).1.2 y).toLinearMap) +
          Complex.I ⊗ₜ[ℝ] (0, (SmoothForm.degreeOneEquiv (ωf.interior X) y).toLinearMap))
    rw [map_add, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
    change (1 : ℂ) ⊗ₜ[ℝ] ((𝓙₂.atPoint y) ((mkSec X).1.1 y,
        (SmoothForm.degreeOneEquiv (mkSec X).1.2 y).toLinearMap)) +
      Complex.I ⊗ₜ[ℝ] ((𝓙₂.atPoint y) u₀) = _
    rw [hJ1, hJ2, TensorProduct.tmul_neg]
    apply TauCeti.complexification_ext <;>
      simp [u₀, TauCeti.realPart_smul, TauCeti.imaginaryPart_smul, TauCeti.realPart_tmul,
        TauCeti.imaginaryPart_tmul]
  let br := complexCourantBracket (mkSec Us) (mkSec Vs)
  have hbr := (isIntegrableGeneralizedComplex_iff 𝓙₂).mp hGK2 (mkSec Us) (mkSec Vs)
    (hmem Us) (hmem Vs) x
  rw [PaperLib.LinearGeneralizedComplexStructure.mem_complexPlusIEigenspace_iff,
    evalAt_def'] at hbr
  have him := congrArg (TauCeti.imaginaryPart _) hbr
  simp only [map_add, TauCeti.imaginaryPart_baseChange, TauCeti.imaginaryPart_smul,
    TauCeti.realPart_tmul, TauCeti.imaginaryPart_tmul, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, one_smul, zero_smul, add_zero, zero_add, map_zero] at him
  have hbr2_fst : br.2.1 x = 0 := by
    have h1 : (courantBracket (mkSec Us).1 (mkSec Vs).2).1 = 0 := by
      ext y; simp [courantBracket_fst, mkSec]
    have h2 : (courantBracket (mkSec Us).2 (mkSec Vs).1).1 = 0 := by
      ext y; simp [courantBracket_fst, mkSec]
    dsimp only [br]
    rw [complexCourantBracket_def', Prod.fst_add, h1, h2, zero_add]
    rfl
  have hbr1_eq : br.1.1 x = P x (SmoothForm.degreeOneEquiv br.2.2 x) := by
    have hfst := congrArg Prod.fst him
    dsimp only at hfst
    rw [show (complexCourantBracket (mkSec Us) (mkSec Vs)).2.1 x = 0 from hbr2_fst] at hfst
    rw [hP_apply]
    exact hfst.symm
  have hR_br : R x (br.1.1 x) = SmoothForm.degreeOneEquiv br.2.2 x := by
    rw [hbr1_eq, hRP]
  have hbr1_vec : br.1.1 x = mlieBracket I Us Vs x := by
    have h0 : courantBracket (0, ωf.interior Us) (0, ωf.interior Vs) = 0 := by
      have hp : courantPairing ((0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯),
          ωf.interior Us) (0, ωf.interior Vs) = 0 := by
        ext y
        simp only [courantPairing_apply, ContMDiffMap.coe_zero, Pi.zero_apply,
          SmoothForm.interior_apply]
        rw [(ωf.val y).map_coord_zero 1 rfl, (ωf.val y).map_coord_zero 1 rfl, add_zero]
      have hd : courantDiffLift (I := I) (0 : C^∞⟮I, M; ℝ⟯) = 0 := by
        rw [courantDiffLift_def, show SmoothForm.ofFunction (0 : C^∞⟮I, M; ℝ⟯) = 0 from by
          rw [← SmoothForm.ofFunctionLinearMap_apply, map_zero], map_zero]; rfl
      rw [courantBracket_def, hp, hd, smul_zero, sub_zero]
      ext y w <;> simp [dorfmanBracket_def, twistedDorfmanBracket_snd]
    dsimp only [br]
    rw [complexCourantBracket_def']
    change ((courantBracket (mkSec Us).1 (mkSec Vs).1).1 -
        (courantBracket (mkSec Us).2 (mkSec Vs).2).1) x = mlieBracket I Us Vs x
    rw [ContMDiffSection.coe_sub, Pi.sub_apply]
    have h01 : (courantBracket (mkSec Us).2 (mkSec Vs).2).1 x = 0 := by
      change (courantBracket (0, ωf.interior Us) (0, ωf.interior Vs)).1 x = 0
      rw [h0]; rfl
    rw [h01, sub_zero, courantBracket_fst, LieAlgebroid.tangent_bracket_apply]
  have hω_br : ωf.eval₂ x (mlieBracket I Us Vs x) (Ws x) = br.2.2.val x ![Ws x] := by
    rw [hω_eval₂, ← hbr1_vec, hR_br, SmoothForm.degreeOneEquiv_apply_apply_vec]
  have hcb_eval (A B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
      (γ : SmoothForm I M ℝ 1) :
      (courantBracket (A, γ) (0, ωf.interior B)).2.val x ![Ws x] =
        mvfderiv I (fun y ↦ ωf.val y ![B y, Ws y]) x (A x) -
          ωf.val x ![B x, mlieBracket I A Ws x] -
          (2⁻¹ : ℝ) * mvfderiv I (fun y ↦ ωf.val y ![B y, A y]) x (Ws x) := by
    let g : C^∞⟮I, M; ℝ⟯ :=
      ⟨fun y ↦ ωf.eval₂ y (B y) (A y), ωf.contMDiff_apply B.contMDiff A.contMDiff⟩
    have hg_fun : (g : M → ℝ) = fun y ↦ ωf.val y ![B y, A y] :=
      funext fun y ↦ SmoothBundleForm.eval₂_apply ωf y (B y) (A y)
    have hp : courantPairing (A, γ) (0, ωf.interior B) = g := by
      ext y
      simp only [courantPairing_apply, ContMDiffSection.coe_zero, Pi.zero_apply]
      change (γ.val y) ![0] + (ωf.interior B).val y ![A y] = g y
      rw [(γ.val y).map_coord_zero 0 rfl, zero_add, hg_fun, SmoothForm.interior_apply]
    have hcb2 : (courantBracket (A, γ) (0, ωf.interior B)).2 =
        SmoothForm.lieDeriv A (ωf.interior B) -
          (2⁻¹ : ℝ) • mextDerivₗ I 0 (SmoothForm.ofFunction g) := by
      rw [courantBracket_def, hp, dorfmanBracket_def, Prod.snd_sub, Prod.smul_snd,
        twistedDorfmanBracket_snd]
      dsimp only
      rw [SmoothForm.interior_zero_field, sub_zero, SmoothForm.interior_zero_field, add_zero,
        courantDiffLift_snd]
    rw [hcb2]
    change (SmoothForm.lieDeriv A (ωf.interior B)).val x ![Ws x] -
        (2⁻¹ : ℝ) * (mextDerivₗ I 0 (SmoothForm.ofFunction g)).val x ![Ws x] = _
    rw [SmoothForm.lieDeriv_apply_one,
      ← SmoothForm.degreeOneEquiv_apply_apply_vec (mextDerivₗ I 0 (SmoothForm.ofFunction g)),
      SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, hg_fun]
    simp only [SmoothForm.interior_apply]
  have hbr2_eval : br.2.2.val x ![Ws x] =
      (courantBracket (Us, (mkSec Us).1.2) (0, ωf.interior Vs)).2.val x ![Ws x] -
        (courantBracket (Vs, (mkSec Vs).1.2) (0, ωf.interior Us)).2.val x ![Ws x] := by
    have hsw : courantBracket (mkSec Us).2 (mkSec Vs).1 =
        -courantBracket (mkSec Vs).1 (mkSec Us).2 := courantBracket_swap _ _
    dsimp only [br]
    rw [complexCourantBracket_def', Prod.snd_add, hsw, Prod.snd_neg, ← sub_eq_add_neg]
    rfl
  have hcbUV := hcb_eval Us Vs (mkSec Us).1.2
  have hcbVU := hcb_eval Vs Us (mkSec Vs).1.2
  rw [hbr2_eval, hcbUV, hcbVU] at hω_br
  have heval_swap (y : M) (u v : TangentSpace I y) : ωf.val y ![u, v] = -ωf.val y ![v, u] := by
    rw [← SmoothBundleForm.eval₂_apply, ← SmoothBundleForm.eval₂_apply, ωf.eval₂_swap]
  have hswap1 : (fun y ↦ ωf.val y ![Us y, Vs y]) = fun y ↦ -(ωf.val y ![Vs y, Us y]) :=
    funext fun y ↦ heval_swap y (Us y) (Vs y)
  have hm1 : ωf.val x ![Vs x, mlieBracket I Us Ws x] = -ωf.val x ![mlieBracket I Us Ws x, Vs x] :=
    heval_swap x _ _
  have hm2 : ωf.val x ![Us x, mlieBracket I Vs Ws x] = -ωf.val x ![mlieBracket I Vs Ws x, Us x] :=
    heval_swap x _ _
  have hm_diff :
      mvfderiv I (fun y ↦ ωf.val y ![Us y, Vs y]) x (Ws x) =
        -mvfderiv I (fun y ↦ ωf.val y ![Vs y, Us y]) x (Ws x) := by
    rw [hswap1]
    change mvfderiv I (-(fun y ↦ ωf.val y ![Vs y, Us y])) x (Ws x) = _
    rw [mvfderiv_neg]; rfl
  change mextDeriv ωf.val x ![Us x, Vs x, Ws x] =
    (0 : SmoothForm I M ℝ 3).val x ![Us x, Vs x, Ws x]
  rw [SmoothForm.mextDeriv_apply_two
    (Us.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    (Vs.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    (Ws.contMDiff.contMDiffAt.mdifferentiableAt (by simp))]
  simp only [SmoothBundleForm.eval₂_apply] at hω_br
  rw [hω_br, hm1, hm2, hm_diff]
  change _ = (0 : ℝ)
  linarith

/-- **Symplectic-taming obstruction for generalized Kähler pairs `(ofAlmostComplex J, 𝓙₂)`**:
whenever `(ofAlmostComplex J, 𝓙₂)` is generalized Kähler on `M`, the anchor-cotangent map
`P_x : α ↦ pr₁(𝓙₂_x(0, α))` is bijective at every point and `ω_x(u, v) := (P_x⁻¹ u)(v)` is a
smooth closed `2`-form taming `J` (`ω.Tames J`, hence symplectic). -/
theorem exists_isClosed_tames_of_isGeneralizedKahler_ofAlmostComplex [T2Space M]
    {J : SmoothAlmostComplexStructure I M}
    {𝓙₂ : PaperLib.AlmostGeneralizedComplexStructure I M}
    (hGK : IsGeneralizedKahler (PaperLib.AlmostGeneralizedComplexStructure.ofAlmostComplex J) 𝓙₂) :
    ∃ symp : SmoothTwoForm I M, symp.IsClosed ∧ symp.Tames J := by
  let P (x : M) : CotangentFiber I M x →L[ℝ] TangentSpace I x :=
    (ContinuousLinearMap.fst ℝ (TangentSpace I x) (CotangentFiber I M x)).comp
      ((𝓙₂.atPoint x).toContinuousEndomorphism.comp
        (ContinuousLinearMap.inr ℝ (TangentSpace I x) (CotangentFiber I M x)))
  have hP_apply (x : M) (α : CotangentFiber I M x) :
      P x α = (𝓙₂.atPoint x).anchorCotangent α.toLinearMap := by rfl
  have hP_pos (x : M) (α : CotangentFiber I M x) (hα : α ≠ 0) :
      0 < α (J x (P x α)) := by
    have hne : ((0 : TangentSpace I x), α.toLinearMap) ≠ 0 := fun h0 ↦ hα <|
      ContinuousLinearMap.ext fun v ↦
        congrArg (fun f : Module.Dual ℝ (TangentSpace I x) ↦ f v) (Prod.mk.inj h0).2
    have hpos := hGK.2.2.2 x ((0 : TangentSpace I x), α.toLinearMap) hne
    rw [PaperLib.AlmostGeneralizedComplexStructure.atPoint_ofAlmostComplex,
      PaperLib.LinearGeneralizedComplexStructure.ofAlmostComplex_apply] at hpos
    change 0 < generalizedPairing
        (-(-J.almostComplexStructureAt x (𝓙₂.atPoint x (0, α.toLinearMap)).1,
          (𝓙₂.atPoint x (0, α.toLinearMap)).2.comp (J.almostComplexStructureAt x).toLinearMap))
        (0, α.toLinearMap) at hpos
    simpa [generalizedPairing_apply, hP_apply] using hpos
  have hP_inv (x : M) : (P x).IsInvertible := by
    have hinj : Function.Injective (P x).toLinearMap := by
      intro α₁ α₂ h
      by_contra hne
      have h0 : P x (α₁ - α₂) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr h
      have hp := hP_pos x (α₁ - α₂) (sub_ne_zero.mpr hne)
      simp only [h0, map_zero] at hp
      exact lt_irrefl _ hp
    have hfin : Module.finrank ℝ (CotangentFiber I M x) =
        Module.finrank ℝ (TangentSpace I x) := by
      rw [← (LinearMap.toContinuousLinearMap :
        Module.Dual ℝ (TangentSpace I x) ≃ₗ[ℝ] CotangentFiber I M x).finrank_eq,
        Subspace.dual_finrank_eq]
    exact ⟨((P x).toLinearMap.linearEquivOfInjective hinj hfin).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ ↦ rfl⟩
  have hP_cmd : ContMDiff I (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] E)) ∞
      (fun x : M ↦ TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] E)
        (E := fun y : M ↦ CotangentFiber I M y →L[ℝ] TangentSpace I y) x (P x)) := by
    rw [TauCeti.contMDiff_hom_bundle_iff]
    intro q
    let TI := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)
    let Tot := TotalSpace (E →L[ℝ] ℝ) (CotangentFiber I M)
    have hproj : ContMDiffAt TI I ∞ (fun r : Tot ↦ r.proj) q := (contMDiff_proj _).contMDiffAt
    have h0 : ContMDiffAt TI (I.prod 𝓘(ℝ, E)) ∞
        (fun r : Tot ↦ TotalSpace.mk' E (E := TangentSpace I) r.proj (0 : TangentSpace I r.proj))
        q :=
      ((contMDiff_zeroSection ℝ (TangentSpace I)).contMDiffAt).comp q hproj
    have hin : ContMDiffAt TI (I.prod 𝓘(ℝ, E × (E →L[ℝ] ℝ))) ∞
        (fun r : Tot ↦ TotalSpace.mk' (E × (E →L[ℝ] ℝ))
          (E := GeneralizedTangentFiber I M) r.proj (0, r.snd)) q :=
      (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I)
        (E₂ := CotangentFiber I M)).mpr ⟨h0, contMDiffAt_id⟩
    have happ : ContMDiffAt TI (I.prod 𝓘(ℝ, E × (E →L[ℝ] ℝ))) ∞
        (fun r : Tot ↦ TotalSpace.mk' (E × (E →L[ℝ] ℝ)) (E := GeneralizedTangentFiber I M)
          r.proj ((𝓙₂.atPoint r.proj).toContinuousEndomorphism (0, r.snd))) q :=
      ((𝓙₂.contMDiff_toEndomorphism q.proj).comp q hproj).clm_bundle_apply hin
    exact ((Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I)
      (E₂ := CotangentFiber I M)).mp happ).1
  let R (x : M) : TangentSpace I x →L[ℝ] CotangentFiber I M x := (P x).inverse
  have hR_cmd : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (R x)) :=
    hP_cmd.clm_bundle_inverse hP_inv
  have hRP (x : M) (α : CotangentFiber I M x) : R x (P x α) = α :=
    (hP_inv x).inverse_apply_self α
  have hPR (x : M) (v : TangentSpace I x) : P x (R x v) = v :=
    (hP_inv x).self_apply_inverse v
  have hR_alt (x : M) (u : TangentSpace I x) : R x u u = 0 := by
    have hsk := (𝓙₂.atPoint x).anchorCotangent_skew (R x u).toLinearMap (R x u).toLinearMap
    change (R x u) (P x (R x u)) + (R x u) (P x (R x u)) = 0 at hsk
    rw [hPR x u] at hsk
    linarith
  let ω₀ (x : M) : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ :=
    ({ toFun := fun v ↦ R x (v 0) (v 1)
       map_update_add' := fun v i a b ↦ by
         classical
         fin_cases i
         · simp [Function.update_self, Function.update_of_ne]
         · simp [Function.update_self, Function.update_of_ne]
       map_update_smul' := fun v i c a ↦ by
         classical
         fin_cases i
         · simp [Function.update_self, Function.update_of_ne]
         · simp [Function.update_self, Function.update_of_ne]
       map_eq_zero_of_eq' := fun v i j hv hij ↦ by
         fin_cases i <;> fin_cases j
         · exact absurd rfl hij
         · change R x (v 0) (v 1) = 0; rw [show v 0 = v 1 from hv]; exact hR_alt x (v 1)
         · change R x (v 0) (v 1) = 0; rw [show v 0 = v 1 from hv.symm]; exact hR_alt x (v 1)
         · exact absurd rfl hij } :
      AlternatingMap ℝ (TangentSpace I x) ℝ (Fin 2)).toContinuousAlternatingMap
  have hω_sm : IsSmoothForm I ∞ ω₀ := by
    rw [TauCeti.isSmoothForm_def]
    intro x
    exact TauCeti.contMDiffAt_continuousAlternatingMap_bundle_of_bilinear
      (E₁ := TangentSpace I) (E₂ := Bundle.Trivial M ℝ) (hR_cmd x) fun u w ↦ by
        dsimp only [ω₀]
        rw [AlternatingMap.coe_toContinuousAlternatingMap]
        rfl
  let ωf : SmoothTwoForm I M := SmoothForm.ofContMDiffSection ⟨ω₀, hω_sm.contMDiff⟩
  have hω_eval₂ (x : M) (u v : TangentSpace I x) : ωf.eval₂ x u v = R x u v := by
    rw [SmoothBundleForm.eval₂_apply, ← SmoothForm.toContMDiffSection_apply,
      SmoothForm.toContMDiffSection_ofContMDiffSection]
    change ω₀ x ![u, v] = R x u v
    dsimp only [ω₀]
    rw [AlternatingMap.coe_toContinuousAlternatingMap]
    rfl
  refine ⟨ωf, gkTwoForm_isClosed 𝓙₂ hGK.2.1 P hP_apply R hRP hPR ωf hω_eval₂, ?_⟩
  rw [SmoothTwoForm.tames_iff]
  intro x v hv
  let α := R x v
  have hα : α ≠ 0 := fun h0 ↦ hv <| by
    have h1 := congrArg (P x) h0
    rw [hPR x v, map_zero] at h1
    exact h1
  have hpos := hP_pos x α hα
  rw [hPR x v] at hpos
  rw [hω_eval₂ x v (J x v)]
  exact hpos

end GeneralizedKahler

end PaperLib.GeneralizedContact

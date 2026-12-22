module

public import PaperLib.Geometry.Contact.GeneralizedContactExamples
public import PaperLib.Geometry.Contact.ContactFormExample
public import PaperLib.Geometry.Contact.Sasakian

import PaperLib.Geometry.Contact.GeneralizedContact
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Generalized Almost Contact Metric Examples and Witnesses

Generalized metrics and generalized almost contact metric structures induced by Riemannian metrics
and almost contact metric structures `(φ, ξ, η, g)`, proving equivalence between strongness,
normality, and the Sasakian condition for contact metric structures, together with witnesses on odd
spheres `S^{2n+1}` and `ℝ³`.

## Main declarations

- `PaperLib.GeneralizedContact.riemannianGeneralizedMetric`,
  `PaperLib.GeneralizedContact.generalizedMetricOfRiemannian`: pointwise and smooth generalized
  metric `G` induced by a Riemannian metric on `TM`.
- `PaperLib.GeneralizedContact.ofAlmostContactMetric`: generalized almost contact metric structure
  associated with an `AlmostContactMetricStructure`.
- `PaperLib.GeneralizedContact.isNormal_ofAlmostContactMetric_iff`,
  `PaperLib.GeneralizedContact.isSasakian_iff_isNormal_ofAlmostContactMetric`,
  `PaperLib.GeneralizedContact.isStrong_ofAlmostContactMetric_iff`: characterizations of normality,
  strongness, and the Sasakian property for `ofAlmostContactMetric S`.
- `PaperLib.GeneralizedContact.isNormal_ofAlmostContactMetric_stdSphere`,
  `PaperLib.GeneralizedContact.isStrong_ofAlmostContactMetric_stdSphere`,
  `PaperLib.GeneralizedContact.isNormal_ofAlmostContactMetric_standardCosymplecticR3`,
  `PaperLib.GeneralizedContact.sphereContactForm`,
  `PaperLib.GeneralizedContact.isContactForm_sphereContactForm`,
  `PaperLib.GeneralizedContact.isGeneralizedContact_ofContactForm_stdSphere`,
  `PaperLib.GeneralizedContact.not_isStrong_ofContactForm_stdSphere`: positive and negative
  witnesses on `S^{2n+1}` and `ℝ³`.
-/

public section

noncomputable section

open Bundle Manifold PaperLib TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold TensorProduct Topology

namespace PaperLib.GeneralizedContact

open SmoothBundleForm (eval₂_apply)
open SmoothForm (mextDeriv_apply_one)
open Riemannian.Tensor (rieszDual inner_rieszDual)

/-! ### Generalized Almost Contact Metric Structures -/

section GeneralizedAlmostContactMetric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private theorem rieszDual_symm_apply (x : M) (u v : TangentSpace I x) :
    ((rieszDual (I := I) x).symm u) v = inner ℝ u v :=
  (inner_rieszDual ((rieszDual (I := I) x).symm u) v).symm.trans (by simp)

/-- The canonical pointwise linear generalized metric `G(X, α) = (α♯, X♭)` induced by a
Riemannian metric on `TangentSpace I x`. -/
def riemannianGeneralizedMetric (x : M) : LinearGeneralizedMetric (TangentSpace I x) where
  toLinearMap :=
    { toFun u := (rieszDual (I := I) x u.2.toContinuousLinearMap,
        ((rieszDual (I := I) x).symm u.1).toLinearMap)
      map_add' _ _ := Prod.ext (by simp) (LinearMap.ext fun _ ↦ by simp)
      map_smul' _ _ := Prod.ext (by simp) (LinearMap.ext fun _ ↦ by simp) }
  symm_pairing u v := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, generalizedPairing_apply,
      ContinuousLinearMap.coe_coe, rieszDual_symm_apply]
    have h1 := (inner_rieszDual (I := I) v.2.toContinuousLinearMap
      (rieszDual (I := I) x u.2.toContinuousLinearMap)).symm
    have h2 := (inner_rieszDual (I := I) u.2.toContinuousLinearMap
      (rieszDual (I := I) x v.2.toContinuousLinearMap)).symm
    change inner ℝ u.1 v.1 + v.2.toContinuousLinearMap _ =
      u.2.toContinuousLinearMap _ + inner ℝ v.1 u.1
    rw [h1, h2, real_inner_comm u.1 v.1, real_inner_comm (rieszDual (I := I) x _), add_comm]
  sq_eq_id u := by
    rcases u with ⟨X, α⟩; refine Prod.ext ?_ (LinearMap.ext fun v ↦ by simp)
    have hclm : LinearMap.toContinuousLinearMap
        ((rieszDual (I := I) x).symm X : TangentSpace I x →ₗ[ℝ] ℝ) =
        (rieszDual (I := I) x).symm X := ContinuousLinearMap.ext fun _ ↦ rfl
    change (rieszDual (I := I) x) (LinearMap.toContinuousLinearMap
      ((rieszDual (I := I) x).symm X : TangentSpace I x →ₗ[ℝ] ℝ)) = X
    rw [hclm]; exact (rieszDual (I := I) x).apply_symm_apply X
  pos_def u hu := by
    rcases u with ⟨X, α⟩; set r := rieszDual (I := I) x α.toContinuousLinearMap
    have hp : generalizedPairing (r, ((rieszDual (I := I) x).symm X).toLinearMap) (X, α) =
        inner ℝ X X + inner ℝ r r := by
      simp only [generalizedPairing_apply, ContinuousLinearMap.coe_coe, rieszDual_symm_apply]
      have hα := (inner_rieszDual (I := I) α.toContinuousLinearMap r).symm
      change inner ℝ X X + α.toContinuousLinearMap r = _; rw [hα]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [hp]
    have hX0 : 0 ≤ inner ℝ X X := real_inner_self_nonneg
    have hα0 : 0 ≤ inner ℝ r r := real_inner_self_nonneg
    by_cases hX : X = 0
    · have hα_ne : α.toContinuousLinearMap ≠ 0 := fun h0 ↦ hu <| Prod.ext hX <|
        LinearMap.ext fun v ↦ by simpa using DFunLike.congr_fun h0 v
      have hr_ne : r ≠ 0 := fun h0 ↦
        hα_ne ((rieszDual (I := I) x).injective (h0.trans (map_zero (rieszDual (I := I) x)).symm))
      linarith [real_inner_self_pos.mpr hr_ne]
    · linarith [real_inner_self_pos.mpr hX]

/-- Pointwise evaluation of `riemannianGeneralizedMetric`. -/
@[simp] theorem riemannianGeneralizedMetric_apply (x : M)
    (u : TangentSpace I x × Module.Dual ℝ (TangentSpace I x)) :
    riemannianGeneralizedMetric (I := I) x u =
      (rieszDual (I := I) x u.2.toContinuousLinearMap,
        ((rieszDual (I := I) x).symm u.1).toLinearMap) := by rfl

end GeneralizedAlmostContactMetric

section GeneralizedAlmostContactMetricSmooth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

private theorem contMDiffAt_of_trivialTotalSpace' {E' H' N E₀ H₀ M₀ : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace N] [ChartedSpace H' N] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
    {b : N → M₀} {f : N → ℝ} {p₀ : N} (hf : ContMDiffAt J (I₀.prod 𝓘(ℝ, ℝ)) ∞
      (fun p : N ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M₀ ℝ) (b p) (f p)) p₀) :
    ContMDiffAt J 𝓘(ℝ) ∞ f p₀ :=
  ((Bundle.TotalSpace.contMDiffAt_trivializationAt_snd (n := ∞) (TotalSpace.mk' ℝ
    (E := Bundle.Trivial M₀ ℝ) (b p₀) (f p₀))).comp p₀ hf).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by
      simp [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply])

/-- Smooth generalized metric `G` on `M` induced by a smooth Riemannian metric on `TM`. -/
def generalizedMetricOfRiemannian (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    GeneralizedMetricStructure I M where
  atPoint x := riemannianGeneralizedMetric x
  contMDiff_toEndomorphism := by
    have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
    rw [TauCeti.Manifold.contMDiff_hom_iff (V := GeneralizedTangentFiber I M)
      (W := GeneralizedTangentFiber I M) (F := E × (E →L[ℝ] ℝ)) (G := E × (E →L[ℝ] ℝ))]
    intro s hs
    have hst : ∀ x, ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
        (fun y ↦ TotalSpace.mk' E y (s y).1) x ∧
        ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
          (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := CotangentFiber I M) y (s y).2) x :=
      fun x ↦ (Bundle.contMDiffAt_totalSpace_prod_iff
        (E₁ := TangentSpace I) (E₂ := CotangentFiber I M)).mp (hs x)
    have hfst : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun x ↦ TotalSpace.mk' E x (rieszDual (I := I) x (s x).2)) := fun x ↦
      Riemannian.Tensor.contMDiffAt_rieszDual (I := I) (n := ∞) x (mem_chart_source H x)
        fun j ↦ contMDiffAt_of_trivialTotalSpace' (((hst x).2).clm_bundle_apply
          ((Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I) (n := ∞) x j).contMDiffAt
            ((chartAt H x).open_source.mem_nhds (mem_chart_source H x))))
    let gSec := (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun y : M ↦ TangentSpace I y)).toBilinearSection
    have hsnd : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := CotangentFiber I M) x ((rieszDual (I := I) x).symm (s x).1)) := fun x ↦ by
      have hg := (gSec.contMDiff x).clm_bundle_apply (hst x).1
      refine hg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
      refine TotalSpace.ext rfl (heq_of_eq (ContinuousLinearMap.ext fun v ↦ ?_))
      rw [rieszDual_symm_apply, Bundle.ContMDiffRiemannianMetric.toBilinearSection_apply,
        Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]; rfl
    have hmain : ContMDiff I (I.prod 𝓘(ℝ, E × (E →L[ℝ] ℝ))) ∞
        (fun x ↦ TotalSpace.mk' (E × (E →L[ℝ] ℝ)) (E := GeneralizedTangentFiber I M) x
          (rieszDual (I := I) x (s x).2, (rieszDual (I := I) x).symm (s x).1)) := fun x ↦
      (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I)
        (E₂ := CotangentFiber I M)).mpr ⟨hfst x, hsnd x⟩
    refine hmain.congr fun x ↦ TotalSpace.ext rfl (heq_of_eq ?_)
    rw [LinearGeneralizedMetric.toContinuousEndomorphism_apply, riemannianGeneralizedMetric_apply]
    exact Prod.ext (congrArg (rieszDual (I := I) x) (ContinuousLinearMap.ext fun _ ↦ rfl))
      (ContinuousLinearMap.ext fun _ ↦ rfl)

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Pointwise evaluation of `generalizedMetricOfRiemannian`. -/
@[simp] theorem generalizedMetricOfRiemannian_atPoint (x : M) :
    (generalizedMetricOfRiemannian I M).atPoint x = riemannianGeneralizedMetric x := by rfl

/-- The generalized almost contact metric structure `(ofAlmostContact S, G)` associated with an
almost contact metric structure `S`. -/
def ofAlmostContactMetric (S : AlmostContactMetricStructure I M) :
    GeneralizedAlmostContactMetric I M where
  toAlmostGeneralizedContactStructure := ofAlmostContact (toSmoothAlmostContact S)
  metric := generalizedMetricOfRiemannian I M
  compatible x := by
    rw [LinearGeneralizedAlmostContact.compatible_iff]; rintro ⟨X, α⟩
    have h1 : -S.φ x (rieszDual (I := I) x
        (-((α ∘ₗ S.φ x).toContinuousLinearMap))) =
        rieszDual (I := I) x α.toContinuousLinearMap - α (S.ξ x) • S.ξ x := by
      rw [show (-((α ∘ₗ S.φ x).toContinuousLinearMap)) =
        -(α.toContinuousLinearMap.comp (S.φ x).toContinuousLinearMap) from
        ContinuousLinearMap.ext fun _ ↦ rfl]
      apply ext_inner_right ℝ; intro v
      rw [inner_neg_left, S.inner_φ_left, inner_rieszDual, inner_sub_left, inner_smul_left,
        S.inner_ξ_left, inner_rieszDual]
      simp only [neg_apply, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        neg_neg, S.φ_apply_φ, map_add, map_neg, map_smul, smul_eq_mul, RCLike.conj_to_real]; ring
    have h2 : ((rieszDual (I := I) x).symm (S.φ x X)).toLinearMap ∘ₗ S.φ x =
        ((rieszDual (I := I) x).symm X).toLinearMap - S.η x X • S.η x := by
      ext v; simp [S.inner_φ_φ']
    refine Prod.ext ?_ ?_
    · simpa [generalizedPairing_apply, rieszDual_symm_apply, LinearMap.comp_apply,
        ← SmoothAlmostContactStructure.φ_def, ← SmoothAlmostContactStructure.ξ_def,
        ← SmoothAlmostContactStructure.η_def, toSmoothAlmostContact_φ, toSmoothAlmostContact_ξ,
        toSmoothAlmostContact_η] using h1
    · simpa [generalizedPairing_apply, rieszDual_symm_apply, LinearMap.comp_apply,
        ← SmoothAlmostContactStructure.φ_def, ← SmoothAlmostContactStructure.ξ_def,
        ← SmoothAlmostContactStructure.η_def, toSmoothAlmostContact_φ, toSmoothAlmostContact_ξ,
        toSmoothAlmostContact_η] using h2

/-- The underlying generalized almost contact structure of `ofAlmostContactMetric S`. -/
@[simp] theorem ofAlmostContactMetric_toAlmostGeneralizedContactStructure
    (S : AlmostContactMetricStructure I M) :
    (ofAlmostContactMetric S).toAlmostGeneralizedContactStructure =
      ofAlmostContact (toSmoothAlmostContact S) := by rfl

/-- The underlying generalized metric of `ofAlmostContactMetric S`. -/
@[simp] theorem ofAlmostContactMetric_metric (S : AlmostContactMetricStructure I M) :
    (ofAlmostContactMetric S).metric = generalizedMetricOfRiemannian I M := by rfl

/-- `ofAlmostContactMetric S` is normal iff `S` is normal. -/
theorem isNormal_ofAlmostContactMetric_iff (S : AlmostContactMetricStructure I M) :
    (ofAlmostContactMetric S).toAlmostGeneralizedContactStructure.IsNormal ↔ S.IsNormal :=
  (isNormal_ofAlmostContact_iff (toSmoothAlmostContact S)).trans
    (toSmoothAlmostContact_isNormal_iff S)

/-- For a contact metric structure `S`, `S.IsSasakian` iff `ofAlmostContactMetric S` is normal. -/
theorem isSasakian_iff_isNormal_ofAlmostContactMetric {S : AlmostContactMetricStructure I M}
    (hS : S.IsContactMetric) :
    S.IsSasakian ↔ (ofAlmostContactMetric S).toAlmostGeneralizedContactStructure.IsNormal := by
  rw [S.isSasakian_iff, isNormal_ofAlmostContactMetric_iff]; exact and_iff_right hS

/-- For a contact metric structure `S`, `ofAlmostContactMetric S` is strong iff `S` is Sasakian. -/
theorem isStrong_ofAlmostContactMetric_iff {S : AlmostContactMetricStructure I M}
    (hS : S.IsContactMetric) :
    (ofAlmostContactMetric S).toAlmostGeneralizedContactStructure.IsStrong ↔ S.IsSasakian := by
  have hE : courantBracket (ofAlmostContact (toSmoothAlmostContact S)).ePlusSection
      (ofAlmostContact (toSmoothAlmostContact S)).eMinusSection = 0 := by
    rw [courantBracket_ePlus_eMinus_ofAlmostContact]
    ext x v
    · simp
    · have hv : v = ![v 0] := by ext i; fin_cases i; rfl
      rw [hv]; simp only [SmoothForm.interior_apply]
      let S' := toSmoothAlmostContact S
      obtain ⟨V, hV, hVx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (v 0)
      have hcm := (S.isContactMetric_iff_twoDEta.mp hS) S.contMDiff_ξ hV x
      simp only [← S.ξ_def] at hcm
      rw [S.twoDEta_def, S.fundamentalForm_ξ_left, mul_zero,
        show (fun y ↦ S.η y (S.ξ y)) = fun _ ↦ (1 : ℝ) from funext S.η_ξ,
        mvfderiv_const, zero_apply, sub_zero] at hcm
      have hξeq : (fun y ↦ S.ξ y) = S'.ξ := funext fun y ↦ (toSmoothAlmostContact_ξ S y).symm
      have hmdξ : MDifferentiableAt I I.tangent (T% S'.ξ) x :=
        S'.contMDiff_ξ.contMDiffAt.mdifferentiableAt (by simp)
      rw [show Matrix.vecCons ((⟨S'.ξ, S'.contMDiff_ξ⟩ :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) ![v 0] = ![S'.ξ x, V x] from by
          ext i; fin_cases i
          · rfl
          · simpa using hVx.symm,
        mextDerivₗ_apply, SmoothForm.mextDeriv_apply_one (x := x) hmdξ
          (hV.contMDiffAt.mdifferentiableAt (by simp)),
        show (fun y ↦ S'.etaSmoothForm.val y ![S'.ξ y]) = fun _ ↦ (1 : ℝ) from funext fun y ↦ by
          rw [S'.etaSmoothForm_apply, toSmoothAlmostContact_η, toSmoothAlmostContact_ξ, S.η_ξ],
        mvfderiv_const, zero_apply, sub_zero,
        show (fun y ↦ S'.etaSmoothForm.val y ![V y]) = fun y ↦ S.η y (V y) from funext fun y ↦ by
          rw [S'.etaSmoothForm_apply, toSmoothAlmostContact_η],
        S'.etaSmoothForm_apply, toSmoothAlmostContact_η, ← hξeq]
      exact hcm
  rw [ofAlmostContactMetric_toAlmostGeneralizedContactStructure,
    isSasakian_iff_isNormal_ofAlmostContactMetric hS,
    ofAlmostContactMetric_toAlmostGeneralizedContactStructure,
    AlmostGeneralizedContactStructure.isNormal_iff, AlmostGeneralizedContactStructure.isStrong_iff]
  exact ⟨fun ⟨hL, hM⟩ ↦ ⟨hL, hM, hE⟩, fun ⟨hL, hM, _⟩ ↦ ⟨hL, hM⟩⟩

end GeneralizedAlmostContactMetricSmooth

/-! ### Smooth Model Witnesses on `S^{2n+1}` and `ℝ³` -/

section Witnesses

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- Positive witness: `ofAlmostContactMetric (stdSphereSasakianStructure n)` is normal. -/
theorem isNormal_ofAlmostContactMetric_stdSphere (n : ℕ) : (ofAlmostContactMetric
    (stdSphereSasakianStructure n)).toAlmostGeneralizedContactStructure.IsNormal :=
  (isNormal_ofAlmostContactMetric_iff _).mpr (isNormal_stdSphereSasakianStructure n)

/-- Positive witness: `ofAlmostContactMetric (stdSphereSasakianStructure n)` is strong. -/
theorem isStrong_ofAlmostContactMetric_stdSphere (n : ℕ) : (ofAlmostContactMetric
    (stdSphereSasakianStructure n)).toAlmostGeneralizedContactStructure.IsStrong :=
  (isStrong_ofAlmostContactMetric_iff (isContactMetric_stdSphereSasakianStructure n)).mpr
    (isSasakian_stdSphereSasakianStructure n)

/-- Positive witness: `ofAlmostContactMetric standardCosymplecticR3` is normal. -/
theorem isNormal_ofAlmostContactMetric_standardCosymplecticR3 :
    (ofAlmostContactMetric standardCosymplecticR3).toAlmostGeneralizedContactStructure.IsNormal :=
  (isNormal_ofAlmostContactMetric_iff _).mpr isNormal_standardCosymplecticR3

/-- The canonical contact `1`-form `η` on the odd sphere `S^{2n+1}`. -/
def sphereContactForm (n : ℕ) :
    SmoothForm (𝓡 (2 * n + 1)) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1) ℝ 1 :=
  (toSmoothAlmostContact (stdSphereSasakianStructure n)).etaSmoothForm

/-- `sphereContactForm n` is a contact form on `S^{2n+1}`. -/
theorem isContactForm_sphereContactForm (n : ℕ) : (sphereContactForm n).IsContactForm :=
  isContactForm_etaSmoothForm_of_isContactMetric (isContactMetric_stdSphereSasakianStructure n)

/-- Poon--Wade Example 2 witness: `ofContactForm (sphereContactForm n)` is generalized contact. -/
theorem isGeneralizedContact_ofContactForm_stdSphere (n : ℕ) : (ofContactForm (sphereContactForm n)
    (isContactForm_sphereContactForm n)).IsGeneralizedContact :=
  isGeneralizedContact_ofContactForm _ _

/-- Negative strongness witness: for `n ≥ 1` (`dim S^{2n+1} ≥ 3`),
`ofContactForm (sphereContactForm n)` is not strong. -/
theorem not_isStrong_ofContactForm_stdSphere (n : ℕ) (hn : 1 ≤ n) :
    ¬ (ofContactForm (sphereContactForm n) (isContactForm_sphereContactForm n)).IsStrong := by
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hdim : 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n + 1))) := by
    rw [finrank_euclideanSpace_fin]; omega
  exact not_isStrong_ofContactForm (sphereContactForm n) (isContactForm_sphereContactForm n) hdim

end Witnesses

end PaperLib.GeneralizedContact

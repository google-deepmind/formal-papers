module

public import PaperLib.Geometry.Contact.GeneralizedContact
public import TauCeti.Geometry.Contact.Flat

import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Translate
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Generalized Almost Contact Structures from Contact Forms (Poon--Wade Example 2)

Construction and integrability analysis of Poon--Wade's generalized almost contact structure
`ofContactForm α hα` induced by a contact `1`-form `α` on a finite-dimensional smooth manifold `M`,
via `ρ = (1/2) ι_(·) dα - α ⊗ α` and `π = -ρ⁻¹ - R_α ⊗ R_α`. Shows that `ofContactForm α hα` is
always `L⁻`-closed (`IsGeneralizedContact`) and never `L⁺`-closed (`¬ IsStrong`, `¬ IsNormal`) when
`3 ≤ dim M`.

## Main declarations

- `PaperLib.GeneralizedContact.contactRho`, `PaperLib.GeneralizedContact.contactRho_apply`,
  `PaperLib.GeneralizedContact.isInvertible_contactRho`: the bundle isomorphism `ρ`.
- `PaperLib.GeneralizedContact.contactPi`,
  `PaperLib.GeneralizedContact.contactPi_apply`: the bivector map `π`.
- `PaperLib.GeneralizedContact.linearOfContactForm`,
  `PaperLib.GeneralizedContact.ofContactForm`: pointwise and smooth Poon--Wade Example 2
  structure.
- `PaperLib.GeneralizedContact.isLMinusClosed_ofContactForm`,
  `PaperLib.GeneralizedContact.isGeneralizedContact_ofContactForm`,
  `PaperLib.GeneralizedContact.not_isLPlusClosed_ofContactForm`,
  `PaperLib.GeneralizedContact.not_isStrong_ofContactForm`,
  `PaperLib.GeneralizedContact.not_isNormal_ofContactForm`.

## References

* Janet Talvacchia, *CR structures, k-contact structures, and generalized Sasakian structures*,
  arXiv:2408.13835 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Manifold PaperLib TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold TensorProduct Topology

namespace PaperLib.GeneralizedContact

open SmoothForm (degreeOneEquiv degreeOneEquiv_apply_apply_vec degreeOneEquiv_coe_apply
  mextDeriv_apply_one)
open SmoothBundleForm (eval₂_apply)

private abbrev VSec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] := Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯

private abbrev ev1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (γ : SmoothForm I M ℝ 1)
    (W : Π y : M, TangentSpace I y) : M → ℝ := fun y ↦ degreeOneEquiv γ y (W y)

section Helpers

private theorem lPlus_def' {V : Type*} [AddCommGroup V] [Module ℝ V]
    (𝓟 : LinearGeneralizedAlmostContact V) :
    𝓟.lPlus = (ℂ ∙ ((1 : ℂ) ⊗ₜ[ℝ] 𝓟.ePlus)) ⊔ 𝓟.eigOneZero := by rfl

private theorem lMinus_def' {V : Type*} [AddCommGroup V] [Module ℝ V]
    (𝓟 : LinearGeneralizedAlmostContact V) :
    𝓟.lMinus = (ℂ ∙ ((1 : ℂ) ⊗ₜ[ℝ] 𝓟.eMinus)) ⊔ 𝓟.eigOneZero := by rfl

private theorem split_l_mem {V : Type*} [AddCommGroup V] [Module ℝ V]
    {e u v x₁ x₂ : V × Module.Dual ℝ V} {c : ℂ}
    (hz : c • ((1 : ℂ) ⊗ₜ[ℝ] e) + ((1 : ℂ) ⊗ₜ[ℝ] u - Complex.I ⊗ₜ[ℝ] v) =
      (1 : ℂ) ⊗ₜ[ℝ] x₁ + Complex.I ⊗ₜ[ℝ] x₂) : c.re • e + u = x₁ ∧ c.im • e - v = x₂ :=
  ⟨by simpa [TensorProduct.smul_tmul', smul_eq_mul, mul_one, realPart_tmul] using
      congrArg (realPart (V × Module.Dual ℝ V)) hz,
   by simpa [TensorProduct.smul_tmul', smul_eq_mul, mul_one, imaginaryPart_tmul,
      sub_eq_add_neg] using congrArg (imaginaryPart (V × Module.Dual ℝ V)) hz⟩

private theorem eq_of_split_l {V : Type*} [AddCommGroup V] [Module ℝ V]
    {e u v x₁ x₂ : V × Module.Dual ℝ V} {c : ℂ} (h1 : c.re • e + u = x₁) (h2 : c.im • e - v = x₂) :
    c • ((1 : ℂ) ⊗ₜ[ℝ] e) + ((1 : ℂ) ⊗ₜ[ℝ] u - Complex.I ⊗ₜ[ℝ] v) =
      (1 : ℂ) ⊗ₜ[ℝ] x₁ + Complex.I ⊗ₜ[ℝ] x₂ := by
  apply complexification_ext
  · simpa [TensorProduct.smul_tmul', smul_eq_mul, mul_one, realPart_tmul] using h1
  · simpa [TensorProduct.smul_tmul', smul_eq_mul, mul_one, imaginaryPart_tmul,
      sub_eq_add_neg] using h2

private theorem contMDiffAt_of_trivialTotalSpace {E' H' N E H M : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace N] [ChartedSpace H' N] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {b : N → M} {f : N → ℝ} {p₀ : N} (hf : ContMDiffAt J (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun p : N ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (b p) (f p)) p₀) :
    ContMDiffAt J 𝓘(ℝ) ∞ f p₀ :=
  ((Bundle.TotalSpace.contMDiffAt_trivializationAt_snd (n := ∞) (TotalSpace.mk' ℝ
    (E := Bundle.Trivial M ℝ) (b p₀) (f p₀))).comp p₀ hf).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by
      simp [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply])

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem contMDiff_form1_apply (γ : SmoothForm I M ℝ 1)
    {W : Π x : M, TangentSpace I x} (hW : CMDiff ∞ (T% W)) : ContMDiff I 𝓘(ℝ) ∞ (ev1 γ W) :=
  fun y ↦ contMDiffAt_of_trivialTotalSpace
    (((degreeOneEquiv γ).contMDiff y).clm_bundle_apply (hW y))

omit [FiniteDimensional ℝ E] in
private theorem mdiffAt_sec (W : VSec I M) (x : M) :
    MDiffAt (T% (W : Π y : M, TangentSpace I y)) x :=
  (W.contMDiff.contMDiffAt (x := x)).mdifferentiableAt (by simp)

omit [FiniteDimensional ℝ E] in
private theorem interior_form2_apply (σ : SmoothTwoForm I M) (X : VSec I M)
    (y : M) (v : TangentSpace I y) : (σ.interior X).val y ![v] = σ.val y ![X y, v] := by
  rw [SmoothForm.interior_apply]

omit [FiniteDimensional ℝ E] in
private theorem evalAt_def' (s : ComplexGeneralizedSection I M) (x : M) :
    s.evalAt x = (1 : ℂ) ⊗ₜ[ℝ] (s.1.1 x, (degreeOneEquiv s.1.2 x).toLinearMap) +
      Complex.I ⊗ₜ[ℝ] (s.2.1 x, (degreeOneEquiv s.2.2 x).toLinearMap) := by rfl

private theorem complexCourantBracket_fst (s₁ s₂ : ComplexGeneralizedSection I M) :
    (complexCourantBracket s₁ s₂).1 = courantBracket s₁.1 s₂.1 - courantBracket s₁.2 s₂.2 := by
  rfl

private theorem complexCourantBracket_snd (s₁ s₂ : ComplexGeneralizedSection I M) :
    (complexCourantBracket s₁ s₂).2 = courantBracket s₁.1 s₂.2 + courantBracket s₁.2 s₂.1 := by
  rfl

private theorem isLPlusClosed_iff' (𝓟 : AlmostGeneralizedContactStructure I M) :
    𝓟.IsLPlusClosed ↔ ∀ ⦃s₁ s₂ : ComplexGeneralizedSection I M⦄,
      (∀ x, s₁.evalAt x ∈ (𝓟.atPoint x).lPlus) → (∀ x, s₂.evalAt x ∈ (𝓟.atPoint x).lPlus) →
      ∀ x, (complexCourantBracket s₁ s₂).evalAt x ∈ (𝓟.atPoint x).lPlus := Iff.rfl

private theorem isLMinusClosed_iff' (𝓟 : AlmostGeneralizedContactStructure I M) :
    𝓟.IsLMinusClosed ↔ ∀ ⦃s₁ s₂ : ComplexGeneralizedSection I M⦄,
      (∀ x, s₁.evalAt x ∈ (𝓟.atPoint x).lMinus) → (∀ x, s₂.evalAt x ∈ (𝓟.atPoint x).lMinus) →
      ∀ x, (complexCourantBracket s₁ s₂).evalAt x ∈ (𝓟.atPoint x).lMinus := Iff.rfl

private theorem courantBracket_fst_zero (X Y : VSec I M) :
    courantBracket (X, (0 : SmoothForm I M ℝ 1)) (Y, 0) =
      ((LieAlgebroid.tangent I M).bracket X Y, 0) := by
  have hp : courantPairing (X, (0 : SmoothForm I M ℝ 1)) (Y, 0) = 0 := by
    ext y; simp [courantPairing_apply]
  have hd : courantDiffLift (I := I) (0 : C^∞⟮I, M; ℝ⟯) = 0 := by
    rw [courantDiffLift_def, show SmoothForm.ofFunction (0 : C^∞⟮I, M; ℝ⟯) = 0 from by
      rw [← SmoothForm.ofFunctionLinearMap_apply, map_zero], map_zero]; rfl
  rw [courantBracket_def, hp, hd, smul_zero, sub_zero]
  ext x v <;> simp [dorfmanBracket_def, twistedDorfmanBracket_snd]

end Helpers

/-! ### Poon--Wade Example 2: Generalized Almost Contact Structure from a Contact Form -/

section ExampleContactForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The auxiliary bundle map `ρ = (1/2) ι_(·) dα - α ⊗ α` attached to a `1`-form `α`. -/
def contactRho (α : SmoothForm I M ℝ 1) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (2⁻¹ : ℝ) • SmoothTwoForm.flat (mextDerivₗ I 1 α) x -
    (degreeOneEquiv α x).smulRight (degreeOneEquiv α x)

/-- Pointwise evaluation formula for `contactRho`. -/
@[simp] theorem contactRho_apply (α : SmoothForm I M ℝ 1) (x : M) (v w : TangentSpace I x) :
    contactRho α x v w = (2⁻¹ : ℝ) * mextDeriv α.val x ![v, w] - α.val x ![v] * α.val x ![w] := by
  simp [contactRho, eval₂_apply, mextDerivₗ_apply]

private theorem contMDiff_contactRho (α : SmoothForm I M ℝ 1) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk'
      (E →L[ℝ] E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      x (contactRho α x)) := by
  let F := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ
  have heq : (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) (E := F) x (contactRho α x)) =
      fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) (E := F) x
        ((3 / 2 : ℝ) • SmoothTwoForm.flat (mextDerivₗ I 1 α) x - α.contactFlat x) := by
    funext x; congr 1; ext v w
    simp [contactRho_apply, α.contactFlat_apply, SmoothTwoForm.flat_apply, eval₂_apply,
      mextDerivₗ_apply]; ring
  rw [heq]; exact (contMDiff_const.smul_totalSpace
    (SmoothTwoForm.contMDiff_flat (mextDerivₗ I 1 α))).sub_sectionAlong α.contMDiff_contactFlat

/-- For any contact form `α` on a finite-dimensional manifold, `contactRho α x` is invertible. -/
theorem isInvertible_contactRho [FiniteDimensional ℝ E] {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm) (x : M) : (contactRho α x).IsInvertible := by
  have hinj : Function.Injective (contactRho α x).toLinearMap := by
    intro v₁ v₂ hv
    have hv' (w : TangentSpace I x) : contactRho α x (v₁ - v₂) w = 0 := by
      have h := DFunLike.congr_fun hv w
      simpa [map_sub, sub_eq_zero] using h
    have hv0 : α.val x ![v₁ - v₂] = 0 := by
      have hd0 : mextDeriv α.val x ![v₁ - v₂, v₁ - v₂] = 0 := by
        have hs := TauCeti.mextDeriv_apply_swap α.val x (v₁ - v₂) (v₁ - v₂); linarith
      have hvv := hv' (v₁ - v₂)
      simp only [contactRho_apply, hd0, mul_zero, zero_sub, neg_eq_zero] at hvv
      exact sq_eq_zero_iff.mp (by simpa [sq] using hvv)
    have hsub : v₁ - v₂ = 0 := (TauCeti.SmoothForm.isContactForm_iff.mp hα x).2 _ hv0 fun w hw ↦ by
      have hvw := hv' w
      simp only [contactRho_apply, hv0, zero_mul, sub_zero, mul_eq_zero] at hvw
      exact hvw.resolve_left (by norm_num)
    exact sub_eq_zero.mp hsub
  have hfin : Module.finrank ℝ (TangentSpace I x) =
      Module.finrank ℝ (TangentSpace I x →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap :
        (TangentSpace I x →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ)).finrank_eq,
      Subspace.dual_finrank_eq]
  exact ⟨((contactRho α x).toLinearMap.linearEquivOfInjective hinj hfin).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ ↦ rfl⟩

/-- The bivector field `π = -ρ⁻¹ - R_α ⊗ R_α` induced by a contact form `α`. -/
def contactPi [FiniteDimensional ℝ E] (α : SmoothForm I M ℝ 1) (x : M) :
    (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x :=
  have : IsNormableSpace ℝ (TangentSpace I x) := isNormableSpace_of_finiteDimensional;
  have : IsNormableSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := isNormableSpace_of_finiteDimensional;
  -(contactRho α x).inverse -
    (ContinuousLinearMap.apply ℝ ℝ (α.reebVectorField x)).smulRight (α.reebVectorField x)

/-- Pointwise evaluation formula for `contactPi`. -/
@[simp] theorem contactPi_apply [FiniteDimensional ℝ E] (α : SmoothForm I M ℝ 1) (x : M)
    (β : TangentSpace I x →L[ℝ] ℝ) :
    contactPi α x β =
      -(contactRho α x).inverse β - β (α.reebVectorField x) • α.reebVectorField x := by
  simp [contactPi]

private theorem contactRho_reeb [FiniteDimensional ℝ E] {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm) (x : M) :
    contactRho α x (α.reebVectorField x) = -(degreeOneEquiv α x) := by
  ext w; simp [contactRho_apply, hα.apply_reebVectorField, hα.mextDeriv_reebVectorField_left]

private theorem contactRho_inverse_self [FiniteDimensional ℝ E] {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm) (x : M) :
    (contactRho α x).inverse (degreeOneEquiv α x) = -(α.reebVectorField x) := by
  have h := congrArg (contactRho α x).inverse (contactRho_reeb hα x)
  rw [(isInvertible_contactRho hα x).inverse_apply_self, map_neg] at h
  exact (neg_eq_iff_eq_neg.mpr h).symm

private theorem apply_contactRho_inverse [FiniteDimensional ℝ E] {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm) (x : M) (β : TangentSpace I x →L[ℝ] ℝ) :
    α.val x ![(contactRho α x).inverse β] = -β (α.reebVectorField x) := by
  have h := DFunLike.congr_fun ((isInvertible_contactRho hα x).self_apply_inverse β)
    (α.reebVectorField x)
  simp only [contactRho_apply, hα.mextDeriv_reebVectorField_right, mul_zero, zero_sub,
    hα.apply_reebVectorField, mul_one] at h; linarith

private theorem contactPi_self [FiniteDimensional ℝ E] {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm) (x : M) : contactPi α x (degreeOneEquiv α x) = 0 := by
  simp [contactPi_apply, contactRho_inverse_self hα x, hα.apply_reebVectorField]

private theorem flat_contactPi [FiniteDimensional ℝ E] {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm) (x : M) (β : TangentSpace I x →L[ℝ] ℝ) :
    (2⁻¹ : ℝ) • SmoothTwoForm.flat (mextDerivₗ I 1 α) x (contactPi α x β) =
      -β + β (α.reebVectorField x) • degreeOneEquiv α x := by
  ext w; have hu := DFunLike.congr_fun ((isInvertible_contactRho hα x).self_apply_inverse β) w
  rw [contactRho_apply, apply_contactRho_inverse hα x β] at hu
  simp only [smul_apply, contactPi_apply, map_sub, map_neg, map_smul, sub_apply, neg_apply,
    SmoothTwoForm.flat_apply, eval₂_apply, mextDerivₗ_apply, hα.mextDeriv_reebVectorField_left,
    smul_eq_mul, mul_zero, sub_zero, add_apply, degreeOneEquiv_apply_apply_vec]; linarith

private theorem contactPi_flat [FiniteDimensional ℝ E] {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm) (x : M) (v : TangentSpace I x) :
    contactPi α x ((2⁻¹ : ℝ) • SmoothTwoForm.flat (mextDerivₗ I 1 α) x v) =
      -v + α.val x ![v] • α.reebVectorField x := by
  have hdec : (2⁻¹ : ℝ) • SmoothTwoForm.flat (mextDerivₗ I 1 α) x v =
      contactRho α x v + α.val x ![v] • degreeOneEquiv α x := by
    ext w; simp [contactRho_apply, SmoothTwoForm.flat_apply, eval₂_apply, mextDerivₗ_apply]
  rw [hdec, map_add, map_smul, contactPi_self hα x, smul_zero, add_zero, contactPi_apply,
    (isInvertible_contactRho hα x).inverse_apply_self, contactRho_apply,
    hα.mextDeriv_reebVectorField_right, hα.apply_reebVectorField]
  simp only [mul_zero, zero_sub, mul_one, neg_smul, sub_neg_eq_add]

private theorem contactPi_skew [FiniteDimensional ℝ E] {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm) (x : M) (β₁ β₂ : TangentSpace I x →L[ℝ] ℝ) :
    β₁ (contactPi α x β₂) + β₂ (contactPi α x β₁) = 0 := by
  set u₁ := (contactRho α x).inverse β₁; set u₂ := (contactRho α x).inverse β₂
  have hβ₁ := ((isInvertible_contactRho hα x).self_apply_inverse β₁).symm
  have hβ₂ := ((isInvertible_contactRho hα x).self_apply_inverse β₂).symm
  have h1 : β₁ (contactPi α x β₂) = -contactRho α x u₁ u₂ -
      β₂ (α.reebVectorField x) * contactRho α x u₁ (α.reebVectorField x) := by
    rw [contactPi_apply, map_sub, map_neg, map_smul, smul_eq_mul, ← hβ₁]
  have h2 : β₂ (contactPi α x β₁) = -contactRho α x u₂ u₁ -
      β₁ (α.reebVectorField x) * contactRho α x u₂ (α.reebVectorField x) := by
    rw [contactPi_apply, map_sub, map_neg, map_smul, smul_eq_mul, ← hβ₂]
  have hξ1 : contactRho α x u₁ (α.reebVectorField x) = β₁ (α.reebVectorField x) := by rw [← hβ₁]
  have hξ2 : contactRho α x u₂ (α.reebVectorField x) = β₂ (α.reebVectorField x) := by rw [← hβ₂]
  have hsk : contactRho α x u₁ u₂ + contactRho α x u₂ u₁ =
      -2 * (β₁ (α.reebVectorField x) * β₂ (α.reebVectorField x)) := by
    simp only [contactRho_apply, TauCeti.mextDeriv_apply_swap α.val x u₂ u₁]
    rw [show u₁ = (contactRho α x).inverse β₁ from rfl,
      show u₂ = (contactRho α x).inverse β₂ from rfl,
      apply_contactRho_inverse hα x β₁, apply_contactRho_inverse hα x β₂]
    ring
  rw [h1, h2, hξ1, hξ2]; linarith

private theorem contMDiff_contactPi [FiniteDimensional ℝ E] {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm) : ContMDiff I (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] E)
        (E := fun y : M ↦ CotangentFiber I M y →L[ℝ] TangentSpace I y) x (contactPi α x)) := by
  have hinv := ((contMDiff_contactRho α).clm_bundle_inverse
    (isInvertible_contactRho hα)).clm_bundle_neg
  let rk (x : M) : CotangentFiber I M x →L[ℝ] TangentSpace I x :=
    have : IsNormableSpace ℝ (TangentSpace I x) := isNormableSpace_of_finiteDimensional;
    (ContinuousLinearMap.apply ℝ ℝ (α.reebVectorField x)).smulRight (α.reebVectorField x)
  have hsmul : ContMDiff I (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] E)
        (E := fun y : M ↦ CotangentFiber I M y →L[ℝ] TangentSpace I y) x (rk x)) := by
    rw [TauCeti.contMDiff_hom_bundle_iff]
    intro p
    have hR : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : TotalSpace (E →L[ℝ] ℝ) (CotangentFiber I M) ↦
          TotalSpace.mk' E q.proj (α.reebVectorField q.proj)) :=
      hα.contMDiff_reebVectorField.comp (Bundle.contMDiff_proj (CotangentFiber I M))
    have hid : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun q : TotalSpace (E →L[ℝ] ℝ) (CotangentFiber I M) ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun y ↦ TangentSpace I y →L[ℝ] Bundle.Trivial M ℝ y) q.proj q.snd) := contMDiff_id
    have hs := (contMDiffAt_of_trivialTotalSpace ((hid p).clm_bundle_apply (hR p))).smul_totalSpace
      (hR p)
    refine hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)
    exact TotalSpace.ext rfl (heq_of_eq rfl)
  exact (hinv.sub_sectionAlong hsmul).congr fun x ↦ TotalSpace.ext rfl (heq_of_eq
    (ContinuousLinearMap.ext fun β ↦ by simp [contactPi_apply, rk]))

/-- Pointwise Poon--Wade linear generalized almost contact structure attached to a contact form
`α`: `Φ(X, β) = (π β, (1/2) ι_X dα)`, `E₊ = (0, α)`, `E₋ = (R_α, 0)`. -/
def linearOfContactForm [FiniteDimensional ℝ E] {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm) (x : M) : LinearGeneralizedAlmostContact (TangentSpace I x) where
  toLinearMap :=
    { toFun u := (contactPi α x u.2.toContinuousLinearMap,
        ((2⁻¹ : ℝ) • SmoothTwoForm.flat (mextDerivₗ I 1 α) x u.1).toLinearMap)
      map_add' u v := Prod.ext (by
        dsimp only
        have h2 : (u + v).2.toContinuousLinearMap =
            u.2.toContinuousLinearMap + v.2.toContinuousLinearMap :=
          ContinuousLinearMap.ext fun _ ↦ rfl
        rw [h2, map_add]; rfl)
        (LinearMap.ext fun _ ↦ by simp)
      map_smul' c u := Prod.ext (by
        dsimp only
        have h2 : (c • u).2.toContinuousLinearMap = c • u.2.toContinuousLinearMap :=
          ContinuousLinearMap.ext fun _ ↦ rfl
        rw [h2, map_smul]; rfl)
        (LinearMap.ext fun w ↦ by
          simp [SmoothTwoForm.flat_apply, eval₂_apply, mextDerivₗ_apply]; ring) }
  ePlus := (0, (degreeOneEquiv α x).toLinearMap)
  eMinus := (α.reebVectorField x, 0)
  skew_pairing u v := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, generalizedPairing_apply,
      ContinuousLinearMap.coe_coe, smul_apply, SmoothTwoForm.flat_apply, eval₂_apply,
      mextDerivₗ_apply, smul_eq_mul, TauCeti.mextDeriv_apply_swap α.val x v.1 u.1]
    have hs := contactPi_skew hα x u.2.toContinuousLinearMap v.2.toContinuousLinearMap
    simp only [LinearMap.coe_toContinuousLinearMap'] at hs; linarith
  sq_eq u := by
    rcases u with ⟨X, β⟩; refine Prod.ext ?_ (LinearMap.ext fun w ↦ ?_)
    · have hf : ((2⁻¹ : ℝ) • SmoothTwoForm.flat (mextDerivₗ I 1 α) x
          X).toLinearMap.toContinuousLinearMap =
          (2⁻¹ : ℝ) • SmoothTwoForm.flat (mextDerivₗ I 1 α) x X := by ext v; simp
      simp only [LinearMap.coe_mk, AddHom.coe_mk, hf, contactPi_flat hα x X,
        generalizedPairing_apply, map_zero, LinearMap.zero_apply, zero_add, add_zero,
        smul_zero, degreeOneEquiv_coe_apply, Prod.fst_add, Prod.fst_neg, Prod.smul_fst]
    · simpa [generalizedPairing_apply, degreeOneEquiv_coe_apply] using DFunLike.congr_fun
        (flat_contactPi hα x β.toContinuousLinearMap) w
  pairing_ePlus_self := by
    simp only [generalizedPairing_apply, degreeOneEquiv_coe_apply]
    have h0 : (α.val x) ![0] = 0 := by simpa using (α.val x).map_coord_zero 0 rfl
    simp [h0]
  pairing_eMinus_self := by simp
  pairing_ePlus_eMinus := by
    simp [generalizedPairing_apply, degreeOneEquiv_coe_apply, hα.apply_reebVectorField]

/-- Pointwise evaluation of `linearOfContactForm`. -/
@[simp] theorem linearOfContactForm_apply [FiniteDimensional ℝ E] {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm) (x : M) (u : TangentSpace I x × Module.Dual ℝ (TangentSpace I x)) :
    linearOfContactForm hα x u = (contactPi α x u.2.toContinuousLinearMap,
      ((2⁻¹ : ℝ) • SmoothTwoForm.flat (mextDerivₗ I 1 α) x u.1).toLinearMap) := by rfl

/-- `ePlus` of `linearOfContactForm`. -/
@[simp] theorem linearOfContactForm_ePlus [FiniteDimensional ℝ E] {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm) (x : M) :
    (linearOfContactForm hα x).ePlus = (0, (degreeOneEquiv α x).toLinearMap) := by rfl

/-- `eMinus` of `linearOfContactForm`. -/
@[simp] theorem linearOfContactForm_eMinus [FiniteDimensional ℝ E] {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm) (x : M) :
    (linearOfContactForm hα x).eMinus = (α.reebVectorField x, 0) := by rfl

/-- The Poon--Wade generalized almost contact structure `ofContactForm α hα` induced by a contact
form `α` on `M`. -/
def ofContactForm [FiniteDimensional ℝ E] (α : SmoothForm I M ℝ 1) (hα : α.IsContactForm) :
    AlmostGeneralizedContactStructure I M where
  atPoint x := linearOfContactForm hα x
  ePlusSection := (0, α)
  eMinusSection := (⟨α.reebVectorField, hα.contMDiff_reebVectorField⟩, 0)
  ePlus_eq x := by simp
  eMinus_eq x := by simp
  contMDiff_toEndomorphism := by
    rw [TauCeti.contMDiff_hom_bundle_iff]
    let TI := I.prod 𝓘(ℝ, E × (E →L[ℝ] ℝ))
    let Fib := GeneralizedTangentFiber I M
    let Tot := TotalSpace (E × (E →L[ℝ] ℝ)) Fib
    let B₀ : SmoothTwoForm I M := (2⁻¹ : ℝ) • mextDerivₗ I 1 α
    have hmain : ContMDiff TI TI ∞
        (fun p : Tot ↦ TotalSpace.mk' (E × (E →L[ℝ] ℝ)) (E := Fib) p.proj
          (contactPi α p.proj p.snd.2, SmoothTwoForm.flat B₀ p.proj p.snd.1)) := fun p ↦ by
      have hp : ContMDiffAt TI (I.prod 𝓘(ℝ, E)) ∞
          (fun q : Tot ↦ TotalSpace.mk' E q.proj q.snd.1) p ∧
          ContMDiffAt TI (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
          (fun q : Tot ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := CotangentFiber I M) q.proj q.snd.2) p :=
        (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I)
          (E₂ := CotangentFiber I M)).mp contMDiffAt_id
      have hproj : ContMDiffAt TI I ∞ (fun q : Tot ↦ q.proj) p :=
        (contMDiff_proj _).contMDiffAt
      have hflt : ContMDiffAt TI (I.prod 𝓘(ℝ, E →L[ℝ] (E →L[ℝ] ℝ))) ∞
          (fun q : Tot ↦ TotalSpace.mk' (E →L[ℝ] (E →L[ℝ] ℝ))
            (E := fun y : M ↦ TangentSpace I y →L[ℝ] CotangentFiber I M y)
            q.proj (SmoothTwoForm.flat B₀ q.proj)) p :=
        ((SmoothTwoForm.contMDiff_flat B₀).contMDiffAt (x := p.proj)).comp p hproj
      exact (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I)
        (E₂ := CotangentFiber I M)).mpr ⟨((contMDiff_contactPi hα p.proj).comp p
          hproj).clm_bundle_apply hp.2, hflt.clm_bundle_apply hp.1⟩
    refine hmain.congr fun p ↦ TotalSpace.ext rfl (heq_of_eq ?_)
    rw [LinearGeneralizedAlmostContact.toContinuousEndomorphism_apply, linearOfContactForm_apply]
    refine Prod.ext (congrArg (contactPi α p.proj) (ContinuousLinearMap.ext fun _ ↦ rfl))
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [B₀, SmoothTwoForm.flat_apply, eval₂_apply, mextDerivₗ_apply]

/-- Pointwise structure of `ofContactForm α hα`. -/
@[simp] theorem ofContactForm_atPoint [FiniteDimensional ℝ E] (α : SmoothForm I M ℝ 1)
    (hα : α.IsContactForm) (x : M) :
    (ofContactForm α hα).atPoint x = linearOfContactForm hα x := by rfl

/-- `ePlusSection` of `ofContactForm α hα`. -/
@[simp] theorem ofContactForm_ePlusSection [FiniteDimensional ℝ E] (α : SmoothForm I M ℝ 1)
    (hα : α.IsContactForm) : (ofContactForm α hα).ePlusSection = (0, α) := by rfl

/-- `eMinusSection` of `ofContactForm α hα`. -/
@[simp] theorem ofContactForm_eMinusSection [FiniteDimensional ℝ E] (α : SmoothForm I M ℝ 1)
    (hα : α.IsContactForm) : (ofContactForm α hα).eMinusSection =
      (⟨α.reebVectorField, hα.contMDiff_reebVectorField⟩, 0) := by rfl

private theorem mem_lMinus_linearOfContactForm_iff [FiniteDimensional ℝ E]
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm) (x : M)
    (X₁ X₂ : TangentSpace I x) (β₁ β₂ : Module.Dual ℝ (TangentSpace I x)) :
    ((1 : ℂ) ⊗ₜ[ℝ] (X₁, β₁) + Complex.I ⊗ₜ[ℝ] (X₂, β₂)) ∈ (linearOfContactForm hα x).lMinus ↔
      (∀ v, β₁ v = (2⁻¹ : ℝ) * mextDeriv α.val x ![X₂, v]) ∧
        (∀ v, β₂ v = -((2⁻¹ : ℝ) * mextDeriv α.val x ![X₁, v])) := by
  rw [lMinus_def', Submodule.mem_sup]; constructor
  · rintro ⟨_, hz₁, _, hz₂, hz⟩; rcases Submodule.mem_span_singleton.mp hz₁ with ⟨c, rfl⟩
    obtain ⟨⟨X, γ⟩, hker, rfl⟩ := ((linearOfContactForm hα x).mem_eigOneZero_iff_exists _).mp hz₂
    rw [LinearGeneralizedAlmostContact.mem_kerPair_iff] at hker
    simp only [linearOfContactForm_ePlus, linearOfContactForm_eMinus, generalizedPairing_apply,
      map_zero, LinearMap.zero_apply, zero_add, add_zero, degreeOneEquiv_coe_apply] at hker
    obtain ⟨hre, him⟩ := split_l_mem hz
    simp only [linearOfContactForm_eMinus, linearOfContactForm_apply] at hre him
    have hX₁ : c.re • α.reebVectorField x + X = X₁ := by simpa using congrArg Prod.fst hre
    have hX₂ : c.im • α.reebVectorField x - contactPi α x γ.toContinuousLinearMap = X₂ := by
      simpa using congrArg Prod.fst him
    have hβ₁ : γ = β₁ := by simpa using congrArg Prod.snd hre
    have hβ₂ : -((2⁻¹ : ℝ) • SmoothTwoForm.flat (mextDerivₗ I 1 α) x X).toLinearMap = β₂ := by
      simpa using congrArg Prod.snd him
    have hfl := flat_contactPi hα x γ.toContinuousLinearMap
    rw [show γ.toContinuousLinearMap (α.reebVectorField x) = 0 from hker.2, zero_smul, add_zero]
      at hfl
    refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
    · have h2 := DFunLike.congr_fun hfl v
      have hsub : contactPi α x γ.toContinuousLinearMap = c.im • α.reebVectorField x - X₂ := by
        rw [← hX₂]; abel
      simp only [hsub, map_sub, map_smul, smul_apply, sub_apply, neg_apply,
        SmoothTwoForm.flat_apply, eval₂_apply, mextDerivₗ_apply,
        hα.mextDeriv_reebVectorField_left, LinearMap.coe_toContinuousLinearMap',
        smul_eq_mul, mul_zero, zero_sub] at h2
      rw [← hβ₁]; linarith
    · rw [← hβ₂, ← hX₁]
      have hdx : mextDeriv α.val x ![c.re • α.reebVectorField x + X, v] =
          mextDeriv α.val x ![X, v] := by
        rw [SmoothForm.mextDeriv_eq_bilinFormAt, map_add, map_smul, LinearMap.add_apply,
          LinearMap.smul_apply, smul_eq_mul, ← SmoothForm.mextDeriv_eq_bilinFormAt,
          ← SmoothForm.mextDeriv_eq_bilinFormAt, hα.mextDeriv_reebVectorField_left, mul_zero,
          zero_add]
      rw [hdx]
      simp [mextDerivₗ_apply]
  · rintro ⟨hβ₁, hβ₂⟩; let c : ℂ := ⟨α.val x ![X₁], α.val x ![X₂]⟩
    let X : TangentSpace I x := X₁ - α.val x ![X₁] • α.reebVectorField x
    have hαX : α.val x ![X] = 0 := by
      rw [← degreeOneEquiv_apply_apply_vec]
      dsimp only [X]
      rw [map_sub, map_smul, smul_eq_mul]
      simp [degreeOneEquiv_apply_apply_vec, hα.apply_reebVectorField]
    have hβ₁_eq : β₁.toContinuousLinearMap =
        (2⁻¹ : ℝ) • SmoothTwoForm.flat (mextDerivₗ I 1 α) x X₂ := by
      ext v; simp [hβ₁ v, SmoothTwoForm.flat_apply, eval₂_apply, mextDerivₗ_apply]
    have hβ₁ξ : β₁ (α.reebVectorField x) = 0 := by
      rw [hβ₁, hα.mextDeriv_reebVectorField_right, mul_zero]
    refine ⟨c • ((1 : ℂ) ⊗ₜ[ℝ] (linearOfContactForm hα x).eMinus),
      Submodule.mem_span_singleton.mpr ⟨c, rfl⟩,
      (1 : ℂ) ⊗ₜ[ℝ] (X, β₁) - Complex.I ⊗ₜ[ℝ] (linearOfContactForm hα x (X, β₁)),
      ((linearOfContactForm hα x).mem_eigOneZero_iff_exists _).mpr ⟨(X, β₁), by
        rw [LinearGeneralizedAlmostContact.mem_kerPair_iff]
        simp [generalizedPairing_apply, degreeOneEquiv_coe_apply, hαX, hβ₁ξ], rfl⟩,
      eq_of_split_l (Prod.ext (by simp [c, X]) (by simp)) (Prod.ext ?_ (LinearMap.ext fun v ↦ ?_))⟩
    · simp only [Prod.fst_sub, Prod.smul_fst, linearOfContactForm_eMinus,
        linearOfContactForm_apply, c]; rw [hβ₁_eq, contactPi_flat hα x X₂]; abel
    · simp [X, SmoothTwoForm.flat_apply, eval₂_apply, mextDerivₗ_apply,
        hα.mextDeriv_reebVectorField_left, hβ₂ v]

private theorem isLMinusClosed_ofContactForm_aux [FiniteDimensional ℝ E]
    (B₀ : SmoothTwoForm I M) (hB₀ : B₀.IsClosed) (s₁ s₂ : ComplexGeneralizedSection I M)
    (hs₁₁ : s₁.1.2 = B₀.interior s₁.2.1) (hs₁₂ : s₁.2.2 = -B₀.interior s₁.1.1)
    (hs₂₁ : s₂.1.2 = B₀.interior s₂.2.1) (hs₂₂ : s₂.2.2 = -B₀.interior s₂.1.1) :
    (complexCourantBracket s₁ s₂).1.2 = B₀.interior (complexCourantBracket s₁ s₂).2.1 ∧
      (complexCourantBracket s₁ s₂).2.2 = -B₀.interior (complexCourantBracket s₁ s₂).1.1 := by
  have hev_neg (X : VSec I M) (y v) : (-B₀.interior X).val y ![v] = -B₀.val y ![X y, v] := by
    rw [SmoothForm.neg_toRoughForm, Pi.neg_apply, neg_apply,
      interior_form2_apply]
  have hsw (y) (u v : TangentSpace I y) : B₀.val y ![u, v] = -B₀.val y ![v, u] := by
    simpa [eval₂_apply] using B₀.eval₂_swap y u v
  have hpair_re : courantPairing s₁.1 s₂.1 = courantPairing s₁.2 s₂.2 := by
    ext y; simp only [courantPairing_apply, hs₁₁, hs₁₂, hs₂₁, hs₂₂, interior_form2_apply, hev_neg]
    rw [hsw y (s₁.2.1 y), hsw y (s₂.2.1 y)]; ring
  have hpair_im : courantPairing s₁.1 s₂.2 + courantPairing s₁.2 s₂.1 = 0 := by
    ext y; simp only [ContMDiffMap.coe_add, Pi.add_apply, courantPairing_apply,
      ContMDiffMap.coe_zero, Pi.zero_apply, hs₁₁, hs₁₂, hs₂₁, hs₂₂, interior_form2_apply, hev_neg]
    rw [hsw y (s₁.2.1 y), hsw y (s₁.1.1 y)]; ring
  have hcd (f : C^∞⟮I, M; ℝ⟯) :
      ((2⁻¹ : ℝ) • courantDiffLift (I := I) f).2 =
        (2⁻¹ : ℝ) • mextDerivₗ I 0 (SmoothForm.ofFunction f) := by
    rw [← courantDiffLift_snd]; rfl
  have hdiff_sub :
      ((2⁻¹ : ℝ) • courantDiffLift (courantPairing s₁.1 s₂.1)).2 -
        ((2⁻¹ : ℝ) • courantDiffLift (courantPairing s₁.2 s₂.2)).2 = 0 := by
    rw [hcd, hcd, hpair_re, sub_self]
  have hdiff_add :
      ((2⁻¹ : ℝ) • courantDiffLift (courantPairing s₁.1 s₂.2)).2 +
        ((2⁻¹ : ℝ) • courantDiffLift (courantPairing s₁.2 s₂.1)).2 = 0 := by
    rw [hcd, hcd, ← smul_add, ← map_add (mextDerivₗ I 0),
      ← SmoothForm.ofFunctionLinearMap_apply, ← SmoothForm.ofFunctionLinearMap_apply,
      ← map_add (SmoothForm.ofFunctionLinearMap (I := I) (M := M)), hpair_im, map_zero, map_zero,
      smul_zero]
  have hm_closed (X' : VSec I M) :
      mextDerivₗ I 1 (B₀.interior X') = SmoothForm.lieDeriv X' B₀ :=
    (SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed X' hB₀).symm
  have hm_closed_neg (X' : VSec I M) :
      mextDerivₗ I 1 (-B₀.interior X') = -SmoothForm.lieDeriv X' B₀ := by
    rw [map_neg, hm_closed]
  have hld_neg (X' : VSec I M) (α' : SmoothForm I M ℝ 1) :
      SmoothForm.lieDeriv X' (-α') = -SmoothForm.lieDeriv X' α' :=
    LinearMap.map_neg (SmoothForm.lieDeriv (I := I) (M := M) (F := ℝ) (k := 1) X') α'
  have hd_re1 : (dorfmanBracket s₁.1 s₂.1).2 =
      B₀.interior ((LieAlgebroid.tangent I M).bracket s₁.1.1 s₂.2.1) +
        (SmoothForm.lieDeriv s₁.1.1 B₀).interior s₂.2.1 -
        (SmoothForm.lieDeriv s₁.2.1 B₀).interior s₂.1.1 := by
    rw [dorfmanBracket_snd, hs₁₁, hs₂₁, hm_closed, SmoothForm.lieDeriv_interior]
  have hd_re2 : (dorfmanBracket s₁.2 s₂.2).2 =
      -B₀.interior ((LieAlgebroid.tangent I M).bracket s₁.2.1 s₂.1.1) -
        (SmoothForm.lieDeriv s₁.2.1 B₀).interior s₂.1.1 +
        (SmoothForm.lieDeriv s₁.1.1 B₀).interior s₂.2.1 := by
    rw [dorfmanBracket_snd, hs₁₂, hs₂₂, hm_closed_neg, hld_neg,
      SmoothForm.interior_neg, SmoothForm.lieDeriv_interior]; abel
  have hd_im1 : (dorfmanBracket s₁.1 s₂.2).2 =
      -B₀.interior ((LieAlgebroid.tangent I M).bracket s₁.1.1 s₂.1.1) -
        (SmoothForm.lieDeriv s₁.1.1 B₀).interior s₂.1.1 -
        (SmoothForm.lieDeriv s₁.2.1 B₀).interior s₂.2.1 := by
    rw [dorfmanBracket_snd, hs₁₁, hs₂₂, hm_closed, hld_neg, SmoothForm.lieDeriv_interior]; abel
  have hd_im2 : (dorfmanBracket s₁.2 s₂.1).2 =
      B₀.interior ((LieAlgebroid.tangent I M).bracket s₁.2.1 s₂.2.1) +
        (SmoothForm.lieDeriv s₁.2.1 B₀).interior s₂.2.1 +
        (SmoothForm.lieDeriv s₁.1.1 B₀).interior s₂.1.1 := by
    rw [dorfmanBracket_snd, hs₁₂, hs₂₁, hm_closed_neg, SmoothForm.interior_neg,
      SmoothForm.lieDeriv_interior]; abel
  refine ⟨?_, ?_⟩
  · rw [complexCourantBracket_fst, complexCourantBracket_snd, Prod.snd_sub, Prod.fst_add,
      courantBracket_def, courantBracket_def, Prod.snd_sub, Prod.snd_sub, courantBracket_fst,
      courantBracket_fst, sub_sub_sub_comm, hdiff_sub, sub_zero, hd_re1, hd_re2,
      SmoothForm.interior_add_field]
    abel
  · rw [complexCourantBracket_snd, complexCourantBracket_fst, Prod.snd_add, Prod.fst_sub,
      courantBracket_def, courantBracket_def, Prod.snd_sub, Prod.snd_sub, courantBracket_fst,
      courantBracket_fst, sub_add_sub_comm, hdiff_add, sub_zero, hd_im1, hd_im2,
      SmoothForm.interior_sub_field]
    abel

/-- For every contact form `α`, `(ofContactForm α hα).IsLMinusClosed` holds. -/
theorem isLMinusClosed_ofContactForm [FiniteDimensional ℝ E] (α : SmoothForm I M ℝ 1)
    (hα : α.IsContactForm) : (ofContactForm α hα).IsLMinusClosed := by
  let B₀ : SmoothTwoForm I M := (2⁻¹ : ℝ) • mextDerivₗ I 1 α
  have hB₀ : B₀.IsClosed := by
    rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, map_smul,
      (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero (mextDerivₗ I 1 α)).mp
        (SmoothForm.isClosed_mextDerivₗ α), smul_zero]
  have hchar (s : ComplexGeneralizedSection I M)
      (hs : ∀ y, s.evalAt y ∈ ((ofContactForm α hα).atPoint y).lMinus) :
      s.1.2 = B₀.interior s.2.1 ∧ s.2.2 = -B₀.interior s.1.1 := by
    have hpt (y : M) := (mem_lMinus_linearOfContactForm_iff hα y (s.1.1 y) (s.2.1 y)
      (degreeOneEquiv s.1.2 y).toLinearMap (degreeOneEquiv s.2.2 y).toLinearMap).mp
      (by simpa [evalAt_def'] using hs y)
    refine ⟨?_, ?_⟩ <;> (ext y v; have hv : v = ![v 0] := by ext i; fin_cases i; rfl)
    · rw [hv, interior_form2_apply]
      simpa [B₀, degreeOneEquiv_coe_apply, mextDerivₗ_apply] using (hpt y).1 (v 0)
    · rw [hv, SmoothForm.neg_toRoughForm, Pi.neg_apply, neg_apply,
        interior_form2_apply]
      simpa [B₀, degreeOneEquiv_coe_apply, mextDerivₗ_apply] using (hpt y).2 (v 0)
  rw [isLMinusClosed_iff']; intro s₁ s₂ hs₁ hs₂ x
  obtain ⟨hs₁₁, hs₁₂⟩ := hchar s₁ hs₁; obtain ⟨hs₂₁, hs₂₂⟩ := hchar s₂ hs₂
  rw [evalAt_def', ofContactForm_atPoint, mem_lMinus_linearOfContactForm_iff hα]
  obtain ⟨h12, h22⟩ := isLMinusClosed_ofContactForm_aux B₀ hB₀ s₁ s₂ hs₁₁ hs₁₂ hs₂₁ hs₂₂
  refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
  · have h := congrArg (fun σ : SmoothForm I M ℝ 1 ↦ σ.val x ![v]) h12
    rw [interior_form2_apply] at h
    simpa [B₀, degreeOneEquiv_coe_apply, mextDerivₗ_apply] using h
  · have h := congrArg (fun σ : SmoothForm I M ℝ 1 ↦ σ.val x ![v]) h22
    rw [SmoothForm.neg_toRoughForm, Pi.neg_apply, neg_apply,
      interior_form2_apply] at h
    simpa [B₀, degreeOneEquiv_coe_apply, mextDerivₗ_apply] using h

/-- Every contact form induces a generalized contact structure (`IsLMinusClosed`). -/
theorem isGeneralizedContact_ofContactForm [FiniteDimensional ℝ E] (α : SmoothForm I M ℝ 1)
    (hα : α.IsContactForm) : (ofContactForm α hα).IsGeneralizedContact :=
  ((ofContactForm α hα).isGeneralizedContact_iff).mpr (Or.inr (isLMinusClosed_ofContactForm α hα))

/-- In dimension at least `3`, `ofContactForm α hα` is never `L⁺`-closed. -/
theorem not_isLPlusClosed_ofContactForm [FiniteDimensional ℝ E] [T2Space M] [Nonempty M]
    (α : SmoothForm I M ℝ 1) (hα : α.IsContactForm) (hdim : 3 ≤ Module.finrank ℝ E) :
    ¬ (ofContactForm α hα).IsLPlusClosed := by
  intro hL; obtain ⟨x₀⟩ := ‹Nonempty M›; have hker := hα.finrank_kerDistribution_add_one x₀
  have : Nontrivial (α.kerDistribution x₀) := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨⟨v₀, hv₀⟩, hv₀_ne⟩ := exists_ne (0 : α.kerDistribution x₀)
  have hv₀_0 : α.val x₀ ![v₀] = 0 := (TauCeti.SmoothForm.mem_kerDistribution).mp hv₀
  have hw_ex : ¬ ∀ w₀ : TangentSpace I x₀, α.val x₀ ![w₀] = 0 → mextDeriv α.val x₀ ![v₀, w₀] = 0 :=
    fun h ↦ hv₀_ne (Subtype.ext ((TauCeti.SmoothForm.isContactForm_iff.mp hα x₀).2 v₀ hv₀_0 h))
  push Not at hw_ex; obtain ⟨w₀, hw₀_0, hd_ne⟩ := hw_ex
  have mkZ (u₀ : TangentSpace I x₀) (hu₀ : α.val x₀ ![u₀] = 0) :
      ∃ Z : VSec I M, Z x₀ = u₀ ∧ ∀ y, α.val y ![Z y] = 0 := by
    obtain ⟨Z₀, hZ₀, hZ₀x⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u₀
    refine ⟨⟨fun y ↦ Z₀ y - degreeOneEquiv α y (Z₀ y) • α.reebVectorField y,
        hZ₀.sub_section ((contMDiff_form1_apply α hZ₀).smul_section hα.contMDiff_reebVectorField)⟩,
      by simp [hZ₀x, degreeOneEquiv_apply_apply_vec, hu₀], fun y ↦ ?_⟩
    rw [← degreeOneEquiv_apply_apply_vec]
    change degreeOneEquiv α y (Z₀ y - degreeOneEquiv α y (Z₀ y) • α.reebVectorField y) = 0
    rw [map_sub, map_smul, smul_eq_mul, degreeOneEquiv_apply_apply_vec,
      degreeOneEquiv_apply_apply_vec, hα.apply_reebVectorField]
    ring
  obtain ⟨X, hXx, hαX⟩ := mkZ v₀ hv₀_0; obtain ⟨Y, hYx, hαY⟩ := mkZ w₀ hw₀_0
  let B₀ : SmoothTwoForm I M := (2⁻¹ : ℝ) • mextDerivₗ I 1 α
  let s₁ : ComplexGeneralizedSection I M := ((X, 0), (0, -B₀.interior X))
  let s₂ : ComplexGeneralizedSection I M := ((Y, 0), (0, -B₀.interior Y))
  have hs_mem (Z : VSec I M) (hαZ : ∀ y, α.val y ![Z y] = 0) (y : M) :
      ComplexGeneralizedSection.evalAt ((Z, 0), (0, -B₀.interior Z)) y ∈
        ((ofContactForm α hα).atPoint y).lPlus := by
    rw [ofContactForm_atPoint, lPlus_def']
    refine Submodule.mem_sup_right (((linearOfContactForm hα y).mem_eigOneZero_iff_exists _).mpr
      ⟨(Z y, 0), ?_, ?_⟩)
    · rw [LinearGeneralizedAlmostContact.mem_kerPair_iff]
      simp [generalizedPairing_apply, degreeOneEquiv_coe_apply, hαZ y]
    · rw [evalAt_def']
      apply complexification_ext
      · simp
      · simp only [map_add, imaginaryPart_tmul, Complex.I_im, Complex.one_im, zero_smul, one_smul,
          zero_add, linearOfContactForm_apply]
        refine Prod.ext (by simp) (LinearMap.ext fun u ↦ by
          simp [B₀, mextDerivₗ_apply, SmoothTwoForm.flat_apply, eval₂_apply])
  have hbr := (isLPlusClosed_iff' (ofContactForm α hα)).mp hL (hs_mem X hαX) (hs_mem Y hαY) x₀
  have hp := ((ofContactForm α hα).atPoint x₀).complexPairing_lPlus
    (Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨1, one_smul _ _⟩)) hbr
  have hre := congrArg Complex.re hp
  simp only [ofContactForm_atPoint, linearOfContactForm_ePlus, evalAt_def', map_add,
    complexPairing_tmul, _root_.one_mul, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero,
    generalizedPairing_apply, map_zero, degreeOneEquiv_coe_apply, Complex.zero_re] at hre
  have hXY : (complexCourantBracket s₁ s₂).1.1 x₀ = mlieBracket I X Y x₀ := by
    simp [complexCourantBracket_fst, s₁, s₂, courantBracket_fst]
  rw [hXY] at hre
  have hm := mextDeriv_apply_one (x := x₀) (φ := α) (mdiffAt_sec X x₀) (mdiffAt_sec Y x₀)
  have hdx : mvfderiv I (fun y ↦ α.val y ![X y]) x₀ = 0 := by
    rw [show (fun y ↦ α.val y ![X y]) = fun _ ↦ (0 : ℝ) from funext hαX, mvfderiv_const]
  have hdy : mvfderiv I (fun y ↦ α.val y ![Y y]) x₀ = 0 := by
    rw [show (fun y ↦ α.val y ![Y y]) = fun _ ↦ (0 : ℝ) from funext hαY, mvfderiv_const]
  simp only [hXx, hYx, hdx, hdy, zero_apply, sub_zero, hre] at hm
  exact hd_ne hm

/-- In dimension at least `3`, `ofContactForm α hα` is never strong (`IsStrong`). -/
theorem not_isStrong_ofContactForm [FiniteDimensional ℝ E] [T2Space M] [Nonempty M]
    (α : SmoothForm I M ℝ 1) (hα : α.IsContactForm) (hdim : 3 ≤ Module.finrank ℝ E) :
    ¬ (ofContactForm α hα).IsStrong := fun h ↦ not_isLPlusClosed_ofContactForm α hα hdim
  ((AlmostGeneralizedContactStructure.isStrong_iff _).mp h).1

/-- In dimension at least `3`, `ofContactForm α hα` is never normal (`IsNormal`). -/
theorem not_isNormal_ofContactForm [FiniteDimensional ℝ E] [T2Space M] [Nonempty M]
    (α : SmoothForm I M ℝ 1) (hα : α.IsContactForm) (hdim : 3 ≤ Module.finrank ℝ E) :
    ¬ (ofContactForm α hα).IsNormal := fun h ↦ not_isLPlusClosed_ofContactForm α hα hdim
  ((AlmostGeneralizedContactStructure.isNormal_iff _).mp h).1

end ExampleContactForm

end PaperLib.GeneralizedContact

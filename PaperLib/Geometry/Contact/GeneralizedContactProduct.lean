module

public import PaperLib.Geometry.Contact.GeneralizedContact

-- Proof-only: expose unexposed `GeneralizedContact` definitions for local bridge lemmas.
import all PaperLib.Geometry.Contact.GeneralizedContact
import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Translate

/-!
# Product Almost Generalized Complex Structures from Generalized Contact Manifolds

Pointwise and smooth product construction (Gomez--Talvacchia) producing an almost generalized
complex structure on `M₁ × M₂` from two generalized almost contact structures `(Φ₁, E₊₁, E₋₁)` on
`M₁` and `(Φ₂, E₊₂, E₋₂)` on `M₂`, together with Courant integrability and `B`-field invariance of
almost generalized complex structures.

## Main declarations

- `PaperLib.GeneralizedContact.IsIntegrableGeneralizedComplex`,
  `PaperLib.GeneralizedContact.isIntegrableGeneralizedComplex_iff`,
  `PaperLib.GeneralizedContact.IsIntegrableGeneralizedComplex.bFieldTransform`,
  `PaperLib.GeneralizedContact.isIntegrableGeneralizedComplex_bFieldTransform_iff`:
  Courant integrability of almost generalized complex structures and invariance under closed
  `B`-field gauge transforms.
- `PaperLib.GeneralizedContact.LinearGeneralizedAlmostContact.prodInl`,
  `PaperLib.GeneralizedContact.LinearGeneralizedAlmostContact.prodInr`,
  `PaperLib.GeneralizedContact.LinearGeneralizedAlmostContact.prodGeneralizedComplex`,
  `PaperLib.GeneralizedContact.LinearGeneralizedAlmostContact.prodPlusVec`,
  `PaperLib.GeneralizedContact.LinearGeneralizedAlmostContact.prodMinusVec`,
  `PaperLib.GeneralizedContact.LinearGeneralizedAlmostContact.mem_complexPlusIEigenspace_prod_iff`,
  `PaperLib.GeneralizedContact.LinearGeneralizedAlmostContact.complexPlusIEigenspace_prod`:
  pointwise linear product construction and characterization of its `+i`-eigenspace.
- `PaperLib.GeneralizedContact.AlmostGeneralizedContactStructure.prodGeneralizedComplex`,
  `PaperLib.GeneralizedContact.AlmostGeneralizedContactStructure.atPoint_prodGeneralizedComplex`:
  smooth product almost generalized complex structure on `M₁ × M₂`.

## References

* Janet Talvacchia, *CR structures, k-contact structures, and generalized Sasakian structures*,
  arXiv:2408.13835 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Manifold PaperLib TauCeti VectorField
open scoped ContDiff Manifold TensorProduct Topology

namespace PaperLib.GeneralizedContact

/-! ### Private Bridge Helpers -/

section PrivateBridge

private theorem lPlus_def' {V : Type*} [AddCommGroup V] [Module ℝ V]
    (𝓟 : LinearGeneralizedAlmostContact V) :
    𝓟.lPlus = (ℂ ∙ ((1 : ℂ) ⊗ₜ[ℝ] 𝓟.ePlus)) ⊔ 𝓟.eigOneZero := rfl

private theorem lMinus_def' {V : Type*} [AddCommGroup V] [Module ℝ V]
    (𝓟 : LinearGeneralizedAlmostContact V) :
    𝓟.lMinus = (ℂ ∙ ((1 : ℂ) ⊗ₜ[ℝ] 𝓟.eMinus)) ⊔ 𝓟.eigOneZero := rfl

private theorem evalAt_def' {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (s : ComplexGeneralizedSection I M) (x : M) :
    s.evalAt x =
      (1 : ℂ) ⊗ₜ[ℝ] (s.1.1 x, (SmoothForm.degreeOneEquiv s.1.2 x).toLinearMap) +
        Complex.I ⊗ₜ[ℝ] (s.2.1 x, (SmoothForm.degreeOneEquiv s.2.2 x).toLinearMap) := rfl

private theorem complexBFieldGauge_def' {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (B : SmoothForm I M ℝ 2) (s : ComplexGeneralizedSection I M) :
    complexBFieldGauge B s = (bFieldGauge B s.1, bFieldGauge B s.2) := rfl

private theorem complexCourantBracket_fst {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (s₁ s₂ : ComplexGeneralizedSection I M) :
    (complexCourantBracket s₁ s₂).1 = courantBracket s₁.1 s₂.1 - courantBracket s₁.2 s₂.2 := rfl

private theorem complexCourantBracket_snd {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (s₁ s₂ : ComplexGeneralizedSection I M) :
    (complexCourantBracket s₁ s₂).2 = courantBracket s₁.1 s₂.2 + courantBracket s₁.2 s₂.1 := rfl

private theorem isLPlusClosed_iff' {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (𝓟 : AlmostGeneralizedContactStructure I M) :
    𝓟.IsLPlusClosed ↔ ∀ ⦃s₁ s₂ : ComplexGeneralizedSection I M⦄,
      (∀ x, s₁.evalAt x ∈ (𝓟.atPoint x).lPlus) →
      (∀ x, s₂.evalAt x ∈ (𝓟.atPoint x).lPlus) →
      ∀ x, (complexCourantBracket s₁ s₂).evalAt x ∈ (𝓟.atPoint x).lPlus := Iff.rfl

private theorem isLMinusClosed_iff' {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (𝓟 : AlmostGeneralizedContactStructure I M) :
    𝓟.IsLMinusClosed ↔ ∀ ⦃s₁ s₂ : ComplexGeneralizedSection I M⦄,
      (∀ x, s₁.evalAt x ∈ (𝓟.atPoint x).lMinus) →
      (∀ x, s₂.evalAt x ∈ (𝓟.atPoint x).lMinus) →
      ∀ x, (complexCourantBracket s₁ s₂).evalAt x ∈ (𝓟.atPoint x).lMinus := Iff.rfl

end PrivateBridge

/-! ### Integrability of Almost Generalized Complex Structures -/

section Integrability

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- An almost generalized complex structure `𝓙` on `M` is **integrable** (a generalized complex
structure) if the `+i`-eigenbundle of `𝓙` is closed under the complexified Courant bracket. -/
def IsIntegrableGeneralizedComplex (𝓙 : PaperLib.AlmostGeneralizedComplexStructure I M) : Prop :=
  ∀ ⦃s₁ s₂ : ComplexGeneralizedSection I M⦄,
    (∀ x, s₁.evalAt x ∈ (𝓙.atPoint x).complexPlusIEigenspace) →
    (∀ x, s₂.evalAt x ∈ (𝓙.atPoint x).complexPlusIEigenspace) →
    ∀ x, (complexCourantBracket s₁ s₂).evalAt x ∈ (𝓙.atPoint x).complexPlusIEigenspace

/-- Unfolding characterization of `IsIntegrableGeneralizedComplex`. -/
@[grind =]
theorem isIntegrableGeneralizedComplex_iff (𝓙 : PaperLib.AlmostGeneralizedComplexStructure I M) :
    IsIntegrableGeneralizedComplex 𝓙 ↔
      ∀ s₁ s₂ : ComplexGeneralizedSection I M,
        (∀ x, s₁.evalAt x ∈ (𝓙.atPoint x).complexPlusIEigenspace) →
        (∀ x, s₂.evalAt x ∈ (𝓙.atPoint x).complexPlusIEigenspace) →
        ∀ x, (complexCourantBracket s₁ s₂).evalAt x ∈ (𝓙.atPoint x).complexPlusIEigenspace :=
  ⟨fun h _ _ hs₁ hs₂ x ↦ h hs₁ hs₂ x, fun h _ _ hs₁ hs₂ x ↦ h _ _ hs₁ hs₂ x⟩

private lemma mem_complexPlusIEigenspace_bFieldTransform_iff
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (𝓙₀ : PaperLib.LinearGeneralizedComplexStructure V) (B : LinearMap.BilinForm ℝ V)
    (hB : B.IsAlt) (z : ℂ ⊗[ℝ] (V × Module.Dual ℝ V)) :
    (linearBFieldGauge B).baseChange ℂ z ∈ (𝓙₀.bFieldTransform B hB).complexPlusIEigenspace ↔
      z ∈ 𝓙₀.complexPlusIEigenspace := by
  let eB := (linearBFieldGauge B).baseChange ℂ
  let eBm := (linearBFieldGauge (-B)).baseChange ℂ
  have hBmB (w) : eBm (eB w) = w := by
    dsimp only [eBm, eB]
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, linearBFieldGauge_comp,
      neg_add_cancel, linearBFieldGauge_zero, LinearMap.baseChange_id, LinearMap.id_apply]
  have hconj (w) : (𝓙₀.bFieldTransform B hB).toLinearMap.baseChange ℂ (eB w) =
      eB (𝓙₀.toLinearMap.baseChange ℂ w) := by
    dsimp only [eB]
    rw [𝓙₀.bFieldTransform_def B hB, LinearMap.baseChange_comp, LinearMap.baseChange_comp,
      LinearMap.comp_apply, LinearMap.comp_apply]
    have h1 : (linearBFieldGauge (-B)).baseChange ℂ ((linearBFieldGauge B).baseChange ℂ w) = w :=
      hBmB w
    rw [h1]
  rw [LinearGeneralizedComplexStructure.mem_complexPlusIEigenspace_iff,
    LinearGeneralizedComplexStructure.mem_complexPlusIEigenspace_iff, hconj, ← map_smul eB]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have h' := congrArg eBm h
  simpa only [hBmB] using h'

private lemma evalAt_bFieldTransform_complexPlusIEigenspace_iff (B : SmoothTwoForm I M)
    (𝓙 : PaperLib.AlmostGeneralizedComplexStructure I M)
    (s : ComplexGeneralizedSection I M) (x : M) :
    (complexBFieldGauge B s).evalAt x ∈ ((𝓙.bFieldTransform B).atPoint x).complexPlusIEigenspace ↔
      s.evalAt x ∈ (𝓙.atPoint x).complexPlusIEigenspace := by
  rw [ComplexGeneralizedSection.evalAt_complexBFieldGauge,
    𝓙.atPoint_bFieldTransform B x]
  exact mem_complexPlusIEigenspace_bFieldTransform_iff (𝓙.atPoint x) (B.bilinFormAt x)
    (SmoothForm.isAlt_bilinFormAt B x) (s.evalAt x)

/-- Closed `B`-field gauge transformations preserve Courant integrability of an almost generalized
complex structure. -/
theorem IsIntegrableGeneralizedComplex.bFieldTransform {B : SmoothTwoForm I M} (hB : B.IsClosed)
    {𝓙 : PaperLib.AlmostGeneralizedComplexStructure I M}
    (h𝓙 : IsIntegrableGeneralizedComplex 𝓙) :
    IsIntegrableGeneralizedComplex (𝓙.bFieldTransform B) := by
  have heB_inv (s : ComplexGeneralizedSection I M) :
      complexBFieldGauge B (complexBFieldGauge (-B) s) = s := by
    ext x v <;> simp [complexBFieldGauge_def']
  intro s₁ s₂ hs₁ hs₂ x
  have hs₁' : ∀ y, (complexBFieldGauge (-B) s₁).evalAt y ∈
      (𝓙.atPoint y).complexPlusIEigenspace := fun y ↦
    (evalAt_bFieldTransform_complexPlusIEigenspace_iff B 𝓙 _ y).mp
      (by simpa [heB_inv] using hs₁ y)
  have hs₂' : ∀ y, (complexBFieldGauge (-B) s₂).evalAt y ∈
      (𝓙.atPoint y).complexPlusIEigenspace := fun y ↦
    (evalAt_bFieldTransform_complexPlusIEigenspace_iff B 𝓙 _ y).mp
      (by simpa [heB_inv] using hs₂ y)
  have hbr := (evalAt_bFieldTransform_complexPlusIEigenspace_iff B 𝓙
    (complexCourantBracket (complexBFieldGauge (-B) s₁)
      (complexBFieldGauge (-B) s₂)) x).mpr (h𝓙 hs₁' hs₂' x)
  rwa [← complexCourantBracket_bFieldGauge hB, heB_inv, heB_inv] at hbr

/-- Characterization of Courant integrability under a closed `B`-field gauge transformation. -/
theorem isIntegrableGeneralizedComplex_bFieldTransform_iff {B : SmoothTwoForm I M}
    (hB : B.IsClosed) (𝓙 : PaperLib.AlmostGeneralizedComplexStructure I M) :
    IsIntegrableGeneralizedComplex (𝓙.bFieldTransform B) ↔ IsIntegrableGeneralizedComplex 𝓙 := by
  have hBm : (-B).IsClosed := by
    rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, map_neg,
      (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero B).mp hB, neg_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ h.bFieldTransform hB⟩
  have h' := h.bFieldTransform hBm
  have hb : (𝓙.bFieldTransform B).bFieldTransform (-B) = 𝓙 := by
    refine AlmostGeneralizedComplexStructure.ext_apply fun x u ↦ ?_
    have hnegB : (-B).bilinFormAt x = -B.bilinFormAt x :=
      LinearMap.ext₂ fun a b ↦ by simp [SmoothForm.bilinFormAt_apply]
    simp [hnegB]
  rwa [hb] at h'

end Integrability

/-! ### Pointwise Product Generalized Complex Structure -/

namespace LinearGeneralizedAlmostContact

section PointwiseProd

variable (V₁ V₂ : Type*) [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]

/-- Canonical embedding `(V₁ × V₁*) →ₗ[ℝ] ((V₁ × V₂) × (V₁ × V₂)*)`. -/
def prodInl : (V₁ × Module.Dual ℝ V₁) →ₗ[ℝ] ((V₁ × V₂) × Module.Dual ℝ (V₁ × V₂)) :=
  (LinearGeneralizedComplexStructure.prodDualEquiv V₁ V₂).symm.toLinearMap.comp
    (LinearMap.inl ℝ (V₁ × Module.Dual ℝ V₁) (V₂ × Module.Dual ℝ V₂))

/-- Canonical embedding `(V₂ × V₂*) →ₗ[ℝ] ((V₁ × V₂) × (V₁ × V₂)*)`. -/
def prodInr : (V₂ × Module.Dual ℝ V₂) →ₗ[ℝ] ((V₁ × V₂) × Module.Dual ℝ (V₁ × V₂)) :=
  (LinearGeneralizedComplexStructure.prodDualEquiv V₁ V₂).symm.toLinearMap.comp
    (LinearMap.inr ℝ (V₁ × Module.Dual ℝ V₁) (V₂ × Module.Dual ℝ V₂))

variable {V₁ V₂}

/-- Definitional formula for `prodInl`. -/
theorem prodInl_def (u₁ : V₁ × Module.Dual ℝ V₁) :
    prodInl V₁ V₂ u₁ =
      (LinearGeneralizedComplexStructure.prodDualEquiv V₁ V₂).symm (u₁, 0) := by rfl

/-- Evaluation of `prodInl` in explicit coordinates. -/
@[simp]
theorem prodInl_apply (u₁ : V₁ × Module.Dual ℝ V₁) :
    prodInl V₁ V₂ u₁ = ((u₁.1, (0 : V₂)), u₁.2.coprod (0 : Module.Dual ℝ V₂)) := by rfl

/-- Definitional formula for `prodInr`. -/
theorem prodInr_def (u₂ : V₂ × Module.Dual ℝ V₂) :
    prodInr V₁ V₂ u₂ =
      (LinearGeneralizedComplexStructure.prodDualEquiv V₁ V₂).symm (0, u₂) := by rfl

/-- Evaluation of `prodInr` in explicit coordinates. -/
@[simp]
theorem prodInr_apply (u₂ : V₂ × Module.Dual ℝ V₂) :
    prodInr V₁ V₂ u₂ = (((0 : V₁), u₂.1), (0 : Module.Dual ℝ V₁).coprod u₂.2) := by rfl

private lemma prodDualEquiv_prodInl (u₁ : V₁ × Module.Dual ℝ V₁) :
    LinearGeneralizedComplexStructure.prodDualEquiv V₁ V₂ (prodInl V₁ V₂ u₁) = (u₁, 0) := by
  rw [prodInl_def, LinearEquiv.apply_symm_apply]

private lemma prodDualEquiv_prodInr (u₂ : V₂ × Module.Dual ℝ V₂) :
    LinearGeneralizedComplexStructure.prodDualEquiv V₁ V₂ (prodInr V₁ V₂ u₂) = (0, u₂) := by
  rw [prodInr_def, LinearEquiv.apply_symm_apply]

private lemma eq_prodInl_add_prodInr (u : (V₁ × V₂) × Module.Dual ℝ (V₁ × V₂)) :
    u = prodInl V₁ V₂ (LinearGeneralizedComplexStructure.prodDualEquiv V₁ V₂ u).1 +
      prodInr V₁ V₂ (LinearGeneralizedComplexStructure.prodDualEquiv V₁ V₂ u).2 := by
  rw [prodInl_def, prodInr_def, ← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta,
    LinearEquiv.symm_apply_apply]

private lemma generalizedPairing_prodDualEquiv
    (a b : (V₁ × V₂) × Module.Dual ℝ (V₁ × V₂)) :
    generalizedPairing a b =
      generalizedPairing (LinearGeneralizedComplexStructure.prodDualEquiv V₁ V₂ a).1
        (LinearGeneralizedComplexStructure.prodDualEquiv V₁ V₂ b).1 +
      generalizedPairing (LinearGeneralizedComplexStructure.prodDualEquiv V₁ V₂ a).2
        (LinearGeneralizedComplexStructure.prodDualEquiv V₁ V₂ b).2 := by
  simp only [generalizedPairing_apply, LinearGeneralizedComplexStructure.prodDualEquiv_apply,
    LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply]
  have split (f : Module.Dual ℝ (V₁ × V₂)) (x : V₁ × V₂) : f x = f (x.1, 0) + f (0, x.2) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [split a.2 b.1, split b.2 a.1]
  ring

private def prodEndoAux (𝓟₁ : LinearGeneralizedAlmostContact V₁)
    (𝓟₂ : LinearGeneralizedAlmostContact V₂) :
    ((V₁ × Module.Dual ℝ V₁) × (V₂ × Module.Dual ℝ V₂)) →ₗ[ℝ]
      ((V₁ × Module.Dual ℝ V₁) × (V₂ × Module.Dual ℝ V₂)) where
  toFun p :=
    (𝓟₁ p.1 - generalizedPairing 𝓟₂.eMinus p.2 • 𝓟₁.ePlus -
        generalizedPairing 𝓟₂.ePlus p.2 • 𝓟₁.eMinus,
      𝓟₂ p.2 + generalizedPairing 𝓟₁.eMinus p.1 • 𝓟₂.ePlus +
        generalizedPairing 𝓟₁.ePlus p.1 • 𝓟₂.eMinus)
  map_add' p q := Prod.ext
    (by simp [𝓟₁.apply_add, map_add, add_smul]; abel)
    (by simp [𝓟₂.apply_add, map_add, add_smul]; abel)
  map_smul' c p := Prod.ext
    (by simp [𝓟₁.apply_smul, map_smul, smul_eq_mul]; module)
    (by simp [𝓟₂.apply_smul, map_smul, smul_eq_mul]; module)

private lemma prodEndoAux_sq (𝓟₁ : LinearGeneralizedAlmostContact V₁)
    (𝓟₂ : LinearGeneralizedAlmostContact V₂)
    (p : (V₁ × Module.Dual ℝ V₁) × (V₂ × Module.Dual ℝ V₂)) :
    prodEndoAux 𝓟₁ 𝓟₂ (prodEndoAux 𝓟₁ 𝓟₂ p) = -p := by
  rcases p with ⟨u₁, u₂⟩
  have h1 : 𝓟₁ (𝓟₁ u₁ - generalizedPairing 𝓟₂.eMinus u₂ • 𝓟₁.ePlus -
      generalizedPairing 𝓟₂.ePlus u₂ • 𝓟₁.eMinus) = 𝓟₁ (𝓟₁ u₁) := by
    simp only [𝓟₁.toLinearMap.map_sub, 𝓟₁.toLinearMap.map_smul]
    change 𝓟₁ (𝓟₁ u₁) - _ • 𝓟₁ 𝓟₁.ePlus - _ • 𝓟₁ 𝓟₁.eMinus = 𝓟₁ (𝓟₁ u₁)
    simp [𝓟₁.apply_ePlus, 𝓟₁.apply_eMinus]
  have h2 : 𝓟₂ (𝓟₂ u₂ + generalizedPairing 𝓟₁.eMinus u₁ • 𝓟₂.ePlus +
      generalizedPairing 𝓟₁.ePlus u₁ • 𝓟₂.eMinus) = 𝓟₂ (𝓟₂ u₂) := by
    simp [𝓟₂.apply_add, 𝓟₂.apply_smul, 𝓟₂.apply_ePlus, 𝓟₂.apply_eMinus]
  have hp2m : generalizedPairing 𝓟₂.eMinus
      (𝓟₂ u₂ + generalizedPairing 𝓟₁.eMinus u₁ • 𝓟₂.ePlus +
        generalizedPairing 𝓟₁.ePlus u₁ • 𝓟₂.eMinus) =
      generalizedPairing 𝓟₁.eMinus u₁ := by
    simp only [map_add, map_smul, smul_eq_mul, 𝓟₂.pairing_eMinus_apply,
      𝓟₂.pairing_eMinus_ePlus, 𝓟₂.pairing_eMinus_self, mul_one, mul_zero, zero_add, add_zero]
  have hp2p : generalizedPairing 𝓟₂.ePlus
      (𝓟₂ u₂ + generalizedPairing 𝓟₁.eMinus u₁ • 𝓟₂.ePlus +
        generalizedPairing 𝓟₁.ePlus u₁ • 𝓟₂.eMinus) =
      generalizedPairing 𝓟₁.ePlus u₁ := by
    simp only [map_add, map_smul, smul_eq_mul, 𝓟₂.pairing_ePlus_apply,
      𝓟₂.pairing_ePlus_self, 𝓟₂.pairing_ePlus_eMinus, mul_zero, mul_one, zero_add]
  have hp1m : generalizedPairing 𝓟₁.eMinus
      (𝓟₁ u₁ - generalizedPairing 𝓟₂.eMinus u₂ • 𝓟₁.ePlus -
        generalizedPairing 𝓟₂.ePlus u₂ • 𝓟₁.eMinus) =
      -generalizedPairing 𝓟₂.eMinus u₂ := by
    simp only [map_sub, map_smul, smul_eq_mul, 𝓟₁.pairing_eMinus_apply,
      𝓟₁.pairing_eMinus_ePlus, 𝓟₁.pairing_eMinus_self, mul_one, mul_zero, zero_sub, sub_zero]
  have hp1p : generalizedPairing 𝓟₁.ePlus
      (𝓟₁ u₁ - generalizedPairing 𝓟₂.eMinus u₂ • 𝓟₁.ePlus -
        generalizedPairing 𝓟₂.ePlus u₂ • 𝓟₁.eMinus) =
      -generalizedPairing 𝓟₂.ePlus u₂ := by
    simp only [map_sub, map_smul, smul_eq_mul, 𝓟₁.pairing_ePlus_apply,
      𝓟₁.pairing_ePlus_self, 𝓟₁.pairing_ePlus_eMinus, mul_zero, mul_one, sub_zero, zero_sub]
  dsimp only [prodEndoAux, LinearMap.coe_mk, AddHom.coe_mk]
  rw [h1, h2, hp2m, hp2p, hp1m, hp1p, 𝓟₁.sq_eq, 𝓟₂.sq_eq]
  refine Prod.ext ?_ ?_ <;> (simp only [Prod.fst_neg, Prod.snd_neg, neg_smul, sub_eq_add_neg]; abel)

/-- Pointwise product generalized complex structure `𝓙(𝓟₁, 𝓟₂)` on `V₁ × V₂` (Gomez--Talvacchia)
induced by two linear generalized almost contact structures `𝓟₁` and `𝓟₂`. -/
def prodGeneralizedComplex (𝓟₁ : LinearGeneralizedAlmostContact V₁)
    (𝓟₂ : LinearGeneralizedAlmostContact V₂) :
    PaperLib.LinearGeneralizedComplexStructure (V₁ × V₂) where
  toLinearMap :=
    (LinearGeneralizedComplexStructure.prodDualEquiv V₁ V₂).symm.toLinearMap.comp
      ((prodEndoAux 𝓟₁ 𝓟₂).comp
        (LinearGeneralizedComplexStructure.prodDualEquiv V₁ V₂).toLinearMap)
  sq_eq_neg_id := LinearMap.ext fun u ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      prodEndoAux_sq, LinearMap.neg_apply, LinearMap.id_apply]
    rw [map_neg, LinearEquiv.symm_apply_apply]
  skew_pairing u v := by
    let E := LinearGeneralizedComplexStructure.prodDualEquiv V₁ V₂
    rw [generalizedPairing_prodDualEquiv, generalizedPairing_prodDualEquiv]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    let u₁ := (E u).1; let u₂ := (E u).2
    let v₁ := (E v).1; let v₂ := (E v).2
    change generalizedPairing (prodEndoAux 𝓟₁ 𝓟₂ (u₁, u₂)).1 v₁ +
      generalizedPairing (prodEndoAux 𝓟₁ 𝓟₂ (u₁, u₂)).2 v₂ +
      (generalizedPairing u₁ (prodEndoAux 𝓟₁ 𝓟₂ (v₁, v₂)).1 +
        generalizedPairing u₂ (prodEndoAux 𝓟₁ 𝓟₂ (v₁, v₂)).2) = 0
    have h1 : generalizedPairing (𝓟₁ u₁) v₁ + generalizedPairing u₁ (𝓟₁ v₁) = 0 :=
      𝓟₁.skew_pairing u₁ v₁
    have h2 : generalizedPairing (𝓟₂ u₂) v₂ + generalizedPairing u₂ (𝓟₂ v₂) = 0 :=
      𝓟₂.skew_pairing u₂ v₂
    simp only [prodEndoAux, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_add, map_smul,
      smul_eq_mul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply]
    rw [generalizedPairing_symm u₁ 𝓟₁.ePlus, generalizedPairing_symm u₁ 𝓟₁.eMinus,
      generalizedPairing_symm u₂ 𝓟₂.ePlus, generalizedPairing_symm u₂ 𝓟₂.eMinus]
    linarith

/-- Explicit evaluation formula for `prodGeneralizedComplex`. -/
@[simp]
theorem prodGeneralizedComplex_apply (𝓟₁ : LinearGeneralizedAlmostContact V₁)
    (𝓟₂ : LinearGeneralizedAlmostContact V₂)
    (u : (V₁ × V₂) × Module.Dual ℝ (V₁ × V₂)) :
    𝓟₁.prodGeneralizedComplex 𝓟₂ u =
      (LinearGeneralizedComplexStructure.prodDualEquiv V₁ V₂).symm
        (𝓟₁ (LinearGeneralizedComplexStructure.prodDualEquiv V₁ V₂ u).1 -
          generalizedPairing 𝓟₂.eMinus
            (LinearGeneralizedComplexStructure.prodDualEquiv V₁ V₂ u).2 • 𝓟₁.ePlus -
          generalizedPairing 𝓟₂.ePlus
            (LinearGeneralizedComplexStructure.prodDualEquiv V₁ V₂ u).2 • 𝓟₁.eMinus,
        𝓟₂ (LinearGeneralizedComplexStructure.prodDualEquiv V₁ V₂ u).2 +
          generalizedPairing 𝓟₁.eMinus
            (LinearGeneralizedComplexStructure.prodDualEquiv V₁ V₂ u).1 • 𝓟₂.ePlus +
          generalizedPairing 𝓟₁.ePlus
            (LinearGeneralizedComplexStructure.prodDualEquiv V₁ V₂ u).1 • 𝓟₂.eMinus) := by rfl

/-- Evaluation of `prodGeneralizedComplex` under `prodDualEquiv`. -/
theorem prodDualEquiv_prodGeneralizedComplex (𝓟₁ : LinearGeneralizedAlmostContact V₁)
    (𝓟₂ : LinearGeneralizedAlmostContact V₂)
    (u : (V₁ × V₂) × Module.Dual ℝ (V₁ × V₂)) :
    LinearGeneralizedComplexStructure.prodDualEquiv V₁ V₂
        (𝓟₁.prodGeneralizedComplex 𝓟₂ u) =
      (𝓟₁ (LinearGeneralizedComplexStructure.prodDualEquiv V₁ V₂ u).1 -
        generalizedPairing 𝓟₂.eMinus
          (LinearGeneralizedComplexStructure.prodDualEquiv V₁ V₂ u).2 • 𝓟₁.ePlus -
        generalizedPairing 𝓟₂.ePlus
          (LinearGeneralizedComplexStructure.prodDualEquiv V₁ V₂ u).2 • 𝓟₁.eMinus,
      𝓟₂ (LinearGeneralizedComplexStructure.prodDualEquiv V₁ V₂ u).2 +
        generalizedPairing 𝓟₁.eMinus
          (LinearGeneralizedComplexStructure.prodDualEquiv V₁ V₂ u).1 • 𝓟₂.ePlus +
        generalizedPairing 𝓟₁.ePlus
          (LinearGeneralizedComplexStructure.prodDualEquiv V₁ V₂ u).1 • 𝓟₂.eMinus) := by
  rw [prodGeneralizedComplex_apply, LinearEquiv.apply_symm_apply]

/-- Action of `𝓟₁.prodGeneralizedComplex 𝓟₂` on `prodInl V₁ V₂ 𝓟₁.ePlus`. -/
theorem prodGeneralizedComplex_prodInl_ePlus (𝓟₁ : LinearGeneralizedAlmostContact V₁)
    (𝓟₂ : LinearGeneralizedAlmostContact V₂) :
    𝓟₁.prodGeneralizedComplex 𝓟₂ (prodInl V₁ V₂ 𝓟₁.ePlus) = prodInr V₁ V₂ 𝓟₂.ePlus := by
  rw [prodGeneralizedComplex_apply, prodDualEquiv_prodInl, prodInr_def]
  simp [𝓟₁.apply_ePlus, 𝓟₁.pairing_eMinus_ePlus, 𝓟₁.pairing_ePlus_self]

/-- Action of `𝓟₁.prodGeneralizedComplex 𝓟₂` on `prodInr V₁ V₂ 𝓟₂.ePlus`. -/
theorem prodGeneralizedComplex_prodInr_ePlus (𝓟₁ : LinearGeneralizedAlmostContact V₁)
    (𝓟₂ : LinearGeneralizedAlmostContact V₂) :
    𝓟₁.prodGeneralizedComplex 𝓟₂ (prodInr V₁ V₂ 𝓟₂.ePlus) = -prodInl V₁ V₂ 𝓟₁.ePlus := by
  rw [prodGeneralizedComplex_apply, prodDualEquiv_prodInr, prodInl_def]
  simp only [map_zero, zero_smul, sub_zero, zero_sub, zero_add, 𝓟₂.apply_ePlus,
    𝓟₂.pairing_eMinus_ePlus, one_smul, 𝓟₂.pairing_ePlus_self]
  rw [show (-𝓟₁.ePlus, (0 : V₂ × Module.Dual ℝ V₂)) = -(𝓟₁.ePlus, 0) from
    Prod.ext rfl neg_zero.symm, map_neg]

/-- Action of `𝓟₁.prodGeneralizedComplex 𝓟₂` on `prodInl V₁ V₂ 𝓟₁.eMinus`. -/
theorem prodGeneralizedComplex_prodInl_eMinus (𝓟₁ : LinearGeneralizedAlmostContact V₁)
    (𝓟₂ : LinearGeneralizedAlmostContact V₂) :
    𝓟₁.prodGeneralizedComplex 𝓟₂ (prodInl V₁ V₂ 𝓟₁.eMinus) = prodInr V₁ V₂ 𝓟₂.eMinus := by
  rw [prodGeneralizedComplex_apply, prodDualEquiv_prodInl, prodInr_def]
  simp [𝓟₁.apply_eMinus, 𝓟₁.pairing_eMinus_self, 𝓟₁.pairing_ePlus_eMinus]

/-- Action of `𝓟₁.prodGeneralizedComplex 𝓟₂` on `prodInr V₁ V₂ 𝓟₂.eMinus`. -/
theorem prodGeneralizedComplex_prodInr_eMinus (𝓟₁ : LinearGeneralizedAlmostContact V₁)
    (𝓟₂ : LinearGeneralizedAlmostContact V₂) :
    𝓟₁.prodGeneralizedComplex 𝓟₂ (prodInr V₁ V₂ 𝓟₂.eMinus) = -prodInl V₁ V₂ 𝓟₁.eMinus := by
  rw [prodGeneralizedComplex_apply, prodDualEquiv_prodInr, prodInl_def]
  simp only [map_zero, zero_smul, sub_zero, zero_sub, zero_add, 𝓟₂.apply_eMinus,
    𝓟₂.pairing_eMinus_self, 𝓟₂.pairing_ePlus_eMinus, one_smul]
  rw [show (-𝓟₁.eMinus, (0 : V₂ × Module.Dual ℝ V₂)) = -(𝓟₁.eMinus, 0) from
    Prod.ext rfl neg_zero.symm, map_neg]

/-- Action of `𝓟₁.prodGeneralizedComplex 𝓟₂` on `prodInl V₁ V₂ u₁` for `u₁ ∈ 𝓟₁.kerPair`. -/
theorem prodGeneralizedComplex_prodInl_of_mem_kerPair (𝓟₁ : LinearGeneralizedAlmostContact V₁)
    (𝓟₂ : LinearGeneralizedAlmostContact V₂) {u₁ : V₁ × Module.Dual ℝ V₁}
    (hu₁ : u₁ ∈ 𝓟₁.kerPair) :
    𝓟₁.prodGeneralizedComplex 𝓟₂ (prodInl V₁ V₂ u₁) = prodInl V₁ V₂ (𝓟₁ u₁) := by
  rw [mem_kerPair_iff] at hu₁
  rw [prodGeneralizedComplex_apply, prodDualEquiv_prodInl, prodInl_def]
  simp [hu₁.1, hu₁.2]

/-- Action of `𝓟₁.prodGeneralizedComplex 𝓟₂` on `prodInr V₁ V₂ u₂` for `u₂ ∈ 𝓟₂.kerPair`. -/
theorem prodGeneralizedComplex_prodInr_of_mem_kerPair (𝓟₁ : LinearGeneralizedAlmostContact V₁)
    (𝓟₂ : LinearGeneralizedAlmostContact V₂) {u₂ : V₂ × Module.Dual ℝ V₂}
    (hu₂ : u₂ ∈ 𝓟₂.kerPair) :
    𝓟₁.prodGeneralizedComplex 𝓟₂ (prodInr V₁ V₂ u₂) = prodInr V₁ V₂ (𝓟₂ u₂) := by
  rw [mem_kerPair_iff] at hu₂
  rw [prodGeneralizedComplex_apply, prodDualEquiv_prodInr, prodInr_def]
  simp [hu₂.1, hu₂.2]

/-- The distinguished `+i`-eigenvector `(1 ⊗ E₊₁) - i ⊗ E₊₂` of `𝓟₁.prodGeneralizedComplex 𝓟₂`.
-/
def prodPlusVec (𝓟₁ : LinearGeneralizedAlmostContact V₁)
    (𝓟₂ : LinearGeneralizedAlmostContact V₂) :
    ℂ ⊗[ℝ] ((V₁ × V₂) × Module.Dual ℝ (V₁ × V₂)) :=
  (1 : ℂ) ⊗ₜ[ℝ] prodInl V₁ V₂ 𝓟₁.ePlus - Complex.I ⊗ₜ[ℝ] prodInr V₁ V₂ 𝓟₂.ePlus

/-- Definitional formula for `prodPlusVec`. -/
theorem prodPlusVec_def (𝓟₁ : LinearGeneralizedAlmostContact V₁)
    (𝓟₂ : LinearGeneralizedAlmostContact V₂) :
    𝓟₁.prodPlusVec 𝓟₂ =
      (1 : ℂ) ⊗ₜ[ℝ] prodInl V₁ V₂ 𝓟₁.ePlus - Complex.I ⊗ₜ[ℝ] prodInr V₁ V₂ 𝓟₂.ePlus := by rfl

/-- The distinguished `+i`-eigenvector `(1 ⊗ E₋₁) - i ⊗ E₋₂` of `𝓟₁.prodGeneralizedComplex 𝓟₂`.
-/
def prodMinusVec (𝓟₁ : LinearGeneralizedAlmostContact V₁)
    (𝓟₂ : LinearGeneralizedAlmostContact V₂) :
    ℂ ⊗[ℝ] ((V₁ × V₂) × Module.Dual ℝ (V₁ × V₂)) :=
  (1 : ℂ) ⊗ₜ[ℝ] prodInl V₁ V₂ 𝓟₁.eMinus - Complex.I ⊗ₜ[ℝ] prodInr V₁ V₂ 𝓟₂.eMinus

/-- Definitional formula for `prodMinusVec`. -/
theorem prodMinusVec_def (𝓟₁ : LinearGeneralizedAlmostContact V₁)
    (𝓟₂ : LinearGeneralizedAlmostContact V₂) :
    𝓟₁.prodMinusVec 𝓟₂ =
      (1 : ℂ) ⊗ₜ[ℝ] prodInl V₁ V₂ 𝓟₁.eMinus - Complex.I ⊗ₜ[ℝ] prodInr V₁ V₂ 𝓟₂.eMinus := by rfl

private lemma prodInl_mem_complexPlusIEigenspace (𝓟₁ : LinearGeneralizedAlmostContact V₁)
    (𝓟₂ : LinearGeneralizedAlmostContact V₂) {z₁ : ℂ ⊗[ℝ] (V₁ × Module.Dual ℝ V₁)}
    (hz₁ : z₁ ∈ 𝓟₁.eigOneZero) :
    (prodInl V₁ V₂).baseChange ℂ z₁ ∈
      (𝓟₁.prodGeneralizedComplex 𝓟₂).complexPlusIEigenspace := by
  obtain ⟨u₁, hu₁, rfl⟩ := (𝓟₁.mem_eigOneZero_iff_exists z₁).mp hz₁
  rw [LinearGeneralizedComplexStructure.mem_complexPlusIEigenspace_iff]
  simp only [map_sub, LinearMap.baseChange_tmul, smul_sub, TensorProduct.smul_tmul',
    smul_eq_mul, _root_.mul_one, Complex.I_mul_I, TensorProduct.neg_tmul]
  have h1 : (𝓟₁.prodGeneralizedComplex 𝓟₂).toLinearMap (prodInl V₁ V₂ u₁) =
      prodInl V₁ V₂ (𝓟₁ u₁) := 𝓟₁.prodGeneralizedComplex_prodInl_of_mem_kerPair 𝓟₂ hu₁
  have h2 : (𝓟₁.prodGeneralizedComplex 𝓟₂).toLinearMap (prodInl V₁ V₂ (𝓟₁ u₁)) =
      -prodInl V₁ V₂ u₁ := by
    have h1' : prodInl V₁ V₂ (𝓟₁ u₁) = (𝓟₁.prodGeneralizedComplex 𝓟₂).toLinearMap
        (prodInl V₁ V₂ u₁) := h1.symm
    rw [h1']
    exact (𝓟₁.prodGeneralizedComplex 𝓟₂).apply_apply (prodInl V₁ V₂ u₁)
  rw [h1, h2, TensorProduct.tmul_neg, sub_neg_eq_add, sub_eq_add_neg, neg_neg, add_comm]

private lemma prodInr_mem_complexPlusIEigenspace (𝓟₁ : LinearGeneralizedAlmostContact V₁)
    (𝓟₂ : LinearGeneralizedAlmostContact V₂) {z₂ : ℂ ⊗[ℝ] (V₂ × Module.Dual ℝ V₂)}
    (hz₂ : z₂ ∈ 𝓟₂.eigOneZero) :
    (prodInr V₁ V₂).baseChange ℂ z₂ ∈
      (𝓟₁.prodGeneralizedComplex 𝓟₂).complexPlusIEigenspace := by
  obtain ⟨u₂, hu₂, rfl⟩ := (𝓟₂.mem_eigOneZero_iff_exists z₂).mp hz₂
  rw [LinearGeneralizedComplexStructure.mem_complexPlusIEigenspace_iff]
  simp only [map_sub, LinearMap.baseChange_tmul, smul_sub, TensorProduct.smul_tmul',
    smul_eq_mul, _root_.mul_one, Complex.I_mul_I, TensorProduct.neg_tmul]
  have h1 : (𝓟₁.prodGeneralizedComplex 𝓟₂).toLinearMap (prodInr V₁ V₂ u₂) =
      prodInr V₁ V₂ (𝓟₂ u₂) := 𝓟₁.prodGeneralizedComplex_prodInr_of_mem_kerPair 𝓟₂ hu₂
  have h2 : (𝓟₁.prodGeneralizedComplex 𝓟₂).toLinearMap (prodInr V₁ V₂ (𝓟₂ u₂)) =
      -prodInr V₁ V₂ u₂ := by
    have h1' : prodInr V₁ V₂ (𝓟₂ u₂) = (𝓟₁.prodGeneralizedComplex 𝓟₂).toLinearMap
        (prodInr V₁ V₂ u₂) := h1.symm
    rw [h1']
    exact (𝓟₁.prodGeneralizedComplex 𝓟₂).apply_apply (prodInr V₁ V₂ u₂)
  rw [h1, h2, TensorProduct.tmul_neg, sub_neg_eq_add, sub_eq_add_neg, neg_neg, add_comm]

private lemma prodPlusVec_mem_complexPlusIEigenspace (𝓟₁ : LinearGeneralizedAlmostContact V₁)
    (𝓟₂ : LinearGeneralizedAlmostContact V₂) :
    𝓟₁.prodPlusVec 𝓟₂ ∈ (𝓟₁.prodGeneralizedComplex 𝓟₂).complexPlusIEigenspace := by
  rw [LinearGeneralizedComplexStructure.mem_complexPlusIEigenspace_iff, prodPlusVec_def]
  simp only [map_sub, LinearMap.baseChange_tmul, smul_sub, TensorProduct.smul_tmul',
    smul_eq_mul, _root_.mul_one, Complex.I_mul_I, TensorProduct.neg_tmul]
  change (1 : ℂ) ⊗ₜ[ℝ] (𝓟₁.prodGeneralizedComplex 𝓟₂ (prodInl V₁ V₂ 𝓟₁.ePlus)) -
      Complex.I ⊗ₜ[ℝ] (𝓟₁.prodGeneralizedComplex 𝓟₂ (prodInr V₁ V₂ 𝓟₂.ePlus)) =
    Complex.I ⊗ₜ[ℝ] prodInl V₁ V₂ 𝓟₁.ePlus - (-1 : ℂ) ⊗ₜ[ℝ] prodInr V₁ V₂ 𝓟₂.ePlus
  rw [𝓟₁.prodGeneralizedComplex_prodInl_ePlus 𝓟₂, 𝓟₁.prodGeneralizedComplex_prodInr_ePlus 𝓟₂,
    TensorProduct.tmul_neg, sub_neg_eq_add, sub_eq_add_neg, ← TensorProduct.neg_tmul, neg_neg,
    add_comm]

private lemma prodMinusVec_mem_complexPlusIEigenspace (𝓟₁ : LinearGeneralizedAlmostContact V₁)
    (𝓟₂ : LinearGeneralizedAlmostContact V₂) :
    𝓟₁.prodMinusVec 𝓟₂ ∈ (𝓟₁.prodGeneralizedComplex 𝓟₂).complexPlusIEigenspace := by
  rw [LinearGeneralizedComplexStructure.mem_complexPlusIEigenspace_iff, prodMinusVec_def]
  simp only [map_sub, LinearMap.baseChange_tmul, smul_sub, TensorProduct.smul_tmul',
    smul_eq_mul, _root_.mul_one, Complex.I_mul_I, TensorProduct.neg_tmul]
  change (1 : ℂ) ⊗ₜ[ℝ] (𝓟₁.prodGeneralizedComplex 𝓟₂ (prodInl V₁ V₂ 𝓟₁.eMinus)) -
      Complex.I ⊗ₜ[ℝ] (𝓟₁.prodGeneralizedComplex 𝓟₂ (prodInr V₁ V₂ 𝓟₂.eMinus)) =
    Complex.I ⊗ₜ[ℝ] prodInl V₁ V₂ 𝓟₁.eMinus - (-1 : ℂ) ⊗ₜ[ℝ] prodInr V₁ V₂ 𝓟₂.eMinus
  rw [𝓟₁.prodGeneralizedComplex_prodInl_eMinus 𝓟₂, 𝓟₁.prodGeneralizedComplex_prodInr_eMinus 𝓟₂,
    TensorProduct.tmul_neg, sub_neg_eq_add, sub_eq_add_neg, ← TensorProduct.neg_tmul, neg_neg,
    add_comm]

/-- Explicit decomposition of elements of `(𝓟₁.prodGeneralizedComplex 𝓟₂).complexPlusIEigenspace`
into `𝓟₁.eigOneZero`, `𝓟₂.eigOneZero`, `prodPlusVec`, and `prodMinusVec`. -/
theorem mem_complexPlusIEigenspace_prod_iff
    (𝓟₁ : LinearGeneralizedAlmostContact V₁) (𝓟₂ : LinearGeneralizedAlmostContact V₂)
    (z : ℂ ⊗[ℝ] ((V₁ × V₂) × Module.Dual ℝ (V₁ × V₂))) :
    z ∈ (𝓟₁.prodGeneralizedComplex 𝓟₂).complexPlusIEigenspace ↔
      ∃ z₁ ∈ 𝓟₁.eigOneZero, ∃ z₂ ∈ 𝓟₂.eigOneZero, ∃ a b : ℂ,
        z = (prodInl V₁ V₂).baseChange ℂ z₁ + (prodInr V₁ V₂).baseChange ℂ z₂ +
          a • 𝓟₁.prodPlusVec 𝓟₂ + b • 𝓟₁.prodMinusVec 𝓟₂ := by
  constructor
  · intro hz
    rw [LinearGeneralizedComplexStructure.mem_complexPlusIEigenspace_iff] at hz
    obtain ⟨u, v, rfl⟩ := TauCeti.exists_one_tmul_add_I_tmul z
    have hre : 𝓟₁.prodGeneralizedComplex 𝓟₂ u = -v := by
      simpa using congrArg (realPart ((V₁ × V₂) × Module.Dual ℝ (V₁ × V₂))) hz
    have hv_eq : v = -(𝓟₁.prodGeneralizedComplex 𝓟₂ u) := by
      rw [hre, neg_neg]
    let E := LinearGeneralizedComplexStructure.prodDualEquiv V₁ V₂
    let u₁ := (E u).1
    let u₂ := (E u).2
    let k₁ := 𝓟₁.projKerPair u₁
    let k₂ := 𝓟₂.projKerPair u₂
    let a₁ := generalizedPairing 𝓟₁.eMinus u₁
    let b₁ := generalizedPairing 𝓟₁.ePlus u₁
    let a₂ := generalizedPairing 𝓟₂.eMinus u₂
    let b₂ := generalizedPairing 𝓟₂.ePlus u₂
    refine ⟨(1 : ℂ) ⊗ₜ[ℝ] k₁ - Complex.I ⊗ₜ[ℝ] (𝓟₁ k₁),
      (𝓟₁.mem_eigOneZero_iff_exists _).mpr ⟨k₁, 𝓟₁.projKerPair_mem_kerPair u₁, rfl⟩,
      (1 : ℂ) ⊗ₜ[ℝ] k₂ - Complex.I ⊗ₜ[ℝ] (𝓟₂ k₂),
      (𝓟₂.mem_eigOneZero_iff_exists _).mpr ⟨k₂, 𝓟₂.projKerPair_mem_kerPair u₂, rfl⟩,
      (a₁ : ℂ) + Complex.I * (a₂ : ℂ), (b₁ : ℂ) + Complex.I * (b₂ : ℂ), ?_⟩
    have hu₁_eq : u₁ = k₁ + a₁ • 𝓟₁.ePlus + b₁ • 𝓟₁.eMinus := by
      simp only [k₁, projKerPair_apply, a₁, b₁]; abel
    have hu₂_eq : u₂ = k₂ + a₂ • 𝓟₂.ePlus + b₂ • 𝓟₂.eMinus := by
      simp only [k₂, projKerPair_apply, a₂, b₂]; abel
    have hu_decomp : u = prodInl V₁ V₂ k₁ + prodInr V₁ V₂ k₂ +
        a₁ • prodInl V₁ V₂ 𝓟₁.ePlus + a₂ • prodInr V₁ V₂ 𝓟₂.ePlus +
        b₁ • prodInl V₁ V₂ 𝓟₁.eMinus + b₂ • prodInr V₁ V₂ 𝓟₂.eMinus := by
      conv_lhs => rw [eq_prodInl_add_prodInr u]
      change prodInl V₁ V₂ u₁ + prodInr V₁ V₂ u₂ = _
      rw [hu₁_eq, hu₂_eq, map_add, map_add, map_add, map_add, map_smul, map_smul, map_smul,
        map_smul]
      abel
    have hv_decomp : v = -(prodInl V₁ V₂ (𝓟₁ k₁)) - prodInr V₁ V₂ (𝓟₂ k₂) +
        a₂ • prodInl V₁ V₂ 𝓟₁.ePlus - a₁ • prodInr V₁ V₂ 𝓟₂.ePlus +
        b₂ • prodInl V₁ V₂ 𝓟₁.eMinus - b₁ • prodInr V₁ V₂ 𝓟₂.eMinus := by
      rw [hv_eq]
      conv_lhs => rw [hu_decomp]
      have hJk₁ : (𝓟₁.prodGeneralizedComplex 𝓟₂) (prodInl V₁ V₂ k₁) = prodInl V₁ V₂ (𝓟₁ k₁) :=
        𝓟₁.prodGeneralizedComplex_prodInl_of_mem_kerPair 𝓟₂ (𝓟₁.projKerPair_mem_kerPair u₁)
      have hJk₂ : (𝓟₁.prodGeneralizedComplex 𝓟₂) (prodInr V₁ V₂ k₂) = prodInr V₁ V₂ (𝓟₂ k₂) :=
        𝓟₁.prodGeneralizedComplex_prodInr_of_mem_kerPair 𝓟₂ (𝓟₂.projKerPair_mem_kerPair u₂)
      have hJP₁ := 𝓟₁.prodGeneralizedComplex_prodInl_ePlus 𝓟₂
      have hJP₂ := 𝓟₁.prodGeneralizedComplex_prodInr_ePlus 𝓟₂
      have hJM₁ := 𝓟₁.prodGeneralizedComplex_prodInl_eMinus 𝓟₂
      have hJM₂ := 𝓟₁.prodGeneralizedComplex_prodInr_eMinus 𝓟₂
      change -((𝓟₁.prodGeneralizedComplex 𝓟₂) _) = _
      simp only [map_add, map_smul, hJk₁, hJk₂, hJP₁, hJP₂, hJM₁, hJM₂, smul_neg]
      abel
    have hsmul (c₁ c₂ : ℝ) (w₁ w₂ : (V₁ × V₂) × Module.Dual ℝ (V₁ × V₂)) :
        ((c₁ : ℂ) + Complex.I * (c₂ : ℂ)) •
            ((1 : ℂ) ⊗ₜ[ℝ] w₁ - Complex.I ⊗ₜ[ℝ] w₂) =
          (1 : ℂ) ⊗ₜ[ℝ] (c₁ • w₁ + c₂ • w₂) +
            Complex.I ⊗ₜ[ℝ] (c₂ • w₁ - c₁ • w₂) := by
      have hreal (r : ℝ) (a : ℂ) (w : (V₁ × V₂) × Module.Dual ℝ (V₁ × V₂)) :
          a ⊗ₜ[ℝ] (r • w) = ((r : ℂ) * a) ⊗ₜ[ℝ] w := by
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Complex.real_smul]
      simp only [TensorProduct.tmul_add, TensorProduct.tmul_sub, hreal, add_smul, smul_sub,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have hI2 : (Complex.I * (c₂ : ℂ) * Complex.I) ⊗ₜ[ℝ] w₂ = -((c₂ : ℂ) ⊗ₜ[ℝ] w₂) := by
        rw [← TensorProduct.neg_tmul]
        congr 1
        calc Complex.I * (c₂ : ℂ) * Complex.I = (Complex.I * Complex.I) * (c₂ : ℂ) := by ring
          _ = -(c₂ : ℂ) := by simp
      rw [hI2, mul_comm Complex.I (c₂ : ℂ)]
      abel
    rw [prodPlusVec_def, prodMinusVec_def, hsmul a₁ a₂, hsmul b₁ b₂]
    simp only [map_sub, LinearMap.baseChange_tmul]
    rw [hu_decomp, hv_decomp]
    have hreal (r : ℝ) (a : ℂ) (w : (V₁ × V₂) × Module.Dual ℝ (V₁ × V₂)) :
        a ⊗ₜ[ℝ] (r • w) = r • (a ⊗ₜ[ℝ] w) := by rw [TensorProduct.tmul_smul]
    simp only [TensorProduct.tmul_add, TensorProduct.tmul_sub, TensorProduct.tmul_neg, hreal]
    abel
  · rintro ⟨z₁, hz₁, z₂, hz₂, a, b, rfl⟩
    let W := (𝓟₁.prodGeneralizedComplex 𝓟₂).complexPlusIEigenspace
    exact W.add_mem
      (W.add_mem
        (W.add_mem (prodInl_mem_complexPlusIEigenspace 𝓟₁ 𝓟₂ hz₁)
          (prodInr_mem_complexPlusIEigenspace 𝓟₁ 𝓟₂ hz₂))
        (W.smul_mem a (prodPlusVec_mem_complexPlusIEigenspace 𝓟₁ 𝓟₂)))
      (W.smul_mem b (prodMinusVec_mem_complexPlusIEigenspace 𝓟₁ 𝓟₂))

/-- Submodule decomposition of `(𝓟₁.prodGeneralizedComplex 𝓟₂).complexPlusIEigenspace`. -/
theorem complexPlusIEigenspace_prod (𝓟₁ : LinearGeneralizedAlmostContact V₁)
    (𝓟₂ : LinearGeneralizedAlmostContact V₂) :
    (𝓟₁.prodGeneralizedComplex 𝓟₂).complexPlusIEigenspace =
      Submodule.map ((prodInl V₁ V₂).baseChange ℂ) 𝓟₁.eigOneZero ⊔
        Submodule.map ((prodInr V₁ V₂).baseChange ℂ) 𝓟₂.eigOneZero ⊔
        (ℂ ∙ 𝓟₁.prodPlusVec 𝓟₂) ⊔ (ℂ ∙ 𝓟₁.prodMinusVec 𝓟₂) := by
  ext z
  rw [mem_complexPlusIEigenspace_prod_iff]
  simp only [Submodule.mem_sup, Submodule.mem_map, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨z₁, hz₁, z₂, hz₂, a, b, rfl⟩
    refine ⟨_, ⟨_, ⟨_, ⟨z₁, hz₁, rfl⟩, _, ⟨z₂, hz₂, rfl⟩, rfl⟩, _, ⟨a, rfl⟩, rfl⟩,
      _, ⟨b, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨_, ⟨_, ⟨z₁, hz₁, rfl⟩, _, ⟨z₂, hz₂, rfl⟩, rfl⟩, _, ⟨a, rfl⟩, rfl⟩,
      _, ⟨b, rfl⟩, rfl⟩
    exact ⟨z₁, hz₁, z₂, hz₂, a, b, rfl⟩

end PointwiseProd

end LinearGeneralizedAlmostContact

/-! ### Smooth Product Generalized Complex Structure and Integrability -/

section SmoothProd

variable {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]

private theorem contMDiffAt_of_trivialTotalSpace
    {E' H' N E H M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {b : N → M} {f : N → ℝ} {p₀ : N}
    (hf : ContMDiffAt J (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun p : N ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (b p) (f p)) p₀) :
    ContMDiffAt J 𝓘(ℝ) ∞ f p₀ := by
  have h := ((trivializationAt ℝ (Bundle.Trivial M ℝ) (b p₀)).contMDiffAt_iff
    (by simp [Trivial.fiberBundle_trivializationAt'])).mp hf
  exact h.2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
    simp [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply])

private theorem contMDiffAt_generalizedPairing_along
    {E' H' N E H M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {b : N → M} {u v : ∀ q : N, GeneralizedTangentFiber I M (b q)} {q₀ : N}
    (hu : ContMDiffAt J (I.prod 𝓘(ℝ, E × (E →L[ℝ] ℝ))) ∞
      (fun q ↦ TotalSpace.mk' (E × (E →L[ℝ] ℝ)) (E := GeneralizedTangentFiber I M)
        (b q) (u q)) q₀)
    (hv : ContMDiffAt J (I.prod 𝓘(ℝ, E × (E →L[ℝ] ℝ))) ∞
      (fun q ↦ TotalSpace.mk' (E × (E →L[ℝ] ℝ)) (E := GeneralizedTangentFiber I M)
        (b q) (v q)) q₀) :
    ContMDiffAt J 𝓘(ℝ) ∞
      (fun q ↦ generalizedPairing ((u q).1, (u q).2.toLinearMap)
        ((v q).1, (v q).2.toLinearMap)) q₀ := by
  have hu' := (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I)
    (E₂ := CotangentFiber I M)).mp hu
  have hv' := (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I)
    (E₂ := CotangentFiber I M)).mp hv
  have h1 : ContMDiffAt J 𝓘(ℝ) ∞ (fun q ↦ (u q).2 (v q).1) q₀ :=
    contMDiffAt_of_trivialTotalSpace (hu'.2.clm_bundle_apply hv'.1)
  have h2 : ContMDiffAt J 𝓘(ℝ) ∞ (fun q ↦ (v q).2 (u q).1) q₀ :=
    contMDiffAt_of_trivialTotalSpace (hv'.2.clm_bundle_apply hu'.1)
  exact (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private theorem contMDiff_generalizedSection_totalSpace
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (e : GeneralizedTangentSection I M) :
    ContMDiff I (I.prod 𝓘(ℝ, E × (E →L[ℝ] ℝ))) ∞
      (fun x : M ↦ TotalSpace.mk' (E × (E →L[ℝ] ℝ)) (E := GeneralizedTangentFiber I M) x
        (e.1 x, SmoothForm.degreeOneEquiv e.2 x)) := fun x ↦
  (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I)
    (E₂ := CotangentFiber I M)).mpr ⟨e.1.contMDiff x, (SmoothForm.degreeOneEquiv e.2).contMDiff x⟩

private lemma prodGeneralizedComplex_toContinuousEndomorphism_eq
    (𝓟₁ : AlmostGeneralizedContactStructure I₁ M₁)
    (𝓟₂ : AlmostGeneralizedContactStructure I₂ M₂)
    (p : M₁ × M₂) (u : GeneralizedTangentFiber (I₁.prod I₂) (M₁ × M₂) p) :
    let u₁ : GeneralizedTangentFiber I₁ M₁ p.1 :=
      ((equivTangentBundleProd I₁ M₁ I₂ M₂ (TotalSpace.mk' (E₁ × E₂) p u.1)).1.snd,
        u.2 ∘L mfderiv I₁ (I₁.prod I₂) (fun x : M₁ ↦ (x, p.2)) p.1)
    let u₂ : GeneralizedTangentFiber I₂ M₂ p.2 :=
      ((equivTangentBundleProd I₁ M₁ I₂ M₂ (TotalSpace.mk' (E₁ × E₂) p u.1)).2.snd,
        u.2 ∘L mfderiv I₂ (I₁.prod I₂) (fun y : M₂ ↦ (p.1, y)) p.2)
    let out1 : GeneralizedTangentFiber I₁ M₁ p.1 :=
      (𝓟₁.atPoint p.1).toContinuousEndomorphism u₁ -
        generalizedPairing (𝓟₂.atPoint p.2).eMinus (u₂.1, u₂.2.toLinearMap) •
          (𝓟₁.ePlusSection.1 p.1, SmoothForm.degreeOneEquiv 𝓟₁.ePlusSection.2 p.1) -
        generalizedPairing (𝓟₂.atPoint p.2).ePlus (u₂.1, u₂.2.toLinearMap) •
          (𝓟₁.eMinusSection.1 p.1, SmoothForm.degreeOneEquiv 𝓟₁.eMinusSection.2 p.1)
    let out2 : GeneralizedTangentFiber I₂ M₂ p.2 :=
      (𝓟₂.atPoint p.2).toContinuousEndomorphism u₂ +
        generalizedPairing (𝓟₁.atPoint p.1).eMinus (u₁.1, u₁.2.toLinearMap) •
          (𝓟₂.ePlusSection.1 p.2, SmoothForm.degreeOneEquiv 𝓟₂.ePlusSection.2 p.2) +
        generalizedPairing (𝓟₁.atPoint p.1).ePlus (u₁.1, u₁.2.toLinearMap) •
          (𝓟₂.eMinusSection.1 p.2, SmoothForm.degreeOneEquiv 𝓟₂.eMinusSection.2 p.2)
    ((𝓟₁.atPoint p.1).prodGeneralizedComplex (𝓟₂.atPoint p.2)).toContinuousEndomorphism u =
      ((out1.1, out2.1),
        out1.2 ∘L mfderiv (I₁.prod I₂) I₁ Prod.fst p +
          out2.2 ∘L mfderiv (I₁.prod I₂) I₂ Prod.snd p) := by
  intro u₁ u₂ out1 out2
  let u' : (TangentSpace I₁ p.1 × TangentSpace I₂ p.2) ×
      ((TangentSpace I₁ p.1 × TangentSpace I₂ p.2) →L[ℝ] ℝ) := (u.1, u.2)
  have hu₁_eq : (u₁.1, u₁.2.toLinearMap) =
      (LinearGeneralizedComplexStructure.prodDualEquiv
        (TangentSpace I₁ p.1) (TangentSpace I₂ p.2) (u'.1, u'.2.toLinearMap)).1 := by
    refine Prod.ext rfl (LinearMap.ext fun v ↦ ?_)
    simp [u₁, mfderiv_prod_left]; rfl
  have hu₂_eq : (u₂.1, u₂.2.toLinearMap) =
      (LinearGeneralizedComplexStructure.prodDualEquiv
        (TangentSpace I₁ p.1) (TangentSpace I₂ p.2) (u'.1, u'.2.toLinearMap)).2 := by
    refine Prod.ext rfl (LinearMap.ext fun v ↦ ?_)
    simp [u₂, mfderiv_prod_right]; rfl
  refine Prod.ext (Prod.ext ?_ ?_) (ContinuousLinearMap.ext fun v ↦ ?_)
  · change (((𝓟₁.atPoint p.1).prodGeneralizedComplex
      (𝓟₂.atPoint p.2)).toContinuousEndomorphism u').1.1 = out1.1
    rw [LinearGeneralizedComplexStructure.toContinuousEndomorphism_apply,
      LinearGeneralizedAlmostContact.prodGeneralizedComplex_apply,
      LinearGeneralizedComplexStructure.prodDualEquiv_symm_apply]
    dsimp only [out1]
    simp only [LinearGeneralizedAlmostContact.toContinuousEndomorphism_apply,
      Prod.fst_sub, Prod.smul_fst, 𝓟₁.ePlus_eq, 𝓟₁.eMinus_eq, 𝓟₂.ePlus_eq, 𝓟₂.eMinus_eq,
      hu₁_eq, hu₂_eq]
  · change (((𝓟₁.atPoint p.1).prodGeneralizedComplex
      (𝓟₂.atPoint p.2)).toContinuousEndomorphism u').1.2 = out2.1
    rw [LinearGeneralizedComplexStructure.toContinuousEndomorphism_apply,
      LinearGeneralizedAlmostContact.prodGeneralizedComplex_apply,
      LinearGeneralizedComplexStructure.prodDualEquiv_symm_apply]
    dsimp only [out2]
    simp only [LinearGeneralizedAlmostContact.toContinuousEndomorphism_apply,
      Prod.fst_add, Prod.smul_fst, 𝓟₁.ePlus_eq, 𝓟₁.eMinus_eq, 𝓟₂.ePlus_eq, 𝓟₂.eMinus_eq,
      hu₁_eq, hu₂_eq]
  · have hL : (((𝓟₁.atPoint p.1).prodGeneralizedComplex
        (𝓟₂.atPoint p.2)).toContinuousEndomorphism u').2 v =
        ((LinearGeneralizedComplexStructure.prodDualEquiv
          (TangentSpace I₁ p.1) (TangentSpace I₂ p.2)
          ((𝓟₁.atPoint p.1).prodGeneralizedComplex (𝓟₂.atPoint p.2)
            (u'.1, u'.2.toLinearMap))).1.2) v.1 +
        ((LinearGeneralizedComplexStructure.prodDualEquiv
          (TangentSpace I₁ p.1) (TangentSpace I₂ p.2)
          ((𝓟₁.atPoint p.1).prodGeneralizedComplex (𝓟₂.atPoint p.2)
            (u'.1, u'.2.toLinearMap))).2.2) v.2 := by
      rw [LinearGeneralizedComplexStructure.toContinuousEndomorphism_apply]
      dsimp only
      rw [LinearMap.coe_toContinuousLinearMap']
      have hsymm := (LinearGeneralizedComplexStructure.prodDualEquiv
        (TangentSpace I₁ p.1) (TangentSpace I₂ p.2)).symm_apply_apply
        ((𝓟₁.atPoint p.1).prodGeneralizedComplex (𝓟₂.atPoint p.2) (u'.1, u'.2.toLinearMap))
      conv_lhs => rw [← hsymm, LinearGeneralizedComplexStructure.prodDualEquiv_symm_apply]
      rfl
    have hs1 (a b : GeneralizedTangentFiber I₁ M₁ p.1) (w) : (a - b).2 w = a.2 w - b.2 w := rfl
    have ha2 (a b : GeneralizedTangentFiber I₂ M₂ p.2) (w) : (a + b).2 w = a.2 w + b.2 w := rfl
    have hsm1 (c : ℝ) (a : GeneralizedTangentFiber I₁ M₁ p.1) (w) :
        (c • a).2 w = c * a.2 w := rfl
    have hsm2 (c : ℝ) (a : GeneralizedTangentFiber I₂ M₂ p.2) (w) :
        (c • a).2 w = c * a.2 w := rfl
    have hto1 (w) : ((𝓟₁.atPoint p.1).toContinuousEndomorphism u₁).2 w =
        ((𝓟₁.atPoint p.1) (u₁.1, u₁.2.toLinearMap)).2 w := rfl
    have hto2 (w) : ((𝓟₂.atPoint p.2).toContinuousEndomorphism u₂).2 w =
        ((𝓟₂.atPoint p.2) (u₂.1, u₂.2.toLinearMap)).2 w := rfl
    change (((𝓟₁.atPoint p.1).prodGeneralizedComplex
      (𝓟₂.atPoint p.2)).toContinuousEndomorphism u').2 v = _
    rw [hL, LinearGeneralizedAlmostContact.prodDualEquiv_prodGeneralizedComplex,
      mfderiv_fst, mfderiv_snd]
    change _ = out1.2 v.1 + out2.2 v.2
    dsimp only [out1, out2]
    rw [hs1, hs1, hto1, hsm1, hsm1, ha2, ha2, hto2, hsm2, hsm2,
      𝓟₁.ePlus_eq, 𝓟₁.eMinus_eq, 𝓟₂.ePlus_eq, 𝓟₂.eMinus_eq, hu₁_eq, hu₂_eq]
    rfl

namespace AlmostGeneralizedContactStructure

/-- The smooth product almost generalized complex structure on `M₁ × M₂` induced by two smooth
generalized almost contact structures `𝓟₁` on `M₁` and `𝓟₂` on `M₂`. -/
def prodGeneralizedComplex (𝓟₁ : AlmostGeneralizedContactStructure I₁ M₁)
    (𝓟₂ : AlmostGeneralizedContactStructure I₂ M₂) :
    PaperLib.AlmostGeneralizedComplexStructure (I₁.prod I₂) (M₁ × M₂) where
  atPoint p := (𝓟₁.atPoint p.1).prodGeneralizedComplex (𝓟₂.atPoint p.2)
  contMDiff_toEndomorphism := by
    rw [TauCeti.contMDiff_hom_bundle_iff]
    intro q
    let TI := (I₁.prod I₂).prod 𝓘(ℝ, (E₁ × E₂) × ((E₁ × E₂) →L[ℝ] ℝ))
    let Fib := GeneralizedTangentFiber (I₁.prod I₂) (M₁ × M₂)
    let Tot := TotalSpace ((E₁ × E₂) × ((E₁ × E₂) →L[ℝ] ℝ)) Fib
    have hq : ContMDiffAt TI ((I₁.prod I₂).prod 𝓘(ℝ, E₁ × E₂)) ∞
        (fun r : Tot ↦ TotalSpace.mk' (E₁ × E₂) (E := TangentSpace (I₁.prod I₂)) r.proj r.snd.1) q ∧
        ContMDiffAt TI ((I₁.prod I₂).prod 𝓘(ℝ, (E₁ × E₂) →L[ℝ] ℝ)) ∞
        (fun r : Tot ↦ TotalSpace.mk' ((E₁ × E₂) →L[ℝ] ℝ)
          (E := CotangentFiber (I₁.prod I₂) (M₁ × M₂)) r.proj r.snd.2) q :=
      (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace (I₁.prod I₂))
        (E₂ := CotangentFiber (I₁.prod I₂) (M₁ × M₂))).mp contMDiffAt_id
    have ht := (contMDiff_equivTangentBundleProd
      (I := I₁) (M := M₁) (I' := I₂) (M' := M₂)).contMDiffAt.comp q hq.1
    let cotSplit := CotangentBundle.prodDiffeomorph I₁ I₂ M₁ M₂
    have hc := cotSplit.contMDiff.contMDiffAt.comp q hq.2
    have hc1 : ContMDiffAt TI (I₁.prod 𝓘(ℝ, E₁ →L[ℝ] ℝ)) ∞
        (fun r : Tot ↦ TotalSpace.mk' (E₁ →L[ℝ] ℝ) (E := CotangentFiber I₁ M₁) r.proj.1
          (r.snd.2 ∘L mfderiv I₁ (I₁.prod I₂) (fun x : M₁ ↦ (x, r.proj.2)) r.proj.1)) q :=
      hc.fst.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦
        (CotangentBundle.prodDiffeomorph_fst
          (TotalSpace.mk' ((E₁ × E₂) →L[ℝ] ℝ) r.proj r.snd.2)).symm)
    have hc2 : ContMDiffAt TI (I₂.prod 𝓘(ℝ, E₂ →L[ℝ] ℝ)) ∞
        (fun r : Tot ↦ TotalSpace.mk' (E₂ →L[ℝ] ℝ) (E := CotangentFiber I₂ M₂) r.proj.2
          (r.snd.2 ∘L mfderiv I₂ (I₁.prod I₂) (fun y : M₂ ↦ (r.proj.1, y)) r.proj.2)) q :=
      hc.snd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦
        (CotangentBundle.prodDiffeomorph_snd
          (TotalSpace.mk' ((E₁ × E₂) →L[ℝ] ℝ) r.proj r.snd.2)).symm)
    have hproj1 : ContMDiffAt TI I₁ ∞ (fun r : Tot ↦ r.proj.1) q :=
      contMDiff_fst.contMDiffAt.comp q ((contMDiff_proj _).contMDiffAt)
    have hproj2 : ContMDiffAt TI I₂ ∞ (fun r : Tot ↦ r.proj.2) q :=
      contMDiff_snd.contMDiffAt.comp q ((contMDiff_proj _).contMDiffAt)
    let u₁ : ∀ r : Tot, GeneralizedTangentFiber I₁ M₁ r.proj.1 := fun r ↦
      ((equivTangentBundleProd I₁ M₁ I₂ M₂ (TotalSpace.mk' (E₁ × E₂) r.proj r.snd.1)).1.snd,
        r.snd.2 ∘L mfderiv I₁ (I₁.prod I₂) (fun x : M₁ ↦ (x, r.proj.2)) r.proj.1)
    let u₂ : ∀ r : Tot, GeneralizedTangentFiber I₂ M₂ r.proj.2 := fun r ↦
      ((equivTangentBundleProd I₁ M₁ I₂ M₂ (TotalSpace.mk' (E₁ × E₂) r.proj r.snd.1)).2.snd,
        r.snd.2 ∘L mfderiv I₂ (I₁.prod I₂) (fun y : M₂ ↦ (r.proj.1, y)) r.proj.2)
    have hin1 : ContMDiffAt TI (I₁.prod 𝓘(ℝ, E₁ × (E₁ →L[ℝ] ℝ))) ∞
        (fun r : Tot ↦ TotalSpace.mk' (E₁ × (E₁ →L[ℝ] ℝ))
          (E := GeneralizedTangentFiber I₁ M₁) r.proj.1 (u₁ r)) q :=
      (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I₁)
        (E₂ := CotangentFiber I₁ M₁)).mpr ⟨ht.fst, hc1⟩
    have hin2 : ContMDiffAt TI (I₂.prod 𝓘(ℝ, E₂ × (E₂ →L[ℝ] ℝ))) ∞
        (fun r : Tot ↦ TotalSpace.mk' (E₂ × (E₂ →L[ℝ] ℝ))
          (E := GeneralizedTangentFiber I₂ M₂) r.proj.2 (u₂ r)) q :=
      (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I₂)
        (E₂ := CotangentFiber I₂ M₂)).mpr ⟨ht.snd, hc2⟩
    have hp1 : ContMDiffAt TI (I₁.prod 𝓘(ℝ, E₁ × (E₁ →L[ℝ] ℝ))) ∞
        (fun r : Tot ↦ TotalSpace.mk' (E₁ × (E₁ →L[ℝ] ℝ))
          (E := GeneralizedTangentFiber I₁ M₁) r.proj.1
          ((𝓟₁.atPoint r.proj.1).toContinuousEndomorphism (u₁ r))) q :=
      ((𝓟₁.contMDiff_toEndomorphism q.proj.1).comp q hproj1).clm_bundle_apply hin1
    have hp2 : ContMDiffAt TI (I₂.prod 𝓘(ℝ, E₂ × (E₂ →L[ℝ] ℝ))) ∞
        (fun r : Tot ↦ TotalSpace.mk' (E₂ × (E₂ →L[ℝ] ℝ))
          (E := GeneralizedTangentFiber I₂ M₂) r.proj.2
          ((𝓟₂.atPoint r.proj.2).toContinuousEndomorphism (u₂ r))) q :=
      ((𝓟₂.contMDiff_toEndomorphism q.proj.2).comp q hproj2).clm_bundle_apply hin2
    have heP1 : ContMDiffAt TI (I₁.prod 𝓘(ℝ, E₁ × (E₁ →L[ℝ] ℝ))) ∞
        (fun r : Tot ↦ TotalSpace.mk' (E₁ × (E₁ →L[ℝ] ℝ))
          (E := GeneralizedTangentFiber I₁ M₁) r.proj.1
          (𝓟₁.ePlusSection.1 r.proj.1, SmoothForm.degreeOneEquiv 𝓟₁.ePlusSection.2 r.proj.1)) q :=
      ((contMDiff_generalizedSection_totalSpace 𝓟₁.ePlusSection).contMDiffAt).comp q hproj1
    have heM1 : ContMDiffAt TI (I₁.prod 𝓘(ℝ, E₁ × (E₁ →L[ℝ] ℝ))) ∞
        (fun r : Tot ↦ TotalSpace.mk' (E₁ × (E₁ →L[ℝ] ℝ))
          (E := GeneralizedTangentFiber I₁ M₁) r.proj.1
          (𝓟₁.eMinusSection.1 r.proj.1, SmoothForm.degreeOneEquiv 𝓟₁.eMinusSection.2 r.proj.1)) q :=
      ((contMDiff_generalizedSection_totalSpace 𝓟₁.eMinusSection).contMDiffAt).comp q hproj1
    have heP2 : ContMDiffAt TI (I₂.prod 𝓘(ℝ, E₂ × (E₂ →L[ℝ] ℝ))) ∞
        (fun r : Tot ↦ TotalSpace.mk' (E₂ × (E₂ →L[ℝ] ℝ))
          (E := GeneralizedTangentFiber I₂ M₂) r.proj.2
          (𝓟₂.ePlusSection.1 r.proj.2, SmoothForm.degreeOneEquiv 𝓟₂.ePlusSection.2 r.proj.2)) q :=
      ((contMDiff_generalizedSection_totalSpace 𝓟₂.ePlusSection).contMDiffAt).comp q hproj2
    have heM2 : ContMDiffAt TI (I₂.prod 𝓘(ℝ, E₂ × (E₂ →L[ℝ] ℝ))) ∞
        (fun r : Tot ↦ TotalSpace.mk' (E₂ × (E₂ →L[ℝ] ℝ))
          (E := GeneralizedTangentFiber I₂ M₂) r.proj.2
          (𝓟₂.eMinusSection.1 r.proj.2, SmoothForm.degreeOneEquiv 𝓟₂.eMinusSection.2 r.proj.2)) q :=
      ((contMDiff_generalizedSection_totalSpace 𝓟₂.eMinusSection).contMDiffAt).comp q hproj2
    have hcP1 := contMDiffAt_generalizedPairing_along heP1 hin1
    have hcM1 := contMDiffAt_generalizedPairing_along heM1 hin1
    have hcP2 := contMDiffAt_generalizedPairing_along heP2 hin2
    have hcM2 := contMDiffAt_generalizedPairing_along heM2 hin2
    let out1 : ∀ r : Tot, GeneralizedTangentFiber I₁ M₁ r.proj.1 := fun r ↦
      (𝓟₁.atPoint r.proj.1).toContinuousEndomorphism (u₁ r) -
        generalizedPairing (𝓟₂.atPoint r.proj.2).eMinus
          ((u₂ r).1, (u₂ r).2.toLinearMap) •
          (𝓟₁.ePlusSection.1 r.proj.1, SmoothForm.degreeOneEquiv 𝓟₁.ePlusSection.2 r.proj.1) -
        generalizedPairing (𝓟₂.atPoint r.proj.2).ePlus
          ((u₂ r).1, (u₂ r).2.toLinearMap) •
          (𝓟₁.eMinusSection.1 r.proj.1, SmoothForm.degreeOneEquiv 𝓟₁.eMinusSection.2 r.proj.1)
    let out2 : ∀ r : Tot, GeneralizedTangentFiber I₂ M₂ r.proj.2 := fun r ↦
      (𝓟₂.atPoint r.proj.2).toContinuousEndomorphism (u₂ r) +
        generalizedPairing (𝓟₁.atPoint r.proj.1).eMinus
          ((u₁ r).1, (u₁ r).2.toLinearMap) •
          (𝓟₂.ePlusSection.1 r.proj.2, SmoothForm.degreeOneEquiv 𝓟₂.ePlusSection.2 r.proj.2) +
        generalizedPairing (𝓟₁.atPoint r.proj.1).ePlus
          ((u₁ r).1, (u₁ r).2.toLinearMap) •
          (𝓟₂.eMinusSection.1 r.proj.2, SmoothForm.degreeOneEquiv 𝓟₂.eMinusSection.2 r.proj.2)
    have hOut1 : ContMDiffAt TI (I₁.prod 𝓘(ℝ, E₁ × (E₁ →L[ℝ] ℝ))) ∞
        (fun r : Tot ↦ TotalSpace.mk' (E₁ × (E₁ →L[ℝ] ℝ))
          (E := GeneralizedTangentFiber I₁ M₁) r.proj.1 (out1 r)) q := by
      have hsub1 := hp1.sub_sectionAlong (hcM2.smul_totalSpace heP1)
      have hsub2 := hsub1.sub_sectionAlong (hcP2.smul_totalSpace heM1)
      refine hsub2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
      simp only [out1, 𝓟₂.ePlus_eq, 𝓟₂.eMinus_eq]
    have hOut2 : ContMDiffAt TI (I₂.prod 𝓘(ℝ, E₂ × (E₂ →L[ℝ] ℝ))) ∞
        (fun r : Tot ↦ TotalSpace.mk' (E₂ × (E₂ →L[ℝ] ℝ))
          (E := GeneralizedTangentFiber I₂ M₂) r.proj.2 (out2 r)) q := by
      have hadd1 := hp2.add_sectionAlong (hcM1.smul_totalSpace heP2)
      have hadd2 := hadd1.add_sectionAlong (hcP1.smul_totalSpace heM2)
      refine hadd2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
      simp only [out2, 𝓟₁.ePlus_eq, 𝓟₁.eMinus_eq]
    have hsplit1 := (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I₁)
      (E₂ := CotangentFiber I₁ M₁)).mp hOut1
    have hsplit2 := (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I₂)
      (E₂ := CotangentFiber I₂ M₂)).mp hOut2
    have houtT := (contMDiff_equivTangentBundleProd_symm (I := I₁) (M := M₁) (I' := I₂)
      (M' := M₂)).contMDiffAt.comp q (hsplit1.1.prodMk hsplit2.1)
    have houtT' : ContMDiffAt TI ((I₁.prod I₂).prod 𝓘(ℝ, E₁ × E₂)) ∞
        (fun r : Tot ↦ TotalSpace.mk' (E₁ × E₂) (E := TangentSpace (I₁.prod I₂)) r.proj
          ((out1 r).1, (out2 r).1)) q :=
      houtT.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have houtC_raw := cotSplit.symm.contMDiff.contMDiffAt.comp q (hsplit1.2.prodMk hsplit2.2)
    have houtC : ContMDiffAt TI ((I₁.prod I₂).prod 𝓘(ℝ, (E₁ × E₂) →L[ℝ] ℝ)) ∞
        (fun r : Tot ↦ TotalSpace.mk' ((E₁ × E₂) →L[ℝ] ℝ)
          (E := CotangentFiber (I₁.prod I₂) (M₁ × M₂)) r.proj
          ((out1 r).2 ∘L mfderiv (I₁.prod I₂) I₁ Prod.fst r.proj +
            (out2 r).2 ∘L mfderiv (I₁.prod I₂) I₂ Prod.snd r.proj)) q := by
      refine houtC_raw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
      let w :=
        (TotalSpace.mk' (E₁ →L[ℝ] ℝ) (E := CotangentFiber I₁ M₁) r.proj.1 (out1 r).2,
         TotalSpace.mk' (E₂ →L[ℝ] ℝ) (E := CotangentFiber I₂ M₂) r.proj.2 (out2 r).2)
      refine TotalSpace.ext (CotangentBundle.proj_prodDiffeomorph_symm w).symm (heq_of_eq ?_)
      ext v
      have h1 := (CotangentBundle.prodDiffeomorph_symm_snd_apply w v).symm
      dsimp only [Function.comp_def]
      refine Eq.trans ?_ h1
      simp only [w, add_apply, ContinuousLinearMap.comp_apply]
    have hout := (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace (I₁.prod I₂))
      (E₂ := CotangentFiber (I₁.prod I₂) (M₁ × M₂))
      (f := fun r : Tot ↦ TotalSpace.mk' ((E₁ × E₂) × ((E₁ × E₂) →L[ℝ] ℝ)) (E := Fib) r.proj
        (((out1 r).1, (out2 r).1),
          (out1 r).2 ∘L mfderiv (I₁.prod I₂) I₁ Prod.fst r.proj +
            (out2 r).2 ∘L mfderiv (I₁.prod I₂) I₂ Prod.snd r.proj))).mpr ⟨houtT', houtC⟩
    refine hout.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
    exact TotalSpace.ext rfl (heq_of_eq
      (prodGeneralizedComplex_toContinuousEndomorphism_eq 𝓟₁ 𝓟₂ r.proj r.snd))

@[simp]
theorem atPoint_prodGeneralizedComplex (𝓟₁ : AlmostGeneralizedContactStructure I₁ M₁)
    (𝓟₂ : AlmostGeneralizedContactStructure I₂ M₂) (p : M₁ × M₂) :
    (𝓟₁.prodGeneralizedComplex 𝓟₂).atPoint p =
      (𝓟₁.atPoint p.1).prodGeneralizedComplex (𝓟₂.atPoint p.2) := by rfl

end AlmostGeneralizedContactStructure

end SmoothProd

end PaperLib.GeneralizedContact

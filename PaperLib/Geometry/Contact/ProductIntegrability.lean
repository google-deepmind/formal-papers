module

public import PaperLib.Geometry.Contact.CourantProduct

import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Prod
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# Gomez--Talvacchia Integrability of Product Generalized Complex Structures

This module establishes the Gomez--Talvacchia product integrability theorem: if `𝓟₁` and `𝓟₂` are
normal generalized contact structures on finite-dimensional Hausdorff smooth manifolds `M₁` and
`M₂`, then their induced smooth product generalized almost complex structure
`𝓟₁.prodGeneralizedComplex 𝓟₂` on `M₁ × M₂` is Courant integrable
(`IsIntegrableGeneralizedComplex (𝓟₁.prodGeneralizedComplex 𝓟₂)`).

## Main declarations

- `PaperLib.GeneralizedContact.AlmostGeneralizedContactStructure.prodPlusSection`,
  `PaperLib.GeneralizedContact.AlmostGeneralizedContactStructure.prodMinusSection`: distinguished
  global `+i`-eigensections of `𝓟₁.prodGeneralizedComplex 𝓟₂`.
- `PaperLib.GeneralizedContact.AlmostGeneralizedContactStructure.evalAt_prodPlusSection`,
  `PaperLib.GeneralizedContact.AlmostGeneralizedContactStructure.evalAt_prodMinusSection`.
- Courant integrability of `𝓟₁.prodGeneralizedComplex 𝓟₂` when `𝓟₁` and `𝓟₂` are normal:
`PaperLib.GeneralizedContact.AlmostGeneralizedContactStructure.isIntegrable_prodGeneralizedComplex`.

## References

* Janet Talvacchia, *CR structures, k-contact structures, and generalized Sasakian structures*,
  arXiv:2408.13835 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Manifold PaperLib TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold TensorProduct Topology

namespace PaperLib.GeneralizedContact

section PrivateBridge
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

private theorem evalAt_def' [IsManifold I 1 M] (s : ComplexGeneralizedSection I M) (x : M) :
    s.evalAt x = (1 : ℂ) ⊗ₜ[ℝ] (s.1.1 x, (SmoothForm.degreeOneEquiv s.1.2 x).toLinearMap) +
      Complex.I ⊗ₜ[ℝ] (s.2.1 x, (SmoothForm.degreeOneEquiv s.2.2 x).toLinearMap) := rfl

private theorem complexCourantBracket_fst [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    (s₁ s₂ : ComplexGeneralizedSection I M) :
    (complexCourantBracket s₁ s₂).1 = courantBracket s₁.1 s₂.1 - courantBracket s₁.2 s₂.2 := rfl

private theorem complexCourantBracket_snd [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    (s₁ s₂ : ComplexGeneralizedSection I M) :
    (complexCourantBracket s₁ s₂).2 = courantBracket s₁.1 s₂.2 + courantBracket s₁.2 s₂.1 := rfl

private theorem lPlus_def' {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : LinearGeneralizedAlmostContact V) :
    P.lPlus = Submodule.span ℂ {(1 : ℂ) ⊗ₜ[ℝ] P.ePlus} ⊔ P.eigOneZero := rfl

private theorem lMinus_def' {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : LinearGeneralizedAlmostContact V) :
    P.lMinus = Submodule.span ℂ {(1 : ℂ) ⊗ₜ[ℝ] P.eMinus} ⊔ P.eigOneZero := rfl

end PrivateBridge

section ProductIntegrability

variable {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]

namespace AlmostGeneralizedContactStructure

/-- Distinguished `+i`-eigensection `(liftInl E₊₁, -liftInr E₊₂)` of `𝓟₁.prodGeneralizedComplex 𝓟₂`.
-/
def prodPlusSection (𝓟₁ : AlmostGeneralizedContactStructure I₁ M₁)
    (𝓟₂ : AlmostGeneralizedContactStructure I₂ M₂) :
    ComplexGeneralizedSection (I₁.prod I₂) (M₁ × M₂) :=
  (liftInlSection 𝓟₁.ePlusSection, -liftInrSection 𝓟₂.ePlusSection)

/-- Distinguished `+i`-eigensection `(liftInl E₋₁, -liftInr E₋₂)` of `𝓟₁.prodGeneralizedComplex 𝓟₂`.
-/
def prodMinusSection (𝓟₁ : AlmostGeneralizedContactStructure I₁ M₁)
    (𝓟₂ : AlmostGeneralizedContactStructure I₂ M₂) :
    ComplexGeneralizedSection (I₁.prod I₂) (M₁ × M₂) :=
  (liftInlSection 𝓟₁.eMinusSection, -liftInrSection 𝓟₂.eMinusSection)

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
private lemma evalAt_prodPair_eq (e₁ : GeneralizedTangentSection I₁ M₁)
    (e₂ : GeneralizedTangentSection I₂ M₂) (p : M₁ × M₂) :
    ComplexGeneralizedSection.evalAt (liftInlSection e₁, -liftInrSection e₂) p =
      (1 : ℂ) ⊗ₜ[ℝ] LinearGeneralizedAlmostContact.prodInl (TangentSpace I₁ p.1)
        (TangentSpace I₂ p.2) (e₁.1 p.1, (SmoothForm.degreeOneEquiv e₁.2 p.1).toLinearMap) -
      Complex.I ⊗ₜ[ℝ] LinearGeneralizedAlmostContact.prodInr (TangentSpace I₁ p.1)
        (TangentSpace I₂ p.2) (e₂.1 p.2, (SmoothForm.degreeOneEquiv e₂.2 p.2).toLinearMap) := by
  rw [evalAt_def']
  have deg_neg (α : SmoothForm (I₁.prod I₂) (M₁ × M₂) ℝ 1) :
      (SmoothForm.degreeOneEquiv (-α) p).toLinearMap =
        -(SmoothForm.degreeOneEquiv α p).toLinearMap := by
    ext v; simp [SmoothForm.degreeOneEquiv_apply_apply_vec]
  have hp1 : ((liftInlSection (I₂ := I₂) (M₂ := M₂) e₁).1 p,
      (SmoothForm.degreeOneEquiv (liftInlSection (I₂ := I₂) (M₂ := M₂) e₁).2 p).toLinearMap) =
      LinearGeneralizedAlmostContact.prodInl (TangentSpace I₁ p.1) (TangentSpace I₂ p.2)
        (e₁.1 p.1, (SmoothForm.degreeOneEquiv e₁.2 p.1).toLinearMap) :=
    evalAt_liftInlSection_pair e₁ p
  have hp2 : ((-liftInrSection (I₁ := I₁) (M₁ := M₁) e₂).1 p,
      (SmoothForm.degreeOneEquiv (-liftInrSection (I₁ := I₁) (M₁ := M₁) e₂).2 p).toLinearMap) =
      -(LinearGeneralizedAlmostContact.prodInr (TangentSpace I₁ p.1) (TangentSpace I₂ p.2)
        (e₂.1 p.2, (SmoothForm.degreeOneEquiv e₂.2 p.2).toLinearMap)) := by
    rw [Prod.fst_neg, Prod.snd_neg, ContMDiffSection.coe_neg, Pi.neg_apply, deg_neg, ← Prod.neg_mk]
    erw [evalAt_liftInrSection_pair]; rfl
  erw [hp1, hp2, TensorProduct.tmul_neg]; exact (sub_eq_add_neg _ _).symm

@[simp]
theorem evalAt_prodPlusSection (𝓟₁ : AlmostGeneralizedContactStructure I₁ M₁)
    (𝓟₂ : AlmostGeneralizedContactStructure I₂ M₂) (p : M₁ × M₂) :
    (𝓟₁.prodPlusSection 𝓟₂).evalAt p = (𝓟₁.atPoint p.1).prodPlusVec (𝓟₂.atPoint p.2) := by
  rw [prodPlusSection, evalAt_prodPair_eq, LinearGeneralizedAlmostContact.prodPlusVec_def,
    𝓟₁.ePlus_eq, 𝓟₂.ePlus_eq]

@[simp]
theorem evalAt_prodMinusSection (𝓟₁ : AlmostGeneralizedContactStructure I₁ M₁)
    (𝓟₂ : AlmostGeneralizedContactStructure I₂ M₂) (p : M₁ × M₂) :
    (𝓟₁.prodMinusSection 𝓟₂).evalAt p = (𝓟₁.atPoint p.1).prodMinusVec (𝓟₂.atPoint p.2) := by
  rw [prodMinusSection, evalAt_prodPair_eq, LinearGeneralizedAlmostContact.prodMinusVec_def,
    𝓟₁.eMinus_eq, 𝓟₂.eMinus_eq]

section
omit [FiniteDimensional ℝ E₁] [IsManifold I₁ ∞ M₁] [FiniteDimensional ℝ E₂] [IsManifold I₂ ∞ M₂]

private lemma prodPlusVec_mem {x₁ : M₁} {x₂ : M₂}
    (𝓟₁ : LinearGeneralizedAlmostContact (TangentSpace I₁ x₁))
    (𝓟₂ : LinearGeneralizedAlmostContact (TangentSpace I₂ x₂)) :
    𝓟₁.prodPlusVec 𝓟₂ ∈ (𝓟₁.prodGeneralizedComplex 𝓟₂).complexPlusIEigenspace :=
  (LinearGeneralizedAlmostContact.mem_complexPlusIEigenspace_prod_iff _ _ _).mpr
    ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, 1, 0, by simp⟩

private lemma prodMinusVec_mem {x₁ : M₁} {x₂ : M₂}
    (𝓟₁ : LinearGeneralizedAlmostContact (TangentSpace I₁ x₁))
    (𝓟₂ : LinearGeneralizedAlmostContact (TangentSpace I₂ x₂)) :
    𝓟₁.prodMinusVec 𝓟₂ ∈ (𝓟₁.prodGeneralizedComplex 𝓟₂).complexPlusIEigenspace :=
  (LinearGeneralizedAlmostContact.mem_complexPlusIEigenspace_prod_iff _ _ _).mpr
    ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, 0, 1, by simp⟩

private lemma prodInl_eigOneZero_mem {x₁ : M₁} {x₂ : M₂}
    (𝓟₁ : LinearGeneralizedAlmostContact (TangentSpace I₁ x₁))
    (𝓟₂ : LinearGeneralizedAlmostContact (TangentSpace I₂ x₂))
    {z₁ : ℂ ⊗[ℝ] (TangentSpace I₁ x₁ × Module.Dual ℝ (TangentSpace I₁ x₁))}
    (hz₁ : z₁ ∈ 𝓟₁.eigOneZero) :
    (LinearGeneralizedAlmostContact.prodInl (TangentSpace I₁ x₁)
      (TangentSpace I₂ x₂)).baseChange ℂ z₁ ∈
      (𝓟₁.prodGeneralizedComplex 𝓟₂).complexPlusIEigenspace :=
  (LinearGeneralizedAlmostContact.mem_complexPlusIEigenspace_prod_iff _ _ _).mpr
    ⟨z₁, hz₁, 0, Submodule.zero_mem _, 0, 0, by simp⟩

private lemma prodInr_eigOneZero_mem {x₁ : M₁} {x₂ : M₂}
    (𝓟₁ : LinearGeneralizedAlmostContact (TangentSpace I₁ x₁))
    (𝓟₂ : LinearGeneralizedAlmostContact (TangentSpace I₂ x₂))
    {z₂ : ℂ ⊗[ℝ] (TangentSpace I₂ x₂ × Module.Dual ℝ (TangentSpace I₂ x₂))}
    (hz₂ : z₂ ∈ 𝓟₂.eigOneZero) :
    (LinearGeneralizedAlmostContact.prodInr (TangentSpace I₁ x₁)
      (TangentSpace I₂ x₂)).baseChange ℂ z₂ ∈
      (𝓟₁.prodGeneralizedComplex 𝓟₂).complexPlusIEigenspace :=
  (LinearGeneralizedAlmostContact.mem_complexPlusIEigenspace_prod_iff _ _ _).mpr
    ⟨0, Submodule.zero_mem _, z₂, hz₂, 0, 0, by simp⟩

end


private lemma eval_pairing_zero_of_eigOneZero {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {𝓟₀ : AlmostGeneralizedContactStructure I M} {eSec : GeneralizedTangentSection I M}
    (he : ∀ y, (eSec.1 y, (SmoothForm.degreeOneEquiv eSec.2 y).toLinearMap) =
        (𝓟₀.atPoint y).ePlus ∨
      (eSec.1 y, (SmoothForm.degreeOneEquiv eSec.2 y).toLinearMap) = (𝓟₀.atPoint y).eMinus)
    {s : ComplexGeneralizedSection I M} (hs : ∀ x, s.evalAt x ∈ (𝓟₀.atPoint x).eigOneZero) :
    courantPairing eSec s.1 = 0 ∧ courantPairing eSec s.2 = 0 := by
  have hre (y : M) : complexPairing ((1 : ℂ) ⊗ₜ[ℝ]
      (eSec.1 y, (SmoothForm.degreeOneEquiv eSec.2 y).toLinearMap)) (s.evalAt y) = 0 := by
    have hm := ((𝓟₀.atPoint y).mem_eigOneZero_iff (s.evalAt y)).mp (hs y)
    rcases he y with h | h <;> rw [h]
    · exact hm.2.1
    · exact hm.2.2
  refine ⟨ContMDiffMap.ext fun y ↦ ?_, ContMDiffMap.ext fun y ↦ ?_⟩
  · have := congrArg Complex.re (hre y)
    rw [evalAt_def', complexPairing_def] at this
    simp only [map_add, realPart_tmul, imaginaryPart_tmul, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im, one_smul, zero_smul, add_zero, zero_add, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, zero_mul] at this
    simpa [generalizedPairing_apply, courantPairing_apply,
      SmoothForm.degreeOneEquiv_apply_apply_vec] using this
  · have := congrArg Complex.im (hre y)
    rw [evalAt_def', complexPairing_def] at this
    simp only [map_add, realPart_tmul, imaginaryPart_tmul, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im, one_smul, zero_smul, add_zero, zero_add, Complex.add_im,
      Complex.ofReal_im, Complex.mul_im, mul_zero, add_zero, one_mul, zero_add] at this
    simpa [generalizedPairing_apply, courantPairing_apply,
      SmoothForm.degreeOneEquiv_apply_apply_vec] using this

private lemma dorfman_ePlus_eMinus_eq_zero {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (𝓟₀ : AlmostGeneralizedContactStructure I M) (h𝓟 : 𝓟₀.IsNormal) :
    dorfmanBracket 𝓟₀.ePlusSection 𝓟₀.eMinusSection = 0 ∧
      dorfmanBracket 𝓟₀.eMinusSection 𝓟₀.ePlusSection = 0 := by
  have hp_const : courantPairing 𝓟₀.ePlusSection 𝓟₀.eMinusSection = 1 := by
    ext y; rw [courantPairing_apply, ContMDiffMap.coe_one, Pi.one_apply]
    have hpe := (𝓟₀.atPoint y).pairing_ePlus_eMinus
    rw [𝓟₀.ePlus_eq y, 𝓟₀.eMinus_eq y, generalizedPairing_apply] at hpe
    simpa [SmoothForm.degreeOneEquiv_apply_apply_vec] using hpe
  have h1 : mextDerivₗ I 0 (SmoothForm.ofFunction (1 : C^∞⟮I, M; ℝ⟯)) = 0 :=
    SmoothForm.degreeOneEquiv.injective (by
      refine ContMDiffSection.ext fun y ↦ ContinuousLinearMap.ext fun v ↦ ?_
      rw [map_zero, ContMDiffSection.coe_zero, Pi.zero_apply, zero_apply,
        SmoothForm.degreeOneEquiv_mextDeriv_ofFunction]
      change mvfderiv I (fun _ : M ↦ (1 : ℝ)) y v = 0
      rw [mvfderiv_const]
      rfl)
  have hlift : courantDiffLift (I := I) (1 : C^∞⟮I, M; ℝ⟯) = 0 := by
    rw [courantDiffLift_def, h1]; rfl
  have hb := (𝓟₀.isNormal_iff.mp h𝓟).2.2
  rw [courantBracket_def, hp_const, hlift, smul_zero, sub_zero] at hb
  have hb' := congrArg Neg.neg (𝓟₀.isNormal_iff.mp h𝓟).2.2
  rw [neg_zero, ← courantBracket_swap, courantBracket_def, courantPairing_symm, hp_const, hlift,
    smul_zero, sub_zero] at hb'
  exact ⟨hb, hb'⟩

private lemma courantBracket_eq_dorfman_of_pairing_zero {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {e₁ e₂ : GeneralizedTangentSection I M} (hp : courantPairing e₁ e₂ = 0) :
    courantBracket e₁ e₂ = dorfmanBracket e₁ e₂ := by
  have h0 : SmoothForm.ofFunction (0 : C^∞⟮I, M; ℝ⟯) = 0 := by
    rw [← SmoothForm.ofFunctionLinearMap_apply, map_zero]
  simp [courantBracket_def, hp, courantDiffLift_def, h0]

private lemma complexPairing_bracket_zero_of_dorfman {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {e₀ e₁ : GeneralizedTangentSection I M} {s : ComplexGeneralizedSection I M}
    (hd : dorfmanBracket e₀ e₁ = 0)
    (hp₀ : courantPairing e₀ s.1 = 0 ∧ courantPairing e₀ s.2 = 0)
    (hp₁ : courantPairing e₁ s.1 = 0 ∧ courantPairing e₁ s.2 = 0) (x : M) :
    complexPairing
      ((1 : ℂ) ⊗ₜ[ℝ] (e₁.1 x, (SmoothForm.degreeOneEquiv e₁.2 x).toLinearMap))
      ((complexCourantBracket (e₀, 0) s).evalAt x) = 0 := by
  have hi1 := vectorFieldDerivation_courantPairing 0 e₀ e₁ s.1
  have hi2 := vectorFieldDerivation_courantPairing 0 e₀ e₁ s.2
  rw [← dorfmanBracket_def, hd, map_zero, LinearMap.zero_apply, zero_add, hp₁.1, map_zero] at hi1
  rw [← dorfmanBracket_def, hd, map_zero, LinearMap.zero_apply, zero_add, hp₁.2, map_zero] at hi2
  have hc1 : courantPairing e₁ (courantBracket e₀ s.1) x = 0 := by
    rw [courantBracket_eq_dorfman_of_pairing_zero hp₀.1]; exact (congrArg (· x) hi1).symm
  have hc2 : courantPairing e₁ (courantBracket e₀ s.2) x = 0 := by
    rw [courantBracket_eq_dorfman_of_pairing_zero hp₀.2]; exact (congrArg (· x) hi2).symm
  have h0b : courantBracket (0 : GeneralizedTangentSection I M) s.1 = 0 ∧
      courantBracket (0 : GeneralizedTangentSection I M) s.2 = 0 := ⟨by simp, by simp⟩
  rw [evalAt_def']
  simp only [complexCourantBracket_fst, complexCourantBracket_snd, h0b.1, h0b.2, sub_zero,
    add_zero, map_add, complexPairing_tmul, _root_.one_mul, _root_.mul_one]
  have g_eq (e : GeneralizedTangentSection I M) :
      generalizedPairing (e₁.1 x, (SmoothForm.degreeOneEquiv e₁.2 x).toLinearMap)
        (e.1 x, (SmoothForm.degreeOneEquiv e.2 x).toLinearMap) = courantPairing e₁ e x := by
    simp [generalizedPairing_apply, courantPairing_apply, SmoothForm.degreeOneEquiv_apply_apply_vec]
  rw [g_eq, g_eq, hc1, hc2]; simp

private lemma bracket_ePlus_eigOneZero {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (𝓟₀ : AlmostGeneralizedContactStructure I M) (h𝓟 : 𝓟₀.IsNormal)
    {s : ComplexGeneralizedSection I M} (hs : ∀ x, s.evalAt x ∈ (𝓟₀.atPoint x).eigOneZero)
    (x : M) :
    (complexCourantBracket (𝓟₀.ePlusSection, 0) s).evalAt x ∈ (𝓟₀.atPoint x).eigOneZero := by
  have hLp : (complexCourantBracket (𝓟₀.ePlusSection, 0) s).evalAt x ∈ (𝓟₀.atPoint x).lPlus := by
    refine (𝓟₀.isNormal_iff.mp h𝓟).1 (fun y ↦ ?_) (fun y ↦ ?_) x
    · rw [evalAt_def', ← 𝓟₀.ePlus_eq y]
      have hdz : ((0 : GeneralizedTangentSection I M).1 y,
          (SmoothForm.degreeOneEquiv (0 : GeneralizedTangentSection I M).2 y).toLinearMap) = 0 :=
        Prod.ext rfl (LinearMap.ext fun _ ↦ by simp)
      change (1 : ℂ) ⊗ₜ[ℝ] (𝓟₀.atPoint y).ePlus + Complex.I ⊗ₜ[ℝ] ((0 :
          GeneralizedTangentSection I M).1 y,
        (SmoothForm.degreeOneEquiv (0 : GeneralizedTangentSection I M).2 y).toLinearMap) ∈
          (𝓟₀.atPoint y).lPlus
      rw [hdz, TensorProduct.tmul_zero, add_zero, lPlus_def']
      exact Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨1, one_smul _ _⟩)
    · rw [lPlus_def']; exact Submodule.mem_sup_right (hs y)
  refine mem_eigOneZero_of_mem_lPlus_of_pairing_eMinus_eq_zero (𝓟₀.atPoint x) hLp ?_
  rw [𝓟₀.eMinus_eq x]
  exact complexPairing_bracket_zero_of_dorfman (dorfman_ePlus_eMinus_eq_zero 𝓟₀ h𝓟).1
    (eval_pairing_zero_of_eigOneZero (fun y ↦ Or.inl (𝓟₀.ePlus_eq y).symm) hs)
    (eval_pairing_zero_of_eigOneZero (fun y ↦ Or.inr (𝓟₀.eMinus_eq y).symm) hs) x

private lemma bracket_eMinus_eigOneZero {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (𝓟₀ : AlmostGeneralizedContactStructure I M) (h𝓟 : 𝓟₀.IsNormal)
    {s : ComplexGeneralizedSection I M} (hs : ∀ x, s.evalAt x ∈ (𝓟₀.atPoint x).eigOneZero)
    (x : M) :
    (complexCourantBracket (𝓟₀.eMinusSection, 0) s).evalAt x ∈ (𝓟₀.atPoint x).eigOneZero := by
  have hLm : (complexCourantBracket (𝓟₀.eMinusSection, 0) s).evalAt x ∈ (𝓟₀.atPoint x).lMinus := by
    refine (𝓟₀.isNormal_iff.mp h𝓟).2.1 (fun y ↦ ?_) (fun y ↦ ?_) x
    · rw [evalAt_def', ← 𝓟₀.eMinus_eq y]
      have hdz : ((0 : GeneralizedTangentSection I M).1 y,
          (SmoothForm.degreeOneEquiv (0 : GeneralizedTangentSection I M).2 y).toLinearMap) = 0 :=
        Prod.ext rfl (LinearMap.ext fun _ ↦ by simp)
      change (1 : ℂ) ⊗ₜ[ℝ] (𝓟₀.atPoint y).eMinus + Complex.I ⊗ₜ[ℝ] ((0 :
          GeneralizedTangentSection I M).1 y,
        (SmoothForm.degreeOneEquiv (0 : GeneralizedTangentSection I M).2 y).toLinearMap) ∈
          (𝓟₀.atPoint y).lMinus
      rw [hdz, TensorProduct.tmul_zero, add_zero, lMinus_def']
      exact Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨1, one_smul _ _⟩)
    · rw [lMinus_def']; exact Submodule.mem_sup_right (hs y)
  refine mem_eigOneZero_of_mem_lMinus_of_pairing_ePlus_eq_zero (𝓟₀.atPoint x) hLm ?_
  rw [𝓟₀.ePlus_eq x]
  exact complexPairing_bracket_zero_of_dorfman (dorfman_ePlus_eMinus_eq_zero 𝓟₀ h𝓟).2
    (eval_pairing_zero_of_eigOneZero (fun y ↦ Or.inr (𝓟₀.eMinus_eq y).symm) hs)
    (eval_pairing_zero_of_eigOneZero (fun y ↦ Or.inl (𝓟₀.ePlus_eq y).symm) hs) x

private def projKerPairSection {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (𝓟₀ : AlmostGeneralizedContactStructure I M) (e : GeneralizedTangentSection I M) :
    GeneralizedTangentSection I M :=
  e - (courantPairing 𝓟₀.eMinusSection e) • 𝓟₀.ePlusSection -
    (courantPairing 𝓟₀.ePlusSection e) • 𝓟₀.eMinusSection

private lemma projKerPairSection_eval {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (𝓟₀ : AlmostGeneralizedContactStructure I M) (e : GeneralizedTangentSection I M) (x : M) :
    ((projKerPairSection 𝓟₀ e).1 x,
      (SmoothForm.degreeOneEquiv (projKerPairSection 𝓟₀ e).2 x).toLinearMap) =
      (𝓟₀.atPoint x).projKerPair (e.1 x, (SmoothForm.degreeOneEquiv e.2 x).toLinearMap) := by
  have g_eq (a b : GeneralizedTangentSection I M) :
      courantPairing a b x = generalizedPairing
        (a.1 x, (SmoothForm.degreeOneEquiv a.2 x).toLinearMap)
        (b.1 x, (SmoothForm.degreeOneEquiv b.2 x).toLinearMap) := by
    simp [generalizedPairing_apply, courantPairing_apply, SmoothForm.degreeOneEquiv_apply_apply_vec]
  rw [LinearGeneralizedAlmostContact.projKerPair_apply, projKerPairSection]
  refine Prod.ext (by simp [g_eq, 𝓟₀.ePlus_eq x, 𝓟₀.eMinus_eq x]) (LinearMap.ext fun v ↦ ?_)
  simp [SmoothForm.degreeOneEquiv_apply_apply_vec, g_eq, 𝓟₀.ePlus_eq x, 𝓟₀.eMinus_eq x]

private def applySection {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (𝓟₀ : AlmostGeneralizedContactStructure I M) (e : GeneralizedTangentSection I M) :
    GeneralizedTangentSection I M :=
  let s : ContMDiffSection I (E × (E →L[ℝ] ℝ)) ∞ (GeneralizedTangentFiber I M) :=
    ⟨fun x ↦ (𝓟₀.atPoint x).toContinuousEndomorphism (e.1 x, SmoothForm.degreeOneEquiv e.2 x),
      fun x ↦ (𝓟₀.contMDiff_toEndomorphism x).clm_bundle_apply
        ((Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I)
          (E₂ := CotangentFiber I M)).mpr
          ⟨e.1.contMDiff x, (SmoothForm.degreeOneEquiv e.2).contMDiff x⟩)⟩
  (⟨fun x ↦ (s x).1, fun x ↦ ((Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I)
      (E₂ := CotangentFiber I M)).mp (s.contMDiff x)).1⟩,
    SmoothForm.degreeOneEquiv.symm
      ⟨fun x ↦ (s x).2, fun x ↦ ((Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I)
        (E₂ := CotangentFiber I M)).mp (s.contMDiff x)).2⟩)

private lemma applySection_eval {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (𝓟₀ : AlmostGeneralizedContactStructure I M) (e : GeneralizedTangentSection I M) (x : M) :
    ((applySection 𝓟₀ e).1 x, (SmoothForm.degreeOneEquiv (applySection 𝓟₀ e).2 x).toLinearMap) =
      (𝓟₀.atPoint x) (e.1 x, (SmoothForm.degreeOneEquiv e.2 x).toLinearMap) := by
  refine Prod.ext ?_ (LinearMap.ext fun v ↦ ?_)
  · change ((𝓟₀.atPoint x).toContinuousEndomorphism
      (e.1 x, SmoothForm.degreeOneEquiv e.2 x)).1 = _
    rw [LinearGeneralizedAlmostContact.toContinuousEndomorphism_apply]
  · dsimp only [applySection]
    rw [SmoothForm.degreeOneEquiv.apply_symm_apply]
    change ((𝓟₀.atPoint x).toContinuousEndomorphism
      (e.1 x, SmoothForm.degreeOneEquiv e.2 x)).2 v = _
    simp [LinearGeneralizedAlmostContact.toContinuousEndomorphism_apply]

private def eigOneZeroSection {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (𝓟₀ : AlmostGeneralizedContactStructure I M) (e : GeneralizedTangentSection I M) :
    ComplexGeneralizedSection I M :=
  let k := projKerPairSection 𝓟₀ e
  (k, -applySection 𝓟₀ k)

private lemma eigOneZeroSection_mem {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (𝓟₀ : AlmostGeneralizedContactStructure I M) (e : GeneralizedTangentSection I M) (x : M) :
    (eigOneZeroSection 𝓟₀ e).evalAt x ∈ (𝓟₀.atPoint x).eigOneZero := by
  rw [(𝓟₀.atPoint x).mem_eigOneZero_iff_exists]
  let u := (e.1 x, (SmoothForm.degreeOneEquiv e.2 x).toLinearMap)
  refine ⟨(𝓟₀.atPoint x).projKerPair u, (𝓟₀.atPoint x).projKerPair_mem_kerPair u, ?_⟩
  have deg_neg (α : SmoothForm I M ℝ 1) :
      (SmoothForm.degreeOneEquiv (-α) x).toLinearMap =
        -(SmoothForm.degreeOneEquiv α x).toLinearMap := by
    ext v; simp [SmoothForm.degreeOneEquiv_apply_apply_vec]
  rw [evalAt_def', eigOneZeroSection]
  have h1 := projKerPairSection_eval 𝓟₀ e x
  have h2 : ((-applySection 𝓟₀ (projKerPairSection 𝓟₀ e)).1 x,
      (SmoothForm.degreeOneEquiv (-applySection 𝓟₀ (projKerPairSection 𝓟₀ e)).2 x).toLinearMap) =
      -((𝓟₀.atPoint x) ((𝓟₀.atPoint x).projKerPair u)) := by
    rw [Prod.fst_neg, Prod.snd_neg, ContMDiffSection.coe_neg, Pi.neg_apply, deg_neg, ← Prod.neg_mk,
      applySection_eval, h1]
  rw [h1, h2, TensorProduct.tmul_neg, sub_eq_add_neg]

private lemma contMDiff_prod_bump_coeff [T2Space M₁] [T2Space M₂] {x₁ : M₁} {x₂ : M₂}
    {U₁ : Set M₁} {U₂ : Set M₂} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (ρ₁ : SmoothBumpFunction I₁ x₁) (ρ₂ : SmoothBumpFunction I₂ x₂)
    (hρ₁ : tsupport ρ₁ ⊆ U₁) (hρ₂ : tsupport ρ₂ ⊆ U₂)
    {c : M₁ × M₂ → ℝ} (hc : ContMDiffOn (I₁.prod I₂) 𝓘(ℝ) ∞ c (U₁ ×ˢ U₂)) :
    ContMDiff (I₁.prod I₂) 𝓘(ℝ) ∞ (fun q : M₁ × M₂ ↦ (ρ₁ q.1 * ρ₂ q.2) * c q) := by
  intro q
  by_cases hq : q.1 ∈ tsupport ρ₁ ∧ q.2 ∈ tsupport ρ₂
  · have hqU : q ∈ U₁ ×ˢ U₂ := ⟨hρ₁ hq.1, hρ₂ hq.2⟩
    have hχ : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) ∞ (fun r : M₁ × M₂ ↦ ρ₁ r.1 * ρ₂ r.2) q :=
      (ρ₁.contMDiff.comp contMDiff_fst q).mul (ρ₂.contMDiff.comp contMDiff_snd q)
    exact hχ.mul (hc.contMDiffAt ((hU₁.prod hU₂).mem_nhds hqU))
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    rcases not_and_or.mp hq with h1 | h2
    · filter_upwards [((isOpen_compl_iff.mpr (isClosed_tsupport _)).preimage
        continuous_fst).mem_nhds h1] with r hr
      simp [Function.notMem_support.mp fun hs ↦ hr (subset_closure hs)]
    · filter_upwards [((isOpen_compl_iff.mpr (isClosed_tsupport _)).preimage
        continuous_snd).mem_nhds h2] with r hr
      simp [Function.notMem_support.mp fun hs ↦ hr (subset_closure hs)]

section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma evalAt_complex_zero (q : M) :
    ComplexGeneralizedSection.evalAt (0 : ComplexGeneralizedSection I M) q = 0 := by
  rw [evalAt_def']
  have hz : ((0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) q,
      (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1) q).toLinearMap) = 0 :=
    Prod.ext rfl (LinearMap.ext fun _ ↦ by simp)
  simp only [Prod.fst_zero, Prod.snd_zero, hz, TensorProduct.tmul_zero, add_zero]

private lemma evalAt_complex_add (a b : ComplexGeneralizedSection I M) (q : M) :
    (a + b).evalAt q = a.evalAt q + b.evalAt q := by
  have deg_add (α β : SmoothForm I M ℝ 1) : (SmoothForm.degreeOneEquiv (α + β) q).toLinearMap =
      (SmoothForm.degreeOneEquiv α q).toLinearMap + (SmoothForm.degreeOneEquiv β q).toLinearMap :=
    LinearMap.ext fun _ ↦ by simp [SmoothForm.degreeOneEquiv_apply_apply_vec]
  rw [evalAt_def', evalAt_def', evalAt_def']
  simp only [Prod.fst_add, Prod.snd_add, ContMDiffSection.coe_add, Pi.add_apply, deg_add,
    ← Prod.mk_add_mk, TensorProduct.tmul_add]; abel

private lemma evalAt_complex_neg (s : ComplexGeneralizedSection I M) (q : M) :
    (-s).evalAt q = -s.evalAt q := by
  have deg_neg (α : SmoothForm I M ℝ 1) : (SmoothForm.degreeOneEquiv (-α) q).toLinearMap =
      -(SmoothForm.degreeOneEquiv α q).toLinearMap :=
    LinearMap.ext fun _ ↦ by simp [SmoothForm.degreeOneEquiv_apply_apply_vec]
  rw [evalAt_def', evalAt_def']
  simp only [Prod.fst_neg, Prod.snd_neg, ContMDiffSection.coe_neg, Pi.neg_apply, deg_neg,
    ← Prod.neg_mk, TensorProduct.tmul_neg]; abel

variable [FiniteDimensional ℝ E]

private lemma courantBracket_neg_left (a b : GeneralizedTangentSection I M) :
    courantBracket (-a) b = -courantBracket a b := by simp

private lemma courantBracket_zero_left' (b : GeneralizedTangentSection I M) :
    courantBracket (0 : GeneralizedTangentSection I M) b = 0 := by simp

private lemma complexCourantBracket_self_eq_zero (s : ComplexGeneralizedSection I M) :
    complexCourantBracket s s = 0 := by
  have hself (e : GeneralizedTangentSection I M) : courantBracket e e = 0 := by
    have h := courantBracket_swap e e
    have h2 : (2 : ℝ) • courantBracket e e = 0 := by
      rw [two_smul]; conv_rhs => rw [← add_neg_cancel (courantBracket e e), ← h]
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  refine Prod.ext ?_ ?_
  · rw [complexCourantBracket_fst, hself, hself, sub_self]; rfl
  · rw [complexCourantBracket_snd, courantBracket_swap s.2 s.1, add_neg_cancel]; rfl

end

private lemma complexCourantBracket_prod_inl_cross
    (e₁ : GeneralizedTangentSection I₁ M₁) (e₂ : GeneralizedTangentSection I₂ M₂)
    (w : ComplexGeneralizedSection I₁ M₁) :
    complexCourantBracket
      (liftInlSection (I₂ := I₂) (M₂ := M₂) e₁, -liftInrSection (I₁ := I₁) (M₁ := M₁) e₂)
      (liftInlComplexSection (I₂ := I₂) (M₂ := M₂) w) =
      liftInlComplexSection (I₂ := I₂) (M₂ := M₂) (complexCourantBracket (e₁, 0) w) := by
  refine Prod.ext ?_ ?_
  · simp only [complexCourantBracket_fst, liftInlComplexSection_fst, liftInlComplexSection_snd]
    rw [courantBracket_liftInl, courantBracket_neg_left, courantBracket_liftInr_liftInl,
      neg_zero, sub_zero, courantBracket_zero_left', sub_zero]
  · simp only [complexCourantBracket_snd, liftInlComplexSection_fst, liftInlComplexSection_snd]
    rw [courantBracket_liftInl, courantBracket_neg_left, courantBracket_liftInr_liftInl,
      neg_zero, add_zero, courantBracket_zero_left', add_zero]

private lemma complexCourantBracket_prod_inr_cross
    (e₁ : GeneralizedTangentSection I₁ M₁) (e₂ : GeneralizedTangentSection I₂ M₂)
    (w : ComplexGeneralizedSection I₂ M₂) (q : M₁ × M₂) :
    (complexCourantBracket
      (liftInlSection (I₂ := I₂) (M₂ := M₂) e₁, -liftInrSection (I₁ := I₁) (M₁ := M₁) e₂)
      (liftInrComplexSection (I₁ := I₁) (M₁ := M₁) w)).evalAt q =
      (-Complex.I) • (liftInrComplexSection (I₁ := I₁) (M₁ := M₁)
        (complexCourantBracket (e₂, 0) w)).evalAt q := by
  have hbr_eq : complexCourantBracket
        (liftInlSection (I₂ := I₂) (M₂ := M₂) e₁, -liftInrSection (I₁ := I₁) (M₁ := M₁) e₂)
        (liftInrComplexSection (I₁ := I₁) (M₁ := M₁) w) =
      liftInrComplexSection (I₁ := I₁) (M₁ := M₁)
        (courantBracket e₂ w.2, -courantBracket e₂ w.1) := by
    refine Prod.ext ?_ ?_
    · simp only [complexCourantBracket_fst, liftInrComplexSection_fst, liftInrComplexSection_snd]
      rw [courantBracket_liftInl_liftInr, zero_sub, courantBracket_neg_left,
        courantBracket_liftInr, neg_neg]
    · simp only [complexCourantBracket_snd, liftInrComplexSection_fst, liftInrComplexSection_snd]
      rw [courantBracket_liftInl_liftInr, zero_add, courantBracket_neg_left,
        courantBracket_liftInr, liftInrSection_neg]
  have hinner :
      ComplexGeneralizedSection.evalAt (courantBracket e₂ w.2, -courantBracket e₂ w.1) q.2 =
        (-Complex.I) • (complexCourantBracket (e₂, 0) w).evalAt q.2 := by
    have hbr2_1 : (complexCourantBracket (e₂, 0) w).1 = courantBracket e₂ w.1 := by
      rw [complexCourantBracket_fst]; dsimp only; rw [courantBracket_zero_left', sub_zero]
    have hbr2_2 : (complexCourantBracket (e₂, 0) w).2 = courantBracket e₂ w.2 := by
      rw [complexCourantBracket_snd]; dsimp only; rw [courantBracket_zero_left', add_zero]
    have deg_neg' (α : SmoothForm I₂ M₂ ℝ 1) :
        (SmoothForm.degreeOneEquiv (-α) q.2).toLinearMap =
          -(SmoothForm.degreeOneEquiv α q.2).toLinearMap := by
      ext v; simp [SmoothForm.degreeOneEquiv_apply_apply_vec]
    rw [evalAt_def', evalAt_def', hbr2_1, hbr2_2]
    simp only [Prod.fst_neg, Prod.snd_neg, ContMDiffSection.coe_neg, Pi.neg_apply, deg_neg',
      ← Prod.neg_mk, TensorProduct.tmul_neg, smul_add, TensorProduct.smul_tmul',
      smul_eq_mul, neg_mul, _root_.mul_one, Complex.I_mul_I, neg_neg, TensorProduct.neg_tmul]
    abel
  rw [hbr_eq]
  refine (evalAt_liftInrComplexSection _ q).trans ?_
  refine (congrArg _ hinner).trans ?_
  rw [map_smul]
  exact congrArg ((-Complex.I) • ·) (evalAt_liftInrComplexSection _ q).symm

private lemma complexCourantBracket_prodPlus_prodMinus
    (𝓟₁ : AlmostGeneralizedContactStructure I₁ M₁) (h𝓟₁ : 𝓟₁.IsNormal)
    (𝓟₂ : AlmostGeneralizedContactStructure I₂ M₂) (h𝓟₂ : 𝓟₂.IsNormal) :
    complexCourantBracket (𝓟₁.prodPlusSection 𝓟₂) (𝓟₁.prodMinusSection 𝓟₂) = 0 := by
  refine Prod.ext ?_ ?_
  · rw [complexCourantBracket_fst]
    dsimp only [AlmostGeneralizedContactStructure.prodPlusSection,
      AlmostGeneralizedContactStructure.prodMinusSection]
    rw [courantBracket_liftInl, (𝓟₁.isNormal_iff.mp h𝓟₁).2.2, liftInlSection_zero,
      courantBracket_neg_left, map_neg, neg_neg, courantBracket_liftInr,
      (𝓟₂.isNormal_iff.mp h𝓟₂).2.2, liftInrSection_zero, sub_self]; rfl
  · rw [complexCourantBracket_snd]
    dsimp only [AlmostGeneralizedContactStructure.prodPlusSection,
      AlmostGeneralizedContactStructure.prodMinusSection]
    rw [map_neg, courantBracket_liftInl_liftInr, neg_zero, courantBracket_neg_left,
      courantBracket_liftInr_liftInl, neg_zero, add_zero]; rfl

private lemma mem_prod_eig_zero (𝓟₁ : AlmostGeneralizedContactStructure I₁ M₁)
    (𝓟₂ : AlmostGeneralizedContactStructure I₂ M₂) (q : M₁ × M₂) :
    ComplexGeneralizedSection.evalAt (0 : ComplexGeneralizedSection (I₁.prod I₂) (M₁ × M₂)) q ∈
      ((𝓟₁.prodGeneralizedComplex 𝓟₂).atPoint q).complexPlusIEigenspace := by
  rw [evalAt_complex_zero]; exact Submodule.zero_mem _

private lemma mem_prod_eig_neg (𝓟₁ : AlmostGeneralizedContactStructure I₁ M₁)
    (𝓟₂ : AlmostGeneralizedContactStructure I₂ M₂)
    {s : ComplexGeneralizedSection (I₁.prod I₂) (M₁ × M₂)} {q : M₁ × M₂}
    (h : s.evalAt q ∈ ((𝓟₁.prodGeneralizedComplex 𝓟₂).atPoint q).complexPlusIEigenspace) :
    (-s).evalAt q ∈ ((𝓟₁.prodGeneralizedComplex 𝓟₂).atPoint q).complexPlusIEigenspace := by
  rw [evalAt_complex_neg]; exact Submodule.neg_mem _ h

private lemma mem_prod_bracket_prodPlus_inl (𝓟₁ : AlmostGeneralizedContactStructure I₁ M₁)
    (h𝓟₁ : 𝓟₁.IsNormal) (𝓟₂ : AlmostGeneralizedContactStructure I₂ M₂)
    {s : ComplexGeneralizedSection I₁ M₁} (hs : ∀ y, s.evalAt y ∈ (𝓟₁.atPoint y).eigOneZero)
    (q : M₁ × M₂) :
    (complexCourantBracket (𝓟₁.prodPlusSection 𝓟₂) (liftInlComplexSection s)).evalAt q ∈
      ((𝓟₁.prodGeneralizedComplex 𝓟₂).atPoint q).complexPlusIEigenspace := by
  dsimp only [AlmostGeneralizedContactStructure.prodPlusSection]
  rw [complexCourantBracket_prod_inl_cross,
    AlmostGeneralizedContactStructure.atPoint_prodGeneralizedComplex, evalAt_liftInlComplexSection]
  exact prodInl_eigOneZero_mem _ _ (bracket_ePlus_eigOneZero 𝓟₁ h𝓟₁ hs q.1)

private lemma mem_prod_bracket_prodMinus_inl (𝓟₁ : AlmostGeneralizedContactStructure I₁ M₁)
    (h𝓟₁ : 𝓟₁.IsNormal) (𝓟₂ : AlmostGeneralizedContactStructure I₂ M₂)
    {s : ComplexGeneralizedSection I₁ M₁} (hs : ∀ y, s.evalAt y ∈ (𝓟₁.atPoint y).eigOneZero)
    (q : M₁ × M₂) :
    (complexCourantBracket (𝓟₁.prodMinusSection 𝓟₂) (liftInlComplexSection s)).evalAt q ∈
      ((𝓟₁.prodGeneralizedComplex 𝓟₂).atPoint q).complexPlusIEigenspace := by
  dsimp only [AlmostGeneralizedContactStructure.prodMinusSection]
  rw [complexCourantBracket_prod_inl_cross,
    AlmostGeneralizedContactStructure.atPoint_prodGeneralizedComplex, evalAt_liftInlComplexSection]
  exact prodInl_eigOneZero_mem _ _ (bracket_eMinus_eigOneZero 𝓟₁ h𝓟₁ hs q.1)

private lemma mem_prod_bracket_prodPlus_inr (𝓟₁ : AlmostGeneralizedContactStructure I₁ M₁)
    (𝓟₂ : AlmostGeneralizedContactStructure I₂ M₂) (h𝓟₂ : 𝓟₂.IsNormal)
    {s : ComplexGeneralizedSection I₂ M₂} (hs : ∀ y, s.evalAt y ∈ (𝓟₂.atPoint y).eigOneZero)
    (q : M₁ × M₂) :
    (complexCourantBracket (𝓟₁.prodPlusSection 𝓟₂) (liftInrComplexSection s)).evalAt q ∈
      ((𝓟₁.prodGeneralizedComplex 𝓟₂).atPoint q).complexPlusIEigenspace := by
  dsimp only [AlmostGeneralizedContactStructure.prodPlusSection]
  rw [complexCourantBracket_prod_inr_cross,
    AlmostGeneralizedContactStructure.atPoint_prodGeneralizedComplex, evalAt_liftInrComplexSection]
  exact Submodule.smul_mem _ _
    (prodInr_eigOneZero_mem _ _ (bracket_ePlus_eigOneZero 𝓟₂ h𝓟₂ hs q.2))

private lemma mem_prod_bracket_prodMinus_inr (𝓟₁ : AlmostGeneralizedContactStructure I₁ M₁)
    (𝓟₂ : AlmostGeneralizedContactStructure I₂ M₂) (h𝓟₂ : 𝓟₂.IsNormal)
    {s : ComplexGeneralizedSection I₂ M₂} (hs : ∀ y, s.evalAt y ∈ (𝓟₂.atPoint y).eigOneZero)
    (q : M₁ × M₂) :
    (complexCourantBracket (𝓟₁.prodMinusSection 𝓟₂) (liftInrComplexSection s)).evalAt q ∈
      ((𝓟₁.prodGeneralizedComplex 𝓟₂).atPoint q).complexPlusIEigenspace := by
  dsimp only [AlmostGeneralizedContactStructure.prodMinusSection]
  rw [complexCourantBracket_prod_inr_cross,
    AlmostGeneralizedContactStructure.atPoint_prodGeneralizedComplex, evalAt_liftInrComplexSection]
  exact Submodule.smul_mem _ _
    (prodInr_eigOneZero_mem _ _ (bracket_eMinus_eigOneZero 𝓟₂ h𝓟₂ hs q.2))

private lemma mem_eigOneZero_bracket_of_isNormal {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (𝓟₀ : AlmostGeneralizedContactStructure I M) (h𝓟 : 𝓟₀.IsNormal)
    {s₁ s₂ : ComplexGeneralizedSection I M}
    (hs₁ : ∀ y, s₁.evalAt y ∈ (𝓟₀.atPoint y).eigOneZero)
    (hs₂ : ∀ y, s₂.evalAt y ∈ (𝓟₀.atPoint y).eigOneZero) (x : M) :
    (complexCourantBracket s₁ s₂).evalAt x ∈ (𝓟₀.atPoint x).eigOneZero := by
  rw [← lPlus_inf_lMinus_eq]
  exact ⟨(𝓟₀.isNormal_iff.mp h𝓟).1
      (fun y ↦ by rw [lPlus_def']; exact Submodule.mem_sup_right (hs₁ y))
      (fun y ↦ by rw [lPlus_def']; exact Submodule.mem_sup_right (hs₂ y)) x,
    (𝓟₀.isNormal_iff.mp h𝓟).2.1
      (fun y ↦ by rw [lMinus_def']; exact Submodule.mem_sup_right (hs₁ y))
      (fun y ↦ by rw [lMinus_def']; exact Submodule.mem_sup_right (hs₂ y)) x⟩

private lemma mem_prod_bracket_inl_inl (𝓟₁ : AlmostGeneralizedContactStructure I₁ M₁)
    (h𝓟₁ : 𝓟₁.IsNormal) (𝓟₂ : AlmostGeneralizedContactStructure I₂ M₂)
    {s₁ s₂ : ComplexGeneralizedSection I₁ M₁}
    (hs₁ : ∀ y, s₁.evalAt y ∈ (𝓟₁.atPoint y).eigOneZero)
    (hs₂ : ∀ y, s₂.evalAt y ∈ (𝓟₁.atPoint y).eigOneZero) (q : M₁ × M₂) :
    (complexCourantBracket (liftInlComplexSection s₁) (liftInlComplexSection s₂)).evalAt q ∈
      ((𝓟₁.prodGeneralizedComplex 𝓟₂).atPoint q).complexPlusIEigenspace := by
  rw [complexCourantBracket_liftInl,
    AlmostGeneralizedContactStructure.atPoint_prodGeneralizedComplex, evalAt_liftInlComplexSection]
  exact prodInl_eigOneZero_mem _ _ (mem_eigOneZero_bracket_of_isNormal 𝓟₁ h𝓟₁ hs₁ hs₂ q.1)

private lemma mem_prod_bracket_inr_inr (𝓟₁ : AlmostGeneralizedContactStructure I₁ M₁)
    (𝓟₂ : AlmostGeneralizedContactStructure I₂ M₂) (h𝓟₂ : 𝓟₂.IsNormal)
    {s₁ s₂ : ComplexGeneralizedSection I₂ M₂}
    (hs₁ : ∀ y, s₁.evalAt y ∈ (𝓟₂.atPoint y).eigOneZero)
    (hs₂ : ∀ y, s₂.evalAt y ∈ (𝓟₂.atPoint y).eigOneZero) (q : M₁ × M₂) :
    (complexCourantBracket (liftInrComplexSection s₁) (liftInrComplexSection s₂)).evalAt q ∈
      ((𝓟₁.prodGeneralizedComplex 𝓟₂).atPoint q).complexPlusIEigenspace := by
  rw [complexCourantBracket_liftInr,
    AlmostGeneralizedContactStructure.atPoint_prodGeneralizedComplex, evalAt_liftInrComplexSection]
  exact prodInr_eigOneZero_mem _ _ (mem_eigOneZero_bracket_of_isNormal 𝓟₂ h𝓟₂ hs₁ hs₂ q.2)

private lemma kerPair_expand {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (P : AlmostGeneralizedContactStructure I M) (q : M)
    {dT dC : ℕ} (eT : Fin dT → GeneralizedTangentSection I M)
    (eC : Fin dC → GeneralizedTangentSection I M)
    (cT : Fin dT → ℝ) (cC : Fin dC → ℝ)
    (k_fib : TangentSpace I q × Module.Dual ℝ (TangentSpace I q))
    (hk_mem : k_fib ∈ (P.atPoint q).kerPair)
    (hk_split : k_fib =
      (∑ i, cT i • ((eT i).1 q, (SmoothForm.degreeOneEquiv (eT i).2 q).toLinearMap)) +
        ∑ j, cC j • ((eC j).1 q, (SmoothForm.degreeOneEquiv (eC j).2 q).toLinearMap)) :
    (1 : ℂ) ⊗ₜ[ℝ] k_fib - Complex.I ⊗ₜ[ℝ] ((P.atPoint q) k_fib) =
      ∑ i, (cT i : ℂ) • (eigOneZeroSection P (eT i)).evalAt q +
        ∑ j, (cC j : ℂ) • (eigOneZeroSection P (eC j)).evalAt q := by
  let ψ : (TangentSpace I q × Module.Dual ℝ (TangentSpace I q)) →ₗ[ℝ]
      ℂ ⊗[ℝ] (TangentSpace I q × Module.Dual ℝ (TangentSpace I q)) :=
    { toFun w := (1 : ℂ) ⊗ₜ[ℝ] ((P.atPoint q).projKerPair w) -
        Complex.I ⊗ₜ[ℝ] ((P.atPoint q) ((P.atPoint q).projKerPair w))
      map_add' a b := by simp only [map_add, TensorProduct.tmul_add]; abel
      map_smul' r a := by
        dsimp
        rw [map_smul, map_smul, TensorProduct.tmul_smul, TensorProduct.tmul_smul, smul_sub] }
  have hk_id : (P.atPoint q).projKerPair k_fib = k_fib := by
    have hm := ((P.atPoint q).mem_kerPair_iff k_fib).mp hk_mem
    simp [LinearGeneralizedAlmostContact.projKerPair_apply, hm.1, hm.2]
  have hLHS : ψ k_fib = (1 : ℂ) ⊗ₜ[ℝ] k_fib - Complex.I ⊗ₜ[ℝ] ((P.atPoint q) k_fib) := by
    change (1 : ℂ) ⊗ₜ[ℝ] ((P.atPoint q).projKerPair k_fib) -
        Complex.I ⊗ₜ[ℝ] ((P.atPoint q) ((P.atPoint q).projKerPair k_fib)) = _
    rw [hk_id]
  have hrs (r : ℝ) (z : ℂ ⊗[ℝ] (TangentSpace I q × Module.Dual ℝ (TangentSpace I q))) :
      r • z = (r : ℂ) • z := (IsScalarTower.algebraMap_smul (R := ℝ) (A := ℂ) r z).symm
  rw [← hLHS, hk_split, map_add, map_sum, map_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun idx _ ↦ ?_ <;>
  · rw [map_smul, hrs]
    congr 1
    rw [evalAt_def', eigOneZeroSection]
    simp [Prod.fst_neg, Prod.snd_neg, ← Prod.neg_mk, applySection_eval,
      projKerPairSection_eval, ψ, TensorProduct.tmul_neg, sub_eq_add_neg]

private lemma kerPair_split_expand {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (P : AlmostGeneralizedContactStructure I M) (q : M) {dT dC : ℕ}
    (FT : Fin dT → Π x : M, TangentSpace I x)
    (hFT : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x ↦ TotalSpace.mk' E x (FT i x)))
    (FC : Fin dC → Π x : M, CotangentFiber I M x)
    (hFC : ∀ j, ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (FC j x)))
    (cT : Fin dT → ℝ) (cC : Fin dC → ℝ) (kV : TangentSpace I q) (kC : CotangentFiber I M q)
    (hkV : kV = ∑ i, cT i • FT i q) (hkC : kC = ∑ j, cC j • FC j q)
    (k_fib : TangentSpace I q × Module.Dual ℝ (TangentSpace I q))
    (hk_mem : k_fib ∈ (P.atPoint q).kerPair) (hk_eq : k_fib = (kV, kC.toLinearMap)) :
    (1 : ℂ) ⊗ₜ[ℝ] k_fib - Complex.I ⊗ₜ[ℝ] ((P.atPoint q) k_fib) =
      ∑ i, (cT i : ℂ) • (eigOneZeroSection P (⟨FT i, hFT i⟩, 0)).evalAt q +
        ∑ j, (cC j : ℂ) •
          (eigOneZeroSection P (0, SmoothForm.degreeOneEquiv.symm ⟨FC j, hFC j⟩)).evalAt q := by
  refine kerPair_expand P q _ _ cT cC k_fib hk_mem ?_
  rw [hk_eq]
  refine Prod.ext ?_ (LinearMap.ext fun v ↦ ?_)
  · simp [hkV, Prod.fst_sum]
  · simp [hkC, Prod.snd_sum]

private lemma prod_eig_decomp_linear {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    (P₁ : LinearGeneralizedAlmostContact V₁) (P₂ : LinearGeneralizedAlmostContact V₂)
    (u v : (V₁ × V₂) × Module.Dual ℝ (V₁ × V₂))
    (hre : (P₁.prodGeneralizedComplex P₂) u = -v) :
    let E := LinearGeneralizedComplexStructure.prodDualEquiv V₁ V₂
    let a₁ := generalizedPairing P₁.eMinus (E u).1
    let b₁ := generalizedPairing P₁.ePlus (E u).1
    let a₂ := generalizedPairing P₂.eMinus (E u).2
    let b₂ := generalizedPairing P₂.ePlus (E u).2
    let k₁ := P₁.projKerPair (E u).1
    let k₂ := P₂.projKerPair (E u).2
    (1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v =
      (LinearGeneralizedAlmostContact.prodInl V₁ V₂).baseChange ℂ
        ((1 : ℂ) ⊗ₜ[ℝ] k₁ - Complex.I ⊗ₜ[ℝ] (P₁ k₁)) +
      (LinearGeneralizedAlmostContact.prodInr V₁ V₂).baseChange ℂ
        ((1 : ℂ) ⊗ₜ[ℝ] k₂ - Complex.I ⊗ₜ[ℝ] (P₂ k₂)) +
      ((a₁ : ℂ) + Complex.I * (a₂ : ℂ)) • (P₁.prodPlusVec P₂) +
      ((b₁ : ℂ) + Complex.I * (b₂ : ℂ)) • (P₁.prodMinusVec P₂) := by
  intro E a₁ b₁ a₂ b₂ k₁ k₂
  have hv_eq : v = -(P₁.prodGeneralizedComplex P₂ u) := by rw [hre, neg_neg]
  have hu1 : (E u).1 = k₁ + a₁ • P₁.ePlus + b₁ • P₁.eMinus := by
    dsimp only [k₁]; rw [LinearGeneralizedAlmostContact.projKerPair_apply]; simp [a₁, b₁]; abel
  have hu2 : (E u).2 = k₂ + a₂ • P₂.ePlus + b₂ • P₂.eMinus := by
    dsimp only [k₂]; rw [LinearGeneralizedAlmostContact.projKerPair_apply]; simp [a₂, b₂]; abel
  have hu_dec : u = LinearGeneralizedAlmostContact.prodInl _ _ k₁ +
      LinearGeneralizedAlmostContact.prodInr _ _ k₂ +
      a₁ • LinearGeneralizedAlmostContact.prodInl _ _ P₁.ePlus +
      a₂ • LinearGeneralizedAlmostContact.prodInr _ _ P₂.ePlus +
      b₁ • LinearGeneralizedAlmostContact.prodInl _ _ P₁.eMinus +
      b₂ • LinearGeneralizedAlmostContact.prodInr _ _ P₂.eMinus := by
    conv_lhs => rw [← E.symm_apply_apply u]
    have hsym (p1 p2) : E.symm (p1, p2) = LinearGeneralizedAlmostContact.prodInl _ _ p1 +
        LinearGeneralizedAlmostContact.prodInr _ _ p2 := by
      dsimp only [E]
      rw [LinearGeneralizedAlmostContact.prodInl_def, LinearGeneralizedAlmostContact.prodInr_def,
        ← map_add]
      rw [Prod.mk_add_mk, add_zero, zero_add]
    rw [← Prod.mk.eta (p := E u), hsym, hu1, hu2, map_add, map_add, map_add, map_add, map_smul,
      map_smul, map_smul, map_smul]; abel
  have hv_dec : v = -LinearGeneralizedAlmostContact.prodInl _ _ (P₁ k₁) -
      LinearGeneralizedAlmostContact.prodInr _ _ (P₂ k₂) +
      a₂ • LinearGeneralizedAlmostContact.prodInl _ _ P₁.ePlus -
      a₁ • LinearGeneralizedAlmostContact.prodInr _ _ P₂.ePlus +
      b₂ • LinearGeneralizedAlmostContact.prodInl _ _ P₁.eMinus -
      b₁ • LinearGeneralizedAlmostContact.prodInr _ _ P₂.eMinus := by
    rw [hv_eq]; conv_lhs => rw [hu_dec]
    have hJk₁ : (P₁.prodGeneralizedComplex P₂)
        (LinearGeneralizedAlmostContact.prodInl _ _ k₁) =
        LinearGeneralizedAlmostContact.prodInl _ _ (P₁ k₁) :=
      P₁.prodGeneralizedComplex_prodInl_of_mem_kerPair P₂ (P₁.projKerPair_mem_kerPair (E u).1)
    have hJk₂ : (P₁.prodGeneralizedComplex P₂)
        (LinearGeneralizedAlmostContact.prodInr _ _ k₂) =
        LinearGeneralizedAlmostContact.prodInr _ _ (P₂ k₂) :=
      P₁.prodGeneralizedComplex_prodInr_of_mem_kerPair P₂ (P₂.projKerPair_mem_kerPair (E u).2)
    have hJP₁ := P₁.prodGeneralizedComplex_prodInl_ePlus P₂
    have hJP₂ := P₁.prodGeneralizedComplex_prodInr_ePlus P₂
    have hJM₁ := P₁.prodGeneralizedComplex_prodInl_eMinus P₂
    have hJM₂ := P₁.prodGeneralizedComplex_prodInr_eMinus P₂
    change -(P₁.prodGeneralizedComplex P₂ _) = _
    simp only [map_add, map_smul, hJk₁, hJk₂, hJP₁, hJP₂, hJM₁, hJM₂, smul_neg]
    abel
  have hsmul (r₁ r₂ : ℝ) (w₁ w₂ : (V₁ × V₂) × Module.Dual ℝ (V₁ × V₂)) :
      ((r₁ : ℂ) + Complex.I * (r₂ : ℂ)) • ((1 : ℂ) ⊗ₜ[ℝ] w₁ - Complex.I ⊗ₜ[ℝ] w₂) =
        (1 : ℂ) ⊗ₜ[ℝ] (r₁ • w₁ + r₂ • w₂) + Complex.I ⊗ₜ[ℝ] (r₂ • w₁ - r₁ • w₂) := by
    have hr (r : ℝ) (c : ℂ) (w : (V₁ × V₂) × Module.Dual ℝ (V₁ × V₂)) :
        c ⊗ₜ[ℝ] (r • w) = ((r : ℂ) * c) ⊗ₜ[ℝ] w := by
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Complex.real_smul]
    simp only [TensorProduct.tmul_add, TensorProduct.tmul_sub, hr, add_smul, smul_sub,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hI2 : (Complex.I * (r₂ : ℂ) * Complex.I) ⊗ₜ[ℝ] w₂ = -((r₂ : ℂ) ⊗ₜ[ℝ] w₂) := by
      rw [← TensorProduct.neg_tmul]; congr 1
      calc Complex.I * (r₂ : ℂ) * Complex.I = (Complex.I * Complex.I) * (r₂ : ℂ) := by ring
        _ = -(r₂ : ℂ) := by simp
    rw [hI2, mul_comm Complex.I (r₂ : ℂ)]; abel
  rw [LinearGeneralizedAlmostContact.prodPlusVec_def,
    LinearGeneralizedAlmostContact.prodMinusVec_def, hsmul a₁ a₂,
    hsmul b₁ b₂, map_sub, map_sub, LinearMap.baseChange_tmul,
    LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
  rw [hu_dec, hv_dec]
  have hr (r : ℝ) (c : ℂ) (w : (V₁ × V₂) × Module.Dual ℝ (V₁ × V₂)) :
      c ⊗ₜ[ℝ] (r • w) = r • (c ⊗ₜ[ℝ] w) := by rw [TensorProduct.tmul_smul]
  simp only [TensorProduct.tmul_add, TensorProduct.tmul_sub, TensorProduct.tmul_neg, hr]; abel

private lemma contMDiff_prod_frame_coeff₁ [T2Space M₁] [T2Space M₂]
    {x₁ : M₁} {x₂ : M₂} {U₁ : Set M₁} {U₂ : Set M₂}
    (hU₁_open : IsOpen U₁) (hU₂_open : IsOpen U₂)
    (ρ₁ : SmoothBumpFunction I₁ x₁) (ρ₂ : SmoothBumpFunction I₂ x₂)
    (hρ₁_supp : tsupport ρ₁ ⊆ U₁) (hρ₂_supp : tsupport ρ₂ ⊆ U₂)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] {W : M₁ → Type*}
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
    [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
    [ContMDiffVectorBundle ∞ G W I₁]
    (t : Trivialization G (π G W)) [MemTrivializationAtlas t] (ht_sub : U₁ ⊆ t.baseSet)
    (b : Module.Basis (Fin (Module.finrank ℝ G)) ℝ G)
    (v : ∀ q : M₁ × M₂, W q.1)
    (hv : ContMDiff (I₁.prod I₂) (I₁.prod 𝓘(ℝ, G)) ∞
      (fun q ↦ TotalSpace.mk' G (E := W) q.1 (v q))) :
    ∀ i, ContMDiff (I₁.prod I₂) 𝓘(ℝ) ∞ (fun q : M₁ × M₂ ↦
      (ρ₁ q.1 * ρ₂ q.2) * b.repr (t.continuousLinearMapAt ℝ q.1 (v q)) i) := fun i ↦ by
  refine contMDiff_prod_bump_coeff hU₁_open hU₂_open ρ₁ ρ₂ hρ₁_supp hρ₂_supp ?_
  have hon : ContMDiffOn (I₁.prod I₂) 𝓘(ℝ, G) ∞ (fun q : M₁ × M₂ ↦
      t.continuousLinearMapAt ℝ q.1 (v q)) (U₁ ×ˢ U₂) := by
    have hm := (t.contMDiffOn_iff (f := fun q : M₁ × M₂ ↦
        TotalSpace.mk' G (E := W) q.1 (v q))
      (fun q (hq : q ∈ U₁ ×ˢ U₂) ↦ t.mem_source.mpr (ht_sub hq.1))).mp
      (hv.contMDiffOn)
    refine hm.2.congr fun q hq ↦ ?_
    rw [t.continuousLinearMapAt_apply_of_mem ℝ (ht_sub hq.1)]
  exact ((b.coord i).toContinuousLinearMap.contDiff.contMDiff.comp_contMDiffOn hon).congr
    fun q _ ↦ rfl

private lemma contMDiff_prod_frame_coeff₂ [T2Space M₁] [T2Space M₂]
    {x₁ : M₁} {x₂ : M₂} {U₁ : Set M₁} {U₂ : Set M₂}
    (hU₁_open : IsOpen U₁) (hU₂_open : IsOpen U₂)
    (ρ₁ : SmoothBumpFunction I₁ x₁) (ρ₂ : SmoothBumpFunction I₂ x₂)
    (hρ₁_supp : tsupport ρ₁ ⊆ U₁) (hρ₂_supp : tsupport ρ₂ ⊆ U₂)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] {W : M₂ → Type*}
    [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
    [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
    [ContMDiffVectorBundle ∞ G W I₂]
    (t : Trivialization G (π G W)) [MemTrivializationAtlas t] (ht_sub : U₂ ⊆ t.baseSet)
    (b : Module.Basis (Fin (Module.finrank ℝ G)) ℝ G)
    (v : ∀ q : M₁ × M₂, W q.2)
    (hv : ContMDiff (I₁.prod I₂) (I₂.prod 𝓘(ℝ, G)) ∞
      (fun q ↦ TotalSpace.mk' G (E := W) q.2 (v q))) :
    ∀ i, ContMDiff (I₁.prod I₂) 𝓘(ℝ) ∞ (fun q : M₁ × M₂ ↦
      (ρ₁ q.1 * ρ₂ q.2) * b.repr (t.continuousLinearMapAt ℝ q.2 (v q)) i) := fun i ↦ by
  refine contMDiff_prod_bump_coeff hU₁_open hU₂_open ρ₁ ρ₂ hρ₁_supp hρ₂_supp ?_
  have hon : ContMDiffOn (I₁.prod I₂) 𝓘(ℝ, G) ∞ (fun q : M₁ × M₂ ↦
      t.continuousLinearMapAt ℝ q.2 (v q)) (U₁ ×ˢ U₂) := by
    have hm := (t.contMDiffOn_iff (f := fun q : M₁ × M₂ ↦
        TotalSpace.mk' G (E := W) q.2 (v q))
      (fun q (hq : q ∈ U₁ ×ˢ U₂) ↦ t.mem_source.mpr (ht_sub hq.2))).mp
      (hv.contMDiffOn)
    refine hm.2.congr fun q hq ↦ ?_
    rw [t.continuousLinearMapAt_apply_of_mem ℝ (ht_sub hq.2)]
  exact ((b.coord i).toContinuousLinearMap.contDiff.contMDiff.comp_contMDiffOn hon).congr
    fun q _ ↦ rfl

private lemma evalAt_sum_complexSmulSection {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {ι : Type*} [Fintype ι] (c d : ι → C^∞⟮I, M; ℝ⟯)
    (S : ι → ComplexGeneralizedSection I M) (q : M) :
    (∑ i : Fin (Fintype.card ι),
      complexSmulSection (c ((Fintype.equivFin ι).symm i)) (d ((Fintype.equivFin ι).symm i))
        (S ((Fintype.equivFin ι).symm i))).evalAt q =
      ∑ idx : ι, ((c idx q : ℂ) + Complex.I * (d idx q : ℂ)) • (S idx).evalAt q := by
  have hsum : ∀ (T : Finset (Fin (Fintype.card ι)))
      (g : Fin (Fintype.card ι) → ComplexGeneralizedSection I M),
      (∑ i ∈ T, g i).evalAt q = ∑ i ∈ T, (g i).evalAt q := fun T g ↦ by
    induction T using Finset.induction_on with
    | empty => simpa using evalAt_complex_zero q
    | @insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, evalAt_complex_add, ih]
  rw [hsum]
  simp_rw [evalAt_complexSmulSection]
  exact Fintype.sum_equiv (Fintype.equivFin ι).symm _ _ fun _ ↦ rfl

private lemma contMDiff_genTanSection {EB HM B E H M : Type*}
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HM]
    {IB : ModelWithCorners ℝ EB HM} [TopologicalSpace B] [ChartedSpace HM B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {b : B → M} (hb : ContMDiff IB I ∞ b) (e : GeneralizedTangentSection I M) :
    ContMDiff IB (I.prod 𝓘(ℝ, E × (E →L[ℝ] ℝ))) ∞
      (fun q : B ↦ TotalSpace.mk' (E × (E →L[ℝ] ℝ)) (E := GeneralizedTangentFiber I M)
        (b q) (e.1 (b q), SmoothForm.degreeOneEquiv e.2 (b q))) :=
  have hbase : ContMDiff I (I.prod 𝓘(ℝ, E × (E →L[ℝ] ℝ))) ∞
      (fun x : M ↦ TotalSpace.mk' (E × (E →L[ℝ] ℝ)) (E := GeneralizedTangentFiber I M)
        x (e.1 x, SmoothForm.degreeOneEquiv e.2 x)) :=
    fun x ↦ (Bundle.contMDiffAt_totalSpace_prod_iff
      (E₁ := TangentSpace I) (E₂ := CotangentFiber I M)).mpr
      ⟨e.1.contMDiff x, (SmoothForm.degreeOneEquiv e.2).contMDiff x⟩
  hbase.comp hb

private lemma contMDiff_sub_two_smul {EB HM B E H M F : Type*}
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HM]
    {IB : ModelWithCorners ℝ EB HM} [TopologicalSpace B] [ChartedSpace HM B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    {b : B → M} (hb : ContMDiff IB I ∞ b)
    {u : ∀ q, V (b q)}
    (hu : ContMDiff IB (I.prod 𝓘(ℝ, F)) ∞ (fun q ↦ TotalSpace.mk' F (b q) (u q)))
    (fa fb : C^∞⟮IB, B; ℝ⟯) {s₁ s₂ : ∀ x, V x}
    (hs₁ : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F x (s₁ x)))
    (hs₂ : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F x (s₂ x))) :
    ContMDiff IB (I.prod 𝓘(ℝ, F)) ∞
      (fun q ↦ TotalSpace.mk' F (b q) (u q - fa q • s₁ (b q) - fb q • s₂ (b q))) :=
  (hu.sub_sectionAlong (fa.contMDiff.smul_totalSpace (hs₁.comp hb))).sub_sectionAlong
    (fb.contMDiff.smul_totalSpace (hs₂.comp hb))

private lemma prod_local_basis_hs_eq
    (𝓟₁ : AlmostGeneralizedContactStructure I₁ M₁)
    (𝓟₂ : AlmostGeneralizedContactStructure I₂ M₂)
    (s : ComplexGeneralizedSection (I₁.prod I₂) (M₁ × M₂))
    (hs : ∀ q, s.evalAt q ∈ ((𝓟₁.prodGeneralizedComplex 𝓟₂).atPoint q).complexPlusIEigenspace)
    (q : M₁ × M₂) :
    let u₁ : TangentSpace I₁ q.1 × Module.Dual ℝ (TangentSpace I₁ q.1) :=
      ((equivTangentBundleProd I₁ M₁ I₂ M₂ (TotalSpace.mk' (E₁ × E₂) q (s.1.1 q))).1.snd,
        ((SmoothForm.degreeOneEquiv s.1.2 q) ∘L
          mfderiv I₁ (I₁.prod I₂) (fun x : M₁ ↦ (x, q.2)) q.1).toLinearMap)
    let u₂ : TangentSpace I₂ q.2 × Module.Dual ℝ (TangentSpace I₂ q.2) :=
      ((equivTangentBundleProd I₁ M₁ I₂ M₂ (TotalSpace.mk' (E₁ × E₂) q (s.1.1 q))).2.snd,
        ((SmoothForm.degreeOneEquiv s.1.2 q) ∘L
          mfderiv I₂ (I₁.prod I₂) (fun y : M₂ ↦ (q.1, y)) q.2).toLinearMap)
    let k₁ := (𝓟₁.atPoint q.1).projKerPair u₁
    let k₂ := (𝓟₂.atPoint q.2).projKerPair u₂
    let a₁ := generalizedPairing (𝓟₁.atPoint q.1).eMinus u₁
    let b₁ := generalizedPairing (𝓟₁.atPoint q.1).ePlus u₁
    let a₂ := generalizedPairing (𝓟₂.atPoint q.2).eMinus u₂
    let b₂ := generalizedPairing (𝓟₂.atPoint q.2).ePlus u₂
    s.evalAt q =
      (LinearGeneralizedAlmostContact.prodInl (TangentSpace I₁ q.1)
        (TangentSpace I₂ q.2)).baseChange ℂ
        ((1 : ℂ) ⊗ₜ[ℝ] k₁ - Complex.I ⊗ₜ[ℝ] ((𝓟₁.atPoint q.1) k₁)) +
      (LinearGeneralizedAlmostContact.prodInr (TangentSpace I₁ q.1)
        (TangentSpace I₂ q.2)).baseChange ℂ
        ((1 : ℂ) ⊗ₜ[ℝ] k₂ - Complex.I ⊗ₜ[ℝ] ((𝓟₂.atPoint q.2) k₂)) +
      ((a₁ : ℂ) + Complex.I * (a₂ : ℂ)) • ((𝓟₁.atPoint q.1).prodPlusVec (𝓟₂.atPoint q.2)) +
      ((b₁ : ℂ) + Complex.I * (b₂ : ℂ)) •
        ((𝓟₁.atPoint q.1).prodMinusVec (𝓟₂.atPoint q.2)) := by
  have hs_eig := hs q
  rw [LinearGeneralizedComplexStructure.mem_complexPlusIEigenspace_iff] at hs_eig
  let u : (TangentSpace I₁ q.1 × TangentSpace I₂ q.2) ×
      Module.Dual ℝ (TangentSpace I₁ q.1 × TangentSpace I₂ q.2) :=
    (s.1.1 q, (SmoothForm.degreeOneEquiv s.1.2 q).toLinearMap)
  let v : (TangentSpace I₁ q.1 × TangentSpace I₂ q.2) ×
      Module.Dual ℝ (TangentSpace I₁ q.1 × TangentSpace I₂ q.2) :=
    (s.2.1 q, (SmoothForm.degreeOneEquiv s.2.2 q).toLinearMap)
  have hre : ((𝓟₁.atPoint q.1).prodGeneralizedComplex (𝓟₂.atPoint q.2)) u = -v := by
    have h := congrArg
      (realPart (TangentSpace (I₁.prod I₂) q × Module.Dual ℝ (TangentSpace (I₁.prod I₂) q)))
      hs_eig
    have h0 : ((𝓟₁.prodGeneralizedComplex 𝓟₂).atPoint q)
        (s.1.1 q, (SmoothForm.degreeOneEquiv s.1.2 q).toLinearMap) =
        -(s.2.1 q, (SmoothForm.degreeOneEquiv s.2.2 q).toLinearMap) := by
      simpa [-atPoint_prodGeneralizedComplex, evalAt_def'] using h
    rwa [atPoint_prodGeneralizedComplex] at h0
  have hu₁_eq : (LinearGeneralizedComplexStructure.prodDualEquiv
      (TangentSpace I₁ q.1) (TangentSpace I₂ q.2) u).1 =
      ((equivTangentBundleProd I₁ M₁ I₂ M₂ (TotalSpace.mk' (E₁ × E₂) q (s.1.1 q))).1.snd,
        ((SmoothForm.degreeOneEquiv s.1.2 q) ∘L
          mfderiv I₁ (I₁.prod I₂) (fun x : M₁ ↦ (x, q.2)) q.1).toLinearMap) := by
    refine Prod.ext rfl (LinearMap.ext fun w ↦ ?_)
    simp [u, mfderiv_prod_left]; rfl
  have hu₂_eq : (LinearGeneralizedComplexStructure.prodDualEquiv
      (TangentSpace I₁ q.1) (TangentSpace I₂ q.2) u).2 =
      ((equivTangentBundleProd I₁ M₁ I₂ M₂ (TotalSpace.mk' (E₁ × E₂) q (s.1.1 q))).2.snd,
        ((SmoothForm.degreeOneEquiv s.1.2 q) ∘L
          mfderiv I₂ (I₁.prod I₂) (fun y : M₂ ↦ (q.1, y)) q.2).toLinearMap) := by
    refine Prod.ext rfl (LinearMap.ext fun w ↦ ?_)
    simp [u, mfderiv_prod_right]; rfl
  rw [evalAt_def']
  have hlin := prod_eig_decomp_linear (𝓟₁.atPoint q.1) (𝓟₂.atPoint q.2) u v hre
  dsimp only at hlin ⊢
  rw [hu₁_eq, hu₂_eq] at hlin
  exact hlin

private def smoothPairingAlong {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (b : M₁ × M₂ → M) (hb : ContMDiff (I₁.prod I₂) I ∞ b)
    (e : GeneralizedTangentSection I M)
    (eFib : ∀ x : M, TangentSpace I x × Module.Dual ℝ (TangentSpace I x))
    (heFib : ∀ x, eFib x = (e.1 x, (SmoothForm.degreeOneEquiv e.2 x).toLinearMap))
    {u : ∀ q : M₁ × M₂, GeneralizedTangentFiber I M (b q)}
    (hu : ContMDiff (I₁.prod I₂) (I.prod 𝓘(ℝ, E × (E →L[ℝ] ℝ))) ∞
      (fun q ↦ TotalSpace.mk' (E × (E →L[ℝ] ℝ)) (b q) (u q))) :
    C^∞⟮I₁.prod I₂, M₁ × M₂; ℝ⟯ :=
  ⟨fun q ↦ generalizedPairing (eFib (b q)) ((u q).1, (u q).2.toLinearMap), fun q ↦ by
    have he' := (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I)
      (E₂ := CotangentFiber I M)).mp (contMDiff_genTanSection hb e q)
    have hu' := (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I)
      (E₂ := CotangentFiber I M)).mp (hu q)
    have h1 : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) ∞
        (fun r ↦ SmoothForm.degreeOneEquiv e.2 (b r) (u r).1) q :=
      (Bundle.Trivial.contMDiffAt_mk_iff.mp (he'.2.clm_bundle_apply hu'.1)).2
    have h2 : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) ∞ (fun r ↦ (u r).2 (e.1 (b r))) q :=
      (Bundle.Trivial.contMDiffAt_mk_iff.mp (hu'.2.clm_bundle_apply he'.1)).2
    refine (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
    simp [heFib, generalizedPairing_apply]⟩

private def prodLocalW {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (𝓟₀ : AlmostGeneralizedContactStructure I M)
    {dT dC : ℕ} (FT : Fin dT → Π x : M, TangentSpace I x)
    (hFT : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x ↦ TotalSpace.mk' E x (FT i x)))
    (FC : Fin dC → Π x : M, CotangentFiber I M x)
    (hFC : ∀ j, ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (FC j x))) :
    (Fin dT ⊕ Fin dC) → ComplexGeneralizedSection I M := fun idx ↦
  match idx with
  | .inl i => eigOneZeroSection 𝓟₀ (⟨FT i, hFT i⟩, 0)
  | .inr j => eigOneZeroSection 𝓟₀ (0, SmoothForm.degreeOneEquiv.symm ⟨FC j, hFC j⟩)

private def prodLocalSι (𝓟₁ : AlmostGeneralizedContactStructure I₁ M₁)
    (𝓟₂ : AlmostGeneralizedContactStructure I₂ M₂)
    {dT₁ dC₁ dT₂ dC₂ : ℕ}
    (FT₁ : Fin dT₁ → Π x : M₁, TangentSpace I₁ x)
    (hFT₁ : ∀ i, ContMDiff I₁ (I₁.prod 𝓘(ℝ, E₁)) ∞ (fun x ↦ TotalSpace.mk' E₁ x (FT₁ i x)))
    (FC₁ : Fin dC₁ → Π x : M₁, CotangentFiber I₁ M₁ x)
    (hFC₁ : ∀ j, ContMDiff I₁ (I₁.prod 𝓘(ℝ, E₁ →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E₁ →L[ℝ] ℝ) x (FC₁ j x)))
    (FT₂ : Fin dT₂ → Π y : M₂, TangentSpace I₂ y)
    (hFT₂ : ∀ i, ContMDiff I₂ (I₂.prod 𝓘(ℝ, E₂)) ∞ (fun y ↦ TotalSpace.mk' E₂ y (FT₂ i y)))
    (FC₂ : Fin dC₂ → Π y : M₂, CotangentFiber I₂ M₂ y)
    (hFC₂ : ∀ j, ContMDiff I₂ (I₂.prod 𝓘(ℝ, E₂ →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E₂ →L[ℝ] ℝ) y (FC₂ j y))) :
    ((Fin dT₁ ⊕ Fin dC₁) ⊕ ((Fin dT₂ ⊕ Fin dC₂) ⊕ Fin 2)) →
      ComplexGeneralizedSection (I₁.prod I₂) (M₁ × M₂) := fun idx ↦
  match idx with
  | .inl i => liftInlComplexSection (prodLocalW 𝓟₁ FT₁ hFT₁ FC₁ hFC₁ i)
  | .inr (.inl j) => liftInrComplexSection (prodLocalW 𝓟₂ FT₂ hFT₂ FC₂ hFC₂ j)
  | .inr (.inr k) => match k with | 0 => 𝓟₁.prodPlusSection 𝓟₂ | 1 => 𝓟₁.prodMinusSection 𝓟₂

private lemma prod_local_basis_pointwise
    (𝓟₁ : AlmostGeneralizedContactStructure I₁ M₁)
    (𝓟₂ : AlmostGeneralizedContactStructure I₂ M₂)
    (s : ComplexGeneralizedSection (I₁.prod I₂) (M₁ × M₂))
    (hs : ∀ q, s.evalAt q ∈ ((𝓟₁.prodGeneralizedComplex 𝓟₂).atPoint q).complexPlusIEigenspace)
    (q : M₁ × M₂) {dT₁ dC₁ dT₂ dC₂ : ℕ}
    (FT₁ : Fin dT₁ → Π x : M₁, TangentSpace I₁ x)
    (hFT₁ : ∀ i, ContMDiff I₁ (I₁.prod 𝓘(ℝ, E₁)) ∞ (fun x ↦ TotalSpace.mk' E₁ x (FT₁ i x)))
    (FC₁ : Fin dC₁ → Π x : M₁, CotangentFiber I₁ M₁ x)
    (hFC₁ : ∀ j, ContMDiff I₁ (I₁.prod 𝓘(ℝ, E₁ →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E₁ →L[ℝ] ℝ) x (FC₁ j x)))
    (FT₂ : Fin dT₂ → Π y : M₂, TangentSpace I₂ y)
    (hFT₂ : ∀ i, ContMDiff I₂ (I₂.prod 𝓘(ℝ, E₂)) ∞ (fun y ↦ TotalSpace.mk' E₂ y (FT₂ i y)))
    (FC₂ : Fin dC₂ → Π y : M₂, CotangentFiber I₂ M₂ y)
    (hFC₂ : ∀ j, ContMDiff I₂ (I₂.prod 𝓘(ℝ, E₂ →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E₂ →L[ℝ] ℝ) y (FC₂ j y)))
    (cT₁ : Fin dT₁ → ℝ) (cC₁ : Fin dC₁ → ℝ) (cT₂ : Fin dT₂ → ℝ) (cC₂ : Fin dC₂ → ℝ)
    (fa₁ fb₁ fa₂ fb₂ : ℝ)
    (u₁V : TangentSpace I₁ q.1) (u₁C : CotangentFiber I₁ M₁ q.1)
    (u₂V : TangentSpace I₂ q.2) (u₂C : CotangentFiber I₂ M₂ q.2)
    (hu₁V : u₁V =
      (equivTangentBundleProd I₁ M₁ I₂ M₂ (TotalSpace.mk' (E₁ × E₂) q (s.1.1 q))).1.snd)
    (hu₁C : u₁C = (SmoothForm.degreeOneEquiv s.1.2 q) ∘L
      mfderiv I₁ (I₁.prod I₂) (fun x : M₁ ↦ (x, q.2)) q.1)
    (hu₂V : u₂V =
      (equivTangentBundleProd I₁ M₁ I₂ M₂ (TotalSpace.mk' (E₁ × E₂) q (s.1.1 q))).2.snd)
    (hu₂C : u₂C = (SmoothForm.degreeOneEquiv s.1.2 q) ∘L
      mfderiv I₂ (I₁.prod I₂) (fun y : M₂ ↦ (q.1, y)) q.2)
    (hfa₁ : fa₁ = generalizedPairing (𝓟₁.atPoint q.1).eMinus (u₁V, u₁C.toLinearMap))
    (hfb₁ : fb₁ = generalizedPairing (𝓟₁.atPoint q.1).ePlus (u₁V, u₁C.toLinearMap))
    (hfa₂ : fa₂ = generalizedPairing (𝓟₂.atPoint q.2).eMinus (u₂V, u₂C.toLinearMap))
    (hfb₂ : fb₂ = generalizedPairing (𝓟₂.atPoint q.2).ePlus (u₂V, u₂C.toLinearMap))
    (hk₁V : u₁V - fa₁ • 𝓟₁.ePlusSection.1 q.1 - fb₁ • 𝓟₁.eMinusSection.1 q.1 =
      ∑ i, cT₁ i • FT₁ i q.1)
    (hk₁C : u₁C - fa₁ • SmoothForm.degreeOneEquiv 𝓟₁.ePlusSection.2 q.1 -
      fb₁ • SmoothForm.degreeOneEquiv 𝓟₁.eMinusSection.2 q.1 = ∑ j, cC₁ j • FC₁ j q.1)
    (hk₂V : u₂V - fa₂ • 𝓟₂.ePlusSection.1 q.2 - fb₂ • 𝓟₂.eMinusSection.1 q.2 =
      ∑ i, cT₂ i • FT₂ i q.2)
    (hk₂C : u₂C - fa₂ • SmoothForm.degreeOneEquiv 𝓟₂.ePlusSection.2 q.2 -
      fb₂ • SmoothForm.degreeOneEquiv 𝓟₂.eMinusSection.2 q.2 = ∑ j, cC₂ j • FC₂ j q.2) :
    let Sι := prodLocalSι 𝓟₁ 𝓟₂ FT₁ hFT₁ FC₁ hFC₁ FT₂ hFT₂ FC₂ hFC₂
    let cr : ((Fin dT₁ ⊕ Fin dC₁) ⊕ ((Fin dT₂ ⊕ Fin dC₂) ⊕ Fin 2)) → ℝ := fun idx ↦
      match idx with
      | .inl (.inl i) => cT₁ i | .inl (.inr j) => cC₁ j
      | .inr (.inl (.inl i)) => cT₂ i | .inr (.inl (.inr j)) => cC₂ j
      | .inr (.inr k) => match k with | 0 => fa₁ | 1 => fb₁
    let dr : ((Fin dT₁ ⊕ Fin dC₁) ⊕ ((Fin dT₂ ⊕ Fin dC₂) ⊕ Fin 2)) → ℝ := fun idx ↦
      match idx with
      | .inl _ => 0 | .inr (.inl _) => 0
      | .inr (.inr k) => match k with | 0 => fa₂ | 1 => fb₂
    s.evalAt q = ∑ idx, ((cr idx : ℂ) + Complex.I * (dr idx : ℂ)) • (Sι idx).evalAt q := by
  intro Sι cr dr
  let k₁_fib := (𝓟₁.atPoint q.1).projKerPair (u₁V, u₁C.toLinearMap)
  let k₂_fib := (𝓟₂.atPoint q.2).projKerPair (u₂V, u₂C.toLinearMap)
  have hk₁_fib_eq : k₁_fib =
      (u₁V - fa₁ • 𝓟₁.ePlusSection.1 q.1 - fb₁ • 𝓟₁.eMinusSection.1 q.1,
        (u₁C - fa₁ • SmoothForm.degreeOneEquiv 𝓟₁.ePlusSection.2 q.1 -
          fb₁ • SmoothForm.degreeOneEquiv 𝓟₁.eMinusSection.2 q.1).toLinearMap) := by
    dsimp only [k₁_fib]
    rw [LinearGeneralizedAlmostContact.projKerPair_apply, ← hfa₁, ← hfb₁,
      𝓟₁.ePlus_eq q.1, 𝓟₁.eMinus_eq q.1]
    refine Prod.ext rfl (LinearMap.ext fun v ↦ ?_)
    simp [SmoothForm.degreeOneEquiv_apply_apply_vec]
  have hk₂_fib_eq : k₂_fib =
      (u₂V - fa₂ • 𝓟₂.ePlusSection.1 q.2 - fb₂ • 𝓟₂.eMinusSection.1 q.2,
        (u₂C - fa₂ • SmoothForm.degreeOneEquiv 𝓟₂.ePlusSection.2 q.2 -
          fb₂ • SmoothForm.degreeOneEquiv 𝓟₂.eMinusSection.2 q.2).toLinearMap) := by
    dsimp only [k₂_fib]
    rw [LinearGeneralizedAlmostContact.projKerPair_apply, ← hfa₂, ← hfb₂,
      𝓟₂.ePlus_eq q.2, 𝓟₂.eMinus_eq q.2]
    refine Prod.ext rfl (LinearMap.ext fun v ↦ ?_)
    simp [SmoothForm.degreeOneEquiv_apply_apply_vec]
  have hk₁_expand :
      (1 : ℂ) ⊗ₜ[ℝ] k₁_fib - Complex.I ⊗ₜ[ℝ] ((𝓟₁.atPoint q.1) k₁_fib) =
        ∑ i, (cT₁ i : ℂ) • (prodLocalW 𝓟₁ FT₁ hFT₁ FC₁ hFC₁ (.inl i)).evalAt q.1 +
          ∑ j, (cC₁ j : ℂ) • (prodLocalW 𝓟₁ FT₁ hFT₁ FC₁ hFC₁ (.inr j)).evalAt q.1 :=
    kerPair_split_expand 𝓟₁ q.1 FT₁ hFT₁ FC₁ hFC₁ cT₁ cC₁ _ _ hk₁V hk₁C k₁_fib
      ((𝓟₁.atPoint q.1).projKerPair_mem_kerPair _) hk₁_fib_eq
  have hk₂_expand :
      (1 : ℂ) ⊗ₜ[ℝ] k₂_fib - Complex.I ⊗ₜ[ℝ] ((𝓟₂.atPoint q.2) k₂_fib) =
        ∑ i, (cT₂ i : ℂ) • (prodLocalW 𝓟₂ FT₂ hFT₂ FC₂ hFC₂ (.inl i)).evalAt q.2 +
          ∑ j, (cC₂ j : ℂ) • (prodLocalW 𝓟₂ FT₂ hFT₂ FC₂ hFC₂ (.inr j)).evalAt q.2 :=
    kerPair_split_expand 𝓟₂ q.2 FT₂ hFT₂ FC₂ hFC₂ cT₂ cC₂ _ _ hk₂V hk₂C k₂_fib
      ((𝓟₂.atPoint q.2).projKerPair_mem_kerPair _) hk₂_fib_eq
  have hs_eq := prod_local_basis_hs_eq 𝓟₁ 𝓟₂ s hs q
  dsimp only at hs_eq
  rw [← hu₁V, ← hu₁C, ← hu₂V, ← hu₂C] at hs_eq
  rw [hs_eq, ← hfa₁, ← hfb₁, ← hfa₂, ← hfb₂]
  change (LinearGeneralizedAlmostContact.prodInl _ _).baseChange ℂ
        ((1 : ℂ) ⊗ₜ[ℝ] k₁_fib - Complex.I ⊗ₜ[ℝ] ((𝓟₁.atPoint q.1) k₁_fib)) +
      (LinearGeneralizedAlmostContact.prodInr _ _).baseChange ℂ
        ((1 : ℂ) ⊗ₜ[ℝ] k₂_fib - Complex.I ⊗ₜ[ℝ] ((𝓟₂.atPoint q.2) k₂_fib)) +
      ((fa₁ : ℂ) + Complex.I * (fa₂ : ℂ)) • _ + ((fb₁ : ℂ) + Complex.I * (fb₂ : ℂ)) • _ = _
  rw [hk₁_expand, hk₂_expand, map_add, map_sum, map_sum, map_add, map_sum, map_sum]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Sι, prodLocalSι, cr, dr, Complex.ofReal_zero,
    mul_zero, add_zero, evalAt_liftInlComplexSection, evalAt_liftInrComplexSection,
    evalAt_prodPlusSection, evalAt_prodMinusSection, map_smul]
  abel

private lemma prod_local_coords [T2Space M₁] [T2Space M₂]
    (𝓟₁ : AlmostGeneralizedContactStructure I₁ M₁)
    (𝓟₂ : AlmostGeneralizedContactStructure I₂ M₂)
    (p : M₁ × M₂)
    (tT₁ : Trivialization E₁ (π E₁ (TangentSpace I₁))) [MemTrivializationAtlas tT₁]
    (tC₁ : Trivialization (E₁ →L[ℝ] ℝ) (π (E₁ →L[ℝ] ℝ) (CotangentFiber I₁ M₁)))
    [MemTrivializationAtlas tC₁]
    (tT₂ : Trivialization E₂ (π E₂ (TangentSpace I₂))) [MemTrivializationAtlas tT₂]
    (tC₂ : Trivialization (E₂ →L[ℝ] ℝ) (π (E₂ →L[ℝ] ℝ) (CotangentFiber I₂ M₂)))
    [MemTrivializationAtlas tC₂]
    (htT₁ : p.1 ∈ tT₁.baseSet) (htC₁ : p.1 ∈ tC₁.baseSet)
    (htT₂ : p.2 ∈ tT₂.baseSet) (htC₂ : p.2 ∈ tC₂.baseSet)
    (bT₁ : Module.Basis (Fin (Module.finrank ℝ E₁)) ℝ E₁)
    (bC₁ : Module.Basis (Fin (Module.finrank ℝ (E₁ →L[ℝ] ℝ))) ℝ (E₁ →L[ℝ] ℝ))
    (bT₂ : Module.Basis (Fin (Module.finrank ℝ E₂)) ℝ E₂)
    (bC₂ : Module.Basis (Fin (Module.finrank ℝ (E₂ →L[ℝ] ℝ))) ℝ (E₂ →L[ℝ] ℝ))
    (FT₁ : Fin (Module.finrank ℝ E₁) → Π x : M₁, TangentSpace I₁ x)
    (hFT₁_eq : ∀ᶠ x in 𝓝 p.1, ∀ i, FT₁ i x = tT₁.localFrame bT₁ i x)
    (FC₁ : Fin (Module.finrank ℝ (E₁ →L[ℝ] ℝ)) → Π x : M₁, CotangentFiber I₁ M₁ x)
    (hFC₁_eq : ∀ᶠ x in 𝓝 p.1, ∀ i, FC₁ i x = tC₁.localFrame bC₁ i x)
    (FT₂ : Fin (Module.finrank ℝ E₂) → Π y : M₂, TangentSpace I₂ y)
    (hFT₂_eq : ∀ᶠ y in 𝓝 p.2, ∀ i, FT₂ i y = tT₂.localFrame bT₂ i y)
    (FC₂ : Fin (Module.finrank ℝ (E₂ →L[ℝ] ℝ)) → Π y : M₂, CotangentFiber I₂ M₂ y)
    (hFC₂_eq : ∀ᶠ y in 𝓝 p.2, ∀ i, FC₂ i y = tC₂.localFrame bC₂ i y)
    (s : ComplexGeneralizedSection (I₁.prod I₂) (M₁ × M₂)) :
    ∃ (cT₁ : Fin (Module.finrank ℝ E₁) → C^∞⟮I₁.prod I₂, M₁ × M₂; ℝ⟯)
      (cC₁ : Fin (Module.finrank ℝ (E₁ →L[ℝ] ℝ)) → C^∞⟮I₁.prod I₂, M₁ × M₂; ℝ⟯)
      (cT₂ : Fin (Module.finrank ℝ E₂) → C^∞⟮I₁.prod I₂, M₁ × M₂; ℝ⟯)
      (cC₂ : Fin (Module.finrank ℝ (E₂ →L[ℝ] ℝ)) → C^∞⟮I₁.prod I₂, M₁ × M₂; ℝ⟯)
      (fa₁ fb₁ fa₂ fb₂ : C^∞⟮I₁.prod I₂, M₁ × M₂; ℝ⟯),
      ∀ᶠ (q : M₁ × M₂) in 𝓝 p,
        let u₁V : TangentSpace I₁ q.1 :=
          (equivTangentBundleProd I₁ M₁ I₂ M₂ (TotalSpace.mk' (E₁ × E₂) q (s.1.1 q))).1.snd
        let u₁C : CotangentFiber I₁ M₁ q.1 := (SmoothForm.degreeOneEquiv s.1.2 q) ∘L
          mfderiv I₁ (I₁.prod I₂) (fun x : M₁ ↦ (x, q.2)) q.1
        let u₂V : TangentSpace I₂ q.2 :=
          (equivTangentBundleProd I₁ M₁ I₂ M₂ (TotalSpace.mk' (E₁ × E₂) q (s.1.1 q))).2.snd
        let u₂C : CotangentFiber I₂ M₂ q.2 := (SmoothForm.degreeOneEquiv s.1.2 q) ∘L
          mfderiv I₂ (I₁.prod I₂) (fun y : M₂ ↦ (q.1, y)) q.2
        fa₁ q = generalizedPairing (𝓟₁.atPoint q.1).eMinus (u₁V, u₁C.toLinearMap) ∧
        fb₁ q = generalizedPairing (𝓟₁.atPoint q.1).ePlus (u₁V, u₁C.toLinearMap) ∧
        fa₂ q = generalizedPairing (𝓟₂.atPoint q.2).eMinus (u₂V, u₂C.toLinearMap) ∧
        fb₂ q = generalizedPairing (𝓟₂.atPoint q.2).ePlus (u₂V, u₂C.toLinearMap) ∧
        u₁V - fa₁ q • 𝓟₁.ePlusSection.1 q.1 - fb₁ q • 𝓟₁.eMinusSection.1 q.1 =
          ∑ i, cT₁ i q • FT₁ i q.1 ∧
        u₁C - fa₁ q • SmoothForm.degreeOneEquiv 𝓟₁.ePlusSection.2 q.1 -
          fb₁ q • SmoothForm.degreeOneEquiv 𝓟₁.eMinusSection.2 q.1 =
          ∑ j, cC₁ j q • FC₁ j q.1 ∧
        u₂V - fa₂ q • 𝓟₂.ePlusSection.1 q.2 - fb₂ q • 𝓟₂.eMinusSection.1 q.2 =
          ∑ i, cT₂ i q • FT₂ i q.2 ∧
        u₂C - fa₂ q • SmoothForm.degreeOneEquiv 𝓟₂.ePlusSection.2 q.2 -
          fb₂ q • SmoothForm.degreeOneEquiv 𝓟₂.eMinusSection.2 q.2 =
          ∑ j, cC₂ j q • FC₂ j q.2 := by
  obtain ⟨U₁, hU₁_sub, hU₁_open, hp₁⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (tT₁.open_baseSet.mem_nhds htT₁) (tC₁.open_baseSet.mem_nhds htC₁))
  obtain ⟨U₂, hU₂_sub, hU₂_open, hp₂⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (tT₂.open_baseSet.mem_nhds htT₂) (tC₂.open_baseSet.mem_nhds htC₂))
  obtain ⟨ρ₁, hρ₁_supp, _⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I₁) (hU₁_open.mem_nhds hp₁)).mem_iff.mp
      (hU₁_open.mem_nhds hp₁)
  obtain ⟨ρ₂, hρ₂_supp, _⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I₂) (hU₂_open.mem_nhds hp₂)).mem_iff.mp
      (hU₂_open.mem_nhds hp₂)
  let I₁₂ := I₁.prod I₂
  let cotSplit := CotangentBundle.prodDiffeomorph I₁ I₂ M₁ M₂
  have ht := (contMDiff_equivTangentBundleProd (I := I₁) (M := M₁) (I' := I₂) (M' := M₂)).comp
    (s.1.1.contMDiff : ContMDiff I₁₂ (I₁₂.prod 𝓘(ℝ, E₁ × E₂)) ∞
      (fun q : M₁ × M₂ ↦ TotalSpace.mk' (E₁ × E₂) (E := TangentSpace I₁₂) q (s.1.1 q)))
  have hc := cotSplit.contMDiff.comp ((SmoothForm.degreeOneEquiv s.1.2).contMDiff :
    ContMDiff I₁₂ (I₁₂.prod 𝓘(ℝ, (E₁ × E₂) →L[ℝ] ℝ)) ∞
      (fun q : M₁ × M₂ ↦ TotalSpace.mk' ((E₁ × E₂) →L[ℝ] ℝ)
        (E := CotangentFiber I₁₂ (M₁ × M₂)) q (SmoothForm.degreeOneEquiv s.1.2 q)))
  let u₁V : ∀ q : M₁ × M₂, TangentSpace I₁ q.1 := fun q ↦
    (equivTangentBundleProd I₁ M₁ I₂ M₂ (TotalSpace.mk' (E₁ × E₂) q (s.1.1 q))).1.snd
  let u₂V : ∀ q : M₁ × M₂, TangentSpace I₂ q.2 := fun q ↦
    (equivTangentBundleProd I₁ M₁ I₂ M₂ (TotalSpace.mk' (E₁ × E₂) q (s.1.1 q))).2.snd
  let u₁C : ∀ q : M₁ × M₂, CotangentFiber I₁ M₁ q.1 := fun q ↦
    (SmoothForm.degreeOneEquiv s.1.2 q) ∘L mfderiv I₁ I₁₂ (fun x : M₁ ↦ (x, q.2)) q.1
  let u₂C : ∀ q : M₁ × M₂, CotangentFiber I₂ M₂ q.2 := fun q ↦
    (SmoothForm.degreeOneEquiv s.1.2 q) ∘L mfderiv I₂ I₁₂ (fun y : M₂ ↦ (q.1, y)) q.2
  have hu₁V : ContMDiff I₁₂ (I₁.prod 𝓘(ℝ, E₁)) ∞
      (fun q ↦ TotalSpace.mk' E₁ (E := TangentSpace I₁) q.1 (u₁V q)) := ht.fst
  have hu₂V : ContMDiff I₁₂ (I₂.prod 𝓘(ℝ, E₂)) ∞
      (fun q ↦ TotalSpace.mk' E₂ (E := TangentSpace I₂) q.2 (u₂V q)) := ht.snd
  have hu₁C : ContMDiff I₁₂ (I₁.prod 𝓘(ℝ, E₁ →L[ℝ] ℝ)) ∞
      (fun q ↦ TotalSpace.mk' (E₁ →L[ℝ] ℝ) (E := CotangentFiber I₁ M₁) q.1 (u₁C q)) :=
    hc.fst.congr fun q ↦ (CotangentBundle.prodDiffeomorph_fst
      (TotalSpace.mk' ((E₁ × E₂) →L[ℝ] ℝ) q (SmoothForm.degreeOneEquiv s.1.2 q))).symm
  have hu₂C : ContMDiff I₁₂ (I₂.prod 𝓘(ℝ, E₂ →L[ℝ] ℝ)) ∞
      (fun q ↦ TotalSpace.mk' (E₂ →L[ℝ] ℝ) (E := CotangentFiber I₂ M₂) q.2 (u₂C q)) :=
    hc.snd.congr fun q ↦ (CotangentBundle.prodDiffeomorph_snd
      (TotalSpace.mk' ((E₁ × E₂) →L[ℝ] ℝ) q (SmoothForm.degreeOneEquiv s.1.2 q))).symm
  let u₁ : ∀ q : M₁ × M₂, GeneralizedTangentFiber I₁ M₁ q.1 := fun q ↦ (u₁V q, u₁C q)
  let u₂ : ∀ q : M₁ × M₂, GeneralizedTangentFiber I₂ M₂ q.2 := fun q ↦ (u₂V q, u₂C q)
  have hu₁ : ContMDiff I₁₂ (I₁.prod 𝓘(ℝ, E₁ × (E₁ →L[ℝ] ℝ))) ∞
      (fun q ↦ TotalSpace.mk' (E₁ × (E₁ →L[ℝ] ℝ)) (E := GeneralizedTangentFiber I₁ M₁) q.1
        (u₁ q)) :=
    fun q ↦ (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I₁)
      (E₂ := CotangentFiber I₁ M₁)).mpr ⟨hu₁V q, hu₁C q⟩
  have hu₂ : ContMDiff I₁₂ (I₂.prod 𝓘(ℝ, E₂ × (E₂ →L[ℝ] ℝ))) ∞
      (fun q ↦ TotalSpace.mk' (E₂ × (E₂ →L[ℝ] ℝ)) (E := GeneralizedTangentFiber I₂ M₂) q.2
        (u₂ q)) :=
    fun q ↦ (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I₂)
      (E₂ := CotangentFiber I₂ M₂)).mpr ⟨hu₂V q, hu₂C q⟩
  let fa₁ := smoothPairingAlong Prod.fst contMDiff_fst 𝓟₁.eMinusSection
    (fun x ↦ (𝓟₁.atPoint x).eMinus) 𝓟₁.eMinus_eq hu₁
  let fb₁ := smoothPairingAlong Prod.fst contMDiff_fst 𝓟₁.ePlusSection
    (fun x ↦ (𝓟₁.atPoint x).ePlus) 𝓟₁.ePlus_eq hu₁
  let fa₂ := smoothPairingAlong Prod.snd contMDiff_snd 𝓟₂.eMinusSection
    (fun y ↦ (𝓟₂.atPoint y).eMinus) 𝓟₂.eMinus_eq hu₂
  let fb₂ := smoothPairingAlong Prod.snd contMDiff_snd 𝓟₂.ePlusSection
    (fun y ↦ (𝓟₂.atPoint y).ePlus) 𝓟₂.ePlus_eq hu₂
  let k₁V : ∀ (q : M₁ × M₂), TangentSpace I₁ q.1 :=
    fun q ↦ u₁V q - fa₁ q • 𝓟₁.ePlusSection.1 q.1 - fb₁ q • 𝓟₁.eMinusSection.1 q.1
  let k₁C : ∀ (q : M₁ × M₂), CotangentFiber I₁ M₁ q.1 := fun q ↦ u₁C q -
    fa₁ q • SmoothForm.degreeOneEquiv 𝓟₁.ePlusSection.2 q.1 -
    fb₁ q • SmoothForm.degreeOneEquiv 𝓟₁.eMinusSection.2 q.1
  let k₂V : ∀ (q : M₁ × M₂), TangentSpace I₂ q.2 :=
    fun q ↦ u₂V q - fa₂ q • 𝓟₂.ePlusSection.1 q.2 - fb₂ q • 𝓟₂.eMinusSection.1 q.2
  let k₂C : ∀ (q : M₁ × M₂), CotangentFiber I₂ M₂ q.2 := fun q ↦ u₂C q -
    fa₂ q • SmoothForm.degreeOneEquiv 𝓟₂.ePlusSection.2 q.2 -
    fb₂ q • SmoothForm.degreeOneEquiv 𝓟₂.eMinusSection.2 q.2
  have hk₁V := contMDiff_sub_two_smul contMDiff_fst hu₁V fa₁ fb₁
    𝓟₁.ePlusSection.1.contMDiff 𝓟₁.eMinusSection.1.contMDiff
  have hk₁C := contMDiff_sub_two_smul contMDiff_fst hu₁C fa₁ fb₁
    (SmoothForm.degreeOneEquiv 𝓟₁.ePlusSection.2).contMDiff
    (SmoothForm.degreeOneEquiv 𝓟₁.eMinusSection.2).contMDiff
  have hk₂V := contMDiff_sub_two_smul contMDiff_snd hu₂V fa₂ fb₂
    𝓟₂.ePlusSection.1.contMDiff 𝓟₂.eMinusSection.1.contMDiff
  have hk₂C := contMDiff_sub_two_smul contMDiff_snd hu₂C fa₂ fb₂
    (SmoothForm.degreeOneEquiv 𝓟₂.ePlusSection.2).contMDiff
    (SmoothForm.degreeOneEquiv 𝓟₂.eMinusSection.2).contMDiff
  let cT₁ := fun i ↦ (⟨_, contMDiff_prod_frame_coeff₁ hU₁_open hU₂_open ρ₁ ρ₂ hρ₁_supp hρ₂_supp tT₁
    (hU₁_sub.trans Set.inter_subset_left) bT₁ k₁V hk₁V i⟩ : C^∞⟮I₁₂, M₁ × M₂; ℝ⟯)
  let cC₁ := fun i ↦ (⟨_, contMDiff_prod_frame_coeff₁ hU₁_open hU₂_open ρ₁ ρ₂ hρ₁_supp hρ₂_supp tC₁
    (hU₁_sub.trans Set.inter_subset_right) bC₁ k₁C hk₁C i⟩ : C^∞⟮I₁₂, M₁ × M₂; ℝ⟯)
  let cT₂ := fun i ↦ (⟨_, contMDiff_prod_frame_coeff₂ hU₁_open hU₂_open ρ₁ ρ₂ hρ₁_supp hρ₂_supp tT₂
    (hU₂_sub.trans Set.inter_subset_left) bT₂ k₂V hk₂V i⟩ : C^∞⟮I₁₂, M₁ × M₂; ℝ⟯)
  let cC₂ := fun i ↦ (⟨_, contMDiff_prod_frame_coeff₂ hU₁_open hU₂_open ρ₁ ρ₂ hρ₁_supp hρ₂_supp tC₂
    (hU₂_sub.trans Set.inter_subset_right) bC₂ k₂C hk₂C i⟩ : C^∞⟮I₁₂, M₁ × M₂; ℝ⟯)
  refine ⟨cT₁, cC₁, cT₂, cC₂, fa₁, fb₁, fa₂, fb₂, ?_⟩
  have h1 : ∀ᶠ y in 𝓝 p.1, ρ₁ y = 1 ∧ y ∈ tT₁.baseSet ∧ y ∈ tC₁.baseSet ∧
      (∀ i, FT₁ i y = tT₁.localFrame bT₁ i y) ∧ (∀ j, FC₁ j y = tC₁.localFrame bC₁ j y) := by
    simp only [Filter.eventually_and]
    exact ⟨ρ₁.eventuallyEq_one, tT₁.open_baseSet.mem_nhds htT₁, tC₁.open_baseSet.mem_nhds htC₁,
      hFT₁_eq, hFC₁_eq⟩
  have h2 : ∀ᶠ y in 𝓝 p.2, ρ₂ y = 1 ∧ y ∈ tT₂.baseSet ∧ y ∈ tC₂.baseSet ∧
      (∀ i, FT₂ i y = tT₂.localFrame bT₂ i y) ∧ (∀ j, FC₂ j y = tC₂.localFrame bC₂ j y) := by
    simp only [Filter.eventually_and]
    exact ⟨ρ₂.eventuallyEq_one, tT₂.open_baseSet.mem_nhds htT₂, tC₂.open_baseSet.mem_nhds htC₂,
      hFT₂_eq, hFC₂_eq⟩
  filter_upwards [continuousAt_fst.eventually h1, continuousAt_snd.eventually h2] with q hq₁ hq₂
  have hχ : ρ₁ q.1 * ρ₂ q.2 = 1 := by rw [hq₁.1, hq₂.1, mul_one]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · change k₁V q = _; rw [Module.Basis.eq_sum_repr_continuousLinearMapAt_smul_localFrame
      (b := bT₁) (e := tT₁) (x := q.1) hq₁.2.1 (k₁V q)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [cT₁, hχ, hq₁.2.2.2.1 i]
  · change k₁C q = _; rw [Module.Basis.eq_sum_repr_continuousLinearMapAt_smul_localFrame
      (b := bC₁) (e := tC₁) (x := q.1) hq₁.2.2.1 (k₁C q)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [cC₁, hχ, hq₁.2.2.2.2 j]
  · change k₂V q = _; rw [Module.Basis.eq_sum_repr_continuousLinearMapAt_smul_localFrame
      (b := bT₂) (e := tT₂) (x := q.2) hq₂.2.1 (k₂V q)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [cT₂, hχ, hq₂.2.2.2.1 i]
  · change k₂C q = _; rw [Module.Basis.eq_sum_repr_continuousLinearMapAt_smul_localFrame
      (b := bC₂) (e := tC₂) (x := q.2) hq₂.2.2.1 (k₂C q)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [cC₂, hχ, hq₂.2.2.2.2 j]

private lemma prodLocalSι_closed (𝓟₁ : AlmostGeneralizedContactStructure I₁ M₁) (h𝓟₁ : 𝓟₁.IsNormal)
    (𝓟₂ : AlmostGeneralizedContactStructure I₂ M₂) (h𝓟₂ : 𝓟₂.IsNormal) {dT₁ dC₁ dT₂ dC₂ : ℕ}
    (FT₁ : Fin dT₁ → Π x : M₁, TangentSpace I₁ x)
    (hFT₁ : ∀ i, ContMDiff I₁ (I₁.prod 𝓘(ℝ, E₁)) ∞ (fun x ↦ TotalSpace.mk' E₁ x (FT₁ i x)))
    (FC₁ : Fin dC₁ → Π x : M₁, CotangentFiber I₁ M₁ x)
    (hFC₁ : ∀ j, ContMDiff I₁ (I₁.prod 𝓘(ℝ, E₁ →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E₁ →L[ℝ] ℝ) x (FC₁ j x)))
    (FT₂ : Fin dT₂ → Π y : M₂, TangentSpace I₂ y)
    (hFT₂ : ∀ i, ContMDiff I₂ (I₂.prod 𝓘(ℝ, E₂)) ∞ (fun y ↦ TotalSpace.mk' E₂ y (FT₂ i y)))
    (FC₂ : Fin dC₂ → Π y : M₂, CotangentFiber I₂ M₂ y)
    (hFC₂ : ∀ j, ContMDiff I₂ (I₂.prod 𝓘(ℝ, E₂ →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E₂ →L[ℝ] ℝ) y (FC₂ j y))) :
    let Sι := prodLocalSι 𝓟₁ 𝓟₂ FT₁ hFT₁ FC₁ hFC₁ FT₂ hFT₂ FC₂ hFC₂
    (∀ idx q, (Sι idx).evalAt q ∈
      ((𝓟₁.prodGeneralizedComplex 𝓟₂).atPoint q).complexPlusIEigenspace) ∧
    (∀ idx₁ idx₂ q, (complexCourantBracket (Sι idx₁) (Sι idx₂)).evalAt q ∈
      ((𝓟₁.prodGeneralizedComplex 𝓟₂).atPoint q).complexPlusIEigenspace) := by
  intro Sι
  have hW₁ (i) (x : M₁) :
      (prodLocalW 𝓟₁ FT₁ hFT₁ FC₁ hFC₁ i).evalAt x ∈ (𝓟₁.atPoint x).eigOneZero := by
    rcases i with i | i <;> exact eigOneZeroSection_mem 𝓟₁ _ x
  have hW₂ (j) (y : M₂) :
      (prodLocalW 𝓟₂ FT₂ hFT₂ FC₂ hFC₂ j).evalAt y ∈ (𝓟₂.atPoint y).eigOneZero := by
    rcases j with j | j <;> exact eigOneZeroSection_mem 𝓟₂ _ y
  have br₁ (k : Fin 2) (i) (q) : (complexCourantBracket (Sι (.inr (.inr k))) (Sι (.inl i))).evalAt q
      ∈ ((𝓟₁.prodGeneralizedComplex 𝓟₂).atPoint q).complexPlusIEigenspace := by
    fin_cases k
    · exact mem_prod_bracket_prodPlus_inl 𝓟₁ h𝓟₁ 𝓟₂ (hW₁ i) q
    · exact mem_prod_bracket_prodMinus_inl 𝓟₁ h𝓟₁ 𝓟₂ (hW₁ i) q
  have br₂ (k : Fin 2) (j) (q) :
      (complexCourantBracket (Sι (.inr (.inr k))) (Sι (.inr (.inl j)))).evalAt q ∈
        ((𝓟₁.prodGeneralizedComplex 𝓟₂).atPoint q).complexPlusIEigenspace := by
    fin_cases k
    · exact mem_prod_bracket_prodPlus_inr 𝓟₁ 𝓟₂ h𝓟₂ (hW₂ j) q
    · exact mem_prod_bracket_prodMinus_inr 𝓟₁ 𝓟₂ h𝓟₂ (hW₂ j) q
  refine ⟨fun idx q ↦ ?_, fun idx₁ idx₂ q ↦ ?_⟩
  · rw [AlmostGeneralizedContactStructure.atPoint_prodGeneralizedComplex]
    rcases idx with i | (j | k)
    · dsimp only [Sι, prodLocalSι]; rw [evalAt_liftInlComplexSection]
      exact prodInl_eigOneZero_mem _ _ (hW₁ i q.1)
    · dsimp only [Sι, prodLocalSι]; rw [evalAt_liftInrComplexSection]
      exact prodInr_eigOneZero_mem _ _ (hW₂ j q.2)
    · fin_cases k
      · dsimp only [Sι, prodLocalSι]; rw [evalAt_prodPlusSection]; exact prodPlusVec_mem _ _
      · dsimp only [Sι, prodLocalSι]; rw [evalAt_prodMinusSection]; exact prodMinusVec_mem _ _
  · rcases idx₁ with i₁ | (j₁ | k₁) <;> rcases idx₂ with i₂ | (j₂ | k₂)
    · exact mem_prod_bracket_inl_inl 𝓟₁ h𝓟₁ 𝓟₂ (hW₁ i₁) (hW₁ i₂) q
    · dsimp only [Sι, prodLocalSι]; rw [complexCourantBracket_liftInl_liftInr]
      exact mem_prod_eig_zero 𝓟₁ 𝓟₂ q
    · rw [complexCourantBracket_swap]; exact mem_prod_eig_neg 𝓟₁ 𝓟₂ (br₁ k₂ i₁ q)
    · dsimp only [Sι, prodLocalSι]; rw [complexCourantBracket_liftInr_liftInl]
      exact mem_prod_eig_zero 𝓟₁ 𝓟₂ q
    · exact mem_prod_bracket_inr_inr 𝓟₁ 𝓟₂ h𝓟₂ (hW₂ j₁) (hW₂ j₂) q
    · rw [complexCourantBracket_swap]; exact mem_prod_eig_neg 𝓟₁ 𝓟₂ (br₂ k₂ j₁ q)
    · exact br₁ k₁ i₂ q
    · exact br₂ k₁ j₂ q
    · fin_cases k₁ <;> fin_cases k₂
      · dsimp only [Sι, prodLocalSι]; rw [complexCourantBracket_self_eq_zero]
        exact mem_prod_eig_zero 𝓟₁ 𝓟₂ q
      · dsimp only [Sι, prodLocalSι]; rw [complexCourantBracket_prodPlus_prodMinus 𝓟₁ h𝓟₁ 𝓟₂ h𝓟₂]
        exact mem_prod_eig_zero 𝓟₁ 𝓟₂ q
      · dsimp only [Sι, prodLocalSι]
        rw [complexCourantBracket_swap, complexCourantBracket_prodPlus_prodMinus 𝓟₁ h𝓟₁ 𝓟₂ h𝓟₂,
          neg_zero]; exact mem_prod_eig_zero 𝓟₁ 𝓟₂ q
      · dsimp only [Sι, prodLocalSι]; rw [complexCourantBracket_self_eq_zero]
        exact mem_prod_eig_zero 𝓟₁ 𝓟₂ q

private lemma prod_local_basis [T2Space M₁] [T2Space M₂]
    (𝓟₁ : AlmostGeneralizedContactStructure I₁ M₁) (h𝓟₁ : 𝓟₁.IsNormal)
    (𝓟₂ : AlmostGeneralizedContactStructure I₂ M₂) (h𝓟₂ : 𝓟₂.IsNormal) (p : M₁ × M₂) :
    ∃ (N : ℕ) (Sbasis : Fin N → ComplexGeneralizedSection (I₁.prod I₂) (M₁ × M₂)),
      (∀ i q, (Sbasis i).evalAt q ∈
        ((𝓟₁.prodGeneralizedComplex 𝓟₂).atPoint q).complexPlusIEigenspace) ∧
      (∀ i j q, (complexCourantBracket (Sbasis i) (Sbasis j)).evalAt q ∈
        ((𝓟₁.prodGeneralizedComplex 𝓟₂).atPoint q).complexPlusIEigenspace) ∧
      (∀ s : ComplexGeneralizedSection (I₁.prod I₂) (M₁ × M₂),
        (∀ q, s.evalAt q ∈ ((𝓟₁.prodGeneralizedComplex 𝓟₂).atPoint q).complexPlusIEigenspace) →
        ∃ c d : Fin N → C^∞⟮I₁.prod I₂, M₁ × M₂; ℝ⟯, ∀ᶠ q in 𝓝 p, s.evalAt q =
          (∑ i, complexSmulSection (c i) (d i) (Sbasis i)).evalAt q) := by
  classical
  let tT₁ := trivializationAt E₁ (TangentSpace I₁) p.1
  let tC₁ := trivializationAt (E₁ →L[ℝ] ℝ) (CotangentFiber I₁ M₁) p.1
  let tT₂ := trivializationAt E₂ (TangentSpace I₂) p.2
  let tC₂ := trivializationAt (E₂ →L[ℝ] ℝ) (CotangentFiber I₂ M₂) p.2
  let bT₁ := Module.finBasis ℝ E₁; let bC₁ := Module.finBasis ℝ (E₁ →L[ℝ] ℝ)
  let bT₂ := Module.finBasis ℝ E₂; let bC₂ := Module.finBasis ℝ (E₂ →L[ℝ] ℝ)
  have htT₁ := mem_baseSet_trivializationAt E₁ (TangentSpace I₁) p.1
  have htC₁ := mem_baseSet_trivializationAt (E₁ →L[ℝ] ℝ) (CotangentFiber I₁ M₁) p.1
  have htT₂ := mem_baseSet_trivializationAt E₂ (TangentSpace I₂) p.2
  have htC₂ := mem_baseSet_trivializationAt (E₂ →L[ℝ] ℝ) (CotangentFiber I₂ M₂) p.2
  obtain ⟨FT₁, hFT₁_sm, hFT₁_eq⟩ :=
    tT₁.exists_contMDiff_eventuallyEq_localFrame (I := I₁) bT₁ le_rfl htT₁
  obtain ⟨FC₁, hFC₁_sm, hFC₁_eq⟩ :=
    tC₁.exists_contMDiff_eventuallyEq_localFrame (I := I₁) bC₁ le_rfl htC₁
  obtain ⟨FT₂, hFT₂_sm, hFT₂_eq⟩ :=
    tT₂.exists_contMDiff_eventuallyEq_localFrame (I := I₂) bT₂ le_rfl htT₂
  obtain ⟨FC₂, hFC₂_sm, hFC₂_eq⟩ :=
    tC₂.exists_contMDiff_eventuallyEq_localFrame (I := I₂) bC₂ le_rfl htC₂
  let Idx := (Fin (Module.finrank ℝ E₁) ⊕ Fin (Module.finrank ℝ (E₁ →L[ℝ] ℝ))) ⊕
    ((Fin (Module.finrank ℝ E₂) ⊕ Fin (Module.finrank ℝ (E₂ →L[ℝ] ℝ))) ⊕ Fin 2)
  let Sι : Idx → _ := prodLocalSι 𝓟₁ 𝓟₂ FT₁ hFT₁_sm FC₁ hFC₁_sm FT₂ hFT₂_sm FC₂ hFC₂_sm
  obtain ⟨hmem_Sι, hbr_Sι⟩ := prodLocalSι_closed 𝓟₁ h𝓟₁ 𝓟₂ h𝓟₂ FT₁ hFT₁_sm FC₁ hFC₁_sm
    FT₂ hFT₂_sm FC₂ hFC₂_sm
  let eEquiv := (Fintype.equivFin Idx).symm; let N := Fintype.card Idx
  refine ⟨N, fun k ↦ Sι (eEquiv k), fun k q ↦ hmem_Sι (eEquiv k) q,
    fun i j q ↦ hbr_Sι _ _ q, fun s hs ↦ ?_⟩
  obtain ⟨cT₁, cC₁, cT₂, cC₂, fa₁, fb₁, fa₂, fb₂, hq⟩ := prod_local_coords 𝓟₁ 𝓟₂ p tT₁ tC₁ tT₂ tC₂
    htT₁ htC₁ htT₂ htC₂ bT₁ bC₁ bT₂ bC₂ FT₁ hFT₁_eq FC₁ hFC₁_eq FT₂ hFT₂_eq FC₂ hFC₂_eq s
  let cι : Idx → C^∞⟮I₁.prod I₂, M₁ × M₂; ℝ⟯ := fun idx ↦ match idx with
    | .inl (.inl i) => cT₁ i | .inl (.inr j) => cC₁ j
    | .inr (.inl (.inl i)) => cT₂ i | .inr (.inl (.inr j)) => cC₂ j
    | .inr (.inr k) => match k with | 0 => fa₁ | 1 => fb₁
  let dι : Idx → C^∞⟮I₁.prod I₂, M₁ × M₂; ℝ⟯ := fun idx ↦ match idx with
    | .inl _ => 0 | .inr (.inl _) => 0 | .inr (.inr k) => match k with | 0 => fa₂ | 1 => fb₂
  refine ⟨fun k ↦ cι (eEquiv k), fun k ↦ dι (eEquiv k), ?_⟩
  filter_upwards [hq] with q ⟨hfa₁, hfb₁, hfa₂, hfb₂, hk₁V, hk₁C, hk₂V, hk₂C⟩
  rw [evalAt_sum_complexSmulSection cι dι Sι q]
  refine (prod_local_basis_pointwise 𝓟₁ 𝓟₂ s hs q FT₁ hFT₁_sm FC₁ hFC₁_sm FT₂ hFT₂_sm FC₂ hFC₂_sm
    (fun i ↦ cT₁ i q) (fun j ↦ cC₁ j q) (fun i ↦ cT₂ i q) (fun j ↦ cC₂ j q)
    (fa₁ q) (fb₁ q) (fa₂ q) (fb₂ q) _ _ _ _ rfl rfl rfl rfl
    hfa₁ hfb₁ hfa₂ hfb₂ hk₁V hk₁C hk₂V hk₂C).trans (Finset.sum_congr rfl fun idx _ ↦ ?_)
  congr 1; congr 1
  · congr 1; rcases idx with (i | j) | ((i | j) | k) <;> first | rfl | (fin_cases k <;> rfl)
  · congr 1; congr 1; rcases idx with i | (j | k) <;> first | rfl | (fin_cases k <;> rfl)

/-- **Gomez--Talvacchia Product Integrability Theorem**: if `𝓟₁` and `𝓟₂` are normal generalized
contact structures on Hausdorff manifolds `M₁` and `M₂`, then their product generalized almost
complex structure `𝓟₁.prodGeneralizedComplex 𝓟₂` is integrable. -/
theorem isIntegrable_prodGeneralizedComplex [T2Space M₁] [T2Space M₂]
    {𝓟₁ : AlmostGeneralizedContactStructure I₁ M₁}
    {𝓟₂ : AlmostGeneralizedContactStructure I₂ M₂}
    (h𝓟₁ : 𝓟₁.IsNormal) (h𝓟₂ : 𝓟₂.IsNormal) :
    IsIntegrableGeneralizedComplex (𝓟₁.prodGeneralizedComplex 𝓟₂) := by
  rw [isIntegrableGeneralizedComplex_iff]
  intro s₁ s₂ hs₁ hs₂ p
  obtain ⟨N, Sbasis, hmem, hbr, hdecomp⟩ := prod_local_basis 𝓟₁ h𝓟₁ 𝓟₂ h𝓟₂ p
  obtain ⟨c₁, d₁, hc₁⟩ := hdecomp s₁ hs₁; obtain ⟨c₂, d₂, hc₂⟩ := hdecomp s₂ hs₂
  rw [complexCourantBracket_evalAt_congr_of_eventuallyEq hc₁ hc₂]
  have hsumL (T : Finset (Fin N)) (g : Fin N → ComplexGeneralizedSection (I₁.prod I₂) (M₁ × M₂))
      (b) : (complexCourantBracket (∑ i ∈ T, g i) b).evalAt p =
        ∑ i ∈ T, (complexCourantBracket (g i) b).evalAt p := by
    induction T using Finset.induction_on with
    | empty =>
      simpa [show complexCourantBracket (0 : ComplexGeneralizedSection (I₁.prod I₂) (M₁ × M₂))
        b = 0 from Prod.ext (by simp [complexCourantBracket_fst])
        (by simp [complexCourantBracket_snd])] using evalAt_complex_zero p
    | @insert a T ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, show complexCourantBracket (g a +
        ∑ i ∈ T, g i) b = complexCourantBracket (g a) b +
        complexCourantBracket (∑ i ∈ T, g i) b from
        Prod.ext (by simp [complexCourantBracket_fst, map_add]; abel)
          (by simp [complexCourantBracket_snd, map_add]; abel), evalAt_complex_add, ih]
  have hsumR (a) (T : Finset (Fin N))
      (g : Fin N → ComplexGeneralizedSection (I₁.prod I₂) (M₁ × M₂)) :
      (complexCourantBracket a (∑ j ∈ T, g j)).evalAt p =
        ∑ j ∈ T, (complexCourantBracket a (g j)).evalAt p := by
    induction T using Finset.induction_on with
    | empty =>
      simpa [show complexCourantBracket a (0 : ComplexGeneralizedSection (I₁.prod I₂) (M₁ × M₂)) =
        0 from Prod.ext (by simp [complexCourantBracket_fst])
        (by simp [complexCourantBracket_snd])] using evalAt_complex_zero p
    | @insert b T hb ih =>
      rw [Finset.sum_insert hb, Finset.sum_insert hb, show complexCourantBracket a (g b +
        ∑ j ∈ T, g j) = complexCourantBracket a (g b) +
        complexCourantBracket a (∑ j ∈ T, g j) from
        Prod.ext (by simp [complexCourantBracket_fst, map_add]; abel)
          (by simp [complexCourantBracket_snd, map_add]; abel), evalAt_complex_add, ih]
  change (complexCourantBracket (∑ i, complexSmulSection (c₁ i) (d₁ i) (Sbasis i))
    (∑ j, complexSmulSection (c₂ j) (d₂ j) (Sbasis j))).evalAt p ∈ _
  rw [hsumL]; refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [hsumR]; refine Submodule.sum_mem _ fun j _ ↦ ?_
  exact complexCourantBracket_complexSmul_both_mem
    (L := fun q ↦ ((𝓟₁.prodGeneralizedComplex 𝓟₂).atPoint q).complexPlusIEigenspace)
    (fun q ↦ complexPairing_complexPlusIEigenspace _ (hmem i q) (hmem j q))
    (fun q ↦ hmem i q) (fun q ↦ hmem j q) (fun q ↦ hbr i j q)
    (c₁ i) (d₁ i) (c₂ j) (d₂ j) p

end AlmostGeneralizedContactStructure
end ProductIntegrability
end PaperLib.GeneralizedContact

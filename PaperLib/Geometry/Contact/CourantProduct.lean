module

public import PaperLib.Geometry.Contact.GeneralizedContactProduct
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.CechClass
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.CechDeRham
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.ModPresheaf
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.ShortExact
public import TauCeti.Geometry.Manifold.VectorField.Prod

import all PaperLib.Geometry.Contact.GeneralizedContact
import all PaperLib.Geometry.Contact.GeneralizedContactProduct
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Pullback Lifts and Courant Bracket Locality for Product Generalized Complex Manifolds

This module establishes the foundational Courant-calculus infrastructure on product manifolds
`M₁ × M₂` and general smooth manifolds:

1. Pullback lifts `liftInlSection`, `liftInrSection`, `liftInlComplexSection`, and
   `liftInrComplexSection` of smooth generalized tangent sections to `M₁ × M₂`, together with exact
   Courant bracket compatibility (`courantBracket_liftInl`, `courantBracket_liftInr`) and
   vanishing mixed brackets (`courantBracket_liftInl_liftInr`).
2. Pointwise locality of `courantBracket` (`courantBracket_congr_of_eventuallyEq`) and
   `complexCourantBracket` (`complexCourantBracket_evalAt_congr_of_eventuallyEq`).
3. Complex scalar action `complexSmulSection` and the isotropic complex `C^∞`-Leibniz rule
   (`complexCourantBracket_complexSmul_both_mem`) showing that Courant closure on a generating set
   of isotropic complex sections propagates to smooth `ℂ`-linear combinations.

## Main declarations

- `PaperLib.GeneralizedContact.liftInlSection`, `PaperLib.GeneralizedContact.liftInrSection`,
  `PaperLib.GeneralizedContact.liftInlComplexSection`,
  `PaperLib.GeneralizedContact.liftInrComplexSection`.
- `PaperLib.GeneralizedContact.courantBracket_liftInl`,
  `PaperLib.GeneralizedContact.courantBracket_liftInr`,
  `PaperLib.GeneralizedContact.courantBracket_liftInl_liftInr`,
  `PaperLib.GeneralizedContact.complexCourantBracket_liftInl`,
  `PaperLib.GeneralizedContact.complexCourantBracket_liftInr`,
  `PaperLib.GeneralizedContact.complexCourantBracket_liftInl_liftInr`.
- `PaperLib.GeneralizedContact.courantBracket_congr_of_eventuallyEq`,
  `PaperLib.GeneralizedContact.complexCourantBracket_evalAt_congr_of_eventuallyEq`.
- `PaperLib.GeneralizedContact.complexSmulSection`,
  `PaperLib.GeneralizedContact.evalAt_complexSmulSection`,
  `PaperLib.GeneralizedContact.complexCourantBracket_complexSmul_both_mem`.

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

private theorem lPlus_def' {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : LinearGeneralizedAlmostContact V) :
    P.lPlus = Submodule.span ℂ {(1 : ℂ) ⊗ₜ[ℝ] P.ePlus} ⊔ P.eigOneZero := rfl

private theorem lMinus_def' {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : LinearGeneralizedAlmostContact V) :
    P.lMinus = Submodule.span ℂ {(1 : ℂ) ⊗ₜ[ℝ] P.eMinus} ⊔ P.eigOneZero := rfl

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

end PrivateBridge

/-! ### Auxiliary Eigenbundle and Pairing Lemmas -/

section AuxLemmas

/-- Characterization of the `e₊`/`e₋` orthogonality criterion inside `L⁺`. -/
theorem mem_eigOneZero_of_mem_lPlus_of_pairing_eMinus_eq_zero
    {V : Type*} [AddCommGroup V] [Module ℝ V] (P : LinearGeneralizedAlmostContact V)
    {z : ℂ ⊗[ℝ] (V × Module.Dual ℝ V)} (hz : z ∈ P.lPlus)
    (hm : complexPairing ((1 : ℂ) ⊗ₜ[ℝ] P.eMinus) z = 0) :
    z ∈ P.eigOneZero := by
  rw [lPlus_def', Submodule.mem_sup] at hz
  rcases hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
  rw [Submodule.mem_span_singleton] at hz₁
  rcases hz₁ with ⟨c, rfl⟩
  have h2m := ((P.mem_eigOneZero_iff z₂).mp hz₂).2.2
  rw [map_add, map_smul, smul_eq_mul, complexPairing_tmul, _root_.one_mul, _root_.one_mul,
    P.pairing_eMinus_ePlus, Complex.ofReal_one, mul_one, h2m, add_zero] at hm
  rw [hm, zero_smul, zero_add]
  exact hz₂

/-- Characterization of the `e₊`/`e₋` orthogonality criterion inside `L⁻`. -/
theorem mem_eigOneZero_of_mem_lMinus_of_pairing_ePlus_eq_zero
    {V : Type*} [AddCommGroup V] [Module ℝ V] (P : LinearGeneralizedAlmostContact V)
    {z : ℂ ⊗[ℝ] (V × Module.Dual ℝ V)} (hz : z ∈ P.lMinus)
    (hp : complexPairing ((1 : ℂ) ⊗ₜ[ℝ] P.ePlus) z = 0) :
    z ∈ P.eigOneZero := by
  rw [lMinus_def', Submodule.mem_sup] at hz
  rcases hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
  rw [Submodule.mem_span_singleton] at hz₁
  rcases hz₁ with ⟨c, rfl⟩
  have h2p := ((P.mem_eigOneZero_iff z₂).mp hz₂).2.1
  rw [map_add, map_smul, smul_eq_mul, complexPairing_tmul, _root_.one_mul, _root_.one_mul,
    P.pairing_ePlus_eMinus, Complex.ofReal_one, mul_one, h2p, add_zero] at hp
  rw [hp, zero_smul, zero_add]
  exact hz₂

/-- The intersection `L⁺ ⊓ L⁻` equals `E^{(1,0)}`. -/
theorem lPlus_inf_lMinus_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : LinearGeneralizedAlmostContact V) :
    P.lPlus ⊓ P.lMinus = P.eigOneZero := by
  refine le_antisymm ?_ (le_inf (by rw [lPlus_def']; exact le_sup_right)
    (by rw [lMinus_def']; exact le_sup_right))
  intro z hz
  rw [Submodule.mem_inf] at hz
  rcases hz with ⟨hzp, hzm⟩
  have hm : complexPairing ((1 : ℂ) ⊗ₜ[ℝ] P.eMinus) z = 0 := by
    rw [lMinus_def', Submodule.mem_sup] at hzm
    rcases hzm with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    rw [Submodule.mem_span_singleton] at hw₁
    rcases hw₁ with ⟨c, rfl⟩
    have h2m := ((P.mem_eigOneZero_iff w₂).mp hw₂).2.2
    simp [map_add, map_smul, smul_eq_mul, P.pairing_eMinus_self, h2m]
  exact mem_eigOneZero_of_mem_lPlus_of_pairing_eMinus_eq_zero P hzp hm

/-- The `+i`-eigenspace of a linear generalized complex structure is isotropic for `complexPairing`.
-/
theorem complexPairing_complexPlusIEigenspace
    {V : Type*} [AddCommGroup V] [Module ℝ V] (𝓙 : PaperLib.LinearGeneralizedComplexStructure V)
    {z w : ℂ ⊗[ℝ] (V × Module.Dual ℝ V)}
    (hz : z ∈ 𝓙.complexPlusIEigenspace) (hw : w ∈ 𝓙.complexPlusIEigenspace) :
    complexPairing z w = 0 := by
  rw [LinearGeneralizedComplexStructure.mem_complexPlusIEigenspace_iff] at hz hw
  have h1 : complexPairing (𝓙.toLinearMap.baseChange ℂ z) (𝓙.toLinearMap.baseChange ℂ w) =
      complexPairing z w := by
    obtain ⟨u₁, v₁, rfl⟩ := TauCeti.exists_one_tmul_add_I_tmul z
    obtain ⟨u₂, v₂, rfl⟩ := TauCeti.exists_one_tmul_add_I_tmul w
    simp only [map_add, LinearMap.add_apply, LinearMap.baseChange_tmul,
      complexPairing_tmul, 𝓙.generalizedPairing_apply_apply]
  rw [hz, hw, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at h1
  have h2 : (-1 : ℂ) * complexPairing z w = complexPairing z w := by
    calc (-1 : ℂ) * complexPairing z w = (Complex.I * Complex.I) * complexPairing z w := by simp
      _ = Complex.I * (Complex.I * complexPairing z w) := by ring
      _ = complexPairing z w := h1
  have h3 : (2 : ℂ) * complexPairing z w = 0 := by linear_combination -h2
  exact (mul_eq_zero.mp h3).resolve_left (by norm_num)

end AuxLemmas

/-! ### Pullback Lifts on `M₁ × M₂` and Courant Bracket Compatibility -/

section Lift

variable {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]

private def liftInlVec (X₁ : Cₛ^∞⟮I₁; E₁, (TangentSpace I₁ : M₁ → Type _)⟯) :
    Cₛ^∞⟮I₁.prod I₂; E₁ × E₂, (TangentSpace (I₁.prod I₂) : M₁ × M₂ → Type _)⟯ :=
  ⟨prodVectorField X₁ (0 : Π y : M₂, TangentSpace I₂ y),
    contMDiff_prodVectorField X₁.contMDiff (contMDiff_zeroSection ℝ (TangentSpace I₂))⟩

private def liftInrVec (X₂ : Cₛ^∞⟮I₂; E₂, (TangentSpace I₂ : M₂ → Type _)⟯) :
    Cₛ^∞⟮I₁.prod I₂; E₁ × E₂, (TangentSpace (I₁.prod I₂) : M₁ × M₂ → Type _)⟯ :=
  ⟨prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) X₂,
    contMDiff_prodVectorField (contMDiff_zeroSection ℝ (TangentSpace I₁)) X₂.contMDiff⟩

/-- Lift a smooth generalized tangent section from `M₁` to `M₁ × M₂` via `(X₁, 0)` and
`Prod.fst^* α₁`. -/
def liftInlSection (e₁ : GeneralizedTangentSection I₁ M₁) :
    GeneralizedTangentSection (I₁.prod I₂) (M₁ × M₂) :=
  (liftInlVec e₁.1, SmoothForm.mpullback Prod.fst contMDiff_fst e₁.2)

/-- Lift a smooth generalized tangent section from `M₂` to `M₁ × M₂` via `(0, X₂)` and
`Prod.snd^* α₂`. -/
def liftInrSection (e₂ : GeneralizedTangentSection I₂ M₂) :
    GeneralizedTangentSection (I₁.prod I₂) (M₁ × M₂) :=
  (liftInrVec e₂.1, SmoothForm.mpullback Prod.snd contMDiff_snd e₂.2)

/-- Lift a complex generalized tangent section from `M₁` to `M₁ × M₂`. -/
def liftInlComplexSection (s₁ : ComplexGeneralizedSection I₁ M₁) :
    ComplexGeneralizedSection (I₁.prod I₂) (M₁ × M₂) :=
  (liftInlSection s₁.1, liftInlSection s₁.2)

/-- Lift a complex generalized tangent section from `M₂` to `M₁ × M₂`. -/
def liftInrComplexSection (s₂ : ComplexGeneralizedSection I₂ M₂) :
    ComplexGeneralizedSection (I₁.prod I₂) (M₁ × M₂) :=
  (liftInrSection s₂.1, liftInrSection s₂.2)

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
@[simp]
theorem liftInlComplexSection_fst (s₁ : ComplexGeneralizedSection I₁ M₁) :
    (liftInlComplexSection (I₂ := I₂) (M₂ := M₂) s₁).1 = liftInlSection s₁.1 := by rfl

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
@[simp]
theorem liftInlComplexSection_snd (s₁ : ComplexGeneralizedSection I₁ M₁) :
    (liftInlComplexSection (I₂ := I₂) (M₂ := M₂) s₁).2 = liftInlSection s₁.2 := by rfl

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
@[simp]
theorem liftInrComplexSection_fst (s₂ : ComplexGeneralizedSection I₂ M₂) :
    (liftInrComplexSection (I₁ := I₁) (M₁ := M₁) s₂).1 = liftInrSection s₂.1 := by rfl

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
@[simp]
theorem liftInrComplexSection_snd (s₂ : ComplexGeneralizedSection I₂ M₂) :
    (liftInrComplexSection (I₁ := I₁) (M₁ := M₁) s₂).2 = liftInrSection s₂.2 := by rfl

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
@[simp]
theorem liftInlSection_fst (e₁ : GeneralizedTangentSection I₁ M₁) (p : M₁ × M₂) :
    ((liftInlSection (I₂ := I₂) (M₂ := M₂) e₁).1 p : TangentSpace (I₁.prod I₂) p) =
      prodVectorField e₁.1 (0 : Π y : M₂, TangentSpace I₂ y) p := by rfl

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
@[simp]
theorem liftInrSection_fst (e₂ : GeneralizedTangentSection I₂ M₂) (p : M₁ × M₂) :
    ((liftInrSection (I₁ := I₁) (M₁ := M₁) e₂).1 p : TangentSpace (I₁.prod I₂) p) =
      prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) e₂.1 p := by rfl

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
/-- Pointwise pair evaluation of `liftInlSection` equals `prodInl`. -/
theorem evalAt_liftInlSection_pair (e₁ : GeneralizedTangentSection I₁ M₁) (p : M₁ × M₂) :
    ((liftInlSection (I₂ := I₂) (M₂ := M₂) e₁).1 p,
      (SmoothForm.degreeOneEquiv (liftInlSection (I₂ := I₂) (M₂ := M₂) e₁).2 p).toLinearMap) =
      LinearGeneralizedAlmostContact.prodInl (TangentSpace I₁ p.1) (TangentSpace I₂ p.2)
        (e₁.1 p.1, (SmoothForm.degreeOneEquiv e₁.2 p.1).toLinearMap) := by
  rw [LinearGeneralizedAlmostContact.prodInl_apply]
  refine Prod.ext (Prod.ext (prodVectorField_fst e₁.1 _ p) (prodVectorField_snd e₁.1 _ p)) ?_
  ext v
  change (SmoothForm.degreeOneEquiv (liftInlSection (I₂ := I₂) (M₂ := M₂) e₁).2 p) v =
    ((SmoothForm.degreeOneEquiv e₁.2 p.1).toLinearMap.coprod
      (0 : Module.Dual ℝ (TangentSpace I₂ p.2))) v
  rw [SmoothForm.degreeOneEquiv_apply_apply_vec]
  dsimp only [liftInlSection]
  rw [SmoothForm.mpullback_fst_apply]
  erw [LinearMap.coprod_apply]
  simp only [LinearMap.zero_apply, add_zero, SmoothForm.degreeOneEquiv_apply_apply_vec,
    ContinuousLinearMap.coe_coe]
  congr 1; ext i; fin_cases i
  exact congrArg Prod.fst (tangentSpaceProdEquiv_apply p v)

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
/-- Pointwise pair evaluation of `liftInrSection` equals `prodInr`. -/
theorem evalAt_liftInrSection_pair (e₂ : GeneralizedTangentSection I₂ M₂) (p : M₁ × M₂) :
    ((liftInrSection (I₁ := I₁) (M₁ := M₁) e₂).1 p,
      (SmoothForm.degreeOneEquiv (liftInrSection (I₁ := I₁) (M₁ := M₁) e₂).2 p).toLinearMap) =
      LinearGeneralizedAlmostContact.prodInr (TangentSpace I₁ p.1) (TangentSpace I₂ p.2)
        (e₂.1 p.2, (SmoothForm.degreeOneEquiv e₂.2 p.2).toLinearMap) := by
  rw [LinearGeneralizedAlmostContact.prodInr_apply]
  refine Prod.ext (Prod.ext (prodVectorField_fst _ e₂.1 p) (prodVectorField_snd _ e₂.1 p)) ?_
  ext v
  change (SmoothForm.degreeOneEquiv (liftInrSection (I₁ := I₁) (M₁ := M₁) e₂).2 p) v =
    ((0 : Module.Dual ℝ (TangentSpace I₁ p.1)).coprod
      (SmoothForm.degreeOneEquiv e₂.2 p.2).toLinearMap) v
  rw [SmoothForm.degreeOneEquiv_apply_apply_vec]
  dsimp only [liftInrSection]
  rw [SmoothForm.mpullback_snd_apply]
  erw [LinearMap.coprod_apply]
  simp only [LinearMap.zero_apply, zero_add, SmoothForm.degreeOneEquiv_apply_apply_vec,
    ContinuousLinearMap.coe_coe]
  congr 1; ext i; fin_cases i
  exact congrArg Prod.snd (tangentSpaceProdEquiv_apply p v)

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
@[simp]
theorem evalAt_liftInlComplexSection (s₁ : ComplexGeneralizedSection I₁ M₁) (p : M₁ × M₂) :
    (liftInlComplexSection (I₂ := I₂) (M₂ := M₂) s₁).evalAt p =
      (LinearGeneralizedAlmostContact.prodInl (TangentSpace I₁ p.1)
        (TangentSpace I₂ p.2)).baseChange ℂ (s₁.evalAt p.1) := by
  have h1 := evalAt_liftInlSection_pair (I₂ := I₂) (M₂ := M₂) s₁.1 p
  have h2 := evalAt_liftInlSection_pair (I₂ := I₂) (M₂ := M₂) s₁.2 p
  rw [evalAt_def']
  dsimp only [liftInlComplexSection]
  rw [evalAt_def', map_add, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
  erw [h1, h2]
  rfl

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
@[simp]
theorem evalAt_liftInrComplexSection (s₂ : ComplexGeneralizedSection I₂ M₂) (p : M₁ × M₂) :
    (liftInrComplexSection (I₁ := I₁) (M₁ := M₁) s₂).evalAt p =
      (LinearGeneralizedAlmostContact.prodInr (TangentSpace I₁ p.1)
        (TangentSpace I₂ p.2)).baseChange ℂ (s₂.evalAt p.2) := by
  have h1 := evalAt_liftInrSection_pair (I₁ := I₁) (M₁ := M₁) s₂.1 p
  have h2 := evalAt_liftInrSection_pair (I₁ := I₁) (M₁ := M₁) s₂.2 p
  rw [evalAt_def']
  dsimp only [liftInrComplexSection]
  rw [evalAt_def', map_add, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
  erw [h1, h2]
  rfl

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
@[simp]
theorem courantPairing_liftInl (e₁ e₁' : GeneralizedTangentSection I₁ M₁) :
    courantPairing (liftInlSection (I₂ := I₂) (M₂ := M₂) e₁)
        (liftInlSection (I₂ := I₂) (M₂ := M₂) e₁') =
      (courantPairing e₁ e₁').comp
        (⟨Prod.fst, contMDiff_fst⟩ : C^∞⟮I₁.prod I₂, M₁ × M₂; I₁, M₁⟯) := by
  ext p
  rw [courantPairing_apply]
  change _ = courantPairing e₁ e₁' p.1
  rw [courantPairing_apply]
  dsimp only [liftInlSection, liftInlVec]
  rw [SmoothForm.mpullback_fst_apply, SmoothForm.mpullback_fst_apply]
  congr 1 <;> [congr 1; congr 1] <;>
    exact funext fun i ↦ by
      fin_cases i
      exact congrArg Prod.fst (tangentSpaceProdEquiv_prodVectorField _ _ p)

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
@[simp]
theorem courantPairing_liftInr (e₂ e₂' : GeneralizedTangentSection I₂ M₂) :
    courantPairing (liftInrSection (I₁ := I₁) (M₁ := M₁) e₂)
        (liftInrSection (I₁ := I₁) (M₁ := M₁) e₂') =
      (courantPairing e₂ e₂').comp
        (⟨Prod.snd, contMDiff_snd⟩ : C^∞⟮I₁.prod I₂, M₁ × M₂; I₂, M₂⟯) := by
  ext p
  rw [courantPairing_apply]
  change _ = courantPairing e₂ e₂' p.2
  rw [courantPairing_apply]
  dsimp only [liftInrSection, liftInrVec]
  rw [SmoothForm.mpullback_snd_apply, SmoothForm.mpullback_snd_apply]
  congr 1 <;> [congr 1; congr 1] <;>
    exact funext fun i ↦ by
      fin_cases i
      exact congrArg Prod.snd (tangentSpaceProdEquiv_prodVectorField _ _ p)

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
@[simp]
theorem courantPairing_liftInl_liftInr (e₁ : GeneralizedTangentSection I₁ M₁)
    (e₂ : GeneralizedTangentSection I₂ M₂) :
    courantPairing (liftInlSection (I₂ := I₂) (M₂ := M₂) e₁)
      (liftInrSection (I₁ := I₁) (M₁ := M₁) e₂) = 0 := by
  ext p
  rw [courantPairing_apply, ContMDiffMap.coe_zero, Pi.zero_apply]
  dsimp only [liftInlSection, liftInrSection]
  rw [SmoothForm.mpullback_fst_apply, SmoothForm.mpullback_snd_apply]
  have h1 : (tangentSpaceProdEquiv p ((liftInrVec (I₁ := I₁) (M₁ := M₁) e₂.1) p)).1 = 0 :=
    congrArg Prod.fst (tangentSpaceProdEquiv_prodVectorField _ e₂.1 p)
  have h2 : (tangentSpaceProdEquiv p ((liftInlVec (I₂ := I₂) (M₂ := M₂) e₁.1) p)).2 = 0 :=
    congrArg Prod.snd (tangentSpaceProdEquiv_prodVectorField e₁.1 _ p)
  rw [(e₁.2.val p.1).map_coord_zero 0 (by simpa using h1),
    (e₂.2.val p.2).map_coord_zero 0 (by simpa using h2), add_zero]

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
private lemma interior_mpullback_fst_liftInlVec {k : ℕ}
    (X₁ : Cₛ^∞⟮I₁; E₁, (TangentSpace I₁ : M₁ → Type _)⟯) (φ : SmoothForm I₁ M₁ ℝ (k + 1)) :
    (SmoothForm.mpullback Prod.fst contMDiff_fst φ).interior (liftInlVec (I₂ := I₂) (M₂ := M₂) X₁) =
      SmoothForm.mpullback Prod.fst contMDiff_fst (φ.interior X₁) := by
  ext p v
  rw [SmoothForm.interior_apply, SmoothForm.mpullback_fst_apply, SmoothForm.mpullback_fst_apply,
    SmoothForm.interior_apply]
  congr 1; ext i
  cases i using Fin.cases with
  | zero =>
      exact congrArg Prod.fst (tangentSpaceProdEquiv_prodVectorField X₁ _ p)
  | succ j => rfl

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
private lemma interior_mpullback_snd_liftInrVec {k : ℕ}
    (X₂ : Cₛ^∞⟮I₂; E₂, (TangentSpace I₂ : M₂ → Type _)⟯) (φ : SmoothForm I₂ M₂ ℝ (k + 1)) :
    (SmoothForm.mpullback Prod.snd contMDiff_snd φ).interior (liftInrVec (I₁ := I₁) (M₁ := M₁) X₂) =
      SmoothForm.mpullback Prod.snd contMDiff_snd (φ.interior X₂) := by
  ext p v
  rw [SmoothForm.interior_apply, SmoothForm.mpullback_snd_apply, SmoothForm.mpullback_snd_apply,
    SmoothForm.interior_apply]
  congr 1; ext i
  cases i using Fin.cases with
  | zero =>
      exact congrArg Prod.snd (tangentSpaceProdEquiv_prodVectorField _ X₂ p)
  | succ j => rfl

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
private lemma interior_mpullback_fst_liftInrVec {k : ℕ}
    (X₂ : Cₛ^∞⟮I₂; E₂, (TangentSpace I₂ : M₂ → Type _)⟯) (φ : SmoothForm I₁ M₁ ℝ (k + 1)) :
    (SmoothForm.mpullback Prod.fst contMDiff_fst φ).interior
        (liftInrVec (I₁ := I₁) (M₁ := M₁) X₂) = 0 := by
  ext p v
  rw [SmoothForm.interior_apply, SmoothForm.mpullback_fst_apply]
  have h0 : (tangentSpaceProdEquiv p ((liftInrVec (I₁ := I₁) (M₁ := M₁) X₂) p)).1 = 0 :=
    congrArg Prod.fst (tangentSpaceProdEquiv_prodVectorField _ X₂ p)
  exact (φ.val p.1).map_coord_zero 0 (by simpa using h0)

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
private lemma interior_mpullback_snd_liftInlVec {k : ℕ}
    (X₁ : Cₛ^∞⟮I₁; E₁, (TangentSpace I₁ : M₁ → Type _)⟯) (φ : SmoothForm I₂ M₂ ℝ (k + 1)) :
    (SmoothForm.mpullback Prod.snd contMDiff_snd φ).interior
        (liftInlVec (I₂ := I₂) (M₂ := M₂) X₁) = 0 := by
  ext p v
  rw [SmoothForm.interior_apply, SmoothForm.mpullback_snd_apply]
  have h0 : (tangentSpaceProdEquiv p ((liftInlVec (I₂ := I₂) (M₂ := M₂) X₁) p)).2 = 0 :=
    congrArg Prod.snd (tangentSpaceProdEquiv_prodVectorField X₁ _ p)
  exact (φ.val p.2).map_coord_zero 0 (by simpa using h0)

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
private lemma lieDeriv_liftInlVec_mpullback_fst {k : ℕ}
    (X₁ : Cₛ^∞⟮I₁; E₁, (TangentSpace I₁ : M₁ → Type _)⟯) (φ : SmoothForm I₁ M₁ ℝ (k + 1)) :
    SmoothForm.lieDeriv (liftInlVec (I₂ := I₂) (M₂ := M₂) X₁)
        (SmoothForm.mpullback Prod.fst contMDiff_fst φ) =
      SmoothForm.mpullback Prod.fst contMDiff_fst (SmoothForm.lieDeriv X₁ φ) := by
  rw [SmoothForm.lieDeriv_eq_interior_mextDeriv_add,
    SmoothForm.lieDeriv_eq_interior_mextDeriv_add, map_add,
    SmoothForm.mextDerivₗ_mpullback, interior_mpullback_fst_liftInlVec,
    interior_mpullback_fst_liftInlVec, SmoothForm.mextDerivₗ_mpullback]

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
private lemma lieDeriv_liftInrVec_mpullback_snd {k : ℕ}
    (X₂ : Cₛ^∞⟮I₂; E₂, (TangentSpace I₂ : M₂ → Type _)⟯) (φ : SmoothForm I₂ M₂ ℝ (k + 1)) :
    SmoothForm.lieDeriv (liftInrVec (I₁ := I₁) (M₁ := M₁) X₂)
        (SmoothForm.mpullback Prod.snd contMDiff_snd φ) =
      SmoothForm.mpullback Prod.snd contMDiff_snd (SmoothForm.lieDeriv X₂ φ) := by
  rw [SmoothForm.lieDeriv_eq_interior_mextDeriv_add,
    SmoothForm.lieDeriv_eq_interior_mextDeriv_add, map_add,
    SmoothForm.mextDerivₗ_mpullback, interior_mpullback_snd_liftInrVec,
    interior_mpullback_snd_liftInrVec, SmoothForm.mextDerivₗ_mpullback]

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
private lemma lieDeriv_liftInlVec_mpullback_snd {k : ℕ}
    (X₁ : Cₛ^∞⟮I₁; E₁, (TangentSpace I₁ : M₁ → Type _)⟯) (φ : SmoothForm I₂ M₂ ℝ (k + 1)) :
    SmoothForm.lieDeriv (liftInlVec (I₂ := I₂) (M₂ := M₂) X₁)
        (SmoothForm.mpullback Prod.snd contMDiff_snd φ) = 0 := by
  rw [SmoothForm.lieDeriv_eq_interior_mextDeriv_add, SmoothForm.mextDerivₗ_mpullback,
    interior_mpullback_snd_liftInlVec, interior_mpullback_snd_liftInlVec, map_zero, add_zero]

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
private lemma ofFunction_comp_fst (f : C^∞⟮I₁, M₁; ℝ⟯)
    (g : C^∞⟮I₁.prod I₂, M₁ × M₂; I₁, M₁⟯) (hg : ∀ p, g p = p.1) :
    SmoothForm.ofFunction (f.comp g) =
      SmoothForm.mpullback Prod.fst contMDiff_fst (SmoothForm.ofFunction f) := by
  ext p v; rw [Subsingleton.elim v 0]
  have h1 : (SmoothForm.ofFunction (f.comp g)).val p 0 = f (g p) :=
    congrFun (SmoothForm.ofFunction_apply_zero (f.comp g)) p
  have h2 : (SmoothForm.ofFunction f).val p.1 0 = f p.1 :=
    congrFun (SmoothForm.ofFunction_apply_zero f) p.1
  rw [h1, hg p, SmoothForm.mpullback_fst_apply, ← h2]
  congr 1
  exact Subsingleton.elim _ _

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
private lemma ofFunction_comp_snd (f : C^∞⟮I₂, M₂; ℝ⟯)
    (g : C^∞⟮I₁.prod I₂, M₁ × M₂; I₂, M₂⟯) (hg : ∀ p, g p = p.2) :
    SmoothForm.ofFunction (f.comp g) =
      SmoothForm.mpullback Prod.snd contMDiff_snd (SmoothForm.ofFunction f) := by
  ext p v; rw [Subsingleton.elim v 0]
  have h1 : (SmoothForm.ofFunction (f.comp g)).val p 0 = f (g p) :=
    congrFun (SmoothForm.ofFunction_apply_zero (f.comp g)) p
  have h2 : (SmoothForm.ofFunction f).val p.2 0 = f p.2 :=
    congrFun (SmoothForm.ofFunction_apply_zero f) p.2
  rw [h1, hg p, SmoothForm.mpullback_snd_apply, ← h2]
  congr 1
  exact Subsingleton.elim _ _

private lemma lieBracket_liftInlVec (X₁ Y₁ : Cₛ^∞⟮I₁; E₁, (TangentSpace I₁ : M₁ → Type _)⟯) :
    (LieAlgebroid.tangent (I₁.prod I₂) (M₁ × M₂)).bracket
        (liftInlVec (I₂ := I₂) (M₂ := M₂) X₁) (liftInlVec (I₂ := I₂) (M₂ := M₂) Y₁) =
      liftInlVec (I₂ := I₂) (M₂ := M₂) ((LieAlgebroid.tangent I₁ M₁).bracket X₁ Y₁) := by
  ext p
  dsimp only [liftInlVec]
  rw [LieAlgebroid.tangent_bracket_apply]
  have : IsManifold I₁ (minSmoothness ℝ 2) M₁ := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I₂ (minSmoothness ℝ 2) M₂ := IsManifold.of_le (n := ∞) (by simp)
  have h0 : MDifferentiableAt I₂ I₂.tangent
      (fun y : M₂ ↦ ((0 : Π z : M₂, TangentSpace I₂ z) y : TangentBundle I₂ M₂)) p.2 :=
    (contMDiff_zeroSection ℝ (TangentSpace I₂) (n := ∞)).mdifferentiableAt (by simp)
  change mlieBracket (I₁.prod I₂) (prodVectorField ⇑X₁ (0 : Π y : M₂, TangentSpace I₂ y))
    (prodVectorField ⇑Y₁ (0 : Π y : M₂, TangentSpace I₂ y)) p = _
  rw [mlieBracket_prodVectorField
    (X₁.contMDiff.mdifferentiableAt (by simp))
    (Y₁.contMDiff.mdifferentiableAt (by simp)) h0 h0]
  apply (tangentSpaceProdEquiv p).injective
  rw [tangentSpaceProdEquiv_prodVectorField]
  erw [tangentSpaceProdEquiv_prodVectorField]
  exact Prod.ext (LieAlgebroid.tangent_bracket_apply X₁ Y₁ p.1).symm
    (congrFun mlieBracket_zero_left p.2)

private lemma lieBracket_liftInrVec (X₂ Y₂ : Cₛ^∞⟮I₂; E₂, (TangentSpace I₂ : M₂ → Type _)⟯) :
    (LieAlgebroid.tangent (I₁.prod I₂) (M₁ × M₂)).bracket
        (liftInrVec (I₁ := I₁) (M₁ := M₁) X₂) (liftInrVec (I₁ := I₁) (M₁ := M₁) Y₂) =
      liftInrVec (I₁ := I₁) (M₁ := M₁) ((LieAlgebroid.tangent I₂ M₂).bracket X₂ Y₂) := by
  ext p
  dsimp only [liftInrVec]
  rw [LieAlgebroid.tangent_bracket_apply]
  have : IsManifold I₁ (minSmoothness ℝ 2) M₁ := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I₂ (minSmoothness ℝ 2) M₂ := IsManifold.of_le (n := ∞) (by simp)
  have h0 : MDifferentiableAt I₁ I₁.tangent
      (fun x : M₁ ↦ ((0 : Π z : M₁, TangentSpace I₁ z) x : TangentBundle I₁ M₁)) p.1 :=
    (contMDiff_zeroSection ℝ (TangentSpace I₁) (n := ∞)).mdifferentiableAt (by simp)
  change mlieBracket (I₁.prod I₂) (prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) ⇑X₂)
    (prodVectorField (0 : Π x : M₁, TangentSpace I₁ x) ⇑Y₂) p = _
  rw [mlieBracket_prodVectorField h0 h0
    (X₂.contMDiff.mdifferentiableAt (by simp))
    (Y₂.contMDiff.mdifferentiableAt (by simp))]
  apply (tangentSpaceProdEquiv p).injective
  rw [tangentSpaceProdEquiv_prodVectorField]
  erw [tangentSpaceProdEquiv_prodVectorField]
  exact Prod.ext (congrFun mlieBracket_zero_left p.1)
    (LieAlgebroid.tangent_bracket_apply X₂ Y₂ p.2).symm

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
private lemma liftInlSection_add (a b : GeneralizedTangentSection I₁ M₁) :
    liftInlSection (I₂ := I₂) (M₂ := M₂) (a + b) =
      liftInlSection (I₂ := I₂) (M₂ := M₂) a + liftInlSection (I₂ := I₂) (M₂ := M₂) b := by
  refine Prod.ext (ContMDiffSection.ext fun p ↦ ?_) (by simp [liftInlSection])
  apply (tangentSpaceProdEquiv p).injective
  change (tangentSpaceProdEquiv p) (prodVectorField ⇑(a.1 + b.1) 0 p) =
    (tangentSpaceProdEquiv p) (prodVectorField ⇑a.1 0 p + prodVectorField ⇑b.1 0 p)
  rw [map_add, tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_prodVectorField,
    tangentSpaceProdEquiv_prodVectorField, ContMDiffSection.coe_add, Pi.add_apply]
  simp

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
private lemma liftInlSection_sub (a b : GeneralizedTangentSection I₁ M₁) :
    liftInlSection (I₂ := I₂) (M₂ := M₂) (a - b) =
      liftInlSection (I₂ := I₂) (M₂ := M₂) a - liftInlSection (I₂ := I₂) (M₂ := M₂) b := by
  refine Prod.ext (ContMDiffSection.ext fun p ↦ ?_) (by simp [liftInlSection])
  apply (tangentSpaceProdEquiv p).injective
  change (tangentSpaceProdEquiv p) (prodVectorField ⇑(a.1 - b.1) 0 p) =
    (tangentSpaceProdEquiv p) (prodVectorField ⇑a.1 0 p - prodVectorField ⇑b.1 0 p)
  rw [map_sub, tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_prodVectorField,
    tangentSpaceProdEquiv_prodVectorField, ContMDiffSection.coe_sub, Pi.sub_apply]
  simp

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
@[simp]
theorem liftInlSection_zero :
    liftInlSection (I₂ := I₂) (M₂ := M₂) (0 : GeneralizedTangentSection I₁ M₁) = 0 := by
  refine Prod.ext (ContMDiffSection.ext fun p ↦ ?_) (by simp [liftInlSection])
  apply (tangentSpaceProdEquiv p).injective
  change (tangentSpaceProdEquiv p)
      (prodVectorField ⇑(0 : Cₛ^∞⟮I₁; E₁, (TangentSpace I₁ : M₁ → Type _)⟯) 0 p) =
    (tangentSpaceProdEquiv p) 0
  rw [tangentSpaceProdEquiv_prodVectorField, map_zero, ContMDiffSection.coe_zero, Pi.zero_apply]
  rfl

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
@[simp]
theorem liftInlSection_neg (a : GeneralizedTangentSection I₁ M₁) :
    liftInlSection (I₂ := I₂) (M₂ := M₂) (-a) = -liftInlSection (I₂ := I₂) (M₂ := M₂) a := by
  simpa [zero_sub] using
    liftInlSection_sub (I₂ := I₂) (M₂ := M₂) (0 : GeneralizedTangentSection I₁ M₁) a

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
private lemma liftInrSection_add (a b : GeneralizedTangentSection I₂ M₂) :
    liftInrSection (I₁ := I₁) (M₁ := M₁) (a + b) =
      liftInrSection (I₁ := I₁) (M₁ := M₁) a + liftInrSection (I₁ := I₁) (M₁ := M₁) b := by
  refine Prod.ext (ContMDiffSection.ext fun p ↦ ?_) (by simp [liftInrSection])
  apply (tangentSpaceProdEquiv p).injective
  change (tangentSpaceProdEquiv p) (prodVectorField 0 ⇑(a.1 + b.1) p) =
    (tangentSpaceProdEquiv p) (prodVectorField 0 ⇑a.1 p + prodVectorField 0 ⇑b.1 p)
  rw [map_add, tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_prodVectorField,
    tangentSpaceProdEquiv_prodVectorField, ContMDiffSection.coe_add, Pi.add_apply]
  simp

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
private lemma liftInrSection_sub (a b : GeneralizedTangentSection I₂ M₂) :
    liftInrSection (I₁ := I₁) (M₁ := M₁) (a - b) =
      liftInrSection (I₁ := I₁) (M₁ := M₁) a - liftInrSection (I₁ := I₁) (M₁ := M₁) b := by
  refine Prod.ext (ContMDiffSection.ext fun p ↦ ?_) (by simp [liftInrSection])
  apply (tangentSpaceProdEquiv p).injective
  change (tangentSpaceProdEquiv p) (prodVectorField 0 ⇑(a.1 - b.1) p) =
    (tangentSpaceProdEquiv p) (prodVectorField 0 ⇑a.1 p - prodVectorField 0 ⇑b.1 p)
  rw [map_sub, tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_prodVectorField,
    tangentSpaceProdEquiv_prodVectorField, ContMDiffSection.coe_sub, Pi.sub_apply]
  simp

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
@[simp]
theorem liftInrSection_zero :
    liftInrSection (I₁ := I₁) (M₁ := M₁) (0 : GeneralizedTangentSection I₂ M₂) = 0 := by
  refine Prod.ext (ContMDiffSection.ext fun p ↦ ?_) (by simp [liftInrSection])
  apply (tangentSpaceProdEquiv p).injective
  change (tangentSpaceProdEquiv p)
      (prodVectorField 0 ⇑(0 : Cₛ^∞⟮I₂; E₂, (TangentSpace I₂ : M₂ → Type _)⟯) p) =
    (tangentSpaceProdEquiv p) 0
  rw [tangentSpaceProdEquiv_prodVectorField, map_zero, ContMDiffSection.coe_zero, Pi.zero_apply]
  rfl

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
@[simp]
theorem liftInrSection_neg (a : GeneralizedTangentSection I₂ M₂) :
    liftInrSection (I₁ := I₁) (M₁ := M₁) (-a) = -liftInrSection (I₁ := I₁) (M₁ := M₁) a := by
  simpa [zero_sub] using
    liftInrSection_sub (I₁ := I₁) (M₁ := M₁) (0 : GeneralizedTangentSection I₂ M₂) a


@[simp]
theorem courantBracket_liftInl (e₁ e₁' : GeneralizedTangentSection I₁ M₁) :
    courantBracket (liftInlSection (I₂ := I₂) (M₂ := M₂) e₁)
        (liftInlSection (I₂ := I₂) (M₂ := M₂) e₁') =
      liftInlSection (I₂ := I₂) (M₂ := M₂) (courantBracket e₁ e₁') := by
  rw [courantBracket_def, courantBracket_def, dorfmanBracket_def, dorfmanBracket_def,
    courantPairing_liftInl]
  refine Prod.ext (by simp [liftInlSection, lieBracket_liftInlVec]) ?_
  dsimp only [liftInlSection]
  rw [Prod.snd_sub, Prod.smul_snd, courantDiffLift_snd]
  erw [ofFunction_comp_fst _ _ (fun _ ↦ rfl)]
  rw [Prod.snd_sub, Prod.smul_snd, courantDiffLift_snd]
  simp only [twistedDorfmanBracket_snd, SmoothForm.interior_zero, add_zero,
    lieDeriv_liftInlVec_mpullback_fst, SmoothForm.mextDerivₗ_mpullback,
    interior_mpullback_fst_liftInlVec, map_sub, map_smul]

@[simp]
theorem courantBracket_liftInr (e₂ e₂' : GeneralizedTangentSection I₂ M₂) :
    courantBracket (liftInrSection (I₁ := I₁) (M₁ := M₁) e₂)
        (liftInrSection (I₁ := I₁) (M₁ := M₁) e₂') =
      liftInrSection (I₁ := I₁) (M₁ := M₁) (courantBracket e₂ e₂') := by
  rw [courantBracket_def, courantBracket_def, dorfmanBracket_def, dorfmanBracket_def,
    courantPairing_liftInr]
  refine Prod.ext (by simp [liftInrSection, lieBracket_liftInrVec]) ?_
  dsimp only [liftInrSection]
  rw [Prod.snd_sub, Prod.smul_snd, courantDiffLift_snd]
  erw [ofFunction_comp_snd _ _ (fun _ ↦ rfl)]
  rw [Prod.snd_sub, Prod.smul_snd, courantDiffLift_snd]
  simp only [twistedDorfmanBracket_snd, SmoothForm.interior_zero, add_zero,
    lieDeriv_liftInrVec_mpullback_snd, SmoothForm.mextDerivₗ_mpullback,
    interior_mpullback_snd_liftInrVec, map_sub, map_smul]

@[simp]
theorem courantBracket_liftInl_liftInr (e₁ : GeneralizedTangentSection I₁ M₁)
    (e₂ : GeneralizedTangentSection I₂ M₂) :
    courantBracket (liftInlSection (I₂ := I₂) (M₂ := M₂) e₁)
      (liftInrSection (I₁ := I₁) (M₁ := M₁) e₂) = 0 := by
  rw [courantBracket_def, dorfmanBracket_def, courantPairing_liftInl_liftInr]
  have hzero : SmoothForm.ofFunction (0 : C^∞⟮I₁.prod I₂, M₁ × M₂; ℝ⟯) = 0 := by
    rw [← SmoothForm.ofFunctionLinearMap_apply, map_zero]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub, Prod.smul_fst, twistedDorfmanBracket_fst, courantDiffLift_fst,
      smul_zero, sub_zero, liftInlSection, liftInrSection]
    ext p
    rw [LieAlgebroid.tangent_bracket_apply]
    have : IsManifold I₁ (minSmoothness ℝ 2) M₁ := IsManifold.of_le (n := ∞) (by simp)
    have : IsManifold I₂ (minSmoothness ℝ 2) M₂ := IsManifold.of_le (n := ∞) (by simp)
    exact mlieBracket_prodVectorField_horizontal_vertical
      (e₁.1.contMDiff.mdifferentiableAt (by simp))
      (e₂.1.contMDiff.mdifferentiableAt (by simp))
  · rw [Prod.snd_sub, Prod.smul_snd, courantDiffLift_snd, hzero, map_zero, smul_zero, sub_zero,
      twistedDorfmanBracket_snd]
    simp only [SmoothForm.interior_zero, add_zero, liftInlSection, liftInrSection,
      lieDeriv_liftInlVec_mpullback_snd, SmoothForm.mextDerivₗ_mpullback,
      interior_mpullback_fst_liftInrVec, Prod.snd_zero, sub_zero]

@[simp]
theorem courantBracket_liftInr_liftInl (e₁ : GeneralizedTangentSection I₁ M₁)
    (e₂ : GeneralizedTangentSection I₂ M₂) :
    courantBracket (liftInrSection (I₁ := I₁) (M₁ := M₁) e₂)
      (liftInlSection (I₂ := I₂) (M₂ := M₂) e₁) = 0 := by
  rw [courantBracket_swap, courantBracket_liftInl_liftInr, neg_zero]

@[simp]
theorem complexCourantBracket_liftInl (s₁ s₁' : ComplexGeneralizedSection I₁ M₁) :
    complexCourantBracket (liftInlComplexSection (I₂ := I₂) (M₂ := M₂) s₁)
        (liftInlComplexSection (I₂ := I₂) (M₂ := M₂) s₁') =
      liftInlComplexSection (I₂ := I₂) (M₂ := M₂) (complexCourantBracket s₁ s₁') := by
  simp only [complexCourantBracket_def', liftInlComplexSection, liftInlSection_sub,
    liftInlSection_add, courantBracket_liftInl]

@[simp]
theorem complexCourantBracket_liftInr (s₂ s₂' : ComplexGeneralizedSection I₂ M₂) :
    complexCourantBracket (liftInrComplexSection (I₁ := I₁) (M₁ := M₁) s₂)
        (liftInrComplexSection (I₁ := I₁) (M₁ := M₁) s₂') =
      liftInrComplexSection (I₁ := I₁) (M₁ := M₁) (complexCourantBracket s₂ s₂') := by
  simp only [complexCourantBracket_def', liftInrComplexSection, liftInrSection_sub,
    liftInrSection_add, courantBracket_liftInr]

@[simp]
theorem complexCourantBracket_liftInl_liftInr (s₁ : ComplexGeneralizedSection I₁ M₁)
    (s₂ : ComplexGeneralizedSection I₂ M₂) :
    complexCourantBracket (liftInlComplexSection (I₂ := I₂) (M₂ := M₂) s₁)
      (liftInrComplexSection (I₁ := I₁) (M₁ := M₁) s₂) = 0 := by
  simp only [complexCourantBracket_def', liftInlComplexSection, liftInrComplexSection,
    courantBracket_liftInl_liftInr, sub_self, add_zero]
  rfl

@[simp]
theorem complexCourantBracket_liftInr_liftInl (s₁ : ComplexGeneralizedSection I₁ M₁)
    (s₂ : ComplexGeneralizedSection I₂ M₂) :
    complexCourantBracket (liftInrComplexSection (I₁ := I₁) (M₁ := M₁) s₂)
      (liftInlComplexSection (I₂ := I₂) (M₂ := M₂) s₁) = 0 := by
  simp only [complexCourantBracket_def', liftInlComplexSection, liftInrComplexSection,
    courantBracket_liftInr_liftInl, sub_self, add_zero]
  rfl

end Lift

/-! ### Courant Bracket Locality and Isotropic Complex Leibniz Rule -/

section LocalityAndLeibniz

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private lemma section_eq_eventuallyEq {e e' : GeneralizedTangentSection I M} {x₀ : M}
    (h : ∀ᶠ y in 𝓝 x₀, e.1 y = e'.1 y ∧ e.2.val y = e'.2.val y) :
    (⇑e.1 : M → E) =ᶠ[𝓝 x₀] (⇑e'.1 : M → E) ∧
      (∀ᶠ y in 𝓝 x₀, e.2.val y = e'.2.val y) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [h] with y hy; exact hy.1
  · filter_upwards [h] with y hy; exact hy.2

/-- Locality of `courantBracket`: sections agreeing on a neighborhood of `x₀` have equal brackets
at `x₀`. -/
theorem courantBracket_congr_of_eventuallyEq {e₁ e₁' e₂ e₂' : GeneralizedTangentSection I M}
    {x₀ : M} (h₁ : ∀ᶠ y in 𝓝 x₀, e₁.1 y = e₁'.1 y ∧ e₁.2.val y = e₁'.2.val y)
    (h₂ : ∀ᶠ y in 𝓝 x₀, e₂.1 y = e₂'.1 y ∧ e₂.2.val y = e₂'.2.val y) :
    (courantBracket e₁ e₂).1 x₀ = (courantBracket e₁' e₂').1 x₀ ∧
      (courantBracket e₁ e₂).2.val x₀ = (courantBracket e₁' e₂').2.val x₀ := by
  rcases section_eq_eventuallyEq h₁ with ⟨h1V, h1F⟩
  rcases section_eq_eventuallyEq h₂ with ⟨h2V, h2F⟩
  have hfst : (courantBracket e₁ e₂).1 x₀ = (courantBracket e₁' e₂').1 x₀ := by
    rw [courantBracket_fst, courantBracket_fst, LieAlgebroid.tangent_bracket_apply,
      LieAlgebroid.tangent_bracket_apply]
    exact Filter.EventuallyEq.mlieBracket_vectorField_eq h1V h2V
  refine ⟨hfst, ?_⟩
  have hl : (SmoothForm.lieDeriv e₁.1 e₂.2).val x₀ =
      (SmoothForm.lieDeriv e₁'.1 e₂'.2).val x₀ := by
    rw [SmoothForm.lieDeriv_eq_interior_mextDeriv_add,
      SmoothForm.lieDeriv_eq_interior_mextDeriv_add,
      SmoothForm.add_toRoughForm, SmoothForm.add_toRoughForm]
    have hd2 : mextDeriv e₂.2.val x₀ = mextDeriv e₂'.2.val x₀ := mextDeriv_congr_of_eventuallyEq h2F
    have hint : ∀ᶠ y in 𝓝 x₀, (e₂.2.interior e₁.1).val y = (e₂'.2.interior e₁'.1).val y := by
      filter_upwards [h₁, h₂] with y hy1 hy2
      ext v; rw [Subsingleton.elim v 0]
      simp [hy1.1, hy2.2]
    have hdint := mextDeriv_congr_of_eventuallyEq hint
    rw [Pi.add_apply, Pi.add_apply, mextDerivₗ_apply, mextDerivₗ_apply, hdint]
    congr 1
    ext v; simp [mextDerivₗ_apply, hd2, h₁.self_of_nhds.1]
  have hd : mextDeriv e₁.2.val x₀ = mextDeriv e₁'.2.val x₀ := mextDeriv_congr_of_eventuallyEq h1F
  have hp : ∀ᶠ y in 𝓝 x₀, (SmoothForm.ofFunction (courantPairing e₁ e₂)).val y =
      (SmoothForm.ofFunction (courantPairing e₁' e₂')).val y := by
    filter_upwards [h₁, h₂] with y hy1 hy2
    ext v; rw [Subsingleton.elim v 0]
    simp [courantPairing_apply, hy1.1, hy1.2, hy2.1, hy2.2]
  have hdp := mextDeriv_congr_of_eventuallyEq hp
  have hi : ((mextDerivₗ I 1 e₁.2).interior e₂.1).val x₀ =
      ((mextDerivₗ I 1 e₁'.2).interior e₂'.1).val x₀ := by
    ext v; simp [mextDerivₗ_apply, hd, h₂.self_of_nhds.1]
  have hdp' : (mextDerivₗ I 0 (SmoothForm.ofFunction (courantPairing e₁ e₂))).val x₀ =
      (mextDerivₗ I 0 (SmoothForm.ofFunction (courantPairing e₁' e₂'))).val x₀ := by
    rw [mextDerivₗ_apply, mextDerivₗ_apply]
    exact hdp
  rw [courantBracket_def, courantBracket_def, sub_eq_add_neg, sub_eq_add_neg,
    Prod.snd_add, Prod.snd_add, SmoothForm.add_toRoughForm, SmoothForm.add_toRoughForm,
    Prod.snd_neg, Prod.snd_neg, SmoothForm.neg_toRoughForm, SmoothForm.neg_toRoughForm,
    Prod.smul_snd, Prod.smul_snd, SmoothForm.smul_toRoughForm, SmoothForm.smul_toRoughForm,
    dorfmanBracket_snd, dorfmanBracket_snd, sub_eq_add_neg, sub_eq_add_neg,
    SmoothForm.add_toRoughForm, SmoothForm.add_toRoughForm, SmoothForm.neg_toRoughForm,
    SmoothForm.neg_toRoughForm, courantDiffLift_snd, courantDiffLift_snd]
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, hl, hi, hdp']

/-- Locality of `complexCourantBracket` evaluated at `x₀`. -/
theorem complexCourantBracket_evalAt_congr_of_eventuallyEq
    {s₁ s₁' s₂ s₂' : ComplexGeneralizedSection I M} {x₀ : M}
    (h₁ : ∀ᶠ y in 𝓝 x₀, s₁.evalAt y = s₁'.evalAt y)
    (h₂ : ∀ᶠ y in 𝓝 x₀, s₂.evalAt y = s₂'.evalAt y) :
    (complexCourantBracket s₁ s₂).evalAt x₀ = (complexCourantBracket s₁' s₂').evalAt x₀ := by
  have unpack {a b : ComplexGeneralizedSection I M} (h : ∀ᶠ y in 𝓝 x₀, a.evalAt y = b.evalAt y) :
      (∀ᶠ y in 𝓝 x₀, a.1.1 y = b.1.1 y ∧ a.1.2.val y = b.1.2.val y) ∧
      (∀ᶠ y in 𝓝 x₀, a.2.1 y = b.2.1 y ∧ a.2.2.val y = b.2.2.val y) := by
    have hp : ∀ᶠ y in 𝓝 x₀,
        (a.1.1 y, (SmoothForm.degreeOneEquiv a.1.2 y).toLinearMap) =
          (b.1.1 y, (SmoothForm.degreeOneEquiv b.1.2 y).toLinearMap) ∧
        (a.2.1 y, (SmoothForm.degreeOneEquiv a.2.2 y).toLinearMap) =
          (b.2.1 y, (SmoothForm.degreeOneEquiv b.2.2 y).toLinearMap) := by
      filter_upwards [h] with y hy
      rw [evalAt_def', evalAt_def'] at hy
      exact (TauCeti.one_tmul_add_I_tmul_inj _).mp hy
    refine ⟨?_, ?_⟩
    · filter_upwards [hp] with y hy
      refine ⟨congrArg Prod.fst hy.1, ?_⟩
      ext v; have hv : v = ![v 0] := by ext i; fin_cases i; rfl
      rw [hv]
      simpa [SmoothForm.degreeOneEquiv_apply_apply_vec] using
        LinearMap.congr_fun (congrArg Prod.snd hy.1) (v 0)
    · filter_upwards [hp] with y hy
      refine ⟨congrArg Prod.fst hy.2, ?_⟩
      ext v; have hv : v = ![v 0] := by ext i; fin_cases i; rfl
      rw [hv]
      simpa [SmoothForm.degreeOneEquiv_apply_apply_vec] using
        LinearMap.congr_fun (congrArg Prod.snd hy.2) (v 0)
  rcases unpack h₁ with ⟨h11, h12⟩
  rcases unpack h₂ with ⟨h21, h22⟩
  have c11 := courantBracket_congr_of_eventuallyEq h11 h21
  have c22 := courantBracket_congr_of_eventuallyEq h12 h22
  have c12 := courantBracket_congr_of_eventuallyEq h11 h22
  have c21 := courantBracket_congr_of_eventuallyEq h12 h21
  have deg_eq {α β : SmoothForm I M ℝ 1} (h : α.val x₀ = β.val x₀) :
      (SmoothForm.degreeOneEquiv α x₀).toLinearMap =
        (SmoothForm.degreeOneEquiv β x₀).toLinearMap := by
    ext v; simp [SmoothForm.degreeOneEquiv_apply_apply_vec, h]
  rw [evalAt_def', evalAt_def', TauCeti.one_tmul_add_I_tmul_inj,
    complexCourantBracket_def', complexCourantBracket_def']
  dsimp only
  refine ⟨Prod.ext ?_ (deg_eq ?_), Prod.ext ?_ (deg_eq ?_)⟩
  · rw [Prod.fst_sub, Prod.fst_sub, ContMDiffSection.coe_sub, ContMDiffSection.coe_sub,
      Pi.sub_apply, Pi.sub_apply, c11.1, c22.1]
  · rw [Prod.snd_sub, Prod.snd_sub, sub_eq_add_neg, sub_eq_add_neg,
      SmoothForm.add_toRoughForm, SmoothForm.add_toRoughForm,
      SmoothForm.neg_toRoughForm, SmoothForm.neg_toRoughForm]
    simp only [Pi.add_apply, Pi.neg_apply, c11.2, c22.2]
  · rw [Prod.fst_add, Prod.fst_add, ContMDiffSection.coe_add, ContMDiffSection.coe_add,
      Pi.add_apply, Pi.add_apply, c12.1, c21.1]
  · rw [Prod.snd_add, Prod.snd_add, SmoothForm.add_toRoughForm, SmoothForm.add_toRoughForm]
    simp only [Pi.add_apply, c12.2, c21.2]

omit [FiniteDimensional ℝ E] in
private lemma complexPairing_evalAt_zero_iff (s₁ s₂ : ComplexGeneralizedSection I M) (x : M) :
    complexPairing (s₁.evalAt x) (s₂.evalAt x) = 0 ↔
      courantPairing s₁.1 s₂.1 x - courantPairing s₁.2 s₂.2 x = 0 ∧
        courantPairing s₁.1 s₂.2 x + courantPairing s₁.2 s₂.1 x = 0 := by
  rw [evalAt_def', evalAt_def', complexPairing_def]
  simp only [map_add, realPart_tmul, imaginaryPart_tmul, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, one_smul, zero_smul, add_zero, zero_add]
  have g_eq (a b : GeneralizedTangentSection I M) :
      generalizedPairing (a.1 x, (SmoothForm.degreeOneEquiv a.2 x).toLinearMap)
        (b.1 x, (SmoothForm.degreeOneEquiv b.2 x).toLinearMap) = courantPairing a b x := by
    simp [generalizedPairing_apply, courantPairing_apply, SmoothForm.degreeOneEquiv_apply_apply_vec]
  rw [g_eq, g_eq, g_eq, g_eq, Complex.ext_iff]
  simp

/-- Action of a smooth complex function `f + i g` on a `ComplexGeneralizedSection`. -/
def complexSmulSection (f g : C^∞⟮I, M; ℝ⟯) (s : ComplexGeneralizedSection I M) :
    ComplexGeneralizedSection I M :=
  (f • s.1 - g • s.2, f • s.2 + g • s.1)

omit [FiniteDimensional ℝ E] in
@[simp]
theorem evalAt_complexSmulSection (f g : C^∞⟮I, M; ℝ⟯)
    (s : ComplexGeneralizedSection I M) (x : M) :
    (complexSmulSection f g s).evalAt x = ((f x : ℂ) + Complex.I * (g x : ℂ)) • s.evalAt x := by
  have smul_pair (h : C^∞⟮I, M; ℝ⟯) (e : GeneralizedTangentSection I M) :
      ((h • e).1 x, (SmoothForm.degreeOneEquiv (h • e).2 x).toLinearMap) =
        h x • (e.1 x, (SmoothForm.degreeOneEquiv e.2 x).toLinearMap) := by
    refine Prod.ext (ContMDiffSection.smul_apply h e.1 x) (LinearMap.ext fun v ↦ ?_)
    simp [SmoothForm.degreeOneEquiv_apply_apply_vec]
  have add_pair (a b : GeneralizedTangentSection I M) :
      ((a + b).1 x, (SmoothForm.degreeOneEquiv (a + b).2 x).toLinearMap) =
        (a.1 x, (SmoothForm.degreeOneEquiv a.2 x).toLinearMap) +
          (b.1 x, (SmoothForm.degreeOneEquiv b.2 x).toLinearMap) := by
    refine Prod.ext (by simp) (LinearMap.ext fun v ↦ ?_)
    simp [SmoothForm.degreeOneEquiv_apply_apply_vec]
  have sub_pair (a b : GeneralizedTangentSection I M) :
      ((a - b).1 x, (SmoothForm.degreeOneEquiv (a - b).2 x).toLinearMap) =
        (a.1 x, (SmoothForm.degreeOneEquiv a.2 x).toLinearMap) -
          (b.1 x, (SmoothForm.degreeOneEquiv b.2 x).toLinearMap) := by
    refine Prod.ext (by simp [sub_eq_add_neg]) (LinearMap.ext fun v ↦ ?_)
    simp [SmoothForm.degreeOneEquiv_apply_apply_vec]
  rw [evalAt_def', evalAt_def', complexSmulSection,
    sub_pair, add_pair, smul_pair, smul_pair, smul_pair, smul_pair, TensorProduct.tmul_sub,
    TensorProduct.tmul_add]
  have hreal (r : ℝ) (c : ℂ) (u : TangentSpace I x × Module.Dual ℝ (TangentSpace I x)) :
      c ⊗ₜ[ℝ] (r • u) = ((r : ℂ) * c) ⊗ₜ[ℝ] u := by
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Complex.real_smul]
  simp only [hreal, smul_add, add_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hI2 : (Complex.I * (g x : ℂ) * Complex.I) ⊗ₜ[ℝ]
      (s.2.1 x, (SmoothForm.degreeOneEquiv s.2.2 x).toLinearMap) =
      -((g x : ℂ) ⊗ₜ[ℝ] (s.2.1 x, (SmoothForm.degreeOneEquiv s.2.2 x).toLinearMap)) := by
    rw [← TensorProduct.neg_tmul]; congr 1
    calc Complex.I * (g x : ℂ) * Complex.I = (Complex.I * Complex.I) * (g x : ℂ) := by ring
      _ = -(g x : ℂ) := by simp
  rw [hI2]
  simp only [mul_comm (g x : ℂ) Complex.I, mul_comm (f x : ℂ) Complex.I]
  abel

omit [FiniteDimensional ℝ E] in
private lemma evalAt_add (a b : ComplexGeneralizedSection I M) (x : M) :
    (a + b).evalAt x = a.evalAt x + b.evalAt x := by
  have deg_add (α β : SmoothForm I M ℝ 1) :
      (SmoothForm.degreeOneEquiv (α + β) x).toLinearMap =
        (SmoothForm.degreeOneEquiv α x).toLinearMap +
          (SmoothForm.degreeOneEquiv β x).toLinearMap := by
    ext w; simp [SmoothForm.degreeOneEquiv_apply_apply_vec]
  rw [evalAt_def', evalAt_def', evalAt_def']
  simp only [Prod.fst_add, Prod.snd_add, ContMDiffSection.coe_add, Pi.add_apply, deg_add,
    ← Prod.mk_add_mk, TensorProduct.tmul_add]
  abel

omit [FiniteDimensional ℝ E] in
private lemma evalAt_neg (a : ComplexGeneralizedSection I M) (x : M) :
    (-a).evalAt x = -a.evalAt x := by
  have deg_neg (α : SmoothForm I M ℝ 1) :
      (SmoothForm.degreeOneEquiv (-α) x).toLinearMap =
        -(SmoothForm.degreeOneEquiv α x).toLinearMap := by
    ext w; simp [SmoothForm.degreeOneEquiv_apply_apply_vec]
  rw [evalAt_def', evalAt_def']
  simp only [Prod.fst_neg, Prod.snd_neg, ContMDiffSection.coe_neg, Pi.neg_apply, deg_neg,
    ← Prod.neg_mk, TensorProduct.tmul_neg]
  abel

private lemma courantBracket_smul_right (e₁ e₂ : GeneralizedTangentSection I M)
    (f : C^∞⟮I, M; ℝ⟯) :
    courantBracket e₁ (f • e₂) = f • courantBracket e₁ e₂ +
      (vectorFieldDerivation (courantAnchor e₁) f) • e₂ -
      ((2⁻¹ : ℝ) • courantPairing e₁ e₂) • courantDiffLift f := by
  have hc : courantPairing e₁ (f • e₂) = courantPairing e₁ e₂ * f := by
    rw [LinearMap.map_smul, smul_eq_mul, mul_comm]
  rw [courantBracket_def, dorfmanBracket_smul_right, hc, courantDiffLift_mul,
    courantBracket_def, smul_sub]
  have h1 : (2⁻¹ : ℝ) • (courantPairing e₁ e₂ • courantDiffLift f +
      f • courantDiffLift (courantPairing e₁ e₂)) =
      ((2⁻¹ : ℝ) • courantPairing e₁ e₂) • courantDiffLift f +
      f • ((2⁻¹ : ℝ) • courantDiffLift (courantPairing e₁ e₂)) := by
    rw [smul_add, ← smul_assoc, smul_comm (2⁻¹ : ℝ) f]
  rw [h1]
  module

private lemma complexCourantBracket_complexSmul_right_mem
    {L : ∀ x, Submodule ℂ (ℂ ⊗[ℝ] (TangentSpace I x × Module.Dual ℝ (TangentSpace I x)))}
    {s₁ s₂ : ComplexGeneralizedSection I M}
    (hiso : ∀ y, complexPairing (s₁.evalAt y) (s₂.evalAt y) = 0)
    (hs₂ : ∀ y, s₂.evalAt y ∈ L y)
    (hbr : ∀ y, (complexCourantBracket s₁ s₂).evalAt y ∈ L y)
    (f g : C^∞⟮I, M; ℝ⟯) (x : M) :
    (complexCourantBracket s₁ (complexSmulSection f g s₂)).evalAt x ∈ L x := by
  have hp : courantPairing s₁.1 s₂.1 - courantPairing s₁.2 s₂.2 = 0 ∧
      courantPairing s₁.1 s₂.2 + courantPairing s₁.2 s₂.1 = 0 := by
    refine ⟨ContMDiffMap.ext fun y ↦ ?_, ContMDiffMap.ext fun y ↦ ?_⟩
    · exact ((complexPairing_evalAt_zero_iff s₁ s₂ y).mp (hiso y)).1
    · exact ((complexPairing_evalAt_zero_iff s₁ s₂ y).mp (hiso y)).2
  have hac : courantPairing s₁.1 s₂.1 = courantPairing s₁.2 s₂.2 := sub_eq_zero.mp hp.1
  have had : courantPairing s₁.1 s₂.2 = -courantPairing s₁.2 s₂.1 :=
    eq_neg_of_add_eq_zero_left hp.2
  have hre : (complexCourantBracket s₁ (complexSmulSection f g s₂)).1 =
      (complexSmulSection f g (complexCourantBracket s₁ s₂)).1 +
      (complexSmulSection (vectorFieldDerivation (courantAnchor s₁.1) f -
          vectorFieldDerivation (courantAnchor s₁.2) g)
        (vectorFieldDerivation (courantAnchor s₁.1) g +
          vectorFieldDerivation (courantAnchor s₁.2) f) s₂).1 := by
    rw [complexCourantBracket_def', complexCourantBracket_def']
    dsimp only [complexSmulSection]
    rw [map_sub, map_add,
      courantBracket_smul_right s₁.1 s₂.1 f, courantBracket_smul_right s₁.1 s₂.2 g,
      courantBracket_smul_right s₁.2 s₂.2 f, courantBracket_smul_right s₁.2 s₂.1 g,
      hac, had]
    simp only [smul_sub, smul_add, sub_smul, add_smul, smul_neg, neg_smul]
    module
  have him : (complexCourantBracket s₁ (complexSmulSection f g s₂)).2 =
      (complexSmulSection f g (complexCourantBracket s₁ s₂)).2 +
      (complexSmulSection (vectorFieldDerivation (courantAnchor s₁.1) f -
          vectorFieldDerivation (courantAnchor s₁.2) g)
        (vectorFieldDerivation (courantAnchor s₁.1) g +
          vectorFieldDerivation (courantAnchor s₁.2) f) s₂).2 := by
    rw [complexCourantBracket_def', complexCourantBracket_def']
    dsimp only [complexSmulSection]
    rw [map_add, map_sub,
      courantBracket_smul_right s₁.1 s₂.2 f, courantBracket_smul_right s₁.1 s₂.1 g,
      courantBracket_smul_right s₁.2 s₂.1 f, courantBracket_smul_right s₁.2 s₂.2 g,
      hac, had]
    simp only [smul_sub, smul_add, sub_smul, add_smul, smul_neg, neg_smul]
    module
  have heq_sec : complexCourantBracket s₁ (complexSmulSection f g s₂) =
      complexSmulSection f g (complexCourantBracket s₁ s₂) +
        complexSmulSection (vectorFieldDerivation (courantAnchor s₁.1) f -
            vectorFieldDerivation (courantAnchor s₁.2) g)
          (vectorFieldDerivation (courantAnchor s₁.1) g +
            vectorFieldDerivation (courantAnchor s₁.2) f) s₂ :=
    Prod.ext hre him
  rw [heq_sec, evalAt_add, evalAt_complexSmulSection, evalAt_complexSmulSection]
  exact (L x).add_mem ((L x).smul_mem _ (hbr x)) ((L x).smul_mem _ (hs₂ x))

/-- Antisymmetry of `complexCourantBracket`. -/
theorem complexCourantBracket_swap (s₁ s₂ : ComplexGeneralizedSection I M) :
    complexCourantBracket s₁ s₂ = -complexCourantBracket s₂ s₁ := by
  refine Prod.ext ?_ ?_
  · simp only [complexCourantBracket_def', Prod.fst_neg, courantBracket_swap s₁.1 s₂.1,
      courantBracket_swap s₁.2 s₂.2]; abel
  · simp only [complexCourantBracket_def', Prod.snd_neg, courantBracket_swap s₁.1 s₂.2,
      courantBracket_swap s₁.2 s₂.1]; abel

/-- Isotropic complex Leibniz rule: if `s₁`, `s₂` are mutually isotropic everywhere, belong to a
complex subbundle `L`, and their complex Courant bracket belongs to `L`, then the complex Courant
bracket of `(f₁ + i g₁) • s₁` and `(f₂ + i g₂) • s₂` also belongs to `L`. -/
theorem complexCourantBracket_complexSmul_both_mem
    {L : ∀ x, Submodule ℂ (ℂ ⊗[ℝ] (TangentSpace I x × Module.Dual ℝ (TangentSpace I x)))}
    {s₁ s₂ : ComplexGeneralizedSection I M}
    (hiso : ∀ y, complexPairing (s₁.evalAt y) (s₂.evalAt y) = 0)
    (hs₁ : ∀ y, s₁.evalAt y ∈ L y) (hs₂ : ∀ y, s₂.evalAt y ∈ L y)
    (hbr : ∀ y, (complexCourantBracket s₁ s₂).evalAt y ∈ L y)
    (f₁ g₁ f₂ g₂ : C^∞⟮I, M; ℝ⟯) (x : M) :
    (complexCourantBracket (complexSmulSection f₁ g₁ s₁)
      (complexSmulSection f₂ g₂ s₂)).evalAt x ∈ L x := by
  have hs₁' : ∀ y, (complexSmulSection f₁ g₁ s₁).evalAt y ∈ L y := fun y ↦ by
    rw [evalAt_complexSmulSection]; exact (L y).smul_mem _ (hs₁ y)
  have hiso' : ∀ y, complexPairing ((complexSmulSection f₁ g₁ s₁).evalAt y) (s₂.evalAt y) = 0 :=
    fun y ↦ by rw [evalAt_complexSmulSection, map_smul, LinearMap.smul_apply, hiso y, smul_zero]
  have hbr1 : ∀ y, (complexCourantBracket (complexSmulSection f₁ g₁ s₁) s₂).evalAt y ∈ L y := by
    intro y
    rw [complexCourantBracket_swap, evalAt_neg]
    refine (L y).neg_mem (complexCourantBracket_complexSmul_right_mem
      (fun z ↦ by rw [complexPairing_symm, hiso z]) hs₁ (fun z ↦ by
        rw [complexCourantBracket_swap, evalAt_neg]; exact (L z).neg_mem (hbr z)) f₁ g₁ y)
  exact complexCourantBracket_complexSmul_right_mem hiso' hs₂ hbr1 f₂ g₂ x

end LocalityAndLeibniz

end PaperLib.GeneralizedContact

module

public import PaperLib.Analysis.OperatorAlgebraClassification.CornerFactor
public import PaperLib.Analysis.OperatorAlgebraClassification.TomitaModularGroup
public import PaperLib.Analysis.OperatorAlgebraClassification.TomitaSubspace
public import PaperLib.Analysis.VonNeumannAlgebra.TensorProduct.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.OperatorAlgebraClassification.TomitaConjugation
import PaperLib.Analysis.OperatorAlgebraClassification.TomitaLyapunov
import PaperLib.Analysis.OperatorAlgebraClassification.TomitaResolvent
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Corner Commutants, Antiunitary Tensor Conjugation, and Modular Resolvent Operators

This module establishes corner commutant reduction formulas on concrete von Neumann algebras,
constructs the completed tensor product of bounded antilinear isometries and antiunitary operator
conjugation on `HilbertTensor ℂ H₁ H₂`, proves the Sakai tensor resolvent operator identity for
cyclic and separating vectors, and constructs the weak Fourier modular integral along the tensor
modular unitary group. All results are proved under standard Lean axioms.

## Main declarations

- `VonNeumannAlgebra.commutant_adjoin_compressOp_eq_cornerVonNeumannAlgebra`,
  `VonNeumannAlgebra.adjoin_compressOp_eq_commutant_cornerVonNeumannAlgebra`,
  `VonNeumannAlgebra.adjoin_compressOp_commutant_eq`: corner commutant formulas identifying the
  commutant of a commutant-projection restriction with the corner von Neumann algebra.
- `VonNeumannAlgebra.isCyclicVector_adjoin_compressOp_cyclicSubspace`,
  `VonNeumannAlgebra.isSeparatingVector_adjoin_compressOp_cyclicSubspace`: cyclicity and
  separating property on cyclic-subspace corners.
- `VonNeumannAlgebra.antiTensor`, `VonNeumannAlgebra.antiTensor_tmul`,
  `VonNeumannAlgebra.antiTensor_inner`, `VonNeumannAlgebra.antiTensor_involutive`,
  `VonNeumannAlgebra.conjAnti`: completed tensor product of antilinear isometries and operator
  conjugation by an antilinear involution.
- `VonNeumannAlgebra.conjAnti_mem_tensor_iff`,
  `VonNeumannAlgebra.tensor_resolvent_operator_eq`: compatibility of Tomita tensor conjugation
  with `M₁.tensor M₂` and the tensor modular resolvent operator identity via Sakai's map.
- `VonNeumannAlgebra.continuous_tmul_uncurry`,
  `VonNeumannAlgebra.norm_mapL_modUnitary_apply`,
  `VonNeumannAlgebra.continuous_mapL_modUnitary_apply`,
  `VonNeumannAlgebra.fourierModIntegrand_integrable`,
  `VonNeumannAlgebra.weakFourierModIntegral`,
  `VonNeumannAlgebra.inner_weakFourierModIntegral_apply`: strong continuity of the tensor modular
  unitary group and Riesz representation of the weak Fourier modular integral.

## References

* Laurens T. Ligthart, David Gross, *The inflation hierarchy and the polarization hierarchy are
  complete for the quantum bilocal scenario*, arXiv:2212.11299 (2022) (source licensed under CC
  BY 4.0).
-/

public section

open scoped ComplexOrder InnerProductSpace TensorProduct
open Filter MeasureTheory Topology UniformSpace

universe u u₁ u₂

namespace VonNeumannAlgebra

section CornerCommutant

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma liftCornerOp_mul_compressOp_of_commute {p' a : H →L[ℂ] H}
    (hp : IsStarProjection p') (hcomm : p' * a = a * p')
    (S : cornerSubspace p' →L[ℂ] cornerSubspace p') :
    liftCornerOp p' (S * compressOp p' a) = liftCornerOp p' S * a ∧
      liftCornerOp p' (compressOp p' a * S) = a * liftCornerOp p' S := by
  have hpS := mul_liftCornerOp_eq hp S
  refine ⟨?_, ?_⟩
  · rw [liftCornerOp_mul, liftCornerOp_compressOp hp, ← mul_assoc, ← mul_assoc, hpS.2,
      mul_assoc, ← hcomm, ← mul_assoc, hpS.2]
  · rw [liftCornerOp_mul, liftCornerOp_compressOp hp, hcomm, mul_assoc, mul_assoc, hpS.1, hpS.1]

/-- If `p' ∈ M.commutant` is a `⋆`-projection, the commutant of the von Neumann algebra generated
by the restrictions `compressOp p' '' M` on `cornerSubspace p'` equals the corner von Neumann
algebra `cornerVonNeumannAlgebra M.commutant hp' hp`. -/
theorem commutant_adjoin_compressOp_eq_cornerVonNeumannAlgebra (M : VonNeumannAlgebra H)
    {p' : H →L[ℂ] H} (hp' : p' ∈ M.commutant) (hp : IsStarProjection p') :
    (VonNeumannAlgebra.adjoin (compressOp p' '' (M : Set (H →L[ℂ] H)))).commutant =
      cornerVonNeumannAlgebra M.commutant hp' hp := by
  refine le_antisymm (fun S hS ↦ ?_) ?_
  · rw [mem_cornerVonNeumannAlgebra_iff, mem_commutant_iff]
    intro a ha
    have ha_comm : p' * a = a * p' := (mem_commutant_iff.mp hp' a ha).symm
    have hcommS : S * compressOp p' a = compressOp p' a * S :=
      (mem_commutant_iff.mp hS _ (VonNeumannAlgebra.subset_adjoin _ ⟨a, ha, rfl⟩)).symm
    have hlift := congrArg (liftCornerOp p') hcommS
    obtain ⟨h1, h2⟩ := liftCornerOp_mul_compressOp_of_commute hp ha_comm S
    rw [h1, h2] at hlift
    exact hlift.symm
  · rw [VonNeumannAlgebra.le_commutant_comm, VonNeumannAlgebra.adjoin_le_iff]
    rintro _ ⟨a, ha, rfl⟩
    rw [SetLike.mem_coe, mem_commutant_iff]
    intro S hS
    have ha_comm : p' * a = a * p' := (mem_commutant_iff.mp hp' a ha).symm
    have hSa : liftCornerOp p' S * a = a * liftCornerOp p' S :=
      (mem_commutant_iff.mp (mem_cornerVonNeumannAlgebra_iff.mp hS) a ha).symm
    obtain ⟨h1, h2⟩ := liftCornerOp_mul_compressOp_of_commute hp ha_comm S
    rw [← compressOp_liftCornerOp p' (S * compressOp p' a),
      ← compressOp_liftCornerOp p' (compressOp p' a * S), h1, h2, hSa]

/-- If `p' ∈ M.commutant` is a `⋆`-projection, the von Neumann algebra generated by
`compressOp p' '' M` on `cornerSubspace p'` equals the commutant of
`cornerVonNeumannAlgebra M.commutant hp' hp`. -/
theorem adjoin_compressOp_eq_commutant_cornerVonNeumannAlgebra (M : VonNeumannAlgebra H)
    {p' : H →L[ℂ] H} (hp' : p' ∈ M.commutant) (hp : IsStarProjection p') :
    VonNeumannAlgebra.adjoin (compressOp p' '' (M : Set (H →L[ℂ] H))) =
      (cornerVonNeumannAlgebra M.commutant hp' hp).commutant := by
  rw [← commutant_adjoin_compressOp_eq_cornerVonNeumannAlgebra M hp' hp,
    VonNeumannAlgebra.commutant_commutant]

/-- Dual corner commutant formula: for any `⋆`-projection `p ∈ M`, the commutant of
`cornerVonNeumannAlgebra M hpM hp` is generated by `compressOp p '' M.commutant`. -/
theorem adjoin_compressOp_commutant_eq (M : VonNeumannAlgebra H)
    {p : H →L[ℂ] H} (hpM : p ∈ M) (hp : IsStarProjection p) :
    VonNeumannAlgebra.adjoin (compressOp p '' (M.commutant : Set (H →L[ℂ] H))) =
      (cornerVonNeumannAlgebra M hpM hp).commutant := by
  have hp'' : p ∈ M.commutant.commutant := by rwa [M.commutant_commutant]
  have h := adjoin_compressOp_eq_commutant_cornerVonNeumannAlgebra M.commutant hp'' hp
  exact h.trans (congrArg VonNeumannAlgebra.commutant <| by
    ext S; simp [mem_cornerVonNeumannAlgebra_iff])

/-- Restricting `M` to the cyclic corner `cornerSubspace (M.cyclicSubspace ξ).starProjection`
makes `ξ` a cyclic vector for the restricted von Neumann algebra. -/
theorem isCyclicVector_adjoin_compressOp_cyclicSubspace (M : VonNeumannAlgebra H) (ξ : H) :
    (VonNeumannAlgebra.adjoin
      (compressOp (M.cyclicSubspace ξ).starProjection '' (M : Set (H →L[ℂ] H)))).IsCyclicVector
      ⟨ξ, mem_cornerSubspace_iff.mpr
        (Submodule.starProjection_eq_self_iff.mpr (M.self_mem_cyclicSubspace ξ))⟩ := by
  let p' : H →L[ℂ] H := (M.cyclicSubspace ξ).starProjection
  let N := VonNeumannAlgebra.adjoin (compressOp p' '' (M : Set (H →L[ℂ] H)))
  let ξ₀ : cornerSubspace p' :=
    ⟨ξ, mem_cornerSubspace_iff.mpr
      (Submodule.starProjection_eq_self_iff.mpr (M.self_mem_cyclicSubspace ξ))⟩
  rw [isCyclicVector_iff, eq_top_iff]
  intro x _
  let W : Set H := (cornerSubspace p').orthogonalProjectionOnto ⁻¹'
    (N.cyclicSubspace ξ₀ : Set (cornerSubspace p'))
  have hW_closed : IsClosed W :=
    (N.isClosed_cyclicSubspace ξ₀).preimage
      (cornerSubspace p').orthogonalProjectionOnto.continuous
  have hsub : ((fun a : H →L[ℂ] H ↦ a ξ) '' (M : Set (H →L[ℂ] H))) ⊆ W := by
    rintro _ ⟨a, ha, rfl⟩
    change compressOp p' a ξ₀ ∈ N.cyclicSubspace ξ₀
    exact N.apply_mem_cyclicSubspace (VonNeumannAlgebra.subset_adjoin _ ⟨a, ha, rfl⟩) ξ₀
  have hcl : (M.cyclicSubspace ξ : Set H) ⊆ W := by
    rw [M.coe_cyclicSubspace ξ]; exact hW_closed.closure_subset_iff.mpr hsub
  have hx_mem : x.val ∈ M.cyclicSubspace ξ :=
    Submodule.starProjection_eq_self_iff.mp (mem_cornerSubspace_iff.mp x.property)
  have hproj : (cornerSubspace p').orthogonalProjectionOnto x.val ∈ N.cyclicSubspace ξ₀ :=
    hcl hx_mem
  rwa [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x] at hproj

/-- If `ξ` is separating for `M`, then `ξ` remains separating for the restriction of `M` to the
cyclic corner `cornerSubspace (M.cyclicSubspace ξ).starProjection`. -/
theorem isSeparatingVector_adjoin_compressOp_cyclicSubspace {M : VonNeumannAlgebra H} {ξ : H}
    (hsep : M.IsSeparatingVector ξ) :
    (VonNeumannAlgebra.adjoin
      (compressOp (M.cyclicSubspace ξ).starProjection ''
        (M : Set (H →L[ℂ] H)))).IsSeparatingVector
      ⟨ξ, mem_cornerSubspace_iff.mpr
        (Submodule.starProjection_eq_self_iff.mpr (M.self_mem_cyclicSubspace ξ))⟩ := by
  let p' : H →L[ℂ] H := (M.cyclicSubspace ξ).starProjection
  have hp' : p' ∈ M.commutant := M.starProjection_cyclicSubspace_mem_commutant ξ
  have hp : IsStarProjection p' :=
    ⟨Submodule.isIdempotentElem_starProjection _, (isPositive_starProjection _).isSelfAdjoint⟩
  let ξ₀ : cornerSubspace p' :=
    ⟨ξ, mem_cornerSubspace_iff.mpr
      (Submodule.starProjection_eq_self_iff.mpr (M.self_mem_cyclicSubspace ξ))⟩
  rw [isSeparatingVector_iff_isCyclicVector_commutant,
    commutant_adjoin_compressOp_eq_cornerVonNeumannAlgebra M hp' hp,
    isCyclicVector_iff, eq_top_iff]
  let K' := (cornerVonNeumannAlgebra M.commutant hp' hp).cyclicSubspace ξ₀
  intro x _
  let W : Set H :=
    (cornerSubspace p').orthogonalProjectionOnto ⁻¹' (K' : Set (cornerSubspace p'))
  have hW_closed : IsClosed W :=
    ((cornerVonNeumannAlgebra M.commutant hp' hp).isClosed_cyclicSubspace ξ₀).preimage
      (cornerSubspace p').orthogonalProjectionOnto.continuous
  have hsub : ((fun b' : H →L[ℂ] H ↦ b' ξ) '' (M.commutant : Set (H →L[ℂ] H))) ⊆ W := by
    rintro _ ⟨b', hb', rfl⟩
    change compressOp p' b' ξ₀ ∈ K'
    exact (cornerVonNeumannAlgebra M.commutant hp' hp).apply_mem_cyclicSubspace
      (compressOp_mem_cornerVonNeumannAlgebra hp' hp hb') ξ₀
  have hcyc' : M.commutant.cyclicSubspace ξ = ⊤ :=
    isCyclicVector_iff.mp (isSeparatingVector_iff_isCyclicVector_commutant.mp hsep)
  have hcl : (Set.univ : Set H) ⊆ W := by
    rw [← Submodule.top_coe (R := ℂ), ← hcyc', M.commutant.coe_cyclicSubspace ξ]
    exact hW_closed.closure_subset_iff.mpr hsub
  have hproj : (cornerSubspace p').orthogonalProjectionOnto x.val ∈ K' := hcl (Set.mem_univ x.val)
  rwa [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x] at hproj

end CornerCommutant

section AntiunitaryTensor

@[ext]
private structure ConjMod (E : Type*) where
  toVal : E

private instance instAddCommGroupConjMod {E : Type*} [AddCommGroup E] :
    AddCommGroup (ConjMod E) where
  add a b := ⟨a.toVal + b.toVal⟩
  add_assoc a b c := ConjMod.ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add a := ConjMod.ext (zero_add _)
  add_zero a := ConjMod.ext (add_zero _)
  neg a := ⟨-a.toVal⟩
  nsmul n a := ⟨n • a.toVal⟩
  nsmul_zero a := ConjMod.ext (zero_smul ℕ _)
  nsmul_succ n a := ConjMod.ext (succ_nsmul _ _)
  zsmul z a := ⟨z • a.toVal⟩
  zsmul_zero' a := ConjMod.ext (zero_smul ℤ _)
  zsmul_succ' n a := ConjMod.ext (SubNegMonoid.zsmul_succ' n a.toVal)
  zsmul_neg' n a := ConjMod.ext (SubNegMonoid.zsmul_neg' n a.toVal)
  neg_add_cancel a := ConjMod.ext (neg_add_cancel _)
  add_comm a b := ConjMod.ext (add_comm _ _)

private instance instSMulComplexConjMod {E : Type*} [AddCommGroup E] [Module ℂ E] :
    SMul ℂ (ConjMod E) where
  smul c x := ⟨(star c) • x.toVal⟩

private lemma conjMod_toVal_zero {E : Type*} [AddCommGroup E] :
    (0 : ConjMod E).toVal = 0 := rfl

private lemma conjMod_toVal_add {E : Type*} [AddCommGroup E] (a b : ConjMod E) :
    (a + b).toVal = a.toVal + b.toVal := rfl

private lemma conjMod_toVal_smul {E : Type*} [AddCommGroup E] [Module ℂ E]
    (c : ℂ) (x : ConjMod E) : (c • x).toVal = (star c) • x.toVal := rfl

private instance instModuleComplexConjMod {E : Type*} [AddCommGroup E] [Module ℂ E] :
    Module ℂ (ConjMod E) where
  one_smul x := ConjMod.ext (by simp [conjMod_toVal_smul])
  mul_smul c₁ c₂ x := ConjMod.ext (by simp [conjMod_toVal_smul, mul_smul])
  smul_zero c := ConjMod.ext (by simp [conjMod_toVal_smul, conjMod_toVal_zero])
  smul_add c x y := ConjMod.ext (by simp [conjMod_toVal_smul, conjMod_toVal_add, smul_add])
  add_smul c₁ c₂ x := ConjMod.ext (by simp [conjMod_toVal_smul, conjMod_toVal_add, add_smul])
  zero_smul x := ConjMod.ext (by simp [conjMod_toVal_smul, conjMod_toVal_zero])

variable {H₁ : Type u₁} {H₂ : Type u₂}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

private noncomputable def antiBilin (f₁ : H₁ →L⋆[ℂ] H₁) (f₂ : H₂ →L⋆[ℂ] H₂) :
    H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] ConjMod (H₁ ⊗[ℂ] H₂) where
  toFun x₁ :=
    { toFun := fun x₂ ↦ ⟨f₁ x₁ ⊗ₜ[ℂ] f₂ x₂⟩
      map_add' := fun x₂ y₂ ↦ ConjMod.ext (by
        simp [conjMod_toVal_add, TensorProduct.tmul_add])
      map_smul' := fun c x₂ ↦ ConjMod.ext (by
        simp [conjMod_toVal_smul, TensorProduct.tmul_smul]) }
  map_add' x₁ y₁ := LinearMap.ext fun x₂ ↦ ConjMod.ext (by
    simp [conjMod_toVal_add, TensorProduct.add_tmul])
  map_smul' c x₁ := LinearMap.ext fun x₂ ↦ ConjMod.ext (by
    simp [conjMod_toVal_smul, TensorProduct.smul_tmul'])

private lemma antiLift_inner (f₁ : H₁ →L⋆[ℂ] H₁) (hf₁ : ∀ x y, ⟪f₁ x, f₁ y⟫_ℂ = ⟪y, x⟫_ℂ)
    (f₂ : H₂ →L⋆[ℂ] H₂) (hf₂ : ∀ x y, ⟪f₂ x, f₂ y⟫_ℂ = ⟪y, x⟫_ℂ)
    (t₁ t₂ : H₁ ⊗[ℂ] H₂) :
    ⟪(TensorProduct.lift (antiBilin f₁ f₂) t₁).toVal,
      (TensorProduct.lift (antiBilin f₁ f₂) t₂).toVal⟫_ℂ = ⟪t₂, t₁⟫_ℂ := by
  refine TensorProduct.inductionOn t₁ (fun x₁ y₁ ↦ ?_) (fun a b ha hb ↦ ?_)
  · refine TensorProduct.inductionOn t₂ (fun x₂ y₂ ↦ ?_) (fun a b ha hb ↦ ?_)
    · change ⟪f₁ x₁ ⊗ₜ[ℂ] f₂ y₁, f₁ x₂ ⊗ₜ[ℂ] f₂ y₂⟫_ℂ = ⟪x₂ ⊗ₜ[ℂ] y₂, x₁ ⊗ₜ[ℂ] y₁⟫_ℂ
      rw [TensorProduct.inner_tmul, TensorProduct.inner_tmul, hf₁, hf₂]
    · rw [map_add, conjMod_toVal_add, inner_add_right, inner_add_left, ha, hb]
  · rw [map_add, conjMod_toVal_add, inner_add_left, inner_add_right, ha, hb]

private noncomputable def antiMap₀ (f₁ : H₁ →L⋆[ℂ] H₁) (hf₁ : ∀ x y, ⟪f₁ x, f₁ y⟫_ℂ = ⟪y, x⟫_ℂ)
    (f₂ : H₂ →L⋆[ℂ] H₂) (hf₂ : ∀ x y, ⟪f₂ x, f₂ y⟫_ℂ = ⟪y, x⟫_ℂ) :
    H₁ ⊗[ℂ] H₂ →L⋆[ℂ] H₁ ⊗[ℂ] H₂ :=
  let L₀ : H₁ ⊗[ℂ] H₂ →ₛₗ[starRingEnd ℂ] H₁ ⊗[ℂ] H₂ :=
    { toFun := fun t ↦ (TensorProduct.lift (antiBilin f₁ f₂) t).toVal
      map_add' := fun a b ↦ by
        rw [map_add, conjMod_toVal_add]
      map_smul' := fun c t ↦ by
        rw [map_smul, conjMod_toVal_smul, Complex.star_def] }
  L₀.mkContinuous 1 fun t ↦ by
    have hsq : ‖L₀ t‖ ^ 2 = ‖t‖ ^ 2 := by
      rw [← Complex.ofReal_inj, norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
      exact congrArg (fun r : ℝ ↦ (r : ℂ))
        (congrArg Complex.re (antiLift_inner f₁ hf₁ f₂ hf₂ t t))
    rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq, one_mul]

/-- Completed tensor product `f₁ ⊗̂ f₂` of bounded antilinear operators `f₁` and `f₂` preserving
conjugate inner products on `H₁` and `H₂`. -/
noncomputable def antiTensor (f₁ : H₁ →L⋆[ℂ] H₁) (hf₁ : ∀ x y, ⟪f₁ x, f₁ y⟫_ℂ = ⟪y, x⟫_ℂ)
    (f₂ : H₂ →L⋆[ℂ] H₂) (hf₂ : ∀ x y, ⟪f₂ x, f₂ y⟫_ℂ = ⟪y, x⟫_ℂ) :
    HilbertTensor ℂ H₁ H₂ →L⋆[ℂ] HilbertTensor ℂ H₁ H₂ :=
  (antiMap₀ f₁ hf₁ f₂ hf₂).completion

/-- Action of `VonNeumannAlgebra.antiTensor` on pure tensors. -/
@[simp] theorem antiTensor_tmul (f₁ : H₁ →L⋆[ℂ] H₁) (hf₁ : ∀ x y, ⟪f₁ x, f₁ y⟫_ℂ = ⟪y, x⟫_ℂ)
    (f₂ : H₂ →L⋆[ℂ] H₂) (hf₂ : ∀ x y, ⟪f₂ x, f₂ y⟫_ℂ = ⟪y, x⟫_ℂ) (x₁ : H₁) (x₂ : H₂) :
    antiTensor f₁ hf₁ f₂ hf₂ (HilbertTensor.tmul ℂ x₁ x₂) =
      HilbertTensor.tmul ℂ (f₁ x₁) (f₂ x₂) := by
  rw [HilbertTensor.tmul_def, HilbertTensor.tmul_def, antiTensor,
    ContinuousLinearMap.completion_apply_coe]
  rfl

/-- `VonNeumannAlgebra.antiTensor` reverses inner products on `HilbertTensor ℂ H₁ H₂`. -/
theorem antiTensor_inner (f₁ : H₁ →L⋆[ℂ] H₁) (hf₁ : ∀ x y, ⟪f₁ x, f₁ y⟫_ℂ = ⟪y, x⟫_ℂ)
    (f₂ : H₂ →L⋆[ℂ] H₂) (hf₂ : ∀ x y, ⟪f₂ x, f₂ y⟫_ℂ = ⟪y, x⟫_ℂ)
    (w z : HilbertTensor ℂ H₁ H₂) :
    ⟪antiTensor f₁ hf₁ f₂ hf₂ w, antiTensor f₁ hf₁ f₂ hf₂ z⟫_ℂ = ⟪z, w⟫_ℂ := by
  refine Completion.induction_on w
    (isClosed_eq ((antiTensor f₁ hf₁ f₂ hf₂).continuous.inner continuous_const)
      (continuous_const.inner continuous_id)) fun t₁ ↦ ?_
  refine Completion.induction_on z
    (isClosed_eq (continuous_const.inner (antiTensor f₁ hf₁ f₂ hf₂).continuous)
      (continuous_id.inner continuous_const)) fun t₂ ↦ ?_
  rw [antiTensor, ContinuousLinearMap.completion_apply_coe,
    ContinuousLinearMap.completion_apply_coe, Completion.inner_coe, Completion.inner_coe]
  exact antiLift_inner f₁ hf₁ f₂ hf₂ t₁ t₂

/-- `VonNeumannAlgebra.antiTensor` is involutive whenever both antilinear factors are
involutive. -/
theorem antiTensor_involutive (f₁ : H₁ →L⋆[ℂ] H₁) (hf₁ : ∀ x y, ⟪f₁ x, f₁ y⟫_ℂ = ⟪y, x⟫_ℂ)
    (hinv₁ : ∀ x, f₁ (f₁ x) = x) (f₂ : H₂ →L⋆[ℂ] H₂) (hf₂ : ∀ x y, ⟪f₂ x, f₂ y⟫_ℂ = ⟪y, x⟫_ℂ)
    (hinv₂ : ∀ y, f₂ (f₂ y) = y) (w : HilbertTensor ℂ H₁ H₂) :
    antiTensor f₁ hf₁ f₂ hf₂ (antiTensor f₁ hf₁ f₂ hf₂ w) = w := by
  let J := antiTensor f₁ hf₁ f₂ hf₂
  have hEq : (J.comp J : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂) =
      .id ℂ (HilbertTensor ℂ H₁ H₂) :=
    HilbertTensor.hom_ext fun x₁ x₂ ↦ by
      simp [J, antiTensor_tmul, hinv₁, hinv₂]
  exact DFunLike.congr_fun hEq w

/-- Conjugation `T ↦ J ∘ T ∘ J` of a bounded `ℂ`-linear operator `T` by a bounded antilinear
operator `J`, yielding a bounded `ℂ`-linear operator. -/
def conjAnti {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (J : E →L⋆[ℂ] E) (T : E →L[ℂ] E) : E →L[ℂ] E :=
  J.comp (T.comp J)

/-- Definitional unfolding of `VonNeumannAlgebra.conjAnti`. -/
theorem conjAnti_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (J : E →L⋆[ℂ] E) (T : E →L[ℂ] E) :
    conjAnti J T = J.comp (T.comp J) := by rfl

/-- Pointwise evaluation of `VonNeumannAlgebra.conjAnti`. -/
@[simp] theorem conjAnti_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (J : E →L⋆[ℂ] E) (T : E →L[ℂ] E) (x : E) :
    conjAnti J T x = J (T (J x)) := by rfl

/-- `VonNeumannAlgebra.conjAnti` is involutive when `J` is involutive. -/
theorem conjAnti_involutive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : E →L⋆[ℂ] E} (hinv : ∀ x, J (J x) = x) (T : E →L[ℂ] E) :
    conjAnti J (conjAnti J T) = T := by
  ext x; simp [conjAnti_apply, hinv]

/-- `VonNeumannAlgebra.conjAnti` preserves operator multiplication when `J` is involutive. -/
theorem conjAnti_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : E →L⋆[ℂ] E} (hinv : ∀ x, J (J x) = x) (S T : E →L[ℂ] E) :
    conjAnti J (S * T) = conjAnti J S * conjAnti J T := by
  ext x; simp [conjAnti_apply, mul_apply_eq_comp, hinv]

/-- `VonNeumannAlgebra.conjAnti` commutes with `star` when `J` is an antilinear isometric
involution on a Hilbert space. -/
theorem conjAnti_star {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {J : E →L⋆[ℂ] E} (hinv : ∀ x, J (J x) = x)
    (hinner : ∀ x y, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) (T : E →L[ℂ] E) :
    conjAnti J (star T) = star (conjAnti J T) := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
  calc ⟪u, conjAnti J (star T) v⟫_ℂ
      = ⟪J (J u), J ((star T) (J v))⟫_ℂ := by rw [hinv u, conjAnti_apply]
    _ = ⟪(star T) (J v), J u⟫_ℂ := hinner _ _
    _ = ⟪J v, T (J u)⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪J (T (J u)), J (J v)⟫_ℂ := (hinner _ _).symm
    _ = ⟪conjAnti J T u, v⟫_ℂ := by rw [hinv v, conjAnti_apply]
    _ = ⟪u, star (conjAnti J T) v⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- Conjugating an elementary tensor operator `HilbertTensor.mapL S₁ S₂` by `antiTensor f₁ _ f₂ _`
conjugates each factor separately. -/
theorem conjAnti_mapL (f₁ : H₁ →L⋆[ℂ] H₁) (hf₁ : ∀ x y, ⟪f₁ x, f₁ y⟫_ℂ = ⟪y, x⟫_ℂ)
    (f₂ : H₂ →L⋆[ℂ] H₂) (hf₂ : ∀ x y, ⟪f₂ x, f₂ y⟫_ℂ = ⟪y, x⟫_ℂ)
    (S₁ : H₁ →L[ℂ] H₁) (S₂ : H₂ →L[ℂ] H₂) :
    conjAnti (antiTensor f₁ hf₁ f₂ hf₂) (HilbertTensor.mapL S₁ S₂) =
      HilbertTensor.mapL (conjAnti f₁ S₁) (conjAnti f₂ S₂) := by
  exact HilbertTensor.hom_ext fun x₁ x₂ ↦ by simp [conjAnti_apply, antiTensor_tmul]

end AntiunitaryTensor

section ModularResolvent

private lemma sakai_selfAdjoint_props {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} {Ω : H}
    (hcyc : M.IsCyclicVector Ω) (hsep : M.IsSeparatingVector Ω)
    {b' : H →L[ℂ] H} (hb' : b' ∈ M.commutant) (hb'_sa : IsSelfAdjoint b') :
    let b : H →L[ℂ] H := (2⁻¹ : ℂ) • sakaiMap M Ω hcyc b'
    b ∈ M ∧ IsSelfAdjoint b ∧
      (2 : ℂ) • b Ω = opR M Ω (b' Ω) ∧
      (2 : ℂ) • (b' Ω - b Ω) = ((2 : H →L[ℂ] H) - opR M Ω) (b' Ω) ∧
      (2 : ℂ) • conjJ M Ω hcyc hsep (b Ω) = modT M Ω (b' Ω) ∧
      (∀ u ∈ M, ⟪b' Ω - b Ω, u Ω⟫_ℂ = ⟪Ω, u (b Ω)⟫_ℂ) := by
  intro b
  have hb_mem : b ∈ M := SMulMemClass.smul_mem _ (sakaiMap_mem hcyc hb')
  have hb_sa : IsSelfAdjoint b := by
    dsimp only [b]
    rw [isSelfAdjoint_iff, star_smul, ← sakaiMap_star hcyc hsep hb', hb'_sa.star_eq,
      Complex.star_def, map_inv₀, map_ofNat]
  have h2b : (2 : ℂ) • b Ω = opR M Ω (b' Ω) := by
    dsimp only [b]
    rw [smul_apply, smul_smul]
    norm_num
    exact sakaiMap_apply_vec hcyc hb'
  have h2sub : (2 : ℂ) • (b' Ω - b Ω) = ((2 : H →L[ℂ] H) - opR M Ω) (b' Ω) := by
    rw [smul_sub, h2b, sub_apply,
      show (2 : H →L[ℂ] H) (b' Ω) = (2 : ℂ) • b' Ω by
        rw [show (2 : H →L[ℂ] H) = 1 + 1 from one_add_one_eq_two.symm, add_apply,
          one_apply_eq_self, ← two_smul ℂ]]
  have h2J : (2 : ℂ) • conjJ M Ω hcyc hsep (b Ω) = modT M Ω (b' Ω) := by
    have hJM : conjJ M Ω hcyc hsep (modT M Ω (b' Ω)) = (2 : ℂ) • b Ω := by
      rw [conjJ_modT_apply hcyc hsep, opT_apply_mem_commutant hcyc hb', hb'_sa.star_eq,
        ofRealify_toRealify, h2b]
    have hinv := congrArg (conjJ M Ω hcyc hsep) hJM
    rw [conjJ_involutive hcyc hsep, map_smulₛₗ, map_ofNat] at hinv
    exact hinv.symm
  refine ⟨hb_mem, hb_sa, h2b, h2sub, h2J, fun u hu ↦ ?_⟩
  have hid := sakaiMap_identity hcyc hb' (star_mem hu)
  have hmul : (2⁻¹ : ℂ) * (⟪Ω, (sakaiMap M Ω hcyc b' * star u) Ω⟫_ℂ +
      ⟪Ω, (star u * sakaiMap M Ω hcyc b') Ω⟫_ℂ) =
      ⟪Ω, (b * star u) Ω⟫_ℂ + ⟪Ω, (star u * b) Ω⟫_ℂ := by
    dsimp only [b]
    simp only [smul_mul_assoc, mul_smul_comm, smul_apply, inner_smul_right]
    ring
  rw [hmul] at hid
  have hL : ⟪Ω, (star u * b') Ω⟫_ℂ = ⟪u Ω, b' Ω⟫_ℂ := by
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have hR1 : ⟪Ω, (b * star u) Ω⟫_ℂ = ⟪u (b Ω), Ω⟫_ℂ := by
    calc ⟪Ω, (b * star u) Ω⟫_ℂ
        = ⟪(star b) Ω, (star u) Ω⟫_ℂ := by
            rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
              ← ContinuousLinearMap.star_eq_adjoint]
      _ = ⟪b Ω, (star u) Ω⟫_ℂ := by rw [hb_sa.star_eq]
      _ = ⟪u (b Ω), Ω⟫_ℂ := by
            rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have hR2 : ⟪Ω, (star u * b) Ω⟫_ℂ = ⟪u Ω, b Ω⟫_ℂ := by
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  rw [hL, hR1, hR2] at hid
  have hsub : ⟪u Ω, b' Ω - b Ω⟫_ℂ = ⟪u (b Ω), Ω⟫_ℂ := by
    rw [inner_sub_right]; exact sub_eq_of_eq_add hid
  calc ⟪b' Ω - b Ω, u Ω⟫_ℂ
      = starRingEnd ℂ ⟪u Ω, b' Ω - b Ω⟫_ℂ := (inner_conj_symm _ _).symm
    _ = starRingEnd ℂ ⟪u (b Ω), Ω⟫_ℂ := by rw [hsub]
    _ = ⟪Ω, u (b Ω)⟫_ℂ := inner_conj_symm _ _

variable {H₁ : Type u₁} {H₂ : Type u₂}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Conjugation by the tensor product `J₁ ⊗̂ J₂` of the modular conjugations of `(M₁, Ω₁)` and
`(M₂, Ω₂)` maps `M₁.commutant.tensor M₂.commutant` bijectively onto `M₁.tensor M₂`. -/
theorem conjAnti_mem_tensor_iff {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂}
    {Ω₁ : H₁} {Ω₂ : H₂} (hcyc₁ : M₁.IsCyclicVector Ω₁) (hsep₁ : M₁.IsSeparatingVector Ω₁)
    (hcyc₂ : M₂.IsCyclicVector Ω₂) (hsep₂ : M₂.IsSeparatingVector Ω₂)
    (T : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂) :
    let J₁ := conjJ M₁ Ω₁ hcyc₁ hsep₁
    let J₂ := conjJ M₂ Ω₂ hcyc₂ hsep₂
    let J₁₂ := antiTensor J₁ (conjJ_inner hcyc₁ hsep₁) J₂ (conjJ_inner hcyc₂ hsep₂)
    T ∈ M₁.commutant.tensor M₂.commutant ↔ conjAnti J₁₂ T ∈ M₁.tensor M₂ := by
  intro J₁ J₂ J₁₂
  have hinv₁₂ : ∀ w, J₁₂ (J₁₂ w) = w :=
    antiTensor_involutive J₁ (conjJ_inner hcyc₁ hsep₁) (conjJ_involutive hcyc₁ hsep₁)
      J₂ (conjJ_inner hcyc₂ hsep₂) (conjJ_involutive hcyc₂ hsep₂)
  let G : Set (HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂) :=
    {S | ∃ a₁ ∈ M₁, ∃ a₂ ∈ M₂, HilbertTensor.mapL a₁ a₂ = S}
  let G' : Set (HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂) :=
    {S | ∃ a₁' ∈ M₁.commutant, ∃ a₂' ∈ M₂.commutant, HilbertTensor.mapL a₁' a₂' = S}
  have himg : conjAnti J₁₂ '' G = G' := by
    ext S
    constructor
    · rintro ⟨_, ⟨a₁, ha₁, a₂, ha₂, rfl⟩, rfl⟩
      rw [conjAnti_mapL]
      exact ⟨conjAnti J₁ a₁, (conjJ_mem_commutant_iff hcyc₁ hsep₁ a₁).mp ha₁,
        conjAnti J₂ a₂, (conjJ_mem_commutant_iff hcyc₂ hsep₂ a₂).mp ha₂, rfl⟩
    · rintro ⟨a₁', ha₁', a₂', ha₂', rfl⟩
      refine ⟨HilbertTensor.mapL (conjAnti J₁ a₁') (conjAnti J₂ a₂'), ?_, ?_⟩
      · refine ⟨conjAnti J₁ a₁', ?_, conjAnti J₂ a₂', ?_, rfl⟩
        · rw [conjJ_mem_commutant_iff hcyc₁ hsep₁, ← conjAnti_def,
            conjAnti_involutive (conjJ_involutive hcyc₁ hsep₁)]
          exact ha₁'
        · rw [conjJ_mem_commutant_iff hcyc₂ hsep₂, ← conjAnti_def,
            conjAnti_involutive (conjJ_involutive hcyc₂ hsep₂)]
          exact ha₂'
      · rw [conjAnti_mapL, conjAnti_involutive (conjJ_involutive hcyc₁ hsep₁),
          conjAnti_involutive (conjJ_involutive hcyc₂ hsep₂)]
  have hcent : ∀ (s : Set (HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂)) (X),
      X ∈ (conjAnti J₁₂ '' s).centralizer ↔ conjAnti J₁₂ X ∈ s.centralizer := by
    intro s X
    simp only [Set.mem_centralizer_iff, Set.forall_mem_image]
    refine ⟨fun h Y hY ↦ ?_, fun h Y hY ↦ ?_⟩
    · have h1 := congrArg (conjAnti J₁₂) (h hY)
      rwa [conjAnti_mul hinv₁₂, conjAnti_mul hinv₁₂, conjAnti_involutive hinv₁₂] at h1
    · have h1 := congrArg (conjAnti J₁₂) (h Y hY)
      rwa [conjAnti_mul hinv₁₂, conjAnti_mul hinv₁₂, conjAnti_involutive hinv₁₂] at h1
  have himg_cent : conjAnti J₁₂ '' G.centralizer = G'.centralizer := by
    rw [← himg]
    ext X
    rw [hcent]
    exact ⟨fun ⟨Y, hY, hYX⟩ ↦ by rwa [← hYX, conjAnti_involutive hinv₁₂],
      fun hX ↦ ⟨conjAnti J₁₂ X, hX, conjAnti_involutive hinv₁₂ X⟩⟩
  rw [← SetLike.mem_coe, ← SetLike.mem_coe, coe_tensor, coe_tensor]
  change T ∈ G'.centralizer.centralizer ↔ conjAnti J₁₂ T ∈ G.centralizer.centralizer
  rw [← himg_cent]
  exact hcent G.centralizer T

private lemma tensor_sakai_slice_identity {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂}
    {Ω₁ : H₁} {Ω₂ : H₂} {b₁' b₁ c₁ : H₁ →L[ℂ] H₁} {b₂' b₂ c₂ : H₂ →L[ℂ] H₂}
    (hb₁ : ∀ u₁ ∈ M₁, ⟪b₁' Ω₁ - b₁ Ω₁, u₁ Ω₁⟫_ℂ = ⟪Ω₁, u₁ (b₁ Ω₁)⟫_ℂ)
    (hb₂ : ∀ u₂ ∈ M₂, ⟪b₂' Ω₂ - b₂ Ω₂, u₂ Ω₂⟫_ℂ = ⟪Ω₂, u₂ (b₂ Ω₂)⟫_ℂ)
    (hc₁ : c₁ ∈ M₁) (hc₂ : c₂ ∈ M₂) {y : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂}
    (hy : y ∈ M₁.tensor M₂) :
    ⟪HilbertTensor.tmul ℂ (b₁' Ω₁ - b₁ Ω₁) (b₂' Ω₂ - b₂ Ω₂),
      y (HilbertTensor.tmul ℂ (c₁ Ω₁) (c₂ Ω₂))⟫_ℂ =
    ⟪HilbertTensor.tmul ℂ Ω₁ Ω₂,
      y (HilbertTensor.tmul ℂ (c₁ (b₁ Ω₁)) (c₂ (b₂ Ω₂)))⟫_ℂ := by
  let S₁ : H₁ →L[ℂ] H₁ := HilbertTensor.rightSlice (b₂' Ω₂ - b₂ Ω₂) (c₂ Ω₂) y
  have hS₁ : S₁ ∈ M₁ := rightSlice_mem_of_mem_tensor hy _ _
  let S₂ : H₂ →L[ℂ] H₂ := HilbertTensor.leftSlice Ω₁ (c₁ (b₁ Ω₁)) y
  have hS₂ : S₂ ∈ M₂ := leftSlice_mem_of_mem_tensor hy _ _
  have h1 := hb₁ (S₁ * c₁) (mul_mem hS₁ hc₁)
  have h2 := hb₂ (S₂ * c₂) (mul_mem hS₂ hc₂)
  simp only [S₁, S₂, mul_apply_eq_comp, HilbertTensor.inner_rightSlice_apply,
    HilbertTensor.inner_leftSlice_apply] at h1 h2
  exact h1.trans h2

private lemma clm_eq_zero_of_sa_commutant {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {M : VonNeumannAlgebra K} {Ω : K}
    (hsep : M.IsSeparatingVector Ω) (φ : K →L[ℂ] ℂ)
    (h : ∀ b' ∈ M.commutant, IsSelfAdjoint b' → φ (b' Ω) = 0) (u : K) : φ u = 0 := by
  have hall : ∀ b' ∈ M.commutant, φ (b' Ω) = 0 := fun b' hb' ↦ by
    obtain ⟨b₁, b₂, hb₁, hb₁_sa, hb₂, hb₂_sa, rfl, -⟩ := exists_sa_decomp hb'
    simp [h b₁ hb₁ hb₁_sa, h b₂ hb₂ hb₂_sa]
  have hd : u ∈ closure ((fun b' : K →L[ℂ] K ↦ b' Ω) '' (M.commutant : Set (K →L[ℂ] K))) := by
    rw [← M.commutant.coe_cyclicSubspace Ω,
      isCyclicVector_iff.mp (isSeparatingVector_iff_isCyclicVector_commutant.mp hsep)]
    trivial
  refine closure_minimal ?_ (isClosed_eq φ.continuous continuous_const) hd
  rintro _ ⟨b', hb', rfl⟩
  exact hall b' hb'

private lemma eq_zero_of_inner_sa_commutant {M₁ : VonNeumannAlgebra H₁}
    {M₂ : VonNeumannAlgebra H₂} {Ω₁ : H₁} {Ω₂ : H₂}
    (hsep₁ : M₁.IsSeparatingVector Ω₁) (hsep₂ : M₂.IsSeparatingVector Ω₂)
    {D : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂}
    (hsa : ∀ (b₁' c₁' : H₁ →L[ℂ] H₁) (b₂' c₂' : H₂ →L[ℂ] H₂),
      b₁' ∈ M₁.commutant → IsSelfAdjoint b₁' → c₁' ∈ M₁.commutant → IsSelfAdjoint c₁' →
      b₂' ∈ M₂.commutant → IsSelfAdjoint b₂' → c₂' ∈ M₂.commutant → IsSelfAdjoint c₂' →
      ⟪HilbertTensor.tmul ℂ (b₁' Ω₁) (b₂' Ω₂),
        D (HilbertTensor.tmul ℂ (c₁' Ω₁) (c₂' Ω₂))⟫_ℂ = 0) :
    D = 0 := by
  refine HilbertTensor.hom_ext fun v₁ v₂ ↦ HilbertTensor.ext_inner_tmul_left fun u₁ u₂ ↦ ?_
  rw [zero_apply, inner_zero_right]
  have step1 (b₁' : H₁ →L[ℂ] H₁) (b₂' c₂' : H₂ →L[ℂ] H₂)
      (hb₁' : b₁' ∈ M₁.commutant) (hb₁'_sa : IsSelfAdjoint b₁')
      (hb₂' : b₂' ∈ M₂.commutant) (hb₂'_sa : IsSelfAdjoint b₂')
      (hc₂' : c₂' ∈ M₂.commutant) (hc₂'_sa : IsSelfAdjoint c₂') :
      ⟪HilbertTensor.tmul ℂ (b₁' Ω₁) (b₂' Ω₂),
        D (HilbertTensor.tmul ℂ v₁ (c₂' Ω₂))⟫_ℂ = 0 := by
    have h := clm_eq_zero_of_sa_commutant hsep₁
      ((innerSL ℂ (HilbertTensor.tmul ℂ (b₁' Ω₁) (b₂' Ω₂))).comp
        (D.comp (HilbertTensor.tmulLeft ℂ (c₂' Ω₂))))
      (fun c₁' hc₁' hc₁'_sa ↦ by
        simpa using hsa b₁' c₁' b₂' c₂' hb₁' hb₁'_sa hc₁' hc₁'_sa hb₂' hb₂'_sa hc₂' hc₂'_sa) v₁
    simpa using h
  have step2 (b₁' : H₁ →L[ℂ] H₁) (b₂' : H₂ →L[ℂ] H₂)
      (hb₁' : b₁' ∈ M₁.commutant) (hb₁'_sa : IsSelfAdjoint b₁')
      (hb₂' : b₂' ∈ M₂.commutant) (hb₂'_sa : IsSelfAdjoint b₂') :
      ⟪HilbertTensor.tmul ℂ (b₁' Ω₁) (b₂' Ω₂), D (HilbertTensor.tmul ℂ v₁ v₂)⟫_ℂ = 0 := by
    have h := clm_eq_zero_of_sa_commutant hsep₂
      ((innerSL ℂ (HilbertTensor.tmul ℂ (b₁' Ω₁) (b₂' Ω₂))).comp
        (D.comp (HilbertTensor.tmulRight ℂ v₁)))
      (fun c₂' hc₂' hc₂'_sa ↦ by
        simpa using step1 b₁' b₂' c₂' hb₁' hb₁'_sa hb₂' hb₂'_sa hc₂' hc₂'_sa) v₂
    simpa using h
  have step3 (b₂' : H₂ →L[ℂ] H₂) (hb₂' : b₂' ∈ M₂.commutant) (hb₂'_sa : IsSelfAdjoint b₂') :
      ⟪HilbertTensor.tmul ℂ u₁ (b₂' Ω₂), D (HilbertTensor.tmul ℂ v₁ v₂)⟫_ℂ = 0 := by
    have hconj := clm_eq_zero_of_sa_commutant hsep₁
      ((innerSL ℂ (D (HilbertTensor.tmul ℂ v₁ v₂))).comp (HilbertTensor.tmulLeft ℂ (b₂' Ω₂)))
      (fun b₁' hb₁' hb₁'_sa ↦ by
        simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
          HilbertTensor.tmulLeft_apply]
        rw [← inner_conj_symm, step2 b₁' b₂' hb₁' hb₁'_sa hb₂' hb₂'_sa, map_zero]) u₁
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      HilbertTensor.tmulLeft_apply] at hconj
    rw [← inner_conj_symm, hconj, map_zero]
  have hconj := clm_eq_zero_of_sa_commutant hsep₂
    ((innerSL ℂ (D (HilbertTensor.tmul ℂ v₁ v₂))).comp (HilbertTensor.tmulRight ℂ u₁))
    (fun b₂' hb₂' hb₂'_sa ↦ by
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        HilbertTensor.tmulRight_apply]
      rw [← inner_conj_symm, step3 b₂' hb₂' hb₂'_sa, map_zero]) u₂
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    HilbertTensor.tmulRight_apply] at hconj
  rw [← inner_conj_symm, hconj, map_zero]

/-- **Sakai tensor resolvent operator identity:** if `Ω₁`, `Ω₂` are cyclic and separating for
`M₁`, `M₂` and `x ∈ M₁.tensor M₂` satisfies the Tomita resolvent inner-product identity for a
self-adjoint `a' ∈ (M₁.tensor M₂).commutant` at parameter `lam`, then `x` satisfies the factored
two-sided operator Lyapunov equation on `HilbertTensor ℂ H₁ H₂`. -/
theorem tensor_resolvent_operator_eq {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂}
    {Ω₁ : H₁} {Ω₂ : H₂} (hcyc₁ : M₁.IsCyclicVector Ω₁) (hsep₁ : M₁.IsSeparatingVector Ω₁)
    (hcyc₂ : M₂.IsCyclicVector Ω₂) (hsep₂ : M₂.IsSeparatingVector Ω₂)
    {a' x : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂}
    (ha' : a' ∈ (M₁.tensor M₂).commutant) (ha'_sa : IsSelfAdjoint a')
    (hx : x ∈ M₁.tensor M₂) {lam : ℝ}
    (hid : ∀ b ∈ M₁.tensor M₂,
      (lam : ℂ) * ⟪x (HilbertTensor.tmul ℂ Ω₁ Ω₂), (star b) (HilbertTensor.tmul ℂ Ω₁ Ω₂)⟫_ℂ +
        ((lam⁻¹ : ℝ) : ℂ) *
          ⟪b (HilbertTensor.tmul ℂ Ω₁ Ω₂), (star x) (HilbertTensor.tmul ℂ Ω₁ Ω₂)⟫_ℂ =
        ⟪b (HilbertTensor.tmul ℂ Ω₁ Ω₂), a' (HilbertTensor.tmul ℂ Ω₁ Ω₂)⟫_ℂ) :
    let R₁ := opR M₁ Ω₁
    let R₂ := opR M₂ Ω₂
    let J₁ := conjJ M₁ Ω₁ hcyc₁ hsep₁
    let J₂ := conjJ M₂ Ω₂ hcyc₂ hsep₂
    let J₁₂ := antiTensor J₁ (conjJ_inner hcyc₁ hsep₁) J₂ (conjJ_inner hcyc₂ hsep₂)
    HilbertTensor.mapL (modT M₁ Ω₁) (modT M₂ Ω₂) * conjAnti J₁₂ a' *
        HilbertTensor.mapL (modT M₁ Ω₁) (modT M₂ Ω₂) =
      (lam : ℂ) • (HilbertTensor.mapL R₁ R₂ * x *
          HilbertTensor.mapL ((2 : H₁ →L[ℂ] H₁) - R₁) ((2 : H₂ →L[ℂ] H₂) - R₂)) +
        ((lam⁻¹ : ℝ) : ℂ) •
          (HilbertTensor.mapL ((2 : H₁ →L[ℂ] H₁) - R₁) ((2 : H₂ →L[ℂ] H₂) - R₂) * x *
            HilbertTensor.mapL R₁ R₂) := by
  intro R₁ R₂ J₁ J₂ J₁₂
  let M := M₁.tensor M₂
  let Ω := HilbertTensor.tmul ℂ Ω₁ Ω₂
  let A := conjAnti J₁₂ a'
  let T₁₂ := HilbertTensor.mapL (modT M₁ Ω₁) (modT M₂ Ω₂)
  let R₁₂ := HilbertTensor.mapL R₁ R₂
  let Q₁₂ := HilbertTensor.mapL ((2 : H₁ →L[ℂ] H₁) - R₁) ((2 : H₂ →L[ℂ] H₂) - R₂)
  have hinv₁₂ : ∀ w, J₁₂ (J₁₂ w) = w :=
    antiTensor_involutive J₁ (conjJ_inner hcyc₁ hsep₁) (conjJ_involutive hcyc₁ hsep₁)
      J₂ (conjJ_inner hcyc₂ hsep₂) (conjJ_involutive hcyc₂ hsep₂)
  have hinner₁₂ : ∀ w z, ⟪J₁₂ w, J₁₂ z⟫_ℂ = ⟪z, w⟫_ℂ :=
    antiTensor_inner J₁ (conjJ_inner hcyc₁ hsep₁) J₂ (conjJ_inner hcyc₂ hsep₂)
  have hT₁₂_sa : IsSelfAdjoint T₁₂ := by
    rw [isSelfAdjoint_iff, HilbertTensor.star_mapL,
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (modT_nonneg M₁ Ω₁)).isSelfAdjoint.star_eq,
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (modT_nonneg M₂ Ω₂)).isSelfAdjoint.star_eq]
  have hR₁₂_sa : IsSelfAdjoint R₁₂ := by
    rw [isSelfAdjoint_iff, HilbertTensor.star_mapL,
      (isSelfAdjoint_opR M₁ Ω₁).star_eq, (isSelfAdjoint_opR M₂ Ω₂).star_eq]
  have hQ₁₂_sa : IsSelfAdjoint Q₁₂ := by
    have h2₁ : IsSelfAdjoint ((2 : H₁ →L[ℂ] H₁) - R₁) :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (two_sub_opR_nonneg M₁ Ω₁)).isSelfAdjoint
    have h2₂ : IsSelfAdjoint ((2 : H₂ →L[ℂ] H₂) - R₂) :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (two_sub_opR_nonneg M₂ Ω₂)).isSelfAdjoint
    rw [isSelfAdjoint_iff, HilbertTensor.star_mapL, h2₁.star_eq, h2₂.star_eq]
  have hA_sa : IsSelfAdjoint A := by
    rw [isSelfAdjoint_iff, ← conjAnti_star hinv₁₂ hinner₁₂, ha'_sa.star_eq]
  let LHS := T₁₂ * A * T₁₂
  let RHS_adj := (lam : ℂ) • (Q₁₂ * star x * R₁₂) + ((lam⁻¹ : ℝ) : ℂ) • (R₁₂ * star x * Q₁₂)
  have hAdj_eq : LHS = RHS_adj := by
    rw [← sub_eq_zero]
    refine eq_zero_of_inner_sa_commutant hsep₁ hsep₂
      fun b₁' c₁' b₂' c₂' hb₁' hb₁'_sa hc₁' hc₁'_sa hb₂' hb₂'_sa hc₂' hc₂'_sa ↦ ?_
    rw [sub_apply, inner_sub_right, sub_eq_zero]
    let b₁ : H₁ →L[ℂ] H₁ := (2⁻¹ : ℂ) • sakaiMap M₁ Ω₁ hcyc₁ b₁'
    let c₁ : H₁ →L[ℂ] H₁ := (2⁻¹ : ℂ) • sakaiMap M₁ Ω₁ hcyc₁ c₁'
    let b₂ : H₂ →L[ℂ] H₂ := (2⁻¹ : ℂ) • sakaiMap M₂ Ω₂ hcyc₂ b₂'
    let c₂ : H₂ →L[ℂ] H₂ := (2⁻¹ : ℂ) • sakaiMap M₂ Ω₂ hcyc₂ c₂'
    obtain ⟨hb₁_mem, hb₁_sa, h2b₁, h2sub₁, h2J₁, hsak_b₁⟩ :=
      sakai_selfAdjoint_props hcyc₁ hsep₁ hb₁' hb₁'_sa
    obtain ⟨hc₁_mem, hc₁_sa, h2c₁, h2sub₁', h2J₁', hsak_c₁⟩ :=
      sakai_selfAdjoint_props hcyc₁ hsep₁ hc₁' hc₁'_sa
    obtain ⟨hb₂_mem, hb₂_sa, h2b₂, h2sub₂, h2J₂, hsak_b₂⟩ :=
      sakai_selfAdjoint_props hcyc₂ hsep₂ hb₂' hb₂'_sa
    obtain ⟨hc₂_mem, hc₂_sa, h2c₂, h2sub₂', h2J₂', hsak_c₂⟩ :=
      sakai_selfAdjoint_props hcyc₂ hsep₂ hc₂' hc₂'_sa
    let b := HilbertTensor.mapL b₁ b₂
    let c := HilbertTensor.mapL c₁ c₂
    have hb_mem : b ∈ M := mapL_mem_tensor hb₁_mem hb₂_mem
    have hc_mem : c ∈ M := mapL_mem_tensor hc₁_mem hc₂_mem
    have hb_sa : IsSelfAdjoint b := by
      rw [isSelfAdjoint_iff, HilbertTensor.star_mapL, hb₁_sa.star_eq, hb₂_sa.star_eq]
    have hc_sa : IsSelfAdjoint c := by
      rw [isSelfAdjoint_iff, HilbertTensor.star_mapL, hc₁_sa.star_eq, hc₂_sa.star_eq]
    have hT_b : T₁₂ (HilbertTensor.tmul ℂ (b₁' Ω₁) (b₂' Ω₂)) = (4 : ℂ) • J₁₂ (b Ω) := by
      dsimp only [T₁₂, b, Ω, J₁₂]
      rw [HilbertTensor.mapL_tmul, ← h2J₁, ← h2J₂, HilbertTensor.smul_tmul',
        HilbertTensor.tmul_smul, smul_smul, HilbertTensor.mapL_tmul, antiTensor_tmul,
        show (2 : ℂ) * 2 = 4 by norm_num]
    have hT_c : T₁₂ (HilbertTensor.tmul ℂ (c₁' Ω₁) (c₂' Ω₂)) = (4 : ℂ) • J₁₂ (c Ω) := by
      dsimp only [T₁₂, c, Ω, J₁₂]
      rw [HilbertTensor.mapL_tmul, ← h2J₁', ← h2J₂', HilbertTensor.smul_tmul',
        HilbertTensor.tmul_smul, smul_smul, HilbertTensor.mapL_tmul, antiTensor_tmul,
        show (2 : ℂ) * 2 = 4 by norm_num]
    have hLHS : ⟪HilbertTensor.tmul ℂ (b₁' Ω₁) (b₂' Ω₂),
        LHS (HilbertTensor.tmul ℂ (c₁' Ω₁) (c₂' Ω₂))⟫_ℂ = (16 : ℂ) * ⟪(b * c) Ω, a' Ω⟫_ℂ := by
      dsimp only [LHS]
      rw [mul_apply_eq_comp, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, hT₁₂_sa.star_eq, hT_b, hT_c, map_smul,
        inner_smul_left, inner_smul_right, map_ofNat]
      have hJAJ : ⟪J₁₂ (b Ω), A (J₁₂ (c Ω))⟫_ℂ = ⟪(b * c) Ω, a' Ω⟫_ℂ := by
        rw [conjAnti_apply, hinv₁₂, hinner₁₂]
        have hcomm : a' (b Ω) = b (a' Ω) :=
          DFunLike.congr_fun ((mem_commutant_iff.mp ha' b hb_mem).symm) Ω
        calc ⟪a' (c Ω), b Ω⟫_ℂ
            = ⟪c Ω, (star a') (b Ω)⟫_ℂ := by
                rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
          _ = ⟪c Ω, a' (b Ω)⟫_ℂ := by rw [ha'_sa.star_eq]
          _ = ⟪c Ω, b (a' Ω)⟫_ℂ := by rw [hcomm]
          _ = ⟪(star b) (c Ω), a' Ω⟫_ℂ := by
                rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
          _ = ⟪(b * c) Ω, a' Ω⟫_ℂ := by rw [hb_sa.star_eq, mul_apply_eq_comp]
      rw [hJAJ]; ring
    have hcb_app : (c * b) Ω = HilbertTensor.tmul ℂ (c₁ (b₁ Ω₁)) (c₂ (b₂ Ω₂)) := by
      dsimp only [c, b, Ω]
      rw [← HilbertTensor.mapL_mul, HilbertTensor.mapL_tmul, mul_apply_eq_comp,
        mul_apply_eq_comp]
    have hbc_app : (b * c) Ω = HilbertTensor.tmul ℂ (b₁ (c₁ Ω₁)) (b₂ (c₂ Ω₂)) := by
      dsimp only [b, c, Ω]
      rw [← HilbertTensor.mapL_mul, HilbertTensor.mapL_tmul, mul_apply_eq_comp,
        mul_apply_eq_comp]
    have hterm1 : ⟪HilbertTensor.tmul ℂ (b₁' Ω₁ - b₁ Ω₁) (b₂' Ω₂ - b₂ Ω₂),
        (star x) (c Ω)⟫_ℂ = ⟪x Ω, (star (b * c)) Ω⟫_ℂ := by
      have hs := tensor_sakai_slice_identity hsak_b₁ hsak_b₂ hc₁_mem hc₂_mem (star_mem hx)
      dsimp only [c, Ω]
      rw [HilbertTensor.mapL_tmul, hs, ← hcb_app, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, star_mul, hb_sa.star_eq, hc_sa.star_eq]
    have hterm2 : ⟪b Ω,
        (star x) (HilbertTensor.tmul ℂ (c₁' Ω₁ - c₁ Ω₁) (c₂' Ω₂ - c₂ Ω₂))⟫_ℂ =
        ⟪(b * c) Ω, (star x) Ω⟫_ℂ := by
      have hs := tensor_sakai_slice_identity hsak_c₁ hsak_c₂ hb₁_mem hb₂_mem hx
      calc ⟪b Ω, (star x) (HilbertTensor.tmul ℂ (c₁' Ω₁ - c₁ Ω₁) (c₂' Ω₂ - c₂ Ω₂))⟫_ℂ
          = ⟪x (b Ω), HilbertTensor.tmul ℂ (c₁' Ω₁ - c₁ Ω₁) (c₂' Ω₂ - c₂ Ω₂)⟫_ℂ := by
              rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
        _ = starRingEnd ℂ
              ⟪HilbertTensor.tmul ℂ (c₁' Ω₁ - c₁ Ω₁) (c₂' Ω₂ - c₂ Ω₂), x (b Ω)⟫_ℂ :=
            (inner_conj_symm _ _).symm
        _ = starRingEnd ℂ ⟪Ω, x ((b * c) Ω)⟫_ℂ := by
              dsimp only [b, Ω]; rw [HilbertTensor.mapL_tmul, hs, hbc_app]
        _ = ⟪x ((b * c) Ω), Ω⟫_ℂ := inner_conj_symm _ _
        _ = ⟪(b * c) Ω, (star x) Ω⟫_ℂ := by
            rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    have hQ_b : Q₁₂ (HilbertTensor.tmul ℂ (b₁' Ω₁) (b₂' Ω₂)) =
        (4 : ℂ) • HilbertTensor.tmul ℂ (b₁' Ω₁ - b₁ Ω₁) (b₂' Ω₂ - b₂ Ω₂) := by
      dsimp only [Q₁₂]
      rw [HilbertTensor.mapL_tmul, ← h2sub₁, ← h2sub₂, HilbertTensor.smul_tmul',
        HilbertTensor.tmul_smul, smul_smul, show (2 : ℂ) * 2 = 4 by norm_num]
    have hQ_c : Q₁₂ (HilbertTensor.tmul ℂ (c₁' Ω₁) (c₂' Ω₂)) =
        (4 : ℂ) • HilbertTensor.tmul ℂ (c₁' Ω₁ - c₁ Ω₁) (c₂' Ω₂ - c₂ Ω₂) := by
      dsimp only [Q₁₂]
      rw [HilbertTensor.mapL_tmul, ← h2sub₁', ← h2sub₂', HilbertTensor.smul_tmul',
        HilbertTensor.tmul_smul, smul_smul, show (2 : ℂ) * 2 = 4 by norm_num]
    have hR_b : R₁₂ (HilbertTensor.tmul ℂ (b₁' Ω₁) (b₂' Ω₂)) = (4 : ℂ) • (b Ω) := by
      dsimp only [R₁₂, b, Ω]
      rw [HilbertTensor.mapL_tmul, ← h2b₁, ← h2b₂, HilbertTensor.smul_tmul',
        HilbertTensor.tmul_smul, smul_smul, HilbertTensor.mapL_tmul,
        show (2 : ℂ) * 2 = 4 by norm_num]
    have hR_c : R₁₂ (HilbertTensor.tmul ℂ (c₁' Ω₁) (c₂' Ω₂)) = (4 : ℂ) • (c Ω) := by
      dsimp only [R₁₂, c, Ω]
      rw [HilbertTensor.mapL_tmul, ← h2c₁, ← h2c₂, HilbertTensor.smul_tmul',
        HilbertTensor.tmul_smul, smul_smul, HilbertTensor.mapL_tmul,
        show (2 : ℂ) * 2 = 4 by norm_num]
    have hRHS : ⟪HilbertTensor.tmul ℂ (b₁' Ω₁) (b₂' Ω₂),
        RHS_adj (HilbertTensor.tmul ℂ (c₁' Ω₁) (c₂' Ω₂))⟫_ℂ =
        (16 : ℂ) * ((lam : ℂ) * ⟪x Ω, (star (b * c)) Ω⟫_ℂ +
          ((lam⁻¹ : ℝ) : ℂ) * ⟪(b * c) Ω, (star x) Ω⟫_ℂ) := by
      dsimp only [RHS_adj]
      rw [add_apply, smul_apply, smul_apply, inner_add_right, inner_smul_right, inner_smul_right]
      have ht1 : ⟪HilbertTensor.tmul ℂ (b₁' Ω₁) (b₂' Ω₂),
          (Q₁₂ * star x * R₁₂) (HilbertTensor.tmul ℂ (c₁' Ω₁) (c₂' Ω₂))⟫_ℂ =
          (16 : ℂ) * ⟪x Ω, (star (b * c)) Ω⟫_ℂ := by
        rw [mul_apply_eq_comp, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
          ← ContinuousLinearMap.star_eq_adjoint, hQ₁₂_sa.star_eq, hQ_b, hR_c, map_smul,
          inner_smul_left, inner_smul_right, map_ofNat, hterm1]
        ring
      have ht2 : ⟪HilbertTensor.tmul ℂ (b₁' Ω₁) (b₂' Ω₂),
          (R₁₂ * star x * Q₁₂) (HilbertTensor.tmul ℂ (c₁' Ω₁) (c₂' Ω₂))⟫_ℂ =
          (16 : ℂ) * ⟪(b * c) Ω, (star x) Ω⟫_ℂ := by
        rw [mul_apply_eq_comp, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
          ← ContinuousLinearMap.star_eq_adjoint, hR₁₂_sa.star_eq, hR_b, hQ_c, map_smul,
          inner_smul_left, inner_smul_right, map_ofNat, hterm2, mul_apply_eq_comp]
        ring
      rw [ht1, ht2]; ring
    rw [hLHS, hRHS, hid (b * c) (mul_mem hb_mem hc_mem)]
  have hstar := congrArg star hAdj_eq
  have hLHS_star : star LHS = LHS := by
    dsimp only [LHS]
    rw [star_mul, star_mul, hT₁₂_sa.star_eq, hA_sa.star_eq, mul_assoc]
  have hRHS_star : star RHS_adj =
      (lam : ℂ) • (R₁₂ * x * Q₁₂) + ((lam⁻¹ : ℝ) : ℂ) • (Q₁₂ * x * R₁₂) := by
    dsimp only [RHS_adj]
    rw [star_add, star_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_ofReal, star_mul, star_mul, star_mul, star_mul, star_star,
      hQ₁₂_sa.star_eq, hR₁₂_sa.star_eq, mul_assoc, mul_assoc]
  rw [hLHS_star, hRHS_star] at hstar
  exact hstar

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Joint continuity of the pure-tensor map `(x₁, x₂) ↦ HilbertTensor.tmul ℂ x₁ x₂`. -/
theorem continuous_tmul_uncurry :
    Continuous (fun p : H₁ × H₂ ↦ HilbertTensor.tmul ℂ p.1 p.2) := by
  have heq : (fun p : H₁ × H₂ ↦ HilbertTensor.tmul ℂ p.1 p.2) =
      fun p : H₁ × H₂ ↦
        ((TensorProduct.mkL ℂ H₁ H₂ p.1 p.2 : H₁ ⊗[ℂ] H₂) : HilbertTensor ℂ H₁ H₂) :=
    funext fun p ↦ HilbertTensor.tmul_def p.1 p.2
  rw [heq]
  exact (Completion.continuous_coe (H₁ ⊗[ℂ] H₂)).comp (TensorProduct.mkL ℂ H₁ H₂).continuous₂

/-- Isometric action of the tensor modular unitary group `U₁(t) ⊗̂ U₂(t)` on
`HilbertTensor ℂ H₁ H₂`. -/
theorem norm_mapL_modUnitary_apply {R₁ : H₁ →L[ℂ] H₁} (hR₁0 : 0 ≤ R₁) (hR₁2 : R₁ ≤ 2)
    (hR₁inj : Function.Injective R₁) (h2R₁inj : Function.Injective ((2 : H₁ →L[ℂ] H₁) - R₁))
    {R₂ : H₂ →L[ℂ] H₂} (hR₂0 : 0 ≤ R₂) (hR₂2 : R₂ ≤ 2)
    (hR₂inj : Function.Injective R₂) (h2R₂inj : Function.Injective ((2 : H₂ →L[ℂ] H₂) - R₂))
    (t : ℝ) (w : HilbertTensor ℂ H₁ H₂) :
    ‖HilbertTensor.mapL (modUnitary R₁ hR₁0 hR₁2 hR₁inj h2R₁inj t)
        (modUnitary R₂ hR₂0 hR₂2 hR₂inj h2R₂inj t) w‖ = ‖w‖ := by
  let U := HilbertTensor.mapL (modUnitary R₁ hR₁0 hR₁2 hR₁inj h2R₁inj t)
    (modUnitary R₂ hR₂0 hR₂2 hR₂inj h2R₂inj t)
  have hst : star U * U = 1 := by
    dsimp only [U]
    rw [HilbertTensor.star_mapL, star_modUnitary, star_modUnitary, ← HilbertTensor.mapL_mul,
      ← modUnitary_add, ← modUnitary_add, neg_add_cancel, modUnitary_zero, modUnitary_zero,
      HilbertTensor.mapL_one_one]
  have hsq : ‖U w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [← Complex.ofReal_inj, norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
      ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      ← mul_apply_eq_comp, hst, one_apply_eq_self]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Strong continuity of `t ↦ HilbertTensor.mapL (modUnitary R₁ ... t) (modUnitary R₂ ... t) w`
on `HilbertTensor ℂ H₁ H₂`. -/
theorem continuous_mapL_modUnitary_apply {R₁ : H₁ →L[ℂ] H₁} (hR₁0 : 0 ≤ R₁)
    (hR₁2 : R₁ ≤ 2) (hR₁inj : Function.Injective R₁)
    (h2R₁inj : Function.Injective ((2 : H₁ →L[ℂ] H₁) - R₁))
    {R₂ : H₂ →L[ℂ] H₂} (hR₂0 : 0 ≤ R₂) (hR₂2 : R₂ ≤ 2)
    (hR₂inj : Function.Injective R₂) (h2R₂inj : Function.Injective ((2 : H₂ →L[ℂ] H₂) - R₂))
    (w : HilbertTensor ℂ H₁ H₂) :
    Continuous (fun t : ℝ ↦
      HilbertTensor.mapL (modUnitary R₁ hR₁0 hR₁2 hR₁inj h2R₁inj t)
        (modUnitary R₂ hR₂0 hR₂2 hR₂inj h2R₂inj t) w) := by
  let U := fun t : ℝ ↦ HilbertTensor.mapL (modUnitary R₁ hR₁0 hR₁2 hR₁inj h2R₁inj t)
    (modUnitary R₂ hR₂0 hR₂2 hR₂inj h2R₂inj t)
  have hnorm (t : ℝ) (z : HilbertTensor ℂ H₁ H₂) : ‖U t z‖ = ‖z‖ :=
    norm_mapL_modUnitary_apply hR₁0 hR₁2 hR₁inj h2R₁inj hR₂0 hR₂2 hR₂inj h2R₂inj t z
  let S : Submodule ℂ (HilbertTensor ℂ H₁ H₂) :=
    { carrier := {z | Continuous (fun t : ℝ ↦ U t z)}
      zero_mem' := by
        change Continuous (fun t : ℝ ↦ U t 0); simp only [map_zero]; exact continuous_const
      add_mem' := fun {a b} ha hb ↦ by
        change Continuous (fun t : ℝ ↦ U t (a + b))
        simp only [map_add]; exact ha.add hb
      smul_mem' := fun c {a} ha ↦ by
        change Continuous (fun t : ℝ ↦ U t (c • a))
        simp only [map_smul]; exact ha.const_smul c }
  have hS_closed : IsClosed (S : Set (HilbertTensor ℂ H₁ H₂)) := by
    rw [isClosed_iff_nhds]
    intro z hz
    change Continuous (fun t : ℝ ↦ U t z)
    rw [Metric.continuous_iff]
    intro t₀ ε hε
    obtain ⟨p, hp_ball, hpS⟩ := hz (Metric.ball z (ε / 3))
      (Metric.ball_mem_nhds z (by positivity))
    have hzp : ‖z - p‖ < ε / 3 := by simpa [dist_eq_norm, norm_sub_rev] using hp_ball
    obtain ⟨δ, hδ, hpt⟩ := Metric.continuous_iff.mp hpS t₀ (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    rw [dist_eq_norm]
    have hsplit : U t z - U t₀ z = U t (z - p) + (U t p - U t₀ p) - U t₀ (z - p) := by
      simp only [map_sub]; abel
    rw [hsplit]
    have h1 : ‖U t (z - p)‖ < ε / 3 := by rwa [hnorm]
    have h2 : ‖U t p - U t₀ p‖ < ε / 3 := by simpa [dist_eq_norm] using hpt t ht
    have h3 : ‖U t₀ (z - p)‖ < ε / 3 := by rwa [hnorm]
    calc ‖U t (z - p) + (U t p - U t₀ p) - U t₀ (z - p)‖
        ≤ ‖U t (z - p) + (U t p - U t₀ p)‖ + ‖U t₀ (z - p)‖ := norm_sub_le _ _
      _ ≤ ‖U t (z - p)‖ + ‖U t p - U t₀ p‖ + ‖U t₀ (z - p)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  have hspan : Submodule.span ℂ
      {z : HilbertTensor ℂ H₁ H₂ |
        ∃ (x₁ : H₁) (x₂ : H₂), HilbertTensor.tmul ℂ x₁ x₂ = z} ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x₁, x₂, rfl⟩
    change Continuous (fun t : ℝ ↦ U t (HilbertTensor.tmul ℂ x₁ x₂))
    have heq : (fun t : ℝ ↦ U t (HilbertTensor.tmul ℂ x₁ x₂)) =
        fun t : ℝ ↦ HilbertTensor.tmul ℂ (modUnitary R₁ hR₁0 hR₁2 hR₁inj h2R₁inj t x₁)
          (modUnitary R₂ hR₂0 hR₂2 hR₂inj h2R₂inj t x₂) :=
      funext fun t ↦ HilbertTensor.mapL_tmul _ _ _ _
    rw [heq]
    exact continuous_tmul_uncurry.comp
      ((continuous_modUnitary_apply hR₁0 hR₁2 hR₁inj h2R₁inj x₁).prodMk
        (continuous_modUnitary_apply hR₂0 hR₂2 hR₂inj h2R₂inj x₂))
  have htop : S = ⊤ := top_unique <| HilbertTensor.topologicalClosure_span_tmul.symm.trans_le <|
    (Submodule.topologicalClosure_mono hspan).trans_eq <|
      SetLike.ext' (by rw [Submodule.topologicalClosure_coe, hS_closed.closure_eq])
  exact (eq_top_iff.mp htop) trivial

/-- Bochner integrability and `2⁻¹ * ‖A‖ * ‖u‖ * ‖v‖` norm bound for the scalar Fourier-weighted
modular integrand against `(2 cosh(π t))⁻¹`. -/
theorem fourierModIntegrand_integrable {R₁ : H₁ →L[ℂ] H₁} (hR₁0 : 0 ≤ R₁)
    (hR₁2 : R₁ ≤ 2) (hR₁inj : Function.Injective R₁)
    (h2R₁inj : Function.Injective ((2 : H₁ →L[ℂ] H₁) - R₁))
    {R₂ : H₂ →L[ℂ] H₂} (hR₂0 : 0 ≤ R₂) (hR₂2 : R₂ ≤ 2)
    (hR₂inj : Function.Injective R₂) (h2R₂inj : Function.Injective ((2 : H₂ →L[ℂ] H₂) - R₂))
    (s : ℝ) (A : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂)
    (u v : HilbertTensor ℂ H₁ H₂) :
    let U₁₂ := fun t : ℝ ↦ HilbertTensor.mapL (modUnitary R₁ hR₁0 hR₁2 hR₁inj h2R₁inj t)
      (modUnitary R₂ hR₂0 hR₂2 hR₂inj h2R₂inj t)
    Integrable (fun t : ℝ ↦ Complex.exp (((-2 * Real.pi * (t * s) : ℝ) : ℂ) * Complex.I) *
      (((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) * ⟪u, U₁₂ t (A (U₁₂ (-t) v))⟫_ℂ)) ∧
    ‖∫ t : ℝ, Complex.exp (((-2 * Real.pi * (t * s) : ℝ) : ℂ) * Complex.I) *
      (((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) * ⟪u, U₁₂ t (A (U₁₂ (-t) v))⟫_ℂ)‖ ≤
      2⁻¹ * ‖A‖ * ‖u‖ * ‖v‖ := by
  intro U₁₂
  have hinner_cont : Continuous (fun t : ℝ ↦ ⟪u, U₁₂ t (A (U₁₂ (-t) v))⟫_ℂ) := by
    have heq : (fun t : ℝ ↦ ⟪u, U₁₂ t (A (U₁₂ (-t) v))⟫_ℂ) =
        fun t : ℝ ↦ ⟪U₁₂ (-t) u, A (U₁₂ (-t) v)⟫_ℂ := funext fun t ↦ by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        HilbertTensor.star_mapL, star_modUnitary, star_modUnitary]
    rw [heq]
    exact ((continuous_mapL_modUnitary_apply hR₁0 hR₁2 hR₁inj h2R₁inj
      hR₂0 hR₂2 hR₂inj h2R₂inj u).comp continuous_neg).inner
      (A.continuous.comp ((continuous_mapL_modUnitary_apply hR₁0 hR₁2 hR₁inj h2R₁inj
        hR₂0 hR₂2 hR₂inj h2R₂inj v).comp continuous_neg))
  have hcont : Continuous (fun t : ℝ ↦
      Complex.exp (((-2 * Real.pi * (t * s) : ℝ) : ℂ) * Complex.I) *
        (((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) * ⟪u, U₁₂ t (A (U₁₂ (-t) v))⟫_ℂ)) :=
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_id.mul continuous_const))).mul continuous_const)).mul
      (continuous_inv_two_cosh_complex.mul hinner_cont)
  have hbd (t : ℝ) : ‖Complex.exp (((-2 * Real.pi * (t * s) : ℝ) : ℂ) * Complex.I) *
      (((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) * ⟪u, U₁₂ t (A (U₁₂ (-t) v))⟫_ℂ)‖ ≤
      (2 * Real.cosh (Real.pi * t))⁻¹ * (‖u‖ * ‖A‖ * ‖v‖) := by
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_inv_two_cosh_complex]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖⟪u, U₁₂ t (A (U₁₂ (-t) v))⟫_ℂ‖
        ≤ ‖u‖ * ‖U₁₂ t (A (U₁₂ (-t) v))‖ := norm_inner_le_norm _ _
      _ = ‖u‖ * ‖A (U₁₂ (-t) v)‖ := by
          rw [norm_mapL_modUnitary_apply hR₁0 hR₁2 hR₁inj h2R₁inj hR₂0 hR₂2 hR₂inj h2R₂inj]
      _ ≤ ‖u‖ * (‖A‖ * ‖U₁₂ (-t) v‖) :=
          mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg u)
      _ = ‖u‖ * ‖A‖ * ‖v‖ := by
          rw [norm_mapL_modUnitary_apply hR₁0 hR₁2 hR₁inj h2R₁inj
            hR₂0 hR₂2 hR₂inj h2R₂inj]; ring
  have hint : Integrable (fun t : ℝ ↦
      Complex.exp (((-2 * Real.pi * (t * s) : ℝ) : ℂ) * Complex.I) *
        (((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) * ⟪u, U₁₂ t (A (U₁₂ (-t) v))⟫_ℂ)) :=
    (integrable_inv_two_mul_cosh_pi.mul_const (‖u‖ * ‖A‖ * ‖v‖)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall hbd)
  refine ⟨hint, ?_⟩
  calc ‖∫ t : ℝ, Complex.exp (((-2 * Real.pi * (t * s) : ℝ) : ℂ) * Complex.I) *
          (((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) * ⟪u, U₁₂ t (A (U₁₂ (-t) v))⟫_ℂ)‖
      ≤ ∫ t : ℝ, (2 * Real.cosh (Real.pi * t))⁻¹ * (‖u‖ * ‖A‖ * ‖v‖) :=
        norm_integral_le_of_norm_le (integrable_inv_two_mul_cosh_pi.mul_const _)
          (Filter.Eventually.of_forall hbd)
    _ = (∫ t : ℝ, (2 * Real.cosh (Real.pi * t))⁻¹) * (‖u‖ * ‖A‖ * ‖v‖) :=
        integral_mul_const _ _
    _ = 2⁻¹ * ‖A‖ * ‖u‖ * ‖v‖ := by rw [integral_inv_two_mul_cosh_pi]; ring

private noncomputable def weakFourierModFunctional {R₁ : H₁ →L[ℂ] H₁} (hR₁0 : 0 ≤ R₁)
    (hR₁2 : R₁ ≤ 2) (hR₁inj : Function.Injective R₁)
    (h2R₁inj : Function.Injective ((2 : H₁ →L[ℂ] H₁) - R₁))
    {R₂ : H₂ →L[ℂ] H₂} (hR₂0 : 0 ≤ R₂) (hR₂2 : R₂ ≤ 2)
    (hR₂inj : Function.Injective R₂) (h2R₂inj : Function.Injective ((2 : H₂ →L[ℂ] H₂) - R₂))
    (s : ℝ) (A : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂)
    (v : HilbertTensor ℂ H₁ H₂) : StrongDual ℂ (HilbertTensor ℂ H₁ H₂) :=
  let U₁₂ := fun t : ℝ ↦ HilbertTensor.mapL (modUnitary R₁ hR₁0 hR₁2 hR₁inj h2R₁inj t)
    (modUnitary R₂ hR₂0 hR₂2 hR₂inj h2R₂inj t)
  let f (u v : HilbertTensor ℂ H₁ H₂) (t : ℝ) : ℂ :=
    Complex.exp (((-2 * Real.pi * (t * s) : ℝ) : ℂ) * Complex.I) *
      (((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) * ⟪u, U₁₂ t (A (U₁₂ (-t) v))⟫_ℂ)
  LinearMap.mkContinuous
    { toFun := fun u ↦ starRingEnd ℂ (∫ t : ℝ, f u v t)
      map_add' := fun u₁ u₂ ↦ by
        have hadd : (fun t ↦ f (u₁ + u₂) v t) = fun t ↦ f u₁ v t + f u₂ v t := by
          ext t; simp only [f, inner_add_left, mul_add]
        rw [hadd, integral_add (fourierModIntegrand_integrable hR₁0 hR₁2 hR₁inj h2R₁inj
            hR₂0 hR₂2 hR₂inj h2R₂inj s A u₁ v).1
          (fourierModIntegrand_integrable hR₁0 hR₁2 hR₁inj h2R₁inj
            hR₂0 hR₂2 hR₂inj h2R₂inj s A u₂ v).1, map_add]
      map_smul' := fun c u ↦ by
        have hsm : (fun t ↦ f (c • u) v t) = fun t ↦ (starRingEnd ℂ c) * f u v t := by
          ext t; simp only [f, inner_smul_left]; ring
        rw [hsm, integral_const_mul, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
        simp }
    (2⁻¹ * ‖A‖ * ‖v‖) fun u ↦ by
      change ‖starRingEnd ℂ (∫ t : ℝ, f u v t)‖ ≤ 2⁻¹ * ‖A‖ * ‖v‖ * ‖u‖
      rw [RCLike.norm_conj]
      calc ‖∫ t : ℝ, f u v t‖ ≤ 2⁻¹ * ‖A‖ * ‖u‖ * ‖v‖ :=
            (fourierModIntegrand_integrable hR₁0 hR₁2 hR₁inj h2R₁inj
              hR₂0 hR₂2 hR₂inj h2R₂inj s A u v).2
        _ = 2⁻¹ * ‖A‖ * ‖v‖ * ‖u‖ := by ring

private lemma weakFourierModFunctional_apply {R₁ : H₁ →L[ℂ] H₁} (hR₁0 : 0 ≤ R₁)
    (hR₁2 : R₁ ≤ 2) (hR₁inj : Function.Injective R₁)
    (h2R₁inj : Function.Injective ((2 : H₁ →L[ℂ] H₁) - R₁))
    {R₂ : H₂ →L[ℂ] H₂} (hR₂0 : 0 ≤ R₂) (hR₂2 : R₂ ≤ 2)
    (hR₂inj : Function.Injective R₂) (h2R₂inj : Function.Injective ((2 : H₂ →L[ℂ] H₂) - R₂))
    (s : ℝ) (A : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂)
    (u v : HilbertTensor ℂ H₁ H₂) :
    weakFourierModFunctional hR₁0 hR₁2 hR₁inj h2R₁inj hR₂0 hR₂2 hR₂inj h2R₂inj s A v u =
      starRingEnd ℂ (∫ t : ℝ, Complex.exp (((-2 * Real.pi * (t * s) : ℝ) : ℂ) * Complex.I) *
        (((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) *
          ⟪u, HilbertTensor.mapL (modUnitary R₁ hR₁0 hR₁2 hR₁inj h2R₁inj t)
            (modUnitary R₂ hR₂0 hR₂2 hR₂inj h2R₂inj t)
            (A (HilbertTensor.mapL (modUnitary R₁ hR₁0 hR₁2 hR₁inj h2R₁inj (-t))
              (modUnitary R₂ hR₂0 hR₂2 hR₂inj h2R₂inj (-t)) v))⟫_ℂ)) := rfl

/-- Weak operator integral `∫_ℝ e^{-2π i t s} (2 cosh(π t))⁻¹ U₁₂(t) A U₁₂(-t) dt` along the
tensor modular unitary group on `HilbertTensor ℂ H₁ H₂`, constructed via Riesz representation. -/
noncomputable def weakFourierModIntegral {R₁ : H₁ →L[ℂ] H₁} (hR₁0 : 0 ≤ R₁)
    (hR₁2 : R₁ ≤ 2) (hR₁inj : Function.Injective R₁)
    (h2R₁inj : Function.Injective ((2 : H₁ →L[ℂ] H₁) - R₁))
    {R₂ : H₂ →L[ℂ] H₂} (hR₂0 : 0 ≤ R₂) (hR₂2 : R₂ ≤ 2)
    (hR₂inj : Function.Injective R₂) (h2R₂inj : Function.Injective ((2 : H₂ →L[ℂ] H₂) - R₂))
    (s : ℝ) (A : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂) :
    HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂ :=
  let U₁₂ := fun t : ℝ ↦ HilbertTensor.mapL (modUnitary R₁ hR₁0 hR₁2 hR₁inj h2R₁inj t)
    (modUnitary R₂ hR₂0 hR₂2 hR₂inj h2R₂inj t)
  let f (u v : HilbertTensor ℂ H₁ H₂) (t : ℝ) : ℂ :=
    Complex.exp (((-2 * Real.pi * (t * s) : ℝ) : ℂ) * Complex.I) *
      (((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) * ⟪u, U₁₂ t (A (U₁₂ (-t) v))⟫_ℂ)
  let func := weakFourierModFunctional hR₁0 hR₁2 hR₁inj h2R₁inj hR₂0 hR₂2 hR₂inj h2R₂inj s A
  let mapVec (v : HilbertTensor ℂ H₁ H₂) : HilbertTensor ℂ H₁ H₂ :=
    (InnerProductSpace.toDual ℂ (HilbertTensor ℂ H₁ H₂)).symm (func v)
  have hinner_mapVec (u v : HilbertTensor ℂ H₁ H₂) : ⟪u, mapVec v⟫_ℂ = ∫ t : ℝ, f u v t := by
    have h1 : ⟪mapVec v, u⟫_ℂ = func v u := by
      change (InnerProductSpace.toDual ℂ _) (mapVec v) u = _; simp [mapVec]
    rw [← inner_conj_symm, h1, weakFourierModFunctional_apply]; exact starRingEnd_self_apply _
  LinearMap.mkContinuous
    { toFun := mapVec
      map_add' := fun v₁ v₂ ↦ ext_inner_left ℂ fun u ↦ by
        rw [inner_add_right, hinner_mapVec, hinner_mapVec, hinner_mapVec]
        have hadd : (fun t ↦ f u (v₁ + v₂) t) = fun t ↦ f u v₁ t + f u v₂ t := by
          ext t; simp only [f, map_add, inner_add_right, mul_add]
        rw [hadd, integral_add (fourierModIntegrand_integrable hR₁0 hR₁2 hR₁inj h2R₁inj
            hR₂0 hR₂2 hR₂inj h2R₂inj s A u v₁).1
          (fourierModIntegrand_integrable hR₁0 hR₁2 hR₁inj h2R₁inj
            hR₂0 hR₂2 hR₂inj h2R₂inj s A u v₂).1]
      map_smul' := fun c v ↦ ext_inner_left ℂ fun u ↦ by
        rw [RingHom.id_apply, inner_smul_right, hinner_mapVec, hinner_mapVec]
        have hsm : (fun t ↦ f u (c • v) t) = fun t ↦ c * f u v t := by
          ext t; simp only [f, map_smul, inner_smul_right]; ring
        rw [hsm, integral_const_mul] }
    (2⁻¹ * ‖A‖) fun v ↦ by
      change ‖mapVec v‖ ≤ 2⁻¹ * ‖A‖ * ‖v‖
      rw [show ‖mapVec v‖ = ‖func v‖ from (InnerProductSpace.toDual ℂ _).symm.norm_map _]
      exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ by
        change ‖func v u‖ ≤ 2⁻¹ * ‖A‖ * ‖v‖ * ‖u‖
        rw [weakFourierModFunctional_apply, RCLike.norm_conj]
        calc ‖∫ t : ℝ, f u v t‖ ≤ 2⁻¹ * ‖A‖ * ‖u‖ * ‖v‖ :=
              (fourierModIntegrand_integrable hR₁0 hR₁2 hR₁inj h2R₁inj
                hR₂0 hR₂2 hR₂inj h2R₂inj s A u v).2
          _ = 2⁻¹ * ‖A‖ * ‖v‖ * ‖u‖ := by ring

/-- Inner-product characterization of `VonNeumannAlgebra.weakFourierModIntegral`. -/
theorem inner_weakFourierModIntegral_apply {R₁ : H₁ →L[ℂ] H₁} (hR₁0 : 0 ≤ R₁)
    (hR₁2 : R₁ ≤ 2) (hR₁inj : Function.Injective R₁)
    (h2R₁inj : Function.Injective ((2 : H₁ →L[ℂ] H₁) - R₁))
    {R₂ : H₂ →L[ℂ] H₂} (hR₂0 : 0 ≤ R₂) (hR₂2 : R₂ ≤ 2)
    (hR₂inj : Function.Injective R₂) (h2R₂inj : Function.Injective ((2 : H₂ →L[ℂ] H₂) - R₂))
    (s : ℝ) (A : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂)
    (u v : HilbertTensor ℂ H₁ H₂) :
    ⟪u, weakFourierModIntegral hR₁0 hR₁2 hR₁inj h2R₁inj hR₂0 hR₂2 hR₂inj h2R₂inj s A v⟫_ℂ =
      ∫ t : ℝ, Complex.exp (((-2 * Real.pi * (t * s) : ℝ) : ℂ) * Complex.I) *
        (((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) *
          ⟪u, HilbertTensor.mapL (modUnitary R₁ hR₁0 hR₁2 hR₁inj h2R₁inj t)
            (modUnitary R₂ hR₂0 hR₂2 hR₂inj h2R₂inj t)
            (A (HilbertTensor.mapL (modUnitary R₁ hR₁0 hR₁2 hR₁inj h2R₁inj (-t))
              (modUnitary R₂ hR₂0 hR₂2 hR₂inj h2R₂inj (-t)) v))⟫_ℂ) := by
  have h1 :
      ⟪weakFourierModIntegral hR₁0 hR₁2 hR₁inj h2R₁inj hR₂0 hR₂2 hR₂inj h2R₂inj s A v, u⟫_ℂ =
        weakFourierModFunctional hR₁0 hR₁2 hR₁inj h2R₁inj hR₂0 hR₂2 hR₂inj h2R₂inj s A v u := by
    change (InnerProductSpace.toDual ℂ (HilbertTensor ℂ H₁ H₂))
      ((InnerProductSpace.toDual ℂ (HilbertTensor ℂ H₁ H₂)).symm
        (weakFourierModFunctional hR₁0 hR₁2 hR₁inj h2R₁inj hR₂0 hR₂2 hR₂inj h2R₂inj s A v)) u = _
    rw [(InnerProductSpace.toDual ℂ (HilbertTensor ℂ H₁ H₂)).apply_symm_apply]
  rw [← inner_conj_symm, h1, weakFourierModFunctional_apply, starRingEnd_self_apply]

end ModularResolvent

end VonNeumannAlgebra

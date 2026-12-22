/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.Disk
public import PaperLib.Analysis.OperatorDilation.MonotoneLimit
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Intertwining

/-!
# Characteristic Functions of Hilbert-Space Contractions

This module develops single-operator Sz.-Nagy–Foias characteristic function theory on Hilbert
spaces, together with pure contractivity, unitary operators between distinct Hilbert spaces, the
extended inverse operator norm, and the infimal disk sequence `deltaSeq`:

1. **Pure contractivity, two-space unitaries, `invOpNorm`, and `deltaSeq`**:
   `ContinuousLinearMap.IsPurelyContractive`, `ContinuousLinearMap.IsUnitaryOp`,
   `ContinuousLinearMap.invOpNorm` (returning `⊤` for non-invertible operators), and
   `ContinuousLinearMap.deltaSeq`.
2. **Single-contraction defect operator and defect space**:
   `T.contractionDefect = (1 - T† ∘L T).posSqrt` and
   `T.contractionDefectSpace = T.contractionDefect.range.topologicalClosure`, intertwining
   `T ∘L D_T = D_{T†} ∘L T`, invariance `T(𝒟_T) ⊆ 𝒟_{T†}`, and nontriviality for non-unitary
   invertible contractions.
3. **Sz.-Nagy–Foias characteristic function**:
   `ContinuousLinearMap.characteristicFunRaw` and `ContinuousLinearMap.characteristicFun` on
   `OnePoint ℂ`, fundamental metric identities, pure contractivity on `openUnitDisk`, unitarity on
   `unitCircleSet \ E`, holomorphicity on `(E : Set (OnePoint ℂ))ᶜ`, and the negative-power lower
   bound `(deltaSeq T.characteristicFun n)⁻¹ ≤ 2 * ‖(Ring.inverse T) ^ n‖ₑ + 1`.
4. **Benchmark witness**:
   for scalar contractions `T = r • 1` (`0 < r < 1`) on `ℂ`, the characteristic function coincides
   with the Blaschke factor `z ↦ (z - r) / (1 - r * z)`.

## Main declarations

* `ContinuousLinearMap.IsPurelyContractive`, `ContinuousLinearMap.IsUnitaryOp`,
  `ContinuousLinearMap.invOpNorm`, `ContinuousLinearMap.deltaSeq`.
* `ContinuousLinearMap.contractionDefect`, `ContinuousLinearMap.contractionDefectSpace`,
  `ContinuousLinearMap.comp_contractionDefect`,
  `ContinuousLinearMap.mapsTo_contractionDefectSpace`,
  `ContinuousLinearMap.nontrivial_contractionDefectSpace_of_not_mem_unitary`.
* `ContinuousLinearMap.characteristicFunRaw`, `ContinuousLinearMap.characteristicFun`,
  `ContinuousLinearMap.coe_characteristicFun_apply`,
  `ContinuousLinearMap.one_sub_adjoint_characteristicFun_comp`,
  `ContinuousLinearMap.one_sub_characteristicFun_comp_adjoint`,
  `ContinuousLinearMap.isUnit_one_sub_smul_adjoint_of_notMem`,
  `ContinuousLinearMap.isUnit_of_spectrum_subset_unitCircleSet`,
  `ContinuousLinearMap.characteristicFun_isPurelyContractive`,
  `ContinuousLinearMap.adjoint_characteristicFun_isPurelyContractive`,
  `ContinuousLinearMap.characteristicFun_isUnitaryOp`,
  `ContinuousLinearMap.mdifferentiableOn_characteristicFun`,
  `ContinuousLinearMap.inv_deltaSeq_characteristicFun_le`.
* `ContinuousLinearMap.characteristicFun_ofReal_smul_one_witness`.

## References

* Thomas Ransford, *A proof of Esterle's conjecture on negative powers of Hilbert-space
  contractions*, arXiv:2605.16004 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped ENNReal InnerProductSpace InnerProduct Manifold

namespace ContinuousLinearMap

/-! ### Pure Contractivity, Two-Space Unitaries, `invOpNorm`, and `deltaSeq` -/

section PureContraction

variable {𝕜 ℱ ℱ' : Type*} [NormedField 𝕜]
  [SeminormedAddCommGroup ℱ] [SeminormedAddCommGroup ℱ']
  [NormedSpace 𝕜 ℱ] [NormedSpace 𝕜 ℱ']

/-- A bounded linear map `A : ℱ →L[𝕜] ℱ'` is **purely contractive** if `‖A x‖ < ‖x‖` for every
nonzero `x : ℱ`. -/
def IsPurelyContractive (A : ℱ →L[𝕜] ℱ') : Prop :=
  ∀ x : ℱ, x ≠ 0 → ‖A x‖ < ‖x‖

theorem isPurelyContractive_def (A : ℱ →L[𝕜] ℱ') :
    A.IsPurelyContractive = (∀ x : ℱ, x ≠ 0 → ‖A x‖ < ‖x‖) := by rfl

@[simp, grind =]
theorem isPurelyContractive_iff (A : ℱ →L[𝕜] ℱ') :
    A.IsPurelyContractive ↔ ∀ x : ℱ, x ≠ 0 → ‖A x‖ < ‖x‖ := by rfl

end PureContraction

section UnitaryOp

variable {𝕜 ℱ ℱ' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup ℱ] [InnerProductSpace 𝕜 ℱ] [CompleteSpace ℱ]
  [NormedAddCommGroup ℱ'] [InnerProductSpace 𝕜 ℱ'] [CompleteSpace ℱ']

/-- A bounded linear map `A : ℱ →L[𝕜] ℱ'` between complete Hilbert spaces is a **unitary
operator** if `A† ∘L A = 1` and `A ∘L A† = 1`. -/
def IsUnitaryOp (A : ℱ →L[𝕜] ℱ') : Prop :=
  A† ∘L A = 1 ∧ A ∘L A† = 1

theorem isUnitaryOp_def (A : ℱ →L[𝕜] ℱ') :
    A.IsUnitaryOp = (A† ∘L A = 1 ∧ A ∘L A† = 1) := by rfl

@[simp, grind =]
theorem isUnitaryOp_iff (A : ℱ →L[𝕜] ℱ') :
    A.IsUnitaryOp ↔ A† ∘L A = 1 ∧ A ∘L A† = 1 := by rfl

/-- For an endomorphism on a single Hilbert space, `IsUnitaryOp` coincides with membership in
`unitary (ℱ →L[𝕜] ℱ)`. -/
theorem isUnitaryOp_iff_mem_unitary (A : ℱ →L[𝕜] ℱ) :
    A.IsUnitaryOp ↔ A ∈ unitary (ℱ →L[𝕜] ℱ) := by
  rw [isUnitaryOp_iff, Unitary.mem_iff, star_eq_adjoint, mul_def, mul_def]

/-- A unitary operator preserves inner products. -/
theorem IsUnitaryOp.inner_map_map {A : ℱ →L[𝕜] ℱ'} (hA : A.IsUnitaryOp) (x y : ℱ) :
    ⟪A x, A y⟫_𝕜 = ⟪x, y⟫_𝕜 := by
  rw [← adjoint_inner_left A, ← comp_apply, hA.1, one_apply_eq_self]

/-- A unitary operator preserves norms. -/
theorem IsUnitaryOp.norm_map {A : ℱ →L[𝕜] ℱ'} (hA : A.IsUnitaryOp) (x : ℱ) : ‖A x‖ = ‖x‖ := by
  have hsq : ‖A x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [@InnerProductSpace.norm_sq_eq_re_inner 𝕜, @InnerProductSpace.norm_sq_eq_re_inner 𝕜,
      hA.inner_map_map]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Every unitary operator is an isometry. -/
theorem IsUnitaryOp.isometry {A : ℱ →L[𝕜] ℱ'} (hA : A.IsUnitaryOp) : Isometry A :=
  AddMonoidHomClass.isometry_of_norm A hA.norm_map

/-- The adjoint of a unitary operator is unitary. -/
theorem IsUnitaryOp.adjoint {A : ℱ →L[𝕜] ℱ'} (hA : A.IsUnitaryOp) : A†.IsUnitaryOp :=
  ⟨by rw [adjoint_adjoint]; exact hA.2, by rw [adjoint_adjoint]; exact hA.1⟩

end UnitaryOp

section InvOpNorm

variable {𝕜 ℱ ℱ' : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup ℱ] [NormedSpace 𝕜 ℱ]
  [NormedAddCommGroup ℱ'] [NormedSpace 𝕜 ℱ']

/-- The **extended inverse operator norm** of `A : ℱ →L[𝕜] ℱ'`, equal to `‖A⁻¹‖ₑ` when `A` is a
continuous linear equivalence and `⊤` otherwise. -/
noncomputable def invOpNorm (A : ℱ →L[𝕜] ℱ') : ℝ≥0∞ :=
  @dite _ (∃ e : ℱ ≃L[𝕜] ℱ', e.toContinuousLinearMap = A) (Classical.propDecidable _)
    (fun h ↦ ‖h.choose.symm.toContinuousLinearMap‖ₑ) (fun _ ↦ ⊤)

theorem invOpNorm_def (A : ℱ →L[𝕜] ℱ') :
    invOpNorm A =
      @dite _ (∃ e : ℱ ≃L[𝕜] ℱ', e.toContinuousLinearMap = A) (Classical.propDecidable _)
        (fun h ↦ ‖h.choose.symm.toContinuousLinearMap‖ₑ) (fun _ ↦ ⊤) := by rfl

/-- On the underlying continuous linear map of a continuous linear equivalence `e`, `invOpNorm`
equals `‖e.symm.toContinuousLinearMap‖ₑ`. -/
@[simp, grind =]
theorem invOpNorm_of_equiv (e : ℱ ≃L[𝕜] ℱ') :
    invOpNorm e.toContinuousLinearMap = ‖e.symm.toContinuousLinearMap‖ₑ := by
  have hex : ∃ e' : ℱ ≃L[𝕜] ℱ', e'.toContinuousLinearMap = e.toContinuousLinearMap := ⟨e, rfl⟩
  rw [invOpNorm_def, dite_eq_left hex,
    ContinuousLinearEquiv.ext (funext fun x ↦ congr($(hex.choose_spec) x))]

/-- If `B` is a two-sided continuous linear inverse of `A`, then `invOpNorm A = ‖B‖ₑ`. -/
theorem invOpNorm_eq_of_isInverse {A : ℱ →L[𝕜] ℱ'} {B : ℱ' →L[𝕜] ℱ}
    (hBA : B ∘L A = 1) (hAB : A ∘L B = 1) : invOpNorm A = ‖B‖ₑ :=
  invOpNorm_of_equiv <| ContinuousLinearEquiv.ofContinuousLinearMap A B hAB hBA

/-- If `A` is not the underlying map of any continuous linear equivalence, `invOpNorm A = ⊤`. -/
theorem invOpNorm_eq_top_of_not_exists_equiv {A : ℱ →L[𝕜] ℱ'}
    (h : ¬ ∃ e : ℱ ≃L[𝕜] ℱ', e.toContinuousLinearMap = A) : invOpNorm A = ⊤ := by
  rw [invOpNorm_def, dite_eq_right h]

end InvOpNorm

section InvOpNormAdjoint

variable {𝕜 ℱ ℱ' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup ℱ] [InnerProductSpace 𝕜 ℱ] [CompleteSpace ℱ]
  [NormedAddCommGroup ℱ'] [InnerProductSpace 𝕜 ℱ'] [CompleteSpace ℱ']

/-- Passing to the Hilbert-space adjoint preserves `invOpNorm`. -/
@[simp]
theorem invOpNorm_adjoint (A : ℱ →L[𝕜] ℱ') : invOpNorm (A†) = invOpNorm A := by
  by_cases h : ∃ e : ℱ ≃L[𝕜] ℱ', e.toContinuousLinearMap = A
  · obtain ⟨e, rfl⟩ := h
    have h1 : (e.toContinuousLinearMap)† ∘L (e.symm.toContinuousLinearMap)† = 1 := by
      rw [← adjoint_comp, show e.symm.toContinuousLinearMap ∘L e.toContinuousLinearMap = 1 by
        ext x; simp, adjoint_one]
    have h2 : (e.symm.toContinuousLinearMap)† ∘L (e.toContinuousLinearMap)† = 1 := by
      rw [← adjoint_comp, show e.toContinuousLinearMap ∘L e.symm.toContinuousLinearMap = 1 by
        ext x; simp, adjoint_one]
    rw [invOpNorm_eq_of_isInverse h2 h1, invOpNorm_of_equiv, ← ofReal_norm, ← ofReal_norm,
      adjoint.norm_map]
  · have h' : ¬ ∃ e : ℱ' ≃L[𝕜] ℱ, e.toContinuousLinearMap = A† := by
      rintro ⟨e, he⟩
      let B : ℱ' →L[𝕜] ℱ := (e.symm.toContinuousLinearMap)†
      have hBA : B ∘L A = 1 := by
        rw [← adjoint_adjoint A, ← he, ← adjoint_comp,
          show e.toContinuousLinearMap ∘L e.symm.toContinuousLinearMap = 1 by ext z; simp,
          adjoint_one]
      have hAB : A ∘L B = 1 := by
        rw [← adjoint_adjoint A, ← he, ← adjoint_comp,
          show e.symm.toContinuousLinearMap ∘L e.toContinuousLinearMap = 1 by ext z; simp,
          adjoint_one]
      exact h ⟨ContinuousLinearEquiv.ofContinuousLinearMap A B hAB hBA, rfl⟩
    rw [invOpNorm_eq_top_of_not_exists_equiv h', invOpNorm_eq_top_of_not_exists_equiv h]

end InvOpNormAdjoint

section DeltaSeq

variable {ℱ ℱ' : Type*}
  [NormedAddCommGroup ℱ] [NormedSpace ℂ ℱ]
  [NormedAddCommGroup ℱ'] [NormedSpace ℂ ℱ']

/-- The infimal disk sequence
`δ_n(Θ) = ⨅ z ∈ 𝔻, max (‖z‖ₑ ^ n) (invOpNorm (Θ z))⁻¹` associated to an operator-valued function
`Θ : OnePoint ℂ → (ℱ →L[ℂ] ℱ')`. -/
noncomputable def deltaSeq (Θ : OnePoint ℂ → (ℱ →L[ℂ] ℱ')) (n : ℕ) : ℝ≥0∞ :=
  ⨅ z ∈ Complex.openUnitDisk, max (‖z‖ₑ ^ n) (invOpNorm (Θ (z : OnePoint ℂ)))⁻¹

theorem deltaSeq_def (Θ : OnePoint ℂ → (ℱ →L[ℂ] ℱ')) (n : ℕ) :
    deltaSeq Θ n =
      ⨅ z ∈ Complex.openUnitDisk, max (‖z‖ₑ ^ n) (invOpNorm (Θ (z : OnePoint ℂ)))⁻¹ := by rfl

/-- `deltaSeq Θ n` is bounded above by `max (‖z‖ₑ ^ n) (invOpNorm (Θ z))⁻¹` for every
`z ∈ Complex.openUnitDisk`. -/
theorem deltaSeq_le (Θ : OnePoint ℂ → (ℱ →L[ℂ] ℱ')) (n : ℕ) {z : ℂ}
    (hz : z ∈ Complex.openUnitDisk) :
    deltaSeq Θ n ≤ max (‖z‖ₑ ^ n) (invOpNorm (Θ (z : OnePoint ℂ)))⁻¹ := by
  rw [deltaSeq_def]
  exact biInf_le (fun w : ℂ ↦ max (‖w‖ₑ ^ n) (invOpNorm (Θ (w : OnePoint ℂ)))⁻¹) hz

end DeltaSeq

/-! ### Single-Contraction Defect Operator and Defect Space -/

section ContractionDefect

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The **defect operator** `D_T = (1 - T† ∘L T)^{1/2}` of a bounded operator `T` on a Hilbert
space. -/
noncomputable def contractionDefect (T : H →L[𝕜] H) : H →L[𝕜] H :=
  (1 - T† ∘L T).posSqrt

theorem contractionDefect_def (T : H →L[𝕜] H) :
    T.contractionDefect = (1 - T† ∘L T).posSqrt := by rfl

/-- The **defect space** `𝒟_T = cl(ran D_T)` of a bounded operator `T` on a Hilbert space. -/
noncomputable def contractionDefectSpace (T : H →L[𝕜] H) : Submodule 𝕜 H :=
  T.contractionDefect.range.topologicalClosure

theorem contractionDefectSpace_def (T : H →L[𝕜] H) :
    T.contractionDefectSpace = T.contractionDefect.range.topologicalClosure := by rfl

/-- The defect space `T.contractionDefectSpace` is a closed subspace of `H`. -/
theorem isClosed_contractionDefectSpace (T : H →L[𝕜] H) :
    IsClosed (T.contractionDefectSpace : Set H) := Submodule.isClosed_topologicalClosure _

/-- The defect space `T.contractionDefectSpace` is complete. -/
instance completeSpace_contractionDefectSpace (T : H →L[𝕜] H) :
    CompleteSpace T.contractionDefectSpace := (isClosed_contractionDefectSpace T).completeSpace_coe

/-- For a contraction `‖T‖ ≤ 1`, the operator `1 - T† ∘L T` is nonnegative. -/
theorem one_sub_adjoint_comp_nonneg_of_norm_le_one {T : H →L[𝕜] H} (hT : ‖T‖ ≤ 1) :
    0 ≤ 1 - T† ∘L T := by
  rw [nonneg_iff_isPositive, isPositive_def']
  refine ⟨isPositive_one.isSelfAdjoint.sub (isPositive_adjoint_comp_self T).isSelfAdjoint,
    fun x ↦ ?_⟩
  rw [reApplyInnerSelf_apply]
  simp only [sub_apply, one_apply_eq_self, comp_apply, inner_sub_left, map_sub,
    adjoint_inner_left, ← @InnerProductSpace.norm_sq_eq_re_inner 𝕜 H]
  have hx : ‖T x‖ ≤ ‖x‖ := (T.le_of_opNorm_le hT x).trans_eq (one_mul _)
  nlinarith [norm_nonneg (T x), norm_nonneg x]

/-- The defect operator `T.contractionDefect` is nonnegative. -/
theorem contractionDefect_nonneg (T : H →L[𝕜] H) : 0 ≤ T.contractionDefect := posSqrt_nonneg _

/-- The defect operator `T.contractionDefect` is self-adjoint. -/
theorem isSelfAdjoint_contractionDefect (T : H →L[𝕜] H) : IsSelfAdjoint T.contractionDefect :=
  isSelfAdjoint_posSqrt _

/-- The defect operator `T.contractionDefect` equals its own adjoint. -/
@[simp]
theorem adjoint_contractionDefect (T : H →L[𝕜] H) : T.contractionDefect† = T.contractionDefect :=
  adjoint_posSqrt _

/-- Every vector `T.contractionDefect x` belongs to `T.contractionDefectSpace`. -/
theorem contractionDefect_apply_mem (T : H →L[𝕜] H) (x : H) :
    T.contractionDefect x ∈ T.contractionDefectSpace := Submodule.le_topologicalClosure _ ⟨x, rfl⟩

/-- For a contraction `‖T‖ ≤ 1`, `D_T ∘L D_T = 1 - T† ∘L T`. -/
theorem contractionDefect_comp_contractionDefect {T : H →L[𝕜] H} (hT : ‖T‖ ≤ 1) :
    T.contractionDefect ∘L T.contractionDefect = 1 - T† ∘L T :=
  posSqrt_comp_posSqrt (one_sub_adjoint_comp_nonneg_of_norm_le_one hT)

/-- For a contraction `‖T‖ ≤ 1`, `‖D_T x‖² = ‖x‖² - ‖T x‖²` for every `x : H`. -/
theorem norm_contractionDefect_apply_sq {T : H →L[𝕜] H} (hT : ‖T‖ ≤ 1) (x : H) :
    ‖T.contractionDefect x‖ ^ 2 = ‖x‖ ^ 2 - ‖T x‖ ^ 2 := by
  rw [contractionDefect_def, norm_posSqrt_apply_sq (one_sub_adjoint_comp_nonneg_of_norm_le_one hT)]
  simp only [sub_apply, one_apply_eq_self, comp_apply, inner_sub_left, map_sub,
    adjoint_inner_left, ← @InnerProductSpace.norm_sq_eq_re_inner 𝕜 H]

/-- For a contraction `‖T‖ ≤ 1`, `ker D_T = ker (1 - T† ∘L T)`. -/
theorem ker_contractionDefect {T : H →L[𝕜] H} (hT : ‖T‖ ≤ 1) :
    T.contractionDefect.ker = (1 - T† ∘L T).ker :=
  ker_posSqrt (one_sub_adjoint_comp_nonneg_of_norm_le_one hT)

/-- For a contraction `‖T‖ ≤ 1`, `𝒟_T = (ker (1 - T† ∘L T))ᗮ`. -/
theorem contractionDefectSpace_eq_ker_orthogonal {T : H →L[𝕜] H} (hT : ‖T‖ ≤ 1) :
    T.contractionDefectSpace = (1 - T† ∘L T).kerᗮ :=
  topologicalClosure_range_posSqrt (one_sub_adjoint_comp_nonneg_of_norm_le_one hT)

/-- **Defect-operator intertwining.** For every contraction `‖T‖ ≤ 1`,
`T ∘L D_T = D_{T†} ∘L T`. -/
theorem comp_contractionDefect {T : H →L[𝕜] H} (hT : ‖T‖ ≤ 1) :
    T ∘L T.contractionDefect = T†.contractionDefect ∘L T := by
  have hTadj : ‖T†‖ ≤ 1 := by simpa only [adjoint.norm_map] using hT
  have hA : 0 ≤ 1 - T† ∘L T := one_sub_adjoint_comp_nonneg_of_norm_le_one hT
  have hB : 0 ≤ 1 - (T†)† ∘L T† := one_sub_adjoint_comp_nonneg_of_norm_le_one hTadj
  let := InnerProductSpace.rclikeToReal 𝕜 H
  have hnonneg_r : ∀ {C : H →L[𝕜] H}, 0 ≤ C → 0 ≤ C.restrictScalars ℝ := fun {C} hC ↦ by
    rw [nonneg_iff_isPositive, isPositive_def']
    refine ⟨isSelfAdjoint_restrictScalars_iff.mpr (nonneg_iff_isPositive.mp hC).isSelfAdjoint,
      fun x ↦ ?_⟩
    simpa only [reApplyInnerSelf_apply, RCLike.re_to_real, coe_restrictScalars',
      real_inner_eq_re_inner 𝕜] using (nonneg_iff_isPositive.mp hC).re_inner_nonneg_left x
  have hsqrt_eq : ∀ {C : H →L[𝕜] H}, 0 ≤ C →
      C.posSqrt.restrictScalars ℝ = cfc Real.sqrt (C.restrictScalars ℝ) := fun {C} hC ↦ by
    have hCr : 0 ≤ C.restrictScalars ℝ := hnonneg_r hC
    have hCr_sa : IsSelfAdjoint (C.restrictScalars ℝ) :=
      (nonneg_iff_isPositive.mp hCr).isSelfAdjoint
    have hsq : cfc Real.sqrt (C.restrictScalars ℝ) ∘L cfc Real.sqrt (C.restrictScalars ℝ) =
        C.restrictScalars ℝ := by
      rw [← mul_def, ← cfc_mul Real.sqrt Real.sqrt (C.restrictScalars ℝ)
        Real.continuous_sqrt.continuousOn Real.continuous_sqrt.continuousOn]
      exact (cfc_congr fun x hx ↦
        Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hCr hx)).trans (cfc_id ℝ _ hCr_sa)
    have hsq_r : C.posSqrt.restrictScalars ℝ ∘L C.posSqrt.restrictScalars ℝ = C.restrictScalars ℝ :=
      ext fun x ↦ by simpa using posSqrt_posSqrt_apply hC x
    rw [(eq_posSqrt_iff hCr).mpr ⟨hnonneg_r (posSqrt_nonneg C), hsq_r⟩,
      ← (eq_posSqrt_iff hCr).mpr ⟨cfc_nonneg fun x _ ↦ Real.sqrt_nonneg x, hsq⟩]
  have ha_sa : IsSelfAdjoint ((1 - T† ∘L T).restrictScalars ℝ) :=
    isSelfAdjoint_restrictScalars_iff.mpr (nonneg_iff_isPositive.mp hA).isSelfAdjoint
  have hb_sa : IsSelfAdjoint ((1 - (T†)† ∘L T†).restrictScalars ℝ) :=
    isSelfAdjoint_restrictScalars_iff.mpr (nonneg_iff_isPositive.mp hB).isSelfAdjoint
  have hint : T.restrictScalars ℝ ∘L (1 - T† ∘L T).restrictScalars ℝ =
      (1 - (T†)† ∘L T†).restrictScalars ℝ ∘L T.restrictScalars ℝ := ext fun x ↦ by
    simp [adjoint_adjoint]
  have hcfc := comp_cfc_eq_cfc_comp (T.restrictScalars ℝ) hint
    (by rwa [ha_sa.star_eq, hb_sa.star_eq]) Real.sqrt
    Real.continuous_sqrt.continuousOn Real.continuous_sqrt.continuousOn ha_sa hb_sa
  rw [← hsqrt_eq hA, ← hsqrt_eq hB] at hcfc
  exact ext fun x ↦ congr($hcfc x)

/-- Symmetric defect-operator intertwining: for every contraction `‖T‖ ≤ 1`,
`T† ∘L D_{T†} = D_T ∘L T†`. -/
theorem adjoint_comp_contractionDefect_adjoint {T : H →L[𝕜] H} (hT : ‖T‖ ≤ 1) :
    T† ∘L T†.contractionDefect = T.contractionDefect ∘L T† := by
  have h := comp_contractionDefect (T := T†) (by simpa only [adjoint.norm_map] using hT)
  rwa [adjoint_adjoint] at h

/-- For a contraction `‖T‖ ≤ 1`, `T` maps `𝒟_T` into `𝒟_{T†}`. -/
theorem mapsTo_contractionDefectSpace {T : H →L[𝕜] H} (hT : ‖T‖ ≤ 1) :
    ∀ x ∈ T.contractionDefectSpace, T x ∈ T†.contractionDefectSpace := by
  have hsub : T '' (T.contractionDefect.range : Set H) ⊆ (T†.contractionDefectSpace : Set H) := by
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    change T (T.contractionDefect y) ∈ T†.contractionDefectSpace
    rw [show T (T.contractionDefect y) = T†.contractionDefect (T y) from
      congr($(comp_contractionDefect hT) y)]
    exact contractionDefect_apply_mem (T†) (T y)
  exact fun x hx ↦ closure_minimal hsub (isClosed_contractionDefectSpace (T†))
    (image_closure_subset_closure_image T.continuous ⟨x, hx, rfl⟩)

/-- For a contraction `‖T‖ ≤ 1`, `T†` maps `𝒟_{T†}` into `𝒟_T`. -/
theorem adjoint_mapsTo_contractionDefectSpace {T : H →L[𝕜] H} (hT : ‖T‖ ≤ 1) :
    ∀ x ∈ (T†).contractionDefectSpace, (T†) x ∈ T.contractionDefectSpace := by
  have h := mapsTo_contractionDefectSpace (T := T†) (by simpa only [adjoint.norm_map] using hT)
  rwa [adjoint_adjoint] at h

/-- If `T` is a non-unitary invertible contraction, then `𝒟_T` is nontrivial. -/
theorem nontrivial_contractionDefectSpace_of_not_mem_unitary {T : H →L[𝕜] H}
    (hT : ‖T‖ ≤ 1) (hunit : IsUnit T) (hnu : T ∉ unitary (H →L[𝕜] H)) :
    Nontrivial T.contractionDefectSpace := by
  rw [← not_subsingleton_iff_nontrivial]
  intro hsub
  have hD0 : T.contractionDefect = 0 := ext fun x ↦
    congrArg Subtype.val (Subsingleton.elim (⟨T.contractionDefect x,
      contractionDefect_apply_mem T x⟩ : T.contractionDefectSpace) 0)
  have h1 : 1 - T† ∘L T = 0 := by rw [← contractionDefect_comp_contractionDefect hT, hD0, zero_comp]
  exact hnu (hunit.mem_unitary_of_star_mul_self
    (by rw [star_eq_adjoint, mul_def]; exact (sub_eq_zero.mp h1).symm))

/-- If `T` is a non-unitary invertible contraction, then `𝒟_{T†}` is nontrivial. -/
theorem nontrivial_contractionDefectSpace_adjoint_of_not_mem_unitary {T : H →L[𝕜] H}
    (hT : ‖T‖ ≤ 1) (hunit : IsUnit T) (hnu : T ∉ unitary (H →L[𝕜] H)) :
    Nontrivial (T†).contractionDefectSpace :=
  nontrivial_contractionDefectSpace_of_not_mem_unitary
    (by simpa only [adjoint.norm_map] using hT)
    (by simpa only [star_eq_adjoint] using hunit.star)
    (fun h ↦ hnu (by
      rw [Unitary.mem_iff] at h ⊢; rw [star_eq_adjoint, adjoint_adjoint] at h; exact ⟨h.2, h.1⟩))

end ContractionDefect

/-! ### Sz.-Nagy–Foias Characteristic Function -/

section CharacteristicFunction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The ambient operator-valued **Sz.-Nagy–Foias characteristic function** on `OnePoint ℂ`:
`-T + z • D_{T†} (1 - z T†)⁻¹ D_T` at finite `z : ℂ`, and `-T - D_{T†} (T†)⁻¹ D_T` at `∞`. -/
noncomputable def characteristicFunRaw (T : H →L[ℂ] H) (x : OnePoint ℂ) : H →L[ℂ] H :=
  x.elim
    (-T - T†.contractionDefect ∘L Ring.inverse (T†) ∘L T.contractionDefect)
    (fun z ↦ -T + z • (T†.contractionDefect ∘L Ring.inverse (1 - z • T†) ∘L T.contractionDefect))

theorem characteristicFunRaw_def (T : H →L[ℂ] H) (x : OnePoint ℂ) :
    T.characteristicFunRaw x =
      x.elim
        (-T - T†.contractionDefect ∘L Ring.inverse (T†) ∘L T.contractionDefect)
        (fun z ↦ -T +
          z • (T†.contractionDefect ∘L Ring.inverse (1 - z • T†) ∘L T.contractionDefect)) := by rfl

@[simp, grind =]
theorem characteristicFunRaw_coe (T : H →L[ℂ] H) (z : ℂ) :
    T.characteristicFunRaw (z : OnePoint ℂ) =
      -T + z • (T†.contractionDefect ∘L Ring.inverse (1 - z • T†) ∘L T.contractionDefect) := by rfl

@[simp, grind =]
theorem characteristicFunRaw_infty (T : H →L[ℂ] H) :
    T.characteristicFunRaw (OnePoint.infty : OnePoint ℂ) =
      -T - T†.contractionDefect ∘L Ring.inverse (T†) ∘L T.contractionDefect := by rfl

/-- The **Sz.-Nagy–Foias characteristic function** `Θ_T : OnePoint ℂ → (𝒟_T →L[ℂ] 𝒟_{T†})`
of a bounded operator `T` on a complex Hilbert space. -/
noncomputable def characteristicFun (T : H →L[ℂ] H) (x : OnePoint ℂ) :
    T.contractionDefectSpace →L[ℂ] T†.contractionDefectSpace :=
  T†.contractionDefectSpace.orthogonalProjectionOnto ∘L T.characteristicFunRaw x ∘L
    T.contractionDefectSpace.subtypeL

theorem characteristicFun_def (T : H →L[ℂ] H) (x : OnePoint ℂ) :
    T.characteristicFun x =
      T†.contractionDefectSpace.orthogonalProjectionOnto ∘L T.characteristicFunRaw x ∘L
        T.contractionDefectSpace.subtypeL := by rfl

/-- For a contraction `‖T‖ ≤ 1`, `T.characteristicFun x` acts as the restriction of
`T.characteristicFunRaw x` to `𝒟_T`. -/
theorem coe_characteristicFun_apply {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) (x : OnePoint ℂ)
    (v : T.contractionDefectSpace) :
    ((T.characteristicFun x v : T†.contractionDefectSpace) : H) =
      T.characteristicFunRaw x (v : H) := by
  rw [characteristicFun_def, comp_apply, comp_apply, Submodule.subtypeL_apply,
    Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_eq_self_iff.mpr]
  induction x using OnePoint.rec with
  | infty =>
    rw [characteristicFunRaw_infty, sub_apply, neg_apply, comp_apply, comp_apply]
    exact Submodule.sub_mem _ (Submodule.neg_mem _ (mapsTo_contractionDefectSpace hT v v.property))
      (contractionDefect_apply_mem (T†) _)
  | coe z =>
    rw [characteristicFunRaw_coe, add_apply, neg_apply, smul_apply, comp_apply, comp_apply]
    exact Submodule.add_mem _ (Submodule.neg_mem _ (mapsTo_contractionDefectSpace hT v v.property))
      (Submodule.smul_mem _ z (contractionDefect_apply_mem (T†) _))

private lemma adjoint_ringInverse_eq (A : H →L[ℂ] H) :
    (Ring.inverse A)† = Ring.inverse (A†) := by
  rw [← star_eq_adjoint, ← star_eq_adjoint, Ring.inverse_star]

private lemma adjoint_characteristicFunRaw_coe (T : H →L[ℂ] H) (z : ℂ) :
    (T.characteristicFunRaw (z : OnePoint ℂ))† =
      -T† + star z • (T.contractionDefect ∘L Ring.inverse (1 - star z • T) ∘L
        T†.contractionDefect) := by
  rw [characteristicFunRaw_coe, map_add, map_neg, map_smulₛₗ, starRingEnd_apply,
    adjoint_comp, adjoint_comp, adjoint_contractionDefect, adjoint_contractionDefect,
    adjoint_ringInverse_eq, map_sub, adjoint_one, map_smulₛₗ, starRingEnd_apply,
    adjoint_adjoint, comp_assoc]

private lemma adjoint_characteristicFunRaw_infty (T : H →L[ℂ] H) :
    (T.characteristicFunRaw (OnePoint.infty : OnePoint ℂ))† =
      -T† - T.contractionDefect ∘L Ring.inverse T ∘L T†.contractionDefect := by
  rw [characteristicFunRaw_infty, map_sub, map_neg, adjoint_comp, adjoint_comp,
    adjoint_contractionDefect, adjoint_contractionDefect, adjoint_ringInverse_eq,
    adjoint_adjoint, comp_assoc]

/-- For a contraction `‖T‖ ≤ 1`, `(T.characteristicFun x)†` acts as the restriction of
`(T.characteristicFunRaw x)†` to `𝒟_{T†}`. -/
theorem coe_adjoint_characteristicFun_apply {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) (x : OnePoint ℂ)
    (w : (T†).contractionDefectSpace) :
    ((((T.characteristicFun x)†) w : T.contractionDefectSpace) : H) =
      ((T.characteristicFunRaw x)†) (w : H) := by
  have hadj : (T.characteristicFun x)† =
      T.contractionDefectSpace.orthogonalProjectionOnto ∘L (T.characteristicFunRaw x)† ∘L
        (T†).contractionDefectSpace.subtypeL := by
    rw [characteristicFun_def, adjoint_comp, adjoint_comp, Submodule.adjoint_subtypeL,
      ← Submodule.adjoint_subtypeL (U := (T†).contractionDefectSpace), adjoint_adjoint, comp_assoc]
  rw [hadj, comp_apply, comp_apply, Submodule.subtypeL_apply,
    Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_eq_self_iff.mpr]
  induction x using OnePoint.rec with
  | infty =>
    rw [adjoint_characteristicFunRaw_infty, sub_apply, neg_apply, comp_apply, comp_apply]
    exact Submodule.sub_mem _
      (Submodule.neg_mem _ (adjoint_mapsTo_contractionDefectSpace hT w w.property))
      (contractionDefect_apply_mem T _)
  | coe z =>
    rw [adjoint_characteristicFunRaw_coe, add_apply, neg_apply, smul_apply, comp_apply, comp_apply]
    exact Submodule.add_mem _
      (Submodule.neg_mem _ (adjoint_mapsTo_contractionDefectSpace hT w w.property))
      (Submodule.smul_mem _ (star z) (contractionDefect_apply_mem T _))

private lemma raw_one_sub_adjoint_comp {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1)
    {z w : ℂ} (hz : IsUnit (1 - z • T†)) (hw : IsUnit (1 - star w • T)) :
    1 - (T.characteristicFunRaw (w : OnePoint ℂ))† ∘L T.characteristicFunRaw (z : OnePoint ℂ) =
      (1 - star w * z) • (T.contractionDefect ∘L Ring.inverse (1 - star w • T) ∘L
        Ring.inverse (1 - z • T†) ∘L T.contractionDefect) := by
  set D := T.contractionDefect; set Ds := T†.contractionDefect
  set Rz := Ring.inverse (1 - z • T†); set Rw := Ring.inverse (1 - star w • T)
  have h1l : ∀ A : H →L[ℂ] H, (1 : H →L[ℂ] H) ∘L A = A := one_mul
  have h1r : ∀ A : H →L[ℂ] H, A ∘L (1 : H →L[ℂ] H) = A := mul_one
  have hRz : (1 : H →L[ℂ] H) + z • (T† ∘L Rz) = Rz := by
    have h1 : (1 - z • T†) ∘L Rz = 1 := Ring.mul_inverse_cancel _ hz
    rw [sub_comp, h1l, smul_comp] at h1; rw [← h1, sub_add_cancel]
  have hRw : (1 : H →L[ℂ] H) + star w • (Rw ∘L T) = Rw := by
    have h1 : Rw ∘L (1 - star w • T) = 1 := Ring.inverse_mul_cancel _ hw
    rw [comp_sub, h1r, comp_smul] at h1; rw [← h1, sub_add_cancel]
  have hprod : Rw ∘L Rz = 1 + z • (T† ∘L Rz) + star w • (Rw ∘L T) +
      (star w * z) • (Rw ∘L T ∘L T† ∘L Rz) := by
    conv_lhs => rw [← hRw, ← hRz]
    simp only [add_comp, comp_add, h1l, h1r, smul_comp, comp_smul, smul_add, smul_smul, comp_assoc]
    rw [mul_comm z (star w)]; abel
  have hDD : D ∘L D = 1 - T† ∘L T := contractionDefect_comp_contractionDefect hT
  have hDsDs : Ds ∘L Ds = 1 - T ∘L T† := by
    simpa only [adjoint_adjoint] using
      contractionDefect_comp_contractionDefect (T := T†) (by simpa only [adjoint.norm_map] using hT)
  have ht1 : T† ∘L Ds ∘L Rz ∘L D = D ∘L T† ∘L Rz ∘L D := by
    have h := adjoint_comp_contractionDefect_adjoint hT
    calc T† ∘L Ds ∘L Rz ∘L D = (T† ∘L Ds) ∘L Rz ∘L D := by simp only [comp_assoc]
      _ = (D ∘L T†) ∘L Rz ∘L D := by rw [h]
      _ = D ∘L T† ∘L Rz ∘L D := by simp only [comp_assoc]
  have ht2 : D ∘L Rw ∘L Ds ∘L T = D ∘L Rw ∘L T ∘L D := by rw [comp_contractionDefect hT]
  have ht3 : D ∘L Rw ∘L Ds ∘L Ds ∘L Rz ∘L D =
      D ∘L Rw ∘L Rz ∘L D - D ∘L Rw ∘L T ∘L T† ∘L Rz ∘L D := by
    calc D ∘L Rw ∘L Ds ∘L Ds ∘L Rz ∘L D
        = D ∘L Rw ∘L (Ds ∘L Ds) ∘L Rz ∘L D := by simp only [comp_assoc]
      _ = D ∘L Rw ∘L (1 - T ∘L T†) ∘L Rz ∘L D := by rw [hDsDs]
      _ = D ∘L Rw ∘L Rz ∘L D - D ∘L Rw ∘L T ∘L T† ∘L Rz ∘L D := by
          simp only [sub_comp, comp_sub, h1l, comp_assoc]
  rw [adjoint_characteristicFunRaw_coe, characteristicFunRaw_coe]
  change 1 - (-T† + star w • (D ∘L Rw ∘L Ds)) ∘L (-T + z • (Ds ∘L Rz ∘L D)) =
    (1 - star w * z) • (D ∘L Rw ∘L Rz ∘L D)
  have hexp : (-T† + star w • (D ∘L Rw ∘L Ds)) ∘L (-T + z • (Ds ∘L Rz ∘L D)) =
      T† ∘L T - z • (D ∘L T† ∘L Rz ∘L D) - star w • (D ∘L Rw ∘L T ∘L D) +
      (star w * z) • (D ∘L Rw ∘L Rz ∘L D) -
      (star w * z) • (D ∘L Rw ∘L T ∘L T† ∘L Rz ∘L D) := by
    simp only [add_comp, comp_add, neg_comp, comp_neg, smul_comp, comp_smul, comp_assoc, ht1, ht2,
      ht3, neg_add, neg_neg, smul_add, smul_sub, smul_neg, smul_smul]
    rw [mul_comm z (star w)]; abel
  have hmid : D ∘L Rw ∘L Rz ∘L D =
      (1 - T† ∘L T) + z • (D ∘L T† ∘L Rz ∘L D) + star w • (D ∘L Rw ∘L T ∘L D) +
      (star w * z) • (D ∘L Rw ∘L T ∘L T† ∘L Rz ∘L D) := by
    calc D ∘L Rw ∘L Rz ∘L D = D ∘L (Rw ∘L Rz) ∘L D := by simp only [comp_assoc]
      _ = D ∘L (1 + z • (T† ∘L Rz) + star w • (Rw ∘L T) +
            (star w * z) • (Rw ∘L T ∘L T† ∘L Rz)) ∘L D := by rw [hprod]
      _ = (1 - T† ∘L T) + z • (D ∘L T† ∘L Rz ∘L D) + star w • (D ∘L Rw ∘L T ∘L D) +
            (star w * z) • (D ∘L Rw ∘L T ∘L T† ∘L Rz ∘L D) := by
          simp only [add_comp, comp_add, h1l, smul_comp, comp_smul, comp_assoc, hDD]
  rw [hexp, sub_smul, one_smul, hmid]; abel

/-- **Fundamental metric identity (left form).** For a contraction `‖T‖ ≤ 1` and `z, w : ℂ` with
`1 - z • T†` and `1 - star w • T` invertible, `1 - Θ_T(w)† ∘L Θ_T(z)` equals
`(1 - star w * z) • P_{𝒟_T} D_T (1 - star w • T)⁻¹ (1 - z • T†)⁻¹ D_T ι_{𝒟_T}`. -/
theorem one_sub_adjoint_characteristicFun_comp {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1)
    {z w : ℂ} (hz : IsUnit (1 - z • T†)) (hw : IsUnit (1 - star w • T)) :
    1 - (T.characteristicFun (w : OnePoint ℂ))† ∘L T.characteristicFun (z : OnePoint ℂ) =
      (1 - star w * z) • (T.contractionDefectSpace.orthogonalProjectionOnto ∘L
        T.contractionDefect ∘L Ring.inverse (1 - star w • T) ∘L
        Ring.inverse (1 - z • T†) ∘L T.contractionDefect ∘L
        T.contractionDefectSpace.subtypeL) := by
  ext v
  have hraw := congr($(raw_one_sub_adjoint_comp hT hz hw) (v : H))
  simp only [sub_apply, one_apply_eq_self, comp_apply, smul_apply] at hraw ⊢
  rw [Submodule.coe_sub, Submodule.coe_smul, coe_adjoint_characteristicFun_apply hT,
    coe_characteristicFun_apply hT, Submodule.subtypeL_apply,
    Submodule.coe_orthogonalProjectionOnto_apply,
    Submodule.starProjection_eq_self_iff.mpr (contractionDefect_apply_mem T _)]
  exact hraw

/-- **Fundamental metric identity (right form).** For a contraction `‖T‖ ≤ 1` and `z, w : ℂ` with
`1 - z • T†` and `1 - star w • T` invertible, `1 - Θ_T(z) ∘L Θ_T(w)†` equals
`(1 - star w * z) • P_{𝒟_{T†}} D_{T†} (1 - z • T†)⁻¹ (1 - star w • T)⁻¹ D_{T†} ι_{𝒟_{T†}}`. -/
theorem one_sub_characteristicFun_comp_adjoint {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1)
    {z w : ℂ} (hz : IsUnit (1 - z • T†)) (hw : IsUnit (1 - star w • T)) :
    1 - T.characteristicFun (z : OnePoint ℂ) ∘L (T.characteristicFun (w : OnePoint ℂ))† =
      (1 - star w * z) • (T†.contractionDefectSpace.orthogonalProjectionOnto ∘L
        T†.contractionDefect ∘L Ring.inverse (1 - z • T†) ∘L
        Ring.inverse (1 - star w • T) ∘L T†.contractionDefect ∘L
        T†.contractionDefectSpace.subtypeL) := by
  have hraw_eq := raw_one_sub_adjoint_comp (T := T†) (by simpa only [adjoint.norm_map] using hT)
    (z := star w) (w := star z) (by simpa only [adjoint_adjoint] using hw)
    (by simpa only [star_star] using hz)
  have h1 : (T†.characteristicFunRaw ((star z : ℂ) : OnePoint ℂ))† =
      T.characteristicFunRaw (z : OnePoint ℂ) := by
    rw [adjoint_characteristicFunRaw_coe, characteristicFunRaw_coe, adjoint_adjoint, star_star]
  have h2 : T†.characteristicFunRaw ((star w : ℂ) : OnePoint ℂ) =
      (T.characteristicFunRaw (w : OnePoint ℂ))† := by
    rw [characteristicFunRaw_coe, adjoint_characteristicFunRaw_coe, adjoint_adjoint]
  rw [h1, h2, star_star, adjoint_adjoint, mul_comm z (star w)] at hraw_eq
  ext v
  have hraw := congr($hraw_eq (v : H))
  simp only [sub_apply, one_apply_eq_self, comp_apply, smul_apply] at hraw ⊢
  rw [Submodule.coe_sub, Submodule.coe_smul, coe_characteristicFun_apply hT,
    coe_adjoint_characteristicFun_apply hT, Submodule.subtypeL_apply,
    Submodule.coe_orthogonalProjectionOnto_apply,
    Submodule.starProjection_eq_self_iff.mpr (contractionDefect_apply_mem (T†) _)]
  exact hraw

/-- For an invertible contraction `‖T‖ ≤ 1`, `(Θ_T ∞)† ∘L Θ_T 0 = 1`. -/
theorem adjoint_characteristicFun_infty_comp_zero {T : H →L[ℂ] H}
    (hT : ‖T‖ ≤ 1) (hunit : IsUnit T) :
    (T.characteristicFun (OnePoint.infty : OnePoint ℂ))† ∘L
      T.characteristicFun ((0 : ℂ) : OnePoint ℂ) = 1 := by
  ext v
  simp only [comp_apply, one_apply_eq_self]
  rw [coe_adjoint_characteristicFun_apply hT, coe_characteristicFun_apply hT,
    adjoint_characteristicFunRaw_infty, characteristicFunRaw_coe, zero_smul, add_zero]
  have hTD : T†.contractionDefect (T (v : H)) = T (T.contractionDefect (v : H)) :=
    (congr($(comp_contractionDefect hT) (v : H))).symm
  have hinv : Ring.inverse T (T (T.contractionDefect (v : H))) = T.contractionDefect (v : H) := by
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using
      congr($(Ring.inverse_mul_cancel T hunit) (T.contractionDefect (v : H)))
  have hD2 : T.contractionDefect (T.contractionDefect (v : H)) = (v : H) - (T†) (T (v : H)) :=
    congr($(contractionDefect_comp_contractionDefect hT) (v : H))
  simp only [sub_apply, neg_apply, comp_apply, map_neg, hTD, hinv, hD2]; abel

/-- For an invertible contraction `‖T‖ ≤ 1`, `Θ_T 0 ∘L (Θ_T ∞)† = 1`. -/
theorem characteristicFun_zero_comp_adjoint_infty {T : H →L[ℂ] H}
    (hT : ‖T‖ ≤ 1) (hunit : IsUnit T) :
    T.characteristicFun ((0 : ℂ) : OnePoint ℂ) ∘L
      (T.characteristicFun (OnePoint.infty : OnePoint ℂ))† = 1 := by
  ext v
  simp only [comp_apply, one_apply_eq_self]
  rw [coe_characteristicFun_apply hT, coe_adjoint_characteristicFun_apply hT,
    adjoint_characteristicFunRaw_infty, characteristicFunRaw_coe, zero_smul, add_zero]
  have hTD : T (T.contractionDefect (Ring.inverse T (T†.contractionDefect (v : H)))) =
      T†.contractionDefect (T (Ring.inverse T (T†.contractionDefect (v : H)))) :=
    congr($(comp_contractionDefect hT) _)
  have hinv : T (Ring.inverse T (T†.contractionDefect (v : H))) = T†.contractionDefect (v : H) := by
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using
      congr($(Ring.mul_inverse_cancel T hunit) (T†.contractionDefect (v : H)))
  have hD2 : T†.contractionDefect (T†.contractionDefect (v : H)) = (v : H) - T ((T†) (v : H)) := by
    have h := congr($(contractionDefect_comp_contractionDefect (T := T†)
      (by simpa only [adjoint.norm_map] using hT)) (v : H))
    simpa only [adjoint_adjoint, sub_apply, one_apply_eq_self, comp_apply] using h
  simp only [sub_apply, neg_apply, comp_apply, map_sub, map_neg, neg_neg, sub_neg_eq_add, hTD,
    hinv, hD2, add_sub_cancel]

/-! ### Spectral Consequences and Holomorphicity on `OnePoint ℂ` -/

omit [CompleteSpace H] in
/-- If `spectrum ℂ T ⊆ E ⊆ Complex.unitCircleSet`, then `T` is invertible. -/
theorem isUnit_of_spectrum_subset_unitCircleSet {T : H →L[ℂ] H} {E : Set ℂ}
    (hE : E ⊆ Complex.unitCircleSet) (hspec : spectrum ℂ T ⊆ E) : IsUnit T := by
  rw [← spectrum.zero_notMem_iff ℂ]
  intro h0
  have hnorm : ‖(0 : ℂ)‖ = 1 := Complex.mem_unitCircleSet_iff.mp (hE (hspec h0))
  simp at hnorm

/-- If `spectrum ℂ T ⊆ E ⊆ Complex.unitCircleSet` and `z ∉ E`, then `1 - z • T†` is invertible. -/
theorem isUnit_one_sub_smul_adjoint_of_notMem {T : H →L[ℂ] H} {E : Set ℂ}
    (hE : E ⊆ Complex.unitCircleSet) (hspec : spectrum ℂ T ⊆ E) {z : ℂ} (hz : z ∉ E) :
    IsUnit (1 - z • T†) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  · have hnotMem : (star z)⁻¹ ∉ spectrum ℂ T := by
      intro hmem
      have hmemE : (star z)⁻¹ ∈ E := hspec hmem
      have hnorm : ‖z‖ = 1 := by
        have h1 : ‖(star z)⁻¹‖ = 1 := Complex.mem_unitCircleSet_iff.mp (hE hmemE)
        rwa [norm_inv, norm_star, inv_eq_one] at h1
      have hstar : star z = z⁻¹ :=
        Complex.star_eq_inv_of_mem_unitCircleSet (Complex.mem_unitCircleSet_iff.mpr hnorm)
      rw [hstar, inv_inv] at hmemE; exact hz hmemE
    rw [spectrum.notMem_iff] at hnotMem
    have hunit_sub : IsUnit ((star z)⁻¹ • (1 : H →L[ℂ] H) - T) := by
      simpa only [Algebra.algebraMap_eq_smul_one] using hnotMem
    have hsz : star z ≠ 0 := star_ne_zero.mpr hz0
    let uz : (H →L[ℂ] H)ˣ :=
      { val := star z • (1 : H →L[ℂ] H), inv := (star z)⁻¹ • (1 : H →L[ℂ] H)
        val_inv := by rw [smul_mul_smul_comm, mul_inv_cancel₀ hsz, one_smul, mul_one]
        inv_val := by rw [smul_mul_smul_comm, inv_mul_cancel₀ hsz, one_smul, mul_one] }
    have hunit_star : IsUnit ((uz : H →L[ℂ] H) * ((star z)⁻¹ • 1 - T)) := uz.isUnit.mul hunit_sub
    have hrew : (uz : H →L[ℂ] H) * ((star z)⁻¹ • 1 - T) = 1 - star z • T := by
      change (star z • (1 : H →L[ℂ] H)) * ((star z)⁻¹ • 1 - T) = 1 - star z • T
      rw [mul_sub, smul_mul_smul_comm, mul_inv_cancel₀ hsz, one_smul, mul_one, smul_mul_assoc,
        one_mul]
    rw [hrew] at hunit_star
    simpa only [star_sub, star_one, star_smul, star_star, star_eq_adjoint] using hunit_star.star

private lemma isUnit_one_sub_smul_adjoint_of_mem_openUnitDisk {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1)
    {z : ℂ} (hz : z ∈ Complex.openUnitDisk) : IsUnit (1 - z • T†) :=
  (Units.oneSub (z • T†) (by
    rw [norm_smul, adjoint.norm_map]
    exact (mul_le_mul_of_nonneg_left hT (norm_nonneg z)).trans_lt
      (by simpa only [mul_one] using Complex.mem_openUnitDisk_iff.mp hz))).isUnit

private lemma norm_sq_sub_characteristicFun_apply_sq {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1)
    {z : ℂ} (hz : z ∈ Complex.openUnitDisk) (v : T.contractionDefectSpace) :
    ‖v‖ ^ 2 - ‖T.characteristicFun (z : OnePoint ℂ) v‖ ^ 2 =
      (1 - ‖z‖ ^ 2) * ‖Ring.inverse (1 - z • T†) (T.contractionDefect (v : H))‖ ^ 2 := by
  have hz_unit := isUnit_one_sub_smul_adjoint_of_mem_openUnitDisk hT hz
  have hzw_unit : IsUnit (1 - star z • T) := by
    simpa only [star_sub, star_one, star_smul, star_eq_adjoint, adjoint_adjoint] using hz_unit.star
  have hRz_adj : (Ring.inverse (1 - z • T†))† = Ring.inverse (1 - star z • T) := by
    rw [adjoint_ringInverse_eq, map_sub, adjoint_one, map_smulₛₗ, starRingEnd_apply,
      adjoint_adjoint]
  have hinner := congrArg (fun A : T.contractionDefectSpace →L[ℂ] T.contractionDefectSpace ↦
      RCLike.re ⟪A v, v⟫_ℂ) (one_sub_adjoint_characteristicFun_comp hT hz_unit hzw_unit)
  have hlhs : RCLike.re ⟪(1 - (T.characteristicFun (z : OnePoint ℂ))† ∘L
      T.characteristicFun (z : OnePoint ℂ)) v, v⟫_ℂ =
      ‖v‖ ^ 2 - ‖T.characteristicFun (z : OnePoint ℂ) v‖ ^ 2 := by
    simp only [sub_apply, one_apply_eq_self, comp_apply, inner_sub_left, map_sub,
      adjoint_inner_left, ← @InnerProductSpace.norm_sq_eq_re_inner ℂ]
  have hcoef : (1 : ℂ) - star z * z = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_pow]
  have hrhs : RCLike.re ⟪((1 - star z * z) • (T.contractionDefectSpace.orthogonalProjectionOnto
      ∘L T.contractionDefect ∘L Ring.inverse (1 - star z • T) ∘L Ring.inverse (1 - z • T†) ∘L
      T.contractionDefect ∘L T.contractionDefectSpace.subtypeL)) v, v⟫_ℂ =
      (1 - ‖z‖ ^ 2) * ‖Ring.inverse (1 - z • T†) (T.contractionDefect (v : H))‖ ^ 2 := by
    rw [smul_apply, hcoef, inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex,
      Complex.re_ofReal_mul]
    congr 1
    simp only [comp_apply, Submodule.subtypeL_apply, Submodule.coe_inner,
      Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.starProjection_eq_self_iff.mpr (contractionDefect_apply_mem T _)]
    rw [← adjoint_inner_right T.contractionDefect, adjoint_contractionDefect, ← hRz_adj,
      adjoint_inner_left, ← RCLike.re_to_complex, @InnerProductSpace.norm_sq_eq_re_inner ℂ]
  rw [← hlhs, hinner, hrhs]

private lemma norm_sq_sub_adjoint_characteristicFun_apply_sq {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1)
    {z : ℂ} (hz : z ∈ Complex.openUnitDisk) (v : (T†).contractionDefectSpace) :
    ‖v‖ ^ 2 - ‖((T.characteristicFun (z : OnePoint ℂ))†) v‖ ^ 2 =
      (1 - ‖z‖ ^ 2) * ‖Ring.inverse (1 - star z • T) (T†.contractionDefect (v : H))‖ ^ 2 := by
  have hz_unit := isUnit_one_sub_smul_adjoint_of_mem_openUnitDisk hT hz
  have hzw_unit : IsUnit (1 - star z • T) := by
    simpa only [star_sub, star_one, star_smul, star_eq_adjoint, adjoint_adjoint] using hz_unit.star
  have hRz_adj : (Ring.inverse (1 - star z • T))† = Ring.inverse (1 - z • T†) := by
    rw [adjoint_ringInverse_eq, map_sub, adjoint_one, map_smulₛₗ, starRingEnd_apply, star_star]
  have hinner := congrArg (fun A : (T†).contractionDefectSpace →L[ℂ] (T†).contractionDefectSpace ↦
      RCLike.re ⟪A v, v⟫_ℂ) (one_sub_characteristicFun_comp_adjoint hT hz_unit hzw_unit)
  have hlhs : RCLike.re ⟪(1 - T.characteristicFun (z : OnePoint ℂ) ∘L
      (T.characteristicFun (z : OnePoint ℂ))†) v, v⟫_ℂ =
      ‖v‖ ^ 2 - ‖((T.characteristicFun (z : OnePoint ℂ))†) v‖ ^ 2 := by
    simp only [sub_apply, one_apply_eq_self, comp_apply, inner_sub_left, map_sub]
    rw [← adjoint_inner_right (T.characteristicFun (z : OnePoint ℂ)),
      ← @InnerProductSpace.norm_sq_eq_re_inner ℂ, ← @InnerProductSpace.norm_sq_eq_re_inner ℂ]
  have hcoef : (1 : ℂ) - star z * z = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_pow]
  have hrhs : RCLike.re ⟪((1 - star z * z) •
      ((T†).contractionDefectSpace.orthogonalProjectionOnto ∘L T†.contractionDefect ∘L
      Ring.inverse (1 - z • T†) ∘L Ring.inverse (1 - star z • T) ∘L T†.contractionDefect ∘L
      (T†).contractionDefectSpace.subtypeL)) v, v⟫_ℂ =
      (1 - ‖z‖ ^ 2) * ‖Ring.inverse (1 - star z • T) (T†.contractionDefect (v : H))‖ ^ 2 := by
    rw [smul_apply, hcoef, inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex,
      Complex.re_ofReal_mul]
    congr 1
    simp only [comp_apply, Submodule.subtypeL_apply, Submodule.coe_inner,
      Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.starProjection_eq_self_iff.mpr (contractionDefect_apply_mem (T†) _)]
    rw [← adjoint_inner_right (T†).contractionDefect, adjoint_contractionDefect, ← hRz_adj,
      adjoint_inner_left, ← RCLike.re_to_complex, @InnerProductSpace.norm_sq_eq_re_inner ℂ]
  rw [← hlhs, hinner, hrhs]

private lemma contractionDefect_apply_ne_zero_of_ne_zero {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1)
    {v : T.contractionDefectSpace} (hv : v ≠ 0) : T.contractionDefect (v : H) ≠ 0 := by
  intro h0
  have hv_mem : (v : H) ∈ (1 - T† ∘L T).ker ⊓ (1 - T† ∘L T).kerᗮ :=
    ⟨by rwa [← ker_contractionDefect hT],
     by rw [← contractionDefectSpace_eq_ker_orthogonal hT]; exact v.property⟩
  rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hv_mem
  exact hv (Subtype.ext hv_mem)

omit [CompleteSpace H] in
private lemma ringInverse_apply_ne_zero {A : H →L[ℂ] H} (hA : IsUnit A) {u : H} (hu : u ≠ 0) :
    Ring.inverse A u ≠ 0 := by
  intro h0
  have hback : A (Ring.inverse A u) = u := by
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using congr($(Ring.mul_inverse_cancel A hA) u)
  rw [h0, map_zero] at hback; exact hu hback.symm

/-- For a contraction `‖T‖ ≤ 1` and `z ∈ Complex.openUnitDisk`, `Θ_T(z)` is purely contractive. -/
theorem characteristicFun_isPurelyContractive {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1)
    {z : ℂ} (hz : z ∈ Complex.openUnitDisk) :
    (T.characteristicFun (z : OnePoint ℂ)).IsPurelyContractive := by
  intro v hv
  have hre := norm_sq_sub_characteristicFun_apply_sq hT hz v
  have hne := ringInverse_apply_ne_zero (isUnit_one_sub_smul_adjoint_of_mem_openUnitDisk hT hz)
    (contractionDefect_apply_ne_zero_of_ne_zero hT hv)
  have hz1 : ‖z‖ < 1 := Complex.mem_openUnitDisk_iff.mp hz
  have hpos : 0 < (1 - ‖z‖ ^ 2) * ‖Ring.inverse (1 - z • T†) (T.contractionDefect (v : H))‖ ^ 2 :=
    mul_pos (by nlinarith [norm_nonneg z]) (sq_pos_of_pos (norm_pos_iff.mpr hne))
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

/-- For a contraction `‖T‖ ≤ 1` and `z ∈ Complex.openUnitDisk`, `(Θ_T(z))†` is purely
contractive. -/
theorem adjoint_characteristicFun_isPurelyContractive {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1)
    {z : ℂ} (hz : z ∈ Complex.openUnitDisk) :
    (T.characteristicFun (z : OnePoint ℂ))†.IsPurelyContractive := by
  intro v hv
  have hTadj : ‖T†‖ ≤ 1 := by simpa only [adjoint.norm_map] using hT
  have hzw_unit : IsUnit (1 - star z • T) := by
    have h := isUnit_one_sub_smul_adjoint_of_mem_openUnitDisk hT hz
    simpa only [star_sub, star_one, star_smul, star_eq_adjoint, adjoint_adjoint] using h.star
  have hre := norm_sq_sub_adjoint_characteristicFun_apply_sq hT hz v
  have hne := ringInverse_apply_ne_zero hzw_unit
    (contractionDefect_apply_ne_zero_of_ne_zero hTadj hv)
  have hz1 : ‖z‖ < 1 := Complex.mem_openUnitDisk_iff.mp hz
  have hpos : 0 < (1 - ‖z‖ ^ 2) *
      ‖Ring.inverse (1 - star z • T) (T†.contractionDefect (v : H))‖ ^ 2 :=
    mul_pos (by nlinarith [norm_nonneg z]) (sq_pos_of_pos (norm_pos_iff.mpr hne))
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

/-- For a contraction `‖T‖ ≤ 1` with `spectrum ℂ T ⊆ E ⊆ Complex.unitCircleSet`, `Θ_T(z)` is
unitary at every `z ∈ Complex.unitCircleSet \ E`. -/
theorem characteristicFun_isUnitaryOp {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) {E : Set ℂ}
    (hE : E ⊆ Complex.unitCircleSet) (hspec : spectrum ℂ T ⊆ E) {z : ℂ}
    (hz : z ∈ Complex.unitCircleSet \ E) :
    (T.characteristicFun (z : OnePoint ℂ)).IsUnitaryOp := by
  have hz_unit := isUnit_one_sub_smul_adjoint_of_notMem hE hspec hz.2
  have hzw_unit : IsUnit (1 - star z • T) := by
    simpa only [star_sub, star_one, star_smul, star_eq_adjoint, adjoint_adjoint] using hz_unit.star
  have hcoef : (1 : ℂ) - star z * z = 0 := by
    have hz0 : z ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [Complex.mem_unitCircleSet_iff.mp hz.1]; norm_num)
    rw [Complex.star_eq_inv_of_mem_unitCircleSet hz.1, inv_mul_cancel₀ hz0, sub_self]
  have h1 := one_sub_adjoint_characteristicFun_comp hT hz_unit hzw_unit
  have h2 := one_sub_characteristicFun_comp_adjoint hT hz_unit hzw_unit
  rw [hcoef] at h1 h2
  have h1' : 1 - (T.characteristicFun (z : OnePoint ℂ))† ∘L T.characteristicFun (z : OnePoint ℂ) =
      0 := by rw [h1]; ext v; simp
  have h2' : 1 - T.characteristicFun (z : OnePoint ℂ) ∘L (T.characteristicFun (z : OnePoint ℂ))† =
      0 := by rw [h2]; ext v; simp
  exact ⟨(sub_eq_zero.mp h1').symm, (sub_eq_zero.mp h2').symm⟩

private lemma mdifferentiableAt_of_differentiableAt_comp_chart_symm {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : OnePoint ℂ → F} {x : OnePoint ℂ}
    (hdiff : DifferentiableAt ℂ (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, F) f x := by
  rw [mdifferentiableAt_iff]
  have hev : f =ᶠ[𝓝 x] (f ∘ (chartAt ℂ x).symm) ∘ (chartAt ℂ x) := by
    filter_upwards [(chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with y hy
    simp only [Function.comp_apply, (chartAt ℂ x).left_inv hy]
  refine ⟨(hdiff.continuousAt.comp ((chartAt ℂ x).continuousAt (mem_chart_source ℂ x))).congr
    hev.symm, ?_⟩
  have hwr : writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ, F) x f = f ∘ (chartAt ℂ x).symm := by
    ext z; simp [writtenInExtChartAt]
  rw [hwr, modelWithCornersSelf_coe, range_id, differentiableWithinAt_univ, extChartAt_coe]
  exact hdiff

/-- If `spectrum ℂ T ⊆ E ⊆ Complex.unitCircleSet`, then `T.characteristicFun` is holomorphic on
the complement of `E` in the Riemann sphere `OnePoint ℂ`. -/
theorem mdifferentiableOn_characteristicFun {T : H →L[ℂ] H} {E : Set ℂ}
    (hE : E ⊆ Complex.unitCircleSet) (hspec : spectrum ℂ T ⊆ E) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, T.contractionDefectSpace →L[ℂ] T†.contractionDefectSpace)
      T.characteristicFun ((((↑) : ℂ → OnePoint ℂ) '' E)ᶜ) := by
  let L : (H →L[ℂ] H) →L[ℂ] (T.contractionDefectSpace →L[ℂ] (T†).contractionDefectSpace) :=
    (compL ℂ T.contractionDefectSpace H (T†).contractionDefectSpace
      (T†).contractionDefectSpace.orthogonalProjectionOnto).comp
      ((compL ℂ T.contractionDefectSpace H H).flip T.contractionDefectSpace.subtypeL)
  let S : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
    (compL ℂ H H H (T†).contractionDefect).comp ((compL ℂ H H H).flip T.contractionDefect)
  have hcomp_eq : T.characteristicFun = L ∘ T.characteristicFunRaw := by ext x v; rfl
  rw [hcomp_eq]
  intro x hx
  refine (mdifferentiableAt_of_differentiableAt_comp_chart_symm ?_).mdifferentiableWithinAt
  induction x using OnePoint.rec with
  | coe z =>
    have hz_unit := isUnit_one_sub_smul_adjoint_of_notMem hE hspec fun hmem ↦ hx ⟨z, hmem, rfl⟩
    simp only [OnePoint.chartAt_coe, OnePoint.affineChart_coe]
    have hfun : (L ∘ T.characteristicFunRaw) ∘ (OnePoint.affineChart :
        OpenPartialHomeomorph (OnePoint ℂ) ℂ).symm =
        L ∘ (fun ζ : ℂ ↦ -T + ζ • S (Ring.inverse (1 - ζ • T†))) := by
      funext ζ; simp [Function.comp_apply, characteristicFunRaw_coe, S]
    rw [hfun]
    have hinv : DifferentiableAt ℂ (fun ζ : ℂ ↦ Ring.inverse (1 - ζ • T†)) z :=
      (differentiableAt_inverse hz_unit).comp z
        ((differentiableAt_const _).sub (differentiableAt_id.smul_const (T†)))
    exact L.differentiableAt.comp z
      ((differentiableAt_const _).add (differentiableAt_id.smul (S.differentiableAt.comp z hinv)))
  | infty =>
    have hT_unit := isUnit_of_spectrum_subset_unitCircleSet hE hspec
    have hnegTadj_unit : IsUnit ((0 : ℂ) • (1 : H →L[ℂ] H) - T†) := by
      rw [zero_smul, zero_sub]; simpa only [star_eq_adjoint] using hT_unit.star.neg
    simp only [OnePoint.chartAt_infty, OnePoint.invChart_infty]
    let g : ℂ → H →L[ℂ] H := fun w ↦ -T + S (Ring.inverse (w • 1 - T†))
    have hg_diff : DifferentiableAt ℂ g 0 := by
      have hlin : DifferentiableAt ℂ (fun w : ℂ ↦ w • (1 : H →L[ℂ] H) - T†) 0 :=
        ((differentiableAt_id (𝕜 := ℂ)).smul_const (1 : H →L[ℂ] H)).sub (differentiableAt_const _)
      have hinv : DifferentiableAt ℂ (fun w : ℂ ↦ Ring.inverse (w • (1 : H →L[ℂ] H) - T†)) 0 := by
        exact (differentiableAt_inverse (𝕜 := ℂ) hnegTadj_unit).comp (0 : ℂ) hlin
      exact (differentiableAt_const _).add (S.differentiableAt.comp 0 hinv)
    have hopen : IsOpen {w : ℂ | IsUnit (w • (1 : H →L[ℂ] H) - T†)} :=
      Units.isOpen.preimage ((continuous_id.smul continuous_const).sub continuous_const)
    have hev : (T.characteristicFunRaw ∘ (OnePoint.invChart :
        OpenPartialHomeomorph (OnePoint ℂ) ℂ).symm) =ᶠ[𝓝 (0 : ℂ)] g := by
      filter_upwards [hopen.mem_nhds hnegTadj_unit] with w hw
      simp only [Function.comp_apply, g, S, comp_apply, compL_apply, flip_apply]
      rcases eq_or_ne w 0 with rfl | hw0
      · simp only [OnePoint.invChart_symm_zero, characteristicFunRaw_infty, zero_smul, zero_sub]
        obtain ⟨u, hu⟩ := hT_unit.star; rw [star_eq_adjoint] at hu
        have hneg_inv : Ring.inverse (-T†) = -Ring.inverse (T†) := by
          rw [show -T† = ↑(-u) by rw [Units.val_neg, hu], ← hu, Ring.inverse_unit,
            Ring.inverse_unit, show (-u)⁻¹ = -u⁻¹ from Units.ext (by simp [Units.val_neg]),
            Units.val_neg]
        rw [hneg_inv, neg_comp, comp_neg, sub_eq_add_neg]
      · simp only [OnePoint.invChart_symm_of_ne_zero hw0, characteristicFunRaw_coe]
        obtain ⟨u, hu⟩ := hw
        let uw : (H →L[ℂ] H)ˣ :=
          { val := w⁻¹ • (1 : H →L[ℂ] H), inv := w • (1 : H →L[ℂ] H)
            val_inv := by rw [smul_mul_smul_comm, inv_mul_cancel₀ hw0, one_smul, mul_one]
            inv_val := by rw [smul_mul_smul_comm, mul_inv_cancel₀ hw0, one_smul, mul_one] }
        have hprod : 1 - w⁻¹ • T† = ↑(uw * u) := by
          rw [Units.val_mul, hu]; change 1 - w⁻¹ • T† = (w⁻¹ • (1 : H →L[ℂ] H)) * (w • 1 - T†)
          rw [mul_sub, smul_mul_smul_comm, inv_mul_cancel₀ hw0, one_smul, mul_one, smul_mul_assoc,
            one_mul]
        have hwinv : Ring.inverse (1 - w⁻¹ • T†) = w • Ring.inverse (w • (1 : H →L[ℂ] H) - T†) := by
          rw [hprod, Ring.inverse_unit, mul_inv_rev, Units.val_mul, ← hu, Ring.inverse_unit]
          simp only [uw, Units.inv_mk, mul_smul_comm, mul_one]
        rw [hwinv, smul_comp, comp_smul, smul_smul, inv_mul_cancel₀ hw0, one_smul]
    exact L.differentiableAt.comp 0 (hg_diff.congr_of_eventuallyEq hev)

/-! ### Negative-Power Lower Bound via the Characteristic Function -/

private lemma characteristicFun_inv_exists {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) {E : Set ℂ}
    (hE : E ⊆ Complex.unitCircleSet) (hspec : spectrum ℂ T ⊆ E) {z : ℂ}
    (hz : z ∈ Complex.openUnitDisk) :
    ∃ B : (T†).contractionDefectSpace →L[ℂ] T.contractionDefectSpace,
      B ∘L T.characteristicFun (z : OnePoint ℂ) = 1 ∧
      T.characteristicFun (z : OnePoint ℂ) ∘L B = 1 := by
  have hunit := isUnit_of_spectrum_subset_unitCircleSet hE hspec
  rcases eq_or_ne z 0 with rfl | hz0
  · exact ⟨(T.characteristicFun (OnePoint.infty : OnePoint ℂ))†,
      adjoint_characteristicFun_infty_comp_zero hT hunit,
      characteristicFun_zero_comp_adjoint_infty hT hunit⟩
  · set w : ℂ := (star z)⁻¹
    have hz_unit := isUnit_one_sub_smul_adjoint_of_mem_openUnitDisk hT hz
    have hw_notMem : w ∉ E := fun hmem ↦ by
      have h1 : ‖w‖ = 1 := Complex.mem_unitCircleSet_iff.mp (hE hmem)
      have hz1 : ‖z‖ < 1 := Complex.mem_openUnitDisk_iff.mp hz
      rw [show w = (star z)⁻¹ from rfl, norm_inv, norm_star, inv_eq_one] at h1; linarith
    have hw_unit : IsUnit (1 - star w • T) := by
      have h := isUnit_one_sub_smul_adjoint_of_notMem hE hspec hw_notMem
      simpa only [star_sub, star_one, star_smul, star_eq_adjoint, adjoint_adjoint] using h.star
    have hcoef : (1 : ℂ) - star w * z = 0 := by
      rw [show w = (star z)⁻¹ from rfl, star_inv₀, star_star, inv_mul_cancel₀ hz0, sub_self]
    have h1 := one_sub_adjoint_characteristicFun_comp hT hz_unit hw_unit
    have h2 := one_sub_characteristicFun_comp_adjoint hT hz_unit hw_unit
    rw [hcoef] at h1 h2
    have h1' : 1 - (T.characteristicFun (w : OnePoint ℂ))† ∘L T.characteristicFun (z : OnePoint ℂ) =
        0 := by rw [h1]; ext v; simp
    have h2' : 1 - T.characteristicFun (z : OnePoint ℂ) ∘L (T.characteristicFun (w : OnePoint ℂ))† =
        0 := by rw [h2]; ext v; simp
    exact ⟨(T.characteristicFun (w : OnePoint ℂ))†,
      (sub_eq_zero.mp h1').symm, (sub_eq_zero.mp h2').symm⟩

private lemma adjoint_pow_apply_step {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1)
    {z : ℂ} (hz : z ∈ Complex.openUnitDisk) (v : (T†).contractionDefectSpace) :
    (T†) (Ring.inverse (1 - star z • T) (T†.contractionDefect (v : H))) =
      star z • Ring.inverse (1 - star z • T) (T†.contractionDefect (v : H)) -
        T.contractionDefect ((((T.characteristicFun (z : OnePoint ℂ))†) v :
          T.contractionDefectSpace) : H) := by
  set x := Ring.inverse (1 - star z • T) (T†.contractionDefect (v : H))
  set w := ((T.characteristicFun (z : OnePoint ℂ))†) v
  have hzw_unit : IsUnit (1 - star z • T) := by
    have h := isUnit_one_sub_smul_adjoint_of_mem_openUnitDisk hT hz
    simpa only [star_sub, star_one, star_smul, star_eq_adjoint, adjoint_adjoint] using h.star
  have hx_eq : x - star z • T x = T†.contractionDefect (v : H) := by
    simpa only [mul_apply_eq_comp, sub_apply, one_apply_eq_self, smul_apply, x] using
      congr($(Ring.mul_inverse_cancel (1 - star z • T) hzw_unit) (T†.contractionDefect (v : H)))
  have hw_coe : (w : H) = -(T†) (v : H) + star z • T.contractionDefect x := by
    rw [coe_adjoint_characteristicFun_apply hT, adjoint_characteristicFunRaw_coe]; rfl
  have hDw : T.contractionDefect (w : H) = star z • x - (T†) x := by
    rw [hw_coe, map_add, map_neg, map_smul]
    have h1 : T.contractionDefect ((T†) (v : H)) = (T†) (T†.contractionDefect (v : H)) :=
      (congr($(adjoint_comp_contractionDefect_adjoint hT) (v : H))).symm
    have h2 : T.contractionDefect (T.contractionDefect x) = x - (T†) (T x) :=
      congr($(contractionDefect_comp_contractionDefect hT) x)
    rw [h1, ← hx_eq, h2, map_sub, map_smul, smul_sub]
    abel
  rw [hDw, sub_sub_cancel]

private lemma adjoint_pow_expansion {T : H →L[ℂ] H} {z : ℂ} {x y : H}
    (hstep : (T†) x = star z • x - y) (n : ℕ) :
    ((T†) ^ n) x = (star z) ^ n • x -
      ∑ k ∈ Finset.range n, (star z) ^ (n - 1 - k) • (((T†) ^ k) y) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [show ((T†) ^ (m + 1)) x = (T†) (((T†) ^ m) x) by rw [pow_succ', mul_apply_eq_comp],
      ih, map_sub, map_smul, hstep, map_sum, smul_sub, smul_smul, ← pow_succ]
    have hsum : ∑ k ∈ Finset.range m, (T†) ((star z) ^ (m - 1 - k) • ((T†) ^ k) y) =
        ∑ k ∈ Finset.range m, (star z) ^ (m - (k + 1)) • ((T†) ^ (k + 1)) y :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [map_smul, pow_succ', mul_apply_eq_comp, Nat.sub_sub, add_comm 1 k]
    have hrhs : ∑ k ∈ Finset.range (m + 1), (star z) ^ (m + 1 - 1 - k) • ((T†) ^ k) y =
        (star z) ^ m • y + ∑ k ∈ Finset.range m, (star z) ^ (m - (k + 1)) • ((T†) ^ (k + 1)) y := by
      simp_rw [Nat.add_sub_cancel]
      rw [Finset.sum_range_succ' (fun k ↦ (star z) ^ (m - k) • ((T†) ^ k) y) m, Nat.sub_zero,
        pow_zero, one_apply_eq_self, add_comm]
    rw [hsum, hrhs]; abel

private lemma norm_sum_adjoint_pow_defect_le {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1)
    {z : ℂ} (hz : z ∈ Complex.openUnitDisk) (w : H) (n : ℕ) :
    ‖∑ k ∈ Finset.range n, (star z) ^ (n - 1 - k) • (((T†) ^ k) (T.contractionDefect w))‖ ≤
      ‖w‖ / Real.sqrt (1 - ‖z‖ ^ 2) := by
  set S := ∑ k ∈ Finset.range n, (star z) ^ (n - 1 - k) • (((T†) ^ k) (T.contractionDefect w))
  have hz1 : ‖z‖ < 1 := Complex.mem_openUnitDisk_iff.mp hz
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  by_cases hS : S = 0
  · rw [hS, norm_zero]; positivity
  · have hinner_le : ‖⟪S, S⟫_ℂ‖ ≤ (‖w‖ / Real.sqrt (1 - ‖z‖ ^ 2)) * ‖S‖ := by
      have hexp : ⟪S, S⟫_ℂ = ∑ k ∈ Finset.range n,
          z ^ (n - 1 - k) * ⟪w, T.contractionDefect ((T ^ k) S)⟫_ℂ := by
        simp only [S, sum_inner, inner_smul_left]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hpow_adj : ((T†) ^ k)† = T ^ k := by
          rw [← star_eq_adjoint, star_pow, star_eq_adjoint, adjoint_adjoint]
        rw [map_pow, ← Complex.star_def, star_star]
        congr 1
        rw [← adjoint_inner_right ((T†) ^ k), hpow_adj, ← adjoint_inner_right T.contractionDefect,
          adjoint_contractionDefect]
      rw [hexp]
      have htri : ‖∑ k ∈ Finset.range n, z ^ (n - 1 - k) * ⟪w, T.contractionDefect ((T ^ k) S)⟫_ℂ‖ ≤
          ‖w‖ * ∑ k ∈ Finset.range n, ‖z‖ ^ (n - 1 - k) * ‖T.contractionDefect ((T ^ k) S)‖ :=
        (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun k _ ↦ by
          rw [norm_mul, norm_pow]
          have hcs := norm_inner_le_norm (𝕜 := ℂ) w (T.contractionDefect ((T ^ k) S))
          nlinarith [pow_nonneg (norm_nonneg z) (n - 1 - k)]).trans_eq (Finset.mul_sum _ _ _).symm
      have hgeom : ∑ k ∈ Finset.range n, (‖z‖ ^ (n - 1 - k)) ^ 2 ≤ (1 - ‖z‖ ^ 2)⁻¹ := by
        have hrev : ∑ k ∈ Finset.range n, (‖z‖ ^ (n - 1 - k)) ^ 2 =
            ∑ k ∈ Finset.range n, (‖z‖ ^ 2) ^ k := by
          rw [Finset.sum_congr rfl fun k _ ↦ by rw [← pow_mul, mul_comm, pow_mul],
            Finset.sum_range_reflect (fun k ↦ (‖z‖ ^ 2) ^ k) n]
        rw [hrev, geom_sum_eq (by nlinarith [norm_nonneg z] : ‖z‖ ^ 2 ≠ 1),
          show ((‖z‖ ^ 2) ^ n - 1) / (‖z‖ ^ 2 - 1) = (1 - (‖z‖ ^ 2) ^ n) / (1 - ‖z‖ ^ 2) by
            field_simp [show ‖z‖ ^ 2 - 1 ≠ 0 by linarith, show 1 - ‖z‖ ^ 2 ≠ 0 by linarith]; ring,
          inv_eq_one_div]
        exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg (sq_nonneg ‖z‖) n)) h1z.le
      have htel : ∑ k ∈ Finset.range n, ‖T.contractionDefect ((T ^ k) S)‖ ^ 2 ≤ ‖S‖ ^ 2 := by
        simp_rw [fun k ↦ show ‖T.contractionDefect ((T ^ k) S)‖ ^ 2 =
          ‖(T ^ k) S‖ ^ 2 - ‖(T ^ (k + 1)) S‖ ^ 2 by
          rw [norm_contractionDefect_apply_sq hT, pow_succ' T k, mul_apply_eq_comp]]
        rw [Finset.sum_range_sub' (fun k ↦ ‖(T ^ k) S‖ ^ 2) n, pow_zero, one_apply_eq_self]
        linarith [sq_nonneg ‖(T ^ n) S‖]
      have hcs : ∑ k ∈ Finset.range n, ‖z‖ ^ (n - 1 - k) * ‖T.contractionDefect ((T ^ k) S)‖ ≤
          (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ * ‖S‖ := by
        refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).mp ?_
        rw [mul_pow, inv_pow, Real.sq_sqrt h1z.le]
        exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul hgeom htel
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (inv_nonneg.mpr h1z.le))
      exact htri.trans <| (mul_le_mul_of_nonneg_left hcs (norm_nonneg w)).trans_eq
        (by rw [div_eq_mul_inv, mul_assoc])
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg S), sq] at hinner_le
    exact le_of_mul_le_mul_right hinner_le (norm_pos_iff.mpr hS)

private lemma real_bound_of_unit_vec {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1)
    (hunit : IsUnit T) {z : ℂ} (hz : z ∈ Complex.openUnitDisk) (n : ℕ)
    (v : (T†).contractionDefectSpace) (hv : ‖v‖ = 1) :
    0 < ‖(Ring.inverse T) ^ n‖ ∧
      1 / ‖(Ring.inverse T) ^ n‖ ≤
        ‖z‖ ^ n + ‖((T.characteristicFun (z : OnePoint ℂ))†) v‖ /
          Real.sqrt (1 - ‖((T.characteristicFun (z : OnePoint ℂ))†) v‖ ^ 2) := by
  set α := ‖((T.characteristicFun (z : OnePoint ℂ))†) v‖
  have hv_ne : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; norm_num at hv
  have hα_lt : α < 1 := by
    simpa only [α, hv] using adjoint_characteristicFun_isPurelyContractive hT hz v hv_ne
  have hz1 : ‖z‖ < 1 := Complex.mem_openUnitDisk_iff.mp hz
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1α : 0 < 1 - α ^ 2 := by
    nlinarith [norm_nonneg (((T.characteristicFun (z : OnePoint ℂ))†) v)]
  set w : T.contractionDefectSpace := ((T.characteristicFun (z : OnePoint ℂ))†) v
  set x : H := Ring.inverse (1 - star z • T) (T†.contractionDefect (v : H))
  have hx_norm : ‖x‖ = Real.sqrt (1 - α ^ 2) / Real.sqrt (1 - ‖z‖ ^ 2) := by
    have hre := norm_sq_sub_adjoint_characteristicFun_apply_sq hT hz v
    rw [hv, one_pow] at hre
    have hsq : ‖x‖ ^ 2 = (1 - α ^ 2) / (1 - ‖z‖ ^ 2) := eq_div_of_mul_eq h1z.ne' (by linarith)
    rw [← Real.sqrt_sq (norm_nonneg x), hsq, Real.sqrt_div h1α.le]
  have hx_pos : 0 < ‖x‖ := by rw [hx_norm]; positivity
  have hupper : ‖((T†) ^ n) x‖ ≤ ‖z‖ ^ n * ‖x‖ + α / Real.sqrt (1 - ‖z‖ ^ 2) := by
    rw [adjoint_pow_expansion (adjoint_pow_apply_step hT hz v) n]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_pow, norm_star]
    gcongr
    exact norm_sum_adjoint_pow_defect_le hT hz (w : H) n
  have hcomm : Commute T (Ring.inverse T) := by
    rw [Commute, SemiconjBy, Ring.mul_inverse_cancel T hunit, Ring.inverse_mul_cancel T hunit]
  have hinv_comp : ((Ring.inverse T) ^ n)† ∘L ((T†) ^ n) = 1 := by
    rw [← mul_def, ← star_eq_adjoint, ← star_eq_adjoint, ← star_pow, ← star_mul,
      ← hcomm.mul_pow, Ring.mul_inverse_cancel T hunit, one_pow, star_one]
  have hlower : ‖x‖ ≤ ‖(Ring.inverse T) ^ n‖ * ‖((T†) ^ n) x‖ := by
    have hback : (((Ring.inverse T) ^ n)†) (((T†) ^ n) x) = x := congr($hinv_comp x)
    calc ‖x‖ = ‖(((Ring.inverse T) ^ n)†) (((T†) ^ n) x)‖ := by rw [hback]
      _ ≤ ‖((Ring.inverse T) ^ n)†‖ * ‖((T†) ^ n) x‖ := le_opNorm _ _
      _ = ‖(Ring.inverse T) ^ n‖ * ‖((T†) ^ n) x‖ := by rw [adjoint.norm_map]
  have hR_pos : 0 < ‖(Ring.inverse T) ^ n‖ := by
    by_contra hle
    rw [le_antisymm (not_lt.mp hle) (norm_nonneg _), zero_mul] at hlower; linarith
  have hdiv1 : 1 / ‖(Ring.inverse T) ^ n‖ ≤ ‖((T†) ^ n) x‖ / ‖x‖ := by
    rw [div_le_div_iff₀ hR_pos hx_pos, one_mul, mul_comm]; exact hlower
  refine ⟨hR_pos, hdiv1.trans ?_⟩
  calc ‖((T†) ^ n) x‖ / ‖x‖
      ≤ (‖z‖ ^ n * ‖x‖ + α / Real.sqrt (1 - ‖z‖ ^ 2)) / ‖x‖ :=
        div_le_div_of_nonneg_right hupper hx_pos.le
    _ = ‖z‖ ^ n + (α / Real.sqrt (1 - ‖z‖ ^ 2)) / ‖x‖ := by
        rw [add_div, mul_div_cancel_right₀ _ hx_pos.ne']
    _ = ‖z‖ ^ n + α / Real.sqrt (1 - α ^ 2) := by
        congr 1; rw [hx_norm]
        have hs1 : Real.sqrt (1 - ‖z‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1z).ne'
        have hs2 : Real.sqrt (1 - α ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1α).ne'
        field_simp [hs1, hs2]

private lemma alg_ineq_step9 {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    m + m / Real.sqrt (1 - m ^ 2) ≤ 2 * m / (1 - m) := by
  have h1m : 0 < 1 - m := sub_pos.mpr hm1
  have h1m2 : 0 < 1 - m ^ 2 := by nlinarith
  have hkey : 1 - m ≤ (1 + m) * Real.sqrt (1 - m ^ 2) :=
    (sq_le_sq₀ h1m.le (by positivity)).mp
      (by rw [mul_pow, Real.sq_sqrt h1m2.le]; nlinarith [sq_nonneg m])
  have hdiv : 1 / Real.sqrt (1 - m ^ 2) ≤ (1 + m) / (1 - m) :=
    (div_le_div_iff₀ (Real.sqrt_pos.mpr h1m2) h1m).mpr (by linarith)
  have hadd : 1 + 1 / Real.sqrt (1 - m ^ 2) ≤ 2 / (1 - m) :=
    (by linarith : 1 + 1 / Real.sqrt (1 - m ^ 2) ≤ 1 + (1 + m) / (1 - m)).trans_eq
      (by field_simp [h1m.ne']; ring)
  calc m + m / Real.sqrt (1 - m ^ 2) = m * (1 + 1 / Real.sqrt (1 - m ^ 2)) := by ring
    _ ≤ m * (2 / (1 - m)) := mul_le_mul_of_nonneg_left hadd hm0.le
    _ = 2 * m / (1 - m) := by ring

private lemma norm_inv_gt_one_of_purelyContractive {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [Nontrivial F]
    {A : E →L[ℂ] F} {B : F →L[ℂ] E} (hAB : A ∘L B = 1) (hpure : A†.IsPurelyContractive) :
    1 < ‖B‖ := by
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : F)
  let v₀ : F := ((‖u₀‖ : ℂ)⁻¹) • u₀
  have hv₀_norm : ‖v₀‖ = 1 := by
    simp only [v₀, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀)]
  have hv₀_ne : v₀ ≠ 0 := by intro h; rw [h, norm_zero] at hv₀_norm; norm_num at hv₀_norm
  set c : ℝ := ‖(A†) v₀‖
  have hc_lt : c < 1 := by simpa only [c, hv₀_norm] using hpure v₀ hv₀_ne
  have hcomp : B† ∘L A† = 1 := by rw [← adjoint_comp, hAB, adjoint_one]
  have h1 : 1 ≤ ‖B‖ * c := by
    have hback : (B†) ((A†) v₀) = v₀ := congr($hcomp v₀)
    calc (1 : ℝ) = ‖v₀‖ := hv₀_norm.symm
      _ = ‖(B†) ((A†) v₀)‖ := by rw [hback]
      _ ≤ ‖B†‖ * c := le_opNorm _ _
      _ = ‖B‖ * c := by rw [adjoint.norm_map]
  by_contra hle
  have hmul : ‖B‖ * c ≤ c := mul_le_of_le_one_left (norm_nonneg _) (not_lt.mp hle)
  linarith

private lemma exists_unit_vec_norm_lt {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {A : E →L[ℂ] F} {B : F →L[ℂ] E} (hBA : B ∘L A = 1) (hB : 0 < ‖B‖) {t : ℝ}
    (ht : ‖B‖⁻¹ < t) : ∃ v : F, ‖v‖ = 1 ∧ ‖(A†) v‖ < t := by
  have ht0 : 0 < t := (inv_pos.mpr hB).trans ht
  have hlt_B : t⁻¹ < ‖B†‖ := by
    rw [adjoint.norm_map, ← inv_inv ‖B‖]; exact inv_strictAnti₀ (inv_pos.mpr hB) ht
  have hex_u : ∃ u : E, t⁻¹ * ‖u‖ < ‖(B†) u‖ := by
    by_contra hall; push Not at hall
    exact not_le_of_gt hlt_B (opNorm_le_bound _ (inv_nonneg.mpr ht0.le) hall)
  obtain ⟨u, hu⟩ := hex_u
  have hBu_pos : 0 < ‖(B†) u‖ := lt_of_le_of_lt (by positivity) hu
  let v : F := ((‖(B†) u‖ : ℂ)⁻¹) • ((B†) u)
  refine ⟨v, ?_, ?_⟩
  · simp only [v, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hBu_pos.ne']
  · have hcomp2 : A† ∘L B† = 1 := by rw [← adjoint_comp, hBA, adjoint_one]
    have hact : (A†) v = ((‖(B†) u‖ : ℂ)⁻¹) • u := by
      simp only [v, map_smul]; congr 1; exact congr($hcomp2 u)
    rw [hact, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hBu_pos.le,
      inv_mul_lt_iff₀ hBu_pos, mul_comm]
    exact (inv_mul_lt_iff₀ ht0).mp hu

/-- **Negative-power lower bound via the characteristic function.** For a non-unitary contraction
`‖T‖ ≤ 1` with `spectrum ℂ T ⊆ E ⊆ Complex.unitCircleSet` and every `n ≥ 1`,
`(deltaSeq T.characteristicFun n)⁻¹ ≤ 2 * ‖(Ring.inverse T) ^ n‖ₑ + 1`. -/
theorem inv_deltaSeq_characteristicFun_le {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) {E : Set ℂ}
    (hE : E ⊆ Complex.unitCircleSet) (hspec : spectrum ℂ T ⊆ E)
    (hnu : T ∉ unitary (H →L[ℂ] H)) {n : ℕ} (hn : 1 ≤ n) :
    (deltaSeq T.characteristicFun n)⁻¹ ≤ 2 * ‖(Ring.inverse T) ^ n‖ₑ + 1 := by
  have hunit := isUnit_of_spectrum_subset_unitCircleSet hE hspec
  have hnt := nontrivial_contractionDefectSpace_adjoint_of_not_mem_unitary hT hunit hnu
  rw [ENNReal.inv_le_iff_inv_le, deltaSeq_def]
  refine le_iInf₂ fun z hz ↦ ?_
  rw [← ENNReal.inv_le_iff_inv_le]
  obtain ⟨B, hB1, hB2⟩ := characteristicFun_inv_exists hT hE hspec hz
  have hinv_eq : invOpNorm (T.characteristicFun (z : OnePoint ℂ)) = ‖B‖ₑ :=
    invOpNorm_eq_of_isInverse hB1 hB2
  have hB_gt_one : 1 < ‖B‖ :=
    norm_inv_gt_one_of_purelyContractive hB2 (adjoint_characteristicFun_isPurelyContractive hT hz)
  have hB_pos : 0 < ‖B‖ := zero_lt_one.trans hB_gt_one
  set β : ℝ := ‖B‖⁻¹
  have hβ0 : 0 < β := inv_pos.mpr hB_pos
  have hβ1 : β < 1 := inv_lt_one_of_one_lt₀ hB_gt_one
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : (T†).contractionDefectSpace)
  let v₀ : (T†).contractionDefectSpace := ((‖u₀‖ : ℂ)⁻¹) • u₀
  have hv₀_norm : ‖v₀‖ = 1 := by
    simp only [v₀, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀)]
  have hR_pos : 0 < ‖(Ring.inverse T) ^ n‖ :=
    (real_bound_of_unit_vec hT hunit hz n v₀ hv₀_norm).1
  have hβ_bound : 1 / ‖(Ring.inverse T) ^ n‖ ≤ ‖z‖ ^ n + β / Real.sqrt (1 - β ^ 2) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ ‖z‖ ^ n + t / Real.sqrt (1 - t ^ 2)) β := by
      have h1β : 0 < 1 - β ^ 2 := by nlinarith
      exact continuousAt_const.add (continuousAt_id.div
        (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (continuousAt_id.pow 2)))
        (Real.sqrt_pos.mpr h1β).ne')
    refine ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi β))) ?_
    filter_upwards [Ioo_mem_nhdsGT hβ1] with t ht
    obtain ⟨v, hv_norm, hα_lt_t⟩ := exists_unit_vec_norm_lt hB1 hB_pos ht.1
    have hbound := (real_bound_of_unit_vec hT hunit hz n v hv_norm).2
    set α : ℝ := ‖((T.characteristicFun (z : OnePoint ℂ))†) v‖
    have hα0 : 0 ≤ α := norm_nonneg _
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.2]
    have hmono : α / Real.sqrt (1 - α ^ 2) ≤ t / Real.sqrt (1 - t ^ 2) :=
      div_le_div₀ (hβ0.trans ht.1).le hα_lt_t.le (Real.sqrt_pos.mpr h1t)
        (Real.sqrt_le_sqrt (by nlinarith))
    linarith
  set m : ℝ := max (‖z‖ ^ n) β
  have hm0 : 0 < m := hβ0.trans_le (le_max_right _ _)
  have hzn_lt : ‖z‖ ^ n < 1 :=
    pow_lt_one₀ (norm_nonneg z) (Complex.mem_openUnitDisk_iff.mp hz) (Nat.one_le_iff_ne_zero.mp hn)
  have hm1 : m < 1 := max_lt hzn_lt hβ1
  have hstep9 : 1 / m ≤ 2 * ‖(Ring.inverse T) ^ n‖ + 1 := by
    have h1m : 0 < 1 - m := sub_pos.mpr hm1
    have h1m2 : 0 < 1 - m ^ 2 := by nlinarith
    have hmono : β / Real.sqrt (1 - β ^ 2) ≤ m / Real.sqrt (1 - m ^ 2) :=
      div_le_div₀ hm0.le (le_max_right _ _) (Real.sqrt_pos.mpr h1m2)
        (Real.sqrt_le_sqrt (by nlinarith [le_max_right (‖z‖ ^ n) β]))
    have hcomb := (div_le_div_iff₀ hR_pos h1m).mp <|
      hβ_bound.trans ((add_le_add (le_max_left _ _) hmono).trans (alg_ineq_step9 hm0 hm1))
    rw [div_le_iff₀ hm0]; linarith
  have hmax_eq : max (‖z‖ₑ ^ n) (invOpNorm (T.characteristicFun (z : OnePoint ℂ)))⁻¹ =
      ENNReal.ofReal m := by
    rw [hinv_eq, ← ofReal_norm z, ← ofReal_norm B, ← ENNReal.ofReal_pow (norm_nonneg z),
      ← ENNReal.ofReal_inv_of_pos hB_pos, ← ENNReal.ofReal_max]
  rw [hmax_eq, ← ENNReal.ofReal_inv_of_pos hm0]
  calc ENNReal.ofReal m⁻¹
      ≤ ENNReal.ofReal (2 * ‖(Ring.inverse T) ^ n‖ + 1) :=
        ENNReal.ofReal_le_ofReal (by simpa only [one_div] using hstep9)
    _ = 2 * ‖(Ring.inverse T) ^ n‖ₑ + 1 := by
        rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_ofNat, ENNReal.ofReal_one, ofReal_norm]

end CharacteristicFunction

/-! ### Benchmark Witness: Scalar Contraction and Blaschke Factor -/

section BenchmarkWitness

private lemma adjoint_ofReal_smul_one (r : ℝ) :
    ((r : ℂ) • (1 : ℂ →L[ℂ] ℂ))† = (r : ℂ) • (1 : ℂ →L[ℂ] ℂ) := by
  symm
  refine (eq_adjoint_iff ((r : ℂ) • (1 : ℂ →L[ℂ] ℂ)) ((r : ℂ) • (1 : ℂ →L[ℂ] ℂ))).mpr fun x y ↦ ?_
  simp only [smul_apply, one_apply_eq_self, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]

/-- For `r ∈ (0, 1)`, the scalar operator `T = r • 1` on `ℂ` is a contraction (`‖T‖ ≤ 1`). -/
theorem norm_ofReal_smul_one_le_one_witness {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ‖((r : ℂ) • (1 : ℂ →L[ℂ] ℂ))‖ ≤ 1 := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, norm_one, mul_one]; exact hr.2.le

/-- For `r ∈ (0, 1)`, the defect operator of `T = r • 1` on `ℂ` is `√(1 - r²) • 1`. -/
theorem contractionDefect_ofReal_smul_one_witness {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (((r : ℂ) • (1 : ℂ →L[ℂ] ℂ)).contractionDefect) = Real.sqrt (1 - r ^ 2) • 1 := by
  set T : ℂ →L[ℂ] ℂ := (r : ℂ) • (1 : ℂ →L[ℂ] ℂ)
  have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hTadj : T† = T := adjoint_ofReal_smul_one r
  have hsub : 1 - T† ∘L T = (((1 - r ^ 2 : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ)) := by
    rw [hTadj]; refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [T, sub_apply, one_apply_eq_self, comp_apply, smul_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]; ring
  have hpos_s : 0 ≤ (Real.sqrt (1 - r ^ 2) • (1 : ℂ →L[ℂ] ℂ)) := by
    rw [show Real.sqrt (1 - r ^ 2) • (1 : ℂ →L[ℂ] ℂ) =
        ((Real.sqrt (1 - r ^ 2) : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ) from
      ContinuousLinearMap.ext fun x ↦ by simp [Complex.real_smul], nonneg_iff_isPositive]
    exact isPositive_one.smul_of_nonneg ((RCLike.ofReal_nonneg (K := ℂ)).mpr (Real.sqrt_nonneg _))
  refine ((eq_posSqrt_iff (one_sub_adjoint_comp_nonneg_of_norm_le_one
    (norm_ofReal_smul_one_le_one_witness hr))).mpr ⟨hpos_s, ?_⟩).symm
  rw [hsub]; refine ContinuousLinearMap.ext fun x ↦ ?_
  simp only [comp_apply, smul_apply, one_apply_eq_self, Complex.real_smul,
    ← mul_assoc (Real.sqrt (1 - r ^ 2) : ℂ), ← Complex.ofReal_mul, Real.mul_self_sqrt h1r,
    smul_eq_mul]

/-- **Blaschke-factor benchmark witness.** For `r ∈ (0, 1)`, `T = r • 1` on `ℂ`, and
`z ∈ Complex.openUnitDisk`, the characteristic function `Θ_T(z)` acts on `𝒟_T` as multiplication
by the Blaschke factor `(z - r) / (1 - r * z)`. -/
theorem characteristicFun_ofReal_smul_one_witness {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {z : ℂ} (hz : z ∈ Complex.openUnitDisk)
    (v : ((r : ℂ) • (1 : ℂ →L[ℂ] ℂ)).contractionDefectSpace) :
    ((((r : ℂ) • (1 : ℂ →L[ℂ] ℂ)).characteristicFun (z : OnePoint ℂ) v :
        (((r : ℂ) • (1 : ℂ →L[ℂ] ℂ))†).contractionDefectSpace) : ℂ) =
      ((z - r) / (1 - r * z)) * (v : ℂ) := by
  have hT := norm_ofReal_smul_one_le_one_witness hr
  have hTadj := adjoint_ofReal_smul_one r
  have hD := contractionDefect_ofReal_smul_one_witness hr
  have h1rz : (1 : ℂ) - r * z ≠ 0 := fun h0 ↦ by
    have hnorm : ‖(r : ℂ) * z‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le] at hnorm
    have hz1 : ‖z‖ < 1 := Complex.mem_openUnitDisk_iff.mp hz
    nlinarith [hr.1, hr.2, norm_nonneg z]
  have hinv : Ring.inverse (1 - z • ((r : ℂ) • (1 : ℂ →L[ℂ] ℂ))†) =
      ((1 - (r : ℂ) * z)⁻¹ : ℂ) • (1 : ℂ →L[ℂ] ℂ) := by
    let u : (ℂ →L[ℂ] ℂ)ˣ :=
      { val := (1 - (r : ℂ) * z) • (1 : ℂ →L[ℂ] ℂ)
        inv := ((1 - (r : ℂ) * z)⁻¹ : ℂ) • (1 : ℂ →L[ℂ] ℂ)
        val_inv := by rw [smul_mul_smul_comm, mul_inv_cancel₀ h1rz, one_smul, mul_one]
        inv_val := by rw [smul_mul_smul_comm, inv_mul_cancel₀ h1rz, one_smul, mul_one] }
    have hu : 1 - z • ((r : ℂ) • (1 : ℂ →L[ℂ] ℂ))† = ↑u := by
      rw [hTadj]; refine ContinuousLinearMap.ext fun x ↦ ?_
      simp only [u, sub_apply, one_apply_eq_self, smul_apply, smul_eq_mul]; ring
    rw [hu, Ring.inverse_unit]; rfl
  rw [coe_characteristicFun_apply hT, characteristicFunRaw_coe, hinv, hTadj, hD]
  have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  simp only [add_apply, neg_apply, smul_apply, comp_apply, one_apply_eq_self,
    Complex.real_smul, smul_eq_mul]
  have hsq : ((Real.sqrt (1 - r ^ 2) : ℝ) : ℂ) * ((Real.sqrt (1 - r ^ 2) : ℝ) : ℂ) =
      1 - (r : ℂ) ^ 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1r, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_pow]
  have hcalc : -(r : ℂ) + z * ((Real.sqrt (1 - r ^ 2) : ℂ) *
      ((1 - (r : ℂ) * z)⁻¹ * (Real.sqrt (1 - r ^ 2) : ℂ))) = (z - r) / (1 - r * z) := by
    rw [show (Real.sqrt (1 - r ^ 2) : ℂ) * ((1 - (r : ℂ) * z)⁻¹ * (Real.sqrt (1 - r ^ 2) : ℂ)) =
        ((Real.sqrt (1 - r ^ 2) : ℂ) * (Real.sqrt (1 - r ^ 2) : ℂ)) * (1 - (r : ℂ) * z)⁻¹ by ring,
      hsq]
    field_simp [h1rz]; ring
  rw [show -((r : ℂ) * (v : ℂ)) + z * ((Real.sqrt (1 - r ^ 2) : ℂ) *
        ((1 - (r : ℂ) * z)⁻¹ * ((Real.sqrt (1 - r ^ 2) : ℂ) * (v : ℂ)))) =
      (-(r : ℂ) + z * ((Real.sqrt (1 - r ^ 2) : ℂ) *
        ((1 - (r : ℂ) * z)⁻¹ * (Real.sqrt (1 - r ^ 2) : ℂ)))) * (v : ℂ) by ring, hcalc]

end BenchmarkWitness

end ContinuousLinearMap

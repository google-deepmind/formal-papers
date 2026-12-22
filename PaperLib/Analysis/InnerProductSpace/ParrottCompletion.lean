module

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.InnerProductSpace.DouglasFactorization
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Analysis.InnerProductSpace.Modulus

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Operator Defect Contractions, Halmos Unitary Dilations, and Parrott's Completion Theorem

This module develops the defect operator `defectContraction A = √(1 - A.adjoint ∘L A)` of a
Hilbert-space contraction `A : E₁ →L[𝕜] F₁` over `𝕜` (`[RCLike 𝕜]`), Halmos's `2 × 2` unitary
dilation, Parrott's (1978) `2 × 2` block contraction completion theorem, and simultaneous
contractive extension of a pair of mutually adjoint partial operators on closed subspaces.

## Main declarations

* `ContinuousLinearMap.defectContraction`: the positive square root `√(1 - A.adjoint ∘L A)` of
  the defect operator of `A : E₁ →L[𝕜] F₁`.
* `ContinuousLinearMap.defectContraction_nonneg`,
  `ContinuousLinearMap.isSelfAdjoint_defectContraction`,
  `ContinuousLinearMap.adjoint_defectContraction`,
  `ContinuousLinearMap.defectContraction_comp_defectContraction`,
  `ContinuousLinearMap.norm_defectContraction_apply_sq`,
  `ContinuousLinearMap.comp_defectContraction_eq`: positivity, self-adjointness, Pythagorean
  norm identity `‖D_A x‖ ^ 2 + ‖A x‖ ^ 2 = ‖x‖ ^ 2`, and defect intertwining
  `A ∘L D_A = D_{A*} ∘L A` for contractions `‖A‖ ≤ 1`.
* `ContinuousLinearMap.halmosUnitaryDilation`,
  `ContinuousLinearMap.adjoint_comp_halmosUnitaryDilation`,
  `ContinuousLinearMap.halmosUnitaryDilation_comp_adjoint`,
  `ContinuousLinearMap.opNorm_halmosUnitaryDilation_le_one`: Halmos's `2 × 2` unitary dilation
  `[[A, D_{A*}], [D_A, -A*]]` and its unitarity and norm contraction properties when `‖A‖ ≤ 1`.
* `ContinuousLinearMap.exists_parrottCompletion`: Parrott's `2 × 2` block contraction completion
  theorem constructing `D : E₂ →L[𝕜] F₂` with `‖blockOp A B C D‖ ≤ 1` from row and column
  contraction bounds.
* `ContinuousLinearMap.exists_contraction_extension_and_adjoint`: simultaneous contractive
  extension of `G₁ : M₁ →L[𝕜] E₂` and `G₂ : M₂ →L[𝕜] E₁` satisfying
  `⟪G₁ x, y⟫_𝕜 = ⟪x, G₂ y⟫_𝕜` on closed subspaces `M₁ ≤ E₁` and `M₂ ≤ E₂`.
* `ContinuousLinearMap.exists_parrottCompletion_forced_nonzero_euclideanSpace_fin_two`,
  `ContinuousLinearMap.exists_not_parrottCompletion_of_row_norm_gt_one_euclideanSpace_fin_two`:
  active non-vacuity witness forcing `D ≠ 0` and sharpness counterexample on
  `EuclideanSpace ℂ (Fin 2)`.

## References

* S. Parrott, *On a quotient norm and the Sz.-Nagy–Foiaş lifting theorem*, J. Funct. Anal. 30
  (1978), 311–328.
* P. R. Halmos, *Normal dilations and extensions of operators*, Summa Brasil. Math. 2 (1950),
  125–134.
* Michael A. Dritschel, Alejandra Maestripieri, James Rovnyak, *Hermitian indices and
  factorization of selfadjoint operators on a Kreĭn space*, arXiv:2601.22366 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace ContinuousLinearMap

/-! ### Defect operators of Hilbert-space contractions -/

section DefectContraction

variable {𝕜 E₁ F₁ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
  [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁] [CompleteSpace F₁]

section RealAlgebra

attribute [local instance] realAlgebra realIsScalarTower

/-- The **defect operator** `D_A = √(1 - A.adjoint ∘L A) : E₁ →L[𝕜] E₁` of a bounded operator
`A : E₁ →L[𝕜] F₁` between complete Hilbert spaces, defined via the continuous functional calculus
for `ContinuousLinearMap.realAlgebra`. -/
def defectContraction (A : E₁ →L[𝕜] F₁) : E₁ →L[𝕜] E₁ :=
  CFC.sqrt (1 - A.adjoint ∘L A)

/-- The defect operator `defectContraction A` is nonnegative in the Loewner order. -/
theorem defectContraction_nonneg (A : E₁ →L[𝕜] F₁) : 0 ≤ defectContraction A :=
  CFC.sqrt_nonneg _

/-- For a contraction `‖A‖ ≤ 1`, the square of `defectContraction A` equals `1 - A.adjoint ∘L A`. -/
@[simp]
theorem defectContraction_comp_defectContraction {A : E₁ →L[𝕜] F₁} (hA : ‖A‖ ≤ 1) :
    defectContraction A ∘L defectContraction A = 1 - A.adjoint ∘L A := by
  have hle : A.adjoint ∘L A ≤ 1 := ((contraction_blockOp_tfae A).out 1 2).mp hA
  exact CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr hle)

/-- Characterization of `defectContraction A` as the unique nonnegative square root of
`1 - A.adjoint ∘L A` when `‖A‖ ≤ 1`. -/
theorem eq_defectContraction_iff {A : E₁ →L[𝕜] F₁} (hA : ‖A‖ ≤ 1) {S : E₁ →L[𝕜] E₁} :
    S = defectContraction A ↔ 0 ≤ S ∧ S ∘L S = 1 - A.adjoint ∘L A := by
  refine ⟨?_, fun ⟨hS, hsq⟩ ↦ (CFC.sqrt_unique hsq hS).symm⟩
  rintro rfl
  exact ⟨defectContraction_nonneg A, defectContraction_comp_defectContraction hA⟩

/-- Defect intertwining relation
`A ∘L defectContraction A = defectContraction A.adjoint ∘L A` for a contraction `‖A‖ ≤ 1`. -/
theorem comp_defectContraction_eq {A : E₁ →L[𝕜] F₁} (hA : ‖A‖ ≤ 1) :
    A ∘L defectContraction A = defectContraction A.adjoint ∘L A := by
  have hAadj : ‖A.adjoint‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  let M : WithLp 2 (E₁ × F₁) →L[𝕜] WithLp 2 (E₁ × F₁) := blockOp 0 A.adjoint A 0
  let Δ : WithLp 2 (E₁ × F₁) →L[𝕜] WithLp 2 (E₁ × F₁) :=
    blockOp (defectContraction A) 0 0 (defectContraction A.adjoint)
  have hΔ_sa : IsSelfAdjoint Δ :=
    isSelfAdjoint_blockOp_iff.mpr
      ⟨(nonneg_iff_isPositive.1 (defectContraction_nonneg A)).isSelfAdjoint,
        (nonneg_iff_isPositive.1 (defectContraction_nonneg A.adjoint)).isSelfAdjoint, by simp⟩
  have hΔ_nonneg : 0 ≤ Δ := by
    rw [nonneg_iff_isPositive, isPositive_def', and_iff_right hΔ_sa]
    intro x
    have h1 : 0 ≤ reApplyInnerSelf (defectContraction A) x.fst :=
      (nonneg_iff_isPositive.1 (defectContraction_nonneg A)).2 x.fst
    have h2 : 0 ≤ reApplyInnerSelf (defectContraction A.adjoint) x.snd :=
      (nonneg_iff_isPositive.1 (defectContraction_nonneg A.adjoint)).2 x.snd
    have hinner : reApplyInnerSelf Δ x =
        reApplyInnerSelf (defectContraction A) x.fst +
          reApplyInnerSelf (defectContraction A.adjoint) x.snd := by
      dsimp only [Δ, reApplyInnerSelf]
      rw [inner_re_symm, inner_blockOp_apply]
      simp [inner_re_symm]
    rw [hinner]
    exact add_nonneg h1 h2
  have hΔ_sq : Δ ∘L Δ = 1 - M ∘L M := by
    rw [← blockOp_one]
    simp only [Δ, M, blockOp_comp_blockOp, comp_zero, zero_comp, add_zero, zero_add,
      defectContraction_comp_defectContraction hA,
      defectContraction_comp_defectContraction hAadj, adjoint_adjoint]
    rw [← blockOp_sub]
    simp only [sub_zero]
  have hsqrt : CFC.sqrt (1 - M ∘L M) = Δ := CFC.sqrt_unique hΔ_sq hΔ_nonneg
  have hcomm_sq : Commute M (1 - M ∘L M) := by
    rw [← mul_def]
    exact Commute.sub_right (Commute.one_right M)
      (Commute.mul_right (Commute.refl M) (Commute.refl M))
  have hcomm : Commute M Δ := by
    rw [← hsqrt]
    exact (hcomm_sq.symm.cfcₙ_nnreal NNReal.sqrt).symm
  have hmul : M ∘L Δ = Δ ∘L M := hcomm.eq
  simp only [M, Δ, blockOp_comp_blockOp, comp_zero, zero_comp, add_zero, zero_add,
    blockOp_eq_iff] at hmul
  exact hmul.2.2.1

end RealAlgebra

/-- The defect operator `defectContraction A` is positive. -/
theorem isPositive_defectContraction (A : E₁ →L[𝕜] F₁) : (defectContraction A).IsPositive :=
  nonneg_iff_isPositive.1 (defectContraction_nonneg A)

/-- The defect operator `defectContraction A` is self-adjoint. -/
theorem isSelfAdjoint_defectContraction (A : E₁ →L[𝕜] F₁) :
    IsSelfAdjoint (defectContraction A) :=
  (isPositive_defectContraction A).isSelfAdjoint

/-- The defect operator `defectContraction A` is its own adjoint. -/
@[simp, grind =]
theorem adjoint_defectContraction (A : E₁ →L[𝕜] F₁) :
    (defectContraction A).adjoint = defectContraction A :=
  (isSelfAdjoint_defectContraction A).adjoint_eq

/-- Applying `defectContraction A` twice to `x` yields `x - A.adjoint (A x)` when `‖A‖ ≤ 1`. -/
@[simp]
theorem defectContraction_defectContraction_apply {A : E₁ →L[𝕜] F₁} (hA : ‖A‖ ≤ 1) (x : E₁) :
    defectContraction A (defectContraction A x) = x - A.adjoint (A x) := by
  simpa using DFunLike.congr_fun (defectContraction_comp_defectContraction hA) x

/-- Pointwise Pythagorean identity `‖D_A x‖ ^ 2 + ‖A x‖ ^ 2 = ‖x‖ ^ 2` for `‖A‖ ≤ 1`. -/
theorem norm_defectContraction_apply_sq {A : E₁ →L[𝕜] F₁} (hA : ‖A‖ ≤ 1) (x : E₁) :
    ‖defectContraction A x‖ ^ 2 + ‖A x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hD : ‖defectContraction A x‖ ^ 2 =
      RCLike.re ⟪defectContraction A x, defectContraction A x⟫_𝕜 := by
    rw [inner_self_eq_norm_sq]
  have hA' : ‖A x‖ ^ 2 = RCLike.re ⟪A x, A x⟫_𝕜 := by
    rw [inner_self_eq_norm_sq]
  have hx : ‖x‖ ^ 2 = RCLike.re ⟪x, x⟫_𝕜 := by
    rw [inner_self_eq_norm_sq]
  have hinner : ⟪defectContraction A x, defectContraction A x⟫_𝕜 =
      ⟪x, x⟫_𝕜 - ⟪A x, A x⟫_𝕜 := by
    calc ⟪defectContraction A x, defectContraction A x⟫_𝕜
        = ⟪x, (defectContraction A).adjoint (defectContraction A x)⟫_𝕜 :=
          (adjoint_inner_right _ _ _).symm
      _ = ⟪x, defectContraction A (defectContraction A x)⟫_𝕜 := by
          rw [adjoint_defectContraction]
      _ = ⟪x, x - A.adjoint (A x)⟫_𝕜 := by
          rw [defectContraction_defectContraction_apply hA x]
      _ = ⟪x, x⟫_𝕜 - ⟪x, A.adjoint (A x)⟫_𝕜 := inner_sub_right _ _ _
      _ = ⟪x, x⟫_𝕜 - ⟪A x, A x⟫_𝕜 := by rw [adjoint_inner_right]
  rw [hD, hA', hx, hinner, map_sub, sub_add_cancel]

/-- Pointwise contraction bound `‖defectContraction A x‖ ≤ ‖x‖` for `‖A‖ ≤ 1`. -/
theorem norm_defectContraction_apply_le {A : E₁ →L[𝕜] F₁} (hA : ‖A‖ ≤ 1) (x : E₁) :
    ‖defectContraction A x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← norm_defectContraction_apply_sq hA x]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Operator-norm contraction bound `‖defectContraction A‖ ≤ 1` for `‖A‖ ≤ 1`. -/
theorem opNorm_defectContraction_le_one {A : E₁ →L[𝕜] F₁} (hA : ‖A‖ ≤ 1) :
    ‖defectContraction A‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa only [one_mul] using norm_defectContraction_apply_le hA x

/-- The defect operator of `0` is the identity operator. -/
@[simp, grind =]
theorem defectContraction_zero : defectContraction (0 : E₁ →L[𝕜] F₁) = 1 := by
  have h0 : ‖(0 : E₁ →L[𝕜] F₁)‖ ≤ 1 := by simp
  exact ((eq_defectContraction_iff h0).mpr
    ⟨nonneg_iff_isPositive.mpr isPositive_one, by simp [one_def]⟩).symm

/-- `defectContraction A` coincides with `CFC.sqrt (1 - A.adjoint ∘L A)` for every compatible real
algebra structure on `E₁ →L[𝕜] E₁`. -/
theorem defectContraction_eq_sqrt [Algebra ℝ (E₁ →L[𝕜] E₁)]
    [IsScalarTower ℝ 𝕜 (E₁ →L[𝕜] E₁)] {A : E₁ →L[𝕜] F₁} (hA : ‖A‖ ≤ 1) :
    defectContraction A = CFC.sqrt (1 - A.adjoint ∘L A) :=
  (CFC.sqrt_unique (defectContraction_comp_defectContraction hA)
    (defectContraction_nonneg A)).symm

end DefectContraction

/-! ### Halmos `2 × 2` unitary dilation -/

section HalmosDilation

variable {𝕜 E₁ F₁ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
  [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁] [CompleteSpace F₁]

/-- **Halmos's `2 × 2` unitary dilation** `[[A, D_{A*}], [D_A, -A*]]` of a bounded operator
`A : E₁ →L[𝕜] F₁`. When `‖A‖ ≤ 1`, this operator is unitary from `WithLp 2 (E₁ × F₁)` onto
`WithLp 2 (F₁ × E₁)`. -/
def halmosUnitaryDilation (A : E₁ →L[𝕜] F₁) :
    WithLp 2 (E₁ × F₁) →L[𝕜] WithLp 2 (F₁ × E₁) :=
  blockOp A (defectContraction A.adjoint) (defectContraction A) (-A.adjoint)

/-- Unfolds `halmosUnitaryDilation A` into its `2 × 2` block representation. -/
theorem halmosUnitaryDilation_def (A : E₁ →L[𝕜] F₁) :
    halmosUnitaryDilation A =
      blockOp A (defectContraction A.adjoint) (defectContraction A) (-A.adjoint) := rfl

/-- Pointwise evaluation of `halmosUnitaryDilation A`. -/
@[simp, grind =]
theorem halmosUnitaryDilation_apply (A : E₁ →L[𝕜] F₁) (x : WithLp 2 (E₁ × F₁)) :
    halmosUnitaryDilation A x =
      WithLp.toLp 2 (A x.fst + defectContraction A.adjoint x.snd,
        defectContraction A x.fst - A.adjoint x.snd) := by
  simp [halmosUnitaryDilation, sub_eq_add_neg]

/-- The adjoint of `halmosUnitaryDilation A` is `halmosUnitaryDilation A.adjoint`. -/
@[simp, grind =]
theorem adjoint_halmosUnitaryDilation (A : E₁ →L[𝕜] F₁) :
    (halmosUnitaryDilation A).adjoint = halmosUnitaryDilation A.adjoint := by
  simp [halmosUnitaryDilation]

/-- Left unitarity `(halmosUnitaryDilation A).adjoint ∘L halmosUnitaryDilation A = 1` when
`‖A‖ ≤ 1`. -/
theorem adjoint_comp_halmosUnitaryDilation {A : E₁ →L[𝕜] F₁} (hA : ‖A‖ ≤ 1) :
    (halmosUnitaryDilation A).adjoint ∘L halmosUnitaryDilation A = 1 := by
  have hAadj : ‖A.adjoint‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  have hint1 : A.adjoint ∘L defectContraction A.adjoint = defectContraction A ∘L A.adjoint := by
    simpa only [adjoint_adjoint] using comp_defectContraction_eq hAadj
  have hint2 : defectContraction A.adjoint ∘L A = A ∘L defectContraction A :=
    (comp_defectContraction_eq hA).symm
  rw [adjoint_halmosUnitaryDilation, halmosUnitaryDilation_def, halmosUnitaryDilation_def,
    adjoint_adjoint, ← blockOp_one, blockOp_comp_blockOp, blockOp_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [defectContraction_comp_defectContraction hA, add_sub_cancel]
  · rw [comp_neg, hint1, add_neg_cancel]
  · rw [neg_comp, hint2, add_neg_cancel]
  · rw [defectContraction_comp_defectContraction hAadj, adjoint_adjoint, neg_comp, comp_neg,
      neg_neg, sub_add_cancel]

/-- Right unitarity `halmosUnitaryDilation A ∘L (halmosUnitaryDilation A).adjoint = 1` when
`‖A‖ ≤ 1`. -/
theorem halmosUnitaryDilation_comp_adjoint {A : E₁ →L[𝕜] F₁} (hA : ‖A‖ ≤ 1) :
    halmosUnitaryDilation A ∘L (halmosUnitaryDilation A).adjoint = 1 := by
  have hAadj : ‖A.adjoint‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  have h := adjoint_comp_halmosUnitaryDilation hAadj
  rw [adjoint_halmosUnitaryDilation, adjoint_adjoint] at h
  rwa [adjoint_halmosUnitaryDilation]

/-- When `‖A‖ ≤ 1`, `halmosUnitaryDilation A` preserves `L²` norms. -/
theorem norm_halmosUnitaryDilation_apply {A : E₁ →L[𝕜] F₁} (hA : ‖A‖ ≤ 1)
    (x : WithLp 2 (E₁ × F₁)) :
    ‖halmosUnitaryDilation A x‖ = ‖x‖ := by
  have hsq : ‖halmosUnitaryDilation A x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h1 : ‖halmosUnitaryDilation A x‖ ^ 2 =
        RCLike.re ⟪halmosUnitaryDilation A x, halmosUnitaryDilation A x⟫_𝕜 := by
      rw [inner_self_eq_norm_sq]
    have h2 : ‖x‖ ^ 2 = RCLike.re ⟪x, x⟫_𝕜 := by
      rw [inner_self_eq_norm_sq]
    rw [h1, h2, ← adjoint_inner_right, ← comp_apply,
      adjoint_comp_halmosUnitaryDilation hA, one_apply_eq_self]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- When `‖A‖ ≤ 1`, `halmosUnitaryDilation A` is a contraction (`‖halmosUnitaryDilation A‖ ≤ 1`). -/
theorem opNorm_halmosUnitaryDilation_le_one {A : E₁ →L[𝕜] F₁} (hA : ‖A‖ ≤ 1) :
    ‖halmosUnitaryDilation A‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [norm_halmosUnitaryDilation_apply hA x, one_mul]

end HalmosDilation

/-! ### Parrott's `2 × 2` block contraction completion theorem -/

section ParrottCompletion

variable {𝕜 E₁ E₂ F₁ F₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
  [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁] [CompleteSpace F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂] [CompleteSpace F₂]

private lemma opNorm_blockOp_diag_le_one {X₁ X₂ Y₁ Y₂ : Type*}
    [NormedAddCommGroup X₁] [InnerProductSpace 𝕜 X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace 𝕜 X₂]
    [NormedAddCommGroup Y₁] [InnerProductSpace 𝕜 Y₁]
    [NormedAddCommGroup Y₂] [InnerProductSpace 𝕜 Y₂]
    {P : X₁ →L[𝕜] Y₁} {Q : X₂ →L[𝕜] Y₂} (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1) :
    ‖blockOp P 0 0 Q‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2]
  simp only [blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, zero_apply, add_zero, zero_add]
  have h1 : ‖P x.fst‖ ^ 2 ≤ ‖x.fst‖ ^ 2 := by
    have hle : ‖P x.fst‖ ≤ 1 * ‖x.fst‖ :=
      (P.le_opNorm x.fst).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg _))
    simpa only [one_mul] using (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hle
  have h2 : ‖Q x.snd‖ ^ 2 ≤ ‖x.snd‖ ^ 2 := by
    have hle : ‖Q x.snd‖ ≤ 1 * ‖x.snd‖ :=
      (Q.le_opNorm x.snd).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))
    simpa only [one_mul] using (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hle
  exact add_le_add h1 h2

omit [CompleteSpace E₂] in
private lemma exists_left_factor_defect_of_col_contraction
    {A : E₁ →L[𝕜] F₁} {C : E₁ →L[𝕜] F₂}
    (hcol : ‖blockOp A (0 : E₂ →L[𝕜] F₁) C (0 : E₂ →L[𝕜] F₂)‖ ≤ 1) :
    ∃ K : E₁ →L[𝕜] F₂, K ∘L defectContraction A = C ∧ ‖K‖ ≤ 1 := by
  have hA : ‖A‖ ≤ 1 := by
    simpa only [blockEntry11_blockOp] using
      (opNorm_blockEntry11_le (blockOp A (0 : E₂ →L[𝕜] F₁) C (0 : E₂ →L[𝕜] F₂))).trans hcol
  refine (forall_norm_le_iff_exists_comp_eq C (defectContraction A) zero_le_one).mp fun x₁ ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  let v : WithLp 2 (E₁ × E₂) := WithLp.toLp 2 (x₁, 0)
  have hv_norm : ‖v‖ ^ 2 = ‖x₁‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [v]
  have hcol_v : ‖A x₁‖ ^ 2 + ‖C x₁‖ ^ 2 ≤ ‖x₁‖ ^ 2 := by
    have hle : ‖blockOp A (0 : E₂ →L[𝕜] F₁) C (0 : E₂ →L[𝕜] F₂) v‖ ≤ 1 * ‖v‖ :=
      ((blockOp A (0 : E₂ →L[𝕜] F₁) C (0 : E₂ →L[𝕜] F₂)).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hcol (norm_nonneg _))
    rw [one_mul] at hle
    have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
    rw [WithLp.prod_norm_sq_eq_of_L2, hv_norm] at hsq
    simpa [v] using hsq
  have hdef := norm_defectContraction_apply_sq hA x₁
  linarith

/-- **Parrott's `2 × 2` Block Contraction Completion Theorem.** Given bounded Hilbert-space
operators `A : E₁ →L[𝕜] F₁`, `B : E₂ →L[𝕜] F₁`, and `C : E₁ →L[𝕜] F₂` whose first block row
`[A, B]` and first block column `[A; C]` are contractions
(`‖blockOp A B (0 : E₁ →L[𝕜] F₂) (0 : E₂ →L[𝕜] F₂)‖ ≤ 1` and
`‖blockOp A (0 : E₂ →L[𝕜] F₁) C (0 : E₂ →L[𝕜] F₂)‖ ≤ 1`), there exists `D : E₂ →L[𝕜] F₂` such
that `‖blockOp A B C D‖ ≤ 1`. -/
theorem exists_parrottCompletion
    (A : E₁ →L[𝕜] F₁) (B : E₂ →L[𝕜] F₁) (C : E₁ →L[𝕜] F₂)
    (hrow : ‖blockOp A B (0 : E₁ →L[𝕜] F₂) (0 : E₂ →L[𝕜] F₂)‖ ≤ 1)
    (hcol : ‖blockOp A (0 : E₂ →L[𝕜] F₁) C (0 : E₂ →L[𝕜] F₂)‖ ≤ 1) :
    ∃ D : E₂ →L[𝕜] F₂, ‖blockOp A B C D‖ ≤ 1 := by
  have hA : ‖A‖ ≤ 1 := by
    simpa only [blockEntry11_blockOp] using
      (opNorm_blockEntry11_le (blockOp A (0 : E₂ →L[𝕜] F₁) C (0 : E₂ →L[𝕜] F₂))).trans hcol
  obtain ⟨K₁, hK₁_comp, hK₁_norm⟩ := exists_left_factor_defect_of_col_contraction hcol
  have hrow_adj : ‖blockOp A.adjoint (0 : F₂ →L[𝕜] E₁) B.adjoint (0 : F₂ →L[𝕜] E₂)‖ ≤ 1 := by
    rw [← LinearIsometryEquiv.map_zero (adjoint (𝕜 := 𝕜) (E := E₁) (F := F₂)),
      ← LinearIsometryEquiv.map_zero (adjoint (𝕜 := 𝕜) (E := E₂) (F := F₂)), ← adjoint_blockOp,
      LinearIsometryEquiv.norm_map]
    exact hrow
  obtain ⟨L₂, hL₂_comp, hL₂_norm⟩ := exists_left_factor_defect_of_col_contraction hrow_adj
  let K₂ : E₂ →L[𝕜] F₁ := L₂.adjoint
  have hK₂_norm : ‖K₂‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  have hK₂_comp : defectContraction A.adjoint ∘L K₂ = B := by
    calc defectContraction A.adjoint ∘L K₂
        = (defectContraction A.adjoint).adjoint ∘L L₂.adjoint := by
          rw [adjoint_defectContraction]
      _ = (L₂ ∘L defectContraction A.adjoint).adjoint := (adjoint_comp _ _).symm
      _ = B.adjoint.adjoint := by rw [hL₂_comp]
      _ = B := adjoint_adjoint B
  refine ⟨-(K₁ ∘L A.adjoint ∘L K₂), ?_⟩
  have hfac : blockOp A B C (-(K₁ ∘L A.adjoint ∘L K₂)) =
      blockOp (1 : F₁ →L[𝕜] F₁) 0 0 K₁ ∘L halmosUnitaryDilation A ∘L
        blockOp (1 : E₁ →L[𝕜] E₁) 0 0 K₂ := by
    rw [halmosUnitaryDilation_def, blockOp_comp_blockOp, blockOp_comp_blockOp, blockOp_eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [one_def]
    · simp [one_def, hK₂_comp]
    · simp [one_def, hK₁_comp]
    · simp
  have h1_F₁ : ‖(1 : F₁ →L[𝕜] F₁)‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun x ↦ by simp
  have h1_E₁ : ‖(1 : E₁ →L[𝕜] E₁)‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun x ↦ by simp
  rw [hfac]
  calc ‖blockOp (1 : F₁ →L[𝕜] F₁) 0 0 K₁ ∘L halmosUnitaryDilation A ∘L
          blockOp (1 : E₁ →L[𝕜] E₁) 0 0 K₂‖
      ≤ ‖blockOp (1 : F₁ →L[𝕜] F₁) 0 0 K₁‖ *
          ‖halmosUnitaryDilation A ∘L blockOp (1 : E₁ →L[𝕜] E₁) 0 0 K₂‖ :=
        opNorm_comp_le _ _
    _ ≤ ‖blockOp (1 : F₁ →L[𝕜] F₁) 0 0 K₁‖ *
          (‖halmosUnitaryDilation A‖ * ‖blockOp (1 : E₁ →L[𝕜] E₁) 0 0 K₂‖) :=
        mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ 1 * (1 * 1) :=
        mul_le_mul (opNorm_blockOp_diag_le_one h1_F₁ hK₁_norm)
          (mul_le_mul (opNorm_halmosUnitaryDilation_le_one hA)
            (opNorm_blockOp_diag_le_one h1_E₁ hK₂_norm) (norm_nonneg _) zero_le_one)
          (by positivity) zero_le_one
    _ = 1 := by norm_num

end ParrottCompletion

/-! ### Simultaneous contractive extension of an operator and its adjoint -/

section SimultaneousExtension

variable {𝕜 E₁ E₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]

/-- **Simultaneous Contractive Extension of an Operator and Its Adjoint.** Let `M₁ ≤ E₁` and
`M₂ ≤ E₂` be closed subspaces of complete Hilbert spaces, and let `G₁ : M₁ →L[𝕜] E₂` and
`G₂ : M₂ →L[𝕜] E₁` be contractions (`‖G₁‖ ≤ 1`, `‖G₂‖ ≤ 1`) satisfying the compatibility
condition `⟪G₁ x, (y : E₂)⟫_𝕜 = ⟪(x : E₁), G₂ y⟫_𝕜` for all `x : M₁` and `y : M₂`. Then there
exists a global contraction `G : E₁ →L[𝕜] E₂` (`‖G‖ ≤ 1`) extending `G₁` on `M₁` whose adjoint
`G.adjoint` extends `G₂` on `M₂`. -/
theorem exists_contraction_extension_and_adjoint
    (M₁ : Submodule 𝕜 E₁) (M₂ : Submodule 𝕜 E₂) [CompleteSpace M₁] [CompleteSpace M₂]
    (G₁ : M₁ →L[𝕜] E₂) (G₂ : M₂ →L[𝕜] E₁)
    (hG₁ : ‖G₁‖ ≤ 1) (hG₂ : ‖G₂‖ ≤ 1)
    (hadj : ∀ (x : M₁) (y : M₂), ⟪G₁ x, (y : E₂)⟫_𝕜 = ⟪(x : E₁), G₂ y⟫_𝕜) :
    ∃ G : E₁ →L[𝕜] E₂, ‖G‖ ≤ 1 ∧
      (∀ x : M₁, G x = G₁ x) ∧ (∀ y : M₂, G.adjoint y = G₂ y) := by
  let e₁ : E₁ ≃ₗᵢ[𝕜] WithLp 2 (↥M₁ × ↥M₁ᗮ) := M₁.orthogonalDecomposition
  let e₂ : E₂ ≃ₗᵢ[𝕜] WithLp 2 (↥M₂ × ↥M₂ᗮ) := M₂.orthogonalDecomposition
  let A : ↥M₁ →L[𝕜] ↥M₂ := M₂.subtypeL.adjoint ∘L G₁
  let B : ↥M₁ᗮ →L[𝕜] ↥M₂ := G₂.adjoint ∘L M₁ᗮ.subtypeL
  let C : ↥M₁ →L[𝕜] ↥M₂ᗮ := M₂ᗮ.subtypeL.adjoint ∘L G₁
  have hAadj : A.adjoint = M₁.subtypeL.adjoint ∘L G₂ := by
    ext y : 1
    refine ext_inner_right 𝕜 fun x ↦ ?_
    have h1 : ⟪A.adjoint y, x⟫_𝕜 = ⟪(y : E₂), G₁ x⟫_𝕜 := by
      rw [adjoint_inner_left]
      simp [A, adjoint_inner_right]
    have h2 : ⟪(M₁.subtypeL.adjoint ∘L G₂) y, x⟫_𝕜 = ⟪G₂ y, (x : E₁)⟫_𝕜 := by
      simp [adjoint_inner_left]
    rw [h1, h2, ← inner_conj_symm, ← inner_conj_symm (G₂ y), hadj x y]
  have hcol : ‖blockOp A (0 : ↥M₁ᗮ →L[𝕜] ↥M₂) C (0 : ↥M₁ᗮ →L[𝕜] ↥M₂ᗮ)‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun u ↦ ?_
    have heq : blockOp A (0 : ↥M₁ᗮ →L[𝕜] ↥M₂) C (0 : ↥M₁ᗮ →L[𝕜] ↥M₂ᗮ) u = e₂ (G₁ u.fst) := by
      apply WithLp.ofLp_injective 2
      ext <;> simp [e₂, A, C, Submodule.adjoint_subtypeL]
    rw [one_mul, heq, e₂.norm_map]
    exact (G₁.le_opNorm u.fst).trans <|
      (mul_le_mul_of_nonneg_right hG₁ (norm_nonneg _)).trans <| by
        simpa only [one_mul] using WithLp.norm_fst_le (↥M₁) u
  have hrow : ‖blockOp A B (0 : ↥M₁ →L[𝕜] ↥M₂ᗮ) (0 : ↥M₁ᗮ →L[𝕜] ↥M₂ᗮ)‖ ≤ 1 := by
    rw [← LinearIsometryEquiv.norm_map adjoint
      (blockOp A B (0 : ↥M₁ →L[𝕜] ↥M₂ᗮ) (0 : ↥M₁ᗮ →L[𝕜] ↥M₂ᗮ))]
    simp only [adjoint_blockOp, LinearIsometryEquiv.map_zero]
    refine opNorm_le_bound _ zero_le_one fun v ↦ ?_
    have heq : blockOp A.adjoint (0 : ↥M₂ᗮ →L[𝕜] ↥M₁) B.adjoint (0 : ↥M₂ᗮ →L[𝕜] ↥M₁ᗮ) v =
        e₁ (G₂ v.fst) := by
      apply WithLp.ofLp_injective 2
      ext <;> simp [e₁, hAadj, B, adjoint_comp, adjoint_adjoint, Submodule.adjoint_subtypeL]
    rw [one_mul, heq, e₁.norm_map]
    exact (G₂.le_opNorm v.fst).trans <|
      (mul_le_mul_of_nonneg_right hG₂ (norm_nonneg _)).trans <| by
        simpa only [one_mul] using WithLp.norm_fst_le (↥M₂) v
  obtain ⟨D, hD⟩ := exists_parrottCompletion A B C hrow hcol
  let G : E₁ →L[𝕜] E₂ :=
    (e₂.symm : WithLp 2 (↥M₂ × ↥M₂ᗮ) →L[𝕜] E₂) ∘L blockOp A B C D ∘L
      (e₁ : E₁ →L[𝕜] WithLp 2 (↥M₁ × ↥M₁ᗮ))
  have he₁_norm : ‖(e₁ : E₁ →L[𝕜] WithLp 2 (↥M₁ × ↥M₁ᗮ))‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun u ↦ by simp
  have he₂_norm : ‖(e₂.symm : WithLp 2 (↥M₂ × ↥M₂ᗮ) →L[𝕜] E₂)‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun u ↦ by simp
  refine ⟨G, ?_, fun x ↦ ?_, fun y ↦ ?_⟩
  · calc ‖G‖
        ≤ ‖(e₂.symm : WithLp 2 (↥M₂ × ↥M₂ᗮ) →L[𝕜] E₂)‖ *
            ‖blockOp A B C D ∘L (e₁ : E₁ →L[𝕜] WithLp 2 (↥M₁ × ↥M₁ᗮ))‖ :=
          opNorm_comp_le _ _
      _ ≤ ‖(e₂.symm : WithLp 2 (↥M₂ × ↥M₂ᗮ) →L[𝕜] E₂)‖ *
            (‖blockOp A B C D‖ * ‖(e₁ : E₁ →L[𝕜] WithLp 2 (↥M₁ × ↥M₁ᗮ))‖) :=
          mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ 1 * (1 * 1) :=
          mul_le_mul he₂_norm
            (mul_le_mul hD he₁_norm (norm_nonneg _) zero_le_one)
            (by positivity) zero_le_one
      _ = 1 := by norm_num
  · have hx : e₁ (x : E₁) = WithLp.toLp 2 (x, 0) := by
      apply WithLp.ofLp_injective 2
      ext <;> simp [e₁, Submodule.starProjection_orthogonal_apply_eq_zero x.property]
    have hblk : blockOp A B C D (WithLp.toLp 2 (x, (0 : ↥M₁ᗮ))) = e₂ (G₁ x) := by
      apply WithLp.ofLp_injective 2
      ext <;> simp [e₂, A, C, Submodule.adjoint_subtypeL]
    simp [G, hx, hblk]
  · have hy : e₂ (y : E₂) = WithLp.toLp 2 (y, 0) := by
      apply WithLp.ofLp_injective 2
      ext <;> simp [e₂, Submodule.starProjection_orthogonal_apply_eq_zero y.property]
    have hGadj : G.adjoint =
        (e₁.symm : WithLp 2 (↥M₁ × ↥M₁ᗮ) →L[𝕜] E₁) ∘L
          blockOp A.adjoint C.adjoint B.adjoint D.adjoint ∘L
            (e₂ : E₂ →L[𝕜] WithLp 2 (↥M₂ × ↥M₂ᗮ)) := by
      simp only [G, adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm,
        LinearIsometryEquiv.symm_symm, adjoint_blockOp, comp_assoc]
    have hblk : blockOp A.adjoint C.adjoint B.adjoint D.adjoint
        (WithLp.toLp 2 (y, (0 : ↥M₂ᗮ))) = e₁ (G₂ y) := by
      apply WithLp.ofLp_injective 2
      ext <;> simp [e₁, hAadj, B, adjoint_comp, adjoint_adjoint, Submodule.adjoint_subtypeL]
    simp [hGadj, hy, hblk]

end SimultaneousExtension

/-! ### Concrete non-vacuity and sharpness witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

/-- Active non-vacuity witness on `EuclideanSpace ℂ (Fin 2)`: taking `A = (1/2) I` and
`B = C = (√3/2) I` satisfies the row and column contraction bounds, admits a contractive
completion, and forces every contractive completion `D` to be nonzero. -/
theorem exists_parrottCompletion_forced_nonzero_euclideanSpace_fin_two :
    ∃ (A B C : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧
      ‖blockOp A B (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ ≤ 1 ∧
      ‖blockOp A (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) C
        (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ ≤ 1 ∧
      (∀ D : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
        ‖blockOp A B C D‖ ≤ 1 → D ≠ 0) ∧
      ∃ D : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
        ‖blockOp A B C D‖ ≤ 1 := by
  let H := EuclideanSpace ℂ (Fin 2)
  let a : ℂ := ((1 / 2 : ℝ) : ℂ)
  let b : ℂ := ((Real.sqrt 3 / 2 : ℝ) : ℂ)
  let A : H →L[ℂ] H := a • 1
  let B : H →L[ℂ] H := b • 1
  let C : H →L[ℂ] H := b • 1
  let e₀ : H := EuclideanSpace.single 0 (1 : ℂ)
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    simp [e₀, Fin.sum_univ_two]
  have ha_norm : ‖a‖ = 1 / 2 := by
    simp only [a, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hb_norm : ‖b‖ = Real.sqrt 3 / 2 := by
    simp only [b, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 3 / 2)]
  have hsq_sum : (1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hrow : ‖blockOp A B (0 : H →L[ℂ] H) (0 : H →L[ℂ] H)‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    simp only [blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, zero_apply, add_zero, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, A, B, smul_apply,
      one_apply_eq_self]
    have htri : ‖a • x.fst + b • x.snd‖ ≤ (1 / 2) * ‖x.fst‖ + (Real.sqrt 3 / 2) * ‖x.snd‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, ha_norm, hb_norm]
    have hcs : ((1 / 2) * ‖x.fst‖ + (Real.sqrt 3 / 2) * ‖x.snd‖) ^ 2 ≤
        ((1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2) * (‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2) := by
      nlinarith [sq_nonneg ((1 / 2) * ‖x.snd‖ - (Real.sqrt 3 / 2) * ‖x.fst‖)]
    exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri).trans <|
      hcs.trans_eq (by rw [hsq_sum, one_mul])
  have hcol : ‖blockOp A (0 : H →L[ℂ] H) C (0 : H →L[ℂ] H)‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    simp only [blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, zero_apply, add_zero, A, C,
      smul_apply, one_apply_eq_self, norm_smul, ha_norm, hb_norm]
    have h1 : ((1 / 2) * ‖x.fst‖) ^ 2 + ((Real.sqrt 3 / 2) * ‖x.fst‖) ^ 2 = ‖x.fst‖ ^ 2 := by
      nlinarith [hsq_sum]
    nlinarith [sq_nonneg ‖x.snd‖]
  refine ⟨A, B, C, ?_, ?_, ?_, hrow, hcol, ?_, exists_parrottCompletion A B C hrow hcol⟩
  · intro h0
    have h := congr_arg (fun T : H →L[ℂ] H ↦ ‖T e₀‖) h0
    simp [A, norm_smul, ha_norm, he₀_norm] at h
  · intro h0
    have h := congr_arg (fun T : H →L[ℂ] H ↦ ‖T e₀‖) h0
    have hpos : 0 < Real.sqrt 3 / 2 := by positivity
    simp only [B, smul_apply, one_apply_eq_self, norm_smul, hb_norm, he₀_norm, mul_one,
      zero_apply, norm_zero] at h
    linarith
  · intro h0
    have h := congr_arg (fun T : H →L[ℂ] H ↦ ‖T e₀‖) h0
    have hpos : 0 < Real.sqrt 3 / 2 := by positivity
    simp only [C, smul_apply, one_apply_eq_self, norm_smul, hb_norm, he₀_norm, mul_one,
      zero_apply, norm_zero] at h
    linarith
  · intro D hD rfl
    let v : WithLp 2 (H × H) := WithLp.toLp 2 (e₀, e₀)
    have hv_sq : ‖v‖ ^ 2 = 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp only [v, WithLp.toLp_fst, WithLp.toLp_snd, he₀_norm, one_pow]
      norm_num
    have hle : ‖blockOp A B C (0 : H →L[ℂ] H) v‖ ≤ 1 * ‖v‖ :=
      ((blockOp A B C (0 : H →L[ℂ] H)).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
    rw [one_mul] at hle
    have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
    rw [WithLp.prod_norm_sq_eq_of_L2, hv_sq] at hsq
    simp only [v, blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, zero_apply, add_zero, A, B, C,
      smul_apply, one_apply_eq_self, ← add_smul, norm_smul, he₀_norm, mul_one] at hsq
    have hab : ‖a + b‖ = 1 / 2 + Real.sqrt 3 / 2 := by
      have hcast : a + b = ((1 / 2 + Real.sqrt 3 / 2 : ℝ) : ℂ) := by
        simp [a, b]
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hab, hb_norm] at hsq
    have hgt : 1 < Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    nlinarith [hsq_sum]

/-- Negative sharpness witness on `EuclideanSpace ℂ (Fin 2)`: when the row contraction hypothesis
fails (`A = 1`, `B = 1`, `C = 0`), no `D` makes `blockOp A B C D` a contraction. -/
theorem exists_not_parrottCompletion_of_row_norm_gt_one_euclideanSpace_fin_two :
    ∃ (A B C : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      1 < ‖blockOp A B (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ ∧
      ‖blockOp A (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) C
        (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ ≤ 1 ∧
      ∀ D : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
        ¬ ‖blockOp A B C D‖ ≤ 1 := by
  let H := EuclideanSpace ℂ (Fin 2)
  let e₀ : H := EuclideanSpace.single 0 (1 : ℂ)
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    simp [e₀, Fin.sum_univ_two]
  let v : WithLp 2 (H × H) := WithLp.toLp 2 (e₀, e₀)
  have hv_sq : ‖v‖ ^ 2 = 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [v, WithLp.toLp_fst, WithLp.toLp_snd, he₀_norm, one_pow]
    norm_num
  have hcol : ‖blockOp (1 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H)‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    simp only [blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, one_apply_eq_self, zero_apply,
      add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    linarith [sq_nonneg ‖x.snd‖]
  have hno (D : H →L[ℂ] H) (hD : ‖blockOp (1 : H →L[ℂ] H) 1 0 D‖ ≤ 1) : False := by
    have hle : ‖blockOp (1 : H →L[ℂ] H) 1 0 D v‖ ≤ 1 * ‖v‖ :=
      ((blockOp (1 : H →L[ℂ] H) 1 0 D).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
    rw [one_mul] at hle
    have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
    rw [WithLp.prod_norm_sq_eq_of_L2, hv_sq] at hsq
    simp only [v, blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, one_apply_eq_self, zero_apply,
      zero_add, ← two_smul ℂ e₀, norm_smul, Complex.norm_ofNat, he₀_norm, mul_one] at hsq
    nlinarith [sq_nonneg ‖D e₀‖]
  have hrow_gt : 1 < ‖blockOp (1 : H →L[ℂ] H) 1 (0 : H →L[ℂ] H) (0 : H →L[ℂ] H)‖ :=
    by_contra fun hle ↦ hno 0 (not_lt.mp hle)
  exact ⟨1, 1, 0, hrow_gt, hcol, hno⟩

end Witnesses

end ContinuousLinearMap

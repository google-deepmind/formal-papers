/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NormaloidOperator.Basic
public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded

import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Operator Transforms: Jordan Product, Duggal, Aluthge, and Mean Transforms

Hilbert-space operator-transform theory on bounded endomorphisms `H →L[𝕜] H` over `RCLike 𝕜`,
built on the canonical polar decomposition `T = T.polarFactor * T.modulus`: normalized Jordan
product `jordanProd`, `duggalTransform`, `aluthgeTransform`, `meanTransform`, unitary and
antiunitary conjugations, quasinormal/partial-isometry rigidity, finite-dimensional subspace
trace invariance, and `EuclideanSpace ℂ (Fin 2)` benchmark witnesses.

## Main definitions

- `PaperLib.ContinuousLinearMap.jordanProd`, `PaperLib.ContinuousLinearMap.duggalTransform`,
  `PaperLib.ContinuousLinearMap.aluthgeTransform`, `PaperLib.ContinuousLinearMap.meanTransform`.
- `PaperLib.LinearIsometryEquiv.unitaryConj`, `PaperLib.LinearIsometryEquiv.antiunitaryConj`.
- `PaperLib.ContinuousLinearMap.IsSupportedOnSubmodule`,
  `PaperLib.ContinuousLinearMap.subspaceTrace`.

## Main results

- `PaperLib.ContinuousLinearMap.commute_polarFactor_modulus_iff_isQuasinormal`,
  `PaperLib.ContinuousLinearMap.meanTransform_eq_self_iff`,
  `PaperLib.ContinuousLinearMap.IsQuasinormal.pow`,
  `PaperLib.ContinuousLinearMap.IsQuasinormal.isStarProjection_of_isIdempotentElem`,
  `PaperLib.ContinuousLinearMap.IsPartialIsometry.isStarProjection_of_isPositive`,
  `PaperLib.ContinuousLinearMap.mul_eq_zero_of_isPositive_of_anticommute`.
- `PaperLib.ContinuousLinearMap.subspaceTrace_rankOne`,
  `PaperLib.ContinuousLinearMap.subspaceTrace_meanTransform`.
- `PaperLib.ContinuousLinearMap.exists_meanTransform_ne_self_and_adjoint_meanTransform_ne`.

## References

- F. Chabbabi, R. E. Curto, and M. Mbekhta, *The mean transform and the mean limit of an
  operator*, Proc. Amer. Math. Soc. **147** (2018), no. 3, 1119–1133, `doi:10.1090/proc/14277`.
- C. Foiaş, I. B. Jung, E. Ko, and C. Pearcy, *Complete contractivity of maps associated with the
  Aluthge and Duggal transforms*, Pacific J. Math. **209** (2003), no. 2, 249–259,
  `doi:10.2140/pjm.2003.209.249`.
- I. B. Jung, E. Ko, and C. Pearcy, *Aluthge transforms of operators*, Integral Equations Operator
  Theory **37** (2000), no. 4, 437–448, `doi:10.1007/bf01192831`.
- S. H. Lee, W. Y. Lee, and J. Yoon, *The mean transform of bounded linear operators*, J. Math.
  Anal. Appl. **410** (2013), no. 1, 70–81, `doi:10.1016/j.jmaa.2013.08.003`.
* Fadil Chabbabi, *Commuting maps with the Mean Transform under Jordan product*,
  arXiv:2203.15715 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProduct InnerProductSpace ComplexConjugate

/-! ### Section 1: Normalized Jordan Product -/

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section JordanProdAlgebra
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The normalized **Jordan product** `(2 : 𝕜)⁻¹ • (A * B + B * A)` of bounded endomorphisms. -/
@[expose] noncomputable def jordanProd (A B : E →L[𝕜] E) : E →L[𝕜] E :=
  (2 : 𝕜)⁻¹ • (A * B + B * A)

/-- Definitional expansion of `PaperLib.ContinuousLinearMap.jordanProd`. -/
theorem jordanProd_def (A B : E →L[𝕜] E) : jordanProd A B = (2 : 𝕜)⁻¹ • (A * B + B * A) := rfl

/-- The normalized Jordan product is commutative. -/
theorem jordanProd_comm (A B : E →L[𝕜] E) : jordanProd A B = jordanProd B A := by
  rw [jordanProd_def, jordanProd_def, add_comm]

private lemma inv_two_smul_add_self (A : E →L[𝕜] E) : (2 : 𝕜)⁻¹ • (A + A) = A := by
  rw [← two_smul 𝕜 A, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

@[simp, grind =] theorem jordanProd_zero_left (B : E →L[𝕜] E) :
    jordanProd (0 : E →L[𝕜] E) B = 0 := by simp [jordanProd_def]

@[simp, grind =] theorem jordanProd_zero_right (A : E →L[𝕜] E) : jordanProd A 0 = 0 := by
  simp [jordanProd_def]

@[simp, grind =] theorem jordanProd_one_left (B : E →L[𝕜] E) :
    jordanProd (1 : E →L[𝕜] E) B = B := by
  rw [jordanProd_def, one_mul, mul_one, inv_two_smul_add_self]

@[simp, grind =] theorem jordanProd_one_right (A : E →L[𝕜] E) : jordanProd A 1 = A := by
  rw [jordanProd_comm, jordanProd_one_left]

@[simp, grind =] theorem jordanProd_self (A : E →L[𝕜] E) : jordanProd A A = A ^ 2 := by
  rw [jordanProd_def, ← sq, inv_two_smul_add_self]

@[simp, grind =] theorem jordanProd_neg_left (A B : E →L[𝕜] E) :
    jordanProd (-A) B = -(jordanProd A B) := by
  rw [jordanProd_def, jordanProd_def, neg_mul, mul_neg, ← neg_add, smul_neg]

@[simp, grind =] theorem jordanProd_neg_right (A B : E →L[𝕜] E) :
    jordanProd A (-B) = -(jordanProd A B) := by
  rw [jordanProd_comm A, jordanProd_neg_left, jordanProd_comm]

/-- Left additivity of the normalized Jordan product. -/
theorem jordanProd_add_left (A₁ A₂ B : E →L[𝕜] E) :
    jordanProd (A₁ + A₂) B = jordanProd A₁ B + jordanProd A₂ B := by
  rw [jordanProd_def, jordanProd_def, jordanProd_def, add_mul, mul_add, ← smul_add]; congr 1; abel

/-- Right additivity of the normalized Jordan product. -/
theorem jordanProd_add_right (A B₁ B₂ : E →L[𝕜] E) :
    jordanProd A (B₁ + B₂) = jordanProd A B₁ + jordanProd A B₂ := by
  rw [jordanProd_comm A, jordanProd_add_left, jordanProd_comm B₁, jordanProd_comm B₂]

/-- Left subtractivity of the normalized Jordan product. -/
theorem jordanProd_sub_left (A₁ A₂ B : E →L[𝕜] E) :
    jordanProd (A₁ - A₂) B = jordanProd A₁ B - jordanProd A₂ B := by
  rw [sub_eq_add_neg, jordanProd_add_left, jordanProd_neg_left, ← sub_eq_add_neg]

/-- Right subtractivity of the normalized Jordan product. -/
theorem jordanProd_sub_right (A B₁ B₂ : E →L[𝕜] E) :
    jordanProd A (B₁ - B₂) = jordanProd A B₁ - jordanProd A B₂ := by
  rw [sub_eq_add_neg, jordanProd_add_right, jordanProd_neg_right, ← sub_eq_add_neg]

/-- Left homogeneity of the normalized Jordan product. -/
theorem jordanProd_smul_left (c : 𝕜) (A B : E →L[𝕜] E) :
    jordanProd (c • A) B = c • jordanProd A B := by
  rw [jordanProd_def, jordanProd_def, smul_mul_assoc, mul_smul_comm, ← smul_add, smul_comm]

/-- Right homogeneity of the normalized Jordan product. -/
theorem jordanProd_smul_right (c : 𝕜) (A B : E →L[𝕜] E) :
    jordanProd A (c • B) = c • jordanProd A B := by
  rw [jordanProd_comm A, jordanProd_smul_left, jordanProd_comm]
end JordanProdAlgebra

section JordanProdAdjoint
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

@[simp, grind =] theorem adjoint_jordanProd (A B : E →L[𝕜] E) :
    (jordanProd A B).adjoint = jordanProd A.adjoint B.adjoint := by
  rw [jordanProd_def, jordanProd_def, adjoint.map_smulₛₗ, map_inv₀, map_ofNat, map_add,
    mul_def, mul_def, adjoint_comp, adjoint_comp, ← mul_def, ← mul_def, add_comm]

/-- Normalized Jordan product of an operator `A` with a self-rank-one operator `rankOne 𝕜 x x`. -/
theorem jordanProd_rankOne_self (A : E →L[𝕜] E) (x : E) :
    jordanProd A (InnerProductSpace.rankOne 𝕜 x x) =
      (2 : 𝕜)⁻¹ • (InnerProductSpace.rankOne 𝕜 (A x) x +
        InnerProductSpace.rankOne 𝕜 x (A.adjoint x)) := by
  rw [jordanProd_def, mul_def, mul_def, InnerProductSpace.comp_rankOne,
    InnerProductSpace.rankOne_comp]
end JordanProdAdjoint

end PaperLib.ContinuousLinearMap

namespace PaperLib.IsSelfAdjoint

section
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- The normalized Jordan product of two self-adjoint operators is self-adjoint. -/
theorem jordanProd {A B : E →L[𝕜] E} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    IsSelfAdjoint (PaperLib.ContinuousLinearMap.jordanProd A B) := by
  rw [isSelfAdjoint_iff, _root_.ContinuousLinearMap.star_eq_adjoint,
    PaperLib.ContinuousLinearMap.adjoint_jordanProd, hA.adjoint_eq, hB.adjoint_eq]

end

end PaperLib.IsSelfAdjoint

/-! ### Section 2: Duggal, Aluthge, and Mean Transforms -/

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section Transforms
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The modulus of the identity operator is `1`. -/
theorem modulus_one : (1 : H →L[𝕜] H).modulus = 1 := isPositive_one.modulus_eq

/-- The polar factor of the identity operator is `1`. -/
theorem polarFactor_one : (1 : H →L[𝕜] H).polarFactor = 1 :=
  (eq_polarFactor (by ext x; simp [modulus_one]) fun _ hx ↦ by simpa using hx).symm

/-- Every partial isometry on a Hilbert space is a contraction (`‖V‖ ≤ 1`). -/
theorem IsPartialIsometry.norm_le_one {V : H →L[𝕜] H} (hV : V.IsPartialIsometry) : ‖V‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hinner : ((‖V x‖ ^ 2 : ℝ) : 𝕜) = ⟪x, (V† ∘L V) x⟫_𝕜 := by
    rw [comp_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hle : ‖V x‖ ^ 2 ≤ ‖V† ∘L V‖ * ‖x‖ ^ 2 := by
    calc ‖V x‖ ^ 2 = ‖((‖V x‖ ^ 2 : ℝ) : 𝕜)‖ := by
          rw [RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg _)]
      _ = ‖⟪x, (V† ∘L V) x⟫_𝕜‖ := by rw [hinner]
      _ ≤ ‖x‖ * ‖(V† ∘L V) x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖V† ∘L V‖ * ‖x‖) := mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _)
      _ = ‖V† ∘L V‖ * ‖x‖ ^ 2 := by ring
  have hproj : ‖V† ∘L V‖ ≤ 1 := hV.isStarProjection_adjoint_comp_self.norm_le
  nlinarith [hle, hproj, sq_nonneg ‖x‖, norm_nonneg (V x), norm_nonneg x]

/-- The polar factor of any bounded operator is a contraction (`‖T.polarFactor‖ ≤ 1`). -/
theorem norm_polarFactor_le_one (T : H →L[𝕜] H) : ‖T.polarFactor‖ ≤ 1 :=
  IsPartialIsometry.norm_le_one T.isPartialIsometry_polarFactor

/-- The **Duggal transform** `|T| * U` of a bounded Hilbert-space endomorphism `T = U * |T|`. -/
@[expose] noncomputable def duggalTransform (T : H →L[𝕜] H) : H →L[𝕜] H :=
  T.modulus * T.polarFactor

/-- Definitional expansion of `PaperLib.ContinuousLinearMap.duggalTransform`. -/
theorem duggalTransform_def (T : H →L[𝕜] H) : duggalTransform T = T.modulus * T.polarFactor := rfl

@[simp, grind =] theorem duggalTransform_zero : duggalTransform (0 : H →L[𝕜] H) = 0 := by
  simp [duggalTransform_def]

@[simp, grind =] theorem duggalTransform_one : duggalTransform (1 : H →L[𝕜] H) = 1 := by
  simp [duggalTransform_def, modulus_one, polarFactor_one]

@[simp, grind =] theorem duggalTransform_smul (c : 𝕜) (T : H →L[𝕜] H) :
    duggalTransform (c • T) = c • duggalTransform T := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [duggalTransform_def, duggalTransform_def, modulus_smul, polarFactor_smul,
      smul_mul_smul_comm, mul_div_cancel₀ _ (by simp [hc])]

/-- The Duggal transform is norm-contractive: `‖duggalTransform T‖ ≤ ‖T‖`. -/
theorem norm_duggalTransform_le (T : H →L[𝕜] H) : ‖duggalTransform T‖ ≤ ‖T‖ :=
  calc ‖duggalTransform T‖ ≤ ‖T.modulus‖ * ‖T.polarFactor‖ := norm_mul_le _ _
    _ = ‖T‖ * ‖T.polarFactor‖ := by rw [T.norm_modulus]
    _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left (norm_polarFactor_le_one T) (norm_nonneg T)
    _ = ‖T‖ := mul_one _

section RealAlgebra
attribute [local instance] realAlgebra realIsScalarTower

/-- The **Aluthge transform** `|T|^{1/2} * U * |T|^{1/2}` of `T = U * |T|`. -/
@[expose] noncomputable def aluthgeTransform (T : H →L[𝕜] H) : H →L[𝕜] H :=
  CFC.sqrt T.modulus * T.polarFactor * CFC.sqrt T.modulus

@[simp, grind =] theorem aluthgeTransform_zero : aluthgeTransform (0 : H →L[𝕜] H) = 0 := by
  simp [aluthgeTransform]

@[simp, grind =] theorem aluthgeTransform_one : aluthgeTransform (1 : H →L[𝕜] H) = 1 := by
  simp [aluthgeTransform, modulus_one, polarFactor_one]

/-- The Aluthge transform is norm-contractive: `‖aluthgeTransform T‖ ≤ ‖T‖`. -/
theorem norm_aluthgeTransform_le (T : H →L[𝕜] H) : ‖aluthgeTransform T‖ ≤ ‖T‖ := by
  set R := CFC.sqrt T.modulus
  have hRsa : star R = R := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg T.modulus)).star_eq
  have hRsq : R * R = T.modulus := CFC.sqrt_mul_sqrt_self T.modulus T.modulus_nonneg
  have hnormR : ‖R‖ * ‖R‖ = ‖T‖ := by
    rw [← CStarRing.norm_star_mul_self, hRsa, hRsq, T.norm_modulus]
  calc ‖aluthgeTransform T‖ = ‖R * T.polarFactor * R‖ := rfl
    _ ≤ ‖R * T.polarFactor‖ * ‖R‖ := norm_mul_le _ _
    _ ≤ (‖R‖ * ‖T.polarFactor‖) * ‖R‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg R)
    _ ≤ (‖R‖ * 1) * ‖R‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (norm_polarFactor_le_one T) (norm_nonneg R)) (norm_nonneg R)
    _ = ‖T‖ := by rw [mul_one, hnormR]

private lemma exists_aluthgeTransform (T : H →L[𝕜] H) :
    ∃ R : H →L[𝕜] H, 0 ≤ R ∧ R * R = T.modulus ∧
      aluthgeTransform T = R * T.polarFactor * R :=
  ⟨CFC.sqrt T.modulus, CFC.sqrt_nonneg _, CFC.sqrt_mul_sqrt_self _ T.modulus_nonneg, rfl⟩
end RealAlgebra

/-- Definitional expansion of `PaperLib.ContinuousLinearMap.aluthgeTransform` in any compatible
real algebra structure on `H →L[𝕜] H` (including Mathlib's default instances at `𝕜 = ℝ` and
`𝕜 = ℂ`). -/
theorem aluthgeTransform_def [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
    (T : H →L[𝕜] H) :
    aluthgeTransform T = CFC.sqrt T.modulus * T.polarFactor * CFC.sqrt T.modulus := by
  obtain ⟨R, hR0, hRsq, hA⟩ := exists_aluthgeTransform T; rw [hA, CFC.sqrt_unique hRsq hR0]

/-- The **mean transform** `(2 : 𝕜)⁻¹ • (U * |T| + |T| * U)` of `T = U * |T|`. -/
@[expose] noncomputable def meanTransform (T : H →L[𝕜] H) : H →L[𝕜] H :=
  (2 : 𝕜)⁻¹ • (T.polarFactor * T.modulus + T.modulus * T.polarFactor)

/-- Definitional expansion of `PaperLib.ContinuousLinearMap.meanTransform`. -/
theorem meanTransform_def (T : H →L[𝕜] H) :
    meanTransform T = (2 : 𝕜)⁻¹ • (T.polarFactor * T.modulus + T.modulus * T.polarFactor) := rfl

/-- The mean transform is the normalized Jordan product of `T.polarFactor` and `T.modulus`. -/
theorem meanTransform_eq_jordanProd (T : H →L[𝕜] H) :
    meanTransform T = jordanProd T.polarFactor T.modulus := rfl

/-- The mean transform is `(2 : 𝕜)⁻¹ • (T + duggalTransform T)`. -/
theorem meanTransform_eq_add_duggalTransform (T : H →L[𝕜] H) :
    meanTransform T = (2 : 𝕜)⁻¹ • (T + duggalTransform T) := by
  rw [meanTransform_def, mul_def, T.polarFactor_comp_modulus, duggalTransform_def]

@[simp, grind =] theorem meanTransform_zero : meanTransform (0 : H →L[𝕜] H) = 0 := by
  simp [meanTransform_eq_add_duggalTransform]

@[simp, grind =] theorem meanTransform_one : meanTransform (1 : H →L[𝕜] H) = 1 := by
  rw [meanTransform_eq_add_duggalTransform, duggalTransform_one, inv_two_smul_add_self]

@[simp, grind =] theorem meanTransform_smul (c : 𝕜) (T : H →L[𝕜] H) :
    meanTransform (c • T) = c • meanTransform T := by
  rw [meanTransform_eq_add_duggalTransform, meanTransform_eq_add_duggalTransform,
    duggalTransform_smul, ← smul_add, smul_comm]

/-- The mean transform is norm-contractive: `‖meanTransform T‖ ≤ ‖T‖`. -/
theorem norm_meanTransform_le (T : H →L[𝕜] H) : ‖meanTransform T‖ ≤ ‖T‖ := by
  rw [meanTransform_eq_add_duggalTransform, norm_smul, norm_inv, RCLike.norm_ofNat]
  linarith [norm_add_le T (duggalTransform T), norm_duggalTransform_le T]

/-- Modulus of a rank-one operator `rankOne 𝕜 u v` (valid for all `u, v : H`). -/
theorem modulus_rankOne (u v : H) :
    (InnerProductSpace.rankOne 𝕜 u v).modulus =
      ((‖u‖ / ‖v‖ : ℝ) : 𝕜) • InnerProductSpace.rankOne 𝕜 v v := by
  refine (eq_modulus_iff.mpr ⟨?_, ?_⟩).symm
  · open ComplexOrder in
    exact (InnerProductSpace.isPositive_rankOne_self v).smul_of_nonneg
      (RCLike.ofReal_nonneg.mpr (by positivity))
  · rw [InnerProductSpace.adjoint_rankOne]
    by_cases hv : v = 0
    · simp [hv]
    · rw [smul_comp, comp_smul, InnerProductSpace.rankOne_comp_rankOne,
        InnerProductSpace.rankOne_comp_rankOne, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K, smul_smul, smul_smul]
      congr 1; push_cast; field_simp [norm_ne_zero_iff.mpr hv]

/-- Polar factor of a rank-one operator `rankOne 𝕜 u v` (valid for all `u, v : H`). -/
theorem polarFactor_rankOne (u v : H) :
    (InnerProductSpace.rankOne 𝕜 u v).polarFactor =
      (((‖u‖ * ‖v‖ : ℝ)⁻¹ : ℝ) : 𝕜) • InnerProductSpace.rankOne 𝕜 u v := by
  by_cases huv : u = 0 ∨ v = 0
  · rcases huv with rfl | rfl <;> simp
  · push Not at huv; obtain ⟨hu, hv⟩ := huv
    refine (eq_polarFactor ?_ fun x hx ↦ ?_).symm
    · rw [modulus_rankOne, smul_comp, comp_smul, InnerProductSpace.rankOne_comp_rankOne,
        inner_self_eq_norm_sq_to_K, smul_smul, smul_smul]
      suffices ((((‖u‖ * ‖v‖)⁻¹ : ℝ) : 𝕜) * ((‖u‖ / ‖v‖ : ℝ) : 𝕜) * (‖v‖ : 𝕜) ^ 2) = 1 by
        rw [this, one_smul]
      push_cast; field_simp [norm_ne_zero_iff.mpr hu, norm_ne_zero_iff.mpr hv]
    · simp only [LinearMap.mem_ker, coe_coe] at hx; simp [hx]

/-- Duggal transform of a rank-one operator `rankOne 𝕜 u v` (valid for all `u, v : H`). -/
theorem duggalTransform_rankOne (u v : H) :
    duggalTransform (InnerProductSpace.rankOne 𝕜 u v) =
      (((‖v‖ : 𝕜) ^ 2)⁻¹ * ⟪v, u⟫_𝕜) • InnerProductSpace.rankOne 𝕜 v v := by
  rw [duggalTransform_def, modulus_rankOne, polarFactor_rankOne, mul_def, smul_comp, comp_smul,
    InnerProductSpace.rankOne_comp_rankOne, smul_smul, smul_smul]
  by_cases hv : v = 0
  · simp [hv]
  · by_cases hu : u = 0
    · simp [hu]
    · have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      have hnvK : (‖v‖ : 𝕜) ≠ 0 := by exact_mod_cast hnv
      congr 1; push_cast; field_simp [norm_ne_zero_iff.mpr hu, hnv, hnvK]
end Transforms

end PaperLib.ContinuousLinearMap

/-! ### Section 3: Unitary and Antiunitary Operator Conjugations -/

namespace PaperLib.LinearIsometryEquiv

open _root_.LinearIsometryEquiv (symm_symm symm_apply_apply apply_symm_apply)

section ConjugationsAlgebra
variable {𝕜 H K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

section UnitaryAlgebra
variable (U : H ≃ₗᵢ[𝕜] K)

/-- **Unitary conjugation** `U ∘L T ∘L U.symm` of `T : H →L[𝕜] H` across `U : H ≃ₗᵢ[𝕜] K`. -/
@[expose] def unitaryConj (T : H →L[𝕜] H) : K →L[𝕜] K :=
  (U : H →L[𝕜] K).comp (T.comp (U.symm : K →L[𝕜] H))

/-- Definitional expansion of `PaperLib.LinearIsometryEquiv.unitaryConj`. -/
theorem unitaryConj_def (T : H →L[𝕜] H) :
    unitaryConj U T = (U : H →L[𝕜] K).comp (T.comp (U.symm : K →L[𝕜] H)) := rfl

@[simp, grind =] theorem unitaryConj_apply (T : H →L[𝕜] H) (y : K) :
    unitaryConj U T y = U (T (U.symm y)) := rfl

@[simp, grind =] theorem symm_unitaryConj (T : H →L[𝕜] H) :
    unitaryConj U.symm (unitaryConj U T) = T := by ext x; simp

/-- Unitary conjugation by `U : H ≃ₗᵢ[𝕜] K` is a bijection `(H →L[𝕜] H) → (K →L[𝕜] K)`. -/
theorem unitaryConj_bijective : Function.Bijective (unitaryConj U) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨unitaryConj U.symm, symm_unitaryConj U, fun S ↦ by simpa using symm_unitaryConj U.symm S⟩

@[simp, grind =] theorem unitaryConj_zero : unitaryConj U (0 : H →L[𝕜] H) = 0 := by ext y; simp

@[simp, grind =] theorem unitaryConj_one : unitaryConj U (1 : H →L[𝕜] H) = 1 := by ext y; simp

@[simp, grind =] theorem unitaryConj_add (A B : H →L[𝕜] H) :
    unitaryConj U (A + B) = unitaryConj U A + unitaryConj U B := by ext y; simp

@[simp, grind =] theorem unitaryConj_sub (A B : H →L[𝕜] H) :
    unitaryConj U (A - B) = unitaryConj U A - unitaryConj U B := by ext y; simp

@[simp, grind =] theorem unitaryConj_neg (A : H →L[𝕜] H) :
    unitaryConj U (-A) = -unitaryConj U A := by ext y; simp

@[simp, grind =] theorem unitaryConj_mul (A B : H →L[𝕜] H) :
    unitaryConj U (A * B) = unitaryConj U A * unitaryConj U B := by ext y; simp

@[simp, grind =] theorem unitaryConj_pow (T : H →L[𝕜] H) (n : ℕ) :
    unitaryConj U (T ^ n) = unitaryConj U T ^ n := by
  induction n with | zero => simp | succ n ih => rw [pow_succ, unitaryConj_mul, ih, pow_succ]

@[simp, grind =] theorem unitaryConj_smul (c : 𝕜) (T : H →L[𝕜] H) :
    unitaryConj U (c • T) = c • unitaryConj U T := by ext y; simp

@[simp, grind =] theorem unitaryConj_rankOne (x y : H) :
    unitaryConj U (InnerProductSpace.rankOne 𝕜 x y) =
      InnerProductSpace.rankOne 𝕜 (U x) (U y) := by
  ext z; simp [U.inner_map_eq_flip]

@[simp, grind =] theorem unitaryConj_jordanProd (A B : H →L[𝕜] H) :
    unitaryConj U (PaperLib.ContinuousLinearMap.jordanProd A B) =
      PaperLib.ContinuousLinearMap.jordanProd (unitaryConj U A) (unitaryConj U B) := by
  simp [PaperLib.ContinuousLinearMap.jordanProd_def]
end UnitaryAlgebra

section AntiunitaryAlgebra
variable (U : H ≃ₗᵢ⋆[𝕜] K)

private lemma inner_conj_map_map (x y : H) : ⟪U x, U y⟫_𝕜 = ⟪y, x⟫_𝕜 := by
  rw [← inner_conj_symm y x]
  have hI1 : U x - (RCLike.I : 𝕜) • U y = U (x + (RCLike.I : 𝕜) • y) := by
    rw [LinearIsometryEquiv.map_add, LinearIsometryEquiv.map_smulₛₗ, RCLike.conj_I, neg_smul,
      sub_eq_add_neg]
  have hI2 : U x + (RCLike.I : 𝕜) • U y = U (x - (RCLike.I : 𝕜) • y) := by
    rw [LinearIsometryEquiv.map_sub, LinearIsometryEquiv.map_smulₛₗ, RCLike.conj_I, neg_smul,
      sub_neg_eq_add]
  apply RCLike.ext
  · rw [RCLike.conj_re, re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four,
      re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four,
      ← LinearIsometryEquiv.map_add, ← LinearIsometryEquiv.map_sub, U.norm_map, U.norm_map]
  · rw [RCLike.conj_im, im_inner_eq_norm_sub_i_smul_mul_self_sub_norm_add_i_smul_mul_self_div_four,
      im_inner_eq_norm_sub_i_smul_mul_self_sub_norm_add_i_smul_mul_self_div_four, hI1, hI2,
      U.norm_map, U.norm_map]; ring

private lemma inner_conj_map_eq_flip (x : H) (y : K) : ⟪U x, y⟫_𝕜 = ⟪U.symm y, x⟫_𝕜 := by
  conv_lhs => rw [← U.apply_symm_apply y, inner_conj_map_map]

/-- **Antiunitary conjugation** `U ∘SL T ∘SL U.symm` of `T : H →L[𝕜] H` across `U : H ≃ₗᵢ⋆[𝕜] K`.
-/
@[expose] def antiunitaryConj (T : H →L[𝕜] H) : K →L[𝕜] K :=
  (U : H →L⋆[𝕜] K).comp (T.comp (U.symm : K →L⋆[𝕜] H))

/-- Definitional expansion of `PaperLib.LinearIsometryEquiv.antiunitaryConj`. -/
theorem antiunitaryConj_def (T : H →L[𝕜] H) :
    antiunitaryConj U T = (U : H →L⋆[𝕜] K).comp (T.comp (U.symm : K →L⋆[𝕜] H)) := rfl

@[simp, grind =] theorem antiunitaryConj_apply (T : H →L[𝕜] H) (y : K) :
    antiunitaryConj U T y = U (T (U.symm y)) := rfl

@[simp, grind =] theorem symm_antiunitaryConj (T : H →L[𝕜] H) :
    antiunitaryConj U.symm (antiunitaryConj U T) = T := by ext x; simp

/-- Antiunitary conjugation by `U : H ≃ₗᵢ⋆[𝕜] K` is a bijection `(H →L[𝕜] H) → (K →L[𝕜] K)`. -/
theorem antiunitaryConj_bijective : Function.Bijective (antiunitaryConj U) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨antiunitaryConj U.symm, symm_antiunitaryConj U,
      fun S ↦ by simpa using symm_antiunitaryConj U.symm S⟩

@[simp, grind =] theorem antiunitaryConj_zero : antiunitaryConj U (0 : H →L[𝕜] H) = 0 := by
  ext y; simp

@[simp, grind =] theorem antiunitaryConj_one : antiunitaryConj U (1 : H →L[𝕜] H) = 1 := by
  ext y; simp

@[simp, grind =] theorem antiunitaryConj_add (A B : H →L[𝕜] H) :
    antiunitaryConj U (A + B) = antiunitaryConj U A + antiunitaryConj U B := by ext y; simp

@[simp, grind =] theorem antiunitaryConj_sub (A B : H →L[𝕜] H) :
    antiunitaryConj U (A - B) = antiunitaryConj U A - antiunitaryConj U B := by ext y; simp

@[simp, grind =] theorem antiunitaryConj_neg (A : H →L[𝕜] H) :
    antiunitaryConj U (-A) = -antiunitaryConj U A := by ext y; simp

@[simp, grind =] theorem antiunitaryConj_mul (A B : H →L[𝕜] H) :
    antiunitaryConj U (A * B) = antiunitaryConj U A * antiunitaryConj U B := by ext y; simp

@[simp, grind =] theorem antiunitaryConj_pow (T : H →L[𝕜] H) (n : ℕ) :
    antiunitaryConj U (T ^ n) = antiunitaryConj U T ^ n := by
  induction n with | zero => simp | succ n ih => rw [pow_succ, antiunitaryConj_mul, ih, pow_succ]

@[simp, grind =] theorem antiunitaryConj_smul (c : 𝕜) (T : H →L[𝕜] H) :
    antiunitaryConj U (c • T) = conj c • antiunitaryConj U T := by
  ext y; simp [LinearIsometryEquiv.map_smulₛₗ]

@[simp, grind =] theorem antiunitaryConj_rankOne (x y : H) :
    antiunitaryConj U (InnerProductSpace.rankOne 𝕜 x y) =
      InnerProductSpace.rankOne 𝕜 (U x) (U y) := by
  ext z; simp only [antiunitaryConj_apply, InnerProductSpace.rankOne_apply,
    LinearIsometryEquiv.map_smulₛₗ]
  rw [inner_conj_symm, ← inner_conj_map_eq_flip]

@[simp, grind =] theorem antiunitaryConj_jordanProd (A B : H →L[𝕜] H) :
    antiunitaryConj U (PaperLib.ContinuousLinearMap.jordanProd A B) =
      PaperLib.ContinuousLinearMap.jordanProd (antiunitaryConj U A) (antiunitaryConj U B) := by
  simp [PaperLib.ContinuousLinearMap.jordanProd_def, map_ofNat]
end AntiunitaryAlgebra
end ConjugationsAlgebra

section ConjugationsComplete
variable {𝕜 H K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

section UnitaryComplete
variable (U : H ≃ₗᵢ[𝕜] K)

@[simp, grind =] theorem unitaryConj_adjoint (T : H →L[𝕜] H) :
    unitaryConj U T.adjoint = (unitaryConj U T).adjoint := by
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun a b ↦ ?_
  simp only [unitaryConj_apply]
  rw [U.inner_map_eq_flip, T.adjoint_inner_left, U.symm.inner_map_eq_flip, symm_symm]

@[simp, grind =] theorem unitaryConj_isSelfAdjoint_iff (T : H →L[𝕜] H) :
    IsSelfAdjoint (unitaryConj U T) ↔ IsSelfAdjoint T := by
  simp only [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint, ← unitaryConj_adjoint,
    (unitaryConj_bijective U).injective.eq_iff]

@[simp, grind =] theorem unitaryConj_isPositive_iff (T : H →L[𝕜] H) :
    (unitaryConj U T).IsPositive ↔ T.IsPositive := by
  simp only [ContinuousLinearMap.isPositive_iff', unitaryConj_isSelfAdjoint_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · simpa [U.inner_map_eq_flip] using h (U x)
  · simpa [U.inner_map_eq_flip] using h (U.symm y)

@[simp, grind =] theorem unitaryConj_isStarProjection_iff (T : H →L[𝕜] H) :
    IsStarProjection (unitaryConj U T) ↔ IsStarProjection T := by
  simp only [isStarProjection_iff, IsIdempotentElem, ← unitaryConj_mul,
    (unitaryConj_bijective U).injective.eq_iff, unitaryConj_isSelfAdjoint_iff]

@[simp, grind =] theorem unitaryConj_modulus (T : H →L[𝕜] H) :
    unitaryConj U T.modulus = (unitaryConj U T).modulus :=
  (ContinuousLinearMap.modulus_conj U U T).symm

@[simp, grind =] theorem unitaryConj_polarFactor (T : H →L[𝕜] H) :
    unitaryConj U T.polarFactor = (unitaryConj U T).polarFactor :=
  (ContinuousLinearMap.polarFactor_conj U U T).symm

@[simp, grind =] theorem unitaryConj_duggalTransform (T : H →L[𝕜] H) :
    unitaryConj U (PaperLib.ContinuousLinearMap.duggalTransform T) =
      PaperLib.ContinuousLinearMap.duggalTransform (unitaryConj U T) := by
  simp [PaperLib.ContinuousLinearMap.duggalTransform_def]

@[simp, grind =] theorem unitaryConj_meanTransform (T : H →L[𝕜] H) :
    unitaryConj U (PaperLib.ContinuousLinearMap.meanTransform T) =
      PaperLib.ContinuousLinearMap.meanTransform (unitaryConj U T) := by
  simp [PaperLib.ContinuousLinearMap.meanTransform_eq_jordanProd]
end UnitaryComplete

section AntiunitaryComplete
variable (U : H ≃ₗᵢ⋆[𝕜] K)

@[simp, grind =] theorem antiunitaryConj_adjoint (T : H →L[𝕜] H) :
    antiunitaryConj U T.adjoint = (antiunitaryConj U T).adjoint :=
  (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun a b ↦ by
    rw [antiunitaryConj_apply, antiunitaryConj_apply, inner_conj_map_eq_flip,
      T.adjoint_inner_right, ← inner_conj_map_map U (U.symm a), apply_symm_apply]

@[simp, grind =] theorem antiunitaryConj_isSelfAdjoint_iff (T : H →L[𝕜] H) :
    IsSelfAdjoint (antiunitaryConj U T) ↔ IsSelfAdjoint T := by
  simp [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint, ← antiunitaryConj_adjoint,
    (antiunitaryConj_bijective U).injective.eq_iff]

@[simp, grind =] theorem antiunitaryConj_isPositive_iff (T : H →L[𝕜] H) :
    (antiunitaryConj U T).IsPositive ↔ T.IsPositive := by
  simp only [ContinuousLinearMap.isPositive_iff', antiunitaryConj_isSelfAdjoint_iff]
  refine and_congr_right fun hT ↦ ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · have hx := h (U x)
    rwa [antiunitaryConj_apply, symm_apply_apply, inner_conj_map_map, ← T.adjoint_inner_left,
      hT.adjoint_eq] at hx
  · have hy := h (U.symm y)
    rwa [← hT.adjoint_eq, T.adjoint_inner_left, ← inner_conj_map_map U, apply_symm_apply] at hy

@[simp, grind =] theorem antiunitaryConj_isStarProjection_iff (T : H →L[𝕜] H) :
    IsStarProjection (antiunitaryConj U T) ↔ IsStarProjection T := by
  simp [isStarProjection_iff, IsIdempotentElem, ← antiunitaryConj_mul,
    (antiunitaryConj_bijective U).injective.eq_iff]

@[simp, grind =] theorem antiunitaryConj_modulus (T : H →L[𝕜] H) :
    antiunitaryConj U T.modulus = (antiunitaryConj U T).modulus := by
  refine ContinuousLinearMap.eq_modulus_iff.mpr
    ⟨(antiunitaryConj_isPositive_iff U T.modulus).mpr T.isPositive_modulus, ?_⟩
  rw [← ContinuousLinearMap.mul_def, ← antiunitaryConj_mul, ContinuousLinearMap.mul_def,
    T.modulus_comp_modulus, ← ContinuousLinearMap.mul_def, antiunitaryConj_mul,
    antiunitaryConj_adjoint, ContinuousLinearMap.mul_def]

@[simp, grind =] theorem antiunitaryConj_polarFactor (T : H →L[𝕜] H) :
    antiunitaryConj U T.polarFactor = (antiunitaryConj U T).polarFactor := by
  refine ContinuousLinearMap.eq_polarFactor ?_ fun y hy ↦ ?_
  · rw [← antiunitaryConj_modulus, ← ContinuousLinearMap.mul_def, ← antiunitaryConj_mul,
      ContinuousLinearMap.mul_def, T.polarFactor_comp_modulus]
  · have hy' : U.symm y ∈ T.ker := U.injective (by simpa [LinearMap.mem_ker] using hy)
    simp [T.polarFactor_apply_of_mem_ker hy']

@[simp, grind =] theorem antiunitaryConj_duggalTransform (T : H →L[𝕜] H) :
    antiunitaryConj U (PaperLib.ContinuousLinearMap.duggalTransform T) =
      PaperLib.ContinuousLinearMap.duggalTransform (antiunitaryConj U T) := by
  simp [PaperLib.ContinuousLinearMap.duggalTransform_def]

@[simp, grind =] theorem antiunitaryConj_meanTransform (T : H →L[𝕜] H) :
    antiunitaryConj U (PaperLib.ContinuousLinearMap.meanTransform T) =
      PaperLib.ContinuousLinearMap.meanTransform (antiunitaryConj U T) := by
  simp [PaperLib.ContinuousLinearMap.meanTransform_eq_jordanProd]
end AntiunitaryComplete
end ConjugationsComplete

end PaperLib.LinearIsometryEquiv

/-! ### Section 4: Quasinormal & Partial-Isometry Calculus -/

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section QuasinormalCalculus
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- A bounded Hilbert-space endomorphism `T` is quasinormal iff `T.polarFactor` commutes with
`T.modulus`. -/
theorem commute_polarFactor_modulus_iff_isQuasinormal (T : H →L[𝕜] H) :
    Commute T.polarFactor T.modulus ↔ T.IsQuasinormal := by
  rw [isQuasinormal_iff]; refine ⟨fun hc ↦ ?_, fun hQ ↦ ?_⟩
  · have hcomm : Commute (T.polarFactor * T.modulus) (T.modulus * T.modulus) :=
      (hc.mul_right hc).mul_left ((Commute.refl T.modulus).mul_right (Commute.refl _))
    simpa only [mul_def, T.polarFactor_comp_modulus, T.modulus_comp_modulus] using hcomm
  · have hcT : Commute T T.modulus := commute_modulus_of_commute hQ
    set D : H →L[𝕜] H := T.polarFactor * T.modulus - T.modulus * T.polarFactor
    have hker : T.ker ≤ D.ker := fun u hu ↦ by
      have hm : T.modulus u = 0 := LinearMap.mem_ker.mp (by rwa [ker_modulus])
      simp [D, hm, T.polarFactor_apply_of_mem_ker hu]
    have hrange : T.modulus.range ≤ D.ker := by
      rintro _ ⟨y, rfl⟩
      change T.polarFactor (T.modulus (T.modulus y)) -
        T.modulus (T.polarFactor (T.modulus y)) = 0
      rw [T.polarFactor_modulus_apply, T.polarFactor_modulus_apply]
      exact sub_eq_zero.mpr (DFunLike.congr_fun hcT.eq y)
    have horth : T.kerᗮ ≤ D.ker := T.topologicalClosure_range_modulus ▸
      T.modulus.range.topologicalClosure_minimal hrange D.isClosed_ker
    have hker0 : ∀ u ∈ T.ker, D u = 0 := fun u hu ↦ hker hu
    have horth0 : ∀ v ∈ T.kerᗮ, D v = 0 := fun v hv ↦ horth hv
    refine sub_eq_zero.mp (ext fun x ↦ ?_)
    have hx : x = T.ker.starProjection x + (x - T.ker.starProjection x) := by abel
    rw [hx, map_add, hker0 _ (T.ker.starProjection_apply_mem x),
      horth0 _ (T.ker.sub_starProjection_mem_orthogonal x), add_zero, zero_apply]

@[simp, grind =_] theorem duggalTransform_eq_self_iff (T : H →L[𝕜] H) :
    duggalTransform T = T ↔ T.IsQuasinormal := by
  rw [← commute_polarFactor_modulus_iff_isQuasinormal, Commute, SemiconjBy, duggalTransform_def]
  conv_lhs => rhs; rw [← T.polarFactor_comp_modulus, ← mul_def]
  exact eq_comm

/-- A bounded Hilbert-space operator equals its own mean transform iff it is quasinormal. -/
@[simp, grind =_] theorem meanTransform_eq_self_iff (T : H →L[𝕜] H) :
    meanTransform T = T ↔ T.IsQuasinormal := by
  rw [← duggalTransform_eq_self_iff, meanTransform_eq_add_duggalTransform]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, inv_two_smul_add_self]⟩
  have h2 : T + duggalTransform T = (2 : 𝕜) • T := by
    simpa [smul_smul, mul_inv_cancel₀ (two_ne_zero (α := 𝕜))] using congrArg ((2 : 𝕜) • ·) h
  rw [two_smul] at h2; exact add_left_cancel h2

/-- Every quasinormal operator is fixed by the Duggal transform. -/
theorem IsQuasinormal.duggalTransform_eq {T : H →L[𝕜] H} (hT : T.IsQuasinormal) :
    duggalTransform T = T := (duggalTransform_eq_self_iff T).mpr hT

/-- Every quasinormal operator is fixed by the mean transform. -/
theorem IsQuasinormal.meanTransform_eq {T : H →L[𝕜] H} (hT : T.IsQuasinormal) :
    meanTransform T = T := (meanTransform_eq_self_iff T).mpr hT

section RealAlgebra
attribute [local instance] realAlgebra realIsScalarTower

/-- Every quasinormal operator is fixed by the Aluthge transform. -/
theorem IsQuasinormal.aluthgeTransform_eq {T : H →L[𝕜] H} (hT : T.IsQuasinormal) :
    aluthgeTransform T = T := by
  have hc := (commute_polarFactor_modulus_iff_isQuasinormal T).mpr hT
  have hcsqrt : Commute T.polarFactor (CFC.sqrt T.modulus) :=
    (hc.symm.cfcₙ_nnreal NNReal.sqrt).symm
  calc aluthgeTransform T
      = T.polarFactor * (CFC.sqrt T.modulus * CFC.sqrt T.modulus) := by
        change CFC.sqrt T.modulus * T.polarFactor * CFC.sqrt T.modulus = _
        rw [← hcsqrt.eq, mul_assoc]
    _ = T := by rw [CFC.sqrt_mul_sqrt_self _ T.modulus_nonneg, mul_def, T.polarFactor_comp_modulus]
end RealAlgebra

end QuasinormalCalculus

end PaperLib.ContinuousLinearMap

namespace PaperLib

section MeanTransformNormalRigidity
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Every normal operator is fixed by the mean transform. -/
theorem IsStarNormal.meanTransform_eq {T : H →L[𝕜] H} (hT : IsStarNormal T) :
    ContinuousLinearMap.meanTransform T = T :=
  ContinuousLinearMap.IsQuasinormal.meanTransform_eq hT.isQuasinormal

/-- Every self-adjoint operator is fixed by the mean transform. -/
theorem IsSelfAdjoint.meanTransform_eq {T : H →L[𝕜] H} (hT : IsSelfAdjoint T) :
    ContinuousLinearMap.meanTransform T = T :=
  IsStarNormal.meanTransform_eq hT.isStarNormal

/-- Every star projection is fixed by the mean transform. -/
theorem IsStarProjection.meanTransform_eq {T : H →L[𝕜] H} (hT : IsStarProjection T) :
    ContinuousLinearMap.meanTransform T = T :=
  IsSelfAdjoint.meanTransform_eq hT.isSelfAdjoint

end MeanTransformNormalRigidity

end PaperLib

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section QuasinormalCalculusContinued
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Every positive operator is fixed by the mean transform. -/
theorem IsPositive.meanTransform_eq {T : H →L[𝕜] H} (hT : T.IsPositive) :
    meanTransform T = T :=
  PaperLib.IsSelfAdjoint.meanTransform_eq hT.isSelfAdjoint

/-- Any scalar multiple of a quasinormal operator is quasinormal. -/
theorem IsQuasinormal.smul {T : H →L[𝕜] H} (c : 𝕜) (hT : T.IsQuasinormal) :
    (c • T).IsQuasinormal := by
  rw [← meanTransform_eq_self_iff, meanTransform_smul, IsQuasinormal.meanTransform_eq hT]

private lemma adjoint_pow_mul_pow_of_isQuasinormal {T : H →L[𝕜] H} (hT : T.IsQuasinormal) :
    ∀ n : ℕ, (T ^ n).adjoint * T ^ n = (T.adjoint * T) ^ n
  | 0 => by simp [← star_eq_adjoint]
  | n + 1 => by
    have hcomm := ((isQuasinormal_iff T).mp hT).pow_right n
    have hadj : (T ^ (n + 1)).adjoint = T.adjoint * (T ^ n).adjoint := by
      simp [← star_eq_adjoint, pow_succ, star_mul]
    calc (T ^ (n + 1)).adjoint * T ^ (n + 1)
        = T.adjoint * ((T ^ n).adjoint * T ^ n) * T := by rw [hadj, pow_succ]; simp only [mul_assoc]
      _ = T.adjoint * ((T.adjoint * T) ^ n * T) := by
          rw [adjoint_pow_mul_pow_of_isQuasinormal hT n, mul_assoc]
      _ = (T.adjoint * T) ^ (n + 1) := by rw [← hcomm.eq, ← mul_assoc, ← pow_succ']

/-- Every natural power `T ^ n` of a quasinormal operator is quasinormal. -/
theorem IsQuasinormal.pow {T : H →L[𝕜] H} (hT : T.IsQuasinormal) (n : ℕ) :
    (T ^ n).IsQuasinormal := by
  rw [isQuasinormal_iff, adjoint_pow_mul_pow_of_isQuasinormal hT n]
  exact (((isQuasinormal_iff T).mp hT).pow_left n).pow_right n

/-- The square `T ^ 2` of a quasinormal operator is quasinormal. -/
theorem IsQuasinormal.sq {T : H →L[𝕜] H} (hT : T.IsQuasinormal) : (T ^ 2).IsQuasinormal :=
  IsQuasinormal.pow hT 2

/-- Every idempotent quasinormal operator on a Hilbert space is a star projection. -/
theorem IsQuasinormal.isStarProjection_of_isIdempotentElem {P : H →L[𝕜] H}
    (hP : P.IsQuasinormal) (hidem : IsIdempotentElem P) : IsStarProjection P := by
  have h1 : star P * (star P * P) = star P * P := by rw [← mul_assoc, ← star_mul, hidem.eq]
  have h2 : star P * P * P = star P * P := by rw [mul_assoc, hidem.eq]
  have hcomm : P * (star P * P) = star P * P := by
    rw [star_eq_adjoint, ((isQuasinormal_iff P).mp hP).eq, ← star_eq_adjoint, h2]
  have hcomm' : star P * P * star P = star P * P := by
    simpa only [star_mul, star_star, mul_assoc] using congrArg star hcomm
  have h3 : star P * P * (star P * P) = star P * P := by rw [← mul_assoc, hcomm', h2]
  set D : H →L[𝕜] H := P - star P * P
  have hDsq : star D * D = 0 := by
    rw [show star D = star P - star P * P by simp [D, star_mul]]
    calc (star P - star P * P) * (P - star P * P)
        = star P * P - star P * (star P * P) -
            (star P * P * P - star P * P * (star P * P)) := by noncomm_ring
      _ = 0 := by rw [h1, h2, h3]; abel
  have hD0 : D = 0 := norm_eq_zero.mp <| mul_self_eq_zero.mp <| by
    rw [← CStarRing.norm_star_mul_self, hDsq, norm_zero]
  exact ⟨hidem, by rw [sub_eq_zero.mp hD0]; exact IsSelfAdjoint.star_mul_self P⟩

/-- Every positive partial isometry on a Hilbert space is a star projection. -/
theorem IsPartialIsometry.isStarProjection_of_isPositive {V : H →L[𝕜] H}
    (hV : V.IsPartialIsometry) (hpos : V.IsPositive) : IsStarProjection V := by
  have hsa : V.adjoint = V := hpos.isSelfAdjoint.adjoint_eq
  have hproj : IsStarProjection (V * V) := by
    simpa only [hsa, mul_def] using hV.isStarProjection_adjoint_comp_self
  have hposVV : (V * V).IsPositive := by
    simpa only [hsa, mul_def] using isPositive_adjoint_comp_self V
  have hVV_mod : V * V = V.modulus := eq_modulus_iff.mpr ⟨hposVV, by
    rw [← mul_def, hproj.isIdempotentElem.eq, hsa, mul_def]⟩
  rwa [hVV_mod.trans hpos.modulus_eq] at hproj

/-- If a positive operator `A` anticommutes with `B` (`A * B + B * A = 0`), then both `A * B = 0`
and `B * A = 0`. -/
theorem mul_eq_zero_of_isPositive_of_anticommute {A B : H →L[𝕜] H}
    (hA : A.IsPositive) (hAB : A * B + B * A = 0) : A * B = 0 ∧ B * A = 0 := by
  have hBA' : B * A = -(A * B) := eq_neg_of_add_eq_zero_right hAB
  have hcomm_gram : Commute B (A† ∘L A) := by
    rw [hA.isSelfAdjoint.adjoint_eq, ← mul_def, Commute, SemiconjBy]
    calc B * (A * A) = -(A * B * A) := by rw [← mul_assoc, hBA', neg_mul]
      _ = (A * A) * B := by rw [mul_assoc A B A, hBA', mul_neg, neg_neg, mul_assoc]
  have hcomm : Commute B A := hA.modulus_eq ▸ commute_modulus_of_commute hcomm_gram
  have h2 : (2 : 𝕜) • (A * B) = 0 := by rw [two_smul]; nth_rw 2 [← hcomm.eq]; exact hAB
  have hAB0 : A * B = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
  exact ⟨hAB0, hcomm.eq.trans hAB0⟩
end QuasinormalCalculusContinued

/-! ### Section 5: Finite-Dimensional Reducing-Subspace Trace Invariance -/

section SubspaceSupportDefs
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- A bounded operator `T : H →L[𝕜] H` is **supported on `W`** when both `T` and `T.adjoint` have
ranges contained in `W`. -/
@[expose] def IsSupportedOnSubmodule (W : Submodule 𝕜 H) (T : H →L[𝕜] H) : Prop :=
  LinearMap.range (T : H →ₗ[𝕜] H) ≤ W ∧ LinearMap.range (T.adjoint : H →ₗ[𝕜] H) ≤ W

@[grind =] theorem isSupportedOnSubmodule_iff (W : Submodule 𝕜 H) (T : H →L[𝕜] H) :
    IsSupportedOnSubmodule W T ↔
      LinearMap.range (T : H →ₗ[𝕜] H) ≤ W ∧ LinearMap.range (T.adjoint : H →ₗ[𝕜] H) ≤ W :=
  Iff.rfl

@[simp] theorem IsSupportedOnSubmodule.zero (W : Submodule 𝕜 H) :
    IsSupportedOnSubmodule W (0 : H →L[𝕜] H) := by simp [isSupportedOnSubmodule_iff]
end SubspaceSupportDefs

section SubspaceSupportClosure
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {W : Submodule 𝕜 H}

/-- An operator supported on `W` maps every vector of `H` into `W`. -/
theorem IsSupportedOnSubmodule.apply_mem {T : H →L[𝕜] H} (hT : IsSupportedOnSubmodule W T)
    (x : H) : T x ∈ W := hT.1 ⟨x, rfl⟩

/-- An operator supported on `W` preserves `W`. -/
theorem IsSupportedOnSubmodule.mapsTo {T : H →L[𝕜] H} (hT : IsSupportedOnSubmodule W T) :
    ∀ x ∈ W, T x ∈ W := fun x _ ↦ hT.1 ⟨x, rfl⟩

/-- An operator supported on `W` vanishes on `Wᗮ`. -/
theorem IsSupportedOnSubmodule.apply_eq_zero_of_mem_orthogonal {T : H →L[𝕜] H}
    (hT : IsSupportedOnSubmodule W T) {x : H} (hx : x ∈ Wᗮ) : T x = 0 :=
  ext_inner_left 𝕜 fun y ↦ by
    rw [inner_zero_right, ← T.adjoint_inner_left]; exact hx (T.adjoint y) (hT.2 ⟨y, rfl⟩)

/-- Closure of `IsSupportedOnSubmodule W` under addition. -/
theorem IsSupportedOnSubmodule.add {A B : H →L[𝕜] H}
    (hA : IsSupportedOnSubmodule W A) (hB : IsSupportedOnSubmodule W B) :
    IsSupportedOnSubmodule W (A + B) :=
  ⟨by rintro _ ⟨x, rfl⟩; exact W.add_mem (hA.apply_mem x) (hB.apply_mem x),
   by rintro _ ⟨x, rfl⟩; simpa using W.add_mem (hA.2 ⟨x, rfl⟩) (hB.2 ⟨x, rfl⟩)⟩

/-- Closure of `IsSupportedOnSubmodule W` under negation. -/
theorem IsSupportedOnSubmodule.neg {A : H →L[𝕜] H} (hA : IsSupportedOnSubmodule W A) :
    IsSupportedOnSubmodule W (-A) :=
  ⟨by rintro _ ⟨x, rfl⟩; exact W.neg_mem (hA.apply_mem x),
   by rintro _ ⟨x, rfl⟩; simpa using W.neg_mem (hA.2 ⟨x, rfl⟩)⟩

/-- Closure of `IsSupportedOnSubmodule W` under subtraction. -/
theorem IsSupportedOnSubmodule.sub {A B : H →L[𝕜] H}
    (hA : IsSupportedOnSubmodule W A) (hB : IsSupportedOnSubmodule W B) :
    IsSupportedOnSubmodule W (A - B) := sub_eq_add_neg A B ▸ hA.add hB.neg

/-- Closure of `IsSupportedOnSubmodule W` under scalar multiplication. -/
theorem IsSupportedOnSubmodule.smul {A : H →L[𝕜] H} (c : 𝕜) (hA : IsSupportedOnSubmodule W A) :
    IsSupportedOnSubmodule W (c • A) :=
  ⟨by rintro _ ⟨x, rfl⟩; exact W.smul_mem c (hA.apply_mem x),
   by rintro _ ⟨x, rfl⟩; change (c • A).adjoint x ∈ W
      rw [adjoint.map_smulₛₗ, smul_apply]; exact W.smul_mem (conj c) (hA.2 ⟨x, rfl⟩)⟩

/-- Closure of `IsSupportedOnSubmodule W` under operator multiplication. -/
theorem IsSupportedOnSubmodule.mul {A B : H →L[𝕜] H}
    (hA : IsSupportedOnSubmodule W A) (hB : IsSupportedOnSubmodule W B) :
    IsSupportedOnSubmodule W (A * B) :=
  ⟨by rintro _ ⟨x, rfl⟩; exact hA.apply_mem (B x),
   by rintro _ ⟨x, rfl⟩; simpa [mul_def] using hB.2 ⟨A.adjoint x, rfl⟩⟩

/-- Closure of `IsSupportedOnSubmodule W` under taking the adjoint. -/
theorem IsSupportedOnSubmodule.adjoint {T : H →L[𝕜] H} (hT : IsSupportedOnSubmodule W T) :
    IsSupportedOnSubmodule W T.adjoint := ⟨hT.2, by simpa using hT.1⟩

/-- Closure of `IsSupportedOnSubmodule W` under the normalized Jordan product. -/
theorem IsSupportedOnSubmodule.jordanProd {A B : H →L[𝕜] H}
    (hA : IsSupportedOnSubmodule W A) (hB : IsSupportedOnSubmodule W B) :
    IsSupportedOnSubmodule W (PaperLib.ContinuousLinearMap.jordanProd A B) :=
  ((hA.mul hB).add (hB.mul hA)).smul (2 : 𝕜)⁻¹

/-- A rank-one operator `rankOne 𝕜 u v` with `u, v ∈ W` is supported on `W`. -/
theorem IsSupportedOnSubmodule.rankOne {u v : H} (hu : u ∈ W) (hv : v ∈ W) :
    IsSupportedOnSubmodule W (InnerProductSpace.rankOne 𝕜 u v) :=
  ⟨by rintro _ ⟨x, rfl⟩; exact W.smul_mem _ hu,
   by rw [InnerProductSpace.adjoint_rankOne]; rintro _ ⟨x, rfl⟩; exact W.smul_mem _ hv⟩

variable (W) in
@[simp, grind =] theorem isSupportedOnSubmodule_adjoint_iff (T : H →L[𝕜] H) :
    IsSupportedOnSubmodule W T.adjoint ↔ IsSupportedOnSubmodule W T :=
  ⟨fun h ↦ by simpa using h.adjoint, IsSupportedOnSubmodule.adjoint⟩

section CompleteSubmodule
variable [CompleteSpace W]

private lemma isSupportedOnSubmodule_cornerEmbedding (S : W →L[𝕜] W) :
    IsSupportedOnSubmodule W (W.subtypeₗᵢ.cornerEmbedding S) :=
  ⟨by rintro _ ⟨x, rfl⟩; simp,
   by rw [LinearIsometry.adjoint_cornerEmbedding]; rintro _ ⟨x, rfl⟩; simp⟩

private lemma eq_cornerEmbedding_restrict {T : H →L[𝕜] H} (hT : IsSupportedOnSubmodule W T) :
    T = W.subtypeₗᵢ.cornerEmbedding (T.restrict hT.mapsTo) := by
  set e := W.subtypeₗᵢ
  have headj : ∀ x : H, (e.toContinuousLinearMap.adjoint x : H) = W.starProjection x := fun x ↦ by
    suffices e.toContinuousLinearMap.adjoint x =
        ⟨W.starProjection x, W.starProjection_apply_mem x⟩ from congrArg Subtype.val this
    refine ext_inner_left 𝕜 fun w ↦ ?_
    rw [e.toContinuousLinearMap.adjoint_inner_right, Submodule.coe_inner]
    change ⟪(w : H), x⟫_𝕜 = ⟪(w : H), W.starProjection x⟫_𝕜
    conv_lhs => rw [← Submodule.starProjection_eq_self_iff.mpr w.property]
    exact Submodule.inner_starProjection_left_eq_right W (w : H) x
  ext x; rw [LinearIsometry.cornerEmbedding_apply_apply]
  change T x = T (e.toContinuousLinearMap.adjoint x : H); rw [headj x]
  have hx : x = W.starProjection x + (x - W.starProjection x) := by abel
  conv_lhs => rw [hx]
  rw [map_add, hT.apply_eq_zero_of_mem_orthogonal (W.sub_starProjection_mem_orthogonal x), add_zero]

private lemma isPositive_cornerEmbedding {S : W →L[𝕜] W} (hS : S.IsPositive) :
    (W.subtypeₗᵢ.cornerEmbedding S).IsPositive := by
  rw [LinearIsometry.cornerEmbedding_apply, compression_def, adjoint_adjoint]
  exact hS.conj_adjoint W.subtypeₗᵢ.toContinuousLinearMap

private lemma cornerEmbedding_modulus (S : W →L[𝕜] W) :
    (W.subtypeₗᵢ.cornerEmbedding S).modulus = W.subtypeₗᵢ.cornerEmbedding S.modulus := by
  refine (eq_modulus_iff.mpr ⟨isPositive_cornerEmbedding S.isPositive_modulus, ?_⟩).symm
  rw [← mul_def, ← LinearIsometry.cornerEmbedding_mul, mul_def, S.modulus_comp_modulus,
    ← mul_def, LinearIsometry.cornerEmbedding_mul, LinearIsometry.adjoint_cornerEmbedding,
    mul_def]

private lemma cornerEmbedding_polarFactor (S : W →L[𝕜] W) :
    (W.subtypeₗᵢ.cornerEmbedding S).polarFactor = W.subtypeₗᵢ.cornerEmbedding S.polarFactor := by
  refine (eq_polarFactor ?_ fun x hx ↦ ?_).symm
  · rw [cornerEmbedding_modulus, ← mul_def, ← LinearIsometry.cornerEmbedding_mul, mul_def,
      S.polarFactor_comp_modulus]
  · simp only [LinearMap.mem_ker, coe_coe, LinearIsometry.cornerEmbedding_apply_apply] at hx
    have hx' : W.subtypeₗᵢ.toContinuousLinearMap.adjoint x ∈ S.ker :=
      LinearMap.mem_ker.mpr (W.subtypeₗᵢ.injective (by simpa using hx))
    rw [LinearIsometry.cornerEmbedding_apply_apply, S.polarFactor_apply_of_mem_ker hx', map_zero]

private lemma restrict_cornerEmbedding (S : W →L[𝕜] W)
    (h : ∀ x ∈ W, W.subtypeₗᵢ.cornerEmbedding S x ∈ W) :
    (W.subtypeₗᵢ.cornerEmbedding S).restrict h = S := by
  ext w; change W.subtypeₗᵢ.cornerEmbedding S (W.subtypeₗᵢ w) = W.subtypeₗᵢ (S w)
  have hw : W.subtypeₗᵢ.toContinuousLinearMap.adjoint (W.subtypeₗᵢ w) = w :=
    DFunLike.congr_fun W.subtypeₗᵢ.adjoint_comp_self w
  rw [LinearIsometry.cornerEmbedding_apply_apply, hw]
end CompleteSubmodule

/-- The **subspace trace** of `T : H →L[𝕜] H` supported on a submodule `W` (coinciding with the
classical trace when `W` is finite-dimensional). -/
@[expose] noncomputable def subspaceTrace (W : Submodule 𝕜 H)
    (T : H →L[𝕜] H) (hT : IsSupportedOnSubmodule W T) : 𝕜 :=
  LinearMap.trace 𝕜 W (T.restrict (fun x (_ : x ∈ W) ↦ hT.1 ⟨x, rfl⟩))

/-- Definitional expansion of `PaperLib.ContinuousLinearMap.subspaceTrace`. -/
theorem subspaceTrace_def (W : Submodule 𝕜 H)
    (T : H →L[𝕜] H) (hT : IsSupportedOnSubmodule W T) :
    subspaceTrace W T hT = LinearMap.trace 𝕜 W (T.restrict (fun x (_ : x ∈ W) ↦ hT.1 ⟨x, rfl⟩)) :=
  rfl

/-- Proof-independent congruence for `subspaceTrace` along operator equality `T₁ = T₂`. -/
theorem subspaceTrace_eq_of_eq {T₁ T₂ : H →L[𝕜] H}
    (h₁ : IsSupportedOnSubmodule W T₁) (h₂ : IsSupportedOnSubmodule W T₂) (h : T₁ = T₂) :
    subspaceTrace W T₁ h₁ = subspaceTrace W T₂ h₂ := by subst h; rfl

@[simp, grind =] theorem subspaceTrace_zero (W : Submodule 𝕜 H)
    (h0 : IsSupportedOnSubmodule W (0 : H →L[𝕜] H)) : subspaceTrace W 0 h0 = 0 :=
  (congrArg (LinearMap.trace 𝕜 W) (by ext; rfl)).trans (map_zero _)

/-- Additivity of `subspaceTrace` on operators supported on `W`. -/
theorem subspaceTrace_add {A B : H →L[𝕜] H}
    (hA : IsSupportedOnSubmodule W A) (hB : IsSupportedOnSubmodule W B) :
    subspaceTrace W (A + B) (hA.add hB) = subspaceTrace W A hA + subspaceTrace W B hB :=
  (congrArg (LinearMap.trace 𝕜 W) (by ext; rfl)).trans (map_add _ _ _)

/-- Negation invariance of `subspaceTrace` on operators supported on `W`. -/
theorem subspaceTrace_neg {A : H →L[𝕜] H} (hA : IsSupportedOnSubmodule W A) :
    subspaceTrace W (-A) hA.neg = -subspaceTrace W A hA :=
  (congrArg (LinearMap.trace 𝕜 W) (by ext; rfl)).trans (map_neg _ _)

/-- Subtractivity of `subspaceTrace` on operators supported on `W`. -/
theorem subspaceTrace_sub {A B : H →L[𝕜] H}
    (hA : IsSupportedOnSubmodule W A) (hB : IsSupportedOnSubmodule W B) :
    subspaceTrace W (A - B) (hA.sub hB) = subspaceTrace W A hA - subspaceTrace W B hB :=
  (congrArg (LinearMap.trace 𝕜 W) (by ext; rfl)).trans (map_sub _ _ _)

/-- Scalar homogeneity of `subspaceTrace` on operators supported on `W`. -/
theorem subspaceTrace_smul (c : 𝕜) {A : H →L[𝕜] H} (hA : IsSupportedOnSubmodule W A) :
    subspaceTrace W (c • A) (hA.smul c) = c * subspaceTrace W A hA :=
  (congrArg (LinearMap.trace 𝕜 W) (by ext; rfl)).trans ((map_smul _ _ _).trans (smul_eq_mul _ _))

/-- The subspace trace of a rank-one operator `rankOne 𝕜 u v` supported on `W` is `⟪v, u⟫_𝕜`. -/
theorem subspaceTrace_rankOne [FiniteDimensional 𝕜 W] {u v : H} (hu : u ∈ W) (hv : v ∈ W) :
    subspaceTrace W (InnerProductSpace.rankOne 𝕜 u v)
      (IsSupportedOnSubmodule.rankOne hu hv) = ⟪v, u⟫_𝕜 :=
  (congrArg (LinearMap.trace 𝕜 W) (show ((InnerProductSpace.rankOne 𝕜 u v).restrict
    (IsSupportedOnSubmodule.rankOne hu hv).mapsTo : W →ₗ[𝕜] W) =
    (InnerProductSpace.rankOne 𝕜 (⟨u, hu⟩ : W) (⟨v, hv⟩ : W)).toLinearMap by ext w; rfl)).trans
    (InnerProductSpace.trace_rankOne _ _)

section FiniteSubmodule
variable [FiniteDimensional 𝕜 W]

/-- On a finite-dimensional submodule `W`, `IsSupportedOnSubmodule W` passes to `T.modulus`. -/
theorem IsSupportedOnSubmodule.modulus {T : H →L[𝕜] H} (hT : IsSupportedOnSubmodule W T) :
    IsSupportedOnSubmodule W T.modulus := by
  have := FiniteDimensional.completeSpace 𝕜 W
  rw [eq_cornerEmbedding_restrict hT, cornerEmbedding_modulus]
  exact isSupportedOnSubmodule_cornerEmbedding _

/-- On a finite-dimensional submodule `W`, `IsSupportedOnSubmodule W` passes to `T.polarFactor`. -/
theorem IsSupportedOnSubmodule.polarFactor {T : H →L[𝕜] H} (hT : IsSupportedOnSubmodule W T) :
    IsSupportedOnSubmodule W T.polarFactor := by
  have := FiniteDimensional.completeSpace 𝕜 W
  rw [eq_cornerEmbedding_restrict hT, cornerEmbedding_polarFactor]
  exact isSupportedOnSubmodule_cornerEmbedding _

/-- On a finite-dimensional submodule `W`, `IsSupportedOnSubmodule W` passes to
`duggalTransform T`. -/
theorem IsSupportedOnSubmodule.duggalTransform {T : H →L[𝕜] H} (hT : IsSupportedOnSubmodule W T) :
    IsSupportedOnSubmodule W (duggalTransform T) := hT.modulus.mul hT.polarFactor

/-- On a finite-dimensional submodule `W`, `IsSupportedOnSubmodule W` passes to
`meanTransform T`. -/
theorem IsSupportedOnSubmodule.meanTransform {T : H →L[𝕜] H} (hT : IsSupportedOnSubmodule W T) :
    IsSupportedOnSubmodule W (meanTransform T) := hT.polarFactor.jordanProd hT.modulus

/-- On a finite-dimensional supporting subspace `W`, `duggalTransform` preserves `subspaceTrace`. -/
theorem subspaceTrace_duggalTransform {T : H →L[𝕜] H} (hT : IsSupportedOnSubmodule W T) :
    subspaceTrace W (duggalTransform T) hT.duggalTransform = subspaceTrace W T hT := by
  have := FiniteDimensional.completeSpace 𝕜 W
  set T₀ : W →L[𝕜] W := T.restrict hT.mapsTo
  have hdug : duggalTransform T = W.subtypeₗᵢ.cornerEmbedding (duggalTransform T₀) := by
    rw [duggalTransform_def, duggalTransform_def, LinearIsometry.cornerEmbedding_mul,
      ← cornerEmbedding_modulus, ← cornerEmbedding_polarFactor, ← eq_cornerEmbedding_restrict hT]
  have hr : (duggalTransform T).restrict hT.duggalTransform.mapsTo = duggalTransform T₀ := by
    simpa only [← hdug] using restrict_cornerEmbedding (duggalTransform T₀)
      (fun x _ ↦ by rw [← hdug]; exact hT.duggalTransform.1 ⟨x, rfl⟩)
  have hmul1 : (duggalTransform T₀ : W →ₗ[𝕜] W) =
      (T₀.modulus : W →ₗ[𝕜] W) * (T₀.polarFactor : W →ₗ[𝕜] W) := rfl
  have hmul2 : (T₀ : W →ₗ[𝕜] W) =
      (T₀.polarFactor : W →ₗ[𝕜] W) * (T₀.modulus : W →ₗ[𝕜] W) := by
    conv_lhs => rw [← T₀.polarFactor_comp_modulus]
    rfl
  change LinearMap.trace 𝕜 W ((duggalTransform T).restrict hT.duggalTransform.mapsTo) =
    LinearMap.trace 𝕜 W T₀
  rw [hr, hmul1, LinearMap.trace_mul_comm, ← hmul2]

/-- On a finite-dimensional supporting subspace `W`, `meanTransform` preserves `subspaceTrace`:
`subspaceTrace W (meanTransform T) hT.meanTransform = subspaceTrace W T hT`. -/
theorem subspaceTrace_meanTransform {T : H →L[𝕜] H} (hT : IsSupportedOnSubmodule W T) :
    subspaceTrace W (meanTransform T) hT.meanTransform = subspaceTrace W T hT := by
  rw [subspaceTrace_eq_of_eq hT.meanTransform ((hT.add hT.duggalTransform).smul (2 : 𝕜)⁻¹)
    (meanTransform_eq_add_duggalTransform T),
    subspaceTrace_smul (2 : 𝕜)⁻¹ (hT.add hT.duggalTransform),
    subspaceTrace_add hT hT.duggalTransform, subspaceTrace_duggalTransform hT, ← two_mul,
    inv_mul_cancel_left₀ two_ne_zero]
end FiniteSubmodule
end SubspaceSupportClosure

/-! ### Section 6: Concrete Benchmark Witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

private noncomputable def fin2RankOneWitness :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  InnerProductSpace.rankOne ℂ
    (EuclideanSpace.single 0 (1 : ℂ) + EuclideanSpace.single 1 (1 : ℂ))
    (EuclideanSpace.single 0 (1 : ℂ))

private lemma duggalTransform_fin2RankOneWitness :
    duggalTransform fin2RankOneWitness =
      InnerProductSpace.rankOne ℂ (EuclideanSpace.single 0 (1 : ℂ))
        (EuclideanSpace.single 0 (1 : ℂ)) := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hi : ⟪e₀, e₀ + e₁⟫_ℂ = 1 := by
    simp [e₀, e₁, inner_add_right, EuclideanSpace.inner_single_left]
  change duggalTransform (InnerProductSpace.rankOne ℂ (e₀ + e₁) e₀) =
    InnerProductSpace.rankOne ℂ e₀ e₀
  rw [duggalTransform_rankOne, he₀, hi]; simp

private lemma meanTransform_fin2RankOneWitness_ne_self :
    meanTransform fin2RankOneWitness ≠ fin2RankOneWitness := by
  intro h; let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  have eval1 := congrArg (fun f : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    (f e₀).ofLp 1) h
  rw [meanTransform_eq_add_duggalTransform, duggalTransform_fin2RankOneWitness] at eval1
  simp only [fin2RankOneWitness, smul_apply, add_apply, InnerProductSpace.rankOne_apply, e₀]
    at eval1
  have h00 : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℂ),
      EuclideanSpace.single (0 : Fin 2) (1 : ℂ)⟫_ℂ = 1 := by simp
  rw [h00] at eval1
  simp only [one_smul, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply,
    PiLp.single_apply] at eval1
  norm_num at eval1

private lemma meanTransform_adjoint_fin2RankOneWitness_ne :
    meanTransform fin2RankOneWitness.adjoint ≠ (meanTransform fin2RankOneWitness).adjoint := by
  intro h
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let u : EuclideanSpace ℂ (Fin 2) := e₀ + e₁
  have hu_norm_sq : (RCLike.ofReal ‖u‖ : ℂ) ^ 2 = 2 := by
    have horth : ⟪e₀, e₁⟫_ℂ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
    have hsq : ‖u‖ ^ 2 = ‖e₀‖ ^ 2 + ‖e₁‖ ^ 2 := by
      simpa [u, sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero e₀ e₁ horth
    have h2 : ‖u‖ ^ 2 = 2 := by simp [hsq, e₀, e₁]; norm_num
    rw [← map_pow, h2]; simp
  have hi : ⟪u, e₀⟫_ℂ = 1 := by simp [u, e₀, e₁, inner_add_left, EuclideanSpace.inner_single_left]
  have hMT_adj : (meanTransform fin2RankOneWitness).adjoint =
      (2 : ℂ)⁻¹ • (InnerProductSpace.rankOne ℂ e₀ u + InnerProductSpace.rankOne ℂ e₀ e₀) := by
    rw [meanTransform_eq_add_duggalTransform, duggalTransform_fin2RankOneWitness,
      adjoint.map_smulₛₗ, map_inv₀, map_ofNat, map_add]
    change (2 : ℂ)⁻¹ • ((InnerProductSpace.rankOne ℂ u e₀).adjoint +
      (InnerProductSpace.rankOne ℂ e₀ e₀).adjoint) = _
    rw [InnerProductSpace.adjoint_rankOne, InnerProductSpace.adjoint_rankOne]
  have hMTadj : meanTransform fin2RankOneWitness.adjoint =
      (2 : ℂ)⁻¹ • (InnerProductSpace.rankOne ℂ e₀ u +
        (2 : ℂ)⁻¹ • InnerProductSpace.rankOne ℂ u u) := by
    rw [show fin2RankOneWitness.adjoint = InnerProductSpace.rankOne ℂ e₀ u from
      InnerProductSpace.adjoint_rankOne u e₀,
      meanTransform_eq_add_duggalTransform, duggalTransform_rankOne, hu_norm_sq, hi, mul_one]
  have eval1 := congrArg (fun f : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    (f e₀).ofLp 1) h
  rw [hMTadj, hMT_adj] at eval1
  have h00 : ⟪e₀, e₀⟫_ℂ = 1 := by simp [e₀]
  simp only [smul_apply, add_apply, InnerProductSpace.rankOne_apply, hi, h00] at eval1
  simp only [u, e₀, e₁, one_smul, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply,
    PiLp.single_apply] at eval1
  norm_num at eval1

/-- Existence of a bounded linear operator `T` on `EuclideanSpace ℂ (Fin 2)` such that
`meanTransform T ≠ T` and `meanTransform T.adjoint ≠ (meanTransform T).adjoint`. -/
theorem exists_meanTransform_ne_self_and_adjoint_meanTransform_ne :
    ∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      meanTransform T ≠ T ∧ meanTransform T.adjoint ≠ (meanTransform T).adjoint :=
  ⟨fin2RankOneWitness, meanTransform_fin2RankOneWitness_ne_self,
    meanTransform_adjoint_fin2RankOneWitness_ne⟩
end Witnesses

end PaperLib.ContinuousLinearMap

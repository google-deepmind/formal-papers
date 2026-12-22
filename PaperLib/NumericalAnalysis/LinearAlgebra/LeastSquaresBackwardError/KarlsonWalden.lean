module

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquaresBackwardError.Spectral
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
import PaperLib.NumericalAnalysis.LinearAlgebra.SketchedLeastSquares
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Karlson–Waldén Estimators for Linear Least-Squares Backward Error

Single- and multiple-right-hand-side Karlson–Waldén backward-error estimators over `ℝ`:

1. **Single-right-hand-side Karlson–Waldén estimator (`Matrix.karlsonWaldenVec`)**:
   Rayleigh-quotient supremum
   `ν(A, r) = sup_{‖p‖₂ = 1} |p ⬝ᵥ (Aᵀ *ᵥ r)| / √(‖A *ᵥ p‖₂ ^ 2 + ‖r‖₂ ^ 2)`
   and closed-form `CFC.sqrt` equivalence `Matrix.karlsonWaldenVec_eq_cfcSqrt`.
2. **Multiple-right-hand-side Karlson–Waldén estimator (`Matrix.karlsonWalden`)**:
   definition via right singular vectors of `R`, equivalence with
   `TauCeti`'s `LinearMap.rightSingularBasis` (`Matrix.karlsonWalden_eq_rightSingularBasis`),
   variational characterization `Matrix.karlsonWalden_eq_sInf`, symmetry
   `Matrix.karlsonWalden_comm`, and the two-sided sharp equivalence
   `karlsonWalden A R ≤ lsBinaryBackwardError A R ≤ √2 * karlsonWalden A R`
   (`Matrix.karlsonWalden_le_lsBinaryBackwardError`,
   `Matrix.lsBinaryBackwardError_le_sqrt_two_mul_karlsonWalden`).

## Main declarations

- `Matrix.karlsonWaldenVec`, `Matrix.karlsonWaldenVec_def`, `Matrix.karlsonWaldenVec_nonneg`,
  `Matrix.karlsonWaldenVec_zero_rhs`, `Matrix.karlsonWaldenVec_zero_left`,
  `Matrix.karlsonWaldenVec_neg_rhs`, `Matrix.karlsonWaldenVec_eq_cfcSqrt`,
  `Matrix.karlsonWaldenVec_sq_eq_dotProduct`.
- `Matrix.isHermitian_transpose_mul_self`, `Matrix.karlsonWalden`,
  `Matrix.karlsonWalden_def`, `Matrix.karlsonWalden_nonneg`, `Matrix.karlsonWalden_sq`,
  `Matrix.karlsonWalden_eq_rightSingularBasis`, `Matrix.karlsonWalden_eq_sInf`,
  `Matrix.karlsonWalden_comm`, `Matrix.karlsonWalden_mul_right_of_mul_transpose_eq_one`,
  `Matrix.karlsonWalden_mul_left_of_mul_transpose_eq_one`,
  `Matrix.karlsonWalden_le_lsBinaryBackwardError`,
  `Matrix.lsBinaryBackwardError_le_sqrt_two_mul_karlsonWalden`,
  `Matrix.karlsonWalden_replicateCol`, `Matrix.karlsonWaldenVec_le_lsBinaryBackwardError`,
  `Matrix.lsBinaryBackwardError_replicateCol_le_sqrt_two_mul_karlsonWaldenVec`.

## References

* Eric Hallman, *A Variational Equation and Lower Bound for the Linear Least-Squares Backward
  Error*, arXiv:2605.09211 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius MatrixOrder

namespace Matrix

/-! ### 1. Single-right-hand-side Karlson–Waldén estimator -/

section KarlsonWaldenVec

/-- Single-right-hand-side Karlson–Waldén backward-error estimator
`ν(A, r) = sup_{‖p‖₂ = 1} |p ⬝ᵥ (Aᵀ *ᵥ r)| / √(‖A *ᵥ p‖₂ ^ 2 + ‖r‖₂ ^ 2)`. -/
noncomputable def karlsonWaldenVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (r : m → ℝ) : ℝ :=
  sSup {x : ℝ | ∃ p : n → ℝ, ‖WithLp.toLp 2 p‖ = 1 ∧
    x = |dotProduct p (Aᵀ *ᵥ r)| /
      Real.sqrt (‖WithLp.toLp 2 (A *ᵥ p)‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2)}

/-- Definitional formula for `Matrix.karlsonWaldenVec`. -/
theorem karlsonWaldenVec_def {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (r : m → ℝ) :
    karlsonWaldenVec A r =
      sSup {x : ℝ | ∃ p : n → ℝ, ‖WithLp.toLp 2 p‖ = 1 ∧
        x = |dotProduct p (Aᵀ *ᵥ r)| /
          Real.sqrt (‖WithLp.toLp 2 (A *ᵥ p)‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2)} := rfl

/-- Nonnegativity of `Matrix.karlsonWaldenVec`. -/
theorem karlsonWaldenVec_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (r : m → ℝ) :
    0 ≤ karlsonWaldenVec A r := by
  apply Real.sSup_nonneg
  rintro _ ⟨p, _, rfl⟩
  positivity

/-- When `r = 0`, `Matrix.karlsonWaldenVec A 0 = 0`. -/
@[simp, grind =]
theorem karlsonWaldenVec_zero_rhs {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    karlsonWaldenVec A 0 = 0 := by
  apply le_antisymm _ (karlsonWaldenVec_nonneg A 0)
  apply Real.sSup_le _ le_rfl
  rintro _ ⟨p, _, rfl⟩
  simp

/-- When `A = 0`, `Matrix.karlsonWaldenVec 0 r = 0`. -/
@[simp, grind =]
theorem karlsonWaldenVec_zero_left {m n : Type*} [Fintype m] [Fintype n]
    (r : m → ℝ) :
    karlsonWaldenVec (0 : Matrix m n ℝ) r = 0 := by
  apply le_antisymm _ (karlsonWaldenVec_nonneg 0 r)
  apply Real.sSup_le _ le_rfl
  rintro _ ⟨p, _, rfl⟩
  simp

/-- Negating `r` leaves `Matrix.karlsonWaldenVec A r` unchanged. -/
theorem karlsonWaldenVec_neg_rhs {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (r : m → ℝ) :
    karlsonWaldenVec A (-r) = karlsonWaldenVec A r := by
  simp only [karlsonWaldenVec_def, mulVec_neg, dotProduct_neg, abs_neg, WithLp.toLp_neg, norm_neg]

/-- Closed-form `CFC.sqrt` norm identity for positive-semidefinite Tikhonov regularizations:
`‖(CFC.sqrt (G + ρ ^ 2 • 1))⁻¹ *ᵥ v‖₂ = sup_{‖p‖₂ = 1} |p ⬝ᵥ v| / √(p ⬝ᵥ (G *ᵥ p) + ρ ^ 2)`. -/
theorem cfcSqrt_inv_mulVec_norm_eq_sSup {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℝ} (hG : G.PosSemidef) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {v : n → ℝ} (hv : ρ = 0 → v = 0) :
    ‖WithLp.toLp 2 ((CFC.sqrt (G + (ρ ^ 2) • (1 : Matrix n n ℝ)))⁻¹ *ᵥ v)‖ =
      sSup {x : ℝ | ∃ p : n → ℝ, ‖WithLp.toLp 2 p‖ = 1 ∧
        x = |dotProduct p v| / Real.sqrt (dotProduct p (G *ᵥ p) + ρ ^ 2)} := by
  by_cases hρ0 : ρ = 0
  · obtain rfl := hv hρ0
    simp only [mulVec_zero, WithLp.toLp_zero, norm_zero, dotProduct_zero, abs_zero, zero_div]
    symm
    apply le_antisymm _ (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact le_rfl))
    exact Real.sSup_le (by rintro _ ⟨_, _, rfl⟩; exact le_rfl) le_rfl
  · have hρpos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ0)
    have hM : (G + (ρ ^ 2) • (1 : Matrix n n ℝ)).PosDef :=
      PosDef.posSemidef_add hG (PosDef.one.smul (sq_pos_of_pos hρpos))
    let M : Matrix n n ℝ := G + (ρ ^ 2) • (1 : Matrix n n ℝ)
    let S : Matrix n n ℝ := CFC.sqrt M
    have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
    have hS_unit : IsUnit S := hM.isStrictlyPositive.isUnit_cfcSqrt M
    have hS_det : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS_unit
    have hS_symm : Sᵀ = S := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hS_psd.isHermitian.eq
    have hS_sq : S * S = M := by
      have h := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
      simpa only [S, M] using h
    let q : n → ℝ := S⁻¹ *ᵥ v
    have hSq : S *ᵥ q = v := by
      rw [mulVec_mulVec, mul_nonsing_inv S hS_det, one_mulVec]
    have hquad : ∀ p : n → ℝ, ‖WithLp.toLp 2 p‖ = 1 →
        dotProduct p (G *ᵥ p) + ρ ^ 2 = ‖WithLp.toLp 2 (S *ᵥ p)‖ ^ 2 := by
      intro p hp
      have hpp : dotProduct p p = 1 := by
        have h : ‖WithLp.toLp 2 p‖ ^ 2 = dotProduct p p := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [dotProduct, sq]
        rw [← h, hp, one_pow]
      have hSp : ‖WithLp.toLp 2 (S *ᵥ p)‖ ^ 2 = dotProduct (S *ᵥ p) (S *ᵥ p) := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [dotProduct, sq]
      calc dotProduct p (G *ᵥ p) + ρ ^ 2
          = dotProduct p (G *ᵥ p) + ρ ^ 2 * dotProduct p p := by rw [hpp, mul_one]
        _ = dotProduct p (M *ᵥ p) := by
            simp [M, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]
        _ = dotProduct p ((S * S) *ᵥ p) := by rw [hS_sq]
        _ = dotProduct (Sᵀ *ᵥ p) (S *ᵥ p) := by
            rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
        _ = ‖WithLp.toLp 2 (S *ᵥ p)‖ ^ 2 := by rw [hS_symm, hSp]
    have hupper : ∀ p : n → ℝ, ‖WithLp.toLp 2 p‖ = 1 →
        |dotProduct p v| / Real.sqrt (dotProduct p (G *ᵥ p) + ρ ^ 2) ≤ ‖WithLp.toLp 2 q‖ := by
      intro p hp
      rw [hquad p hp, Real.sqrt_sq (norm_nonneg _)]
      have hSp_pos : 0 < ‖WithLp.toLp 2 (S *ᵥ p)‖ := by
        rw [norm_pos_iff]
        intro h0
        have hp0 : p = 0 := by
          have h1 : S *ᵥ p = 0 := by simpa using congrArg WithLp.ofLp h0
          have h2 := congrArg (S⁻¹ *ᵥ ·) h1
          simpa only [mulVec_mulVec, nonsing_inv_mul S hS_det, one_mulVec, mulVec_zero] using h2
        have h1 : (1 : ℝ) = 0 := by simpa [hp0] using hp.symm
        exact one_ne_zero h1
      have hcs : |dotProduct p v| ≤ ‖WithLp.toLp 2 (S *ᵥ p)‖ * ‖WithLp.toLp 2 q‖ := by
        have hin : |dotProduct p v| = |⟪WithLp.toLp 2 (S *ᵥ p), WithLp.toLp 2 q⟫_ℝ| := by
          have hd : dotProduct p v = dotProduct (S *ᵥ p) q := by
            rw [← hSq, dotProduct_mulVec, ← mulVec_transpose, hS_symm]
          rw [hd, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
        rw [hin]
        exact abs_real_inner_le_norm _ _
      exact (div_le_iff₀ hSp_pos).mpr (by linarith)
    apply le_antisymm
    · by_cases hq : q = 0
      · simp only [q] at hq
        rw [hq, WithLp.toLp_zero, norm_zero]
        exact Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; positivity)
      · let y : n → ℝ := S⁻¹ *ᵥ q
        have hy0 : y ≠ 0 := by
          intro h0
          apply hq
          have h1 := congrArg (S *ᵥ ·) h0
          simpa only [y, mulVec_mulVec, mul_nonsing_inv S hS_det, one_mulVec, mulVec_zero] using h1
        have hynorm : 0 < ‖WithLp.toLp 2 y‖ :=
          norm_pos_iff.mpr fun h0 ↦ hy0 (by simpa using congrArg WithLp.ofLp h0)
        let pStar : n → ℝ := (‖WithLp.toLp 2 y‖⁻¹) • y
        have hpStar : ‖WithLp.toLp 2 pStar‖ = 1 := by
          rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hynorm.le),
            inv_mul_cancel₀ hynorm.ne']
        have hSpStar : S *ᵥ pStar = (‖WithLp.toLp 2 y‖⁻¹) • q := by
          rw [mulVec_smul, show S *ᵥ y = q by
            rw [mulVec_mulVec, mul_nonsing_inv S hS_det, one_mulVec]]
        have hnum : |dotProduct pStar v| = ‖WithLp.toLp 2 y‖⁻¹ * ‖WithLp.toLp 2 q‖ ^ 2 := by
          have hd : dotProduct pStar v = ‖WithLp.toLp 2 y‖⁻¹ * dotProduct q q := by
            calc dotProduct pStar v
                = dotProduct pStar (S *ᵥ q) := by rw [hSq]
              _ = dotProduct (Sᵀ *ᵥ pStar) q := by rw [dotProduct_mulVec, ← mulVec_transpose]
              _ = dotProduct (S *ᵥ pStar) q := by rw [hS_symm]
              _ = ‖WithLp.toLp 2 y‖⁻¹ * dotProduct q q := by
                    rw [hSpStar, smul_dotProduct, smul_eq_mul]
          have hqq : dotProduct q q = ‖WithLp.toLp 2 q‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp [dotProduct, sq]
          rw [hd, hqq, abs_of_nonneg (by positivity)]
        have hden : Real.sqrt (dotProduct pStar (G *ᵥ pStar) + ρ ^ 2) =
            ‖WithLp.toLp 2 y‖⁻¹ * ‖WithLp.toLp 2 q‖ := by
          rw [hquad pStar hpStar, Real.sqrt_sq (norm_nonneg _), hSpStar, WithLp.toLp_smul,
            norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hynorm.le)]
        have hqpos : 0 < ‖WithLp.toLp 2 q‖ :=
          norm_pos_iff.mpr fun h0 ↦ hq (by simpa using congrArg WithLp.ofLp h0)
        have heq : ‖WithLp.toLp 2 q‖ =
            |dotProduct pStar v| / Real.sqrt (dotProduct pStar (G *ᵥ pStar) + ρ ^ 2) := by
          rw [hnum, hden]
          field_simp [hynorm.ne', hqpos.ne']
        rw [heq]
        exact le_csSup ⟨‖WithLp.toLp 2 q‖, by rintro _ ⟨p, hp, rfl⟩; exact hupper p hp⟩
          ⟨pStar, hpStar, rfl⟩
    · refine Real.sSup_le ?_ (norm_nonneg _)
      rintro _ ⟨p, hp, rfl⟩
      exact hupper p hp

/-- **Closed-form `CFC.sqrt` formula for `Matrix.karlsonWaldenVec`**:
`karlsonWaldenVec A r = ‖WithLp.toLp 2 ((CFC.sqrt (Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2) • 1))⁻¹ *ᵥ
(Aᵀ *ᵥ r))‖`. -/
theorem karlsonWaldenVec_eq_cfcSqrt {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (r : m → ℝ) :
    karlsonWaldenVec A r =
      ‖WithLp.toLp 2 ((CFC.sqrt (Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2) • 1))⁻¹ *ᵥ (Aᵀ *ᵥ r))‖ := by
  have hG : (Aᵀ * A).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A
  have hquad : ∀ p : n → ℝ, dotProduct p ((Aᵀ * A) *ᵥ p) = ‖WithLp.toLp 2 (A *ᵥ p)‖ ^ 2 := by
    intro p
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
      EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  have hr0 : ‖WithLp.toLp 2 r‖ = 0 → Aᵀ *ᵥ r = 0 := fun h0 ↦ by
    have hr : r = 0 := by simpa using congrArg WithLp.ofLp (norm_eq_zero.mp h0)
    rw [hr, mulVec_zero]
  rw [cfcSqrt_inv_mulVec_norm_eq_sSup hG (norm_nonneg (WithLp.toLp 2 r)) hr0, karlsonWaldenVec_def]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor <;> rintro ⟨p, hp, rfl⟩ <;> refine ⟨p, hp, ?_⟩ <;> rw [hquad]

/-- Squared identity for `Matrix.karlsonWaldenVec A r` when `r ≠ 0`:
`karlsonWaldenVec A r ^ 2 =
(Aᵀ *ᵥ r) ⬝ᵥ ((Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2) • 1)⁻¹ *ᵥ (Aᵀ *ᵥ r))`. -/
theorem karlsonWaldenVec_sq_eq_dotProduct {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {r : m → ℝ} (hr : r ≠ 0) :
    karlsonWaldenVec A r ^ 2 =
      dotProduct (Aᵀ *ᵥ r) ((Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2) • 1)⁻¹ *ᵥ (Aᵀ *ᵥ r)) := by
  rw [karlsonWaldenVec_eq_cfcSqrt]
  have hrpos : 0 < ‖WithLp.toLp 2 r‖ :=
    norm_pos_iff.mpr fun h0 ↦ hr (by simpa using congrArg WithLp.ofLp h0)
  have hG : (Aᵀ * A).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A
  let M : Matrix n n ℝ := Aᵀ * A + (‖WithLp.toLp 2 r‖ ^ 2) • 1
  have hM : M.PosDef := PosDef.posSemidef_add hG (PosDef.one.smul (sq_pos_of_pos hrpos))
  let S : Matrix n n ℝ := CFC.sqrt M
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hS_unit : IsUnit S := hM.isStrictlyPositive.isUnit_cfcSqrt M
  have hS_det : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS_unit
  have hS_symm : Sᵀ = S := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS_psd.isHermitian.eq
  have hS_sq : S * S = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  have hMinv : M⁻¹ = S⁻¹ * S⁻¹ := by
    apply inv_eq_left_inv
    calc (S⁻¹ * S⁻¹) * M = (S⁻¹ * S⁻¹) * (S * S) := by rw [← hS_sq]
      _ = S⁻¹ * (S⁻¹ * S) * S := by simp only [Matrix.mul_assoc]
      _ = S⁻¹ * 1 * S := by rw [nonsing_inv_mul S hS_det]
      _ = 1 := by rw [Matrix.mul_one, nonsing_inv_mul S hS_det]
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  have hdot : ∑ x : n, (S⁻¹ *ᵥ (Aᵀ *ᵥ r)) x ^ 2 =
      dotProduct (S⁻¹ *ᵥ (Aᵀ *ᵥ r)) (S⁻¹ *ᵥ (Aᵀ *ᵥ r)) := by
    simp [dotProduct, sq]
  rw [hdot, dotProduct_mulVec, ← mulVec_transpose, transpose_nonsing_inv, hS_symm,
    mulVec_mulVec, hMinv, dotProduct_comm]

end KarlsonWaldenVec

/-! ### 2. Multiple-right-hand-side Karlson–Waldén estimator -/

section KarlsonWaldenMulti

/-- Symmetry (`IsHermitian`) of `Rᵀ * R` over `ℝ`. -/
theorem isHermitian_transpose_mul_self {m d : Type*} [Fintype m]
    (R : Matrix m d ℝ) : (Rᵀ * R).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]

/-- Multiple-right-hand-side Karlson–Waldén backward-error estimator
`ν(A, R) = √(∑ i, karlsonWaldenVec A (R *ᵥ w_i) ^ 2)`, where `(w_i)` is the canonical
orthonormal eigenbasis of `Rᵀ * R` (right singular vectors of `R`). -/
noncomputable def karlsonWalden {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]
    [DecidableEq d] (A : Matrix m n ℝ) (R : Matrix m d ℝ) : ℝ :=
  Real.sqrt (∑ i : d,
    karlsonWaldenVec A (R *ᵥ ((isHermitian_transpose_mul_self R).eigenvectorBasis i).ofLp) ^ 2)

/-- Definitional formula for `Matrix.karlsonWalden`. -/
theorem karlsonWalden_def {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]
    [DecidableEq d] (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    karlsonWalden A R =
      Real.sqrt (∑ i : d, karlsonWaldenVec A
        (R *ᵥ ((isHermitian_transpose_mul_self R).eigenvectorBasis i).ofLp) ^ 2) := rfl

/-- Nonnegativity of `Matrix.karlsonWalden`. -/
theorem karlsonWalden_nonneg {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]
    [DecidableEq d] (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    0 ≤ karlsonWalden A R :=
  Real.sqrt_nonneg _

/-- Squaring `Matrix.karlsonWalden` recovers the sum of squared `karlsonWaldenVec` terms. -/
theorem karlsonWalden_sq {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]
    [DecidableEq d] (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    karlsonWalden A R ^ 2 =
      ∑ i : d, karlsonWaldenVec A
        (R *ᵥ ((isHermitian_transpose_mul_self R).eigenvectorBasis i).ofLp) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma sum_norm_transpose_mulVec_sq_le_of_suborthonormal
    {m n d : Type*} [Fintype m] [Fintype n] [Fintype d] [DecidableEq d]
    (E : Matrix m n ℝ) (r : d → (m → ℝ)) (u : d → (m → ℝ))
    (hu : ∀ i j : d, dotProduct (u i) (u j) = if i = j then if r i = 0 then 0 else 1 else 0)
    (hu0 : ∀ i : d, r i = 0 → u i = 0) :
    ∑ i : d, ‖WithLp.toLp 2 (Eᵀ *ᵥ u i)‖ ^ 2 ≤ ‖E‖ ^ 2 := by
  let e : d → (n → ℝ) := fun i ↦ Eᵀ *ᵥ u i
  have hcol : ∀ j : n, ∑ i : d, e i j ^ 2 ≤ ∑ k : m, E k j ^ 2 := by
    intro j
    let c : m → ℝ := E.col j
    have he_eq : ∀ i : d, e i j = dotProduct (u i) c := fun i ↦ by
      simp [e, c, mulVec, dotProduct, mul_comm]
    have hnonneg : 0 ≤ ‖WithLp.toLp 2 (c - ∑ i : d, dotProduct (u i) c • u i)‖ ^ 2 :=
      sq_nonneg _
    have hexpand : ‖WithLp.toLp 2 (c - ∑ i : d, dotProduct (u i) c • u i)‖ ^ 2 =
        (∑ k : m, c k ^ 2) - ∑ i : d, dotProduct (u i) c ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      have h1 : ∀ k : m, (c k - ∑ i : d, dotProduct (u i) c * u i k) ^ 2 =
          c k ^ 2 - 2 * c k * (∑ i : d, dotProduct (u i) c * u i k) +
            (∑ i : d, dotProduct (u i) c * u i k) ^ 2 := fun k ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hcross : ∑ k : m, 2 * c k * (∑ i : d, dotProduct (u i) c * u i k) =
          2 * ∑ i : d, dotProduct (u i) c ^ 2 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hd : dotProduct (u i) c = ∑ k : m, u i k * c k := rfl
        calc ∑ k : m, 2 * c k * (dotProduct (u i) c * u i k)
            = 2 * dotProduct (u i) c * ∑ k : m, u i k * c k := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = 2 * dotProduct (u i) c ^ 2 := by rw [← hd]; ring
      have hsq : ∑ k : m, (∑ i : d, dotProduct (u i) c * u i k) ^ 2 =
          ∑ i : d, dotProduct (u i) c ^ 2 := by
        simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        have hinner : ∀ i' : d, ∑ k : m,
            (dotProduct (u i) c * u i k) * (dotProduct (u i') c * u i' k) =
            dotProduct (u i) c * dotProduct (u i') c * dotProduct (u i) (u i') := by
          intro i'
          have hd : dotProduct (u i) (u i') = ∑ k : m, u i k * u i' k := rfl
          rw [hd, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        simp_rw [hinner, hu]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte]
          split_ifs with hri
          · have h0 : dotProduct (u i) c = 0 := by rw [hu0 i hri, zero_dotProduct]
            simp [h0]
          · ring
        · intro i' _ hi'
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hi' h.symm)]
          ring
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      rw [hcross, hsq]
      ring
    have hle : ∑ i : d, dotProduct (u i) c ^ 2 ≤ ∑ k : m, c k ^ 2 :=
      sub_nonneg.mp (hexpand ▸ hnonneg)
    calc ∑ i : d, e i j ^ 2
        = ∑ i : d, dotProduct (u i) c ^ 2 := by simp_rw [he_eq]
      _ ≤ ∑ k : m, c k ^ 2 := hle
      _ = ∑ k : m, E k j ^ 2 := rfl
  calc ∑ i : d, ‖WithLp.toLp 2 (e i)‖ ^ 2
      = ∑ i : d, ∑ j : n, e i j ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [EuclideanSpace.norm_sq_eq]; simp [sq]
    _ = ∑ j : n, ∑ i : d, e i j ^ 2 := Finset.sum_comm
    _ ≤ ∑ j : n, ∑ k : m, E k j ^ 2 := Finset.sum_le_sum fun j _ ↦ hcol j
    _ = ‖E‖ ^ 2 := by
        rw [frobenius_norm_sq_eq_trace_transpose_mul]; simp [trace, Matrix.mul_apply, sq]

private lemma karlsonWaldenVec_sq_le_of_eq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) {r f : m → ℝ} {e : n → ℝ}
    (heq : Aᵀ *ᵥ f + ‖WithLp.toLp 2 r‖ • e = -(Aᵀ *ᵥ r)) :
    karlsonWaldenVec A r ^ 2 ≤ ‖WithLp.toLp 2 f‖ ^ 2 + ‖WithLp.toLp 2 e‖ ^ 2 := by
  by_cases hr : r = 0
  · rw [hr, karlsonWaldenVec_zero_rhs, sq, zero_mul]
    positivity
  · have hrpos : 0 < ‖WithLp.toLp 2 r‖ :=
      norm_pos_iff.mpr fun h0 ↦ hr (by simpa using congrArg WithLp.ofLp h0)
    have hkw : karlsonWaldenVec A r ≤
        Real.sqrt (‖WithLp.toLp 2 f‖ ^ 2 + ‖WithLp.toLp 2 e‖ ^ 2) := by
      refine Real.sSup_le ?_ (Real.sqrt_nonneg _)
      rintro _ ⟨p, hp, rfl⟩
      have hpp : dotProduct p p = 1 := by
        have h : ‖WithLp.toLp 2 p‖ ^ 2 = dotProduct p p := by
          rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
        rw [← h, hp, one_pow]
      have hden_pos : 0 < Real.sqrt (‖WithLp.toLp 2 (A *ᵥ p)‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2) :=
        Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hrpos))
      rw [div_le_iff₀ hden_pos]
      have hdot : |dotProduct p (Aᵀ *ᵥ r)| =
          |dotProduct (A *ᵥ p) f + dotProduct (‖WithLp.toLp 2 r‖ • p) e| := by
        have h1 : dotProduct p (Aᵀ *ᵥ r) = -(dotProduct p (Aᵀ *ᵥ f + ‖WithLp.toLp 2 r‖ • e)) := by
          rw [heq, dotProduct_neg, neg_neg]
        rw [h1, abs_neg, dotProduct_add, dotProduct_mulVec, ← mulVec_transpose,
          transpose_transpose, dotProduct_smul, smul_dotProduct]
      let u₁ : EuclideanSpace ℝ (m ⊕ n) :=
        WithLp.toLp 2 (Sum.elim (A *ᵥ p) (‖WithLp.toLp 2 r‖ • p))
      let u₂ : EuclideanSpace ℝ (m ⊕ n) := WithLp.toLp 2 (Sum.elim f e)
      have hu₁ : ‖u₁‖ = Real.sqrt (‖WithLp.toLp 2 (A *ᵥ p)‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg u₁), EuclideanSpace.norm_sq_eq]
        congr 1
        simp only [u₁, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
        have hA : ‖WithLp.toLp 2 (A *ᵥ p)‖ ^ 2 = ∑ k : m, (A *ᵥ p) k ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [sq]
        have hpp_sum : ∑ j : n, p j ^ 2 = 1 := by
          simpa [dotProduct, sq] using hpp
        have hrp : ∑ j : n, (‖WithLp.toLp 2 r‖ * p j) ^ 2 = ‖WithLp.toLp 2 r‖ ^ 2 := by
          calc ∑ j : n, (‖WithLp.toLp 2 r‖ * p j) ^ 2
              = ‖WithLp.toLp 2 r‖ ^ 2 * ∑ j : n, p j ^ 2 := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
            _ = ‖WithLp.toLp 2 r‖ ^ 2 := by rw [hpp_sum, mul_one]
        rw [hA, hrp]
      have hu₂ : ‖u₂‖ = Real.sqrt (‖WithLp.toLp 2 f‖ ^ 2 + ‖WithLp.toLp 2 e‖ ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg u₂), EuclideanSpace.norm_sq_eq]
        congr 1
        simp only [u₂, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Real.norm_eq_abs, sq_abs]
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp [sq]
      have hin : |dotProduct (A *ᵥ p) f + dotProduct (‖WithLp.toLp 2 r‖ • p) e| =
          |⟪u₁, u₂⟫_ℝ| := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
        congr 1
        simp [u₁, u₂, dotProduct, Fintype.sum_sum_type, mul_comm]
      rw [hdot, hin, ← hu₁, ← hu₂, mul_comm (‖u₂‖) (‖u₁‖)]
      exact abs_real_inner_le_norm u₁ u₂
    have hkw2 := pow_le_pow_left₀ (karlsonWaldenVec_nonneg A r) hkw 2
    rwa [Real.sq_sqrt (by positivity)] at hkw2

private lemma sum_karlsonWaldenVec_sq_eq_sInf_of_eigenbasis
    {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (R : Matrix m d ℝ)
    (b : OrthonormalBasis d ℝ (EuclideanSpace ℝ d))
    (hb : ∀ j : d, ∃ μ : ℝ, (Rᵀ * R) *ᵥ (b j).ofLp = μ • (b j).ofLp) :
    ∑ i : d, karlsonWaldenVec A (R *ᵥ (b i).ofLp) ^ 2 =
      sInf {v : ℝ | ∃ (E : Matrix m n ℝ) (F : Matrix m d ℝ),
        Aᵀ * F + Eᵀ * R = -(Aᵀ * R) ∧ v = ‖Matrix.fromCols E F‖ ^ 2} := by
  classical
  let W : Matrix d d ℝ := Matrix.of fun k j ↦ (b j).ofLp k
  let w : d → (d → ℝ) := fun i ↦ (b i).ofLp
  let r : d → (m → ℝ) := fun i ↦ R *ᵥ w i
  have hw_col : ∀ i : d, W *ᵥ Pi.single i 1 = w i := fun i ↦ by
    ext k
    simp [W, w]
  have hW_orth : W * Wᵀ = 1 ∧ Wᵀ * W = 1 := by
    have hWtW : Wᵀ * W = 1 := by
      ext i j
      have horth := orthonormal_iff_ite.mp b.orthonormal i j
      rw [Matrix.mul_apply, Matrix.one_apply, ← horth, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ rfl
    exact ⟨mul_eq_one_comm.mp hWtW, hWtW⟩
  have hr_orth : ∀ i j : d,
      dotProduct (r i) (r j) = if i = j then dotProduct (r i) (r i) else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]
      obtain ⟨μ, hμ⟩ := hb j
      have horth := orthonormal_iff_ite.mp b.orthonormal i j
      simp only [hij, ↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct_comm] at horth
      calc dotProduct (r i) (r j)
          = dotProduct (R *ᵥ w i) (R *ᵥ w j) := rfl
        _ = dotProduct (R *ᵥ w j) (R *ᵥ w i) := dotProduct_comm _ _
        _ = dotProduct (Rᵀ *ᵥ (R *ᵥ w j)) (w i) := by
              rw [dotProduct_mulVec, ← mulVec_transpose]
        _ = dotProduct ((Rᵀ * R) *ᵥ w j) (w i) := by rw [mulVec_mulVec]
        _ = dotProduct (w i) ((Rᵀ * R) *ᵥ w j) := dotProduct_comm _ _
        _ = μ * dotProduct (w i) (w j) := by
              rw [hμ, dotProduct_smul, smul_eq_mul]
        _ = 0 := by rw [horth, mul_zero]
  let u : d → (m → ℝ) := fun i ↦ if r i = 0 then 0 else (‖WithLp.toLp 2 (r i)‖⁻¹) • r i
  have hu0 : ∀ i : d, r i = 0 → u i = 0 := fun i hri ↦ by simp [u, hri]
  have hu_smul : ∀ i : d, ‖WithLp.toLp 2 (r i)‖ • u i = r i := fun i ↦ by
    by_cases hri : r i = 0
    · simp [u, hri]
    · have hpos : 0 < ‖WithLp.toLp 2 (r i)‖ :=
        norm_pos_iff.mpr fun h0 ↦ hri (by simpa using congrArg WithLp.ofLp h0)
      simp only [u, hri, ↓reduceIte, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have hu_orth : ∀ i j : d, dotProduct (u i) (u j) =
      if i = j then (if r i = 0 then 0 else 1) else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      by_cases hri : r i = 0
      · simp [u, hri]
      · have hpos : 0 < ‖WithLp.toLp 2 (r i)‖ :=
          norm_pos_iff.mpr fun h0 ↦ hri (by simpa using congrArg WithLp.ofLp h0)
        have hrr : dotProduct (r i) (r i) = ‖WithLp.toLp 2 (r i)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
        simp only [u, hri, ↓reduceIte, smul_dotProduct, dotProduct_smul, smul_eq_mul, hrr]
        field_simp [hpos.ne']
    · simp only [hij, ↓reduceIte]
      by_cases hri : r i = 0 <;> by_cases hrj : r j = 0 <;>
        simp [u, hri, hrj, hr_orth i j, hij]
  let Svar : Set ℝ := {v : ℝ | ∃ (E : Matrix m n ℝ) (F : Matrix m d ℝ),
    Aᵀ * F + Eᵀ * R = -(Aᵀ * R) ∧ v = ‖Matrix.fromCols E F‖ ^ 2}
  have hSvar_nonempty : Svar.Nonempty := ⟨‖Matrix.fromCols 0 (-R)‖ ^ 2, 0, -R, by simp, rfl⟩
  have hSvar_bdd : BddBelow Svar := ⟨0, fun _ ⟨_, _, _, hv⟩ ↦ hv ▸ sq_nonneg _⟩
  apply le_antisymm
  · refine le_csInf hSvar_nonempty ?_
    rintro _ ⟨E, F, hEF, rfl⟩
    let Ftilde : Matrix m d ℝ := F * W
    have hF_norm : ‖F‖ ^ 2 = ∑ i : d, ‖WithLp.toLp 2 (Ftilde.col i)‖ ^ 2 := by
      have hFW : ‖F‖ ^ 2 = ‖Ftilde‖ ^ 2 := by
        rw [frobenius_norm_sq_eq_trace_mul_transpose F,
          frobenius_norm_sq_eq_trace_mul_transpose Ftilde]
        calc (F * Fᵀ).trace = (F * (1 : Matrix d d ℝ) * Fᵀ).trace := by rw [Matrix.mul_one]
          _ = (F * (W * Wᵀ) * Fᵀ).trace := by rw [hW_orth.1]
          _ = ((F * W) * (F * W)ᵀ).trace := by
                rw [transpose_mul]
                simp only [Matrix.mul_assoc]
      rw [hFW, frobenius_norm_sq_eq_trace_transpose_mul]
      calc (Ftildeᵀ * Ftilde).trace
          = ∑ i : d, ∑ k : m, Ftilde k i ^ 2 := by
              simp [trace, Matrix.mul_apply, sq]
        _ = ∑ i : d, ‖WithLp.toLp 2 (Ftilde.col i)‖ ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [EuclideanSpace.norm_sq_eq]
              simp [Ftilde, sq]
    let e : d → (n → ℝ) := fun i ↦ Eᵀ *ᵥ u i
    have hE_bessel : ∑ i : d, ‖WithLp.toLp 2 (e i)‖ ^ 2 ≤ ‖E‖ ^ 2 :=
      sum_norm_transpose_mulVec_sq_le_of_suborthonormal E r u hu_orth hu0
    have hterm : ∀ i : d, karlsonWaldenVec A (r i) ^ 2 ≤
        ‖WithLp.toLp 2 (Ftilde.col i)‖ ^ 2 + ‖WithLp.toLp 2 (e i)‖ ^ 2 := by
      intro i
      refine karlsonWaldenVec_sq_le_of_eq A ?_
      have hFW_col : (F * W) *ᵥ Pi.single i 1 = Ftilde.col i := by
        simp [Ftilde]
      have hRW_col : (R * W) *ᵥ Pi.single i 1 = r i := by
        rw [← mulVec_mulVec, hw_col]
      have hEr : Eᵀ *ᵥ r i = ‖WithLp.toLp 2 (r i)‖ • e i := by
        conv_lhs => rw [← hu_smul i]
        rw [mulVec_smul]
      have h1 : (Aᵀ * F + Eᵀ * R) *ᵥ (W *ᵥ Pi.single i (1 : ℝ)) =
          Aᵀ *ᵥ Ftilde.col i + ‖WithLp.toLp 2 (r i)‖ • e i := by
        rw [add_mulVec, ← mulVec_mulVec (W *ᵥ Pi.single i (1 : ℝ)) Aᵀ F,
          mulVec_mulVec (Pi.single i (1 : ℝ)) F W, hFW_col,
          ← mulVec_mulVec (W *ᵥ Pi.single i (1 : ℝ)) Eᵀ R,
          mulVec_mulVec (Pi.single i (1 : ℝ)) R W, hRW_col, hEr]
      have h2 : (-(Aᵀ * R)) *ᵥ (W *ᵥ Pi.single i (1 : ℝ)) = -(Aᵀ *ᵥ r i) := by
        rw [neg_mulVec, ← mulVec_mulVec (W *ᵥ Pi.single i (1 : ℝ)) Aᵀ R,
          mulVec_mulVec (Pi.single i (1 : ℝ)) R W, hRW_col]
      have h3 := congrArg (· *ᵥ (W *ᵥ Pi.single i (1 : ℝ))) hEF
      rwa [h1, h2] at h3
    rw [frobenius_norm_fromCols_sq]
    calc ∑ i : d, karlsonWaldenVec A (r i) ^ 2
        ≤ ∑ i : d, (‖WithLp.toLp 2 (Ftilde.col i)‖ ^ 2 + ‖WithLp.toLp 2 (e i)‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i : d, ‖WithLp.toLp 2 (Ftilde.col i)‖ ^ 2) + ∑ i : d, ‖WithLp.toLp 2 (e i)‖ ^ 2 :=
            Finset.sum_add_distrib
      _ ≤ ‖F‖ ^ 2 + ‖E‖ ^ 2 := add_le_add hF_norm.symm.le hE_bessel
      _ = ‖E‖ ^ 2 + ‖F‖ ^ 2 := add_comm _ _
  · let x : d → (n → ℝ) := fun i ↦
      if r i = 0 then 0 else
        -((Aᵀ * A + (‖WithLp.toLp 2 (r i)‖ ^ 2) • (1 : Matrix n n ℝ))⁻¹ *ᵥ (Aᵀ *ᵥ r i))
    let ftilde : d → (m → ℝ) := fun i ↦ A *ᵥ x i
    let e : d → (n → ℝ) := fun i ↦ ‖WithLp.toLp 2 (r i)‖ • x i
    have hx_eq : ∀ i : d, Aᵀ *ᵥ ftilde i + ‖WithLp.toLp 2 (r i)‖ • e i = -(Aᵀ *ᵥ r i) := by
      intro i
      by_cases hri : r i = 0
      · simp [x, ftilde, e, hri]
      · have hrpos : 0 < ‖WithLp.toLp 2 (r i)‖ :=
          norm_pos_iff.mpr fun h0 ↦ hri (by simpa using congrArg WithLp.ofLp h0)
        have hG : (Aᵀ * A).PosSemidef := by
          simpa only [conjTranspose_eq_transpose_of_trivial] using
            posSemidef_conjTranspose_mul_self A
        let M : Matrix n n ℝ := Aᵀ * A + (‖WithLp.toLp 2 (r i)‖ ^ 2) • (1 : Matrix n n ℝ)
        have hM : M.PosDef := PosDef.posSemidef_add hG (PosDef.one.smul (sq_pos_of_pos hrpos))
        have hdet : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM.isUnit
        simp only [x, hri, ↓reduceIte, ftilde, e]
        calc Aᵀ *ᵥ (A *ᵥ -(M⁻¹ *ᵥ (Aᵀ *ᵥ r i))) +
              ‖WithLp.toLp 2 (r i)‖ • (‖WithLp.toLp 2 (r i)‖ • -(M⁻¹ *ᵥ (Aᵀ *ᵥ r i)))
            = -(Aᵀ *ᵥ (A *ᵥ (M⁻¹ *ᵥ (Aᵀ *ᵥ r i))) +
                (‖WithLp.toLp 2 (r i)‖ ^ 2) • (M⁻¹ *ᵥ (Aᵀ *ᵥ r i))) := by
                rw [mulVec_neg, mulVec_neg, smul_neg, smul_neg, smul_smul, ← sq, neg_add]
          _ = -((Aᵀ * A) *ᵥ (M⁻¹ *ᵥ (Aᵀ *ᵥ r i)) +
                ((‖WithLp.toLp 2 (r i)‖ ^ 2) • (1 : Matrix n n ℝ)) *ᵥ
                  (M⁻¹ *ᵥ (Aᵀ *ᵥ r i))) := by
                rw [mulVec_mulVec, smul_mulVec, one_mulVec]
          _ = -(M *ᵥ (M⁻¹ *ᵥ (Aᵀ *ᵥ r i))) := by rw [← add_mulVec]
          _ = -(Aᵀ *ᵥ r i) := by rw [mulVec_mulVec, mul_nonsing_inv M hdet, one_mulVec]
    have hnorm_i : ∀ i : d, ‖WithLp.toLp 2 (ftilde i)‖ ^ 2 + ‖WithLp.toLp 2 (e i)‖ ^ 2 =
        karlsonWaldenVec A (r i) ^ 2 := by
      intro i
      by_cases hri : r i = 0
      · simp [x, ftilde, e, hri]
      · rw [karlsonWaldenVec_sq_eq_dotProduct A hri]
        simp only [x, hri, ↓reduceIte, ftilde, e]
        have hrpos : 0 < ‖WithLp.toLp 2 (r i)‖ :=
          norm_pos_iff.mpr fun h0 ↦ hri (by simpa using congrArg WithLp.ofLp h0)
        have hG : (Aᵀ * A).PosSemidef := by
          simpa only [conjTranspose_eq_transpose_of_trivial] using
            posSemidef_conjTranspose_mul_self A
        let M : Matrix n n ℝ := Aᵀ * A + (‖WithLp.toLp 2 (r i)‖ ^ 2) • (1 : Matrix n n ℝ)
        have hM : M.PosDef := PosDef.posSemidef_add hG (PosDef.one.smul (sq_pos_of_pos hrpos))
        have hdet : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM.isUnit
        have hft : ‖WithLp.toLp 2 (A *ᵥ -(M⁻¹ *ᵥ (Aᵀ *ᵥ r i)))‖ ^ 2 =
            dotProduct (M⁻¹ *ᵥ (Aᵀ *ᵥ r i)) ((Aᵀ * A) *ᵥ (M⁻¹ *ᵥ (Aᵀ *ᵥ r i))) := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [Real.norm_eq_abs, sq_abs]
          have hd : ∑ k : m, (A *ᵥ -(M⁻¹ *ᵥ (Aᵀ *ᵥ r i))) k ^ 2 =
              dotProduct (A *ᵥ -(M⁻¹ *ᵥ (Aᵀ *ᵥ r i))) (A *ᵥ -(M⁻¹ *ᵥ (Aᵀ *ᵥ r i))) := by
            simp [dotProduct, sq]
          rw [hd, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_mulVec,
            ← mulVec_transpose, mulVec_mulVec, dotProduct_comm]
        have he2 : ‖WithLp.toLp 2 (‖WithLp.toLp 2 (r i)‖ • -(M⁻¹ *ᵥ (Aᵀ *ᵥ r i)))‖ ^ 2 =
            ‖WithLp.toLp 2 (r i)‖ ^ 2 *
              dotProduct (M⁻¹ *ᵥ (Aᵀ *ᵥ r i)) (M⁻¹ *ᵥ (Aᵀ *ᵥ r i)) := by
          rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _), mul_pow,
            WithLp.toLp_neg, norm_neg, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simp only [Real.norm_eq_abs, sq_abs]
          simp only [dotProduct, sq]
        rw [hft, he2]
        calc dotProduct (M⁻¹ *ᵥ (Aᵀ *ᵥ r i)) ((Aᵀ * A) *ᵥ (M⁻¹ *ᵥ (Aᵀ *ᵥ r i))) +
              ‖WithLp.toLp 2 (r i)‖ ^ 2 *
                dotProduct (M⁻¹ *ᵥ (Aᵀ *ᵥ r i)) (M⁻¹ *ᵥ (Aᵀ *ᵥ r i))
            = dotProduct (M⁻¹ *ᵥ (Aᵀ *ᵥ r i))
                ((Aᵀ * A) *ᵥ (M⁻¹ *ᵥ (Aᵀ *ᵥ r i)) +
                  (‖WithLp.toLp 2 (r i)‖ ^ 2 • (1 : Matrix n n ℝ)) *ᵥ
                    (M⁻¹ *ᵥ (Aᵀ *ᵥ r i))) := by
                simp only [smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
          _ = dotProduct (M⁻¹ *ᵥ (Aᵀ *ᵥ r i)) (M *ᵥ (M⁻¹ *ᵥ (Aᵀ *ᵥ r i))) := by
                rw [← add_mulVec]
          _ = dotProduct (M⁻¹ *ᵥ (Aᵀ *ᵥ r i)) (Aᵀ *ᵥ r i) := by
                rw [mulVec_mulVec (Aᵀ *ᵥ r i), mul_nonsing_inv M hdet, one_mulVec]
          _ = dotProduct (Aᵀ *ᵥ r i) (M⁻¹ *ᵥ (Aᵀ *ᵥ r i)) := dotProduct_comm _ _
    let Ftilde : Matrix m d ℝ := Matrix.of fun k i ↦ ftilde i k
    let F : Matrix m d ℝ := Ftilde * Wᵀ
    let E : Matrix m n ℝ := Matrix.of fun k j ↦ ∑ i : d, u i k * e i j
    have hE_mulVec : ∀ i₀ : d, Eᵀ *ᵥ u i₀ = e i₀ := by
      intro i₀
      ext j
      simp only [E, mulVec, dotProduct, transpose_apply, of_apply]
      calc ∑ k : m, (∑ i : d, u i k * e i j) * u i₀ k
          = ∑ i : d, e i j * dotProduct (u i) (u i₀) := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hd : dotProduct (u i) (u i₀) = ∑ k : m, u i k * u i₀ k := rfl
              rw [hd, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = e i₀ j := by
              simp_rw [hu_orth]
              rw [Finset.sum_eq_single i₀]
              · simp only [↓reduceIte]
                by_cases hri₀ : r i₀ = 0
                · simp [e, x, hri₀]
                · simp [hri₀]
              · intro i _ hi
                rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hi h)]
                ring
              · intro hi₀; exact False.elim (hi₀ (Finset.mem_univ i₀))
    have hEF : Aᵀ * F + Eᵀ * R = -(Aᵀ * R) := by
      suffices hW : (Aᵀ * F + Eᵀ * R) * W = -(Aᵀ * R) * W by
        calc Aᵀ * F + Eᵀ * R
            = (Aᵀ * F + Eᵀ * R) * (W * Wᵀ) := by rw [hW_orth.1, Matrix.mul_one]
          _ = ((Aᵀ * F + Eᵀ * R) * W) * Wᵀ := by simp only [Matrix.mul_assoc]
          _ = (-(Aᵀ * R) * W) * Wᵀ := by rw [hW]
          _ = -(Aᵀ * R) := by rw [Matrix.mul_assoc, hW_orth.1, Matrix.mul_one]
      ext j i
      have hF_col : (F * W) *ᵥ Pi.single i 1 = ftilde i := by
        rw [mulVec_single_one]
        ext k
        simp [F, Ftilde, Matrix.mul_assoc, hW_orth.2]
      have hRW_col : (R * W) *ᵥ Pi.single i 1 = r i := by
        rw [← mulVec_mulVec, hw_col]
      have hE_r : Eᵀ *ᵥ r i = ‖WithLp.toLp 2 (r i)‖ • e i := by
        conv_lhs => rw [← hu_smul i]
        rw [mulVec_smul, hE_mulVec i]
      have h1 : ((Aᵀ * F + Eᵀ * R) * W) *ᵥ Pi.single i (1 : ℝ) =
          Aᵀ *ᵥ ftilde i + ‖WithLp.toLp 2 (r i)‖ • e i := by
        rw [Matrix.add_mul, add_mulVec, Matrix.mul_assoc Aᵀ F W, ← mulVec_mulVec, hF_col,
          Matrix.mul_assoc Eᵀ R W, ← mulVec_mulVec, hRW_col, hE_r]
      have h2 : (-(Aᵀ * R) * W) *ᵥ Pi.single i (1 : ℝ) = -(Aᵀ *ᵥ r i) := by
        rw [Matrix.neg_mul, neg_mulVec, Matrix.mul_assoc Aᵀ R W, ← mulVec_mulVec, hRW_col]
      have h12 : ((Aᵀ * F + Eᵀ * R) * W) *ᵥ Pi.single i (1 : ℝ) =
          (-(Aᵀ * R) * W) *ᵥ Pi.single i (1 : ℝ) := by
        rw [h1, h2, hx_eq i]
      simpa only [mulVec_single_one, col_apply] using congrFun h12 j
    have hE_norm : ‖E‖ ^ 2 = ∑ i : d, ‖WithLp.toLp 2 (e i)‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_trace_transpose_mul]
      simp only [E, trace, diag_apply, Matrix.mul_apply, transpose_apply, of_apply]
      calc ∑ j : n, ∑ k : m, (∑ i : d, u i k * e i j) * (∑ i' : d, u i' k * e i' j)
          = ∑ j : n, ∑ i : d, ∑ i' : d, e i j * e i' j * dotProduct (u i) (u i') := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i' _ ↦ ?_
              have hd : dotProduct (u i) (u i') = ∑ k : m, u i k * u i' k := rfl
              rw [hd, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ j : n, ∑ i : d, e i j ^ 2 := by
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
              simp_rw [hu_orth]
              rw [Finset.sum_eq_single i]
              · simp only [↓reduceIte]
                by_cases hri : r i = 0
                · simp [e, x, hri]
                · simp [hri, sq]
              · intro i' _ hi
                rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hi h.symm)]
                ring
              · intro hi; exact False.elim (hi (Finset.mem_univ i))
        _ = ∑ i : d, ‖WithLp.toLp 2 (e i)‖ ^ 2 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [EuclideanSpace.norm_sq_eq]; simp [sq]
    have hF_norm : ‖F‖ ^ 2 = ∑ i : d, ‖WithLp.toLp 2 (ftilde i)‖ ^ 2 := by
      have hFW : ‖F‖ ^ 2 = ‖Ftilde‖ ^ 2 := by
        rw [frobenius_norm_sq_eq_trace_mul_transpose F,
          frobenius_norm_sq_eq_trace_mul_transpose Ftilde]
        calc (F * Fᵀ).trace
            = (Ftilde * (Wᵀ * W) * Ftildeᵀ).trace := by
                simp only [F, transpose_mul, transpose_transpose, Matrix.mul_assoc]
          _ = (Ftilde * Ftildeᵀ).trace := by rw [hW_orth.2, Matrix.mul_one]
      have hFtF : Ftildeᵀ * Ftilde = Matrix.of fun i j ↦ dotProduct (ftilde i) (ftilde j) := by
        ext i j
        simp [Ftilde, Matrix.mul_apply, dotProduct]
      rw [hFW, frobenius_norm_sq_eq_trace_transpose_mul, hFtF]
      simp only [trace, diag_apply, of_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, sq]
    have hEF_norm : ‖Matrix.fromCols E F‖ ^ 2 = ∑ i : d, karlsonWaldenVec A (r i) ^ 2 := by
      rw [frobenius_norm_fromCols_sq, hE_norm, hF_norm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [add_comm, hnorm_i i]
    rw [← hEF_norm]
    exact csInf_le hSvar_bdd ⟨E, F, hEF, rfl⟩

private lemma karlsonWalden_sq_eq_sInf_aux {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]
    [DecidableEq d] (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    karlsonWalden A R ^ 2 =
      sInf {v : ℝ | ∃ (E : Matrix m n ℝ) (F : Matrix m d ℝ),
        Aᵀ * F + Eᵀ * R = -(Aᵀ * R) ∧ v = ‖Matrix.fromCols E F‖ ^ 2} := by
  let hG := isHermitian_transpose_mul_self R
  rw [karlsonWalden_sq]
  exact sum_karlsonWaldenVec_sq_eq_sInf_of_eigenbasis A R hG.eigenvectorBasis fun j ↦
    ⟨hG.eigenvalues j, by
      simpa only [RCLike.real_smul_eq_coe_smul] using hG.mulVec_eigenvectorBasis j⟩

/-- **Variational characterization of `Matrix.karlsonWalden`**:
`karlsonWalden A R = √(inf {v | ∃ E F, Aᵀ * F + Eᵀ * R = -(Aᵀ * R) ∧ v = ‖fromCols E F‖ ^ 2})`. -/
theorem karlsonWalden_eq_sInf {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]
    [DecidableEq d] (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    karlsonWalden A R =
      Real.sqrt (sInf {v : ℝ | ∃ (E : Matrix m n ℝ) (F : Matrix m d ℝ),
        Aᵀ * F + Eᵀ * R = -(Aᵀ * R) ∧ v = ‖Matrix.fromCols E F‖ ^ 2}) := by
  rw [← karlsonWalden_sq_eq_sInf_aux A R, Real.sqrt_sq (karlsonWalden_nonneg A R)]

/-- **Symmetry of `Matrix.karlsonWalden`**: `karlsonWalden A R = karlsonWalden R A`. -/
theorem karlsonWalden_comm {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]
    [DecidableEq n] [DecidableEq d] (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    karlsonWalden A R = karlsonWalden R A := by
  rw [karlsonWalden_eq_sInf, karlsonWalden_eq_sInf]
  congr 2
  ext v
  constructor <;>
  · rintro ⟨E, F, hEF, rfl⟩
    refine ⟨F, E, ?_, ?_⟩
    · have hT := congrArg Matrix.transpose hEF
      simpa only [transpose_add, transpose_mul, transpose_transpose, transpose_neg,
        add_comm] using hT
    · have hEF_eq : ‖Matrix.fromCols E F‖ = ‖Matrix.fromCols F E‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [frobenius_norm_fromCols_sq E F, frobenius_norm_fromCols_sq F E, add_comm]
      rw [hEF_eq]

/-- **Right-orthonormal invariance of `Matrix.karlsonWalden` in the first argument**:
if `U : Matrix n k ℝ` satisfies `U * Uᵀ = 1`, then `karlsonWalden (A * U) R = karlsonWalden A R`. -/
theorem karlsonWalden_mul_right_of_mul_transpose_eq_one {m n k d : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype k] [Fintype d] [DecidableEq d]
    (A : Matrix m n ℝ) (U : Matrix n k ℝ) (hU : U * Uᵀ = 1) (R : Matrix m d ℝ) :
    karlsonWalden (A * U) R = karlsonWalden A R := by
  classical
  have hsq : karlsonWalden (A * U) R ^ 2 = karlsonWalden A R ^ 2 := by
    rw [karlsonWalden_sq_eq_sInf_aux (A * U) R, karlsonWalden_sq_eq_sInf_aux A R]
    have hbdd₁ : BddBelow {v : ℝ | ∃ (E : Matrix m k ℝ) (F : Matrix m d ℝ),
        (A * U)ᵀ * F + Eᵀ * R = -((A * U)ᵀ * R) ∧ v = ‖Matrix.fromCols E F‖ ^ 2} :=
      ⟨0, fun _ ⟨_, _, _, hv⟩ ↦ hv ▸ sq_nonneg _⟩
    have hbdd₂ : BddBelow {v : ℝ | ∃ (E : Matrix m n ℝ) (F : Matrix m d ℝ),
        Aᵀ * F + Eᵀ * R = -(Aᵀ * R) ∧ v = ‖Matrix.fromCols E F‖ ^ 2} :=
      ⟨0, fun _ ⟨_, _, _, hv⟩ ↦ hv ▸ sq_nonneg _⟩
    refine le_antisymm ?_ ?_
    · refine le_csInf ⟨‖Matrix.fromCols (-A) 0‖ ^ 2, -A, 0, ?_, rfl⟩ ?_
      · simp
      · rintro _ ⟨E, F, hEF, rfl⟩
        have hEFU : (A * U)ᵀ * F + (E * U)ᵀ * R = -((A * U)ᵀ * R) := by
          calc (A * U)ᵀ * F + (E * U)ᵀ * R
              = Uᵀ * (Aᵀ * F + Eᵀ * R) := by
                simp only [transpose_mul, Matrix.mul_assoc, Matrix.mul_add]
            _ = Uᵀ * (-(Aᵀ * R)) := by rw [hEF]
            _ = -((A * U)ᵀ * R) := by
                simp only [transpose_mul, Matrix.mul_neg, Matrix.mul_assoc]
        have hEU_norm : ‖E * U‖ ^ 2 = ‖E‖ ^ 2 := by
          rw [frobenius_norm_sq_eq_trace_mul_transpose (E * U),
            frobenius_norm_sq_eq_trace_mul_transpose E]
          calc ((E * U) * (E * U)ᵀ).trace
              = (E * (U * Uᵀ) * Eᵀ).trace := by
                simp only [transpose_mul, Matrix.mul_assoc]
            _ = (E * Eᵀ).trace := by rw [hU, Matrix.mul_one]
        have hnorm : ‖Matrix.fromCols (E * U) F‖ ^ 2 = ‖Matrix.fromCols E F‖ ^ 2 := by
          rw [frobenius_norm_fromCols_sq, frobenius_norm_fromCols_sq, hEU_norm]
        exact csInf_le hbdd₁ ⟨E * U, F, hEFU, hnorm.symm⟩
    · refine le_csInf ⟨‖Matrix.fromCols (-(A * U)) 0‖ ^ 2, -(A * U), 0, ?_, rfl⟩ ?_
      · simp
      · rintro _ ⟨E', F', hEF', rfl⟩
        have hEF'_lift : Aᵀ * F' + (E' * Uᵀ)ᵀ * R = -(Aᵀ * R) := by
          have hmul := congrArg (U * ·) hEF'
          calc Aᵀ * F' + (E' * Uᵀ)ᵀ * R
              = (U * Uᵀ) * (Aᵀ * F') + U * (E'ᵀ * R) := by
                rw [hU, Matrix.one_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
            _ = U * ((A * U)ᵀ * F' + E'ᵀ * R) := by
                simp only [transpose_mul, Matrix.mul_add, Matrix.mul_assoc]
            _ = U * (-((A * U)ᵀ * R)) := by rw [hmul]
            _ = -((U * Uᵀ) * (Aᵀ * R)) := by
                simp only [transpose_mul, Matrix.mul_neg, Matrix.mul_assoc]
            _ = -(Aᵀ * R) := by rw [hU, Matrix.one_mul]
        have hE'U_norm : ‖E' * Uᵀ‖ ^ 2 ≤ ‖E'‖ ^ 2 := by
          let P : Matrix k k ℝ := Uᵀ * U
          have hPs : P.IsSymm := by
            simp [IsSymm, P, transpose_mul]
          have hPi : P * P = P := by
            calc (Uᵀ * U) * (Uᵀ * U) = Uᵀ * (U * Uᵀ) * U := by simp only [Matrix.mul_assoc]
              _ = Uᵀ * U := by rw [hU, Matrix.mul_one]
          have hdiff : 0 ≤ ‖E' * (1 - P)‖ ^ 2 := sq_nonneg _
          rw [frobenius_norm_sq_eq_trace_mul_transpose (E' * (1 - P))] at hdiff
          rw [frobenius_norm_sq_eq_trace_mul_transpose (E' * Uᵀ),
            frobenius_norm_sq_eq_trace_mul_transpose E']
          have htr_id :
              ((E' * (1 - P)) * (E' * (1 - P))ᵀ).trace =
                (E' * E'ᵀ).trace - ((E' * Uᵀ) * (E' * Uᵀ)ᵀ).trace := by
            have h1P : (1 - P) * (1 - P)ᵀ = 1 - P := by
              rw [transpose_sub, transpose_one, hPs.eq]
              calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
                _ = 1 - P := by rw [hPi]; abel
            calc ((E' * (1 - P)) * (E' * (1 - P))ᵀ).trace
                = (E' * ((1 - P) * (1 - P)ᵀ) * E'ᵀ).trace := by
                  simp only [transpose_mul, Matrix.mul_assoc]
              _ = (E' * (1 - P) * E'ᵀ).trace := by rw [h1P]
              _ = (E' * E'ᵀ - (E' * Uᵀ) * (E' * Uᵀ)ᵀ).trace := by
                  congr 1
                  simp only [P, transpose_mul, transpose_transpose, Matrix.mul_sub,
                    Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
              _ = (E' * E'ᵀ).trace - ((E' * Uᵀ) * (E' * Uᵀ)ᵀ).trace := trace_sub _ _
          linarith
        have hnorm_le : ‖Matrix.fromCols (E' * Uᵀ) F'‖ ^ 2 ≤ ‖Matrix.fromCols E' F'‖ ^ 2 := by
          rw [frobenius_norm_fromCols_sq, frobenius_norm_fromCols_sq]
          linarith
        exact (csInf_le hbdd₂ ⟨E' * Uᵀ, F', hEF'_lift, rfl⟩).trans hnorm_le
  exact (sq_eq_sq₀ (karlsonWalden_nonneg _ _) (karlsonWalden_nonneg _ _)).mp hsq

/-- **Right-orthonormal invariance of `Matrix.karlsonWalden` in the second argument**:
if `V : Matrix d k ℝ` satisfies `V * Vᵀ = 1`, then `karlsonWalden A (R * V) = karlsonWalden A R`. -/
theorem karlsonWalden_mul_left_of_mul_transpose_eq_one {m n d k : Type*}
    [Fintype m] [Fintype n] [Fintype d] [DecidableEq d] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (R : Matrix m d ℝ) (V : Matrix d k ℝ) (hV : V * Vᵀ = 1) :
    karlsonWalden A (R * V) = karlsonWalden A R := by
  classical
  rw [karlsonWalden_comm A (R * V), karlsonWalden_mul_right_of_mul_transpose_eq_one R V hV A,
    karlsonWalden_comm]

/-- **Lower bound `karlsonWalden A R ≤ lsBinaryBackwardError A R`** (`ν(A, R) ≤ μ(A, R)`). -/
theorem karlsonWalden_le_lsBinaryBackwardError {m n d : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype d] [DecidableEq d] (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    karlsonWalden A R ≤ lsBinaryBackwardError A R := by
  have hsq : karlsonWalden A R ^ 2 ≤ lsBinaryBackwardError A R ^ 2 := by
    rw [karlsonWalden_sq_eq_sInf_aux, lsBinaryBackwardError_sq_eq_sInf_proj]
    refine le_csInf ⟨‖R‖ ^ 2, 0, isSymm_zero, Matrix.zero_mul 0, by simp⟩ ?_
    rintro _ ⟨P, hPs, hPi, rfl⟩
    let E : Matrix m n ℝ := -(P * A)
    let F : Matrix m d ℝ := -((1 - P) * R)
    have hEF : Aᵀ * F + Eᵀ * R = -(Aᵀ * R) := by
      calc Aᵀ * (-((1 - P) * R)) + (-(P * A))ᵀ * R
          = -(Aᵀ * (1 - P) * R) - Aᵀ * P * R := by
              rw [Matrix.mul_neg, transpose_neg, Matrix.neg_mul, transpose_mul, hPs.eq]
              simp only [Matrix.mul_assoc]
              abel
        _ = -(Aᵀ * ((1 - P) + P) * R) := by
              rw [Matrix.mul_add, Matrix.add_mul]
              abel
        _ = -(Aᵀ * R) := by rw [sub_add_cancel, Matrix.mul_one]
    have hnorm : ‖Matrix.fromCols E F‖ ^ 2 = ‖P * A‖ ^ 2 + ‖(1 - P) * R‖ ^ 2 := by
      rw [frobenius_norm_fromCols_sq]
      simp [E, F]
    exact csInf_le ⟨0, fun _ ⟨_, _, _, hv⟩ ↦ hv ▸ sq_nonneg _⟩ ⟨E, F, hEF, hnorm.symm⟩
  exact (sq_le_sq₀ (karlsonWalden_nonneg A R) (lsBinaryBackwardError_nonneg A R)).mp hsq

/-- Connection to `TauCeti`'s canonical `LinearMap.rightSingularBasis`: `karlsonWalden A R`
coincides with the root-sum-of-squares over `R.toEuclideanLin.rightSingularBasis`. -/
theorem karlsonWalden_eq_rightSingularBasis {m n d : Type*} [Fintype m]
    [Fintype n] [Fintype d] [DecidableEq d] (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    karlsonWalden A R =
      Real.sqrt (∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ d)),
        karlsonWaldenVec A (R *ᵥ (R.toEuclideanLin.rightSingularBasis i).ofLp) ^ 2) := by
  classical
  let e : d ≃ Fin (Module.finrank ℝ (EuclideanSpace ℝ d)) :=
    (Fintype.equivFin d).trans (finCongr finrank_euclideanSpace.symm)
  let b : OrthonormalBasis d ℝ (EuclideanSpace ℝ d) :=
    R.toEuclideanLin.rightSingularBasis.reindex e.symm
  have hb : ∀ j : d, ∃ μ : ℝ, (Rᵀ * R) *ᵥ (b j).ofLp = μ • (b j).ofLp := by
    intro j
    refine ⟨R.toEuclideanLin.singularValues (e j) ^ 2, ?_⟩
    have h := congrArg WithLp.ofLp (R.toEuclideanLin.adjoint_comp_self_rightSingularBasis (e j))
    simpa only [b, OrthonormalBasis.reindex_apply, Equiv.symm_symm, LinearMap.comp_apply,
      ← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial,
      toEuclideanLin, toLpLin_mul_same, toLpLin_apply, ← mulVec_mulVec, WithLp.ofLp_smul,
      RCLike.real_smul_eq_coe_smul, RCLike.ofReal_real_eq_id, id_eq] using h
  have hsum : ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ d)),
      karlsonWaldenVec A (R *ᵥ (R.toEuclideanLin.rightSingularBasis i).ofLp) ^ 2 =
      ∑ j : d, karlsonWaldenVec A (R *ᵥ (b j).ofLp) ^ 2 := by
    refine (Fintype.sum_equiv e (fun j ↦ karlsonWaldenVec A (R *ᵥ (b j).ofLp) ^ 2)
      (fun i ↦ karlsonWaldenVec A (R *ᵥ (R.toEuclideanLin.rightSingularBasis i).ofLp) ^ 2)
      fun j ↦ ?_).symm
    simp [b]
  rw [hsum, sum_karlsonWaldenVec_sq_eq_sInf_of_eigenbasis A R b hb, ← karlsonWalden_eq_sInf]

/-- **Sharp `√2` upper bound `lsBinaryBackwardError A R ≤ √2 * karlsonWalden A R`**
(`μ(A, R) ≤ √2 · ν(A, R)`). -/
theorem lsBinaryBackwardError_le_sqrt_two_mul_karlsonWalden
    {m n d : Type*} [Fintype m] [DecidableEq m] [Fintype n] [Fintype d] [DecidableEq d]
    (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    lsBinaryBackwardError A R ≤ Real.sqrt 2 * karlsonWalden A R := by
  classical
  have hsq : lsBinaryBackwardError A R ^ 2 ≤ 2 * karlsonWalden A R ^ 2 := by
    let hH := isHermitian_sub_mul_transpose A R
    let U : Matrix m m ℝ := hH.eigenvectorUnitary
    let lam : m → ℝ := hH.eigenvalues
    let P : Matrix m m ℝ := negEigProjector A R
    let Q : Matrix m m ℝ := 1 - P
    let D1 : Matrix m m ℝ := U * diagonal (fun i ↦ Real.sqrt (max (-lam i) 0)) * Uᵀ
    let D2 : Matrix m m ℝ := U * diagonal (fun i ↦ Real.sqrt (max (lam i) 0)) * Uᵀ
    have hUtU : Uᵀ * U = 1 := by
      have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
      simpa only [U, Unitary.coe_star, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial] using h
    have hUUt : U * Uᵀ = 1 := by
      have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
      simpa only [U, Unitary.coe_star, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial] using h
    have hspec : A * Aᵀ - R * Rᵀ = U * diagonal lam * Uᵀ := by
      have h := hH.spectral_theorem
      simpa only [U, lam, Unitary.conjStarAlgAut_apply, Unitary.coe_star,
        star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
        RCLike.ofReal_real_eq_id, Function.id_comp] using h
    have hPs : P.IsSymm := negEigProjector_isSymm A R
    have hPi : P * P = P := negEigProjector_mul_self A R
    have hQs : Q.IsSymm := isSymm_one.sub hPs
    have hQi : Q * Q = Q := by
      calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
        _ = 1 - P := by rw [hPi]; abel
    have hPQ : P * Q = 0 := by
      calc P * (1 - P) = P - P * P := by noncomm_ring
        _ = 0 := by rw [hPi, sub_self]
    have hQP : Q * P = 0 := by
      calc (1 - P) * P = P - P * P := by noncomm_ring
        _ = 0 := by rw [hPi, sub_self]
    have hD1s : D1ᵀ = D1 := by
      simp only [D1, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
    have hD2s : D2ᵀ = D2 := by
      simp only [D2, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
    have hconj_mul : ∀ a b : m → ℝ,
        (U * diagonal a * Uᵀ) * (U * diagonal b * Uᵀ) =
          U * diagonal (fun i ↦ a i * b i) * Uᵀ := by
      intro a b
      calc (U * diagonal a * Uᵀ) * (U * diagonal b * Uᵀ)
          = U * diagonal a * (Uᵀ * U) * diagonal b * Uᵀ := by noncomm_ring
        _ = U * (diagonal a * diagonal b) * Uᵀ := by rw [hUtU]; noncomm_ring
        _ = U * diagonal (fun i ↦ a i * b i) * Uᵀ := by
              rw [diagonal_mul_diagonal]
    have hQ_eq : Q = U * diagonal (fun i ↦ if lam i < 0 then (0 : ℝ) else 1) * Uᵀ := by
      have hsum : diagonal (fun i ↦ if lam i < 0 then (1 : ℝ) else 0) +
          diagonal (fun i ↦ if lam i < 0 then (0 : ℝ) else 1) = (1 : Matrix m m ℝ) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.add_apply, diagonal_apply_eq, Matrix.one_apply_eq]
          split_ifs <;> simp
        · simp [hij]
      have hPQ1 : P + U * diagonal (fun i ↦ if lam i < 0 then (0 : ℝ) else 1) * Uᵀ = 1 := by
        dsimp [P]
        rw [negEigProjector_def, ← Matrix.add_mul, ← Matrix.mul_add, hsum, Matrix.mul_one, hUUt]
      exact (eq_sub_of_add_eq' hPQ1).symm
    have hG11 : (P * A) * (P * A)ᵀ + D1 * D1ᵀ = (P * R) * (P * R)ᵀ := by
      have hPR_PA : (P * R) * (P * R)ᵀ - (P * A) * (P * A)ᵀ =
          -(P * (A * Aᵀ - R * Rᵀ) * P) := by
        rw [transpose_mul, transpose_mul, hPs.eq]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        abel
      have hPHP : -(P * (A * Aᵀ - R * Rᵀ) * P) =
          U * diagonal (fun i ↦ -((if lam i < 0 then (1 : ℝ) else 0) * lam i *
            (if lam i < 0 then (1 : ℝ) else 0))) * Uᵀ := by
        rw [hspec]
        dsimp [P]
        rw [negEigProjector_def,
          hconj_mul (fun i ↦ if lam i < 0 then (1 : ℝ) else 0) lam,
          hconj_mul _ (fun i ↦ if lam i < 0 then (1 : ℝ) else 0),
          ← Matrix.neg_mul, ← Matrix.mul_neg]
        congr 2
        ext i j
        by_cases hij : i = j <;> simp [hij]
      have hD1_sq : D1 * D1ᵀ =
          U * diagonal (fun i ↦
            Real.sqrt (max (-lam i) 0) * Real.sqrt (max (-lam i) 0)) * Uᵀ := by
        rw [hD1s]
        exact hconj_mul _ _
      have hdiag1 : diagonal (fun i ↦ -((if lam i < 0 then (1 : ℝ) else 0) * lam i *
          (if lam i < 0 then (1 : ℝ) else 0))) =
          diagonal (fun i ↦ Real.sqrt (max (-lam i) 0) * Real.sqrt (max (-lam i) 0)) := by
        congr 1 with i
        split_ifs with hi
        · have hnonneg : 0 ≤ -lam i := neg_nonneg.mpr hi.le
          rw [max_eq_left hnonneg, Real.mul_self_sqrt hnonneg]
          ring
        · have hnonpos : -lam i ≤ 0 := neg_nonpos.mpr (not_lt.mp hi)
          rw [max_eq_right hnonpos, Real.sqrt_zero]
          ring
      have hdiff : (P * R) * (P * R)ᵀ - (P * A) * (P * A)ᵀ = D1 * D1ᵀ := by
        rw [hPR_PA, hPHP, hdiag1, ← hD1_sq]
      exact (sub_eq_iff_eq_add'.mp hdiff).symm
    have hG22 : (Q * R) * (Q * R)ᵀ + D2 * D2ᵀ = (Q * A) * (Q * A)ᵀ := by
      have hQA_QR : (Q * A) * (Q * A)ᵀ - (Q * R) * (Q * R)ᵀ =
          Q * (A * Aᵀ - R * Rᵀ) * Q := by
        rw [transpose_mul, transpose_mul, hQs.eq]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      have hQHQ : Q * (A * Aᵀ - R * Rᵀ) * Q =
          U * diagonal (fun i ↦ (if lam i < 0 then (0 : ℝ) else 1) * lam i *
            (if lam i < 0 then (0 : ℝ) else 1)) * Uᵀ := by
        rw [hspec, hQ_eq, hconj_mul, hconj_mul]
      have hD2_sq : D2 * D2ᵀ =
          U * diagonal (fun i ↦
            Real.sqrt (max (lam i) 0) * Real.sqrt (max (lam i) 0)) * Uᵀ := by
        rw [hD2s]
        exact hconj_mul _ _
      have hdiag2 : diagonal (fun i ↦ (if lam i < 0 then (0 : ℝ) else 1) * lam i *
          (if lam i < 0 then (0 : ℝ) else 1)) =
          diagonal (fun i ↦ Real.sqrt (max (lam i) 0) * Real.sqrt (max (lam i) 0)) := by
        congr 1 with i
        split_ifs with hi
        · rw [max_eq_right hi.le, Real.sqrt_zero]
          ring
        · have hnonneg : 0 ≤ lam i := not_lt.mp hi
          rw [max_eq_left hnonneg, Real.mul_self_sqrt hnonneg]
          ring
      have hdiff : (Q * A) * (Q * A)ᵀ - (Q * R) * (Q * R)ᵀ = D2 * D2ᵀ := by
        rw [hQA_QR, hQHQ, hdiag2, ← hD2_sq]
      exact (sub_eq_iff_eq_add'.mp hdiff).symm
    have hG12 : (P * A) * (Q * A)ᵀ = (P * R) * (Q * R)ᵀ := by
      have hPHQ : P * (A * Aᵀ - R * Rᵀ) * Q = 0 := by
        rw [hspec, hQ_eq]
        dsimp [P]
        rw [negEigProjector_def,
          hconj_mul (fun i ↦ if lam i < 0 then (1 : ℝ) else 0) lam,
          hconj_mul _ (fun i ↦ if lam i < 0 then (0 : ℝ) else 1)]
        have hdiag0 : diagonal (fun i ↦ (if lam i < 0 then (1 : ℝ) else 0) * lam i *
            (if lam i < 0 then (0 : ℝ) else 1)) = 0 := by
          ext i j
          by_cases hij : i = j
          · subst hij
            simp only [diagonal_apply_eq, Matrix.zero_apply]
            split_ifs <;> ring
          · simp [hij]
        rw [hdiag0, Matrix.mul_zero, Matrix.zero_mul]
      have hsub : (P * A) * (Q * A)ᵀ - (P * R) * (Q * R)ᵀ = 0 := by
        calc (P * A) * (Q * A)ᵀ - (P * R) * (Q * R)ᵀ
            = P * (A * Aᵀ - R * Rᵀ) * Q := by
                rw [transpose_mul, transpose_mul, hQs.eq]
                simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
          _ = 0 := hPHQ
      exact sub_eq_zero.mp hsub
    let MA : Matrix (m ⊕ m) (n ⊕ m) ℝ :=
      Matrix.fromRows (Matrix.fromCols (P * A) D1) (Matrix.fromCols (Q * A) 0)
    let MR : Matrix (m ⊕ m) (d ⊕ m) ℝ :=
      Matrix.fromRows (Matrix.fromCols (P * R) 0) (Matrix.fromCols (Q * R) D2)
    have hGram : MA * MAᵀ = MR * MRᵀ := by
      rw [← Matrix.ext_iff]
      simp only [Sum.forall, forall_and, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.transpose_apply, MA, MR, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
        Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.zero_apply,
        mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
      refine ⟨⟨fun i j ↦ ?_, fun i j ↦ ?_⟩, ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩⟩
      · have h := congrFun (congrFun hG11 i) j
        simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply] using h
      · have h := congrFun (congrFun hG12 j) i
        simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
        have hL : (∑ a₁, (∑ j_1, Q i j_1 * A j_1 a₁) * ∑ j_2, P j j_2 * A j_2 a₁) =
            ∑ j_1, (∑ j_2, P j j_2 * A j_2 j_1) * ∑ j_3, Q i j_3 * A j_3 j_1 :=
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        have hR : (∑ a₁, (∑ j_1, Q i j_1 * R j_1 a₁) * ∑ j_2, P j j_2 * R j_2 a₁) =
            ∑ j_1, (∑ j_2, P j j_2 * R j_2 j_1) * ∑ j_3, Q i j_3 * R j_3 j_1 :=
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        rw [hL, hR, h]
      · have h := congrFun (congrFun hG12 i) j
        simpa only [Matrix.mul_apply, Matrix.transpose_apply] using h
      · have h := congrFun (congrFun hG22 i) j
        simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply] using h.symm
    let V : Matrix (n ⊕ m) (d ⊕ m) ℝ := MA.pinv * MR
    obtain ⟨hMP1, hMP2, _, hMP4⟩ := pinv_eq_iff_isMoorePenroseInverse.mp (rfl : MA.pinv = MA.pinv)
    have hMA_V : MA * V = MR := by
      let RB : Matrix (m ⊕ m) (m ⊕ m) ℝ := 1 - MA * MA.pinv
      have hRBs : RBᵀ = RB := (isSymm_one_sub_mul_pinv MA).eq
      have hRB_MA : RB * MA = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul, hMP1, sub_self]
      have hRB_MR_sq : ‖RB * MR‖ ^ 2 = 0 := by
        rw [frobenius_norm_sq_eq_trace_mul_transpose, transpose_mul, hRBs,
          Matrix.mul_assoc RB MR (MRᵀ * RB), ← Matrix.mul_assoc MR MRᵀ RB,
          ← hGram, Matrix.mul_assoc MA MAᵀ RB, ← Matrix.mul_assoc RB MA (MAᵀ * RB),
          hRB_MA, Matrix.zero_mul, trace_zero]
      have hRB_MR : RB * MR = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hRB_MR_sq)
      have hsub : MR - MA * V = 0 := by
        calc MR - MA * (MA.pinv * MR)
            = (1 - MA * MA.pinv) * MR := by
                rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
          _ = RB * MR := rfl
          _ = 0 := hRB_MR
      exact (sub_eq_zero.mp hsub).symm
    have hPA_symm : (MA.pinv * MA).IsSymm := by
      rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial]
      exact hMP4.eq
    have hPA_idem : (MA.pinv * MA) * (MA.pinv * MA) = MA.pinv * MA := by
      rw [← Matrix.mul_assoc (MA.pinv * MA) MA.pinv MA, hMP2]
    have hV_Vt : V * Vᵀ = MA.pinv * MA := by
      calc V * Vᵀ
          = (MA.pinv * MR) * (MRᵀ * (MA.pinv)ᵀ) := by
              simp only [V, transpose_mul, Matrix.mul_assoc]
        _ = MA.pinv * (MR * MRᵀ) * (MA.pinv)ᵀ := by simp only [Matrix.mul_assoc]
        _ = MA.pinv * (MA * MAᵀ) * (MA.pinv)ᵀ := by rw [← hGram]
        _ = (MA.pinv * MA) * (MA.pinv * MA)ᵀ := by
              simp only [transpose_mul, Matrix.mul_assoc]
        _ = (MA.pinv * MA) * (MA.pinv * MA) := by rw [hPA_symm.eq]
        _ = MA.pinv * MA := hPA_idem
    have hMR_Vt : MR * Vᵀ = MA := by
      calc MR * Vᵀ = (MA * V) * Vᵀ := by rw [hMA_V]
        _ = MA * (V * Vᵀ) := Matrix.mul_assoc MA V Vᵀ
        _ = MA * (MA.pinv * MA) := by rw [hV_Vt]
        _ = MA := by rw [← Matrix.mul_assoc, hMP1]
    have hVtV_symm : (Vᵀ * V).IsSymm := by
      rw [IsSymm, transpose_mul, transpose_transpose]
    have hVtV_idem : (Vᵀ * V) * (Vᵀ * V) = Vᵀ * V := by
      calc (Vᵀ * V) * (Vᵀ * V)
          = Vᵀ * (V * Vᵀ) * V := by simp only [Matrix.mul_assoc]
        _ = Vᵀ * (MA.pinv * MA) * V := by rw [hV_Vt]
        _ = Vᵀ * ((MA.pinv * MA * MA.pinv) * MR) := by
              simp only [V, Matrix.mul_assoc]
        _ = Vᵀ * (MA.pinv * MR) := by rw [hMP2]
        _ = Vᵀ * V := rfl
    let X : Matrix d n ℝ := Matrix.of fun i j ↦ V (Sum.inl j) (Sum.inl i)
    have hQR_X : (Q * A) * Xᵀ = Q * R := by
      ext i j
      have h := congrFun (congrFun hMA_V (Sum.inr i)) (Sum.inl j)
      simpa only [MA, MR, X, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl,
        Matrix.fromCols_apply_inr, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
        add_zero] using h
    have hPR_X : (P * R) * X = P * A := by
      ext i j
      have h := congrFun (congrFun hMR_Vt (Sum.inl i)) (Sum.inl j)
      simpa only [MA, MR, X, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.fromRows_apply_inl, Matrix.fromCols_apply_inl,
        Matrix.fromCols_apply_inr, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
        add_zero] using h
    have hPA_X_norm : ‖(P * A) * Xᵀ‖ ^ 2 ≤ ‖P * A‖ ^ 2 := by
      let B1 : Matrix m (n ⊕ m) ℝ := Matrix.fromCols (P * A) 0
      have hB1V : B1 * V = Matrix.fromCols ((P * A) * Xᵀ)
          (Matrix.of fun i j ↦ (B1 * V) i (Sum.inr j)) := by
        ext i (j | j)
        · simp [B1, X, Matrix.mul_apply, Fintype.sum_sum_type]
        · simp
      have hle_left : ‖(P * A) * Xᵀ‖ ^ 2 ≤ ‖B1 * V‖ ^ 2 := by
        rw [hB1V, frobenius_norm_fromCols_sq]
        exact le_add_of_nonneg_right (sq_nonneg _)
      have hBV_norm : ‖B1 * V‖ ^ 2 ≤ ‖P * A‖ ^ 2 := by
        calc ‖B1 * V‖ ^ 2
            = ((B1 * V) * (B1 * V)ᵀ).trace := frobenius_norm_sq_eq_trace_mul_transpose _
          _ = (B1 * (V * Vᵀ) * B1ᵀ).trace := by
                simp only [transpose_mul, Matrix.mul_assoc]
          _ = (B1 * (MA.pinv * MA) * B1ᵀ).trace := by rw [hV_Vt]
          _ = (B1 * ((MA.pinv * MA) * (MA.pinv * MA)ᵀ) * B1ᵀ).trace := by
                rw [hPA_symm.eq, hPA_idem]
          _ = ((B1 * (MA.pinv * MA)) * (B1 * (MA.pinv * MA))ᵀ).trace := by
                simp only [transpose_mul, Matrix.mul_assoc]
          _ = ‖B1 * (MA.pinv * MA)‖ ^ 2 :=
                (frobenius_norm_sq_eq_trace_mul_transpose _).symm
          _ ≤ ‖B1 * (MA.pinv * MA)‖ ^ 2 + ‖B1 * (1 - MA.pinv * MA)‖ ^ 2 :=
                le_add_of_nonneg_right (sq_nonneg _)
          _ = ‖B1‖ ^ 2 :=
                (frobenius_norm_sq_eq_mul_proj_add_compl hPA_symm hPA_idem B1).symm
          _ = ‖P * A‖ ^ 2 := by
                rw [frobenius_norm_fromCols_sq, norm_zero, zero_pow two_ne_zero, add_zero]
      exact hle_left.trans hBV_norm
    have hQR_X_norm : ‖(Q * R) * X‖ ^ 2 ≤ ‖Q * R‖ ^ 2 := by
      let B2 : Matrix m (d ⊕ m) ℝ := Matrix.fromCols (Q * R) 0
      have hB2Vt : B2 * Vᵀ = Matrix.fromCols ((Q * R) * X)
          (Matrix.of fun i j ↦ (B2 * Vᵀ) i (Sum.inr j)) := by
        ext i (j | j)
        · simp [B2, X, Matrix.mul_apply, Fintype.sum_sum_type]
        · simp
      have hle_left : ‖(Q * R) * X‖ ^ 2 ≤ ‖B2 * Vᵀ‖ ^ 2 := by
        rw [hB2Vt, frobenius_norm_fromCols_sq]
        exact le_add_of_nonneg_right (sq_nonneg _)
      have hBVt_norm : ‖B2 * Vᵀ‖ ^ 2 ≤ ‖Q * R‖ ^ 2 := by
        calc ‖B2 * Vᵀ‖ ^ 2
            = ((B2 * Vᵀ) * (B2 * Vᵀ)ᵀ).trace := frobenius_norm_sq_eq_trace_mul_transpose _
          _ = (B2 * (Vᵀ * V) * B2ᵀ).trace := by
                simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
          _ = (B2 * ((Vᵀ * V) * (Vᵀ * V)ᵀ) * B2ᵀ).trace := by
                rw [hVtV_symm.eq, hVtV_idem]
          _ = ((B2 * (Vᵀ * V)) * (B2 * (Vᵀ * V))ᵀ).trace := by
                simp only [transpose_mul, Matrix.mul_assoc]
          _ = ‖B2 * (Vᵀ * V)‖ ^ 2 :=
                (frobenius_norm_sq_eq_trace_mul_transpose _).symm
          _ ≤ ‖B2 * (Vᵀ * V)‖ ^ 2 + ‖B2 * (1 - Vᵀ * V)‖ ^ 2 :=
                le_add_of_nonneg_right (sq_nonneg _)
          _ = ‖B2‖ ^ 2 :=
                (frobenius_norm_sq_eq_mul_proj_add_compl hVtV_symm hVtV_idem B2).symm
          _ = ‖Q * R‖ ^ 2 := by
                rw [frobenius_norm_fromCols_sq, norm_zero, zero_pow two_ne_zero, add_zero]
      exact hle_left.trans hBVt_norm
    have htr_AR : (X * Aᵀ * R).trace = lsBinaryBackwardError A R ^ 2 := by
      have htr_PA : (((P * A) * Xᵀ)ᵀ * (P * R)).trace = ‖P * A‖ ^ 2 := by
        calc (((P * A) * Xᵀ)ᵀ * (P * R)).trace
            = ((X * (P * A)ᵀ) * (P * R)).trace := by
                rw [transpose_mul, transpose_transpose]
          _ = ((P * R) * (X * (P * A)ᵀ)).trace := trace_mul_comm _ _
          _ = (((P * R) * X) * (P * A)ᵀ).trace := by rw [← Matrix.mul_assoc]
          _ = ((P * A) * (P * A)ᵀ).trace := by rw [hPR_X]
          _ = ‖P * A‖ ^ 2 := (frobenius_norm_sq_eq_trace_mul_transpose _).symm
      have htr_QR : (((Q * A) * Xᵀ)ᵀ * (Q * R)).trace = ‖Q * R‖ ^ 2 := by
        rw [hQR_X, frobenius_norm_sq_eq_trace_transpose_mul]
      have hcross1 : ((P * A) * Xᵀ)ᵀ * (Q * R) = 0 := by
        calc ((P * A) * Xᵀ)ᵀ * (Q * R)
            = X * Aᵀ * Pᵀ * Q * R := by
                simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
          _ = X * Aᵀ * (P * Q) * R := by
                rw [hPs.eq]
                simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hPQ, Matrix.mul_zero, Matrix.zero_mul]
      have hcross2 : ((Q * A) * Xᵀ)ᵀ * (P * R) = 0 := by
        calc ((Q * A) * Xᵀ)ᵀ * (P * R)
            = X * Aᵀ * Qᵀ * P * R := by
                simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
          _ = X * Aᵀ * (Q * P) * R := by
                rw [hQs.eq]
                simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hQP, Matrix.mul_zero, Matrix.zero_mul]
      have hA_split : P * A + Q * A = A := by
        dsimp [Q]; rw [Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
      have hR_split : P * R + Q * R = R := by
        dsimp [Q]; rw [Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
      have hprod : X * Aᵀ * R =
          ((P * A) * Xᵀ)ᵀ * (P * R) + ((P * A) * Xᵀ)ᵀ * (Q * R) +
            (((Q * A) * Xᵀ)ᵀ * (P * R) + ((Q * A) * Xᵀ)ᵀ * (Q * R)) := by
        calc X * Aᵀ * R
            = (A * Xᵀ)ᵀ * R := by rw [transpose_mul, transpose_transpose]
          _ = ((P * A + Q * A) * Xᵀ)ᵀ * (P * R + Q * R) := by rw [hA_split, hR_split]
          _ = (((P * A) * Xᵀ)ᵀ + ((Q * A) * Xᵀ)ᵀ) * (P * R + Q * R) := by
                rw [Matrix.add_mul, transpose_add]
          _ = ((P * A) * Xᵀ)ᵀ * (P * R) + ((P * A) * Xᵀ)ᵀ * (Q * R) +
                (((Q * A) * Xᵀ)ᵀ * (P * R) + ((Q * A) * Xᵀ)ᵀ * (Q * R)) := by
                rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
                abel
      rw [hprod, hcross1, hcross2, add_zero, zero_add, trace_add, htr_PA, htr_QR,
        lsBinaryBackwardError_sq_eq_frobenius_add_negEigSum]
      exact frobenius_norm_negEigProjector_sq A R
    have hnorm_sum : ‖A * Xᵀ‖ ^ 2 + ‖R * X‖ ^ 2 ≤ 2 * lsBinaryBackwardError A R ^ 2 := by
      have hAXt : ‖A * Xᵀ‖ ^ 2 = ‖(P * A) * Xᵀ‖ ^ 2 + ‖Q * R‖ ^ 2 := by
        rw [frobenius_norm_sq_eq_proj_add_compl hPs hPi (A * Xᵀ)]
        change ‖P * (A * Xᵀ)‖ ^ 2 + ‖Q * (A * Xᵀ)‖ ^ 2 = _
        rw [← Matrix.mul_assoc P A Xᵀ, ← Matrix.mul_assoc Q A Xᵀ, hQR_X]
      have hRX : ‖R * X‖ ^ 2 = ‖P * A‖ ^ 2 + ‖(Q * R) * X‖ ^ 2 := by
        rw [frobenius_norm_sq_eq_proj_add_compl hPs hPi (R * X)]
        change ‖P * (R * X)‖ ^ 2 + ‖Q * (R * X)‖ ^ 2 = _
        rw [← Matrix.mul_assoc P R X, ← Matrix.mul_assoc Q R X, hPR_X]
      have hmu_eq : ‖P * A‖ ^ 2 + ‖Q * R‖ ^ 2 = lsBinaryBackwardError A R ^ 2 := by
        rw [lsBinaryBackwardError_sq_eq_frobenius_add_negEigSum]
        exact frobenius_norm_negEigProjector_sq A R
      linarith
    have hne : {v : ℝ | ∃ (E : Matrix m n ℝ) (F : Matrix m d ℝ),
        Aᵀ * F + Eᵀ * R = -(Aᵀ * R) ∧ v = ‖Matrix.fromCols E F‖ ^ 2}.Nonempty :=
      ⟨‖Matrix.fromCols 0 (-R)‖ ^ 2, 0, -R, by simp, rfl⟩
    suffices hdiv : lsBinaryBackwardError A R ^ 2 / 2 ≤ karlsonWalden A R ^ 2 by linarith
    rw [karlsonWalden_sq_eq_sInf_aux]
    refine le_csInf hne ?_
    rintro _ ⟨E, F, hEF, rfl⟩
    suffices hmul : lsBinaryBackwardError A R ^ 2 ≤ 2 * ‖Matrix.fromCols E F‖ ^ 2 by linarith
    rw [frobenius_norm_fromCols_sq]
    have hEF_X : X * Aᵀ * F + X * Eᵀ * R = -(X * Aᵀ * R) := by
      calc X * Aᵀ * F + X * Eᵀ * R
          = X * (Aᵀ * F + Eᵀ * R) := by
              rw [Matrix.mul_add, Matrix.mul_assoc X Aᵀ F, Matrix.mul_assoc X Eᵀ R]
        _ = X * (-(Aᵀ * R)) := by rw [hEF]
        _ = -(X * Aᵀ * R) := by rw [Matrix.mul_neg, Matrix.mul_assoc]
    have hCS1 : |(X * Aᵀ * F).trace| ≤ ‖A * Xᵀ‖ * ‖F‖ := by
      have h1 : (X * Aᵀ * F).trace = ⟪A * Xᵀ, F⟫_ℝ := by
        rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
          transpose_mul, transpose_transpose]
      rw [h1]
      exact abs_real_inner_le_norm (A * Xᵀ) F
    have hCS2 : |(X * Eᵀ * R).trace| ≤ ‖R * X‖ * ‖E‖ := by
      have h1 : (X * Eᵀ * R).trace = ⟪R * X, E⟫_ℝ := by
        calc (X * Eᵀ * R).trace
            = (Eᵀ * (R * X)).trace := by
                rw [Matrix.mul_assoc X Eᵀ R, trace_mul_comm, Matrix.mul_assoc Eᵀ R X]
          _ = ((R * X)ᵀ * E).trace := by
                rw [← trace_transpose, transpose_mul, transpose_transpose, trace_mul_comm]
          _ = ⟪R * X, E⟫_ℝ := by
                rw [frobenius_inner_eq_trace_conjTranspose_mul,
                  conjTranspose_eq_transpose_of_trivial]
      rw [h1]
      exact abs_real_inner_le_norm (R * X) E
    set μ : ℝ := lsBinaryBackwardError A R
    by_cases hmu0 : μ = 0
    · rw [hmu0]
      norm_num
      positivity
    · have hmu2_pos : 0 < μ ^ 2 := sq_pos_iff.mpr hmu0
      have h1 : μ ^ 2 ≤ ‖A * Xᵀ‖ * ‖F‖ + ‖R * X‖ * ‖E‖ := by
        calc μ ^ 2 = |(X * Aᵀ * R).trace| := by
              rw [htr_AR, abs_of_nonneg (sq_nonneg _)]
          _ = |-(X * Aᵀ * R).trace| := (abs_neg _).symm
          _ = |(X * Aᵀ * F).trace + (X * Eᵀ * R).trace| := by
              rw [← trace_add, hEF_X, trace_neg]
          _ ≤ |(X * Aᵀ * F).trace| + |(X * Eᵀ * R).trace| := abs_add_le _ _
          _ ≤ ‖A * Xᵀ‖ * ‖F‖ + ‖R * X‖ * ‖E‖ := add_le_add hCS1 hCS2
      have h2 : (‖A * Xᵀ‖ * ‖F‖ + ‖R * X‖ * ‖E‖) ^ 2 ≤
          (‖A * Xᵀ‖ ^ 2 + ‖R * X‖ ^ 2) * (‖E‖ ^ 2 + ‖F‖ ^ 2) := by
        nlinarith [sq_nonneg (‖A * Xᵀ‖ * ‖E‖ - ‖R * X‖ * ‖F‖)]
      have hmu4 : μ ^ 2 * μ ^ 2 ≤ μ ^ 2 * (2 * (‖E‖ ^ 2 + ‖F‖ ^ 2)) := by
        calc μ ^ 2 * μ ^ 2
            = (μ ^ 2) ^ 2 := by ring
          _ ≤ (‖A * Xᵀ‖ * ‖F‖ + ‖R * X‖ * ‖E‖) ^ 2 :=
              pow_le_pow_left₀ (sq_nonneg _) h1 2
          _ ≤ (‖A * Xᵀ‖ ^ 2 + ‖R * X‖ ^ 2) * (‖E‖ ^ 2 + ‖F‖ ^ 2) := h2
          _ ≤ (2 * μ ^ 2) * (‖E‖ ^ 2 + ‖F‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hnorm_sum (by positivity)
          _ = μ ^ 2 * (2 * (‖E‖ ^ 2 + ‖F‖ ^ 2)) := by ring
      exact le_of_mul_le_mul_left hmu4 hmu2_pos
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (lsBinaryBackwardError_nonneg A R),
    Real.sqrt_mul zero_le_two, Real.sqrt_sq (karlsonWalden_nonneg A R)] at hsqrt

/-- Single-right-hand-side `Matrix.karlsonWalden` equals `Matrix.karlsonWaldenVec`. -/
@[simp, grind =]
theorem karlsonWalden_replicateCol {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (r : m → ℝ) :
    karlsonWalden A (Matrix.replicateCol (Fin 1) r) = karlsonWaldenVec A r := by
  let R := Matrix.replicateCol (Fin 1) r
  have hG := isHermitian_transpose_mul_self R
  let w0 : Fin 1 → ℝ := (hG.eigenvectorBasis 0).ofLp
  have hw0_norm : w0 0 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) (hG.eigenvectorBasis.norm_eq_one 0)
    rw [EuclideanSpace.norm_sq_eq] at h
    simpa [w0, Real.norm_eq_abs, sq_abs] using h
  have hw0_abs : |w0 0| = 1 := by
    rw [← Real.sqrt_sq_eq_abs, hw0_norm, Real.sqrt_one]
  have hRw0 : R *ᵥ w0 = w0 0 • r := by
    ext i
    simp [R, mulVec, dotProduct, mul_comm]
  rw [karlsonWalden_def, Fin.sum_univ_one, hRw0]
  have hscale : karlsonWaldenVec A (w0 0 • r) = karlsonWaldenVec A r := by
    rcases abs_eq zero_le_one |>.mp hw0_abs with hpos | hneg
    · rw [hpos, one_smul]
    · rw [hneg, neg_one_smul, karlsonWaldenVec_neg_rhs]
  rw [hscale, Real.sqrt_sq (karlsonWaldenVec_nonneg A r)]

/-- Single-right-hand-side lower bound:
`karlsonWaldenVec A r ≤ lsBinaryBackwardError A (replicateCol (Fin 1) r)`. -/
theorem karlsonWaldenVec_le_lsBinaryBackwardError {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (A : Matrix m n ℝ) (r : m → ℝ) :
    karlsonWaldenVec A r ≤ lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r) := by
  rw [← karlsonWalden_replicateCol]
  exact karlsonWalden_le_lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r)

/-- Single-right-hand-side `√2` upper bound:
`lsBinaryBackwardError A (replicateCol (Fin 1) r) ≤ √2 * karlsonWaldenVec A r`. -/
theorem lsBinaryBackwardError_replicateCol_le_sqrt_two_mul_karlsonWaldenVec
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (A : Matrix m n ℝ) (r : m → ℝ) :
    lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r) ≤
      Real.sqrt 2 * karlsonWaldenVec A r := by
  simpa only [karlsonWalden_replicateCol] using
    lsBinaryBackwardError_le_sqrt_two_mul_karlsonWalden A (Matrix.replicateCol (Fin 1) r)

end KarlsonWaldenMulti

end Matrix

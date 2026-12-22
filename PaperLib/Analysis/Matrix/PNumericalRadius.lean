module

public import PaperLib.Analysis.Matrix.SchattenNorm
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Matrix.Basis
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# General Seminorm Numerical Radius and Properties of the Matrix `p`-Numerical Radius

This module develops the general seminorm numerical radius `Matrix.seminormNumericalRadius` for an
arbitrary complex seminorm `N : Seminorm ℂ (Matrix n n ℂ)`, instantiates it on the matrix
Schatten `p`-norms (`Matrix.schattenSeminorm`, `1 ≤ p`), and establishes the algebraic, symmetry,
conjugate-transpose, unitary-similarity, angle/imaginary-part/Yamazaki parameterizations,
Hermitian/skew-Hermitian bounds, and norm-equivalence properties of `Matrix.pNumericalRadius` in
both the quasinorm regime `p > 0` and the norm regime `1 ≤ p`.

## Main declarations

- **Cartesian and rotated matrix parts**: `Matrix.coe_imaginaryPart_eq`,
  `Matrix.imaginaryPart_eq_realPart_neg_I_smul`,
  `Matrix.coe_imaginaryPart_eq_coe_realPart_neg_I_smul`,
  `Matrix.coe_realPart_smul`, `Matrix.coe_realPart_exp_mul_I_smul`,
  `Matrix.coe_realPart_exp_neg_mul_I_smul`, `Matrix.seminorm_le_sum_single_mul_l2_opNorm`.
- **General seminorm numerical radius**: `Matrix.seminormNumericalRadius` (`_def`,
  `_eq_sSup_realPart`, `_nonneg`, `_apply_realPart_le`, `_apply_coe_realPart_le`, `_le_iff`,
  `_zero`, `_neg`, `_smul`, `_add_le`, `_conjTranspose`,
  `IsHermitian.seminormNumericalRadius_eq`, `half_apply_le_seminormNumericalRadius`,
  `_le_half_add_conjTranspose`, `_le_of_conjTranspose`, `_eq_zero_iff_of_conjTranspose`,
  `_eq_sSup_exp_angle`, `_eq_sSup_imaginaryPart`, `_eq_sSup_imaginaryPart_exp`,
  `_eq_sSup_real_linComb`, `seminormNumericalRadiusSeminorm`,
  `_unitary_mul_unitary_conjTranspose`, `_conjTranspose_mul_mul_unitary`, `_conj_unitary`).
- **Schatten `p`-seminorm (`1 ≤ p`) bridge**: `Matrix.schattenSeminorm` (`_apply`,
  `_conjTranspose`, `_unitary_conj`), `Matrix.seminormNumericalRadius_schattenSeminorm`,
  `Matrix.pNumericalRadiusSeminorm`.
- **`Matrix.pNumericalRadius` properties (`p > 0` and `1 ≤ p`)**: `Matrix.pNumericalRadius_neg`,
  `Matrix.pNumericalRadius_smul`, `Matrix.pNumericalRadius_add_le`,
  `Matrix.pNumericalRadius_conjTranspose`, `Matrix.pNumericalRadius_unitary_mul_mul_conjTranspose`,
  `Matrix.pNumericalRadius_conjTranspose_mul_mul_unitary`,
  `Matrix.pNumericalRadius_unitary_mul_mul_conjTranspose_of_mem`,
  `Matrix.pNumericalRadius_conjTranspose_mul_mul_unitary_of_mem`,
  `Matrix.IsHermitian.pNumericalRadius_eq_schattenNorm`,
  `Matrix.pNumericalRadius_eq_sSup_exp_angle`, `Matrix.pNumericalRadius_eq_sSup_realPart_exp`,
  `Matrix.pNumericalRadius_eq_sSup_imaginaryPart`,
  `Matrix.pNumericalRadius_eq_sSup_imaginaryPart_exp`,
  `Matrix.pNumericalRadius_eq_sSup_real_linComb`, `Matrix.pNumericalRadius_eq_sSup_cos_sin`,
  `Matrix.schattenNorm_add_conjTranspose_le_two_mul_pNumericalRadius`,
  `Matrix.schattenNorm_sub_conjTranspose_le_two_mul_pNumericalRadius`,
  `Matrix.schattenNorm_imaginaryPart_le_pNumericalRadius`,
  `Matrix.half_mul_schattenNorm_le_pNumericalRadius`, `Matrix.pNumericalRadius_le_schattenNorm`,
  `Matrix.schattenNorm_le_two_mul_pNumericalRadius`, `Matrix.pNumericalRadius_eq_zero_iff`.
- **`Fin 2` sharpness and non-vacuity witnesses**:
  `Matrix.seminormNumericalRadius_schattenSeminorm_single_zero_one_fin_two`,
  `Matrix.pNumericalRadius_gt_schattenNorm_of_lt_one_fin_two`,
  `Matrix.pNumericalRadius_add_gt_of_lt_one_fin_two`,
  `Matrix.schattenNorm_two_diagonal_one_I_fin_two`,
  `Matrix.pNumericalRadius_two_diagonal_one_I_fin_two`,
  `Matrix.exists_seminorm_apply_lt_seminormNumericalRadius_fin_two`.

## References

* Jana Hamza, Hassan Issa, *Generalized Numerical Radius Inequalities for Schatten p-Norms*,
  arXiv:2204.02469 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Set
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexStarModule

namespace Matrix

/-! ### Cartesian Parts, Rotations, and Finite-Matrix Seminorm Boundedness -/

section CartesianHelpers

/-- The Hermitian imaginary part `(ℑ A : Matrix n n ℂ)` equals `(-I / 2) • (A - Aᴴ)`. -/
theorem coe_imaginaryPart_eq {n : Type*} (A : Matrix n n ℂ) :
    (ℑ A : Matrix n n ℂ) = (-Complex.I / 2 : ℂ) • (A - Aᴴ) := by
  rw [imaginaryPart_apply_coe, star_eq_conjTranspose]
  ext i j
  simp [Complex.real_smul]
  ring

/-- The imaginary part equals the real part after multiplying by `-I`: `ℑ A = ℜ (-I • A)`. -/
theorem imaginaryPart_eq_realPart_neg_I_smul {n : Type*} (A : Matrix n n ℂ) :
    ℑ A = ℜ (-Complex.I • A) := by
  rw [neg_smul, map_neg, realPart_I_smul, neg_neg]

/-- Coercion form of `Matrix.imaginaryPart_eq_realPart_neg_I_smul`. -/
theorem coe_imaginaryPart_eq_coe_realPart_neg_I_smul {n : Type*} (A : Matrix n n ℂ) :
    (ℑ A : Matrix n n ℂ) = (ℜ (-Complex.I • A) : Matrix n n ℂ) := by
  rw [imaginaryPart_eq_realPart_neg_I_smul]

/-- Scalar-rotated real part in Cartesian coordinates:
`(ℜ (z • A) : Matrix n n ℂ) = (z.re : ℂ) • (ℜ A : Matrix n n ℂ) - (z.im : ℂ) • (ℑ A : ...)`. -/
theorem coe_realPart_smul {n : Type*} (z : ℂ) (A : Matrix n n ℂ) :
    (ℜ (z • A) : Matrix n n ℂ) =
      (z.re : ℂ) • (ℜ A : Matrix n n ℂ) - (z.im : ℂ) • (ℑ A : Matrix n n ℂ) := by
  rw [realPart_smul, AddSubgroup.coe_sub, selfAdjoint.val_smul, selfAdjoint.val_smul,
    Complex.coe_smul, Complex.coe_smul]

/-- Angle-rotated real part: `ℜ (exp(θ I) • A) = cos θ • ℜ A - sin θ • ℑ A`. -/
theorem coe_realPart_exp_mul_I_smul {n : Type*} (θ : ℝ) (A : Matrix n n ℂ) :
    (ℜ (Complex.exp ((θ : ℂ) * Complex.I) • A) : Matrix n n ℂ) =
      (Real.cos θ : ℂ) • (ℜ A : Matrix n n ℂ) - (Real.sin θ : ℂ) • (ℑ A : Matrix n n ℂ) := by
  rw [coe_realPart_smul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- Opposite-angle-rotated real part: `ℜ (exp(-θ I) • A) = cos θ • ℜ A + sin θ • ℑ A`. -/
theorem coe_realPart_exp_neg_mul_I_smul {n : Type*} (θ : ℝ) (A : Matrix n n ℂ) :
    (ℜ (Complex.exp (-(θ : ℂ) * Complex.I) • A) : Matrix n n ℂ) =
      (Real.cos θ : ℂ) • (ℜ A : Matrix n n ℂ) + (Real.sin θ : ℂ) • (ℑ A : Matrix n n ℂ) := by
  have h : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by simp
  rw [h, coe_realPart_exp_mul_I_smul, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_smul,
    sub_neg_eq_add]

private lemma half_smul_add_conjTranspose_conj {n : Type*} [Fintype n] (c : ℂ)
    (U A : Matrix n n ℂ) :
    (1 / 2 : ℂ) • (c • (U * A * Uᴴ) + (c • (U * A * Uᴴ))ᴴ) =
      U * ((1 / 2 : ℂ) • (c • A + (c • A)ᴴ)) * Uᴴ := by
  simp only [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul]

private lemma realPart_sphere_set_eq_exp_angle {n : Type*} (A : Matrix n n ℂ) :
    { (ℜ (c • A) : Matrix n n ℂ) | (c : ℂ) (_ : ‖c‖ = 1) } =
      { (ℜ (Complex.exp ((θ : ℂ) * Complex.I) • A) : Matrix n n ℂ) | θ : ℝ } := by
  ext M
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨θ, rfl⟩ := (Complex.norm_eq_one_iff c).mp hc
    exact ⟨θ, rfl⟩
  · rintro ⟨θ, rfl⟩
    exact ⟨Complex.exp ((θ : ℂ) * Complex.I), Complex.norm_exp_ofReal_mul_I θ, rfl⟩

private lemma realPart_sphere_set_eq_imaginaryPart {n : Type*} (A : Matrix n n ℂ) :
    { (ℜ (c • A) : Matrix n n ℂ) | (c : ℂ) (_ : ‖c‖ = 1) } =
      { (ℑ (c • A) : Matrix n n ℂ) | (c : ℂ) (_ : ‖c‖ = 1) } := by
  ext M
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨Complex.I * c, by simp [hc], ?_⟩
    rw [mul_smul, imaginaryPart_I_smul]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨-Complex.I * c, by simp [hc], ?_⟩
    rw [coe_imaginaryPart_eq_coe_realPart_neg_I_smul, mul_smul]

private lemma realPart_sphere_set_eq_imaginaryPart_exp {n : Type*} (A : Matrix n n ℂ) :
    { (ℜ (c • A) : Matrix n n ℂ) | (c : ℂ) (_ : ‖c‖ = 1) } =
      { (ℑ (Complex.exp ((θ : ℂ) * Complex.I) • A) : Matrix n n ℂ) | θ : ℝ } := by
  rw [realPart_sphere_set_eq_imaginaryPart A]
  ext M
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨θ, rfl⟩ := (Complex.norm_eq_one_iff c).mp hc
    exact ⟨θ, rfl⟩
  · rintro ⟨θ, rfl⟩
    exact ⟨Complex.exp ((θ : ℂ) * Complex.I), Complex.norm_exp_ofReal_mul_I θ, rfl⟩

private lemma realPart_sphere_set_eq_real_linComb {n : Type*} (A : Matrix n n ℂ) :
    { (ℜ (c • A) : Matrix n n ℂ) | (c : ℂ) (_ : ‖c‖ = 1) } =
      { (α : ℂ) • (ℜ A : Matrix n n ℂ) + (β : ℂ) • (ℑ A : Matrix n n ℂ) |
        (α : ℝ) (β : ℝ) (_ : α ^ 2 + β ^ 2 = 1) } := by
  ext M
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c.re, -c.im, ?_, ?_⟩
    · rw [neg_sq, sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hc, one_pow]
    · rw [coe_realPart_smul, Complex.ofReal_neg, neg_smul, sub_eq_add_neg]
  · rintro ⟨α, β, hαβ, rfl⟩
    let c : ℂ := ⟨α, -β⟩
    have hc : ‖c‖ = 1 := by
      have hsq : ‖c‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        dsimp [c]
        nlinarith [neg_sq β]
      nlinarith [norm_nonneg c]
    refine ⟨c, hc, ?_⟩
    rw [coe_realPart_smul]
    dsimp [c]
    simp only [neg_smul, sub_neg_eq_add]

private lemma realPart_sphere_set_eq_cos_sin {n : Type*} (A : Matrix n n ℂ) :
    { (ℜ (c • A) : Matrix n n ℂ) | (c : ℂ) (_ : ‖c‖ = 1) } =
      { (Real.cos θ : ℂ) • (ℜ A : Matrix n n ℂ) + (Real.sin θ : ℂ) • (ℑ A : Matrix n n ℂ) |
        θ : ℝ } := by
  ext M
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨θ, rfl⟩ := (Complex.norm_eq_one_iff c).mp hc
    refine ⟨-θ, ?_⟩
    have h : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp (-((-θ : ℝ) : ℂ) * Complex.I) := by
      simp
    rw [h, coe_realPart_exp_neg_mul_I_smul]
  · rintro ⟨θ, rfl⟩
    refine ⟨Complex.exp (-(θ : ℂ) * Complex.I), ?_, ?_⟩
    · simpa using Complex.norm_exp_ofReal_mul_I (-θ)
    · rw [coe_realPart_exp_neg_mul_I_smul]

private lemma sSup_realPart_sphere_eq_exp_angle {n : Type*} (f : Matrix n n ℂ → ℝ)
    (A : Matrix n n ℂ) :
    sSup { f (ℜ (c • A) : Matrix n n ℂ) | (c : ℂ) (_ : ‖c‖ = 1) } =
      sSup { f (ℜ (Complex.exp ((θ : ℂ) * Complex.I) • A) : Matrix n n ℂ) | θ : ℝ } := by
  have hS : { f (ℜ (c • A) : Matrix n n ℂ) | (c : ℂ) (_ : ‖c‖ = 1) } =
      f '' { (ℜ (c • A) : Matrix n n ℂ) | (c : ℂ) (_ : ‖c‖ = 1) } := by
    ext r; simp
  have hT : { f (ℜ (Complex.exp ((θ : ℂ) * Complex.I) • A) : Matrix n n ℂ) | θ : ℝ } =
      f '' { (ℜ (Complex.exp ((θ : ℂ) * Complex.I) • A) : Matrix n n ℂ) | θ : ℝ } := by
    ext r; simp
  rw [hS, hT, realPart_sphere_set_eq_exp_angle]

private lemma sSup_realPart_sphere_eq_imaginaryPart {n : Type*} (f : Matrix n n ℂ → ℝ)
    (A : Matrix n n ℂ) :
    sSup { f (ℜ (c • A) : Matrix n n ℂ) | (c : ℂ) (_ : ‖c‖ = 1) } =
      sSup { f (ℑ (c • A) : Matrix n n ℂ) | (c : ℂ) (_ : ‖c‖ = 1) } := by
  have hS : { f (ℜ (c • A) : Matrix n n ℂ) | (c : ℂ) (_ : ‖c‖ = 1) } =
      f '' { (ℜ (c • A) : Matrix n n ℂ) | (c : ℂ) (_ : ‖c‖ = 1) } := by
    ext r; simp
  have hT : { f (ℑ (c • A) : Matrix n n ℂ) | (c : ℂ) (_ : ‖c‖ = 1) } =
      f '' { (ℑ (c • A) : Matrix n n ℂ) | (c : ℂ) (_ : ‖c‖ = 1) } := by
    ext r; simp
  rw [hS, hT, realPart_sphere_set_eq_imaginaryPart]

private lemma sSup_realPart_sphere_eq_imaginaryPart_exp {n : Type*} (f : Matrix n n ℂ → ℝ)
    (A : Matrix n n ℂ) :
    sSup { f (ℜ (c • A) : Matrix n n ℂ) | (c : ℂ) (_ : ‖c‖ = 1) } =
      sSup { f (ℑ (Complex.exp ((θ : ℂ) * Complex.I) • A) : Matrix n n ℂ) | θ : ℝ } := by
  have hS : { f (ℜ (c • A) : Matrix n n ℂ) | (c : ℂ) (_ : ‖c‖ = 1) } =
      f '' { (ℜ (c • A) : Matrix n n ℂ) | (c : ℂ) (_ : ‖c‖ = 1) } := by
    ext r; simp
  have hT : { f (ℑ (Complex.exp ((θ : ℂ) * Complex.I) • A) : Matrix n n ℂ) | θ : ℝ } =
      f '' { (ℑ (Complex.exp ((θ : ℂ) * Complex.I) • A) : Matrix n n ℂ) | θ : ℝ } := by
    ext r; simp
  rw [hS, hT, realPart_sphere_set_eq_imaginaryPart_exp]

private lemma sSup_realPart_sphere_eq_real_linComb {n : Type*} (f : Matrix n n ℂ → ℝ)
    (A : Matrix n n ℂ) :
    sSup { f (ℜ (c • A) : Matrix n n ℂ) | (c : ℂ) (_ : ‖c‖ = 1) } =
      sSup { f ((α : ℂ) • (ℜ A : Matrix n n ℂ) + (β : ℂ) • (ℑ A : Matrix n n ℂ)) |
        (α : ℝ) (β : ℝ) (_ : α ^ 2 + β ^ 2 = 1) } := by
  have hS : { f (ℜ (c • A) : Matrix n n ℂ) | (c : ℂ) (_ : ‖c‖ = 1) } =
      f '' { (ℜ (c • A) : Matrix n n ℂ) | (c : ℂ) (_ : ‖c‖ = 1) } := by
    ext r; simp
  have hT : { f ((α : ℂ) • (ℜ A : Matrix n n ℂ) + (β : ℂ) • (ℑ A : Matrix n n ℂ)) |
      (α : ℝ) (β : ℝ) (_ : α ^ 2 + β ^ 2 = 1) } =
      f '' { (α : ℂ) • (ℜ A : Matrix n n ℂ) + (β : ℂ) • (ℑ A : Matrix n n ℂ) |
        (α : ℝ) (β : ℝ) (_ : α ^ 2 + β ^ 2 = 1) } := by
    ext r; simp
  rw [hS, hT, realPart_sphere_set_eq_real_linComb]

private lemma sSup_realPart_sphere_eq_cos_sin {n : Type*} (f : Matrix n n ℂ → ℝ)
    (A : Matrix n n ℂ) :
    sSup { f (ℜ (c • A) : Matrix n n ℂ) | (c : ℂ) (_ : ‖c‖ = 1) } =
      sSup { f ((Real.cos θ : ℂ) • (ℜ A : Matrix n n ℂ) +
        (Real.sin θ : ℂ) • (ℑ A : Matrix n n ℂ)) | θ : ℝ } := by
  have hS : { f (ℜ (c • A) : Matrix n n ℂ) | (c : ℂ) (_ : ‖c‖ = 1) } =
      f '' { (ℜ (c • A) : Matrix n n ℂ) | (c : ℂ) (_ : ‖c‖ = 1) } := by
    ext r; simp
  have hT : { f ((Real.cos θ : ℂ) • (ℜ A : Matrix n n ℂ) +
      (Real.sin θ : ℂ) • (ℑ A : Matrix n n ℂ)) | θ : ℝ } =
      f '' { (Real.cos θ : ℂ) • (ℜ A : Matrix n n ℂ) +
        (Real.sin θ : ℂ) • (ℑ A : Matrix n n ℂ) | θ : ℝ } := by
    ext r; simp
  rw [hS, hT, realPart_sphere_set_eq_cos_sin]

private lemma seminorm_sum_le {ι α E : Type*} [SeminormedRing α] [AddCommGroup E] [Module α E]
    (N : Seminorm α E) (s : Finset ι) (f : ι → E) :
    N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (map_add_le_add N _ _).trans (add_le_add le_rfl ih)

/-- Every complex seminorm `N` on finite matrices `Matrix n n ℂ` is bounded with respect to the
Euclidean operator norm: `N A ≤ (∑ i, ∑ j, N (Matrix.single i j 1)) * ‖A‖`. -/
theorem seminorm_le_sum_single_mul_l2_opNorm {n : Type*} [Fintype n] [DecidableEq n]
    (N : Seminorm ℂ (Matrix n n ℂ)) (A : Matrix n n ℂ) :
    N A ≤ (∑ i : n, ∑ j : n, N (Matrix.single i j (1 : ℂ))) * ‖A‖ := by
  have hdecomp : A = ∑ i : n, ∑ j : n, A i j • Matrix.single i j (1 : ℂ) := by
    conv_lhs => rw [matrix_eq_sum_single A]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ext a b
    simp [Matrix.single_apply, smul_eq_mul]
  calc N A
      = N (∑ i : n, ∑ j : n, A i j • Matrix.single i j (1 : ℂ)) := by rw [← hdecomp]
    _ ≤ ∑ i : n, N (∑ j : n, A i j • Matrix.single i j (1 : ℂ)) := seminorm_sum_le N _ _
    _ ≤ ∑ i : n, ∑ j : n, N (A i j • Matrix.single i j (1 : ℂ)) :=
        Finset.sum_le_sum fun i _ ↦ seminorm_sum_le N _ _
    _ = ∑ i : n, ∑ j : n, ‖A i j‖ * N (Matrix.single i j (1 : ℂ)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        exact map_smul_eq_mul N (A i j) _
    _ ≤ ∑ i : n, ∑ j : n, ‖A‖ * N (Matrix.single i j (1 : ℂ)) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (norm_apply_le_l2_opNorm A i j) (apply_nonneg N _)
    _ = (∑ i : n, ∑ j : n, N (Matrix.single i j (1 : ℂ))) * ‖A‖ := by
        simp_rw [← Finset.mul_sum]
        rw [mul_comm]

end CartesianHelpers

/-! ### General Seminorm Numerical Radius -/

section SeminormNumericalRadius

variable {n : Type*}

/-- The **seminorm numerical radius** `ω_N(A) = sup_{|c| = 1} N (ℜ (c • A))` associated with a
complex seminorm `N : Seminorm ℂ (Matrix n n ℂ)`. -/
def seminormNumericalRadius (N : Seminorm ℂ (Matrix n n ℂ)) (A : Matrix n n ℂ) : ℝ :=
  sSup { N ((1 / 2 : ℂ) • (c • A + (c • A)ᴴ)) | (c : ℂ) (_ : ‖c‖ = 1) }

/-- Definitional expansion of `Matrix.seminormNumericalRadius`. -/
theorem seminormNumericalRadius_def (N : Seminorm ℂ (Matrix n n ℂ)) (A : Matrix n n ℂ) :
    seminormNumericalRadius N A =
      sSup { N ((1 / 2 : ℂ) • (c • A + (c • A)ᴴ)) | (c : ℂ) (_ : ‖c‖ = 1) } := rfl

/-- Formulation of `Matrix.seminormNumericalRadius` via `ℜ (c • A)`. -/
theorem seminormNumericalRadius_eq_sSup_realPart (N : Seminorm ℂ (Matrix n n ℂ))
    (A : Matrix n n ℂ) :
    seminormNumericalRadius N A =
      sSup { N (ℜ (c • A) : Matrix n n ℂ) | (c : ℂ) (_ : ‖c‖ = 1) } := by
  simp only [seminormNumericalRadius_def, coe_realPart_eq_half_add_conjTranspose]

/-- Uniform pointwise bound on `N (ℜ (c • A))` for unit scalars `‖c‖ = 1`. -/
theorem seminorm_realPart_smul_le (N : Seminorm ℂ (Matrix n n ℂ)) (A : Matrix n n ℂ) {c : ℂ}
    (hc : ‖c‖ = 1) :
    N ((1 / 2 : ℂ) • (c • A + (c • A)ᴴ)) ≤ (1 / 2 : ℝ) * (N A + N Aᴴ) := by
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  have hconj : (c • A)ᴴ = star c • Aᴴ := conjTranspose_smul c A
  calc N ((1 / 2 : ℂ) • (c • A + (c • A)ᴴ))
      = ‖(1 / 2 : ℂ)‖ * N (c • A + star c • Aᴴ) := by rw [map_smul_eq_mul, hconj]
    _ ≤ (1 / 2 : ℝ) * (N (c • A) + N (star c • Aᴴ)) := by
        rw [hhalf]
        exact mul_le_mul_of_nonneg_left (map_add_le_add N _ _) (by positivity)
    _ = (1 / 2 : ℝ) * (N A + N Aᴴ) := by
        rw [map_smul_eq_mul, map_smul_eq_mul, norm_star, hc, one_mul, one_mul]

/-- The defining set of `Matrix.seminormNumericalRadius` is bounded above. -/
theorem bddAbove_seminorm_realPart_set (N : Seminorm ℂ (Matrix n n ℂ)) (A : Matrix n n ℂ) :
    BddAbove { N ((1 / 2 : ℂ) • (c • A + (c • A)ᴴ)) | (c : ℂ) (_ : ‖c‖ = 1) } := by
  refine ⟨(1 / 2 : ℝ) * (N A + N Aᴴ), ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  exact seminorm_realPart_smul_le N A hc

/-- The seminorm numerical radius is nonnegative. -/
theorem seminormNumericalRadius_nonneg (N : Seminorm ℂ (Matrix n n ℂ)) (A : Matrix n n ℂ) :
    0 ≤ seminormNumericalRadius N A :=
  Real.sSup_nonneg (by rintro _ ⟨c, -, rfl⟩; exact apply_nonneg N _)

/-- Every rotated Hermitian part `ℜ (c • A)` (`‖c‖ = 1`) satisfies
`N (ℜ (c • A)) ≤ seminormNumericalRadius N A`. -/
theorem seminormNumericalRadius_apply_realPart_le (N : Seminorm ℂ (Matrix n n ℂ))
    (A : Matrix n n ℂ) {c : ℂ} (hc : ‖c‖ = 1) :
    N ((1 / 2 : ℂ) • (c • A + (c • A)ᴴ)) ≤ seminormNumericalRadius N A :=
  le_csSup (bddAbove_seminorm_realPart_set N A) ⟨c, hc, rfl⟩

/-- Coercion form of `Matrix.seminormNumericalRadius_apply_realPart_le` using `ℜ (c • A)`. -/
theorem seminormNumericalRadius_apply_coe_realPart_le (N : Seminorm ℂ (Matrix n n ℂ))
    (A : Matrix n n ℂ) {c : ℂ} (hc : ‖c‖ = 1) :
    N (ℜ (c • A) : Matrix n n ℂ) ≤ seminormNumericalRadius N A := by
  rw [coe_realPart_eq_half_add_conjTranspose]
  exact seminormNumericalRadius_apply_realPart_le N A hc

/-- Upper-bound characterization of `Matrix.seminormNumericalRadius`. -/
theorem seminormNumericalRadius_le_iff {N : Seminorm ℂ (Matrix n n ℂ)} {A : Matrix n n ℂ}
    {r : ℝ} :
    seminormNumericalRadius N A ≤ r ↔
      ∀ c : ℂ, ‖c‖ = 1 → N ((1 / 2 : ℂ) • (c • A + (c • A)ᴴ)) ≤ r :=
  ⟨fun h c hc ↦ (seminormNumericalRadius_apply_realPart_le N A hc).trans h,
   fun h ↦ csSup_le ⟨_, 1, norm_one, rfl⟩ (by rintro _ ⟨c, hc, rfl⟩; exact h c hc)⟩

/-- The seminorm numerical radius of the zero matrix is `0`. -/
@[simp]
theorem seminormNumericalRadius_zero (N : Seminorm ℂ (Matrix n n ℂ)) :
    seminormNumericalRadius N 0 = 0 :=
  le_antisymm (seminormNumericalRadius_le_iff.mpr fun c _ ↦ by simp)
    (seminormNumericalRadius_nonneg N 0)

/-- The seminorm numerical radius is invariant under negation. -/
@[simp]
theorem seminormNumericalRadius_neg (N : Seminorm ℂ (Matrix n n ℂ)) (A : Matrix n n ℂ) :
    seminormNumericalRadius N (-A) = seminormNumericalRadius N A := by
  rw [seminormNumericalRadius_def, seminormNumericalRadius_def]
  congr 1
  ext r
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨-c, by simpa using hc, by simp [smul_neg, neg_smul]⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨-c, by simpa using hc, by simp [smul_neg, neg_smul]⟩

/-- Absolute homogeneity of `Matrix.seminormNumericalRadius`. -/
theorem seminormNumericalRadius_smul (N : Seminorm ℂ (Matrix n n ℂ)) (α : ℂ)
    (A : Matrix n n ℂ) :
    seminormNumericalRadius N (α • A) = ‖α‖ * seminormNumericalRadius N A := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  have hαpos : 0 < ‖α‖ := norm_pos_iff.mpr hα
  let u : ℂ := α / (‖α‖ : ℂ)
  have hu : ‖u‖ = 1 := by simp [u, Complex.norm_real, div_self hαpos.ne']
  have hαu : α = (‖α‖ : ℂ) * u := by
    simp [u, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hαpos.ne')]
  have hrot (c : ℂ) :
      (1 / 2 : ℂ) • (c • (α • A) + (c • (α • A))ᴴ) =
        (‖α‖ : ℂ) • ((1 / 2 : ℂ) • ((c * u) • A + ((c * u) • A)ᴴ)) := by
    have hmul : c • (α • A) = (‖α‖ : ℂ) • ((c * u) • A) := by
      conv_lhs => rw [hαu]
      rw [smul_smul, smul_smul]
      congr 1
      ring
    rw [hmul, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, ← smul_add, smul_comm]
  refine le_antisymm ?_ ?_
  · refine seminormNumericalRadius_le_iff.mpr fun c hc ↦ ?_
    rw [hrot c, map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg hαpos.le]
    exact mul_le_mul_of_nonneg_left
      (seminormNumericalRadius_apply_realPart_le N A (by simp [hc, hu])) hαpos.le
  · refine (le_div_iff₀' hαpos).mp (seminormNumericalRadius_le_iff.mpr fun d hd ↦ ?_)
    have hdu : ‖d * u⁻¹‖ = 1 := by simp [hd, hu]
    have hdu_mul : d * u⁻¹ * u = d := by
      have hu0 : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; exact zero_lt_one)
      rw [mul_assoc, inv_mul_cancel₀ hu0, mul_one]
    have hle := seminormNumericalRadius_apply_realPart_le N (α • A) hdu
    rw [hrot (d * u⁻¹), hdu_mul, map_smul_eq_mul, Complex.norm_real,
      Real.norm_of_nonneg hαpos.le] at hle
    exact (le_div_iff₀' hαpos).mpr hle

/-- Triangle inequality for `Matrix.seminormNumericalRadius`. -/
theorem seminormNumericalRadius_add_le (N : Seminorm ℂ (Matrix n n ℂ)) (A B : Matrix n n ℂ) :
    seminormNumericalRadius N (A + B) ≤
      seminormNumericalRadius N A + seminormNumericalRadius N B := by
  refine seminormNumericalRadius_le_iff.mpr fun c hc ↦ ?_
  have hsplit : (1 / 2 : ℂ) • (c • (A + B) + (c • (A + B))ᴴ) =
      (1 / 2 : ℂ) • (c • A + (c • A)ᴴ) + (1 / 2 : ℂ) • (c • B + (c • B)ᴴ) := by
    simp only [smul_add, conjTranspose_add]
    abel
  rw [hsplit]
  exact (map_add_le_add N _ _).trans
    (add_le_add (seminormNumericalRadius_apply_realPart_le N A hc)
      (seminormNumericalRadius_apply_realPart_le N B hc))

/-- Conjugate-transpose invariance holds for `Matrix.seminormNumericalRadius` without assuming
`*`-invariance of `N`, since `ℜ (c • Aᴴ) = ℜ (star c • A)`. -/
@[simp]
theorem seminormNumericalRadius_conjTranspose (N : Seminorm ℂ (Matrix n n ℂ)) (A : Matrix n n ℂ) :
    seminormNumericalRadius N Aᴴ = seminormNumericalRadius N A := by
  have hswap (c : ℂ) :
      (1 / 2 : ℂ) • (c • Aᴴ + (c • Aᴴ)ᴴ) = (1 / 2 : ℂ) • (star c • A + (star c • A)ᴴ) := by
    simp [add_comm]
  rw [seminormNumericalRadius_def, seminormNumericalRadius_def]
  congr 1
  ext r
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨star c, by simpa using hc, by rw [hswap]⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨star c, by simpa using hc, by rw [hswap, star_star]⟩

/-- For a Hermitian matrix `A`, `seminormNumericalRadius N A = N A`. -/
theorem IsHermitian.seminormNumericalRadius_eq (N : Seminorm ℂ (Matrix n n ℂ))
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    seminormNumericalRadius N A = N A := by
  refine le_antisymm (seminormNumericalRadius_le_iff.mpr fun c hc ↦ ?_) ?_
  · have hre : (1 / 2 : ℂ) • (c • A + (c • A)ᴴ) = (c.re : ℂ) • A := by
      rw [conjTranspose_smul, hA.eq, ← add_smul, smul_smul, Complex.star_def,
        Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
      congr 1
      ring
    rw [hre, map_smul_eq_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |c.re| * N A ≤ ‖c‖ * N A :=
          mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm c) (apply_nonneg N A)
      _ = N A := by rw [hc, one_mul]
  · have h1 := seminormNumericalRadius_apply_realPart_le N A norm_one
    have hid : (1 / 2 : ℂ) • ((1 : ℂ) • A + ((1 : ℂ) • A)ᴴ) = A := by
      rw [one_smul, hA.eq, ← two_smul ℂ A, smul_smul]
      norm_num
    rwa [hid] at h1

/-- General lower bound for every seminorm: `(1 / 2) * N A ≤ seminormNumericalRadius N A`. -/
theorem half_apply_le_seminormNumericalRadius (N : Seminorm ℂ (Matrix n n ℂ)) (A : Matrix n n ℂ) :
    (1 / 2 : ℝ) * N A ≤ seminormNumericalRadius N A := by
  have hdecomp : A = (ℜ A : Matrix n n ℂ) + Complex.I • (ℑ A : Matrix n n ℂ) :=
    (realPart_add_I_smul_imaginaryPart A).symm
  have h1 : N (ℜ A : Matrix n n ℂ) ≤ seminormNumericalRadius N A := by
    simpa only [one_smul] using seminormNumericalRadius_apply_coe_realPart_le N A norm_one
  have h2 : N (ℑ A : Matrix n n ℂ) ≤ seminormNumericalRadius N A := by
    rw [coe_imaginaryPart_eq_coe_realPart_neg_I_smul]
    exact seminormNumericalRadius_apply_coe_realPart_le N A (by simp)
  have hle : N A ≤ 2 * seminormNumericalRadius N A := by
    calc N A = N ((ℜ A : Matrix n n ℂ) + Complex.I • (ℑ A : Matrix n n ℂ)) := by rw [← hdecomp]
      _ ≤ N (ℜ A : Matrix n n ℂ) + N (Complex.I • (ℑ A : Matrix n n ℂ)) := map_add_le_add N _ _
      _ = N (ℜ A : Matrix n n ℂ) + N (ℑ A : Matrix n n ℂ) := by
          rw [map_smul_eq_mul, Complex.norm_I, one_mul]
      _ ≤ seminormNumericalRadius N A + seminormNumericalRadius N A := add_le_add h1 h2
      _ = 2 * seminormNumericalRadius N A := (two_mul _).symm
  linarith

/-- Sharp upper bound for an arbitrary (possibly non-`*`-invariant) seminorm:
`seminormNumericalRadius N A ≤ (1 / 2) * (N A + N Aᴴ)`. -/
theorem seminormNumericalRadius_le_half_add_conjTranspose (N : Seminorm ℂ (Matrix n n ℂ))
    (A : Matrix n n ℂ) :
    seminormNumericalRadius N A ≤ (1 / 2 : ℝ) * (N A + N Aᴴ) :=
  seminormNumericalRadius_le_iff.mpr fun _ hc ↦ seminorm_realPart_smul_le N A hc

/-- Upper bound for `*`-invariant seminorms (`∀ X, N Xᴴ = N X`):
`seminormNumericalRadius N A ≤ N A`. -/
theorem seminormNumericalRadius_le_of_conjTranspose (N : Seminorm ℂ (Matrix n n ℂ))
    (hconj : ∀ X : Matrix n n ℂ, N Xᴴ = N X) (A : Matrix n n ℂ) :
    seminormNumericalRadius N A ≤ N A :=
  (seminormNumericalRadius_le_half_add_conjTranspose N A).trans_eq (by rw [hconj A]; ring)

/-- Kernel characterization for `*`-invariant seminorms: `ω_N(A) = 0 ↔ N A = 0`. -/
theorem seminormNumericalRadius_eq_zero_iff_of_conjTranspose (N : Seminorm ℂ (Matrix n n ℂ))
    (hconj : ∀ X : Matrix n n ℂ, N Xᴴ = N X) (A : Matrix n n ℂ) :
    seminormNumericalRadius N A = 0 ↔ N A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hle := half_apply_le_seminormNumericalRadius N A
    rw [h] at hle
    exact le_antisymm (by linarith) (apply_nonneg N A)
  · exact le_antisymm
      ((seminormNumericalRadius_le_of_conjTranspose N hconj A).trans_eq h)
      (seminormNumericalRadius_nonneg N A)

/-- Real-angle parameterization of `Matrix.seminormNumericalRadius`. -/
theorem seminormNumericalRadius_eq_sSup_exp_angle (N : Seminorm ℂ (Matrix n n ℂ))
    (A : Matrix n n ℂ) :
    seminormNumericalRadius N A =
      sSup { N (ℜ (Complex.exp ((θ : ℂ) * Complex.I) • A) : Matrix n n ℂ) | θ : ℝ } := by
  rw [seminormNumericalRadius_eq_sSup_realPart]
  exact sSup_realPart_sphere_eq_exp_angle (fun M ↦ N M) A

/-- Imaginary-part formulation of `Matrix.seminormNumericalRadius`. -/
theorem seminormNumericalRadius_eq_sSup_imaginaryPart (N : Seminorm ℂ (Matrix n n ℂ))
    (A : Matrix n n ℂ) :
    seminormNumericalRadius N A =
      sSup { N (ℑ (c • A) : Matrix n n ℂ) | (c : ℂ) (_ : ‖c‖ = 1) } := by
  rw [seminormNumericalRadius_eq_sSup_realPart]
  exact sSup_realPart_sphere_eq_imaginaryPart (fun M ↦ N M) A

/-- Yamazaki's `(α, β)` formula for `Matrix.seminormNumericalRadius`. -/
theorem seminormNumericalRadius_eq_sSup_real_linComb (N : Seminorm ℂ (Matrix n n ℂ))
    (A : Matrix n n ℂ) :
    seminormNumericalRadius N A =
      sSup { N ((α : ℂ) • (ℜ A : Matrix n n ℂ) + (β : ℂ) • (ℑ A : Matrix n n ℂ)) |
        (α : ℝ) (β : ℝ) (_ : α ^ 2 + β ^ 2 = 1) } := by
  rw [seminormNumericalRadius_eq_sSup_realPart]
  exact sSup_realPart_sphere_eq_real_linComb (fun M ↦ N M) A

/-- Bundles `Matrix.seminormNumericalRadius N` as a `Seminorm ℂ (Matrix n n ℂ)`. -/
def seminormNumericalRadiusSeminorm (N : Seminorm ℂ (Matrix n n ℂ)) :
    Seminorm ℂ (Matrix n n ℂ) :=
  Seminorm.of (seminormNumericalRadius N) (seminormNumericalRadius_add_le N)
    (seminormNumericalRadius_smul N)

@[simp]
theorem seminormNumericalRadiusSeminorm_apply (N : Seminorm ℂ (Matrix n n ℂ))
    (A : Matrix n n ℂ) :
    seminormNumericalRadiusSeminorm N A = seminormNumericalRadius N A := rfl

section UnitarySeminorm

variable [Fintype n] [DecidableEq n]

/-- Unitary similarity invariance `ω_N(U * A * Uᴴ) = ω_N(A)` for any weakly unitarily invariant
seminorm `N`. -/
theorem seminormNumericalRadius_unitary_mul_unitary_conjTranspose
    (N : Seminorm ℂ (Matrix n n ℂ))
    (hU_inv : ∀ (U : unitaryGroup n ℂ) (X : Matrix n n ℂ),
      N ((U : Matrix n n ℂ) * X * (U : Matrix n n ℂ)ᴴ) = N X)
    (U : unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    seminormNumericalRadius N ((U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)ᴴ) =
      seminormNumericalRadius N A := by
  rw [seminormNumericalRadius_def, seminormNumericalRadius_def]
  congr 1
  ext r
  constructor <;> rintro ⟨c, hc, rfl⟩ <;>
    exact ⟨c, hc, by rw [half_smul_add_conjTranspose_conj, hU_inv U]⟩

/-- Unitary similarity invariance `ω_N(Uᴴ * A * U) = ω_N(A)` for any weakly unitarily invariant
seminorm `N`. -/
theorem seminormNumericalRadius_conjTranspose_mul_mul_unitary
    (N : Seminorm ℂ (Matrix n n ℂ))
    (hU_inv : ∀ (U : unitaryGroup n ℂ) (X : Matrix n n ℂ),
      N ((U : Matrix n n ℂ) * X * (U : Matrix n n ℂ)ᴴ) = N X)
    (U : unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    seminormNumericalRadius N ((U : Matrix n n ℂ)ᴴ * A * (U : Matrix n n ℂ)) =
      seminormNumericalRadius N A := by
  have hUinv_eq : (U : Matrix n n ℂ)ᴴ = ((U⁻¹ : unitaryGroup n ℂ) : Matrix n n ℂ) := rfl
  have hUinv_conj : ((U⁻¹ : unitaryGroup n ℂ) : Matrix n n ℂ)ᴴ = (U : Matrix n n ℂ) := by
    rw [← hUinv_eq, conjTranspose_conjTranspose]
  rw [hUinv_eq, ← hUinv_conj]
  exact seminormNumericalRadius_unitary_mul_unitary_conjTranspose N hU_inv U⁻¹ A

/-- Unitary similarity invariance `ω_N(U * A * Uᴴ) = ω_N(A)` for `U ∈ unitaryGroup n ℂ`. -/
theorem seminormNumericalRadius_conj_unitary (N : Seminorm ℂ (Matrix n n ℂ))
    (hU_inv : ∀ (U : unitaryGroup n ℂ) (X : Matrix n n ℂ),
      N ((U : Matrix n n ℂ) * X * (U : Matrix n n ℂ)ᴴ) = N X)
    {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    seminormNumericalRadius N (U * A * Uᴴ) = seminormNumericalRadius N A :=
  seminormNumericalRadius_unitary_mul_unitary_conjTranspose N hU_inv ⟨U, hU⟩ A

end UnitarySeminorm

end SeminormNumericalRadius

section SchattenSeminormBridge

/-- Bundles `Matrix.schattenNorm p` (`1 ≤ p`) as a `Seminorm ℂ (Matrix n n ℂ)`. -/
def schattenSeminorm (n : Type*) [Fintype n] [DecidableEq n] (p : ℝ) (hp : 1 ≤ p) :
    Seminorm ℂ (Matrix n n ℂ) :=
  Seminorm.of (schattenNorm p) (schattenNorm_add_le hp)
    (schattenNorm_smul (zero_lt_one.trans_le hp))

variable {n : Type*} [Fintype n] [DecidableEq n]

@[simp]
theorem schattenSeminorm_apply {p : ℝ} (hp : 1 ≤ p) (A : Matrix n n ℂ) :
    schattenSeminorm n p hp A = schattenNorm p A := rfl

/-- `Matrix.schattenSeminorm` is `*`-invariant. -/
theorem schattenSeminorm_conjTranspose {p : ℝ} (hp : 1 ≤ p) (A : Matrix n n ℂ) :
    schattenSeminorm n p hp Aᴴ = schattenSeminorm n p hp A :=
  schattenNorm_conjTranspose (zero_lt_one.trans_le hp) A

/-- `Matrix.schattenSeminorm` is unitarily conjugation-invariant. -/
theorem schattenSeminorm_unitary_conj {p : ℝ} (hp : 1 ≤ p) (U : unitaryGroup n ℂ)
    (A : Matrix n n ℂ) :
    schattenSeminorm n p hp ((U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)ᴴ) =
      schattenSeminorm n p hp A := by
  have hUinv : ((U : Matrix n n ℂ)ᴴ) = ((U⁻¹ : unitaryGroup n ℂ) : Matrix n n ℂ) := rfl
  simp only [schattenSeminorm_apply, hUinv, Matrix.mul_assoc]
  rw [schattenNorm_unitary_mul p U, schattenNorm_mul_unitary p A U⁻¹]

/-- For `1 ≤ p`, `seminormNumericalRadius` of `schattenSeminorm n p hp` equals
`pNumericalRadius p`. -/
@[simp]
theorem seminormNumericalRadius_schattenSeminorm {p : ℝ} (hp : 1 ≤ p) (A : Matrix n n ℂ) :
    seminormNumericalRadius (schattenSeminorm n p hp) A = pNumericalRadius p A := rfl

end SchattenSeminormBridge

section PNumericalRadiusSeminormDef

/-- Bundles `Matrix.pNumericalRadius p` (`1 ≤ p`) as a `Seminorm ℂ (Matrix n n ℂ)`. -/
def pNumericalRadiusSeminorm (n : Type*) [Fintype n] [DecidableEq n] (p : ℝ) (hp : 1 ≤ p) :
    Seminorm ℂ (Matrix n n ℂ) :=
  seminormNumericalRadiusSeminorm (schattenSeminorm n p hp)

@[simp]
theorem pNumericalRadiusSeminorm_apply {n : Type*} [Fintype n] [DecidableEq n] {p : ℝ}
    (hp : 1 ≤ p) (A : Matrix n n ℂ) :
    pNumericalRadiusSeminorm n p hp A = pNumericalRadius p A := rfl

end PNumericalRadiusSeminormDef

/-! ### Algebraic, Symmetry, and Angle Formulations of `Matrix.pNumericalRadius` -/

section PNumericalRadiusProps

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Negation invariance of `Matrix.pNumericalRadius`. -/
@[simp]
theorem pNumericalRadius_neg (p : ℝ) (A : Matrix n n ℂ) :
    pNumericalRadius p (-A) = pNumericalRadius p A := by
  rw [pNumericalRadius_def, pNumericalRadius_def]
  congr 1
  ext r
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨-c, by simpa using hc, by simp [smul_neg, neg_smul]⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨-c, by simpa using hc, by simp [smul_neg, neg_smul]⟩

/-- Absolute homogeneity of `Matrix.pNumericalRadius` for `p > 0`. -/
theorem pNumericalRadius_smul {p : ℝ} (hp : 0 < p) (α : ℂ) (A : Matrix n n ℂ) :
    pNumericalRadius p (α • A) = ‖α‖ * pNumericalRadius p A := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp [hp]
  have hαpos : 0 < ‖α‖ := norm_pos_iff.mpr hα
  let u : ℂ := α / (‖α‖ : ℂ)
  have hu : ‖u‖ = 1 := by simp [u, Complex.norm_real, div_self hαpos.ne']
  have hαu : α = (‖α‖ : ℂ) * u := by
    simp [u, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hαpos.ne')]
  have hrot (c : ℂ) :
      (1 / 2 : ℂ) • (c • (α • A) + (c • (α • A))ᴴ) =
        (‖α‖ : ℂ) • ((1 / 2 : ℂ) • ((c * u) • A + ((c * u) • A)ᴴ)) := by
    have hmul : c • (α • A) = (‖α‖ : ℂ) • ((c * u) • A) := by
      conv_lhs => rw [hαu]
      rw [smul_smul, smul_smul]
      congr 1
      ring
    rw [hmul, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, ← smul_add, smul_comm]
  refine le_antisymm ?_ ?_
  · refine (pNumericalRadius_le_iff hp).mpr fun c hc ↦ ?_
    rw [hrot c, schattenNorm_smul hp, Complex.norm_real, Real.norm_of_nonneg hαpos.le]
    exact mul_le_mul_of_nonneg_left
      (schattenNorm_realPart_le_pNumericalRadius hp A (by simp [hc, hu])) hαpos.le
  · refine (le_div_iff₀' hαpos).mp ((pNumericalRadius_le_iff hp).mpr fun d hd ↦ ?_)
    have hdu : ‖d * u⁻¹‖ = 1 := by simp [hd, hu]
    have hdu_mul : d * u⁻¹ * u = d := by
      have hu0 : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; exact zero_lt_one)
      rw [mul_assoc, inv_mul_cancel₀ hu0, mul_one]
    have hle := schattenNorm_realPart_le_pNumericalRadius hp (α • A) hdu
    rw [hrot (d * u⁻¹), hdu_mul, schattenNorm_smul hp, Complex.norm_real,
      Real.norm_of_nonneg hαpos.le] at hle
    exact (le_div_iff₀' hαpos).mpr hle

/-- Triangle inequality for `Matrix.pNumericalRadius` in the norm regime `1 ≤ p`. -/
theorem pNumericalRadius_add_le {p : ℝ} (hp : 1 ≤ p) (A B : Matrix n n ℂ) :
    pNumericalRadius p (A + B) ≤ pNumericalRadius p A + pNumericalRadius p B :=
  seminormNumericalRadius_add_le (schattenSeminorm n p hp) A B

/-- Conjugate-transpose invariance of `Matrix.pNumericalRadius`. -/
@[simp]
theorem pNumericalRadius_conjTranspose (p : ℝ) (A : Matrix n n ℂ) :
    pNumericalRadius p Aᴴ = pNumericalRadius p A := by
  have hswap (c : ℂ) :
      (1 / 2 : ℂ) • (c • Aᴴ + (c • Aᴴ)ᴴ) = (1 / 2 : ℂ) • (star c • A + (star c • A)ᴴ) := by
    simp [add_comm]
  rw [pNumericalRadius_def, pNumericalRadius_def]
  congr 1
  ext r
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨star c, by simpa using hc, by rw [hswap]⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨star c, by simpa using hc, by rw [hswap, star_star]⟩

/-- Unitary similarity invariance `ω_p(U * A * Uᴴ) = ω_p(A)`. -/
theorem pNumericalRadius_unitary_mul_mul_conjTranspose (p : ℝ) (U : unitaryGroup n ℂ)
    (A : Matrix n n ℂ) :
    pNumericalRadius p ((U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)ᴴ) = pNumericalRadius p A := by
  have hUinv : (U : Matrix n n ℂ)ᴴ = ((U⁻¹ : unitaryGroup n ℂ) : Matrix n n ℂ) := rfl
  have hconj (c : ℂ) :
      schattenNorm p ((1 / 2 : ℂ) • (c • ((U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)ᴴ) +
        (c • ((U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)ᴴ))ᴴ)) =
      schattenNorm p ((1 / 2 : ℂ) • (c • A + (c • A)ᴴ)) := by
    rw [half_smul_add_conjTranspose_conj, hUinv, Matrix.mul_assoc,
      schattenNorm_unitary_mul p U, schattenNorm_mul_unitary p _ U⁻¹]
  rw [pNumericalRadius_def, pNumericalRadius_def]
  congr 1
  ext r
  constructor <;> rintro ⟨c, hc, rfl⟩ <;> exact ⟨c, hc, by rw [hconj]⟩

/-- Unitary similarity invariance `ω_p(Uᴴ * A * U) = ω_p(A)`. -/
theorem pNumericalRadius_conjTranspose_mul_mul_unitary (p : ℝ) (U : unitaryGroup n ℂ)
    (A : Matrix n n ℂ) :
    pNumericalRadius p ((U : Matrix n n ℂ)ᴴ * A * (U : Matrix n n ℂ)) = pNumericalRadius p A := by
  have hUinv : (U : Matrix n n ℂ)ᴴ = ((U⁻¹ : unitaryGroup n ℂ) : Matrix n n ℂ) := rfl
  have hUinv_conj : ((U⁻¹ : unitaryGroup n ℂ) : Matrix n n ℂ)ᴴ = (U : Matrix n n ℂ) := by
    rw [← hUinv, conjTranspose_conjTranspose]
  rw [hUinv, ← hUinv_conj]
  exact pNumericalRadius_unitary_mul_mul_conjTranspose p U⁻¹ A

/-- Unitary similarity invariance `ω_p(U * A * Uᴴ) = ω_p(A)` for `U ∈ unitaryGroup n ℂ`. -/
theorem pNumericalRadius_unitary_mul_mul_conjTranspose_of_mem (p : ℝ) {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    pNumericalRadius p (U * A * Uᴴ) = pNumericalRadius p A :=
  pNumericalRadius_unitary_mul_mul_conjTranspose p ⟨U, hU⟩ A

/-- Unitary similarity invariance `ω_p(Uᴴ * A * U) = ω_p(A)` for `U ∈ unitaryGroup n ℂ`. -/
theorem pNumericalRadius_conjTranspose_mul_mul_unitary_of_mem (p : ℝ) {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    pNumericalRadius p (Uᴴ * A * U) = pNumericalRadius p A :=
  pNumericalRadius_conjTranspose_mul_mul_unitary p ⟨U, hU⟩ A

/-- For a Hermitian matrix `A` and `p > 0`, `pNumericalRadius p A = schattenNorm p A`. -/
theorem IsHermitian.pNumericalRadius_eq_schattenNorm {p : ℝ} (hp : 0 < p) {A : Matrix n n ℂ}
    (hA : A.IsHermitian) :
    pNumericalRadius p A = schattenNorm p A := by
  refine le_antisymm ((pNumericalRadius_le_iff hp).mpr fun c hc ↦ ?_) ?_
  · have hre : (1 / 2 : ℂ) • (c • A + (c • A)ᴴ) = (c.re : ℂ) • A := by
      rw [conjTranspose_smul, hA.eq, ← add_smul, smul_smul, Complex.star_def,
        Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
      congr 1
      ring
    rw [hre, schattenNorm_smul hp, Complex.norm_real, Real.norm_eq_abs]
    calc |c.re| * schattenNorm p A ≤ ‖c‖ * schattenNorm p A :=
          mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm c) (schattenNorm_nonneg p A)
      _ = schattenNorm p A := by rw [hc, one_mul]
  · have h1 := schattenNorm_realPart_le_pNumericalRadius hp A norm_one
    have hid : (1 / 2 : ℂ) • ((1 : ℂ) • A + ((1 : ℂ) • A)ᴴ) = A := by
      rw [one_smul, hA.eq, ← two_smul ℂ A, smul_smul]
      norm_num
    rwa [hid] at h1

/-- Real-angle parameterization of `Matrix.pNumericalRadius`. -/
theorem pNumericalRadius_eq_sSup_exp_angle (p : ℝ) (A : Matrix n n ℂ) :
    pNumericalRadius p A =
      sSup { schattenNorm p ((1 / 2 : ℂ) • (Complex.exp ((θ : ℂ) * Complex.I) • A +
        (Complex.exp ((θ : ℂ) * Complex.I) • A)ᴴ)) | θ : ℝ } := by
  rw [pNumericalRadius_eq_sSup_realPart]
  simpa only [coe_realPart_eq_half_add_conjTranspose] using
    sSup_realPart_sphere_eq_exp_angle (schattenNorm p) A

/-- Real-angle parameterization of `Matrix.pNumericalRadius` via `ℜ`. -/
theorem pNumericalRadius_eq_sSup_realPart_exp (p : ℝ) (A : Matrix n n ℂ) :
    pNumericalRadius p A =
      sSup { schattenNorm p (ℜ (Complex.exp ((θ : ℂ) * Complex.I) • A) : Matrix n n ℂ) |
        θ : ℝ } := by
  rw [pNumericalRadius_eq_sSup_realPart]
  exact sSup_realPart_sphere_eq_exp_angle (schattenNorm p) A

/-- Imaginary-part formulation of `Matrix.pNumericalRadius`. -/
theorem pNumericalRadius_eq_sSup_imaginaryPart (p : ℝ) (A : Matrix n n ℂ) :
    pNumericalRadius p A =
      sSup { schattenNorm p (ℑ (c • A) : Matrix n n ℂ) | (c : ℂ) (_ : ‖c‖ = 1) } := by
  rw [pNumericalRadius_eq_sSup_realPart]
  exact sSup_realPart_sphere_eq_imaginaryPart (schattenNorm p) A

/-- Real-angle imaginary-part formulation of `Matrix.pNumericalRadius`. -/
theorem pNumericalRadius_eq_sSup_imaginaryPart_exp (p : ℝ) (A : Matrix n n ℂ) :
    pNumericalRadius p A =
      sSup { schattenNorm p (ℑ (Complex.exp ((θ : ℂ) * Complex.I) • A) : Matrix n n ℂ) |
        θ : ℝ } := by
  rw [pNumericalRadius_eq_sSup_realPart]
  exact sSup_realPart_sphere_eq_imaginaryPart_exp (schattenNorm p) A

/-- **Yamazaki's `(α, β)` formula** for `Matrix.pNumericalRadius`:
`ω_p(A) = sup_{α² + β² = 1} ‖α ℜ A + β ℑ A‖_p`. -/
theorem pNumericalRadius_eq_sSup_real_linComb (p : ℝ) (A : Matrix n n ℂ) :
    pNumericalRadius p A =
      sSup { schattenNorm p ((α : ℂ) • (ℜ A : Matrix n n ℂ) +
          (β : ℂ) • (ℑ A : Matrix n n ℂ)) |
        (α : ℝ) (β : ℝ) (_ : α ^ 2 + β ^ 2 = 1) } := by
  rw [pNumericalRadius_eq_sSup_realPart]
  exact sSup_realPart_sphere_eq_real_linComb (schattenNorm p) A

/-- Trigonometric Cartesian slice formulation of `Matrix.pNumericalRadius`:
`ω_p(A) = sup_{θ ∈ ℝ} ‖cos θ ℜ A + sin θ ℑ A‖_p`. -/
theorem pNumericalRadius_eq_sSup_cos_sin (p : ℝ) (A : Matrix n n ℂ) :
    pNumericalRadius p A =
      sSup { schattenNorm p ((Real.cos θ : ℂ) • (ℜ A : Matrix n n ℂ) +
        (Real.sin θ : ℂ) • (ℑ A : Matrix n n ℂ)) | θ : ℝ } := by
  rw [pNumericalRadius_eq_sSup_realPart]
  exact sSup_realPart_sphere_eq_cos_sin (schattenNorm p) A

/-- Hermitian-part bound for `p > 0`: `‖A + Aᴴ‖_p ≤ 2 * ω_p(A)`. -/
theorem schattenNorm_add_conjTranspose_le_two_mul_pNumericalRadius {p : ℝ} (hp : 0 < p)
    (A : Matrix n n ℂ) :
    schattenNorm p (A + Aᴴ) ≤ 2 * pNumericalRadius p A := by
  have h1 := schattenNorm_realPart_le_pNumericalRadius hp A norm_one
  rw [one_smul, schattenNorm_smul hp] at h1
  have h12 : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [h12] at h1
  linarith

/-- Skew-Hermitian-part bound for `p > 0`: `‖A - Aᴴ‖_p ≤ 2 * ω_p(A)`. -/
theorem schattenNorm_sub_conjTranspose_le_two_mul_pNumericalRadius {p : ℝ} (hp : 0 < p)
    (A : Matrix n n ℂ) :
    schattenNorm p (A - Aᴴ) ≤ 2 * pNumericalRadius p A := by
  have hnegI : ‖-Complex.I‖ = 1 := by simp
  have h1 := schattenNorm_realPart_le_pNumericalRadius hp A hnegI
  have hident : (1 / 2 : ℂ) • ((-Complex.I) • A + ((-Complex.I) • A)ᴴ) =
      (-Complex.I / 2 : ℂ) • (A - Aᴴ) := by
    ext i j
    simp
    ring
  rw [hident, schattenNorm_smul hp] at h1
  have hnorm : ‖(-Complex.I / 2 : ℂ)‖ = (1 / 2 : ℝ) := by
    rw [norm_div, norm_neg, Complex.norm_I, Complex.norm_ofNat]
  rw [hnorm] at h1
  linarith

/-- Imaginary-part bound for `p > 0`: `‖ℑ A‖_p ≤ ω_p(A)`. -/
theorem schattenNorm_imaginaryPart_le_pNumericalRadius {p : ℝ} (hp : 0 < p)
    (A : Matrix n n ℂ) :
    schattenNorm p (ℑ A : Matrix n n ℂ) ≤ pNumericalRadius p A := by
  rw [coe_imaginaryPart_eq, schattenNorm_smul hp]
  have hnorm : ‖(-Complex.I / 2 : ℂ)‖ = (1 / 2 : ℝ) := by
    rw [norm_div, norm_neg, Complex.norm_I, Complex.norm_ofNat]
  rw [hnorm]
  linarith [schattenNorm_sub_conjTranspose_le_two_mul_pNumericalRadius hp A]

/-- Halmos-type lower bound in the norm regime `1 ≤ p`: `(1 / 2) * ‖A‖_p ≤ ω_p(A)`. -/
theorem half_mul_schattenNorm_le_pNumericalRadius {p : ℝ} (hp : 1 ≤ p) (A : Matrix n n ℂ) :
    (1 / 2 : ℝ) * schattenNorm p A ≤ pNumericalRadius p A :=
  half_apply_le_seminormNumericalRadius (schattenSeminorm n p hp) A

/-- Upper norm bound in the norm regime `1 ≤ p`: `ω_p(A) ≤ ‖A‖_p`. -/
theorem pNumericalRadius_le_schattenNorm {p : ℝ} (hp : 1 ≤ p) (A : Matrix n n ℂ) :
    pNumericalRadius p A ≤ schattenNorm p A :=
  seminormNumericalRadius_le_of_conjTranspose (schattenSeminorm n p hp)
    (schattenSeminorm_conjTranspose hp) A

/-- Upper Schatten bound by twice the `p`-numerical radius (`1 ≤ p`): `‖A‖_p ≤ 2 * ω_p(A)`. -/
theorem schattenNorm_le_two_mul_pNumericalRadius {p : ℝ} (hp : 1 ≤ p) (A : Matrix n n ℂ) :
    schattenNorm p A ≤ 2 * pNumericalRadius p A := by
  linarith [half_mul_schattenNorm_le_pNumericalRadius hp A]

/-- Definiteness of `Matrix.pNumericalRadius` for all `p > 0`: `ω_p(A) = 0 ↔ A = 0`. -/
@[simp]
theorem pNumericalRadius_eq_zero_iff {p : ℝ} (hp : 0 < p) {A : Matrix n n ℂ} :
    pNumericalRadius p A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ pNumericalRadius_zero hp⟩
  have h1 : schattenNorm p (A + Aᴴ) = 0 := le_antisymm
    ((schattenNorm_add_conjTranspose_le_two_mul_pNumericalRadius hp A).trans (by rw [h]; norm_num))
    (schattenNorm_nonneg p _)
  have h2 : schattenNorm p (A - Aᴴ) = 0 := le_antisymm
    ((schattenNorm_sub_conjTranspose_le_two_mul_pNumericalRadius hp A).trans (by rw [h]; norm_num))
    (schattenNorm_nonneg p _)
  have hadd : A + Aᴴ = 0 := (schattenNorm_eq_zero_iff hp).mp h1
  have hsub : A - Aᴴ = 0 := (schattenNorm_eq_zero_iff hp).mp h2
  have h2A : (2 : ℂ) • A = 0 := by
    calc (2 : ℂ) • A = (A + Aᴴ) + (A - Aᴴ) := by rw [two_smul]; abel
      _ = 0 := by rw [hadd, hsub, add_zero]
  exact smul_eq_zero_iff_right (by norm_num : (2 : ℂ) ≠ 0) |>.mp h2A

end PNumericalRadiusProps

/-! ### `Fin 2` Witnesses and Hypothesis-Sharpness Counterexamples -/

section Witnesses

/-- On `Fin 2`, `seminormNumericalRadius (schattenSeminorm (Fin 2) p hp)` on `Matrix.single 0 1 1`
equals `2 ^ (1 / p) / 2`, attaining equality `ω_1 = ‖·‖_1` at `p = 1`. -/
theorem seminormNumericalRadius_schattenSeminorm_single_zero_one_fin_two {p : ℝ} (hp : 1 ≤ p) :
    seminormNumericalRadius (schattenSeminorm (Fin 2) p hp)
        (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)) = (2 : ℝ) ^ (1 / p) / 2 ∧
      seminormNumericalRadius (schattenSeminorm (Fin 2) 1 le_rfl)
          (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)) =
        schattenSeminorm (Fin 2) 1 le_rfl (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine ⟨pNumericalRadius_single_zero_one_fin_two hp0, ?_⟩
  rw [seminormNumericalRadius_schattenSeminorm, schattenSeminorm_apply,
    pNumericalRadius_single_zero_one_fin_two zero_lt_one,
    schattenNorm_single_zero_one_fin_two zero_lt_one]
  norm_num

/-- Sharpness of `1 ≤ p` in `Matrix.pNumericalRadius_le_schattenNorm`: for every `0 < p < 1`,
`‖E_{0,1}‖_p < ω_p(E_{0,1})` on `Fin 2`. -/
theorem pNumericalRadius_gt_schattenNorm_of_lt_one_fin_two {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    schattenNorm p (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)) <
      pNumericalRadius p (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)) := by
  rw [schattenNorm_single_zero_one_fin_two hp0, pNumericalRadius_single_zero_one_fin_two hp0]
  have hgt : (1 : ℝ) < 1 / p := (one_lt_div hp0).mpr hp1
  have hpow : (2 : ℝ) ^ (1 : ℝ) < (2 : ℝ) ^ (1 / p) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hgt
  rw [Real.rpow_one] at hpow
  linarith

private lemma schattenNorm_diagonal_basis_fin_two {p : ℝ} (hp : 0 < p) (i : Fin 2) :
    schattenNorm p (Matrix.single i i (1 : ℂ)) = 1 := by
  let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single i i 1
  have hP_diag : P = diagonal (Pi.single i (1 : ℂ)) := (diagonal_single i (1 : ℂ)).symm
  have hP_psd : P.PosSemidef := by
    rw [hP_diag]
    refine posSemidef_diagonal_iff.mpr fun j ↦ ?_
    by_cases h : j = i <;> simp [h]
  have hP_rpow : P ^ p = P := by
    rw [CFC.rpow_eq_cfc_real hP_psd.nonneg]
    have hdiag' : P = diagonal (RCLike.ofReal ∘ fun j : Fin 2 ↦ if j = i then (1 : ℝ) else 0) := by
      ext a b
      fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [P]
    have hcomm : cfc (fun x : ℝ ↦ x ^ p) P = cfc (fun x : ℝ ↦ x) P := by
      refine cfc_congr fun t ht ↦ ?_
      rw [hdiag', ← spectrum.algebraMap_mem_iff ℂ, spectrum_diagonal] at ht
      rcases ht with ⟨j, hj⟩
      by_cases hji : j = i
      · have ht1 : t = 1 := by exact_mod_cast (show (t : ℂ) = 1 by simpa [hji] using hj.symm)
        rw [ht1, Real.one_rpow]
      · have ht0 : t = 0 := by exact_mod_cast (show (t : ℂ) = 0 by simpa [hji] using hj.symm)
        rw [ht0, Real.zero_rpow hp.ne']
    rw [hcomm, cfc_id' ℝ P hP_psd.isHermitian.isSelfAdjoint]
  rw [schattenNorm_eq_re_trace_rpow, abs_of_posSemidef hP_psd, hP_rpow]
  have htr : RCLike.re P.trace = 1 := by
    fin_cases i <;> simp [P, Matrix.trace]
  rw [htr, Real.one_rpow]

/-- Sharpness of `1 ≤ p` in `Matrix.pNumericalRadius_add_le`: for every `0 < p < 1`, the rank-one
projections `E_{0,0}` and `E_{1,1}` on `Fin 2` violate subadditivity of `ω_p`. -/
theorem pNumericalRadius_add_gt_of_lt_one_fin_two {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    pNumericalRadius p (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) +
        pNumericalRadius p (Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ)) <
      pNumericalRadius p (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) +
        Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ)) := by
  have hHerm (i : Fin 2) : (Matrix.single i i (1 : ℂ)).IsHermitian := by
    ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp
  have hsum_id : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) +
      Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  rw [(hHerm 0).pNumericalRadius_eq_schattenNorm hp0,
    (hHerm 1).pNumericalRadius_eq_schattenNorm hp0,
    schattenNorm_diagonal_basis_fin_two hp0 0, schattenNorm_diagonal_basis_fin_two hp0 1,
    hsum_id, pNumericalRadius_one_fin_two hp0]
  have hgt : (1 : ℝ) < 1 / p := (one_lt_div hp0).mpr hp1
  have hpow : (2 : ℝ) ^ (1 : ℝ) < (2 : ℝ) ^ (1 / p) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hgt
  rw [Real.rpow_one] at hpow
  linarith

/-- On `Fin 2`, `A = diagonal ![1, I]` has Schatten `2`-norm `√2`. -/
theorem schattenNorm_two_diagonal_one_I_fin_two :
    schattenNorm 2 (diagonal ![(1 : ℂ), Complex.I]) = Real.sqrt 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(1 : ℂ), Complex.I]
  have hsq : schattenNorm 2 A ^ 2 = 2 := by
    rw [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]
    have hmul : Aᴴ * A = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hmul, Matrix.trace_one, Fintype.card_fin]
    norm_num
  have hsqrt := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (schattenNorm_nonneg 2 A)] at hsqrt

/-- On `Fin 2`, `A = diagonal ![1, I]` has `2`-numerical radius `1`, furnishing a strict interior
witness `(1 / 2) * ‖A‖_2 < ω_2(A) < ‖A‖_2`. -/
theorem pNumericalRadius_two_diagonal_one_I_fin_two :
    pNumericalRadius 2 (diagonal ![(1 : ℂ), Complex.I]) = 1 ∧
      (1 / 2 : ℝ) * schattenNorm 2 (diagonal ![(1 : ℂ), Complex.I]) <
        pNumericalRadius 2 (diagonal ![(1 : ℂ), Complex.I]) ∧
      pNumericalRadius 2 (diagonal ![(1 : ℂ), Complex.I]) <
        schattenNorm 2 (diagonal ![(1 : ℂ), Complex.I]) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(1 : ℂ), Complex.I]
  have hconst (c : ℂ) (hc : ‖c‖ = 1) :
      schattenNorm 2 ((1 / 2 : ℂ) • (c • A + (c • A)ᴴ)) = 1 := by
    let H := (1 / 2 : ℂ) • (c • A + (c • A)ᴴ)
    have hH : H = diagonal ![(c.re : ℂ), (-c.im : ℂ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [H, A, Complex.ext_iff] <;> ring
    have hsq : schattenNorm 2 H ^ 2 = 1 := by
      rw [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, hH]
      have hmul : (diagonal ![(c.re : ℂ), (-c.im : ℂ)])ᴴ * diagonal ![(c.re : ℂ), (-c.im : ℂ)] =
          diagonal ![((c.re ^ 2 : ℝ) : ℂ), ((c.im ^ 2 : ℝ) : ℂ)] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, sq]
      rw [hmul, Matrix.trace_diagonal, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, RCLike.re_to_complex,
        Complex.ofReal_re]
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hc, one_pow]
    have hsqrt := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (schattenNorm_nonneg 2 H), Real.sqrt_one] at hsqrt
  have hval : pNumericalRadius 2 A = 1 := by
    refine le_antisymm ((pNumericalRadius_le_iff (by norm_num)).mpr fun c hc ↦ (hconst c hc).le) ?_
    exact (hconst 1 norm_one).symm.trans_le
      (schattenNorm_realPart_le_pNumericalRadius (by norm_num) A norm_one)
  refine ⟨hval, ?_, ?_⟩
  · rw [hval, schattenNorm_two_diagonal_one_I_fin_two]
    have hsqrt2 : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  · rw [hval, schattenNorm_two_diagonal_one_I_fin_two]
    have h1 : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact h1

/-- Sharpness of `*`-invariance (`hconj`) in `Matrix.seminormNumericalRadius_le_of_conjTranspose`:
for the `(0, 1)`-entry seminorm on `Fin 2`, `N (Matrix.single 1 0 1) = 0 < 1 / 2 = ω_N(...)`. -/
theorem exists_seminorm_apply_lt_seminormNumericalRadius_fin_two :
    ∃ (N : Seminorm ℂ (Matrix (Fin 2) (Fin 2) ℂ)) (A : Matrix (Fin 2) (Fin 2) ℂ),
      N A = 0 ∧ seminormNumericalRadius N A = 1 / 2 ∧ N A < seminormNumericalRadius N A := by
  let N : Seminorm ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
    Seminorm.of (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ ‖X 0 1‖)
      (fun X Y ↦ norm_add_le (X 0 1) (Y 0 1))
      (fun a X ↦ norm_mul a (X 0 1))
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1
  have hNA : N A = 0 := by
    change ‖A 0 1‖ = 0
    simp [A]
  have hval (c : ℂ) (hc : ‖c‖ = 1) :
      N ((1 / 2 : ℂ) • (c • A + (c • A)ᴴ)) = 1 / 2 := by
    have hentry : ((1 / 2 : ℂ) • (c • A + (c • A)ᴴ)) 0 1 = (1 / 2 : ℂ) * star c := by
      simp [A]
    change ‖((1 / 2 : ℂ) • (c • A + (c • A)ᴴ)) 0 1‖ = 1 / 2
    rw [hentry, norm_mul, norm_star, hc, mul_one]
    norm_num
  have hω : seminormNumericalRadius N A = 1 / 2 :=
    le_antisymm (seminormNumericalRadius_le_iff.mpr fun c hc ↦ (hval c hc).le)
      ((hval 1 norm_one).symm.trans_le
        (seminormNumericalRadius_apply_realPart_le N A norm_one))
  exact ⟨N, A, hNA, hω, by linarith⟩

end Witnesses

end Matrix

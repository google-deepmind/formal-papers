module

public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne

/-!
# Compound Symmetric Matrices: Algebra, Positive Definiteness, and Frobenius Projection

This module develops the algebraic, spectral, positive-definiteness, and Frobenius projection
theory for compound symmetric (equicorrelated / exchangeable) square matrices over arbitrary index
types `ι : Type*`.

A compound symmetric matrix `compoundSymmetric a b : Matrix ι ι R` has constant diagonal entry `a`
and constant off-diagonal entry `b`:
`compoundSymmetric a b = (a - b) • 1 + b • Matrix.of (fun _ _ ↦ 1)`.

## Main declarations

* **Definition and algebraic API**: `Matrix.compoundSymmetric`, `Matrix.compoundSymmetric_def`,
  `Matrix.compoundSymmetric_apply`, `Matrix.compoundSymmetric_isSymm`,
  `Matrix.compoundSymmetric_isHermitian`, `Matrix.compoundSymmetric_trace`,
  `Matrix.sum_compoundSymmetric`, `Matrix.dotProduct_mulVec_compoundSymmetric`,
  `Matrix.mul_compoundSymmetric`.
* **Predicate and closure**: `Matrix.IsCompoundSymmetric`, `Matrix.isCompoundSymmetric_iff`,
  `Matrix.isCompoundSymmetric_compoundSymmetric`, `Matrix.IsCompoundSymmetric.isSymm`,
  `Matrix.IsCompoundSymmetric.inv`.
* **Determinant and inverse**: `Matrix.det_compoundSymmetric`,
  `Matrix.isUnit_compoundSymmetric_iff`, `Matrix.compoundSymmetric_mul_inv`,
  `Matrix.inv_compoundSymmetric`.
* **Positive definiteness and trace inequality**: `Matrix.posDef_compoundSymmetric_iff`,
  `Matrix.posDef_compoundSymmetric_iff_sub_pos`, `Matrix.posSemidef_compoundSymmetric_iff`,
  `Matrix.PosDef.sum_pos`, `Matrix.PosDef.sum_lt_card_mul_trace`,
  `Matrix.PosDef.trace_inequality`.
* **Optimal Frobenius projection**: `Matrix.optimalCompoundSymmetric`,
  `Matrix.optimalCompoundSymmetric_posDef`, `Matrix.trace_mul_optimalCompoundSymmetric`,
  `Matrix.frobenius_norm_sq_sub_eq_add_sub_optimalCompoundSymmetric`,
  `Matrix.frobenius_norm_sq_sub_optimalCompoundSymmetric_le`,
  `Matrix.frobenius_norm_sub_optimalCompoundSymmetric_eq_iff`.
* **Concrete `Fin 3` witnesses**: `Matrix.exists_compoundSymmetric_posDef_fin_three_witness`,
  `Matrix.exists_optimalCompoundSymmetric_strict_fin_three_witness`,
  `Matrix.exists_compoundSymmetric_boundary_not_posDef_fin_three`,
  `Matrix.exists_posSemidef_trace_inequality_sharpness_fin_three`.

## References

* Zachary M. Pisano, *Conjugate Bayesian analysis of compound-symmetric Gaussian models*,
  arXiv:2212.13612 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Definition and Basic Algebraic Properties -/

section Basic

variable {ι R : Type*} [DecidableEq ι] [Ring R]

/-- The compound symmetric matrix on `ι × ι` with diagonal entry `a` and off-diagonal entry `b`,
defined as `(a - b) • 1 + b • Matrix.of (fun _ _ ↦ 1)`. -/
def compoundSymmetric (a b : R) : Matrix ι ι R :=
  (a - b) • (1 : Matrix ι ι R) + b • Matrix.of fun _ _ ↦ (1 : R)

/-- Definitional expansion of `Matrix.compoundSymmetric`. -/
theorem compoundSymmetric_def (a b : R) :
    compoundSymmetric (ι := ι) a b =
      (a - b) • (1 : Matrix ι ι R) + b • Matrix.of fun _ _ ↦ (1 : R) := by rfl

@[simp, grind =]
theorem compoundSymmetric_apply (a b : R) (i j : ι) :
    compoundSymmetric a b i j = if i = j then a else b := by
  rw [compoundSymmetric_def]
  by_cases hij : i = j <;> simp [hij]

/-- Diagonal entry of `Matrix.compoundSymmetric a b`. -/
theorem compoundSymmetric_apply_self (a b : R) (i : ι) :
    compoundSymmetric a b i i = a := by simp

/-- Off-diagonal entry of `Matrix.compoundSymmetric a b`. -/
theorem compoundSymmetric_apply_ne (a b : R) {i j : ι} (hij : i ≠ j) :
    compoundSymmetric a b i j = b := by simp [hij]

/-- Rank-one decomposition `compoundSymmetric a b = (a - b) • 1 + vecMulVec (fun _ ↦ b) 1`. -/
theorem compoundSymmetric_eq_smul_one_add_vecMulVec (a b : R) :
    compoundSymmetric (ι := ι) a b =
      (a - b) • (1 : Matrix ι ι R) + vecMulVec (fun _ ↦ b) (fun _ ↦ 1) := by
  ext i j; by_cases hij : i = j <;> simp [hij, vecMulVec_apply]

/-- The zero matrix is `compoundSymmetric 0 0`. -/
@[simp]
theorem compoundSymmetric_zero : compoundSymmetric (ι := ι) (0 : R) 0 = 0 := by
  ext i j; simp

/-- The identity matrix is `compoundSymmetric 1 0`. -/
@[simp]
theorem compoundSymmetric_one : compoundSymmetric (ι := ι) (1 : R) 0 = 1 := by
  ext i j; simp [Matrix.one_apply]

/-- A scalar multiple of the identity matrix is `compoundSymmetric a 0`. -/
theorem compoundSymmetric_smul_one (a : R) :
    compoundSymmetric (ι := ι) a 0 = a • (1 : Matrix ι ι R) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Sum of two compound symmetric matrices. -/
theorem compoundSymmetric_add (a₁ b₁ a₂ b₂ : R) :
    compoundSymmetric (ι := ι) a₁ b₁ + compoundSymmetric a₂ b₂ =
      compoundSymmetric (a₁ + a₂) (b₁ + b₂) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Negation of a compound symmetric matrix. -/
theorem compoundSymmetric_neg (a b : R) :
    -compoundSymmetric (ι := ι) a b = compoundSymmetric (-a) (-b) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Difference of two compound symmetric matrices. -/
theorem compoundSymmetric_sub (a₁ b₁ a₂ b₂ : R) :
    compoundSymmetric (ι := ι) a₁ b₁ - compoundSymmetric a₂ b₂ =
      compoundSymmetric (a₁ - a₂) (b₁ - b₂) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Scalar multiplication of a compound symmetric matrix. -/
theorem compoundSymmetric_smul (c a b : R) :
    c • compoundSymmetric (ι := ι) a b = compoundSymmetric (c * a) (c * b) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Transposing leaves `compoundSymmetric a b` invariant. -/
@[simp]
theorem compoundSymmetric_transpose (a b : R) :
    (compoundSymmetric (ι := ι) a b)ᵀ = compoundSymmetric a b := by
  ext i j; simp only [transpose_apply, compoundSymmetric_apply, eq_comm]

/-- Every `compoundSymmetric a b` matrix is symmetric. -/
theorem compoundSymmetric_isSymm (a b : R) : (compoundSymmetric (ι := ι) a b).IsSymm :=
  compoundSymmetric_transpose a b

/-- Conjugate transpose of `compoundSymmetric a b` over a `[StarRing R]`. -/
@[simp]
theorem compoundSymmetric_conjTranspose [StarRing R] (a b : R) :
    (compoundSymmetric (ι := ι) a b)ᴴ = compoundSymmetric (star a) (star b) := by
  ext i j; simp only [conjTranspose_apply, compoundSymmetric_apply, eq_comm]; split_ifs <;> rfl

/-- A compound symmetric matrix with self-adjoint entries `a, b` is Hermitian. -/
theorem compoundSymmetric_isHermitian_of_isSelfAdjoint [StarRing R] {a b : R}
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) :
    (compoundSymmetric (ι := ι) a b).IsHermitian := by
  rw [IsHermitian, compoundSymmetric_conjTranspose, ha.star_eq, hb.star_eq]

/-- Every compound symmetric matrix over a trivial-star ring (such as `ℝ`) is Hermitian. -/
theorem compoundSymmetric_isHermitian [StarRing R] [TrivialStar R] (a b : R) :
    (compoundSymmetric (ι := ι) a b).IsHermitian :=
  compoundSymmetric_isHermitian_of_isSelfAdjoint (star_trivial a) (star_trivial b)

/-- Injectivity of the parameterization `(a, b) ↦ compoundSymmetric a b` when
`2 ≤ Fintype.card ι`. -/
theorem compoundSymmetric_eq_iff [Fintype ι] (hd : 2 ≤ Fintype.card ι) (a₁ b₁ a₂ b₂ : R) :
    compoundSymmetric (ι := ι) a₁ b₁ = compoundSymmetric a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩
  have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have ha : a₁ = a₂ := by simpa using congrArg (fun M : Matrix ι ι R ↦ M i i) h
  have hb : b₁ = b₂ := by simpa [hij] using congrArg (fun M : Matrix ι ι R ↦ M i j) h
  exact ⟨ha, hb⟩

end Basic

section FiniteAlgebra

variable {ι R : Type*} [Fintype ι] [DecidableEq ι]

/-- Trace of a compound symmetric matrix: `(compoundSymmetric a b).trace = (card ι : R) * a`. -/
theorem compoundSymmetric_trace [Ring R] (a b : R) :
    (compoundSymmetric (ι := ι) a b).trace = (Fintype.card ι : R) * a := by
  simp [trace]

/-- Each row sum of `compoundSymmetric a b` equals `a + ((card ι : R) - 1) * b`. -/
theorem sum_row_compoundSymmetric [Ring R] (a b : R) (i : ι) :
    ∑ j : ι, compoundSymmetric a b i j = a + ((Fintype.card ι : R) - 1) * b := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), compoundSymmetric_apply_self]
  have hcongr : ∑ j ∈ Finset.univ.erase i, compoundSymmetric a b i j =
      ∑ _j ∈ Finset.univ.erase i, b :=
    Finset.sum_congr rfl fun j hj ↦
      compoundSymmetric_apply_ne a b (Finset.ne_of_mem_erase hj).symm
  rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    nsmul_eq_mul, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one]

/-- Each column sum of `compoundSymmetric a b` equals `a + ((card ι : R) - 1) * b`. -/
theorem sum_col_compoundSymmetric [Ring R] (a b : R) (j : ι) :
    ∑ i : ι, compoundSymmetric a b i j = a + ((Fintype.card ι : R) - 1) * b := by
  have hcongr : ∑ i : ι, compoundSymmetric a b i j = ∑ i : ι, compoundSymmetric a b j i :=
    Finset.sum_congr rfl fun i _ ↦ by simp only [compoundSymmetric_apply, eq_comm]
  rw [hcongr, sum_row_compoundSymmetric]

/-- Total entry sum of `compoundSymmetric a b` equals
`(card ι : R) * (a + ((card ι : R) - 1) * b)`. -/
theorem sum_compoundSymmetric [Ring R] (a b : R) :
    ∑ i : ι, ∑ j : ι, compoundSymmetric a b i j =
      (Fintype.card ι : R) * (a + ((Fintype.card ι : R) - 1) * b) := by
  simp_rw [sum_row_compoundSymmetric, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Matrix-vector product `(compoundSymmetric a b *ᵥ x) i = (a - b) * x i + b * ∑ j, x j`. -/
theorem mulVec_compoundSymmetric [Ring R] (a b : R) (x : ι → R) (i : ι) :
    (compoundSymmetric a b *ᵥ x) i = (a - b) * x i + b * ∑ j : ι, x j := by
  rw [compoundSymmetric_def, add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  congr 1
  simp only [mulVec, dotProduct, Matrix.smul_apply, of_apply, smul_eq_mul, mul_one,
    Finset.mul_sum]

/-- Bilinear pairing `x ⬝ᵥ (compoundSymmetric a b *ᵥ y)` over a commutative ring. -/
theorem dotProduct_mulVec_compoundSymmetric [CommRing R] (a b : R) (x y : ι → R) :
    x ⬝ᵥ (compoundSymmetric a b *ᵥ y) =
      (a - b) * (x ⬝ᵥ y) + b * (∑ i : ι, x i) * (∑ j : ι, y j) := by
  simp only [dotProduct, mulVec_compoundSymmetric, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  · rw [Finset.mul_sum]
    calc ∑ i : ι, x i * ∑ j : ι, b * y j
        = ∑ i : ι, x i * (b * ∑ j : ι, y j) := by simp_rw [← Finset.mul_sum]
      _ = (∑ i : ι, x i) * (b * ∑ j : ι, y j) := (Finset.sum_mul _ _ _).symm
      _ = (b * ∑ i : ι, x i) * ∑ j : ι, y j := by ring

/-- Quadratic form `x ⬝ᵥ (compoundSymmetric a b *ᵥ x)` over a commutative ring. -/
theorem dotProduct_mulVec_compoundSymmetric_self [CommRing R] (a b : R) (x : ι → R) :
    x ⬝ᵥ (compoundSymmetric a b *ᵥ x) =
      (a - b) * (∑ i : ι, x i ^ 2) + b * (∑ i : ι, x i) ^ 2 := by
  rw [dotProduct_mulVec_compoundSymmetric]
  simp only [dotProduct, sq, mul_assoc]

/-- Product of two compound symmetric matrices is compound symmetric with closed-form entries. -/
theorem mul_compoundSymmetric [Ring R] (a₁ b₁ a₂ b₂ : R) :
    compoundSymmetric (ι := ι) a₁ b₁ * compoundSymmetric a₂ b₂ =
      compoundSymmetric (a₁ * a₂ + ((Fintype.card ι : R) - 1) * (b₁ * b₂))
        (a₁ * b₂ + b₁ * a₂ + ((Fintype.card ι : R) - 2) * (b₁ * b₂)) := by
  ext i j
  rw [Matrix.mul_apply, compoundSymmetric_apply]
  split_ifs with hij
  · subst hij
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      compoundSymmetric_apply_self, compoundSymmetric_apply_self]
    have hcongr : ∑ k ∈ Finset.univ.erase i,
          compoundSymmetric a₁ b₁ i k * compoundSymmetric a₂ b₂ k i =
        ∑ _k ∈ Finset.univ.erase i, (b₁ * b₂) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hki : k ≠ i := Finset.ne_of_mem_erase hk
        rw [compoundSymmetric_apply_ne a₁ b₁ hki.symm, compoundSymmetric_apply_ne a₂ b₂ hki]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      nsmul_eq_mul, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one]
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      compoundSymmetric_apply_self, compoundSymmetric_apply_ne a₂ b₂ hij]
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hj,
      compoundSymmetric_apply_ne a₁ b₁ hij, compoundSymmetric_apply_self]
    have hcongr : ∑ k ∈ (Finset.univ.erase i).erase j,
          compoundSymmetric a₁ b₁ i k * compoundSymmetric a₂ b₂ k j =
        ∑ _k ∈ (Finset.univ.erase i).erase j, (b₁ * b₂) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hkj : k ≠ j := Finset.ne_of_mem_erase hk
        have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
        rw [compoundSymmetric_apply_ne a₁ b₁ hki.symm, compoundSymmetric_apply_ne a₂ b₂ hkj]
    have hcard : ((Finset.univ.erase i).erase j).card = Fintype.card ι - 2 := by
      rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Nat.sub_sub]
    have htwo : 2 ≤ Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
    rw [hcongr, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub htwo, Nat.cast_ofNat,
      ← add_assoc]

end FiniteAlgebra

/-! ### 2. The `IsCompoundSymmetric` Predicate and Closure Properties -/

section Predicate

variable {ι R : Type*} [DecidableEq ι] [Ring R]

/-- A square matrix `A : Matrix ι ι R` is **compound symmetric** if it equals
`compoundSymmetric a b` for some scalars `a, b : R`. -/
def IsCompoundSymmetric (A : Matrix ι ι R) : Prop :=
  ∃ a b, A = compoundSymmetric a b

/-- Definitional expansion of `Matrix.IsCompoundSymmetric`. -/
theorem isCompoundSymmetric_def (A : Matrix ι ι R) :
    A.IsCompoundSymmetric ↔ ∃ a b, A = compoundSymmetric a b := by rfl

/-- Characterization of `Matrix.IsCompoundSymmetric`. -/
theorem isCompoundSymmetric_iff (A : Matrix ι ι R) :
    A.IsCompoundSymmetric ↔ ∃ a b, A = compoundSymmetric a b := by rfl

/-- Every `compoundSymmetric a b` is compound symmetric. -/
@[simp]
theorem isCompoundSymmetric_compoundSymmetric (a b : R) :
    (compoundSymmetric (ι := ι) a b).IsCompoundSymmetric :=
  ⟨a, b, rfl⟩

/-- The zero matrix is compound symmetric. -/
@[simp]
theorem isCompoundSymmetric_zero : (0 : Matrix ι ι R).IsCompoundSymmetric :=
  ⟨0, 0, compoundSymmetric_zero.symm⟩

/-- The identity matrix is compound symmetric. -/
@[simp]
theorem isCompoundSymmetric_one : (1 : Matrix ι ι R).IsCompoundSymmetric :=
  ⟨1, 0, compoundSymmetric_one.symm⟩

/-- Any scalar multiple of the identity matrix is compound symmetric. -/
@[simp]
theorem isCompoundSymmetric_smul_one (a : R) :
    (a • (1 : Matrix ι ι R)).IsCompoundSymmetric :=
  ⟨a, 0, (compoundSymmetric_smul_one a).symm⟩

/-- Sum of two compound symmetric matrices is compound symmetric. -/
theorem IsCompoundSymmetric.add {A B : Matrix ι ι R}
    (hA : A.IsCompoundSymmetric) (hB : B.IsCompoundSymmetric) :
    (A + B).IsCompoundSymmetric := by
  obtain ⟨a₁, b₁, rfl⟩ := (isCompoundSymmetric_iff A).mp hA
  obtain ⟨a₂, b₂, rfl⟩ := (isCompoundSymmetric_iff B).mp hB
  exact ⟨a₁ + a₂, b₁ + b₂, compoundSymmetric_add a₁ b₁ a₂ b₂⟩

/-- Negation of a compound symmetric matrix is compound symmetric. -/
theorem IsCompoundSymmetric.neg {A : Matrix ι ι R} (hA : A.IsCompoundSymmetric) :
    (-A).IsCompoundSymmetric := by
  obtain ⟨a, b, rfl⟩ := (isCompoundSymmetric_iff A).mp hA
  exact ⟨-a, -b, compoundSymmetric_neg a b⟩

/-- Difference of two compound symmetric matrices is compound symmetric. -/
theorem IsCompoundSymmetric.sub {A B : Matrix ι ι R}
    (hA : A.IsCompoundSymmetric) (hB : B.IsCompoundSymmetric) :
    (A - B).IsCompoundSymmetric := by
  obtain ⟨a₁, b₁, rfl⟩ := (isCompoundSymmetric_iff A).mp hA
  obtain ⟨a₂, b₂, rfl⟩ := (isCompoundSymmetric_iff B).mp hB
  exact ⟨a₁ - a₂, b₁ - b₂, compoundSymmetric_sub a₁ b₁ a₂ b₂⟩

/-- Scalar multiple of a compound symmetric matrix is compound symmetric. -/
theorem IsCompoundSymmetric.smul (c : R) {A : Matrix ι ι R} (hA : A.IsCompoundSymmetric) :
    (c • A).IsCompoundSymmetric := by
  obtain ⟨a, b, rfl⟩ := (isCompoundSymmetric_iff A).mp hA
  exact ⟨c * a, c * b, compoundSymmetric_smul c a b⟩

/-- Product of two compound symmetric matrices on a finite index type is compound symmetric. -/
theorem IsCompoundSymmetric.mul [Fintype ι] {A B : Matrix ι ι R}
    (hA : A.IsCompoundSymmetric) (hB : B.IsCompoundSymmetric) :
    (A * B).IsCompoundSymmetric := by
  obtain ⟨a₁, b₁, rfl⟩ := (isCompoundSymmetric_iff A).mp hA
  obtain ⟨a₂, b₂, rfl⟩ := (isCompoundSymmetric_iff B).mp hB
  exact ⟨_, _, mul_compoundSymmetric a₁ b₁ a₂ b₂⟩

/-- Transpose of a compound symmetric matrix equals itself. -/
theorem IsCompoundSymmetric.isSymm {A : Matrix ι ι R} (hA : A.IsCompoundSymmetric) :
    A.IsSymm := by
  obtain ⟨a, b, rfl⟩ := (isCompoundSymmetric_iff A).mp hA
  exact compoundSymmetric_isSymm a b

/-- Transpose of a compound symmetric matrix is compound symmetric. -/
theorem IsCompoundSymmetric.transpose {A : Matrix ι ι R} (hA : A.IsCompoundSymmetric) :
    Aᵀ.IsCompoundSymmetric := by
  rwa [hA.isSymm.eq]

/-- Conjugate transpose of a compound symmetric matrix over `[StarRing R]` is compound symmetric. -/
theorem IsCompoundSymmetric.conjTranspose [StarRing R] {A : Matrix ι ι R}
    (hA : A.IsCompoundSymmetric) : Aᴴ.IsCompoundSymmetric := by
  obtain ⟨a, b, rfl⟩ := (isCompoundSymmetric_iff A).mp hA
  exact ⟨star a, star b, compoundSymmetric_conjTranspose a b⟩

/-- Every compound symmetric matrix over a trivial-star ring is Hermitian. -/
theorem IsCompoundSymmetric.isHermitian [StarRing R] [TrivialStar R] {A : Matrix ι ι R}
    (hA : A.IsCompoundSymmetric) : A.IsHermitian := by
  obtain ⟨a, b, rfl⟩ := (isCompoundSymmetric_iff A).mp hA
  exact compoundSymmetric_isHermitian a b

end Predicate

/-! ### 3. Determinant and Sherman–Morrison Inverse -/

section DetAndInv

/-- Determinant of a compound symmetric matrix over any commutative ring `[CommRing R]` on a
nonempty finite index type:
`(compoundSymmetric a b).det = (a - b) ^ (card ι - 1) * (a + (card ι - 1) * b)`. -/
theorem det_compoundSymmetric {ι R : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [CommRing R]
    (a b : R) :
    (compoundSymmetric (ι := ι) a b).det =
      (a - b) ^ (Fintype.card ι - 1) * (a + ((Fintype.card ι : R) - 1) * b) := by
  rw [compoundSymmetric_eq_smul_one_add_vecMulVec, det_smul_one_add_vecMulVec]
  have hdot : (fun _ : ι ↦ b) ⬝ᵥ (fun _ : ι ↦ (1 : R)) = (Fintype.card ι : R) * b := by
    simp [dotProduct]
  have hpow : (a - b) ^ Fintype.card ι = (a - b) ^ (Fintype.card ι - 1) * (a - b) := by
    conv_lhs => rw [← Nat.sub_add_cancel Fintype.card_pos, pow_succ]
  rw [hdot, hpow]
  ring

section FieldInv

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- Right inverse identity for a compound symmetric matrix over any field when `a - b ≠ 0` and
`a + (card ι - 1) * b ≠ 0`. -/
theorem compoundSymmetric_mul_inv {a b : K} (hab : a - b ≠ 0)
    (hs : a + ((Fintype.card ι : K) - 1) * b ≠ 0) :
    compoundSymmetric (ι := ι) a b *
        compoundSymmetric
          ((a + ((Fintype.card ι : K) - 2) * b) /
            ((a - b) * (a + ((Fintype.card ι : K) - 1) * b)))
          (-b / ((a - b) * (a + ((Fintype.card ι : K) - 1) * b))) = 1 := by
  let D : K := (a - b) * (a + ((Fintype.card ι : K) - 1) * b)
  have hD : D ≠ 0 := mul_ne_zero hab hs
  rw [mul_compoundSymmetric, ← compoundSymmetric_one]
  congr 1
  · have hnum : a * ((a + ((Fintype.card ι : K) - 2) * b) / D) +
        ((Fintype.card ι : K) - 1) * (b * (-b / D)) = D * D⁻¹ := by
      simp only [div_eq_mul_inv, D]; ring
    rw [hnum, mul_inv_cancel₀ hD]
  · simp only [div_eq_mul_inv]; ring

/-- Invertibility of `compoundSymmetric a b` over a field when `a - b ≠ 0` and
`a + (card ι - 1) * b ≠ 0`. -/
theorem isUnit_compoundSymmetric {a b : K} (hab : a - b ≠ 0)
    (hs : a + ((Fintype.card ι : K) - 1) * b ≠ 0) :
    IsUnit (compoundSymmetric (ι := ι) a b) := by
  let D : K := (a - b) * (a + ((Fintype.card ι : K) - 1) * b)
  have hD : D ≠ 0 := mul_ne_zero hab hs
  let a' : K := (a + ((Fintype.card ι : K) - 2) * b) / D
  let b' : K := -b / D
  have hR : compoundSymmetric (ι := ι) a b * compoundSymmetric a' b' = 1 :=
    compoundSymmetric_mul_inv hab hs
  have hL : compoundSymmetric (ι := ι) a' b' * compoundSymmetric a b = 1 := by
    rw [mul_compoundSymmetric, ← compoundSymmetric_one]
    congr 1
    · have hnum : a' * a + ((Fintype.card ι : K) - 1) * (b' * b) = D * D⁻¹ := by
        simp only [a', b', div_eq_mul_inv, D]; ring
      rw [hnum, mul_inv_cancel₀ hD]
    · simp only [a', b', div_eq_mul_inv]; ring
  exact ⟨⟨compoundSymmetric a b, compoundSymmetric a' b', hR, hL⟩, rfl⟩

/-- Bidirectional invertibility characterization of `compoundSymmetric a b` over any field when
`2 ≤ Fintype.card ι`. -/
theorem isUnit_compoundSymmetric_iff (hd : 2 ≤ Fintype.card ι) (a b : K) :
    IsUnit (compoundSymmetric (ι := ι) a b) ↔
      a - b ≠ 0 ∧ a + ((Fintype.card ι : K) - 1) * b ≠ 0 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_compoundSymmetric]
  have hpow : Fintype.card ι - 1 ≠ 0 := by omega
  simp [hpow]

/-- Closed-form Sherman–Morrison inverse of a compound symmetric matrix over any field `K` when
`a - b ≠ 0` and `a + (card ι - 1) * b ≠ 0`. -/
theorem inv_compoundSymmetric {a b : K} (hab : a - b ≠ 0)
    (hs : a + ((Fintype.card ι : K) - 1) * b ≠ 0) :
    (compoundSymmetric (ι := ι) a b)⁻¹ =
      compoundSymmetric
        ((a + ((Fintype.card ι : K) - 2) * b) /
          ((a - b) * (a + ((Fintype.card ι : K) - 1) * b)))
        (-b / ((a - b) * (a + ((Fintype.card ι : K) - 1) * b))) :=
  inv_eq_right_inv (compoundSymmetric_mul_inv hab hs)

/-- The inverse of any compound symmetric matrix over a field is compound symmetric. -/
theorem IsCompoundSymmetric.inv {A : Matrix ι ι K} (hA : A.IsCompoundSymmetric) :
    A⁻¹.IsCompoundSymmetric := by
  obtain ⟨a, b, rfl⟩ := (isCompoundSymmetric_iff A).mp hA
  by_cases hunit : IsUnit (compoundSymmetric (ι := ι) a b)
  · rcases le_or_gt 2 (Fintype.card ι) with h2 | hlt
    · obtain ⟨hab, hs⟩ := (isUnit_compoundSymmetric_iff h2 a b).mp hunit
      rw [inv_compoundSymmetric hab hs]
      exact isCompoundSymmetric_compoundSymmetric _ _
    · have hsub : Fintype.card ι ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsub with h0 | h1
      · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
        have heq : (compoundSymmetric (ι := ι) a b)⁻¹ = compoundSymmetric 0 0 := by
          ext i; exact (IsEmpty.false i).elim
        rw [heq]
        exact isCompoundSymmetric_compoundSymmetric 0 0
      · obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
        have : Nonempty ι := ⟨i₀⟩
        have huniq : ∀ i j : ι, i = j := fun i j ↦
          (Fintype.card_le_one_iff_subsingleton.mp hsub).elim i j
        have ha : a ≠ 0 := by
          intro ha0
          have hdet : (compoundSymmetric (ι := ι) a b).det = 0 := by
            rw [det_compoundSymmetric, h1, Nat.sub_self, pow_zero, one_mul, Nat.cast_one,
              sub_self, zero_mul, add_zero, ha0]
          exact ((isUnit_iff_isUnit_det _).mp hunit).ne_zero hdet
        have heq : (compoundSymmetric (ι := ι) a b)⁻¹ = compoundSymmetric a⁻¹ 0 := by
          refine inv_eq_right_inv ?_
          ext i j
          rw [huniq i j, Matrix.mul_apply]
          have hsum : ∀ x : ι → K, ∑ k : ι, x k = x j := fun x ↦
            Finset.sum_eq_single j (fun k _ hkj ↦ (hkj (huniq k j)).elim)
              (fun hmem ↦ (hmem (Finset.mem_univ j)).elim)
          rw [hsum]
          simp [ha]
        rw [heq]
        exact isCompoundSymmetric_compoundSymmetric a⁻¹ 0
  · rw [nonsing_inv_apply_not_isUnit _ (fun hdet ↦ hunit ((isUnit_iff_isUnit_det _).mpr hdet))]
    exact isCompoundSymmetric_zero

end FieldInv

end DetAndInv

/-! ### 4. Positive Definiteness and Positive-Definite Trace Inequality -/

section PosDefAndTrace

private lemma card_mul_sum_sq_sub_sq_sum_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    0 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, x i ^ 2 - (∑ i : ι, x i) ^ 2 := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := x)
  simpa [Finset.card_univ, nsmul_eq_mul, sub_nonneg] using hcs

private lemma card_mul_dotProduct_compoundSymmetric {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ℝ) (x : ι → ℝ) :
    (Fintype.card ι : ℝ) * (x ⬝ᵥ (compoundSymmetric a b *ᵥ x)) =
      (a - b) * ((Fintype.card ι : ℝ) * ∑ i : ι, x i ^ 2 - (∑ i : ι, x i) ^ 2) +
        (a + ((Fintype.card ι : ℝ) - 1) * b) * (∑ i : ι, x i) ^ 2 := by
  rw [dotProduct_mulVec_compoundSymmetric_self]
  ring

private lemma dotProduct_compoundSymmetric_ones {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ℝ) :
    (fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ (compoundSymmetric a b *ᵥ fun _ ↦ 1) =
      (Fintype.card ι : ℝ) * (a + ((Fintype.card ι : ℝ) - 1) * b) := by
  rw [dotProduct_mulVec_compoundSymmetric_self]
  simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

private lemma dotProduct_compoundSymmetric_pair_diff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i₀ i₁ : ι} (hi : i₀ ≠ i₁) (a b : ℝ) :
    let x : ι → ℝ := fun i ↦ if i = i₀ then 1 else if i = i₁ then -1 else 0
    x ≠ 0 ∧ x ⬝ᵥ (compoundSymmetric a b *ᵥ x) = 2 * (a - b) := by
  intro x
  have hx_ne : x ≠ 0 := by
    intro h0
    have := congrFun h0 i₀
    simp [x] at this
  have hsum : ∑ i : ι, x i = 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hi1 : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ i₁⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase i₀) _ hi1]
    have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, x i = 0 :=
      Finset.sum_eq_zero fun i hm ↦ by
        have h1' : i ≠ i₁ := Finset.ne_of_mem_erase hm
        have h0' : i ≠ i₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
        simp [x, h0', h1']
    rw [hrest]
    simp [x, hi.symm]
  have hsq : ∑ i : ι, x i ^ 2 = 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hi1 : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ i₁⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase i₀) _ hi1]
    have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, x i ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hm ↦ by
        have h1' : i ≠ i₁ := Finset.ne_of_mem_erase hm
        have h0' : i ≠ i₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
        simp [x, h0', h1']
    rw [hrest]
    simp [x, hi.symm]
    norm_num
  refine ⟨hx_ne, ?_⟩
  rw [dotProduct_mulVec_compoundSymmetric_self, hsum, hsq]
  ring

/-- Eigenvalue-factor form of positive definiteness for compound symmetric real matrices with
`2 ≤ Fintype.card ι`: `(compoundSymmetric a b).PosDef ↔ 0 < a - b ∧ 0 < a + (card ι - 1) * b`. -/
theorem posDef_compoundSymmetric_iff_sub_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hd : 2 ≤ Fintype.card ι) (a b : ℝ) :
    (compoundSymmetric (ι := ι) a b).PosDef ↔
      0 < a - b ∧ 0 < a + ((Fintype.card ι : ℝ) - 1) * b := by
  have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by positivity
  rw [posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpos⟩
    have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨i₀, i₁, hi⟩ := exists_pair_ne ι
    have hone_ne : (fun _ : ι ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ by
      have := congrFun h0 i₀; simp at this
    have h1 := hpos hone_ne
    simp only [star_trivial, dotProduct_compoundSymmetric_ones] at h1
    obtain ⟨hx_ne, hx_quad⟩ := dotProduct_compoundSymmetric_pair_diff hi a b
    have h2 := hpos hx_ne
    simp only [star_trivial] at h2
    rw [hx_quad] at h2
    exact ⟨by linarith, (mul_pos_iff_of_pos_left hd_pos).mp h1⟩
  · rintro ⟨hsub, hs⟩
    refine ⟨compoundSymmetric_isHermitian a b, fun x hx ↦ ?_⟩
    simp only [star_trivial]
    have hscale : 0 < (Fintype.card ι : ℝ) * (x ⬝ᵥ (compoundSymmetric a b *ᵥ x)) := by
      rw [card_mul_dotProduct_compoundSymmetric]
      have hcs := card_mul_sum_sq_sub_sq_sum_nonneg x
      by_cases hsum : ∑ i : ι, x i = 0
      · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
        have hsum_sq_pos : 0 < ∑ i : ι, x i ^ 2 :=
          Finset.sum_pos' (fun i _ ↦ sq_nonneg (x i))
            ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
        rw [hsum, sq, mul_zero, sub_zero, mul_zero, add_zero]
        exact mul_pos hsub (mul_pos hd_pos hsum_sq_pos)
      · have hsq_pos : 0 < (∑ i : ι, x i) ^ 2 := sq_pos_of_ne_zero hsum
        have h1 : 0 ≤ (a - b) * ((Fintype.card ι : ℝ) * ∑ i : ι, x i ^ 2 - (∑ i : ι, x i) ^ 2) :=
          mul_nonneg hsub.le hcs
        have h2 : 0 < (a + ((Fintype.card ι : ℝ) - 1) * b) * (∑ i : ι, x i) ^ 2 :=
          mul_pos hs hsq_pos
        linarith
    exact (mul_pos_iff_of_pos_left hd_pos).mp hscale

/-- Positive-definiteness criterion for real compound symmetric matrices with `2 ≤ card ι`:
`(compoundSymmetric a b).PosDef ↔ 0 < a ∧ -a / (card ι - 1) < b ∧ b < a`. -/
theorem posDef_compoundSymmetric_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hd : 2 ≤ Fintype.card ι) (a b : ℝ) :
    (compoundSymmetric (ι := ι) a b).PosDef ↔
      0 < a ∧ -a / ((Fintype.card ι : ℝ) - 1) < b ∧ b < a := by
  rw [posDef_compoundSymmetric_iff_sub_pos hd]
  have hd1 : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.ofNat_le_cast.mpr hd
    linarith
  have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by positivity
  constructor
  · rintro ⟨hsub, hs⟩
    have hba : b < a := sub_pos.mp hsub
    have hlow : -a / ((Fintype.card ι : ℝ) - 1) < b := by rw [div_lt_iff₀ hd1]; linarith
    have ha_mul : 0 < (Fintype.card ι : ℝ) * a := by
      have : ((Fintype.card ι : ℝ) - 1) * b < ((Fintype.card ι : ℝ) - 1) * a :=
        mul_lt_mul_of_pos_left hba hd1
      linarith
    exact ⟨(mul_pos_iff_of_pos_left hd_pos).mp ha_mul, hlow, hba⟩
  · rintro ⟨_, hlow, hba⟩
    rw [div_lt_iff₀ hd1] at hlow
    exact ⟨sub_pos.mpr hba, by linarith⟩

/-- Eigenvalue-factor form of positive semidefiniteness for real compound symmetric matrices with
`2 ≤ card ι`. -/
theorem posSemidef_compoundSymmetric_iff_sub_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hd : 2 ≤ Fintype.card ι) (a b : ℝ) :
    (compoundSymmetric (ι := ι) a b).PosSemidef ↔
      0 ≤ a - b ∧ 0 ≤ a + ((Fintype.card ι : ℝ) - 1) * b := by
  have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by positivity
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hnonneg⟩
    have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨i₀, i₁, hi⟩ := exists_pair_ne ι
    have h1 := hnonneg (fun _ ↦ (1 : ℝ))
    simp only [star_trivial, dotProduct_compoundSymmetric_ones] at h1
    obtain ⟨_, hx_quad⟩ := dotProduct_compoundSymmetric_pair_diff hi a b
    have h2 := hnonneg (fun i ↦ if i = i₀ then 1 else if i = i₁ then -1 else 0)
    simp only [star_trivial] at h2
    rw [hx_quad] at h2
    exact ⟨by linarith, (mul_nonneg_iff_of_pos_left hd_pos).mp h1⟩
  · rintro ⟨hsub, hs⟩
    refine ⟨compoundSymmetric_isHermitian a b, fun x ↦ ?_⟩
    simp only [star_trivial]
    have hscale : 0 ≤ (Fintype.card ι : ℝ) * (x ⬝ᵥ (compoundSymmetric a b *ᵥ x)) := by
      rw [card_mul_dotProduct_compoundSymmetric]
      have h1 := mul_nonneg hsub (card_mul_sum_sq_sub_sq_sum_nonneg x)
      have h2 := mul_nonneg hs (sq_nonneg (∑ i : ι, x i))
      linarith
    exact (mul_nonneg_iff_of_pos_left hd_pos).mp hscale

/-- Positive semidefiniteness criterion for real compound symmetric matrices with `2 ≤ card ι`:
`(compoundSymmetric a b).PosSemidef ↔ 0 ≤ a ∧ -a / (card ι - 1) ≤ b ∧ b ≤ a`. -/
theorem posSemidef_compoundSymmetric_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hd : 2 ≤ Fintype.card ι) (a b : ℝ) :
    (compoundSymmetric (ι := ι) a b).PosSemidef ↔
      0 ≤ a ∧ -a / ((Fintype.card ι : ℝ) - 1) ≤ b ∧ b ≤ a := by
  rw [posSemidef_compoundSymmetric_iff_sub_nonneg hd]
  have hd1 : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.ofNat_le_cast.mpr hd
    linarith
  have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by positivity
  constructor
  · rintro ⟨hsub, hs⟩
    have hba : b ≤ a := sub_nonneg.mp hsub
    have hlow : -a / ((Fintype.card ι : ℝ) - 1) ≤ b := by rw [div_le_iff₀ hd1]; linarith
    have ha_mul : 0 ≤ (Fintype.card ι : ℝ) * a := by
      have : ((Fintype.card ι : ℝ) - 1) * b ≤ ((Fintype.card ι : ℝ) - 1) * a :=
        mul_le_mul_of_nonneg_left hba hd1.le
      linarith
    exact ⟨(mul_nonneg_iff_of_pos_left hd_pos).mp ha_mul, hlow, hba⟩
  · rintro ⟨_, hlow, hba⟩
    rw [div_le_iff₀ hd1] at hlow
    exact ⟨sub_nonneg.mpr hba, by linarith⟩

/-- For any positive-definite real matrix `B` on a nonempty finite index type, the sum of all
entries is strictly positive. -/
theorem PosDef.sum_pos {ι : Type*} [Fintype ι] [Nonempty ι] {B : Matrix ι ι ℝ}
    (hB : B.PosDef) : 0 < ∑ i : ι, ∑ j : ι, B i j := by
  have h1 : (fun _ : ι ↦ (1 : ℝ)) ≠ 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    intro h0; have := congrFun h0 i₀; simp at this
  have hpos := hB.dotProduct_mulVec_pos h1
  simpa [dotProduct, mulVec] using hpos

/-- For any positive-definite real matrix `B` with `2 ≤ Fintype.card ι`, the sum of all entries
is strictly less than `(Fintype.card ι : ℝ) * B.trace`. -/
theorem PosDef.sum_lt_card_mul_trace {ι : Type*} [Fintype ι] {B : Matrix ι ι ℝ}
    (hB : B.PosDef) (hd : 2 ≤ Fintype.card ι) :
    ∑ i : ι, ∑ j : ι, B i j < (Fintype.card ι : ℝ) * B.trace := by
  classical
  have hH : B.IsHermitian := hB.isHermitian
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  have hUU : U * Uᵀ = 1 := by
    have hmem := mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.prop
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hmem
  let ones : ι → ℝ := fun _ ↦ 1
  let w : ι → ℝ := Uᵀ *ᵥ ones
  have hsum_eq : ∑ i : ι, ∑ j : ι, B i j = ∑ k : ι, hH.eigenvalues k * w k ^ 2 := by
    have hspec := hH.spectral_theorem
    have hB_eq : B = U * diagonal hH.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial] using hspec
    have hdot : ∑ i : ι, ∑ j : ι, B i j = ones ⬝ᵥ (B *ᵥ ones) := by
      simp [ones, dotProduct, mulVec]
    rw [hdot]
    conv_lhs => rw [hB_eq]
    rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    have hdiag : (diagonal hH.eigenvalues * Uᵀ) *ᵥ ones = diagonal hH.eigenvalues *ᵥ w := by
      rw [← mulVec_mulVec]
    rw [hdiag]
    change w ⬝ᵥ (diagonal hH.eigenvalues *ᵥ w) = _
    simp [dotProduct, mulVec_diagonal, sq, mul_left_comm]
  have hw_sq : ∑ k : ι, w k ^ 2 = (Fintype.card ι : ℝ) := by
    have hww : ∑ k : ι, w k ^ 2 = w ⬝ᵥ w := by simp [dotProduct, sq]
    rw [hww]
    change (Uᵀ *ᵥ ones) ⬝ᵥ (Uᵀ *ᵥ ones) = _
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hUU, one_mulVec]
    simp [ones, dotProduct]
  have htr : B.trace = ∑ k : ι, hH.eigenvalues k := by
    simpa [RCLike.ofReal_real_eq_id] using hH.trace_eq_sum_eigenvalues
  have hdiff : (Fintype.card ι : ℝ) * B.trace - ∑ i : ι, ∑ j : ι, B i j =
      ∑ k : ι, hH.eigenvalues k * ((Fintype.card ι : ℝ) - w k ^ 2) := by
    rw [htr, hsum_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hterm_nonneg : ∀ k : ι, 0 ≤ hH.eigenvalues k * ((Fintype.card ι : ℝ) - w k ^ 2) :=
    fun k ↦ mul_nonneg (hB.eigenvalues_pos k).le <| sub_nonneg.mpr <| by
      rw [← hw_sq]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (w j)) (Finset.mem_univ k)
  have hsum_nonneg : 0 ≤ ∑ k : ι, hH.eigenvalues k * ((Fintype.card ι : ℝ) - w k ^ 2) :=
    Finset.sum_nonneg fun k _ ↦ hterm_nonneg k
  have hsum_ne : ∑ k : ι, hH.eigenvalues k * ((Fintype.card ι : ℝ) - w k ^ 2) ≠ 0 := by
    intro h0
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hterm_nonneg k)] at h0
    have hzero : ∀ k : ι, (Fintype.card ι : ℝ) - w k ^ 2 = 0 := fun k ↦ by
      rcases mul_eq_zero.mp (h0 k (Finset.mem_univ k)) with hlam | hrem
      · exact ((hB.eigenvalues_pos k).ne' hlam).elim
      · exact hrem
    have htot : ∑ k : ι, ((Fintype.card ι : ℝ) - w k ^ 2) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hzero k
    have htot' : ∑ k : ι, ((Fintype.card ι : ℝ) - w k ^ 2) =
        (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hw_sq]
      ring
    rw [htot'] at htot
    have hd_real : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.ofNat_le_cast.mpr hd
    nlinarith
  have hpos : 0 < ∑ k : ι, hH.eigenvalues k * ((Fintype.card ι : ℝ) - w k ^ 2) :=
    lt_of_le_of_ne hsum_nonneg hsum_ne.symm
  linarith [hdiff]

/-- **Positive-definite trace inequality**: for any positive-definite real matrix `B` on a finite
index type of cardinality `d ≥ 2`,
`-tr(B) / (d(d - 1)) < (∑_{i,j} B_{i,j} - tr(B)) / (d(d - 1)) < tr(B) / d`. -/
theorem PosDef.trace_inequality {ι : Type*} [Fintype ι] {B : Matrix ι ι ℝ}
    (hB : B.PosDef) (hd : 2 ≤ Fintype.card ι) :
    -(B.trace) / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) <
        ((∑ i : ι, ∑ j : ι, B i j) - B.trace) /
          ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) ∧
      ((∑ i : ι, ∑ j : ι, B i j) - B.trace) /
          ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) <
        B.trace / (Fintype.card ι : ℝ) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hd_real : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by linarith
  have hden_pos : (0 : ℝ) < (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) :=
    mul_pos hd_pos (by linarith)
  have hsum_pos : 0 < ∑ i : ι, ∑ j : ι, B i j := hB.sum_pos
  have hsum_lt : ∑ i : ι, ∑ j : ι, B i j < (Fintype.card ι : ℝ) * B.trace :=
    hB.sum_lt_card_mul_trace hd
  exact ⟨div_lt_div_of_pos_right (by linarith) hden_pos,
    (div_lt_div_iff₀ hden_pos hd_pos).mpr (by nlinarith)⟩

end PosDefAndTrace

/-! ### 5. Optimal Frobenius Projection onto Compound Symmetric Matrices -/

section FrobeniusProjection

open scoped InnerProductSpace Matrix.Norms.Frobenius

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Optimal compound symmetric approximation (orthogonal Frobenius projection) of a real matrix
`B : Matrix ι ι ℝ`, given by averaging the diagonal entries (`tr(B) / d`) and the off-diagonal
entries (`(∑_{i,j} B_{i,j} - tr(B)) / (d(d - 1))`). -/
noncomputable def optimalCompoundSymmetric (B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  compoundSymmetric
    (B.trace / (Fintype.card ι : ℝ))
    (((∑ i : ι, ∑ j : ι, B i j) - B.trace) /
      ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)))

/-- Definitional expansion of `Matrix.optimalCompoundSymmetric`. -/
theorem optimalCompoundSymmetric_def (B : Matrix ι ι ℝ) :
    optimalCompoundSymmetric B =
      compoundSymmetric
        (B.trace / (Fintype.card ι : ℝ))
        (((∑ i : ι, ∑ j : ι, B i j) - B.trace) /
          ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))) := by rfl

@[simp, grind =]
theorem optimalCompoundSymmetric_apply (B : Matrix ι ι ℝ) (i j : ι) :
    optimalCompoundSymmetric B i j =
      if i = j then B.trace / (Fintype.card ι : ℝ)
      else ((∑ k : ι, ∑ l : ι, B k l) - B.trace) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) := by
  rw [optimalCompoundSymmetric_def, compoundSymmetric_apply]

/-- `optimalCompoundSymmetric B` is always compound symmetric. -/
@[simp]
theorem isCompoundSymmetric_optimalCompoundSymmetric (B : Matrix ι ι ℝ) :
    (optimalCompoundSymmetric B).IsCompoundSymmetric := by
  rw [optimalCompoundSymmetric_def]
  exact isCompoundSymmetric_compoundSymmetric _ _

/-- `optimalCompoundSymmetric B` is symmetric. -/
theorem optimalCompoundSymmetric_isSymm (B : Matrix ι ι ℝ) :
    (optimalCompoundSymmetric B).IsSymm :=
  (isCompoundSymmetric_optimalCompoundSymmetric B).isSymm

/-- `optimalCompoundSymmetric B` is Hermitian. -/
theorem optimalCompoundSymmetric_isHermitian (B : Matrix ι ι ℝ) :
    (optimalCompoundSymmetric B).IsHermitian :=
  (isCompoundSymmetric_optimalCompoundSymmetric B).isHermitian

/-- `optimalCompoundSymmetric` fixes every compound symmetric matrix. -/
theorem optimalCompoundSymmetric_eq_self {B : Matrix ι ι ℝ} (hB : B.IsCompoundSymmetric) :
    optimalCompoundSymmetric B = B := by
  obtain ⟨a, b, rfl⟩ := (isCompoundSymmetric_iff B).mp hB
  rcases Nat.lt_trichotomy (Fintype.card ι) 1 with h0 | h1 | hgt
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    ext i; exact (IsEmpty.false i).elim
  · have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    ext i j
    rw [hsub.elim i j, optimalCompoundSymmetric_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      compoundSymmetric_trace, h1, Nat.cast_one, one_mul, div_one, compoundSymmetric_apply_self]
  · have hd2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
    have hd_ne : (Fintype.card ι : ℝ) ≠ 0 := by linarith
    have hd1_ne : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
    rw [optimalCompoundSymmetric_def, compoundSymmetric_trace, sum_compoundSymmetric]
    congr 1
    · field_simp [hd_ne]
    · field_simp [hd_ne, hd1_ne]; ring

/-- The optimal compound symmetric approximation of a positive-definite real matrix (with
`2 ≤ Fintype.card ι`) is positive definite. -/
theorem optimalCompoundSymmetric_posDef {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (hd : 2 ≤ Fintype.card ι) :
    (optimalCompoundSymmetric B).PosDef := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by positivity
  obtain ⟨hlow, hhigh⟩ := hB.trace_inequality hd
  rw [optimalCompoundSymmetric_def, posDef_compoundSymmetric_iff hd]
  refine ⟨div_pos hB.trace_pos hd_pos, ?_, hhigh⟩
  have hd2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hneg : -(B.trace / (Fintype.card ι : ℝ)) / ((Fintype.card ι : ℝ) - 1) =
      -(B.trace) / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) := by
    have hd1_ne : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hd_pos.ne', hd1_ne]
  rwa [hneg]

/-- Orthogonality of the Frobenius projection residual `B - optimalCompoundSymmetric B` to every
`compoundSymmetric a b`. -/
theorem frobenius_inner_sub_optimalCompoundSymmetric_compoundSymmetric (B : Matrix ι ι ℝ)
    (a b : ℝ) :
    ⟪B - optimalCompoundSymmetric B, compoundSymmetric a b⟫_ℝ = 0 := by
  rw [frobenius_real_inner_eq_sum_mul]
  rcases Nat.lt_trichotomy (Fintype.card ι) 1 with h0 | h1 | hgt
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    simp
  · have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hdiag : ∀ i : ι, optimalCompoundSymmetric B i i = B i i := fun i ↦ by
      rw [optimalCompoundSymmetric_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), h1,
        Nat.cast_one, div_one]
      simp only [trace, diag_apply]
      exact Finset.sum_eq_single i (fun k _ hki ↦ (hki (hsub.elim k i)).elim)
        (fun hmem ↦ (hmem (Finset.mem_univ i)).elim)
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hsub.elim j i]
    change (B i i - optimalCompoundSymmetric B i i) * compoundSymmetric a b i i = 0
    rw [hdiag i, sub_self, zero_mul]
  · have hd2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
    have hd_ne : (Fintype.card ι : ℝ) ≠ 0 := by linarith
    have hd1_ne : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
    have hsplit : ∀ i : ι,
        ∑ j : ι, (B - optimalCompoundSymmetric B) i j * compoundSymmetric a b i j =
          (B i i - optimalCompoundSymmetric B i i) * a +
            (∑ j ∈ Finset.univ.erase i, (B i j - optimalCompoundSymmetric B i j) * b) := by
      intro i
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      change (B i i - optimalCompoundSymmetric B i i) * compoundSymmetric a b i i +
          ∑ j ∈ Finset.univ.erase i,
            (B i j - optimalCompoundSymmetric B i j) * compoundSymmetric a b i j = _
      rw [compoundSymmetric_apply_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [compoundSymmetric_apply_ne a b (Finset.ne_of_mem_erase hj).symm]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hdiag_sum : ∑ i : ι, (B i i - optimalCompoundSymmetric B i i) * a = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib]
      have h1' : ∑ i : ι, B i i = B.trace := rfl
      have h2' : ∑ i : ι, optimalCompoundSymmetric B i i = B.trace := by
        simp only [optimalCompoundSymmetric_apply, ↓reduceIte, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        field_simp [hd_ne]
      rw [h1', h2', sub_self, zero_mul]
    have hoff_sum :
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (B i j - optimalCompoundSymmetric B i j) * b = 0 := by
      have hfactor :
          ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (B i j - optimalCompoundSymmetric B i j) * b =
            (∑ i : ι, ∑ j ∈ Finset.univ.erase i, (B i j - optimalCompoundSymmetric B i j)) * b := by
        simp only [← Finset.sum_mul]
      rw [hfactor]
      simp_rw [Finset.sum_sub_distrib]
      have h1' : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, B i j =
          (∑ i : ι, ∑ j : ι, B i j) - B.trace := by
        have hrow : ∀ i : ι, ∑ j ∈ Finset.univ.erase i, B i j = (∑ j : ι, B i j) - B i i :=
          fun i ↦ by
            rw [← Finset.add_sum_erase Finset.univ (fun j ↦ B i j) (Finset.mem_univ i)]
            ring
        simp_rw [hrow, Finset.sum_sub_distrib]
        rfl
      have h2' : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, optimalCompoundSymmetric B i j =
          (∑ i : ι, ∑ j : ι, B i j) - B.trace := by
        have hcongr : ∀ i : ι, ∑ j ∈ Finset.univ.erase i, optimalCompoundSymmetric B i j =
            ((Fintype.card ι : ℝ) - 1) *
              (((∑ k : ι, ∑ l : ι, B k l) - B.trace) /
                ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))) := fun i ↦ by
          have hc : ∑ j ∈ Finset.univ.erase i, optimalCompoundSymmetric B i j =
              ∑ _j ∈ Finset.univ.erase i,
                (((∑ k : ι, ∑ l : ι, B k l) - B.trace) /
                  ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))) :=
            Finset.sum_congr rfl fun j hj ↦ by
              rw [optimalCompoundSymmetric_apply,
                ite_eq_right_iff.mpr fun h ↦ ((Finset.ne_of_mem_erase hj).symm h).elim]
          rw [hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, nsmul_eq_mul, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩),
            Nat.cast_one]
        simp_rw [hcongr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp [hd_ne, hd1_ne]
      rw [h1', h2', sub_self, zero_mul]
    rw [hdiag_sum, hoff_sum, add_zero]

/-- Orthogonality of the Frobenius projection residual `B - optimalCompoundSymmetric B` to every
compound symmetric matrix `A`. -/
theorem frobenius_inner_sub_optimalCompoundSymmetric (B : Matrix ι ι ℝ) {A : Matrix ι ι ℝ}
    (hA : A.IsCompoundSymmetric) :
    ⟪B - optimalCompoundSymmetric B, A⟫_ℝ = 0 := by
  obtain ⟨a, b, rfl⟩ := (isCompoundSymmetric_iff A).mp hA
  exact frobenius_inner_sub_optimalCompoundSymmetric_compoundSymmetric B a b

/-- Trace-product invariance for any compound symmetric matrix `A`:
`(A * B).trace = (A * optimalCompoundSymmetric B).trace`. -/
theorem trace_mul_optimalCompoundSymmetric {A : Matrix ι ι ℝ} (B : Matrix ι ι ℝ)
    (hA : A.IsCompoundSymmetric) :
    (A * B).trace = (A * optimalCompoundSymmetric B).trace := by
  have horth : ⟪A, B - optimalCompoundSymmetric B⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact frobenius_inner_sub_optimalCompoundSymmetric B hA
  have htr : (A * (B - optimalCompoundSymmetric B)).trace = 0 := by
    have hconj : Aᴴ = A := hA.isHermitian.eq
    rw [frobenius_inner_eq_trace_conjTranspose_mul, hconj] at horth
    exact horth
  rw [Matrix.mul_sub, trace_sub, sub_eq_zero] at htr
  exact htr

/-- Exact Frobenius Pythagorean identity for the projection `optimalCompoundSymmetric B`:
`‖B - C‖ ^ 2 = ‖B - optimalCompoundSymmetric B‖ ^ 2 + ‖optimalCompoundSymmetric B - C‖ ^ 2`
for every compound symmetric matrix `C`. -/
theorem frobenius_norm_sq_sub_eq_add_sub_optimalCompoundSymmetric (B : Matrix ι ι ℝ)
    {C : Matrix ι ι ℝ} (hC : C.IsCompoundSymmetric) :
    ‖B - C‖ ^ 2 =
      ‖B - optimalCompoundSymmetric B‖ ^ 2 + ‖optimalCompoundSymmetric B - C‖ ^ 2 := by
  have hdiff : (optimalCompoundSymmetric B - C).IsCompoundSymmetric :=
    (isCompoundSymmetric_optimalCompoundSymmetric B).sub hC
  have horth : ⟪B - optimalCompoundSymmetric B, optimalCompoundSymmetric B - C⟫_ℝ = 0 :=
    frobenius_inner_sub_optimalCompoundSymmetric B hdiff
  have hsplit : B - C = (B - optimalCompoundSymmetric B) + (optimalCompoundSymmetric B - C) := by
    abel
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]

/-- Optimality of `optimalCompoundSymmetric B` in squared Frobenius norm against all compound
symmetric matrices `compoundSymmetric a b`. -/
theorem frobenius_norm_sq_sub_optimalCompoundSymmetric_le (B : Matrix ι ι ℝ) (a b : ℝ) :
    ‖B - optimalCompoundSymmetric B‖ ^ 2 ≤ ‖B - compoundSymmetric a b‖ ^ 2 := by
  rw [frobenius_norm_sq_sub_eq_add_sub_optimalCompoundSymmetric B
    (isCompoundSymmetric_compoundSymmetric a b)]
  linarith [sq_nonneg ‖optimalCompoundSymmetric B - compoundSymmetric a b‖]

/-- Optimality of `optimalCompoundSymmetric B` in squared Frobenius norm against any compound
symmetric matrix `C`. -/
theorem frobenius_norm_sq_sub_optimalCompoundSymmetric_le_of_isCompoundSymmetric (B : Matrix ι ι ℝ)
    {C : Matrix ι ι ℝ} (hC : C.IsCompoundSymmetric) :
    ‖B - optimalCompoundSymmetric B‖ ^ 2 ≤ ‖B - C‖ ^ 2 := by
  obtain ⟨a, b, rfl⟩ := (isCompoundSymmetric_iff C).mp hC
  exact frobenius_norm_sq_sub_optimalCompoundSymmetric_le B a b

/-- Uniqueness of the closest compound symmetric matrix to `B` in Frobenius norm. -/
theorem frobenius_norm_sub_optimalCompoundSymmetric_eq_iff (B : Matrix ι ι ℝ)
    {C : Matrix ι ι ℝ} (hC : C.IsCompoundSymmetric) :
    ‖B - C‖ = ‖B - optimalCompoundSymmetric B‖ ↔ C = optimalCompoundSymmetric B := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hpyth := frobenius_norm_sq_sub_eq_add_sub_optimalCompoundSymmetric B hC
  rw [heq] at hpyth
  have h0 : ‖optimalCompoundSymmetric B - C‖ ^ 2 = 0 := by linarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))).symm

end FrobeniusProjection

/-! ### 6. Concrete `Fin 3` Positive and Sharpness Witnesses -/

section Witnesses

open scoped Matrix.Norms.Frobenius

/-- Concrete `Fin 3` positive-definite compound symmetric matrix with negative off-diagonal entries
(`a = 2`, `b = -1/2`), together with its explicit determinant and Sherman–Morrison inverse. -/
theorem exists_compoundSymmetric_posDef_fin_three_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ := compoundSymmetric 2 (-1 / 2)
    A.PosDef ∧ A.det = 25 / 4 ∧ A⁻¹ = compoundSymmetric (3 / 5) (1 / 5) := by
  intro A
  have hd : 2 ≤ Fintype.card (Fin 3) := by decide
  refine ⟨(posDef_compoundSymmetric_iff hd 2 (-1 / 2)).mpr (by norm_num),
    by rw [det_compoundSymmetric]; norm_num, ?_⟩
  rw [inv_compoundSymmetric (by norm_num) (by norm_num)]
  congr 1 <;> norm_num

/-- Concrete non-compound-symmetric `Fin 3` positive-definite matrix `B`, its positive-definite
optimal projection `optimalCompoundSymmetric B = compoundSymmetric 4 1`, trace invariance, and
strict Frobenius optimality over a competing compound symmetric approximation. -/
theorem exists_optimalCompoundSymmetric_strict_fin_three_witness :
    let B : Matrix (Fin 3) (Fin 3) ℝ :=
      diagonal (fun i : Fin 3 ↦ (i.val : ℝ) + 2) + vecMulVec (fun _ ↦ 1) (fun _ ↦ 1)
    let C : Matrix (Fin 3) (Fin 3) ℝ := compoundSymmetric 3 1
    B.PosDef ∧ ¬ B.IsCompoundSymmetric ∧
      optimalCompoundSymmetric B = compoundSymmetric 4 1 ∧
      (optimalCompoundSymmetric B).PosDef ∧
      (C * B).trace = (C * optimalCompoundSymmetric B).trace ∧
      ‖B - optimalCompoundSymmetric B‖ ^ 2 < ‖B - C‖ ^ 2 := by
  intro B C
  have hB : B.PosDef :=
    (PosDef.diagonal fun i ↦ by positivity).add_posSemidef
      (by simpa using posSemidef_vecMulVec_self_star (fun _ : Fin 3 ↦ (1 : ℝ)))
  have hnot : ¬ B.IsCompoundSymmetric := by
    intro hcs
    obtain ⟨a, b, hab⟩ := (isCompoundSymmetric_iff B).mp hcs
    have h0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) hab
    have h1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 1) hab
    simp [B, vecMulVec_apply] at h0 h1
    linarith
  have hBtr : B.trace = 12 := by
    simp [B, trace, Fin.sum_univ_three, vecMulVec_apply]; norm_num
  have hBsum : ∑ i : Fin 3, ∑ j : Fin 3, B i j = 18 := by
    simp [B, Fin.sum_univ_three, vecMulVec_apply]; norm_num
  have hopt : optimalCompoundSymmetric B = compoundSymmetric 4 1 := by
    rw [optimalCompoundSymmetric_def, hBtr, hBsum]
    congr 1 <;> norm_num
  have hnorm_lt : ‖B - optimalCompoundSymmetric B‖ ^ 2 < ‖B - C‖ ^ 2 := by
    have hpyth := frobenius_norm_sq_sub_eq_add_sub_optimalCompoundSymmetric B
      (isCompoundSymmetric_compoundSymmetric 3 1)
    have hne : optimalCompoundSymmetric B ≠ C := by
      rw [hopt]
      intro heq
      have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) heq
      simp [C] at h00
    have hdiff_pos : 0 < ‖optimalCompoundSymmetric B - C‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
    linarith
  exact ⟨hB, hnot, hopt, optimalCompoundSymmetric_posDef hB (by decide),
    trace_mul_optimalCompoundSymmetric B (isCompoundSymmetric_compoundSymmetric 3 1), hnorm_lt⟩

/-- Sharpness of both endpoints of `posDef_compoundSymmetric_iff` on `Fin 3`:
`compoundSymmetric 2 (-1)` and `compoundSymmetric 2 2` are positive semidefinite and singular,
hence not positive definite. -/
theorem exists_compoundSymmetric_boundary_not_posDef_fin_three :
    let A₁ : Matrix (Fin 3) (Fin 3) ℝ := compoundSymmetric 2 (-1)
    let A₂ : Matrix (Fin 3) (Fin 3) ℝ := compoundSymmetric 2 2
    A₁.PosSemidef ∧ ¬ A₁.PosDef ∧ ¬ IsUnit A₁ ∧
      A₂.PosSemidef ∧ ¬ A₂.PosDef ∧ ¬ IsUnit A₂ := by
  intro A₁ A₂
  have hd : 2 ≤ Fintype.card (Fin 3) := by decide
  refine ⟨(posSemidef_compoundSymmetric_iff hd 2 (-1)).mpr (by norm_num),
    by rw [posDef_compoundSymmetric_iff hd]; norm_num,
    by rw [isUnit_compoundSymmetric_iff hd]; norm_num,
    (posSemidef_compoundSymmetric_iff hd 2 2).mpr (by norm_num),
    by rw [posDef_compoundSymmetric_iff hd]; norm_num,
    by rw [isUnit_compoundSymmetric_iff hd]; norm_num⟩

/-- Sharpness of strict inequality in `PosDef.trace_inequality` when `PosDef` is weakened to
`PosSemidef`: rank-one `Fin 3` witnesses saturate both the upper and lower bounds. -/
theorem exists_posSemidef_trace_inequality_sharpness_fin_three :
    let B₁ : Matrix (Fin 3) (Fin 3) ℝ := vecMulVec (fun _ ↦ 1) (fun _ ↦ 1)
    let B₂ : Matrix (Fin 3) (Fin 3) ℝ := vecMulVec ![1, -1, 0] ![1, -1, 0]
    B₁.PosSemidef ∧ ¬ B₁.PosDef ∧
      ((∑ i : Fin 3, ∑ j : Fin 3, B₁ i j) - B₁.trace) /
        ((Fintype.card (Fin 3) : ℝ) * ((Fintype.card (Fin 3) : ℝ) - 1)) =
          B₁.trace / (Fintype.card (Fin 3) : ℝ) ∧
    B₂.PosSemidef ∧ ¬ B₂.PosDef ∧
      ((∑ i : Fin 3, ∑ j : Fin 3, B₂ i j) - B₂.trace) /
        ((Fintype.card (Fin 3) : ℝ) * ((Fintype.card (Fin 3) : ℝ) - 1)) =
          -(B₂.trace) / ((Fintype.card (Fin 3) : ℝ) * ((Fintype.card (Fin 3) : ℝ) - 1)) := by
  intro B₁ B₂
  have hd : 2 ≤ Fintype.card (Fin 3) := by decide
  have hB1_psd : B₁.PosSemidef := by
    simpa [B₁] using posSemidef_vecMulVec_self_star (fun _ : Fin 3 ↦ (1 : ℝ))
  have hB1_not_pd : ¬ B₁.PosDef := by
    have h1 : B₁ = compoundSymmetric 1 1 := by
      ext i j; by_cases hij : i = j <;> simp [B₁, vecMulVec_apply, hij]
    rw [h1, posDef_compoundSymmetric_iff hd]; norm_num
  have hB1_eq : ((∑ i : Fin 3, ∑ j : Fin 3, B₁ i j) - B₁.trace) /
      ((Fintype.card (Fin 3) : ℝ) * ((Fintype.card (Fin 3) : ℝ) - 1)) =
      B₁.trace / (Fintype.card (Fin 3) : ℝ) := by
    simp [B₁, trace, vecMulVec_apply]; norm_num
  have hB2_psd : B₂.PosSemidef := by
    simpa [B₂] using posSemidef_vecMulVec_self_star (![1, -1, 0] : Fin 3 → ℝ)
  have hsum0 : ∑ i : Fin 3, ∑ j : Fin 3, B₂ i j = 0 := by
    simp [B₂, Fin.sum_univ_three]
  have hB2_not_pd : ¬ B₂.PosDef := by
    intro hpd
    have := hpd.trace_inequality hd
    have htr2 : B₂.trace = 2 := by simp [B₂, trace, Fin.sum_univ_three]; norm_num
    rw [hsum0, htr2] at this; norm_num at this
  have hB2_eq : ((∑ i : Fin 3, ∑ j : Fin 3, B₂ i j) - B₂.trace) /
      ((Fintype.card (Fin 3) : ℝ) * ((Fintype.card (Fin 3) : ℝ) - 1)) =
      -(B₂.trace) / ((Fintype.card (Fin 3) : ℝ) * ((Fintype.card (Fin 3) : ℝ) - 1)) := by
    rw [hsum0, zero_sub]
  exact ⟨hB1_psd, hB1_not_pd, hB1_eq, hB2_psd, hB2_not_pd, hB2_eq⟩

end Witnesses

end Matrix

end

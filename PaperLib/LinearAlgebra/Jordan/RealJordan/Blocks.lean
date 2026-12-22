module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.LinearAlgebra.JordanNormalForm.Real
public import TauCeti.LinearAlgebra.Matrix.SuperdiagonalShift

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Real Jordan Blocks, Block-Diagonal Matrices, Inverses, and Adapted Norms

Concrete matrix theory of real Jordan blocks over general rings and `ℝ`, block-diagonal real Jordan
matrices, truncated Neumann-series inverses, and constructive diagonally weighted adapted Euclidean
norms for contractive and expansive blocks:
1. `PaperLib.Matrix.realBlockTwo`: `2 × 2` conformal blocks `[[a, b], [-b, a]]` (matching
   `Matrix.complexRealRotationBlock a (-b)`), determinants, inverses, and isotropic Euclidean
   scaling.
2. `PaperLib.Matrix.realJordanBlockOne`: `lam • 1 + superdiagonalShift n` (equal to
   `Matrix.upperJordanBlock n lam`) over semirings and rings, vector action, determinant
   `lam ^ n`, invertibility, and Neumann-series inverse.
3. `PaperLib.Matrix.realJordanBlockTwo`: `2 * l × 2 * l` real Jordan blocks (equal to
   `Matrix.complexRealJordanBlock l a (-b)`), `PaperLib.Matrix.pairSlice`, determinant
   `(a ^ 2 + b ^ 2) ^ l`, invertibility, and Neumann-series inverse.
4. `PaperLib.Matrix.RealJordanBlockSpec` and `PaperLib.Matrix.realBlockDiag`: inductive
   specification of real and complex-conjugate Jordan blocks, block-diagonal assembly via
   `Matrix.sigmaBlockDiag`, determinants, invertibility, and slice actions of `realBlockDiag` and
   `(realBlockDiag)⁻¹`.
5. Adapted contractive norms (`PaperLib.Matrix.blockWeightedEuclideanNorm`,
   `PaperLib.Matrix.adaptedRealBlockNorm`, `PaperLib.Matrix.adaptedComplexBlockNorm`), equivalence
   with `‖·‖`, contraction by `(1 + modulus) / 2` for `modulus < 1`, and exponential decay of
   `(spec.matrix⁻¹ ^ k) *ᵥ x` for `1 < spec.modulus`.

## Main definitions

* `PaperLib.Matrix.realBlockTwo`, `PaperLib.Matrix.realJordanBlockOne`,
  `PaperLib.Matrix.pairSlice`, `PaperLib.Matrix.realJordanBlockTwo`,
  `PaperLib.Matrix.blockDiagTwo`, `PaperLib.Matrix.superdiagonalBlockShiftTwo`.
* `PaperLib.Matrix.RealJordanBlockSpec`, `PaperLib.Matrix.realBlockDiag`,
  `PaperLib.Matrix.realBlockSlice`.
* `PaperLib.Matrix.blockWeightedEuclideanNorm`, `PaperLib.Matrix.adaptedRealBlockNorm`,
  `PaperLib.Matrix.adaptedComplexBlockNorm`.

## Main results

* `PaperLib.Matrix.det_realBlockTwo`, `PaperLib.Matrix.isUnit_realBlockTwo_iff`,
  `PaperLib.Matrix.inv_realBlockTwo`, `PaperLib.Matrix.norm_realBlockTwo_mulVec`.
* `PaperLib.Matrix.realJordanBlockOne_mulVec_apply`, `PaperLib.Matrix.det_realJordanBlockOne`,
  `PaperLib.Matrix.isUnit_realJordanBlockOne_iff`, `PaperLib.Matrix.inv_realJordanBlockOne_eq_sum`,
  `PaperLib.Matrix.isUpperTriangular_inv_realJordanBlockOne`.
* `PaperLib.Matrix.realJordanBlockTwo_mulVec_pair`, `PaperLib.Matrix.det_realJordanBlockTwo`,
  `PaperLib.Matrix.isUnit_realJordanBlockTwo_iff`, `PaperLib.Matrix.realJordanBlockTwo_eq_add`,
  `PaperLib.Matrix.inv_realJordanBlockTwo_eq_sum`,
  `PaperLib.Matrix.blockTriangular_inv_realJordanBlockTwo`.
* `PaperLib.Matrix.det_realJordanBlockSpec_matrix`,
  `PaperLib.Matrix.abs_det_realJordanBlockSpec_matrix`,
  `PaperLib.Matrix.isUnit_realJordanBlockSpec_matrix_iff`, `PaperLib.Matrix.det_realBlockDiag`,
  `PaperLib.Matrix.isUnit_realBlockDiag_iff`, `PaperLib.Matrix.realBlockDiag_mulVec`,
  `PaperLib.Matrix.realBlockDiag_inv_mulVec`, `PaperLib.Matrix.realBlockDiag_inv_pow_mulVec`.
* `PaperLib.Matrix.adaptedRealBlockNorm_mulVec_le`,
  `PaperLib.Matrix.adaptedComplexBlockNorm_mulVec_le`,
  `PaperLib.Matrix.exists_adapted_contractive_norm_of_modulus_lt_one`,
  `PaperLib.Matrix.realJordanBlockSpec_inv_pow_norm_le`,
  `PaperLib.Matrix.tendsto_realJordanBlockSpec_inv_pow_mulVec_norm`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2012),
  doi:10.1017/cbo9781139020411.
* L. Perko, *Differential Equations and Dynamical Systems*, 3rd ed., Texts in Applied Mathematics
  7, Springer (2001), doi:10.1007/978-1-4613-0003-8.
* M. W. Hirsch, S. Smale, and R. L. Devaney, *Differential Equations, Dynamical Systems, and an
  Introduction to Chaos*, 3rd ed., Academic Press (2013), doi:10.1016/c2009-0-61160-0.
* Edita Pelantová, Tomáš Vávra, *On positional representation of integer vectors*,
  arXiv:2103.02599 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Matrix
open scoped Matrix Topology

namespace PaperLib.Matrix

/-! ### 1. Conformal `2 × 2` real blocks -/

section RealBlockTwo

/-- The `2 × 2` conformal real rotation-scaling block `[[a, b], [-b, a]]`. -/
def realBlockTwo {R : Type*} [Neg R] (a b : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then -b else a)

theorem realBlockTwo_def {R : Type*} [Neg R] (a b : R) :
    realBlockTwo a b =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then a else b) else (if j = 0 then -b else a) := by
  rfl

@[simp, grind =]
theorem realBlockTwo_apply {R : Type*} [Neg R] (a b : R) (i j : Fin 2) :
    realBlockTwo a b i j =
      if i = 0 then (if j = 0 then a else b) else (if j = 0 then -b else a) := by rfl

/-- Over an involutive-negation type, `realBlockTwo a b` equals
`Matrix.complexRealRotationBlock a (-b)`. -/
theorem realBlockTwo_eq_complexRealRotationBlock {R : Type*} [InvolutiveNeg R] (a b : R) :
    realBlockTwo a b = Matrix.complexRealRotationBlock a (-b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- First coordinate of `Matrix.realBlockTwo a b *ᵥ u`. -/
theorem realBlockTwo_mulVec_zero {R : Type*} [Ring R] (a b : R) (u : Fin 2 → R) :
    (realBlockTwo a b *ᵥ u) 0 = a * u 0 + b * u 1 := by
  rw [realBlockTwo_eq_complexRealRotationBlock, Matrix.complexRealRotationBlock_mulVec_zero,
    neg_mul, sub_neg_eq_add]

/-- Second coordinate of `Matrix.realBlockTwo a b *ᵥ u`. -/
theorem realBlockTwo_mulVec_one {R : Type*} [Ring R] (a b : R) (u : Fin 2 → R) :
    (realBlockTwo a b *ᵥ u) 1 = -b * u 0 + a * u 1 := by
  rw [realBlockTwo_eq_complexRealRotationBlock, Matrix.complexRealRotationBlock_mulVec_one]

/-- Determinant of `Matrix.realBlockTwo a b` over a commutative ring: `a ^ 2 + b ^ 2`. -/
@[simp]
theorem det_realBlockTwo {R : Type*} [CommRing R] (a b : R) :
    (realBlockTwo a b).det = a ^ 2 + b ^ 2 := by
  rw [realBlockTwo_eq_complexRealRotationBlock, Matrix.det_complexRealRotationBlock, neg_sq]

/-- Conjugation product `realBlockTwo a b * realBlockTwo a (-b) = (a ^ 2 + b ^ 2) • 1`. -/
theorem realBlockTwo_mul_conj {R : Type*} [CommRing R] (a b : R) :
    realBlockTwo a b * realBlockTwo a (-b) = (a ^ 2 + b ^ 2) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  rw [realBlockTwo_eq_complexRealRotationBlock, realBlockTwo_eq_complexRealRotationBlock]
  simpa [neg_sq] using Matrix.complexRealRotationBlock_mul_conj a (-b)

/-- Over a commutative ring, `Matrix.realBlockTwo a b` is a unit iff `a ^ 2 + b ^ 2` is. -/
theorem isUnit_realBlockTwo_iff {R : Type*} [CommRing R] (a b : R) :
    IsUnit (realBlockTwo a b) ↔ IsUnit (a ^ 2 + b ^ 2) := by
  rw [realBlockTwo_eq_complexRealRotationBlock, Matrix.isUnit_complexRealRotationBlock_iff, neg_sq]

/-- Explicit inverse of `Matrix.realBlockTwo a b` over a field when `a ^ 2 + b ^ 2 ≠ 0`. -/
theorem inv_realBlockTwo {K : Type*} [Field K] {a b : K} (h : a ^ 2 + b ^ 2 ≠ 0) :
    (realBlockTwo a b)⁻¹ = (a ^ 2 + b ^ 2)⁻¹ • realBlockTwo a (-b) := by
  rw [realBlockTwo_eq_complexRealRotationBlock,
    Matrix.inv_complexRealRotationBlock (by rwa [neg_sq]),
    realBlockTwo_eq_complexRealRotationBlock, neg_neg, neg_sq]

/-- Isotropic Euclidean scaling of `Matrix.realBlockTwo a b` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_realBlockTwo_mulVec (a b : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm
        (realBlockTwo a b *ᵥ WithLp.equiv 2 (Fin 2 → ℝ) u)‖ =
      Real.sqrt (a ^ 2 + b ^ 2) * ‖u‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (by positivity) |>.mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [WithLp.equiv_symm_apply, WithLp.equiv_apply, Real.norm_eq_abs, sq_abs,
    realBlockTwo_mulVec_zero, realBlockTwo_mulVec_one]
  ring

end RealBlockTwo

/-! ### 2. `1 × 1`-block Jordan blocks (`Matrix.realJordanBlockOne`) -/

section RealJordanBlockOne

/-- The `n × n` upper-triangular `1 × 1`-block Jordan matrix `lam • 1 + superdiagonalShift n`
over any semiring `R`, factored onto `Matrix.upperJordanBlock n lam`. -/
def realJordanBlockOne {R : Type*} [Semiring R] (lam : R) (n : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.upperJordanBlock n lam

/-- Definitional identification of `realJordanBlockOne lam n` with `Matrix.upperJordanBlock n lam`.
-/
theorem realJordanBlockOne_eq_upperJordanBlock {R : Type*} [Semiring R] (lam : R) (n : ℕ) :
    realJordanBlockOne lam n = Matrix.upperJordanBlock n lam := by rfl

theorem realJordanBlockOne_def {R : Type*} [Semiring R] (lam : R) (n : ℕ) :
    realJordanBlockOne lam n =
      lam • (1 : Matrix (Fin n) (Fin n) R) + TauCeti.superdiagonalShift n := by
  ext i j
  rw [realJordanBlockOne_eq_upperJordanBlock, Matrix.upperJordanBlock_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, TauCeti.superdiagonalShift_apply]
  split_ifs <;> simp_all

@[simp, grind =]
theorem realJordanBlockOne_apply {R : Type*} [Semiring R] (lam : R) (n : ℕ) (i j : Fin n) :
    realJordanBlockOne lam n i j =
      if i = j then lam else if (j : ℕ) = i + 1 then 1 else 0 := by
  rw [realJordanBlockOne_eq_upperJordanBlock, Matrix.upperJordanBlock_apply]

/-- Vector multiplication by `Matrix.realJordanBlockOne lam n`. -/
theorem realJordanBlockOne_mulVec_apply {R : Type*} [Semiring R] (lam : R) (n : ℕ)
    (x : Fin n → R) (i : Fin n) :
    (realJordanBlockOne lam n *ᵥ x) i =
      lam * x i + if h : i.val + 1 < n then x ⟨i.val + 1, h⟩ else 0 := by
  rw [realJordanBlockOne_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  congr 1; rw [Matrix.mulVec, dotProduct]
  by_cases hi : i.val + 1 < n
  · rw [dite_eq_left_of_eq_true (eq_true hi),
      Finset.sum_eq_single (⟨i.val + 1, hi⟩ : Fin n)]
    · simp [TauCeti.superdiagonalShift_apply]
    · intro j _ hj
      simp [TauCeti.superdiagonalShift_apply, show (j : ℕ) ≠ i.val +
          1 from fun hv ↦ hj (Fin.ext hv)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rw [dite_eq_right_of_eq_false (eq_false hi)]
    exact Finset.sum_eq_zero fun j _ ↦ by
      simp [TauCeti.superdiagonalShift_apply, show (j : ℕ) ≠ i.val +
          1 from fun hv ↦ hi (hv ▸ j.isLt)]

/-- Every `Matrix.realJordanBlockOne lam n` is upper triangular. -/
theorem isUpperTriangular_realJordanBlockOne {R : Type*} [Semiring R] (lam : R) (n : ℕ) :
    (realJordanBlockOne lam n).IsUpperTriangular :=
  Matrix.upperJordanBlock_isUpperTriangular n lam

/-- Determinant of `Matrix.realJordanBlockOne lam n` over a commutative ring: `lam ^ n`. -/
@[simp]
theorem det_realJordanBlockOne {R : Type*} [CommRing R] (lam : R) (n : ℕ) :
    (realJordanBlockOne lam n).det = lam ^ n := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_realJordanBlockOne lam n)]
  simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Over a commutative ring, `Matrix.realJordanBlockOne lam n` is a unit iff `lam ^ n` is. -/
theorem isUnit_realJordanBlockOne_iff {R : Type*} [CommRing R] (lam : R) (n : ℕ) :
    IsUnit (realJordanBlockOne lam n) ↔ IsUnit (lam ^ n) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_realJordanBlockOne]

/-- Truncated Neumann-series inverse of `Matrix.realJordanBlockOne lam n` over a field when
`lam ≠ 0`. -/
theorem inv_realJordanBlockOne_eq_sum {K : Type*} [Field K] {lam : K} (hlam : lam ≠ 0) (n : ℕ) :
    (realJordanBlockOne lam n)⁻¹ =
      lam⁻¹ • ∑ j ∈ Finset.range n,
        (-(lam⁻¹ • (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) K))) ^ j := by
  let N : Matrix (Fin n) (Fin n) K := TauCeti.superdiagonalShift n
  let X : Matrix (Fin n) (Fin n) K := -(lam⁻¹ • N)
  have hX_pow : X ^ n = 0 := by
    rw [show X = (-lam⁻¹) • N from by simp [X], PaperLib.Matrix.smul_superdiagonalShift_pow,
      PaperLib.Matrix.superdiagonalShift_pow_self_eq_zero, smul_zero]
  have hfac : realJordanBlockOne lam n = lam • (1 - X) := by
    dsimp [X]
    rw [realJordanBlockOne_def, sub_neg_eq_add, smul_add, smul_smul, mul_inv_cancel₀ hlam, one_smul]
  refine Matrix.inv_eq_right_inv ?_
  rw [hfac, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hlam, one_smul,
    mul_neg_geom_sum, hX_pow, sub_zero]

/-- The inverse of an invertible `Matrix.realJordanBlockOne lam n` over a field is upper
triangular. -/
theorem isUpperTriangular_inv_realJordanBlockOne {K : Type*} [Field K] {lam : K} (hlam : lam ≠ 0)
    (n : ℕ) : ((realJordanBlockOne lam n)⁻¹).IsUpperTriangular := by
  rw [inv_realJordanBlockOne_eq_sum hlam n]
  have htri :
      (-(lam⁻¹ • (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) K))).IsUpperTriangular :=
    fun i j hij ↦ by
      have : (j : ℕ) < i.val := hij
      simp [TauCeti.superdiagonalShift_apply, show (j : ℕ) ≠ i.val + 1 by omega]
  intro i j hij
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [Finset.sum_eq_zero (fun k _ ↦ (htri.pow k) hij), mul_zero]

end RealJordanBlockOne

/-! ### 3. `2 × 2`-block real Jordan blocks (`Matrix.realJordanBlockTwo`) -/

section RealJordanBlockTwo

/-- Extract the `p`-th coordinate pair `(x_{2p}, x_{2p+1})` from `x : Fin (2 * l) → R`. -/
def pairSlice {R : Type*} (l : ℕ) (x : Fin (2 * l) → R) (p : Fin l) : Fin 2 → R :=
  fun r ↦ x ⟨2 * p.val + r.val, by omega⟩

theorem pairSlice_def {R : Type*} (l : ℕ) (x : Fin (2 * l) → R) (p : Fin l) :
    pairSlice l x p = fun r ↦ x ⟨2 * p.val + r.val, by omega⟩ := by rfl

@[simp, grind =]
theorem pairSlice_apply {R : Type*} (l : ℕ) (x : Fin (2 * l) → R) (p : Fin l) (r : Fin 2) :
    pairSlice l x p r = x ⟨2 * p.val + r.val, by omega⟩ := by rfl

/-- The `2 * l × 2 * l` real Jordan block corresponding to `a ± i b` with `l` diagonal `2 × 2`
blocks `realBlockTwo a b` and `l - 1` superdiagonal `2 × 2` identity blocks, factored onto
`Matrix.complexRealJordanBlock l a (-b)`. -/
def realJordanBlockTwo {R : Type*} [Ring R] (a b : R) (l : ℕ) :
    Matrix (Fin (2 * l)) (Fin (2 * l)) R :=
  Matrix.complexRealJordanBlock l a (-b)

/-- Definitional identification of `realJordanBlockTwo a b l` with
`Matrix.complexRealJordanBlock l a (-b)`. -/
theorem realJordanBlockTwo_eq_complexRealJordanBlock {R : Type*} [Ring R] (a b : R) (l : ℕ) :
    realJordanBlockTwo a b l = Matrix.complexRealJordanBlock l a (-b) := by rfl

theorem realJordanBlockTwo_def {R : Type*} [Ring R] (a b : R) (l : ℕ) :
    realJordanBlockTwo a b l =
      Matrix.of fun i j ↦
        if i.val / 2 = j.val / 2 then
          realBlockTwo a b ⟨i.val % 2, Nat.mod_lt i.val (by decide)⟩
            ⟨j.val % 2, Nat.mod_lt j.val (by decide)⟩
        else if j.val / 2 = i.val / 2 + 1 ∧ i.val % 2 = j.val % 2 then 1
        else 0 := by
  ext i j
  rw [realJordanBlockTwo_eq_complexRealJordanBlock, Matrix.complexRealJordanBlock_apply,
    Matrix.of_apply]
  split_ifs
  all_goals first | rfl | (exfalso; omega) | rw [realBlockTwo_eq_complexRealRotationBlock]

@[simp, grind =]
theorem realJordanBlockTwo_apply {R : Type*} [Ring R] (a b : R) (l : ℕ) (i j : Fin (2 * l)) :
    realJordanBlockTwo a b l i j =
      if i.val / 2 = j.val / 2 then
        realBlockTwo a b ⟨i.val % 2, Nat.mod_lt i.val (by decide)⟩
          ⟨j.val % 2, Nat.mod_lt j.val (by decide)⟩
      else if j.val / 2 = i.val / 2 + 1 ∧ i.val % 2 = j.val % 2 then 1
      else 0 := by
  rw [realJordanBlockTwo_def, Matrix.of_apply]

private def pairEquiv (l : ℕ) : Fin l × Fin 2 ≃ Fin (2 * l) where
  toFun pr := ⟨2 * pr.1.val + pr.2.val, by omega⟩
  invFun i := (⟨i.val / 2, by omega⟩, ⟨i.val % 2, Nat.mod_lt i.val (by decide)⟩)
  left_inv pr := by ext <;> simp <;> omega
  right_inv i := by ext; simp; omega

private lemma pairEquiv_apply (l : ℕ) (p : Fin l) (r : Fin 2) :
    pairEquiv l (p, r) = ⟨2 * p.val + r.val, by omega⟩ := by rfl

private lemma realJordanBlockTwo_pairEquiv {R : Type*} [Ring R] (a b : R) (l : ℕ)
    (p q : Fin l) (r c : Fin 2) :
    realJordanBlockTwo a b l (pairEquiv l (p, r)) (pairEquiv l (q, c)) =
      if p = q then realBlockTwo a b r c
      else if q.val = p.val + 1 ∧ r = c then 1 else 0 := by
  simp only [realJordanBlockTwo_apply, pairEquiv_apply, Fin.ext_iff,
    show (2 * p.val + r.val) / 2 = p.val by omega, show (2 * q.val + c.val) / 2 = q.val by omega,
    show (2 * p.val + r.val) % 2 = r.val by omega, show (2 * q.val + c.val) % 2 = c.val by omega]

/-- Pair-slice action of `Matrix.realJordanBlockTwo a b l` on vectors `x : Fin (2 * l) → R`. -/
theorem realJordanBlockTwo_mulVec_pair {R : Type*} [Ring R] (a b : R) (l : ℕ)
    (x : Fin (2 * l) → R) (p : Fin l) :
    pairSlice l (realJordanBlockTwo a b l *ᵥ x) p =
      realBlockTwo a b *ᵥ pairSlice l x p +
        if h : p.val + 1 < l then pairSlice l x ⟨p.val + 1, h⟩ else 0 := by
  ext r
  rw [pairSlice_apply, Matrix.mulVec, dotProduct]
  change ∑ j, realJordanBlockTwo a b l (pairEquiv l (p, r)) j * x j = _
  rw [← (pairEquiv l).sum_comp, Fintype.sum_prod_type]
  simp_rw [realJordanBlockTwo_pairEquiv, pairEquiv_apply]
  have hcol : ∀ q : Fin l,
      (∑ c : Fin 2, (if p = q then realBlockTwo a b r c
        else if q.val = p.val + 1 ∧ r = c then 1 else 0) * x ⟨2 * q.val + c.val, by omega⟩) =
        if p = q then (realBlockTwo a b *ᵥ pairSlice l x p) r
        else if q.val = p.val + 1 then pairSlice l x q r else 0 := fun q ↦ by
    by_cases hpq : p = q
    · subst hpq; simp [Matrix.mulVec, dotProduct]
    · by_cases hq1 : q.val = p.val + 1
      · simp [hpq, hq1]
      · simp [hpq, hq1]
  simp_rw [hcol]
  by_cases hp : p.val + 1 < l
  · let p1 : Fin l := ⟨p.val + 1, hp⟩
    have hp1 : p1 ≠ p := fun h ↦ by have := congrArg Fin.val h; dsimp [p1] at this; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hp1, Finset.mem_univ p1⟩),
      Finset.sum_eq_zero, add_zero]
    · simp [hp, p1, hp1.symm]
    · intro q hq
      have h1 := (Finset.mem_erase.mp hq).1
      have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
      simp [h2.symm, show q.val ≠ p.val + 1 from fun hv ↦ h1 (Fin.ext hv)]
  · rw [Finset.sum_eq_single p]
    · simp [hp]
    · intro q _ hqp
      simp [hqp.symm, show q.val ≠ p.val + 1 from fun hv ↦ hp (hv ▸ q.isLt)]
    · exact fun h ↦ absurd (Finset.mem_univ p) h

/-- `Matrix.realJordanBlockTwo a b l` is block upper triangular with respect to `i ↦ i.1 / 2`. -/
theorem blockTriangular_realJordanBlockTwo {R : Type*} [Ring R] (a b : R) (l : ℕ) :
    (realJordanBlockTwo a b l).BlockTriangular
      (fun i : Fin (2 * l) ↦ (⟨i.val / 2, by omega⟩ : Fin l)) := by
  rw [realJordanBlockTwo_eq_complexRealJordanBlock]
  exact Matrix.blockTriangular_complexRealJordanBlock l a (-b)

/-- Determinant of `Matrix.realJordanBlockTwo a b l` over a commutative ring:
`(a ^ 2 + b ^ 2) ^ l`. -/
@[simp]
theorem det_realJordanBlockTwo {R : Type*} [CommRing R] (a b : R) (l : ℕ) :
    (realJordanBlockTwo a b l).det = (a ^ 2 + b ^ 2) ^ l := by
  rw [realJordanBlockTwo_eq_complexRealJordanBlock, Matrix.det_complexRealJordanBlock, neg_sq]

/-- Over a commutative ring, `Matrix.realJordanBlockTwo a b l` is a unit iff
`(a ^ 2 + b ^ 2) ^ l` is. -/
theorem isUnit_realJordanBlockTwo_iff {R : Type*} [CommRing R] (a b : R) (l : ℕ) :
    IsUnit (realJordanBlockTwo a b l) ↔ IsUnit ((a ^ 2 + b ^ 2) ^ l) := by
  rw [realJordanBlockTwo_eq_complexRealJordanBlock, Matrix.isUnit_complexRealJordanBlock_iff,
    neg_sq]

/-- Block-diagonal `2 * l × 2 * l` matrix with `realBlockTwo a b` on each `2 × 2` block. -/
def blockDiagTwo {R : Type*} [Ring R] (a b : R) (l : ℕ) :
    Matrix (Fin (2 * l)) (Fin (2 * l)) R :=
  Matrix.of fun i j ↦
    if i.val / 2 = j.val / 2 then
      realBlockTwo a b ⟨i.val % 2, Nat.mod_lt i.val (by decide)⟩
        ⟨j.val % 2, Nat.mod_lt j.val (by decide)⟩
    else 0

theorem blockDiagTwo_def {R : Type*} [Ring R] (a b : R) (l : ℕ) :
    blockDiagTwo a b l =
      Matrix.of fun i j ↦
        if i.val / 2 = j.val / 2 then
          realBlockTwo a b ⟨i.val % 2, Nat.mod_lt i.val (by decide)⟩
            ⟨j.val % 2, Nat.mod_lt j.val (by decide)⟩
        else 0 := by rfl

@[simp, grind =]
theorem blockDiagTwo_apply {R : Type*} [Ring R] (a b : R) (l : ℕ) (i j : Fin (2 * l)) :
    blockDiagTwo a b l i j =
      if i.val / 2 = j.val / 2 then
        realBlockTwo a b ⟨i.val % 2, Nat.mod_lt i.val (by decide)⟩
          ⟨j.val % 2, Nat.mod_lt j.val (by decide)⟩
      else 0 := by rfl

/-- Superdiagonal `2 × 2`-block identity shift matrix of size `2 * l × 2 * l`. -/
def superdiagonalBlockShiftTwo {R : Type*} [Zero R] [One R] (l : ℕ) :
    Matrix (Fin (2 * l)) (Fin (2 * l)) R :=
  Matrix.of fun i j ↦ if j.val / 2 = i.val / 2 + 1 ∧ i.val % 2 = j.val % 2 then 1 else 0

theorem superdiagonalBlockShiftTwo_def {R : Type*} [Zero R] [One R] (l : ℕ) :
    superdiagonalBlockShiftTwo l =
      Matrix.of fun i j ↦
        if j.val / 2 = i.val / 2 + 1 ∧ i.val % 2 = j.val % 2 then (1 : R) else 0 := by rfl

@[simp, grind =]
theorem superdiagonalBlockShiftTwo_apply {R : Type*} [Zero R] [One R] (l : ℕ)
    (i j : Fin (2 * l)) :
    (superdiagonalBlockShiftTwo l : Matrix (Fin (2 * l)) (Fin (2 * l)) R) i j =
      if j.val / 2 = i.val / 2 + 1 ∧ i.val % 2 = j.val % 2 then 1 else 0 := by rfl

/-- Additive decomposition `realJordanBlockTwo a b l = blockDiagTwo a b l +
superdiagonalBlockShiftTwo l`. -/
theorem realJordanBlockTwo_eq_add {R : Type*} [Ring R] (a b : R) (l : ℕ) :
    realJordanBlockTwo a b l = blockDiagTwo a b l + superdiagonalBlockShiftTwo l := by
  ext i j
  rw [Matrix.add_apply, realJordanBlockTwo_apply, blockDiagTwo_apply,
    superdiagonalBlockShiftTwo_apply]
  by_cases h : i.val / 2 = j.val / 2
  · simp [h]
  · simp [h]

private lemma blockDiagTwo_pairEquiv {R : Type*} [Ring R] (a b : R) (l : ℕ) (p q : Fin l)
    (r c : Fin 2) :
    blockDiagTwo a b l (pairEquiv l (p, r)) (pairEquiv l (q, c)) =
      if p = q then realBlockTwo a b r c else 0 := by
  simp only [blockDiagTwo_apply, pairEquiv_apply, Fin.ext_iff,
    show (2 * p.val + r.val) / 2 = p.val by omega, show (2 * q.val + c.val) / 2 = q.val by omega,
    show (2 * p.val + r.val) % 2 = r.val by omega, show (2 * q.val + c.val) % 2 = c.val by omega]

private lemma shiftTwo_pairEquiv {R : Type*} [Zero R] [One R] (l : ℕ) (p q : Fin l)
    (r c : Fin 2) :
    (superdiagonalBlockShiftTwo l : Matrix (Fin (2 * l)) (Fin (2 * l)) R)
        (pairEquiv l (p, r)) (pairEquiv l (q, c)) =
      if q.val = p.val + 1 ∧ r = c then 1 else 0 := by
  simp only [superdiagonalBlockShiftTwo_apply, pairEquiv_apply, Fin.ext_iff,
    show (2 * p.val + r.val) / 2 = p.val by omega, show (2 * q.val + c.val) / 2 = q.val by omega,
    show (2 * p.val + r.val) % 2 = r.val by omega, show (2 * q.val + c.val) % 2 = c.val by omega]

/-- `Matrix.blockDiagTwo a b l` and `Matrix.superdiagonalBlockShiftTwo l` commute over any ring. -/
theorem commute_blockDiagTwo_superdiagonalBlockShiftTwo {R : Type*} [Ring R] (a b : R) (l : ℕ) :
    Commute (blockDiagTwo a b l) (superdiagonalBlockShiftTwo l) := by
  ext i j
  obtain ⟨⟨p, r⟩, rfl⟩ := (pairEquiv l).surjective i
  obtain ⟨⟨q, c⟩, rfl⟩ := (pairEquiv l).surjective j
  rw [Matrix.mul_apply, Matrix.mul_apply, ← (pairEquiv l).sum_comp, Fintype.sum_prod_type]
  conv_rhs => rw [← (pairEquiv l).sum_comp, Fintype.sum_prod_type]
  simp_rw [blockDiagTwo_pairEquiv, shiftTwo_pairEquiv]
  rw [Finset.sum_eq_single p _ (fun h ↦ absurd (Finset.mem_univ p) h)]
  · rw [Finset.sum_eq_single q _ (fun h ↦ absurd (Finset.mem_univ q) h)]
    · by_cases h : q.val = p.val + 1
      · fin_cases r <;> fin_cases c <;> simp [h]
      · simp [h]
    · intro k _ hkq; simp [hkq]
  · intro k _ hkp; simp [hkp.symm]

private lemma superdiagonalBlockShiftTwo_pow_apply {R : Type*} [Semiring R] (l k : ℕ)
    (i j : Fin (2 * l)) :
    ((superdiagonalBlockShiftTwo l : Matrix (Fin (2 * l)) (Fin (2 * l)) R) ^ k) i j =
      if j.val / 2 = i.val / 2 + k ∧ i.val % 2 = j.val % 2 then 1 else 0 := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Nat.add_zero]
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.one_apply_ne h,
        show ¬ (j.val / 2 = i.val / 2 ∧ i.val % 2 = j.val % 2) from
          fun ⟨_h1, _h2⟩ ↦ h (Fin.ext (by omega))]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases hcond : j.val / 2 = i.val / 2 + (k + 1) ∧ i.val % 2 = j.val % 2
    · let m : Fin (2 * l) := ⟨2 * (i.val / 2 + k) + i.val % 2, by omega⟩
      have hm_div : (m : ℕ) / 2 = i.val / 2 + k := by dsimp [m]; omega
      have hm_mod : (m : ℕ) % 2 = i.val % 2 := by dsimp [m]; omega
      simp only [hcond, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single m]
      · rw [ih i m, superdiagonalBlockShiftTwo_apply, hm_div, hm_mod]
        simp [hcond.1, hcond.2, show i.val / 2 + (k + 1) = i.val / 2 + k + 1 by omega]
      · intro r _ hrm
        rw [ih i r, superdiagonalBlockShiftTwo_apply]
        split_ifs with h1 h2
        · exfalso; apply hrm; ext; dsimp [m]; omega
        · simp
        · simp
        · simp
      · exact fun hmem ↦ absurd (Finset.mem_univ m) hmem
    · simp only [hcond, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [ih i r, superdiagonalBlockShiftTwo_apply]
      split_ifs with h1 h2
      · exfalso; exact hcond ⟨by omega, by omega⟩
      · simp
      · simp
      · simp

/-- The `l`-th power of `Matrix.superdiagonalBlockShiftTwo l` vanishes. -/
theorem superdiagonalBlockShiftTwo_pow_eq_zero {R : Type*} [Semiring R] (l : ℕ) :
    (superdiagonalBlockShiftTwo l : Matrix (Fin (2 * l)) (Fin (2 * l)) R) ^ l = 0 := by
  ext i j; rw [superdiagonalBlockShiftTwo_pow_apply, Matrix.zero_apply, ite_eq_right_iff]
  intro h; omega

private lemma blockDiagTwo_mul_conj {R : Type*} [CommRing R] (a b : R) (l : ℕ) :
    blockDiagTwo a b l * blockDiagTwo a (-b) l =
      (a ^ 2 + b ^ 2) • (1 : Matrix (Fin (2 * l)) (Fin (2 * l)) R) := by
  ext i j
  obtain ⟨⟨p, r⟩, rfl⟩ := (pairEquiv l).surjective i
  obtain ⟨⟨q, c⟩, rfl⟩ := (pairEquiv l).surjective j
  rw [Matrix.mul_apply, ← (pairEquiv l).sum_comp, Fintype.sum_prod_type]
  simp_rw [blockDiagTwo_pairEquiv]
  rw [Finset.sum_eq_single p _ (fun h ↦ absurd (Finset.mem_univ p) h)]
  · by_cases hpq : p = q
    · subst hpq
      have hm := congrFun (congrFun (realBlockTwo_mul_conj a b) r) c
      rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hm
      simpa only [ite_true, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
        (pairEquiv l).injective.eq_iff, Prod.mk.injEq, true_and] using hm
    · simp [hpq, Matrix.one_apply_ne (by simp [hpq] : pairEquiv l (p, r) ≠ pairEquiv l (q, c))]
  · intro k _ hkp; simp [hkp.symm]

/-- Truncated Neumann-series inverse of `Matrix.realJordanBlockTwo a b l` over a field when
`a ^ 2 + b ^ 2 ≠ 0`. -/
theorem inv_realJordanBlockTwo_eq_sum {K : Type*} [Field K] {a b : K} (hab : a ^ 2 + b ^ 2 ≠ 0)
    (l : ℕ) :
    (realJordanBlockTwo a b l)⁻¹ =
      ((a ^ 2 + b ^ 2)⁻¹ • blockDiagTwo a (-b) l) *
        ∑ j ∈ Finset.range l,
          (-(((a ^ 2 + b ^ 2)⁻¹ • blockDiagTwo a (-b) l) * superdiagonalBlockShiftTwo l)) ^ j := by
  let D : Matrix (Fin (2 * l)) (Fin (2 * l)) K := blockDiagTwo a b l
  let Dinv : Matrix (Fin (2 * l)) (Fin (2 * l)) K := (a ^ 2 + b ^ 2)⁻¹ • blockDiagTwo a (-b) l
  let N : Matrix (Fin (2 * l)) (Fin (2 * l)) K := superdiagonalBlockShiftTwo l
  have hDDinv : D * Dinv = 1 := by
    dsimp [D, Dinv]
    rw [Matrix.mul_smul, blockDiagTwo_mul_conj, smul_smul, inv_mul_cancel₀ hab, one_smul]
  have hcomm : Commute Dinv N :=
    (commute_blockDiagTwo_superdiagonalBlockShiftTwo a (-b) l).smul_left _
  let X : Matrix (Fin (2 * l)) (Fin (2 * l)) K := -(Dinv * N)
  have hX_pow : X ^ l = 0 := by
    have hpow : X ^ l = (-1 : K) ^ l • (Dinv ^ l * N ^ l) := by
      dsimp [X]
      rw [← neg_one_smul K (Dinv * N), smul_pow, hcomm.mul_pow]
    rw [hpow, superdiagonalBlockShiftTwo_pow_eq_zero, Matrix.mul_zero, smul_zero]
  refine Matrix.inv_eq_right_inv ?_
  calc realJordanBlockTwo a b l * (Dinv * ∑ j ∈ Finset.range l, X ^ j)
      = (D + N) * Dinv * ∑ j ∈ Finset.range l, X ^ j := by
        rw [realJordanBlockTwo_eq_add, Matrix.mul_assoc]
    _ = (D * Dinv + N * Dinv) * ∑ j ∈ Finset.range l, X ^ j := by rw [Matrix.add_mul]
    _ = (1 - X) * ∑ j ∈ Finset.range l, X ^ j := by
        rw [hDDinv, ← hcomm.eq]; dsimp [X]; rw [sub_neg_eq_add]
    _ = 1 := by rw [mul_neg_geom_sum, hX_pow, sub_zero]

/-- The inverse of an invertible `Matrix.realJordanBlockTwo a b l` over a field is block upper
triangular with respect to `i ↦ i.1 / 2`. -/
theorem blockTriangular_inv_realJordanBlockTwo {K : Type*} [Field K] {a b : K}
    (hab : a ^ 2 + b ^ 2 ≠ 0) (l : ℕ) :
    ((realJordanBlockTwo a b l)⁻¹).BlockTriangular
      (fun i : Fin (2 * l) ↦ (⟨i.val / 2, by omega⟩ : Fin l)) := by
  have hdet : IsUnit (realJordanBlockTwo a b l).det := by
    rw [det_realJordanBlockTwo]; exact (pow_ne_zero l hab).isUnit
  have _ : Invertible (realJordanBlockTwo a b l) := Matrix.invertibleOfIsUnitDet _ hdet
  exact Matrix.blockTriangular_inv_of_blockTriangular (blockTriangular_realJordanBlockTwo a b l)

end RealJordanBlockTwo

/-! ### 4. Block specifications and block-diagonal real Jordan matrices -/

section RealJordanBlockSpecAndDiag

/-- Specification of a real Jordan block over `ℝ`: either a real `1 × 1`-block Jordan block
`J_{size}(lam)` or a complex-conjugate `2 × 2`-block real Jordan block `J_{2 * pairs}(a + i b)`. -/
inductive RealJordanBlockSpec : Type
  | real (lam : ℝ) (size : ℕ)
  | complex (a b : ℝ) (pairs : ℕ)

namespace RealJordanBlockSpec

/-- Matrix dimension of a `RealJordanBlockSpec`: `size` for `.real`, `2 * pairs` for `.complex`. -/
@[expose] def dim : RealJordanBlockSpec → ℕ
  | .real _ n => n
  | .complex _ _ l => 2 * l

@[simp, grind =] theorem dim_real (lam : ℝ) (n : ℕ) : (real lam n).dim = n := rfl

@[simp, grind =] theorem dim_complex (a b : ℝ) (l : ℕ) : (complex a b l).dim = 2 * l := rfl

/-- Number of elementary (`1 × 1` or `2 × 2`) diagonal subblocks in a `RealJordanBlockSpec`. -/
def blockCount : RealJordanBlockSpec → ℕ
  | .real _ n => n
  | .complex _ _ l => l

@[simp, grind =] theorem blockCount_real (lam : ℝ) (n : ℕ) : (real lam n).blockCount = n := by rfl

@[simp, grind =] theorem blockCount_complex (a b : ℝ) (l : ℕ) :
    (complex a b l).blockCount = l := by rfl

/-- Spectral modulus of a `RealJordanBlockSpec`: `|lam|` for `.real`, `√(a ^ 2 + b ^ 2)` for
`.complex`. -/
noncomputable def modulus : RealJordanBlockSpec → ℝ
  | .real lam _ => |lam|
  | .complex a b _ => Real.sqrt (a ^ 2 + b ^ 2)

@[simp, grind =] theorem modulus_real (lam : ℝ) (n : ℕ) : (real lam n).modulus = |lam| := by rfl

@[simp, grind =] theorem modulus_complex (a b : ℝ) (l : ℕ) :
    (complex a b l).modulus = Real.sqrt (a ^ 2 + b ^ 2) := by rfl

/-- Nonnegativity of `RealJordanBlockSpec.modulus`. -/
theorem modulus_nonneg (spec : RealJordanBlockSpec) : 0 ≤ spec.modulus := by
  cases spec with
  | real lam _ => exact abs_nonneg lam
  | complex a b _ => exact Real.sqrt_nonneg _

/-- Real matrix realized by a `RealJordanBlockSpec`. -/
def matrix : (spec : RealJordanBlockSpec) → Matrix (Fin spec.dim) (Fin spec.dim) ℝ
  | .real lam n => realJordanBlockOne lam n
  | .complex a b l => realJordanBlockTwo a b l

@[simp, grind =] theorem matrix_real (lam : ℝ) (n : ℕ) :
    (real lam n).matrix = realJordanBlockOne lam n := by rfl

@[simp, grind =] theorem matrix_complex (a b : ℝ) (l : ℕ) :
    (complex a b l).matrix = realJordanBlockTwo a b l := by rfl

/-- Well-formedness predicate for a `RealJordanBlockSpec`: `0 < dim` and `b ≠ 0` for `.complex`. -/
def IsWellFormed : RealJordanBlockSpec → Prop
  | .real _ n => 0 < n
  | .complex _ b l => 0 < l ∧ b ≠ 0

@[simp, grind =] theorem isWellFormed_real_iff (lam : ℝ) (n : ℕ) :
    (real lam n).IsWellFormed ↔ 0 < n := by rfl

@[simp, grind =] theorem isWellFormed_complex_iff (a b : ℝ) (l : ℕ) :
    (complex a b l).IsWellFormed ↔ 0 < l ∧ b ≠ 0 := by rfl

/-- Every well-formed `RealJordanBlockSpec` has positive dimension. -/
theorem IsWellFormed.dim_pos {spec : RealJordanBlockSpec} (h : spec.IsWellFormed) : 0 < spec.dim :=
  by cases spec with | real _ n => exact h | complex _ _ l => exact Nat.mul_pos (by decide) h.1

/-- Every well-formed `RealJordanBlockSpec` has positive block count. -/
theorem IsWellFormed.blockCount_pos {spec : RealJordanBlockSpec} (h : spec.IsWellFormed) :
    0 < spec.blockCount := by
  cases spec with | real _ n => exact h | complex _ _ l => exact h.1

end RealJordanBlockSpec

/-- Determinant of `spec.matrix` for `spec : RealJordanBlockSpec`. -/
theorem det_realJordanBlockSpec_matrix (spec : RealJordanBlockSpec) :
    spec.matrix.det =
      match spec with
      | .real lam n => lam ^ n
      | .complex a b l => (a ^ 2 + b ^ 2) ^ l := by
  cases spec with
  | real lam n => exact det_realJordanBlockOne lam n
  | complex a b l => exact det_realJordanBlockTwo a b l

/-- Modulus of the determinant of `spec.matrix`: `|spec.matrix.det| = spec.modulus ^ spec.dim`. -/
theorem abs_det_realJordanBlockSpec_matrix (spec : RealJordanBlockSpec) :
    |spec.matrix.det| = spec.modulus ^ spec.dim := by
  cases spec with
  | real lam n =>
    change |(realJordanBlockOne lam n).det| = |lam| ^ n
    rw [det_realJordanBlockOne, abs_pow]
  | complex a b l =>
    have hnn : 0 ≤ a ^ 2 + b ^ 2 := by positivity
    change |(realJordanBlockTwo a b l).det| = Real.sqrt (a ^ 2 + b ^ 2) ^ (2 * l)
    rw [det_realJordanBlockTwo, abs_of_nonneg (pow_nonneg hnn l), pow_mul, Real.sq_sqrt hnn]

/-- Invertibility criterion for `spec.matrix`: unit iff `spec.dim = 0 ∨ 0 < spec.modulus`. -/
theorem isUnit_realJordanBlockSpec_matrix_iff (spec : RealJordanBlockSpec) :
    IsUnit spec.matrix ↔ spec.dim = 0 ∨ 0 < spec.modulus := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← abs_ne_zero,
    abs_det_realJordanBlockSpec_matrix]
  by_cases hdim : spec.dim = 0
  · simp [hdim]
  · simp [hdim, spec.modulus_nonneg.lt_iff_ne']

/-- When `1 < spec.modulus`, `spec.matrix` is a unit. -/
theorem isUnit_realJordanBlockSpec_matrix_of_one_lt_modulus {spec : RealJordanBlockSpec}
    (h : 1 < spec.modulus) : IsUnit spec.matrix :=
  (isUnit_realJordanBlockSpec_matrix_iff spec).mpr (Or.inr (zero_lt_one.trans h))

/-- Block-diagonal real Jordan matrix `⨁ k, (blocks k).matrix` reindexed onto
`Fin (∑ k, (blocks k).dim)` via `finSigmaFinEquiv`, factored onto `Matrix.sigmaBlockDiag`. -/
def realBlockDiag {s : ℕ} (blocks : Fin s → RealJordanBlockSpec) :
    Matrix (Fin (∑ k, (blocks k).dim)) (Fin (∑ k, (blocks k).dim)) ℝ :=
  Matrix.sigmaBlockDiag (fun k ↦ (blocks k).dim) rfl (fun k ↦ (blocks k).matrix)

/-- Definitional identification of `realBlockDiag blocks` with `Matrix.sigmaBlockDiag`. -/
theorem realBlockDiag_eq_sigmaBlockDiag {s : ℕ} (blocks : Fin s → RealJordanBlockSpec) :
    realBlockDiag blocks =
      Matrix.sigmaBlockDiag (fun k ↦ (blocks k).dim) rfl (fun k ↦ (blocks k).matrix) := by rfl

theorem realBlockDiag_def {s : ℕ} (blocks : Fin s → RealJordanBlockSpec) :
    realBlockDiag blocks =
      Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv
        (Matrix.blockDiagonal' fun k ↦ (blocks k).matrix) := by
  ext i j
  rw [realBlockDiag_eq_sigmaBlockDiag, Matrix.sigmaBlockDiag_def]
  simp

@[simp, grind =]
theorem realBlockDiag_apply_equiv_self {s : ℕ} (blocks : Fin s → RealJordanBlockSpec)
    (k : Fin s) (i j : Fin (blocks k).dim) :
    realBlockDiag blocks (finSigmaFinEquiv ⟨k, i⟩) (finSigmaFinEquiv ⟨k, j⟩) =
      (blocks k).matrix i j := by
  rw [realBlockDiag_eq_sigmaBlockDiag]
  simpa using Matrix.sigmaBlockDiag_apply_same (fun k ↦ (blocks k).dim) rfl
    (fun k ↦ (blocks k).matrix) k i j

/-- Off-diagonal-block vanishing of `Matrix.realBlockDiag` under `finSigmaFinEquiv`. -/
theorem realBlockDiag_apply_equiv_ne {s : ℕ} (blocks : Fin s → RealJordanBlockSpec)
    {k₁ k₂ : Fin s} (hk : k₁ ≠ k₂) (i : Fin (blocks k₁).dim) (j : Fin (blocks k₂).dim) :
    realBlockDiag blocks (finSigmaFinEquiv ⟨k₁, i⟩) (finSigmaFinEquiv ⟨k₂, j⟩) = 0 := by
  rw [realBlockDiag_eq_sigmaBlockDiag]
  simpa using Matrix.sigmaBlockDiag_apply_ne (fun k ↦ (blocks k).dim) rfl
    (fun k ↦ (blocks k).matrix) hk i j

/-- Extract the `k`-th block slice of a vector `x : Fin (∑ j, (blocks j).dim) → ℝ`. -/
def realBlockSlice {s : ℕ} (blocks : Fin s → RealJordanBlockSpec)
    (x : Fin (∑ k, (blocks k).dim) → ℝ) (k : Fin s) : Fin (blocks k).dim → ℝ :=
  fun i ↦ x (finSigmaFinEquiv ⟨k, i⟩)

theorem realBlockSlice_def {s : ℕ} (blocks : Fin s → RealJordanBlockSpec)
    (x : Fin (∑ k, (blocks k).dim) → ℝ) (k : Fin s) :
    realBlockSlice blocks x k = fun i ↦ x (finSigmaFinEquiv ⟨k, i⟩) := by rfl

@[simp, grind =]
theorem realBlockSlice_apply {s : ℕ} (blocks : Fin s → RealJordanBlockSpec)
    (x : Fin (∑ k, (blocks k).dim) → ℝ) (k : Fin s) (i : Fin (blocks k).dim) :
    realBlockSlice blocks x k i = x (finSigmaFinEquiv ⟨k, i⟩) := by rfl

/-- Determinant of `Matrix.realBlockDiag blocks`: product of block determinants. -/
@[simp]
theorem det_realBlockDiag {s : ℕ} (blocks : Fin s → RealJordanBlockSpec) :
    (realBlockDiag blocks).det = ∏ k : Fin s, (blocks k).matrix.det := by
  let B := fun k : Fin s ↦ (blocks k).matrix
  rw [realBlockDiag_def, Matrix.det_reindex_self,
    (Matrix.blockTriangular_blockDiagonal' B).det_fintype]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  let e_k : Fin (blocks k).dim ≃ {a : Σ j : Fin s, Fin (blocks j).dim // a.1 = k} :=
    { toFun := fun a ↦ ⟨⟨k, a⟩, rfl⟩
      invFun := fun a ↦ Fin.cast (congrArg (fun j ↦ (blocks j).dim) a.property) a.val.2
      left_inv := fun a ↦ by simp
      right_inv := fun ⟨⟨j, b⟩, hj⟩ ↦ by dsimp at hj; subst hj; rfl }
  have hsub : ((Matrix.blockDiagonal' B).toSquareBlock Sigma.fst k).reindex e_k.symm e_k.symm =
      B k := by
    ext a b
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    change Matrix.blockDiagonal' B ⟨k, a⟩ ⟨k, b⟩ = B k a b
    simp
  rw [← Matrix.det_reindex_self e_k.symm, hsub]

/-- Modulus of `(realBlockDiag blocks).det`: `∏ k, (blocks k).modulus ^ (blocks k).dim`. -/
theorem abs_det_realBlockDiag {s : ℕ} (blocks : Fin s → RealJordanBlockSpec) :
    |(realBlockDiag blocks).det| = ∏ k : Fin s, (blocks k).modulus ^ (blocks k).dim := by
  rw [det_realBlockDiag, Finset.abs_prod]
  exact Finset.prod_congr rfl fun k _ ↦ abs_det_realJordanBlockSpec_matrix (blocks k)

/-- `Matrix.realBlockDiag blocks` is invertible iff every block matrix `(blocks k).matrix` is. -/
theorem isUnit_realBlockDiag_iff {s : ℕ} (blocks : Fin s → RealJordanBlockSpec) :
    IsUnit (realBlockDiag blocks) ↔ ∀ k : Fin s, IsUnit (blocks k).matrix := by
  simp only [Matrix.isUnit_iff_isUnit_det, det_realBlockDiag, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left]

private lemma realBlockSlice_reindex_blockDiagonal'_mulVec {s : ℕ}
    (blocks : Fin s → RealJordanBlockSpec)
    (M : ∀ k : Fin s, Matrix (Fin (blocks k).dim) (Fin (blocks k).dim) ℝ)
    (x : Fin (∑ k, (blocks k).dim) → ℝ) (k : Fin s) :
    realBlockSlice blocks
      (Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv (Matrix.blockDiagonal' M) *ᵥ x) k =
      M k *ᵥ realBlockSlice blocks x k := by
  ext i
  rw [realBlockSlice_apply, Matrix.mulVec, dotProduct, ← finSigmaFinEquiv.sum_comp,
    Fintype.sum_sigma, Finset.sum_eq_single k]
  · simp [Matrix.reindex_apply, Matrix.mulVec, dotProduct, realBlockSlice_apply]
  · intro k' _ hk'
    exact Finset.sum_eq_zero fun j _ ↦ by
      simp [Matrix.reindex_apply, Matrix.blockDiagonal'_apply_ne, hk'.symm]
  · exact fun hk ↦ absurd (Finset.mem_univ k) hk

/-- Block-slice action of `Matrix.realBlockDiag blocks` on vectors. -/
@[simp]
theorem realBlockDiag_mulVec {s : ℕ} (blocks : Fin s → RealJordanBlockSpec)
    (x : Fin (∑ k, (blocks k).dim) → ℝ) (k : Fin s) :
    realBlockSlice blocks (realBlockDiag blocks *ᵥ x) k =
      (blocks k).matrix *ᵥ realBlockSlice blocks x k :=
  realBlockSlice_reindex_blockDiagonal'_mulVec blocks (fun j ↦ (blocks j).matrix) x k

/-- Explicit block-diagonal formula for `(Matrix.realBlockDiag blocks)⁻¹` when every block is a
unit. -/
theorem realBlockDiag_inv_eq {s : ℕ} (blocks : Fin s → RealJordanBlockSpec)
    (h : ∀ k : Fin s, IsUnit (blocks k).matrix) :
    (realBlockDiag blocks)⁻¹ =
      Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv
        (Matrix.blockDiagonal' fun k ↦ (blocks k).matrix⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  have hinv_eq :
      Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv
          (Matrix.blockDiagonal' fun k ↦ (blocks k).matrix⁻¹) =
        Matrix.sigmaBlockDiag (fun k ↦ (blocks k).dim) rfl (fun k ↦ (blocks k).matrix⁻¹) := by
    ext i j
    simp [Matrix.sigmaBlockDiag_def]
  rw [realBlockDiag_eq_sigmaBlockDiag, hinv_eq, ← Matrix.sigmaBlockDiag_mul]
  have hmul : (fun k : Fin s ↦ (blocks k).matrix * (blocks k).matrix⁻¹) = 1 := by
    ext k i j
    rw [Pi.one_apply, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (h k))]
  rw [hmul, Matrix.sigmaBlockDiag_one]

/-- Block-slice action of `(Matrix.realBlockDiag blocks)⁻¹` when every block is invertible. -/
theorem realBlockDiag_inv_mulVec {s : ℕ} (blocks : Fin s → RealJordanBlockSpec)
    (h : ∀ k : Fin s, IsUnit (blocks k).matrix)
    (x : Fin (∑ k, (blocks k).dim) → ℝ) (k : Fin s) :
    realBlockSlice blocks ((realBlockDiag blocks)⁻¹ *ᵥ x) k =
      (blocks k).matrix⁻¹ *ᵥ realBlockSlice blocks x k := by
  rw [realBlockDiag_inv_eq blocks h]
  exact realBlockSlice_reindex_blockDiagonal'_mulVec blocks (fun j ↦ (blocks j).matrix⁻¹) x k

/-- Block-slice action of `(Matrix.realBlockDiag blocks)⁻¹ ^ n` when every block is invertible. -/
theorem realBlockDiag_inv_pow_mulVec {s : ℕ} (blocks : Fin s → RealJordanBlockSpec)
    (h : ∀ k : Fin s, IsUnit (blocks k).matrix) (n : ℕ)
    (x : Fin (∑ k, (blocks k).dim) → ℝ) (k : Fin s) :
    realBlockSlice blocks (((realBlockDiag blocks)⁻¹ ^ n) *ᵥ x) k =
      ((blocks k).matrix⁻¹ ^ n) *ᵥ realBlockSlice blocks x k := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      realBlockDiag_inv_mulVec blocks h, ih]

end RealJordanBlockSpecAndDiag

/-! ### 5. Adapted contractive Euclidean norms and expansive inverse decay -/

section AdaptedNorms

private lemma norm_sq_toLp {d : ℕ} (x : Fin d → ℝ) :
    ‖(WithLp.equiv 2 (Fin d → ℝ)).symm x‖ ^ 2 = ∑ i : Fin d, x i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [WithLp.equiv_symm_apply, Real.norm_eq_abs]

private lemma sum_shift_le {n : ℕ} (g : Fin n → ℝ) (hg : ∀ i, 0 ≤ g i) :
    (∑ i : Fin n, if h : i.val + 1 < n then g ⟨i.val + 1, h⟩ else 0) ≤ ∑ i : Fin n, g i := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    have hlast : ¬ ((Fin.last m).val + 1 < m + 1) := by simp
    simp only [Fin.val_castSucc, Nat.add_lt_add_iff_right, Fin.isLt, ↓reduceDIte, hlast, add_zero]
    exact le_add_of_nonneg_of_le (hg 0) (Finset.sum_le_sum fun _ _ ↦ le_rfl)

/-- Diagonally weighted Euclidean norm `‖(fun i ↦ ε⁻¹ ^ blk i * x i)‖₂` on `Fin d → ℝ`. -/
noncomputable def blockWeightedEuclideanNorm {d : ℕ} (ε : ℝ) (blk : Fin d → ℕ)
    (x : Fin d → ℝ) : ℝ :=
  ‖(WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ ε⁻¹ ^ blk i * x i)‖

theorem blockWeightedEuclideanNorm_def {d : ℕ} (ε : ℝ) (blk : Fin d → ℕ) (x : Fin d → ℝ) :
    blockWeightedEuclideanNorm ε blk x =
      ‖(WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ ε⁻¹ ^ blk i * x i)‖ := by rfl

/-- Nonnegativity of `Matrix.blockWeightedEuclideanNorm`. -/
theorem blockWeightedEuclideanNorm_nonneg {d : ℕ} (ε : ℝ) (blk : Fin d → ℕ) (x : Fin d → ℝ) :
    0 ≤ blockWeightedEuclideanNorm ε blk x := norm_nonneg _

@[simp]
theorem blockWeightedEuclideanNorm_zero {d : ℕ} (ε : ℝ) (blk : Fin d → ℕ) :
    blockWeightedEuclideanNorm ε blk 0 = 0 := by
  rw [blockWeightedEuclideanNorm_def, show (fun i : Fin d ↦ ε⁻¹ ^ blk i * (0 : Fin d → ℝ) i) = 0
    by ext i; simp]
  exact norm_zero

theorem blockWeightedEuclideanNorm_eq_zero_iff {d : ℕ} {ε : ℝ} (hε : ε ≠ 0) (blk : Fin d → ℕ)
    (x : Fin d → ℝ) : blockWeightedEuclideanNorm ε blk x = 0 ↔ x = 0 := by
  rw [blockWeightedEuclideanNorm_def, norm_eq_zero]
  refine ⟨fun hx ↦ funext fun i ↦ ?_, fun h ↦ by subst h; ext i; simp [WithLp.equiv_symm_apply]⟩
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) hx
  rw [WithLp.equiv_symm_apply] at hi
  exact (mul_eq_zero.mp hi).resolve_left (pow_ne_zero _ (inv_ne_zero hε))

/-- Absolute homogeneity of `Matrix.blockWeightedEuclideanNorm`. -/
theorem blockWeightedEuclideanNorm_smul {d : ℕ} (ε : ℝ) (blk : Fin d → ℕ)
    (c : ℝ) (x : Fin d → ℝ) :
    blockWeightedEuclideanNorm ε blk (c • x) = |c| * blockWeightedEuclideanNorm ε blk x := by
  have hvec : (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ ε⁻¹ ^ blk i * (c • x) i) =
      c • (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ ε⁻¹ ^ blk i * x i) := by
    apply (WithLp.equiv 2 (Fin d → ℝ)).injective
    ext i
    simp only [WithLp.equiv_apply, WithLp.equiv_symm_apply, PiLp.smul_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [blockWeightedEuclideanNorm_def, hvec, norm_smul, Real.norm_eq_abs,
    blockWeightedEuclideanNorm_def]

/-- Triangle inequality for `Matrix.blockWeightedEuclideanNorm`. -/
theorem blockWeightedEuclideanNorm_add_le {d : ℕ} (ε : ℝ) (blk : Fin d → ℕ) (x y : Fin d → ℝ) :
    blockWeightedEuclideanNorm ε blk (x + y) ≤
      blockWeightedEuclideanNorm ε blk x + blockWeightedEuclideanNorm ε blk y := by
  have hvec : (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ ε⁻¹ ^ blk i * (x + y) i) =
      (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ ε⁻¹ ^ blk i * x i) +
        (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ ε⁻¹ ^ blk i * y i) := by
    apply (WithLp.equiv 2 (Fin d → ℝ)).injective
    ext i
    simp only [WithLp.equiv_apply, WithLp.equiv_symm_apply, PiLp.add_apply, Pi.add_apply]
    ring
  rw [blockWeightedEuclideanNorm_def, hvec]; exact norm_add_le _ _

/-- Equivalence of `Matrix.blockWeightedEuclideanNorm` with the supremum norm `‖·‖` on
`Fin d → ℝ` whenever `0 < ε` and `∀ i, blk i < r`. -/
theorem blockWeightedEuclideanNorm_equiv_norm {d r : ℕ} {ε : ℝ} (hε : 0 < ε)
    {blk : Fin d → ℕ} (hblk : ∀ i : Fin d, blk i < r) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ x : Fin d → ℝ,
      c₁ * ‖x‖ ≤ blockWeightedEuclideanNorm ε blk x ∧
        blockWeightedEuclideanNorm ε blk x ≤ c₂ * ‖x‖ := by
  let wmin : ℝ := min 1 (ε⁻¹ ^ (r - 1))
  let wmax : ℝ := max 1 (ε⁻¹ ^ (r - 1))
  have hwmin_pos : 0 < wmin := lt_min zero_lt_one (pow_pos (inv_pos.mpr hε) _)
  have hwmax_pos : 0 < wmax := lt_max_of_lt_left zero_lt_one
  let c₂ : ℝ := max 1 (Real.sqrt d * wmax)
  have hc₂_pos : 0 < c₂ := lt_max_of_lt_left zero_lt_one
  have hw_bounds : ∀ i : Fin d, wmin ≤ ε⁻¹ ^ blk i ∧ ε⁻¹ ^ blk i ≤ wmax := fun i ↦ by
    have hle_r : blk i ≤ r - 1 := Nat.le_pred_of_lt (hblk i)
    rcases le_total (ε⁻¹) 1 with hle1 | hge1
    · exact ⟨min_le_of_right_le (pow_le_pow_of_le_one (inv_pos.mpr hε).le hle1 hle_r),
        le_max_of_le_left (pow_le_one₀ (inv_pos.mpr hε).le hle1)⟩
    · exact ⟨min_le_of_left_le (one_le_pow₀ hge1),
        le_max_of_le_right (pow_le_pow_right₀ hge1 hle_r)⟩
  refine ⟨wmin, hwmin_pos, c₂, hc₂_pos, fun x ↦ ⟨?_, ?_⟩⟩
  · rw [← le_div_iff₀' hwmin_pos,
      pi_norm_le_iff_of_nonneg (div_nonneg (blockWeightedEuclideanNorm_nonneg _ _ _) hwmin_pos.le)]
    intro i; rw [le_div_iff₀' hwmin_pos]
    calc wmin * ‖x i‖
        ≤ ε⁻¹ ^ blk i * |x i| := mul_le_mul_of_nonneg_right (hw_bounds i).1 (abs_nonneg (x i))
      _ = |ε⁻¹ ^ blk i * x i| := by rw [abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hε) _)]
      _ = ‖((WithLp.equiv 2 (Fin d → ℝ)).symm (fun j ↦ ε⁻¹ ^ blk j * x j)).ofLp i‖ := by
          simp [WithLp.equiv_symm_apply, Real.norm_eq_abs]
      _ ≤ blockWeightedEuclideanNorm ε blk x := PiLp.norm_apply_le _ i
  · rw [blockWeightedEuclideanNorm_def]
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc₂_pos.le (norm_nonneg x))).mp ?_
    rw [norm_sq_toLp]
    have hterm : ∀ i : Fin d, (ε⁻¹ ^ blk i * x i) ^ 2 ≤ (wmax * ‖x‖) ^ 2 := fun i ↦ by
      rw [mul_pow, mul_pow]
      refine mul_le_mul (pow_le_pow_left₀ (pow_pos (inv_pos.mpr hε) _).le (hw_bounds i).2 2)
        ?_ (sq_nonneg _) (pow_nonneg hwmax_pos.le 2)
      simpa only [Real.norm_eq_abs, sq_abs] using
        pow_le_pow_left₀ (norm_nonneg (x i)) (norm_le_pi_norm x i) 2
    calc ∑ i : Fin d, (ε⁻¹ ^ blk i * x i) ^ 2
        ≤ ∑ _i : Fin d, (wmax * ‖x‖) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (Real.sqrt d * wmax * ‖x‖) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          conv_rhs => rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
          ring
      _ ≤ (c₂ * ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x)) 2

private lemma norm_upper_lower_of_split {d : ℕ} {w u v : EuclideanSpace ℝ (Fin d)}
    {ρ ε N : ℝ} (hw : w = u + v) (hu : ‖u‖ = ρ * N) (hv : ‖v‖ ≤ ε * N) :
    ‖w‖ ≤ (ρ + ε) * N ∧ (ρ - ε) * N ≤ ‖w‖ := by
  have h1 : ‖w‖ ≤ (ρ + ε) * N := by
    calc ‖w‖ = ‖u + v‖ := by rw [hw]
      _ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
      _ ≤ ρ * N + ε * N := add_le_add hu.le hv
      _ = (ρ + ε) * N := by ring
  have h2 : (ρ - ε) * N ≤ ‖w‖ := by
    have htri : ‖u‖ ≤ ‖w‖ + ‖v‖ := by
      calc ‖u‖ = ‖w + (-v)‖ := by rw [hw, add_neg_cancel_right]
        _ ≤ ‖w‖ + ‖-v‖ := norm_add_le w (-v)
        _ = ‖w‖ + ‖v‖ := by rw [norm_neg]
    linarith
  exact ⟨h1, h2⟩

private lemma weighted_realJordanBlockOne_bounds {n : ℕ} (lam : ℝ) {ε : ℝ} (hε : 0 < ε)
    (x : Fin n → ℝ) :
    blockWeightedEuclideanNorm ε Fin.val (realJordanBlockOne lam n *ᵥ x) ≤
        (|lam| + ε) * blockWeightedEuclideanNorm ε Fin.val x ∧
      (|lam| - ε) * blockWeightedEuclideanNorm ε Fin.val x ≤
        blockWeightedEuclideanNorm ε Fin.val (realJordanBlockOne lam n *ᵥ x) := by
  let z : Fin n → ℝ := fun i ↦ ε⁻¹ ^ i.val * x i
  let u : Fin n → ℝ := fun i ↦ lam * z i
  let v : Fin n → ℝ := fun i ↦ ε * if h : i.val + 1 < n then z ⟨i.val + 1, h⟩ else 0
  have hw : (WithLp.equiv 2 (Fin n → ℝ)).symm
        (fun i ↦ ε⁻¹ ^ i.val * (realJordanBlockOne lam n *ᵥ x) i) =
      (WithLp.equiv 2 (Fin n → ℝ)).symm u + (WithLp.equiv 2 (Fin n → ℝ)).symm v := by
    apply (WithLp.equiv 2 (Fin n → ℝ)).injective; ext i
    simp only [WithLp.equiv_apply, PiLp.add_apply, WithLp.equiv_symm_apply]
    rw [realJordanBlockOne_mulVec_apply, mul_add]
    congr 1
    · dsimp [u, z]; ring
    · by_cases hi : i.val + 1 < n
      · simp only [hi, ↓reduceDIte, v, z, pow_succ', ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
      · simp [v, hi]
  have hu : ‖(WithLp.equiv 2 (Fin n → ℝ)).symm u‖ =
      |lam| * blockWeightedEuclideanNorm ε Fin.val x := by
    refine sq_eq_sq₀ (norm_nonneg _)
      (mul_nonneg (abs_nonneg _) (blockWeightedEuclideanNorm_nonneg _ _ _)) |>.mp ?_
    rw [mul_pow, sq_abs, norm_sq_toLp, blockWeightedEuclideanNorm_def, norm_sq_toLp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp [u, z]; ring
  have hv : ‖(WithLp.equiv 2 (Fin n → ℝ)).symm v‖ ≤
      ε * blockWeightedEuclideanNorm ε Fin.val x := by
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg hε.le (blockWeightedEuclideanNorm_nonneg _ _ _))).mp ?_
    rw [mul_pow, norm_sq_toLp, blockWeightedEuclideanNorm_def, norm_sq_toLp, Finset.mul_sum]
    calc ∑ i : Fin n, v i ^ 2
        = ∑ i : Fin n, ε ^ 2 * if h : i.val + 1 < n then z ⟨i.val + 1, h⟩ ^ 2 else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by dsimp [v]; split_ifs <;> ring
      _ = ε ^ 2 * ∑ i : Fin n, (if h : i.val + 1 < n then z ⟨i.val + 1, h⟩ ^ 2 else 0) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ε ^ 2 * ∑ i : Fin n, z i ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_shift_le (fun i ↦ z i ^ 2) (fun _ ↦ sq_nonneg _))
            (sq_nonneg ε)
      _ = ∑ i : Fin n, ε ^ 2 * z i ^ 2 := Finset.mul_sum _ _ _
  exact norm_upper_lower_of_split hw hu hv

private def assemblePairs {l : ℕ} (f : Fin l → Fin 2 → ℝ) : Fin (2 * l) → ℝ :=
  fun i ↦ f ⟨i.val / 2, by have := i.isLt; omega⟩ ⟨i.val % 2, Nat.mod_lt i.val (by decide)⟩

private lemma pairSlice_assemblePairs {l : ℕ} (f : Fin l → Fin 2 → ℝ) (p : Fin l) :
    pairSlice l (assemblePairs f) p = f p := by
  ext r; simp [pairSlice_apply, assemblePairs, show (2 * p.val + r.val) / 2 = p.val by omega,
    show (2 * p.val + r.val) % 2 = r.val by omega]

private lemma ext_pairSlice {l : ℕ} {x y : Fin (2 * l) → ℝ}
    (h : ∀ p : Fin l, pairSlice l x p = pairSlice l y p) : x = y := by
  ext i; have hi := i.isLt
  have hpi := congrFun (h ⟨i.val / 2, by omega⟩) ⟨i.val % 2, Nat.mod_lt i.val (by decide)⟩
  simpa only [pairSlice_apply, show 2 * (i.val / 2) + i.val % 2 = i.val by omega] using hpi

private lemma norm_sq_toLp_pairSlice {l : ℕ} (y : Fin (2 * l) → ℝ) :
    ‖(WithLp.equiv 2 (Fin (2 * l) → ℝ)).symm y‖ ^ 2 =
      ∑ p : Fin l, ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm (pairSlice l y p)‖ ^ 2 := by
  rw [norm_sq_toLp, ← (pairEquiv l).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [norm_sq_toLp]
  exact Finset.sum_congr rfl fun r _ ↦ by simp [pairEquiv_apply, pairSlice_apply]

private lemma weighted_realJordanBlockTwo_bounds {l : ℕ} (a b : ℝ) {ε : ℝ} (hε : 0 < ε)
    (x : Fin (2 * l) → ℝ) :
    blockWeightedEuclideanNorm ε (fun i ↦ i.val / 2) (realJordanBlockTwo a b l *ᵥ x) ≤
        (Real.sqrt (a ^ 2 + b ^ 2) + ε) *
          blockWeightedEuclideanNorm ε (fun i ↦ i.val / 2) x ∧
      (Real.sqrt (a ^ 2 + b ^ 2) - ε) *
          blockWeightedEuclideanNorm ε (fun i ↦ i.val / 2) x ≤
        blockWeightedEuclideanNorm ε (fun i ↦ i.val / 2) (realJordanBlockTwo a b l *ᵥ x) := by
  let z : Fin (2 * l) → ℝ := fun i ↦ ε⁻¹ ^ (i.val / 2) * x i
  let uPair : Fin l → Fin 2 → ℝ := fun p ↦ realBlockTwo a b *ᵥ pairSlice l z p
  let vPair : Fin l → Fin 2 → ℝ :=
    fun p ↦ ε • if h : p.val + 1 < l then pairSlice l z ⟨p.val + 1, h⟩ else 0
  let u : Fin (2 * l) → ℝ := assemblePairs uPair
  let v : Fin (2 * l) → ℝ := assemblePairs vPair
  have hw : (WithLp.equiv 2 (Fin (2 * l) → ℝ)).symm
        (fun i ↦ ε⁻¹ ^ (i.val / 2) * (realJordanBlockTwo a b l *ᵥ x) i) =
      (WithLp.equiv 2 (Fin (2 * l) → ℝ)).symm u + (WithLp.equiv 2 (Fin (2 * l) → ℝ)).symm v := by
    apply (WithLp.equiv 2 (Fin (2 * l) → ℝ)).injective; refine ext_pairSlice fun p ↦ ?_; ext r
    simp only [WithLp.equiv_apply, WithLp.equiv_symm_apply]
    have hmul : pairSlice l (fun i ↦ ε⁻¹ ^ (i.val / 2) * (realJordanBlockTwo a b l *ᵥ x) i) p r =
        ε⁻¹ ^ p.val * pairSlice l (realJordanBlockTwo a b l *ᵥ x) p r := by
      simp [pairSlice_apply, show (2 * p.val + r.val) / 2 = p.val by omega]
    have hz : pairSlice l z p = ε⁻¹ ^ p.val • pairSlice l x p := by
      ext c; simp [z, pairSlice_apply, show (2 * p.val + c.val) / 2 = p.val by omega]
    change pairSlice l (fun i ↦ ε⁻¹ ^ (i.val / 2) * (realJordanBlockTwo a b l *ᵥ x) i) p r =
      pairSlice l u p r + pairSlice l v p r
    rw [hmul, realJordanBlockTwo_mulVec_pair, Pi.add_apply, mul_add,
      pairSlice_assemblePairs, pairSlice_assemblePairs]
    have hlhs1 : ε⁻¹ ^ p.val * (realBlockTwo a b *ᵥ pairSlice l x p) r = uPair p r := by
      dsimp only [uPair]; rw [hz, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rw [hlhs1]; congr 1
    by_cases hp : p.val + 1 < l
    · simp only [hp, ↓reduceDIte, vPair, Pi.smul_apply, smul_eq_mul]
      have hz1 : pairSlice l z ⟨p.val + 1, hp⟩ r =
          ε⁻¹ ^ (p.val + 1) * pairSlice l x ⟨p.val + 1, hp⟩ r := by
        simp [z, pairSlice_apply, show (2 * (p.val + 1) + r.val) / 2 = p.val + 1 by omega]
      rw [hz1, pow_succ', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
    · simp [hp, vPair]
  have hu : ‖(WithLp.equiv 2 (Fin (2 * l) → ℝ)).symm u‖ =
      Real.sqrt (a ^ 2 + b ^ 2) * blockWeightedEuclideanNorm ε (fun i ↦ i.val / 2) x := by
    refine sq_eq_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (blockWeightedEuclideanNorm_nonneg _ _ _)) |>.mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), norm_sq_toLp_pairSlice u,
      blockWeightedEuclideanNorm_def, norm_sq_toLp_pairSlice z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [pairSlice_assemblePairs]
    have hsq := congrArg (· ^ 2)
      (norm_realBlockTwo_mulVec a b ((WithLp.equiv 2 (Fin 2 → ℝ)).symm (pairSlice l z p)))
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    simpa [uPair, WithLp.equiv_symm_apply, WithLp.equiv_apply] using hsq
  have hv : ‖(WithLp.equiv 2 (Fin (2 * l) → ℝ)).symm v‖ ≤
      ε * blockWeightedEuclideanNorm ε (fun i ↦ i.val / 2) x := by
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg hε.le (blockWeightedEuclideanNorm_nonneg _ _ _))).mp ?_
    rw [mul_pow, norm_sq_toLp_pairSlice v, blockWeightedEuclideanNorm_def,
      norm_sq_toLp_pairSlice z, Finset.mul_sum]
    have hterm : ∀ p : Fin l,
        ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm (pairSlice l v p)‖ ^ 2 =
          ε ^ 2 * if h : p.val + 1 < l then
            ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm (pairSlice l z ⟨p.val + 1, h⟩)‖ ^ 2 else 0 :=
      fun p ↦ by
        rw [pairSlice_assemblePairs]; dsimp [vPair]
        split_ifs with hp
        · change ‖ε • (WithLp.equiv 2 (Fin 2 → ℝ)).symm (pairSlice l z ⟨p.val + 1, hp⟩)‖ ^ 2 = _
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; rfl
        · simp
    simp_rw [hterm, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_shift_le (fun p ↦ ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm (pairSlice l z p)‖ ^ 2)
        (fun _ ↦ sq_nonneg _)) (sq_nonneg ε)
  exact norm_upper_lower_of_split hw hu hv

/-- Adapted contractive Euclidean norm for `Matrix.realJordanBlockOne lam n`. -/
noncomputable def adaptedRealBlockNorm (lam : ℝ) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  blockWeightedEuclideanNorm ((1 - |lam|) / 2) Fin.val x

theorem adaptedRealBlockNorm_def (lam : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    adaptedRealBlockNorm lam n x =
      blockWeightedEuclideanNorm ((1 - |lam|) / 2) Fin.val x := by rfl

/-- Nonnegativity of `Matrix.adaptedRealBlockNorm`. -/
theorem adaptedRealBlockNorm_nonneg (lam : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    0 ≤ adaptedRealBlockNorm lam n x := blockWeightedEuclideanNorm_nonneg _ _ _

@[simp]
theorem adaptedRealBlockNorm_zero (lam : ℝ) (n : ℕ) : adaptedRealBlockNorm lam n 0 = 0 :=
  blockWeightedEuclideanNorm_zero _ _

theorem adaptedRealBlockNorm_eq_zero_iff {lam : ℝ} (hlam : |lam| < 1) (n : ℕ) (x : Fin n → ℝ) :
    adaptedRealBlockNorm lam n x = 0 ↔ x = 0 :=
  blockWeightedEuclideanNorm_eq_zero_iff (by linarith) Fin.val x

/-- Absolute homogeneity of `Matrix.adaptedRealBlockNorm`. -/
theorem adaptedRealBlockNorm_smul (lam : ℝ) (n : ℕ) (c : ℝ) (x : Fin n → ℝ) :
    adaptedRealBlockNorm lam n (c • x) = |c| * adaptedRealBlockNorm lam n x :=
  blockWeightedEuclideanNorm_smul _ _ _ _

/-- Triangle inequality for `Matrix.adaptedRealBlockNorm`. -/
theorem adaptedRealBlockNorm_add_le (lam : ℝ) (n : ℕ) (x y : Fin n → ℝ) :
    adaptedRealBlockNorm lam n (x + y) ≤
      adaptedRealBlockNorm lam n x + adaptedRealBlockNorm lam n y :=
  blockWeightedEuclideanNorm_add_le _ _ _ _

/-- Equivalence of `Matrix.adaptedRealBlockNorm` with the supremum norm `‖·‖` when `|lam| < 1`. -/
theorem adaptedRealBlockNorm_equiv_norm {lam : ℝ} (hlam : |lam| < 1) (n : ℕ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ x : Fin n → ℝ,
      c₁ * ‖x‖ ≤ adaptedRealBlockNorm lam n x ∧ adaptedRealBlockNorm lam n x ≤ c₂ * ‖x‖ :=
  blockWeightedEuclideanNorm_equiv_norm (by linarith) (fun i ↦ i.isLt)

/-- Sharp contraction of `Matrix.realJordanBlockOne lam n` in `Matrix.adaptedRealBlockNorm` when
`|lam| < 1`: contraction factor `(1 + |lam|) / 2 < 1`. -/
theorem adaptedRealBlockNorm_mulVec_le {lam : ℝ} (hlam : |lam| < 1) (n : ℕ) (x : Fin n → ℝ) :
    adaptedRealBlockNorm lam n (realJordanBlockOne lam n *ᵥ x) ≤
      ((1 + |lam|) / 2) * adaptedRealBlockNorm lam n x := by
  have h := (weighted_realJordanBlockOne_bounds lam (ε := (1 - |lam|) / 2) (by linarith) x).1
  rwa [show |lam| + (1 - |lam|) / 2 = (1 + |lam|) / 2 by ring] at h

/-- Adapted contractive Euclidean norm for `Matrix.realJordanBlockTwo a b l`. -/
noncomputable def adaptedComplexBlockNorm (a b : ℝ) (l : ℕ) (x : Fin (2 * l) → ℝ) : ℝ :=
  blockWeightedEuclideanNorm ((1 - Real.sqrt (a ^ 2 + b ^ 2)) / 2) (fun i ↦ i.val / 2) x

theorem adaptedComplexBlockNorm_def (a b : ℝ) (l : ℕ) (x : Fin (2 * l) → ℝ) :
    adaptedComplexBlockNorm a b l x =
      blockWeightedEuclideanNorm ((1 - Real.sqrt (a ^ 2 + b ^ 2)) / 2) (fun i ↦ i.val / 2) x := by
  rfl

/-- Nonnegativity of `Matrix.adaptedComplexBlockNorm`. -/
theorem adaptedComplexBlockNorm_nonneg (a b : ℝ) (l : ℕ) (x : Fin (2 * l) → ℝ) :
    0 ≤ adaptedComplexBlockNorm a b l x := blockWeightedEuclideanNorm_nonneg _ _ _

@[simp]
theorem adaptedComplexBlockNorm_zero (a b : ℝ) (l : ℕ) : adaptedComplexBlockNorm a b l 0 = 0 :=
  blockWeightedEuclideanNorm_zero _ _

theorem adaptedComplexBlockNorm_eq_zero_iff {a b : ℝ} (hab : Real.sqrt (a ^ 2 + b ^ 2) < 1)
    (l : ℕ) (x : Fin (2 * l) → ℝ) : adaptedComplexBlockNorm a b l x = 0 ↔ x = 0 :=
  blockWeightedEuclideanNorm_eq_zero_iff (by linarith) (fun i ↦ i.val / 2) x

/-- Absolute homogeneity of `Matrix.adaptedComplexBlockNorm`. -/
theorem adaptedComplexBlockNorm_smul (a b : ℝ) (l : ℕ) (c : ℝ) (x : Fin (2 * l) → ℝ) :
    adaptedComplexBlockNorm a b l (c • x) = |c| * adaptedComplexBlockNorm a b l x :=
  blockWeightedEuclideanNorm_smul _ _ _ _

/-- Triangle inequality for `Matrix.adaptedComplexBlockNorm`. -/
theorem adaptedComplexBlockNorm_add_le (a b : ℝ) (l : ℕ) (x y : Fin (2 * l) → ℝ) :
    adaptedComplexBlockNorm a b l (x + y) ≤
      adaptedComplexBlockNorm a b l x + adaptedComplexBlockNorm a b l y :=
  blockWeightedEuclideanNorm_add_le _ _ _ _

/-- Equivalence of `Matrix.adaptedComplexBlockNorm` with `‖·‖` when `√(a ^ 2 + b ^ 2) < 1`. -/
theorem adaptedComplexBlockNorm_equiv_norm {a b : ℝ} (hab : Real.sqrt (a ^ 2 + b ^ 2) < 1)
    (l : ℕ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ x : Fin (2 * l) → ℝ,
      c₁ * ‖x‖ ≤ adaptedComplexBlockNorm a b l x ∧
        adaptedComplexBlockNorm a b l x ≤ c₂ * ‖x‖ :=
  blockWeightedEuclideanNorm_equiv_norm (r := l) (by linarith) (fun i : Fin (2 * l) ↦ by
    have := i.isLt; omega)

/-- Sharp contraction of `Matrix.realJordanBlockTwo a b l` in `Matrix.adaptedComplexBlockNorm`
when `√(a ^ 2 + b ^ 2) < 1`: contraction factor `(1 + √(a ^ 2 + b ^ 2)) / 2 < 1`. -/
theorem adaptedComplexBlockNorm_mulVec_le {a b : ℝ} (hab : Real.sqrt (a ^ 2 + b ^ 2) < 1)
    (l : ℕ) (x : Fin (2 * l) → ℝ) :
    adaptedComplexBlockNorm a b l (realJordanBlockTwo a b l *ᵥ x) ≤
      ((1 + Real.sqrt (a ^ 2 + b ^ 2)) / 2) * adaptedComplexBlockNorm a b l x := by
  have h :=
    (weighted_realJordanBlockTwo_bounds a b (ε := (1 - Real.sqrt (a ^ 2 + b ^ 2)) / 2)
      (by linarith) x).1
  rwa [show Real.sqrt (a ^ 2 + b ^ 2) + (1 - Real.sqrt (a ^ 2 + b ^ 2)) / 2 =
    (1 + Real.sqrt (a ^ 2 + b ^ 2)) / 2 by ring] at h

/-- Unified adapted contractive norm package for any `spec : RealJordanBlockSpec` with
`spec.modulus < 1`. -/
theorem exists_adapted_contractive_norm_of_modulus_lt_one {spec : RealJordanBlockSpec}
    (hspec : spec.modulus < 1) :
    ∃ N : (Fin spec.dim → ℝ) → ℝ,
      (∀ x, 0 ≤ N x) ∧ (∀ x, N x = 0 ↔ x = 0) ∧ (∀ c x, N (c • x) = |c| * N x) ∧
      (∀ x y, N (x + y) ≤ N x + N y) ∧
      (∃ c₁ > 0, ∃ c₂ > 0, ∀ x, c₁ * ‖x‖ ≤ N x ∧ N x ≤ c₂ * ‖x‖) ∧
      (∀ x, N (spec.matrix *ᵥ x) ≤ ((1 + spec.modulus) / 2) * N x) := by
  cases spec with
  | real lam n =>
    exact ⟨adaptedRealBlockNorm lam n, adaptedRealBlockNorm_nonneg lam n,
      adaptedRealBlockNorm_eq_zero_iff hspec n, adaptedRealBlockNorm_smul lam n,
      adaptedRealBlockNorm_add_le lam n, adaptedRealBlockNorm_equiv_norm hspec n,
      adaptedRealBlockNorm_mulVec_le hspec n⟩
  | complex a b l =>
    exact ⟨adaptedComplexBlockNorm a b l, adaptedComplexBlockNorm_nonneg a b l,
      adaptedComplexBlockNorm_eq_zero_iff hspec l, adaptedComplexBlockNorm_smul a b l,
      adaptedComplexBlockNorm_add_le a b l, adaptedComplexBlockNorm_equiv_norm hspec l,
      adaptedComplexBlockNorm_mulVec_le hspec l⟩

private lemma inv_pow_norm_le_of_adapted {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    {N : (Fin d → ℝ) → ℝ} {β : ℝ} (hβ₀ : 0 ≤ β)
    (hN_equiv : ∃ c₁ > 0, ∃ c₂ > 0, ∀ x : Fin d → ℝ, c₁ * ‖x‖ ≤ N x ∧ N x ≤ c₂ * ‖x‖)
    (hN_inv : ∀ x : Fin d → ℝ, N (B⁻¹ *ᵥ x) ≤ β * N x) :
    ∃ C > 0, ∀ (k : ℕ) (x : Fin d → ℝ), ‖(B⁻¹ ^ k) *ᵥ x‖ ≤ C * β ^ k * ‖x‖ := by
  rcases hN_equiv with ⟨c₁, hc₁, c₂, hc₂, hbounds⟩
  refine ⟨c₂ / c₁, div_pos hc₂ hc₁, fun k x ↦ ?_⟩
  have hpow : N ((B⁻¹ ^ k) *ᵥ x) ≤ β ^ k * N x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact (hN_inv _).trans
        ((mul_le_mul_of_nonneg_left ih hβ₀).trans_eq (by rw [← mul_assoc, ← pow_succ']))
  have hc₁_le : c₁ * ‖(B⁻¹ ^ k) *ᵥ x‖ ≤ β ^ k * (c₂ * ‖x‖) :=
    (hbounds _).1.trans (hpow.trans (mul_le_mul_of_nonneg_left (hbounds x).2 (pow_nonneg hβ₀ k)))
  exact ((le_div_iff₀' hc₁).mpr hc₁_le).trans_eq (by ring)

/-- Exponential decay of `(spec.matrix⁻¹ ^ k) *ᵥ x` when `1 < spec.modulus`. -/
theorem realJordanBlockSpec_inv_pow_norm_le {spec : RealJordanBlockSpec}
    (hspec : 1 < spec.modulus) :
    IsUnit spec.matrix ∧
      ∃ β : ℝ, 0 ≤ β ∧ β < 1 ∧ ∃ C > 0, ∀ (k : ℕ) (x : Fin spec.dim → ℝ),
        ‖(spec.matrix⁻¹ ^ k) *ᵥ x‖ ≤ C * β ^ k * ‖x‖ := by
  have hunit : IsUnit spec.matrix := isUnit_realJordanBlockSpec_matrix_of_one_lt_modulus hspec
  let ε : ℝ := (spec.modulus - 1) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let β : ℝ := 2 / (1 + spec.modulus)
  have hβ₀ : 0 ≤ β := by dsimp [β]; positivity
  have hβ₁ : β < 1 := by dsimp [β]; rw [div_lt_one (by linarith)]; linarith
  refine ⟨hunit, β, hβ₀, hβ₁, ?_⟩
  cases spec with
  | real lam n =>
    simp only [RealJordanBlockSpec.modulus_real, RealJordanBlockSpec.dim_real,
      RealJordanBlockSpec.matrix_real] at hspec hunit ε β hε hβ₀ hβ₁ ⊢
    have hdet_unit : IsUnit (realJordanBlockOne lam n).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hunit
    refine inv_pow_norm_le_of_adapted hβ₀
      (blockWeightedEuclideanNorm_equiv_norm hε (fun i : Fin n ↦ i.isLt)) fun x ↦ ?_
    have hlow := (weighted_realJordanBlockOne_bounds lam hε ((realJordanBlockOne lam n)⁻¹ *ᵥ x)).2
    have hmul : realJordanBlockOne lam n *ᵥ ((realJordanBlockOne lam n)⁻¹ *ᵥ x) = x := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet_unit, Matrix.one_mulVec]
    rw [hmul, show |lam| - ε = (1 + |lam|) / 2 by
      dsimp [ε]; rw [RealJordanBlockSpec.modulus_real]; ring] at hlow
    have hinv_le := mul_le_mul_of_nonneg_left hlow hβ₀
    have hcancel : β * ((1 + |lam|) / 2) = 1 := by
      dsimp [β]; rw [RealJordanBlockSpec.modulus_real]; field_simp
    rwa [← mul_assoc, hcancel, one_mul] at hinv_le
  | complex a b l =>
    simp only [RealJordanBlockSpec.modulus_complex, RealJordanBlockSpec.dim_complex,
      RealJordanBlockSpec.matrix_complex] at hspec hunit ε β hε hβ₀ hβ₁ ⊢
    have hdet_unit : IsUnit (realJordanBlockTwo a b l).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hunit
    refine inv_pow_norm_le_of_adapted
      (N := blockWeightedEuclideanNorm ε (fun i : Fin (2 * l) ↦ i.val / 2)) hβ₀
      (blockWeightedEuclideanNorm_equiv_norm (r := l) hε (fun i : Fin (2 * l) ↦ by
        have := i.isLt; omega)) fun x ↦ ?_
    have hlow :=
      (weighted_realJordanBlockTwo_bounds a b hε ((realJordanBlockTwo a b l)⁻¹ *ᵥ x)).2
    have hmul : realJordanBlockTwo a b l *ᵥ ((realJordanBlockTwo a b l)⁻¹ *ᵥ x) = x := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet_unit, Matrix.one_mulVec]
    rw [hmul, show Real.sqrt (a ^ 2 + b ^ 2) - ε = (1 + Real.sqrt (a ^ 2 + b ^ 2)) / 2 by
      dsimp [ε]; rw [RealJordanBlockSpec.modulus_complex]; ring] at hlow
    have hinv_le := mul_le_mul_of_nonneg_left hlow hβ₀
    have hcancel : β * ((1 + Real.sqrt (a ^ 2 + b ^ 2)) / 2) = 1 := by
      dsimp [β]; rw [RealJordanBlockSpec.modulus_complex]; field_simp
    rwa [← mul_assoc, hcancel, one_mul] at hinv_le

/-- Convergence `(spec.matrix⁻¹ ^ k) *ᵥ x → 0` in norm whenever `1 < spec.modulus`. -/
theorem tendsto_realJordanBlockSpec_inv_pow_mulVec_norm {spec : RealJordanBlockSpec}
    (hspec : 1 < spec.modulus) (x : Fin spec.dim → ℝ) :
    Tendsto (fun k : ℕ ↦ ‖(spec.matrix⁻¹ ^ k) *ᵥ x‖) atTop (𝓝 0) := by
  obtain ⟨_, β, hβ₀, hβ₁, C, _, hbound⟩ := realJordanBlockSpec_inv_pow_norm_le hspec
  refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ hbound k x) ?_
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀ hβ₁).const_mul C |>.mul_const ‖x‖
  simpa only [mul_zero, zero_mul, mul_assoc] using ht

end AdaptedNorms

/-! ### 6. Concrete low-dimensional non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `Fin 2` real defective contractive Jordan block witness and unweighted-norm
sharpness. -/
private theorem realJordanBlockOne_fin_two_witness :
    let J := realJordanBlockOne (3 / 4 : ℝ) 2
    J.det = 9 / 16 ∧ IsUnit J ∧
      (∀ x : Fin 2 → ℝ,
        adaptedRealBlockNorm (3 / 4) 2 (J *ᵥ x) ≤ (7 / 8) * adaptedRealBlockNorm (3 / 4) 2 x) ∧
      (‖(![1, 1] : Fin 2 → ℝ)‖ = 1 ∧ ‖J *ᵥ ![1, 1]‖ = 7 / 4) := by
  dsimp only
  have hdet : (realJordanBlockOne (3 / 4 : ℝ) 2).det = 9 / 16 := by
    rw [det_realJordanBlockOne]; norm_num
  have hunit : IsUnit (realJordanBlockOne (3 / 4 : ℝ) 2) := by
    rw [isUnit_realJordanBlockOne_iff]; norm_num
  have hcon : ∀ x : Fin 2 → ℝ,
      adaptedRealBlockNorm (3 / 4) 2 (realJordanBlockOne (3 / 4 : ℝ) 2 *ᵥ x) ≤
        (7 / 8) * adaptedRealBlockNorm (3 / 4) 2 x := fun x ↦ by
    have h := adaptedRealBlockNorm_mulVec_le (by norm_num : |(3 / 4 : ℝ)| < 1) 2 x
    rwa [show (1 + |(3 / 4 : ℝ)|) / 2 = 7 / 8 by norm_num] at h
  have hx : ‖(![1, 1] : Fin 2 → ℝ)‖ = 1 :=
    le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> norm_num)
      (by simpa using norm_le_pi_norm (![(1 : ℝ), 1]) 0)
  have hJx : ‖realJordanBlockOne (3 / 4 : ℝ) 2 *ᵥ ![1, 1]‖ = 7 / 4 := by
    have h0 : (realJordanBlockOne (3 / 4 : ℝ) 2 *ᵥ ![1, 1]) 0 = 7 / 4 := by
      rw [realJordanBlockOne_mulVec_apply]; norm_num
    have h1 : (realJordanBlockOne (3 / 4 : ℝ) 2 *ᵥ ![1, 1]) 1 = 3 / 4 := by
      rw [realJordanBlockOne_mulVec_apply]; norm_num
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
    · fin_cases i
      · simp [h0]
      · simp [h1]; norm_num
    · have hle := norm_le_pi_norm (realJordanBlockOne (3 / 4 : ℝ) 2 *ᵥ ![1, 1]) 0
      rwa [h0, Real.norm_eq_abs, abs_of_nonneg (by norm_num)] at hle
  exact ⟨hdet, hunit, hcon, hx, hJx⟩

/-- Concrete `Fin 4` complex-conjugate contractive and expansive Jordan block witnesses. -/
private theorem realJordanBlockTwo_fin_four_witness :
    let sc := RealJordanBlockSpec.complex (1 / 3) (1 / 3) 2
    let se := RealJordanBlockSpec.complex 1 1 2
    sc.IsWellFormed ∧ sc.matrix.det = 4 / 81 ∧ IsUnit sc.matrix ∧
      (∀ x : Fin 4 → ℝ,
        adaptedComplexBlockNorm (1 / 3) (1 / 3) 2 (sc.matrix *ᵥ x) ≤
          ((1 + Real.sqrt ((1 / 3) ^ 2 + (1 / 3) ^ 2)) / 2) *
            adaptedComplexBlockNorm (1 / 3) (1 / 3) 2 x) ∧
      se.IsWellFormed ∧ 1 < se.modulus ∧ se.matrix.det = 4 ∧
      (∀ x : Fin 4 → ℝ, Tendsto (fun k : ℕ ↦ ‖(se.matrix⁻¹ ^ k) *ᵥ x‖) atTop (𝓝 0)) := by
  dsimp only
  have hsc_wf : (RealJordanBlockSpec.complex (1 / 3) (1 / 3) 2).IsWellFormed := by
    rw [RealJordanBlockSpec.isWellFormed_complex_iff]; norm_num
  have hsc_det : (RealJordanBlockSpec.complex (1 / 3) (1 / 3) 2).matrix.det = 4 / 81 := by
    rw [det_realJordanBlockSpec_matrix]; norm_num
  have hsc_unit : IsUnit (RealJordanBlockSpec.complex (1 / 3) (1 / 3) 2).matrix := by
    rw [isUnit_realJordanBlockSpec_matrix_iff]; right
    rw [RealJordanBlockSpec.modulus_complex, Real.sqrt_pos]; norm_num
  have hsc_lt : Real.sqrt ((1 / 3 : ℝ) ^ 2 + (1 / 3) ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]; norm_num
  have hsc_con : ∀ x : Fin 4 → ℝ,
      adaptedComplexBlockNorm (1 / 3) (1 / 3) 2
          ((RealJordanBlockSpec.complex (1 / 3) (1 / 3) 2).matrix *ᵥ x) ≤
        ((1 + Real.sqrt ((1 / 3) ^ 2 + (1 / 3) ^ 2)) / 2) *
          adaptedComplexBlockNorm (1 / 3) (1 / 3) 2 x :=
    fun x ↦ adaptedComplexBlockNorm_mulVec_le hsc_lt 2 x
  have hse_wf : (RealJordanBlockSpec.complex 1 1 2).IsWellFormed := by
    rw [RealJordanBlockSpec.isWellFormed_complex_iff]; norm_num
  have hse_gt : 1 < (RealJordanBlockSpec.complex 1 1 2).modulus := by
    rw [RealJordanBlockSpec.modulus_complex, Real.lt_sqrt (by norm_num)]; norm_num
  have hse_det : (RealJordanBlockSpec.complex 1 1 2).matrix.det = 4 := by
    rw [det_realJordanBlockSpec_matrix]; norm_num
  exact ⟨hsc_wf, hsc_det, hsc_unit, hsc_con, hse_wf, hse_gt, hse_det,
    tendsto_realJordanBlockSpec_inv_pow_mulVec_norm hse_gt⟩

/-- Concrete `Fin 3` mixed block-diagonal real Jordan witness combining `.real 2 1` and
`.complex (1 / 2) (1 / 2) 1`. -/
private theorem realBlockDiag_mixed_fin_three_witness :
    let blocks : Fin 2 → RealJordanBlockSpec :=
      ![RealJordanBlockSpec.real 2 1, RealJordanBlockSpec.complex (1 / 2) (1 / 2) 1]
    (∀ k, (blocks k).IsWellFormed) ∧
      (realBlockDiag blocks).det = 1 ∧
      IsUnit (realBlockDiag blocks) ∧
      ∀ x : Fin (∑ k, (blocks k).dim) → ℝ,
        realBlockSlice blocks (realBlockDiag blocks *ᵥ x) 0 =
          realJordanBlockOne 2 1 *ᵥ realBlockSlice blocks x 0 := by
  dsimp only
  let blocks : Fin 2 → RealJordanBlockSpec :=
    ![RealJordanBlockSpec.real 2 1, RealJordanBlockSpec.complex (1 / 2) (1 / 2) 1]
  have hwf : ∀ k, (blocks k).IsWellFormed := fun k ↦ by fin_cases k <;> simp [blocks]
  have hdet : (realBlockDiag blocks).det = 1 := by
    rw [det_realBlockDiag, Fin.prod_univ_two, det_realJordanBlockSpec_matrix,
      det_realJordanBlockSpec_matrix]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, blocks]
    norm_num
  have hunit : IsUnit (realBlockDiag blocks) := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet]; exact isUnit_one
  exact ⟨hwf, hdet, hunit, fun x ↦ realBlockDiag_mulVec blocks x 0⟩

end Witnesses

end PaperLib.Matrix

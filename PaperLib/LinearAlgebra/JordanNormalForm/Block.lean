/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.LinearAlgebra.End.JordanChain.Partition

import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Jordan Block Matrices, Direct Sums, Neumann Inverses, and Nilpotent Partitions

This module builds the reusable matrix-level foundation for Jordan normal form on top of
`TauCeti.superdiagonalShift`, `PaperLib.Matrix.superdiagonalShiftInv`, `Matrix.blockDiagonal'`, and
`Module.End.jordanPartition`:

1. **Single upper-triangular Jordan blocks**: `Matrix.jordanFormBlock μ m := μ • 1 +
   TauCeti.superdiagonalShift m` over any semiring `R`, with entrywise formulas, special values at
   `0`, `1`, and small sizes, entrywise `Matrix.map` / `star` / `antitranspose` laws, upper
   triangularity, determinant `μ ^ m`, and characteristic polynomial `(X - C μ) ^ m`.
2. **Invertibility, truncated Neumann inverse, and minimal polynomial**: ring-theoretic
   invertibility criteria (`isUnit_jordanFormBlock_of_isUnit`, `isUnit_jordanFormBlock_iff`),
   multiplicative shift factorization `μ • (1 + μ⁻¹ • TauCeti.superdiagonalShift m)`, explicit
   Neumann-series inverse `μ⁻¹ • PaperLib.Matrix.superdiagonalShiftInv m μ⁻¹`, and
   `minpoly K (jordanFormBlock μ m) = (X - C μ) ^ m` for `0 < m`.
3. **Nilpotent Jordan partitions**: exact kernel dimensions `min k m` and single-part Jordan
   partitions for both `toLin' (jordanFormBlock μ m - μ • 1)` and `toLin' ((jordanFormBlock μ m)⁻¹ -
   μ⁻¹ • 1)` (`μ ≠ 0`).
4. **Block-diagonal Jordan direct sums**: concatenation index equivalence `Matrix.jordanListEquiv`
   and `Matrix.jordanBlockDirectSum blocks`, with entrywise map preservation, singleton
   specialization, determinant, characteristic polynomial, invertibility criterion, and explicit
   blockwise Neumann inverse.
5. **Rational witnesses**: explicit `3 × 3` witness for `jordanFormBlock (2 : ℚ) 3` and minimal
   polynomial separation between `jordanBlockDirectSum [(2, 2), (2, 1)]` and
   `jordanBlockDirectSum [(2, 3)]`.

## Main declarations

* `Matrix.jordanFormBlock`, `Matrix.jordanFormBlock_def`, `Matrix.jordanFormBlock_apply`,
  `Matrix.jordanFormBlock_zero`, `Matrix.jordanFormBlock_one`, `Matrix.jordanFormBlock_sub_smul`,
  `Matrix.isNilpotent_jordanFormBlock_sub_smul`, `Matrix.jordanFormBlock_map`,
  `Matrix.jordanFormBlock_map_star`, `Matrix.blockTriangular_jordanFormBlock`,
  `Matrix.det_jordanFormBlock`, `Matrix.charpoly_jordanFormBlock`.
* `Matrix.isUnit_jordanFormBlock_of_isUnit`, `Matrix.isUnit_jordanFormBlock_iff`,
  `Matrix.jordanFormBlock_eq_smul_mul`, `Matrix.inv_jordanFormBlock`,
  `Matrix.inv_jordanFormBlock_apply`, `Matrix.minpoly_jordanFormBlock`.
* `Matrix.finrank_ker_pow_jordanFormBlock_sub_smul`,
  `Matrix.jordanPartition_toLin'_jordanFormBlock_sub_smul`,
  `Matrix.isNilpotent_inv_jordanFormBlock_sub_smul_inv`,
  `Matrix.finrank_ker_pow_inv_jordanFormBlock_sub_smul_inv`,
  `Matrix.jordanPartition_toLin'_inv_jordanFormBlock_sub_smul_inv`.
* `Matrix.jordanListEquiv`, `Matrix.jordanListEquiv_def`, `Matrix.jordanListEquiv_apply`,
  `Matrix.jordanBlockDirectSum`, `Matrix.jordanBlockDirectSum_def`,
  `Matrix.jordanBlockDirectSum_apply`, `Matrix.jordanBlockDirectSum_map`,
  `Matrix.jordanBlockDirectSum_map_star`, `Matrix.det_jordanBlockDirectSum`,
  `Matrix.charpoly_jordanBlockDirectSum`, `Matrix.isUnit_jordanBlockDirectSum_iff`,
  `Matrix.inv_jordanBlockDirectSum`, `Matrix.jordanBlockDirectSum_singleton`.
* `Matrix.jordanFormBlock_fin_three_rat_witness`,
  `Matrix.jordanBlockDirectSum_rat_minpoly_ne_witness`.

## References

* Krishnendu Gongopadhyay, Rahul Mondal, *Conjugate reversibility in complex special linear
  groups*, arXiv:2506.15336 (2025) (source licensed under CC BY 4.0).
-/

public section

open Polynomial

namespace Matrix

/-! ### 1. Single upper-triangular Jordan blocks -/

section JordanBlockSemiring

variable {R : Type*} [Semiring R]

/-- The `m × m` upper-triangular Jordan block `μ • 1 + TauCeti.superdiagonalShift m` with
diagonal entries `μ` and superdiagonal entries `1`. -/
def jordanFormBlock (μ : R) (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  μ • 1 + TauCeti.superdiagonalShift m

/-- Definitional expansion of `Matrix.jordanFormBlock`. -/
theorem jordanFormBlock_def (μ : R) (m : ℕ) :
    jordanFormBlock μ m = μ • 1 + TauCeti.superdiagonalShift m := by
  rfl

/-- Entrywise formula for `Matrix.jordanFormBlock μ m`. -/
@[simp, grind =]
theorem jordanFormBlock_apply (μ : R) (m : ℕ) (i j : Fin m) :
    jordanFormBlock μ m i j = if i = j then μ else if (j : ℕ) = i + 1 then 1 else 0 := by
  rw [jordanFormBlock_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    TauCeti.superdiagonalShift_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- The Jordan block with eigenvalue parameter `0` is `TauCeti.superdiagonalShift m`. -/
@[simp]
theorem jordanFormBlock_zero (m : ℕ) :
    jordanFormBlock (0 : R) m = TauCeti.superdiagonalShift m := by
  rw [jordanFormBlock_def, zero_smul, zero_add]

/-- The Jordan block with eigenvalue parameter `1` is `1 + TauCeti.superdiagonalShift m`. -/
@[simp]
theorem jordanFormBlock_one (m : ℕ) :
    jordanFormBlock (1 : R) m = 1 + TauCeti.superdiagonalShift m := by
  rw [jordanFormBlock_def, one_smul]

/-- The `0 × 0` Jordan block vanishes. -/
theorem jordanFormBlock_fin_zero (μ : R) : jordanFormBlock μ 0 = 0 :=
  Subsingleton.elim _ _

/-- The `1 × 1` Jordan block is the scalar matrix `μ • 1`. -/
@[simp]
theorem jordanFormBlock_fin_one (μ : R) :
    jordanFormBlock μ 1 = μ • (1 : Matrix (Fin 1) (Fin 1) R) := by
  ext i j
  fin_cases i
  fin_cases j
  simp

/-- Applying a `0`- and `1`-preserving map entrywise to `jordanFormBlock μ m` yields
`jordanFormBlock (f μ) m`. -/
@[simp]
theorem jordanFormBlock_map {S F : Type*} [Semiring S] [FunLike F R S] [ZeroHomClass F R S]
    [OneHomClass F R S] (f : F) (μ : R) (m : ℕ) :
    (jordanFormBlock μ m).map f = jordanFormBlock (f μ) m := by
  ext i j
  simp only [Matrix.map_apply, jordanFormBlock_apply]
  split_ifs <;> simp [map_zero, map_one]

/-- Entrywise `star` preserves Jordan blocks over a `StarRing`. -/
@[simp]
theorem jordanFormBlock_map_star [StarRing R] (μ : R) (m : ℕ) :
    (jordanFormBlock μ m).map star = jordanFormBlock (star μ) m := by
  ext i j
  simp only [Matrix.map_apply, jordanFormBlock_apply]
  split_ifs <;> simp [star_zero, star_one]

/-- `Matrix.jordanFormBlock μ m` is invariant under `Matrix.antitranspose`. -/
@[simp]
theorem antitranspose_jordanFormBlock (μ : R) (m : ℕ) :
    (jordanFormBlock μ m).antitranspose = jordanFormBlock μ m := by
  ext i j
  simp only [antitranspose_apply, jordanFormBlock_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · have hrev : Fin.rev j ≠ Fin.rev i := fun h ↦ hij (Fin.rev_injective h).symm
    cases m with
    | zero => exact Fin.elim0 i
    | succ N =>
      simp only [hij, ↓reduceIte, hrev, Fin.val_rev]
      have hi : (i : ℕ) ≤ N := Nat.le_of_lt_succ i.isLt
      have hj : (j : ℕ) ≤ N := Nat.le_of_lt_succ j.isLt
      have hiff : N - (i : ℕ) = N - (j : ℕ) + 1 ↔ (j : ℕ) = (i : ℕ) + 1 := by omega
      simp [hiff]

/-- Every Jordan block `jordanFormBlock μ m` is upper triangular. -/
theorem blockTriangular_jordanFormBlock (μ : R) (m : ℕ) :
    (jordanFormBlock μ m).BlockTriangular id := by
  intro i j hij
  have h1 : i ≠ j := ne_of_gt hij
  have h2 : (j : ℕ) ≠ i + 1 := by
    have : (j : ℕ) < i := hij
    omega
  simp [h1, h2]

end JordanBlockSemiring

section JordanBlockRing

variable {R : Type*} [Ring R]

/-- Subtracting `μ • 1` from `jordanFormBlock μ m` leaves `TauCeti.superdiagonalShift m`. -/
theorem jordanFormBlock_sub_smul (μ : R) (m : ℕ) :
    jordanFormBlock μ m - μ • (1 : Matrix (Fin m) (Fin m) R) = TauCeti.superdiagonalShift m := by
  rw [jordanFormBlock_def, add_sub_cancel_left]

/-- `jordanFormBlock μ m - μ • 1` is nilpotent over any ring. -/
theorem isNilpotent_jordanFormBlock_sub_smul (μ : R) (m : ℕ) :
    IsNilpotent (jordanFormBlock μ m - μ • (1 : Matrix (Fin m) (Fin m) R)) := by
  rw [jordanFormBlock_sub_smul]
  exact PaperLib.Matrix.isNilpotent_superdiagonalShift m

end JordanBlockRing

section JordanBlockCommRing

variable {R : Type*} [CommRing R]

/-- The determinant of `jordanFormBlock μ m` is `μ ^ m`. -/
@[simp]
theorem det_jordanFormBlock (μ : R) (m : ℕ) : (jordanFormBlock μ m).det = μ ^ m := by
  rw [det_of_isUpperTriangular (blockTriangular_jordanFormBlock μ m)]
  simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The characteristic polynomial of `jordanFormBlock μ m` is `(X - C μ) ^ m`. -/
@[simp]
theorem charpoly_jordanFormBlock (μ : R) (m : ℕ) :
    (jordanFormBlock μ m).charpoly = (X - C μ) ^ m := by
  rw [charpoly_of_isUpperTriangular (jordanFormBlock μ m) (blockTriangular_jordanFormBlock μ m)]
  simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end JordanBlockCommRing

/-! ### 2. Invertibility, truncated Neumann inverse, and minimal polynomial -/

section JordanBlockUnits

variable {R : Type*} [Ring R]

/-- Over any ring, if `μ` is a unit, then `jordanFormBlock μ m` is a unit. -/
theorem isUnit_jordanFormBlock_of_isUnit {μ : R} (hμ : IsUnit μ) (m : ℕ) :
    IsUnit (jordanFormBlock μ m) := by
  obtain ⟨u, rfl⟩ := hμ
  let uInv : R := (u⁻¹ : Rˣ)
  have hmul1 : (u : R) * uInv = 1 := Units.mul_inv u
  have hmul2 : uInv * (u : R) = 1 := Units.inv_mul u
  have hprod : jordanFormBlock (u : R) m =
      ((u : R) • (1 : Matrix (Fin m) (Fin m) R)) *
        (1 + uInv • TauCeti.superdiagonalShift m) := by
    rw [jordanFormBlock_def, smul_mul_assoc, Matrix.one_mul, smul_add, smul_smul, hmul1, one_smul]
  have hu : IsUnit ((u : R) • (1 : Matrix (Fin m) (Fin m) R)) := by
    refine ⟨⟨(u : R) • 1, uInv • 1, ?_, ?_⟩, rfl⟩
    · rw [smul_mul_assoc, Matrix.one_mul, smul_smul, hmul1, one_smul]
    · rw [smul_mul_assoc, Matrix.one_mul, smul_smul, hmul2, one_smul]
  rw [hprod]
  exact hu.mul (PaperLib.Matrix.isUnit_one_add_smul_superdiagonalShift m uInv)

/-- Over any ring, a Jordan block of positive size `m > 0` is a unit iff `μ` is a unit. -/
theorem isUnit_jordanFormBlock_iff {μ : R} {m : ℕ} (hm : 0 < m) :
    IsUnit (jordanFormBlock μ m) ↔ IsUnit μ := by
  refine ⟨fun h ↦ ?_, fun hμ ↦ isUnit_jordanFormBlock_of_isUnit hμ m⟩
  obtain ⟨U, hU⟩ := h
  let V : Matrix (Fin m) (Fin m) R := (U⁻¹ : (Matrix (Fin m) (Fin m) R)ˣ).val
  have hUV : jordanFormBlock μ m * V = 1 := by
    rw [← hU]
    exact Units.mul_inv U
  have hVU : V * jordanFormBlock μ m = 1 := by
    rw [← hU]
    exact Units.inv_mul U
  let i₀ : Fin m := ⟨0, hm⟩
  let i₁ : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
  have hleft : V i₀ i₀ * μ = 1 := by
    have h00 := congrFun (congrFun hVU i₀) i₀
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single i₀] at h00
    · simpa [i₀] using h00
    · intro k _ hk
      have hk0 : k ≠ i₀ := hk
      have hk' : (i₀ : ℕ) ≠ (k : ℕ) + 1 := by simp [i₀]
      simp [hk0, hk']
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ i₀))
  have hright : μ * V i₁ i₁ = 1 := by
    have h11 := congrFun (congrFun hUV i₁) i₁
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single i₁] at h11
    · simpa [i₁] using h11
    · intro k _ hk
      have hk1 : i₁ ≠ k := hk.symm
      have hk' : (k : ℕ) ≠ (i₁ : ℕ) + 1 := by
        have := k.isLt
        simp only [i₁]
        omega
      simp [hk1, hk']
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ i₁))
  have hinv_eq : V i₀ i₀ = V i₁ i₁ := by
    calc
      V i₀ i₀ = V i₀ i₀ * (μ * V i₁ i₁) := by rw [hright, mul_one]
      _ = (V i₀ i₀ * μ) * V i₁ i₁ := by rw [mul_assoc]
      _ = V i₁ i₁ := by rw [hleft, one_mul]
  exact ⟨⟨μ, V i₀ i₀, by rw [hinv_eq]; exact hright, hleft⟩, rfl⟩

end JordanBlockUnits

section JordanBlockField

variable {K : Type*} [Field K]

/-- Multiplicative shift factorization of a nonzero Jordan block over a field. -/
theorem jordanFormBlock_eq_smul_mul {μ : K} (hμ : μ ≠ 0) (m : ℕ) :
    jordanFormBlock μ m = μ • (1 + μ⁻¹ • TauCeti.superdiagonalShift m) := by
  rw [jordanFormBlock_def, smul_add, smul_smul, mul_inv_cancel₀ hμ, one_smul]

/-- Explicit truncated Neumann-series inverse of a nonzero Jordan block over a field. -/
theorem inv_jordanFormBlock {μ : K} (hμ : μ ≠ 0) (m : ℕ) :
    (jordanFormBlock μ m)⁻¹ = μ⁻¹ • PaperLib.Matrix.superdiagonalShiftInv m μ⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [jordanFormBlock_eq_smul_mul hμ, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ hμ, one_smul,
    PaperLib.Matrix.one_add_smul_superdiagonalShift_mul_superdiagonalShiftInv]

/-- Entrywise formula for `(jordanFormBlock μ m)⁻¹` when `μ ≠ 0` over a field. -/
@[simp, grind =]
theorem inv_jordanFormBlock_apply {μ : K} (hμ : μ ≠ 0) (m : ℕ) (i j : Fin m) :
    (jordanFormBlock μ m)⁻¹ i j =
      if (i : ℕ) ≤ j then μ⁻¹ * (-μ⁻¹) ^ ((j : ℕ) - i) else 0 := by
  rw [inv_jordanFormBlock hμ m, Matrix.smul_apply, smul_eq_mul,
    PaperLib.Matrix.superdiagonalShiftInv_apply]
  split_ifs <;> simp

/-- The minimal polynomial of `jordanFormBlock μ m` for `m > 0` over a field `K` is
`(X - C μ) ^ m`. -/
theorem minpoly_jordanFormBlock {μ : K} {m : ℕ} (hm : 0 < m) :
    minpoly K (jordanFormBlock μ m) = (X - C μ) ^ m := by
  let J : Matrix (Fin m) (Fin m) K := jordanFormBlock μ m
  let T : Matrix (Fin m) (Fin m) K := TauCeti.superdiagonalShift m
  have hsub : J - algebraMap K (Matrix (Fin m) (Fin m) K) μ = T := by
    rw [Algebra.algebraMap_eq_smul_one, jordanFormBlock_sub_smul]
  have hJpow : aeval J ((X - C μ) ^ m) = 0 := by
    rw [map_pow, map_sub, aeval_X, aeval_C, hsub]
    exact PaperLib.Matrix.superdiagonalShift_pow_self_eq_zero m
  have hcoeff : ∀ (p : K[X]) (k : Fin m), (aeval T p) ⟨0, hm⟩ k = p.coeff (k : ℕ) := by
    intro p k
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp [map_add, hp, hq]
    | monomial j a =>
      rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        Matrix.smul_apply, smul_eq_mul, PaperLib.Matrix.superdiagonalShift_pow_apply,
        Fin.val_mk, zero_add, coeff_monomial]
      by_cases h : j = (k : ℕ) <;> simp [h]
  refine (minpoly.unique K J ((monic_X_sub_C μ).pow m) hJpow fun q hqm hqa ↦ ?_).symm
  let r : K[X] := q.comp (X + C μ)
  have hr : r.Monic := hqm.comp_X_add_C μ
  have hrT : aeval T r = 0 := by
    rw [Polynomial.aeval_comp, map_add, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      add_comm T (μ • 1), ← jordanFormBlock_def]
    exact hqa
  have hdeg_le : m ≤ r.natDegree := by
    by_contra! hlt
    have hzero := hcoeff r ⟨r.natDegree, hlt⟩
    rw [hrT, Matrix.zero_apply] at hzero
    have hlead : r.coeff r.natDegree = 1 := hr.leadingCoeff
    rw [← hzero] at hlead
    exact one_ne_zero hlead.symm
  have hrdeg : r.natDegree = q.natDegree := by
    simp [r, natDegree_comp]
  rw [degree_eq_natDegree ((monic_X_sub_C μ).pow m).ne_zero,
    degree_eq_natDegree hqm.ne_zero, natDegree_pow, natDegree_X_sub_C, mul_one]
  exact Nat.cast_le.mpr (hrdeg ▸ hdeg_le)

end JordanBlockField

/-! ### 3. Nilpotent Jordan partitions of a Jordan block and its inverse -/

section JordanPartitionBlock

/-- Over a commutative ring, `toLin' (jordanFormBlock μ m - μ • 1)` is nilpotent. -/
theorem isNilpotent_toLin'_jordanFormBlock_sub_smul {R : Type*} [CommRing R] (μ : R) (m : ℕ) :
    IsNilpotent (toLin' (jordanFormBlock μ m - μ • (1 : Matrix (Fin m) (Fin m) R))) :=
  (isNilpotent_mulVecLin_iff _).mpr (isNilpotent_jordanFormBlock_sub_smul μ m)

variable {K : Type*} [Field K]

private lemma mem_ker_toLin'_superdiagonalShift_pow_iff (m k : ℕ) (v : Fin m → K) :
    v ∈ LinearMap.ker ((toLin' (TauCeti.superdiagonalShift m : Matrix (Fin m) (Fin m) K)) ^ k) ↔
      ∀ j : Fin m, k ≤ (j : ℕ) → v j = 0 := by
  rw [Matrix.toLin'_apply', ← Matrix.mulVecLin_pow, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hv j hj
    have hi : (j : ℕ) - k < m := by omega
    have hi_eq := congrFun hv ⟨(j : ℕ) - k, hi⟩
    rw [PaperLib.Matrix.superdiagonalShift_pow_mulVec_apply, Pi.zero_apply] at hi_eq
    have hcond : ((⟨(j : ℕ) - k, hi⟩ : Fin m) : ℕ) + k < m := by simp; omega
    simp only [hcond, ↓reduceDIte] at hi_eq
    have hfin : (⟨((⟨(j : ℕ) - k, hi⟩ : Fin m) : ℕ) + k, hcond⟩ : Fin m) = j := by
      ext
      simp
      omega
    simpa [hfin] using hi_eq
  · intro hv
    ext i
    rw [PaperLib.Matrix.superdiagonalShift_pow_mulVec_apply, Pi.zero_apply]
    split_ifs with h
    · exact hv ⟨(i : ℕ) + k, h⟩ (by simp)
    · rfl

/-- The kernel of `(toLin' (jordanFormBlock μ m - μ • 1)) ^ k` has dimension `min k m`. -/
theorem finrank_ker_pow_jordanFormBlock_sub_smul (μ : K) (m k : ℕ) :
    Module.finrank K
        (LinearMap.ker ((toLin' (jordanFormBlock μ m - μ • (1 : Matrix (Fin m) (Fin m) K))) ^ k)) =
      min k m := by
  rw [jordanFormBlock_sub_smul]
  let T : Matrix (Fin m) (Fin m) K := TauCeti.superdiagonalShift m
  let e : LinearMap.ker ((toLin' T) ^ k) ≃ₗ[K] (Fin (min k m) → K) :=
    { toFun := fun ⟨v, _⟩ i ↦ v ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right k m)⟩
      invFun := fun w ↦
        ⟨fun j ↦ if h : (j : ℕ) < min k m then w ⟨j.val, h⟩ else 0, by
          rw [mem_ker_toLin'_superdiagonalShift_pow_iff]
          intro j hj
          have hnot : ¬ (j : ℕ) < min k m := by omega
          simp [hnot]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨v, hv⟩ ↦ by
        ext j
        rw [mem_ker_toLin'_superdiagonalShift_pow_iff] at hv
        by_cases hj : (j : ℕ) < min k m
        · simp [hj]
        · have hkj : k ≤ (j : ℕ) := by
            have := j.isLt
            omega
          simp [hj, hv j hkj]
      right_inv := fun w ↦ by
        ext i
        simp [i.isLt] }
  rw [e.finrank_eq, Module.finrank_fin_fun]

private lemma jordanPartition_parts_of_finrank_eq_min {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {f : Module.End K V} (hf : IsNilpotent f) (m : ℕ)
    (hker : ∀ k, Module.finrank K (LinearMap.ker (f ^ k)) = min k m) :
    (f.jordanPartition hf).parts = if m = 0 then (0 : Multiset ℕ) else {m} := by
  ext a
  rcases a with _ | j
  · rw [Nat.Partition.count_parts_zero]
    split_ifs with hm
    · exact (Multiset.count_zero 0).symm
    · rw [Multiset.count_singleton]
      exact (ite_eq_right (Ne.symm hm)).symm
  · rw [Module.End.count_jordanPartition_parts_succ, hker, hker, hker]
    split_ifs with hm
    · subst hm
      rw [Multiset.count_zero]
      omega
    · rw [Multiset.count_singleton]
      split_ifs <;> omega

/-- The nilpotent Jordan partition of `toLin' (jordanFormBlock μ m - μ • 1)` has parts `{m}` when
`m > 0` and `0` when `m = 0`. -/
theorem jordanPartition_toLin'_jordanFormBlock_sub_smul (μ : K) (m : ℕ)
    (hf : IsNilpotent (toLin' (jordanFormBlock μ m - μ • (1 : Matrix (Fin m) (Fin m) K)))) :
    (Module.End.jordanPartition (toLin' (jordanFormBlock μ m - μ • (1 : Matrix (Fin m) (Fin m) K)))
        hf).parts =
      if m = 0 then (0 : Multiset ℕ) else {m} :=
  jordanPartition_parts_of_finrank_eq_min hf m (finrank_ker_pow_jordanFormBlock_sub_smul μ m)

private lemma inv_jordanFormBlock_sub_smul_inv_eq {μ : K} (hμ : μ ≠ 0) (m : ℕ) :
    ∃ U : Matrix (Fin m) (Fin m) K,
      IsUnit U ∧ Commute U (TauCeti.superdiagonalShift m) ∧
        (jordanFormBlock μ m)⁻¹ - μ⁻¹ • (1 : Matrix (Fin m) (Fin m) K) =
          U * TauCeti.superdiagonalShift m := by
  let J : Matrix (Fin m) (Fin m) K := jordanFormBlock μ m
  let T : Matrix (Fin m) (Fin m) K := TauCeti.superdiagonalShift m
  have hJunit : IsUnit J := isUnit_jordanFormBlock_of_isUnit hμ.isUnit m
  have hJdet : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp hJunit
  have hJinv : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hJdet
  have hJJinv : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hJdet
  have hJT : Commute J T := by
    rw [Commute, SemiconjBy]
    dsimp [J]
    rw [jordanFormBlock_def, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
  have hJinvT : Commute J⁻¹ T := by
    rw [Commute, SemiconjBy]
    calc
      J⁻¹ * T = J⁻¹ * (T * (J * J⁻¹)) := by rw [hJJinv, Matrix.mul_one]
      _ = J⁻¹ * ((T * J) * J⁻¹) := by rw [Matrix.mul_assoc]
      _ = J⁻¹ * ((J * T) * J⁻¹) := by rw [hJT.eq]
      _ = ((J⁻¹ * J) * T) * J⁻¹ := by simp only [Matrix.mul_assoc]
      _ = T * J⁻¹ := by rw [hJinv, Matrix.one_mul]
  have hUunit : IsUnit ((-μ⁻¹) • J⁻¹) := by
    refine ⟨⟨(-μ⁻¹) • J⁻¹, (-μ) • J, ?_, ?_⟩, rfl⟩
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul_neg, inv_mul_cancel₀ hμ, one_smul,
        hJinv]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul_neg, mul_inv_cancel₀ hμ, one_smul,
        hJJinv]
  refine ⟨(-μ⁻¹) • J⁻¹, hUunit, hJinvT.smul_left (-μ⁻¹), ?_⟩
  rw [Matrix.smul_mul]
  have hTJ : (TauCeti.superdiagonalShift m : Matrix (Fin m) (Fin m) K) = J - μ • 1 :=
    (jordanFormBlock_sub_smul μ m).symm
  rw [hTJ, mul_sub, hJinv, Matrix.mul_smul, Matrix.mul_one, smul_sub, smul_smul, neg_mul,
    inv_mul_cancel₀ hμ, neg_smul, neg_smul, one_smul]
  abel

/-- When `μ ≠ 0` over a field, `toLin' ((jordanFormBlock μ m)⁻¹ - μ⁻¹ • 1)` is nilpotent. -/
theorem isNilpotent_inv_jordanFormBlock_sub_smul_inv {μ : K} (hμ : μ ≠ 0) (m : ℕ) :
    IsNilpotent (toLin' ((jordanFormBlock μ m)⁻¹ - μ⁻¹ • (1 : Matrix (Fin m) (Fin m) K))) := by
  obtain ⟨U, -, hcomm, heq⟩ := inv_jordanFormBlock_sub_smul_inv_eq hμ m
  refine (isNilpotent_mulVecLin_iff _).mpr ⟨m, ?_⟩
  rw [heq, hcomm.mul_pow, PaperLib.Matrix.superdiagonalShift_pow_self_eq_zero, mul_zero]

/-- For `μ ≠ 0`, `(toLin' ((jordanFormBlock μ m)⁻¹ - μ⁻¹ • 1)) ^ k` has kernel equal to that of
`(toLin' (jordanFormBlock μ m - μ • 1)) ^ k`, hence dimension `min k m`. -/
theorem finrank_ker_pow_inv_jordanFormBlock_sub_smul_inv {μ : K} (hμ : μ ≠ 0) (m k : ℕ) :
    Module.finrank K
        (LinearMap.ker
          ((toLin' ((jordanFormBlock μ m)⁻¹ - μ⁻¹ • (1 : Matrix (Fin m) (Fin m) K))) ^ k)) =
      min k m := by
  obtain ⟨U, hU, hcomm, heq⟩ := inv_jordanFormBlock_sub_smul_inv_eq hμ m
  have hker :
      LinearMap.ker
          ((toLin' ((jordanFormBlock μ m)⁻¹ - μ⁻¹ • (1 : Matrix (Fin m) (Fin m) K))) ^ k) =
        LinearMap.ker
          ((toLin' (jordanFormBlock μ m - μ • (1 : Matrix (Fin m) (Fin m) K))) ^ k) := by
    rw [heq, jordanFormBlock_sub_smul, Matrix.toLin'_apply', Matrix.toLin'_apply',
      ← Matrix.mulVecLin_pow, ← Matrix.mulVecLin_pow, hcomm.mul_pow, Matrix.mulVecLin_mul]
    exact LinearMap.ker_comp_of_ker_eq_bot _
      (LinearMap.ker_eq_bot_of_injective (Matrix.mulVec_injective_iff_isUnit.mpr (hU.pow k)))
  rw [hker]
  exact finrank_ker_pow_jordanFormBlock_sub_smul μ m k

/-- For `μ ≠ 0`, `toLin' ((jordanFormBlock μ m)⁻¹ - μ⁻¹ • 1)` has the exact same Jordan partition
as `toLin' (jordanFormBlock μ m - μ • 1)`. -/
theorem jordanPartition_toLin'_inv_jordanFormBlock_sub_smul_inv {μ : K} (hμ : μ ≠ 0) (m : ℕ)
    (hf : IsNilpotent (toLin' ((jordanFormBlock μ m)⁻¹ - μ⁻¹ • (1 : Matrix (Fin m) (Fin m) K)))) :
    (Module.End.jordanPartition
        (toLin' ((jordanFormBlock μ m)⁻¹ - μ⁻¹ • (1 : Matrix (Fin m) (Fin m) K))) hf).parts =
      if m = 0 then (0 : Multiset ℕ) else {m} :=
  jordanPartition_parts_of_finrank_eq_min hf m
    (finrank_ker_pow_inv_jordanFormBlock_sub_smul_inv hμ m)

end JordanPartitionBlock

/-! ### 4. Block-diagonal Jordan direct sums -/

section JordanDirectSum

private lemma sum_fin_length_snd {R : Type*} (blocks : List (R × ℕ)) :
    (∑ k : Fin blocks.length, (blocks[k]).2) = (blocks.map Prod.snd).sum := by
  induction blocks with
  | nil => simp
  | cons b bs ih =>
    refine (Fin.sum_univ_succ _).trans ?_
    rw [List.map_cons, List.sum_cons]
    exact congrArg (b.2 + ·) ih

/-- Canonical equivalence between the disjoint union of block index sets `Σ k, Fin (blocks[k]).2`
and `Fin (blocks.map Prod.snd).sum`. -/
def jordanListEquiv {R : Type*} (blocks : List (R × ℕ)) :
    (Σ k : Fin blocks.length, Fin (blocks[k]).2) ≃ Fin (blocks.map Prod.snd).sum :=
  finSigmaFinEquiv.trans (finCongr (sum_fin_length_snd blocks))

/-- Definitional expansion of `Matrix.jordanListEquiv`. -/
theorem jordanListEquiv_def {R : Type*} (blocks : List (R × ℕ))
    (h : (∑ k : Fin blocks.length, (blocks[k]).2) = (blocks.map Prod.snd).sum) :
    jordanListEquiv blocks = finSigmaFinEquiv.trans (finCongr h) := by
  rfl

/-- Coordinate value of `Matrix.jordanListEquiv`. -/
@[simp, grind =]
theorem jordanListEquiv_apply {R : Type*} (blocks : List (R × ℕ))
    (p : Σ k : Fin blocks.length, Fin (blocks[k]).2) :
    (jordanListEquiv blocks p : ℕ) =
      ∑ i : Fin p.1, (blocks[Fin.castLE p.1.isLt.le i]).2 + p.2 := by
  rw [jordanListEquiv_def blocks (sum_fin_length_snd blocks), Equiv.trans_apply, finCongr_apply,
    Fin.val_cast, finSigmaFinEquiv_apply]

/-- Block-diagonal direct sum of upper-triangular Jordan blocks indexed by a list
`blocks : List (R × ℕ)`, embedded into `Fin (blocks.map Prod.snd).sum`. -/
def jordanBlockDirectSum {R : Type*} [Semiring R] (blocks : List (R × ℕ)) :
    Matrix (Fin (blocks.map Prod.snd).sum) (Fin (blocks.map Prod.snd).sum) R :=
  (Matrix.blockDiagonal' fun k : Fin blocks.length ↦
      jordanFormBlock (blocks[k]).1 (blocks[k]).2).reindex
    (jordanListEquiv blocks) (jordanListEquiv blocks)

/-- Definitional expansion of `Matrix.jordanBlockDirectSum`. -/
theorem jordanBlockDirectSum_def {R : Type*} [Semiring R] (blocks : List (R × ℕ)) :
    jordanBlockDirectSum blocks =
      (Matrix.blockDiagonal' fun k : Fin blocks.length ↦
          jordanFormBlock (blocks[k]).1 (blocks[k]).2).reindex
        (jordanListEquiv blocks) (jordanListEquiv blocks) := by
  rfl

/-- Entrywise evaluation of `Matrix.jordanBlockDirectSum` via `(jordanListEquiv blocks).symm`. -/
@[simp, grind =]
theorem jordanBlockDirectSum_apply {R : Type*} [Semiring R] (blocks : List (R × ℕ))
    (i j : Fin (blocks.map Prod.snd).sum) :
    jordanBlockDirectSum blocks i j =
      (Matrix.blockDiagonal' fun k : Fin blocks.length ↦
          jordanFormBlock (blocks[k]).1 (blocks[k]).2)
        ((jordanListEquiv blocks).symm i) ((jordanListEquiv blocks).symm j) := by
  rfl

private lemma jordanListEquiv_map {R S : Type*} (f : R → S) (blocks : List (R × ℕ))
    (k : Fin blocks.length) (a : Fin (blocks[k]).2) :
    finCongr (by simp [Function.comp_def] :
        ((blocks.map fun b ↦ (f b.1, b.2)).map Prod.snd).sum = (blocks.map Prod.snd).sum)
      (jordanListEquiv (blocks.map fun b ↦ (f b.1, b.2))
        ⟨⟨k.val, by simp⟩, Fin.cast (by simp) a⟩) =
      jordanListEquiv blocks ⟨k, a⟩ := by
  ext
  simp only [finCongr_apply, Fin.val_cast, jordanListEquiv_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

private lemma jordanBlockDirectSum_map_of {R S : Type*} [Semiring R] [Semiring S]
    (f : R → S) (hf0 : f 0 = 0) (hf1 : f 1 = 1) (blocks : List (R × ℕ)) :
    (jordanBlockDirectSum blocks).map f =
      (jordanBlockDirectSum (blocks.map fun b ↦ (f b.1, b.2))).reindex
        (finCongr (by simp [Function.comp_def]))
        (finCongr (by simp [Function.comp_def])) := by
  ext i j
  obtain ⟨⟨k₁, a₁⟩, rfl⟩ := (jordanListEquiv blocks).surjective i
  obtain ⟨⟨k₂, a₂⟩, rfl⟩ := (jordanListEquiv blocks).surjective j
  have h1 := congrArg (finCongr (by simp [Function.comp_def] :
    ((blocks.map fun b ↦ (f b.1, b.2)).map Prod.snd).sum = (blocks.map Prod.snd).sum)).symm
    (jordanListEquiv_map f blocks k₁ a₁)
  have h2 := congrArg (finCongr (by simp [Function.comp_def] :
    ((blocks.map fun b ↦ (f b.1, b.2)).map Prod.snd).sum = (blocks.map Prod.snd).sum)).symm
    (jordanListEquiv_map f blocks k₂ a₂)
  simp only [Equiv.symm_apply_apply] at h1 h2
  rw [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply, ← h1, ← h2]
  simp only [jordanBlockDirectSum_apply, Equiv.symm_apply_apply]
  by_cases hk : k₁ = k₂
  · subst hk
    simp only [Matrix.blockDiagonal'_apply_eq, jordanFormBlock_apply, Fin.ext_iff, Fin.val_cast]
    split_ifs <;> simp [hf0, hf1]
  · have hne : (⟨k₁.val, by simp⟩ : Fin (blocks.map fun b ↦ (f b.1, b.2)).length) ≠
        ⟨k₂.val, by simp⟩ := fun h ↦ hk (Fin.ext (Fin.mk.inj h))
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk, Matrix.blockDiagonal'_apply_ne _ _ _ hne, hf0]

/-- Entrywise application of a `0`- and `1`-preserving map commutes with
`Matrix.jordanBlockDirectSum` up to canonical list-sum reindexing. -/
theorem jordanBlockDirectSum_map {R S F : Type*} [Semiring R] [Semiring S] [FunLike F R S]
    [ZeroHomClass F R S] [OneHomClass F R S] (f : F) (blocks : List (R × ℕ)) :
    (jordanBlockDirectSum blocks).map f =
      (jordanBlockDirectSum (blocks.map fun b ↦ (f b.1, b.2))).reindex
        (finCongr (by simp [Function.comp_def]))
        (finCongr (by simp [Function.comp_def])) :=
  jordanBlockDirectSum_map_of f (map_zero f) (map_one f) blocks

/-- Entrywise `star` commutes with `Matrix.jordanBlockDirectSum` over a `StarRing`. -/
theorem jordanBlockDirectSum_map_star {R : Type*} [Semiring R] [StarRing R]
    (blocks : List (R × ℕ)) :
    (jordanBlockDirectSum blocks).map star =
      (jordanBlockDirectSum (blocks.map fun b ↦ (star b.1, b.2))).reindex
        (finCongr (by simp [Function.comp_def]))
        (finCongr (by simp [Function.comp_def])) :=
  jordanBlockDirectSum_map_of star (star_zero R) (star_one R) blocks

/-- Specialization of `Matrix.jordanBlockDirectSum` to a singleton block list `[(μ, m)]`. -/
theorem jordanBlockDirectSum_singleton {R : Type*} [Semiring R] (μ : R) (m : ℕ) :
    jordanBlockDirectSum [(μ, m)] =
      (jordanFormBlock μ m).reindex (finCongr (by simp)) (finCongr (by simp)) := by
  have hsum : (([(μ, m)] : List (R × ℕ)).map Prod.snd).sum = m := by simp
  have hsymm (a : Fin m) :
      (jordanListEquiv [(μ, m)]).symm ((finCongr hsum).symm a) =
        ⟨⟨0, by simp⟩, Fin.cast (by simp) a⟩ := by
    rw [Equiv.symm_apply_eq]
    ext
    rw [jordanListEquiv_apply, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_cast]
    dsimp
    simp
  ext i j
  obtain ⟨a₁, rfl⟩ := (finCongr hsum).symm.surjective i
  obtain ⟨a₂, rfl⟩ := (finCongr hsum).symm.surjective j
  rw [jordanBlockDirectSum_apply, hsymm, hsymm, Matrix.blockDiagonal'_apply_eq]
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, jordanFormBlock_apply]

private lemma prod_fin_length_eq_list_map_prod {R M : Type*} [CommMonoid M] (blocks : List (R × ℕ))
    (g : R × ℕ → M) :
    (∏ k : Fin blocks.length, g blocks[k]) = (blocks.map g).prod := by
  induction blocks with
  | nil => simp
  | cons b bs ih =>
    refine (Fin.prod_univ_succ _).trans ?_
    rw [List.map_cons, List.prod_cons]
    exact congrArg (g b * ·) ih

section CommRing

variable {R : Type*} [CommRing R]

/-- The determinant of `jordanBlockDirectSum blocks` is the product of `b.1 ^ b.2` over
`b ∈ blocks`. -/
@[simp]
theorem det_jordanBlockDirectSum (blocks : List (R × ℕ)) :
    (jordanBlockDirectSum blocks).det = (blocks.map fun b ↦ b.1 ^ b.2).prod := by
  rw [jordanBlockDirectSum_def, Matrix.det_reindex_self, Matrix.det_blockDiagonal']
  simp only [det_jordanFormBlock]
  exact prod_fin_length_eq_list_map_prod blocks fun b ↦ b.1 ^ b.2

/-- The characteristic polynomial of `jordanBlockDirectSum blocks` is the product of
`(X - C b.1) ^ b.2` over `b ∈ blocks`. -/
@[simp]
theorem charpoly_jordanBlockDirectSum (blocks : List (R × ℕ)) :
    (jordanBlockDirectSum blocks).charpoly = (blocks.map fun b ↦ (X - C b.1) ^ b.2).prod := by
  rw [jordanBlockDirectSum_def, Matrix.charpoly_reindex]
  have hcm :
      (Matrix.blockDiagonal' fun k : Fin blocks.length ↦
          jordanFormBlock (blocks[k]).1 (blocks[k]).2).charmatrix =
        Matrix.blockDiagonal' fun k : Fin blocks.length ↦
          (jordanFormBlock (blocks[k]).1 (blocks[k]).2).charmatrix := by
    refine Matrix.ext fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ ?_
    by_cases hij : i₁ = i₂
    · subst hij
      by_cases hjj : j₁ = j₂
      · subst hjj
        simp
      · have hne : (⟨i₁, j₁⟩ : Σ k : Fin blocks.length, Fin (blocks[k]).2) ≠ ⟨i₁, j₂⟩ :=
          fun h ↦ hjj (eq_of_heq (Sigma.mk.inj h).2)
        simp [hne, hjj]
    · have hne : (⟨i₁, j₁⟩ : Σ k : Fin blocks.length, Fin (blocks[k]).2) ≠ ⟨i₂, j₂⟩ :=
        fun h ↦ hij (Sigma.mk.inj h).1
      rw [Matrix.charmatrix_apply_ne _ _ _ hne, Matrix.blockDiagonal'_apply_ne _ _ _ hij,
        Matrix.blockDiagonal'_apply_ne _ _ _ hij, map_zero, neg_zero]
  rw [Matrix.charpoly, hcm, Matrix.det_blockDiagonal']
  change (∏ k : Fin blocks.length, (jordanFormBlock (blocks[k]).1 (blocks[k]).2).charpoly) = _
  simp only [charpoly_jordanFormBlock]
  exact prod_fin_length_eq_list_map_prod blocks fun b ↦ (X - C b.1) ^ b.2

/-- Over any commutative ring, `jordanBlockDirectSum blocks` is a unit iff every positive-size
block has a unit eigenvalue parameter. -/
theorem isUnit_jordanBlockDirectSum_iff (blocks : List (R × ℕ)) :
    IsUnit (jordanBlockDirectSum blocks) ↔ ∀ b ∈ blocks, 0 < b.2 → IsUnit b.1 := by
  rw [Matrix.isUnit_iff_isUnit_det, det_jordanBlockDirectSum, ← prod_fin_length_eq_list_map_prod,
    IsUnit.prod_iff]
  constructor
  · intro h b hb hm
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
    exact (isUnit_pow_iff hm.ne').mp (h ⟨k, hk⟩ (Finset.mem_univ _))
  · intro h k _
    rcases Nat.eq_zero_or_pos (blocks[k]).2 with hm0 | hmpos
    · rw [hm0, pow_zero]
      exact isUnit_one
    · exact (h blocks[k] (List.getElem_mem k.isLt) hmpos).pow _

end CommRing

/-- Over a field, when every positive-size block has nonzero eigenvalue parameter, the inverse of
`jordanBlockDirectSum blocks` is the reindexed block-diagonal matrix of truncated Neumann inverses
`μ⁻¹ • PaperLib.Matrix.superdiagonalShiftInv m μ⁻¹`. -/
theorem inv_jordanBlockDirectSum {K : Type*} [Field K] {blocks : List (K × ℕ)}
    (hblocks : ∀ b ∈ blocks, 0 < b.2 → b.1 ≠ 0) :
    (jordanBlockDirectSum blocks)⁻¹ =
      (Matrix.blockDiagonal' fun k : Fin blocks.length ↦
          (blocks[k]).1⁻¹ •
            PaperLib.Matrix.superdiagonalShiftInv (blocks[k]).2 (blocks[k]).1⁻¹).reindex
        (jordanListEquiv blocks) (jordanListEquiv blocks) := by
  refine Matrix.inv_eq_right_inv ?_
  let eR := Matrix.reindexRingEquiv K (jordanListEquiv blocks)
  change eR (Matrix.blockDiagonal' fun k : Fin blocks.length ↦
      jordanFormBlock (blocks[k]).1 (blocks[k]).2) *
    eR (Matrix.blockDiagonal' fun k : Fin blocks.length ↦
      (blocks[k]).1⁻¹ •
        PaperLib.Matrix.superdiagonalShiftInv (blocks[k]).2 (blocks[k]).1⁻¹) = 1
  rw [← map_mul eR, ← Matrix.blockDiagonal'_mul]
  have hmul :
      (Matrix.blockDiagonal' fun k : Fin blocks.length ↦
          jordanFormBlock (blocks[k]).1 (blocks[k]).2 *
            ((blocks[k]).1⁻¹ •
              PaperLib.Matrix.superdiagonalShiftInv (blocks[k]).2 (blocks[k]).1⁻¹)) =
        1 := by
    rw [← Matrix.blockDiagonal'_one]
    congr 1
    funext k
    rcases Nat.eq_zero_or_pos (blocks[k]).2 with hm0 | hmpos
    · have hempty : IsEmpty (Fin (blocks[k]).2) := ⟨fun i ↦ by have := i.isLt; omega⟩
      ext i
      exact hempty.elim i
    · have hk0 : (blocks[k]).1 ≠ 0 := hblocks blocks[k] (List.getElem_mem k.isLt) hmpos
      rw [← inv_jordanFormBlock hk0 (blocks[k]).2]
      exact Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_jordanFormBlock_of_isUnit hk0.isUnit _))
  rw [hmul, map_one]

end JordanDirectSum

/-! ### 5. Concrete nontrivial rational witnesses -/

section RatWitnesses

/-- Concrete `Fin 3` rational witness for `jordanFormBlock (2 : ℚ) 3`: determinant, characteristic
polynomial, minimal polynomial, explicit Neumann-series inverse, and inverse identity. -/
theorem jordanFormBlock_fin_three_rat_witness :
    (jordanFormBlock (2 : ℚ) 3).det = 8 ∧
      (jordanFormBlock (2 : ℚ) 3).charpoly = (X - C 2) ^ 3 ∧
      minpoly ℚ (jordanFormBlock (2 : ℚ) 3) = (X - C 2) ^ 3 ∧
      (jordanFormBlock (2 : ℚ) 3)⁻¹ = Matrix.of (fun i j : Fin 3 ↦
        if i = j then (1 / 2 : ℚ)
        else if (i : ℕ) + 1 = j then -1 / 4
        else if (i : ℕ) + 2 = j then 1 / 8
        else 0) ∧
      jordanFormBlock (2 : ℚ) 3 * (jordanFormBlock (2 : ℚ) 3)⁻¹ = 1 := by
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have hinv_eq :
      (jordanFormBlock (2 : ℚ) 3)⁻¹ = Matrix.of (fun i j : Fin 3 ↦
        if i = j then (1 / 2 : ℚ)
        else if (i : ℕ) + 1 = j then -1 / 4
        else if (i : ℕ) + 2 = j then 1 / 8
        else 0) := by
    ext i j
    rw [inv_jordanFormBlock_apply h2 3 i j, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> norm_num
  refine ⟨?_, ?_, minpoly_jordanFormBlock (by decide), hinv_eq, ?_⟩
  · rw [det_jordanFormBlock]
    norm_num
  · rw [charpoly_jordanFormBlock]
  · exact Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_jordanFormBlock_of_isUnit h2.isUnit 3))

/-- Concrete `Fin 3` rational witness separating minimal polynomials of Jordan direct sums with
identical determinant and characteristic polynomial: `jordanBlockDirectSum [(2, 2), (2, 1)]` has
minimal polynomial `(X - C 2) ^ 2` whereas `jordanBlockDirectSum [(2, 3)]` has minimal polynomial
`(X - C 2) ^ 3`. -/
theorem jordanBlockDirectSum_rat_minpoly_ne_witness :
    let A := jordanBlockDirectSum [((2 : ℚ), 2), (2, 1)]
    let B := jordanBlockDirectSum [((2 : ℚ), 3)]
    A.det = 8 ∧ B.det = 8 ∧
      A.charpoly = (X - C 2) ^ 3 ∧ B.charpoly = (X - C 2) ^ 3 ∧
      minpoly ℚ A = (X - C 2) ^ 2 ∧ minpoly ℚ B = (X - C 2) ^ 3 ∧
      minpoly ℚ A ≠ minpoly ℚ B := by
  intro A B
  have hdetA : A.det = 8 := by simp [A]; norm_num
  have hdetB : B.det = 8 := by simp [B]; norm_num
  have hcharA : A.charpoly = (X - C 2) ^ 3 := by simp [A]; ring
  have hcharB : B.charpoly = (X - C 2) ^ 3 := by simp [B]
  have hminB : minpoly ℚ B = (X - C 2) ^ 3 := by
    have hsumB : 3 = (([((2 : ℚ), 3)] : List (ℚ × ℕ)).map Prod.snd).sum := by simp
    have hB : B = (jordanFormBlock (2 : ℚ) 3).reindex (finCongr hsumB) (finCongr hsumB) :=
      jordanBlockDirectSum_singleton 2 3
    rw [hB]
    have hconj :
        ((jordanFormBlock (2 : ℚ) 3).reindex (finCongr hsumB) (finCongr hsumB)) =
          Matrix.reindexAlgEquiv ℚ ℚ (finCongr hsumB) (jordanFormBlock (2 : ℚ) 3) := rfl
    rw [hconj, minpoly.algEquiv_eq]
    exact minpoly_jordanFormBlock (by decide)
  let blocks : List (ℚ × ℕ) := [((2 : ℚ), 2), (2, 1)]
  let M : Matrix (Σ k : Fin blocks.length, Fin (blocks[k]).2)
      (Σ k : Fin blocks.length, Fin (blocks[k]).2) ℚ :=
    Matrix.blockDiagonal' fun k : Fin blocks.length ↦ jordanFormBlock (blocks[k]).1 (blocks[k]).2
  have hA_eq : A = Matrix.reindexAlgEquiv ℚ ℚ (jordanListEquiv blocks) M := rfl
  have hM_sq : aeval M ((X - C (2 : ℚ)) ^ 2) = 0 := by
    rw [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
    have hsub :
        M - (2 : ℚ) • 1 =
          Matrix.blockDiagonal' fun k : Fin blocks.length ↦
            (TauCeti.superdiagonalShift (blocks[k]).2 :
              Matrix (Fin (blocks[k]).2) (Fin (blocks[k]).2) ℚ) := by
      rw [← Matrix.blockDiagonal'_one, ← Matrix.blockDiagonal'_smul, ← Matrix.blockDiagonal'_sub]
      congr 1
      funext k
      fin_cases k
      · simp [blocks, jordanFormBlock_sub_smul]
      · ext i j
        fin_cases i
        fin_cases j
        simp [blocks, TauCeti.superdiagonalShift_apply]
    rw [hsub, ← Matrix.blockDiagonal'_pow]
    rw [show ((fun k : Fin blocks.length ↦
            (TauCeti.superdiagonalShift (blocks[k]).2 :
              Matrix (Fin (blocks[k]).2) (Fin (blocks[k]).2) ℚ)) ^ 2) = 0 from by
      funext k
      dsimp
      fin_cases k
      · exact PaperLib.Matrix.superdiagonalShift_pow_self_eq_zero 2
      · exact PaperLib.Matrix.superdiagonalShift_pow_eq_zero_of_le (by decide)]
    exact Matrix.blockDiagonal'_zero
  have hA_sq : aeval A ((X - C (2 : ℚ)) ^ 2) = 0 := by
    rw [hA_eq, aeval_algHom_apply, hM_sq, map_zero]
  have hM_one : aeval M (X - C (2 : ℚ)) ≠ 0 := by
    rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
    intro h
    have h01 := congrFun (congrFun h ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩)
      ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
    simp [M, blocks] at h01
  have hA_one : aeval A (X - C (2 : ℚ)) ≠ 0 := by
    rw [hA_eq, aeval_algHom_apply]
    intro h
    exact hM_one ((Matrix.reindexAlgEquiv ℚ ℚ (jordanListEquiv blocks)).injective
      (h.trans (map_zero _).symm))
  have hminA : minpoly ℚ A = (X - C 2) ^ 2 := by
    have hdvd2 : minpoly ℚ A ∣ (X - C (2 : ℚ)) ^ 2 := minpoly.dvd ℚ A hA_sq
    obtain ⟨i, hi, hass⟩ :=
      (dvd_prime_pow (Polynomial.irreducible_X_sub_C (2 : ℚ)).prime 2).mp hdvd2
    have hmon : (minpoly ℚ A).Monic := minpoly.monic (Matrix.isIntegral A)
    have hmin_eq : minpoly ℚ A = (X - C (2 : ℚ)) ^ i :=
      Polynomial.eq_of_monic_of_associated hmon ((monic_X_sub_C 2).pow i) hass
    have haeval_min : aeval A (minpoly ℚ A) = 0 := minpoly.aeval ℚ A
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [hmin_eq, pow_zero, map_one] at haeval_min
      have h00 := congrFun (congrFun haeval_min ⟨0, by decide⟩) ⟨0, by decide⟩
      simp at h00
    · rw [hmin_eq, pow_one] at haeval_min
      exact absurd haeval_min hA_one
    · exact hmin_eq
  refine ⟨hdetA, hdetB, hcharA, hcharB, hminA, hminB, ?_⟩
  rw [hminA, hminB]
  intro h
  have := congrArg Polynomial.natDegree h
  simp at this

end RatWitnesses

end Matrix

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck

import Mathlib.Tactic.FinCases

/-!
# Negacirculant Matrices and Four-Negacirculant Self-Dual Codes

This module develops the theory of negacirculant matrices over general rings and the
four-negacirculant construction of Euclidean self-dual linear codes over fields:

1. **Negacirculant matrices (`Matrix.negacirculant`)**: for `r : Fin n → R`, the `(i, j)` entry is
   `r (j - i)` when `i ≤ j` and `-r (j - i)` when `j < i`. We establish its `@[simp, grind =]`
   evaluation API, injectivity, linearity, identity, map under ring homomorphisms, transpose
   formula, closure and commutativity under matrix multiplication over commutative rings, and the
   predicate `Matrix.IsNegacirculant`.
2. **Four-negacirculant matrices and codes (`CodingTheory.fourNegacirculantRightBlock`,
   `CodingTheory.fourNegacirculantMatrix`, `CodingTheory.fourNegacirculantCode`)**: for
   `n × n` matrices `A` and `B`, the systematic `[I_{2n} | [[A, B], [-Bᵀ, Aᵀ]]]` matrix of size
   `2n × 4n` has linearly independent rows over any ring, hence rank `2n` and code dimension
   `2n` over any field. When `A` and `B` are negacirculant over a commutative ring and satisfy
   `A * Aᵀ + B * Bᵀ = -1`, the generator matrix satisfies `G * Gᵀ = 0`; over a field, the
   resulting `[4n, 2n]` code is Euclidean self-dual.
3. **Nontrivial positive and negative examples**: over `ZMod 3`, `n = 1` with `rA = ![1]`,
   `rB = ![1]` produces the `[4, 2]` ternary self-dual tetracode, and `n = 2` with
   `rA = ![1, 0]`, `rB = ![0, 1]` produces an `[8, 4]` ternary self-dual code, whereas `n = 1`
   with `rA = ![1]`, `rB = ![0]` fails self-duality.

## Main declarations

* `Matrix.negacirculant`, `Matrix.negacirculant_def`, `Matrix.negacirculant_apply`,
  `Matrix.negacirculant_apply_of_le`, `Matrix.negacirculant_apply_of_lt`,
  `Matrix.negacirculant_row_zero`, `Matrix.negacirculant_injective`, `Matrix.negacirculant_inj`,
  `Matrix.negacirculant_zero`, `Matrix.negacirculant_add`, `Matrix.negacirculant_neg`,
  `Matrix.negacirculant_sub`, `Matrix.negacirculant_smul`, `Matrix.negacirculant_ite_one`,
  `Matrix.negacirculant_one`, `Matrix.negacirculant_map`, `Matrix.negacirculant_transpose`,
  `Matrix.negacirculant_transpose_neZero`, `Matrix.negacirculant_mul_negacirculant`,
  `Matrix.negacirculant_commute`, `Matrix.negacirculant_commute_transpose`,
  `Matrix.negacirculant_transpose_mul_self_eq_mul_transpose`, `Matrix.IsNegacirculant`,
  `Matrix.isNegacirculant_iff`, `Matrix.isNegacirculant_negacirculant`,
  `Matrix.IsNegacirculant.add`, `Matrix.IsNegacirculant.neg`, `Matrix.IsNegacirculant.smul`,
  `Matrix.IsNegacirculant.transpose`, `Matrix.IsNegacirculant.mul`,
  `Matrix.IsNegacirculant.commute`.
* `CodingTheory.fourNegacirculantRightBlock`, `CodingTheory.fourNegacirculantRightBlock_def`,
  `CodingTheory.fourNegacirculantRightBlock_apply_topLeft`,
  `CodingTheory.fourNegacirculantRightBlock_apply_topRight`,
  `CodingTheory.fourNegacirculantRightBlock_apply_botLeft`,
  `CodingTheory.fourNegacirculantRightBlock_apply_botRight`,
  `CodingTheory.fourNegacirculantRightBlock_eq_reindex_fromBlocks`,
  `CodingTheory.fourNegacirculantMatrix`, `CodingTheory.fourNegacirculantMatrix_def`,
  `CodingTheory.fourNegacirculantMatrix_apply_left`,
  `CodingTheory.fourNegacirculantMatrix_apply_right`,
  `CodingTheory.fourNegacirculantMatrix_apply_topLeft`,
  `CodingTheory.fourNegacirculantMatrix_apply_topRight`,
  `CodingTheory.fourNegacirculantMatrix_apply_botLeft`,
  `CodingTheory.fourNegacirculantMatrix_apply_botRight`,
  `CodingTheory.fourNegacirculantMatrix_eq_reindex_fromCols_rightBlock`,
  `CodingTheory.fourNegacirculantMatrix_eq_reindex_fromCols`,
  `CodingTheory.fourNegacirculantCode`, `CodingTheory.fourNegacirculantCode_def`,
  `CodingTheory.linearIndependent_row_fourNegacirculantMatrix`,
  `CodingTheory.isGeneratorMatrix_fourNegacirculantMatrix`,
  `CodingTheory.rank_fourNegacirculantMatrix`, `CodingTheory.finrank_fourNegacirculantCode`,
  `CodingTheory.fourNegacirculantMatrix_mul_transpose_eq_zero_of_commute`,
  `CodingTheory.fourNegacirculantMatrix_mul_transpose_eq_zero`,
  `CodingTheory.fourNegacirculantMatrix_mul_transpose_eq_zero_of_isNegacirculant`,
  `CodingTheory.isSelfDual_fourNegacirculantCode`,
  `CodingTheory.isSelfDual_fourNegacirculantCode_of_isNegacirculant`.
* `CodingTheory.isSelfDual_fourNegacirculantCode_zmod3_one`,
  `CodingTheory.finrank_fourNegacirculantCode_zmod3_one`,
  `CodingTheory.isSelfDual_fourNegacirculantCode_zmod3_two`,
  `CodingTheory.finrank_fourNegacirculantCode_zmod3_two`,
  `CodingTheory.not_isSelfDual_fourNegacirculantCode_zmod3_one`.

## References

* Makoto Araya, Masaaki Harada, Koji Momihara, *Hadamard matrices related to a certain series of
  ternary self-dual codes*, arXiv:2205.15498 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### Negacirculant matrices -/

section Negacirculant

private def negSign {n : ℕ} (i j : Fin n) : ℤ :=
  if i ≤ j then 1 else -1

private theorem val_sub_eq_ite {n : ℕ} (a b : Fin n) :
    (a - b).val = if b ≤ a then a.val - b.val else n + a.val - b.val := by
  split_ifs with h
  · exact Fin.coe_sub_iff_le.mpr h
  · exact Fin.coe_sub_iff_lt.mpr (lt_of_not_ge h)

private theorem sub_val_self {n : ℕ} (i : Fin n) : (i - i).val = 0 := by
  rw [Fin.sub_val_of_le (le_refl i), Nat.sub_self]

private theorem sub_ne_zero_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) : (j - i).val ≠ 0 := by
  rw [val_sub_eq_ite]
  have hi : i.val < n := i.isLt
  have hj : j.val < n := j.isLt
  split_ifs <;> intro h <;> exact hij (Fin.ext (by omega))

private theorem neg_sub_eq_sub {n : ℕ} (i j : Fin n) : -(j - i) = i - j := by
  ext
  rw [Fin.val_neg', val_sub_eq_ite, val_sub_eq_ite]
  have hi : i.val < n := i.isLt
  have hj : j.val < n := j.isLt
  split_ifs
  · have hji : j.val - i.val = 0 := by omega
    rw [hji, Nat.sub_zero, Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · exfalso
    omega

private theorem negSign_mul_negSign {n : ℕ} (i k j : Fin n) :
    negSign i k * negSign k j = negSign i j * negSign (k - i) (j - i) := by
  simp only [negSign, Fin.le_def, val_sub_eq_ite]
  have hk : k.val < n := k.isLt
  have hj : j.val < n := j.isLt
  by_cases hik : i.val ≤ k.val <;> by_cases hkj : k.val ≤ j.val <;> by_cases hij : i.val ≤ j.val
  all_goals simp only [hik, hkj, hij, ↓reduceIte]
  all_goals split_ifs <;> omega

private theorem subLeft_le_iff_le {n : ℕ} (m k : Fin n) : m - k ≤ m ↔ k ≤ m := by
  simp only [Fin.le_def, val_sub_eq_ite]
  have hk : k.val < n := k.isLt
  split_ifs <;> omega

/-- The `n × n` negacirculant matrix generated by row `r : Fin n → R`, whose `(i, j)` entry is
`r (j - i)` if `i ≤ j` and `-r (j - i)` if `j < i`. -/
@[expose]
def negacirculant {n : ℕ} {R : Type*} [Neg R] (r : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i ≤ j then r (j - i) else -r (j - i)

/-- Defining equation for `Matrix.negacirculant`. -/
theorem negacirculant_def {n : ℕ} {R : Type*} [Neg R] (r : Fin n → R) :
    negacirculant r = Matrix.of fun i j ↦ if i ≤ j then r (j - i) else -r (j - i) :=
  rfl

/-- Entrywise evaluation of `Matrix.negacirculant`. -/
@[simp, grind =]
theorem negacirculant_apply {n : ℕ} {R : Type*} [Neg R] (r : Fin n → R) (i j : Fin n) :
    negacirculant r i j = if i ≤ j then r (j - i) else -r (j - i) :=
  rfl

/-- Above and on the diagonal (`i ≤ j`), `negacirculant r i j = r (j - i)`. -/
theorem negacirculant_apply_of_le {n : ℕ} {R : Type*} [Neg R] (r : Fin n → R) {i j : Fin n}
    (hij : i ≤ j) : negacirculant r i j = r (j - i) := by
  simp [hij]

/-- Strictly below the diagonal (`j < i`), `negacirculant r i j = -r (j - i)`. -/
theorem negacirculant_apply_of_lt {n : ℕ} {R : Type*} [Neg R] (r : Fin n → R) {i j : Fin n}
    (hji : j < i) : negacirculant r i j = -r (j - i) := by
  simp [not_le.mpr hji]

/-- Row `0` of `negacirculant r` equals `r`. -/
theorem negacirculant_row_zero {n : ℕ} [NeZero n] {R : Type*} [Neg R] (r : Fin n → R)
    (j : Fin n) : negacirculant r 0 j = r j := by
  simp

/-- `Matrix.negacirculant` is injective in its generating row vector. -/
theorem negacirculant_injective {n : ℕ} {R : Type*} [Neg R] :
    Function.Injective (negacirculant (n := n) (R := R)) := by
  cases n with
  | zero =>
    intro r s _
    exact Subsingleton.elim r s
  | succ m =>
    intro r s h
    ext j
    simpa only [negacirculant_row_zero] using congrFun (congrFun h 0) j

/-- Two negacirculant matrices are equal if and only if their generating rows are equal. -/
@[simp]
theorem negacirculant_inj {n : ℕ} {R : Type*} [Neg R] {r s : Fin n → R} :
    negacirculant r = negacirculant s ↔ r = s :=
  negacirculant_injective.eq_iff

/-- The negacirculant matrix of the zero row is the zero matrix. -/
@[simp]
theorem negacirculant_zero (n : ℕ) (R : Type*) [NegZeroClass R] :
    negacirculant (0 : Fin n → R) = 0 := by
  ext i j
  simp

/-- Negacirculant matrix construction preserves addition. -/
theorem negacirculant_add {n : ℕ} {R : Type*} [AddCommGroup R] (r s : Fin n → R) :
    negacirculant (r + s) = negacirculant r + negacirculant s := by
  ext i j
  by_cases h : i ≤ j
  · simp [h]
  · simp [h]
    abel

/-- Negacirculant matrix construction preserves negation. -/
theorem negacirculant_neg {n : ℕ} {R : Type*} [InvolutiveNeg R] (r : Fin n → R) :
    negacirculant (-r) = -negacirculant r := by
  ext i j
  by_cases h : i ≤ j <;> simp [h]

/-- Negacirculant matrix construction preserves subtraction. -/
theorem negacirculant_sub {n : ℕ} {R : Type*} [AddCommGroup R] (r s : Fin n → R) :
    negacirculant (r - s) = negacirculant r - negacirculant s := by
  ext i j
  by_cases h : i ≤ j
  · simp [h]
  · simp [h]
    abel

/-- Negacirculant matrix construction commutes with scalar multiplication. -/
theorem negacirculant_smul {n : ℕ} {α R : Type*} [AddGroup R] [DistribSMul α R] (c : α)
    (r : Fin n → R) : negacirculant (c • r) = c • negacirculant r := by
  ext i j
  by_cases h : i ≤ j <;> simp [h, smul_neg]

/-- The negacirculant matrix of the indicator of index `0` is the identity matrix, for all `n`. -/
theorem negacirculant_ite_one (n : ℕ) (R : Type*) [NegZeroClass R] [One R] :
    negacirculant (fun i : Fin n ↦ if i.val = 0 then (1 : R) else 0) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [sub_val_self]
  · have hsub : (j - i).val ≠ 0 := sub_ne_zero_of_ne hij
    by_cases hle : i ≤ j <;> simp [hle, hsub, hij]

/-- For `n > 0` (`[NeZero n]`), `negacirculant (Pi.single 0 1)` is the identity matrix. -/
@[simp]
theorem negacirculant_one (n : ℕ) [NeZero n] (R : Type*) [NegZeroClass R] [One R] :
    negacirculant (Pi.single 0 (1 : R) : Fin n → R) = 1 := by
  convert negacirculant_ite_one n R using 2
  ext k
  by_cases hk : k = 0
  · simp [hk]
  · have hk1 : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
    simp [hk, hk1]

/-- Applying a ring homomorphism entrywise to a negacirculant matrix yields a negacirculant
matrix. -/
theorem negacirculant_map {n : ℕ} {R S : Type*} [Ring R] [Ring S] (r : Fin n → R)
    (f : R →+* S) : (negacirculant r).map f = negacirculant (f ∘ r) := by
  ext i j
  by_cases h : i ≤ j <;> simp [h]

/-- The transpose of a negacirculant matrix is again negacirculant, with first row
`fun k ↦ if k.1 = 0 then r k else -r (-k)`. -/
theorem negacirculant_transpose {n : ℕ} {R : Type*} [InvolutiveNeg R] (r : Fin n → R) :
    (negacirculant r)ᵀ = negacirculant (fun k ↦ if k.val = 0 then r k else -r (-k)) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [sub_val_self]
  · have hsub : (j - i).val ≠ 0 := sub_ne_zero_of_ne hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have h1 : ¬(j ≤ i) := not_le.mpr hlt
      have h2 : i ≤ j := hlt.le
      simp [h1, h2, hsub, neg_sub_eq_sub]
    · exact False.elim (hij rfl)
    · have h1 : j ≤ i := hgt.le
      have h2 : ¬(i ≤ j) := not_le.mpr hgt
      simp [h1, h2, hsub, neg_sub_eq_sub]

/-- For `n > 0` (`[NeZero n]`), the transpose of `negacirculant r` has first row
`fun k ↦ if k = 0 then r 0 else -r (-k)`. -/
theorem negacirculant_transpose_neZero {n : ℕ} [NeZero n] {R : Type*} [InvolutiveNeg R]
    (r : Fin n → R) :
    (negacirculant r)ᵀ = negacirculant (fun k ↦ if k = 0 then r 0 else -r (-k)) := by
  rw [negacirculant_transpose]
  congr 1
  ext k
  by_cases hk : k = 0
  · subst hk; simp
  · have hk1 : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
    simp [hk, hk1]

private theorem negacirculant_eq_zsmul {n : ℕ} {R : Type*} [AddGroup R] (r : Fin n → R)
    (i j : Fin n) : negacirculant r i j = negSign i j • r (j - i) := by
  by_cases h : i ≤ j <;> simp [negSign, h]

/-- The product of two negacirculant matrices is the negacirculant matrix generated by
`r ᵥ* negacirculant s`. -/
theorem negacirculant_mul_negacirculant {n : ℕ} {R : Type*} [Ring R] (r s : Fin n → R) :
    negacirculant r * negacirculant s = negacirculant (r ᵥ* negacirculant s) := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ m =>
    ext i j
    simp only [Matrix.mul_apply, negacirculant_eq_zsmul, vecMul, dotProduct]
    calc
      ∑ k : Fin (m + 1), (negSign i k • r (k - i)) * (negSign k j • s (j - k))
          = ∑ k : Fin (m + 1), (negSign i k * negSign k j) • (r (k - i) * s (j - k)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_mul_assoc, mul_smul_comm, ← mul_smul]
      _ = ∑ k : Fin (m + 1),
            negSign i j • (negSign (k - i) (j - i) • (r (k - i) * s (j - k))) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [negSign_mul_negSign, mul_smul]
      _ = negSign i j •
            ∑ k : Fin (m + 1), negSign (k - i) (j - i) • (r (k - i) * s (j - k)) := by
        rw [Finset.smul_sum]
      _ = negSign i j •
            ∑ u : Fin (m + 1), r u * (negSign u (j - i) • s ((j - i) - u)) := by
        congr 1
        refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun k ↦ ?_
        simp only [Equiv.subRight_apply]
        rw [sub_sub_sub_cancel_right, mul_smul_comm]

/-- Any two negacirculant matrices over a commutative ring commute. -/
theorem negacirculant_commute {n : ℕ} {R : Type*} [CommRing R] (r s : Fin n → R) :
    Commute (negacirculant r) (negacirculant s) := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ m =>
    rw [Commute, SemiconjBy, negacirculant_mul_negacirculant, negacirculant_mul_negacirculant]
    congr 1
    ext x
    simp only [vecMul, dotProduct, negacirculant_eq_zsmul]
    refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun k ↦ ?_
    simp only [Equiv.subLeft_apply, sub_sub_cancel]
    have hsgn : negSign (x - k) x = negSign k x := by
      simp only [negSign, subLeft_le_iff_le]
    rw [mul_smul_comm, mul_smul_comm, hsgn, mul_comm]

/-- A negacirculant matrix commutes with the transpose of any negacirculant matrix over a
commutative ring. -/
theorem negacirculant_commute_transpose {n : ℕ} {R : Type*} [CommRing R] (r s : Fin n → R) :
    Commute (negacirculant r) (negacirculant s)ᵀ := by
  rw [negacirculant_transpose]
  exact negacirculant_commute r _

/-- Every negacirculant matrix over a commutative ring is normal with respect to transpose:
`Aᵀ * A = A * Aᵀ`. -/
theorem negacirculant_transpose_mul_self_eq_mul_transpose {n : ℕ} {R : Type*} [CommRing R]
    (r : Fin n → R) : (negacirculant r)ᵀ * negacirculant r = negacirculant r * (negacirculant r)ᵀ :=
  (negacirculant_commute_transpose r r).symm.eq

/-- A square matrix `A : Matrix (Fin n) (Fin n) R` is negacirculant if it equals
`Matrix.negacirculant r` for some row vector `r : Fin n → R`. -/
def IsNegacirculant {n : ℕ} {R : Type*} [Neg R] (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ r : Fin n → R, A = negacirculant r

/-- Characterization of `Matrix.IsNegacirculant`. -/
theorem isNegacirculant_iff {n : ℕ} {R : Type*} [Neg R] (A : Matrix (Fin n) (Fin n) R) :
    A.IsNegacirculant ↔ ∃ r : Fin n → R, A = negacirculant r :=
  Iff.rfl

/-- Every matrix constructed with `Matrix.negacirculant` is negacirculant. -/
@[simp]
theorem isNegacirculant_negacirculant {n : ℕ} {R : Type*} [Neg R] (r : Fin n → R) :
    (negacirculant r).IsNegacirculant :=
  ⟨r, rfl⟩

/-- Negacirculant matrices are closed under addition. -/
theorem IsNegacirculant.add {n : ℕ} {R : Type*} [AddCommGroup R]
    {A B : Matrix (Fin n) (Fin n) R} (hA : A.IsNegacirculant) (hB : B.IsNegacirculant) :
    (A + B).IsNegacirculant := by
  obtain ⟨r, rfl⟩ := hA
  obtain ⟨s, rfl⟩ := hB
  exact ⟨r + s, (negacirculant_add r s).symm⟩

/-- Negacirculant matrices are closed under negation. -/
theorem IsNegacirculant.neg {n : ℕ} {R : Type*} [InvolutiveNeg R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsNegacirculant) : (-A).IsNegacirculant := by
  obtain ⟨r, rfl⟩ := hA
  exact ⟨-r, (negacirculant_neg r).symm⟩

/-- Negacirculant matrices are closed under scalar multiplication. -/
theorem IsNegacirculant.smul {n : ℕ} {α R : Type*} [AddGroup R] [DistribSMul α R] (c : α)
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsNegacirculant) : (c • A).IsNegacirculant := by
  obtain ⟨r, rfl⟩ := hA
  exact ⟨c • r, (negacirculant_smul c r).symm⟩

/-- The transpose of a negacirculant matrix is negacirculant. -/
theorem IsNegacirculant.transpose {n : ℕ} {R : Type*} [InvolutiveNeg R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsNegacirculant) : Aᵀ.IsNegacirculant := by
  obtain ⟨r, rfl⟩ := hA
  exact ⟨_, negacirculant_transpose r⟩

/-- The product of two negacirculant matrices over a ring is negacirculant. -/
theorem IsNegacirculant.mul {n : ℕ} {R : Type*} [Ring R] {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsNegacirculant) (hB : B.IsNegacirculant) : (A * B).IsNegacirculant := by
  obtain ⟨r, rfl⟩ := hA
  obtain ⟨s, rfl⟩ := hB
  exact ⟨r ᵥ* negacirculant s, negacirculant_mul_negacirculant r s⟩

/-- Any two negacirculant matrices over a commutative ring commute. -/
theorem IsNegacirculant.commute {n : ℕ} {R : Type*} [CommRing R]
    {A B : Matrix (Fin n) (Fin n) R} (hA : A.IsNegacirculant) (hB : B.IsNegacirculant) :
    Commute A B := by
  obtain ⟨r, rfl⟩ := hA
  obtain ⟨s, rfl⟩ := hB
  exact negacirculant_commute r s

end Negacirculant

end Matrix

/-! ### Four-negacirculant matrices and self-dual linear codes -/

namespace CodingTheory

open Matrix

section FourNegacirculant

/-- The `2n × 2n` block matrix `[[A, B], [-Bᵀ, Aᵀ]]` indexed on `Fin (2 * n)`. -/
@[expose]
def fourNegacirculantRightBlock {n : ℕ} {R : Type*} [Neg R]
    (A B : Matrix (Fin n) (Fin n) R) : Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  Matrix.of fun i j ↦
    if hi : i.val < n then
      if hj : j.val < n then A ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else B ⟨i.val, hi⟩ ⟨j.val - n, by omega⟩
    else
      if hj : j.val < n then -B ⟨j.val, hj⟩ ⟨i.val - n, by omega⟩
      else A ⟨j.val - n, by omega⟩ ⟨i.val - n, by omega⟩

/-- Defining equation for `CodingTheory.fourNegacirculantRightBlock`. -/
theorem fourNegacirculantRightBlock_def {n : ℕ} {R : Type*} [Neg R]
    (A B : Matrix (Fin n) (Fin n) R) :
    fourNegacirculantRightBlock A B = Matrix.of fun i j ↦
      if hi : i.val < n then
        if hj : j.val < n then A ⟨i.val, hi⟩ ⟨j.val, hj⟩
        else B ⟨i.val, hi⟩ ⟨j.val - n, by omega⟩
      else
        if hj : j.val < n then -B ⟨j.val, hj⟩ ⟨i.val - n, by omega⟩
        else A ⟨j.val - n, by omega⟩ ⟨i.val - n, by omega⟩ :=
  rfl

/-- Top-left `n × n` block evaluation of `fourNegacirculantRightBlock`. -/
@[simp, grind =]
theorem fourNegacirculantRightBlock_apply_topLeft {n : ℕ} {R : Type*} [Neg R]
    (A B : Matrix (Fin n) (Fin n) R) {i j : Fin (2 * n)} (hi : i.val < n) (hj : j.val < n) :
    fourNegacirculantRightBlock A B i j = A ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
  simp [fourNegacirculantRightBlock, hi, hj]

/-- Top-right `n × n` block evaluation of `fourNegacirculantRightBlock`. -/
@[simp, grind =]
theorem fourNegacirculantRightBlock_apply_topRight {n : ℕ} {R : Type*} [Neg R]
    (A B : Matrix (Fin n) (Fin n) R) {i j : Fin (2 * n)} (hi : i.val < n) (hj : n ≤ j.val) :
    fourNegacirculantRightBlock A B i j = B ⟨i.val, hi⟩ ⟨j.val - n, by omega⟩ := by
  simp [fourNegacirculantRightBlock, hi, not_lt.mpr hj]

/-- Bottom-left `n × n` block evaluation of `fourNegacirculantRightBlock`. -/
@[simp, grind =]
theorem fourNegacirculantRightBlock_apply_botLeft {n : ℕ} {R : Type*} [Neg R]
    (A B : Matrix (Fin n) (Fin n) R) {i j : Fin (2 * n)} (hi : n ≤ i.val) (hj : j.val < n) :
    fourNegacirculantRightBlock A B i j = -B ⟨j.val, hj⟩ ⟨i.val - n, by omega⟩ := by
  simp [fourNegacirculantRightBlock, not_lt.mpr hi, hj]

/-- Bottom-right `n × n` block evaluation of `fourNegacirculantRightBlock`. -/
@[simp, grind =]
theorem fourNegacirculantRightBlock_apply_botRight {n : ℕ} {R : Type*} [Neg R]
    (A B : Matrix (Fin n) (Fin n) R) {i j : Fin (2 * n)} (hi : n ≤ i.val) (hj : n ≤ j.val) :
    fourNegacirculantRightBlock A B i j = A ⟨j.val - n, by omega⟩ ⟨i.val - n, by omega⟩ := by
  simp [fourNegacirculantRightBlock, not_lt.mpr hi, not_lt.mpr hj]

/-- Reindexing bridge expressing `fourNegacirculantRightBlock A B` via `Matrix.fromBlocks`. -/
theorem fourNegacirculantRightBlock_eq_reindex_fromBlocks {n : ℕ} {R : Type*} [Neg R]
    (A B : Matrix (Fin n) (Fin n) R) :
    fourNegacirculantRightBlock A B =
      Matrix.reindex (finSumFinEquiv.trans (finCongr (two_mul n).symm))
        (finSumFinEquiv.trans (finCongr (two_mul n).symm))
        (Matrix.fromBlocks A B (-Bᵀ) Aᵀ) := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_trans_apply,
    finCongr_symm_apply]
  by_cases hi : i.val < n <;> by_cases hj : j.val < n
  · have hi' : (finSumFinEquiv (m := n) (n := n)).symm (i.cast (two_mul n)) =
        Sum.inl ⟨i.val, hi⟩ := by
      rw [← finSumFinEquiv_symm_apply_castAdd]; rfl
    have hj' : (finSumFinEquiv (m := n) (n := n)).symm (j.cast (two_mul n)) =
        Sum.inl ⟨j.val, hj⟩ := by
      rw [← finSumFinEquiv_symm_apply_castAdd]; rfl
    simp [hi, hj, hi', hj']
  · have hjle : n ≤ j.val := not_lt.mp hj
    have hi' : (finSumFinEquiv (m := n) (n := n)).symm (i.cast (two_mul n)) =
        Sum.inl ⟨i.val, hi⟩ := by
      rw [← finSumFinEquiv_symm_apply_castAdd]; rfl
    have hj' : (finSumFinEquiv (m := n) (n := n)).symm (j.cast (two_mul n)) =
        Sum.inr ⟨j.val - n, by omega⟩ := by
      rw [← finSumFinEquiv_symm_apply_natAdd (m := n)]
      congr 1; ext; dsimp; omega
    simp [hi, hjle, hi', hj']
  · have hile : n ≤ i.val := not_lt.mp hi
    have hi' : (finSumFinEquiv (m := n) (n := n)).symm (i.cast (two_mul n)) =
        Sum.inr ⟨i.val - n, by omega⟩ := by
      rw [← finSumFinEquiv_symm_apply_natAdd (m := n)]
      congr 1; ext; dsimp; omega
    have hj' : (finSumFinEquiv (m := n) (n := n)).symm (j.cast (two_mul n)) =
        Sum.inl ⟨j.val, hj⟩ := by
      rw [← finSumFinEquiv_symm_apply_castAdd]; rfl
    simp [hile, hj, hi', hj']
  · have hile : n ≤ i.val := not_lt.mp hi
    have hjle : n ≤ j.val := not_lt.mp hj
    have hi' : (finSumFinEquiv (m := n) (n := n)).symm (i.cast (two_mul n)) =
        Sum.inr ⟨i.val - n, by omega⟩ := by
      rw [← finSumFinEquiv_symm_apply_natAdd (m := n)]
      congr 1; ext; dsimp; omega
    have hj' : (finSumFinEquiv (m := n) (n := n)).symm (j.cast (two_mul n)) =
        Sum.inr ⟨j.val - n, by omega⟩ := by
      rw [← finSumFinEquiv_symm_apply_natAdd (m := n)]
      congr 1; ext; dsimp; omega
    simp [hile, hjle, hi', hj']

/-- The `2n × 4n` four-negacirculant systematic matrix `[I_{2n} | [[A, B], [-Bᵀ, Aᵀ]]]`. -/
@[expose]
def fourNegacirculantMatrix {n : ℕ} {R : Type*} [Zero R] [One R] [Neg R]
    (A B : Matrix (Fin n) (Fin n) R) : Matrix (Fin (2 * n)) (Fin (4 * n)) R :=
  Matrix.of fun i j ↦
    if hj : j.val < 2 * n then
      if i.val = j.val then (1 : R) else 0
    else
      fourNegacirculantRightBlock A B i ⟨j.val - 2 * n, by omega⟩

/-- Defining equation for `CodingTheory.fourNegacirculantMatrix`. -/
theorem fourNegacirculantMatrix_def {n : ℕ} {R : Type*} [Zero R] [One R] [Neg R]
    (A B : Matrix (Fin n) (Fin n) R) :
    fourNegacirculantMatrix A B = Matrix.of fun i j ↦
      if hj : j.val < 2 * n then
        if i.val = j.val then (1 : R) else 0
      else
        fourNegacirculantRightBlock A B i ⟨j.val - 2 * n, by omega⟩ :=
  rfl

/-- Evaluation of `fourNegacirculantMatrix` on the left identity half `j < 2 * n`. -/
@[simp, grind =]
theorem fourNegacirculantMatrix_apply_left {n : ℕ} {R : Type*} [Zero R] [One R] [Neg R]
    (A B : Matrix (Fin n) (Fin n) R) (i : Fin (2 * n)) {j : Fin (4 * n)} (hj : j.val < 2 * n) :
    fourNegacirculantMatrix A B i j = if i.val = j.val then (1 : R) else 0 := by
  simp [fourNegacirculantMatrix, hj]

/-- Evaluation of `fourNegacirculantMatrix` on the right block half `2 * n ≤ j`. -/
@[simp, grind =]
theorem fourNegacirculantMatrix_apply_right {n : ℕ} {R : Type*} [Zero R] [One R] [Neg R]
    (A B : Matrix (Fin n) (Fin n) R) (i : Fin (2 * n)) {j : Fin (4 * n)} (hj : 2 * n ≤ j.val) :
    fourNegacirculantMatrix A B i j =
      fourNegacirculantRightBlock A B i ⟨j.val - 2 * n, by omega⟩ := by
  simp [fourNegacirculantMatrix, not_lt.mpr hj]

/-- Evaluation of `fourNegacirculantMatrix` on the top-left sub-block of the right half. -/
theorem fourNegacirculantMatrix_apply_topLeft {n : ℕ} {R : Type*} [Zero R] [One R] [Neg R]
    (A B : Matrix (Fin n) (Fin n) R) {i : Fin (2 * n)} {j : Fin (4 * n)}
    (hi : i.val < n) (hj₁ : 2 * n ≤ j.val) (hj₂ : j.val < 3 * n) :
    fourNegacirculantMatrix A B i j = A ⟨i.val, hi⟩ ⟨j.val - 2 * n, by omega⟩ := by
  simp [hj₁, hi, show j.val - 2 * n < n by omega]

/-- Evaluation of `fourNegacirculantMatrix` on the top-right sub-block of the right half. -/
theorem fourNegacirculantMatrix_apply_topRight {n : ℕ} {R : Type*} [Zero R] [One R] [Neg R]
    (A B : Matrix (Fin n) (Fin n) R) {i : Fin (2 * n)} {j : Fin (4 * n)}
    (hi : i.val < n) (hj : 3 * n ≤ j.val) :
    fourNegacirculantMatrix A B i j = B ⟨i.val, hi⟩ ⟨j.val - 3 * n, by omega⟩ := by
  have hj₂ : 2 * n ≤ j.val := by omega
  have hjn : n ≤ j.val - 2 * n := by omega
  simp only [hj₂, fourNegacirculantMatrix_apply_right, hi, hjn,
    fourNegacirculantRightBlock_apply_topRight]
  congr 1; ext; dsimp; omega

/-- Evaluation of `fourNegacirculantMatrix` on the bottom-left sub-block of the right half. -/
theorem fourNegacirculantMatrix_apply_botLeft {n : ℕ} {R : Type*} [Zero R] [One R] [Neg R]
    (A B : Matrix (Fin n) (Fin n) R) {i : Fin (2 * n)} {j : Fin (4 * n)}
    (hi : n ≤ i.val) (hj₁ : 2 * n ≤ j.val) (hj₂ : j.val < 3 * n) :
    fourNegacirculantMatrix A B i j = -B ⟨j.val - 2 * n, by omega⟩ ⟨i.val - n, by omega⟩ := by
  simp [hj₁, hi, show j.val - 2 * n < n by omega]

/-- Evaluation of `fourNegacirculantMatrix` on the bottom-right sub-block of the right half. -/
theorem fourNegacirculantMatrix_apply_botRight {n : ℕ} {R : Type*} [Zero R] [One R] [Neg R]
    (A B : Matrix (Fin n) (Fin n) R) {i : Fin (2 * n)} {j : Fin (4 * n)}
    (hi : n ≤ i.val) (hj : 3 * n ≤ j.val) :
    fourNegacirculantMatrix A B i j = A ⟨j.val - 3 * n, by omega⟩ ⟨i.val - n, by omega⟩ := by
  have hj₂ : 2 * n ≤ j.val := by omega
  have hjn : n ≤ j.val - 2 * n := by omega
  simp only [hj₂, fourNegacirculantMatrix_apply_right, hi, hjn,
    fourNegacirculantRightBlock_apply_botRight]
  congr 1; ext; dsimp; omega

/-- Reindexing bridge expressing `fourNegacirculantMatrix A B` via `Matrix.fromCols` and
`fourNegacirculantRightBlock`. -/
theorem fourNegacirculantMatrix_eq_reindex_fromCols_rightBlock {n : ℕ} {R : Type*} [Zero R] [One R]
    [Neg R] (A B : Matrix (Fin n) (Fin n) R) :
    fourNegacirculantMatrix A B =
      Matrix.reindex (Equiv.refl (Fin (2 * n)))
        (finSumFinEquiv.trans (finCongr (by omega : 2 * n + 2 * n = 4 * n)))
        (Matrix.fromCols (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) R)
          (fourNegacirculantRightBlock A B)) := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
    Equiv.symm_trans_apply, finCongr_symm_apply]
  by_cases hj : j.val < 2 * n
  · have hj' : (finSumFinEquiv (m := 2 * n) (n := 2 * n)).symm (j.cast (by omega)) =
        Sum.inl ⟨j.val, hj⟩ := by
      rw [← finSumFinEquiv_symm_apply_castAdd]; rfl
    simp [hj, hj', Matrix.one_apply, Fin.ext_iff]
  · have hjle : 2 * n ≤ j.val := not_lt.mp hj
    have hj' : (finSumFinEquiv (m := 2 * n) (n := 2 * n)).symm (j.cast (by omega)) =
        Sum.inr ⟨j.val - 2 * n, by omega⟩ := by
      rw [← finSumFinEquiv_symm_apply_natAdd (m := 2 * n)]
      congr 1; ext; dsimp; omega
    simp [hjle, hj']

/-- Reindexing bridge expressing `fourNegacirculantMatrix A B` as
`Matrix.fromCols 1 (Matrix.fromBlocks A B (-Bᵀ) Aᵀ)`. -/
theorem fourNegacirculantMatrix_eq_reindex_fromCols {n : ℕ} {R : Type*} [Zero R] [One R] [Neg R]
    (A B : Matrix (Fin n) (Fin n) R) :
    fourNegacirculantMatrix A B =
      Matrix.reindex (finSumFinEquiv.trans (finCongr (two_mul n).symm))
        ((Equiv.sumCongr (finSumFinEquiv.trans (finCongr (two_mul n).symm))
            (finSumFinEquiv.trans (finCongr (two_mul n).symm))).trans
          (finSumFinEquiv.trans (finCongr (by omega : 2 * n + 2 * n = 4 * n))))
        (Matrix.fromCols (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)
          (Matrix.fromBlocks A B (-Bᵀ) Aᵀ)) := by
  rw [fourNegacirculantMatrix_eq_reindex_fromCols_rightBlock,
    fourNegacirculantRightBlock_eq_reindex_fromBlocks]
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
    Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply]
  cases h : (finSumFinEquiv (m := 2 * n) (n := 2 * n)).symm
      ((finCongr (by omega : 2 * n + 2 * n = 4 * n)).symm j) with
  | inl j1 =>
    simp [Matrix.one_apply]
  | inr j2 =>
    simp

/-- The `[4n, 2n]` linear code generated by the rows of `fourNegacirculantMatrix A B`. -/
@[expose]
def fourNegacirculantCode {n : ℕ} {R : Type*} [Field R] (A B : Matrix (Fin n) (Fin n) R) :
    TauCeti.LinearCode R (Fin (4 * n)) :=
  (fourNegacirculantMatrix A B).generatedBy

/-- Defining equation for `CodingTheory.fourNegacirculantCode`. -/
theorem fourNegacirculantCode_def {n : ℕ} {R : Type*} [Field R]
    (A B : Matrix (Fin n) (Fin n) R) :
    fourNegacirculantCode A B = (fourNegacirculantMatrix A B).generatedBy :=
  rfl

/-- The rows of `fourNegacirculantMatrix A B` are linearly independent over any field (and in fact
over any ring). -/
theorem linearIndependent_row_fourNegacirculantMatrix {n : ℕ} {R : Type*} [Ring R]
    (A B : Matrix (Fin n) (Fin n) R) :
    LinearIndependent R (fourNegacirculantMatrix A B).row := by
  refine .of_comp (LinearMap.funLeft R R (Fin.castLE (by omega : 2 * n ≤ 4 * n))) ?_
  convert Matrix.linearIndependent_rows_of_isUnit
    (A := (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) R)) isUnit_one using 1
  ext i j
  simp [Matrix.one_apply, Fin.ext_iff]

/-- `fourNegacirculantMatrix A B` is a generator matrix for `fourNegacirculantCode A B`. -/
theorem isGeneratorMatrix_fourNegacirculantMatrix {n : ℕ} {R : Type*} [Field R]
    (A B : Matrix (Fin n) (Fin n) R) :
    (fourNegacirculantCode A B).IsGeneratorMatrix (fourNegacirculantMatrix A B) :=
  Matrix.isGeneratorMatrix_generatedBy (fourNegacirculantMatrix A B)

/-- The rank of `fourNegacirculantMatrix A B` over any field is `2 * n`. -/
@[simp]
theorem rank_fourNegacirculantMatrix {n : ℕ} {R : Type*} [Field R]
    (A B : Matrix (Fin n) (Fin n) R) :
    (fourNegacirculantMatrix A B).rank = 2 * n := by
  simpa using (linearIndependent_row_fourNegacirculantMatrix A B).rank_matrix

/-- The dimension of `fourNegacirculantCode A B` over any field is `2 * n`. -/
@[simp]
theorem finrank_fourNegacirculantCode {n : ℕ} {R : Type*} [Field R]
    (A B : Matrix (Fin n) (Fin n) R) :
    Module.finrank R (fourNegacirculantCode A B) = 2 * n := by
  rw [fourNegacirculantCode_def, Matrix.finrank_generatedBy, rank_fourNegacirculantMatrix]

/-- General sufficient condition for `G * Gᵀ = 0` on a four-negacirculant matrix over a
commutative ring. -/
theorem fourNegacirculantMatrix_mul_transpose_eq_zero_of_commute {n : ℕ} {R : Type*} [CommRing R]
    {A B : Matrix (Fin n) (Fin n) R} (hAB : Commute A B) (hAA : Aᵀ * A = A * Aᵀ)
    (hBB : Bᵀ * B = B * Bᵀ) (hsum : A * Aᵀ + B * Bᵀ = -1) :
    fourNegacirculantMatrix A B * (fourNegacirculantMatrix A B)ᵀ = 0 := by
  let e₂ : Fin n ⊕ Fin n ≃ Fin (2 * n) := finSumFinEquiv.trans (finCongr (two_mul n).symm)
  let e₄ : Fin (2 * n) ⊕ Fin (2 * n) ≃ Fin (4 * n) :=
    finSumFinEquiv.trans (finCongr (by omega : 2 * n + 2 * n = 4 * n))
  let f : (Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n) ≃ Fin (4 * n) :=
    (Equiv.sumCongr e₂ e₂).trans e₄
  let B₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R := Matrix.fromBlocks A B (-Bᵀ) Aᵀ
  let G₀ : Matrix (Fin n ⊕ Fin n) ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) R := Matrix.fromCols 1 B₀
  have hG : fourNegacirculantMatrix A B = Matrix.reindex e₂ f G₀ :=
    fourNegacirculantMatrix_eq_reindex_fromCols A B
  have hBt : B₀ᵀ = Matrix.fromBlocks Aᵀ (-B) Bᵀ A := by
    simp [B₀, Matrix.fromBlocks_transpose]
  have hABt : Aᵀ * Bᵀ = Bᵀ * Aᵀ := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hAB.eq.symm
  have hB₀mul : B₀ * B₀ᵀ = Matrix.fromBlocks (A * Aᵀ + B * Bᵀ) 0 0 (A * Aᵀ + B * Bᵀ) := by
    rw [hBt]
    dsimp [B₀]
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · rw [Matrix.mul_neg, hAB.eq, neg_add_cancel]
    · rw [Matrix.neg_mul, hABt, neg_add_cancel]
    · rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hBB, hAA, add_comm]
  have hG₀mul : G₀ * G₀ᵀ = 0 := by
    dsimp [G₀]
    rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows, Matrix.transpose_one,
      Matrix.one_mul, hB₀mul, ← Matrix.fromBlocks_one, Matrix.fromBlocks_add, hsum,
      add_neg_cancel, add_zero, Matrix.fromBlocks_zero]
  rw [hG, Matrix.reindex_apply, Matrix.transpose_submatrix]
  have hmul : G₀.submatrix e₂.symm f.symm * G₀ᵀ.submatrix f.symm e₂.symm =
      (G₀ * G₀ᵀ).submatrix e₂.symm e₂.symm :=
    Matrix.submatrix_mul_equiv G₀ G₀ᵀ e₂.symm f.symm e₂.symm
  simp [hmul, hG₀mul]

/-- If `A` and `B` are negacirculant matrices over a commutative ring satisfying
`A * Aᵀ + B * Bᵀ = -1`, then `G * Gᵀ = 0` for `G = fourNegacirculantMatrix A B`. -/
theorem fourNegacirculantMatrix_mul_transpose_eq_zero {n : ℕ} {R : Type*} [CommRing R]
    {A B : Matrix (Fin n) (Fin n) R} {rA rB : Fin n → R} (hA : A = Matrix.negacirculant rA)
    (hB : B = Matrix.negacirculant rB) (hsum : A * Aᵀ + B * Bᵀ = -1) :
    fourNegacirculantMatrix A B * (fourNegacirculantMatrix A B)ᵀ = 0 := by
  subst hA hB
  exact fourNegacirculantMatrix_mul_transpose_eq_zero_of_commute
    (Matrix.negacirculant_commute rA rB)
    (Matrix.negacirculant_transpose_mul_self_eq_mul_transpose rA)
    (Matrix.negacirculant_transpose_mul_self_eq_mul_transpose rB) hsum

/-- `IsNegacirculant` variant of `fourNegacirculantMatrix_mul_transpose_eq_zero`. -/
theorem fourNegacirculantMatrix_mul_transpose_eq_zero_of_isNegacirculant {n : ℕ} {R : Type*}
    [CommRing R] {A B : Matrix (Fin n) (Fin n) R} (hA : A.IsNegacirculant)
    (hB : B.IsNegacirculant) (hsum : A * Aᵀ + B * Bᵀ = -1) :
    fourNegacirculantMatrix A B * (fourNegacirculantMatrix A B)ᵀ = 0 := by
  obtain ⟨rA, hrA⟩ := hA
  obtain ⟨rB, hrB⟩ := hB
  exact fourNegacirculantMatrix_mul_transpose_eq_zero hrA hrB hsum

/-- Main theorem: if `A` and `B` are negacirculant matrices over a field `R` satisfying
`A * Aᵀ + B * Bᵀ = -1`, then `fourNegacirculantCode A B` is Euclidean self-dual. -/
theorem isSelfDual_fourNegacirculantCode {n : ℕ} {R : Type*} [Field R]
    {A B : Matrix (Fin n) (Fin n) R} {rA rB : Fin n → R} (hA : A = Matrix.negacirculant rA)
    (hB : B = Matrix.negacirculant rB) (hsum : A * Aᵀ + B * Bᵀ = -1) :
    (fourNegacirculantCode A B).IsSelfDual := by
  rw [fourNegacirculantCode_def]
  refine Matrix.generatedBy_isSelfDual_of_mul_transpose_eq_zero_and_card_le
    (fourNegacirculantMatrix A B)
    (fourNegacirculantMatrix_mul_transpose_eq_zero hA hB hsum) ?_
  rw [rank_fourNegacirculantMatrix, Fintype.card_fin]
  omega

/-- `IsNegacirculant` variant of `isSelfDual_fourNegacirculantCode`. -/
theorem isSelfDual_fourNegacirculantCode_of_isNegacirculant {n : ℕ} {R : Type*} [Field R]
    {A B : Matrix (Fin n) (Fin n) R} (hA : A.IsNegacirculant) (hB : B.IsNegacirculant)
    (hsum : A * Aᵀ + B * Bᵀ = -1) :
    (fourNegacirculantCode A B).IsSelfDual := by
  obtain ⟨rA, hrA⟩ := hA
  obtain ⟨rB, hrB⟩ := hB
  exact isSelfDual_fourNegacirculantCode hrA hrB hsum

end FourNegacirculant

/-! ### Positive and negative examples over `ZMod 3` -/

section Examples

/-- Positive example (`n = 1` over `ZMod 3`): `rA = ![1]`, `rB = ![1]` generates a `[4, 2]`
ternary Euclidean self-dual four-negacirculant code (the tetracode). -/
theorem isSelfDual_fourNegacirculantCode_zmod3_one :
    (fourNegacirculantCode (Matrix.negacirculant (![1] : Fin 1 → ZMod 3))
      (Matrix.negacirculant (![1] : Fin 1 → ZMod 3))).IsSelfDual := by
  refine isSelfDual_fourNegacirculantCode rfl rfl ?_
  ext i j
  fin_cases i
  fin_cases j
  decide

/-- The `n = 1`, `rA = ![1]`, `rB = ![1]` ternary four-negacirculant code has dimension `2`. -/
theorem finrank_fourNegacirculantCode_zmod3_one :
    Module.finrank (ZMod 3)
      (fourNegacirculantCode (Matrix.negacirculant (![1] : Fin 1 → ZMod 3))
        (Matrix.negacirculant (![1] : Fin 1 → ZMod 3))) = 2 :=
  finrank_fourNegacirculantCode _ _

/-- Positive example (`n = 2` over `ZMod 3`): `rA = ![1, 0]`, `rB = ![0, 1]` generates an
`[8, 4]` ternary Euclidean self-dual four-negacirculant code. -/
theorem isSelfDual_fourNegacirculantCode_zmod3_two :
    (fourNegacirculantCode (Matrix.negacirculant (![1, 0] : Fin 2 → ZMod 3))
      (Matrix.negacirculant (![0, 1] : Fin 2 → ZMod 3))).IsSelfDual := by
  refine isSelfDual_fourNegacirculantCode rfl rfl ?_
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The `n = 2`, `rA = ![1, 0]`, `rB = ![0, 1]` ternary four-negacirculant code has dimension
`4`. -/
theorem finrank_fourNegacirculantCode_zmod3_two :
    Module.finrank (ZMod 3)
      (fourNegacirculantCode (Matrix.negacirculant (![1, 0] : Fin 2 → ZMod 3))
        (Matrix.negacirculant (![0, 1] : Fin 2 → ZMod 3))) = 4 :=
  finrank_fourNegacirculantCode _ _

/-- Negative example (`n = 1` over `ZMod 3`): `rA = ![1]`, `rB = ![0]` fails `A * Aᵀ + B * Bᵀ = -1`
and does not generate a self-dual code (row `0` has norm `1 + 0 + 1 + 0 = 2 ≠ 0`). -/
theorem not_isSelfDual_fourNegacirculantCode_zmod3_one :
    ¬(fourNegacirculantCode (Matrix.negacirculant (![1] : Fin 1 → ZMod 3))
      (Matrix.negacirculant (![0] : Fin 1 → ZMod 3))).IsSelfDual := by
  intro hsd
  let G := fourNegacirculantMatrix (Matrix.negacirculant (![1] : Fin 1 → ZMod 3))
    (Matrix.negacirculant (![0] : Fin 1 → ZMod 3))
  have hrow0 : G.row 0 ∈ fourNegacirculantCode
      (Matrix.negacirculant (![1] : Fin 1 → ZMod 3))
      (Matrix.negacirculant (![0] : Fin 1 → ZMod 3)) := by
    rw [fourNegacirculantCode_def]
    exact Matrix.row_mem_generatedBy G 0
  have hdot : G.row 0 ⬝ᵥ G.row 0 = 0 :=
    (Submodule.isSelfOrthogonal_iff.mp hsd.isSelfOrthogonal) _ hrow0 _ hrow0
  have hval : G.row 0 ⬝ᵥ G.row 0 = (2 : ZMod 3) := by
    decide
  rw [hval] at hdot
  exact absurd hdot (by decide)

end Examples

end CodingTheory

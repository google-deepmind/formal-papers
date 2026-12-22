module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Binomial Orthogonality, Pascal Matrices, and Binomial Inversion

This module develops binomial orthogonality identities over arbitrary rings, the lower-triangular
Pascal matrix `Combinatorics.pascalMatrix` and its explicit alternating inverse
`Combinatorics.pascalInvMatrix`, bidirectional binomial inversion equivalences in $0$-based,
$1$-based, recurrence, and finite-vector forms, and concrete non-vacuity and sharpness witnesses
over $\mathbb{Z}$ and $\mathbb{R}$.

## Main declarations

- `Combinatorics.sum_neg_one_pow_choose_mul_choose_Icc`,
  `Combinatorics.sum_neg_one_pow_add_choose_mul_choose_Icc`,
  `Combinatorics.sum_neg_one_pow_sub_left_choose_mul_choose_Icc`,
  `Combinatorics.sum_neg_one_pow_choose_mul_choose_range`,
  `Combinatorics.sum_neg_one_pow_add_choose_mul_choose_range`,
  `Combinatorics.sum_neg_one_pow_sub_left_choose_mul_choose_range`: binomial orthogonality
  identities over any `[Ring R]`.
- `Combinatorics.pascalMatrix`, `Combinatorics.pascalMatrix_def`,
  `Combinatorics.pascalMatrix_apply`, `Combinatorics.pascalMatrix_eq_zero_of_lt`,
  `Combinatorics.pascalMatrix_diag`, `Combinatorics.pascalInvMatrix`,
  `Combinatorics.pascalInvMatrix_def`, `Combinatorics.pascalInvMatrix_apply`,
  `Combinatorics.pascalInvMatrix_eq_zero_of_lt`, `Combinatorics.pascalInvMatrix_diag`,
  `Combinatorics.pascalMatrix_mul_pascalInvMatrix`,
  `Combinatorics.pascalInvMatrix_mul_pascalMatrix`, `Combinatorics.isUnit_pascalMatrix`,
  `Combinatorics.isUnit_pascalInvMatrix`, `Combinatorics.det_pascalMatrix`,
  `Combinatorics.det_pascalInvMatrix`, `Combinatorics.pascalMatrix_mulVec_pow`,
  `Combinatorics.pascalInvMatrix_mulVec_pow`: Pascal lower-triangular matrix, explicit alternating
  inverse, unit and determinant properties, and action on monomial vectors.
- `Combinatorics.binomialInversion_iff_of_le`, `Combinatorics.binomialInversion_iff`,
  `Combinatorics.binomialInversion_Icc_one_iff`, `Combinatorics.binomialInversion_rec_Icc_one_iff`,
  `Combinatorics.binomialInversion_rec_Icc_one_split_iff`,
  `Combinatorics.pascalMatrix_mulVec_eq_iff`, `Combinatorics.binomialInversion_fin_Iio_iff`,
  `Combinatorics.binomialInversion_fin_rec_iff`: general binomial inversion equivalences over any
  `[AddCommGroup M]` and finite-vector recurrence inversion over any `[Ring R]`.
- `Combinatorics.exists_binomialInversion_witness_int`,
  `Combinatorics.exists_binomialInversion_witness_real`: concrete positive and non-alternating
  negative witnesses over $\mathbb{Z}$ and $\mathbb{R}$.

## References

* Yee Ern Tan, *Counting rotational subsets of the circle $\mathbb{R}/\mathbb{Z}$ under the
  angle multiplying map $t\mapsto dt$*, arXiv:2207.03594 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Finset

namespace Combinatorics

/-! ### Binomial orthogonality identities -/

section Orthogonality

private lemma neg_one_pow_add_eq_sub {R : Type*} [Ring R] {a b : ℕ} (h : b ≤ a) :
    (-1 : R) ^ (a + b) = (-1 : R) ^ (a - b) := by
  rw [show a + b = (a - b) + 2 * b by omega, pow_add, pow_mul]
  simp

private lemma neg_one_pow_sub_left_eq_mul {R : Type*} [Ring R] {s j k : ℕ}
    (hsj : s ≤ j) (hjk : j ≤ k) :
    (-1 : R) ^ (j - s) = (-1 : R) ^ (k - s) * (-1 : R) ^ (k - j) := by
  have hexp : (-1 : R) ^ (k - j) * (-1 : R) ^ (k - j) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  calc
    (-1 : R) ^ (j - s)
        = (-1 : R) ^ (j - s) * ((-1 : R) ^ (k - j) * (-1 : R) ^ (k - j)) := by
          rw [hexp, mul_one]
    _ = (-1 : R) ^ ((j - s) + (k - j)) * (-1 : R) ^ (k - j) := by
          rw [← mul_assoc, ← pow_add]
    _ = (-1 : R) ^ (k - s) * (-1 : R) ^ (k - j) := by
          rw [show (j - s) + (k - j) = k - s by omega]

private lemma sum_neg_one_pow_choose_mul_choose_Icc_int {s k : ℕ} (hsk : s ≤ k) :
    ∑ j ∈ Finset.Icc s k, (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * (j.choose s : ℤ) =
      if k = s then 1 else 0 := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  rw [show k + 1 - s = k - s + 1 by omega]
  have hrewrite :
      ∑ i ∈ Finset.range (k - s + 1),
          (-1 : ℤ) ^ (k - (s + i)) * (k.choose (s + i) : ℤ) * ((s + i).choose s : ℤ) =
        (k.choose s : ℤ) * ∑ i ∈ Finset.range (k - s + 1),
          (1 : ℤ) ^ i * (-1 : ℤ) ^ (k - s - i) * ((k - s).choose i : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcm : k.choose (s + i) * (s + i).choose s = k.choose s * (k - s).choose i := by
      simpa [Nat.add_sub_cancel_left] using Nat.choose_mul (Nat.le_add_right s i) (n := k)
    rw [show k - (s + i) = k - s - i by omega, mul_assoc, ← Nat.cast_mul, hcm, Nat.cast_mul,
      one_pow, one_mul]
    ring
  rw [hrewrite, ← add_pow (1 : ℤ) (-1 : ℤ) (k - s)]
  rcases eq_or_ne k s with rfl | hne
  · simp
  · simp [hne, zero_pow (by omega : k - s ≠ 0)]

/-- Binomial orthogonality with alternating exponent $k - j$: for $s \le k$ over any ring $R$,
$\sum_{j=s}^{k} (-1)^{k - j} \binom{k}{j} \binom{j}{s} = \delta_{k, s}$. -/
theorem sum_neg_one_pow_choose_mul_choose_Icc {R : Type*} [Ring R] {s k : ℕ} (hsk : s ≤ k) :
    ∑ j ∈ Finset.Icc s k, (-1 : R) ^ (k - j) * (k.choose j : R) * (j.choose s : R) =
      if k = s then 1 else 0 := by
  have hcast := congrArg (Int.cast (R := R)) (sum_neg_one_pow_choose_mul_choose_Icc_int hsk)
  simpa [Int.cast_sum] using hcast

/-- Binomial orthogonality with alternating exponent $k + j$: for $s \le k$ over any ring $R$,
$\sum_{j=s}^{k} (-1)^{k + j} \binom{k}{j} \binom{j}{s} = \delta_{k, s}$. -/
theorem sum_neg_one_pow_add_choose_mul_choose_Icc {R : Type*} [Ring R] {s k : ℕ} (hsk : s ≤ k) :
    ∑ j ∈ Finset.Icc s k, (-1 : R) ^ (k + j) * (k.choose j : R) * (j.choose s : R) =
      if k = s then 1 else 0 := by
  rw [← sum_neg_one_pow_choose_mul_choose_Icc (R := R) hsk]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [neg_one_pow_add_eq_sub (Finset.mem_Icc.1 hj).2]

/-- Dual binomial orthogonality with alternating exponent $j - s$: for $s \le k$ over any ring $R$,
$\sum_{j=s}^{k} (-1)^{j - s} \binom{k}{j} \binom{j}{s} = \delta_{k, s}$. -/
theorem sum_neg_one_pow_sub_left_choose_mul_choose_Icc {R : Type*} [Ring R]
    {s k : ℕ} (hsk : s ≤ k) :
    ∑ j ∈ Finset.Icc s k, (-1 : R) ^ (j - s) * (k.choose j : R) * (j.choose s : R) =
      if k = s then 1 else 0 := by
  have hfactor :
      ∑ j ∈ Finset.Icc s k, (-1 : R) ^ (j - s) * (k.choose j : R) * (j.choose s : R) =
        (-1 : R) ^ (k - s) *
          ∑ j ∈ Finset.Icc s k, (-1 : R) ^ (k - j) * (k.choose j : R) * (j.choose s : R) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hsj, hjk⟩ := Finset.mem_Icc.1 hj
    rw [neg_one_pow_sub_left_eq_mul (R := R) hsj hjk, mul_assoc, mul_assoc, mul_assoc]
  rw [hfactor, sum_neg_one_pow_choose_mul_choose_Icc (R := R) hsk]
  split_ifs with hks
  · subst hks
    simp
  · simp

private lemma sum_range_eq_sum_Icc_of_choose {R : Type*} [Ring R] (s k : ℕ) (f : ℕ → R) :
    ∑ j ∈ Finset.range (k + 1), f j * (k.choose j : R) * (j.choose s : R) =
      ∑ j ∈ Finset.Icc s k, f j * (k.choose j : R) * (j.choose s : R) := by
  symm
  refine Finset.sum_subset
    (fun j hj ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_Icc.1 hj).2))
    fun j hj hjnot ↦ ?_
  have hjs : j < s := by
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc, not_and] at hjnot
    by_contra! hle
    exact hjnot hle (Nat.lt_succ_iff.1 hj)
  rw [Nat.choose_eq_zero_of_lt hjs, Nat.cast_zero, mul_zero]

/-- Range-sum binomial orthogonality with exponent $k - j$ over any ring $R$ for all
$k, s \in \mathbb{N}$:
$\sum_{j=0}^{k} (-1)^{k - j} \binom{k}{j} \binom{j}{s} = \delta_{k, s}$. -/
theorem sum_neg_one_pow_choose_mul_choose_range {R : Type*} [Ring R] (k s : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (-1 : R) ^ (k - j) * (k.choose j : R) * (j.choose s : R) =
      if k = s then 1 else 0 := by
  by_cases hsk : s ≤ k
  · rw [sum_range_eq_sum_Icc_of_choose s k (fun j ↦ (-1 : R) ^ (k - j))]
    exact sum_neg_one_pow_choose_mul_choose_Icc hsk
  · have hks : k < s := Nat.lt_of_not_ge hsk
    rw [ite_eq_right hks.ne]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjs : j < s := lt_of_le_of_lt (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) hks
    rw [Nat.choose_eq_zero_of_lt hjs, Nat.cast_zero, mul_zero]

/-- Range-sum binomial orthogonality with exponent $k + j$ over any ring $R$ for all
$k, s \in \mathbb{N}$:
$\sum_{j=0}^{k} (-1)^{k + j} \binom{k}{j} \binom{j}{s} = \delta_{k, s}$. -/
theorem sum_neg_one_pow_add_choose_mul_choose_range {R : Type*} [Ring R] (k s : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (-1 : R) ^ (k + j) * (k.choose j : R) * (j.choose s : R) =
      if k = s then 1 else 0 := by
  rw [← sum_neg_one_pow_choose_mul_choose_range (R := R) k s]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [neg_one_pow_add_eq_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]

/-- Dual range-sum binomial orthogonality with exponent $j - s$ over any ring $R$ for all
$k, s \in \mathbb{N}$:
$\sum_{j=0}^{k} (-1)^{j - s} \binom{k}{j} \binom{j}{s} = \delta_{k, s}$. -/
theorem sum_neg_one_pow_sub_left_choose_mul_choose_range {R : Type*} [Ring R] (k s : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (-1 : R) ^ (j - s) * (k.choose j : R) * (j.choose s : R) =
      if k = s then 1 else 0 := by
  by_cases hsk : s ≤ k
  · rw [sum_range_eq_sum_Icc_of_choose s k (fun j ↦ (-1 : R) ^ (j - s))]
    exact sum_neg_one_pow_sub_left_choose_mul_choose_Icc hsk
  · have hks : k < s := Nat.lt_of_not_ge hsk
    rw [ite_eq_right hks.ne]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjs : j < s := lt_of_le_of_lt (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) hks
    rw [Nat.choose_eq_zero_of_lt hjs, Nat.cast_zero, mul_zero]

end Orthogonality

/-! ### Lower-triangular Pascal matrix and explicit alternating inverse -/

section PascalMatrix

/-- The $m \times m$ lower-triangular Pascal matrix over a semiring $R$, with $(i, j)$ entry
$\binom{i}{j}$. -/
def pascalMatrix (R : Type*) [Semiring R] (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦ (i.val.choose j.val : R)

/-- Definitional unfolding of `Combinatorics.pascalMatrix`. -/
theorem pascalMatrix_def (R : Type*) [Semiring R] (m : ℕ) :
    pascalMatrix R m = Matrix.of fun i j ↦ (i.val.choose j.val : R) :=
  rfl

/-- Pointwise entry formula for `Combinatorics.pascalMatrix`. -/
@[simp, grind =]
theorem pascalMatrix_apply {R : Type*} [Semiring R] {m : ℕ} (i j : Fin m) :
    pascalMatrix R m i j = (i.val.choose j.val : R) :=
  rfl

/-- Strict upper-triangular vanishing of `Combinatorics.pascalMatrix`. -/
theorem pascalMatrix_eq_zero_of_lt {R : Type*} [Semiring R] {m : ℕ} {i j : Fin m}
    (hij : i < j) : pascalMatrix R m i j = 0 := by
  simp [Nat.choose_eq_zero_of_lt hij]

/-- Diagonal entries of `Combinatorics.pascalMatrix` equal `1`. -/
@[grind =]
theorem pascalMatrix_diag {R : Type*} [Semiring R] {m : ℕ} (i : Fin m) :
    pascalMatrix R m i i = 1 := by
  simp

/-- The $m \times m$ alternating inverse Pascal matrix over a ring $R$, with $(i, j)$ entry
$(-1)^{i + j} \binom{i}{j}$. -/
def pascalInvMatrix (R : Type*) [Ring R] (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦ (-1 : R) ^ (i.val + j.val) * (i.val.choose j.val : R)

/-- Definitional unfolding of `Combinatorics.pascalInvMatrix`. -/
theorem pascalInvMatrix_def (R : Type*) [Ring R] (m : ℕ) :
    pascalInvMatrix R m =
      Matrix.of fun i j ↦ (-1 : R) ^ (i.val + j.val) * (i.val.choose j.val : R) :=
  rfl

/-- Pointwise entry formula for `Combinatorics.pascalInvMatrix`. -/
@[simp, grind =]
theorem pascalInvMatrix_apply {R : Type*} [Ring R] {m : ℕ} (i j : Fin m) :
    pascalInvMatrix R m i j = (-1 : R) ^ (i.val + j.val) * (i.val.choose j.val : R) :=
  rfl

/-- Strict upper-triangular vanishing of `Combinatorics.pascalInvMatrix`. -/
theorem pascalInvMatrix_eq_zero_of_lt {R : Type*} [Ring R] {m : ℕ} {i j : Fin m}
    (hij : i < j) : pascalInvMatrix R m i j = 0 := by
  simp [Nat.choose_eq_zero_of_lt hij]

/-- Diagonal entries of `Combinatorics.pascalInvMatrix` equal `1`. -/
@[grind =]
theorem pascalInvMatrix_diag {R : Type*} [Ring R] {m : ℕ} (i : Fin m) :
    pascalInvMatrix R m i i = 1 := by
  simp [← two_mul, pow_mul]

private lemma sum_fin_eq_sum_range_succ_of_choose {R : Type*} [Semiring R] {m : ℕ}
    (i : Fin m) (f : ℕ → R) :
    ∑ j : Fin m, (i.val.choose j.val : R) * f j.val =
      ∑ j ∈ Finset.range (i.val + 1), (i.val.choose j : R) * f j := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (i.val.choose j : R) * f j)]
  symm
  refine Finset.sum_subset (Finset.range_mono i.isLt) fun j _ hjnot ↦ ?_
  have hij : i.val < j := by
    rw [Finset.mem_range, not_lt] at hjnot
    exact hjnot
  rw [Nat.choose_eq_zero_of_lt hij, Nat.cast_zero, zero_mul]

/-- Right inverse identity: `pascalMatrix R m * pascalInvMatrix R m = 1` over any ring $R$. -/
theorem pascalMatrix_mul_pascalInvMatrix (R : Type*) [Ring R] (m : ℕ) :
    pascalMatrix R m * pascalInvMatrix R m = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum :
      ∑ j : Fin m, pascalMatrix R m i j * pascalInvMatrix R m j k =
        ∑ j ∈ Finset.range (i.val + 1),
          (-1 : R) ^ (j - k.val) * (i.val.choose j : R) * (j.choose k.val : R) := by
    calc
      ∑ j : Fin m, pascalMatrix R m i j * pascalInvMatrix R m j k
          = ∑ j : Fin m, (i.val.choose j.val : R) *
              ((-1 : R) ^ (j.val + k.val) * (j.val.choose k.val : R)) := by
            refine Finset.sum_congr rfl fun j _ ↦ by simp
      _ = ∑ j ∈ Finset.range (i.val + 1), (i.val.choose j : R) *
            ((-1 : R) ^ (j + k.val) * (j.choose k.val : R)) :=
            sum_fin_eq_sum_range_succ_of_choose i
              (fun j ↦ (-1 : R) ^ (j + k.val) * (j.choose k.val : R))
      _ = ∑ j ∈ Finset.range (i.val + 1),
            (-1 : R) ^ (j - k.val) * (i.val.choose j : R) * (j.choose k.val : R) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hkj : k.val ≤ j
            · rw [neg_one_pow_add_eq_sub hkj, ← mul_assoc,
                (Nat.cast_commute (i.val.choose j) ((-1 : R) ^ (j - k.val))).eq]
            · have hjk : j < k.val := Nat.lt_of_not_ge hkj
              rw [Nat.choose_eq_zero_of_lt hjk, Nat.cast_zero, mul_zero, mul_zero, mul_zero]
  rw [hsum, sum_neg_one_pow_sub_left_choose_mul_choose_range]
  simp [Fin.ext_iff]

/-- Left inverse identity: `pascalInvMatrix R m * pascalMatrix R m = 1` over any ring $R$. -/
theorem pascalInvMatrix_mul_pascalMatrix (R : Type*) [Ring R] (m : ℕ) :
    pascalInvMatrix R m * pascalMatrix R m = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum :
      ∑ j : Fin m, pascalInvMatrix R m i j * pascalMatrix R m j k =
        ∑ j ∈ Finset.range (i.val + 1),
          (-1 : R) ^ (i.val + j) * (i.val.choose j : R) * (j.choose k.val : R) := by
    calc
      ∑ j : Fin m, pascalInvMatrix R m i j * pascalMatrix R m j k
          = ∑ j : Fin m, (i.val.choose j.val : R) *
              ((-1 : R) ^ (i.val + j.val) * (j.val.choose k.val : R)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [pascalInvMatrix_apply, pascalMatrix_apply]
            rw [← mul_assoc, (Nat.cast_commute (i.val.choose j.val)
              ((-1 : R) ^ (i.val + j.val))).eq, mul_assoc]
      _ = ∑ j ∈ Finset.range (i.val + 1), (i.val.choose j : R) *
            ((-1 : R) ^ (i.val + j) * (j.choose k.val : R)) :=
            sum_fin_eq_sum_range_succ_of_choose i
              (fun j ↦ (-1 : R) ^ (i.val + j) * (j.choose k.val : R))
      _ = ∑ j ∈ Finset.range (i.val + 1),
            (-1 : R) ^ (i.val + j) * (i.val.choose j : R) * (j.choose k.val : R) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← mul_assoc,
              (Nat.cast_commute (i.val.choose j) ((-1 : R) ^ (i.val + j))).eq]
  rw [hsum, sum_neg_one_pow_add_choose_mul_choose_range]
  simp [Fin.ext_iff]

/-- The Pascal matrix `pascalMatrix R m` is a unit in `Matrix (Fin m) (Fin m) R` for every
ring $R$ and $m \in \mathbb{N}$. -/
theorem isUnit_pascalMatrix (R : Type*) [Ring R] (m : ℕ) : IsUnit (pascalMatrix R m) :=
  ⟨⟨pascalMatrix R m, pascalInvMatrix R m, pascalMatrix_mul_pascalInvMatrix R m,
    pascalInvMatrix_mul_pascalMatrix R m⟩, rfl⟩

/-- The alternating inverse Pascal matrix `pascalInvMatrix R m` is a unit in
`Matrix (Fin m) (Fin m) R` for every ring $R$ and $m \in \mathbb{N}$. -/
theorem isUnit_pascalInvMatrix (R : Type*) [Ring R] (m : ℕ) : IsUnit (pascalInvMatrix R m) :=
  ⟨⟨pascalInvMatrix R m, pascalMatrix R m, pascalInvMatrix_mul_pascalMatrix R m,
    pascalMatrix_mul_pascalInvMatrix R m⟩, rfl⟩

/-- Over any commutative ring $R$, $\det(\mathrm{pascalMatrix}\, R\, m) = 1$. -/
theorem det_pascalMatrix (R : Type*) [CommRing R] (m : ℕ) : (pascalMatrix R m).det = 1 := by
  have htri : (pascalMatrix R m).IsLowerTriangular := fun _ _ hij ↦
    pascalMatrix_eq_zero_of_lt hij
  rw [Matrix.det_of_isLowerTriangular _ htri]
  exact Finset.prod_eq_one fun i _ ↦ pascalMatrix_diag i

/-- Over any commutative ring $R$, $\det(\mathrm{pascalInvMatrix}\, R\, m) = 1$. -/
theorem det_pascalInvMatrix (R : Type*) [CommRing R] (m : ℕ) :
    (pascalInvMatrix R m).det = 1 := by
  have htri : (pascalInvMatrix R m).IsLowerTriangular := fun _ _ hij ↦
    pascalInvMatrix_eq_zero_of_lt hij
  rw [Matrix.det_of_isLowerTriangular _ htri]
  exact Finset.prod_eq_one fun i _ ↦ pascalInvMatrix_diag i

/-- Action of `pascalMatrix R m` on monomial vectors over any semiring $R$:
$(P_m(R) \cdot (1, x, \dots, x^{m-1})^T)_i = (x + 1)^i$. -/
theorem pascalMatrix_mulVec_pow {R : Type*} [Semiring R] (m : ℕ) (x : R) :
    (pascalMatrix R m).mulVec (fun j ↦ x ^ j.val) = fun i ↦ (x + 1) ^ i.val := by
  ext i
  have hmul : (pascalMatrix R m).mulVec (fun j ↦ x ^ j.val) i =
      ∑ j : Fin m, pascalMatrix R m i j * x ^ j.val := rfl
  have hsum :
      ∑ j : Fin m, pascalMatrix R m i j * x ^ j.val =
        ∑ j ∈ Finset.range (i.val + 1), (i.val.choose j : R) * x ^ j := by
    simpa [pascalMatrix_apply] using sum_fin_eq_sum_range_succ_of_choose i (fun j ↦ x ^ j)
  rw [hmul, hsum, (Commute.one_right x).add_pow i.val]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [one_pow, mul_one, (Nat.cast_commute (i.val.choose j) (x ^ j)).eq]

/-- Action of `pascalInvMatrix R m` on monomial vectors over any ring $R$:
$(P_m^{-1}(R) \cdot (1, x, \dots, x^{m-1})^T)_i = (x - 1)^i$. -/
theorem pascalInvMatrix_mulVec_pow {R : Type*} [Ring R] (m : ℕ) (x : R) :
    (pascalInvMatrix R m).mulVec (fun j ↦ x ^ j.val) = fun i ↦ (x - 1) ^ i.val := by
  ext i
  have hmul : (pascalInvMatrix R m).mulVec (fun j ↦ x ^ j.val) i =
      ∑ j : Fin m, pascalInvMatrix R m i j * x ^ j.val := rfl
  have hsum :
      ∑ j : Fin m, pascalInvMatrix R m i j * x ^ j.val =
        ∑ j ∈ Finset.range (i.val + 1),
          (-1 : R) ^ (i.val - j) * (i.val.choose j : R) * x ^ j := by
    calc
      ∑ j : Fin m, pascalInvMatrix R m i j * x ^ j.val
          = ∑ j : Fin m, (i.val.choose j.val : R) * ((-1 : R) ^ (i.val + j.val) * x ^ j.val) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [pascalInvMatrix_apply]
            rw [← mul_assoc, (Nat.cast_commute (i.val.choose j.val)
              ((-1 : R) ^ (i.val + j.val))).eq, mul_assoc]
      _ = ∑ j ∈ Finset.range (i.val + 1),
            (i.val.choose j : R) * ((-1 : R) ^ (i.val + j) * x ^ j) :=
            sum_fin_eq_sum_range_succ_of_choose i (fun j ↦ (-1 : R) ^ (i.val + j) * x ^ j)
      _ = ∑ j ∈ Finset.range (i.val + 1),
            (-1 : R) ^ (i.val - j) * (i.val.choose j : R) * x ^ j := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hji : j ≤ i.val := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
            rw [neg_one_pow_add_eq_sub hji, ← mul_assoc,
              (Nat.cast_commute (i.val.choose j) ((-1 : R) ^ (i.val - j))).eq]
  rw [hmul, hsum, sub_eq_add_neg, ((Commute.one_right x).neg_right).add_pow i.val]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcomm : Commute ((-1 : R) ^ (i.val - j)) (x ^ j) :=
    ((Commute.one_left x).neg_left).pow_left (i.val - j) |>.pow_right j
  rw [mul_assoc, (Nat.cast_commute (i.val.choose j) (x ^ j)).eq, ← mul_assoc, hcomm.eq]

end PascalMatrix

/-! ### General binomial inversion equivalences -/

section Inversion

private lemma sum_Icc_one_eq_sum_range_succ {M : Type*} [AddCommMonoid M] (k : ℕ)
    (f : ℕ → M) :
    ∑ j ∈ Finset.Icc 1 (k + 1), f j = ∑ j ∈ Finset.range (k + 1), f (j + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, add_comm 1]

/-- Bounded $0$-based binomial inversion over any additive commutative group $M$: for fixed
$m \in \mathbb{N}$, $b_k = \sum_{j=0}^{k} \binom{k}{j} \cdot n_j$ for all $k \le m$ if and only if
$n_k = \sum_{j=0}^{k} (-1)^{k - j} \binom{k}{j} \cdot b_j$ for all $k \le m$. -/
theorem binomialInversion_iff_of_le {M : Type*} [AddCommGroup M] (b n : ℕ → M) (m : ℕ) :
    (∀ k ≤ m, b k = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) • n j) ↔
      (∀ k ≤ m, n k = ∑ j ∈ Finset.range (k + 1),
        ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) • b j) := by
  constructor
  · intro hb k hk
    symm
    calc
      ∑ j ∈ Finset.range (k + 1), ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) • b j
          = ∑ j ∈ Finset.range (k + 1), ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) •
              ∑ s ∈ Finset.range (k + 1), (j.choose s : ℤ) • n s := by
            refine Finset.sum_congr rfl fun j hj ↦ congrArg _ ?_
            have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
            rw [hb j (hjk.trans hk)]
            refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hjk)) fun s _ hsn ↦ ?_
            have hjs : j < s := by
              rw [Finset.mem_range, not_lt] at hsn
              exact hsn
            rw [Nat.choose_eq_zero_of_lt hjs, Nat.cast_zero, zero_smul]
      _ = ∑ s ∈ Finset.range (k + 1),
            (∑ j ∈ Finset.range (k + 1),
              (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * (j.choose s : ℤ)) • n s := by
            simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]
            exact Finset.sum_comm
      _ = ∑ s ∈ Finset.range (k + 1), (if k = s then (1 : ℤ) else 0) • n s := by
            simp_rw [sum_neg_one_pow_choose_mul_choose_range (R := ℤ)]
      _ = n k := by
            simp [ite_smul]
  · intro hn k hk
    symm
    calc
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) • n j
          = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) •
              ∑ s ∈ Finset.range (k + 1), ((-1 : ℤ) ^ (j - s) * (j.choose s : ℤ)) • b s := by
            refine Finset.sum_congr rfl fun j hj ↦ congrArg _ ?_
            have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
            rw [hn j (hjk.trans hk)]
            refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hjk)) fun s _ hsn ↦ ?_
            have hjs : j < s := by
              rw [Finset.mem_range, not_lt] at hsn
              exact hsn
            rw [Nat.choose_eq_zero_of_lt hjs, Nat.cast_zero, mul_zero, zero_smul]
      _ = ∑ s ∈ Finset.range (k + 1),
            (∑ j ∈ Finset.range (k + 1),
              (-1 : ℤ) ^ (j - s) * (k.choose j : ℤ) * (j.choose s : ℤ)) • b s := by
            simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ by
              ring_nf
      _ = ∑ s ∈ Finset.range (k + 1), (if k = s then (1 : ℤ) else 0) • b s := by
            simp_rw [sum_neg_one_pow_sub_left_choose_mul_choose_range (R := ℤ)]
      _ = b k := by
            simp [ite_smul]

/-- Full $0$-based binomial inversion over any additive commutative group $M$:
$b_k = \sum_{j=0}^{k} \binom{k}{j} \cdot n_j$ for all $k \in \mathbb{N}$ if and only if
$n_k = \sum_{j=0}^{k} (-1)^{k - j} \binom{k}{j} \cdot b_j$ for all $k \in \mathbb{N}$. -/
theorem binomialInversion_iff {M : Type*} [AddCommGroup M] (b n : ℕ → M) :
    (∀ k, b k = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) • n j) ↔
      (∀ k, n k = ∑ j ∈ Finset.range (k + 1),
        ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) • b j) :=
  ⟨fun hb k ↦ (binomialInversion_iff_of_le b n k).mp (fun j _ ↦ hb j) k le_rfl,
    fun hn k ↦ (binomialInversion_iff_of_le b n k).mpr (fun j _ ↦ hn j) k le_rfl⟩

/-- Bounded $1$-based binomial inversion over any additive commutative group $M$: for
$m \in \mathbb{N}$,
$b_k = \sum_{j=1}^{k} \binom{k - 1}{j - 1} \cdot n_j$ for $1 \le k \le m$ if and only if
$n_k = \sum_{j=1}^{k} (-1)^{k + j} \binom{k - 1}{j - 1} \cdot b_j$ for $1 \le k \le m$. -/
theorem binomialInversion_Icc_one_iff {M : Type*} [AddCommGroup M] (b n : ℕ → M) (m : ℕ) :
    (∀ k ∈ Finset.Icc 1 m,
        b k = ∑ j ∈ Finset.Icc 1 k, ((k - 1).choose (j - 1) : ℤ) • n j) ↔
      (∀ k ∈ Finset.Icc 1 m,
        n k = ∑ j ∈ Finset.Icc 1 k,
          ((-1 : ℤ) ^ (k + j) * ((k - 1).choose (j - 1) : ℤ)) • b j) := by
  cases m with
  | zero =>
    simp
  | succ m =>
    have hL :
        (∀ k ∈ Finset.Icc 1 (m + 1),
            b k = ∑ j ∈ Finset.Icc 1 k, ((k - 1).choose (j - 1) : ℤ) • n j) ↔
          (∀ k ≤ m, b (k + 1) = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) • n (j + 1)) := by
      constructor
      · intro h k hk
        have hstep := h (k + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
        rw [hstep, sum_Icc_one_eq_sum_range_succ]
        refine Finset.sum_congr rfl fun j _ ↦ by simp only [Nat.add_one_sub_one]
      · intro h k hk
        obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.1 hk
        obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
        rw [h k' (by omega), sum_Icc_one_eq_sum_range_succ]
        refine Finset.sum_congr rfl fun j _ ↦ by simp only [Nat.add_one_sub_one]
    have hR :
        (∀ k ∈ Finset.Icc 1 (m + 1),
            n k = ∑ j ∈ Finset.Icc 1 k,
              ((-1 : ℤ) ^ (k + j) * ((k - 1).choose (j - 1) : ℤ)) • b j) ↔
          (∀ k ≤ m, n (k + 1) = ∑ j ∈ Finset.range (k + 1),
            ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) • b (j + 1)) := by
      constructor
      · intro h k hk
        have hstep := h (k + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
        rw [hstep, sum_Icc_one_eq_sum_range_succ]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        simp only [Nat.add_one_sub_one]
        rw [show k + 1 + (j + 1) = (k + j) + 2 by omega, pow_add,
          show (-1 : ℤ) ^ 2 = 1 by decide, mul_one, neg_one_pow_add_eq_sub hjk]
      · intro h k hk
        obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.1 hk
        obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
        rw [h k' (by omega), sum_Icc_one_eq_sum_range_succ]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≤ k' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        simp only [Nat.add_one_sub_one]
        rw [show k' + 1 + (j + 1) = (k' + j) + 2 by omega, pow_add,
          show (-1 : ℤ) ^ 2 = 1 by decide, mul_one, neg_one_pow_add_eq_sub hjk]
    rw [hL, hR]
    exact binomialInversion_iff_of_le (fun k ↦ b (k + 1)) (fun k ↦ n (k + 1)) m

/-- $1$-based triangular recurrence inversion over any additive commutative group $M$:
$n_k = b_k - \sum_{j=1}^{k-1} \binom{k - 1}{j - 1} \cdot n_j$ for $1 \le k \le m$ if and only if
$n_k = \sum_{j=1}^{k} (-1)^{k + j} \binom{k - 1}{j - 1} \cdot b_j$ for $1 \le k \le m$. -/
theorem binomialInversion_rec_Icc_one_iff {M : Type*} [AddCommGroup M] (b n : ℕ → M) (m : ℕ) :
    (∀ k ∈ Finset.Icc 1 m,
        n k = b k - ∑ j ∈ Finset.Icc 1 (k - 1), ((k - 1).choose (j - 1) : ℤ) • n j) ↔
      (∀ k ∈ Finset.Icc 1 m,
        n k = ∑ j ∈ Finset.Icc 1 k,
          ((-1 : ℤ) ^ (k + j) * ((k - 1).choose (j - 1) : ℤ)) • b j) := by
  have hrec :
      (∀ k ∈ Finset.Icc 1 m,
          n k = b k - ∑ j ∈ Finset.Icc 1 (k - 1), ((k - 1).choose (j - 1) : ℤ) • n j) ↔
        (∀ k ∈ Finset.Icc 1 m,
          b k = ∑ j ∈ Finset.Icc 1 k, ((k - 1).choose (j - 1) : ℤ) • n j) := by
    refine forall₂_congr fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
    have hsplit :
        ∑ j ∈ Finset.Icc 1 k, ((k - 1).choose (j - 1) : ℤ) • n j =
          (∑ j ∈ Finset.Icc 1 (k - 1), ((k - 1).choose (j - 1) : ℤ) • n j) + n k := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
      rw [Nat.add_one_sub_one, Finset.sum_Icc_succ_top (by omega), Nat.add_one_sub_one,
        Nat.choose_self, Nat.cast_one, one_smul]
    rw [hsplit]
    exact ⟨fun h ↦ by rw [h]; abel, fun h ↦ by rw [h]; abel⟩
  exact hrec.trans (binomialInversion_Icc_one_iff b n m)

/-- Split $1$-based triangular recurrence inversion over any additive commutative group $M$ for
$m \ge 1$, separating the base equality $n_1 = b_1$ from the recurrence on $2 \le k \le m$. -/
theorem binomialInversion_rec_Icc_one_split_iff {M : Type*} [AddCommGroup M]
    (b n : ℕ → M) {m : ℕ} (hm : 1 ≤ m) :
    (n 1 = b 1 ∧ ∀ k ∈ Finset.Icc 2 m,
        n k = b k - ∑ j ∈ Finset.Icc 1 (k - 1), ((k - 1).choose (j - 1) : ℤ) • n j) ↔
      (∀ k ∈ Finset.Icc 1 m,
        n k = ∑ j ∈ Finset.Icc 1 k,
          ((-1 : ℤ) ^ (k + j) * ((k - 1).choose (j - 1) : ℤ)) • b j) := by
  have hsplit :
      (n 1 = b 1 ∧ ∀ k ∈ Finset.Icc 2 m,
          n k = b k - ∑ j ∈ Finset.Icc 1 (k - 1), ((k - 1).choose (j - 1) : ℤ) • n j) ↔
        (∀ k ∈ Finset.Icc 1 m,
          n k = b k - ∑ j ∈ Finset.Icc 1 (k - 1), ((k - 1).choose (j - 1) : ℤ) • n j) := by
    constructor
    · rintro ⟨h1, hge⟩ k hk
      obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.1 hk
      rcases eq_or_lt_of_le hk1 with rfl | hk2
      · simpa using h1
      · exact hge k (Finset.mem_Icc.2 ⟨hk2, hkm⟩)
    · intro h
      refine ⟨?_, fun k hk ↦ h k (Finset.mem_Icc.2 ⟨by linarith [(Finset.mem_Icc.1 hk).1],
        (Finset.mem_Icc.1 hk).2⟩)⟩
      simpa using h 1 (Finset.mem_Icc.2 ⟨le_rfl, hm⟩)
  exact hsplit.trans (binomialInversion_rec_Icc_one_iff b n m)

/-- Matrix-vector binomial inversion over any ring $R$:
$(P_m(R)) n = b \iff n = (P_m^{-1}(R)) b$. -/
theorem pascalMatrix_mulVec_eq_iff {R : Type*} [Ring R] {m : ℕ} (b n : Fin m → R) :
    (pascalMatrix R m).mulVec n = b ↔ n = (pascalInvMatrix R m).mulVec b := by
  constructor
  · intro h
    calc
      n = (1 : Matrix (Fin m) (Fin m) R).mulVec n := (Matrix.one_mulVec n).symm
      _ = (pascalInvMatrix R m * pascalMatrix R m).mulVec n := by
            rw [pascalInvMatrix_mul_pascalMatrix]
      _ = (pascalInvMatrix R m).mulVec ((pascalMatrix R m).mulVec n) :=
            (Matrix.mulVec_mulVec _ _ _).symm
      _ = (pascalInvMatrix R m).mulVec b := by rw [h]
  · intro h
    calc
      (pascalMatrix R m).mulVec n = (pascalMatrix R m).mulVec ((pascalInvMatrix R m).mulVec b) := by
            rw [h]
      _ = (pascalMatrix R m * pascalInvMatrix R m).mulVec b := Matrix.mulVec_mulVec _ _ _
      _ = (1 : Matrix (Fin m) (Fin m) R).mulVec b := by rw [pascalMatrix_mul_pascalInvMatrix]
      _ = b := Matrix.one_mulVec b

private lemma mulVec_pascalMatrix_eq_iff_Iio {R : Type*} [Ring R] {m : ℕ} (b n : Fin m → R) :
    (∀ k : Fin m, n k = b k - ∑ j ∈ Finset.Iio k, (k.val.choose j.val : R) * n j) ↔
      (pascalMatrix R m).mulVec n = b := by
  have hrow : ∀ k : Fin m,
      ((pascalMatrix R m).mulVec n) k =
        (∑ j ∈ Finset.Iio k, (k.val.choose j.val : R) * n j) + n k := fun k ↦ by
    have hmul : ((pascalMatrix R m).mulVec n) k = ∑ j : Fin m, pascalMatrix R m k j * n j := rfl
    have hIic :
        ∑ j : Fin m, pascalMatrix R m k j * n j =
          ∑ j ∈ Finset.Iic k, (k.val.choose j.val : R) * n j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      have hkj : k < j := by simpa [Finset.mem_Iic] using hj
      rw [← pascalMatrix_apply, pascalMatrix_eq_zero_of_lt hkj, zero_mul]
    have hsplit : Finset.Iic k = insert k (Finset.Iio k) := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio]
      rw [le_iff_eq_or_lt, or_comm]
    rw [hmul, hIic, hsplit, Finset.sum_insert Finset.notMem_Iio_self, Nat.choose_self,
      Nat.cast_one, one_mul, add_comm]
  constructor
  · intro h
    ext k
    rw [hrow k, h k, add_sub_cancel]
  · intro h k
    have hk := congrFun h k
    rw [hrow k] at hk
    exact eq_sub_of_add_eq' hk

/-- Finite-vector order-interval recurrence inversion over any ring $R$:
$n_k = b_k - \sum_{j < k} \binom{k}{j} n_j$ for all $k : \mathrm{Fin}\, m$ if and only if
$n_k = \sum_{j \le k} (-1)^{k + j} \binom{k}{j} b_j$ for all $k : \mathrm{Fin}\, m$. -/
theorem binomialInversion_fin_Iio_iff {R : Type*} [Ring R] {m : ℕ} (b n : Fin m → R) :
    (∀ k : Fin m, n k = b k - ∑ j ∈ Finset.Iio k, (k.val.choose j.val : R) * n j) ↔
      (∀ k : Fin m, n k = ∑ j ∈ Finset.Iic k,
        (-1 : R) ^ (k.val + j.val) * (k.val.choose j.val : R) * b j) := by
  have hR :
      (∀ k : Fin m, n k = ∑ j ∈ Finset.Iic k,
          (-1 : R) ^ (k.val + j.val) * (k.val.choose j.val : R) * b j) ↔
        n = (pascalInvMatrix R m).mulVec b := by
    have hrow : ∀ k : Fin m,
        ((pascalInvMatrix R m).mulVec b) k =
          ∑ j ∈ Finset.Iic k, (-1 : R) ^ (k.val + j.val) * (k.val.choose j.val : R) * b j := by
      intro k
      have hmul : ((pascalInvMatrix R m).mulVec b) k =
          ∑ j : Fin m, pascalInvMatrix R m k j * b j := rfl
      rw [hmul]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      have hkj : k < j := by simpa [Finset.mem_Iic] using hj
      rw [← pascalInvMatrix_apply, pascalInvMatrix_eq_zero_of_lt hkj, zero_mul]
    constructor
    · intro h
      ext k
      rw [h k, hrow k]
    · intro h k
      have hk := congrFun h k
      rw [hrow k] at hk
      exact hk
  exact (mulVec_pascalMatrix_eq_iff_Iio b n).trans ((pascalMatrix_mulVec_eq_iff b n).trans hR.symm)

private lemma sum_Iio_eq_sum_range_attach {R : Type*} [AddCommMonoid R] {m : ℕ} (k : Fin m)
    (f : Fin m → R) :
    ∑ j ∈ Finset.Iio k, f j =
      ∑ j ∈ (Finset.range k.val).attach, f ⟨j.val,
        lt_trans (Finset.mem_range.1 j.property) k.isLt⟩ := by
  refine Finset.sum_bij
    (fun j hj ↦ ⟨j.val, Finset.mem_range.2 (Fin.lt_def.1 (Finset.mem_Iio.1 hj))⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun a _ b _ hab ↦ Fin.ext (congrArg Subtype.val hab))
    (fun j _ ↦ ⟨⟨j.val, lt_trans (Finset.mem_range.1 j.property) k.isLt⟩,
      Finset.mem_Iio.2 (Fin.lt_def.2 (Finset.mem_range.1 j.property)), rfl⟩)
    (fun _ _ ↦ rfl)

private lemma sum_Iic_eq_sum_range_succ_attach {R : Type*} [AddCommMonoid R] {m : ℕ} (k : Fin m)
    (f : Fin m → R) :
    ∑ j ∈ Finset.Iic k, f j =
      ∑ j ∈ (Finset.range (k.val + 1)).attach,
        f ⟨j.val, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.1 (Finset.mem_range.1 j.property)) k.isLt⟩
          := by
  refine Finset.sum_bij
    (fun j hj ↦
      ⟨j.val, Finset.mem_range.2 (Nat.lt_succ_of_le (Fin.le_def.1 (Finset.mem_Iic.1 hj)))⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun a _ b _ hab ↦ Fin.ext (congrArg Subtype.val hab))
    (fun j _ ↦ ⟨⟨j.val,
      Nat.lt_of_le_of_lt (Nat.lt_succ_iff.1 (Finset.mem_range.1 j.property)) k.isLt⟩,
      Finset.mem_Iic.2 (Fin.le_def.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 j.property))), rfl⟩)
    (fun _ _ ↦ rfl)

/-- Finite-vector `Finset.range` triangular recurrence inversion over any ring $R$:
$n_k = b_k - \sum_{j < k} \binom{k}{j} n_j$ for all $k : \mathrm{Fin}\, m$ if and only if
$n_k = \sum_{j = 0}^{k} (-1)^{k + j} \binom{k}{j} b_j$ for all $k : \mathrm{Fin}\, m$. -/
theorem binomialInversion_fin_rec_iff {R : Type*} [Ring R] {m : ℕ} (b n : Fin m → R) :
    (∀ k : Fin m, n k = b k - ∑ j ∈ (Finset.range k.val).attach,
        (k.val.choose j.val : R) * n ⟨j.val, lt_trans (Finset.mem_range.1 j.property) k.isLt⟩) ↔
      (∀ k : Fin m, n k = ∑ j ∈ (Finset.range (k.val + 1)).attach,
        (-1 : R) ^ (k.val + j.val) * (k.val.choose j.val : R) *
          b ⟨j.val, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.1 (Finset.mem_range.1 j.property)) k.isLt⟩)
            := by
  have hL :
      (∀ k : Fin m, n k = b k - ∑ j ∈ (Finset.range k.val).attach,
          (k.val.choose j.val : R) * n ⟨j.val, lt_trans (Finset.mem_range.1 j.property) k.isLt⟩) ↔
        (∀ k : Fin m, n k = b k - ∑ j ∈ Finset.Iio k, (k.val.choose j.val : R) * n j) := by
    refine forall_congr' fun k ↦ ?_
    rw [sum_Iio_eq_sum_range_attach k (fun j ↦ (k.val.choose j.val : R) * n j)]
  have hR :
      (∀ k : Fin m, n k = ∑ j ∈ (Finset.range (k.val + 1)).attach,
          (-1 : R) ^ (k.val + j.val) * (k.val.choose j.val : R) *
            b ⟨j.val,
              Nat.lt_of_le_of_lt (Nat.lt_succ_iff.1 (Finset.mem_range.1 j.property)) k.isLt⟩) ↔
        (∀ k : Fin m, n k = ∑ j ∈ Finset.Iic k,
          (-1 : R) ^ (k.val + j.val) * (k.val.choose j.val : R) * b j) := by
    refine forall_congr' fun k ↦ ?_
    rw [sum_Iic_eq_sum_range_succ_attach k
      (fun j ↦ (-1 : R) ^ (k.val + j.val) * (k.val.choose j.val : R) * b j)]
  exact hL.trans ((binomialInversion_fin_Iio_iff b n).trans hR.symm)

end Inversion

/-! ### Concrete witnesses over `ℤ` and `ℝ` -/

section Witnesses

/-- Concrete $1$-based binomial inversion witness over $\mathbb{Z}$ with $b_1 = 15, b_2 = 45,
b_3 = 91$ and $n_1 = 15, n_2 = 30, n_3 = 16$, together with a negative check showing that omitting
the alternating signs fails to recover $n_2$. -/
theorem exists_binomialInversion_witness_int :
    ∃ b n : ℕ → ℤ,
      b 1 = 15 ∧ b 2 = 45 ∧ b 3 = 91 ∧
      n 1 = 15 ∧ n 2 = 30 ∧ n 3 = 16 ∧
      (∀ k ∈ Finset.Icc 1 3,
        b k = ∑ j ∈ Finset.Icc 1 k, ((k - 1).choose (j - 1) : ℤ) • n j) ∧
      (∀ k ∈ Finset.Icc 1 3,
        n k = ∑ j ∈ Finset.Icc 1 k,
          ((-1 : ℤ) ^ (k + j) * ((k - 1).choose (j - 1) : ℤ)) • b j) ∧
      n 2 ≠ ∑ j ∈ Finset.Icc 1 2, ((2 - 1).choose (j - 1) : ℤ) • b j := by
  let b : ℕ → ℤ
    | 1 => 15
    | 2 => 45
    | 3 => 91
    | _ => 0
  let n : ℕ → ℤ
    | 1 => 15
    | 2 => 30
    | 3 => 16
    | _ => 0
  have hb : ∀ k ∈ Finset.Icc 1 3,
      b k = ∑ j ∈ Finset.Icc 1 k, ((k - 1).choose (j - 1) : ℤ) • n j := by
    intro k hk
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by
      have h := Finset.mem_Icc.1 hk
      omega
    rcases hk_cases with rfl | rfl | rfl <;> decide
  have hn := (binomialInversion_Icc_one_iff b n 3).mp hb
  refine ⟨b, n, rfl, rfl, rfl, rfl, rfl, rfl, hb, hn, by decide⟩

/-- Concrete positive and negative witnesses over $\mathbb{R}$ on `Fin 3 → ℝ`: for
`b = ![15, 45, 91]` and `n = ![15, 30, 16]`, `(pascalMatrix ℝ 3).mulVec n = b`,
`(pascalInvMatrix ℝ 3).mulVec b = n`, and the finite triangular recurrence holds, whereas omitting
alternating signs gives `(pascalMatrix ℝ 3).mulVec b ≠ n` and
`pascalMatrix ℝ 3 * pascalMatrix ℝ 3 ≠ 1`. -/
theorem exists_binomialInversion_witness_real :
    ∃ b n : Fin 3 → ℝ,
      b = ![15, 45, 91] ∧
      n = ![15, 30, 16] ∧
      (pascalMatrix ℝ 3).mulVec n = b ∧
      (pascalInvMatrix ℝ 3).mulVec b = n ∧
      (∀ k : Fin 3, n k = b k - ∑ j ∈ (Finset.range k.val).attach,
        (k.val.choose j.val : ℝ) * n ⟨j.val, lt_trans (Finset.mem_range.1 j.property) k.isLt⟩) ∧
      (pascalMatrix ℝ 3).mulVec b ≠ n ∧
      pascalMatrix ℝ 3 * pascalMatrix ℝ 3 ≠ 1 := by
  let b : Fin 3 → ℝ := ![15, 45, 91]
  let n : Fin 3 → ℝ := ![15, 30, 16]
  have hmul : (pascalMatrix ℝ 3).mulVec n = b := by
    ext k
    have hk : (pascalMatrix ℝ 3).mulVec n k = ∑ j : Fin 3, pascalMatrix ℝ 3 k j * n j := rfl
    rw [hk, Fin.sum_univ_three]
    fin_cases k <;> simp [pascalMatrix_apply, b, n] <;> norm_num
  have hinv : (pascalInvMatrix ℝ 3).mulVec b = n :=
    ((pascalMatrix_mulVec_eq_iff b n).mp hmul).symm
  have hrec : ∀ k : Fin 3, n k = b k - ∑ j ∈ (Finset.range k.val).attach,
      (k.val.choose j.val : ℝ) * n ⟨j.val, lt_trans (Finset.mem_range.1 j.property) k.isLt⟩ := by
    intro k
    rw [← sum_Iio_eq_sum_range_attach k (fun j ↦ (k.val.choose j.val : ℝ) * n j)]
    exact (mulVec_pascalMatrix_eq_iff_Iio b n).mpr hmul k
  refine ⟨b, n, rfl, rfl, hmul, hinv, hrec, ?_, ?_⟩
  · intro hbad
    have h1 : (pascalMatrix ℝ 3).mulVec b 1 = n 1 := congrFun hbad 1
    have hsum : (pascalMatrix ℝ 3).mulVec b 1 = ∑ j : Fin 3, pascalMatrix ℝ 3 1 j * b j := rfl
    rw [hsum, Fin.sum_univ_three] at h1
    simp [pascalMatrix_apply, b, n] at h1
    norm_num at h1
  · intro hsq
    have h10 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 0) hsq
    rw [Matrix.mul_apply, Fin.sum_univ_three] at h10
    simp [pascalMatrix_apply] at h10

end Witnesses

end Combinatorics

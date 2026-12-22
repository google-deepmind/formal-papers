/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GaleRyser.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.StdBasis

/-!
# Switching Matrices, Linear Independence, and Ryser's Theorem

Reusable switching-matrix, linear-algebraic, and checkerboard-interchange infrastructure for
`{0, 1}`-valued matrices with prescribed row and column sums:

1. **Switching matrices and telescoping (`Matrix.switchingMatrix`, `Matrix.unitarySwitchingMatrix`,
   `Matrix.symmSwitchingMatrix`)**: rank-one factorization, zero line sums, transpose/swap
   symmetries, telescoping into unitary switching matrices, and the quadratic-form identity for
   symmetric switching matrices.
2. **2D prefix sums and basis of zero-sum matrices (`Matrix.prefixSum2D`, `Matrix.extCoeff`,
   `Matrix.zeroRowColSumSubmodule`, `Matrix.basisZeroRowColSumSubmodule`)**: inversion on sums of
   unitary switching matrices, zero-padded boundary recurrence, linear independence over any
   `[Ring R]`, full span and `Module.Basis` for `zeroRowColSumSubmodule p q R`, and rank
   `(p - 1) * (q - 1)`.
3. **Checkerboards and Ryser's 1957 Switching Theorem (`Matrix.IsPosCheckerboardAt`,
   `Matrix.IsNegCheckerboardAt`, `Matrix.posSwitch`, `Matrix.negSwitch`, `Matrix.PosSwitchStep`,
   `Matrix.AdjCheckerboardSwitch`)**: checkerboard switches, weighted-index acyclicity of
   `PosSwitchStep`, and **Ryser's Switching Theorem (1957)**.
4. **Concrete witnesses**: positive, multi-step, basis, and sharpness witnesses on `Fin 2 × Fin 2`
   and `Fin 3 × Fin 3`.

## Main declarations

* `Matrix.switchingMatrix`, `Matrix.switchingMatrix_apply`, `Matrix.rowSum_switchingMatrix`,
  `Matrix.colSum_switchingMatrix`, `Matrix.switchingMatrix_transpose`,
  `Matrix.switchingMatrix_swap_rows`, `Matrix.switchingMatrix_swap_cols`,
  `Matrix.dotProduct_switchingMatrix_mulVec`
* `Matrix.unitarySwitchingMatrix`, `Matrix.unitarySwitchingMatrix_apply`,
  `Matrix.rowSum_unitarySwitchingMatrix`, `Matrix.colSum_unitarySwitchingMatrix`,
  `Matrix.switchingMatrix_eq_sum_unitarySwitchingMatrix`
* `Matrix.symmSwitchingMatrix`, `Matrix.isSymm_symmSwitchingMatrix`,
  `Matrix.diag_symmSwitchingMatrix`, `Matrix.rowSum_symmSwitchingMatrix`,
  `Matrix.dotProduct_symmSwitchingMatrix_mulVec`
* `Matrix.prefixSum2D`, `Matrix.extCoeff`, `Matrix.zeroRowColSumSubmodule`,
  `Matrix.prefixSum2D_unitarySwitchingMatrix`, `Matrix.prefixSum2D_sum_unitarySwitchingMatrix`,
  `Matrix.eq_boundary_diff_of_eq_sum_unitarySwitchingMatrix`,
  `Matrix.sum_prefixSum2D_smul_unitarySwitchingMatrix`,
  `Matrix.linearIndependent_unitarySwitchingMatrix`,
  `Matrix.span_unitarySwitchingMatrix_eq_zeroRowColSumSubmodule`,
  `Matrix.basisZeroRowColSumSubmodule`, `Matrix.finrank_zeroRowColSumSubmodule`
* `Matrix.IsPosCheckerboardAt`, `Matrix.IsNegCheckerboardAt`, `Matrix.posSwitch`,
  `Matrix.negSwitch`, `Matrix.PosSwitchStep`, `Matrix.AdjCheckerboardSwitch`,
  `Matrix.adjCheckerboardSwitch_symm`, `Matrix.PosSwitchStep.indexSum_lt`,
  `Matrix.PosSwitchStep.irrefl_transGen`,
  `Matrix.reflTransGen_adjCheckerboardSwitch_of_rowSum_eq_colSum_eq`,
  `Matrix.reflTransGen_adjCheckerboardSwitch_iff_rowSum_eq_colSum_eq`
* `Matrix.exists_posSwitchStep_fin2`, `Matrix.exists_twoStep_posSwitch_not_adj_fin3`,
  `Matrix.exists_not_reflTransGen_adjCheckerboardSwitch_fin2`,
  `Matrix.exists_prefixSum2D_basis_witness_fin3`

## References

* David Ellison, Bertrand Jouve, Lewi Stone, *Switching checkerboards in (0,1)-matrices*,
  arXiv:2212.07706 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace Matrix

/-! ### 1. Switching matrices, unitary switching matrices, and telescoping -/

section SwitchingMatrices

/-- The `p × q` switching matrix associated with rows `(i, j)` and columns `(k, l)`, having
entries `+1` at `(i, k)` and `(j, l)` and `-1` at `(i, l)` and `(j, k)` when `i ≠ j` and
`k ≠ l` (and collapsing to `0` when `i = j` or `k = l`). -/
def switchingMatrix {p q : ℕ} {R : Type*} [Ring R] (i j : Fin p) (k l : Fin q) :
    Matrix (Fin p) (Fin q) R :=
  Matrix.single i k 1 + Matrix.single j l 1 - Matrix.single i l 1 - Matrix.single j k 1

lemma switchingMatrix_def {p q : ℕ} {R : Type*} [Ring R] (i j : Fin p) (k l : Fin q) :
    (switchingMatrix i j k l : Matrix (Fin p) (Fin q) R) =
      Matrix.single i k 1 + Matrix.single j l 1 - Matrix.single i l 1 - Matrix.single j k 1 := rfl

/-- Rank-one factored entry formula for `switchingMatrix`. -/
theorem switchingMatrix_apply_eq_mul {p q : ℕ} {R : Type*} [Ring R]
    (i j : Fin p) (k l : Fin q) (r : Fin p) (c : Fin q) :
    (switchingMatrix i j k l : Matrix (Fin p) (Fin q) R) r c =
      ((if i = r then (1 : R) else 0) - (if j = r then 1 else 0)) *
        ((if k = c then 1 else 0) - (if l = c then 1 else 0)) := by
  simp only [switchingMatrix_def, Matrix.sub_apply, Matrix.add_apply, Matrix.single_apply]
  by_cases hi : i = r <;> by_cases hj : j = r <;>
    by_cases hk : k = c <;> by_cases hl : l = c <;> simp [hi, hj, hk, hl]

/-- Entrywise evaluation of `switchingMatrix i j k l` when `i ≠ j` and `k ≠ l`. -/
theorem switchingMatrix_apply {p q : ℕ} {R : Type*} [Ring R]
    {i j : Fin p} {k l : Fin q} (hij : i ≠ j) (hkl : k ≠ l) (r : Fin p) (c : Fin q) :
    (switchingMatrix i j k l : Matrix (Fin p) (Fin q) R) r c =
      if r = i ∧ c = k then 1 else if r = j ∧ c = l then 1
      else if r = i ∧ c = l then -1 else if r = j ∧ c = k then -1 else 0 := by
  rw [switchingMatrix_apply_eq_mul]
  by_cases hri : r = i <;> by_cases hrj : r = j <;>
    by_cases hck : c = k <;> by_cases hcl : c = l <;> simp_all [eq_comm]

@[simp, grind =] theorem switchingMatrix_self_row {p q : ℕ} {R : Type*} [Ring R]
    (i : Fin p) (k l : Fin q) : (switchingMatrix i i k l : Matrix (Fin p) (Fin q) R) = 0 := by
  rw [switchingMatrix_def]; abel

@[simp, grind =] theorem switchingMatrix_self_col {p q : ℕ} {R : Type*} [Ring R]
    (i j : Fin p) (k : Fin q) : (switchingMatrix i j k k : Matrix (Fin p) (Fin q) R) = 0 := by
  rw [switchingMatrix_def]; abel

/-- Swapping the two row indices negates `switchingMatrix`. -/
theorem switchingMatrix_swap_rows {p q : ℕ} {R : Type*} [Ring R] (i j : Fin p) (k l : Fin q) :
    (switchingMatrix j i k l : Matrix (Fin p) (Fin q) R) = -switchingMatrix i j k l := by
  simp only [switchingMatrix_def]; abel

/-- Swapping the two column indices negates `switchingMatrix`. -/
theorem switchingMatrix_swap_cols {p q : ℕ} {R : Type*} [Ring R] (i j : Fin p) (k l : Fin q) :
    (switchingMatrix i j l k : Matrix (Fin p) (Fin q) R) = -switchingMatrix i j k l := by
  simp only [switchingMatrix_def]; abel

@[simp, grind =] theorem switchingMatrix_transpose {p q : ℕ} {R : Type*} [Ring R]
    (i j : Fin p) (k l : Fin q) :
    (switchingMatrix i j k l : Matrix (Fin p) (Fin q) R)ᵀ = switchingMatrix k l i j := by
  simp only [switchingMatrix_def, transpose_sub, transpose_add, transpose_single]; abel

@[simp, grind =] theorem rowSum_switchingMatrix {p q : ℕ} {R : Type*} [Ring R]
    (i j : Fin p) (k l : Fin q) :
    (switchingMatrix i j k l : Matrix (Fin p) (Fin q) R).rowSum = 0 := by
  ext r; rw [rowSum_apply]
  simp_rw [switchingMatrix_apply_eq_mul, ← mul_sum, sum_sub_distrib, sum_ite_eq, mem_univ,
    ite_true, sub_self, mul_zero, Pi.zero_apply]

@[simp, grind =] theorem colSum_switchingMatrix {p q : ℕ} {R : Type*} [Ring R]
    (i j : Fin p) (k l : Fin q) :
    (switchingMatrix i j k l : Matrix (Fin p) (Fin q) R).colSum = 0 := by
  rw [← rowSum_transpose, switchingMatrix_transpose, rowSum_switchingMatrix]

private lemma dotProduct_single_mulVec {p q : ℕ} {R : Type*} [Ring R]
    (i : Fin p) (k : Fin q) (x : Fin p → R) (y : Fin q → R) :
    x ⬝ᵥ ((Matrix.single i k (1 : R)) *ᵥ y) = x i * y k := by
  rw [Matrix.single_mulVec, dotProduct, one_mul,
    sum_eq_single i (fun r _ hr ↦ by simp [hr]) (fun h ↦ (h (mem_univ i)).elim)]
  simp

/-- Bilinear evaluation of `switchingMatrix i j k l` on vectors `x` and `y`. -/
theorem dotProduct_switchingMatrix_mulVec {p q : ℕ} {R : Type*} [Ring R]
    (i j : Fin p) (k l : Fin q) (x : Fin p → R) (y : Fin q → R) :
    x ⬝ᵥ ((switchingMatrix i j k l : Matrix (Fin p) (Fin q) R) *ᵥ y) =
      (x i - x j) * (y k - y l) := by
  simp only [switchingMatrix_def, sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add,
    dotProduct_single_mulVec]
  rw [sub_mul, mul_sub, mul_sub]; abel

/-- The unitary switching matrix `C_{a, a+1, b, b+1}` on adjacent rows `(a, a + 1)` and adjacent
columns `(b, b + 1)`. -/
def unitarySwitchingMatrix {p q : ℕ} {R : Type*} [Ring R]
    (a : Fin (p - 1)) (b : Fin (q - 1)) : Matrix (Fin p) (Fin q) R :=
  switchingMatrix ⟨a.val, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨b.val, by omega⟩ ⟨b.val + 1, by omega⟩

lemma unitarySwitchingMatrix_def {p q : ℕ} {R : Type*} [Ring R]
    (a : Fin (p - 1)) (b : Fin (q - 1)) :
    (unitarySwitchingMatrix a b : Matrix (Fin p) (Fin q) R) =
      switchingMatrix ⟨a.val, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨b.val, by omega⟩ ⟨b.val +
          1, by omega⟩ := rfl

/-- Entrywise evaluation of `unitarySwitchingMatrix a b` at `(r, c)`. -/
theorem unitarySwitchingMatrix_apply {p q : ℕ} {R : Type*} [Ring R]
    (a : Fin (p - 1)) (b : Fin (q - 1)) (r : Fin p) (c : Fin q) :
    (unitarySwitchingMatrix a b : Matrix (Fin p) (Fin q) R) r c =
      if r.val = a.val ∧ c.val = b.val then 1 else if r.val = a.val + 1 ∧ c.val = b.val + 1 then 1
      else if r.val = a.val ∧ c.val = b.val + 1 then -1 else if r.val = a.val + 1 ∧
          c.val = b.val then -1
      else 0 := by
  have hij : (⟨a.val, by omega⟩ : Fin p) ≠ ⟨a.val + 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have hkl : (⟨b.val, by omega⟩ : Fin q) ≠ ⟨b.val + 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  rw [unitarySwitchingMatrix_def, switchingMatrix_apply hij hkl]; simp only [Fin.ext_iff]

@[simp, grind =] theorem rowSum_unitarySwitchingMatrix {p q : ℕ} {R : Type*} [Ring R]
    (a : Fin (p - 1)) (b : Fin (q - 1)) :
    (unitarySwitchingMatrix a b : Matrix (Fin p) (Fin q) R).rowSum = 0 :=
  rowSum_switchingMatrix _ _ _ _

@[simp, grind =] theorem colSum_unitarySwitchingMatrix {p q : ℕ} {R : Type*} [Ring R]
    (a : Fin (p - 1)) (b : Fin (q - 1)) :
    (unitarySwitchingMatrix a b : Matrix (Fin p) (Fin q) R).colSum = 0 :=
  colSum_switchingMatrix _ _ _ _

@[simp, grind =] theorem unitarySwitchingMatrix_transpose {p q : ℕ} {R : Type*} [Ring R]
    (a : Fin (p - 1)) (b : Fin (q - 1)) :
    (unitarySwitchingMatrix a b : Matrix (Fin p) (Fin q) R)ᵀ = unitarySwitchingMatrix b a :=
  switchingMatrix_transpose _ _ _ _

private lemma sum_unitary_indicator_diff {p : ℕ} {R : Type*} [Ring R] (i r : Fin p) :
    ∀ d : ℕ, i.val + d < p →
      (∑ a : Fin (p - 1) with i.val ≤ a.val ∧ a.val < i.val + d,
        ((if a.val = r.val then (1 : R) else 0) - (if a.val + 1 = r.val then 1 else 0))) =
        (if i.val = r.val then 1 else 0) - (if i.val + d = r.val then 1 else 0)
  | 0, _ => by
    have he : (univ.filter fun a : Fin (p - 1) ↦ i.val ≤ a.val ∧ a.val < i.val + 0) = ∅ := by
      ext a; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega
    rw [he, sum_empty, add_zero, sub_self]
  | d + 1, hd => by
    let a₀ : Fin (p - 1) := ⟨i.val + d, by omega⟩
    have hfilt : (univ.filter fun a : Fin (p - 1) ↦ i.val ≤ a.val ∧ a.val < i.val + (d + 1)) =
        insert a₀ (univ.filter fun a : Fin (p - 1) ↦ i.val ≤ a.val ∧ a.val < i.val + d) := by
      ext a; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, a₀]; omega
    rw [hfilt, sum_insert (by simp [a₀]), sum_unitary_indicator_diff i r d (by omega)]
    dsimp only [a₀]; rw [← add_assoc]; abel

/-- **Telescoping theorem for switching matrices**: for `i ≤ j` in `Fin p` and `k ≤ l` in `Fin q`,
`switchingMatrix i j k l` decomposes as the rectangular sum of `unitarySwitchingMatrix a b`. -/
theorem switchingMatrix_eq_sum_unitarySwitchingMatrix {p q : ℕ} {R : Type*} [Ring R]
    {i j : Fin p} {k l : Fin q} (hij : i ≤ j) (hkl : k ≤ l) :
    (switchingMatrix i j k l : Matrix (Fin p) (Fin q) R) =
      ∑ a : Fin (p - 1) with i.val ≤ a.val ∧ a.val < j.val,
        ∑ b : Fin (q - 1) with k.val ≤ b.val ∧ b.val < l.val, unitarySwitchingMatrix a b := by
  ext r c
  rw [switchingMatrix_apply_eq_mul, Matrix.sum_apply]
  simp_rw [Matrix.sum_apply, unitarySwitchingMatrix_def, switchingMatrix_apply_eq_mul,
    Fin.ext_iff]
  have hrow :
      (∑ a : Fin (p - 1) with i.val ≤ a.val ∧ a.val < j.val,
        ((if a.val = r.val then (1 : R) else 0) - (if a.val + 1 = r.val then 1 else 0))) =
        (if i.val = r.val then 1 else 0) - (if j.val = r.val then 1 else 0) := by
    simpa [Nat.add_sub_of_le hij] using
      sum_unitary_indicator_diff (R := R) i r (j.val - i.val) (by omega)
  have hcol :
      (∑ b : Fin (q - 1) with k.val ≤ b.val ∧ b.val < l.val,
        ((if b.val = c.val then (1 : R) else 0) - (if b.val + 1 = c.val then 1 else 0))) =
        (if k.val = c.val then 1 else 0) - (if l.val = c.val then 1 else 0) := by
    simpa [Nat.add_sub_of_le hkl] using
      sum_unitary_indicator_diff (R := R) k c (l.val - k.val) (by omega)
  simp_rw [← Finset.mul_sum, hcol, ← Finset.sum_mul, hrow]

/-- The symmetric switching matrix `C_{i, j, k, l} + C_{i, j, k, l}ᵀ` for undirected-graph
degree-preserving switches. -/
def symmSwitchingMatrix {n : ℕ} {R : Type*} [Ring R] (i j k l : Fin n) :
    Matrix (Fin n) (Fin n) R :=
  switchingMatrix i j k l + (switchingMatrix i j k l)ᵀ

lemma symmSwitchingMatrix_def {n : ℕ} {R : Type*} [Ring R] (i j k l : Fin n) :
    (symmSwitchingMatrix i j k l : Matrix (Fin n) (Fin n) R) =
      switchingMatrix i j k l + (switchingMatrix i j k l)ᵀ := rfl

@[simp] theorem isSymm_symmSwitchingMatrix {n : ℕ} {R : Type*} [Ring R] (i j k l : Fin n) :
    (symmSwitchingMatrix i j k l : Matrix (Fin n) (Fin n) R).IsSymm :=
  Matrix.isSymm_add_transpose_self _

/-- When `{i, j}` and `{k, l}` are disjoint, the diagonal of `symmSwitchingMatrix i j k l` is
identically zero. -/
theorem diag_symmSwitchingMatrix {n : ℕ} {R : Type*} [Ring R] {i j k l : Fin n}
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    (symmSwitchingMatrix i j k l : Matrix (Fin n) (Fin n) R).diag = 0 := by
  ext r
  simp only [diag_apply, symmSwitchingMatrix_def, Matrix.add_apply, Matrix.transpose_apply,
    switchingMatrix_apply_eq_mul, Pi.zero_apply]
  by_cases hri : i = r <;> by_cases hrj : j = r <;>
    by_cases hrk : k = r <;> by_cases hrl : l = r <;> simp_all

@[simp, grind =] theorem rowSum_symmSwitchingMatrix {n : ℕ} {R : Type*} [Ring R]
    (i j k l : Fin n) :
    (symmSwitchingMatrix i j k l : Matrix (Fin n) (Fin n) R).rowSum = 0 := by
  rw [symmSwitchingMatrix_def, rowSum_add, rowSum_transpose, rowSum_switchingMatrix,
    colSum_switchingMatrix, add_zero]

@[simp, grind =] theorem colSum_symmSwitchingMatrix {n : ℕ} {R : Type*} [Ring R]
    (i j k l : Fin n) :
    (symmSwitchingMatrix i j k l : Matrix (Fin n) (Fin n) R).colSum = 0 := by
  rw [symmSwitchingMatrix_def, colSum_add, colSum_transpose, colSum_switchingMatrix,
    rowSum_switchingMatrix, add_zero]

/-- Quadratic-form identity for `symmSwitchingMatrix` over a commutative ring:
`x ⬝ᵥ (symmSwitchingMatrix i j k l *ᵥ x) = 2 * (x i - x j) * (x k - x l)`. -/
theorem dotProduct_symmSwitchingMatrix_mulVec {n : ℕ} {R : Type*} [CommRing R]
    (i j k l : Fin n) (x : Fin n → R) :
    x ⬝ᵥ ((symmSwitchingMatrix i j k l : Matrix (Fin n) (Fin n) R) *ᵥ x) =
      2 * (x i - x j) * (x k - x l) := by
  rw [symmSwitchingMatrix_def, add_mulVec, dotProduct_add, dotProduct_transpose_mulVec,
    dotProduct_switchingMatrix_mulVec]; ring

end SwitchingMatrices

/-! ### 2. 2D prefix sums, boundary recurrence, and basis of zero-sum matrices -/

section PrefixSumAndBasis

/-- The 2D prefix sum of `M : Matrix (Fin p) (Fin q) R` over rows `r ≤ a` and columns `c ≤ b`. -/
def prefixSum2D {p q : ℕ} {R : Type*} [AddCommMonoid R]
    (M : Matrix (Fin p) (Fin q) R) (a : Fin (p - 1)) (b : Fin (q - 1)) : R :=
  ∑ r : Fin p with r.val ≤ a.val, ∑ c : Fin q with c.val ≤ b.val, M r c

lemma prefixSum2D_def {p q : ℕ} {R : Type*} [AddCommMonoid R]
    (M : Matrix (Fin p) (Fin q) R) (a : Fin (p - 1)) (b : Fin (q - 1)) :
    prefixSum2D M a b = ∑ r : Fin p with r.val ≤ a.val, ∑ c : Fin q with c.val ≤ b.val, M r c := rfl

@[simp, grind =] lemma prefixSum2D_zero {p q : ℕ} {R : Type*} [AddCommMonoid R]
    (a : Fin (p - 1)) (b : Fin (q - 1)) :
    prefixSum2D (0 : Matrix (Fin p) (Fin q) R) a b = 0 := by simp [prefixSum2D_def]

@[simp, grind =] lemma prefixSum2D_add {p q : ℕ} {R : Type*} [AddCommMonoid R]
    (M N : Matrix (Fin p) (Fin q) R) (a : Fin (p - 1)) (b : Fin (q - 1)) :
    prefixSum2D (M + N) a b = prefixSum2D M a b + prefixSum2D N a b := by
  simp only [prefixSum2D_def, Matrix.add_apply, sum_add_distrib]

@[simp, grind =] lemma prefixSum2D_smul {p q : ℕ} {R S : Type*} [AddCommMonoid R] [DistribSMul S R]
    (s : S) (M : Matrix (Fin p) (Fin q) R) (a : Fin (p - 1)) (b : Fin (q - 1)) :
    prefixSum2D (s • M) a b = s • prefixSum2D M a b := by
  simp only [prefixSum2D_def, Matrix.smul_apply, smul_sum]

@[simp, grind =] lemma prefixSum2D_neg {p q : ℕ} {R : Type*} [AddCommGroup R]
    (M : Matrix (Fin p) (Fin q) R) (a : Fin (p - 1)) (b : Fin (q - 1)) :
    prefixSum2D (-M) a b = -prefixSum2D M a b := by
  simp only [prefixSum2D_def, Matrix.neg_apply, sum_neg_distrib]

@[simp, grind =] lemma prefixSum2D_sub {p q : ℕ} {R : Type*} [AddCommGroup R]
    (M N : Matrix (Fin p) (Fin q) R) (a : Fin (p - 1)) (b : Fin (q - 1)) :
    prefixSum2D (M - N) a b = prefixSum2D M a b - prefixSum2D N a b := by
  simp only [prefixSum2D_def, Matrix.sub_apply, sum_sub_distrib]

lemma prefixSum2D_sum {p q : ℕ} {ι R : Type*} [AddCommMonoid R] (s : Finset ι)
    (f : ι → Matrix (Fin p) (Fin q) R) (a : Fin (p - 1)) (b : Fin (q - 1)) :
    prefixSum2D (∑ i ∈ s, f i) a b = ∑ i ∈ s, prefixSum2D (f i) a b := by
  simp only [prefixSum2D_def, Matrix.sum_apply]; simp_rw [Finset.sum_comm (s := s)]

private lemma sum_prefix_indicator_eq {p : ℕ} {R : Type*} [Ring R] (k : ℕ) (hk : k < p)
    (a : Fin (p - 1)) :
    (∑ r : Fin p with r.val ≤ a.val, if k = r.val then (1 : R) else 0) =
        if k ≤ a.val then 1 else 0 := by
  by_cases h : k ≤ a.val
  · rw [ite_eq_left h, sum_eq_single_of_mem ⟨k, hk⟩ (by simp [h])]
    · simp
    · intro r _ hne; exact ite_eq_right fun heq ↦ hne (Fin.ext heq.symm)
  · rw [ite_eq_right h, sum_eq_zero]; intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr
    exact ite_eq_right fun heq ↦ h (by omega)

private lemma sum_prefix_indicator_diff {p : ℕ} {R : Type*} [Ring R] (a₀ a : Fin (p - 1)) :
    (∑ r : Fin p with r.val ≤ a.val,
      ((if a₀.val = r.val then (1 : R) else 0) - (if a₀.val + 1 = r.val then 1 else 0))) =
      if a₀ = a then 1 else 0 := by
  rw [sum_sub_distrib, sum_prefix_indicator_eq a₀.val (by omega) a,
    sum_prefix_indicator_eq (a₀.val + 1) (by omega) a]
  by_cases h : a₀ = a
  · subst h; simp
  · have hval : a₀.val ≠ a.val := fun heq ↦ h (Fin.ext heq)
    by_cases hle : a₀.val ≤ a.val <;>
      simp [h, hle, show a₀.val + 1 ≤ a.val ↔ a₀.val ≤ a.val ∧ a₀.val ≠ a.val by omega, hval]

/-- Evaluating `prefixSum2D` on `unitarySwitchingMatrix a₀ b₀` yields the Kronecker delta at
`(a₀, b₀)`. -/
@[simp, grind =] theorem prefixSum2D_unitarySwitchingMatrix {p q : ℕ} {R : Type*} [Ring R]
    (a₀ a : Fin (p - 1)) (b₀ b : Fin (q - 1)) :
    prefixSum2D (unitarySwitchingMatrix a₀ b₀ : Matrix (Fin p) (Fin q) R) a b =
      if a₀ = a ∧ b₀ = b then 1 else 0 := by
  rw [prefixSum2D_def]
  simp_rw [unitarySwitchingMatrix_def, switchingMatrix_apply_eq_mul, Fin.ext_iff, ← mul_sum,
    sum_prefix_indicator_diff b₀ b, ← sum_mul, sum_prefix_indicator_diff a₀ a]
  simp only [← Fin.ext_iff]
  by_cases ha : a₀ = a <;> by_cases hb : b₀ = b <;> simp [ha, hb]

/-- Inverting a linear combination of unitary switching matrices via `prefixSum2D`. -/
@[simp] theorem prefixSum2D_sum_unitarySwitchingMatrix {p q : ℕ} {R : Type*} [Ring R]
    (T : Fin (p - 1) → Fin (q - 1) → R) (a₀ : Fin (p - 1)) (b₀ : Fin (q - 1)) :
    prefixSum2D (∑ a : Fin (p - 1), ∑ b : Fin (q - 1),
        T a b • (unitarySwitchingMatrix a b : Matrix (Fin p) (Fin q) R)) a₀ b₀ = T a₀ b₀ := by
  simp only [prefixSum2D_sum, prefixSum2D_smul, prefixSum2D_unitarySwitchingMatrix, smul_eq_mul]
  rw [sum_eq_single a₀ _ (fun ha ↦ (ha (mem_univ a₀)).elim),
    sum_eq_single b₀ _ (fun hb ↦ (hb (mem_univ b₀)).elim)]
  · simp
  · intro b _ hb; simp [hb]
  · intro a _ ha; exact sum_eq_zero fun b _ ↦ by simp [ha]

/-- Zero-extension of a `(p - 1) × (q - 1)` coefficient array `T` to `ℤ × ℤ`, returning `0`
outside `[0, p - 1) × [0, q - 1)`. -/
def extCoeff {p q : ℕ} {R : Type*} [Zero R] (T : Fin (p - 1) → Fin (q - 1) → R) (i j : ℤ) : R :=
  if hi : 0 ≤ i ∧ i + 1 < p then
    if hj : 0 ≤ j ∧ j + 1 < q then T ⟨i.toNat, by omega⟩ ⟨j.toNat, by omega⟩ else 0
  else 0

lemma extCoeff_def {p q : ℕ} {R : Type*} [Zero R] (T : Fin (p - 1) → Fin (q - 1) → R)
    (i j : ℤ) : extCoeff T i j =
      if hi : 0 ≤ i ∧ i + 1 < p then
        if hj : 0 ≤ j ∧ j + 1 < q then T ⟨i.toNat, by omega⟩ ⟨j.toNat, by omega⟩ else 0
      else 0 := rfl

@[simp] lemma extCoeff_of_mem {p q : ℕ} {R : Type*} [Zero R]
    (T : Fin (p - 1) → Fin (q - 1) → R) (a : Fin (p - 1)) (b : Fin (q - 1)) :
    extCoeff T (a.val : ℤ) (b.val : ℤ) = T a b := by
  have ha : (0 : ℤ) ≤ a.val ∧ (a.val : ℤ) + 1 < p := by omega
  have hb : (0 : ℤ) ≤ b.val ∧ (b.val : ℤ) + 1 < q := by omega
  simp [extCoeff_def, ha, hb]

lemma extCoeff_of_not_mem {p q : ℕ} {R : Type*} [Zero R] (T : Fin (p - 1) → Fin (q - 1) → R)
    {i j : ℤ} (h : ¬((0 ≤ i ∧ i + 1 < p) ∧ (0 ≤ j ∧ j + 1 < q))) : extCoeff T i j = 0 := by
  rw [extCoeff_def]; split_ifs with hi hj
  · exact (h ⟨hi, hj⟩).elim
  · rfl
  · rfl

private lemma sum_sum_ite_eq_extCoeff {p q : ℕ} {R : Type*} [Ring R]
    (T : Fin (p - 1) → Fin (q - 1) → R) (u v : ℤ) :
    (∑ a : Fin (p - 1), ∑ b : Fin (q - 1),
      if (a.val : ℤ) = u ∧ (b.val : ℤ) = v then T a b else 0) = extCoeff T u v := by
  by_cases h : (0 ≤ u ∧ u + 1 < p) ∧ (0 ≤ v ∧ v + 1 < q)
  · have hu : (u.toNat : ℤ) = u := by omega
    have hv : (v.toNat : ℤ) = v := by omega
    simp only [extCoeff_def, h.1, h.2]
    rw [sum_eq_single ⟨u.toNat, by omega⟩ _ (fun ha ↦ (ha (mem_univ _)).elim)]
    · rw [sum_eq_single ⟨v.toNat, by omega⟩ _ (fun hb ↦ (hb (mem_univ _)).elim)]
      · simp [hu, hv]
      · intro b _ hb; exact ite_eq_right fun ⟨_, hbv⟩ ↦ hb (Fin.ext (by dsimp; omega))
    · intro a _ ha
      exact sum_eq_zero fun b _ ↦ ite_eq_right fun ⟨hau, _⟩ ↦ ha (Fin.ext (by dsimp; omega))
  · rw [extCoeff_of_not_mem T h]
    exact sum_eq_zero fun a _ ↦ sum_eq_zero fun b _ ↦
      ite_eq_right fun ⟨rfl, rfl⟩ ↦ h ⟨by omega, by omega⟩

/-- **Boundary recurrence lemma**: if `M = ∑ a, ∑ b, T a b • unitarySwitchingMatrix a b`, then every
entry `M i j` equals the four-term finite difference of the zero-padded extension `extCoeff T`. -/
theorem eq_boundary_diff_of_eq_sum_unitarySwitchingMatrix {p q : ℕ} {R : Type*} [Ring R]
    {M : Matrix (Fin p) (Fin q) R} {T : Fin (p - 1) → Fin (q - 1) → R}
    (hM : M = ∑ a : Fin (p - 1), ∑ b : Fin (q - 1),
      T a b • (unitarySwitchingMatrix a b : Matrix (Fin p) (Fin q) R)) (i : Fin p) (j : Fin q) :
    M i j = extCoeff T i.val j.val + extCoeff T (i.val - 1) (j.val - 1) -
      extCoeff T i.val (j.val - 1) - extCoeff T (i.val - 1) j.val := by
  subst hM; rw [Matrix.sum_apply]
  simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, unitarySwitchingMatrix_def,
    switchingMatrix_apply_eq_mul, Fin.ext_iff]
  have hterm (a : Fin (p - 1)) (b : Fin (q - 1)) :
      T a b * (((if a.val = i.val then (1 : R) else 0) - (if a.val + 1 = i.val then 1 else 0)) *
        ((if b.val = j.val then 1 else 0) - (if b.val + 1 = j.val then 1 else 0))) =
      (if (a.val : ℤ) = (i.val : ℤ) ∧ (b.val : ℤ) = (j.val : ℤ) then T a b else 0) +
      (if (a.val : ℤ) = (i.val : ℤ) - 1 ∧ (b.val : ℤ) = (j.val : ℤ) - 1 then T a b else 0) -
      (if (a.val : ℤ) = (i.val : ℤ) ∧ (b.val : ℤ) = (j.val : ℤ) - 1 then T a b else 0) -
      (if (a.val : ℤ) = (i.val : ℤ) - 1 ∧ (b.val : ℤ) = (j.val : ℤ) then T a b else 0) := by
    have hsplit (P Q : Prop) [Decidable P] [Decidable Q] :
        (if P then (1 : R) else 0) * (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
      by_cases p : P <;> by_cases q : Q <;> simp [p, q]
    have hmul (P : Prop) [Decidable P] :
        T a b * (if P then (1 : R) else 0) = if P then T a b else 0 := by
      by_cases p : P <;> simp [p]
    simp only [sub_mul, mul_sub, hsplit, hmul,
      show a.val = i.val ↔ (a.val : ℤ) = i.val by omega,
      show a.val + 1 = i.val ↔ (a.val : ℤ) = (i.val : ℤ) - 1 by omega,
      show b.val = j.val ↔ (b.val : ℤ) = j.val by omega,
      show b.val + 1 = j.val ↔ (b.val : ℤ) = (j.val : ℤ) - 1 by omega]
    abel
  simp_rw [hterm, sum_sub_distrib, sum_add_distrib, sum_sum_ite_eq_extCoeff]

/-- The `R`-submodule of `Matrix (Fin p) (Fin q) R` consisting of matrices whose row sums and
column sums are identically zero. -/
def zeroRowColSumSubmodule (p q : ℕ) (R : Type*) [Semiring R] :
    Submodule R (Matrix (Fin p) (Fin q) R) where
  carrier := {M | M.rowSum = 0 ∧ M.colSum = 0}
  zero_mem' := ⟨rowSum_zero, colSum_zero⟩
  add_mem' {A B} hA hB := by
    simp only [Set.mem_ofPred_eq, rowSum_add, colSum_add] at hA hB ⊢
    exact ⟨by rw [hA.1, hB.1, add_zero], by rw [hA.2, hB.2, add_zero]⟩
  smul_mem' c {A} hA := by
    simp only [Set.mem_ofPred_eq] at hA ⊢
    constructor
    · ext i; have hi : A.rowSum i = 0 := congr_fun hA.1 i
      rw [rowSum_apply] at hi ⊢; simp_rw [Matrix.smul_apply, smul_eq_mul, ← mul_sum, hi, mul_zero]
      rfl
    · ext j; have hj : A.colSum j = 0 := congr_fun hA.2 j
      rw [colSum_apply] at hj ⊢; simp_rw [Matrix.smul_apply, smul_eq_mul, ← mul_sum, hj, mul_zero]
      rfl

@[simp, grind =] lemma mem_zeroRowColSumSubmodule_iff {p q : ℕ} {R : Type*} [Semiring R]
    {M : Matrix (Fin p) (Fin q) R} :
    M ∈ zeroRowColSumSubmodule p q R ↔ M.rowSum = 0 ∧ M.colSum = 0 := Iff.rfl

lemma unitarySwitchingMatrix_mem_zeroRowColSumSubmodule {p q : ℕ} {R : Type*} [Ring R]
    (a : Fin (p - 1)) (b : Fin (q - 1)) :
    (unitarySwitchingMatrix a b : Matrix (Fin p) (Fin q) R) ∈ zeroRowColSumSubmodule p q R :=
  ⟨rowSum_unitarySwitchingMatrix a b, colSum_unitarySwitchingMatrix a b⟩

lemma switchingMatrix_mem_zeroRowColSumSubmodule {p q : ℕ} {R : Type*} [Ring R]
    (i j : Fin p) (k l : Fin q) :
    (switchingMatrix i j k l : Matrix (Fin p) (Fin q) R) ∈ zeroRowColSumSubmodule p q R :=
  ⟨rowSum_switchingMatrix i j k l, colSum_switchingMatrix i j k l⟩

private lemma intPrefixSum2D_eq_extCoeff {p q : ℕ} {R : Type*} [Ring R]
    {M : Matrix (Fin p) (Fin q) R} (hM : M ∈ zeroRowColSumSubmodule p q R) (u v : ℤ) :
    (∑ r : Fin p with (r.val : ℤ) ≤ u, ∑ c : Fin q with (c.val : ℤ) ≤ v, M r c) =
      extCoeff (prefixSum2D M) u v := by
  rw [mem_zeroRowColSumSubmodule_iff] at hM
  by_cases h : (0 ≤ u ∧ u + 1 < p) ∧ (0 ≤ v ∧ v + 1 < q)
  · let a : Fin (p - 1) := ⟨u.toNat, by omega⟩
    let b : Fin (q - 1) := ⟨v.toNat, by omega⟩
    have ha : (a.val : ℤ) = u := by dsimp [a]; omega
    have hb : (b.val : ℤ) = v := by dsimp [b]; omega
    rw [← ha, ← hb, extCoeff_of_mem (prefixSum2D M) a b, prefixSum2D_def]
    exact sum_congr (by ext r; simp [a]; omega) fun r _ ↦
      sum_congr (by ext c; simp [b]; omega) fun _ _ ↦ rfl
  · rw [extCoeff_of_not_mem (prefixSum2D M) h]
    by_cases hu0 : u < 0
    · exact sum_eq_zero fun r hr ↦ by simp only [mem_filter, mem_univ, true_and] at hr; omega
    · by_cases hv0 : v < 0
      · exact sum_eq_zero fun r _ ↦ sum_eq_zero fun c hc ↦ by
          simp only [mem_filter, mem_univ, true_and] at hc; omega
      · rcases (by omega : (p : ℤ) ≤ u + 1 ∨ (q : ℤ) ≤ v + 1) with hup | hvq
        · have hru : (univ.filter fun r : Fin p ↦ (r.val : ℤ) ≤ u) = univ := by
            ext r; simp only [mem_filter, mem_univ, true_and, iff_true]; omega
          rw [hru, Finset.sum_comm (f := fun r c ↦ M r c)]
          exact sum_eq_zero fun c _ ↦ by
            have hc : M.colSum c = 0 := congr_fun hM.2 c
            simpa only [colSum_apply] using hc
        · refine sum_eq_zero fun r _ ↦ ?_
          have hcv : (univ.filter fun c : Fin q ↦ (c.val : ℤ) ≤ v) = univ := by
            ext c; simp only [mem_filter, mem_univ, true_and, iff_true]; omega
          rw [hcv]; have hr : M.rowSum r = 0 := congr_fun hM.1 r
          simpa only [rowSum_apply] using hr

private lemma intPrefixSum2D_diff {p q : ℕ} {R : Type*} [Ring R]
    (M : Matrix (Fin p) (Fin q) R) (i : Fin p) (j : Fin q) :
    let P (u v : ℤ) : R :=
      ∑ r : Fin p with (r.val : ℤ) ≤ u, ∑ c : Fin q with (c.val : ℤ) ≤ v, M r c
    P i.val j.val + P (i.val - 1) (j.val - 1) - P i.val (j.val - 1) - P (i.val - 1) j.val =
        M i j := by
  intro P
  have hrow_diff (u : ℤ) : P u j.val - P u (j.val - 1) =
      ∑ r : Fin p with (r.val : ℤ) ≤ u, M r j := by
    simp only [P, ← sum_sub_distrib]
    refine sum_congr rfl fun r _ ↦ ?_
    have hj_ins : (univ.filter fun c : Fin q ↦ (c.val : ℤ) ≤ j.val) =
        insert j (univ.filter fun c : Fin q ↦ (c.val : ℤ) ≤ j.val - 1) := by
      ext c; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
    rw [hj_ins, sum_insert (by simp), add_sub_cancel_right]
  have hdiff : P i.val j.val +
      P (i.val - 1) (j.val - 1) - P i.val (j.val - 1) - P (i.val - 1) j.val =
      (P i.val j.val - P i.val (j.val - 1)) - (P (i.val - 1) j.val - P (i.val - 1) (j.val -
          1)) := by abel
  rw [hdiff, hrow_diff i.val, hrow_diff (i.val - 1)]
  have hi_ins : (univ.filter fun r : Fin p ↦ (r.val : ℤ) ≤ i.val) =
      insert i (univ.filter fun r : Fin p ↦ (r.val : ℤ) ≤ i.val - 1) := by
    ext r; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
  rw [hi_ins, sum_insert (by simp), add_sub_cancel_right]

/-- **Basis reconstruction**: every matrix in `zeroRowColSumSubmodule p q R` equals the linear
combination of `unitarySwitchingMatrix a b` with coefficients `prefixSum2D M a b`. -/
theorem sum_prefixSum2D_smul_unitarySwitchingMatrix {p q : ℕ} {R : Type*} [Ring R]
    {M : Matrix (Fin p) (Fin q) R} (hM : M ∈ zeroRowColSumSubmodule p q R) :
    ∑ a : Fin (p - 1), ∑ b : Fin (q - 1),
      prefixSum2D M a b • (unitarySwitchingMatrix a b : Matrix (Fin p) (Fin q) R) = M := by
  ext i j
  rw [eq_boundary_diff_of_eq_sum_unitarySwitchingMatrix rfl i j]
  simp_rw [← intPrefixSum2D_eq_extCoeff hM]
  exact intPrefixSum2D_diff M i j

/-- **Linear independence of unitary switching matrices**: over any ring `R`, the family
`unitarySwitchingMatrix a b` (`(a, b) : Fin (p - 1) × Fin (q - 1)`) is `R`-linearly
independent. -/
theorem linearIndependent_unitarySwitchingMatrix (p q : ℕ) (R : Type*) [Ring R] :
    LinearIndependent R (fun ab : Fin (p - 1) × Fin (q - 1) ↦
      (unitarySwitchingMatrix ab.1 ab.2 : Matrix (Fin p) (Fin q) R)) := by
  rw [Fintype.linearIndependent_iff]; intro g hg ab
  have hg' : ∑ a : Fin (p - 1), ∑ b : Fin (q - 1),
      g (a, b) • (unitarySwitchingMatrix a b : Matrix (Fin p) (Fin q) R) = 0 := by
    simpa [Fintype.sum_prod_type] using hg
  simpa using congrArg (fun N ↦ prefixSum2D N ab.1 ab.2) hg'

/-- The unitary switching matrices span `zeroRowColSumSubmodule p q R`. -/
theorem span_unitarySwitchingMatrix_eq_zeroRowColSumSubmodule (p q : ℕ) (R : Type*) [Ring R] :
    Submodule.span R (Set.range fun ab : Fin (p - 1) × Fin (q - 1) ↦
        (unitarySwitchingMatrix ab.1 ab.2 : Matrix (Fin p) (Fin q) R)) =
      zeroRowColSumSubmodule p q R := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]; rintro _ ⟨ab, rfl⟩
    exact unitarySwitchingMatrix_mem_zeroRowColSumSubmodule ab.1 ab.2
  · intro M hM; rw [← sum_prefixSum2D_smul_unitarySwitchingMatrix hM]
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, b), rfl⟩)

/-- Canonical `Module.Basis` of `zeroRowColSumSubmodule p q R` indexed by
`Fin (p - 1) × Fin (q - 1)`, given by the unitary switching matrices. -/
noncomputable def basisZeroRowColSumSubmodule (p q : ℕ) (R : Type*) [Ring R] :
    Module.Basis (Fin (p - 1) × Fin (q - 1)) R (zeroRowColSumSubmodule p q R) :=
  Module.Basis.ofRepr
    { toFun := fun M ↦ Finsupp.equivFunOnFinite.symm fun ab ↦ prefixSum2D M.val ab.1 ab.2
      map_add' := fun M N ↦ by ext ab; simp
      map_smul' := fun r M ↦ by ext ab; simp
      invFun := fun f ↦
        ⟨∑ ab : Fin (p - 1) × Fin (q - 1),
            f ab • (unitarySwitchingMatrix ab.1 ab.2 : Matrix (Fin p) (Fin q) R),
          Submodule.sum_mem _ fun ab _ ↦ Submodule.smul_mem _ _
            (unitarySwitchingMatrix_mem_zeroRowColSumSubmodule ab.1 ab.2)⟩
      left_inv := fun M ↦ by
        ext i j; have h := sum_prefixSum2D_smul_unitarySwitchingMatrix M.property
        simpa [Fintype.sum_prod_type] using congr_fun (congr_fun h i) j
      right_inv := fun f ↦ by
        ext ab; simp only [Finsupp.coe_equivFunOnFinite_symm, Fintype.sum_prod_type]
        exact prefixSum2D_sum_unitarySwitchingMatrix (fun a b ↦ f (a, b)) ab.1 ab.2 }

@[simp] theorem basisZeroRowColSumSubmodule_repr_apply {p q : ℕ} {R : Type*} [Ring R]
    (M : zeroRowColSumSubmodule p q R) (ab : Fin (p - 1) × Fin (q - 1)) :
    (basisZeroRowColSumSubmodule p q R).repr M ab = prefixSum2D M.val ab.1 ab.2 := rfl

@[simp] theorem basisZeroRowColSumSubmodule_apply {p q : ℕ} {R : Type*} [Ring R]
    (ab : Fin (p - 1) × Fin (q - 1)) :
    ((basisZeroRowColSumSubmodule p q R ab : zeroRowColSumSubmodule p q R) :
        Matrix (Fin p) (Fin q) R) = unitarySwitchingMatrix ab.1 ab.2 := by
  classical
  change (∑ cd : Fin (p - 1) × Fin (q - 1), (Finsupp.single ab (1 : R)) cd •
      (unitarySwitchingMatrix cd.1 cd.2 : Matrix (Fin p) (Fin q) R)) = _
  rw [Fintype.sum_eq_single ab fun cd hne ↦ by simp [hne.symm]]; simp

/-- The `R`-module of `p × q` matrices with zero row and column sums is free of rank
`(p - 1) * (q - 1)` whenever `R` satisfies `StrongRankCondition`. -/
theorem finrank_zeroRowColSumSubmodule (p q : ℕ) (R : Type*) [Ring R] [StrongRankCondition R] :
    Module.finrank R (zeroRowColSumSubmodule p q R) = (p - 1) * (q - 1) := by
  rw [Module.finrank_eq_card_basis (basisZeroRowColSumSubmodule p q R),
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

end PrefixSumAndBasis

/-! ### 3. Checkerboards, switches, and Ryser's 1957 Switching Theorem -/

section CheckerboardsAndRyser

section CheckerboardPreds

variable {α β : Type*} [LT α] [LT β]

/-- A *positive checkerboard* in `A : Matrix α β ℕ` at coordinates `(i, j, k, l)` satisfies
`i < j`, `k < l`, `A i k = 1`, `A j l = 1`, `A i l = 0`, and `A j k = 0`. -/
def IsPosCheckerboardAt (A : Matrix α β ℕ) (i j : α) (k l : β) : Prop :=
  i < j ∧ k < l ∧ A i k = 1 ∧ A j l = 1 ∧ A i l = 0 ∧ A j k = 0

/-- A *negative checkerboard* in `A : Matrix α β ℕ` at coordinates `(i, j, k, l)` satisfies
`i < j`, `k < l`, `A i k = 0`, `A j l = 0`, `A i l = 1`, and `A j k = 1`. -/
def IsNegCheckerboardAt (A : Matrix α β ℕ) (i j : α) (k l : β) : Prop :=
  i < j ∧ k < l ∧ A i k = 0 ∧ A j l = 0 ∧ A i l = 1 ∧ A j k = 1

lemma isPosCheckerboardAt_def (A : Matrix α β ℕ) (i j : α) (k l : β) :
    IsPosCheckerboardAt A i j k l ↔
      i < j ∧ k < l ∧ A i k = 1 ∧ A j l = 1 ∧ A i l = 0 ∧ A j k = 0 := Iff.rfl

lemma isNegCheckerboardAt_def (A : Matrix α β ℕ) (i j : α) (k l : β) :
    IsNegCheckerboardAt A i j k l ↔
      i < j ∧ k < l ∧ A i k = 0 ∧ A j l = 0 ∧ A i l = 1 ∧ A j k = 1 := Iff.rfl

@[simp, grind =] lemma isPosCheckerboardAt_iff {A : Matrix α β ℕ} {i j : α} {k l : β} :
    IsPosCheckerboardAt A i j k l ↔
      i < j ∧ k < l ∧ A i k = 1 ∧ A j l = 1 ∧ A i l = 0 ∧ A j k = 0 := Iff.rfl

@[simp, grind =] lemma isNegCheckerboardAt_iff {A : Matrix α β ℕ} {i j : α} {k l : β} :
    IsNegCheckerboardAt A i j k l ↔
      i < j ∧ k < l ∧ A i k = 0 ∧ A j l = 0 ∧ A i l = 1 ∧ A j k = 1 := Iff.rfl

/-- `Matrix.IsPosCheckerboardAt` is decidable when `<` on `α` and `β` is decidable. -/
instance decidableIsPosCheckerboardAt [DecidableLT α] [DecidableLT β]
    (A : Matrix α β ℕ) (i j : α) (k l : β) : Decidable (IsPosCheckerboardAt A i j k l) :=
  decidable_of_iff (i < j ∧ k < l ∧ A i k = 1 ∧ A j l = 1 ∧ A i l = 0 ∧ A j k = 0)
    isPosCheckerboardAt_iff.symm

/-- `Matrix.IsNegCheckerboardAt` is decidable when `<` on `α` and `β` is decidable. -/
instance decidableIsNegCheckerboardAt [DecidableLT α] [DecidableLT β]
    (A : Matrix α β ℕ) (i j : α) (k l : β) : Decidable (IsNegCheckerboardAt A i j k l) :=
  decidable_of_iff (i < j ∧ k < l ∧ A i k = 0 ∧ A j l = 0 ∧ A i l = 1 ∧ A j k = 1)
    isNegCheckerboardAt_iff.symm

@[grind =] theorem isPosCheckerboardAt_transpose_iff (A : Matrix α β ℕ) (i j : α) (k l : β) :
    IsPosCheckerboardAt Aᵀ k l i j ↔ IsPosCheckerboardAt A i j k l := by
  simp only [isPosCheckerboardAt_iff, transpose_apply]; tauto

@[grind =] theorem isNegCheckerboardAt_transpose_iff (A : Matrix α β ℕ) (i j : α) (k l : β) :
    IsNegCheckerboardAt Aᵀ k l i j ↔ IsNegCheckerboardAt A i j k l := by
  simp only [isNegCheckerboardAt_iff, transpose_apply]; tauto

end CheckerboardPreds

section SwitchOps

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Positive checkerboard switch at `(i, j, k, l)`: sets `(i, k)` and `(j, l)` to `1`, sets
`(i, l)` and `(j, k)` to `0`, and leaves all other entries of `A` unchanged. -/
def posSwitch (A : Matrix α β ℕ) (i j : α) (k l : β) : Matrix α β ℕ :=
  Matrix.of fun r c ↦
    if (r = i ∧ c = k) ∨ (r = j ∧ c = l) then 1
    else if (r = i ∧ c = l) ∨ (r = j ∧ c = k) then 0 else A r c

/-- Negative checkerboard switch at `(i, j, k, l)`: sets `(i, k)` and `(j, l)` to `0`, sets
`(i, l)` and `(j, k)` to `1`, and leaves all other entries of `A` unchanged. -/
def negSwitch (A : Matrix α β ℕ) (i j : α) (k l : β) : Matrix α β ℕ :=
  Matrix.of fun r c ↦
    if (r = i ∧ c = k) ∨ (r = j ∧ c = l) then 0
    else if (r = i ∧ c = l) ∨ (r = j ∧ c = k) then 1 else A r c

lemma posSwitch_def (A : Matrix α β ℕ) (i j : α) (k l : β) :
    posSwitch A i j k l = Matrix.of fun r c ↦
      if (r = i ∧ c = k) ∨ (r = j ∧ c = l) then 1
      else if (r = i ∧ c = l) ∨ (r = j ∧ c = k) then 0 else A r c := rfl

lemma negSwitch_def (A : Matrix α β ℕ) (i j : α) (k l : β) :
    negSwitch A i j k l = Matrix.of fun r c ↦
      if (r = i ∧ c = k) ∨ (r = j ∧ c = l) then 0
      else if (r = i ∧ c = l) ∨ (r = j ∧ c = k) then 1 else A r c := rfl

@[simp, grind =] lemma posSwitch_apply (A : Matrix α β ℕ) (i j : α) (k l : β) (r : α) (c : β) :
    posSwitch A i j k l r c =
      if (r = i ∧ c = k) ∨ (r = j ∧ c = l) then 1
      else if (r = i ∧ c = l) ∨ (r = j ∧ c = k) then 0 else A r c := rfl

@[simp, grind =] lemma negSwitch_apply (A : Matrix α β ℕ) (i j : α) (k l : β) (r : α) (c : β) :
    negSwitch A i j k l r c =
      if (r = i ∧ c = k) ∨ (r = j ∧ c = l) then 0
      else if (r = i ∧ c = l) ∨ (r = j ∧ c = k) then 1 else A r c := rfl

lemma posSwitch_apply_ik (A : Matrix α β ℕ) (i j : α) (k l : β) :
    posSwitch A i j k l i k = 1 := by simp

lemma posSwitch_apply_jl (A : Matrix α β ℕ) (i j : α) (k l : β) :
    posSwitch A i j k l j l = 1 := by simp

lemma posSwitch_apply_il (A : Matrix α β ℕ) {i j : α} {k l : β} (hij : i ≠ j) (hkl : k ≠ l) :
    posSwitch A i j k l i l = 0 := by simp [hij, hkl.symm]

lemma posSwitch_apply_jk (A : Matrix α β ℕ) {i j : α} {k l : β} (hij : i ≠ j) (hkl : k ≠ l) :
    posSwitch A i j k l j k = 0 := by simp [hij.symm, hkl]

lemma posSwitch_apply_of_ne (A : Matrix α β ℕ) {i j r : α} {k l c : β}
    (h : ¬((r = i ∨ r = j) ∧ (c = k ∨ c = l))) : posSwitch A i j k l r c = A r c := by
  simp only [posSwitch_apply]; split_ifs <;> tauto

lemma negSwitch_apply_ik (A : Matrix α β ℕ) (i j : α) (k l : β) :
    negSwitch A i j k l i k = 0 := by simp

lemma negSwitch_apply_jl (A : Matrix α β ℕ) (i j : α) (k l : β) :
    negSwitch A i j k l j l = 0 := by simp

lemma negSwitch_apply_il (A : Matrix α β ℕ) {i j : α} {k l : β} (hij : i ≠ j) (hkl : k ≠ l) :
    negSwitch A i j k l i l = 1 := by simp [hij, hkl.symm]

lemma negSwitch_apply_jk (A : Matrix α β ℕ) {i j : α} {k l : β} (hij : i ≠ j) (hkl : k ≠ l) :
    negSwitch A i j k l j k = 1 := by simp [hij.symm, hkl]

lemma negSwitch_apply_of_ne (A : Matrix α β ℕ) {i j r : α} {k l c : β}
    (h : ¬((r = i ∨ r = j) ∧ (c = k ∨ c = l))) : negSwitch A i j k l r c = A r c := by
  simp only [negSwitch_apply]; split_ifs <;> tauto

/-- Positive switching preserves `{0, 1}`-valuedness. -/
theorem IsZeroOneValued.posSwitch {A : Matrix α β ℕ} (hA : A.IsZeroOneValued)
    (i j : α) (k l : β) : (posSwitch A i j k l).IsZeroOneValued := fun r c ↦ by
  rw [posSwitch_apply]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl; exact hA r c]

/-- Negative switching preserves `{0, 1}`-valuedness. -/
theorem IsZeroOneValued.negSwitch {A : Matrix α β ℕ} (hA : A.IsZeroOneValued)
    (i j : α) (k l : β) : (negSwitch A i j k l).IsZeroOneValued := fun r c ↦ by
  rw [negSwitch_apply]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl; exact hA r c]

/-- Positive switching is the inverse of negative switching on a positive checkerboard. -/
theorem posSwitch_negSwitch {A : Matrix α β ℕ} {i j : α} {k l : β}
    (hij : i ≠ j) (hkl : k ≠ l) (hik : A i k = 1) (hjl : A j l = 1)
    (hil : A i l = 0) (hjk : A j k = 0) :
    posSwitch (negSwitch A i j k l) i j k l = A := by
  ext r c; rw [posSwitch_apply, negSwitch_apply]
  by_cases hri : r = i <;> by_cases hrj : r = j <;>
    by_cases hck : c = k <;> by_cases hcl : c = l <;> simp_all

/-- Negative switching is the inverse of positive switching on a negative checkerboard. -/
theorem negSwitch_posSwitch {A : Matrix α β ℕ} {i j : α} {k l : β}
    (hij : i ≠ j) (hkl : k ≠ l) (hik : A i k = 0) (hjl : A j l = 0)
    (hil : A i l = 1) (hjk : A j k = 1) :
    negSwitch (posSwitch A i j k l) i j k l = A := by
  ext r c; rw [negSwitch_apply, posSwitch_apply]
  by_cases hri : r = i <;> by_cases hrj : r = j <;>
    by_cases hck : c = k <;> by_cases hcl : c = l <;> simp_all

private lemma sum_eq_of_swap_two {γ : Type*} [Fintype γ] {f g : γ → ℕ} {a b : γ}
    (hab : a ≠ b) (hagree : ∀ x, x ≠ a → x ≠ b → f x = g x)
    (hsum : f a + f b = g a + g b) : ∑ x, f x = ∑ x, g x := by
  classical
  have h1 := Finset.add_sum_erase (univ : Finset γ) f (mem_univ a)
  have h2 := Finset.add_sum_erase (univ : Finset γ) g (mem_univ a)
  have h1' := Finset.add_sum_erase (univ.erase a) f (mem_erase.mpr ⟨hab.symm, mem_univ b⟩)
  have h2' := Finset.add_sum_erase (univ.erase a) g (mem_erase.mpr ⟨hab.symm, mem_univ b⟩)
  have hrest : ∑ x ∈ (univ.erase a).erase b, f x = ∑ x ∈ (univ.erase a).erase b, g x :=
    sum_congr rfl fun x hx ↦ by
      simp only [mem_erase, mem_univ, and_true] at hx; exact hagree x hx.2 hx.1
  omega

/-- Positive switching of a negative checkerboard preserves row sums. -/
theorem rowSum_posSwitch [Fintype β] {A : Matrix α β ℕ} {i j : α} {k l : β}
    (hij : i ≠ j) (hkl : k ≠ l) (hik : A i k = 0) (hjl : A j l = 0)
    (hil : A i l = 1) (hjk : A j k = 1) : (posSwitch A i j k l).rowSum = A.rowSum := by
  ext r; rw [rowSum_apply, rowSum_apply]
  by_cases hri : r = i
  · subst hri; refine sum_eq_of_swap_two hkl (fun c hck hcl ↦ by simp [hck, hcl]) ?_
    rw [posSwitch_apply_ik, posSwitch_apply_il A hij hkl, hik, hil]
  · by_cases hrj : r = j
    · subst hrj; refine sum_eq_of_swap_two hkl (fun c hck hcl ↦ by simp [hck, hcl]) ?_
      rw [posSwitch_apply_jk A hij hkl, posSwitch_apply_jl, hjk, hjl]
    · exact sum_congr rfl fun c _ ↦ by simp [hri, hrj]

/-- Positive switching of a negative checkerboard preserves column sums. -/
theorem colSum_posSwitch [Fintype α] {A : Matrix α β ℕ} {i j : α} {k l : β}
    (hij : i ≠ j) (hkl : k ≠ l) (hik : A i k = 0) (hjl : A j l = 0)
    (hil : A i l = 1) (hjk : A j k = 1) : (posSwitch A i j k l).colSum = A.colSum := by
  ext c; rw [colSum_apply, colSum_apply]
  by_cases hck : c = k
  · subst hck; refine sum_eq_of_swap_two hij (fun r hri hrj ↦ by simp [hri, hrj]) ?_
    rw [posSwitch_apply_ik, posSwitch_apply_jk A hij hkl, hik, hjk]
  · by_cases hcl : c = l
    · subst hcl; refine sum_eq_of_swap_two hij (fun r hri hrj ↦ by simp [hri, hrj]) ?_
      rw [posSwitch_apply_il A hij hkl, posSwitch_apply_jl, hil, hjl]
    · exact sum_congr rfl fun r _ ↦ by simp [hck, hcl]

/-- Negative switching of a positive checkerboard preserves row sums. -/
theorem rowSum_negSwitch [Fintype β] {A : Matrix α β ℕ} {i j : α} {k l : β}
    (hij : i ≠ j) (hkl : k ≠ l) (hik : A i k = 1) (hjl : A j l = 1)
    (hil : A i l = 0) (hjk : A j k = 0) : (negSwitch A i j k l).rowSum = A.rowSum := by
  have h := rowSum_posSwitch hij hkl (negSwitch_apply_ik A i j k l) (negSwitch_apply_jl A i j k l)
    (negSwitch_apply_il A hij hkl) (negSwitch_apply_jk A hij hkl)
  rwa [posSwitch_negSwitch hij hkl hik hjl hil hjk, eq_comm] at h

/-- Negative switching of a positive checkerboard preserves column sums. -/
theorem colSum_negSwitch [Fintype α] {A : Matrix α β ℕ} {i j : α} {k l : β}
    (hij : i ≠ j) (hkl : k ≠ l) (hik : A i k = 1) (hjl : A j l = 1)
    (hil : A i l = 0) (hjk : A j k = 0) : (negSwitch A i j k l).colSum = A.colSum := by
  have h := colSum_posSwitch hij hkl (negSwitch_apply_ik A i j k l) (negSwitch_apply_jl A i j k l)
    (negSwitch_apply_il A hij hkl) (negSwitch_apply_jk A hij hkl)
  rwa [posSwitch_negSwitch hij hkl hik hjl hil hjk, eq_comm] at h

/-- Positive switching turns a negative checkerboard into a positive checkerboard. -/
theorem isPosCheckerboardAt_posSwitch [Preorder α] [Preorder β] {A : Matrix α β ℕ}
    {i j : α} {k l : β} (hij : i < j) (hkl : k < l) :
    IsPosCheckerboardAt (posSwitch A i j k l) i j k l :=
  ⟨hij, hkl, posSwitch_apply_ik A i j k l, posSwitch_apply_jl A i j k l,
    posSwitch_apply_il A (ne_of_lt hij) (ne_of_lt hkl),
    posSwitch_apply_jk A (ne_of_lt hij) (ne_of_lt hkl)⟩

/-- Negative switching turns a positive checkerboard into a negative checkerboard. -/
theorem isNegCheckerboardAt_negSwitch [Preorder α] [Preorder β] {A : Matrix α β ℕ}
    {i j : α} {k l : β} (hij : i < j) (hkl : k < l) :
    IsNegCheckerboardAt (negSwitch A i j k l) i j k l :=
  ⟨hij, hkl, negSwitch_apply_ik A i j k l, negSwitch_apply_jl A i j k l,
    negSwitch_apply_il A (ne_of_lt hij) (ne_of_lt hkl),
    negSwitch_apply_jk A (ne_of_lt hij) (ne_of_lt hkl)⟩

end SwitchOps

section SwitchSteps

variable {p q : ℕ}

/-- A positive switch step adds `switchingMatrix i j k l` over `ℤ`. -/
theorem map_intCast_posSwitch_sub {A : Matrix (Fin p) (Fin q) ℕ} {i j : Fin p} {k l : Fin q}
    (h : IsNegCheckerboardAt A i j k l) :
    (posSwitch A i j k l).map Int.ofNat - A.map Int.ofNat = switchingMatrix i j k l := by
  rcases h with ⟨hij, hkl, hik, hjl, hil, hjk⟩; ext r c
  simp only [Matrix.sub_apply, Matrix.map_apply, Int.ofNat_eq_natCast,
    switchingMatrix_apply (ne_of_lt hij) (ne_of_lt hkl), posSwitch_apply]
  by_cases hri : r = i <;> by_cases hrj : r = j <;>
    by_cases hck : c = k <;> by_cases hcl : c = l <;>
    simp_all [ne_of_lt hij, (ne_of_lt hij).symm, ne_of_lt hkl, (ne_of_lt hkl).symm]

/-- A negative switch step subtracts `switchingMatrix i j k l` over `ℤ`. -/
theorem map_intCast_negSwitch_sub {A : Matrix (Fin p) (Fin q) ℕ} {i j : Fin p} {k l : Fin q}
    (h : IsPosCheckerboardAt A i j k l) :
    (negSwitch A i j k l).map Int.ofNat - A.map Int.ofNat = -switchingMatrix i j k l := by
  have hsub := map_intCast_posSwitch_sub (isNegCheckerboardAt_negSwitch h.1 h.2.1 (A := A))
  rw [posSwitch_negSwitch (ne_of_lt h.1) (ne_of_lt h.2.1) h.2.2.1 h.2.2.2.1
    h.2.2.2.2.1 h.2.2.2.2.2] at hsub
  rw [← hsub]; abel

/-- Oriented checkerboard switching step: `PosSwitchStep A B` holds when `B` is obtained from `A`
by switching one negative checkerboard to positive. -/
def PosSwitchStep (A B : Matrix (Fin p) (Fin q) ℕ) : Prop :=
  ∃ i j k l, IsNegCheckerboardAt A i j k l ∧ B = posSwitch A i j k l

lemma posSwitchStep_def (A B : Matrix (Fin p) (Fin q) ℕ) :
    PosSwitchStep A B ↔
      ∃ i j k l, IsNegCheckerboardAt A i j k l ∧ B = posSwitch A i j k l := Iff.rfl

@[simp, grind =] lemma posSwitchStep_iff {A B : Matrix (Fin p) (Fin q) ℕ} :
    PosSwitchStep A B ↔
      ∃ i j k l, IsNegCheckerboardAt A i j k l ∧ B = posSwitch A i j k l := Iff.rfl

/-- Undirected checkerboard adjacency: `AdjCheckerboardSwitch A B` holds when `B` is obtained from
`A` by switching either one negative checkerboard to positive or one positive checkerboard to
negative. -/
def AdjCheckerboardSwitch (A B : Matrix (Fin p) (Fin q) ℕ) : Prop :=
  (∃ i j k l, IsNegCheckerboardAt A i j k l ∧ B = posSwitch A i j k l) ∨
    (∃ i j k l, IsPosCheckerboardAt A i j k l ∧ B = negSwitch A i j k l)

lemma adjCheckerboardSwitch_def (A B : Matrix (Fin p) (Fin q) ℕ) :
    AdjCheckerboardSwitch A B ↔
      (∃ i j k l, IsNegCheckerboardAt A i j k l ∧ B = posSwitch A i j k l) ∨
        (∃ i j k l, IsPosCheckerboardAt A i j k l ∧ B = negSwitch A i j k l) := Iff.rfl

@[simp, grind =] lemma adjCheckerboardSwitch_iff {A B : Matrix (Fin p) (Fin q) ℕ} :
    AdjCheckerboardSwitch A B ↔
      (∃ i j k l, IsNegCheckerboardAt A i j k l ∧ B = posSwitch A i j k l) ∨
        (∃ i j k l, IsPosCheckerboardAt A i j k l ∧ B = negSwitch A i j k l) := Iff.rfl

/-- `AdjCheckerboardSwitch` is symmetric. -/
theorem adjCheckerboardSwitch_symm {A B : Matrix (Fin p) (Fin q) ℕ}
    (h : AdjCheckerboardSwitch A B) : AdjCheckerboardSwitch B A := by
  rw [adjCheckerboardSwitch_iff] at h ⊢
  rcases h with ⟨i, j, k, l, hneg, rfl⟩ | ⟨i, j, k, l, hpos, rfl⟩
  · exact Or.inr ⟨i, j, k, l, isPosCheckerboardAt_posSwitch hneg.1 hneg.2.1,
      (negSwitch_posSwitch (ne_of_lt hneg.1) (ne_of_lt hneg.2.1)
        hneg.2.2.1 hneg.2.2.2.1 hneg.2.2.2.2.1 hneg.2.2.2.2.2).symm⟩
  · exact Or.inl ⟨i, j, k, l, isNegCheckerboardAt_negSwitch hpos.1 hpos.2.1,
      (posSwitch_negSwitch (ne_of_lt hpos.1) (ne_of_lt hpos.2.1)
        hpos.2.2.1 hpos.2.2.2.1 hpos.2.2.2.2.1 hpos.2.2.2.2.2).symm⟩

instance instSymmAdjCheckerboardSwitch : Std.Symm (AdjCheckerboardSwitch (p := p) (q := q)) :=
  ⟨fun _ _ h ↦ adjCheckerboardSwitch_symm h⟩

/-- Undirected checkerboard adjacency is the symmetric closure of `PosSwitchStep`. -/
theorem adjCheckerboardSwitch_iff_posSwitchStep {A B : Matrix (Fin p) (Fin q) ℕ} :
    AdjCheckerboardSwitch A B ↔ PosSwitchStep A B ∨ PosSwitchStep B A := by
  constructor
  · rintro (h | ⟨i, j, k, l, hpc, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, j, k, l, isNegCheckerboardAt_negSwitch hpc.1 hpc.2.1,
        (posSwitch_negSwitch (ne_of_lt hpc.1) (ne_of_lt hpc.2.1)
          hpc.2.2.1 hpc.2.2.2.1 hpc.2.2.2.2.1 hpc.2.2.2.2.2).symm⟩
  · rintro (h | h)
    · exact Or.inl h
    · exact adjCheckerboardSwitch_symm (Or.inl h)

theorem PosSwitchStep.adjCheckerboardSwitch {A B : Matrix (Fin p) (Fin q) ℕ}
    (h : PosSwitchStep A B) : AdjCheckerboardSwitch A B := Or.inl h

theorem PosSwitchStep.isZeroOneValued {A B : Matrix (Fin p) (Fin q) ℕ}
    (hA : A.IsZeroOneValued) (h : PosSwitchStep A B) : B.IsZeroOneValued := by
  rcases h with ⟨i, j, k, l, _, rfl⟩; exact hA.posSwitch i j k l

theorem PosSwitchStep.rowSum_eq {A B : Matrix (Fin p) (Fin q) ℕ} (h : PosSwitchStep A B) :
    B.rowSum = A.rowSum := by
  rcases h with ⟨i, j, k, l, ⟨hij, hkl, hik, hjl, hil, hjk⟩, rfl⟩
  exact rowSum_posSwitch (ne_of_lt hij) (ne_of_lt hkl) hik hjl hil hjk

theorem PosSwitchStep.colSum_eq {A B : Matrix (Fin p) (Fin q) ℕ} (h : PosSwitchStep A B) :
    B.colSum = A.colSum := by
  rcases h with ⟨i, j, k, l, ⟨hij, hkl, hik, hjl, hil, hjk⟩, rfl⟩
  exact colSum_posSwitch (ne_of_lt hij) (ne_of_lt hkl) hik hjl hil hjk

theorem AdjCheckerboardSwitch.isZeroOneValued {A B : Matrix (Fin p) (Fin q) ℕ}
    (hA : A.IsZeroOneValued) (h : AdjCheckerboardSwitch A B) : B.IsZeroOneValued := by
  rcases h with ⟨i, j, k, l, _, rfl⟩ | ⟨i, j, k, l, _, rfl⟩
  · exact hA.posSwitch i j k l
  · exact hA.negSwitch i j k l

theorem AdjCheckerboardSwitch.rowSum_eq {A B : Matrix (Fin p) (Fin q) ℕ}
    (h : AdjCheckerboardSwitch A B) : B.rowSum = A.rowSum := by
  rcases (adjCheckerboardSwitch_iff_posSwitchStep.mp h) with hAB | hBA
  · exact hAB.rowSum_eq
  · exact hBA.rowSum_eq.symm

theorem AdjCheckerboardSwitch.colSum_eq {A B : Matrix (Fin p) (Fin q) ℕ}
    (h : AdjCheckerboardSwitch A B) : B.colSum = A.colSum := by
  rcases (adjCheckerboardSwitch_iff_posSwitchStep.mp h) with hAB | hBA
  · exact hAB.colSum_eq
  · exact hBA.colSum_eq.symm

theorem reflTransGen_adjCheckerboardSwitch_isZeroOneValued {A B : Matrix (Fin p) (Fin q) ℕ}
    (hA : A.IsZeroOneValued) (h : Relation.ReflTransGen AdjCheckerboardSwitch A B) :
    B.IsZeroOneValued := by
  induction h with
  | refl => exact hA
  | tail _ hstep ih => exact hstep.isZeroOneValued ih

theorem reflTransGen_adjCheckerboardSwitch_rowSum_eq {A B : Matrix (Fin p) (Fin q) ℕ}
    (h : Relation.ReflTransGen AdjCheckerboardSwitch A B) : A.rowSum = B.rowSum := by
  induction h with | refl => rfl | tail _ hstep ih => exact ih.trans hstep.rowSum_eq.symm

theorem reflTransGen_adjCheckerboardSwitch_colSum_eq {A B : Matrix (Fin p) (Fin q) ℕ}
    (h : Relation.ReflTransGen AdjCheckerboardSwitch A B) : A.colSum = B.colSum := by
  induction h with | refl => rfl | tail _ hstep ih => exact ih.trans hstep.colSum_eq.symm

/-- Every positive checkerboard switch strictly increases the weighted index sum
`∑ i, ∑ j, i.1 * j.1 * A i j`. -/
theorem PosSwitchStep.indexSum_lt {A B : Matrix (Fin p) (Fin q) ℕ} (h : PosSwitchStep A B) :
    (∑ i : Fin p, ∑ j : Fin q, i.val * j.val * A i j) <
      ∑ i : Fin p, ∑ j : Fin q, i.val * j.val * B i j := by
  rcases h with ⟨i, j, k, l, hneg, rfl⟩
  refine Int.ofNat_lt.mp ?_
  let u : Fin p → ℤ := fun r ↦ (r.val : ℤ)
  let v : Fin q → ℤ := fun c ↦ (c.val : ℤ)
  have hdot := dotProduct_switchingMatrix_mulVec i j k l u v
  rw [← map_intCast_posSwitch_sub hneg] at hdot
  have hcast :
      ((∑ r : Fin p, ∑ c : Fin q, r.val * c.val * posSwitch A i j k l r c : ℕ) : ℤ) -
        ((∑ r : Fin p, ∑ c : Fin q, r.val * c.val * A r c : ℕ) : ℤ) =
        u ⬝ᵥ (((posSwitch A i j k l).map Int.ofNat - A.map Int.ofNat) *ᵥ v) := by
    simp only [dotProduct, mulVec, Matrix.sub_apply, Matrix.map_apply, Int.ofNat_eq_natCast,
      u, v]
    push_cast; simp_rw [← sum_sub_distrib, mul_sum]; refine sum_congr rfl fun r _ ↦ ?_
    refine sum_congr rfl fun c _ ↦ ?_; ring
  have h1 : (0 : ℤ) < (j.val : ℤ) - i.val := by have : i.val < j.val := hneg.1; omega
  have h2 : (0 : ℤ) < (l.val : ℤ) - k.val := by have : k.val < l.val := hneg.2.1; omega
  have hpos : (0 : ℤ) < ((j.val : ℤ) - i.val) * ((l.val : ℤ) - k.val) := mul_pos h1 h2
  linarith [hdot, hcast]

/-- The oriented positive-switch relation `PosSwitchStep` has no directed cycles. -/
theorem PosSwitchStep.irrefl_transGen (A : Matrix (Fin p) (Fin q) ℕ) :
    ¬Relation.TransGen (PosSwitchStep (p := p) (q := q)) A A := by
  intro h
  have hlt : ∀ {X Y : Matrix (Fin p) (Fin q) ℕ},
      Relation.TransGen PosSwitchStep X Y →
        (∑ i : Fin p, ∑ j : Fin q, i.val * j.val * X i j) <
          ∑ i : Fin p, ∑ j : Fin q, i.val * j.val * Y i j := by
    intro X Y hxy
    induction hxy with
    | single hstep => exact hstep.indexSum_lt
    | tail _ hstep ih => exact ih.trans hstep.indexSum_lt
  exact lt_irrefl _ (hlt h)

end SwitchSteps

section RyserSwitchingTheorem

private def hammingDist {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℕ) : ℕ :=
  ∑ i : Fin p, ∑ j : Fin q, if A i j = B i j then 0 else 1

private lemma hammingDist_comm {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℕ) :
    hammingDist A B = hammingDist B A := by simp only [hammingDist, eq_comm]

private lemma hammingDist_eq_zero_iff {p q : ℕ} {A B : Matrix (Fin p) (Fin q) ℕ} :
    hammingDist A B = 0 ↔ A = B := by
  simp only [hammingDist, sum_eq_zero_iff, mem_univ, forall_true_left]
  exact ⟨fun h ↦ by ext i j; by_contra hne; have := h i j; simp [hne] at this,
    fun h i j ↦ by simp [h]⟩

private lemma hammingDist_lt_of_match_three {p q : ℕ} {A A' B : Matrix (Fin p) (Fin q) ℕ}
    {r₀ r₁ : Fin p} {c₀ c₁ : Fin q} (hr : r₀ ≠ r₁) (hc : c₀ ≠ c₁)
    (h00 : A r₀ c₀ ≠ B r₀ c₀ ∧ A' r₀ c₀ = B r₀ c₀)
    (h11 : A r₁ c₁ ≠ B r₁ c₁ ∧ A' r₁ c₁ = B r₁ c₁)
    (h10 : A r₁ c₀ ≠ B r₁ c₀ ∧ A' r₁ c₀ = B r₁ c₀)
    (hout : ∀ r c, ¬((r = r₀ ∨ r = r₁) ∧ (c = c₀ ∨ c = c₁)) → A' r c = A r c) :
    hammingDist A' B < hammingDist A B := by
  let S : Finset (Fin p × Fin q) := {(r₀, c₀), (r₁, c₁), (r₁, c₀), (r₀, c₁)}
  have hd_eq (X : Matrix (Fin p) (Fin q) ℕ) :
      hammingDist X B = (∑ x ∈ S, if X x.1 x.2 = B x.1 x.2 then 0 else 1) +
        ∑ x ∈ univ \ S, if X x.1 x.2 = B x.1 x.2 then 0 else 1 := by
    rw [hammingDist, ← Fintype.sum_prod_type', ← sum_sdiff (subset_univ S), add_comm]
  have hrest :
      (∑ x ∈ univ \ S, if A' x.1 x.2 = B x.1 x.2 then 0 else 1) =
        ∑ x ∈ univ \ S, if A x.1 x.2 = B x.1 x.2 then 0 else 1 :=
    sum_congr rfl fun x hx ↦ by
      simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, S, Prod.ext_iff] at hx
      rw [hout x.1 x.2 fun ⟨hrow, hcol⟩ ↦ by
        rcases hrow with rfl | rfl <;> rcases hcol with rfl | rfl <;> simp at hx]
  have hsumS (X : Matrix (Fin p) (Fin q) ℕ) :
      (∑ x ∈ S, if X x.1 x.2 = B x.1 x.2 then 0 else 1) =
        (if X r₀ c₀ = B r₀ c₀ then 0 else 1) + (if X r₁ c₁ = B r₁ c₁ then 0 else 1) +
          (if X r₁ c₀ = B r₁ c₀ then 0 else 1) + (if X r₀ c₁ = B r₀ c₁ then 0 else 1) := by
    simp only [S]
    rw [sum_insert (by simp [hr, hc]), sum_insert (by simp [hr.symm, hc.symm]),
      sum_insert (by simp [hr.symm]), sum_singleton]
    dsimp only; ring
  rw [hd_eq A', hd_eq A, hrest, hsumS A', hsumS A]
  simp only [h00.1, h00.2, h11.1, h11.2, h10.1, h10.2, ↓reduceIte]
  split_ifs <;> omega

private lemma exists_adjCheckerboardSwitch_of_unordered {p q : ℕ}
    {A : Matrix (Fin p) (Fin q) ℕ} {r₀ r₁ : Fin p} {c₀ c₁ : Fin q}
    (hr : r₀ ≠ r₁) (hc : c₀ ≠ c₁)
    (hpat : (A r₀ c₀ = 0 ∧ A r₁ c₁ = 0 ∧ A r₀ c₁ = 1 ∧ A r₁ c₀ = 1) ∨
      (A r₀ c₀ = 1 ∧ A r₁ c₁ = 1 ∧ A r₀ c₁ = 0 ∧ A r₁ c₀ = 0)) :
    ∃ A' : Matrix (Fin p) (Fin q) ℕ,
      AdjCheckerboardSwitch A A' ∧
      A' r₀ c₀ = 1 - A r₀ c₀ ∧ A' r₁ c₁ = 1 - A r₁ c₁ ∧
      A' r₀ c₁ = 1 - A r₀ c₁ ∧ A' r₁ c₀ = 1 - A r₁ c₀ ∧
      (∀ r c, ¬((r = r₀ ∨ r = r₁) ∧ (c = c₀ ∨ c = c₁)) → A' r c = A r c) := by
  have hlt_row {a b : Fin p} {u v : Fin q} (hab : a < b) (huv : u ≠ v)
      (hp : (A a u = 0 ∧ A b v = 0 ∧ A a v = 1 ∧ A b u = 1) ∨
        (A a u = 1 ∧ A b v = 1 ∧ A a v = 0 ∧ A b u = 0)) :
      ∃ A' : Matrix (Fin p) (Fin q) ℕ, AdjCheckerboardSwitch A A' ∧
        A' a u = 1 - A a u ∧ A' b v = 1 - A b v ∧
        A' a v = 1 - A a v ∧ A' b u = 1 - A b u ∧
        (∀ r c, ¬((r = a ∨ r = b) ∧ (c = u ∨ c = v)) → A' r c = A r c) := by
    have hord {k l : Fin q} (hkl : k < l)
        (hq : (A a k = 0 ∧ A b l = 0 ∧ A a l = 1 ∧ A b k = 1) ∨
          (A a k = 1 ∧ A b l = 1 ∧ A a l = 0 ∧ A b k = 0)) :
        ∃ A' : Matrix (Fin p) (Fin q) ℕ, AdjCheckerboardSwitch A A' ∧
          A' a k = 1 - A a k ∧ A' b l = 1 - A b l ∧
          A' a l = 1 - A a l ∧ A' b k = 1 - A b k ∧
          (∀ r c, ¬((r = a ∨ r = b) ∧ (c = k ∨ c = l)) → A' r c = A r c) := by
      have hab' := ne_of_lt hab; have hkl' := ne_of_lt hkl
      rcases hq with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
      · exact ⟨posSwitch A a b k l, Or.inl ⟨a, b, k, l, ⟨hab, hkl, h0, h1, h2, h3⟩, rfl⟩,
          by rw [posSwitch_apply_ik, h0], by rw [posSwitch_apply_jl, h1],
          by rw [posSwitch_apply_il A hab' hkl', h2], by rw [posSwitch_apply_jk A hab' hkl', h3],
          fun r c h ↦ posSwitch_apply_of_ne A h⟩
      · exact ⟨negSwitch A a b k l, Or.inr ⟨a, b, k, l, ⟨hab, hkl, h0, h1, h2, h3⟩, rfl⟩,
          by rw [negSwitch_apply_ik, h0], by rw [negSwitch_apply_jl, h1],
          by rw [negSwitch_apply_il A hab' hkl', h2], by rw [negSwitch_apply_jk A hab' hkl', h3],
          fun r c h ↦ negSwitch_apply_of_ne A h⟩
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · exact hord hlt hp
    · obtain ⟨A', hadj, h1, h2, h3, h4, hout⟩ := hord hgt (by tauto)
      exact ⟨A', hadj, h3, h4, h1, h2, fun r c h ↦ hout r c (by tauto)⟩
  rcases lt_or_gt_of_ne hr with hr_lt | hr_gt
  · exact hlt_row hr_lt hc hpat
  · obtain ⟨A', hadj, h1, h2, h3, h4, hout⟩ := hlt_row hr_gt hc (by tauto)
    exact ⟨A', hadj, h4, h3, h2, h1, fun r c h ↦ hout r c (by tauto)⟩

private lemma exists_pos_of_sum_eq_zero_of_exists_neg {ι : Type*} [Fintype ι] {f : ι → ℤ}
    (hsum : ∑ i, f i = 0) {i₀ : ι} (hi₀ : f i₀ < 0) : ∃ i₁, 0 < f i₁ := by
  by_contra h; push Not at h
  have hneg : 0 < ∑ i, (-f i) :=
    lt_of_lt_of_le (by omega)
      (Finset.single_le_sum (fun i _ ↦ by have := h i; omega) (Finset.mem_univ i₀))
  simp only [Finset.sum_neg_distrib, hsum, neg_zero, lt_self_iff_false] at hneg

private lemma exists_neg_of_sum_eq_zero_of_exists_pos {ι : Type*} [Fintype ι] {f : ι → ℤ}
    (hsum : ∑ i, f i = 0) {i₀ : ι} (hi₀ : 0 < f i₀) : ∃ i₁, f i₁ < 0 := by
  obtain ⟨i₁, hi₁⟩ := exists_pos_of_sum_eq_zero_of_exists_neg (f := -f) (by simp [hsum]) (by simpa)
  exact ⟨i₁, by simpa using hi₁⟩

private lemma exists_min_alternating_cycle {p q : ℕ} {M : Matrix (Fin p) (Fin q) ℤ}
    (hvals : ∀ r c, M r c = -1 ∨ M r c = 0 ∨ M r c = 1)
    (hrow : M.rowSum = 0) (hcol : M.colSum = 0)
    {r₀ : Fin p} {c₀ : Fin q} (hstart : M r₀ c₀ = -1) :
    ∃ (k : ℕ), 2 ≤ k ∧ ∃ (rows : Fin k → Fin p) (cols : Fin k → Fin q),
      (∀ t : Fin k, M (rows t) (cols t) = 1) ∧
      (∀ t : Fin k, M (rows ⟨(t.val + 1) % k, Nat.mod_lt _ (Fin.pos t)⟩) (cols t) = -1) ∧
      (∀ hk : 2 ≤ k, M (rows ⟨0, by omega⟩) (cols ⟨1, by omega⟩) ≠ 1) := by
  classical
  let State := {rc : Fin p × Fin q // M rc.1 rc.2 = -1}
  have hnext_col (x : State) : ∃ c : Fin q, M x.val.1 c = 1 := by
    have hrsum : ∑ c : Fin q, M x.val.1 c = 0 := by
      simpa only [rowSum_apply, Pi.zero_apply] using congr_fun hrow x.val.1
    obtain ⟨c, hc⟩ := exists_pos_of_sum_eq_zero_of_exists_neg hrsum (by rw [x.property]; omega)
    rcases hvals x.val.1 c with h | h | h <;> [omega; omega; exact ⟨c, h⟩]
  let midColOf (x : State) : Fin q := Classical.choose (hnext_col x)
  have hmidColOf (x : State) : M x.val.1 (midColOf x) = 1 := Classical.choose_spec (hnext_col x)
  have hnext_row (x : State) : ∃ r : Fin p, M r (midColOf x) = -1 := by
    have hcsum : ∑ r : Fin p, M r (midColOf x) = 0 := by
      simpa only [colSum_apply, Pi.zero_apply] using congr_fun hcol (midColOf x)
    obtain ⟨r, hr⟩ := exists_neg_of_sum_eq_zero_of_exists_pos hcsum (by rw [hmidColOf x]; omega)
    rcases hvals r (midColOf x) with h | h | h <;> [exact ⟨r, h⟩; omega; omega]
  let step (x : State) : State :=
    ⟨(Classical.choose (hnext_row x), midColOf x), Classical.choose_spec (hnext_row x)⟩
  let seq (n : ℕ) : State := step^[n] ⟨(r₀, c₀), hstart⟩
  have hseq_neg (n : ℕ) : M (seq (n + 1)).val.1 (midColOf (seq n)) = -1 := by
    rw [show seq (n + 1) = step (seq n) from Function.iterate_succ_apply' step n _]
    exact (step (seq n)).property
  let P (k : ℕ) : Prop :=
    2 ≤ k ∧ ∃ (rows : Fin k → Fin p) (cols : Fin k → Fin q),
      (∀ t : Fin k, M (rows t) (cols t) = 1) ∧
      (∀ t : Fin k, M (rows ⟨(t.val + 1) % k, Nat.mod_lt _ (Fin.pos t)⟩) (cols t) = -1)
  have hex : ∃ k, P k := by
    obtain ⟨u, v, huv, hrow_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (p + 1) ↦ (seq i.val).val.1) (by simp)
    have hpair : ∀ a b : ℕ, a < b → (seq a).val.1 = (seq b).val.1 → ∃ k, P k := by
      intro a b hab hfab; set k := b - a; have hk_pos : 0 < k := by omega
      let rows : Fin k → Fin p := fun t ↦ (seq (a + t.val)).val.1
      let cols : Fin k → Fin q := fun t ↦ midColOf (seq (a + t.val))
      have hpos : ∀ t : Fin k, M (rows t) (cols t) = 1 := fun t ↦ hmidColOf (seq (a + t.val))
      have hneg : ∀ t : Fin k,
          M (rows ⟨(t.val + 1) % k, Nat.mod_lt _ (Fin.pos t)⟩) (cols t) = -1 := by
        intro t; by_cases hlast : t.val + 1 < k
        · simpa only [rows, cols, Nat.mod_eq_of_lt hlast, Nat.add_assoc] using hseq_neg (a + t.val)
        · have hmod : (t.val + 1) % k = 0 := by rw [show t.val + 1 = k by omega, Nat.mod_self]
          have hwrap : (seq (a + 0)).val.1 = (seq (a + t.val + 1)).val.1 := by
            rw [add_zero, show a + t.val + 1 = b by omega, hfab]
          simpa only [rows, cols, hmod, hwrap] using hseq_neg (a + t.val)
      have hk2 : 2 ≤ k := by
        by_contra hk1; have hkeq : k = 1 := by omega
        have h1 := hpos ⟨0, hk_pos⟩; have h2 := hneg ⟨0, hk_pos⟩
        simp only [show (0 + 1) % k = 0 by rw [hkeq]] at h2; omega
      exact ⟨k, hk2, rows, cols, hpos, hneg⟩
    rcases lt_or_gt_of_ne (fun h ↦ huv (Fin.ext h)) with hlt | hgt
    · exact hpair u.val v.val hlt hrow_eq
    · exact hpair v.val u.val hgt hrow_eq.symm
  set k := Nat.find hex
  obtain ⟨hk2, rows, cols, hpos, hneg⟩ := Nat.find_spec hex
  refine ⟨k, hk2, rows, cols, hpos, hneg, fun _ hshortcut ↦ ?_⟩
  have hk3 : 3 ≤ k := by
    by_contra hk_le2; have hkeq : k = 2 := by omega
    have hneg1 := hneg ⟨1, by omega⟩
    have hidx : (⟨((⟨1, by omega⟩ : Fin k).val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
        ⟨0, by omega⟩ := Fin.ext (by dsimp; rw [hkeq])
    rw [hidx] at hneg1; omega
  have hP_prev : P (k - 1) := by
    refine ⟨by omega,
      fun t ↦ if t.val = 0 then rows ⟨0, by omega⟩ else rows ⟨t.val + 1, by omega⟩,
      fun t ↦ cols ⟨t.val + 1, by omega⟩,
      fun t ↦ by by_cases ht0 : t.val = 0 <;> simp [ht0, hshortcut, hpos],
      fun t ↦ ?_⟩
    dsimp only
    split_ifs with h0
    · have hge : k - 1 ≤ t.val + 1 := by
        by_contra hlt
        rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
      have hlast : t.val + 1 = k - 1 := by omega
      have horig := hneg ⟨t.val + 1, by omega⟩
      have hidx : (⟨((⟨t.val + 1, by omega⟩ : Fin k).val + 1) % k,
          Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; rw [show t.val + 1 + 1 = k by omega, Nat.mod_self])
      rwa [hidx] at horig
    · have hlt : t.val + 1 < k - 1 := by
        by_contra hge
        have hlast : t.val + 1 = k - 1 := by omega
        rw [hlast, Nat.mod_self] at h0; exact h0 rfl
      have horig := hneg ⟨t.val + 1, by omega⟩
      have hidx1 : (⟨((⟨t.val + 1, by omega⟩ : Fin k).val + 1) % k,
          Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨t.val + 1 + 1, by omega⟩ :=
        Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by omega))
      have hidx2 : (⟨(t.val + 1) % (k - 1) + 1,
          by have := Nat.mod_lt (t.val + 1) (show 0 < k - 1 by omega); omega⟩ : Fin k) =
          ⟨t.val + 1 + 1, by omega⟩ :=
        Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt hlt])
      rw [hidx1] at horig; rwa [hidx2]
  exact Nat.find_min hex (by omega : k - 1 < k) hP_prev

private lemma ryser_switching_aux :
    ∀ (d : ℕ) {p q : ℕ} {A B : Matrix (Fin p) (Fin q) ℕ},
      hammingDist A B ≤ d → A.IsZeroOneValued → B.IsZeroOneValued →
      A.rowSum = B.rowSum → A.colSum = B.colSum →
      Relation.ReflTransGen AdjCheckerboardSwitch A B := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro p q A B hdist hA hB hrow hcol
    by_cases heq : A = B
    · rw [heq]
    · have hdist_pos : 0 < hammingDist A B := by
        by_contra hd0; exact heq (hammingDist_eq_zero_iff.mp (by omega))
      let M : Matrix (Fin p) (Fin q) ℤ := B.map Int.ofNat - A.map Int.ofNat
      have hM_def (r : Fin p) (c : Fin q) : M r c = (B r c : ℤ) - (A r c : ℤ) := rfl
      have hM_vals (r : Fin p) (c : Fin q) : M r c = -1 ∨ M r c = 0 ∨ M r c = 1 := by
        rcases hA r c with ha | ha <;> rcases hB r c with hb | hb <;> simp [hM_def, ha, hb]
      have hM_row : M.rowSum = 0 := by
        ext r; rw [rowSum_apply, Pi.zero_apply]; simp_rw [hM_def, sum_sub_distrib]
        have hr : (∑ c, (B r c : ℤ)) = ∑ c, (A r c : ℤ) := by
          exact_mod_cast (by simpa only [rowSum_apply] using (congr_fun hrow r).symm)
        omega
      have hM_col : M.colSum = 0 := by
        ext c; rw [colSum_apply, Pi.zero_apply]; simp_rw [hM_def, sum_sub_distrib]
        have hc : (∑ r, (B r c : ℤ)) = ∑ r, (A r c : ℤ) := by
          exact_mod_cast (by simpa only [colSum_apply] using (congr_fun hcol c).symm)
        omega
      have hex_neg : ∃ r₀ c₀, M r₀ c₀ = -1 := by
        have hex_ne : ∃ r c, M r c ≠ 0 := by
          by_contra hz; push Not at hz; apply heq; ext r c
          have hrc := hz r c; rw [hM_def] at hrc; omega
        obtain ⟨r, c, hrc⟩ := hex_ne
        rcases hM_vals r c with h | h | h
        · exact ⟨r, c, h⟩
        · exact (hrc h).elim
        · have hcsum : ∑ r', M r' c = 0 := by
            simpa only [colSum_apply, Pi.zero_apply] using congr_fun hM_col c
          obtain ⟨r', hr'⟩ := exists_neg_of_sum_eq_zero_of_exists_pos hcsum (i₀ := r) (by omega)
          rcases hM_vals r' c with h' | h' | h' <;> [exact ⟨r', c, h'⟩; omega; omega]
      obtain ⟨r_s, c_s, hstart⟩ := hex_neg
      obtain ⟨k, hk2, rows, cols, hpos, hneg, hnot1⟩ :=
        exists_min_alternating_cycle hM_vals hM_row hM_col hstart
      let r₀ := rows ⟨0, by omega⟩; let r₁ := rows ⟨1, by omega⟩
      let c₀ := cols ⟨0, by omega⟩; let c₁ := cols ⟨1, by omega⟩
      have hM00 : M r₀ c₀ = 1 := hpos ⟨0, by omega⟩
      have hM11 : M r₁ c₁ = 1 := hpos ⟨1, by omega⟩
      have hM10 : M r₁ c₀ = -1 := by
        simpa only [show (0 + 1) % k = 1 from Nat.mod_eq_of_lt (by omega)] using hneg ⟨0, by omega⟩
      have hr_ne : r₀ ≠ r₁ := fun h ↦ by have h1 := hM00; rw [h, hM10] at h1; omega
      have hc_ne : c₀ ≠ c₁ := fun h ↦ by have h1 := hM11; rw [← h, hM10] at h1; omega
      have hA_of_1 {r c} (hm : M r c = 1) : A r c = 0 ∧ B r c = 1 := by
        have := hA r c; have := hB r c; rw [hM_def] at hm; omega
      have hA_of_neg1 {r c} (hm : M r c = -1) : A r c = 1 ∧ B r c = 0 := by
        have := hA r c; have := hB r c; rw [hM_def] at hm; omega
      obtain ⟨hA00, hB00⟩ := hA_of_1 hM00
      obtain ⟨hA11, hB11⟩ := hA_of_1 hM11
      obtain ⟨hA10, hB10⟩ := hA_of_neg1 hM10
      have hstepA (hA01 : A r₀ c₁ = 1) : Relation.ReflTransGen AdjCheckerboardSwitch A B := by
        obtain ⟨A', hadj, _, _, _, _, hout⟩ :=
          exists_adjCheckerboardSwitch_of_unordered hr_ne hc_ne (Or.inl ⟨hA00, hA11, hA01, hA10⟩)
        have hlt : hammingDist A' B < hammingDist A B :=
          hammingDist_lt_of_match_three hr_ne hc_ne
            ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hout
        exact Relation.ReflTransGen.head hadj (ih (hammingDist A' B) (by omega) le_rfl
          (hadj.isZeroOneValued hA) hB (hadj.rowSum_eq.trans hrow) (hadj.colSum_eq.trans hcol))
      rcases hM_vals r₀ c₁ with hM01 | hM01 | hM01
      · exact hstepA (hA_of_neg1 hM01).1
      · rcases hA r₀ c₁ with hA01 | hA01
        · have hB01 : B r₀ c₁ = 0 := by rw [hM_def] at hM01; omega
          obtain ⟨B', hadj, _, _, _, _, hout⟩ :=
            exists_adjCheckerboardSwitch_of_unordered hr_ne hc_ne (Or.inr ⟨hB00, hB11, hB01, hB10⟩)
          have hlt : hammingDist B' A < hammingDist B A :=
            hammingDist_lt_of_match_three hr_ne hc_ne
              ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hout
          rw [hammingDist_comm B' A, hammingDist_comm B A] at hlt
          exact Relation.ReflTransGen.tail (ih (hammingDist A B') (by omega) le_rfl hA
            (hadj.isZeroOneValued hB) (hrow.trans hadj.rowSum_eq.symm)
            (hcol.trans hadj.colSum_eq.symm)) (adjCheckerboardSwitch_symm hadj)
        · exact hstepA hA01
      · exact (hnot1 hk2 hM01).elim

/-- **Ryser's Switching Theorem (1957)**: any two `{0, 1}`-valued `p × q` matrices with equal row
sums and equal column sums are connected by a finite sequence of checkerboard switches. -/
theorem reflTransGen_adjCheckerboardSwitch_of_rowSum_eq_colSum_eq {p q : ℕ}
    {A B : Matrix (Fin p) (Fin q) ℕ} (hA : A.IsZeroOneValued) (hB : B.IsZeroOneValued)
    (hrow : A.rowSum = B.rowSum) (hcol : A.colSum = B.colSum) :
    Relation.ReflTransGen AdjCheckerboardSwitch A B :=
  ryser_switching_aux (hammingDist A B) le_rfl hA hB hrow hcol

/-- Biconditional form of Ryser's Switching Theorem: two `{0, 1}`-valued `p × q` matrices are
connected by checkerboard switches if and only if they have the same row sums and column sums. -/
theorem reflTransGen_adjCheckerboardSwitch_iff_rowSum_eq_colSum_eq {p q : ℕ}
    {A B : Matrix (Fin p) (Fin q) ℕ} (hA : A.IsZeroOneValued) (hB : B.IsZeroOneValued) :
    Relation.ReflTransGen AdjCheckerboardSwitch A B ↔ A.rowSum = B.rowSum ∧ A.colSum = B.colSum :=
  ⟨fun h ↦ ⟨reflTransGen_adjCheckerboardSwitch_rowSum_eq h,
      reflTransGen_adjCheckerboardSwitch_colSum_eq h⟩,
    fun ⟨hrow, hcol⟩ ↦ reflTransGen_adjCheckerboardSwitch_of_rowSum_eq_colSum_eq hA hB hrow hcol⟩

end RyserSwitchingTheorem

end CheckerboardsAndRyser

/-! ### 4. Concrete `[Nontrivial]` and sharpness witnesses -/

section Witnesses

/-- Concrete `Fin 2 × Fin 2` witness: switching the anti-diagonal permutation matrix `swap I₂`
positively produces the identity matrix `I₂`, which is a sink (`¬ IsNegCheckerboardAt`). -/
theorem exists_posSwitchStep_fin2 :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℕ,
      A.IsZeroOneValued ∧ B.IsZeroOneValued ∧ A ≠ B ∧
        PosSwitchStep A B ∧ Relation.ReflTransGen AdjCheckerboardSwitch B A ∧
        (∀ i j k l, ¬ IsNegCheckerboardAt B i j k l) := by
  let A : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of fun i j ↦ if i = j then 1 else 0
  have hA : A.IsZeroOneValued := fun i j ↦ by simp only [A, of_apply]; split_ifs <;> simp
  have hB : B.IsZeroOneValued := fun i j ↦ by simp only [B, of_apply]; split_ifs <;> simp
  have hstep : PosSwitchStep A B := by
    refine ⟨0, 1, 0, 1, ⟨by decide, by decide, by simp [A], by simp [A],
      by simp [A], by simp [A]⟩, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, posSwitch_apply]
  refine ⟨A, B, hA, hB, fun h ↦ by have h00 := congr_fun (congr_fun h 0) 0; simp [A, B] at h00,
    hstep, Relation.ReflTransGen.single (adjCheckerboardSwitch_symm hstep.adjCheckerboardSwitch),
    fun i j k l ⟨hij, hkl, _, _, hil, hjk⟩ ↦ ?_⟩
  have hil' : i = l := by by_contra h; simp [B, h] at hil
  have hjk' : j = k := by by_contra h; simp [B, h] at hjk
  subst hil'; subst hjk'
  exact lt_irrefl i (lt_trans hij hkl)

/-- Concrete `Fin 3 × Fin 3` witness: the 3-cycle permutation matrix reaches the identity matrix
in two positive switches (`PosSwitchStep`), yet is not reachable in one switch
(`¬ AdjCheckerboardSwitch`). -/
theorem exists_twoStep_posSwitch_not_adj_fin3 :
    ∃ P M I : Matrix (Fin 3) (Fin 3) ℕ,
      P.IsZeroOneValued ∧ I.IsZeroOneValued ∧
        PosSwitchStep P M ∧ PosSwitchStep M I ∧
        Relation.ReflTransGen AdjCheckerboardSwitch P I ∧ ¬ AdjCheckerboardSwitch P I := by
  let P : Matrix (Fin 3) (Fin 3) ℕ := Matrix.of fun i j ↦ if (i.val + 1) % 3 = j.val then 1 else 0
  let I : Matrix (Fin 3) (Fin 3) ℕ := Matrix.of fun i j ↦ if i = j then 1 else 0
  let M : Matrix (Fin 3) (Fin 3) ℕ := posSwitch P 0 2 0 1
  have hP : P.IsZeroOneValued := fun i j ↦ by simp only [P, of_apply]; split_ifs <;> simp
  have hI : I.IsZeroOneValued := fun i j ↦ by simp only [I, of_apply]; split_ifs <;> simp
  have hPM : PosSwitchStep P M :=
    ⟨0, 2, 0, 1, ⟨by decide, by decide, by simp [P], by simp [P], by simp [P], by simp [P]⟩, rfl⟩
  have hMI : PosSwitchStep M I := by
    refine ⟨1, 2, 1, 2, ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
      try (simp [M, P, posSwitch_apply]; done)
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, P, I, posSwitch_apply]
  refine ⟨P, M, I, hP, hI, hPM, hMI, Relation.ReflTransGen.head hPM.adjCheckerboardSwitch
    (Relation.ReflTransGen.single hMI.adjCheckerboardSwitch), fun hadj ↦ ?_⟩
  rcases hadj with ⟨i, j, k, l, _, hPI⟩ | ⟨i, j, k, l, _, hPI⟩
  · have hm (r : Fin 3) : (r = i ∧ r = k) ∨ (r = j ∧ r = l) := by
      have hr := congr_fun (congr_fun hPI r) r
      have hIr : I r r = 1 := by simp [I]
      have hPr : P r r = 0 := by fin_cases r <;> simp [P]
      rw [hIr, posSwitch_apply] at hr; rw [hPr] at hr; split_ifs at hr with h1 h2; simp_all
    rcases hm 0 with ⟨h0i, _⟩ | ⟨h0j, _⟩ <;> rcases hm 1 with ⟨h1i, _⟩ | ⟨h1j, _⟩ <;>
      rcases hm 2 with ⟨h2i, _⟩ | ⟨h2j, _⟩ <;> simp only [Fin.ext_iff] at * <;> omega
  · have hm (r : Fin 3) : (r = i ∧ r = l) ∨ (r = j ∧ r = k) := by
      have hr := congr_fun (congr_fun hPI r) r
      have hIr : I r r = 1 := by simp [I]
      have hPr : P r r = 0 := by fin_cases r <;> simp [P]
      rw [hIr, negSwitch_apply] at hr; rw [hPr] at hr; split_ifs at hr with h1 h2; simp_all
    rcases hm 0 with ⟨h0i, _⟩ | ⟨h0j, _⟩ <;> rcases hm 1 with ⟨h1i, _⟩ | ⟨h1j, _⟩ <;>
      rcases hm 2 with ⟨h2i, _⟩ | ⟨h2j, _⟩ <;> simp only [Fin.ext_iff] at * <;> omega

/-- Sharpness witness on `Fin 2 × Fin 2`: two `{0, 1}`-valued matrices with identical row sums
`![1, 1]` but distinct column sums (`![1, 1]` vs `![2, 0]`) cannot be connected by checkerboard
switches. -/
theorem exists_not_reflTransGen_adjCheckerboardSwitch_fin2 :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℕ,
      A.IsZeroOneValued ∧ B.IsZeroOneValued ∧ A.rowSum = B.rowSum ∧ A.colSum ≠ B.colSum ∧
        ¬ Relation.ReflTransGen AdjCheckerboardSwitch A B := by
  let A : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of fun i j ↦ if i = j then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of fun _ j ↦ if j.val = 0 then 1 else 0
  have hA : A.IsZeroOneValued := fun i j ↦ by simp only [A, of_apply]; split_ifs <;> simp
  have hB : B.IsZeroOneValued := fun i j ↦ by simp only [B, of_apply]; split_ifs <;> simp
  have hrow : A.rowSum = B.rowSum := by ext i; fin_cases i <;> simp [A, B, rowSum_apply]
  have hcol : A.colSum ≠ B.colSum := fun h ↦ by
    have h0 := congr_fun h 0; simp [A, B, colSum_apply] at h0
  exact ⟨A, B, hA, hB, hrow, hcol,
    fun hreach ↦ hcol (reflTransGen_adjCheckerboardSwitch_colSum_eq hreach)⟩

/-- Concrete `Fin 3 × Fin 3` basis witness: the difference `I₃ - P₃` belongs to
`zeroRowColSumSubmodule 3 3 ℤ` and decomposes explicitly via `prefixSum2D` into unitary switching
matrices with coefficients `![![1, 0], ![1, 1]]`. -/
theorem exists_prefixSum2D_basis_witness_fin3 :
    ∃ (M : Matrix (Fin 3) (Fin 3) ℤ) (T : Fin 2 → Fin 2 → ℤ),
      M ∈ zeroRowColSumSubmodule 3 3 ℤ ∧
      (∀ a b, prefixSum2D M a b = T a b) ∧
      T 0 0 = 1 ∧ T 0 1 = 0 ∧ T 1 0 = 1 ∧ T 1 1 = 1 ∧
      M = ∑ a : Fin 2, ∑ b : Fin 2,
        T a b • (unitarySwitchingMatrix a b : Matrix (Fin 3) (Fin 3) ℤ) := by
  let P : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j ↦ if (i.val + 1) % 3 = j.val then 1 else 0
  let I : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j ↦ if i = j then 1 else 0
  let M : Matrix (Fin 3) (Fin 3) ℤ := I - P
  let T : Fin 2 → Fin 2 → ℤ := fun a b ↦ if a.val = 0 ∧ b.val = 1 then 0 else 1
  have hM : M ∈ zeroRowColSumSubmodule 3 3 ℤ := by
    rw [mem_zeroRowColSumSubmodule_iff]
    constructor
    · ext i; fin_cases i <;>
        (simp only [M, I, P, Matrix.sub_apply, Matrix.of_apply, rowSum_apply, Fin.sum_univ_three,
          Pi.zero_apply]; decide)
    · ext j; fin_cases j <;>
        (simp only [M, I, P, Matrix.sub_apply, Matrix.of_apply, colSum_apply, Fin.sum_univ_three,
          Pi.zero_apply]; decide)
  have hpref : ∀ a b : Fin 2, prefixSum2D M a b = T a b := fun a b ↦ by
    fin_cases a <;> fin_cases b <;>
      (simp only [prefixSum2D_def, M, I, P, T, Matrix.sub_apply, Matrix.of_apply]; decide)
  have hrecon := sum_prefixSum2D_smul_unitarySwitchingMatrix hM
  simp_rw [hpref] at hrecon
  exact ⟨M, T, hM, hpref, rfl, rfl, rfl, rfl, hrecon.symm⟩

end Witnesses

end Matrix

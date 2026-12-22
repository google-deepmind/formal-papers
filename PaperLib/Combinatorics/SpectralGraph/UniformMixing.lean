/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.QuantumStateTransfer
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Type-II Matrices, Cyclic Roots, and Uniform Mixing of Quantum Walks

This module develops the matrix-theoretic and spectral foundations of uniform mixing for
continuous-time quantum walks on finite simple graphs:

1. **Schur inverses, Nomura Type-II matrices, and complex Hadamard matrices** (`Matrix.schurInv`,
   `Matrix.IsTypeII`): entrywise matrix inversion, Hadamard-product cancellation with the all-ones
   matrix, scalar and reindexing closure, and the characterization of complex Hadamard matrices as
   Type-II matrices with unit-modulus entries (`Matrix.isHadamard_iff_isTypeII_and_norm_eq_one`).
2. **Row-circulant complements, Björck's cyclic `n`-roots, and Mullin's correspondence**
   (`Matrix.IsCyclicRoot`, `Matrix.cyclicRootFirstRow`, `Matrix.normalizedRow`,
   `Matrix.consecutiveRatio`): symmetry and multiplication laws for `Matrix.rowCirculant`, the
   prefix-product modular recurrence, and both directions of the equivalence between Type-II /
   complex Hadamard row-circulant matrices on `Fin (m + 1)` and (unimodular) cyclic `(m + 1)`-roots.
3. **Uniform mixing of continuous-time quantum walks** (`SimpleGraph.HasUniformMixingAt`,
   `SimpleGraph.HasUniformMixing`): time-reversal symmetry, isomorphism invariance, Mullin's scaling
   obstruction producing a complex Hadamard and Type-II matrix `√|V| • G.quantumWalk t`, non-mixing
   at `t = 0` for `|V| ≥ 2`, the complete-graph classification (`1 ≤ |V| ≤ 4`), and explicit
   positive witnesses on `K₂`, `C₃`, and `C₄`.

## Main declarations

- **Schur inverses & Type-II matrices**: `Matrix.schurInv`, `Matrix.schurInv_apply`,
  `Matrix.transpose_schurInv`, `Matrix.schurInv_schurInv`, `Matrix.hadamard_schurInv`,
  `Matrix.hadamard_schurInv_transpose_of_isSymm`, `Matrix.IsTypeII`, `Matrix.isTypeII_iff`,
  `Matrix.IsTypeII.apply_ne_zero`, `Matrix.IsTypeII.hadamard_schurInv`,
  `Matrix.IsTypeII.mul_schurInv_transpose`, `Matrix.IsTypeII.smul`, `Matrix.IsTypeII.reindex`,
  `Matrix.IsHadamard.isTypeII`, `Matrix.isHadamard_iff_isTypeII_and_norm_eq_one`,
  `Matrix.IsHadamard.smul_of_norm_eq_one`.
- **Row-circulants & Björck's cyclic roots**: `Matrix.rowCirculant_zero_left`,
  `Matrix.conjTranspose_rowCirculant`, `Matrix.rowCirculant_isSymm_iff`, `Matrix.rowCirculant_mul`,
  `Matrix.IsCyclicRoot`, `Matrix.isCyclicRoot_iff`, `Matrix.IsCyclicRoot.pos`,
  `Matrix.IsCyclicRoot.sum_prod_eq_zero`, `Matrix.IsCyclicRoot.prod_eq_one`,
  `Matrix.IsCyclicRoot.apply_ne_zero`, `Matrix.cyclicRootFirstRow`,
  `Matrix.cyclicRootFirstRow_apply`, `Matrix.cyclicRootFirstRow_zero`,
  `Matrix.cyclicRootFirstRow_succ`, `Matrix.cyclicRootFirstRow_add_one`, `Matrix.normalizedRow`,
  `Matrix.consecutiveRatio`, `Matrix.IsCyclicRoot.isTypeII_rowCirculant`,
  `Matrix.IsCyclicRoot.isHadamard_rowCirculant`, `Matrix.isCyclicRoot_of_isTypeII_rowCirculant`,
  `Matrix.isHadamard_rowCirculant_normalizedRow`, `Matrix.isCyclicRoot_of_isHadamard_rowCirculant`.
- **Uniform mixing on simple graphs**: `SimpleGraph.HasUniformMixingAt`,
  `SimpleGraph.hasUniformMixingAt_iff`, `SimpleGraph.hasUniformMixingAt_iff_of_nonempty`,
  `SimpleGraph.HasUniformMixingAt.norm_eq`, `SimpleGraph.HasUniformMixingAt.neg`,
  `SimpleGraph.Iso.hasUniformMixingAt_iff`, `SimpleGraph.HasUniformMixing`,
  `SimpleGraph.Iso.hasUniformMixing_iff`, `SimpleGraph.HasUniformMixingAt.isHadamard_sqrt_smul`,
  `SimpleGraph.HasUniformMixingAt.isTypeII_sqrt_smul`, `SimpleGraph.not_hasUniformMixingAt_zero`,
  `SimpleGraph.quantumWalk_top_apply`, `SimpleGraph.hasUniformMixingAt_top_iff`,
  `SimpleGraph.hasUniformMixing_top_iff`, `SimpleGraph.not_hasUniformMixing_top`,
  `SimpleGraph.hasUniformMixingAt_completeGraph_fin_two`,
  `SimpleGraph.hasUniformMixing_completeGraph_fin_two`,
  `SimpleGraph.hasUniformMixingAt_cycleGraph_three`,
  `SimpleGraph.hasUniformMixing_cycleGraph_three`, `SimpleGraph.quantumWalk_cycleGraph_four_apply`,
  `SimpleGraph.hasUniformMixingAt_cycleGraph_four`, `SimpleGraph.hasUniformMixing_cycleGraph_four`.

## References

* Alison Gray, Pransu Patel, Isaiah Young, *The cycle C9 does not admit uniform mixing*,
  arXiv:2607.28345 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix BigOperators

namespace Matrix

/-! ### 1. Schur Inverse, Type-II Matrices, and Complex Hadamard Matrices -/

section SchurInv

/-- The **Schur inverse** (entrywise inverse) of a matrix `W`, with `(i, j)`-entry `(W i j)⁻¹`. -/
def schurInv {m n α : Type*} [Inv α] (W : Matrix m n α) : Matrix m n α :=
  Matrix.of fun i j ↦ (W i j)⁻¹

/-- Definitional expansion of `Matrix.schurInv`. -/
theorem schurInv_def {m n α : Type*} [Inv α] (W : Matrix m n α) :
    W.schurInv = Matrix.of fun i j ↦ (W i j)⁻¹ := by rfl

@[simp, grind =]
theorem schurInv_apply {m n α : Type*} [Inv α] (W : Matrix m n α) (i : m) (j : n) :
    W.schurInv i j = (W i j)⁻¹ := by rfl

/-- Transposition commutes with entrywise Schur inversion. -/
@[simp, grind =]
theorem transpose_schurInv {m n α : Type*} [Inv α] (W : Matrix m n α) :
    W.schurInvᵀ = Wᵀ.schurInv := by ext i j; rfl

/-- Over an involutive inversion type, taking the Schur inverse twice recovers `W`. -/
@[simp, grind =]
theorem schurInv_schurInv {m n α : Type*} [InvolutiveInv α] (W : Matrix m n α) :
    W.schurInv.schurInv = W := by ext i j; simp

/-- If every entry of `W` over a division semiring is nonzero, `W ⊙ W.schurInv` is all-ones. -/
theorem hadamard_schurInv {m n R : Type*} [DivisionSemiring R] {W : Matrix m n R}
    (hW : ∀ i j, W i j ≠ 0) : W ⊙ W.schurInv = Matrix.of 1 := by
  ext i j; simp [mul_inv_cancel₀ (hW i j)]

/-- For a symmetric matrix `W` with nonzero entries over a division semiring,
`W ⊙ W.schurInvᵀ` is the all-ones matrix `Matrix.of 1`. -/
theorem hadamard_schurInv_transpose_of_isSymm {n R : Type*} [DivisionSemiring R]
    {W : Matrix n n R} (hsym : W.IsSymm) (hW : ∀ i j, W i j ≠ 0) :
    W ⊙ W.schurInvᵀ = Matrix.of 1 := by
  rw [transpose_schurInv, hsym.eq, hadamard_schurInv hW]

end SchurInv

section TypeII

/-- A square matrix `W` over a division semiring `R` is a **Type-II matrix** (or inverse orthogonal
matrix) if every entry is nonzero and `W * W.schurInvᵀ = (Fintype.card n : R) • 1`. -/
def IsTypeII {n R : Type*} [Fintype n] [DecidableEq n] [DivisionSemiring R]
    (W : Matrix n n R) : Prop :=
  (∀ i j : n, W i j ≠ 0) ∧ W * W.schurInvᵀ = (Fintype.card n : R) • (1 : Matrix n n R)

/-- Definitional expansion of `Matrix.IsTypeII`. -/
theorem isTypeII_def {n R : Type*} [Fintype n] [DecidableEq n] [DivisionSemiring R]
    (W : Matrix n n R) : W.IsTypeII =
      ((∀ i j : n, W i j ≠ 0) ∧ W * W.schurInvᵀ = (Fintype.card n : R) • (1 : Matrix n n R)) := by
  rfl

@[simp, grind =]
theorem isTypeII_iff {n R : Type*} [Fintype n] [DecidableEq n] [DivisionSemiring R]
    {W : Matrix n n R} : W.IsTypeII ↔
      (∀ i j : n, W i j ≠ 0) ∧ W * W.schurInvᵀ = (Fintype.card n : R) • (1 : Matrix n n R) := by
  rfl

/-- Every entry of a Type-II matrix is nonzero. -/
theorem IsTypeII.apply_ne_zero {n R : Type*} [Fintype n] [DecidableEq n] [DivisionSemiring R]
    {W : Matrix n n R} (hW : W.IsTypeII) (i j : n) : W i j ≠ 0 := hW.1 i j

/-- For any Type-II matrix `W`, `W ⊙ W.schurInv = Matrix.of 1`. -/
theorem IsTypeII.hadamard_schurInv {n R : Type*} [Fintype n] [DecidableEq n] [DivisionSemiring R]
    {W : Matrix n n R} (hW : W.IsTypeII) : W ⊙ W.schurInv = Matrix.of 1 :=
  Matrix.hadamard_schurInv hW.1

/-- Defining inverse-orthogonality equation `W * W.schurInvᵀ = card n • 1` for a Type-II matrix. -/
theorem IsTypeII.mul_schurInv_transpose {n R : Type*} [Fintype n] [DecidableEq n]
    [DivisionSemiring R] {W : Matrix n n R} (hW : W.IsTypeII) :
    W * W.schurInvᵀ = (Fintype.card n : R) • (1 : Matrix n n R) := hW.2

/-- Nonzero scalar multiples of a Type-II matrix over a field remain Type-II. -/
theorem IsTypeII.smul {n K : Type*} [Fintype n] [DecidableEq n] [Field K] {c : K} (hc : c ≠ 0)
    {W : Matrix n n K} (hW : W.IsTypeII) : (c • W).IsTypeII := by
  refine ⟨fun i j ↦ mul_ne_zero hc (hW.apply_ne_zero i j), ?_⟩
  have hinv : (c • W).schurInvᵀ = c⁻¹ • W.schurInvᵀ := by ext i j; simp [mul_comm]
  rw [hinv, smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, hW.mul_schurInv_transpose]

/-- Reindexing rows and columns independently along equivalences preserves `Matrix.IsTypeII`. -/
theorem IsTypeII.reindex {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [DivisionSemiring R] (e₁ e₂ : n ≃ m) {W : Matrix n n R} (hW : W.IsTypeII) :
    (Matrix.reindex e₁ e₂ W).IsTypeII := by
  refine ⟨fun i j ↦ hW.apply_ne_zero _ _, ?_⟩
  have hinv : (Matrix.reindex e₁ e₂ W).schurInvᵀ = Matrix.reindex e₂ e₁ W.schurInvᵀ := by
    ext i j; rfl
  rw [hinv, reindex_apply, reindex_apply, submatrix_mul_equiv, hW.mul_schurInv_transpose]
  simp [Fintype.card_congr e₁, submatrix_smul, Pi.smul_apply]

private lemma complex_mem_unitary_iff_norm_eq_one (z : ℂ) : z ∈ unitary ℂ ↔ ‖z‖ = 1 := by
  rw [Unitary.mem_iff, mul_comm (star z) z, and_self, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_eq_one, Complex.normSq_eq_norm_sq]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg z], fun h ↦ by rw [h, one_pow]⟩

private lemma complex_inv_eq_star_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z⁻¹ = star z :=
  inv_eq_of_mul_eq_one_right (by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_eq_one, Complex.normSq_eq_norm_sq, hz,
      one_pow])

private lemma schurInv_transpose_eq_conjTranspose {n : Type*} {H : Matrix n n ℂ}
    (hnorm : ∀ i j : n, ‖H i j‖ = 1) : H.schurInvᵀ = Hᴴ := by
  ext i j; simp [complex_inv_eq_star_of_norm_eq_one (hnorm j i)]

/-- Every complex Hadamard matrix is a Type-II matrix. -/
theorem IsHadamard.isTypeII {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
    (hH : H.IsHadamard) : H.IsTypeII := by
  have hnorm : ∀ i j : n, ‖H i j‖ = 1 := fun i j ↦
    (complex_mem_unitary_iff_norm_eq_one _).mp (hH.apply_mem i j)
  refine ⟨fun i j ↦ norm_ne_zero_iff.mp (by rw [hnorm i j]; exact one_ne_zero), ?_⟩
  rw [schurInv_transpose_eq_conjTranspose hnorm, hH.mul_conjTranspose]

/-- A complex square matrix is Hadamard if and only if it is Type-II and every entry has norm `1`.
-/
theorem isHadamard_iff_isTypeII_and_norm_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} :
    H.IsHadamard ↔ H.IsTypeII ∧ ∀ i j : n, ‖H i j‖ = 1 := by
  refine ⟨fun hH ↦ ⟨hH.isTypeII, fun i j ↦
    (complex_mem_unitary_iff_norm_eq_one _).mp (hH.apply_mem i j)⟩, ?_⟩
  rintro ⟨hT, hnorm⟩
  rcases isEmpty_or_nonempty n with hempty | hne
  · exact ⟨fun i ↦ isEmptyElim i, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · refine IsHadamard.of_mul_conjTranspose
      (fun i j ↦ (complex_mem_unitary_iff_norm_eq_one _).mpr (hnorm i j)) ?_
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).isRegular
    rw [← schurInv_transpose_eq_conjTranspose hnorm]; exact hT.mul_schurInv_transpose

/-- Scaling a complex Hadamard matrix by a complex scalar of unit modulus preserves `IsHadamard`. -/
theorem IsHadamard.smul_of_norm_eq_one {n : Type*} [Fintype n] [DecidableEq n] {c : ℂ}
    (hc : ‖c‖ = 1) {H : Matrix n n ℂ} (hH : H.IsHadamard) : (c • H).IsHadamard := by
  rw [isHadamard_iff_isTypeII_and_norm_eq_one] at hH ⊢
  refine ⟨hH.1.smul (norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)), fun i j ↦ ?_⟩
  simp [hc, hH.2 i j]

end TypeII

/-! ### 2. Row-Circulant Complements, Björck's Cyclic Roots, and Mullin's Correspondence -/

section RowCirculantComplements

/-- Evaluating row `0` of `Matrix.rowCirculant r` on `Fin (m + 1)` recovers `r`. -/
@[grind =]
theorem rowCirculant_zero_left {R : Type*} {m : ℕ} (r : Fin (m + 1) → R) (j : Fin (m + 1)) :
    rowCirculant r 0 j = r j := rowCirculant_row_zero r j

/-- The conjugate transpose of `Matrix.rowCirculant r` is the row-circulant of `i ↦ star (r (-i))`.
-/
theorem conjTranspose_rowCirculant {R : Type*} [Star R] {n : ℕ} (r : Fin n → R) :
    (rowCirculant r)ᴴ = rowCirculant (fun i ↦ star (r (-i))) := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ m => ext i j; simp [conjTranspose_apply, rowCirculant_apply, neg_sub]

/-- A row-circulant matrix `Matrix.rowCirculant r` is symmetric iff `r (-i) = r i` for all `i`. -/
theorem rowCirculant_isSymm_iff {R : Type*} {n : ℕ} {r : Fin n → R} :
    (rowCirculant r).IsSymm ↔ ∀ i : Fin n, r (-i) = r i := by
  rw [rowCirculant_def, isSymm_transpose_iff, Fin.circulant_isSymm_iff]

/-- The product of two row-circulant matrices `rowCirculant r` and `rowCirculant s` is the
row-circulant matrix generated by `r ᵥ* rowCirculant s`. -/
theorem rowCirculant_mul {R : Type*} [NonUnitalNonAssocSemiring R] {n : ℕ}
    (r s : Fin n → R) : rowCirculant r * rowCirculant s = rowCirculant (r ᵥ* rowCirculant s) := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ m =>
    ext i j
    simp only [Matrix.mul_apply, vecMul, dotProduct, rowCirculant_apply]
    refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun k ↦ ?_
    simp only [Equiv.subRight_apply]; congr 2; abel

end RowCirculantComplements

section CyclicRoots

/-- Björck's **cyclic `n`-roots** predicate on `z : Fin n → ℂ`: `0 < n`, all cyclic degree-`k`
polynomial sums vanish for `1 ≤ k < n`, and `∏ i, z i = 1`. -/
def IsCyclicRoot (n : ℕ) (z : Fin n → ℂ) : Prop :=
  0 < n ∧
    (∀ k : ℕ, 1 ≤ k → k < n →
      ∑ i : Fin n, ∏ r ∈ Finset.range k, z ⟨(i.val + r) % n, Nat.mod_lt _ (Fin.pos i)⟩ = 0) ∧
    ∏ i : Fin n, z i = 1

/-- Definitional expansion of `Matrix.IsCyclicRoot`. -/
theorem isCyclicRoot_def (n : ℕ) (z : Fin n → ℂ) : IsCyclicRoot n z =
    (0 < n ∧
      (∀ k : ℕ, 1 ≤ k → k < n →
        ∑ i : Fin n, ∏ r ∈ Finset.range k, z ⟨(i.val + r) % n, Nat.mod_lt _ (Fin.pos i)⟩ = 0) ∧
      ∏ i : Fin n, z i = 1) := by rfl

@[simp, grind =]
theorem isCyclicRoot_iff {n : ℕ} {z : Fin n → ℂ} : IsCyclicRoot n z ↔
    0 < n ∧
      (∀ k : ℕ, 1 ≤ k → k < n →
        ∑ i : Fin n, ∏ r ∈ Finset.range k, z ⟨(i.val + r) % n, Nat.mod_lt _ (Fin.pos i)⟩ = 0) ∧
      ∏ i : Fin n, z i = 1 := by rfl

/-- A cyclic `n`-root exists only in positive dimension `0 < n`. -/
theorem IsCyclicRoot.pos {n : ℕ} {z : Fin n → ℂ} (hz : IsCyclicRoot n z) : 0 < n := hz.1

/-- Vanishing of the `k`-th cyclic consecutive-product sum for `1 ≤ k < n`. -/
theorem IsCyclicRoot.sum_prod_eq_zero {n : ℕ} {z : Fin n → ℂ} (hz : IsCyclicRoot n z) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) :
    ∑ i : Fin n, ∏ r ∈ Finset.range k, z ⟨(i.val + r) % n, Nat.mod_lt _ (Fin.pos i)⟩ = 0 :=
  hz.2.1 k hk1 hkn

/-- Product-one equation `∏ i, z i = 1` of a cyclic `n`-root. -/
theorem IsCyclicRoot.prod_eq_one {n : ℕ} {z : Fin n → ℂ} (hz : IsCyclicRoot n z) :
    ∏ i : Fin n, z i = 1 := hz.2.2

/-- Every coordinate of a cyclic `n`-root is nonzero. -/
theorem IsCyclicRoot.apply_ne_zero {n : ℕ} {z : Fin n → ℂ} (hz : IsCyclicRoot n z) (i : Fin n) :
    z i ≠ 0 := by
  have hne : ∏ j : Fin n, z j ≠ 0 := by rw [hz.prod_eq_one]; exact one_ne_zero
  exact Finset.prod_ne_zero_iff.mp hne i (Finset.mem_univ i)

/-- The prefix-product first row `j ↦ ∏ i < j, z_i` associated to a tuple `z : Fin n → ℂ`. -/
noncomputable def cyclicRootFirstRow {n : ℕ} (z : Fin n → ℂ) (j : Fin n) : ℂ :=
  ∏ i : Fin j.val, z ⟨i.val, lt_trans i.isLt j.isLt⟩

/-- Definitional expansion of `Matrix.cyclicRootFirstRow`. -/
theorem cyclicRootFirstRow_def {n : ℕ} (z : Fin n → ℂ) :
    cyclicRootFirstRow z = fun j : Fin n ↦ ∏ i : Fin j.val, z ⟨i.val, lt_trans i.isLt j.isLt⟩ := by
  rfl

@[grind =]
theorem cyclicRootFirstRow_apply {n : ℕ} (z : Fin n → ℂ) (j : Fin n) :
    cyclicRootFirstRow z j = ∏ i : Fin j.val, z ⟨i.val, lt_trans i.isLt j.isLt⟩ := by rfl

/-- At `0 : Fin (m + 1)`, the prefix product `cyclicRootFirstRow z 0` equals `1`. -/
@[simp, grind =]
theorem cyclicRootFirstRow_zero {m : ℕ} (z : Fin (m + 1) → ℂ) :
    cyclicRootFirstRow z 0 = 1 := by
  rw [cyclicRootFirstRow_apply]
  exact Finset.prod_eq_one fun i _ ↦ absurd i.isLt (by simp)

/-- Step recurrence `cyclicRootFirstRow z ⟨j + 1, hj⟩ = cyclicRootFirstRow z ⟨j, _⟩ * z ⟨j, _⟩`. -/
theorem cyclicRootFirstRow_succ {n : ℕ} (z : Fin n → ℂ) {j : ℕ} (hj : j + 1 < n) :
    cyclicRootFirstRow z ⟨j + 1, hj⟩ =
      cyclicRootFirstRow z ⟨j, Nat.lt_of_succ_lt hj⟩ * z ⟨j, Nat.lt_of_succ_lt hj⟩ := by
  rw [cyclicRootFirstRow_apply, cyclicRootFirstRow_apply]
  exact Fin.prod_univ_castSucc fun i : Fin (j + 1) ↦ z ⟨i.val, lt_trans i.isLt hj⟩

/-- Modular step recurrence on `Fin (m + 1)`: when `∏ i, z i = 1`,
`cyclicRootFirstRow z (i + 1) = cyclicRootFirstRow z i * z i` for every `i : Fin (m + 1)`. -/
theorem cyclicRootFirstRow_add_one {m : ℕ} {z : Fin (m + 1) → ℂ}
    (hprod : ∏ i : Fin (m + 1), z i = 1) (i : Fin (m + 1)) :
    cyclicRootFirstRow z (i + 1) = cyclicRootFirstRow z i * z i := by
  by_cases hi : i.val + 1 < m + 1
  · have hm : 1 < m + 1 := lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le _)) hi
    have hi1 : i + 1 = ⟨i.val + 1, hi⟩ := by
      ext; rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hi]
    rw [hi1]; exact cyclicRootFirstRow_succ z hi
  · have him : i = Fin.last m := by
      ext; have hilt := i.isLt; simp only [Fin.val_last]; omega
    have hlast1 : Fin.last m + 1 = (0 : Fin (m + 1)) := by
      ext; cases m <;> simp [Fin.last, Fin.val_add]
    rw [him, hlast1, cyclicRootFirstRow_zero, cyclicRootFirstRow_apply]
    exact (((Fin.prod_univ_castSucc z).symm).trans hprod).symm

private lemma step_add_mod {m : ℕ} {a z : Fin (m + 1) → ℂ}
    (hstep : ∀ i : Fin (m + 1), a (i + 1) = a i * z i) (i : Fin (m + 1)) (k : ℕ) :
    a ⟨(i.val + k) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ =
      a i * ∏ r ∈ Finset.range k, z ⟨(i.val + r) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ := by
  induction k with
  | zero =>
    have hi : (⟨(i.val + 0) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) = i := by
      ext; simp [Nat.mod_eq_of_lt i.isLt]
    rw [hi]; simp
  | succ k ih =>
    let ik : Fin (m + 1) := ⟨(i.val + k) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
    have hik1 : (⟨(i.val + (k + 1)) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) =
        ik + 1 := by
      ext; cases m with
      | zero => simp [ik, Nat.mod_one]
      | succ m' => simp [ik, Fin.val_add, Nat.add_assoc]
    rw [hik1, hstep ik, ih, Finset.prod_range_succ, mul_assoc]

private lemma rowCirculant_mul_schurInv_transpose_apply {m : ℕ} {a z : Fin (m + 1) → ℂ}
    (ha : ∀ i : Fin (m + 1), a i ≠ 0) (hstep : ∀ i : Fin (m + 1), a (i + 1) = a i * z i)
    (u v : Fin (m + 1)) :
    (rowCirculant a * (rowCirculant a).schurInvᵀ) u v =
      ∑ i : Fin (m + 1), ∏ r ∈ Finset.range (v - u).val,
        z ⟨(i.val + r) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ := by
  rw [Matrix.mul_apply]
  simp only [transpose_apply, schurInv_apply, rowCirculant_apply]
  have hreindex : (∑ j : Fin (m + 1), a (j - u) * (a (j - v))⁻¹) =
      ∑ i : Fin (m + 1), a (i + (v - u)) * (a i)⁻¹ :=
    Fintype.sum_equiv (Equiv.subRight v) _ _ fun j ↦ by
      simp only [Equiv.subRight_apply]
      have hidx : j - u = j - v + (v - u) := by abel
      rw [hidx]
  rw [hreindex]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd : i + (v - u) = ⟨(i.val + (v - u).val) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ :=
    Fin.ext (Fin.val_add i (v - u))
  rw [hd, step_add_mod hstep i (v - u).val, mul_right_comm, mul_inv_cancel₀ (ha i), one_mul]

/-- **Mullin's correspondence (forward, Type-II)**: for any cyclic `(m + 1)`-root `z`, the
row-circulant matrix with first row `cyclicRootFirstRow z` is a Type-II matrix. -/
theorem IsCyclicRoot.isTypeII_rowCirculant {m : ℕ} {z : Fin (m + 1) → ℂ}
    (hz : IsCyclicRoot (m + 1) z) : (rowCirculant (cyclicRootFirstRow z)).IsTypeII := by
  have ha_ne : ∀ j : Fin (m + 1), cyclicRootFirstRow z j ≠ 0 := fun j ↦ by
    rw [cyclicRootFirstRow_apply]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hz.apply_ne_zero _
  refine ⟨fun u v ↦ ha_ne (v - u), ?_⟩
  ext u v
  rw [rowCirculant_mul_schurInv_transpose_apply ha_ne
    (cyclicRootFirstRow_add_one hz.prod_eq_one) u v]
  by_cases huv : u = v
  · subst huv; simp
  · have hvu_ne : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
    have hk1 : 1 ≤ (v - u).val := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hvu_ne (Fin.ext h0)
    simp [huv, hz.sum_prod_eq_zero hk1 (v - u).isLt]

/-- **Mullin's correspondence (forward, Hadamard)**: for any unimodular cyclic `(m + 1)`-root `z`,
the row-circulant matrix with first row `cyclicRootFirstRow z` is a complex Hadamard matrix. -/
theorem IsCyclicRoot.isHadamard_rowCirculant {m : ℕ} {z : Fin (m + 1) → ℂ}
    (hz : IsCyclicRoot (m + 1) z) (hnorm : ∀ i : Fin (m + 1), ‖z i‖ = 1) :
    (rowCirculant (cyclicRootFirstRow z)).IsHadamard := by
  rw [isHadamard_iff_isTypeII_and_norm_eq_one]
  refine ⟨hz.isTypeII_rowCirculant, fun u v ↦ ?_⟩
  rw [rowCirculant_apply, cyclicRootFirstRow_apply, norm_prod]
  exact Finset.prod_eq_one fun i _ ↦ hnorm _

/-- Normalized first row `j ↦ r j / r 0` of a vector `r : Fin (m + 1) → ℂ`. -/
noncomputable def normalizedRow {m : ℕ} (r : Fin (m + 1) → ℂ) (j : Fin (m + 1)) : ℂ :=
  r j / r 0

/-- Definitional expansion of `Matrix.normalizedRow`. -/
theorem normalizedRow_def {m : ℕ} (r : Fin (m + 1) → ℂ) :
    normalizedRow r = fun j : Fin (m + 1) ↦ r j / r 0 := by rfl

@[simp, grind =]
theorem normalizedRow_apply {m : ℕ} (r : Fin (m + 1) → ℂ) (j : Fin (m + 1)) :
    normalizedRow r j = r j / r 0 := by rfl

/-- Consecutive modular ratios `i ↦ a (i + 1) / a i` of a vector `a : Fin (m + 1) → ℂ`. -/
noncomputable def consecutiveRatio {m : ℕ} (a : Fin (m + 1) → ℂ) (i : Fin (m + 1)) : ℂ :=
  a (i + 1) / a i

/-- Definitional expansion of `Matrix.consecutiveRatio`. -/
theorem consecutiveRatio_def {m : ℕ} (a : Fin (m + 1) → ℂ) :
    consecutiveRatio a = fun i : Fin (m + 1) ↦ a (i + 1) / a i := by rfl

@[simp, grind =]
theorem consecutiveRatio_apply {m : ℕ} (a : Fin (m + 1) → ℂ) (i : Fin (m + 1)) :
    consecutiveRatio a i = a (i + 1) / a i := by rfl

/-- For any nowhere-zero vector `a : Fin (m + 1) → ℂ`, the product of `consecutiveRatio a` is `1`.
-/
theorem prod_consecutiveRatio_eq_one {m : ℕ} {a : Fin (m + 1) → ℂ}
    (ha : ∀ i : Fin (m + 1), a i ≠ 0) : ∏ i : Fin (m + 1), consecutiveRatio a i = 1 := by
  simp only [consecutiveRatio_apply, Finset.prod_div_distrib]
  have hshift : (∏ x : Fin (m + 1), a (x + 1)) = ∏ x : Fin (m + 1), a x :=
    Fintype.prod_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
  rw [hshift, div_self (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha i)]

/-- Reconstructing `a` from its `consecutiveRatio` when `a 0 = 1` and every `a i ≠ 0`. -/
theorem cyclicRootFirstRow_consecutiveRatio {m : ℕ} {a : Fin (m + 1) → ℂ} (ha0 : a 0 = 1)
    (ha : ∀ i : Fin (m + 1), a i ≠ 0) : cyclicRootFirstRow (consecutiveRatio a) = a := by
  have hval : ∀ (j : ℕ) (hj : j < m + 1),
      cyclicRootFirstRow (consecutiveRatio a) ⟨j, hj⟩ = a ⟨j, hj⟩ := fun j ↦ by
    induction j with
    | zero =>
      intro hj; exact (cyclicRootFirstRow_zero (consecutiveRatio a)).trans ha0.symm
    | succ j ih =>
      intro hj
      rw [cyclicRootFirstRow_succ _ hj, ih (Nat.lt_of_succ_lt hj), consecutiveRatio_apply]
      have hm : 1 < m + 1 := lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le _)) hj
      have hsucc : (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin (m + 1)) + 1 = ⟨j + 1, hj⟩ := by
        ext; rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hj]
      rw [hsucc, mul_div_cancel₀ _ (ha _)]
  ext ⟨j, hj⟩; exact hval j hj

/-- If `rowCirculant r` is Type-II on `Fin (m + 1)`, then `r 0 ≠ 0`. -/
theorem row_zero_ne_zero_of_isTypeII_rowCirculant {m : ℕ} {r : Fin (m + 1) → ℂ}
    (hT : (rowCirculant r).IsTypeII) : r 0 ≠ 0 := by
  simpa [rowCirculant_zero_left] using hT.apply_ne_zero 0 0

/-- If `rowCirculant r` is Hadamard on `Fin (m + 1)`, then `‖r 0‖ = 1`. -/
theorem norm_row_zero_eq_one_of_isHadamard_rowCirculant {m : ℕ} {r : Fin (m + 1) → ℂ}
    (hH : (rowCirculant r).IsHadamard) : ‖r 0‖ = 1 := by
  have hmem := hH.apply_mem 0 0
  rwa [rowCirculant_zero_left, complex_mem_unitary_iff_norm_eq_one] at hmem

/-- If `rowCirculant r` is Hadamard on `Fin (m + 1)`, then `r 0 ≠ 0`. -/
theorem row_zero_ne_zero_of_isHadamard_rowCirculant {m : ℕ} {r : Fin (m + 1) → ℂ}
    (hH : (rowCirculant r).IsHadamard) : r 0 ≠ 0 :=
  row_zero_ne_zero_of_isTypeII_rowCirculant hH.isTypeII

/-- Whenever `r 0 ≠ 0`, `rowCirculant r = r 0 • rowCirculant (normalizedRow r)`. -/
theorem rowCirculant_eq_smul_normalizedRow {m : ℕ} {r : Fin (m + 1) → ℂ} (hr0 : r 0 ≠ 0) :
    rowCirculant r = r 0 • rowCirculant (normalizedRow r) := by
  rw [← rowCirculant_smul]; congr 1; ext j; simp [mul_div_cancel₀ _ hr0]

/-- Normalizing the first row of a Type-II row-circulant matrix preserves `IsTypeII`. -/
theorem isTypeII_rowCirculant_normalizedRow {m : ℕ} {r : Fin (m + 1) → ℂ}
    (hT : (rowCirculant r).IsTypeII) : (rowCirculant (normalizedRow r)).IsTypeII := by
  have hr0 : r 0 ≠ 0 := row_zero_ne_zero_of_isTypeII_rowCirculant hT
  have heq : rowCirculant (normalizedRow r) = (r 0)⁻¹ • rowCirculant r := by
    rw [← rowCirculant_smul]; congr 1; ext j; simp [div_eq_inv_mul]
  rw [heq]; exact hT.smul (inv_ne_zero hr0)

/-- Normalizing the first row of a complex Hadamard row-circulant matrix preserves `IsHadamard`. -/
theorem isHadamard_rowCirculant_normalizedRow {m : ℕ} {r : Fin (m + 1) → ℂ}
    (hH : (rowCirculant r).IsHadamard) : (rowCirculant (normalizedRow r)).IsHadamard := by
  have hr0_norm : ‖(r 0)⁻¹‖ = 1 := by
    rw [norm_inv, norm_row_zero_eq_one_of_isHadamard_rowCirculant hH, inv_one]
  have heq : rowCirculant (normalizedRow r) = (r 0)⁻¹ • rowCirculant r := by
    rw [← rowCirculant_smul]; congr 1; ext j; simp [div_eq_inv_mul]
  rw [heq]; exact hH.smul_of_norm_eq_one hr0_norm

/-- Every consecutive ratio of `normalizedRow r` for a Hadamard `rowCirculant r` has norm `1`. -/
theorem norm_consecutiveRatio_normalizedRow_eq_one {m : ℕ} {r : Fin (m + 1) → ℂ}
    (hH : (rowCirculant r).IsHadamard) (i : Fin (m + 1)) :
    ‖consecutiveRatio (normalizedRow r) i‖ = 1 := by
  have hnorm : ∀ j : Fin (m + 1), ‖r j‖ = 1 := fun j ↦ by
    have hmem := hH.apply_mem 0 j
    rwa [rowCirculant_zero_left, complex_mem_unitary_iff_norm_eq_one] at hmem
  simp [hnorm]

/-- Applying `cyclicRootFirstRow` to `consecutiveRatio (normalizedRow r)` recovers `normalizedRow r`
for any Type-II row-circulant matrix `rowCirculant r`. -/
theorem cyclicRootFirstRow_consecutiveRatio_normalizedRow_of_isTypeII {m : ℕ}
    {r : Fin (m + 1) → ℂ} (hT : (rowCirculant r).IsTypeII) :
    cyclicRootFirstRow (consecutiveRatio (normalizedRow r)) = normalizedRow r := by
  have hr_ne : ∀ j : Fin (m + 1), r j ≠ 0 := fun j ↦ by
    simpa [rowCirculant_zero_left] using hT.apply_ne_zero 0 j
  exact cyclicRootFirstRow_consecutiveRatio (div_self (hr_ne 0))
    fun j ↦ div_ne_zero (hr_ne j) (hr_ne 0)

/-- Applying `cyclicRootFirstRow` to `consecutiveRatio (normalizedRow r)` recovers `normalizedRow r`
for any complex Hadamard row-circulant matrix `rowCirculant r`. -/
theorem cyclicRootFirstRow_consecutiveRatio_normalizedRow {m : ℕ} {r : Fin (m + 1) → ℂ}
    (hH : (rowCirculant r).IsHadamard) :
    cyclicRootFirstRow (consecutiveRatio (normalizedRow r)) = normalizedRow r :=
  cyclicRootFirstRow_consecutiveRatio_normalizedRow_of_isTypeII hH.isTypeII

/-- **Mullin's correspondence (converse, Type-II)**: if `rowCirculant r` on `Fin (m + 1)` is a
Type-II matrix, then `consecutiveRatio (normalizedRow r)` is a cyclic `(m + 1)`-root. -/
theorem isCyclicRoot_of_isTypeII_rowCirculant {m : ℕ} {r : Fin (m + 1) → ℂ}
    (hT : (rowCirculant r).IsTypeII) :
    IsCyclicRoot (m + 1) (consecutiveRatio (normalizedRow r)) := by
  let a := normalizedRow r
  have hr_ne : ∀ j : Fin (m + 1), r j ≠ 0 := fun j ↦ by
    simpa [rowCirculant_zero_left] using hT.apply_ne_zero 0 j
  have ha_ne : ∀ j : Fin (m + 1), a j ≠ 0 := fun j ↦ div_ne_zero (hr_ne j) (hr_ne 0)
  have hstep : ∀ i : Fin (m + 1), a (i + 1) = a i * consecutiveRatio a i := fun i ↦ by
    rw [consecutiveRatio_apply, mul_div_cancel₀ _ (ha_ne i)]
  have hTa : (rowCirculant a).IsTypeII := isTypeII_rowCirculant_normalizedRow hT
  refine ⟨Nat.succ_pos m, fun k hk1 hkm ↦ ?_, prod_consecutiveRatio_eq_one ha_ne⟩
  let v : Fin (m + 1) := ⟨k, hkm⟩
  have h0v : (0 : Fin (m + 1)) ≠ v := fun h0 ↦ by
    have hv0 : k = 0 := (congrArg Fin.val h0).symm; omega
  have hentry := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ ↦ M 0 v)
    hTa.mul_schurInv_transpose
  rw [rowCirculant_mul_schurInv_transpose_apply ha_ne hstep 0 v, Matrix.smul_apply,
    Matrix.one_apply_ne h0v, smul_zero, sub_zero] at hentry
  exact hentry

/-- **Mullin's correspondence (converse, Hadamard)**: if `rowCirculant r` on `Fin (m + 1)` is a
complex Hadamard matrix, then `consecutiveRatio (normalizedRow r)` is a cyclic `(m + 1)`-root. -/
theorem isCyclicRoot_of_isHadamard_rowCirculant {m : ℕ} {r : Fin (m + 1) → ℂ}
    (hH : (rowCirculant r).IsHadamard) :
    IsCyclicRoot (m + 1) (consecutiveRatio (normalizedRow r)) :=
  isCyclicRoot_of_isTypeII_rowCirculant hH.isTypeII

end CyclicRoots

end Matrix

/-! ### 3. Uniform Mixing of Continuous-Time Quantum Walks -/

namespace SimpleGraph

section UniformMixingDefs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A finite simple graph `G` exhibits **uniform mixing at time `t`** if `V` is nonempty and every
entry of `G.quantumWalk t` has squared modulus `1 / Fintype.card V`. -/
def HasUniformMixingAt (t : ℝ) : Prop :=
  Nonempty V ∧ ∀ u v : V, ‖G.quantumWalk t u v‖ ^ 2 = 1 / (Fintype.card V : ℝ)

/-- Definitional expansion of `SimpleGraph.HasUniformMixingAt`. -/
theorem hasUniformMixingAt_def (t : ℝ) : G.HasUniformMixingAt t =
    (Nonempty V ∧ ∀ u v : V, ‖G.quantumWalk t u v‖ ^ 2 = 1 / (Fintype.card V : ℝ)) := by rfl

@[simp, grind =]
theorem hasUniformMixingAt_iff {t : ℝ} : G.HasUniformMixingAt t ↔
    Nonempty V ∧ ∀ u v : V, ‖G.quantumWalk t u v‖ ^ 2 = 1 / (Fintype.card V : ℝ) := by rfl

/-- Characterization of `HasUniformMixingAt` when `[Nonempty V]` is already available. -/
theorem hasUniformMixingAt_iff_of_nonempty [hne : Nonempty V] {t : ℝ} :
    G.HasUniformMixingAt t ↔ ∀ u v : V, ‖G.quantumWalk t u v‖ ^ 2 = 1 / (Fintype.card V : ℝ) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨hne, h⟩⟩

/-- A finite simple graph `G` **admits uniform mixing** if it exhibits uniform mixing at some time
`t : ℝ`. -/
def HasUniformMixing : Prop := ∃ t : ℝ, G.HasUniformMixingAt t

/-- Definitional expansion of `SimpleGraph.HasUniformMixing`. -/
theorem hasUniformMixing_def : G.HasUniformMixing = ∃ t : ℝ, G.HasUniformMixingAt t := by rfl

@[simp, grind =]
theorem hasUniformMixing_iff : G.HasUniformMixing ↔ ∃ t : ℝ, G.HasUniformMixingAt t := by rfl

/-- No graph on at least `2` vertices exhibits uniform mixing at time `0`. -/
theorem not_hasUniformMixingAt_zero (hcard : 2 ≤ Fintype.card V) : ¬ G.HasUniformMixingAt 0 := by
  intro h
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  have h0 : ‖G.quantumWalk 0 u v‖ ^ 2 = 1 / (Fintype.card V : ℝ) := h.2 u v
  rw [G.quantumWalk_zero, Matrix.one_apply_ne huv, norm_zero, zero_pow two_ne_zero] at h0
  have hpos : (0 : ℝ) < 1 / (Fintype.card V : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
  linarith

end UniformMixingDefs

section UniformMixingProperties

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Uniform mixing at time `t` implies that the vertex set `V` is nonempty. -/
theorem HasUniformMixingAt.nonempty {t : ℝ} (h : G.HasUniformMixingAt t) : Nonempty V := h.1

/-- Squared-modulus identity `‖U(t)_{u, v}‖ ^ 2 = 1 / |V|` from `HasUniformMixingAt`. -/
theorem HasUniformMixingAt.norm_sq_eq {t : ℝ} (h : G.HasUniformMixingAt t) (u v : V) :
    ‖G.quantumWalk t u v‖ ^ 2 = 1 / (Fintype.card V : ℝ) := h.2 u v

/-- Modulus identity `‖U(t)_{u, v}‖ = 1 / √|V|` from `HasUniformMixingAt`. -/
theorem HasUniformMixingAt.norm_eq {t : ℝ} (h : G.HasUniformMixingAt t) (u v : V) :
    ‖G.quantumWalk t u v‖ = 1 / Real.sqrt (Fintype.card V : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg _), h.norm_sq_eq u v, one_div, Real.sqrt_inv, one_div]

/-- Uniform mixing is preserved under time reversal `t ↦ -t`. -/
theorem HasUniformMixingAt.neg {t : ℝ} (h : G.HasUniformMixingAt t) :
    G.HasUniformMixingAt (-t) := by
  refine ⟨h.nonempty, fun u v ↦ ?_⟩
  have hrev : G.quantumWalk (-t) u v = star (G.quantumWalk t v u) := by
    rw [← G.quantumWalk_conjTranspose t, Matrix.conjTranspose_apply]
  rw [hrev, norm_star]; exact h.norm_sq_eq v u

/-- **Mullin's scaling lemma (Hadamard)**: if `G` exhibits uniform mixing at time `t`, then
`(√|V| : ℂ) • G.quantumWalk t` is a complex Hadamard matrix. -/
theorem HasUniformMixingAt.isHadamard_sqrt_smul {t : ℝ} (h : G.HasUniformMixingAt t) :
    ((Real.sqrt (Fintype.card V : ℝ) : ℂ) • G.quantumWalk t).IsHadamard := by
  have hne : Nonempty V := h.nonempty
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_ne : Real.sqrt (Fintype.card V : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hcard_pos).ne'
  have hnorm : ∀ u v : V,
      ‖((Real.sqrt (Fintype.card V : ℝ) : ℂ) • G.quantumWalk t) u v‖ = 1 := fun u v ↦ by
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), h.norm_eq u v, mul_one_div_cancel hsqrt_ne]
  have hsq : ((Real.sqrt (Fintype.card V : ℝ) : ℂ) *
      star (Real.sqrt (Fintype.card V : ℝ) : ℂ)) = (Fintype.card V : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq,
      Real.sq_sqrt hcard_pos.le, Complex.ofReal_natCast]
  refine ⟨fun u v ↦ ?_, ?_, ?_⟩
  · rw [Unitary.mem_iff, mul_comm (star _) _, and_self, Complex.star_def, Complex.mul_conj,
      Complex.ofReal_eq_one, Complex.normSq_eq_norm_sq, hnorm u v, one_pow]
  · rw [Matrix.conjTranspose_smul, smul_mul_smul_comm, hsq, G.quantumWalk_mul_conjTranspose]
  · rw [Matrix.conjTranspose_smul, smul_mul_smul_comm, mul_comm (star _) _, hsq,
      G.quantumWalk_conjTranspose_mul]

/-- **Mullin's scaling lemma (Type-II)**: if `G` exhibits uniform mixing at time `t`, then
`(√|V| : ℂ) • G.quantumWalk t` is a Type-II matrix. -/
theorem HasUniformMixingAt.isTypeII_sqrt_smul {t : ℝ} (h : G.HasUniformMixingAt t) :
    ((Real.sqrt (Fintype.card V : ℝ) : ℂ) • G.quantumWalk t).IsTypeII :=
  h.isHadamard_sqrt_smul.isTypeII

end UniformMixingProperties

section UniformMixingIso

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Graph isomorphisms preserve and reflect `HasUniformMixingAt`. -/
theorem Iso.hasUniformMixingAt_iff (e : G ≃g H) (t : ℝ) :
    H.HasUniformMixingAt t ↔ G.HasUniformMixingAt t := by
  rw [SimpleGraph.hasUniformMixingAt_iff, SimpleGraph.hasUniformMixingAt_iff,
    Fintype.card_congr e.toEquiv]
  refine and_congr e.toEquiv.symm.nonempty_congr ⟨fun h u v ↦ ?_, fun h x y ↦ ?_⟩
  · rw [← e.quantumWalk_apply t u v]; exact h (e u) (e v)
  · have hxy := e.quantumWalk_apply t (e.symm x) (e.symm y)
    rw [e.apply_symm_apply, e.apply_symm_apply] at hxy
    rw [hxy]; exact h (e.symm x) (e.symm y)

/-- Graph isomorphisms preserve and reflect `HasUniformMixing`. -/
theorem Iso.hasUniformMixing_iff (e : G ≃g H) :
    H.HasUniformMixing ↔ G.HasUniformMixing :=
  exists_congr fun t ↦ e.hasUniformMixingAt_iff t

end UniformMixingIso

/-! ### 4. Classification on Complete Graphs and Concrete Witnesses on `K₂`, `C₃`, and `C₄` -/

section ConcreteWitnesses

private lemma exp_add_of_idempotent {V : Type*} [Fintype V] [DecidableEq V]
    {P Q : Matrix V V ℂ} (hsum : P + Q = 1) (hP : P * P = P) (hQ : Q * Q = Q)
    (hPQ : P * Q = 0) (hQP : Q * P = 0) (a b : ℂ) :
    NormedSpace.exp (a • P + b • Q) = Complex.exp a • P + Complex.exp b • Q := by
  have hpow : ∀ k : ℕ, (a • P + b • Q) ^ k = (a ^ k) • P + (b ^ k) • Q := fun k ↦ by
    induction k with
    | zero => simp [hsum.symm]
    | succ k ih =>
      rw [pow_succ, ih, add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm,
        smul_mul_smul_comm, smul_mul_smul_comm, hP, hQ, hPQ, hQP, smul_zero, smul_zero,
        add_zero, zero_add, ← pow_succ, ← pow_succ]
  rw [NormedSpace.exp_eq_tsum_rat]
  have hterm : ∀ k : ℕ, (k.factorial : ℚ)⁻¹ • (a • P + b • Q) ^ k =
      ((k.factorial : ℚ)⁻¹ • a ^ k) • P + ((k.factorial : ℚ)⁻¹ • b ^ k) • Q := fun k ↦ by
    rw [hpow k, smul_add, smul_assoc, smul_assoc]
  simp_rw [hterm]
  have hexp (z : ℂ) : HasSum (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ • z ^ k) (Complex.exp z) := by
    simpa [Complex.exp_eq_exp_ℂ, Rat.smul_def, div_eq_inv_mul] using
      NormedSpace.expSeries_div_hasSum_exp z
  exact ((hexp a).smul_const P |>.add ((hexp b).smul_const Q)).tsum_eq

private lemma exp_I_smul_of_sq_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℂ} (hM : M * M = 1) (t : ℝ) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • M) =
      (Real.cos t : ℂ) • (1 : Matrix V V ℂ) + (Complex.I * (Real.sin t : ℂ)) • M := by
  let P : Matrix V V ℂ := (2 : ℂ)⁻¹ • (1 + M)
  let Q : Matrix V V ℂ := (2 : ℂ)⁻¹ • (1 - M)
  have hsum : P + Q = 1 := by ext u v; simp [P, Q]; ring
  have hdiff : (Complex.I * (t : ℂ)) • M =
      (Complex.I * (t : ℂ)) • P + (-(Complex.I * (t : ℂ))) • Q := by ext u v; simp [P, Q]; ring
  have h22 : (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * 2 = (2 : ℂ)⁻¹ := by norm_num
  have hP : P * P = P := by
    dsimp [P]; rw [smul_mul_smul_comm, add_mul, mul_add, mul_add]; simp only [one_mul, mul_one, hM]
    rw [show (1 : Matrix V V ℂ) + M + (M + 1) = (2 : ℂ) • (1 + M) by ext; simp; ring,
      smul_smul, h22]
  have hQ : Q * Q = Q := by
    dsimp [Q]; rw [smul_mul_smul_comm, sub_mul, mul_sub, mul_sub]; simp only [one_mul, mul_one, hM]
    rw [show (1 : Matrix V V ℂ) - M - (M - 1) = (2 : ℂ) • (1 - M) by ext; simp; ring,
      smul_smul, h22]
  have hPQ : P * Q = 0 := by
    dsimp [P, Q]; rw [smul_mul_smul_comm, add_mul, mul_sub, mul_sub]
    simp only [one_mul, mul_one, hM]
    rw [show (1 : Matrix V V ℂ) - M + (M - 1) = 0 by ext; simp, smul_zero]
  have hQP : Q * P = 0 := by
    dsimp [P, Q]; rw [smul_mul_smul_comm, sub_mul, mul_add, mul_add]
    simp only [one_mul, mul_one, hM]
    rw [show (1 : Matrix V V ℂ) + M - (M + 1) = 0 by ext; simp; ring, smul_zero]
  rw [hdiff, exp_add_of_idempotent hsum hP hQ hPQ hQP]
  have hexp_pos : Complex.exp (Complex.I * (t : ℂ)) =
      (Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin, mul_comm]
  have hexp_neg : Complex.exp (-(Complex.I * (t : ℂ))) =
      (Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ) := by
    rw [show -(Complex.I * (t : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_cos, Complex.ofReal_sin]; ring
  rw [hexp_pos, hexp_neg]; ext u v; simp [P, Q]; ring

/-- Closed-form transition amplitudes of the continuous-time quantum walk on the complete graph
`⊤ : SimpleGraph V` on a nonempty finite vertex set `V`. -/
theorem quantumWalk_top_apply {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (t : ℝ)
    (u v : V) :
    (⊤ : SimpleGraph V).quantumWalk t u v =
      Complex.exp (-(Complex.I * (t : ℂ))) *
        if u = v then
          (Complex.exp (Complex.I * (Fintype.card V : ℂ) * (t : ℂ)) +
            ((Fintype.card V : ℂ) - 1)) / (Fintype.card V : ℂ)
        else
          (Complex.exp (Complex.I * (Fintype.card V : ℂ) * (t : ℂ)) - 1) /
            (Fintype.card V : ℂ) := by
  let nC : ℂ := (Fintype.card V : ℂ)
  have hnC : nC ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let J : Matrix V V ℂ := Matrix.of fun _ _ ↦ 1
  have hJJ : J * J = nC • J := by ext x y; simp [J, nC, Matrix.mul_apply]
  let P : Matrix V V ℂ := nC⁻¹ • J
  let Q : Matrix V V ℂ := 1 - P
  have hsum : P + Q = 1 := add_sub_cancel _ _
  have hP : P * P = P := by
    dsimp [P]; rw [smul_mul_smul_comm, hJJ, smul_smul, mul_assoc, inv_mul_cancel₀ hnC, mul_one]
  have hPQ : P * Q = 0 := by dsimp [Q]; rw [mul_sub, mul_one, hP, sub_self]
  have hQP : Q * P = 0 := by dsimp [Q]; rw [sub_mul, one_mul, hP, sub_self]
  have hQ : Q * Q = Q := by dsimp [Q]; rw [sub_mul, one_mul, hPQ, sub_zero]
  have hadj : (Complex.I * (t : ℂ)) • (⊤ : SimpleGraph V).adjMatrix ℂ =
      (Complex.I * (nC - 1) * (t : ℂ)) • P + (-(Complex.I * (t : ℂ))) • Q := by
    ext x y; by_cases hxy : x = y
    · subst hxy
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, adjMatrix_apply, top_adj,
        ne_eq, not_true_eq_false, ↓reduceIte, smul_eq_mul, mul_zero, P, Q, J, Matrix.of_apply,
        Matrix.one_apply_eq]
      field_simp [hnC]; ring
    · simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, adjMatrix_apply, top_adj,
        ne_eq, hxy, not_false_eq_true, ↓reduceIte, smul_eq_mul, mul_one, P, Q, J, Matrix.of_apply,
        Matrix.one_apply_ne hxy]
      field_simp [hnC]; ring
  rw [(⊤ : SimpleGraph V).quantumWalk_def, hadj, exp_add_of_idempotent hsum hP hQ hPQ hQP]
  have hexp_split : Complex.exp (Complex.I * (nC - 1) * (t : ℂ)) =
      Complex.exp (-(Complex.I * (t : ℂ))) * Complex.exp (Complex.I * nC * (t : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, P, Q, J, Matrix.of_apply,
    smul_eq_mul, hexp_split]
  by_cases huv : u = v
  · subst huv; simp only [↓reduceIte, Matrix.one_apply_eq]; dsimp [nC] at hnC ⊢; field_simp [hnC]
  · simp only [huv, ↓reduceIte, Matrix.one_apply_ne huv]
    dsimp [nC] at hnC ⊢; field_simp [hnC]; ring

/-- On a nonempty finite set `V` of size `n`, the complete graph `⊤ : SimpleGraph V` exhibits
uniform mixing at time `t` if and only if `n = 1` or `cos (n * t) = 1 - n / 2`. -/
theorem hasUniformMixingAt_top_iff {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (t : ℝ) :
    (⊤ : SimpleGraph V).HasUniformMixingAt t ↔
      Fintype.card V = 1 ∨
        Real.cos ((Fintype.card V : ℝ) * t) = 1 - (Fintype.card V : ℝ) / 2 := by
  rw [hasUniformMixingAt_iff_of_nonempty]
  set n : ℕ := Fintype.card V
  have hn_pos : 0 < n := Fintype.card_pos
  have hnR_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hexp_norm : ‖Complex.exp (-(Complex.I * (t : ℂ)))‖ = 1 := by
    rw [show -(Complex.I * (t : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hexp_theta : Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) =
      (Real.cos ((n : ℝ) * t) : ℂ) + Complex.I * (Real.sin ((n : ℝ) * t) : ℂ) := by
    rw [show Complex.I * (n : ℂ) * (t : ℂ) = (((n : ℝ) * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin, mul_comm _ Complex.I]
  have hdiag_sq : ∀ u : V, ‖(⊤ : SimpleGraph V).quantumWalk t u u‖ ^ 2 =
      (1 + ((n : ℝ) - 1) ^ 2 + 2 * ((n : ℝ) - 1) * Real.cos ((n : ℝ) * t)) / (n : ℝ) ^ 2 := by
    intro u; rw [quantumWalk_top_apply]; simp only [↓reduceIte]
    rw [norm_mul, hexp_norm, one_mul, norm_div, div_pow, ← Complex.normSq_eq_norm_sq,
      Complex.norm_natCast, show (Fintype.card V : ℂ) = (n : ℂ) from rfl, hexp_theta,
      show (Real.cos ((n : ℝ) * t) : ℂ) + Complex.I * (Real.sin ((n : ℝ) * t) : ℂ) +
        ((n : ℂ) - 1) = ((Real.cos ((n : ℝ) * t) + ((n : ℝ) - 1) : ℝ) : ℂ) +
          ((Real.sin ((n : ℝ) * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.normSq_add_mul_I]
    congr 1; linear_combination Real.sin_sq_add_cos_sq ((n : ℝ) * t)
  have hoff_sq : ∀ {u v : V}, u ≠ v → ‖(⊤ : SimpleGraph V).quantumWalk t u v‖ ^ 2 =
      (2 - 2 * Real.cos ((n : ℝ) * t)) / (n : ℝ) ^ 2 := by
    intro u v huv; rw [quantumWalk_top_apply]; simp only [huv, ↓reduceIte]
    rw [norm_mul, hexp_norm, one_mul, norm_div, div_pow, ← Complex.normSq_eq_norm_sq,
      Complex.norm_natCast, show (Fintype.card V : ℂ) = (n : ℂ) from rfl, hexp_theta,
      show (Real.cos ((n : ℝ) * t) : ℂ) + Complex.I * (Real.sin ((n : ℝ) * t) : ℂ) - 1 =
        ((Real.cos ((n : ℝ) * t) - 1 : ℝ) : ℂ) +
          ((Real.sin ((n : ℝ) * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.normSq_add_mul_I]
    congr 1; linear_combination Real.sin_sq_add_cos_sq ((n : ℝ) * t)
  by_cases hn1 : n = 1
  · simp only [hn1, true_or, iff_true]; intro u v
    have huv : u = v := Fintype.card_le_one_iff.mp (by omega) u v
    subst huv; rw [hdiag_sq u, hn1]; norm_num
  · simp only [hn1, false_or]
    obtain ⟨u₀, v₀, huv₀⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < n)
    refine ⟨fun h ↦ ?_, fun hcos u v ↦ ?_⟩
    · have h0 := h u₀ v₀; rw [hoff_sq huv₀] at h0
      have hmul := congrArg (· * (n : ℝ) ^ 2) h0; field_simp [hnR_ne] at hmul; linarith
    · by_cases huv : u = v
      · subst huv; rw [hdiag_sq u, hcos]; field_simp [hnR_ne]; ring
      · rw [hoff_sq huv, hcos]; field_simp [hnR_ne]; ring

/-- **Ahmadi–Belk–Tamon–Wendt complete-graph theorem**: `(⊤ : SimpleGraph V)` admits uniform
mixing if and only if `V` is nonempty and `Fintype.card V ≤ 4`. -/
theorem hasUniformMixing_top_iff {V : Type*} [Fintype V] [DecidableEq V] :
    (⊤ : SimpleGraph V).HasUniformMixing ↔ Nonempty V ∧ Fintype.card V ≤ 4 := by
  rcases isEmpty_or_nonempty V with hempty | hne
  · simp [hasUniformMixing_iff, hasUniformMixingAt_iff, not_nonempty_iff.mpr hempty]
  · simp only [hasUniformMixing_iff, hasUniformMixingAt_top_iff, hne, true_and]
    set n : ℕ := Fintype.card V
    have hn_pos : 0 < n := Fintype.card_pos
    refine ⟨?_, fun hn4 ↦ ?_⟩
    · rintro ⟨t, hn1 | hcos⟩
      · omega
      · have hle := Real.neg_one_le_cos ((n : ℝ) * t); rw [hcos] at hle
        exact_mod_cast (by linarith : (n : ℝ) ≤ 4)
    · by_cases hn1 : n = 1
      · exact ⟨0, Or.inl hn1⟩
      · have hnR_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        have hnR_le : (n : ℝ) ≤ 4 := by exact_mod_cast hn4
        have hnR_pos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        refine ⟨Real.arccos (1 - (n : ℝ) / 2) / (n : ℝ), Or.inr ?_⟩
        rw [mul_div_cancel₀ _ hnR_ne]; exact Real.cos_arccos (by linarith) (by linarith)

/-- Negative benchmark: complete graphs on `5` or more vertices never admit uniform mixing. -/
theorem not_hasUniformMixing_top {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : 5 ≤ Fintype.card V) : ¬ (⊤ : SimpleGraph V).HasUniformMixing := by
  rw [hasUniformMixing_top_iff]; omega

/-- Positive witness: the complete graph `K₂` (`⊤ : SimpleGraph (Fin 2)`) exhibits uniform mixing
at `t = π / 4`. -/
theorem hasUniformMixingAt_completeGraph_fin_two :
    (⊤ : SimpleGraph (Fin 2)).HasUniformMixingAt (Real.pi / 4) := by
  rw [hasUniformMixingAt_top_iff, Fintype.card_fin]; right; push_cast
  rw [show (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]; norm_num

/-- Positive witness: `K₂` (`⊤ : SimpleGraph (Fin 2)`) admits uniform mixing. -/
theorem hasUniformMixing_completeGraph_fin_two :
    (⊤ : SimpleGraph (Fin 2)).HasUniformMixing :=
  ⟨Real.pi / 4, hasUniformMixingAt_completeGraph_fin_two⟩

/-- Positive witness: the `3`-cycle `cycleGraph 3` exhibits uniform mixing at `t = 2 * π / 9`. -/
theorem hasUniformMixingAt_cycleGraph_three :
    (cycleGraph 3).HasUniformMixingAt (2 * Real.pi / 9) := by
  have hwalk : (cycleGraph 3).quantumWalk (2 * Real.pi / 9) =
      (⊤ : SimpleGraph (Fin 3)).quantumWalk (2 * Real.pi / 9) := by
    rw [quantumWalk_def, quantumWalk_def]; congr 2; ext x y
    simp [adjMatrix_apply, cycleGraph_three_eq_top]
  have htop : (⊤ : SimpleGraph (Fin 3)).HasUniformMixingAt (2 * Real.pi / 9) := by
    rw [hasUniformMixingAt_top_iff, Fintype.card_fin]; right; push_cast
    rw [show (3 : ℝ) * (2 * Real.pi / 9) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; norm_num
  rw [hasUniformMixingAt_iff_of_nonempty] at htop ⊢; simpa only [hwalk] using htop

/-- Positive witness: `cycleGraph 3` admits uniform mixing. -/
theorem hasUniformMixing_cycleGraph_three :
    (cycleGraph 3).HasUniformMixing :=
  ⟨2 * Real.pi / 9, hasUniformMixingAt_cycleGraph_three⟩

private def c4Match₁ : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun x y ↦ if y = 1 - x then 1 else 0

private def c4Match₂ : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun x y ↦ if y = 3 - x then 1 else 0

private def c4Shift₂ : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun x y ↦ if y = x + 2 then 1 else 0

private lemma c4_int_relations :
    (cycleGraph 4).adjMatrix ℤ = c4Match₁ + c4Match₂ ∧ c4Match₁ * c4Match₁ = 1 ∧
      c4Match₂ * c4Match₂ = 1 ∧ c4Match₁ * c4Match₂ = c4Shift₂ ∧
      c4Match₂ * c4Match₁ = c4Shift₂ := by decide

/-- Closed-form transition amplitudes of the continuous-time quantum walk on `cycleGraph 4`. -/
theorem quantumWalk_cycleGraph_four_apply (t : ℝ) (u v : Fin 4) :
    (cycleGraph 4).quantumWalk t u v =
      if v = u then ((Real.cos t : ℂ) ^ 2)
      else if v = u + 2 then -((Real.sin t : ℂ) ^ 2)
      else Complex.I * (Real.sin t : ℂ) * (Real.cos t : ℂ) := by
  let φ : Matrix (Fin 4) (Fin 4) ℤ →+* Matrix (Fin 4) (Fin 4) ℂ := (Int.castRingHom ℂ).mapMatrix
  let M₁ : Matrix (Fin 4) (Fin 4) ℂ := φ c4Match₁
  let M₂ : Matrix (Fin 4) (Fin 4) ℂ := φ c4Match₂
  let S : Matrix (Fin 4) (Fin 4) ℂ := φ c4Shift₂
  obtain ⟨hadjZ, h1Z, h2Z, h12Z, h21Z⟩ := c4_int_relations
  have hadj : (cycleGraph 4).adjMatrix ℂ = M₁ + M₂ := by
    have hmap : φ ((cycleGraph 4).adjMatrix ℤ) = (cycleGraph 4).adjMatrix ℂ := by
      ext x y; simp [φ, adjMatrix_apply]
    rw [← hmap, hadjZ, map_add]
  have hM₁_sq : M₁ * M₁ = 1 := by dsimp [M₁]; rw [← map_mul, h1Z, map_one]
  have hM₂_sq : M₂ * M₂ = 1 := by dsimp [M₂]; rw [← map_mul, h2Z, map_one]
  have hM₁₂ : M₁ * M₂ = S := by dsimp [M₁, M₂, S]; rw [← map_mul, h12Z]
  have hM₂₁ : M₂ * M₁ = S := by dsimp [M₁, M₂, S]; rw [← map_mul, h21Z]
  have hcomm : Commute ((Complex.I * (t : ℂ)) • M₁) ((Complex.I * (t : ℂ)) • M₂) :=
    (show Commute M₁ M₂ from hM₁₂.trans hM₂₁.symm).smul_left _ |>.smul_right _
  rw [(cycleGraph 4).quantumWalk_def, hadj, smul_add, Matrix.exp_add_of_commute _ _ hcomm,
    exp_I_smul_of_sq_eq_one hM₁_sq, exp_I_smul_of_sq_eq_one hM₂_sq]
  have hprod : ((Real.cos t : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
        (Complex.I * (Real.sin t : ℂ)) • M₁) *
      ((Real.cos t : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
        (Complex.I * (Real.sin t : ℂ)) • M₂) =
      ((Real.cos t : ℂ) ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
        (Complex.I * (Real.sin t : ℂ) * (Real.cos t : ℂ)) • (M₁ + M₂) -
        ((Real.sin t : ℂ) ^ 2) • S := by
    rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm]
    simp only [one_mul, mul_one, hM₁₂]
    ext x y; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination ((Real.sin t : ℂ) ^ 2 * S x y) * Complex.I_mul_I
  rw [hprod]
  fin_cases u <;> fin_cases v <;>
    simp [M₁, M₂, S, φ, c4Match₁, c4Match₂, c4Shift₂, mul_comm, mul_left_comm]

/-- Positive witness: the `4`-cycle `cycleGraph 4` exhibits uniform mixing at `t = π / 4`. -/
theorem hasUniformMixingAt_cycleGraph_four :
    (cycleGraph 4).HasUniformMixingAt (Real.pi / 4) := by
  rw [hasUniformMixingAt_iff_of_nonempty, Fintype.card_fin]
  intro u v; rw [quantumWalk_cycleGraph_four_apply]
  have hcos : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsin : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  split_ifs
  · rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by rw [hcos]; positivity), hcos]
    nlinarith [hsq2]
  · rw [norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by rw [hsin]; positivity), hsin]
    nlinarith [hsq2]
  · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by rw [hsin]; positivity),
      Real.norm_of_nonneg (by rw [hcos]; positivity), hsin, hcos]
    nlinarith [hsq2]

/-- Positive witness: `cycleGraph 4` admits uniform mixing. -/
theorem hasUniformMixing_cycleGraph_four :
    (cycleGraph 4).HasUniformMixing :=
  ⟨Real.pi / 4, hasUniformMixingAt_cycleGraph_four⟩

end ConcreteWitnesses

end SimpleGraph

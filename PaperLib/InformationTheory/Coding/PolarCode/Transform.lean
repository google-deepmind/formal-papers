module

public import PaperLib.Data.Nat.Popcount
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.FinCases

/-!
# Arıkan's Polar Transform, Kronecker Factorizations, and Coset Weight Bounds

This module develops the algebraic and combinatorial theory of Arıkan's polar transform
$G_{2^n} = F^{\otimes n}$ over $\mathbb{F}_2$ (`ZMod 2`), its recursive Kronecker structure, row
Hamming weights, pairwise row-sum weights, and universal coset weight lower bounds, proved under
standard Lean axioms.

## Main declarations

* `InformationTheory.arikanKernel`, `InformationTheory.arikanKernel_def`,
  `InformationTheory.arikanKernel_apply`, `InformationTheory.arikanKernel_mul_self`,
  `InformationTheory.arikanKernel_det`, `InformationTheory.arikanKernel_isLowerTriangular`:
  Arıkan's $2 \times 2$ lower-triangular involutive polar kernel
  $F = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$ over $\mathbb{F}_2$.
* `InformationTheory.polarTransformMatrix`, `InformationTheory.polarTransformMatrix_def`,
  `InformationTheory.polarTransformMatrix_apply`,
  `InformationTheory.polarTransformMatrix_eq_one_iff`,
  `InformationTheory.polarTransformMatrix_eq_one_iff_testBit`,
  `InformationTheory.polarTransformMatrix_eq_zero_iff`,
  `InformationTheory.polarTransformMatrix_diag`,
  `InformationTheory.polarTransformMatrix_isLowerTriangular`,
  `InformationTheory.polarTransformMatrix_zero`, `InformationTheory.polarTransformRow`,
  `InformationTheory.polarTransformRow_def`, `InformationTheory.polarTransformRow_apply`:
  the $2^n \times 2^n$ polar transform matrix $G_{2^n}$ over $\mathbb{F}_2$ and its $i$-th row.
* `InformationTheory.finProdTwoEquiv`, `InformationTheory.twoProdFinEquiv`,
  `InformationTheory.polarTransformMatrix_succ_submatrix_finProdTwoEquiv`,
  `InformationTheory.polarTransformMatrix_succ_submatrix_twoProdFinEquiv`,
  `InformationTheory.polarTransformMatrix_mul_self`,
  `InformationTheory.isUnit_polarTransformMatrix`,
  `InformationTheory.vecMul_polarTransformMatrix_vecMul`,
  `InformationTheory.polarTransformRow_linearIndependent`:
  dyadic index equivalences, right and left Kronecker factorizations
  $G_{2^{n+1}} \cong G_{2^n} \otimes F \cong F \otimes G_{2^n}$, involutivity $G_{2^n}^2 = I$,
  and linear independence of the rows of $G_{2^n}$.
* `InformationTheory.hammingNorm_polarTransformRow`,
  `InformationTheory.polarTransformRow_zero`, `InformationTheory.polarTransformRow_last`,
  `InformationTheory.sum_polarTransformRow`,
  `InformationTheory.sum_vecMul_polarTransformMatrix`,
  `InformationTheory.polarTransformRow_mul`,
  `InformationTheory.hammingNorm_polarTransformRow_add`,
  `InformationTheory.lt_hammingNorm_polarTransformRow_add_iff`,
  `InformationTheory.hammingNorm_polarTransformRow_add_sum_ge`,
  `InformationTheory.hammingNorm_vecMul_polarTransformMatrix_ge_of_min`:
  exact row Hamming weight $\mathrm{wt}(g_i) = 2^{\mathrm{popcount}(i)}$, boundary rows, total
  coordinate parity, exact pairwise row-sum weight identity, strict weight-increase criterion,
  and the inductive coset weight lower bound
  $\mathrm{wt}(g_i + \sum_{h \in H} g_h) \ge 2^{\mathrm{popcount}(i)}$ for $H \subseteq (i, 2^n)$.

## References

* Andreas Zunker, Marvin Geiselhart, Lucas Johannsen, Claus Kestel, Stephan ten Brink, et al.,
  *Row-Merged Polar Codes: Analysis, Design and Decoder Implementation*, arXiv:2312.14749 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Matrix
open scoped BigOperators Kronecker

namespace InformationTheory

/-! ### 1. Arıkan's $2 \times 2$ polar kernel -/

/-- Arıkan's $2 \times 2$ polar kernel matrix $F = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$
over $\mathbb{F}_2$ (`ZMod 2`). -/
def arikanKernel : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then 0 else 1

/-- Definitional expansion of `InformationTheory.arikanKernel`. -/
theorem arikanKernel_def :
    arikanKernel = Matrix.of fun (i j : Fin 2) ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then 0 else 1 :=
  (rfl)

/-- Entrywise evaluation of `InformationTheory.arikanKernel`. -/
@[simp, grind =]
theorem arikanKernel_apply (i j : Fin 2) :
    arikanKernel i j = if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then 0 else 1 :=
  (rfl)

/-- The $(0, 0)$ entry of `InformationTheory.arikanKernel` is $1$. -/
@[grind =]
theorem arikanKernel_zero_zero : arikanKernel 0 0 = 1 := by
  simp

/-- The $(0, 1)$ entry of `InformationTheory.arikanKernel` is $0$. -/
@[grind =]
theorem arikanKernel_zero_one : arikanKernel 0 1 = 0 := by
  simp

/-- The $(1, 0)$ entry of `InformationTheory.arikanKernel` is $1$. -/
@[grind =]
theorem arikanKernel_one_zero : arikanKernel 1 0 = 1 := by
  simp

/-- The $(1, 1)$ entry of `InformationTheory.arikanKernel` is $1$. -/
@[grind =]
theorem arikanKernel_one_one : arikanKernel 1 1 = 1 := by
  simp

/-- Arıkan's $2 \times 2$ polar kernel is an involution over $\mathbb{F}_2$: $F^2 = I_2$. -/
@[simp, grind =]
theorem arikanKernel_mul_self : arikanKernel * arikanKernel = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Arıkan's $2 \times 2$ polar kernel has determinant $1$. -/
@[simp, grind =]
theorem arikanKernel_det : arikanKernel.det = 1 := by
  decide

/-- Arıkan's $2 \times 2$ polar kernel is lower triangular. -/
theorem arikanKernel_isLowerTriangular : arikanKernel.IsLowerTriangular := by
  intro i j hij
  change i < j at hij
  fin_cases i <;> fin_cases j <;> first | contradiction | simp

/-! ### 2. The $2^n \times 2^n$ polar transform matrix and bitwise support domination -/

/-- The $2^n \times 2^n$ polar transform matrix $G_{2^n}$ over $\mathbb{F}_2$ (`ZMod 2`), whose
$(i, j)$ entry equals $1$ if and only if the binary support of $j$ is contained in the binary
support of $i$ (`Nat.ldiff j.1 i.1 = 0`). -/
def polarTransformMatrix (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2) :=
  Matrix.of fun i j ↦ if Nat.ldiff j.val i.val = 0 then 1 else 0

/-- Definitional expansion of `InformationTheory.polarTransformMatrix`. -/
theorem polarTransformMatrix_def (n : ℕ) :
    polarTransformMatrix n = Matrix.of fun i j ↦ if Nat.ldiff j.val i.val = 0 then 1 else 0 :=
  (rfl)

/-- Entrywise evaluation of `InformationTheory.polarTransformMatrix`. -/
@[grind =]
theorem polarTransformMatrix_apply (n : ℕ) (i j : Fin (2 ^ n)) :
    polarTransformMatrix n i j = if Nat.ldiff j.val i.val = 0 then 1 else 0 :=
  (rfl)

private theorem ldiff_eq_zero_iff_equivBitIndices_subset {a b : ℕ} :
    Nat.ldiff a b = 0 ↔ Finset.equivBitIndices a ⊆ Finset.equivBitIndices b := by
  rw [← Finset.sdiff_eq_empty_iff_subset, ← Finset.equivBitIndices_ldiff]
  have h0 : (∅ : Finset ℕ) = Finset.equivBitIndices 0 := by simp
  rw [h0, Finset.equivBitIndices.injective.eq_iff]

private theorem equivBitIndices_le_of_subset {a b : ℕ}
    (h : Finset.equivBitIndices a ⊆ Finset.equivBitIndices b) : a ≤ b := by
  have ha : a = ∑ k ∈ Finset.equivBitIndices a, 2 ^ k := by simp
  have hb : b = ∑ k ∈ Finset.equivBitIndices b, 2 ^ k := by simp
  rw [ha, hb]
  exact Finset.sum_le_sum_of_subset h

/-- The $(i, j)$ entry of `polarTransformMatrix n` equals $1$ if and only if the binary support of
$j$ is a subset of the binary support of $i$. -/
theorem polarTransformMatrix_eq_one_iff {n : ℕ} {i j : Fin (2 ^ n)} :
    polarTransformMatrix n i j = 1 ↔
      Finset.equivBitIndices j.val ⊆ Finset.equivBitIndices i.val := by
  rw [polarTransformMatrix_apply, ← ldiff_eq_zero_iff_equivBitIndices_subset]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

/-- The $(i, j)$ entry of `polarTransformMatrix n` equals $1$ if and only if every set bit of $j$
is also a set bit of $i$. -/
theorem polarTransformMatrix_eq_one_iff_testBit {n : ℕ} {i j : Fin (2 ^ n)} :
    polarTransformMatrix n i j = 1 ↔
      ∀ k : ℕ, j.val.testBit k = true → i.val.testBit k = true := by
  rw [polarTransformMatrix_eq_one_iff, Finset.subset_iff]
  simp [Finset.equivBitIndices_apply]

/-- The $(i, j)$ entry of `polarTransformMatrix n` equals $0$ if and only if the binary support of
$j$ is not contained in the binary support of $i$. -/
theorem polarTransformMatrix_eq_zero_iff {n : ℕ} {i j : Fin (2 ^ n)} :
    polarTransformMatrix n i j = 0 ↔
      ¬ Finset.equivBitIndices j.val ⊆ Finset.equivBitIndices i.val := by
  rw [polarTransformMatrix_apply, ← ldiff_eq_zero_iff_equivBitIndices_subset]
  split_ifs with h
  · exact iff_of_false one_ne_zero (not_not.mpr h)
  · exact iff_of_true rfl h

/-- Every diagonal entry of `polarTransformMatrix n` equals $1$. -/
@[simp, grind =]
theorem polarTransformMatrix_diag (n : ℕ) (i : Fin (2 ^ n)) :
    polarTransformMatrix n i i = 1 := by
  rw [polarTransformMatrix_eq_one_iff]

/-- The polar transform matrix $G_{2^n}$ is lower triangular. -/
theorem polarTransformMatrix_isLowerTriangular (n : ℕ) :
    (polarTransformMatrix n).IsLowerTriangular := by
  intro i j hij
  rw [polarTransformMatrix_eq_zero_iff]
  intro hsub
  have hle := equivBitIndices_le_of_subset hsub
  exact Nat.not_le_of_lt hij hle

/-- At level $n = 0$, the $1 \times 1$ polar transform matrix is the identity matrix. -/
@[simp]
theorem polarTransformMatrix_zero : polarTransformMatrix 0 = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  exact polarTransformMatrix_diag 0 0

/-- The $i$-th row $g_i$ of the $2^n \times 2^n$ polar transform matrix $G_{2^n}$. -/
def polarTransformRow (n : ℕ) (i : Fin (2 ^ n)) : Fin (2 ^ n) → ZMod 2 :=
  (polarTransformMatrix n).row i

/-- Definitional expansion of `InformationTheory.polarTransformRow`. -/
theorem polarTransformRow_def (n : ℕ) (i : Fin (2 ^ n)) :
    polarTransformRow n i = (polarTransformMatrix n).row i :=
  (rfl)

/-- Coordinate evaluation of `InformationTheory.polarTransformRow`. -/
@[simp, grind =]
theorem polarTransformRow_apply (n : ℕ) (i j : Fin (2 ^ n)) :
    polarTransformRow n i j = polarTransformMatrix n i j :=
  (rfl)

/-! ### 3. Dyadic index equivalences, Kronecker factorizations, and involutivity -/

/-- Least-significant-bit dyadic index equivalence
$\mathrm{Fin}(2^n) \times \mathrm{Fin}\, 2 \simeq \mathrm{Fin}(2^{n+1})$ sending
$(i, a) \mapsto 2 i + a$. -/
def finProdTwoEquiv (n : ℕ) : Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1)) where
  toFun p := ⟨2 * p.1.val + p.2.val, by
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    rw [pow_succ']
    omega⟩
  invFun k := (⟨k.val / 2, by
    have hk : k.val < 2 * 2 ^ n := by rw [← pow_succ']; exact k.isLt
    omega⟩, ⟨k.val % 2, by omega⟩)
  left_inv := fun ⟨i, a⟩ ↦ by
    have ha := a.isLt
    ext <;> simp <;> omega
  right_inv k := by
    ext
    simp
    omega

/-- Evaluation of `InformationTheory.finProdTwoEquiv` on $(i, a)$. -/
@[simp, grind =]
theorem finProdTwoEquiv_apply (n : ℕ) (p : Fin (2 ^ n) × Fin 2) :
    (finProdTwoEquiv n p).val = 2 * p.1.val + p.2.val :=
  (rfl)

/-- Evaluation of `(InformationTheory.finProdTwoEquiv n).symm` on $k$. -/
@[simp, grind =]
theorem finProdTwoEquiv_symm_apply (n : ℕ) (k : Fin (2 ^ (n + 1))) :
    (finProdTwoEquiv n).symm k =
      (⟨k.val / 2, by
        have hk : k.val < 2 * 2 ^ n := by rw [← pow_succ']; exact k.isLt
        omega⟩,
       ⟨k.val % 2, by omega⟩) :=
  (rfl)

/-- Most-significant-bit dyadic index equivalence
$\mathrm{Fin}\, 2 \times \mathrm{Fin}(2^n) \simeq \mathrm{Fin}(2^{n+1})$ sending
$(a, i) \mapsto 2^n a + i$. -/
def twoProdFinEquiv (n : ℕ) : Fin 2 × Fin (2 ^ n) ≃ Fin (2 ^ (n + 1)) where
  toFun p := ⟨2 ^ n * p.1.val + p.2.val, by
    have h1 : p.1.val + 1 ≤ 2 := p.1.isLt
    have h2 : p.2.val < 2 ^ n := p.2.isLt
    calc
      2 ^ n * p.1.val + p.2.val < 2 ^ n * p.1.val + 2 ^ n := by omega
      _ = 2 ^ n * (p.1.val + 1) := by ring
      _ ≤ 2 ^ n * 2 := Nat.mul_le_mul_left (2 ^ n) h1
      _ = 2 ^ (n + 1) := by rw [pow_succ]⟩
  invFun k := (⟨k.val / 2 ^ n, by
    have hk : k.val < 2 ^ n * 2 := by rw [← pow_succ]; exact k.isLt
    exact Nat.div_lt_of_lt_mul hk⟩,
    ⟨k.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩)
  left_inv := fun ⟨a, i⟩ ↦ by
    have hi := i.isLt
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    ext
    · dsimp
      rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hi, add_zero]
    · dsimp
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  right_inv k := by
    ext
    dsimp
    exact Nat.div_add_mod k.val (2 ^ n)

/-- Evaluation of `InformationTheory.twoProdFinEquiv` on $(a, i)$. -/
@[simp, grind =]
theorem twoProdFinEquiv_apply (n : ℕ) (p : Fin 2 × Fin (2 ^ n)) :
    (twoProdFinEquiv n p).val = 2 ^ n * p.1.val + p.2.val :=
  (rfl)

/-- Evaluation of `(InformationTheory.twoProdFinEquiv n).symm` on $k$. -/
@[simp, grind =]
theorem twoProdFinEquiv_symm_apply (n : ℕ) (k : Fin (2 ^ (n + 1))) :
    (twoProdFinEquiv n).symm k =
      (⟨k.val / 2 ^ n, by
        have hk : k.val < 2 ^ n * 2 := by rw [← pow_succ]; exact k.isLt
        exact Nat.div_lt_of_lt_mul hk⟩,
       ⟨k.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩) :=
  (rfl)

private theorem two_mul_add_eq_bit (m : ℕ) (a : Fin 2) :
    2 * m + a.val = Nat.bit (decide (a.val = 1)) m := by
  fin_cases a <;> rfl

private theorem ldiff_two_mul_add_eq_zero_iff (x y : ℕ) (a b : Fin 2) :
    Nat.ldiff (2 * y + b.val) (2 * x + a.val) = 0 ↔
      Nat.ldiff y x = 0 ∧ ¬ (a.val = 0 ∧ b.val = 1) := by
  rw [two_mul_add_eq_bit y b, two_mul_add_eq_bit x a]
  constructor
  · intro h
    refine ⟨Nat.eq_of_testBit_eq fun k ↦ ?_, ?_⟩
    · have hk := congrArg (fun z ↦ z.testBit (k + 1)) h
      simpa [Nat.testBit_ldiff, Nat.testBit_bit_succ] using hk
    · have h0 := congrArg (fun z ↦ z.testBit 0) h
      simp only [Nat.testBit_ldiff, Nat.testBit_bit_zero, Nat.zero_testBit] at h0
      fin_cases a <;> fin_cases b <;> revert h0 <;> decide
  · rintro ⟨hxy, hab⟩
    refine Nat.eq_of_testBit_eq fun k ↦ ?_
    cases k with
    | zero =>
      simp only [Nat.testBit_ldiff, Nat.testBit_bit_zero, Nat.zero_testBit]
      fin_cases a <;> fin_cases b <;> revert hab <;> decide
    | succ k =>
      have hk := congrArg (fun z ↦ z.testBit k) hxy
      simpa [Nat.testBit_ldiff, Nat.testBit_bit_succ] using hk

/-- Right Kronecker factorization of the polar transform matrix: reindexing $G_{2^{n+1}}$ along
`finProdTwoEquiv n` yields $G_{2^n} \otimes F$. -/
theorem polarTransformMatrix_succ_submatrix_finProdTwoEquiv (n : ℕ) :
    (polarTransformMatrix (n + 1)).submatrix (finProdTwoEquiv n) (finProdTwoEquiv n) =
      polarTransformMatrix n ⊗ₖ arikanKernel := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [submatrix_apply, polarTransformMatrix_apply, finProdTwoEquiv_apply,
    kroneckerMap_apply, arikanKernel_apply, ldiff_two_mul_add_eq_zero_iff]
  fin_cases a <;> fin_cases b <;> by_cases h1 : Nat.ldiff j.val i.val = 0 <;> simp [h1]

private theorem notMem_equivBitIndices_of_lt_two_pow {x n : ℕ} (hx : x < 2 ^ n) {k : ℕ}
    (hk : n ≤ k) : k ∉ Finset.equivBitIndices x := by
  simp only [Finset.equivBitIndices_apply, List.mem_toFinset, Nat.mem_bitIndices]
  rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by omega) hk))]
  decide

private theorem equivBitIndices_two_pow_add_of_lt {x n : ℕ} (hx : x < 2 ^ n) :
    Finset.equivBitIndices (2 ^ n + x) = insert n (Finset.equivBitIndices x) := by
  have hn : n ∉ Finset.equivBitIndices x := notMem_equivBitIndices_of_lt_two_pow hx le_rfl
  apply Finset.equivBitIndices.symm.injective
  rw [Finset.equivBitIndices.symm_apply_apply]
  change 2 ^ n + x = ∑ k ∈ insert n (Finset.equivBitIndices x), 2 ^ k
  rw [Finset.sum_insert hn]
  have hxsum : ∑ k ∈ Finset.equivBitIndices x, 2 ^ k = x :=
    Finset.equivBitIndices.symm_apply_apply x
  rw [hxsum]

/-- Left Kronecker factorization of the polar transform matrix: reindexing $G_{2^{n+1}}$ along
`twoProdFinEquiv n` yields $F \otimes G_{2^n}$. -/
theorem polarTransformMatrix_succ_submatrix_twoProdFinEquiv (n : ℕ) :
    (polarTransformMatrix (n + 1)).submatrix (twoProdFinEquiv n) (twoProdFinEquiv n) =
      arikanKernel ⊗ₖ polarTransformMatrix n := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [submatrix_apply, polarTransformMatrix_apply, twoProdFinEquiv_apply,
    kroneckerMap_apply, arikanKernel_apply, ldiff_eq_zero_iff_equivBitIndices_subset]
  have hi : n ∉ Finset.equivBitIndices i.val := notMem_equivBitIndices_of_lt_two_pow i.isLt le_rfl
  have hj : n ∉ Finset.equivBitIndices j.val := notMem_equivBitIndices_of_lt_two_pow j.isLt le_rfl
  fin_cases a <;> fin_cases b
  · simp
  · have hnot : ¬ Finset.equivBitIndices (2 ^ n + j.val) ⊆ Finset.equivBitIndices i.val := by
      rw [equivBitIndices_two_pow_add_of_lt j.isLt]
      intro hsub
      exact hi (hsub (Finset.mem_insert_self n _))
    simp only [Nat.mul_zero, zero_add, Nat.mul_one, and_self, ↓reduceIte, zero_mul]
    exact ite_eq_right_iff.mpr fun h ↦ (hnot h).elim
  · have hiff : Finset.equivBitIndices j.val ⊆ Finset.equivBitIndices (2 ^ n + i.val) ↔
        Finset.equivBitIndices j.val ⊆ Finset.equivBitIndices i.val := by
      rw [equivBitIndices_two_pow_add_of_lt i.isLt]
      constructor
      · intro hsub k hk
        rcases Finset.mem_insert.mp (hsub hk) with rfl | hki
        · exact (hj hk).elim
        · exact hki
      · exact fun hsub ↦ hsub.trans (Finset.subset_insert n _)
    simp only [Nat.mul_zero, zero_add, Nat.mul_one, one_ne_zero, false_and, ↓reduceIte, one_mul]
    split_ifs <;> tauto
  · have hiff : Finset.equivBitIndices (2 ^ n + j.val) ⊆ Finset.equivBitIndices (2 ^ n + i.val) ↔
        Finset.equivBitIndices j.val ⊆ Finset.equivBitIndices i.val := by
      rw [equivBitIndices_two_pow_add_of_lt j.isLt, equivBitIndices_two_pow_add_of_lt i.isLt]
      constructor
      · intro hsub k hk
        rcases Finset.mem_insert.mp (hsub (Finset.mem_insert_of_mem hk)) with rfl | hki
        · exact (hj hk).elim
        · exact hki
      · exact Finset.insert_subset_insert n
    simp only [Nat.mul_one, one_ne_zero, false_and, ↓reduceIte, one_mul]
    split_ifs <;> tauto

/-- The polar transform matrix $G_{2^n}$ is involutive over $\mathbb{F}_2$:
$G_{2^n} G_{2^n} = I_{2^n}$. -/
@[simp, grind =]
theorem polarTransformMatrix_mul_self (n : ℕ) :
    polarTransformMatrix n * polarTransformMatrix n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsub : (polarTransformMatrix (n + 1) * polarTransformMatrix (n + 1)).submatrix
        (finProdTwoEquiv n) (finProdTwoEquiv n) =
      (1 : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) (ZMod 2)).submatrix
        (finProdTwoEquiv n) (finProdTwoEquiv n) := by
      rw [← submatrix_mul_equiv _ _ _ (finProdTwoEquiv n) _,
        polarTransformMatrix_succ_submatrix_finProdTwoEquiv, ← mul_kronecker_mul, ih,
        arikanKernel_mul_self, one_kronecker_one, submatrix_one_equiv]
    ext i j
    have hij :=
      congrFun (congrFun hsub ((finProdTwoEquiv n).symm i)) ((finProdTwoEquiv n).symm j)
    rw [submatrix_apply, submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hij
    exact hij

/-- The polar transform matrix $G_{2^n}$ is an invertible unit in the matrix ring. -/
theorem isUnit_polarTransformMatrix (n : ℕ) : IsUnit (polarTransformMatrix n) :=
  ⟨⟨polarTransformMatrix n, polarTransformMatrix n,
    polarTransformMatrix_mul_self n, polarTransformMatrix_mul_self n⟩, rfl⟩

/-- Applying vector-matrix multiplication by `polarTransformMatrix n` twice returns the original
vector. -/
@[grind =]
theorem vecMul_polarTransformMatrix_vecMul (n : ℕ) (u : Fin (2 ^ n) → ZMod 2) :
    (u ᵥ* polarTransformMatrix n) ᵥ* polarTransformMatrix n = u := by
  rw [vecMul_vecMul, polarTransformMatrix_mul_self, vecMul_one]

/-- The rows of the polar transform matrix $G_{2^n}$ are linearly independent over
$\mathbb{F}_2$. -/
theorem polarTransformRow_linearIndependent (n : ℕ) :
    LinearIndependent (ZMod 2) (polarTransformRow n) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hvec : c ᵥ* polarTransformMatrix n = 0 := by
    ext j
    simpa [vecMul, dotProduct, polarTransformRow] using congrFun hc j
  have hc0 : c = 0 := by
    calc
      c = (c ᵥ* polarTransformMatrix n) ᵥ* polarTransformMatrix n :=
        (vecMul_polarTransformMatrix_vecMul n c).symm
      _ = 0 ᵥ* polarTransformMatrix n := by rw [hvec]
      _ = 0 := zero_vecMul _
  exact congrFun hc0

/-! ### 4. Row Hamming weights, pairwise row sums, and coset weight lower bound -/

/-- The Hamming weight of the $i$-th row $g_i$ of $G_{2^n}$ equals $2^{\mathrm{popcount}(i)}$. -/
@[simp, grind =]
theorem hammingNorm_polarTransformRow (n : ℕ) (i : Fin (2 ^ n)) :
    hammingNorm (polarTransformRow n i) = 2 ^ i.val.popcount := by
  rw [hammingNorm, Nat.popcount_def, ← Finset.card_powerset]
  refine Finset.card_bij (fun (j : Fin (2 ^ n)) _ ↦ Finset.equivBitIndices j.val) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, polarTransformRow_apply,
      polarTransformMatrix_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at hj
    rw [Finset.mem_powerset, ← ldiff_eq_zero_iff_equivBitIndices_subset]
    exact hj
  · intro j₁ _ j₂ _ h
    exact Fin.ext (Finset.equivBitIndices.injective h)
  · intro s hs
    rw [Finset.mem_powerset] at hs
    have hlt : Finset.equivBitIndices.symm s < 2 ^ n := by
      have hle : Finset.equivBitIndices.symm s ≤ i.val := by
        simpa using equivBitIndices_le_of_subset
          (by simpa using hs :
            Finset.equivBitIndices (Finset.equivBitIndices.symm s) ⊆ Finset.equivBitIndices i.val)
      exact hle.trans_lt i.isLt
    refine ⟨⟨Finset.equivBitIndices.symm s, hlt⟩, ?_,
      Finset.equivBitIndices.apply_symm_apply s⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, polarTransformRow_apply,
      polarTransformMatrix_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not,
      ldiff_eq_zero_iff_equivBitIndices_subset]
    simpa using hs

/-- The $0$-th row of $G_{2^n}$ is the standard basis vector $e_0$ supported at coordinate $0$. -/
theorem polarTransformRow_zero (n : ℕ) :
    polarTransformRow n 0 = Pi.single 0 1 := by
  ext j
  rw [polarTransformRow_apply]
  by_cases hj : j = 0
  · subst hj
    rw [Pi.single_eq_same]
    exact polarTransformMatrix_diag n 0
  · rw [Pi.single_eq_of_ne hj, polarTransformMatrix_eq_zero_iff]
    intro hsub
    have h0 : Finset.equivBitIndices (0 : Fin (2 ^ n)).val = ∅ := by
      change Finset.equivBitIndices 0 = ∅
      simp
    rw [h0, Finset.subset_empty, ← h0, Finset.equivBitIndices.injective.eq_iff] at hsub
    exact hj (Fin.ext hsub)

/-- The last row (index $2^n - 1$) of $G_{2^n}$ is the all-ones vector. -/
theorem polarTransformRow_last (n : ℕ) :
    polarTransformRow n ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos⟩ =
      fun _ ↦ 1 := by
  ext j
  rw [polarTransformRow_apply, polarTransformMatrix_eq_one_iff,
    Finset.equivBitIndices_two_pow_sub_one, Finset.subset_iff]
  intro k hk
  rw [Finset.mem_range]
  by_contra hnk
  exact notMem_equivBitIndices_of_lt_two_pow j.isLt (Nat.le_of_not_lt hnk) hk

private theorem sum_zmod_two_eq_cast_hammingNorm {ι : Type*} [Fintype ι] (v : ι → ZMod 2) :
    ∑ j : ι, v j = (hammingNorm v : ZMod 2) := by
  rw [hammingNorm, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one,
    ← Finset.sum_subset (Finset.subset_univ _)]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    have hv := hj.2
    generalize v j = x at hv
    fin_cases x
    · exact (hv rfl).elim
    · rfl
  · intro j _ hj
    rw [Finset.mem_filter, not_and, not_not] at hj
    exact hj (Finset.mem_univ j)

/-- The coordinate sum in $\mathbb{F}_2$ of the $i$-th row of $G_{2^n}$ equals $1$ if $i = 0$ and
$0$ otherwise. -/
theorem sum_polarTransformRow (n : ℕ) (i : Fin (2 ^ n)) :
    ∑ j : Fin (2 ^ n), polarTransformRow n i j = if i = 0 then 1 else 0 := by
  rw [sum_zmod_two_eq_cast_hammingNorm, hammingNorm_polarTransformRow, Nat.cast_pow,
    show ((2 : ℕ) : ZMod 2) = 0 from rfl]
  split_ifs with hi
  · subst hi
    change (0 : ZMod 2) ^ (0 : ℕ).popcount = 1
    simp
  · have hpop : i.val.popcount ≠ 0 := by
      rw [ne_eq, Nat.popcount_eq_zero_iff]
      exact fun h ↦ hi (Fin.ext h)
    exact zero_pow hpop

/-- For every message vector $u \in \mathbb{F}_2^{2^n}$, the total coordinate parity of the encoded
vector $u G_{2^n}$ equals $u_0$. -/
theorem sum_vecMul_polarTransformMatrix (n : ℕ) (u : Fin (2 ^ n) → ZMod 2) :
    ∑ j : Fin (2 ^ n), (u ᵥ* polarTransformMatrix n) j = u 0 := by
  simp only [vecMul, dotProduct]
  rw [Finset.sum_comm]
  calc
    ∑ i : Fin (2 ^ n), ∑ j : Fin (2 ^ n), u i * polarTransformMatrix n i j
      = ∑ i : Fin (2 ^ n), u i * ∑ j : Fin (2 ^ n), polarTransformRow n i j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_sum]
        rfl
    _ = ∑ i : Fin (2 ^ n), u i * (if i = 0 then 1 else 0) := by
        simp only [sum_polarTransformRow]
    _ = u 0 := by simp

private theorem hammingNorm_eq_sum_ite {α : Type*} [Fintype α] (v : α → ZMod 2) :
    hammingNorm v = ∑ a : α, if v a ≠ 0 then 1 else 0 := by
  classical
  rw [hammingNorm, Finset.card_filter]

private theorem zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem zmod_two_ite_add_mul (a b : ZMod 2) :
    (if a + b ≠ 0 then 1 else 0) + 2 * (if a * b ≠ 0 then 1 else 0) =
      (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;>
    decide

private theorem hammingNorm_add_add_two_mul_mul {ι : Type*} [Fintype ι] (u v : ι → ZMod 2) :
    hammingNorm (u + v) + 2 * hammingNorm (u * v) = hammingNorm u + hammingNorm v := by
  classical
  rw [hammingNorm_eq_sum_ite (u + v), hammingNorm_eq_sum_ite (u * v),
    hammingNorm_eq_sum_ite u, hammingNorm_eq_sum_ite v, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simpa only [Pi.add_apply, Pi.mul_apply] using zmod_two_ite_add_mul (u j) (v j)

/-- Coordinatewise multiplication of polar rows $g_i$ and $g_k$ produces the polar row indexed by
their bitwise conjunction $i \mathbin{\&} k$. -/
theorem polarTransformRow_mul (n : ℕ) (i k : Fin (2 ^ n)) :
    polarTransformRow n i * polarTransformRow n k =
      polarTransformRow n ⟨i.val &&& k.val, Nat.and_le_left.trans_lt i.isLt⟩ := by
  ext j
  simp only [Pi.mul_apply, polarTransformRow_apply]
  by_cases hi : Finset.equivBitIndices j.val ⊆ Finset.equivBitIndices i.val
  · by_cases hk : Finset.equivBitIndices j.val ⊆ Finset.equivBitIndices k.val
    · rw [polarTransformMatrix_eq_one_iff.mpr hi, polarTransformMatrix_eq_one_iff.mpr hk,
        polarTransformMatrix_eq_one_iff.mpr, mul_one]
      change Finset.equivBitIndices j.val ⊆ Finset.equivBitIndices (i.val &&& k.val)
      rw [Finset.equivBitIndices_land, Finset.subset_inter_iff]
      exact ⟨hi, hk⟩
    · rw [polarTransformMatrix_eq_zero_iff.mpr hk, mul_zero,
        polarTransformMatrix_eq_zero_iff.mpr]
      change ¬ Finset.equivBitIndices j.val ⊆ Finset.equivBitIndices (i.val &&& k.val)
      rw [Finset.equivBitIndices_land, Finset.subset_inter_iff]
      exact fun h ↦ hk h.2
  · rw [polarTransformMatrix_eq_zero_iff.mpr hi, zero_mul,
      polarTransformMatrix_eq_zero_iff.mpr]
    change ¬ Finset.equivBitIndices j.val ⊆ Finset.equivBitIndices (i.val &&& k.val)
    rw [Finset.equivBitIndices_land, Finset.subset_inter_iff]
    exact fun h ↦ hi h.1

/-- Exact Hamming weight of the sum of two polar rows $g_i + g_k$:
$\mathrm{wt}(g_i + g_k) = 2^{\mathrm{popcount}(i)} + 2^{\mathrm{popcount}(k)}
  - 2^{\mathrm{popcount}(i \,\&\, k) + 1}$. -/
theorem hammingNorm_polarTransformRow_add (n : ℕ) (i k : Fin (2 ^ n)) :
    hammingNorm (polarTransformRow n i + polarTransformRow n k) =
      2 ^ i.val.popcount + 2 ^ k.val.popcount - 2 ^ ((i.val &&& k.val).popcount + 1) := by
  have hident := hammingNorm_add_add_two_mul_mul (polarTransformRow n i) (polarTransformRow n k)
  rw [polarTransformRow_mul, hammingNorm_polarTransformRow, hammingNorm_polarTransformRow,
    hammingNorm_polarTransformRow] at hident
  dsimp only at hident
  have hmul : 2 * 2 ^ (i.val &&& k.val).popcount = 2 ^ ((i.val &&& k.val).popcount + 1) := by
    rw [pow_succ']
  omega

/-- Adding row $g_k$ strictly increases the Hamming weight of $g_i$ if and only if $k$ has at
least two $1$-bits outside the binary support of $i$ (`2 ≤ (Nat.ldiff k.1 i.1).popcount`). -/
theorem lt_hammingNorm_polarTransformRow_add_iff {n : ℕ} (i k : Fin (2 ^ n)) :
    hammingNorm (polarTransformRow n i) <
      hammingNorm (polarTransformRow n i + polarTransformRow n k) ↔
      2 ≤ (Nat.ldiff k.val i.val).popcount := by
  have hident := hammingNorm_add_add_two_mul_mul (polarTransformRow n i) (polarTransformRow n k)
  rw [polarTransformRow_mul, hammingNorm_polarTransformRow, hammingNorm_polarTransformRow,
    hammingNorm_polarTransformRow] at hident
  dsimp only at hident
  rw [hammingNorm_polarTransformRow]
  have hpop : (Nat.ldiff k.val i.val).popcount + (i.val &&& k.val).popcount = k.val.popcount := by
    rw [Nat.and_comm]
    exact Nat.popcount_ldiff_add_popcount_land k.val i.val
  have hpow : 2 * 2 ^ (i.val &&& k.val).popcount = 2 ^ ((i.val &&& k.val).popcount + 1) := by
    rw [pow_succ']
  constructor
  · intro hlt
    have hpow_lt : 2 ^ ((i.val &&& k.val).popcount + 1) < 2 ^ k.val.popcount := by omega
    have hexp_lt : (i.val &&& k.val).popcount + 1 < k.val.popcount :=
      (Nat.pow_lt_pow_iff_right (by omega)).mp hpow_lt
    omega
  · intro hge
    have hexp_lt : (i.val &&& k.val).popcount + 1 < k.val.popcount := by omega
    have hpow_lt : 2 ^ ((i.val &&& k.val).popcount + 1) < 2 ^ k.val.popcount :=
      (Nat.pow_lt_pow_iff_right (by omega)).mpr hexp_lt
    omega

private theorem zmod_two_add_self {ι : Type*} (v : ι → ZMod 2) : v + v = 0 := by
  ext j
  exact CharTwo.add_self_eq_zero (v j)

private theorem hammingNorm_add_le {ι : Type*} [Fintype ι] (u v : ι → ZMod 2) :
    hammingNorm (u + v) ≤ hammingNorm u + hammingNorm v := by
  have hdist : hammingDist (u + v) v = hammingNorm u := by
    simp [hammingDist, hammingNorm]
  calc
    hammingNorm (u + v) = hammingDist (u + v) 0 := (hammingDist_zero_right (u + v)).symm
    _ ≤ hammingDist (u + v) v + hammingDist v 0 := hammingDist_triangle (u + v) v 0
    _ = hammingNorm u + hammingNorm v := by rw [hdist, hammingDist_zero_right]

private def evenHalf (n : ℕ) : (Fin (2 ^ (n + 1)) → ZMod 2) →+ (Fin (2 ^ n) → ZMod 2) where
  toFun w k := w (finProdTwoEquiv n (k, 0))
  map_zero' := rfl
  map_add' _ _ := rfl

private def oddHalf (n : ℕ) : (Fin (2 ^ (n + 1)) → ZMod 2) →+ (Fin (2 ^ n) → ZMod 2) where
  toFun w k := w (finProdTwoEquiv n (k, 1))
  map_zero' := rfl
  map_add' _ _ := rfl

private def sumHalf (n : ℕ) : (Fin (2 ^ (n + 1)) → ZMod 2) →+ (Fin (2 ^ n) → ZMod 2) :=
  evenHalf n + oddHalf n

private theorem hammingNorm_eq_evenHalf_add_oddHalf (n : ℕ)
    (w : Fin (2 ^ (n + 1)) → ZMod 2) :
    hammingNorm w = hammingNorm (evenHalf n w) + hammingNorm (oddHalf n w) := by
  classical
  rw [hammingNorm_eq_sum_ite w, hammingNorm_eq_sum_ite (evenHalf n w),
    hammingNorm_eq_sum_ite (oddHalf n w),
    ← Equiv.sum_comp (finProdTwoEquiv n), Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.isValue, Finset.sum_add_distrib]
  rfl

private theorem evenHalf_polarTransformRow (n : ℕ) (r : Fin (2 ^ n)) (a : Fin 2) :
    evenHalf n (polarTransformRow (n + 1) (finProdTwoEquiv n (r, a))) =
      polarTransformRow n r := by
  ext k
  change (polarTransformMatrix (n + 1)).submatrix (finProdTwoEquiv n) (finProdTwoEquiv n)
      (r, a) (k, 0) = polarTransformMatrix n r k
  rw [polarTransformMatrix_succ_submatrix_finProdTwoEquiv, kroneckerMap_apply]
  fin_cases a <;> simp

private theorem oddHalf_polarTransformRow_zero (n : ℕ) (r : Fin (2 ^ n)) :
    oddHalf n (polarTransformRow (n + 1) (finProdTwoEquiv n (r, 0))) = 0 := by
  ext k
  change (polarTransformMatrix (n + 1)).submatrix (finProdTwoEquiv n) (finProdTwoEquiv n)
      (r, 0) (k, 1) = 0
  rw [polarTransformMatrix_succ_submatrix_finProdTwoEquiv, kroneckerMap_apply]
  simp

private theorem oddHalf_polarTransformRow_one (n : ℕ) (r : Fin (2 ^ n)) :
    oddHalf n (polarTransformRow (n + 1) (finProdTwoEquiv n (r, 1))) =
      polarTransformRow n r := by
  ext k
  change (polarTransformMatrix (n + 1)).submatrix (finProdTwoEquiv n) (finProdTwoEquiv n)
      (r, 1) (k, 1) = polarTransformMatrix n r k
  rw [polarTransformMatrix_succ_submatrix_finProdTwoEquiv, kroneckerMap_apply]
  simp

private theorem sumHalf_polarTransformRow_zero (n : ℕ) (r : Fin (2 ^ n)) :
    sumHalf n (polarTransformRow (n + 1) (finProdTwoEquiv n (r, 0))) =
      polarTransformRow n r := by
  change evenHalf n _ + oddHalf n _ = _
  rw [evenHalf_polarTransformRow, oddHalf_polarTransformRow_zero, add_zero]

private theorem sumHalf_polarTransformRow_one (n : ℕ) (r : Fin (2 ^ n)) :
    sumHalf n (polarTransformRow (n + 1) (finProdTwoEquiv n (r, 1))) = 0 := by
  change evenHalf n _ + oddHalf n _ = _
  rw [evenHalf_polarTransformRow, oddHalf_polarTransformRow_one, zmod_two_add_self]

private theorem sum_finset_finProdTwoEquiv {M : Type*} [AddCommMonoid M] (n : ℕ)
    (H : Finset (Fin (2 ^ (n + 1)))) (f : Fin (2 ^ (n + 1)) → M) :
    ∑ h ∈ H, f h =
      ∑ r : Fin (2 ^ n),
        ((if finProdTwoEquiv n (r, 0) ∈ H then f (finProdTwoEquiv n (r, 0)) else 0) +
         (if finProdTwoEquiv n (r, 1) ∈ H then f (finProdTwoEquiv n (r, 1)) else 0)) := by
  classical
  rw [← Finset.univ_inter H, ← Finset.sum_ite_mem Finset.univ H f,
    ← Equiv.sum_comp (finProdTwoEquiv n), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp

/-- **Coset weight lower bound for the polar transform**: adding any sum of later rows $g_h$
($h > i$) to $g_i$ never decreases its Hamming weight below
$\mathrm{wt}(g_i) = 2^{\mathrm{popcount}(i)}$. -/
theorem hammingNorm_polarTransformRow_add_sum_ge {n : ℕ} {i : Fin (2 ^ n)}
    {H : Finset (Fin (2 ^ n))} (hH : ∀ h ∈ H, i < h) :
    2 ^ i.val.popcount ≤
      hammingNorm (polarTransformRow n i + ∑ h ∈ H, polarTransformRow n h) := by
  classical
  induction n with
  | zero =>
    have hHempty : H = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro h hh
      have hlt := hH h hh
      fin_cases i
      fin_cases h
      exact lt_irrefl _ hlt
    subst hHempty
    rw [Finset.sum_empty, add_zero, hammingNorm_polarTransformRow]
  | succ n ih =>
    set w := polarTransformRow (n + 1) i + ∑ h ∈ H, polarTransformRow (n + 1) h
    obtain ⟨⟨i₀, a⟩, rfl⟩ := (finProdTwoEquiv n).surjective i
    rw [hammingNorm_eq_evenHalf_add_oddHalf n w]
    obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    · let H₀ : Finset (Fin (2 ^ n)) :=
        Finset.univ.filter fun r ↦ finProdTwoEquiv n (r, 0) ∈ H
      have hH₀ : ∀ r ∈ H₀, i₀ < r := by
        intro r hr
        rw [Finset.mem_filter] at hr
        have hlt := hH _ hr.2
        simp only [Fin.lt_def, finProdTwoEquiv_apply, Fin.val_zero] at hlt ⊢
        omega
      have hsumHalf : sumHalf n w =
          polarTransformRow n i₀ + ∑ r ∈ H₀, polarTransformRow n r := by
        simp only [w, map_add, sumHalf_polarTransformRow_zero,
          sum_finset_finProdTwoEquiv n H (polarTransformRow (n + 1)), map_sum]
        congr 1
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases h0 : finProdTwoEquiv n (r, 0) ∈ H <;>
          by_cases h1 : finProdTwoEquiv n (r, 1) ∈ H <;>
          simp [h0, h1, sumHalf_polarTransformRow_zero, sumHalf_polarTransformRow_one]
      have hpop : (finProdTwoEquiv n (i₀, 0)).val.popcount = i₀.val.popcount := by
        simp [finProdTwoEquiv_apply]
      rw [hpop]
      calc
        2 ^ i₀.val.popcount
          ≤ hammingNorm (sumHalf n w) := by
            rw [hsumHalf]
            exact ih hH₀
        _ = hammingNorm (evenHalf n w + oddHalf n w) := rfl
        _ ≤ hammingNorm (evenHalf n w) + hammingNorm (oddHalf n w) :=
            hammingNorm_add_le _ _
    · let H₁ : Finset (Fin (2 ^ n)) :=
        Finset.univ.filter fun r ↦ finProdTwoEquiv n (r, 1) ∈ H
      let H' : Finset (Fin (2 ^ n)) :=
        Finset.univ.filter fun r ↦
          (finProdTwoEquiv n (r, 0) ∈ H) ≠ (finProdTwoEquiv n (r, 1) ∈ H)
      have hH₁ : ∀ r ∈ H₁, i₀ < r := by
        intro r hr
        rw [Finset.mem_filter] at hr
        have hlt := hH _ hr.2
        simp only [Fin.lt_def, finProdTwoEquiv_apply, Fin.val_one] at hlt ⊢
        omega
      have hH' : ∀ r ∈ H', i₀ < r := by
        intro r hr
        rw [Finset.mem_filter] at hr
        by_cases h0 : finProdTwoEquiv n (r, 0) ∈ H
        · have hlt := hH _ h0
          simp only [Fin.lt_def, finProdTwoEquiv_apply, Fin.val_zero, Fin.val_one] at hlt ⊢
          omega
        · have h1 : finProdTwoEquiv n (r, 1) ∈ H := by
            have hne := hr.2
            tauto
          have hlt := hH _ h1
          simp only [Fin.lt_def, finProdTwoEquiv_apply, Fin.val_one] at hlt ⊢
          omega
      have hoddHalf : oddHalf n w =
          polarTransformRow n i₀ + ∑ r ∈ H₁, polarTransformRow n r := by
        simp only [w, map_add, oddHalf_polarTransformRow_one,
          sum_finset_finProdTwoEquiv n H (polarTransformRow (n + 1)), map_sum]
        congr 1
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases h0 : finProdTwoEquiv n (r, 0) ∈ H <;>
          by_cases h1 : finProdTwoEquiv n (r, 1) ∈ H <;>
          simp [h0, h1, oddHalf_polarTransformRow_zero, oddHalf_polarTransformRow_one]
      have hevenHalf : evenHalf n w =
          polarTransformRow n i₀ + ∑ r ∈ H', polarTransformRow n r := by
        simp only [w, map_add, evenHalf_polarTransformRow,
          sum_finset_finProdTwoEquiv n H (polarTransformRow (n + 1)), map_sum]
        congr 1
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases h0 : finProdTwoEquiv n (r, 0) ∈ H <;>
          by_cases h1 : finProdTwoEquiv n (r, 1) ∈ H <;>
          simp [h0, h1, evenHalf_polarTransformRow, zmod_two_add_self]
      have hpop : (finProdTwoEquiv n (i₀, 1)).val.popcount = i₀.val.popcount + 1 := by
        simp [finProdTwoEquiv_apply]
      have hle_even : 2 ^ i₀.val.popcount ≤ hammingNorm (evenHalf n w) := by
        rw [hevenHalf]
        exact ih hH'
      have hle_odd : 2 ^ i₀.val.popcount ≤ hammingNorm (oddHalf n w) := by
        rw [hoddHalf]
        exact ih hH₁
      rw [hpop, pow_succ, mul_two]
      exact add_le_add hle_even hle_odd

/-- If $i$ is the smallest coordinate at which $u \in \mathbb{F}_2^{2^n}$ is nonzero, then the
Hamming weight of $u G_{2^n}$ is at least $2^{\mathrm{popcount}(i)}$. -/
theorem hammingNorm_vecMul_polarTransformMatrix_ge_of_min {n : ℕ} {u : Fin (2 ^ n) → ZMod 2}
    {i : Fin (2 ^ n)} (hi : u i = 1) (hmin : ∀ k < i, u k = 0) :
    2 ^ i.val.popcount ≤ hammingNorm (u ᵥ* polarTransformMatrix n) := by
  classical
  let H : Finset (Fin (2 ^ n)) := Finset.univ.filter fun h ↦ i < h ∧ u h = 1
  have hH : ∀ h ∈ H, i < h := fun h hh ↦ (Finset.mem_filter.mp hh).2.1
  have hdecomp : u ᵥ* polarTransformMatrix n =
      polarTransformRow n i + ∑ h ∈ H, polarTransformRow n h := by
    ext j
    simp only [vecMul, dotProduct, Pi.add_apply, Finset.sum_apply, polarTransformRow_apply]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hi, one_mul]
    congr 1
    rw [Finset.sum_filter,
      ← Finset.sum_subset (Finset.erase_subset i Finset.univ)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_erase] at hk
      rcases lt_trichotomy k i with hlt | rfl | hgt
      · have hk0 := hmin k hlt
        simp [hk0]
      · exact (hk.1 rfl).elim
      · rcases zmod_two_eq_zero_or_one (u k) with huk | huk <;> simp [hgt, huk]
    · intro k _ hk
      have hki : k = i := by
        by_contra hne
        exact hk (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k⟩)
      subst hki
      simp
  rw [hdecomp]
  exact hammingNorm_polarTransformRow_add_sum_ge hH

/-! ### 5. Sharpness and non-vacuity witnesses at $N = 4$ -/

/-- Sharpness witness for the coset weight lower bound at $n = 2$: adding the later row $g_3$ to
$g_1$ attains the exact lower bound $\mathrm{wt}(g_1 + g_3) = 2 = 2^{\mathrm{popcount}(1)}$. -/
theorem hammingNorm_polarTransformRow_two_coset_eq :
    hammingNorm (polarTransformRow 2 1 + polarTransformRow 2 3) = 2 := by
  rw [hammingNorm_polarTransformRow_add]
  simp only [Nat.popcount_eq_length_bitIndices]
  decide

/-- Strict-increase witness at $n = 2$: adding the later row $g_3$ to $g_0$ strictly exceeds
$\mathrm{wt}(g_0) = 1$, giving $\mathrm{wt}(g_0 + g_3) = 3$. -/
theorem hammingNorm_polarTransformRow_two_coset_gt :
    hammingNorm (polarTransformRow 2 0 + polarTransformRow 2 3) = 3 := by
  rw [hammingNorm_polarTransformRow_add]
  simp only [Nat.popcount_eq_length_bitIndices]
  decide

/-- Necessity of the later-row hypothesis $h > i$ at $n = 2$: adding the earlier row $g_0$ ($0 < 3$)
to $g_3$ reduces Hamming weight from $4$ to $3 < 2^{\mathrm{popcount}(3)}$. -/
theorem hammingNorm_polarTransformRow_two_earlier_lt :
    hammingNorm (polarTransformRow 2 3 + polarTransformRow 2 0) <
      2 ^ (3 : Fin (2 ^ 2)).val.popcount := by
  rw [hammingNorm_polarTransformRow_add]
  simp only [Nat.popcount_eq_length_bitIndices]
  decide

end InformationTheory

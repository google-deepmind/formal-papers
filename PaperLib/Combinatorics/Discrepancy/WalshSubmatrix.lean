module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Star
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import PaperLib.Computability.Complexity.Partition
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import PaperLib.Computability.Complexity.PolynomialTime.Defs

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Hadamard Submatrix Discrepancy, Lindsey's Lemma, and Walsh Matrix Constructibility

This module proves Lindsey's submatrix discrepancy bound for row- and column-orthogonal real
matrices and for `Matrix.IsHadamard`, deduces non-monochromatic submatrix bounds (including the
Alon--Pudlák--Rödl--Savický `|A| = |B| > √n` lemma), constructs the `2 ^ m × 2 ^ m`
Sylvester--Walsh Hadamard matrices `PaperLib.Discrepancy.Walsh.walshMatrix m`, and certifies
deterministic multi-tape Turing machine constructibility of the flattened Boolean Walsh--Hadamard
table in time polynomial in `N` (hence time `2 ^ O(m)` at `N = 2 ^ m`) under standard Lean axioms.

## Main definitions

* `PaperLib.Discrepancy.Walsh.walshEntry`: binary inner-product parity `(-1) ^ ⟨i, j⟩₂` as a
  Boolean (`true` for `+1`, `false` for `-1`).
* `PaperLib.Discrepancy.Walsh.walshMatrix`: the `2 ^ m × 2 ^ m` real Sylvester--Walsh matrix with
  entries `if walshEntry i j then 1 else -1`.
* `PaperLib.Discrepancy.Walsh.walshTableBool`: flattened row-major `N × N` Boolean Walsh--Hadamard
  table.

## Main results

* `PaperLib.Discrepancy.Walsh.lindsey_sq_le_of_rowOrtho`,
  `PaperLib.Discrepancy.Walsh.lindsey_sq_le_of_colOrtho`,
  `PaperLib.Discrepancy.Walsh.lindsey_sq_le_of_isHadamard`: Lindsey's submatrix sum bound
  `(∑_{i ∈ A} ∑_{j ∈ B} M i j)² ≤ n · |A| · |B|`.
* `PaperLib.Discrepancy.Walsh.exists_pos_and_neg_of_isHadamard`,
  `PaperLib.Discrepancy.Walsh.exists_pos_and_neg_of_isHadamard_disjoint_sqrt_lt`: every `A × B`
  submatrix of an `n × n` real Hadamard matrix with `n < |A| · |B|` (in particular, disjoint `A, B`
  with `|A| = |B| > √n`) contains both `+1` and `-1`.
* `PaperLib.Discrepancy.Walsh.isHadamard_walshMatrix`: `(walshMatrix m).IsHadamard` for every
  `m : ℕ`.
* `PaperLib.Discrepancy.Walsh.computableInPolyTime_walshEntry`,
  `PaperLib.Discrepancy.Walsh.computableInPolyTime_walshTableBool`,
  `PaperLib.Discrepancy.Walsh.exists_computableInO_walshTableBool_two_pow`: multi-tape
  polynomial-time and `2 ^ O(m)`-time constructibility of Walsh--Hadamard matrices.

## References

* J. L. Walsh, *A closed set of normal orthogonal functions*, American Journal of Mathematics
  45(1):5--24, 1923, doi:10.2307/2387224.
* N. Alon, *Eigenvalues, geometric expanders, sorting in rounds, and Ramsey theory*, Combinatorica
  6(3):207--219, 1986, doi:10.1007/BF02579382.
* P. Frankl, V. Rödl, and R. M. Wilson, *The number of submatrices of a given type in a Hadamard
  matrix and related results*, Journal of Combinatorial Theory, Series B 44(3):317--328, 1988,
  doi:10.1016/0095-8956(88)90040-8.
* P. Pudlák, V. Rödl, and P. Savický, *Graph complexity*, Acta Informatica 25(5):515--535, 1988,
  doi:10.1007/BF00279952.
-/

public section

namespace PaperLib.Discrepancy.Walsh

open Matrix _root_.Computability _root_.PaperLib.Computability

section Lindsey

private lemma sq_sum_le_card_mul_sum_sq_real {β : Type*} (B : Finset β) (f : β → ℝ) :
    (∑ j ∈ B, f j) ^ 2 ≤ (B.card : ℝ) * ∑ j ∈ B, f j ^ 2 := by
  have hnonneg : (0 : ℝ) ≤ ∑ a ∈ B, ∑ b ∈ B, (f a - f b) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : (∑ a ∈ B, ∑ b ∈ B, (f a - f b) ^ 2) =
      2 * ((B.card : ℝ) * ∑ j ∈ B, f j ^ 2 - (∑ j ∈ B, f j) ^ 2) := by
    have h1 : ∀ a ∈ B, (∑ b ∈ B, (f a - f b) ^ 2) =
        (B.card : ℝ) * f a ^ 2 - 2 * f a * (∑ b ∈ B, f b) + ∑ b ∈ B, f b ^ 2 := fun a _ ↦ by
      have : ∀ b : β, (f a - f b) ^ 2 = f a ^ 2 - 2 * f a * f b + f b ^ 2 := fun _ ↦ by ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : (∑ x ∈ B, 2 * f x * ∑ b ∈ B, f b) = 2 * (∑ j ∈ B, f j) ^ 2 := by
      have : ∀ x : β, 2 * f x * (∑ b ∈ B, f b) = f x * (2 * ∑ b ∈ B, f b) := fun _ ↦ by ring
      simp only [this, ← Finset.sum_mul]; ring
    rw [hmid]; ring
  linarith

/-- Lindsey's lemma for row-orthogonal real matrices: if the rows of `M : α → β → ℝ` are pairwise
orthogonal with squared `ℓ₂`-norm `Fintype.card β`, then the squared submatrix sum over `A × B` is
at most `Fintype.card β * A.card * B.card`. -/
theorem lindsey_sq_le_of_rowOrtho {α β : Type*} [DecidableEq α] [Fintype β] {M : α → β → ℝ}
    (hM : ∀ i j, ∑ k : β, M i k * M j k = if i = j then (Fintype.card β : ℝ) else 0)
    (A : Finset α) (B : Finset β) :
    (∑ i ∈ A, ∑ j ∈ B, M i j) ^ 2 ≤ (Fintype.card β : ℝ) * (A.card : ℝ) * (B.card : ℝ) := by
  calc
    (∑ i ∈ A, ∑ j ∈ B, M i j) ^ 2
      = (∑ j ∈ B, ∑ i ∈ A, M i j) ^ 2 := by rw [Finset.sum_comm]
    _ ≤ (B.card : ℝ) * ∑ j ∈ B, (∑ i ∈ A, M i j) ^ 2 :=
        sq_sum_le_card_mul_sum_sq_real B fun j ↦ ∑ i ∈ A, M i j
    _ ≤ (B.card : ℝ) * ∑ k : β, (∑ i ∈ A, M i k) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)
          (Nat.cast_nonneg _)
    _ = (B.card : ℝ) * ∑ i₁ ∈ A, ∑ i₂ ∈ A, ∑ k : β, M i₁ k * M i₂ k := by
        congr 1
        calc
          ∑ k : β, (∑ i ∈ A, M i k) ^ 2
            = ∑ k : β, ∑ i₁ ∈ A, ∑ i₂ ∈ A, M i₁ k * M i₂ k :=
                Finset.sum_congr rfl fun _ _ ↦ by
                  rw [sq, Finset.sum_mul]
                  exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
          _ = ∑ i₁ ∈ A, ∑ i₂ ∈ A, ∑ k : β, M i₁ k * M i₂ k := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = (B.card : ℝ) * ∑ i₁ ∈ A, ∑ i₂ ∈ A,
          (if i₁ = i₂ then (Fintype.card β : ℝ) else 0) := by
        congr 1
        exact Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ hM i₁ i₂
    _ = (Fintype.card β : ℝ) * (A.card : ℝ) * (B.card : ℝ) := by
        have hinner : ∀ i₁ ∈ A, (∑ i₂ ∈ A, if i₁ = i₂ then (Fintype.card β : ℝ) else 0) =
            (Fintype.card β : ℝ) := fun i₁ hi₁ ↦ by simp [hi₁]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
        ring

/-- Lindsey's lemma for column-orthogonal real matrices. -/
theorem lindsey_sq_le_of_colOrtho {α β : Type*} [Fintype α] [DecidableEq β] {M : α → β → ℝ}
    (hM : ∀ i j, ∑ k : α, M k i * M k j = if i = j then (Fintype.card α : ℝ) else 0)
    (A : Finset α) (B : Finset β) :
    (∑ i ∈ A, ∑ j ∈ B, M i j) ^ 2 ≤ (Fintype.card α : ℝ) * (A.card : ℝ) * (B.card : ℝ) := by
  rw [Finset.sum_comm]
  simpa only [mul_right_comm] using lindsey_sq_le_of_rowOrtho (M := fun j i ↦ M i j) hM B A

private lemma rowOrtho_of_isHadamard {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℝ}
    (hH : H.IsHadamard) (i j : n) :
    ∑ k : n, H i k * H j k = if i = j then (Fintype.card n : ℝ) else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using congr($hH.mul_conjTranspose i j)

private lemma abs_eq_one_of_isHadamard {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℝ}
    (hH : H.IsHadamard) (i j : n) : |H i j| = 1 := by
  rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem i j) with h | h <;> simp [h]

/-- Lindsey's discrepancy inequality for any real Hadamard matrix `H : Matrix n n ℝ`:
`(∑_{i ∈ A} ∑_{j ∈ B} H i j)² ≤ |n| · |A| · |B|`. -/
theorem lindsey_sq_le_of_isHadamard {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℝ}
    (hH : H.IsHadamard) (A B : Finset n) :
    (∑ i ∈ A, ∑ j ∈ B, H i j) ^ 2 ≤ (Fintype.card n : ℝ) * (A.card : ℝ) * (B.card : ℝ) :=
  lindsey_sq_le_of_rowOrtho (rowOrtho_of_isHadamard hH) A B

private lemma exists_pos_and_neg_of_sq_lt {α β : Type*} {M : α → β → ℝ}
    (habs : ∀ i j, |M i j| = 1) {A : Finset α} {B : Finset β}
    (hsq : (∑ i ∈ A, ∑ j ∈ B, M i j) ^ 2 < ((A.card : ℝ) * (B.card : ℝ)) ^ 2) :
    (∃ i ∈ A, ∃ j ∈ B, M i j = 1) ∧ (∃ i ∈ A, ∃ j ∈ B, M i j = -1) := by
  refine ⟨?_, ?_⟩
  · by_contra hno
    push Not at hno
    have hneg : ∀ i ∈ A, ∀ j ∈ B, M i j = -1 := fun i hi j hj ↦
      ((abs_eq zero_le_one).mp (habs i j)).resolve_left (hno i hi j hj)
    have hsum : ∑ i ∈ A, ∑ j ∈ B, M i j = -((A.card : ℝ) * (B.card : ℝ)) := by
      rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hneg i hi j hj]
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsum, neg_sq] at hsq
    exact lt_irrefl _ hsq
  · by_contra hno
    push Not at hno
    have hpos : ∀ i ∈ A, ∀ j ∈ B, M i j = 1 := fun i hi j hj ↦
      ((abs_eq zero_le_one).mp (habs i j)).resolve_right (hno i hi j hj)
    have hsum : ∑ i ∈ A, ∑ j ∈ B, M i j = (A.card : ℝ) * (B.card : ℝ) := by
      rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hpos i hi j hj]
      simp
    rw [hsum] at hsq
    exact lt_irrefl _ hsq

/-- Any `A × B` submatrix of a row-orthogonal `±1` matrix `M : α → β → ℝ` with
`Fintype.card β < A.card * B.card` contains both `+1` and `-1`. -/
theorem exists_pos_and_neg_of_rowOrtho {α β : Type*} [DecidableEq α] [Fintype β]
    {M : α → β → ℝ} (habs : ∀ i j, |M i j| = 1)
    (hM : ∀ i j, ∑ k : β, M i k * M j k = if i = j then (Fintype.card β : ℝ) else 0)
    {A : Finset α} {B : Finset β} (hAB : Fintype.card β < A.card * B.card) :
    (∃ i ∈ A, ∃ j ∈ B, M i j = 1) ∧ (∃ i ∈ A, ∃ j ∈ B, M i j = -1) := by
  have hle := lindsey_sq_le_of_rowOrtho hM A B
  have hpos : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) := by
    exact_mod_cast Nat.zero_lt_of_lt hAB
  have hlt_r : (Fintype.card β : ℝ) < (A.card : ℝ) * (B.card : ℝ) := by exact_mod_cast hAB
  exact exists_pos_and_neg_of_sq_lt habs (by nlinarith)

/-- Any `A × B` submatrix of a real Hadamard matrix `H : Matrix n n ℝ` with
`Fintype.card n < A.card * B.card` contains both `+1` and `-1` (without assuming `Disjoint A B` or
`A.card = B.card`). -/
theorem exists_pos_and_neg_of_isHadamard {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHadamard) {A B : Finset n}
    (hAB : Fintype.card n < A.card * B.card) :
    (∃ i ∈ A, ∃ j ∈ B, H i j = 1) ∧ (∃ i ∈ A, ∃ j ∈ B, H i j = -1) :=
  exists_pos_and_neg_of_rowOrtho (abs_eq_one_of_isHadamard hH) (rowOrtho_of_isHadamard hH) hAB

/-- **Alon--Pudlák--Rödl--Savický non-monochromatic submatrix lemma**: for any real Hadamard matrix
`H : Matrix n n ℝ` and disjoint subsets `A, B : Finset n` with `A.card = B.card` and
`√(Fintype.card n) < A.card`, the submatrix `H[A, B]` attains both `+1` and `-1`. -/
theorem exists_pos_and_neg_of_isHadamard_disjoint_sqrt_lt {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHadamard) {A B : Finset n} (hdisj : Disjoint A B)
    (hcard : A.card = B.card) (hsqrt : √(Fintype.card n : ℝ) < (A.card : ℝ)) :
    (∃ i ∈ A, ∃ j ∈ B, i ≠ j ∧ H i j = 1) ∧ (∃ i ∈ A, ∃ j ∈ B, i ≠ j ∧ H i j = -1) := by
  have hApos : 0 < (A.card : ℝ) := (Real.sqrt_nonneg _).trans_lt hsqrt
  have hsq : (Fintype.card n : ℝ) < (A.card : ℝ) ^ 2 := (Real.sqrt_lt' hApos).mp hsqrt
  have hAB : Fintype.card n < A.card * B.card := by
    have hr : (Fintype.card n : ℝ) < ((A.card * B.card : ℕ) : ℝ) := by simpa [hcard, sq] using hsq
    exact_mod_cast hr
  obtain ⟨⟨i₁, hi₁, j₁, hj₁, h1⟩, ⟨i₂, hi₂, j₂, hj₂, hm1⟩⟩ :=
    exists_pos_and_neg_of_isHadamard hH hAB
  exact ⟨⟨i₁, hi₁, j₁, hj₁, fun h ↦ Finset.disjoint_left.mp hdisj hi₁ (h ▸ hj₁), h1⟩,
    ⟨i₂, hi₂, j₂, hj₂, fun h ↦ Finset.disjoint_left.mp hdisj hi₂ (h ▸ hj₂), hm1⟩⟩

end Lindsey

section SylvesterWalsh

/-- Boolean Walsh--Hadamard entry `(-1) ^ ⟨i, j⟩₂` (`true` for `+1`, `false` for `-1`), defined by
recursive low-bit binary inner-product parity. -/
def walshEntry (i j : ℕ) : Bool :=
  if i = 0 ∨ j = 0 then true
  else xor (decide (i % 2 = 1 ∧ j % 2 = 1)) (walshEntry (i / 2) (j / 2))
termination_by i

/-- Left zero evaluation of `walshEntry`. -/
@[simp] theorem walshEntry_zero_left (j : ℕ) : walshEntry 0 j = true := by
  rw [walshEntry]; simp

/-- Right zero evaluation of `walshEntry`. -/
@[simp] theorem walshEntry_zero_right (i : ℕ) : walshEntry i 0 = true := by
  rw [walshEntry]; simp

/-- Low-bit recurrence for `walshEntry` on arbitrary natural numbers. -/
theorem walshEntry_step (i j : ℕ) :
    walshEntry i j = xor (decide (i % 2 = 1 ∧ j % 2 = 1)) (walshEntry (i / 2) (j / 2)) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · conv_lhs => rw [walshEntry]
      simp [hi.ne', hj.ne']

/-- Symmetry of `walshEntry`. -/
theorem walshEntry_symm (i j : ℕ) : walshEntry i j = walshEntry j i := by
  induction i using Nat.strongRecOn generalizing j with
  | ind i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · rw [walshEntry_step i j, walshEntry_step j i, ih (i / 2) (Nat.div_lt_self hi (by norm_num))]
      simp only [and_comm]

/-- The `2 ^ m × 2 ^ m` real Sylvester--Walsh matrix with `(i, j)`-entry `+1` when
`walshEntry i j = true` and `-1` when `walshEntry i j = false`. -/
@[expose] def walshMatrix (m : ℕ) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ :=
  Matrix.of fun i j ↦ if walshEntry i.val j.val then 1 else -1

/-- Entry lookup in `walshMatrix m`. -/
@[simp] theorem walshMatrix_apply (m : ℕ) (i j : Fin (2 ^ m)) :
    walshMatrix m i j = if walshEntry i.val j.val then 1 else -1 := rfl

private def finTwoMulEquiv (m : ℕ) : Fin 2 × Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)) where
  toFun p := ⟨2 * p.2.val + p.1.val, by
    have := p.1.isLt; have := p.2.isLt; rw [Nat.pow_succ']; omega⟩
  invFun k := (⟨k.val % 2, Nat.mod_lt _ (by norm_num)⟩,
    ⟨k.val / 2, by rw [Nat.div_lt_iff_lt_mul (by norm_num), ← Nat.pow_succ]; exact k.isLt⟩)
  left_inv p := by
    rcases p with ⟨a, b⟩
    have ha : a.val < 2 := a.isLt
    ext <;> dsimp <;> omega
  right_inv k := by
    ext; dsimp; omega

private lemma isHadamard_walshTwo :
    (Matrix.of (fun a b : Fin 2 ↦ if a = 1 ∧ b = 1 then (-1 : ℝ) else 1)).IsHadamard := by
  let H₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b ↦ if a = 1 ∧ b = 1 then -1 else 1
  have hentry : ∀ a b : Fin 2, H₂ a b ∈ unitary ℝ := fun a b ↦ by
    rw [Unitary.mem_iff_eq_one_or_eq_neg_one]
    dsimp [H₂]
    split_ifs <;> simp
  have hmul : H₂ * H₂ᴴ = (Fintype.card (Fin 2) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      (dsimp [H₂, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
       rw [Fin.sum_univ_two]; norm_num)
  have hcmul : H₂ᴴ * H₂ = (Fintype.card (Fin 2) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      (dsimp [H₂, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
       rw [Fin.sum_univ_two]; norm_num)
  exact ⟨hentry, hmul, hcmul⟩

/-- For every `m : ℕ`, `walshMatrix m` is a `2 ^ m × 2 ^ m` real Hadamard matrix. -/
theorem isHadamard_walshMatrix : ∀ m : ℕ, (walshMatrix m).IsHadamard
  | 0 => by
      refine ⟨fun i j ↦ ?_, ?_, ?_⟩
      · fin_cases i; fin_cases j; simp [walshMatrix]
      · ext i j; fin_cases i; fin_cases j; simp [walshMatrix, Matrix.mul_apply]
      · ext i j; fin_cases i; fin_cases j; simp [walshMatrix, Matrix.mul_apply]
  | m + 1 => by
      open scoped Kronecker in
      let H₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b ↦ if a = 1 ∧ b = 1 then -1 else 1
      have hk : (H₂ ⊗ₖ walshMatrix m).IsHadamard :=
        isHadamard_walshTwo.kronecker (isHadamard_walshMatrix m)
      have hre : (Matrix.reindex (finTwoMulEquiv m) (finTwoMulEquiv m)
          (H₂ ⊗ₖ walshMatrix m)).IsHadamard :=
        hk.reindex (finTwoMulEquiv m) (finTwoMulEquiv m)
      have heq : Matrix.reindex (finTwoMulEquiv m) (finTwoMulEquiv m)
          (H₂ ⊗ₖ walshMatrix m) = walshMatrix (m + 1) := by
        ext i j
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
          walshMatrix_apply, H₂, Matrix.of_apply]
        have hi1 : ((finTwoMulEquiv m).symm i).1 = 1 ↔ i.val % 2 = 1 := by
          simp [finTwoMulEquiv, Fin.ext_iff]
        have hj1 : ((finTwoMulEquiv m).symm j).1 = 1 ↔ j.val % 2 = 1 := by
          simp [finTwoMulEquiv, Fin.ext_iff]
        have hi2 : ((finTwoMulEquiv m).symm i).2.val = i.val / 2 := rfl
        have hj2 : ((finTwoMulEquiv m).symm j).2.val = j.val / 2 := rfl
        rw [walshEntry_step i.val j.val, hi2, hj2]
        by_cases hi : i.val % 2 = 1 <;> by_cases hj : j.val % 2 = 1 <;>
          cases walshEntry (i.val / 2) (j.val / 2) <;> simp [hi, hj, hi1, hj1]
      exact heq ▸ hre

/-- Every `A × B` submatrix of `walshMatrix m` with `2 ^ m < A.card * B.card` attains both
`walshEntry = true` (`+1`) and `walshEntry = false` (`-1`). -/
theorem walshEntry_nonmonochromatic_of_card_mul_gt (m : ℕ) {A B : Finset (Fin (2 ^ m))}
    (hAB : 2 ^ m < A.card * B.card) :
    (∃ i ∈ A, ∃ j ∈ B, walshEntry i.val j.val = true) ∧
      (∃ i ∈ A, ∃ j ∈ B, walshEntry i.val j.val = false) := by
  obtain ⟨⟨i₁, hi₁, j₁, hj₁, h1⟩, ⟨i₂, hi₂, j₂, hj₂, hm1⟩⟩ :=
    exists_pos_and_neg_of_isHadamard (isHadamard_walshMatrix m) (by simpa using hAB)
  refine ⟨⟨i₁, hi₁, j₁, hj₁, ?_⟩, ⟨i₂, hi₂, j₂, hj₂, ?_⟩⟩
  · rw [walshMatrix_apply] at h1
    cases hb : walshEntry i₁.val j₁.val
    · rw [hb] at h1; norm_num at h1
    · rfl
  · rw [walshMatrix_apply] at hm1
    cases hb : walshEntry i₂.val j₂.val
    · rfl
    · rw [hb] at hm1; norm_num at hm1

end SylvesterWalsh

section Constructibility

private def bitsParity : List Bool → List Bool → Bool
  | [], _ => true
  | _, [] => true
  | a :: as, b :: bs => xor (a && b) (bitsParity as bs)

private lemma bits_of_pos {n : ℕ} (hn : 0 < n) :
    n.bits = decide (n % 2 = 1) :: (n / 2).bits := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : 0 < m := by omega
    have hdiv : 2 * m / 2 = m := by omega
    have hmod : decide (2 * m % 2 = 1) = false := decide_eq_false (by omega)
    rw [hdiv, hmod]
    exact Nat.bit0_bits m hm.ne'
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    have hmod : decide ((2 * m + 1) % 2 = 1) = true := decide_eq_true (by omega)
    rw [hdiv, hmod]
    exact Nat.bit1_bits m

private lemma walshEntry_eq_bitsParity (i j : ℕ) :
    walshEntry i j = bitsParity i.bits j.bits := by
  induction i using Nat.strongRecOn generalizing j with
  | ind i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have hz : (0 : ℕ).bits = [] := rfl
      rw [walshEntry_zero_left, hz, bitsParity]
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · have hz : (0 : ℕ).bits = [] := rfl
        rw [walshEntry_zero_right, hz]
        cases i.bits <;> rfl
      · rw [walshEntry_step, ih (i / 2) (Nat.div_lt_self hi (by norm_num)) (j / 2),
          bits_of_pos hi, bits_of_pos hj, bitsParity, Bool.decide_and]

private lemma bitsParity_eq_foldl (as bs : List Bool) (k : ℕ) (hk : as.length ≤ k) :
    bitsParity as bs =
      (List.range k).foldl (fun acc r ↦ xor acc (as.getD r false && bs.getD r false)) true := by
  have hgen : ∀ (m : ℕ) (xs ys : List Bool) (init : Bool), xs.length ≤ m →
      (List.range m).foldl (fun acc r ↦ xor acc (xs.getD r false && ys.getD r false)) init =
        xor init (!bitsParity xs ys) := by
    intro m
    induction m with
    | zero =>
      intro xs ys init hxs
      cases xs with
      | nil => cases init <;> rfl
      | cons _ _ => simp at hxs
    | succ m ih =>
      intro xs ys init hxs
      rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      cases xs with
      | nil =>
        have hnil : ∀ l : List ℕ, ∀ b : Bool,
            l.foldl (fun acc r ↦ xor acc (false && ys.getD (r + 1) false)) b = b := by
          intro l; induction l with
          | nil => intro b; rfl
          | cons _ t iht =>
            intro b
            have hxb : xor b false = b := by cases b <;> rfl
            rw [List.foldl_cons, Bool.false_and, hxb]
            exact iht b
        have hxi : xor init false = init := by cases init <;> rfl
        rw [List.getD_nil, Bool.false_and, hxi]
        have hstep : (List.range m).foldl
            (fun acc r ↦ xor acc ([].getD (r + 1) false && ys.getD (r + 1) false)) init = init := by
          simpa only [List.getD_nil] using hnil (List.range m) init
        rw [hstep]
        cases init <;> rfl
      | cons x xt =>
        cases ys with
        | nil =>
          have hnil : ∀ l : List ℕ, ∀ b : Bool,
              l.foldl (fun acc r ↦ xor acc (xt.getD r false && false)) b = b := by
            intro l; induction l with
            | nil => intro b; rfl
            | cons _ t iht =>
              intro b
              have hxb : xor b false = b := by cases b <;> rfl
              rw [List.foldl_cons, Bool.and_false, hxb]
              exact iht b
          have hxi : xor init false = init := by cases init <;> rfl
          rw [List.getD_nil, Bool.and_false, hxi]
          have hstep : (List.range m).foldl
              (fun acc r ↦ xor acc ((x :: xt).getD (r + 1) false && [].getD (r + 1) false)) init =
              init := by
            simpa only [List.getD_cons_succ, List.getD_nil] using hnil (List.range m) init
          rw [hstep]
          cases init <;> rfl
        | cons y yt =>
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          rw [ih xt yt (xor init (x && y)) (by simpa using hxs), bitsParity]
          cases init <;> cases x <;> cases y <;> cases bitsParity xt yt <;> rfl
  rw [hgen k as bs true hk]
  cases bitsParity as bs <;> rfl

/-- Binary inner-product parity `walshEntry` is computable in polynomial time on multi-stack Turing
machines even for binary-encoded inputs `(i, j)`. -/
theorem computableInPolyTime_walshEntry :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBool
      (fun p : ℕ × ℕ ↦ walshEntry p.1 p.2) := by
  let ea := encodeProdList encodeBinaryNat encodeBinaryNat
  have hbits1 : ComputableInPolyTime ea (id : List Bool → List Bool) (fun p : ℕ × ℕ ↦ p.1.bits) :=
    ((computableInPolyTime_fst encodeBinaryNat encodeBinaryNat).comp
      (computableInPolyTime_encode_raw encodeBinaryNat)).of_eq fun p ↦ encodeBinaryNat_def p.1
  have hbits2 : ComputableInPolyTime ea (id : List Bool → List Bool) (fun p : ℕ × ℕ ↦ p.2.bits) :=
    ((computableInPolyTime_snd encodeBinaryNat encodeBinaryNat).comp
      (computableInPolyTime_encode_raw encodeBinaryNat)).of_eq fun p ↦ encodeBinaryNat_def p.2
  have hlen : ComputableInPolyTime ea unaryUnit (fun p : ℕ × ℕ ↦ p.1.bits.length) :=
    hbits1.comp (computableInPolyTime_length (id : List Bool → List Bool))
  let step : ((ℕ × ℕ) × ℕ) × List Bool → List Bool :=
    fun q ↦ [xor (q.2.headD true) (q.1.1.1.bits.getD q.1.2 false && q.1.1.2.bits.getD q.1.2 false)]
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step := by
    let eS := encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
    have hq1 : ComputableInPolyTime eS (encodeProdList ea unaryUnit) Prod.fst :=
      computableInPolyTime_fst _ _
    have hp : ComputableInPolyTime eS ea (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦ q.1.1) :=
      hq1.comp (computableInPolyTime_fst _ _)
    have hr : ComputableInPolyTime eS unaryUnit (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦ q.1.2) :=
      hq1.comp (computableInPolyTime_snd _ _)
    have hs : ComputableInPolyTime eS (id : List Bool → List Bool) Prod.snd :=
      computableInPolyTime_snd _ _
    have hacc : ComputableInPolyTime eS encodeBool (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦
        q.2.headD false) :=
      hs.comp computableInPolyTime_list_headD
    have hb1 : ComputableInPolyTime eS encodeBool (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦
        q.1.1.1.bits.getD q.1.2 false) :=
      polyTime_list_getD (hp.comp hbits1) hr
    have hb2 : ComputableInPolyTime eS encodeBool (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦
        q.1.1.2.bits.getD q.1.2 false) :=
      polyTime_list_getD (hp.comp hbits2) hr
    have hhead_true : ComputableInPolyTime eS encodeBool (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦
        q.2.headD true) :=
      ComputableInPolyTime.ite
        (polyTime_eq (hs.comp (computableInPolyTime_length (id : List Bool → List Bool)))
          (computableInPolyTime_const _ _ 0))
        (computableInPolyTime_const _ _ true) hacc |>.of_eq fun q ↦ by
          rcases q with ⟨_, _ | _⟩ <;> simp
    have hxor : ComputableInPolyTime eS encodeBool (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦
        xor (q.2.headD true) (q.1.1.1.bits.getD q.1.2 false && q.1.1.2.bits.getD q.1.2 false)) :=
      (hhead_true.beq_bool (hb1.and hb2)).not.of_eq fun q ↦ by
        cases q.2.headD true <;> cases q.1.1.1.bits.getD q.1.2 false <;>
          cases q.1.1.2.bits.getD q.1.2 false <;> rfl
    exact hxor.comp computableInPolyTime_list_encodeBool_to_list
  have hinv : ∀ (p : ℕ × ℕ) (k : ℕ), iterUnary step (fun _ ↦ [true]) p k =
      [(List.range k).foldl
        (fun acc r ↦ xor acc (p.1.bits.getD r false && p.2.bits.getD r false)) true] := by
    intro p k
    induction k with
    | zero => simp [iterUnary_zero]
    | succ k ih =>
      rw [iterUnary_succ, ih, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl
  have hiter := hlen.iterate_unary (computableInPolyTime_const _ _ [true]) hstep
    (Polynomial.C 1) fun p j _ ↦ by rw [hinv p j]; simp
  exact (hiter.comp computableInPolyTime_list_headD).of_eq fun p ↦ by
    dsimp only [Function.comp_apply]
    rw [hinv p p.1.bits.length, List.headD_cons, walshEntry_eq_bitsParity,
      bitsParity_eq_foldl p.1.bits p.2.bits p.1.bits.length le_rfl]

private lemma length_bits_le_self (n : ℕ) : n.bits.length ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [bits_of_pos hn, List.length_cons]
      have hsub := ih (n / 2) (Nat.div_lt_self hn (by norm_num))
      omega

private theorem computableInPolyTime_unary_to_binary :
    ComputableInPolyTime unaryUnit encodeBinaryNat id := by
  let step : (ℕ × ℕ) × List Bool → List Bool := fun q ↦ encodeBinaryNat (evalBits q.2 + 1)
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step := by
    let eS := encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool)
    have hs : ComputableInPolyTime eS encodeBinaryNat (fun q : (ℕ × ℕ) × List Bool ↦
        evalBits q.2) :=
      computableInPolyTime_of_raw
        ((computableInPolyTime_snd _ _).comp computableInPolyTime_normBits)
        (fun q ↦ normBits_eq_encodeBinaryNat q.2)
    have hadd : ComputableInPolyTime eS encodeBinaryNat
        (fun q : (ℕ × ℕ) × List Bool ↦ evalBits q.2 + 1) :=
      (hs.prodMk (computableInPolyTime_const _ _ 1)).comp computableInPolyTime_add_binNat
    exact hadd.comp (computableInPolyTime_encode_raw encodeBinaryNat)
  have hinv : ∀ n k : ℕ, iterUnary step (fun _ ↦ []) n k = encodeBinaryNat k := by
    intro n k
    induction k with
    | zero => simp [iterUnary_zero]
    | succ k ih =>
      rw [iterUnary_succ, ih]
      simp [step]
  have hiter := (computableInPolyTime_id unaryUnit).iterate_unary
    (computableInPolyTime_const _ _ []) hstep Polynomial.X fun n j hj ↦ by
      rw [hinv n j, Polynomial.eval_X, length_unaryUnit, encodeBinaryNat_def]
      exact (length_bits_le_self j).trans hj
  exact computableInPolyTime_of_raw hiter fun n ↦ hinv n n

/-- Compositional rule for `walshEntry` on unary-encoded indices. -/
theorem computableInPolyTime_walshEntry_unary {α αΓ : Type} {ea : α → List αΓ}
    {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ walshEntry (f x) (g x)) :=
  ((hf.comp computableInPolyTime_unary_to_binary).prodMk
    (hg.comp computableInPolyTime_unary_to_binary)).comp computableInPolyTime_walshEntry

/-- Flattened row-major `N × N` Boolean Walsh--Hadamard table listing `walshEntry i j` for
`0 ≤ i, j < N`. -/
@[expose] def walshTableBool (N : ℕ) : List Bool :=
  (List.range N).flatMap fun i ↦ (List.range N).map fun j ↦ walshEntry i j

/-- Length of `walshTableBool N` is `N * N`. -/
@[simp] theorem length_walshTableBool (N : ℕ) : (walshTableBool N).length = N * N := by
  simp [walshTableBool]

/-- Indexed lookup in `walshTableBool N` at row `i < N` and column `j < N` equals
`walshEntry i j`. -/
theorem walshTableBool_getD {N i j : ℕ} (hi : i < N) (hj : j < N) :
    (walshTableBool N).getD (i * N + j) false = walshEntry i j := by
  have haux : ∀ a : ℕ, i < a →
      ((List.range a).flatMap fun r ↦ (List.range N).map fun c ↦ walshEntry r c).getD
        (i * N + j) false = walshEntry i j := by
    intro a ha
    induction a with
    | zero => omega
    | succ a ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hlen : ((List.range a).flatMap fun r ↦
          (List.range N).map fun c ↦ walshEntry r c).length = a * N := by
        simp
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ha) with hlt | heq
      · have hidx : i * N + j < a * N := by
          calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
            _ = (i + 1) * N := (Nat.succ_mul i N).symm
            _ ≤ a * N := Nat.mul_le_mul_right N hlt
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen ▸ hidx),
          ← List.getD_eq_getElem?_getD]
        exact ih hlt
      · subst heq
        have hge : i * N ≤ i * N + j := Nat.le_add_right _ _
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (hlen ▸ hge), hlen,
          Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range hj, Option.map_some,
          Option.getD_some]
  exact haux N hi

/-- At `N = 2 ^ m`, entry `i * 2 ^ m + j` of `walshTableBool (2 ^ m)` encodes `walshMatrix m i j`
(`true` for `+1`, `false` for `-1`). -/
theorem walshMatrix_eq_ite_walshTableBool (m : ℕ) (i j : Fin (2 ^ m)) :
    walshMatrix m i j =
      if (walshTableBool (2 ^ m)).getD (i.val * 2 ^ m + j.val) false then 1 else -1 := by
  rw [walshTableBool_getD i.isLt j.isLt, walshMatrix_apply]

/-- Uniform multi-stack polynomial-time constructibility of `walshTableBool`: on input `N` in unary,
a deterministic Turing machine outputs the full flattened `N × N` Walsh--Hadamard table in time
polynomial in `N`. -/
theorem computableInPolyTime_walshTableBool :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) walshTableBool := by
  have hrow : ComputableInPolyTime (encodeProdList unaryUnit unaryUnit)
      (id : List Bool → List Bool)
      (fun p : ℕ × ℕ ↦ (List.range p.1).map fun j ↦ walshEntry p.2 j) :=
    (computableInPolyTime_fst unaryUnit unaryUnit).build_bool_list
      (computableInPolyTime_walshEntry_unary
        ((computableInPolyTime_fst _ _).comp (computableInPolyTime_snd unaryUnit unaryUnit))
        (computableInPolyTime_snd _ _))
  exact (computableInPolyTime_id unaryUnit).build_flatMap_bool hrow

section TwoPowTM

open Turing StateTransition

private abbrev TwoPowΓ {K : Type} (Γ : K → Type) : K ⊕ Bool → Type
  | .inl k => Γ k
  | .inr _ => Unit

private def liftStmtToLeft {K Λ σ : Type} {Γ : K → Type} :
    TM2.Stmt Γ Λ σ → TM2.Stmt (TwoPowΓ Γ) (Λ ⊕ Fin 4) (σ × Bool)
  | .push k f q => .push (Sum.inl k) (fun s ↦ f s.1) (liftStmtToLeft q)
  | .peek k f q => .peek (Sum.inl k) (fun s o ↦ (f s.1 o, s.2)) (liftStmtToLeft q)
  | .pop k f q => .pop (Sum.inl k) (fun s o ↦ (f s.1 o, s.2)) (liftStmtToLeft q)
  | .load f q => .load (fun s ↦ (f s.1, s.2)) (liftStmtToLeft q)
  | .branch f q₁ q₂ => .branch (fun s ↦ f s.1) (liftStmtToLeft q₁) (liftStmtToLeft q₂)
  | .goto f => .goto (fun s ↦ Sum.inl (f s.1))
  | .halt => .halt

private def liftCfgToLeft {K Λ σ : Type} {Γ : K → Type} (c : TM2.Cfg Γ Λ σ) :
    TM2.Cfg (TwoPowΓ Γ) (Λ ⊕ Fin 4) (σ × Bool) where
  l := c.l.map Sum.inl
  var := (c.var, false)
  stk
    | .inl k => c.stk k
    | .inr _ => []

private lemma stepAux_liftStmtToLeft {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (s : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    let liftS : ∀ k : K ⊕ Bool, List (TwoPowΓ Γ k) := fun | .inl k => S k | .inr _ => []
    TM2.stepAux (liftStmtToLeft s) (v, false) liftS =
      liftCfgToLeft (TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push k f q ih =>
    simp only [liftStmtToLeft, TM2.stepAux]
    rw [← ih v (Function.update S k (f v :: S k))]
    congr 1
    funext x
    rcases x with k' | b
    · by_cases hk : k' = k
      · subst hk; simp [Function.update]
      · simp [Function.update, hk]
    · simp [Function.update]
  | peek k f q ih =>
    simpa [liftStmtToLeft, TM2.stepAux, liftCfgToLeft] using ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [liftStmtToLeft, TM2.stepAux]
    rw [← ih (f v (S k).head?) (Function.update S k (S k).tail)]
    congr 1
    funext x
    rcases x with k' | b
    · by_cases hk : k' = k
      · subst hk; simp [Function.update]
      · simp [Function.update, hk]
    · simp [Function.update]
  | load f q ih =>
    simpa [liftStmtToLeft, TM2.stepAux, liftCfgToLeft] using ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmtToLeft, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f =>
    simp [liftStmtToLeft, TM2.stepAux, liftCfgToLeft]
  | halt =>
    simp [liftStmtToLeft, TM2.stepAux, liftCfgToLeft]

private lemma iterate_liftStmtToLeft {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (p : Λ → TM2.Stmt Γ Λ σ)
    (p' : Λ ⊕ Fin 4 → TM2.Stmt (TwoPowΓ Γ) (Λ ⊕ Fin 4) (σ × Bool))
    (hp : ∀ l, p' (Sum.inl l) = liftStmtToLeft (p l)) (n : ℕ) (c : TM2.Cfg Γ Λ σ) :
    (flip bind (TM2.step p'))^[n] (some (liftCfgToLeft c)) =
      ((flip bind (TM2.step p))^[n] (some c)).map liftCfgToLeft := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    change (flip bind (TM2.step p'))^[n] (TM2.step p' (liftCfgToLeft c)) =
      ((flip bind (TM2.step p))^[n] (TM2.step p c)).map liftCfgToLeft
    rcases c with ⟨_ | l, v, S⟩
    · have h1 : TM2.step p ⟨none, v, S⟩ = none := rfl
      have h2 : TM2.step p' (liftCfgToLeft ⟨none, v, S⟩) = none := rfl
      rw [h1, h2]
      clear ih
      induction n with
      | zero => rfl
      | succ n ihn =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        exact ihn
    · have hstep : TM2.step p' (liftCfgToLeft ⟨some l, v, S⟩) =
          some (liftCfgToLeft (TM2.stepAux (p l) v S)) := by
        simp only [TM2.step, liftCfgToLeft, Option.map_some, hp]
        exact congrArg some (stepAux_liftStmtToLeft (p l) v S)
      have hstep0 : TM2.step p ⟨some l, v, S⟩ = some (TM2.stepAux (p l) v S) := rfl
      rw [hstep, hstep0]
      exact ih _

private lemma eval_poly_le_const_mul_two_pow (p : Polynomial ℕ) :
    ∃ C D : ℕ, ∀ m : ℕ, p.eval (2 ^ m) ≤ C * 2 ^ (D * m) := by
  induction p using Polynomial.induction_on' with
  | add r s ihr ihs =>
    obtain ⟨C₁, D₁, h₁⟩ := ihr
    obtain ⟨C₂, D₂, h₂⟩ := ihs
    refine ⟨C₁ + C₂, max D₁ D₂, fun m ↦ ?_⟩
    rw [Polynomial.eval_add, Nat.add_mul]
    have hm1 : 2 ^ (D₁ * m) ≤ 2 ^ (max D₁ D₂ * m) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right m (le_max_left _ _))
    have hm2 : 2 ^ (D₂ * m) ≤ 2 ^ (max D₁ D₂ * m) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right m (le_max_right _ _))
    exact Nat.add_le_add ((h₁ m).trans (Nat.mul_le_mul_left C₁ hm1))
      ((h₂ m).trans (Nat.mul_le_mul_left C₂ hm2))
  | monomial k c =>
    refine ⟨c, k, fun m ↦ ?_⟩
    simp only [Polynomial.eval_monomial, ← Nat.pow_mul, Nat.mul_comm k m, le_rfl]

private noncomputable def twoPowComposeTM (h₂ : TM2ComputableInPolyTime unaryUnit
    (id : List Bool → List Bool) walshTableBool) :
    TM2ComputableInTime unaryUnit (id : List Bool → List Bool)
      (fun m ↦ walshTableBool (2 ^ m)) := by
  let _ := h₂.tm.kDecidableEq
  let _ := h₂.tm.kFin
  let _ := h₂.tm.ΛFin
  let _ := h₂.tm.σFin
  let _ := h₂.tm.Γk₀Fin
  let u₀ : h₂.tm.Γ h₂.tm.k₀ := h₂.inputAlphabet.symm ()
  let K' := h₂.tm.K ⊕ Bool
  let Γ' : K' → Type := TwoPowΓ h₂.tm.Γ
  let Λ' := h₂.tm.Λ ⊕ Fin 4
  let σ' := h₂.tm.σ × Bool
  let v₀ : σ' := (h₂.tm.initialState, false)
  let prog : Λ' → TM2.Stmt Γ' Λ' σ' := fun
    | .inl l => liftStmtToLeft (h₂.tm.m l)
    | .inr 0 => .push (Sum.inl h₂.tm.k₀) (fun _ ↦ u₀) (.goto fun _ ↦ Sum.inr 1)
    | .inr 1 => .pop (Sum.inr false) (fun s o ↦ (s.1, o.isSome))
        (.branch (fun s ↦ s.2)
          (.load (fun s ↦ (s.1, false)) (.goto fun _ ↦ Sum.inr 2))
          (.load (fun s ↦ (s.1, false)) (.goto fun _ ↦ Sum.inl h₂.tm.main)))
    | .inr 2 => .pop (Sum.inl h₂.tm.k₀) (fun s o ↦ (s.1, o.isSome))
        (.branch (fun s ↦ s.2)
          (.push (Sum.inr true) (fun _ ↦ ())
            (.push (Sum.inr true) (fun _ ↦ ())
              (.load (fun s ↦ (s.1, false)) (.goto fun _ ↦ Sum.inr 2))))
          (.load (fun s ↦ (s.1, false)) (.goto fun _ ↦ Sum.inr 3)))
    | .inr 3 => .pop (Sum.inr true) (fun s o ↦ (s.1, o.isSome))
        (.branch (fun s ↦ s.2)
          (.push (Sum.inl h₂.tm.k₀) (fun _ ↦ u₀)
            (.load (fun s ↦ (s.1, false)) (.goto fun _ ↦ Sum.inr 3)))
          (.load (fun s ↦ (s.1, false)) (.goto fun _ ↦ Sum.inr 1)))
  let tm' : FinTM2 :=
    { K := K', k₀ := Sum.inr false, k₁ := Sum.inl h₂.tm.k₁, Γ := Γ', Λ := Λ',
      main := Sum.inr 0, σ := σ', initialState := v₀,
      Γk₀Fin := inferInstanceAs (Fintype Unit), m := prog }
  let mkCfg (l : Option Λ') (inS : List Unit) (k0S : List (h₂.tm.Γ h₂.tm.k₀)) (scrS : List Unit) :
      TM2.Cfg Γ' Λ' σ' :=
    { l := l, var := v₀,
      stk := fun
        | .inl k => if hk : k = h₂.tm.k₀ then hk ▸ k0S else []
        | .inr false => inS
        | .inr true => scrS }
  have hcfg_ext : ∀ {c₁ c₂ : TM2.Cfg Γ' Λ' σ'},
      c₁.l = c₂.l → c₁.var = c₂.var → (∀ k, c₁.stk k = c₂.stk k) → c₁ = c₂ := by
    intro c₁ c₂ hl hv hs; cases c₁; cases c₂; simp only [TM2.Cfg.mk.injEq] at *
    exact ⟨hl, hv, funext hs⟩
  have hstep_dbl : ∀ (inS : List Unit) (a b : ℕ),
      (flip bind (TM2.step prog))^[a + 1]
        (some (mkCfg (some (Sum.inr 2)) inS (List.replicate a u₀) (List.replicate b ()))) =
        some (mkCfg (some (Sum.inr 3)) inS [] (List.replicate (b + 2 * a) ())) := by
    intro inS a
    induction a with
    | zero =>
      intro b
      change TM2.step prog (mkCfg (some (Sum.inr 2)) inS [] (List.replicate b ())) =
        some (mkCfg (some (Sum.inr 3)) inS [] (List.replicate (b + 2 * 0) ()))
      dsimp only [TM2.step, mkCfg, prog, TM2.stepAux]
      simp only [↓reduceDIte, List.head?_nil, Option.isSome_none, Bool.cond_false]
      refine congrArg some (hcfg_ext rfl rfl fun k ↦ ?_)
      dsimp only
      rcases k with k | (false | true)
      · by_cases hk : k = h₂.tm.k₀
        · subst hk; rw [Function.update_self]; simp
        · rw [Function.update_of_ne (fun h ↦ hk (Sum.inl.inj h))]
      · rw [Function.update_of_ne (by simp)]
      · rw [Function.update_of_ne (by simp)]; simp
    | succ a ih =>
      intro b
      rw [Nat.add_right_comm, Function.iterate_succ_apply]
      have h1 : TM2.step prog
          (mkCfg (some (Sum.inr 2)) inS (List.replicate (a + 1) u₀) (List.replicate b ())) =
          some (mkCfg (some (Sum.inr 2)) inS (List.replicate a u₀)
            (List.replicate (b + 2) ())) := by
        dsimp only [TM2.step, mkCfg, prog, TM2.stepAux]
        simp only [↓reduceDIte, List.replicate_succ, List.head?_cons, Option.isSome_some,
          Bool.cond_true]
        refine congrArg some (hcfg_ext rfl rfl fun k ↦ ?_)
        dsimp only
        rcases k with k | (false | true)
        · by_cases hk : k = h₂.tm.k₀
          · subst hk
            rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp),
              Function.update_self]
            simp
          · rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp),
              Function.update_of_ne (fun h ↦ hk (Sum.inl.inj h))]
            simp [hk]
        · rw [Function.update_of_ne (fun h ↦ by cases h),
          Function.update_of_ne (fun h ↦ by cases h),
            Function.update_of_ne (by simp)]
        · rw [Function.update_self, Function.update_self, Function.update_of_ne (by simp)]
      have h1' : flip bind (TM2.step prog)
          (some (mkCfg (some (Sum.inr 2)) inS (List.replicate (a + 1) u₀) (List.replicate b ()))) =
          some (mkCfg (some (Sum.inr 2)) inS (List.replicate a u₀)
            (List.replicate (b + 2) ())) := h1
      rw [h1']
      have h2 := ih (b + 2)
      rwa [show b + 2 + 2 * a = b + 2 * (a + 1) by omega] at h2
  have hstep_back : ∀ (inS : List Unit) (a b : ℕ),
      (flip bind (TM2.step prog))^[a + 1]
        (some (mkCfg (some (Sum.inr 3)) inS (List.replicate b u₀) (List.replicate a ()))) =
        some (mkCfg (some (Sum.inr 1)) inS (List.replicate (b + a) u₀) []) := by
    intro inS a
    induction a with
    | zero =>
      intro b
      change TM2.step prog (mkCfg (some (Sum.inr 3)) inS (List.replicate b u₀) []) =
        some (mkCfg (some (Sum.inr 1)) inS (List.replicate (b + 0) u₀) [])
      dsimp only [TM2.step, mkCfg, prog, TM2.stepAux, List.head?_nil, Option.isSome_none,
        Bool.cond_false]
      refine congrArg some (hcfg_ext rfl rfl fun k ↦ ?_)
      dsimp only
      rcases k with k | (false | true)
      · rw [Function.update_of_ne (by simp)]; simp
      · rw [Function.update_of_ne (fun h ↦ by cases h)]
      · rw [Function.update_self]; rfl
    | succ a ih =>
      intro b
      rw [Nat.add_right_comm, Function.iterate_succ_apply]
      have h1 : TM2.step prog
          (mkCfg (some (Sum.inr 3)) inS (List.replicate b u₀) (List.replicate (a + 1) ())) =
          some (mkCfg (some (Sum.inr 3)) inS (List.replicate (b + 1) u₀)
            (List.replicate a ())) := by
        dsimp only [TM2.step, mkCfg, prog, TM2.stepAux]
        simp only [List.replicate_succ, List.head?_cons, Option.isSome_some, Bool.cond_true]
        refine congrArg some (hcfg_ext rfl rfl fun k ↦ ?_)
        dsimp only
        rcases k with k | (false | true)
        · by_cases hk : k = h₂.tm.k₀
          · subst hk
            rw [Function.update_self, Function.update_of_ne (by simp)]
            simp
          · rw [Function.update_of_ne (fun h ↦ hk (Sum.inl.inj h)),
              Function.update_of_ne (by simp)]
            simp [hk]
        · rw [Function.update_of_ne (by simp), Function.update_of_ne (fun h ↦ by cases h)]
        · rw [Function.update_of_ne (by simp), Function.update_self]
          rfl
      have h1' : flip bind (TM2.step prog)
          (some (mkCfg (some (Sum.inr 3)) inS (List.replicate b u₀) (List.replicate (a + 1) ()))) =
          some (mkCfg (some (Sum.inr 3)) inS (List.replicate (b + 1) u₀)
            (List.replicate a ())) := h1
      rw [h1']
      have h2 := ih (b + 1)
      rwa [show b + 1 + a = b + (a + 1) by omega] at h2
  have hloop : ∀ (r a : ℕ),
      (flip bind (TM2.step prog))^[3 * a * (2 ^ r - 1) + 3 * r]
        (some (mkCfg (some (Sum.inr 1)) (List.replicate r ()) (List.replicate a u₀) [])) =
        some (mkCfg (some (Sum.inr 1)) [] (List.replicate (a * 2 ^ r) u₀) []) := by
    intro r
    induction r with
    | zero =>
      intro a
      simp
    | succ r ih =>
      intro a
      have hpop : TM2.step prog
          (mkCfg (some (Sum.inr 1)) (List.replicate (r + 1) ()) (List.replicate a u₀) []) =
          some (mkCfg (some (Sum.inr 2)) (List.replicate r ()) (List.replicate a u₀) []) := by
        dsimp only [TM2.step, mkCfg, prog, TM2.stepAux]
        simp only [List.replicate_succ, List.head?_cons, Option.isSome_some, Bool.cond_true]
        refine congrArg some (hcfg_ext rfl rfl fun k ↦ ?_)
        dsimp only
        rcases k with k | (false | true)
        · rw [Function.update_of_ne (by simp)]
        · rw [Function.update_self]; rfl
        · rw [Function.update_of_ne (fun h ↦ by cases h)]
      have hd := hstep_dbl (List.replicate r ()) a 0
      simp only [List.replicate_zero, Nat.zero_add] at hd
      have hb := hstep_back (List.replicate r ()) (2 * a) 0
      simp only [List.replicate_zero, Nat.zero_add] at hb
      have hsteps : 3 * a * (2 ^ (r + 1) - 1) + 3 * (r + 1) =
          (((3 * (2 * a) * (2 ^ r - 1) + 3 * r) + (2 * a + 1)) + (a + 1)) + 1 := by
        have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := Nat.pow_succ'
        rw [hpow]
        zify [hpos, show 1 ≤ 2 * 2 ^ r by omega]
        ring
      have hpop' : flip bind (TM2.step prog)
          (some (mkCfg (some (Sum.inr 1)) (List.replicate (r + 1) ()) (List.replicate a u₀) [])) =
          some (mkCfg (some (Sum.inr 2)) (List.replicate r ()) (List.replicate a u₀) []) := hpop
      rw [hsteps, Function.iterate_succ_apply, hpop', Function.iterate_add_apply, hd,
        Function.iterate_add_apply, hb]
      simpa only [Nat.pow_succ', Nat.mul_assoc, Nat.mul_left_comm] using ih (2 * a)
  refine
    { tm := tm'
      inputAlphabet := Equiv.refl Unit
      outputAlphabet := h₂.outputAlphabet
      time := fun m ↦ 3 * 2 ^ m + 3 * m + 2 + h₂.time.eval (2 ^ m)
      outputsFun := fun m ↦ ?_ }
  have hinit_eq : initList tm' (List.map (Equiv.refl Unit).invFun (unaryUnit m)) =
      mkCfg (some (Sum.inr 0)) (List.replicate m ()) [] [] := by
    refine hcfg_ext rfl rfl fun k ↦ ?_
    rcases k with k | (false | true)
    · dsimp only [initList, tm', mkCfg]
      simp only [reduceCtorEq, ↓reduceDIte]
      split_ifs with hk
      · subst hk; rfl
      · rfl
    · dsimp only [initList, tm', mkCfg]
      simp only [↓reduceDIte, unaryUnit_def]
      exact List.map_id _
    · dsimp only [initList, tm', mkCfg]
      rw [dite_eq_right (fun h ↦ by cases h)]
  have h0 : TM2.step prog (mkCfg (some (Sum.inr 0)) (List.replicate m ()) [] []) =
      some (mkCfg (some (Sum.inr 1)) (List.replicate m ()) (List.replicate 1 u₀) []) := by
    dsimp only [TM2.step, mkCfg, prog, TM2.stepAux]
    refine congrArg some (hcfg_ext rfl rfl fun k ↦ ?_)
    dsimp only
    rcases k with k | (false | true)
    · by_cases hk : k = h₂.tm.k₀
      · subst hk
        rw [Function.update_self]; simp
      · rw [Function.update_of_ne (fun h ↦ hk (Sum.inl.inj h))]; simp [hk]
    · rw [Function.update_of_ne (by simp)]
    · rw [Function.update_of_ne (by simp)]
  have hloop_m := hloop m 1
  simp only [Nat.one_mul, Nat.mul_one] at hloop_m
  have hend_loop : TM2.step prog
      (mkCfg (some (Sum.inr 1)) [] (List.replicate (2 ^ m) u₀) []) =
      some (liftCfgToLeft (initList h₂.tm
        (List.map h₂.inputAlphabet.invFun (unaryUnit (2 ^ m))))) := by
    dsimp only [TM2.step, mkCfg, prog, TM2.stepAux, List.head?_nil, Option.isSome_none,
      Bool.cond_false]
    refine congrArg some (hcfg_ext rfl rfl fun k ↦ ?_)
    dsimp only
    rcases k with k | (false | true)
    · by_cases hk : k = h₂.tm.k₀
      · subst hk
        rw [Function.update_of_ne (by simp)]
        simp [liftCfgToLeft, initList, unaryUnit_def, u₀]
      · rw [Function.update_of_ne (by simp)]
        simp [liftCfgToLeft, initList, hk]
    · rw [Function.update_self]; rfl
    · rw [Function.update_of_ne (fun h ↦ by cases h)]; rfl
  have hout₂ := h₂.outputsFun (2 ^ m)
  have hrun₂ := iterate_liftStmtToLeft h₂.tm.m prog (fun _ ↦ rfl) hout₂.steps
    (initList h₂.tm (List.map h₂.inputAlphabet.invFun (unaryUnit (2 ^ m))))
  rw [show (flip bind (TM2.step h₂.tm.m))^[hout₂.steps]
      (some (initList h₂.tm (List.map h₂.inputAlphabet.invFun (unaryUnit (2 ^ m))))) =
      some (haltList h₂.tm (List.map h₂.outputAlphabet.invFun (walshTableBool (2 ^ m))))
      from hout₂.evals_in_steps] at hrun₂
  have hhalt_eq : liftCfgToLeft
      (haltList h₂.tm (List.map h₂.outputAlphabet.invFun (walshTableBool (2 ^ m)))) =
      haltList tm' (List.map h₂.outputAlphabet.invFun (walshTableBool (2 ^ m))) := by
    refine hcfg_ext rfl rfl fun k ↦ ?_
    rcases k with k | (false | true)
    · by_cases hk : k = h₂.tm.k₁
      · subst hk; simp [liftCfgToLeft, haltList, tm']
      · dsimp only [liftCfgToLeft, haltList, tm']
        rw [dite_eq_right (fun h ↦ (hk h).elim), dite_eq_right (fun h ↦ (hk (Sum.inl.inj h)).elim)]
    · simp [liftCfgToLeft, haltList, tm']
    · simp [liftCfgToLeft, haltList, tm']
  let s₁ := 3 * (2 ^ m - 1) + 3 * m
  refine ⟨⟨((hout₂.steps + 1) + s₁) + 1, ?_⟩, ?_⟩
  · change (flip bind (TM2.step prog))^[((hout₂.steps + 1) + s₁) + 1]
      (some (initList tm' (List.map (Equiv.refl Unit).invFun (unaryUnit m)))) =
      some (haltList tm' (List.map h₂.outputAlphabet.invFun (walshTableBool (2 ^ m))))
    have h0' : flip bind (TM2.step prog)
        (some (mkCfg (some (Sum.inr 0)) (List.replicate m ()) [] [])) =
        some (mkCfg (some (Sum.inr 1)) (List.replicate m ()) (List.replicate 1 u₀) []) := h0
    have hend' : flip bind (TM2.step prog)
        (some (mkCfg (some (Sum.inr 1)) [] (List.replicate (2 ^ m) u₀) [])) =
        some (liftCfgToLeft (initList h₂.tm
          (List.map h₂.inputAlphabet.invFun (unaryUnit (2 ^ m))))) := hend_loop
    rw [hinit_eq, Function.iterate_succ_apply, h0', Function.iterate_add_apply, hloop_m,
      Function.iterate_succ_apply, hend', hrun₂]
    exact congrArg some hhalt_eq
  · have h2le := hout₂.steps_le_m
    simp only [length_unaryUnit] at h2le ⊢
    have hs₁ : s₁ ≤ 3 * 2 ^ m + 3 * m := by omega
    omega

end TwoPowTM

/-- **Walsh's `2 ^ poly(m)` Hadamard construction**: on input `m` (encoded in unary), a
deterministic multi-stack Turing machine constructs the full `2 ^ m × 2 ^ m` Boolean
Walsh--Hadamard table `walshTableBool (2 ^ m)` within time `C * 2 ^ (D * m) * (m + 1) ^ D` for
fixed constants `C, D : ℕ`. -/
theorem exists_computableInO_walshTableBool_two_pow :
    ∃ C D : ℕ, ComputableInTime unaryUnit (id : List Bool → List Bool)
      (fun m ↦ C * 2 ^ (D * m) * (m + 1) ^ D)
      (fun m ↦ walshTableBool (2 ^ m)) := by
  obtain ⟨h₂⟩ := computableInPolyTime_iff.mp computableInPolyTime_walshTableBool
  obtain ⟨Cp, Dp, hCp⟩ := eval_poly_le_const_mul_two_pow h₂.time
  refine ⟨Cp + 8, max Dp 1, computableInTime_iff.mpr ⟨twoPowComposeTM h₂, fun m ↦ ?_⟩⟩
  dsimp only [twoPowComposeTM]
  set D := max Dp 1
  have hD1 : 1 ≤ D := le_max_right Dp 1
  have hDDp : Dp ≤ D := le_max_left Dp 1
  have h1 : 2 ^ m ≤ 2 ^ (D * m) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left m (by omega))
  have h2 : 2 ^ (Dp * m) ≤ 2 ^ (D * m) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right m hDDp)
  have h3 : 1 ≤ (m + 1) ^ D := Nat.one_le_pow D (m + 1) (Nat.succ_pos m)
  have h4 : m + 1 ≤ (m + 1) ^ D := Nat.le_self_pow (by omega) (m + 1)
  have h5 : 1 ≤ 2 ^ (D * m) := Nat.one_le_two_pow
  have h6 : h₂.time.eval (2 ^ m) ≤ Cp * 2 ^ (D * m) * (m + 1) ^ D := by
    calc h₂.time.eval (2 ^ m)
        ≤ Cp * 2 ^ (Dp * m) := hCp m
      _ ≤ Cp * 2 ^ (D * m) := Nat.mul_le_mul_left Cp h2
      _ ≤ Cp * 2 ^ (D * m) * (m + 1) ^ D := Nat.le_mul_of_pos_right _ (by omega)
  have h7 : 3 * 2 ^ m + 3 * m + 2 ≤ 8 * 2 ^ (D * m) * (m + 1) ^ D := by
    have ha : 3 * 2 ^ m ≤ 3 * 2 ^ (D * m) * (m + 1) ^ D := by nlinarith
    have hb : 3 * m + 2 ≤ 5 * (m + 1) := by omega
    have hc : 5 * (m + 1) ≤ 5 * 2 ^ (D * m) * (m + 1) ^ D := by nlinarith
    nlinarith
  nlinarith

-- Sharpness and non-vacuity sanity checks (kept private per PaperLib API hygiene).
private theorem walsh_sharpness_check :
    (let A : Finset (Fin (2 ^ 2)) := {0}
     let B : Finset (Fin (2 ^ 2)) := Finset.univ
     A.card * B.card = 2 ^ 2 ∧ ∀ i ∈ A, ∀ j ∈ B, walshMatrix 2 i j = 1) ∧
    (let A : Finset (Fin (2 ^ 2)) := {0, 1, 2}
     let B : Finset (Fin (2 ^ 2)) := {0, 1}
     (∃ i ∈ A, ∃ j ∈ B, walshMatrix 2 i j = 1) ∧
       (∃ i ∈ A, ∃ j ∈ B, walshMatrix 2 i j = -1)) := by
  refine ⟨⟨by decide, fun i hi j _ ↦ ?_⟩,
    exists_pos_and_neg_of_isHadamard (isHadamard_walshMatrix 2) (by decide)⟩
  rw [Finset.mem_singleton.mp hi, walshMatrix_apply, Fin.val_zero, walshEntry_zero_left]
  simp

end Constructibility

end PaperLib.Discrepancy.Walsh

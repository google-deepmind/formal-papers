/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.NoncommDet

/-!
# Manin Matrices and Column-Ordered Manin Determinants

This module develops the theory of Manin matrices (`Matrix.IsManin`) and column-ordered Manin
determinants (`Matrix.colDet`) over an arbitrary associative ring `[Ring R]`, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Manin matrices (`Matrix.IsManin`)**: a matrix `M : Matrix m n R` is a Manin matrix if entries
   in the same column commute (`M i j * M k j = M k j * M i j`) and opposite `2 × 2` minor
   commutators agree (`M i j * M k l - M k l * M i j = M k j * M i l - M i l * M k j`). We provide
   unfolding APIs (`Matrix.isManin_def`, `Matrix.isManin_iff`), projections
   (`Matrix.IsManin.col_comm`, `Matrix.IsManin.cross_comm`), and closure laws under commutative
   base rings, zero, identity, negation, arbitrary submatrices, ring homomorphisms, diagonal
   matrices, subsingleton rows, and subsingleton columns.
2. **Column-ordered Manin determinant (`Matrix.colDet`)**: the column-ordered determinant
   $$
     \mathrm{colDet}(M)
     = \sum_{\sigma \in \mathfrak{S}_n} \mathrm{sgn}(\sigma)\, M_{\sigma(0), 0} \cdots
       M_{\sigma(n-1), n-1},
   $$
   bridged directly to the transposed row-ordered determinant via
   `Matrix.colDet_eq_ncDet_transpose`, yielding low-degree formulas (`Matrix.colDet_fin_zero`,
   `Matrix.colDet_fin_one`, `Matrix.colDet_fin_two`), `Matrix.colDet_one`, `Matrix.colDet_zero`,
   `Matrix.colDet_diagonal`, `Matrix.colDet_eq_det`, `Matrix.map_colDet`, zero-row/zero-column and
   triangular vanishing/product identities, and unconditional row-permutation skew-symmetry
   `Matrix.colDet_submatrix_row_perm`.
3. **Chervov–Falqui–Rubtsov column alternation and repeated-column vanishing**: for any Manin
   matrix `M` over an arbitrary associative ring `R`, permuting columns multiplies `colDet` by
   `Equiv.Perm.sign τ` (`Matrix.IsManin.colDet_submatrix_col_perm`), and any repeated column forces
   `M.colDet = 0` without any characteristic assumption (`Matrix.IsManin.colDet_eq_zero_of_col_eq`).
4. **Noncommutative non-degeneracy and sharpness witnesses**: `Matrix.maninNoncommWitness` exhibits
   a `2 × 2` Manin matrix over `Matrix (Fin 2) (Fin 2) ℤ` whose row entries do not commute and
   whose column-ordered determinant is nonzero, while `Matrix.exists_not_isManin_colDet_swap_ne`
   demonstrates sharpness of the `IsManin` hypothesis in `Matrix.IsManin.colDet_submatrix_col_perm`.

## Main definitions

* `Matrix.IsManin`: predicate characterizing Manin matrices over an associative ring `[Ring R]`.
* `Matrix.colDet`: column-ordered Manin determinant of a square matrix over `[Ring R]`.
* `Matrix.maninNoncommWitness`: explicit `2 × 2` Manin matrix over `Matrix (Fin 2) (Fin 2) ℤ` with
  noncommuting row entries and nonzero column-ordered determinant.

## Main results

* **Unfolding, projections, and closure of `IsManin`**: `Matrix.isManin_def`,
  `Matrix.isManin_iff`, `Matrix.IsManin.col_comm`, `Matrix.IsManin.cross_comm`,
  `Matrix.isManin_of_commRing`, `Matrix.isManin_zero`, `Matrix.isManin_one`, `Matrix.IsManin.neg`,
  `Matrix.IsManin.submatrix`, `Matrix.IsManin.map`, `Matrix.isManin_diagonal_iff`,
  `Matrix.isManin_of_subsingleton_rows`, `Matrix.isManin_iff_col_comm_of_subsingleton_cols`.
* **Foundational evaluations and transpose duality of `colDet`**: `Matrix.colDet_def`,
  `Matrix.colDet_eq_ncDet_transpose`, `Matrix.colDet_fin_zero`, `Matrix.colDet_fin_one`,
  `Matrix.colDet_fin_two`, `Matrix.colDet_one`, `Matrix.colDet_zero`, `Matrix.colDet_diagonal`,
  `Matrix.colDet_eq_det`, `Matrix.map_colDet`, `Matrix.colDet_submatrix_row_perm`,
  `Matrix.colDet_eq_zero_of_row_eq`, `Matrix.colDet_eq_zero_of_row_zero`,
  `Matrix.colDet_eq_zero_of_col_zero`, `Matrix.colDet_of_upperTriangular`,
  `Matrix.colDet_of_lowerTriangular`.
* **Chervov–Falqui–Rubtsov alternation and vanishing**:
  `Matrix.IsManin.colDet_submatrix_col_perm`, `Matrix.IsManin.colDet_eq_zero_of_col_eq`.
* **Non-degeneracy and sharpness properties**: `Matrix.maninNoncommWitness_def`,
  `Matrix.maninNoncommWitness_apply`, `Matrix.isManin_maninNoncommWitness`,
  `Matrix.maninNoncommWitness_entries_not_comm`, `Matrix.colDet_maninNoncommWitness_ne_zero`,
  `Matrix.exists_not_isManin_colDet_swap_ne`.

## References

* A. Chervov, G. Falqui, and V. Rubtsov, *Algebraic properties of Manin matrices 1*,
  Adv. Appl. Math. 43 (2009), no. 3, 239–315, doi:10.1016/j.aam.2009.02.003.
* I. Gelfand, S. Gelfand, V. Retakh, and R. L. Wilson, *Quasideterminants*,
  Adv. Math. 193 (2005), no. 1, 56–141, doi:10.1016/j.aim.2004.03.018.
* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Graduate Texts in
  Mathematics 131, Springer, New York, 2001, ISBN 978-0-387-95325-0,
  doi:10.1007/978-1-4419-8616-0.
* C. C. Mac Duffee, *The Theory of Matrices*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete 2, Springer, Berlin, 1933, ISBN 978-3-642-98421-1,
  doi:10.1007/978-3-642-99234-6.
* K. Mahesh Krishna, *Modular Bourgain-Tzafriri Restricted Invertibility Conjectures and
  Johnson-Lindenstrauss Flattening Conjecture*, arXiv:2208.05223 (2022) (source licensed under
  CC BY 4.0).

## Tags

Manin matrix, column determinant, noncommutative determinant, column alternation
-/

public section

namespace Matrix

/-! ### 1. Manin matrices -/

section ManinDef

variable {m n R : Type*} [Ring R]

/-- A matrix `M : Matrix m n R` over an associative ring `R` is a **Manin matrix** if entries in
each column commute pairwise and opposite `2 × 2` minor commutators agree:
`M i j * M k l - M k l * M i j = M k j * M i l - M i l * M k j`. -/
@[expose] def IsManin (M : Matrix m n R) : Prop :=
  (∀ i k : m, ∀ j : n, M i j * M k j = M k j * M i j) ∧
    (∀ i k : m, ∀ j l : n,
      M i j * M k l - M k l * M i j = M k j * M i l - M i l * M k j)

/-- Definitional expansion of `Matrix.IsManin`. -/
theorem isManin_def (M : Matrix m n R) :
    M.IsManin ↔
      (∀ i k : m, ∀ j : n, M i j * M k j = M k j * M i j) ∧
        (∀ i k : m, ∀ j l : n,
          M i j * M k l - M k l * M i j = M k j * M i l - M i l * M k j) :=
  Iff.rfl

/-- Characterization of `Matrix.IsManin` by column commutativity and cross-commutator equality. -/
theorem isManin_iff {M : Matrix m n R} :
    M.IsManin ↔
      (∀ i k : m, ∀ j : n, M i j * M k j = M k j * M i j) ∧
        (∀ i k : m, ∀ j l : n,
          M i j * M k l - M k l * M i j = M k j * M i l - M i l * M k j) :=
  Iff.rfl

/-- Entries in the same column of a Manin matrix commute. -/
theorem IsManin.col_comm {M : Matrix m n R} (hM : M.IsManin) (i k : m) (j : n) :
    M i j * M k j = M k j * M i j :=
  hM.1 i k j

/-- Cross-commutator identity `[M i j, M k l] = [M k j, M i l]` of a Manin matrix. -/
theorem IsManin.cross_comm {M : Matrix m n R} (hM : M.IsManin) (i k : m) (j l : n) :
    M i j * M k l - M k l * M i j = M k j * M i l - M i l * M k j :=
  hM.2 i k j l

/-- The zero matrix over any associative ring is a Manin matrix. -/
@[simp]
theorem isManin_zero : (0 : Matrix m n R).IsManin :=
  ⟨fun _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩

/-- Negation preserves `Matrix.IsManin`. -/
theorem IsManin.neg {M : Matrix m n R} (hM : M.IsManin) : (-M).IsManin := by
  refine ⟨fun i k j ↦ ?_, fun i k j l ↦ ?_⟩
  · simp only [Matrix.neg_apply, neg_mul_neg]
    exact hM.col_comm i k j
  · simp only [Matrix.neg_apply, neg_mul_neg]
    exact hM.cross_comm i k j l

/-- Taking an arbitrary submatrix preserves `Matrix.IsManin`. -/
theorem IsManin.submatrix {m' n' : Type*} {M : Matrix m n R} (hM : M.IsManin)
    (f : m' → m) (g : n' → n) : (M.submatrix f g).IsManin :=
  ⟨fun i k j ↦ hM.col_comm (f i) (f k) (g j),
    fun i k j l ↦ hM.cross_comm (f i) (f k) (g j) (g l)⟩

/-- Every matrix with at most one row is a Manin matrix. -/
theorem isManin_of_subsingleton_rows [Subsingleton m] (M : Matrix m n R) : M.IsManin := by
  refine ⟨fun i k j ↦ ?_, fun i k j l ↦ ?_⟩
  · obtain rfl : i = k := Subsingleton.elim i k
    rfl
  · obtain rfl : i = k := Subsingleton.elim i k
    rfl

/-- For a matrix with at most one column, `Matrix.IsManin` reduces to column commutativity. -/
theorem isManin_iff_col_comm_of_subsingleton_cols [Subsingleton n] (M : Matrix m n R) :
    M.IsManin ↔ ∀ i k : m, ∀ j : n, M i j * M k j = M k j * M i j := by
  refine ⟨fun h ↦ h.col_comm, fun h ↦ ⟨h, fun i k j l ↦ ?_⟩⟩
  obtain rfl : j = l := Subsingleton.elim j l
  rw [h i k j, sub_self]

end ManinDef

section ManinExtra

/-- Every matrix over a commutative ring is a Manin matrix. -/
theorem isManin_of_commRing {m n R : Type*} [CommRing R] (M : Matrix m n R) : M.IsManin :=
  ⟨fun _ _ _ ↦ mul_comm _ _, fun _ _ _ _ ↦ by rw [mul_comm, sub_self, mul_comm, sub_self]⟩

/-- Applying a ring homomorphism entrywise preserves `Matrix.IsManin`. -/
theorem IsManin.map {m n R S : Type*} [Ring R] [Ring S] {M : Matrix m n R} (hM : M.IsManin)
    (φ : R →+* S) : (M.map φ).IsManin := by
  refine ⟨fun i k j ↦ ?_, fun i k j l ↦ ?_⟩
  · simp only [map_apply, ← map_mul, hM.col_comm i k j]
  · simp only [map_apply, ← map_mul, ← map_sub, hM.cross_comm i k j l]

/-- A diagonal matrix over an associative ring is a Manin matrix if and only if its diagonal
entries commute pairwise. -/
theorem isManin_diagonal_iff {n R : Type*} [DecidableEq n] [Ring R] {d : n → R} :
    (diagonal d).IsManin ↔ ∀ i k : n, d i * d k = d k * d i := by
  refine ⟨fun h i k ↦ ?_, fun hd ↦ ⟨fun i k j ↦ ?_, fun i k j l ↦ ?_⟩⟩
  · by_cases hik : i = k
    · subst hik; rfl
    · have hcross := h.cross_comm i k i k
      simpa [diagonal_apply_ne _ hik, diagonal_apply_ne _ (Ne.symm hik), sub_eq_zero] using hcross
  · by_cases hij : i = j <;> by_cases hkj : k = j <;>
      simp [hij, hkj]
  · simp only [diagonal_apply]
    split_ifs <;>
      (try simp only [mul_zero, zero_mul, sub_self]) <;>
      rw [hd i k, sub_self]

/-- The identity matrix over any associative ring is a Manin matrix. -/
@[simp]
theorem isManin_one {n R : Type*} [DecidableEq n] [Ring R] : (1 : Matrix n n R).IsManin := by
  rw [← diagonal_one, isManin_diagonal_iff]
  intro _ _
  simp

end ManinExtra

/-! ### 2. Column-ordered Manin determinant -/

section ColDet

variable {R : Type*} [Ring R]

/-- The column-ordered determinant of a square matrix `M : Matrix (Fin n) (Fin n) R` over an
associative ring `R`:
$$\mathrm{colDet}(M) = \sum_{\sigma \in \mathfrak{S}_n} \mathrm{sgn}(\sigma)\,
  M_{\sigma(0), 0} M_{\sigma(1), 1} \cdots M_{\sigma(n-1), n-1}.$$ -/
@[expose] def colDet {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : R :=
  ∑ σ : Equiv.Perm (Fin n),
    Equiv.Perm.sign σ • (List.ofFn fun j : Fin n ↦ M (σ j) j).prod

/-- Definitional expansion of `Matrix.colDet`. -/
theorem colDet_def {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    M.colDet = ∑ σ : Equiv.Perm (Fin n),
      Equiv.Perm.sign σ • (List.ofFn fun j : Fin n ↦ M (σ j) j).prod :=
  rfl

/-- Transpose duality between the column-ordered determinant and the row-ordered noncommutative
determinant: `M.colDet = Mᵀ.ncDet`. -/
theorem colDet_eq_ncDet_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    M.colDet = Mᵀ.ncDet := by
  rw [colDet_def, ncDet_def]
  rfl

/-- The column-ordered determinant of any `0 × 0` matrix is `1`. -/
@[simp, grind =]
theorem colDet_fin_zero (M : Matrix (Fin 0) (Fin 0) R) : M.colDet = 1 := by
  rw [colDet_eq_ncDet_transpose, ncDet_fin_zero]

/-- The column-ordered determinant of a `1 × 1` matrix is its sole entry `M 0 0`. -/
@[simp, grind =]
theorem colDet_fin_one (M : Matrix (Fin 1) (Fin 1) R) : M.colDet = M 0 0 := by
  rw [colDet_eq_ncDet_transpose, ncDet_fin_one, transpose_apply]

/-- The column-ordered determinant of a `2 × 2` matrix is `M 0 0 * M 1 1 - M 1 0 * M 0 1`. -/
theorem colDet_fin_two (M : Matrix (Fin 2) (Fin 2) R) :
    M.colDet = M 0 0 * M 1 1 - M 1 0 * M 0 1 := by
  rw [colDet_eq_ncDet_transpose, ncDet_fin_two]
  rfl

/-- The column-ordered determinant of the identity matrix is `1`. -/
@[simp, grind =]
theorem colDet_one {n : ℕ} : (1 : Matrix (Fin n) (Fin n) R).colDet = 1 := by
  rw [colDet_eq_ncDet_transpose, transpose_one, ncDet_one]

/-- The column-ordered determinant of the `0` matrix of positive size is `0`. -/
@[simp, grind =]
theorem colDet_zero {n : ℕ} [NeZero n] : (0 : Matrix (Fin n) (Fin n) R).colDet = 0 := by
  rw [colDet_eq_ncDet_transpose, transpose_zero, ncDet_zero]

/-- The column-ordered determinant of a diagonal matrix is the ordered product of its diagonal
entries. -/
theorem colDet_diagonal {n : ℕ} (d : Fin n → R) :
    (diagonal d).colDet = (List.ofFn d).prod := by
  rw [colDet_eq_ncDet_transpose, diagonal_transpose, ncDet_diagonal]

/-- Permuting the rows of any matrix `M` by `τ : Equiv.Perm (Fin n)` multiplies `Matrix.colDet`
by `Equiv.Perm.sign τ`, unconditionally over any associative ring `R`. -/
theorem colDet_submatrix_row_perm {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (τ : Equiv.Perm (Fin n)) :
    (M.submatrix τ id).colDet = Equiv.Perm.sign τ • M.colDet := by
  rw [colDet_eq_ncDet_transpose, transpose_submatrix, ncDet_submatrix_col_perm,
    ← colDet_eq_ncDet_transpose]

/-- Characteristic-free row alternation for `Matrix.colDet`: if `M` has two equal rows at distinct
indices `p ≠ q`, then `M.colDet = 0` over any associative ring `R`. -/
theorem colDet_eq_zero_of_row_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    {p q : Fin n} (hpq : p ≠ q) (hrow : ∀ j : Fin n, M p j = M q j) :
    M.colDet = 0 := by
  rw [colDet_eq_ncDet_transpose]
  exact ncDet_eq_zero_of_col_eq Mᵀ hpq hrow

/-- If row `i` of `M` is identically zero, then `M.colDet = 0`. -/
theorem colDet_eq_zero_of_row_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (i : Fin n)
    (h : ∀ j : Fin n, M i j = 0) : M.colDet = 0 := by
  rw [colDet_eq_ncDet_transpose]
  exact ncDet_eq_zero_of_col_zero Mᵀ i h

/-- If column `j` of `M` is identically zero, then `M.colDet = 0`. -/
theorem colDet_eq_zero_of_col_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (j : Fin n)
    (h : ∀ i : Fin n, M i j = 0) : M.colDet = 0 := by
  rw [colDet_eq_ncDet_transpose]
  exact ncDet_eq_zero_of_row_zero Mᵀ j h

/-- For an upper-triangular matrix (`M i j = 0` whenever `j < i`) over any associative ring `R`,
`Matrix.colDet` equals the ordered product of its diagonal entries. -/
theorem colDet_of_upperTriangular {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (hM : ∀ i j : Fin n, j < i → M i j = 0) :
    M.colDet = (List.ofFn fun i : Fin n ↦ M i i).prod := by
  rw [colDet_eq_ncDet_transpose]
  exact ncDet_of_lowerTriangular Mᵀ fun i j hij ↦ hM j i hij

/-- For a lower-triangular matrix (`M i j = 0` whenever `i < j`) over any associative ring `R`,
`Matrix.colDet` equals the ordered product of its diagonal entries. -/
theorem colDet_of_lowerTriangular {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (hM : ∀ i j : Fin n, i < j → M i j = 0) :
    M.colDet = (List.ofFn fun i : Fin n ↦ M i i).prod := by
  rw [colDet_eq_ncDet_transpose]
  exact ncDet_of_upperTriangular Mᵀ fun i j hij ↦ hM j i hij

end ColDet

section ColDetCommAndMap

/-- Over a commutative ring `R`, `Matrix.colDet` coincides with Mathlib's determinant
`Matrix.det`. -/
theorem colDet_eq_det {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R) :
    M.colDet = M.det := by
  rw [colDet_eq_ncDet_transpose, ncDet_eq_det, det_transpose]

/-- Ring-homomorphism naturality of `Matrix.colDet`: any ring homomorphism `φ : R →+* S` commutes
with `Matrix.colDet`. -/
theorem map_colDet {n : ℕ} {R S : Type*} [Ring R] [Ring S] (φ : R →+* S)
    (M : Matrix (Fin n) (Fin n) R) :
    φ M.colDet = (M.map φ).colDet := by
  rw [colDet_eq_ncDet_transpose, map_ncDet, transpose_map, ← colDet_eq_ncDet_transpose]

end ColDetCommAndMap

/-! ### 3. Chervov–Falqui–Rubtsov column alternation and repeated-column vanishing -/

section ColumnAlternation

variable {R : Type*} [Ring R]

private lemma list_prod_ofFn_split_adj :
    ∀ {k n : ℕ} (hk1 : k + 1 < n) (g : Fin n → R),
      (List.ofFn g).prod =
        (List.ofFn fun i : Fin k ↦ g ⟨i.val, by omega⟩).prod *
          (g ⟨k, by omega⟩ * g ⟨k + 1, hk1⟩) *
            (List.ofFn fun i : Fin (n - (k + 2)) ↦ g ⟨i.val + (k + 2), by omega⟩).prod
  | 0, n, hk1, g => by
    rcases n with _ | _ | m
    · omega
    · omega
    · rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons]
      simp only [List.ofFn_zero, List.prod_nil, one_mul]
      rw [← mul_assoc]
      have h0 : (0 : Fin (m + 2)) = ⟨0, by omega⟩ := rfl
      have h1 : (Fin.succ 0 : Fin (m + 2)) = ⟨1, hk1⟩ := rfl
      have hsuf :
          (List.ofFn fun i : Fin m ↦ g i.succ.succ) =
            List.ofFn fun i : Fin (m + 2 - (0 + 2)) ↦ g ⟨i.val + (0 + 2), by omega⟩ := by
        refine congrArg List.ofFn (funext fun i ↦ congrArg g (Fin.ext ?_))
        simp only [Fin.val_succ]
      rw [h0, h1, hsuf]
  | k + 1, n, hk1, g => by
    rcases n with _ | m
    · omega
    · rw [List.ofFn_succ, List.prod_cons,
        list_prod_ofFn_split_adj (k := k) (n := m) (by omega) (fun i ↦ g i.succ)]
      have hpre :
          (List.ofFn fun i : Fin (k + 1) ↦ g ⟨i.val, by omega⟩).prod =
            g 0 * (List.ofFn fun i : Fin k ↦ g (Fin.succ ⟨i.val, by omega⟩)).prod := by
        rw [List.ofFn_succ, List.prod_cons]
        rfl
      have hmid1 : (Fin.succ ⟨k, by omega⟩ : Fin (m + 1)) = ⟨k + 1, by omega⟩ := by
        ext; simp
      have hmid2 : (Fin.succ ⟨k + 1, by omega⟩ : Fin (m + 1)) = ⟨k + 2, hk1⟩ := by
        ext; simp
      have hsuf :
          (List.ofFn fun i : Fin (m - (k + 2)) ↦ g (Fin.succ ⟨i.val + (k + 2), by omega⟩)) =
            List.ofFn fun i : Fin (m + 1 - (k + 1 + 2)) ↦
              g ⟨i.val + (k + 1 + 2), by omega⟩ := by
        refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
        simp only [List.getElem_ofFn]
        exact congrArg g (Fin.ext (by simp only [Fin.val_succ]; omega))
      rw [hpre, hmid1, hmid2, hsuf]
      simp only [mul_assoc]

private lemma IsManin.colDet_submatrix_swap_adj {n : ℕ} {M : Matrix (Fin n) (Fin n) R}
    (hM : M.IsManin) {k : ℕ} (hk1 : k + 1 < n) :
    (M.submatrix id (Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk1⟩)).colDet = -M.colDet := by
  -- Step 1: Set up `s = swap k₁ k₂`, fixing indices outside `{k, k + 1}`.
  let k₁ : Fin n := ⟨k, by omega⟩
  let k₂ : Fin n := ⟨k + 1, hk1⟩
  let s : Equiv.Perm (Fin n) := Equiv.swap k₁ k₂
  have hne : k₁ ≠ k₂ := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp [k₁, k₂] at hv
    omega
  have hs_ne : s ≠ 1 := fun h ↦ hne (by simpa [s] using (DFunLike.congr_fun h k₁).symm)
  have hs_pre (i : Fin k) (hi : i.val < n) : s ⟨i.val, hi⟩ = ⟨i.val, hi⟩ :=
    Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp [k₁]; omega))
      (Fin.ne_of_val_ne (by dsimp [k₂]; omega))
  have hs_suf (i : Fin (n - (k + 2))) (hi : i.val + (k + 2) < n) :
      s ⟨i.val + (k + 2), hi⟩ = ⟨i.val + (k + 2), hi⟩ :=
    Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp [k₁]; omega))
      (Fin.ne_of_val_ne (by dsimp [k₂]; omega))
  -- Step 2: Reindex `colDet (M.submatrix id s) + colDet M` via `σ ↦ σ * s` and pair `{σ, σ * s}`.
  rw [eq_neg_iff_add_eq_zero, colDet_def, colDet_def, ← Equiv.sum_comp (Equiv.mulRight s),
    ← Finset.sum_add_distrib]
  simp only [Equiv.coe_mulRight, submatrix_apply, id_eq]
  change (∑ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign (σ * s) • (List.ofFn fun j : Fin n ↦ M ((σ * s) j) (s j)).prod +
        Equiv.Perm.sign σ • (List.ofFn fun j : Fin n ↦ M (σ j) j).prod)) = 0
  have hsign_s : Equiv.Perm.sign s = -1 := Equiv.Perm.sign_swap hne
  have hterm :
      (∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign (σ * s) •
          (List.ofFn fun j : Fin n ↦ M ((σ * s) j) (s j)).prod +
          Equiv.Perm.sign σ • (List.ofFn fun j : Fin n ↦ M (σ j) j).prod)) =
      ∑ σ : Equiv.Perm (Fin n),
        Equiv.Perm.sign σ •
          ((List.ofFn fun j : Fin n ↦ M (σ j) j).prod -
            (List.ofFn fun j : Fin n ↦ M (σ (s j)) (s j)).prod) := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [map_mul, hsign_s, mul_neg, mul_one, Units.smul_def, Units.val_neg, neg_smul,
      ← Units.smul_def, add_comm, ← sub_eq_add_neg, ← smul_sub]
    rfl
  rw [hterm]
  refine Finset.sum_involution (fun σ _ ↦ σ * s) (fun σ _ ↦ ?_)
    (fun σ _ _ hfix ↦ hs_ne (mul_eq_left.mp hfix))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun σ _ ↦ by simp [mul_assoc, s])
  -- Step 3: Factor out prefix `P σ` and suffix `Q σ` and cancel middle terms via `hM.cross_comm`.
  let P (τ : Equiv.Perm (Fin n)) : R :=
    (List.ofFn fun i : Fin k ↦ M (τ ⟨i.val, by omega⟩) ⟨i.val, by omega⟩).prod
  let Q (τ : Equiv.Perm (Fin n)) : R :=
    (List.ofFn fun i : Fin (n - (k + 2)) ↦
      M (τ ⟨i.val + (k + 2), by omega⟩) ⟨i.val + (k + 2), by omega⟩).prod
  have hPσ : P (σ * s) = P σ := by
    simp only [P, Equiv.Perm.mul_apply, hs_pre]
  have hQσ : Q (σ * s) = Q σ := by
    simp only [Q, Equiv.Perm.mul_apply, hs_suf]
  have h1 : (List.ofFn fun j : Fin n ↦ M (σ j) j).prod =
      P σ * (M (σ k₁) k₁ * M (σ k₂) k₂) * Q σ :=
    list_prod_ofFn_split_adj hk1 (fun j ↦ M (σ j) j)
  have h2 : (List.ofFn fun j : Fin n ↦ M (σ (s j)) (s j)).prod =
      P σ * (M (σ k₂) k₂ * M (σ k₁) k₁) * Q σ := by
    rw [list_prod_ofFn_split_adj hk1 (fun j ↦ M (σ (s j)) (s j))]
    simp only [hs_pre, hs_suf]
    change P σ * (M (σ (s k₁)) (s k₁) * M (σ (s k₂)) (s k₂)) * Q σ = _
    simp [s]
  have h3 : (List.ofFn fun j : Fin n ↦ M ((σ * s) j) j).prod =
      P σ * (M (σ k₂) k₁ * M (σ k₁) k₂) * Q σ := by
    rw [list_prod_ofFn_split_adj hk1 (fun j ↦ M ((σ * s) j) j)]
    change P (σ * s) * (M ((σ * s) k₁) k₁ * M ((σ * s) k₂) k₂) * Q (σ * s) = _
    rw [hPσ, hQσ]
    simp [s, Equiv.Perm.mul_apply]
  have h4 : (List.ofFn fun j : Fin n ↦ M ((σ * s) (s j)) (s j)).prod =
      P σ * (M (σ k₁) k₂ * M (σ k₂) k₁) * Q σ := by
    rw [list_prod_ofFn_split_adj hk1 (fun j ↦ M ((σ * s) (s j)) (s j))]
    simp only [hs_pre, hs_suf, Equiv.Perm.mul_apply]
    change P σ * (M (σ (s (s k₁))) (s k₁) * M (σ (s (s k₂))) (s k₂)) * Q σ = _
    simp [s]
  rw [h1, h2, h3, h4]
  have hsub1 : P σ * (M (σ k₁) k₁ * M (σ k₂) k₂) * Q σ -
      P σ * (M (σ k₂) k₂ * M (σ k₁) k₁) * Q σ =
      P σ * (M (σ k₁) k₁ * M (σ k₂) k₂ - M (σ k₂) k₂ * M (σ k₁) k₁) * Q σ := by
    rw [← sub_mul, ← mul_sub]
  have hsub2 : P σ * (M (σ k₂) k₁ * M (σ k₁) k₂) * Q σ -
      P σ * (M (σ k₁) k₂ * M (σ k₂) k₁) * Q σ =
      P σ * (M (σ k₂) k₁ * M (σ k₁) k₂ - M (σ k₁) k₂ * M (σ k₂) k₁) * Q σ := by
    rw [← sub_mul, ← mul_sub]
  rw [hsub1, hsub2, hM.cross_comm (σ k₁) (σ k₂) k₁ k₂]
  simp only [map_mul, hsign_s, mul_neg, mul_one, Units.smul_def, Units.val_neg, neg_smul,
    add_neg_cancel]

private lemma IsManin.colDet_submatrix_swap_of_lt {n : ℕ} :
    ∀ (d : ℕ) {M : Matrix (Fin n) (Fin n) R} (_hM : M.IsManin)
      {a b : Fin n} (_hab : a < b) (_hd : b.val - a.val = d + 1),
      (M.submatrix id (Equiv.swap a b)).colDet = -M.colDet
  | 0, M, hM, a, b, hab, hd => by
    have hk1 : a.val + 1 < n := by omega
    have hb : b = ⟨a.val + 1, hk1⟩ := Fin.ext (by dsimp; omega)
    have ha : a = ⟨a.val, a.isLt⟩ := rfl
    rw [ha, hb]
    exact hM.colDet_submatrix_swap_adj hk1
  | m + 1, M, hM, a, b, hab, hd => by
    -- Conjugate `swap a b` by the adjacent swap `swap a c` where `c = a + 1`.
    have hcn : a.val + 1 < n := by omega
    let c : Fin n := ⟨a.val + 1, hcn⟩
    have hcb : c < b := Fin.lt_def.mpr (by dsimp [c]; omega)
    have hbc_diff : b.val - c.val = m + 1 := by dsimp [c]; omega
    have hac_ne : a ≠ c := Fin.ne_of_val_ne (by dsimp [c]; omega)
    have hcb_ne : c ≠ b := hcb.ne
    have hab_ne : a ≠ b := hab.ne
    have hswap : Equiv.swap a b = Equiv.swap a c * Equiv.swap c b * Equiv.swap a c := by
      refine Equiv.Perm.ext fun x ↦ ?_
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      split_ifs <;> simp_all
    have hM1 : (M.submatrix id (Equiv.swap a c)).IsManin := hM.submatrix id (Equiv.swap a c)
    have hM2 : ((M.submatrix id (Equiv.swap a c)).submatrix id (Equiv.swap c b)).IsManin :=
      hM1.submatrix id (Equiv.swap c b)
    have hsub1 : (M.submatrix id (Equiv.swap a c)).colDet = -M.colDet := by
      have ha' : a = ⟨a.val, a.isLt⟩ := rfl
      have hc' : c = ⟨a.val + 1, hcn⟩ := rfl
      rw [ha', hc']
      exact hM.colDet_submatrix_swap_adj hcn
    have hsub2 :
        ((M.submatrix id (Equiv.swap a c)).submatrix id (Equiv.swap c b)).colDet =
          -(M.submatrix id (Equiv.swap a c)).colDet :=
      IsManin.colDet_submatrix_swap_of_lt m hM1 hcb hbc_diff
    have hsub3 :
        (((M.submatrix id (Equiv.swap a c)).submatrix id (Equiv.swap c b)).submatrix id
          (Equiv.swap a c)).colDet =
          -((M.submatrix id (Equiv.swap a c)).submatrix id (Equiv.swap c b)).colDet := by
      have ha' : a = ⟨a.val, a.isLt⟩ := rfl
      have hc' : c = ⟨a.val + 1, hcn⟩ := rfl
      rw [ha', hc']
      exact hM2.colDet_submatrix_swap_adj hcn
    have hsubmat :
        M.submatrix id (Equiv.swap a c * Equiv.swap c b * Equiv.swap a c) =
          ((M.submatrix id (Equiv.swap a c)).submatrix id (Equiv.swap c b)).submatrix id
            (Equiv.swap a c) := by
      ext i j
      simp
    rw [hswap, hsubmat, hsub3, hsub2, hsub1]
    simp

private lemma IsManin.colDet_submatrix_swap {n : ℕ} {M : Matrix (Fin n) (Fin n) R}
    (hM : M.IsManin) {a b : Fin n} (hab : a ≠ b) :
    (M.submatrix id (Equiv.swap a b)).colDet = -M.colDet := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact IsManin.colDet_submatrix_swap_of_lt (b.val - a.val - 1) hM hlt (by omega)
  · rw [Equiv.swap_comm]
    exact IsManin.colDet_submatrix_swap_of_lt (a.val - b.val - 1) hM hgt (by omega)

/-- **Chervov–Falqui–Rubtsov column alternation**: permuting the columns of a Manin matrix `M`
by `τ : Equiv.Perm (Fin n)` multiplies `Matrix.colDet` by `Equiv.Perm.sign τ` over any
associative ring `R`. -/
theorem IsManin.colDet_submatrix_col_perm {n : ℕ} {M : Matrix (Fin n) (Fin n) R} (hM : M.IsManin)
    (τ : Equiv.Perm (Fin n)) :
    (M.submatrix id τ).colDet = Equiv.Perm.sign τ • M.colDet := by
  induction τ using Equiv.Perm.swap_induction_on' with
  | one =>
    have hsub : M.submatrix id (1 : Equiv.Perm (Fin n)) = M := by
      ext i j
      simp
    rw [hsub, map_one, one_smul]
  | mul_swap f x y hxy ih =>
    have hsub : M.submatrix id (f * Equiv.swap x y) =
        (M.submatrix id f).submatrix id (Equiv.swap x y) := by
      ext i j
      simp
    rw [hsub, (hM.submatrix id f).colDet_submatrix_swap hxy, ih]
    simp only [map_mul, Equiv.Perm.sign_swap hxy, mul_neg, mul_one, Units.smul_def,
      Units.val_neg, neg_smul]

/-- **Characteristic-free repeated-column vanishing for Manin matrices**: if a Manin matrix `M`
over an arbitrary associative ring `R` has two equal columns at distinct indices `p ≠ q`, then
`M.colDet = 0` (without assuming `2` is invertible or `char R ≠ 2`). -/
theorem IsManin.colDet_eq_zero_of_col_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) R} (hM : M.IsManin)
    {p q : Fin n} (hpq : p ≠ q) (hcol : ∀ i : Fin n, M i p = M i q) :
    M.colDet = 0 := by
  cases n with
  | zero => exact Fin.elim0 p
  | succ k =>
    cases k with
    | zero => exact (hpq (Fin.ext (by omega))).elim
    | succ m =>
      -- Step 1: Move columns `p` and `q` to columns `0` and `1` via a column permutation `τ`.
      let r : Fin (m + 2) := Equiv.swap 0 p q
      have hr0 : r ≠ 0 := by
        intro hr
        by_cases hq : q = 0
        · subst hq
          simp only [r, Equiv.swap_apply_left] at hr
          exact hpq hr
        · dsimp only [r] at hr
          rw [Equiv.swap_apply_of_ne_of_ne hq hpq.symm] at hr
          exact hq hr
      let τ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 p * Equiv.swap 1 r
      have h01 : (0 : Fin (m + 2)) ≠ 1 := Fin.ne_of_val_ne (by simp)
      have hτ0 : τ 0 = p := by
        simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h01 hr0.symm]
      have hτ1 : τ 1 = q := by
        simp [τ, Equiv.Perm.mul_apply, r]
      let M' : Matrix (Fin (m + 2)) (Fin (m + 2)) R := M.submatrix id τ
      have hM' : M'.IsManin := hM.submatrix id τ
      have hcol01 : ∀ i : Fin (m + 2), M' i 0 = M' i 1 := fun i ↦ by
        simp only [M', submatrix_apply, id_eq, hτ0, hτ1]
        exact hcol i
      -- Step 2: Pair permutations under `σ ↦ σ * swap 0 1` using `M'.col_comm` on column `1`.
      have hM'_det : M'.colDet = 0 := by
        let s : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 1
        have hs_ne : s ≠ 1 := fun h ↦ h01 (by simpa [s] using DFunLike.congr_fun h 0)
        have hsign_s : Equiv.Perm.sign s = -1 := Equiv.Perm.sign_swap h01
        rw [colDet_def]
        refine Finset.sum_involution (fun σ _ ↦ σ * s) (fun σ _ ↦ ?_)
          (fun σ _ _ hfix ↦ hs_ne (mul_eq_left.mp hfix))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun σ _ ↦ by simp [mul_assoc, s])
        have hprod :
            (List.ofFn fun j : Fin (m + 2) ↦ M' ((σ * s) j) j).prod =
              (List.ofFn fun j : Fin (m + 2) ↦ M' (σ j) j).prod := by
          rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons,
            List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons]
          have hrest :
              (List.ofFn fun j : Fin m ↦ M' ((σ * s) j.succ.succ) j.succ.succ) =
                List.ofFn fun j : Fin m ↦ M' (σ j.succ.succ) j.succ.succ := by
            refine congrArg List.ofFn (funext fun j ↦ ?_)
            have hsj : s j.succ.succ = j.succ.succ :=
              Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by
                intro hj
                have hv := congrArg Fin.val hj
                simp at hv)
            simp [Equiv.Perm.mul_apply, hsj]
          have hs0 : (σ * s) 0 = σ 1 := by simp [s, Equiv.Perm.mul_apply]
          have hs1 : (σ * s) (Fin.succ 0) = σ 0 := by
            change σ (s 1) = σ 0
            simp [s]
          have hf0 : (Fin.succ 0 : Fin (m + 2)) = 1 := rfl
          rw [hrest, hs0, hs1, hf0, ← mul_assoc, ← mul_assoc]
          congr 1
          rw [hcol01 (σ 0), hcol01 (σ 1), hM'.col_comm (σ 1) (σ 0) 1]
        rw [hprod]
        simp only [map_mul, hsign_s, mul_neg, mul_one, Units.smul_def, Units.val_neg, neg_smul,
          add_neg_cancel]
      -- Step 3: Pull back `M'.colDet = 0` via column alternation `colDet_submatrix_col_perm`.
      have hperm := hM.colDet_submatrix_col_perm τ
      change M'.colDet = Equiv.Perm.sign τ • M.colDet at hperm
      rw [hM'_det] at hperm
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hsign | hsign
      · simpa [hsign] using hperm.symm
      · exact neg_eq_zero.mp (by simpa [hsign] using hperm.symm)

end ColumnAlternation

/-! ### 4. Concrete non-degenerate noncommutative witnesses -/

section Witnesses

/-- Concrete `2 × 2` Manin matrix over the noncommutative ring `Matrix (Fin 2) (Fin 2) ℤ`:
`((1 + E₀₀, E₀₁), (E₀₀, 1 + E₀₁))`, where `E₀₀ = Matrix.single 0 0 1` and
`E₀₁ = Matrix.single 0 1 1`. -/
@[expose] def maninNoncommWitness : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 1 + Matrix.single 0 0 1
    | 0, 1 => Matrix.single 0 1 1
    | 1, 0 => Matrix.single 0 0 1
    | 1, 1 => 1 + Matrix.single 0 1 1

/-- Definitional expansion of `Matrix.maninNoncommWitness`. -/
theorem maninNoncommWitness_def :
    maninNoncommWitness =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 1 + Matrix.single 0 0 1
        | 0, 1 => Matrix.single 0 1 1
        | 1, 0 => Matrix.single 0 0 1
        | 1, 1 => 1 + Matrix.single 0 1 1 :=
  rfl

/-- Entrywise evaluation of `Matrix.maninNoncommWitness`. -/
@[simp, grind =]
theorem maninNoncommWitness_apply (i j : Fin 2) :
    maninNoncommWitness i j =
      match i, j with
      | 0, 0 => 1 + Matrix.single 0 0 1
      | 0, 1 => Matrix.single 0 1 1
      | 1, 0 => Matrix.single 0 0 1
      | 1, 1 => 1 + Matrix.single 0 1 1 :=
  rfl

/-- `Matrix.maninNoncommWitness` is a Manin matrix over `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem isManin_maninNoncommWitness : maninNoncommWitness.IsManin := by
  have h01_00 :
      (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ)) * Matrix.single 0 0 1 = 0 :=
    Matrix.single_mul_single_of_ne (1 : ℤ) 0 1 0 (by decide) (1 : ℤ)
  have h00_01 :
      (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℤ)) * Matrix.single 0 1 1 =
        Matrix.single 0 1 1 := by
    simp
  have h01_01 :
      (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ)) * Matrix.single 0 1 1 = 0 :=
    Matrix.single_mul_single_of_ne (1 : ℤ) 0 1 0 (by decide) (1 : ℤ)
  refine ⟨fun i k j ↦ ?_, fun i k j l ↦ ?_⟩
  · fin_cases i <;> fin_cases k <;> fin_cases j <;>
      simp [add_mul, mul_add, h01_01]
  · fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
      simp [add_mul, mul_add, h00_01, h01_00, h01_01] <;> abel

/-- Entries of `Matrix.maninNoncommWitness` do not commute (`M 0 0 * M 0 1 ≠ M 0 1 * M 0 0`). -/
theorem maninNoncommWitness_entries_not_comm :
    maninNoncommWitness 0 0 * maninNoncommWitness 0 1 ≠
      maninNoncommWitness 0 1 * maninNoncommWitness 0 0 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [maninNoncommWitness_apply, Matrix.mul_apply, Matrix.single] at h01

/-- `Matrix.maninNoncommWitness` is non-degenerate (`colDet ≠ 0`). -/
theorem colDet_maninNoncommWitness_ne_zero : maninNoncommWitness.colDet ≠ 0 := by
  rw [colDet_fin_two]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [maninNoncommWitness_apply, Matrix.mul_apply, Matrix.single] at h00

/-- Sharpness of `Matrix.IsManin` in `Matrix.IsManin.colDet_submatrix_col_perm`: there exists a
`2 × 2` matrix `N` over `Matrix (Fin 2) (Fin 2) ℤ` failing `Matrix.IsManin` whose column swap
does not negate `Matrix.colDet`. -/
theorem exists_not_isManin_colDet_swap_ne :
    ∃ N : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ),
      ¬ N.IsManin ∧
        (N.submatrix id (Equiv.swap (0 : Fin 2) 1)).colDet ≠ -N.colDet := by
  let E01 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 0 1 1
  let E10 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 1 0 1
  let N : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then E01 else 0) else (if j = 0 then 0 else E10)
  have hswap : (N.submatrix id (Equiv.swap (0 : Fin 2) 1)).colDet ≠ -N.colDet := by
    rw [colDet_fin_two, colDet_fin_two]
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp [N, E01, E10, Matrix.mul_apply, Matrix.single] at h00
  have hnot : ¬ N.IsManin := fun hN ↦
    hswap (by simpa [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)] using
      hN.colDet_submatrix_col_perm (Equiv.swap (0 : Fin 2) 1))
  exact ⟨N, hnot, hswap⟩

end Witnesses

end Matrix

module

public import PaperLib.AlgebraicGeometry.DuVal.Basic
public import PaperLib.AlgebraicGeometry.MinimalModelProgram.NegativityLemma

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.LinearAlgebra.RootSystem.FiniteType.SimplyLaced
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Star.Reindex

/-!
# ADE Cartan Matrix Inverses, Minuscule Pullback Weights, and Non-Contractible `(-2)`-Graphs

Reusable combinatorial and linear-algebraic foundations for Du Val surface singularities and
`(-2)`-curve configurations:

1. **Finite simply-laced ADE Cartan matrices and exact rational inverses**: explicit `Matrix.of`
   presentations `cartanMatrixA`, `cartanMatrixD`, `cartanMatrixE6`, `cartanMatrixE7`,
   `cartanMatrixE8` with exact rational inverses `invCartanA`, `invCartanD`, `invCartanE6`,
   `invCartanE7`, `invCartanE8` (two-sided inverses, symmetry, strict positivity, and global
   negative definiteness of `-C` over `ℚ`).
2. **Du Val minimal resolution pullback coefficients and sharp bounds**: integrality and sharp
   bounds for cleared-denominator inverse Cartan columns across types $A_n$, $D_n$, $E_6$, $E_7$,
   $E_8$, together with sharpness counterexamples at $A_3, A_4, D_5$ and the $E_8$ fundamental
   cycle.
3. **Non-negative-definite `(-2)`-graph nef-weight theorem**: every symmetric integer matrix `M`
   with diagonal `-2` and nonnegative off-diagonal entries failing negative definiteness over `ℚ`
   admits a nonzero integral nef weight `γ : Fin r → ℕ` bounded by `6`.

## Main declarations

* `AlgebraicGeometry.cartanMatrixA`, `AlgebraicGeometry.invCartanA`,
  `AlgebraicGeometry.cartanMatrixA_mul_invCartanA`,
  `AlgebraicGeometry.isNegDefOn_neg_cartanMatrixA`.
* `AlgebraicGeometry.cartanMatrixD`, `AlgebraicGeometry.invCartanD`,
  `AlgebraicGeometry.cartanMatrixD_mul_invCartanD`,
  `AlgebraicGeometry.isNegDefOn_neg_cartanMatrixD`.
* `AlgebraicGeometry.cartanMatrixE6`, `AlgebraicGeometry.cartanMatrixE7`,
  `AlgebraicGeometry.cartanMatrixE8`, `AlgebraicGeometry.invCartanE6`,
  `AlgebraicGeometry.invCartanE7`, `AlgebraicGeometry.invCartanE8`, two-sided inverses, and
  negative-definiteness theorems.
* `AlgebraicGeometry.exists_nat_mul_invCartanA_le`,
  `AlgebraicGeometry.exists_nat_mul_invCartanA_le_of_endpoint`,
  `AlgebraicGeometry.invCartanA_three_sharp`, `AlgebraicGeometry.invCartanA_four_sharp`,
  `AlgebraicGeometry.exists_nat_four_mul_invCartanD_le_of_minuscule`,
  `AlgebraicGeometry.exists_nat_four_mul_invCartanD_le_of_tail_or_four`,
  `AlgebraicGeometry.invCartanD_five_sharp`,
  `AlgebraicGeometry.exists_nat_three_mul_invCartanE6_le_six`,
  `AlgebraicGeometry.exists_nat_two_mul_invCartanE7_le_six`,
  `AlgebraicGeometry.exists_pos_nat_invCartanE8`, `AlgebraicGeometry.fundamentalCycleE8`.
* `AlgebraicGeometry.exists_nef_weight_le_six_of_not_isNegDefOn`,
  `AlgebraicGeometry.exists_nontrivial_cartanInverse_witnesses`.
-/

@[expose] public section

open scoped Matrix

namespace AlgebraicGeometry

/-! ### Section 1: Finite Simply-Laced ADE Cartan Matrices and Exact Rational Inverses -/

section Helpers

private lemma mul_eq_one_of_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℚ} (hA : A.IsSymm) (hB : B.IsSymm) (h : A * B = 1) : B * A = 1 := by
  calc
    B * A = Bᵀ * Aᵀ := by rw [hA.eq, hB.eq]
    _ = (A * B)ᵀ := (Matrix.transpose_mul A B).symm
    _ = 1 := by rw [h, Matrix.transpose_one]

private lemma isNegDefOn_neg_of_posDef {ι : Type*} {A : Matrix ι ι ℚ} (h : A.PosDef) :
    (-A).IsNegDefOn Set.univ := by
  rw [Matrix.isNegDefOn_univ_iff_neg_posDef, neg_neg]; exact h

private lemma matrix_mul_inv_of_int {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ}
    (N : Matrix (Fin n) (Fin n) ℤ) {B : Matrix (Fin n) (Fin n) ℚ} {d : ℤ} (hd : d ≠ 0)
    (hB : ∀ i j, B i j = (N i j : ℚ) / (d : ℚ))
    (hCN : C * N = d • (1 : Matrix (Fin n) (Fin n) ℤ)) :
    C.map (Int.cast : ℤ → ℚ) * B = 1 := by
  ext i j
  have hq : (∑ k : Fin n, (C i k : ℚ) * (N k j : ℚ)) = if i = j then (d : ℚ) else 0 := by
    have h := congrFun₂ hCN i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero] at h
    exact_mod_cast h
  have hdQ : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : ∑ k : Fin n, C.map (Int.cast : ℤ → ℚ) i k * B k j =
      (∑ k : Fin n, (C i k : ℚ) * (N k j : ℚ)) / (d : ℚ) := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Matrix.map_apply, hB k j, ← mul_div_assoc, div_eq_mul_inv]
  rw [hsum, hq]; split_ifs <;> simp [hdQ]

private lemma sum_ite_fin_val {R : Type*} [AddCommMonoid R] {n : ℕ} (f : Fin n → R) (m : ℕ) :
    ∑ j : Fin n, (if j.val = m then f j else 0) = if h : m < n then f ⟨m, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m, h⟩]
    · simp
    · intro j _ hj; rw [ite_eq_right]; intro hv; exact hj (Fin.ext hv)
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun j _ ↦ by rw [ite_eq_right]; have := j.isLt; omega

private lemma sum_ite_fin_succ {R : Type*} [AddCommMonoid R] {n : ℕ} (f : Fin n → R) (m : ℕ)
    (hm : m < n) :
    ∑ j : Fin n, (if j.val + 1 = m then f j else 0) =
      if h : 0 < m then f ⟨m - 1, by omega⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
    · exact ite_eq_left (by dsimp only; omega)
    · intro j _ hj; rw [ite_eq_right]; intro hv; exact hj (Fin.ext (by dsimp only; omega))
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun j _ ↦ by rw [ite_eq_right]; omega

end Helpers

section TypeA

/-- The finite simply-laced Cartan matrix of type $A_n$ on `Fin n`: `2` on the diagonal, `-1` for
consecutive indices `|i - j| = 1`, and `0` elsewhere. -/
def cartanMatrixA (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦
    if i = j then 2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0

/-- Definitional unfolding of `AlgebraicGeometry.cartanMatrixA`. -/
theorem cartanMatrixA_def (n : ℕ) :
    cartanMatrixA n = Matrix.of fun i j : Fin n ↦
      if i = j then 2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0 := rfl

/-- Entrywise formula for `AlgebraicGeometry.cartanMatrixA`. -/
@[simp, grind =]
theorem cartanMatrixA_apply (n : ℕ) (i j : Fin n) :
    cartanMatrixA n i j =
      if i = j then 2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0 := rfl

/-- `cartanMatrixA n` agrees with the standard Dynkin Cartan matrix of type `A n`. -/
theorem cartanMatrixA_eq_dynkinType (n : ℕ) :
    cartanMatrixA n = (TauCeti.DynkinType.A n).cartanMatrix := by
  ext i j
  simp only [cartanMatrixA_apply, TauCeti.DynkinType.cartanMatrix_A, CartanMatrix.A,
    Matrix.of_apply]

/-- `cartanMatrixA n` is symmetric. -/
theorem isSymm_cartanMatrixA (n : ℕ) : (cartanMatrixA n).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, cartanMatrixA_apply]; grind

/-- The exact rational inverse of `cartanMatrixA n`, with entries
`(min i j + 1) * (n - max i j) / (n + 1)`. -/
def invCartanA (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j ↦
    (((min i.val j.val + 1) * (n - max i.val j.val) : ℕ) : ℚ) / (n + 1 : ℚ)

/-- Definitional unfolding of `AlgebraicGeometry.invCartanA`. -/
theorem invCartanA_def (n : ℕ) :
    invCartanA n = Matrix.of fun i j : Fin n ↦
      (((min i.val j.val + 1) * (n - max i.val j.val) : ℕ) : ℚ) / (n + 1 : ℚ) := rfl

/-- Entrywise formula for `AlgebraicGeometry.invCartanA`. -/
@[simp, grind =]
theorem invCartanA_apply (n : ℕ) (i j : Fin n) :
    invCartanA n i j =
      (((min i.val j.val + 1) * (n - max i.val j.val) : ℕ) : ℚ) / (n + 1 : ℚ) := rfl

/-- `invCartanA n` is symmetric. -/
theorem isSymm_invCartanA (n : ℕ) : (invCartanA n).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, invCartanA_apply, min_comm, max_comm]

/-- Every entry of `invCartanA n` is strictly positive. -/
theorem invCartanA_pos (n : ℕ) (i j : Fin n) : 0 < invCartanA n i j := by
  rw [invCartanA_apply]
  have hnum : (0 : ℚ) < (((min i.val j.val + 1) * (n - max i.val j.val) : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_pos (Nat.succ_pos _) (Nat.sub_pos_of_lt (max_lt i.isLt j.isLt))
  exact div_pos hnum (by positivity)

private lemma cartanMatrixA_mul_invCartanA_int (n : ℕ) (i k : Fin n) :
    ∑ j : Fin n, cartanMatrixA n i j *
      (((min j.val k.val + 1) * (n - max j.val k.val) : ℕ) : ℤ) =
      if i = k then (n + 1 : ℤ) else 0 := by
  let g (m : ℕ) : ℤ := (((min m k.val : ℕ) : ℤ) + 1) * ((n : ℤ) - ((max m k.val : ℕ) : ℤ))
  have hfg (j : Fin n) :
      (((min j.val k.val + 1) * (n - max j.val k.val) : ℕ) : ℤ) = g j.val := by
    simp only [g, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [Nat.cast_sub (le_of_lt (max_lt j.isLt k.isLt))]
  have hterm (j : Fin n) : cartanMatrixA n i j * g j.val =
      (if j = i then 2 * g j.val else 0) + (if j.val + 1 = i.val then -g j.val else 0) +
      (if j.val = i.val + 1 then -g j.val else 0) := by
    rw [cartanMatrixA_apply]; by_cases hji : j = i
    · subst hji; simp
    · rw [ite_eq_right (Ne.symm hji), ite_eq_right hji]
      split_ifs <;> first | (exfalso; omega) | ring
  simp_rw [hfg, hterm, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i), sum_ite_fin_succ _ i.val i.isLt,
    sum_ite_fin_val _ (i.val + 1)]
  have hi := i.isLt; have hk := k.isLt
  have hg_lt (m : ℕ) (hm : m ≤ k.val) : g m = ((m : ℤ) + 1) * ((n : ℤ) - (k.val : ℤ)) := by
    simp only [g, min_eq_left hm, max_eq_right hm]
  have hg_gt (m : ℕ) (hm : k.val ≤ m) : g m = ((k.val : ℤ) + 1) * ((n : ℤ) - (m : ℤ)) := by
    simp only [g, min_eq_right hm, max_eq_left hm]
  rw [show (if i = k then (n + 1 : ℤ) else 0) = (if i.val = k.val then (n + 1 : ℤ) else 0) by
    simp only [Fin.ext_iff]]
  rcases lt_trichotomy i.val k.val with hik | hik | hik
  · rw [ite_eq_right (ne_of_lt hik), hg_lt i.val (by omega),
      dite_eq_left (by omega : i.val + 1 < n), hg_lt (i.val + 1) (by omega)]
    split_ifs with hp
    · rw [hg_lt (i.val - 1) (by omega)]; push_cast [Nat.cast_sub hp]; ring
    · simp [show i.val = 0 by omega]
  · rw [ite_eq_left hik, hg_lt i.val (by omega)]
    split_ifs with hp hs
    · rw [hg_lt (i.val - 1) (by omega), hg_gt (i.val + 1) (by omega)]
      push_cast [Nat.cast_sub hp]; rw [hik]; ring
    · rw [hg_lt (i.val - 1) (by omega)]; push_cast [Nat.cast_sub hp]
      rw [hik, show (n : ℤ) = (k.val : ℤ) + 1 by omega]; ring
    · rw [hg_gt (i.val + 1) (by omega)]
      simp [show i.val = 0 by omega, show k.val = 0 by omega]; ring
    · simp [show i.val = 0 by omega, show k.val = 0 by omega, show n = 1 by omega]
  · rw [ite_eq_right (ne_of_gt hik), hg_gt i.val (by omega),
      dite_eq_left (by omega : 0 < i.val), hg_gt (i.val - 1) (by omega)]
    split_ifs with hs
    · rw [hg_gt (i.val + 1) (by omega)]; push_cast [Nat.cast_sub (by omega : 1 ≤ i.val)]; ring
    · push_cast [Nat.cast_sub (by omega : 1 ≤ i.val)]
      rw [show (n : ℤ) = (i.val : ℤ) + 1 by omega]; ring

/-- Right-inverse identity `cartanMatrixA n * invCartanA n = 1` over `ℚ`. -/
theorem cartanMatrixA_mul_invCartanA (n : ℕ) :
    (cartanMatrixA n).map (Int.cast : ℤ → ℚ) * invCartanA n = 1 :=
  matrix_mul_inv_of_int
    (Matrix.of fun i j : Fin n ↦ (((min i.val j.val + 1) * (n - max i.val j.val) : ℕ) : ℤ))
    (d := (n + 1 : ℤ)) (by omega) (fun i j ↦ by simp [invCartanA_apply]) (by
      ext i k
      simpa [Matrix.mul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] using
        cartanMatrixA_mul_invCartanA_int n i k)

/-- Left-inverse identity `invCartanA n * cartanMatrixA n = 1` over `ℚ`. -/
theorem invCartanA_mul_cartanMatrixA (n : ℕ) :
    invCartanA n * (cartanMatrixA n).map (Int.cast : ℤ → ℚ) = 1 :=
  mul_eq_one_of_symm ((isSymm_cartanMatrixA n).map _) (isSymm_invCartanA n)
    (cartanMatrixA_mul_invCartanA n)

/-- The negated type-$A_n$ Cartan matrix is globally negative definite over `ℚ`. -/
theorem isNegDefOn_neg_cartanMatrixA (n : ℕ) :
    (-(cartanMatrixA n).map (Int.cast : ℤ → ℚ)).IsNegDefOn Set.univ := by
  rw [cartanMatrixA_eq_dynkinType, TauCeti.DynkinType.cartanMatrix_A]
  exact isNegDefOn_neg_of_posDef (TauCeti.posDef_map_intCast_cartanMatrix_A n)

end TypeA

section TypeD

/-- The finite simply-laced Cartan matrix of type $D_n$ on `Fin n`: for $n \ge 4$, the chain
`0 - 1 - ... - (n - 3)` with fork leaves `(n - 2)` and `(n - 1)` attached to `(n - 3)`. -/
def cartanMatrixD (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦
    if i = j then 2 else if n ≤ 2 then 0
    else if (i.val + 1 = j.val ∧ j.val + 2 < n) ∨ (j.val + 1 = i.val ∧ i.val + 2 < n) ∨
        (i.val + 3 = n ∧ (j.val + 2 = n ∨ j.val + 1 = n)) ∨
        (j.val + 3 = n ∧ (i.val + 2 = n ∨ i.val + 1 = n)) then -1 else 0

/-- Definitional unfolding of `AlgebraicGeometry.cartanMatrixD`. -/
theorem cartanMatrixD_def (n : ℕ) :
    cartanMatrixD n = Matrix.of fun i j : Fin n ↦
      if i = j then 2 else if n ≤ 2 then 0
      else if (i.val + 1 = j.val ∧ j.val + 2 < n) ∨ (j.val + 1 = i.val ∧ i.val + 2 < n) ∨
          (i.val + 3 = n ∧ (j.val + 2 = n ∨ j.val + 1 = n)) ∨
          (j.val + 3 = n ∧ (i.val + 2 = n ∨ i.val + 1 = n)) then -1 else 0 := rfl

/-- Entrywise formula for `AlgebraicGeometry.cartanMatrixD`. -/
@[simp, grind =]
theorem cartanMatrixD_apply (n : ℕ) (i j : Fin n) :
    cartanMatrixD n i j =
      if i = j then 2 else if n ≤ 2 then 0
      else if (i.val + 1 = j.val ∧ j.val + 2 < n) ∨ (j.val + 1 = i.val ∧ i.val + 2 < n) ∨
          (i.val + 3 = n ∧ (j.val + 2 = n ∨ j.val + 1 = n)) ∨
          (j.val + 3 = n ∧ (i.val + 2 = n ∨ i.val + 1 = n)) then -1 else 0 := rfl

/-- Reversing the node ordering of `cartanMatrixD n` yields the standard Dynkin Cartan matrix of
type `D n` (since Mathlib's `CartanMatrix.D` numbers nodes in reverse Bourbaki order). -/
theorem cartanMatrixD_eq_dynkinType_submatrix_rev (n : ℕ) :
    (cartanMatrixD n).submatrix Fin.rev Fin.rev = (TauCeti.DynkinType.D n).cartanMatrix := by
  ext i j
  rw [Matrix.submatrix_apply, cartanMatrixD_apply, TauCeti.DynkinType.cartanMatrix_D,
    CartanMatrix.D, Matrix.of_apply]
  have hi := i.isLt; have hj := j.isLt
  simp only [Fin.ext_iff, Fin.val_rev]
  split_ifs <;> omega

/-- `cartanMatrixD n` is symmetric. -/
theorem isSymm_cartanMatrixD (n : ℕ) : (cartanMatrixD n).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, cartanMatrixD_apply]; grind

/-- The exact rational inverse of `cartanMatrixD n` (valid for `4 ≤ n`). -/
def invCartanD (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j ↦
    if i.val < n - 2 then
      if j.val < n - 2 then ((min i.val j.val + 1 : ℕ) : ℚ) else ((i.val + 1 : ℕ) : ℚ) / 2
    else
      if j.val < n - 2 then ((j.val + 1 : ℕ) : ℚ) / 2
      else if i = j then (n : ℚ) / 4 else ((n : ℚ) - 2) / 4

/-- Definitional unfolding of `AlgebraicGeometry.invCartanD`. -/
theorem invCartanD_def (n : ℕ) :
    invCartanD n = Matrix.of fun i j : Fin n ↦
      if i.val < n - 2 then
        if j.val < n - 2 then ((min i.val j.val + 1 : ℕ) : ℚ) else ((i.val + 1 : ℕ) : ℚ) / 2
      else
        if j.val < n - 2 then ((j.val + 1 : ℕ) : ℚ) / 2
        else if i = j then (n : ℚ) / 4 else ((n : ℚ) - 2) / 4 := rfl

/-- Entrywise formula for `AlgebraicGeometry.invCartanD`. -/
@[simp, grind =]
theorem invCartanD_apply (n : ℕ) (i j : Fin n) :
    invCartanD n i j =
      if i.val < n - 2 then
        if j.val < n - 2 then ((min i.val j.val + 1 : ℕ) : ℚ) else ((i.val + 1 : ℕ) : ℚ) / 2
      else
        if j.val < n - 2 then ((j.val + 1 : ℕ) : ℚ) / 2
        else if i = j then (n : ℚ) / 4 else ((n : ℚ) - 2) / 4 := rfl

/-- `invCartanD n` is symmetric. -/
theorem isSymm_invCartanD (n : ℕ) : (invCartanD n).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, invCartanD_apply]; split_ifs
  all_goals first | rfl | (rw [min_comm]) | (exfalso; tauto)

/-- For `4 ≤ n`, every entry of `invCartanD n` is strictly positive. -/
theorem invCartanD_pos {n : ℕ} (hn : 4 ≤ n) (i j : Fin n) : 0 < invCartanD n i j := by
  rw [invCartanD_apply]
  have hnQ : (4 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  split_ifs <;> first | positivity | linarith

private def invCartanDInt (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦
    if i.val < n - 2 then
      if j.val < n - 2 then 4 * ((min i.val j.val + 1 : ℕ) : ℤ) else 2 * ((i.val + 1 : ℕ) : ℤ)
    else
      if j.val < n - 2 then 2 * ((j.val + 1 : ℕ) : ℤ)
      else if i = j then (n : ℤ) else (n : ℤ) - 2

private lemma sum_cartanMatrixD_mul {n : ℕ} (hn : 4 ≤ n) (i : Fin n) (f : Fin n → ℤ) :
    ∑ j : Fin n, cartanMatrixD n i j * f j =
      if hlt : i.val < n - 3 then
        2 * f i - (if 0 < i.val then f ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
          else 0) - f ⟨i.val + 1, by omega⟩
      else if i.val = n - 3 then
        2 * f i - f ⟨n - 4, by omega⟩ - f ⟨n - 2, by omega⟩ - f ⟨n - 1, by omega⟩
      else 2 * f i - f ⟨n - 3, by omega⟩ := by
  have hi := i.isLt; have hn2 : ¬ n ≤ 2 := by omega
  by_cases hlt : i.val < n - 3
  · rw [dite_eq_left hlt]
    have hrew (j : Fin n) : cartanMatrixD n i j * f j = (if j = i then 2 * f j else 0) +
        (if j.val + 1 = i.val then -f j else 0) + (if j.val = i.val + 1 then -f j else 0) := by
      have hj := j.isLt; rw [cartanMatrixD_apply]; by_cases hji : j = i
      · subst hji; simp
      · rw [ite_eq_right (Ne.symm hji), ite_eq_right hji, ite_eq_right hn2]
        split_ifs <;> first | (exfalso; omega) | ring
    simp_rw [hrew, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i), sum_ite_fin_succ _ i.val hi,
      sum_ite_fin_val _ (i.val + 1), dite_eq_left (by omega : i.val + 1 < n)]
    split_ifs <;> ring
  · rw [dite_eq_right hlt]; by_cases heq : i.val = n - 3
    · rw [ite_eq_left heq]
      have hrew (j : Fin n) : cartanMatrixD n i j * f j = (if j = i then 2 * f j else 0) +
          (if j.val = n - 4 then -f j else 0) + (if j.val = n - 2 then -f j else 0) +
          (if j.val = n - 1 then -f j else 0) := by
        have hj := j.isLt; rw [cartanMatrixD_apply]; by_cases hji : j = i
        · subst hji; simp only [heq, ↓reduceIte]; split_ifs <;> first | (exfalso; omega) | ring
        · rw [ite_eq_right (Ne.symm hji), ite_eq_right hji, ite_eq_right hn2]
          split_ifs <;> first | (exfalso; omega) | ring
      simp_rw [hrew, Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i), sum_ite_fin_val _ (n - 4),
        sum_ite_fin_val _ (n - 2), sum_ite_fin_val _ (n - 1),
        dite_eq_left (by omega : n - 4 < n), dite_eq_left (by omega : n - 2 < n),
        dite_eq_left (by omega : n - 1 < n)]; ring
    · rw [ite_eq_right heq]
      have hrew (j : Fin n) : cartanMatrixD n i j * f j =
          (if j = i then 2 * f j else 0) + (if j.val = n - 3 then -f j else 0) := by
        have hj := j.isLt; rw [cartanMatrixD_apply]; by_cases hji : j = i
        · subst hji; simp [heq]
        · rw [ite_eq_right (Ne.symm hji), ite_eq_right hji, ite_eq_right hn2]
          split_ifs <;> first | (exfalso; omega) | ring
      simp_rw [hrew, Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i), sum_ite_fin_val _ (n - 3),
        dite_eq_left (by omega : n - 3 < n)]; ring

/-- Right-inverse identity `cartanMatrixD n * invCartanD n = 1` over `ℚ` for `4 ≤ n`. -/
theorem cartanMatrixD_mul_invCartanD {n : ℕ} (hn : 4 ≤ n) :
    (cartanMatrixD n).map (Int.cast : ℤ → ℚ) * invCartanD n = 1 := by
  refine matrix_mul_inv_of_int (invCartanDInt n) (d := 4) (by decide) (fun i j ↦ ?_) ?_
  · simp only [invCartanD_apply, invCartanDInt, Matrix.of_apply]; split_ifs <;> push_cast <;> ring
  · ext i k
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [sum_cartanMatrixD_mul hn i (fun j ↦ invCartanDInt n j k)]
    have hi := i.isLt; have hk := k.isLt
    simp only [invCartanDInt, Matrix.of_apply, Fin.ext_iff]; split_ifs <;> omega

/-- Left-inverse identity `invCartanD n * cartanMatrixD n = 1` over `ℚ` for `4 ≤ n`. -/
theorem invCartanD_mul_cartanMatrixD {n : ℕ} (hn : 4 ≤ n) :
    invCartanD n * (cartanMatrixD n).map (Int.cast : ℤ → ℚ) = 1 :=
  mul_eq_one_of_symm ((isSymm_cartanMatrixD n).map _) (isSymm_invCartanD n)
    (cartanMatrixD_mul_invCartanD hn)

/-- The negated type-$D_n$ Cartan matrix is globally negative definite over `ℚ`. -/
theorem isNegDefOn_neg_cartanMatrixD (n : ℕ) :
    (-(cartanMatrixD n).map (Int.cast : ℤ → ℚ)).IsNegDefOn Set.univ := by
  have hsub : cartanMatrixD n = (CartanMatrix.D n).submatrix Fin.rev Fin.rev := by
    rw [← TauCeti.DynkinType.cartanMatrix_D, ← cartanMatrixD_eq_dynkinType_submatrix_rev]
    ext i j; simp
  rw [hsub, ← Matrix.submatrix_map]
  exact isNegDefOn_neg_of_posDef
    ((TauCeti.posDef_map_intCast_cartanMatrix_D n).submatrix Fin.rev_injective)

end TypeD

section TypeE

/-- The finite simply-laced Cartan matrix of type $E_6$ on `Fin 6`: chain `0 - 1 - 2 - 3 - 4`
with branch node `5` attached to `2`. -/
def cartanMatrixE6 : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j ↦ if i = j then 2
    else if (i.val + 1 = j.val ∧ j.val < 5) ∨ (j.val + 1 = i.val ∧ i.val < 5) ∨
        (i.val = 2 ∧ j.val = 5) ∨ (j.val = 2 ∧ i.val = 5) then -1 else 0

/-- Definitional unfolding of `AlgebraicGeometry.cartanMatrixE6`. -/
theorem cartanMatrixE6_def :
    cartanMatrixE6 = Matrix.of fun i j : Fin 6 ↦ if i = j then 2
      else if (i.val + 1 = j.val ∧ j.val < 5) ∨ (j.val + 1 = i.val ∧ i.val < 5) ∨
          (i.val = 2 ∧ j.val = 5) ∨ (j.val = 2 ∧ i.val = 5) then -1 else 0 := rfl

/-- Entrywise formula for `AlgebraicGeometry.cartanMatrixE6`. -/
@[simp, grind =]
theorem cartanMatrixE6_apply (i j : Fin 6) :
    cartanMatrixE6 i j = if i = j then 2
      else if (i.val + 1 = j.val ∧ j.val < 5) ∨ (j.val + 1 = i.val ∧ i.val < 5) ∨
          (i.val = 2 ∧ j.val = 5) ∨ (j.val = 2 ∧ i.val = 5) then -1 else 0 := rfl

/-- `cartanMatrixE6` is symmetric. -/
theorem isSymm_cartanMatrixE6 : cartanMatrixE6.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- The finite simply-laced Cartan matrix of type $E_7$ on `Fin 7`: chain `0 - 1 - 2 - 3 - 4 - 5`
with branch node `6` attached to `2`. -/
def cartanMatrixE7 : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of fun i j ↦ if i = j then 2
    else if (i.val + 1 = j.val ∧ j.val < 6) ∨ (j.val + 1 = i.val ∧ i.val < 6) ∨
        (i.val = 2 ∧ j.val = 6) ∨ (j.val = 2 ∧ i.val = 6) then -1 else 0

/-- Definitional unfolding of `AlgebraicGeometry.cartanMatrixE7`. -/
theorem cartanMatrixE7_def :
    cartanMatrixE7 = Matrix.of fun i j : Fin 7 ↦ if i = j then 2
      else if (i.val + 1 = j.val ∧ j.val < 6) ∨ (j.val + 1 = i.val ∧ i.val < 6) ∨
          (i.val = 2 ∧ j.val = 6) ∨ (j.val = 2 ∧ i.val = 6) then -1 else 0 := rfl

/-- Entrywise formula for `AlgebraicGeometry.cartanMatrixE7`. -/
@[simp, grind =]
theorem cartanMatrixE7_apply (i j : Fin 7) :
    cartanMatrixE7 i j = if i = j then 2
      else if (i.val + 1 = j.val ∧ j.val < 6) ∨ (j.val + 1 = i.val ∧ i.val < 6) ∨
          (i.val = 2 ∧ j.val = 6) ∨ (j.val = 2 ∧ i.val = 6) then -1 else 0 := rfl

/-- `cartanMatrixE7` is symmetric. -/
theorem isSymm_cartanMatrixE7 : cartanMatrixE7.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- The finite simply-laced Cartan matrix of type $E_8$ on `Fin 8`: chain
`0 - 1 - 2 - 3 - 4 - 5 - 6` with branch node `7` attached to `2`. -/
def cartanMatrixE8 : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j ↦ if i = j then 2
    else if (i.val + 1 = j.val ∧ j.val < 7) ∨ (j.val + 1 = i.val ∧ i.val < 7) ∨
        (i.val = 2 ∧ j.val = 7) ∨ (j.val = 2 ∧ i.val = 7) then -1 else 0

/-- Definitional unfolding of `AlgebraicGeometry.cartanMatrixE8`. -/
theorem cartanMatrixE8_def :
    cartanMatrixE8 = Matrix.of fun i j : Fin 8 ↦ if i = j then 2
      else if (i.val + 1 = j.val ∧ j.val < 7) ∨ (j.val + 1 = i.val ∧ i.val < 7) ∨
          (i.val = 2 ∧ j.val = 7) ∨ (j.val = 2 ∧ i.val = 7) then -1 else 0 := rfl

/-- Entrywise formula for `AlgebraicGeometry.cartanMatrixE8`. -/
@[simp, grind =]
theorem cartanMatrixE8_apply (i j : Fin 8) :
    cartanMatrixE8 i j = if i = j then 2
      else if (i.val + 1 = j.val ∧ j.val < 7) ∨ (j.val + 1 = i.val ∧ i.val < 7) ∨
          (i.val = 2 ∧ j.val = 7) ∨ (j.val = 2 ∧ i.val = 7) then -1 else 0 := rfl

/-- `cartanMatrixE8` is symmetric. -/
theorem isSymm_cartanMatrixE8 : cartanMatrixE8.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Integer numerator matrix `3 * C_{E_6}⁻¹` for type $E_6$. -/
def invCartanE6Num : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j ↦
    (match i.val with
      | 0 => (![4, 5, 6, 4, 2, 3] : Fin 6 → ℤ) | 1 => ![5, 10, 12, 8, 4, 6]
      | 2 => ![6, 12, 18, 12, 6, 9] | 3 => ![4, 8, 12, 10, 5, 6]
      | 4 => ![2, 4, 6, 5, 4, 3] | _ => ![3, 6, 9, 6, 3, 6]) j

/-- Entrywise formula for `AlgebraicGeometry.invCartanE6Num`. -/
@[simp, grind =]
theorem invCartanE6Num_apply (i j : Fin 6) :
    invCartanE6Num i j =
      (match i.val with
        | 0 => (![4, 5, 6, 4, 2, 3] : Fin 6 → ℤ) | 1 => ![5, 10, 12, 8, 4, 6]
        | 2 => ![6, 12, 18, 12, 6, 9] | 3 => ![4, 8, 12, 10, 5, 6]
        | 4 => ![2, 4, 6, 5, 4, 3] | _ => ![3, 6, 9, 6, 3, 6]) j := rfl

/-- Integer numerator matrix `2 * C_{E_7}⁻¹` for type $E_7$. -/
def invCartanE7Num : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of fun i j ↦
    (match i.val with
      | 0 => (![4, 6, 8, 6, 4, 2, 4] : Fin 7 → ℤ) | 1 => ![6, 12, 16, 12, 8, 4, 8]
      | 2 => ![8, 16, 24, 18, 12, 6, 12] | 3 => ![6, 12, 18, 15, 10, 5, 9]
      | 4 => ![4, 8, 12, 10, 8, 4, 6] | 5 => ![2, 4, 6, 5, 4, 3, 3]
      | _ => ![4, 8, 12, 9, 6, 3, 7]) j

/-- Entrywise formula for `AlgebraicGeometry.invCartanE7Num`. -/
@[simp, grind =]
theorem invCartanE7Num_apply (i j : Fin 7) :
    invCartanE7Num i j =
      (match i.val with
        | 0 => (![4, 6, 8, 6, 4, 2, 4] : Fin 7 → ℤ) | 1 => ![6, 12, 16, 12, 8, 4, 8]
        | 2 => ![8, 16, 24, 18, 12, 6, 12] | 3 => ![6, 12, 18, 15, 10, 5, 9]
        | 4 => ![4, 8, 12, 10, 8, 4, 6] | 5 => ![2, 4, 6, 5, 4, 3, 3]
        | _ => ![4, 8, 12, 9, 6, 3, 7]) j := rfl

/-- Integer inverse matrix `C_{E_8}⁻¹` for type $E_8$. -/
def invCartanE8Num : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j ↦
    (match i.val with
      | 0 => (![4, 7, 10, 8, 6, 4, 2, 5] : Fin 8 → ℤ) | 1 => ![7, 14, 20, 16, 12, 8, 4, 10]
      | 2 => ![10, 20, 30, 24, 18, 12, 6, 15] | 3 => ![8, 16, 24, 20, 15, 10, 5, 12]
      | 4 => ![6, 12, 18, 15, 12, 8, 4, 9] | 5 => ![4, 8, 12, 10, 8, 6, 3, 6]
      | 6 => ![2, 4, 6, 5, 4, 3, 2, 3] | _ => ![5, 10, 15, 12, 9, 6, 3, 8]) j

/-- Entrywise formula for `AlgebraicGeometry.invCartanE8Num`. -/
@[simp, grind =]
theorem invCartanE8Num_apply (i j : Fin 8) :
    invCartanE8Num i j =
      (match i.val with
        | 0 => (![4, 7, 10, 8, 6, 4, 2, 5] : Fin 8 → ℤ) | 1 => ![7, 14, 20, 16, 12, 8, 4, 10]
        | 2 => ![10, 20, 30, 24, 18, 12, 6, 15] | 3 => ![8, 16, 24, 20, 15, 10, 5, 12]
        | 4 => ![6, 12, 18, 15, 12, 8, 4, 9] | 5 => ![4, 8, 12, 10, 8, 6, 3, 6]
        | 6 => ![2, 4, 6, 5, 4, 3, 2, 3] | _ => ![5, 10, 15, 12, 9, 6, 3, 8]) j := rfl

/-- The exact rational inverse of `cartanMatrixE6` (with common denominator `3`). -/
def invCartanE6 : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of fun i j ↦ (invCartanE6Num i j : ℚ) / 3

/-- Definitional unfolding of `AlgebraicGeometry.invCartanE6`. -/
theorem invCartanE6_def : invCartanE6 = Matrix.of fun i j ↦ (invCartanE6Num i j : ℚ) / 3 := rfl

/-- Entrywise formula for `AlgebraicGeometry.invCartanE6`. -/
@[simp, grind =]
theorem invCartanE6_apply (i j : Fin 6) : invCartanE6 i j = (invCartanE6Num i j : ℚ) / 3 := rfl

/-- The exact rational inverse of `cartanMatrixE7` (with common denominator `2`). -/
def invCartanE7 : Matrix (Fin 7) (Fin 7) ℚ := Matrix.of fun i j ↦ (invCartanE7Num i j : ℚ) / 2

/-- Definitional unfolding of `AlgebraicGeometry.invCartanE7`. -/
theorem invCartanE7_def : invCartanE7 = Matrix.of fun i j ↦ (invCartanE7Num i j : ℚ) / 2 := rfl

/-- Entrywise formula for `AlgebraicGeometry.invCartanE7`. -/
@[simp, grind =]
theorem invCartanE7_apply (i j : Fin 7) : invCartanE7 i j = (invCartanE7Num i j : ℚ) / 2 := rfl

/-- The exact rational (in fact integral) inverse of `cartanMatrixE8`. -/
def invCartanE8 : Matrix (Fin 8) (Fin 8) ℚ := Matrix.of fun i j ↦ (invCartanE8Num i j : ℚ)

/-- Definitional unfolding of `AlgebraicGeometry.invCartanE8`. -/
theorem invCartanE8_def : invCartanE8 = Matrix.of fun i j ↦ (invCartanE8Num i j : ℚ) := rfl

/-- Entrywise formula for `AlgebraicGeometry.invCartanE8`. -/
@[simp, grind =]
theorem invCartanE8_apply (i j : Fin 8) : invCartanE8 i j = (invCartanE8Num i j : ℚ) := rfl

private lemma isNegDefOn_of_submatrix {n : ℕ} {C D : Matrix (Fin n) (Fin n) ℤ} {f : Fin n → Fin n}
    (hf : Function.Injective f) (hsub : C = D.submatrix f f)
    (hpd : (D.map (Int.cast : ℤ → ℚ)).PosDef) :
    (-C.map (Int.cast : ℤ → ℚ)).IsNegDefOn Set.univ := by
  rw [hsub, ← Matrix.submatrix_map]; exact isNegDefOn_neg_of_posDef (hpd.submatrix hf)

/-- `invCartanE6` is symmetric. -/
theorem isSymm_invCartanE6 : invCartanE6.IsSymm := by
  have h : invCartanE6Num.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> decide
  ext i j; simp only [Matrix.transpose_apply, invCartanE6_apply, h.apply]

/-- Every entry of `invCartanE6` is strictly positive. -/
theorem invCartanE6_pos (i j : Fin 6) : 0 < invCartanE6 i j := by
  have h : 0 < invCartanE6Num i j := by fin_cases i <;> fin_cases j <;> decide
  rw [invCartanE6_apply]; exact div_pos (by exact_mod_cast h) (by norm_num)

/-- Right-inverse identity `cartanMatrixE6 * invCartanE6 = 1` over `ℚ`. -/
theorem cartanMatrixE6_mul_invCartanE6 :
    cartanMatrixE6.map (Int.cast : ℤ → ℚ) * invCartanE6 = 1 :=
  matrix_mul_inv_of_int invCartanE6Num (d := 3) (by decide) (fun _ _ ↦ rfl)
    (by ext i j; fin_cases i <;> fin_cases j <;> decide)

/-- Left-inverse identity `invCartanE6 * cartanMatrixE6 = 1` over `ℚ`. -/
theorem invCartanE6_mul_cartanMatrixE6 :
    invCartanE6 * cartanMatrixE6.map (Int.cast : ℤ → ℚ) = 1 :=
  mul_eq_one_of_symm (isSymm_cartanMatrixE6.map _) isSymm_invCartanE6
    cartanMatrixE6_mul_invCartanE6

/-- The negated type-$E_6$ Cartan matrix is globally negative definite over `ℚ`. -/
theorem isNegDefOn_neg_cartanMatrixE6 :
    (-cartanMatrixE6.map (Int.cast : ℤ → ℚ)).IsNegDefOn Set.univ :=
  isNegDefOn_of_submatrix (f := ![0, 2, 3, 4, 5, 1]) (by decide)
    (by ext i j; fin_cases i <;> fin_cases j <;> decide)
    TauCeti.posDef_map_intCast_cartanMatrix_E6

/-- `invCartanE7` is symmetric. -/
theorem isSymm_invCartanE7 : invCartanE7.IsSymm := by
  have h : invCartanE7Num.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> decide
  ext i j; simp only [Matrix.transpose_apply, invCartanE7_apply, h.apply]

/-- Every entry of `invCartanE7` is strictly positive. -/
theorem invCartanE7_pos (i j : Fin 7) : 0 < invCartanE7 i j := by
  have h : 0 < invCartanE7Num i j := by fin_cases i <;> fin_cases j <;> decide
  rw [invCartanE7_apply]; exact div_pos (by exact_mod_cast h) (by norm_num)

/-- Right-inverse identity `cartanMatrixE7 * invCartanE7 = 1` over `ℚ`. -/
theorem cartanMatrixE7_mul_invCartanE7 :
    cartanMatrixE7.map (Int.cast : ℤ → ℚ) * invCartanE7 = 1 :=
  matrix_mul_inv_of_int invCartanE7Num (d := 2) (by decide) (fun _ _ ↦ rfl)
    (by ext i j; fin_cases i <;> fin_cases j <;> decide)

/-- Left-inverse identity `invCartanE7 * cartanMatrixE7 = 1` over `ℚ`. -/
theorem invCartanE7_mul_cartanMatrixE7 :
    invCartanE7 * cartanMatrixE7.map (Int.cast : ℤ → ℚ) = 1 :=
  mul_eq_one_of_symm (isSymm_cartanMatrixE7.map _) isSymm_invCartanE7
    cartanMatrixE7_mul_invCartanE7

/-- The negated type-$E_7$ Cartan matrix is globally negative definite over `ℚ`. -/
theorem isNegDefOn_neg_cartanMatrixE7 :
    (-cartanMatrixE7.map (Int.cast : ℤ → ℚ)).IsNegDefOn Set.univ :=
  isNegDefOn_of_submatrix (f := ![0, 2, 3, 4, 5, 6, 1]) (by decide)
    (by ext i j; fin_cases i <;> fin_cases j <;> decide)
    TauCeti.posDef_map_intCast_cartanMatrix_E7

/-- `invCartanE8` is symmetric. -/
theorem isSymm_invCartanE8 : invCartanE8.IsSymm := by
  have h : invCartanE8Num.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> decide
  ext i j; simp only [Matrix.transpose_apply, invCartanE8_apply, h.apply]

/-- Every entry of `invCartanE8` is strictly positive. -/
theorem invCartanE8_pos (i j : Fin 8) : 0 < invCartanE8 i j := by
  have h : 0 < invCartanE8Num i j := by fin_cases i <;> fin_cases j <;> decide
  rw [invCartanE8_apply]; exact_mod_cast h

/-- Right-inverse identity `cartanMatrixE8 * invCartanE8 = 1` over `ℚ`. -/
theorem cartanMatrixE8_mul_invCartanE8 :
    cartanMatrixE8.map (Int.cast : ℤ → ℚ) * invCartanE8 = 1 :=
  matrix_mul_inv_of_int invCartanE8Num (d := 1) (by decide)
    (fun i j ↦ by simp [invCartanE8_apply]) (by ext i j; fin_cases i <;> fin_cases j <;> decide)

/-- Left-inverse identity `invCartanE8 * cartanMatrixE8 = 1` over `ℚ`. -/
theorem invCartanE8_mul_cartanMatrixE8 :
    invCartanE8 * cartanMatrixE8.map (Int.cast : ℤ → ℚ) = 1 :=
  mul_eq_one_of_symm (isSymm_cartanMatrixE8.map _) isSymm_invCartanE8
    cartanMatrixE8_mul_invCartanE8

/-- The negated type-$E_8$ Cartan matrix is globally negative definite over `ℚ`. -/
theorem isNegDefOn_neg_cartanMatrixE8 :
    (-cartanMatrixE8.map (Int.cast : ℤ → ℚ)).IsNegDefOn Set.univ :=
  isNegDefOn_of_submatrix (f := ![0, 2, 3, 4, 5, 6, 7, 1]) (by decide)
    (by ext i j; fin_cases i <;> fin_cases j <;> decide)
    TauCeti.posDef_map_intCast_cartanMatrix_E8

end TypeE

/-! ### Section 2: Du Val Minimal Resolution Pullback Coefficients and Sharp Bounds -/

section PullbackBounds

/-- For type $A_n$ and any indices `i, i₀ : Fin n`, `(n + 1) * invCartanA n i i₀` is a positive
integer bounded above by `(n + 1) ^ 2 / 4`. -/
theorem exists_nat_mul_invCartanA_le (n : ℕ) (i i₀ : Fin n) :
    ∃ k : ℕ, 0 < k ∧ k ≤ (n + 1) ^ 2 / 4 ∧ (n + 1 : ℚ) * invCartanA n i i₀ = (k : ℚ) := by
  let a : ℕ := min i.val i₀.val + 1
  let b : ℕ := n - max i.val i₀.val
  refine ⟨a * b, Nat.mul_pos (Nat.succ_pos _) (Nat.sub_pos_of_lt (max_lt i.isLt i₀.isLt)), ?_, ?_⟩
  · have hsum : a + b ≤ n + 1 := by
      have := min_le_max (a := i.val) (b := i₀.val); have := max_lt i.isLt i₀.isLt; omega
    have h4 : 4 * (a * b) ≤ (n + 1) ^ 2 :=
      (by zify; nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))] : 4 * (a * b) ≤ (a + b) ^ 2).trans
        (Nat.pow_le_pow_left hsum 2)
    omega
  · rw [invCartanA_apply, mul_div_cancel₀ _ (by positivity : (n + 1 : ℚ) ≠ 0)]

/-- For type $A_n$ and an endpoint minuscule node `i₀` (`i₀ = 0` or `i₀ = n - 1`),
`(n + 1) * invCartanA n i i₀` is a positive integer at most `n`. -/
theorem exists_nat_mul_invCartanA_le_of_endpoint {n : ℕ} (i i₀ : Fin n)
    (hi₀ : i₀.val = 0 ∨ i₀.val + 1 = n) :
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ (n + 1 : ℚ) * invCartanA n i i₀ = (k : ℚ) := by
  refine ⟨(min i.val i₀.val + 1) * (n - max i.val i₀.val),
    Nat.mul_pos (Nat.succ_pos _) (Nat.sub_pos_of_lt (max_lt i.isLt i₀.isLt)), ?_, ?_⟩
  · have hi := i.isLt
    rcases hi₀ with h0 | hlast
    · rw [h0, min_eq_right (Nat.zero_le _), max_eq_left (Nat.zero_le _)]; omega
    · have hle : i.val ≤ i₀.val := by omega
      rw [min_eq_left hle, max_eq_right hle, show n - i₀.val = 1 by omega]; omega
  · rw [invCartanA_apply, mul_div_cancel₀ _ (by positivity : (n + 1 : ℚ) ≠ 0)]

/-- Sharpness counterexample for $A_3$: at `i₀ = 1`, `4 * invCartanA 3 1 1 = 4 > 3`. -/
theorem invCartanA_three_sharp :
    (4 : ℚ) * invCartanA 3 1 1 = 4 ∧ (3 : ℚ) < 4 * invCartanA 3 1 1 :=
  ⟨by rw [invCartanA_apply]; norm_num, by rw [invCartanA_apply]; norm_num⟩

/-- Sharpness counterexample for $A_4$: at `i₀ = 1`, `5 * invCartanA 4 1 1 = 6 > 4`. -/
theorem invCartanA_four_sharp :
    (5 : ℚ) * invCartanA 4 1 1 = 6 ∧ (4 : ℚ) < 5 * invCartanA 4 1 1 :=
  ⟨by rw [invCartanA_apply]; norm_num, by rw [invCartanA_apply]; norm_num⟩

/-- For type $D_n$ (`4 ≤ n`) and any minuscule node `i₀ ∈ {0, n - 2, n - 1}`,
`4 * invCartanD n i i₀` is a positive integer at most `2 * n - 4`. -/
theorem exists_nat_four_mul_invCartanD_le_of_minuscule {n : ℕ} (hn : 4 ≤ n) (i i₀ : Fin n)
    (hi₀ : i₀.val = 0 ∨ i₀.val = n - 2 ∨ i₀.val = n - 1) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 2 * n - 4 ∧ (4 : ℚ) * invCartanD n i i₀ = (k : ℚ) := by
  rw [invCartanD_apply]; have hi := i.isLt
  rcases hi₀ with h0 | hfork
  · have hlt0 : (0 : ℕ) < n - 2 := by omega
    by_cases hi2 : i.val < n - 2
    · exact ⟨4, by omega, by omega, by
        simp only [hi2, h0, hlt0, ↓reduceIte, min_eq_right (Nat.zero_le _)]; norm_num⟩
    · exact ⟨2, by omega, by omega, by simp only [hi2, h0, hlt0, ↓reduceIte]; norm_num⟩
  · have hge : ¬ i₀.val < n - 2 := by omega
    by_cases hi2 : i.val < n - 2
    · exact ⟨2 * (i.val + 1), by omega, by omega, by
        simp only [hi2, hge, ↓reduceIte]; push_cast; ring⟩
    · by_cases heq : i = i₀
      · exact ⟨n, by omega, by omega, by simp only [hge, heq, ↓reduceIte]; ring⟩
      · exact ⟨n - 2, by omega, by omega, by
          simp only [hi2, hge, heq, ↓reduceIte]; rw [Nat.cast_sub (by omega)]; norm_num; ring⟩

/-- For type $D_n$ (`4 ≤ n`), `4 * invCartanD n i i₀` is a positive integer at most `n` whenever
`i₀ = 0` (tail minuscule node) or `n = 4` (any minuscule node of $D_4$). -/
theorem exists_nat_four_mul_invCartanD_le_of_tail_or_four {n : ℕ} (hn : 4 ≤ n) (i i₀ : Fin n)
    (hi₀ : i₀.val = 0 ∨ (n = 4 ∧ (i₀.val = 2 ∨ i₀.val = 3))) :
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ (4 : ℚ) * invCartanD n i i₀ = (k : ℚ) := by
  rcases hi₀ with h0 | ⟨rfl, h4⟩
  · rw [invCartanD_apply]; have hlt0 : (0 : ℕ) < n - 2 := by omega
    by_cases hi2 : i.val < n - 2
    · exact ⟨4, by omega, hn, by
        simp only [hi2, h0, hlt0, ↓reduceIte, min_eq_right (Nat.zero_le _)]; norm_num⟩
    · exact ⟨2, by omega, by omega, by simp only [hi2, h0, hlt0, ↓reduceIte]; norm_num⟩
  · obtain ⟨k, hpos, hle, heq⟩ :=
      exists_nat_four_mul_invCartanD_le_of_minuscule (le_refl 4) i i₀ (Or.inr h4)
    exact ⟨k, hpos, by omega, heq⟩

/-- Sharpness counterexample for $D_5$: at `i₀ = 3`, `4 * invCartanD 5 2 3 = 6 > 5`. -/
theorem invCartanD_five_sharp :
    (4 : ℚ) * invCartanD 5 2 3 = 6 ∧ (5 : ℚ) < 4 * invCartanD 5 2 3 :=
  ⟨by rw [invCartanD_apply]; norm_num, by rw [invCartanD_apply]; norm_num⟩

/-- For type $E_6$ and either minuscule node `i₀ ∈ {0, 4}`, `3 * invCartanE6 i i₀` is a positive
integer at most `6`. -/
theorem exists_nat_three_mul_invCartanE6_le_six (i i₀ : Fin 6) (hi₀ : i₀ = 0 ∨ i₀ = 4) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 6 ∧ (3 : ℚ) * invCartanE6 i i₀ = (k : ℚ) := by
  have hpos : 0 < invCartanE6Num i i₀ := by fin_cases i <;> fin_cases i₀ <;> decide
  have hle : invCartanE6Num i i₀ ≤ 6 := by rcases hi₀ with rfl | rfl <;> fin_cases i <;> decide
  refine ⟨(invCartanE6Num i i₀).toNat, by omega, by omega, ?_⟩
  rw [show ((invCartanE6Num i i₀).toNat : ℚ) = (invCartanE6Num i i₀ : ℚ) by
    exact_mod_cast Int.toNat_of_nonneg hpos.le, invCartanE6_apply]; ring

/-- For type $E_7$ and its unique minuscule node `i₀ = 5`, `2 * invCartanE7 i 5` is a positive
integer at most `6` (hence at most `7`). -/
theorem exists_nat_two_mul_invCartanE7_le_six (i : Fin 7) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 6 ∧ (2 : ℚ) * invCartanE7 i 5 = (k : ℚ) := by
  have hpos : 0 < invCartanE7Num i 5 := by fin_cases i <;> decide
  have hle : invCartanE7Num i 5 ≤ 6 := by fin_cases i <;> decide
  refine ⟨(invCartanE7Num i 5).toNat, by omega, by omega, ?_⟩
  rw [show ((invCartanE7Num i 5).toNat : ℚ) = (invCartanE7Num i 5 : ℚ) by
    exact_mod_cast Int.toNat_of_nonneg hpos.le, invCartanE7_apply]; ring

/-- Every entry of `invCartanE8` is a positive integer (factoriality of $E_8$). -/
theorem exists_pos_nat_invCartanE8 (i j : Fin 8) :
    ∃ k : ℕ, 0 < k ∧ invCartanE8 i j = (k : ℚ) := by
  have hpos : 0 < invCartanE8Num i j := by fin_cases i <;> fin_cases j <;> decide
  refine ⟨(invCartanE8Num i j).toNat, by omega, ?_⟩
  rw [show ((invCartanE8Num i j).toNat : ℚ) = (invCartanE8Num i j : ℚ) by
    exact_mod_cast Int.toNat_of_nonneg hpos.le, invCartanE8_apply]

/-- The fundamental cycle $Z = (2, 4, 6, 5, 4, 3, 2, 3)$ on the minimal resolution of $E_8$. -/
def fundamentalCycleE8 : Fin 8 → ℤ := ![2, 4, 6, 5, 4, 3, 2, 3]

/-- Definitional unfolding of `AlgebraicGeometry.fundamentalCycleE8`. -/
theorem fundamentalCycleE8_def : fundamentalCycleE8 = ![2, 4, 6, 5, 4, 3, 2, 3] := rfl

/-- Entrywise formula for `AlgebraicGeometry.fundamentalCycleE8`. -/
@[simp, grind =]
theorem fundamentalCycleE8_apply (i : Fin 8) :
    fundamentalCycleE8 i = (![2, 4, 6, 5, 4, 3, 2, 3] : Fin 8 → ℤ) i := rfl

/-- Every multiplicity in the $E_8$ fundamental cycle is at least `2`. -/
theorem two_le_fundamentalCycleE8 (i : Fin 8) : 2 ≤ fundamentalCycleE8 i := by
  fin_cases i <;> decide

/-- The $E_8$ fundamental cycle satisfies `0 ≤ (cartanMatrixE8 *ᵥ fundamentalCycleE8) i`. -/
theorem cartanMatrixE8_mulVec_fundamentalCycleE8_nonneg (i : Fin 8) :
    0 ≤ (cartanMatrixE8 *ᵥ fundamentalCycleE8) i := by fin_cases i <;> decide

end PullbackBounds

/-! ### Section 3: Non-Negative-Definite `(-2)`-Graph Nef-Weight Theorem -/

section NegTwoGraph

private lemma quad_nonneg_of_row_nonneg {r : ℕ} {M : Matrix (Fin r) (Fin r) ℤ} {γ : Fin r → ℕ}
    (hrow : ∀ i, 0 ≤ ∑ j, M i j * (γ j : ℤ)) :
    0 ≤ ∑ i, ∑ j, (γ i : ℤ) * M i j * (γ j : ℤ) := by
  rw [show ∑ i, ∑ j, (γ i : ℤ) * M i j * (γ j : ℤ) =
      ∑ i, (γ i : ℤ) * ∑ j, M i j * (γ j : ℤ) from Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (Int.natCast_nonneg _) (hrow i)

private lemma exists_nef_of_graph_weight {r : ℕ} {M : Matrix (Fin r) (Fin r) ℤ}
    (hDiag : ∀ i, M i i = -2) (hOff : ∀ i j, i ≠ j → 0 ≤ M i j)
    {G : SimpleGraph (Fin r)} [DecidableRel G.Adj] (hG : ∀ i j, G.Adj i j → M i j = 1)
    {γ : Fin r → ℕ} (hpos : ∃ i, 0 < γ i) (hle : ∀ i, γ i ≤ 6)
    (hsub : ∀ i, 2 * γ i ≤ ∑ j ∈ G.neighborFinset i, γ j) :
    ∃ γ' : Fin r → ℕ, (∃ i, 0 < γ' i) ∧ (∀ i, γ' i ≤ 6) ∧
      (∀ i, 0 ≤ ∑ j, M i j * (γ' j : ℤ)) ∧ 0 ≤ ∑ i, ∑ j, (γ' i : ℤ) * M i j * (γ' j : ℤ) := by
  have hrow (i : Fin r) : 0 ≤ ∑ j, M i j * (γ j : ℤ) := by
    have hsplit := (Finset.add_sum_erase Finset.univ (fun j ↦ M i j * (γ j : ℤ))
      (Finset.mem_univ i)).symm
    have hnb : G.neighborFinset i ⊆ Finset.univ.erase i := fun j hj ↦
      Finset.mem_erase.mpr ⟨((SimpleGraph.mem_neighborFinset G i j).mp hj).ne.symm,
        Finset.mem_univ j⟩
    have hsum_le : ∑ j ∈ G.neighborFinset i, (γ j : ℤ) ≤
        ∑ j ∈ Finset.univ.erase i, M i j * (γ j : ℤ) :=
      (Finset.sum_congr rfl fun j hj ↦ by
        rw [hG i j ((SimpleGraph.mem_neighborFinset G i j).mp hj), one_mul]).trans_le <|
      Finset.sum_le_sum_of_subset_of_nonneg hnb fun j hj _ ↦
        mul_nonneg (hOff i j (Finset.ne_of_mem_erase hj).symm) (Int.natCast_nonneg _)
    have h2 : 2 * (γ i : ℤ) ≤ ∑ j ∈ G.neighborFinset i, (γ j : ℤ) := by exact_mod_cast hsub i
    rw [hsplit, hDiag i]; linarith
  exact ⟨γ, hpos, hle, hrow, quad_nonneg_of_row_nonneg hrow⟩

private lemma sum_filter_eq_sum_subtype {α β : Type*} [Fintype α] [AddCommMonoid β]
    (p : α → Prop) [DecidablePred p] (f : α → β) :
    ∑ a ∈ Finset.univ.filter p, f a = ∑ a : {x : α // p x}, f a.val :=
  (Finset.sum_bij (fun (a : {x : α // p x}) _ ↦ a.val)
    (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.property⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun b hb ↦ ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

private lemma exists_component_not_posDef {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hSymm : A.IsSymm) (hNotPD : ¬ (A.map (Int.cast : ℤ → ℚ)).PosDef) :
    ∃ C : (TauCeti.diagramGraph A).ConnectedComponent,
      ¬ ((A.submatrix (Subtype.val : ↑C.supp → Fin r) Subtype.val).map
          (Int.cast : ℤ → ℚ)).PosDef := by
  classical
  let G := TauCeti.diagramGraph A
  by_contra hall; push Not at hall; apply hNotPD; rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (hSymm.map _), fun x hx ↦ ?_⟩
  have hzero (i j : Fin r) (hne : G.connectedComponentMk i ≠ G.connectedComponentMk j) :
      A i j = 0 := by
    by_contra hA; exact hne (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      (TauCeti.diagramGraph_adj.mpr ⟨fun h ↦ hne (congrArg _ h), hA, by rwa [hSymm.apply i j]⟩))
  have hfiber (i : Fin r) : ∑ j : Fin r, (A i j : ℚ) * x j =
      ∑ j ∈ Finset.univ.filter (fun j ↦ j ∈ (G.connectedComponentMk i).supp),
        (A i j : ℚ) * x j := by
    rw [← Finset.sum_subset
      (Finset.filter_subset (fun j ↦ j ∈ (G.connectedComponentMk i).supp) Finset.univ)]
    intro j _ hj; rw [Finset.mem_filter] at hj
    simp [hzero i j (fun h ↦ hj ⟨Finset.mem_univ j, h.symm⟩)]
  have hcomp_sum : star x ⬝ᵥ (A.map (Int.cast : ℤ → ℚ)) *ᵥ x =
      ∑ C : G.ConnectedComponent, (fun v : ↑C.supp ↦ x v.val) ⬝ᵥ
        (((A.submatrix (Subtype.val : ↑C.supp → Fin r) Subtype.val).map
          (Int.cast : ℤ → ℚ)) *ᵥ (fun v : ↑C.supp ↦ x v.val)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, star_trivial]
    trans ∑ C : G.ConnectedComponent,
        ∑ i ∈ Finset.univ.filter (fun i ↦ G.connectedComponentMk i = C),
          x i * ∑ j : Fin r, (A i j : ℚ) * x j
    · exact (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
    · refine Finset.sum_congr rfl fun C _ ↦ ?_
      rw [show Finset.univ.filter (fun i ↦ G.connectedComponentMk i = C) =
          Finset.univ.filter (fun i ↦ i ∈ C.supp) from Finset.filter_congr fun _ _ ↦ Iff.rfl,
        sum_filter_eq_sum_subtype (fun i ↦ i ∈ C.supp)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hiC : G.connectedComponentMk i.val = C := i.property
      rw [hfiber i.val, hiC, sum_filter_eq_sum_subtype (fun j ↦ j ∈ C.supp)]; rfl
  rw [hcomp_sum]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin r, x i₀ ≠ 0 := Function.ne_iff.mp hx
  let C₀ := G.connectedComponentMk i₀
  refine Finset.sum_pos' (fun C _ ↦ ?_) ⟨C₀, Finset.mem_univ C₀, ?_⟩
  · by_cases hC : (fun v : ↑C.supp ↦ x v.val) = 0
    · simp [hC]
    · exact le_of_lt (by simpa [star_trivial] using (hall C).dotProduct_mulVec_pos hC)
  · have hC₀ : (fun v : ↑C₀.supp ↦ x v.val) ≠ 0 := fun h0 ↦ hi₀ (congrFun h0 ⟨i₀, rfl⟩)
    simpa [star_trivial] using (hall C₀).dotProduct_mulVec_pos hC₀

private lemma exists_weight_of_not_isAcyclic {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hnot : ¬ H.IsAcyclic) :
    ∃ γ : V → ℕ, (∃ v, 0 < γ v) ∧ (∀ v, γ v ≤ 6) ∧
      ∀ v, 2 * γ v ≤ ∑ w ∈ H.neighborFinset v, γ w := by
  classical
  obtain ⟨n, hn, ⟨c⟩⟩ := SimpleGraph.exists_isContained_affineDynkinType_A_of_not_isAcyclic hnot
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  let γ : V → ℕ := fun v ↦ if v ∈ Set.range c then 1 else 0
  have hγ_mem (a : Fin (TauCeti.AffineDynkinType.A (k + 2)).nodes) : γ (c a) = 1 :=
    ite_eq_left (Set.mem_range_self a)
  refine ⟨γ, ⟨c 0, by rw [hγ_mem]; omega⟩, fun v ↦ by simp only [γ]; split_ifs <;> omega,
    fun v ↦ ?_⟩
  by_cases hv : v ∈ Set.range c
  · obtain ⟨a, rfl⟩ := hv; rw [hγ_mem a]
    let a' : Fin (k + 3) := a
    let b₁ : Fin (k + 3) := a' + 1
    let b₂ : Fin (k + 3) := a' - 1
    have hbne : b₁ ≠ b₂ := fun h ↦ by
      have h2 : (1 : Fin (k + 3)) + 1 = 0 := by
        calc
          (1 : Fin (k + 3)) + 1 = (a' + 1) - (a' - 1) := by abel
          _ = 0 := sub_eq_zero.mpr h
      have hval := congrArg Fin.val h2
      simp only [Fin.val_add, Fin.val_one', Fin.val_zero,
        Nat.mod_eq_of_lt (by omega : 1 < k + 3),
        Nat.mod_eq_of_lt (by omega : 2 < k + 3)] at hval
      omega
    have hadj (b : Fin (k + 3)) (h : a' - b = 1 ∨ b - a' = 1) : H.Adj (c a) (c b) := by
      refine c.toHom.map_rel ?_
      rw [TauCeti.AffineDynkinType.graph_A]
      exact (SimpleGraph.cycleGraph_adj (n := k + 1) (u := a') (v := b)).mpr h
    have h1 : H.Adj (c a) (c b₁) := hadj b₁ (Or.inr (add_sub_cancel_left a' 1))
    have h2 : H.Adj (c a) (c b₂) := hadj b₂ (Or.inl (sub_sub_cancel a' 1))
    have hsub : ({c b₁, c b₂} : Finset V) ⊆ H.neighborFinset (c a) := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr h1
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr h2
    calc
      2 * 1 = γ (c b₁) + γ (c b₂) := by rw [hγ_mem b₁, hγ_mem b₂]
      _ = ∑ w ∈ ({c b₁, c b₂} : Finset V), γ w := (Finset.sum_pair (c.injective.ne hbne)).symm
      _ ≤ ∑ w ∈ H.neighborFinset (c a), γ w := Finset.sum_le_sum_of_subset hsub
  · have hγv : γ v = 0 := ite_eq_right hv; rw [hγv]; simp

private lemma exists_weight_of_four_le_degree {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {v : V} (hv : 4 ≤ H.degree v) :
    ∃ γ : V → ℕ, (∃ x, 0 < γ x) ∧ (∀ x, γ x ≤ 6) ∧
      ∀ x, 2 * γ x ≤ ∑ w ∈ H.neighborFinset x, γ w := by
  classical
  let γ : V → ℕ := fun x ↦ if x = v then 2 else if H.Adj v x then 1 else 0
  refine ⟨γ, ⟨v, by simp [γ]⟩, fun x ↦ by simp only [γ]; split_ifs <;> omega, fun x ↦ ?_⟩
  by_cases hxv : x = v
  · subst hxv
    have hsum : ∑ w ∈ H.neighborFinset x, γ w = H.degree x := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl fun w hw ↦ by
        have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
        simp [γ, hadj.ne.symm, hadj]
    simp [γ, hsum]; omega
  · by_cases hadj : H.Adj v x
    · rw [show γ x = 1 by simp [γ, hxv, hadj]]
      exact (show 2 * 1 = γ v by simp [γ]).trans_le <| Finset.single_le_sum
        (fun _ _ ↦ Nat.zero_le _) ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm)
    · simp [γ, hxv, hadj]

private lemma exists_weight_of_two_degree_three {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hconn : H.Connected)
    {u v : V} (huv : u ≠ v) (hu : 3 ≤ H.degree u) (hv : 3 ≤ H.degree v) :
    ∃ γ : V → ℕ, (∃ x, 0 < γ x) ∧ (∀ x, γ x ≤ 6) ∧
      ∀ x, 2 * γ x ≤ ∑ w ∈ H.neighborFinset x, γ w := by
  classical
  obtain ⟨w⟩ := hconn u v
  let p : H.Walk u v := w.toPath.val; have hp : p.IsPath := w.toPath.property
  have hplen : 0 < p.length := by
    by_contra h0; exact huv (SimpleGraph.Walk.eq_of_length_eq_zero (p := p) (by omega))
  let γ : V → ℕ := fun x ↦
    if x ∈ p.support then 2 else if H.Adj u x ∨ H.Adj v x then 1 else 0
  have hγ_end (e : V) (hdeg : 3 ≤ H.degree e) (hnb : ∃ y, H.Adj e y ∧ y ∈ p.support)
      (hge1 : ∀ y, H.Adj e y → 1 ≤ γ y) : 4 ≤ ∑ y ∈ H.neighborFinset e, γ y := by
    obtain ⟨y₀, hadj0, hy0p⟩ := hnb
    have hy0_mem : y₀ ∈ H.neighborFinset e := (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj0
    have hsplit := (Finset.add_sum_erase (H.neighborFinset e) γ hy0_mem).symm
    have hcard : 2 ≤ ((H.neighborFinset e).erase y₀).card := by
      rw [Finset.card_erase_of_mem hy0_mem, SimpleGraph.card_neighborFinset_eq_degree]; omega
    have hrest : 2 ≤ ∑ y ∈ (H.neighborFinset e).erase y₀, γ y :=
      hcard.trans <| (Finset.card_eq_sum_ones _).trans_le <| Finset.sum_le_sum fun y hy ↦
        hge1 y ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hy))
    have hγ0 : γ y₀ = 2 := by simp [γ, hy0p]
    omega
  refine ⟨γ, ⟨u, by simp [γ]⟩, fun x ↦ by simp only [γ]; split_ifs <;> omega, fun x ↦ ?_⟩
  by_cases hxp : x ∈ p.support
  · rw [show γ x = 2 by simp [γ, hxp]]
    by_cases hxu : x = u
    · subst hxu; exact hγ_end x hu ⟨p.getVert 1, by simpa using p.adj_getVert_succ (i := 0) hplen,
        p.getVert_mem_support 1⟩ (fun y hy ↦ by simp only [γ]; split_ifs <;> tauto)
    · by_cases hxv : x = v
      · subst hxv
        have hadj := p.adj_getVert_succ (i := p.length - 1) (by omega)
        rw [Nat.sub_add_cancel hplen, p.getVert_length] at hadj
        exact hγ_end x hv ⟨p.getVert (p.length - 1), hadj.symm, p.getVert_mem_support _⟩
          (fun y hy ↦ by simp only [γ]; split_ifs <;> tauto)
      · obtain ⟨k, rfl, hkle⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hxp
        have hk0 : 0 < k := by
          by_contra h0; exact hxu (by rw [show k = 0 by omega, p.getVert_zero])
        have hklt : k < p.length := by
          by_contra hge; exact hxv (by rw [show k = p.length by omega, p.getVert_length])
        let y₁ := p.getVert (k - 1); let y₂ := p.getVert (k + 1)
        have hy₁ : H.Adj (p.getVert k) y₁ := by
          have hadj := p.adj_getVert_succ (i := k - 1) (by omega)
          rw [Nat.sub_add_cancel hk0] at hadj; exact hadj.symm
        have hy₂ : H.Adj (p.getVert k) y₂ := p.adj_getVert_succ hklt
        have hne12 : y₁ ≠ y₂ := fun hEq ↦ by
          have hlen_s := p.length_support
          have h1 : p.support[k - 1]'(by omega) = y₁ :=
            (p.getVert_eq_support_getElem (by omega)).symm
          have h2 : p.support[k + 1]'(by omega) = y₂ :=
            (p.getVert_eq_support_getElem (by omega)).symm
          have hidx := (List.Nodup.getElem_inj_iff hp.support_nodup).mp
            (h1.trans (hEq.trans h2.symm))
          omega
        have hsub : ({y₁, y₂} : Finset V) ⊆ H.neighborFinset (p.getVert k) := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hy₁
          · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hy₂
        calc
          2 * 2 = γ y₁ + γ y₂ := by
            simp [γ, y₁, y₂, p.getVert_mem_support (k - 1), p.getVert_mem_support (k + 1)]
          _ = ∑ y ∈ ({y₁, y₂} : Finset V), γ y := (Finset.sum_pair hne12).symm
          _ ≤ ∑ y ∈ H.neighborFinset (p.getVert k), γ y := Finset.sum_le_sum_of_subset hsub
  · by_cases hadj : H.Adj u x ∨ H.Adj v x
    · rw [show γ x = 1 by simp [γ, hxp, hadj]]
      rcases hadj with hux | hvx
      · exact (show 2 * 1 = γ u by simp [γ]).trans_le <| Finset.single_le_sum
          (fun _ _ ↦ Nat.zero_le _) ((SimpleGraph.mem_neighborFinset _ _ _).mpr hux.symm)
      · exact (show 2 * 1 = γ v by simp [γ]).trans_le <| Finset.single_le_sum
          (fun _ _ ↦ Nat.zero_le _) ((SimpleGraph.mem_neighborFinset _ _ _).mpr hvx.symm)
    · simp [γ, hxp, hadj]

private lemma starCartanMatrix_cast_apply {ℓ₁ ℓ₂ : Fin 3 → ℕ} (h : ℓ₁ = ℓ₂)
    (u v : TauCeti.StarIndex ℓ₁) :
    TauCeti.starCartanMatrix ℓ₁ u v =
      TauCeti.starCartanMatrix ℓ₂ (Equiv.cast (congrArg TauCeti.StarIndex h) u)
        (Equiv.cast (congrArg TauCeti.StarIndex h) v) := by subst h; rfl

private lemma star_row_sum_eq {a b c : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (γ : TauCeti.StarIndex ![a, b, c] → ℕ) (v : TauCeti.StarIndex ![a, b, c]) :
    ∑ w, TauCeti.starCartanMatrix ![a, b, c] v w * (γ w : ℤ) =
      match v with
      | none =>
          2 * (γ none : ℤ) -
            ∑ i : Fin 3, (γ (some ⟨i, ⟨0, by fin_cases i <;> simp <;> omega⟩⟩) : ℤ)
      | some ⟨i, t⟩ =>
          2 * (γ (some ⟨i, t⟩) : ℤ) -
            (if t.val = 0 then (γ none : ℤ) else (γ (some ⟨i, ⟨t.val - 1, by omega⟩⟩) : ℤ)) -
            (if ht' : t.val + 1 < ![a, b, c] i then
              (γ (some ⟨i, ⟨t.val + 1, ht'⟩⟩) : ℤ) else 0) := by
  rw [Fintype.sum_option, Fintype.sum_sigma]; cases v with
  | none =>
    simp only [TauCeti.starCartanMatrix_none_none, TauCeti.starCartanMatrix_none_some]
    have hterm (i : Fin 3) :
        ∑ t : Fin (![a, b, c] i), (if (t : ℕ) = 0 then (-1 : ℤ) else 0) * (γ (some ⟨i, t⟩) : ℤ) =
          -(γ (some ⟨i, ⟨0, by fin_cases i <;> simp <;> omega⟩⟩) : ℤ) := by
      rw [Finset.sum_eq_single ⟨0, by fin_cases i <;> simp <;> omega⟩]
      · simp
      · intro t _ ht; rw [ite_eq_right (fun h ↦ ht (Fin.ext h)), zero_mul]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    simp_rw [hterm, Finset.sum_neg_distrib]; ring
  | some u =>
    rcases u with ⟨i, t⟩
    rw [Finset.sum_eq_single i
      (fun j _ hji ↦ Finset.sum_eq_zero fun s _ ↦ by
        rw [TauCeti.starCartanMatrix_some_some, ite_eq_right hji.symm, zero_mul])
      (fun h ↦ (h (Finset.mem_univ i)).elim), TauCeti.starCartanMatrix_some_none]
    have hchain (s : Fin (![a, b, c] i)) :
        TauCeti.starCartanMatrix ![a, b, c] (some ⟨i, t⟩) (some ⟨i, s⟩) * (γ (some ⟨i, s⟩) : ℤ) =
          (if s = t then 2 * (γ (some ⟨i, s⟩) : ℤ) else 0) +
          (if s.val + 1 = t.val then -(γ (some ⟨i, s⟩) : ℤ) else 0) +
          (if s.val = t.val + 1 then -(γ (some ⟨i, s⟩) : ℤ) else 0) := by
      rw [TauCeti.starCartanMatrix_some_some, ite_eq_left rfl]; dsimp only
      by_cases hst : s = t
      · subst hst; simp
      · rw [ite_eq_right hst, ite_eq_right (fun h ↦ hst (Fin.ext h.symm))]
        split_ifs <;> first | (exfalso; omega) | ring
    simp_rw [hchain, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ t),
      sum_ite_fin_succ _ t.val t.isLt, sum_ite_fin_val _ (t.val + 1)]
    by_cases ht0 : t.val = 0
    · rw [ite_eq_left ht0, dite_eq_right (by omega : ¬ 0 < t.val)]; split_ifs <;> ring
    · rw [ite_eq_right ht0, dite_eq_left (by omega : 0 < t.val)]; split_ifs <;> ring

private lemma exists_star_weight_of_not_posDef {a b c : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hNotPD : ¬ ((TauCeti.starCartanMatrix ![a, b, c]).map (Int.cast : ℤ → ℚ)).PosDef) :
    ∃ γ : TauCeti.StarIndex ![a, b, c] → ℕ,
      (∃ v, 0 < γ v) ∧ (∀ v, γ v ≤ 6) ∧
      ∀ v, ∑ w, (TauCeti.starCartanMatrix ![a, b, c] v w) * (γ w : ℤ) ≤ 0 := by
  have hnot_fin : ¬ ((a = 1 ∧ b = 1) ∨ (a = 1 ∧ b = 2 ∧ c ≤ 4)) := by
    intro h; apply hNotPD
    have hpos {t : TauCeti.DynkinType} (hsl : t.IsSimplyLaced)
        (ht : TauCeti.StarHasCartanType (![a, b, c] : Fin 3 → ℕ) t) :
        ((TauCeti.starCartanMatrix ![a, b, c]).map (Int.cast : ℤ → ℚ)).PosDef := by
      obtain ⟨e, he⟩ := (TauCeti.starHasCartanType_iff _ t).mp ht
      rw [show TauCeti.starCartanMatrix ![a, b, c] = t.cartanMatrix.submatrix e e from
        Matrix.ext he, ← Matrix.submatrix_map]
      exact (hsl.posDef_map_intCast_cartanMatrix).submatrix e.injective
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hc4⟩
    · exact hpos (TauCeti.DynkinType.isSimplyLaced_D _) (TauCeti.starHasCartanType_D c)
    · have hc2 : 2 ≤ c := hbc; interval_cases c
      · exact hpos TauCeti.DynkinType.isSimplyLaced_E6 TauCeti.starHasCartanType_E6
      · exact hpos TauCeti.DynkinType.isSimplyLaced_E7 TauCeti.starHasCartanType_E7
      · exact hpos TauCeti.DynkinType.isSimplyLaced_E8 TauCeti.starHasCartanType_E8
  rcases (by omega : 2 ≤ a ∨ (a = 1 ∧ 3 ≤ b) ∨ (a = 1 ∧ b = 2 ∧ 5 ≤ c)) with
    ha2 | ⟨ha1, hb3⟩ | ⟨ha1, hb2, hc5⟩
  · let γ : TauCeti.StarIndex ![a, b, c] → ℕ
      | none => 3
      | some ⟨_, t⟩ => match t.val with | 0 => 2 | 1 => 1 | _ => 0
    refine ⟨γ, ⟨none, by simp [γ]⟩, fun v ↦ ?_, fun v ↦ ?_⟩
    · rcases v with _ | ⟨_, ⟨_ | _ | _, _⟩⟩ <;> simp [γ]
    · rw [star_row_sum_eq ha hab hbc]; rcases v with _ | ⟨i, ⟨t, ht⟩⟩
      · simp [γ]
      · have hlen : 2 ≤ ![a, b, c] i := by
          rcases i with ⟨_ | _ | _ | _, hi⟩ <;> simp at * <;> omega
        rcases t with _ | _ | t <;> simp only [γ] <;> split_ifs <;> omega
  · let γ : TauCeti.StarIndex ![a, b, c] → ℕ
      | none => 4
      | some ⟨i, t⟩ =>
          if i.val = 0 then (match t.val with | 0 => 2 | _ => 0)
          else match t.val with | 0 => 3 | 1 => 2 | 2 => 1 | _ => 0
    refine ⟨γ, ⟨none, by simp [γ]⟩, fun v ↦ ?_, fun v ↦ ?_⟩
    · rcases v with _ | ⟨⟨_ | _, _⟩, ⟨_ | _ | _ | _, _⟩⟩ <;> simp [γ]
    · rw [star_row_sum_eq ha hab hbc]; rcases v with _ | ⟨i, ⟨t, ht⟩⟩
      · simp [γ, Fin.sum_univ_three]
      · rcases i with ⟨_ | _ | _ | _, hi⟩
        · have ht0 : t = 0 := by simp at ht; omega
          subst ht0; simp [γ]
        · have hlen : ![a, b, c] ⟨0 + 1, hi⟩ = b := rfl
          rcases t with _ | _ | _ | t <;> simp only [γ, hlen] <;> split_ifs <;> omega
        · have hlen : ![a, b, c] ⟨0 + 1 + 1, hi⟩ = c := rfl
          rcases t with _ | _ | _ | t <;> simp only [γ, hlen] <;> split_ifs <;> omega
        · omega
  · let γ : TauCeti.StarIndex ![a, b, c] → ℕ
      | none => 6
      | some ⟨i, t⟩ =>
          if i.val = 0 then (match t.val with | 0 => 3 | _ => 0)
          else if i.val = 1 then (match t.val with | 0 => 4 | 1 => 2 | _ => 0)
          else match t.val with | 0 => 5 | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 1 | _ => 0
    refine ⟨γ, ⟨none, by simp [γ]⟩, fun v ↦ ?_, fun v ↦ ?_⟩
    · rcases v with _ | ⟨⟨_ | _ | _, _⟩, ⟨_ | _ | _ | _ | _ | _, _⟩⟩ <;> simp [γ]
    · rw [star_row_sum_eq ha hab hbc]; rcases v with _ | ⟨i, ⟨t, ht⟩⟩
      · simp [γ, Fin.sum_univ_three]
      · rcases i with ⟨_ | _ | _ | _, hi⟩
        · have ht0 : t = 0 := by simp at ht; omega
          subst ht0; simp [γ]
        · have hlen : ![a, b, c] ⟨0 + 1, hi⟩ = b := rfl
          rcases t with _ | _ | t
          · simp [γ, hb2]
          · simp [γ, hb2]
          · rw [hlen] at ht; omega
        · have hlen : ![a, b, c] ⟨0 + 1 + 1, hi⟩ = c := rfl
          rcases t with _ | _ | _ | _ | _ | t <;> simp only [γ, hlen] <;> split_ifs <;> omega
        · omega

/-- **Non-negative-definite `(-2)`-graph nef-weight theorem**: let `M : Matrix (Fin r) (Fin r) ℤ`
be a symmetric integer matrix with diagonal entries `-2` and nonnegative off-diagonal entries. If
`M` is not globally negative definite over `ℚ`, then there exists a nonzero integral weight
`γ : Fin r → ℕ` bounded everywhere by `6` that is nef (`0 ≤ ∑ j, M i j * γ j` for all `i`) and
has nonnegative self-intersection (`0 ≤ ∑ i, ∑ j, γ i * M i j * γ j`). -/
theorem exists_nef_weight_le_six_of_not_isNegDefOn {r : ℕ} {M : Matrix (Fin r) (Fin r) ℤ}
    (hSymm : M.IsSymm) (hDiag : ∀ i, M i i = -2) (hOff : ∀ i j, i ≠ j → 0 ≤ M i j)
    (hNotNeg : ¬ (M.map (Int.cast : ℤ → ℚ)).IsNegDefOn Set.univ) :
    ∃ γ : Fin r → ℕ, (∃ i, 0 < γ i) ∧ (∀ i, γ i ≤ 6) ∧
      (∀ i, 0 ≤ ∑ j, M i j * (γ j : ℤ)) ∧
      0 ≤ ∑ i, ∑ j, (γ i : ℤ) * M i j * (γ j : ℤ) := by
  classical
  by_cases hmult : ∃ u v : Fin r, u ≠ v ∧ 2 ≤ M u v
  · obtain ⟨u, v, huv, hMuv⟩ := hmult
    let γ : Fin r → ℕ := fun i ↦ if i = u ∨ i = v then 1 else 0
    have hrow (i : Fin r) : 0 ≤ ∑ j, M i j * (γ j : ℤ) := by
      have hsum : ∑ j : Fin r, M i j * (γ j : ℤ) = M i u + M i v := by
        rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (Fin r)))]
        · rw [Finset.sum_pair huv]; simp [γ]
        · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [γ, hj.1, hj.2]
      rw [hsum]; by_cases hiu : i = u
      · subst i; rw [hDiag u]; omega
      · by_cases hiv : i = v
        · subst i; rw [hDiag v, hSymm.apply u v]; omega
        · linarith [hOff i u hiu, hOff i v hiv]
    exact ⟨γ, ⟨u, by simp [γ]⟩, fun i ↦ by simp only [γ]; split_ifs <;> omega,
      hrow, quad_nonneg_of_row_nonneg hrow⟩
  · push Not at hmult
    let A : Matrix (Fin r) (Fin r) ℤ := -M
    have hAsymm : A.IsSymm := hSymm.neg
    have hAdiag (i : Fin r) : A i i = 2 := by simp [A, hDiag i]
    have hAsl : A.IsSimplyLaced := fun i j hij ↦ by
      have := hOff i j hij; have := hmult i j hij; simp only [A, Matrix.neg_apply]; omega
    have hNotPD : ¬ (A.map (Int.cast : ℤ → ℚ)).PosDef := fun hpd ↦ hNotNeg <| by
      rw [Matrix.isNegDefOn_univ_iff_neg_posDef]; simpa [A, Matrix.map_neg] using hpd
    obtain ⟨C, hCnotPD⟩ := exists_component_not_posDef hAsymm hNotPD
    let G := TauCeti.diagramGraph A
    have hG_eq (i j : Fin r) (hadj : G.Adj i j) : M i j = 1 := by
      rcases TauCeti.diagramGraph_adj.mp hadj with ⟨hij, hAij, _⟩
      have := hOff i j hij; have := hmult i j hij; simp only [A, Matrix.neg_apply] at hAij; omega
    let AC : Matrix ↑C.supp ↑C.supp ℤ := A.submatrix Subtype.val Subtype.val
    let H : SimpleGraph ↑C.supp := TauCeti.diagramGraph AC
    have hAC_diag (x : ↑C.supp) : AC x x = 2 := hAdiag x.val
    have hAC_zero (x y : ↑C.supp) : AC x y = 0 ↔ AC y x = 0 := by
      simp only [AC, Matrix.submatrix_apply]; rw [hAsymm.apply x.val y.val]
    have hAC_sl : AC.IsSimplyLaced := fun x y hxy ↦ hAsl (Subtype.coe_ne_coe.mpr hxy)
    have hH_eq : H = C.toSimpleGraph := by
      ext x y; simp only [H, AC, TauCeti.diagramGraph_adj,
        SimpleGraph.ConnectedComponent.toSimpleGraph, SimpleGraph.induce_adj, Subtype.coe_ne_coe,
        Matrix.submatrix_apply]
    have hH_conn : H.Connected := hH_eq ▸ C.connected_toSimpleGraph
    have lift_weight :
        (∃ γC : ↑C.supp → ℕ, (∃ x, 0 < γC x) ∧ (∀ x, γC x ≤ 6) ∧
          ∀ x, 2 * γC x ≤ ∑ y ∈ H.neighborFinset x, γC y) →
        ∃ γ : Fin r → ℕ, (∃ i, 0 < γ i) ∧ (∀ i, γ i ≤ 6) ∧
          (∀ i, 0 ≤ ∑ j, M i j * (γ j : ℤ)) ∧
          0 ≤ ∑ i, ∑ j, (γ i : ℤ) * M i j * (γ j : ℤ) := by
      rintro ⟨γC, ⟨x₀, hx₀⟩, hleC, hsubC⟩
      let γ : Fin r → ℕ := fun i ↦ if hi : i ∈ C.supp then γC ⟨i, hi⟩ else 0
      refine exists_nef_of_graph_weight (γ := γ) hDiag hOff hG_eq
        ⟨x₀.val, by dsimp only [γ]; rw [dite_eq_left x₀.property]; exact hx₀⟩
        (fun i ↦ by
          dsimp only [γ]; split_ifs with hi
          · exact hleC ⟨i, hi⟩
          · omega) fun i ↦ ?_
      by_cases hi : i ∈ C.supp
      · dsimp only [γ]; rw [dite_eq_left hi]
        let emb : ↑C.supp ↪ Fin r := ⟨Subtype.val, Subtype.val_injective⟩
        have hmap : (H.neighborFinset ⟨i, hi⟩).map emb ⊆ G.neighborFinset i := fun j hj ↦ by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hj
          rw [SimpleGraph.mem_neighborFinset] at hy ⊢; rwa [hH_eq] at hy
        have hsum : ∑ y ∈ H.neighborFinset ⟨i, hi⟩, γC y =
            ∑ j ∈ (H.neighborFinset ⟨i, hi⟩).map emb, γ j := by
          rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun y _ ↦ by
            simp only [γ, emb, Function.Embedding.coeFn_mk, dite_eq_left y.property,
                Subtype.coe_eta]
        exact (hsubC ⟨i, hi⟩).trans (hsum.trans_le (Finset.sum_le_sum_of_subset hmap))
      · dsimp only [γ]; rw [dite_eq_right hi]; simp
    by_cases hacyc : H.IsAcyclic
    · have htree : H.IsTree := ⟨hH_conn, hacyc⟩
      by_cases hdeg4 : ∃ v : ↑C.supp, 4 ≤ H.degree v
      · obtain ⟨v, hv⟩ := hdeg4; exact lift_weight (exists_weight_of_four_le_degree hv)
      · push Not at hdeg4
        have hdeg3 (v : ↑C.supp) : H.degree v ≤ 3 := by have := hdeg4 v; omega
        by_cases htwo3 : ∃ u v : ↑C.supp, u ≠ v ∧ H.degree u = 3 ∧ H.degree v = 3
        · obtain ⟨u, v, huv, hu, hv⟩ := htwo3
          exact lift_weight (exists_weight_of_two_degree_three hH_conn huv (by omega) (by omega))
        · push Not at htwo3
          by_cases hone3 : ∃ c : ↑C.supp, H.degree c = 3
          · obtain ⟨c, hc3⟩ := hone3
            have huniq (x : ↑C.supp) (hx : H.degree x = 3) : x = c := by
              by_contra hne; exact (htwo3 x c hne hx) hc3
            obtain ⟨ℓ, e, hℓpos, -, hAC_star⟩ :=
              TauCeti.exists_equiv_forall_eq_starCartanMatrix_of_isTree_of_isSimplyLaced
                htree hAC_diag hAC_zero hAC_sl hdeg3 hc3 huniq
            let σ : Equiv.Perm (Fin 3) := Tuple.sort ℓ
            have hmono : Monotone (ℓ ∘ σ) := Tuple.monotone_sort ℓ
            let a := ℓ (σ 0); let b := ℓ (σ 1); let d := ℓ (σ 2)
            have hcomp : ℓ ∘ σ = ![a, b, d] := by funext k; fin_cases k <;> rfl
            let eStar : ↑C.supp ≃ TauCeti.StarIndex ![a, b, d] :=
              e.trans ((TauCeti.starIndexCongrArms (σ : Fin 3 ≃ Fin 3) ℓ).symm.trans
                (Equiv.cast (congrArg TauCeti.StarIndex hcomp)))
            have hAC_eq (x y : ↑C.supp) :
                AC x y = TauCeti.starCartanMatrix ![a, b, d] (eStar x) (eStar y) := by
              rw [hAC_star x y]
              have h1 := TauCeti.starCartanMatrix_comp_apply (σ : Fin 3 ≃ Fin 3) ℓ
                ((TauCeti.starIndexCongrArms (σ : Fin 3 ≃ Fin 3) ℓ).symm (e x))
                ((TauCeti.starIndexCongrArms (σ : Fin 3 ≃ Fin 3) ℓ).symm (e y))
              simp only [Equiv.apply_symm_apply] at h1
              rw [← h1]; exact starCartanMatrix_cast_apply hcomp _ _
            have hStarNotPD :
                ¬ ((TauCeti.starCartanMatrix ![a, b, d]).map (Int.cast : ℤ → ℚ)).PosDef := by
              intro hpd; apply hCnotPD; change (AC.map (Int.cast : ℤ → ℚ)).PosDef
              rw [show AC = (TauCeti.starCartanMatrix ![a, b, d]).submatrix eStar eStar from
                Matrix.ext hAC_eq, ← Matrix.submatrix_map]
              exact hpd.submatrix eStar.injective
            have ha1 : 1 ≤ a := Nat.pos_of_ne_zero (hℓpos (σ 0))
            have hab : a ≤ b := hmono (by decide)
            have hbd : b ≤ d := hmono (by decide)
            obtain ⟨γS, ⟨v₀, hv₀⟩, hleS, hrowS⟩ :=
              exists_star_weight_of_not_posDef ha1 hab hbd hStarNotPD
            let γ : Fin r → ℕ := fun i ↦ if hi : i ∈ C.supp then γS (eStar ⟨i, hi⟩) else 0
            have hrow (i : Fin r) : 0 ≤ ∑ j, M i j * (γ j : ℤ) := by
              by_cases hi : i ∈ C.supp
              · have hsplit : ∑ j : Fin r, M i j * (γ j : ℤ) =
                    ∑ y : ↑C.supp, M i y.val * (γS (eStar y) : ℤ) := by
                  rw [← Finset.sum_subset (Finset.subset_univ
                    (Finset.univ.filter fun j ↦ j ∈ C.supp))]
                  · rw [sum_filter_eq_sum_subtype (fun j ↦ j ∈ C.supp)]
                    exact Finset.sum_congr rfl fun y _ ↦ by simp only [γ, y.property, ↓reduceDIte]
                  · intro j _ hj
                    have hj' : j ∉ C.supp := fun h ↦
                      hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                    simp only [γ, hj', ↓reduceDIte, Nat.cast_zero, mul_zero]
                rw [hsplit, show ∑ y : ↑C.supp, M i y.val * (γS (eStar y) : ℤ) =
                    -(∑ w : TauCeti.StarIndex ![a, b, d],
                      TauCeti.starCartanMatrix ![a, b, d] (eStar ⟨i, hi⟩) w * (γS w : ℤ)) by
                  rw [← Equiv.sum_comp eStar, ← Finset.sum_neg_distrib]
                  refine Finset.sum_congr rfl fun y _ ↦ ?_
                  rw [show M i y.val = -AC ⟨i, hi⟩ y by simp [AC, A], hAC_eq ⟨i, hi⟩ y]; ring]
                linarith [hrowS (eStar ⟨i, hi⟩)]
              · refine Finset.sum_nonneg fun j _ ↦ ?_
                by_cases hj : j ∈ C.supp
                · exact mul_nonneg (hOff i j (fun h ↦ hi (h ▸ hj))) (Int.natCast_nonneg _)
                · simp only [γ, hj, ↓reduceDIte, Nat.cast_zero, mul_zero, le_refl]
            exact ⟨γ, ⟨(eStar.symm v₀).val, by
                dsimp only [γ]; rw [dite_eq_left (eStar.symm v₀).property]; simpa using hv₀⟩,
              fun i ↦ by
                dsimp only [γ]; split_ifs with hi
                · exact hleS _
                · omega,
              hrow, quad_nonneg_of_row_nonneg hrow⟩
          · push Not at hone3
            have hdeg2 (v : ↑C.supp) : H.degree v ≤ 2 := by have := hdeg3 v; have := hone3 v; omega
            exfalso; apply hCnotPD; change (AC.map (Int.cast : ℤ → ℚ)).PosDef
            open TauCeti in
            obtain ⟨e, he⟩ :=
              exists_equiv_forall_eq_cartanMatrix_A_of_isTree_of_isSimplyLaced_of_degree_le_two
                htree hAC_diag hAC_zero hAC_sl hdeg2
            have hsub : AC = (CartanMatrix.A (Fintype.card ↑C.supp)).submatrix e e :=
              Matrix.ext fun x y ↦ by
                rw [Matrix.submatrix_apply, ← TauCeti.DynkinType.cartanMatrix_A]; exact he x y
            rw [hsub, ← Matrix.submatrix_map]
            exact (TauCeti.posDef_map_intCast_cartanMatrix_A _).submatrix e.injective
    · exact lift_weight (exists_weight_of_not_isAcyclic hacyc)

end NegTwoGraph

/-! ### Section 4: Non-Vacuity and Positive/Negative Witnesses -/

section Witnesses

/-- Non-vacuity and separation witnesses for ADE Cartan inverses and `(-2)`-graph nef weights:
`-cartanMatrixA 2` is globally negative definite with exact inverse entries `2 / 3` and `1 / 3`,
whereas the negated affine $\tilde{A}_2$ Cartan matrix is not negative definite and admits the
explicit nonzero nef weight `γ = ![1, 1, 1]`. -/
theorem exists_nontrivial_cartanInverse_witnesses :
    ((-(cartanMatrixA 2).map (Int.cast : ℤ → ℚ)).IsNegDefOn Set.univ ∧
      invCartanA 2 0 0 = 2 / 3 ∧ invCartanA 2 0 1 = 1 / 3) ∧
    (let M : Matrix (Fin 3) (Fin 3) ℤ := -(TauCeti.AffineDynkinType.A 2).cartanMatrix
     let γ : Fin 3 → ℕ := ![1, 1, 1]
     M.IsSymm ∧ (∀ i, M i i = -2) ∧ (∀ i j, i ≠ j → 0 ≤ M i j) ∧
     ¬ (M.map (Int.cast : ℤ → ℚ)).IsNegDefOn Set.univ ∧
     (∃ i, 0 < γ i) ∧ (∀ i, γ i ≤ 6) ∧
     (∀ i, 0 ≤ ∑ j, M i j * (γ j : ℤ)) ∧
     0 ≤ ∑ i, ∑ j, (γ i : ℤ) * M i j * (γ j : ℤ)) := by
  refine ⟨⟨isNegDefOn_neg_cartanMatrixA 2, by rw [invCartanA_apply]; norm_num,
    by rw [invCartanA_apply]; norm_num⟩, ?_⟩
  dsimp only
  let M : Matrix (Fin 3) (Fin 3) ℤ := -(TauCeti.AffineDynkinType.A 2).cartanMatrix
  let γ : Fin 3 → ℕ := ![1, 1, 1]
  have hM_symm : M.IsSymm := (TauCeti.AffineDynkinType.isSymm_cartanMatrix (.A 2)).neg
  have hM_diag (i : Fin 3) : M i i = -2 :=
    congrArg (- ·) (TauCeti.AffineDynkinType.cartanMatrix_apply_same (.A 2) i)
  have hM_off (i j : Fin 3) (hij : i ≠ j) : 0 ≤ M i j := by
    have h := TauCeti.AffineDynkinType.cartanMatrix_apply (t := .A 2) (by simp) i j
    change 0 ≤ -((TauCeti.AffineDynkinType.A 2).cartanMatrix i j)
    rw [h]; split_ifs with heq
    · exact (hij heq).elim
    · norm_num
    · norm_num
  have hM_mul_one (i : Fin 3) : ∑ j : Fin 3, M i j * (γ j : ℤ) = 0 := by
    have hnull := congrFun
      (TauCeti.AffineDynkinType.cartanMatrix_mulVec_marks_eq_zero (t := .A 2) (by simp)) i
    change ∑ j : Fin 3, (TauCeti.AffineDynkinType.A 2).cartanMatrix i j *
      (TauCeti.AffineDynkinType.A 2).marks j = 0 at hnull
    have hγ1 (j : Fin 3) : (γ j : ℤ) = (TauCeti.AffineDynkinType.A 2).marks j := by
      rw [TauCeti.AffineDynkinType.marks_A_apply 2 j]; fin_cases j <;> rfl
    rw [show ∑ j : Fin 3, M i j * (γ j : ℤ) =
        -(∑ j : Fin 3, (TauCeti.AffineDynkinType.A 2).cartanMatrix i j *
          (TauCeti.AffineDynkinType.A 2).marks j) by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [hγ1 j]; change -((TauCeti.AffineDynkinType.A 2).cartanMatrix i j) * _ = _; ring,
      hnull, neg_zero]
  have hM_notNeg : ¬ (M.map (Int.cast : ℤ → ℚ)).IsNegDefOn Set.univ := fun hNeg ↦ by
    let v : Fin 3 → ℚ := fun _ ↦ 1
    let x : Fin 3 →₀ ℚ := Finsupp.equivFunOnFinite.symm v
    have hx : x ≠ 0 := fun h0 ↦ by
      have := congrArg (fun f : Fin 3 →₀ ℚ ↦ f 0) h0; simp [x, v] at this
    have hlt := hNeg.finsuppBilin_self_neg (Set.subset_univ _) hx
    rw [Matrix.finsuppBilin_equivFunOnFinite_symm_eq_dotProduct_mulVec] at hlt
    have hmv : (M.map (Int.cast : ℤ → ℚ)) *ᵥ v = 0 := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply, v, mul_one]
      have h0 : ∑ j : Fin 3, (M i j : ℚ) * ((γ j : ℤ) : ℚ) = 0 := by exact_mod_cast hM_mul_one i
      exact (Finset.sum_congr rfl fun j _ ↦ by
        rw [show ((γ j : ℤ) : ℚ) = 1 by fin_cases j <;> norm_num [γ], mul_one]).symm.trans h0
    rw [hmv, dotProduct_zero] at hlt; exact hlt.false
  exact ⟨hM_symm, hM_diag, hM_off, hM_notNeg, ⟨0, by decide⟩, fun i ↦ by fin_cases i <;> decide,
    fun i ↦ by rw [hM_mul_one i], quad_nonneg_of_row_nonneg (fun i ↦ by rw [hM_mul_one i])⟩

end Witnesses

end AlgebraicGeometry

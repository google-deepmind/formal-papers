/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Determinant.CauchyInverse
public import PaperLib.LinearAlgebra.Determinant.VandermondeDividedDiff
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Explicit Inversion of Vandermonde and Cauchy Matrices, Divided-Difference Weights, and Consistency

Over an arbitrary field `K` (and commutative rings `R` for nodal polynomials), this module
develops the explicit inversion theory of Vandermonde and difference-denominator Cauchy matrices
`Matrix.cauchySubMatrix`, together with Lagrange divided-difference row sums, consistency
identities, and weighted double-sum laws:

1. **Nodal polynomials and Cauchy transpose antisymmetry** (`Matrix.nodalPoly`, `Matrix.nodalProd`,
   `Matrix.nodalEraseProd`, `Matrix.cauchySubMatrix_transpose`):
   the monic nodal polynomial `∏ i, (X - C (x i))`, its scalar evaluations `∏ i, (z - x i)` and
   deleted-factor evaluations `∏ i ≠ k, (z - x i)`, derivative evaluation at nodes, nonvanishing
   criteria under injectivity/disjointness, and `(cauchySubMatrix x y)ᵀ = -cauchySubMatrix y x`.
2. **Explicit Vandermonde inversion** (`Matrix.vandermondeInvFormula`,
   `Matrix.isUnit_vandermonde_iff`, `Matrix.vandermonde_inv_eq`,
   `Matrix.vandermonde_transpose_inv_apply`):
   the explicit inverse matrix expressed via elementary symmetric functions of deleted node
   tuples, invertibility characterization `IsUnit (vandermonde t) ↔ Function.Injective t`, and
   exact specializations of the last two columns of `((vandermonde t)ᵀ)⁻¹`.
3. **Vandermonde factorization of Cauchy matrices**
   (`Matrix.cauchySubMatrix_eq_vandermonde_factorization`,
   `Matrix.inv_cauchySubMatrix_eq_vandermonde_factorization`):
   factorization of `cauchySubMatrix x y` and `(cauchySubMatrix x y)⁻¹` via diagonal nodal scalings
   and transposed Vandermonde matrices using Lagrange interpolation.
4. **Gow's explicit inverse formula** (`Matrix.invCauchySubMatrix_apply_eq_nodal`,
   `Matrix.inv_cauchySubMatrix_apply`, `Matrix.inv_cauchySubMatrix_apply_eq_prod`,
   `Matrix.inv_cauchySubMatrix_apply_eq_derivative`):
   entrywise closed form `(cauchySubMatrix x y)⁻¹ i j = (nodalProd x (y i) * nodalProd y (x j)) /`
   `((y i - x j) * nodalEraseProd y i (y i) * nodalEraseProd x j (x j))`, factored product form, and
   derivative form on canonical `Matrix.invCauchySubMatrix`.
5. **Divided-difference sums, row weighted sums, and consistency identities**:
   monomial and reciprocal divided-difference bridges on `Finset.univ`, row weighted sums
   `∑ k, (cauchySubMatrix x y)⁻¹ r k`, `∑ k, (cauchySubMatrix x y)⁻¹ r k * x k`, shifted sums, the
   consistency identity `∑ r, ∑ k, (z - y r)⁻¹ * (cauchySubMatrix x y)⁻¹ r k * (x k - h) = z - h`
   without requiring `z ≠ x k`, and the six total and reciprocal-weighted double sums of
   `(cauchySubMatrix x y)⁻¹`.
6. **Low-order evaluations and sharpness witnesses**:
   concrete `2 × 2` rational verification, consistency check at `z = x 0`, and counterexamples
   demonstrating sharpness of injectivity, disjointness, and nonzero-node hypotheses.

## Main declarations

* `Matrix.nodalPoly`, `Matrix.nodalPoly_def`, `Matrix.nodalPoly_zero`, `Matrix.nodalPoly_eval`,
  `Matrix.nodalPoly_eval_self`, `Matrix.nodalPoly_eval_ne_zero`,
  `Matrix.nodalPoly_derivative_eval`, `Matrix.nodalPoly_monic`, `Matrix.nodalPoly_ne_zero`,
  `Matrix.natDegree_nodalPoly`, `Matrix.nodalProd`, `Matrix.nodalProd_def`, `Matrix.nodalProd_zero`,
  `Matrix.nodalProd_self`, `Matrix.nodalProd_ne_zero`, `Matrix.nodalEraseProd`,
  `Matrix.nodalEraseProd_def`, `Matrix.nodalEraseProd_one`, `Matrix.nodalEraseProd_mul_sub`,
  `Matrix.nodalEraseProd_self_ne_zero`, `Matrix.nodalEraseProd_div_sub`,
  `Matrix.cauchySubMatrix_transpose`
* `Matrix.vandermondeInvFormula`, `Matrix.vandermondeInvFormula_def`,
  `Matrix.vandermondeInvFormula_apply`, `Matrix.vandermonde_mul_vandermondeInvFormula`,
  `Matrix.vandermondeInvFormula_mul_vandermonde`, `Matrix.isUnit_vandermonde_iff`,
  `Matrix.vandermonde_inv_eq`, `Matrix.vandermonde_inv_apply`,
  `Matrix.vandermonde_transpose_inv_apply`, `Matrix.vandermonde_transpose_inv_apply_last`,
  `Matrix.vandermonde_transpose_inv_apply_penultimate`
* `Matrix.vandermonde_transpose_mul_cauchySubMatrix_eq`,
  `Matrix.cauchySubMatrix_eq_vandermonde_factorization`,
  `Matrix.inv_cauchySubMatrix_eq_vandermonde_factorization`
* `Matrix.invCauchySubMatrix_apply_eq_nodal`, `Matrix.inv_cauchySubMatrix_apply`,
  `Matrix.inv_cauchySubMatrix_apply_eq_prod`, `Matrix.inv_cauchySubMatrix_apply_eq_derivative`
* `Finset.dividedDiffEval_univ_pow_eq_zero`, `Finset.dividedDiffEval_univ_pow_sub_one`,
  `Finset.dividedDiffEval_univ_pow_eq`, `Finset.dividedDiffEval_zpow_neg_one`
* `Matrix.sum_inv_cauchySubMatrix_row`, `Matrix.sum_inv_cauchySubMatrix_row_mul`,
  `Matrix.sum_inv_cauchySubMatrix_row_mul_sub`, `Matrix.sum_inv_cauchySubMatrix_row_mul_sub_succ`,
  `Matrix.sum_sum_inv_cauchySubMatrix_consistency`
* `Matrix.sum_sum_inv_cauchySubMatrix`, `Matrix.sum_sum_inv_cauchySubMatrix_div_right`,
  `Matrix.sum_sum_div_left_inv_cauchySubMatrix`,
  `Matrix.sum_sum_mul_inv_cauchySubMatrix_div_right`,
  `Matrix.sum_sum_div_left_inv_cauchySubMatrix_mul`,
  `Matrix.sum_sum_div_left_inv_cauchySubMatrix_mul_sub`
* `Matrix.cauchySubMatrix_inv_witness_rat_two`,
  `Matrix.cauchySubMatrix_not_injective_witness_rat_two`,
  `Matrix.cauchySubMatrix_pole_witness_rat_two`,
  `Finset.dividedDiffEval_zpow_neg_one_zero_witness_rat_two`

## Formalization notes

None.

## References

* Tomasz Maciążek, Uzy Smilansky, *Can one hear a matrix? Recovering a real symmetric matrix
  from its spectral data*, arXiv:2106.01819 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace Matrix

/-! ### 1. Nodal polynomials, nodal products, and Cauchy transpose symmetry -/

section Nodal

variable {R : Type*} [CommRing R]

/-- The monic nodal polynomial `∏ i : Fin n, (X - C (x i))` associated with nodes
`x : Fin n → R`. -/
noncomputable def nodalPoly {n : ℕ} (x : Fin n → R) : Polynomial R :=
  ∏ i : Fin n, (Polynomial.X - Polynomial.C (x i))

/-- Definitional unfolding of `Matrix.nodalPoly`. -/
theorem nodalPoly_def {n : ℕ} (x : Fin n → R) :
    nodalPoly x = ∏ i : Fin n, (Polynomial.X - Polynomial.C (x i)) := rfl

/-- The nodal product `∏ i : Fin n, (z - x i)` of differences from `z` to `x`. -/
def nodalProd {n : ℕ} (x : Fin n → R) (z : R) : R :=
  ∏ i : Fin n, (z - x i)

/-- Definitional unfolding of `Matrix.nodalProd`. -/
theorem nodalProd_def {n : ℕ} (x : Fin n → R) (z : R) :
    nodalProd x z = ∏ i : Fin n, (z - x i) := rfl

/-- The deleted nodal product `∏ i ∈ Finset.univ.erase k, (z - x i)`. -/
def nodalEraseProd {n : ℕ} (x : Fin n → R) (k : Fin n) (z : R) : R :=
  ∏ i ∈ Finset.univ.erase k, (z - x i)

/-- Definitional unfolding of `Matrix.nodalEraseProd`. -/
theorem nodalEraseProd_def {n : ℕ} (x : Fin n → R) (k : Fin n) (z : R) :
    nodalEraseProd x k z = ∏ i ∈ Finset.univ.erase k, (z - x i) := rfl

@[simp]
theorem nodalPoly_zero (x : Fin 0 → R) : nodalPoly x = 1 := by
  simp [nodalPoly_def]

@[simp]
theorem nodalProd_zero (x : Fin 0 → R) (z : R) : nodalProd x z = 1 := by
  simp [nodalProd_def]

@[simp]
theorem nodalEraseProd_one (x : Fin 1 → R) (k : Fin 1) (z : R) :
    nodalEraseProd x k z = 1 := by
  have hk : (Finset.univ.erase k : Finset (Fin 1)) = ∅ := by
    ext i
    simp [Fin.eq_zero i, Fin.eq_zero k]
  rw [nodalEraseProd_def, hk, Finset.prod_empty]

/-- The nodal polynomial `Matrix.nodalPoly x` is monic over any commutative ring. -/
theorem nodalPoly_monic {n : ℕ} (x : Fin n → R) : (nodalPoly x).Monic := by
  rw [nodalPoly_def]
  exact Polynomial.monic_prod_of_monic Finset.univ _ fun i _ ↦ Polynomial.monic_X_sub_C (x i)

/-- Over a nontrivial commutative ring, `Matrix.nodalPoly x` is nonzero. -/
theorem nodalPoly_ne_zero [Nontrivial R] {n : ℕ} (x : Fin n → R) : nodalPoly x ≠ 0 :=
  (nodalPoly_monic x).ne_zero

/-- Over a nontrivial commutative ring, `(Matrix.nodalPoly x).natDegree = n`. -/
@[simp]
theorem natDegree_nodalPoly [Nontrivial R] {n : ℕ} (x : Fin n → R) :
    (nodalPoly x).natDegree = n := by
  rw [nodalPoly_def,
    Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (x i)]
  simp

@[simp, grind =]
theorem nodalPoly_eval {n : ℕ} (x : Fin n → R) (z : R) :
    (nodalPoly x).eval z = nodalProd x z := by
  rw [nodalPoly_def, nodalProd_def, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

@[simp]
theorem nodalProd_self {n : ℕ} (x : Fin n → R) (k : Fin n) : nodalProd x (x k) = 0 := by
  rw [nodalProd_def]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (sub_self (x k))

/-- `Matrix.nodalPoly x` vanishes at every node `x k`. -/
theorem nodalPoly_eval_self {n : ℕ} (x : Fin n → R) (k : Fin n) :
    (nodalPoly x).eval (x k) = 0 := by
  simp

@[simp]
theorem nodalPoly_derivative_eval {n : ℕ} (x : Fin n → R) (k : Fin n) :
    (nodalPoly x).derivative.eval (x k) = nodalEraseProd x k (x k) := by
  have hlag : nodalPoly x = Lagrange.nodal Finset.univ x := rfl
  rw [hlag, Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ k),
    Lagrange.eval_nodal, nodalEraseProd_def]

/-- Factoring out `z - x k` from `Matrix.nodalProd x z` leaves `Matrix.nodalEraseProd x k z`. -/
theorem nodalEraseProd_mul_sub {n : ℕ} (x : Fin n → R) (k : Fin n) (z : R) :
    (z - x k) * nodalEraseProd x k z = nodalProd x z := by
  rw [nodalEraseProd_def, nodalProd_def]
  exact Finset.mul_prod_erase Finset.univ (fun i ↦ z - x i) (Finset.mem_univ k)

/-- For an injective node tuple `x` over an integral domain, `nodalEraseProd x k (x k) ≠ 0`. -/
theorem nodalEraseProd_self_ne_zero [IsDomain R] {n : ℕ} {x : Fin n → R}
    (hx : Function.Injective x) (k : Fin n) : nodalEraseProd x k (x k) ≠ 0 := by
  rw [nodalEraseProd_def, Finset.prod_ne_zero_iff]
  intro i hi
  exact sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hi).1 (hx h).symm

/-- If `z` avoids all nodes `x i` over an integral domain, then `nodalProd x z ≠ 0`. -/
theorem nodalProd_ne_zero [IsDomain R] {n : ℕ} {x : Fin n → R} {z : R}
    (hz : ∀ i, z - x i ≠ 0) : nodalProd x z ≠ 0 := by
  rw [nodalProd_def, Finset.prod_ne_zero_iff]
  intro i _
  exact hz i

/-- If `z` avoids all nodes `x i` over an integral domain, then `(nodalPoly x).eval z ≠ 0`. -/
theorem nodalPoly_eval_ne_zero [IsDomain R] {n : ℕ} {x : Fin n → R} {z : R}
    (hz : ∀ i, z - x i ≠ 0) : (nodalPoly x).eval z ≠ 0 := by
  rw [nodalPoly_eval]
  exact nodalProd_ne_zero hz

end Nodal

section NodalField

variable {K : Type*} [Field K]

/-- Over a field, dividing `nodalProd x z` by a nonzero factor `z - x k` yields
`nodalEraseProd x k z`. -/
theorem nodalEraseProd_div_sub {n : ℕ} {x : Fin n → K} (k : Fin n) {z : K}
    (hz : z - x k ≠ 0) : nodalProd x z / (z - x k) = nodalEraseProd x k z := by
  rw [← nodalEraseProd_mul_sub x k z, mul_div_cancel_left₀ _ hz]

/-- Transposing `Matrix.cauchySubMatrix x y` negates and swaps the node vectors. -/
@[simp]
theorem cauchySubMatrix_transpose {n : ℕ} (x y : Fin n → K) :
    (cauchySubMatrix x y)ᵀ = -cauchySubMatrix y x := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, cauchySubMatrix_apply]
  rw [← neg_sub (y i) (x j), inv_neg]

private lemma swap_sub_ne_zero {a b : K} (h : a - b ≠ 0) : b - a ≠ 0 := fun hab ↦
  h (by rw [← neg_sub, hab, neg_zero])

private lemma nodalProd_eq_sum_esymm {n : ℕ} (x : Fin n → K) (z : K) :
    nodalProd x z =
      ∑ j ∈ Finset.range (n + 1),
        (-1 : K) ^ j * (Finset.univ.val.map x).esymm j * z ^ (n - j) := by
  let s : Multiset K := Finset.univ.val.map x
  have hs_card : s.card = n := by simp [s]
  have hvieta := congrArg (Polynomial.eval z) (Multiset.prod_X_sub_X_eq_sum_esymm s)
  have hlhs : ((s.map fun u ↦ Polynomial.X - Polynomial.C u).prod).eval z = nodalProd x z := by
    rw [Polynomial.eval_multiset_prod, nodalProd_def, Finset.prod_eq_multiset_prod]
    simp [s, Function.comp_def]
  rw [hlhs, Polynomial.eval_finsetSum, hs_card] at hvieta
  rw [hvieta]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X]
  ring

private lemma nodalEraseProd_eq_sum_esymm {n : ℕ} (x : Fin n → K) (k : Fin n) (z : K) :
    nodalEraseProd x k z =
      ∑ j ∈ Finset.range n,
        (-1 : K) ^ j * ((Finset.univ.erase k).val.map x).esymm j * z ^ (n - 1 - j) := by
  have hn : 0 < n := k.pos
  let s : Multiset K := (Finset.univ.erase k).val.map x
  have hs_card : s.card = n - 1 := by simp [s]
  have hvieta := congrArg (Polynomial.eval z) (Multiset.prod_X_sub_X_eq_sum_esymm s)
  have hlhs : ((s.map fun u ↦ Polynomial.X - Polynomial.C u).prod).eval z =
      nodalEraseProd x k z := by
    rw [Polynomial.eval_multiset_prod, nodalEraseProd_def, Finset.prod_eq_multiset_prod]
    simp [s]
  rw [hlhs, Polynomial.eval_finsetSum, hs_card, show n - 1 + 1 = n by omega] at hvieta
  rw [hvieta]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X]
  ring

end NodalField

/-! ### 2. Explicit inversion of Vandermonde matrices -/

section VandermondeInverse

variable {K : Type*} [Field K]

/-- Explicit formula for the inverse of the `n × n` Vandermonde matrix `Matrix.vandermonde t`
whose `(i, j)`-entry is `((-1)^(n - 1 - i) * e_{n - 1 - i}(t \ {j})) / ∏ l ≠ j, (t j - t l)`. -/
noncomputable def vandermondeInvFormula {n : ℕ} (t : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦
    ((-1 : K) ^ (n - 1 - i.val) * ((Finset.univ.erase j).val.map t).esymm (n - 1 - i.val)) /
      nodalEraseProd t j (t j)

/-- Definitional unfolding of `Matrix.vandermondeInvFormula`. -/
theorem vandermondeInvFormula_def {n : ℕ} (t : Fin n → K) :
    vandermondeInvFormula t = Matrix.of fun i j ↦
      ((-1 : K) ^ (n - 1 - i.val) * ((Finset.univ.erase j).val.map t).esymm (n - 1 - i.val)) /
        nodalEraseProd t j (t j) := rfl

@[simp, grind =]
theorem vandermondeInvFormula_apply {n : ℕ} (t : Fin n → K) (i j : Fin n) :
    vandermondeInvFormula t i j =
      ((-1 : K) ^ (n - 1 - i.val) * ((Finset.univ.erase j).val.map t).esymm (n - 1 - i.val)) /
        nodalEraseProd t j (t j) := rfl

/-- Right-inverse identity: when `t : Fin n → K` is injective,
`Matrix.vandermonde t * vandermondeInvFormula t = 1`. -/
theorem vandermonde_mul_vandermondeInvFormula {n : ℕ} {t : Fin n → K}
    (ht : Function.Injective t) :
    Matrix.vandermonde t * vandermondeInvFormula t = 1 := by
  ext k j
  let s : Multiset K := (Finset.univ.erase j).val.map t
  have hsum_eq :
      ∑ i : Fin n, (-1 : K) ^ (n - 1 - i.val) * s.esymm (n - 1 - i.val) * t k ^ i.val =
        nodalEraseProd t j (t k) := by
    rw [nodalEraseProd_eq_sum_esymm t j (t k), ← Fin.sum_univ_eq_sum_range,
      ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrev : (Fin.revPerm i).val = n - 1 - i.val := by
      change (Fin.rev i).val = n - 1 - i.val
      rw [Fin.val_rev]
      omega
    have hexp : n - 1 - (n - 1 - i.val) = i.val := by omega
    rw [hrev, hexp]
  rw [Matrix.mul_apply]
  have hmul :
      ∑ i : Fin n, Matrix.vandermonde t k i * vandermondeInvFormula t i j =
        nodalEraseProd t j (t k) / nodalEraseProd t j (t j) := by
    rw [← hsum_eq, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.vandermonde_apply, vandermondeInvFormula_apply, s, div_eq_mul_inv]
    ring
  rw [hmul]
  by_cases hkj : k = j
  · subst hkj
    rw [Matrix.one_apply_eq, div_self (nodalEraseProd_self_ne_zero ht k)]
  · rw [Matrix.one_apply_ne hkj, nodalEraseProd_def,
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩) (sub_self (t k)),
      zero_div]

/-- Left-inverse identity: when `t : Fin n → K` is injective,
`vandermondeInvFormula t * Matrix.vandermonde t = 1`. -/
theorem vandermondeInvFormula_mul_vandermonde {n : ℕ} {t : Fin n → K}
    (ht : Function.Injective t) :
    vandermondeInvFormula t * Matrix.vandermonde t = 1 := by
  rw [mul_eq_one_comm]
  exact vandermonde_mul_vandermondeInvFormula ht

/-- Over a field, `Matrix.vandermonde t` is invertible if and only if `t` is injective. -/
theorem isUnit_vandermonde_iff {n : ℕ} {t : Fin n → K} :
    IsUnit (Matrix.vandermonde t) ↔ Function.Injective t := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]

/-- Over a field, for injective `t`, `(Matrix.vandermonde t)⁻¹ = vandermondeInvFormula t`. -/
theorem vandermonde_inv_eq {n : ℕ} {t : Fin n → K} (ht : Function.Injective t) :
    (Matrix.vandermonde t)⁻¹ = vandermondeInvFormula t :=
  Matrix.inv_eq_right_inv (vandermonde_mul_vandermondeInvFormula ht)

/-- Entrywise explicit formula for `(Matrix.vandermonde t)⁻¹` when `t` is injective. -/
theorem vandermonde_inv_apply {n : ℕ} {t : Fin n → K} (ht : Function.Injective t) (i j : Fin n) :
    (Matrix.vandermonde t)⁻¹ i j =
      ((-1 : K) ^ (n - 1 - i.val) * ((Finset.univ.erase j).val.map t).esymm (n - 1 - i.val)) /
        nodalEraseProd t j (t j) := by
  rw [vandermonde_inv_eq ht, vandermondeInvFormula_apply]

/-- Entrywise explicit formula for `((Matrix.vandermonde t)ᵀ)⁻¹` when `t` is injective. -/
theorem vandermonde_transpose_inv_apply {n : ℕ} {t : Fin n → K} (ht : Function.Injective t)
    (i j : Fin n) :
    ((Matrix.vandermonde t)ᵀ)⁻¹ i j =
      ((-1 : K) ^ (n - 1 - j.val) * ((Finset.univ.erase i).val.map t).esymm (n - 1 - j.val)) /
        nodalEraseProd t i (t i) := by
  rw [← Matrix.transpose_nonsing_inv, Matrix.transpose_apply, vandermonde_inv_apply ht]

/-- Last column of `((Matrix.vandermonde t)ᵀ)⁻¹` for `t : Fin (m + 1) → K`. -/
theorem vandermonde_transpose_inv_apply_last {m : ℕ} {t : Fin (m + 1) → K}
    (ht : Function.Injective t) (i : Fin (m + 1)) :
    ((Matrix.vandermonde t)ᵀ)⁻¹ i (Fin.last m) = (nodalEraseProd t i (t i))⁻¹ := by
  rw [vandermonde_transpose_inv_apply ht]
  simp [one_div]

/-- Penultimate column of `((Matrix.vandermonde t)ᵀ)⁻¹` for `t : Fin (m + 2) → K`. -/
theorem vandermonde_transpose_inv_apply_penultimate {m : ℕ} {t : Fin (m + 2) → K}
    (ht : Function.Injective t) (i : Fin (m + 2)) :
    ((Matrix.vandermonde t)ᵀ)⁻¹ i ⟨m, Nat.lt_add_of_pos_right Nat.two_pos⟩ =
      -(∑ k ∈ Finset.univ.erase i, t k) / nodalEraseProd t i (t i) := by
  rw [vandermonde_transpose_inv_apply ht]
  have hsub : m + 2 - 1 - (⟨m, Nat.lt_add_of_pos_right Nat.two_pos⟩ : Fin (m + 2)).val = 1 := by
    simp
  have hes : ((Finset.univ.erase i).val.map t).esymm 1 = ∑ k ∈ Finset.univ.erase i, t k := by
    rw [Finset.esymm_map_val, Finset.powersetCard_one, Finset.sum_map]
    simp
  rw [hsub, pow_one, hes]
  ring

end VandermondeInverse

/-! ### 3. Vandermonde factorization of Cauchy matrices -/

section CauchyVandermondeFactorization

variable {K : Type*} [Field K]

/-- Transposed Vandermonde intertwining identity: for injective `x` and `∀ i j, x i - y j ≠ 0`,
multiplying `(Matrix.vandermonde x)ᵀ` on the right by the nodal-scaled Cauchy matrix yields
`(Matrix.vandermonde y)ᵀ`. -/
theorem vandermonde_transpose_mul_cauchySubMatrix_eq {n : ℕ} {x y : Fin n → K}
    (hx : Function.Injective x) (hxy : ∀ i j, x i - y j ≠ 0) :
    (Matrix.vandermonde x)ᵀ *
        (-(Matrix.diagonal (fun k ↦ (nodalEraseProd x k (x k))⁻¹) * cauchySubMatrix x y *
          Matrix.diagonal (fun j ↦ nodalProd x (y j)))) =
      (Matrix.vandermonde y)ᵀ := by
  ext i j
  rw [Matrix.mul_apply]
  have hinterp : (Polynomial.X ^ i.val : Polynomial K) =
      Lagrange.interpolate Finset.univ x
        (fun k ↦ (Polynomial.X ^ i.val : Polynomial K).eval (x k)) := by
    refine Lagrange.eq_interpolate (s := Finset.univ) hx.injOn ?_
    rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact WithBot.coe_lt_coe.mpr i.isLt
  have heval := congrArg (Polynomial.eval (y j)) hinterp
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Lagrange.interpolate_apply,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at heval
  have hterm : ∀ k : Fin n,
      (Matrix.vandermonde x)ᵀ i k *
          (-(Matrix.diagonal (fun k ↦ (nodalEraseProd x k (x k))⁻¹) * cauchySubMatrix x y *
            Matrix.diagonal (fun j ↦ nodalProd x (y j)))) k j =
        x k ^ i.val * (Lagrange.basis Finset.univ x k).eval (y j) := by
    intro k
    have hyx : y j ≠ x k := fun h ↦ hxy k j (sub_eq_zero.mpr h.symm)
    have hbasis : (Lagrange.basis Finset.univ x k).eval (y j) =
        nodalProd x (y j) * ((nodalEraseProd x k (x k))⁻¹ * (y j - x k)⁻¹) := by
      rw [Lagrange.eval_basis_not_at_node (Finset.mem_univ k) hyx, Lagrange.eval_nodal,
        Lagrange.nodalWeight, Finset.prod_inv_distrib]
      rfl
    simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, Matrix.neg_apply,
      Matrix.diagonal_mul, Matrix.mul_diagonal, cauchySubMatrix_apply]
    rw [hbasis, ← neg_sub (y j) (x k), inv_neg]
    ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← heval]
  rfl

/-- Vandermonde factorization of `Matrix.cauchySubMatrix`: when `x` is injective and
`∀ i j, x i - y j ≠ 0`,
`cauchySubMatrix x y = -(diag(N_x^(k)(x_k)) * (V(x)ᵀ)⁻¹ * V(y)ᵀ * (diag(N_x(y_j)))⁻¹)`. -/
theorem cauchySubMatrix_eq_vandermonde_factorization {n : ℕ} {x y : Fin n → K}
    (hx : Function.Injective x) (hxy : ∀ i j, x i - y j ≠ 0) :
    cauchySubMatrix x y =
      -(Matrix.diagonal (fun k ↦ nodalEraseProd x k (x k)) * ((Matrix.vandermonde x)ᵀ)⁻¹ *
        (Matrix.vandermonde y)ᵀ * (Matrix.diagonal (fun j ↦ nodalProd x (y j)))⁻¹) := by
  let Dx := Matrix.diagonal fun k ↦ nodalEraseProd x k (x k)
  let DxInv := Matrix.diagonal fun k ↦ (nodalEraseProd x k (x k))⁻¹
  let Q := Matrix.diagonal fun j ↦ nodalProd x (y j)
  have hDx_mul : Dx * DxInv = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Dx, DxInv, mul_inv_cancel₀ (nodalEraseProd_self_ne_zero hx i)]
    · simp [Dx, DxInv, hij]
  have hQ_det : IsUnit Q.det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro j _
    exact nodalProd_ne_zero fun i ↦ swap_sub_ne_zero (hxy i j)
  have hQ_mul : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQ_det
  have hV_det : IsUnit ((Matrix.vandermonde x)ᵀ).det := by
    rw [Matrix.det_transpose, isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
    exact hx
  have hV_mul : ((Matrix.vandermonde x)ᵀ)⁻¹ * (Matrix.vandermonde x)ᵀ = 1 :=
    Matrix.nonsing_inv_mul _ hV_det
  have hstep := vandermonde_transpose_mul_cauchySubMatrix_eq hx hxy
  have h1 : -(DxInv * cauchySubMatrix x y * Q) =
      ((Matrix.vandermonde x)ᵀ)⁻¹ * (Matrix.vandermonde y)ᵀ := by
    calc
      -(DxInv * cauchySubMatrix x y * Q)
          = 1 * (-(DxInv * cauchySubMatrix x y * Q)) := by simp
      _ = (((Matrix.vandermonde x)ᵀ)⁻¹ * (Matrix.vandermonde x)ᵀ) *
            (-(DxInv * cauchySubMatrix x y * Q)) := by rw [hV_mul]
      _ = ((Matrix.vandermonde x)ᵀ)⁻¹ *
            ((Matrix.vandermonde x)ᵀ * (-(DxInv * cauchySubMatrix x y * Q))) := by
              rw [Matrix.mul_assoc]
      _ = ((Matrix.vandermonde x)ᵀ)⁻¹ * (Matrix.vandermonde y)ᵀ := by rw [hstep]
  calc
    cauchySubMatrix x y
        = (Dx * DxInv) * cauchySubMatrix x y * (Q * Q⁻¹) := by rw [hDx_mul, hQ_mul]; simp
    _ = -(Dx * (-(DxInv * cauchySubMatrix x y * Q)) * Q⁻¹) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    _ = -(Dx * (((Matrix.vandermonde x)ᵀ)⁻¹ * (Matrix.vandermonde y)ᵀ) * Q⁻¹) := by rw [h1]
    _ = -(Dx * ((Matrix.vandermonde x)ᵀ)⁻¹ * (Matrix.vandermonde y)ᵀ * Q⁻¹) := by
          simp only [Matrix.mul_assoc]

/-- Vandermonde factorization of the inverse Cauchy matrix `(Matrix.cauchySubMatrix x y)⁻¹` when
both `x` and `y` are injective and `∀ i j, x i - y j ≠ 0`. -/
theorem inv_cauchySubMatrix_eq_vandermonde_factorization {n : ℕ} {x y : Fin n → K}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i - y j ≠ 0) :
    (cauchySubMatrix x y)⁻¹ =
      -(Matrix.diagonal (fun j ↦ nodalProd x (y j)) * ((Matrix.vandermonde y)ᵀ)⁻¹ *
        (Matrix.vandermonde x)ᵀ * (Matrix.diagonal (fun k ↦ nodalEraseProd x k (x k)))⁻¹) := by
  let Dx := Matrix.diagonal fun k ↦ nodalEraseProd x k (x k)
  let Q := Matrix.diagonal fun j ↦ nodalProd x (y j)
  have hDx_det : IsUnit Dx.det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro k _
    exact nodalEraseProd_self_ne_zero hx k
  have hQ_det : IsUnit Q.det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro j _
    exact nodalProd_ne_zero fun i ↦ swap_sub_ne_zero (hxy i j)
  have hVx_det : IsUnit ((Matrix.vandermonde x)ᵀ).det := by
    rw [Matrix.det_transpose, isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
    exact hx
  have hVy_det : IsUnit ((Matrix.vandermonde y)ᵀ).det := by
    rw [Matrix.det_transpose, isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
    exact hy
  refine Matrix.inv_eq_right_inv ?_
  rw [cauchySubMatrix_eq_vandermonde_factorization hx hxy, neg_mul_neg]
  calc
    (Dx * ((Matrix.vandermonde x)ᵀ)⁻¹ * (Matrix.vandermonde y)ᵀ * Q⁻¹) *
        (Q * ((Matrix.vandermonde y)ᵀ)⁻¹ * (Matrix.vandermonde x)ᵀ * Dx⁻¹)
        = Dx * ((Matrix.vandermonde x)ᵀ)⁻¹ * (Matrix.vandermonde y)ᵀ * (Q⁻¹ * Q) *
            ((Matrix.vandermonde y)ᵀ)⁻¹ * (Matrix.vandermonde x)ᵀ * Dx⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = Dx * ((Matrix.vandermonde x)ᵀ)⁻¹ *
          ((Matrix.vandermonde y)ᵀ * ((Matrix.vandermonde y)ᵀ)⁻¹) *
          (Matrix.vandermonde x)ᵀ * Dx⁻¹ := by
          rw [Matrix.nonsing_inv_mul Q hQ_det]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = Dx * (((Matrix.vandermonde x)ᵀ)⁻¹ * (Matrix.vandermonde x)ᵀ) * Dx⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hVy_det]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = Dx * Dx⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hVx_det, Matrix.mul_one]
    _ = 1 := Matrix.mul_nonsing_inv Dx hDx_det

end CauchyVandermondeFactorization

/-! ### 4. Gow's explicit inverse formula for Cauchy matrices -/

section GowCauchyInverse

variable {K : Type*} [Field K]

/-- Entrywise nodal-product identity for `Matrix.invCauchySubMatrix` (`CauchyInverse.lean`). -/
theorem invCauchySubMatrix_apply_eq_nodal {n : ℕ} (x y : Fin n → K) (i j : Fin n) :
    invCauchySubMatrix x y i j =
      (nodalProd x (y i) * nodalProd y (x j)) /
        ((y i - x j) * nodalEraseProd y i (y i) * nodalEraseProd x j (x j)) := by
  rw [invCauchySubMatrix_apply, nodalProd_def, nodalProd_def, nodalEraseProd_def,
    nodalEraseProd_def]
  have h1 : ∏ k : Fin n, (y i - x k) = (-1 : K) ^ n * ∏ k : Fin n, (x k - y i) := by
    have hs : (∏ k : Fin n, (y i - x k)) = ∏ k : Fin n, -(x k - y i) :=
      Finset.prod_congr rfl fun k _ ↦ by ring
    rw [hs, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  have h2 : ∏ k ∈ Finset.univ.erase i, (y i - y k) =
      (-1 : K) ^ (n - 1) * ∏ k ∈ Finset.univ.erase i, (y k - y i) := by
    have hs : (∏ k ∈ Finset.univ.erase i, (y i - y k)) =
        ∏ k ∈ Finset.univ.erase i, -(y k - y i) :=
      Finset.prod_congr rfl fun k _ ↦ by ring
    rw [hs, Finset.prod_neg, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  have hn : 0 < n := i.pos
  have hp : (-1 : K) * (-1 : K) ^ (n - 1) = (-1 : K) ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have hyx : y i - x j = -(x j - y i) := by ring
  rw [h1, h2, hyx]
  calc ((∏ k : Fin n, (x j - y k)) * ∏ k : Fin n, (x k - y i)) /
        ((x j - y i) * (∏ k ∈ Finset.univ.erase j, (x j - x k)) *
          ∏ k ∈ Finset.univ.erase i, (y k - y i))
      = ((-1 : K) ^ n * ((∏ k : Fin n, (x j - y k)) * ∏ k : Fin n, (x k - y i))) /
          ((-1 : K) ^ n * ((x j - y i) * (∏ k ∈ Finset.univ.erase j, (x j - x k)) *
            ∏ k ∈ Finset.univ.erase i, (y k - y i))) :=
        (mul_div_mul_left _ _ (pow_ne_zero n (by norm_num))).symm
    _ = ((-1 : K) ^ n * ((∏ k : Fin n, (x j - y k)) * ∏ k : Fin n, (x k - y i))) /
          (((-1 : K) * (-1 : K) ^ (n - 1)) * ((x j - y i) *
            (∏ k ∈ Finset.univ.erase j, (x j - x k)) *
            ∏ k ∈ Finset.univ.erase i, (y k - y i))) := by rw [hp]
    _ = ((-1 : K) ^ n * (∏ k : Fin n, (x k - y i)) * ∏ k : Fin n, (x j - y k)) /
          (-(x j - y i) * ((-1 : K) ^ (n - 1) * ∏ k ∈ Finset.univ.erase i, (y k - y i)) *
            ∏ k ∈ Finset.univ.erase j, (x j - x k)) := by ring

/-- Entrywise Gow inverse formula for `(Matrix.cauchySubMatrix x y)⁻¹`. -/
theorem inv_cauchySubMatrix_apply {n : ℕ} {x y : Fin n → K} (hx : Function.Injective x)
    (hy : Function.Injective y) (hxy : ∀ i j, x i - y j ≠ 0) (i j : Fin n) :
    (cauchySubMatrix x y)⁻¹ i j =
      (nodalProd x (y i) * nodalProd y (x j)) /
        ((y i - x j) * nodalEraseProd y i (y i) * nodalEraseProd x j (x j)) := by
  rw [inv_cauchySubMatrix hx hy hxy, invCauchySubMatrix_apply_eq_nodal]

/-- Gow's factored product form for `(Matrix.cauchySubMatrix x y)⁻¹ i j`. -/
theorem inv_cauchySubMatrix_apply_eq_prod {n : ℕ} {x y : Fin n → K} (hx : Function.Injective x)
    (hy : Function.Injective y) (hxy : ∀ i j, x i - y j ≠ 0) (i j : Fin n) :
    (cauchySubMatrix x y)⁻¹ i j =
      ((y i - x i) * ∏ k ∈ Finset.univ.erase i, (y i - x k) / (y i - y k)) *
        (y i - x j)⁻¹ *
        ((x j - y j) * ∏ k ∈ Finset.univ.erase j, (x j - y k) / (x j - x k)) := by
  rw [inv_cauchySubMatrix_apply hx hy hxy]
  simp_rw [Finset.prod_div_distrib, ← nodalEraseProd_def]
  rw [mul_div_assoc', nodalEraseProd_mul_sub, mul_div_assoc', nodalEraseProd_mul_sub]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Derivative form of Gow's explicit inverse formula for `(Matrix.cauchySubMatrix x y)⁻¹ i j`. -/
theorem inv_cauchySubMatrix_apply_eq_derivative {n : ℕ} {x y : Fin n → K}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i - y j ≠ 0)
    (i j : Fin n) :
    (cauchySubMatrix x y)⁻¹ i j =
      ((nodalPoly x).eval (y i) * (nodalPoly y).eval (x j)) /
        ((y i - x j) * (nodalPoly y).derivative.eval (y i) *
          (nodalPoly x).derivative.eval (x j)) := by
  rw [inv_cauchySubMatrix_apply hx hy hxy, nodalPoly_eval, nodalPoly_eval,
    nodalPoly_derivative_eval, nodalPoly_derivative_eval]

end GowCauchyInverse

end Matrix

/-! ### 5. Divided-difference sums, row weighted sums, and consistency identities -/

namespace Finset

section DividedDiffUniv

variable {K : Type*} [Field K]

/-- For `m < n - 1` and injective `t : Fin n → K`, the divided difference of `z ↦ z ^ m` on
`Finset.univ` vanishes. -/
theorem dividedDiffEval_univ_pow_eq_zero {n m : ℕ} {t : Fin n → K} (ht : Function.Injective t)
    (hm : m < n - 1) :
    dividedDiffEval Finset.univ t (fun z ↦ z ^ m) = 0 := by
  have hn : 0 < n := by omega
  have hs : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  rw [dividedDiffEval_pow hs ht.injOn m, Finset.card_univ, Fintype.card_fin]
  exact extCompleteHomog_of_neg_card_lt_of_lt_zero
    (by rw [Finset.card_univ, Fintype.card_fin]; omega) (by omega)

/-- For `0 < n` and injective `t : Fin n → K`, the divided difference of `z ↦ z ^ (n - 1)` on
`Finset.univ` equals `1`. -/
theorem dividedDiffEval_univ_pow_sub_one {n : ℕ} (hn : 0 < n) {t : Fin n → K}
    (ht : Function.Injective t) :
    dividedDiffEval Finset.univ t (fun z ↦ z ^ (n - 1)) = 1 := by
  have hs : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  rw [dividedDiffEval_pow hs ht.injOn (n - 1), Finset.card_univ, Fintype.card_fin]
  have hzero : (((n - 1 : ℕ) : ℤ) - (n : ℤ) + 1) = (0 : ℕ) := by omega
  rw [hzero, extCompleteHomog_ofNat, completeHomog_zero]

/-- For injective `t : Fin n → K`, the divided difference of `z ↦ z ^ n` on `Finset.univ` equals
`∑ j : Fin n, t j`. -/
theorem dividedDiffEval_univ_pow_eq {n : ℕ} {t : Fin n → K} (ht : Function.Injective t) :
    dividedDiffEval Finset.univ t (fun z ↦ z ^ n) = ∑ j : Fin n, t j := by
  cases n with
  | zero => simp [dividedDiffEval_def]
  | succ m =>
    have hs : (Finset.univ : Finset (Fin (m + 1))).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨0⟩
    rw [dividedDiffEval_pow hs ht.injOn (m + 1), Finset.card_univ, Fintype.card_fin]
    have hone : (((m + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) + 1) = (1 : ℕ) := by omega
    rw [hone, extCompleteHomog_ofNat, completeHomog_one]

/-- Reciprocal divided-difference evaluation at `-1`: for `0 < n`, injective `t : Fin n → K`, and
`∀ i, t i ≠ 0`,
`∑ k : Fin n, (t k * Matrix.nodalEraseProd t k (t k))⁻¹ = -((-1 : K) ^ n) / ∏ i, t i`. -/
theorem dividedDiffEval_zpow_neg_one {n : ℕ} (hn : 0 < n) {t : Fin n → K}
    (ht : Function.Injective t) (ht0 : ∀ i, t i ≠ 0) :
    ∑ k : Fin n, (t k * Matrix.nodalEraseProd t k (t k))⁻¹ =
      -((-1 : K) ^ n) / ∏ i : Fin n, t i := by
  have hs : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  have hdd := dividedDiffEval_zpow hs ht.injOn (fun i _ ↦ ht0 i) (-1)
  have hcard : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
  have hlhs : dividedDiffEval Finset.univ t (fun z ↦ z ^ (-1 : ℤ)) =
      ∑ k : Fin n, (t k * Matrix.nodalEraseProd t k (t k))⁻¹ := by
    rw [dividedDiffEval_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [zpow_neg_one, ← Matrix.nodalEraseProd_def, div_eq_mul_inv, mul_inv, mul_comm]
  rw [hlhs, hcard] at hdd
  rw [hdd, extCompleteHomog_of_le_neg_card hs (by rw [hcard]; omega), hcard]
  have hdeg : (-((-1 : ℤ) - (n : ℤ) + 1) - (n : ℤ)).toNat = 0 := by omega
  rw [hdeg, completeHomog_zero, mul_one, pow_succ, Finset.prod_inv_distrib]
  ring

end DividedDiffUniv

end Finset

namespace Matrix

section WeightedSums

variable {K : Type*} [Field K]

private lemma sum_range_mul_pow_div_nodalEraseProd {n m : ℕ} (t : Fin n → K) (c : ℕ → K)
    (e : ℕ → ℕ) :
    ∑ k : Fin n, (∑ j ∈ Finset.range m, c j * t k ^ e j) / nodalEraseProd t k (t k) =
      ∑ j ∈ Finset.range m, c j * Finset.dividedDiffEval Finset.univ t (fun z ↦ z ^ e j) := by
  simp_rw [div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.dividedDiffEval_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← nodalEraseProd_def, div_eq_mul_inv, mul_assoc]

private lemma dividedDiffEval_univ_nodalProd {n : ℕ} {x y : Fin n → K}
    (hy : Function.Injective y) :
    ∑ r : Fin n, nodalProd x (y r) / nodalEraseProd y r (y r) = ∑ k : Fin n, (y k - x k) := by
  cases n with
  | zero => simp
  | succ m =>
    let s : Multiset K := Finset.univ.val.map x
    simp_rw [nodalProd_eq_sum_esymm x]
    rw [sum_range_mul_pow_div_nodalEraseProd y (fun j ↦ (-1 : K) ^ j * s.esymm j)
      (fun j ↦ m + 1 - j), Finset.sum_range_succ', Finset.sum_range_succ']
    have htail :
        ∑ j ∈ Finset.range m,
          (-1 : K) ^ (j + 2) * s.esymm (j + 2) *
            Finset.dividedDiffEval Finset.univ y (fun z ↦ z ^ (m + 1 - (j + 2))) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [Finset.dividedDiffEval_univ_pow_eq_zero hy (by omega), mul_zero]
    have h0 : Finset.dividedDiffEval Finset.univ y (fun z ↦ z ^ (m + 1)) =
        ∑ k : Fin (m + 1), y k := Finset.dividedDiffEval_univ_pow_eq hy
    have h1 : Finset.dividedDiffEval Finset.univ y (fun z ↦ z ^ (m + 1 - 1)) = 1 :=
      Finset.dividedDiffEval_univ_pow_sub_one (Nat.succ_pos m) hy
    have hes1 : s.esymm 1 = ∑ k : Fin (m + 1), x k := by
      rw [Finset.esymm_map_val, Finset.powersetCard_one, Finset.sum_map]
      simp
    simp only [Nat.sub_zero, zero_add, pow_zero, pow_one, Multiset.esymm_zero, one_mul]
    rw [htail, zero_add, h0, h1, hes1, Finset.sum_sub_distrib]
    ring

private lemma dividedDiffEval_univ_nodalEraseProd_of_row {n : ℕ} {x y : Fin n → K}
    (hx : Function.Injective x) (r : Fin n) :
    ∑ k : Fin n, nodalEraseProd y r (x k) / nodalEraseProd x k (x k) = 1 ∧
      ∑ k : Fin n, x k * nodalEraseProd y r (x k) / nodalEraseProd x k (x k) =
        y r + ∑ k : Fin n, (x k - y k) := by
  have hn : 0 < n := r.pos
  let s : Multiset K := (Finset.univ.erase r).val.map y
  have hfirst :
      ∑ k : Fin n, nodalEraseProd y r (x k) / nodalEraseProd x k (x k) = 1 := by
    simp_rw [nodalEraseProd_eq_sum_esymm y r]
    rw [sum_range_mul_pow_div_nodalEraseProd x (fun j ↦ (-1 : K) ^ j * s.esymm j)
      (fun j ↦ n - 1 - j), Finset.sum_eq_single 0]
    · simp only [pow_zero, Multiset.esymm_zero, one_mul, Nat.sub_zero]
      exact Finset.dividedDiffEval_univ_pow_sub_one hn hx
    · intro j hj hj0
      rw [Finset.mem_range] at hj
      rw [Finset.dividedDiffEval_univ_pow_eq_zero hx (by omega), mul_zero]
    · intro h0
      exact absurd (Finset.mem_range.mpr hn) h0
  refine ⟨hfirst, ?_⟩
  have hmul_coeff : ∀ k : Fin n,
      x k * nodalEraseProd y r (x k) =
        ∑ j ∈ Finset.range n, (-1 : K) ^ j * s.esymm j * x k ^ (n - j) := fun k ↦ by
    rw [nodalEraseProd_eq_sum_esymm y r (x k), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hexp : n - 1 - j + 1 = n - j := by omega
    calc
      x k * ((-1 : K) ^ j * s.esymm j * x k ^ (n - 1 - j))
          = (-1 : K) ^ j * s.esymm j * (x k ^ (n - 1 - j) * x k) := by ring
      _ = (-1 : K) ^ j * s.esymm j * x k ^ (n - j) := by rw [← pow_succ, hexp]
  simp_rw [hmul_coeff, sum_range_mul_pow_div_nodalEraseProd x
    (fun j ↦ (-1 : K) ^ j * s.esymm j) (fun j ↦ n - j)]
  have hes1 : s.esymm 1 = ∑ i ∈ Finset.univ.erase r, y i := by
    rw [Finset.esymm_map_val, Finset.powersetCard_one, Finset.sum_map]
    simp
  have hsum_erase : (∑ i ∈ Finset.univ.erase r, y i) + y r = ∑ k : Fin n, y k :=
    Finset.sum_erase_add Finset.univ y (Finset.mem_univ r)
  rcases n with _ | m
  · exact absurd hn (Nat.lt_irrefl 0)
  · rcases m with _ | p
    · rw [Fin.eq_zero r]
      simp [Finset.dividedDiffEval_def]
    · rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have htail :
          ∑ j ∈ Finset.range p,
            (-1 : K) ^ (j + 2) * s.esymm (j + 2) *
              Finset.dividedDiffEval Finset.univ x (fun z ↦ z ^ (p + 2 - (j + 2))) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [Finset.dividedDiffEval_univ_pow_eq_zero hx (by omega), mul_zero]
      have h0 : Finset.dividedDiffEval Finset.univ x (fun z ↦ z ^ (p + 2)) =
          ∑ k : Fin (p + 2), x k := Finset.dividedDiffEval_univ_pow_eq hx
      have h1 : Finset.dividedDiffEval Finset.univ x (fun z ↦ z ^ (p + 2 - 1)) = 1 :=
        Finset.dividedDiffEval_univ_pow_sub_one (Nat.succ_pos _) hx
      simp only [Nat.sub_zero, zero_add, pow_zero, pow_one, Multiset.esymm_zero, one_mul]
      rw [htail, zero_add, h0, h1, hes1, Finset.sum_sub_distrib, ← hsum_erase]
      ring

private lemma inv_cauchySubMatrix_entry_factor {n : ℕ} {x y : Fin n → K}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i - y j ≠ 0)
    (r k : Fin n) :
    (cauchySubMatrix x y)⁻¹ r k =
      -(nodalProd x (y r) / nodalEraseProd y r (y r)) *
        (nodalEraseProd y r (x k) / nodalEraseProd x k (x k)) := by
  rw [inv_cauchySubMatrix_apply hx hy hxy]
  have hyx : y r - x k ≠ 0 := swap_sub_ne_zero (hxy k r)
  have hnp : nodalProd y (x k) = -(y r - x k) * nodalEraseProd y r (x k) := by
    rw [← nodalEraseProd_mul_sub y r (x k)]
    ring
  rw [hnp]
  field_simp

/-- Row sum of `(Matrix.cauchySubMatrix x y)⁻¹`:
`∑ k, (cauchySubMatrix x y)⁻¹ r k = -(nodalProd x (y r) / nodalEraseProd y r (y r))`. -/
theorem sum_inv_cauchySubMatrix_row {n : ℕ} {x y : Fin n → K} (hx : Function.Injective x)
    (hy : Function.Injective y) (hxy : ∀ i j, x i - y j ≠ 0) (r : Fin n) :
    ∑ k : Fin n, (cauchySubMatrix x y)⁻¹ r k =
      -(nodalProd x (y r) / nodalEraseProd y r (y r)) := by
  simp_rw [inv_cauchySubMatrix_entry_factor hx hy hxy r, ← Finset.mul_sum]
  rw [(dividedDiffEval_univ_nodalEraseProd_of_row hx r).1, mul_one]

/-- Row `x`-weighted sum of `(Matrix.cauchySubMatrix x y)⁻¹`:
`∑ k, (cauchySubMatrix x y)⁻¹ r k * x k =`
`-(nodalProd x (y r) / nodalEraseProd y r (y r)) * (y r + ∑ k, (x k - y k))`. -/
theorem sum_inv_cauchySubMatrix_row_mul {n : ℕ} {x y : Fin n → K} (hx : Function.Injective x)
    (hy : Function.Injective y) (hxy : ∀ i j, x i - y j ≠ 0) (r : Fin n) :
    ∑ k : Fin n, (cauchySubMatrix x y)⁻¹ r k * x k =
      -(nodalProd x (y r) / nodalEraseProd y r (y r)) * (y r + ∑ k : Fin n, (x k - y k)) := by
  have hterm : ∀ k : Fin n, (cauchySubMatrix x y)⁻¹ r k * x k =
      -(nodalProd x (y r) / nodalEraseProd y r (y r)) *
        (x k * nodalEraseProd y r (x k) / nodalEraseProd x k (x k)) := fun k ↦ by
    rw [inv_cauchySubMatrix_entry_factor hx hy hxy r k]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [(dividedDiffEval_univ_nodalEraseProd_of_row hx r).2]

/-- Shifted row weighted sum of `(Matrix.cauchySubMatrix x y)⁻¹`:
for any `h : K`, `∑ k, (cauchySubMatrix x y)⁻¹ r k * (x k - h) =`
`(nodalProd x (y r) / nodalEraseProd y r (y r)) * (h - y r - ∑ k, (x k - y k))`. -/
theorem sum_inv_cauchySubMatrix_row_mul_sub {n : ℕ} {x y : Fin n → K} (hx : Function.Injective x)
    (hy : Function.Injective y) (hxy : ∀ i j, x i - y j ≠ 0) (r : Fin n) (h : K) :
    ∑ k : Fin n, (cauchySubMatrix x y)⁻¹ r k * (x k - h) =
      (nodalProd x (y r) / nodalEraseProd y r (y r)) * (h - y r - ∑ k : Fin n, (x k - y k)) := by
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_inv_cauchySubMatrix_row_mul hx hy hxy r, sum_inv_cauchySubMatrix_row hx hy hxy r,
    Finset.sum_sub_distrib]
  ring

/-- Shifted row weighted sum with `h = (∑ k, x k + xLast) - ∑ k, y k`:
`∑ k, (cauchySubMatrix x y)⁻¹ r k * (x k - h) =`
`-(((y r - xLast) * nodalProd x (y r)) / nodalEraseProd y r (y r))`. -/
theorem sum_inv_cauchySubMatrix_row_mul_sub_succ {n : ℕ} {x y : Fin n → K}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i - y j ≠ 0)
    (r : Fin n) (xLast : K) :
    let h : K := (∑ k : Fin n, x k + xLast) - ∑ k : Fin n, y k
    ∑ k : Fin n, (cauchySubMatrix x y)⁻¹ r k * (x k - h) =
      -(((y r - xLast) * nodalProd x (y r)) / nodalEraseProd y r (y r)) := by
  dsimp only
  rw [sum_inv_cauchySubMatrix_row_mul_sub hx hy hxy r, Finset.sum_sub_distrib]
  ring

/-- Consistency identity for inverse Cauchy matrices: for `z : K` avoiding `y` (`∀ r, z - y r ≠ 0`)
and `h = (∑ k, x k + z) - ∑ k, y k`,
`∑ r, ∑ k, (z - y r)⁻¹ * (cauchySubMatrix x y)⁻¹ r k * (x k - h) = z - h`,
notably without requiring `z ≠ x k`. -/
theorem sum_sum_inv_cauchySubMatrix_consistency {n : ℕ} {x y : Fin n → K}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i - y j ≠ 0)
    {z : K} (hz : ∀ r, z - y r ≠ 0) :
    let h : K := (∑ k : Fin n, x k + z) - ∑ k : Fin n, y k
    ∑ r : Fin n, ∑ k : Fin n, (z - y r)⁻¹ * (cauchySubMatrix x y)⁻¹ r k * (x k - h) = z - h := by
  dsimp only
  have hinner : ∀ r : Fin n,
      ∑ k : Fin n,
          (z - y r)⁻¹ * (cauchySubMatrix x y)⁻¹ r k *
            (x k - ((∑ k : Fin n, x k + z) - ∑ k : Fin n, y k)) =
        nodalProd x (y r) / nodalEraseProd y r (y r) := fun r ↦ by
    simp_rw [mul_assoc, ← Finset.mul_sum, sum_inv_cauchySubMatrix_row_mul_sub_succ hx hy hxy r z]
    have hzr : z - y r ≠ 0 := hz r
    field_simp
    ring
  simp_rw [hinner, dividedDiffEval_univ_nodalProd hy, Finset.sum_sub_distrib]
  ring

/-- Total sum of all entries of `(Matrix.cauchySubMatrix x y)⁻¹`:
`∑ i, ∑ j, (cauchySubMatrix x y)⁻¹ i j = ∑ k, (x k - y k)`. -/
theorem sum_sum_inv_cauchySubMatrix {n : ℕ} {x y : Fin n → K} (hx : Function.Injective x)
    (hy : Function.Injective y) (hxy : ∀ i j, x i - y j ≠ 0) :
    ∑ i : Fin n, ∑ j : Fin n, (cauchySubMatrix x y)⁻¹ i j = ∑ k : Fin n, (x k - y k) := by
  simp_rw [sum_inv_cauchySubMatrix_row hx hy hxy, Finset.sum_neg_distrib,
    dividedDiffEval_univ_nodalProd hy, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma inv_cauchySubMatrix_swap {n : ℕ} {x y : Fin n → K}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i - y j ≠ 0)
    (i j : Fin n) :
    (cauchySubMatrix x y)⁻¹ i j = -((cauchySubMatrix y x)⁻¹ j i) := by
  have hyx : ∀ a b, y a - x b ≠ 0 := fun a b ↦ swap_sub_ne_zero (hxy b a)
  rw [inv_cauchySubMatrix_apply hx hy hxy, inv_cauchySubMatrix_apply hy hx hyx]
  have hden : (y i - x j) * nodalEraseProd y i (y i) * nodalEraseProd x j (x j) =
      -((x j - y i) * nodalEraseProd x j (x j) * nodalEraseProd y i (y i)) := by ring
  rw [hden, div_neg, mul_comm (nodalProd x (y i)) (nodalProd y (x j))]

private lemma sum_inv_cauchySubMatrix_col {n : ℕ} {x y : Fin n → K}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i - y j ≠ 0)
    (j : Fin n) :
    ∑ i : Fin n, (cauchySubMatrix x y)⁻¹ i j = nodalProd y (x j) / nodalEraseProd x j (x j) := by
  have hyx : ∀ i k, y i - x k ≠ 0 := fun i k ↦ swap_sub_ne_zero (hxy k i)
  simp_rw [inv_cauchySubMatrix_swap hx hy hxy, Finset.sum_neg_distrib,
    sum_inv_cauchySubMatrix_row hy hx hyx j, neg_neg]

/-- Right-reciprocal-weighted double sum of `(Matrix.cauchySubMatrix x y)⁻¹`:
when `∀ i, x i ≠ 0`,
`∑ i, ∑ j, (cauchySubMatrix x y)⁻¹ i j / x j = 1 - (∏ i, y i) / (∏ i, x i)`. -/
theorem sum_sum_inv_cauchySubMatrix_div_right {n : ℕ} {x y : Fin n → K}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i - y j ≠ 0)
    (hx0 : ∀ i, x i ≠ 0) :
    ∑ i : Fin n, ∑ j : Fin n, (cauchySubMatrix x y)⁻¹ i j / x j =
      1 - (∏ i : Fin n, y i) / (∏ i : Fin n, x i) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_comm]
    have hcol : ∀ j : Fin (m + 1),
        ∑ i : Fin (m + 1), (cauchySubMatrix x y)⁻¹ i j / x j =
          (nodalProd y (x j) / x j) / nodalEraseProd x j (x j) := fun j ↦ by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, sum_inv_cauchySubMatrix_col hx hy hxy j]
      ring
    simp_rw [hcol]
    let s : Multiset K := Finset.univ.val.map y
    have hsplit : ∀ j : Fin (m + 1),
        nodalProd y (x j) / x j =
          (∑ r ∈ Finset.range (m + 1), (-1 : K) ^ r * s.esymm r * x j ^ (m - r)) +
            ((-1 : K) ^ (m + 1) * ∏ i : Fin (m + 1), y i) * (x j)⁻¹ := fun j ↦ by
      have h := nodalProd_eq_sum_esymm y (x j)
      rw [Finset.sum_range_succ] at h
      simp only [Nat.sub_self, pow_zero, mul_one] at h
      have hes_card : s.esymm (Finset.univ : Finset (Fin (m + 1))).card =
          ∏ i : Fin (m + 1), y i := by
        rw [Finset.esymm_map_val, Finset.powersetCard_self, Finset.sum_singleton]
      have hes_last : s.esymm (m + 1) = ∏ i : Fin (m + 1), y i := by
        simpa only [Finset.card_univ, Fintype.card_fin] using hes_card
      rw [h, add_div, div_eq_mul_inv, Finset.sum_mul, hes_last]
      congr 1
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        have hexp : m + 1 - r = (m - r) + 1 := by omega
        have hxj : x j ≠ 0 := hx0 j
        rw [hexp, pow_succ]
        field_simp
        ring
      · rw [div_eq_mul_inv]
    simp_rw [hsplit, add_div, Finset.sum_add_distrib]
    have hpoly_sum :
        ∑ j : Fin (m + 1),
            (∑ r ∈ Finset.range (m + 1), (-1 : K) ^ r * s.esymm r * x j ^ (m - r)) /
              nodalEraseProd x j (x j) = 1 := by
      rw [sum_range_mul_pow_div_nodalEraseProd x
        (fun r ↦ (-1 : K) ^ r * s.esymm r) (fun r ↦ m - r), Finset.sum_eq_single 0]
      · simp only [pow_zero, Multiset.esymm_zero, one_mul, Nat.sub_zero]
        exact Finset.dividedDiffEval_univ_pow_sub_one (Nat.succ_pos m) hx
      · intro r hr hr0
        rw [Finset.mem_range] at hr
        rw [Finset.dividedDiffEval_univ_pow_eq_zero hx (by omega), mul_zero]
      · intro h0
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h0
    have hneg_sum :
        ∑ j : Fin (m + 1),
            (((-1 : K) ^ (m + 1) * ∏ i : Fin (m + 1), y i) * (x j)⁻¹) /
              nodalEraseProd x j (x j) =
          -((∏ i : Fin (m + 1), y i) / (∏ i : Fin (m + 1), x i)) := by
      have hterm : ∀ j : Fin (m + 1),
          (((-1 : K) ^ (m + 1) * ∏ i : Fin (m + 1), y i) * (x j)⁻¹) /
              nodalEraseProd x j (x j) =
            ((-1 : K) ^ (m + 1) * ∏ i : Fin (m + 1), y i) *
              (x j * nodalEraseProd x j (x j))⁻¹ := fun j ↦ by
        rw [div_eq_mul_inv, mul_inv, mul_assoc, mul_comm (x j)⁻¹]
      simp_rw [hterm, ← Finset.mul_sum,
        Finset.dividedDiffEval_zpow_neg_one (Nat.succ_pos m) hx hx0]
      have hsign : (-1 : K) ^ (m + 1) * (-1 : K) ^ (m + 1) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      calc
        ((-1 : K) ^ (m + 1) * ∏ i : Fin (m + 1), y i) *
            (-((-1 : K) ^ (m + 1)) / (∏ i : Fin (m + 1), x i))
            = -(((-1 : K) ^ (m + 1) * (-1 : K) ^ (m + 1)) *
                ((∏ i : Fin (m + 1), y i) / (∏ i : Fin (m + 1), x i))) := by ring
        _ = -((∏ i : Fin (m + 1), y i) / (∏ i : Fin (m + 1), x i)) := by rw [hsign, one_mul]
    rw [hpoly_sum, hneg_sum, sub_eq_add_neg]

/-- Left-reciprocal-weighted double sum of `(Matrix.cauchySubMatrix x y)⁻¹`:
when `∀ i, y i ≠ 0`,
`∑ i, ∑ j, (y i)⁻¹ * (cauchySubMatrix x y)⁻¹ i j = (∏ i, x i) / (∏ i, y i) - 1`. -/
theorem sum_sum_div_left_inv_cauchySubMatrix {n : ℕ} {x y : Fin n → K}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i - y j ≠ 0)
    (hy0 : ∀ i, y i ≠ 0) :
    ∑ i : Fin n, ∑ j : Fin n, (y i)⁻¹ * (cauchySubMatrix x y)⁻¹ i j =
      (∏ i : Fin n, x i) / (∏ i : Fin n, y i) - 1 := by
  have hyx : ∀ i j, y i - x j ≠ 0 := fun i j ↦ swap_sub_ne_zero (hxy j i)
  have htr : ∀ i j : Fin n,
      (y i)⁻¹ * (cauchySubMatrix x y)⁻¹ i j = -((cauchySubMatrix y x)⁻¹ j i / y i) := fun i j ↦ by
    rw [inv_cauchySubMatrix_swap hx hy hxy i j, div_eq_mul_inv]
    ring
  simp_rw [htr]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_neg_distrib]
  rw [sum_sum_inv_cauchySubMatrix_div_right hy hx hyx hy0]
  ring

/-- Cross-weighted double sum of `(Matrix.cauchySubMatrix x y)⁻¹`:
when `∀ i, x i ≠ 0`,
`∑ i, ∑ j, y i * (cauchySubMatrix x y)⁻¹ i j / x j =`
`((∏ i, y i) / (∏ i, x i)) * ∑ j, (x j - y j)`. -/
theorem sum_sum_mul_inv_cauchySubMatrix_div_right {n : ℕ} {x y : Fin n → K}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i - y j ≠ 0)
    (hx0 : ∀ i, x i ≠ 0) :
    ∑ i : Fin n, ∑ j : Fin n, y i * (cauchySubMatrix x y)⁻¹ i j / x j =
      ((∏ i : Fin n, y i) / (∏ i : Fin n, x i)) * ∑ j : Fin n, (x j - y j) := by
  have hsplit : ∀ i j : Fin n,
      y i * (cauchySubMatrix x y)⁻¹ i j / x j =
        ((nodalProd x (y i) / nodalEraseProd y i (y i)) *
            ((nodalProd y (x j) / nodalEraseProd x j (x j)) / x j)) +
          (cauchySubMatrix x y)⁻¹ i j := fun i j ↦ by
    rw [inv_cauchySubMatrix_apply hx hy hxy]
    have hyx : y i - x j ≠ 0 := swap_sub_ne_zero (hxy j i)
    have hxj : x j ≠ 0 := hx0 j
    have hny : nodalEraseProd y i (y i) ≠ 0 := nodalEraseProd_self_ne_zero hy i
    have hnx : nodalEraseProd x j (x j) ≠ 0 := nodalEraseProd_self_ne_zero hx j
    field_simp
    ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hsep :
      (∑ i : Fin n, ∑ j : Fin n,
          (nodalProd x (y i) / nodalEraseProd y i (y i)) *
            ((nodalProd y (x j) / nodalEraseProd x j (x j)) / x j)) =
        (∑ i : Fin n, nodalProd x (y i) / nodalEraseProd y i (y i)) *
          (∑ j : Fin n, (nodalProd y (x j) / nodalEraseProd x j (x j)) / x j) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hcol_sum :
      ∑ j : Fin n, (nodalProd y (x j) / nodalEraseProd x j (x j)) / x j =
        1 - (∏ i : Fin n, y i) / (∏ i : Fin n, x i) := by
    have h1 : ∀ j : Fin n,
        (nodalProd y (x j) / nodalEraseProd x j (x j)) / x j =
          ∑ i : Fin n, (cauchySubMatrix x y)⁻¹ i j / x j := fun j ↦ by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, sum_inv_cauchySubMatrix_col hx hy hxy j]
      ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    exact sum_sum_inv_cauchySubMatrix_div_right hx hy hxy hx0
  rw [hsep, dividedDiffEval_univ_nodalProd hy, hcol_sum, sum_sum_inv_cauchySubMatrix hx hy hxy,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  ring

/-- Dual cross-weighted double sum of `(Matrix.cauchySubMatrix x y)⁻¹`:
when `∀ i, y i ≠ 0`,
`∑ i, ∑ j, (y i)⁻¹ * (cauchySubMatrix x y)⁻¹ i j * x j =`
`((∏ i, x i) / (∏ i, y i)) * ∑ j, (x j - y j)`. -/
theorem sum_sum_div_left_inv_cauchySubMatrix_mul {n : ℕ} {x y : Fin n → K}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i - y j ≠ 0)
    (hy0 : ∀ i, y i ≠ 0) :
    ∑ i : Fin n, ∑ j : Fin n, (y i)⁻¹ * (cauchySubMatrix x y)⁻¹ i j * x j =
      ((∏ i : Fin n, x i) / (∏ i : Fin n, y i)) * ∑ j : Fin n, (x j - y j) := by
  have hyx : ∀ i j, y i - x j ≠ 0 := fun i j ↦ swap_sub_ne_zero (hxy j i)
  have htr : ∀ i j : Fin n,
      (y i)⁻¹ * (cauchySubMatrix x y)⁻¹ i j * x j =
        -(x j * (cauchySubMatrix y x)⁻¹ j i / y i) := fun i j ↦ by
    rw [inv_cauchySubMatrix_swap hx hy hxy i j, div_eq_mul_inv]
    ring
  simp_rw [htr]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_neg_distrib]
  rw [sum_sum_mul_inv_cauchySubMatrix_div_right hy hx hyx hy0]
  simp only [Finset.sum_sub_distrib]
  ring

/-- Shifted dual cross-weighted double sum of `(Matrix.cauchySubMatrix x y)⁻¹`:
when `∀ i, y i ≠ 0` and `s = ∑ k, (x k - y k)`,
`∑ i, ∑ j, (y i)⁻¹ * (cauchySubMatrix x y)⁻¹ i j * (x j - s) = s`. -/
theorem sum_sum_div_left_inv_cauchySubMatrix_mul_sub {n : ℕ} {x y : Fin n → K}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i - y j ≠ 0)
    (hy0 : ∀ i, y i ≠ 0) :
    let s : K := ∑ k : Fin n, (x k - y k)
    ∑ i : Fin n, ∑ j : Fin n, (y i)⁻¹ * (cauchySubMatrix x y)⁻¹ i j * (x j - s) = s := by
  dsimp only
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_sum_div_left_inv_cauchySubMatrix_mul hx hy hxy hy0,
    sum_sum_div_left_inv_cauchySubMatrix hx hy hxy hy0]
  simp only [Finset.sum_sub_distrib]
  ring

end WeightedSums

/-! ### 6. Low-order evaluations and sharpness witnesses -/

section Witnesses

private lemma fin_two_injective_of_ne {a b : ℚ} (hab : a ≠ b) :
    Function.Injective (fun i : Fin 2 ↦ if i = 0 then a else b) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij hab
  · exact absurd hij.symm hab
  · rfl

/-- Concrete `2 × 2` rational witness verifying Gow's inverse `cauchySubMatrix x y *`
`invCauchySubMatrix x y = 1`, row-weighted sum, total sum, and consistency identity even at the
coincident point `z = x 0`. -/
theorem cauchySubMatrix_inv_witness_rat_two :
    let x : Fin 2 → ℚ := fun i ↦ if i = 0 then 1 else 3
    let y : Fin 2 → ℚ := fun j ↦ if j = 0 then 2 else 5
    let h : ℚ := (∑ k : Fin 2, x k + x 0) - ∑ k : Fin 2, y k
    Function.Injective x ∧ Function.Injective y ∧ (∀ i j, x i - y j ≠ 0) ∧
      cauchySubMatrix x y * invCauchySubMatrix x y = 1 ∧
      ∑ k : Fin 2, (cauchySubMatrix x y)⁻¹ 0 k * x k = (1 : ℚ) / 3 ∧
      ∑ i : Fin 2, ∑ j : Fin 2, (cauchySubMatrix x y)⁻¹ i j = (-3 : ℚ) ∧
      ∑ r : Fin 2, ∑ k : Fin 2,
          (x 0 - y r)⁻¹ * (cauchySubMatrix x y)⁻¹ r k * (x k - h) = x 0 - h := by
  dsimp only
  have hx : Function.Injective (fun i : Fin 2 ↦ if i = 0 then (1 : ℚ) else 3) :=
    fin_two_injective_of_ne (by norm_num)
  have hy : Function.Injective (fun j : Fin 2 ↦ if j = 0 then (2 : ℚ) else 5) :=
    fin_two_injective_of_ne (by norm_num)
  have hxy : ∀ i j : Fin 2,
      (if i = 0 then (1 : ℚ) else 3) - (if j = 0 then (2 : ℚ) else 5) ≠ 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  have hz : ∀ r : Fin 2, (1 : ℚ) - (if r = 0 then (2 : ℚ) else 5) ≠ 0 := fun r ↦ hxy 0 r
  refine ⟨hx, hy, hxy, cauchySubMatrix_mul_invCauchySubMatrix hx hy hxy, ?_, ?_, ?_⟩
  · rw [sum_inv_cauchySubMatrix_row_mul hx hy hxy 0]
    simp only [nodalProd_def, nodalEraseProd_def, Fin.prod_univ_two, Fin.sum_univ_two]
    have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    rw [he0, Finset.prod_singleton]
    norm_num
  · rw [sum_sum_inv_cauchySubMatrix hx hy hxy, Fin.sum_univ_two]
    norm_num
  · exact sum_sum_inv_cauchySubMatrix_consistency hx hy hxy hz

/-- Sharpness witness for node injectivity: with constant `x = ![1, 1]` and injective
`y = ![2, 3]` over `ℚ`, all denominators `x i - y j` are nonzero, yet `cauchySubMatrix x y` is
singular and `cauchySubMatrix x y * invCauchySubMatrix x y ≠ 1`. -/
theorem cauchySubMatrix_not_injective_witness_rat_two :
    let x : Fin 2 → ℚ := fun _ ↦ 1
    let y : Fin 2 → ℚ := fun j ↦ if j = 0 then 2 else 3
    (∀ i j, x i - y j ≠ 0) ∧ Function.Injective y ∧ ¬ Function.Injective x ∧
      ¬ IsUnit (cauchySubMatrix x y) ∧ cauchySubMatrix x y * invCauchySubMatrix x y ≠ 1 := by
  dsimp only
  have hxy : ∀ i j : Fin 2, (1 : ℚ) - (if j = 0 then (2 : ℚ) else 3) ≠ 0 := by
    intro i j
    fin_cases j <;> norm_num
  have hy : Function.Injective (fun j : Fin 2 ↦ if j = 0 then (2 : ℚ) else 3) :=
    fin_two_injective_of_ne (by norm_num)
  have hx : ¬ Function.Injective (fun _ : Fin 2 ↦ (1 : ℚ)) := fun h ↦
    Fin.zero_ne_one (h rfl)
  refine ⟨hxy, hy, hx, ?_, ?_⟩
  · rw [isUnit_cauchySubMatrix_iff hxy]
    exact fun h ↦ hx h.1
  · intro heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 0) heq
    simp only [Matrix.mul_apply, cauchySubMatrix_apply, invCauchySubMatrix_apply,
      Matrix.one_apply_eq] at h00
    have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    simp only [he0, Finset.prod_singleton, sub_self, mul_zero] at h00
    norm_num at h00

/-- Sharpness witness for disjointness `x i - y j ≠ 0`: with injective `x = ![1, 2]` and
`y = ![1, 3]` over `ℚ` sharing `x 0 = y 0 = 1`,
`cauchySubMatrix x y * invCauchySubMatrix x y ≠ 1`. -/
theorem cauchySubMatrix_pole_witness_rat_two :
    let x : Fin 2 → ℚ := fun i ↦ if i = 0 then 1 else 2
    let y : Fin 2 → ℚ := fun j ↦ if j = 0 then 1 else 3
    Function.Injective x ∧ Function.Injective y ∧ x 0 - y 0 = 0 ∧
      cauchySubMatrix x y * invCauchySubMatrix x y ≠ 1 := by
  dsimp only
  have hx : Function.Injective (fun i : Fin 2 ↦ if i = 0 then (1 : ℚ) else 2) :=
    fin_two_injective_of_ne (by norm_num)
  have hy : Function.Injective (fun j : Fin 2 ↦ if j = 0 then (1 : ℚ) else 3) :=
    fin_two_injective_of_ne (by norm_num)
  refine ⟨hx, hy, by norm_num, ?_⟩
  intro heq
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 0) heq
  simp only [Matrix.mul_apply, cauchySubMatrix_apply, invCauchySubMatrix_apply,
    Fin.prod_univ_two, Fin.sum_univ_two, Matrix.one_apply_eq] at h00
  norm_num at h00

end Witnesses

end Matrix

namespace Finset

/-- Sharpness witness for `Finset.dividedDiffEval_zpow_neg_one`: for injective `t = ![0, 1]` over
`ℚ` with `t 0 = 0`, the reciprocal sum evaluates to `1`, whereas `-((-1)^2) / ∏ i, t i = 0`. -/
theorem dividedDiffEval_zpow_neg_one_zero_witness_rat_two :
    let t : Fin 2 → ℚ := fun i ↦ if i = 0 then 0 else 1
    Function.Injective t ∧ t 0 = 0 ∧
      (∑ k : Fin 2, (t k * Matrix.nodalEraseProd t k (t k))⁻¹) ≠
        -((-1 : ℚ) ^ 2) / ∏ i : Fin 2, t i := by
  dsimp only
  have ht : Function.Injective (fun i : Fin 2 ↦ if i = 0 then (0 : ℚ) else 1) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij
  refine ⟨ht, by norm_num, ?_⟩
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, Matrix.nodalEraseProd_def]
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  rw [he0, he1]
  norm_num

end Finset

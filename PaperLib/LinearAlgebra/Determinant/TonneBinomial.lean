module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.SuperFactorial
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Tonne's Binomial Coefficient Determinants

This module formalizes Tonne's evaluation of determinants of matrices of binomial coefficients
$\det \bigl(\binom{x_i}{j+1}\bigr)_{0 \le i, j < \ell}$ via descending Pochhammer polynomials
and Vandermonde matrices, together with the specialization $x_i = d(i+1)$ yielding
$\det \bigl(\binom{d(i+1)}{j+1}\bigr)_{0 \le i, j < \ell} = d^{\ell(\ell+1)/2}$.

## Main results

* `Matrix.det_descPochhammer_succ_eval`: Determinant of the matrix with $(i, j)$-entry
  $(x_i)_{j+1}$ over any commutative ring.
* `Matrix.det_choose_succ_eq_prod_sub_div_superFactorial`: Tonne's general determinant formula
  for $\binom{x_i}{j+1}$ over `ℚ`.
* `Matrix.det_choose_mul_succ_eq_pow_sum`: Specialization to $x_i = d(i + 1)$ over `ℚ`.
* `Matrix.det_choose_mul_succ_eq_pow_sum_int`: Specialization to $x_i = d(i + 1)$ over `ℤ`.

## References

* P. C. Tonne, *A regular determinant of binomial coefficients*, Proc. Amer. Math. Soc. **41**
  (1973), 17–23, Theorem 1.
* Matthew Schmidt, *A determinant of the Artin-Hasse exponential coefficients*, arXiv:2106.06084
  (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

private lemma descPochhammer_natDegree_int : ∀ n : ℕ, (descPochhammer ℤ n).natDegree = n
  | 0 => by simp
  | n + 1 => by
    have hmon : (Polynomial.X - (n : Polynomial ℤ)).Monic := by
      simpa using Polynomial.monic_X_sub_C (n : ℤ)
    have hdeg : (Polynomial.X - (n : Polynomial ℤ)).natDegree = 1 := by
      simpa using Polynomial.natDegree_X_sub_C (n : ℤ)
    rw [descPochhammer_succ_right,
      Polynomial.Monic.natDegree_mul (monic_descPochhammer ℤ n) hmon,
      descPochhammer_natDegree_int n, hdeg]

private lemma descPochhammer_monic (R : Type*) [CommRing R] (n : ℕ) :
    (descPochhammer R n).Monic := by
  rw [← descPochhammer_map (Int.castRingHom R)]
  exact (monic_descPochhammer ℤ n).map (Int.castRingHom R)

private lemma descPochhammer_natDegree (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
    (descPochhammer R n).natDegree = n := by
  rw [← descPochhammer_map (Int.castRingHom R), (monic_descPochhammer ℤ n).natDegree_map,
    descPochhammer_natDegree_int]

private lemma prod_Ioi_fin_succ {R : Type*} [CommMonoid R] {ℓ : ℕ} (f : Fin (ℓ + 1) → R) :
    ∏ j ∈ Finset.Ioi (0 : Fin (ℓ + 1)), f j = ∏ j : Fin ℓ, f j.succ := by
  refine (Finset.prod_nbij (fun (j : Fin ℓ) ↦ j.succ)
    (fun j _ ↦ Finset.mem_Ioi.mpr (Fin.succ_pos j))
    (fun _ _ _ _ h ↦ Fin.succ_injective _ h) ?_ (fun _ _ ↦ rfl)).symm
  intro j hj
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr (Finset.mem_Ioi.mp hj).ne'
  exact ⟨k, Finset.mem_univ k, rfl⟩

private lemma prod_Ioi_succ {R : Type*} [CommMonoid R] {ℓ : ℕ} (i : Fin ℓ)
    (f : Fin (ℓ + 1) → R) :
    ∏ j ∈ Finset.Ioi i.succ, f j = ∏ j ∈ Finset.Ioi i, f j.succ := by
  refine (Finset.prod_nbij (fun (j : Fin ℓ) ↦ j.succ)
    (fun _ hj ↦ Finset.mem_Ioi.mpr (Fin.succ_lt_succ_iff.mpr (Finset.mem_Ioi.mp hj)))
    (fun _ _ _ _ h ↦ Fin.succ_injective _ h) ?_ (fun _ _ ↦ rfl)).symm
  intro j hj
  have hj0 : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le i.succ) (Finset.mem_Ioi.mp hj))
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj0
  exact ⟨k, Finset.mem_Ioi.mpr (Fin.succ_lt_succ_iff.mp (Finset.mem_Ioi.mp hj)), rfl⟩

/-- Determinant of the `ℓ × ℓ` matrix with `(i, j)`-entry given by evaluating the `(j + 1)`-st
descending Pochhammer polynomial at `x i` over an arbitrary commutative ring. -/
theorem det_descPochhammer_succ_eval {R : Type*} [CommRing R] {ℓ : ℕ} (x : Fin ℓ → R) :
    (Matrix.of fun i j : Fin ℓ ↦ (descPochhammer R (j.val + 1)).eval (x i)).det =
      (∏ i : Fin ℓ, x i) * ∏ i : Fin ℓ, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · let v : Fin (ℓ + 1) → R := Fin.cons 0 x
    let p : Fin (ℓ + 1) → Polynomial R := fun j ↦ descPochhammer R j.val
    let M : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) R := Matrix.of fun i j ↦ (p j).eval (v i)
    have hM0 : M.det =
        (Matrix.of fun i j : Fin ℓ ↦ (descPochhammer R (j.val + 1)).eval (x i)).det := by
      rw [Matrix.det_succ_row_zero M, Fin.sum_univ_succ]
      have h00 : M 0 0 = 1 := by simp [M, p, v]
      have h0s : ∀ k : Fin ℓ, M 0 k.succ = 0 := fun k ↦ by
        simp [M, p, v, descPochhammer_ne_zero_eval_zero]
      simp only [Fin.val_zero, pow_zero, h00, one_mul, Fin.succAbove_zero, h0s, mul_zero,
        zero_mul, Finset.sum_const_zero, add_zero]
      rfl
    have hV : (Matrix.vandermonde v).det = M.det :=
      Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v p
        (fun j ↦ descPochhammer_natDegree R j.val) (fun j ↦ descPochhammer_monic R j.val)
    rw [← hM0, ← hV, Matrix.det_vandermonde v, Fin.prod_univ_succ]
    congr 1
    · rw [prod_Ioi_fin_succ]; simp [v]
    · exact Finset.prod_congr rfl fun i _ ↦ by rw [prod_Ioi_succ]; simp [v]

private lemma superFactorial_pos : ∀ n : ℕ, 0 < n.superFactorial
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.factorial_pos _) (superFactorial_pos n)

/-- Tonne's determinant formula for the `ℓ × ℓ` matrix with `(i, j)`-entry
`((x i).choose (j + 1) : ℚ)`. -/
theorem det_choose_succ_eq_prod_sub_div_superFactorial {ℓ : ℕ} (x : Fin ℓ → ℕ) :
    (Matrix.of fun i j : Fin ℓ ↦ ((x i).choose (j.val + 1) : ℚ)).det =
      ((∏ i : Fin ℓ, (x i : ℚ)) *
          ∏ i : Fin ℓ, ∏ j ∈ Finset.Ioi i, ((x j : ℚ) - (x i : ℚ))) /
        (ℓ.superFactorial : ℚ) := by
  let A : Matrix (Fin ℓ) (Fin ℓ) ℚ := Matrix.of fun i j : Fin ℓ ↦ ((x i).choose (j.val + 1) : ℚ)
  have hcol :
      (Matrix.of fun i j : Fin ℓ ↦ (descPochhammer ℚ (j.val + 1)).eval (x i : ℚ)).det =
        (ℓ.superFactorial : ℚ) * A.det := by
    have hmat :
        (Matrix.of fun i j : Fin ℓ ↦ (descPochhammer ℚ (j.val + 1)).eval (x i : ℚ)) =
          Matrix.of fun i j : Fin ℓ ↦ (((j.val + 1).factorial : ℚ) * A i j) := by
      ext i j
      simp only [A, Matrix.of_apply, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    rw [hmat, Matrix.det_mul_row (fun j : Fin ℓ ↦ ((j.val + 1).factorial : ℚ)) A]
    congr 1
    norm_cast
    rw [Fin.prod_univ_eq_prod_range (fun j ↦ (j + 1).factorial) ℓ, Nat.prod_range_factorial_succ]
  have hsf : (ℓ.superFactorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (superFactorial_pos ℓ).ne'
  rw [eq_div_iff hsf, mul_comm, ← hcol,
    det_descPochhammer_succ_eval (fun i : Fin ℓ ↦ (x i : ℚ))]

private lemma det_choose_succ_diag_one :
    ∀ ℓ : ℕ, (Matrix.of fun i j : Fin ℓ ↦ ((i.val + 1).choose (j.val + 1) : ℚ)).det = 1
  | 0 => by simp
  | ℓ + 1 => by
    rw [Matrix.det_succ_column _ (Fin.last ℓ), Fin.sum_univ_castSucc]
    simp only [Matrix.of_apply, Fin.val_last, Fin.succAbove_last]
    have hc : ∀ k : Fin ℓ, ((k.castSucc.val + 1).choose (ℓ + 1) : ℚ) = 0 := fun k ↦ by
      exact_mod_cast Nat.choose_eq_zero_of_lt (by simp [Fin.val_castSucc])
    simp only [hc, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, Nat.choose_self,
      Nat.cast_one, mul_one]
    rw [← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    exact det_choose_succ_diag_one ℓ

private lemma sum_sub_eq_sum_Icc :
    ∀ ℓ : ℕ, (∑ i : Fin ℓ, (ℓ - i.val)) = ∑ k ∈ Finset.Icc 1 ℓ, k
  | 0 => by simp
  | ℓ + 1 => by
    rw [Fin.sum_univ_succ, Fin.val_zero, Nat.sub_zero, ← Finset.Ico_add_one_right_eq_Icc 1 (ℓ + 1),
      Finset.sum_Ico_succ_top (by omega : 1 ≤ ℓ + 1), Finset.Ico_add_one_right_eq_Icc 1 ℓ,
      add_comm (ℓ + 1)]
    simp only [Fin.val_succ, Nat.add_sub_add_right, sum_sub_eq_sum_Icc ℓ]

/-- Tonne's evaluation of the `ℓ × ℓ` determinant with `(i, j)`-entry
`((d * (i + 1)).choose (j + 1) : ℚ)` as `d ^ (1 + 2 + ⋯ + ℓ)`. -/
theorem det_choose_mul_succ_eq_pow_sum (d ℓ : ℕ) :
    (Matrix.of fun i j : Fin ℓ ↦ ((d * (i.val + 1)).choose (j.val + 1) : ℚ)).det =
      (d : ℚ) ^ (∑ k ∈ Finset.Icc 1 ℓ, k) := by
  rw [det_choose_succ_eq_prod_sub_div_superFactorial (fun i : Fin ℓ ↦ d * (i.val + 1))]
  have h1 : (∏ i : Fin ℓ, ((d * (i.val + 1) : ℕ) : ℚ)) =
      (d : ℚ) ^ ℓ * ∏ i : Fin ℓ, ((i.val + 1 : ℕ) : ℚ) := by
    simp [Finset.prod_mul_distrib]
  have h2 :
      (∏ i : Fin ℓ, ∏ j ∈ Finset.Ioi i, (((d * (j.val + 1) : ℕ) : ℚ) - ((d * (i.val +
        1) : ℕ) : ℚ))) =
        (d : ℚ) ^ (∑ i : Fin ℓ, (Finset.Ioi i).card) *
          ∏ i : Fin ℓ, ∏ j ∈ Finset.Ioi i, (((j.val + 1 : ℕ) : ℚ) - ((i.val + 1 : ℕ) : ℚ)) := by
    have hfactor : ∀ i : Fin ℓ,
        (∏ j ∈ Finset.Ioi i, (((d * (j.val + 1) : ℕ) : ℚ) - ((d * (i.val + 1) : ℕ) : ℚ))) =
          (d : ℚ) ^ (Finset.Ioi i).card *
            ∏ j ∈ Finset.Ioi i, (((j.val + 1 : ℕ) : ℚ) - ((i.val + 1 : ℕ) : ℚ)) := fun i ↦ by
      have hterm : ∀ j ∈ Finset.Ioi i,
          (((d * (j.val + 1) : ℕ) : ℚ) - ((d * (i.val + 1) : ℕ) : ℚ)) =
            (d : ℚ) * (((j.val + 1 : ℕ) : ℚ) - ((i.val + 1 : ℕ) : ℚ)) := fun j _ ↦ by
        push_cast; ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const]
    simp_rw [hfactor]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hbase :
      ((∏ i : Fin ℓ, ((i.val + 1 : ℕ) : ℚ)) *
          ∏ i : Fin ℓ, ∏ j ∈ Finset.Ioi i, (((j.val + 1 : ℕ) : ℚ) - ((i.val + 1 : ℕ) : ℚ))) /
        (ℓ.superFactorial : ℚ) = 1 := by
    rw [← det_choose_succ_eq_prod_sub_div_superFactorial (fun i : Fin ℓ ↦ i.val + 1)]
    exact det_choose_succ_diag_one ℓ
  have hexp : ℓ + ∑ i : Fin ℓ, (Finset.Ioi i).card = ∑ k ∈ Finset.Icc 1 ℓ, k := by
    rw [← sum_sub_eq_sum_Icc ℓ]
    simp_rw [Fin.card_Ioi]
    calc
      ℓ + ∑ i : Fin ℓ, (ℓ - 1 - i.val) = ∑ i : Fin ℓ, (1 + (ℓ - 1 - i.val)) := by
        simp [Finset.sum_add_distrib]
      _ = ∑ i : Fin ℓ, (ℓ - i.val) := Finset.sum_congr rfl fun i _ ↦ by have := i.isLt; omega
  rw [h1, h2, ← hexp, pow_add,
    ← mul_one ((d : ℚ) ^ ℓ * (d : ℚ) ^ ∑ i : Fin ℓ, (Finset.Ioi i).card), ← hbase]
  ring

/-- Integer form of Tonne's determinant identity for `((d * (i + 1)).choose (j + 1) : ℤ)`. -/
theorem det_choose_mul_succ_eq_pow_sum_int (d ℓ : ℕ) :
    (Matrix.of fun i j : Fin ℓ ↦ ((d * (i.val + 1)).choose (j.val + 1) : ℤ)).det =
      (d : ℤ) ^ (∑ k ∈ Finset.Icc 1 ℓ, k) := by
  apply Int.cast_injective (α := ℚ)
  have hdet :
      (((Matrix.of fun i j : Fin ℓ ↦ ((d * (i.val + 1)).choose (j.val + 1) : ℤ)).det : ℤ) : ℚ) =
        (Matrix.of fun i j : Fin ℓ ↦ ((d * (i.val + 1)).choose (j.val + 1) : ℚ)).det := by
    rw [← eq_intCast (Int.castRingHom ℚ), RingHom.map_det]
    congr 1
  rw [hdet, det_choose_mul_succ_eq_pow_sum d ℓ]
  exact (Nat.cast_pow d _).symm

/-- Non-degenerate concrete specialization of Tonne's determinant for `d = 2` and `ℓ = 3`. -/
theorem det_choose_mul_succ_two_three :
    (Matrix.of fun i j : Fin 3 ↦ ((2 * (i.val + 1)).choose (j.val + 1) : ℚ)).det = 64 := by
  rw [det_choose_mul_succ_eq_pow_sum 2 3]
  decide

/-- Non-degenerate concrete evaluation of Tonne's general determinant at `x = ![2, 4, 5]`. -/
theorem det_choose_succ_witness :
    (Matrix.of fun i j : Fin 3 ↦ ((![2, 4, 5] i).choose (j.val + 1) : ℚ)).det = 20 := by
  rw [det_choose_succ_eq_prod_sub_div_superFactorial ![2, 4, 5]]
  have h0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
  have h1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
  have h2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
  simp [Fin.prod_univ_three, h0, h1, h2, Nat.superFactorial, Nat.factorial_succ]
  norm_num

/-- Boundary vanishing of Tonne's specialized determinant at `d = 0` for any `1 ≤ ℓ`. -/
theorem det_choose_mul_succ_zero_left {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (Matrix.of fun i j : Fin ℓ ↦ ((0 * (i.val + 1)).choose (j.val + 1) : ℚ)).det = 0 := by
  rw [det_choose_mul_succ_eq_pow_sum 0 ℓ, Nat.cast_zero]
  refine zero_pow (Nat.ne_of_gt ?_)
  exact Finset.sum_pos (fun k hk ↦ (Finset.mem_Icc.mp hk).1) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hℓ⟩⟩

end Matrix

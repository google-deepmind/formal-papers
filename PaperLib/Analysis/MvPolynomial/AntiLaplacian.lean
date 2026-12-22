module

public import TauCeti.Analysis.MvPolynomial.Laplacian

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Explicit Polynomial Right-Inverses of the Planar Laplacian

Over any commutative `ℚ`-algebra `R`, we construct explicit combinatorial right-inverses of the
formal bivariate polynomial Laplacian `MvPolynomial.laplacian` on `MvPolynomial (Fin 2) R`:

* `MvPolynomial.antiLaplacianMonomX`, `MvPolynomial.antiLaplacianMonomY`, and
  `MvPolynomial.antiLaplacianMonomBalanced`, giving the `X 0`-swept, `X 1`-swept, and
  support-balanced polynomial right-inverses on monomials `X 0 ^ m * X 1 ^ n`;
* `MvPolynomial.antiLaplacianX`, `MvPolynomial.antiLaplacianY`, and
  `MvPolynomial.antiLaplacianBalanced`, their `R`-linear extensions across `MvPolynomial (Fin 2) R`;
* unconditional two-term recurrences (`MvPolynomial.antiLaplacianMonomX_rec`,
  `MvPolynomial.antiLaplacianMonomY_rec`), formal and Euclidean differential right-inverse
  theorems (`MvPolynomial.laplacian_antiLaplacianBalanced`,
  `MvPolynomial.surjective_laplacian_fin_two`,
  `MvPolynomial.laplacian_eval_antiLaplacianBalanced`), homogeneity of degree `m + n + 2`, exact
  `+ 2` total-degree shift for nonzero polynomials, harmonicity and nontriviality of the kernel
  difference `antiLaplacianX p - antiLaplacianY p`, and exact support sparsity
  `min m n / 2 + 1` over nontrivial `ℚ`-algebras.

## Main declarations

* `MvPolynomial.antiLaplacianMonomX`, `MvPolynomial.antiLaplacianMonomY`,
  `MvPolynomial.antiLaplacianMonomBalanced`: explicit monomial anti-Laplacians in two variables.
* `MvPolynomial.antiLaplacianX`, `MvPolynomial.antiLaplacianY`,
  `MvPolynomial.antiLaplacianBalanced`: `R`-linear right-inverses of `MvPolynomial.laplacian` on
  `MvPolynomial (Fin 2) R`.
* `MvPolynomial.antiLaplacianMonomX_rec`, `MvPolynomial.antiLaplacianMonomY_rec`: unconditional
  two-term recurrences valid for all `m n : ℕ`.
* `MvPolynomial.laplacian_antiLaplacianMonomX`, `MvPolynomial.laplacian_antiLaplacianMonomY`,
  `MvPolynomial.laplacian_antiLaplacianMonomBalanced`, `MvPolynomial.laplacian_antiLaplacianX`,
  `MvPolynomial.laplacian_antiLaplacianY`, `MvPolynomial.laplacian_antiLaplacianBalanced`,
  `MvPolynomial.surjective_laplacian_fin_two`: algebraic right-inverse and surjectivity theorems.
* `MvPolynomial.laplacian_eval_antiLaplacianX`, `MvPolynomial.laplacian_eval_antiLaplacianY`,
  `MvPolynomial.laplacian_eval_antiLaplacianBalanced`: Euclidean differential Poisson bridge on
  `EuclideanSpace ℝ (Fin 2)`.
* `MvPolynomial.isHomogeneous_antiLaplacianMonomX`,
  `MvPolynomial.isHomogeneous_antiLaplacianMonomY`,
  `MvPolynomial.isHomogeneous_antiLaplacianMonomBalanced`,
  `MvPolynomial.totalDegree_antiLaplacianBalanced_le`,
  `MvPolynomial.totalDegree_antiLaplacianBalanced_of_ne_zero`: homogeneity and exact total-degree
  shift.
* `MvPolynomial.antiLaplacianX_sub_antiLaplacianY_mem_harmonic`,
  `MvPolynomial.antiLaplacianMonomX_two_zero`, `MvPolynomial.antiLaplacianMonomY_two_zero`,
  `MvPolynomial.antiLaplacianMonomX_two_zero_ne_antiLaplacianMonomY_two_zero`: harmonic kernel
  difference and explicit bidegree-`(2, 0)` non-coincidence witness.
* `MvPolynomial.card_support_antiLaplacianMonomX`,
  `MvPolynomial.card_support_antiLaplacianMonomY`,
  `MvPolynomial.card_support_antiLaplacianMonomBalanced`: exact monomial support cardinalities over
  nontrivial `ℚ`-algebras.

## References

* Zewen Shen, Kirill Serkh, *Rapid evaluation of Newtonian potentials on planar domains*,
  arXiv:2208.10443 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped Nat

namespace MvPolynomial

/-! ### Section 1: Coordinate-Swept and Balanced Monomial Anti-Laplacians -/

section MonomialFinTwo

private lemma fin_two_finsupp_eq (s : Fin 2 →₀ ℕ) :
    Finsupp.single (0 : Fin 2) (s 0) + Finsupp.single (1 : Fin 2) (s 1) = s := by
  ext i; fin_cases i <;> simp

private lemma X_zero_pow_mul_X_one_pow_eq_monomial {R : Type*} [CommSemiring R] (m n : ℕ) :
    (X 0 ^ m * X 1 ^ n : MvPolynomial (Fin 2) R) =
      monomial (Finsupp.single 0 m + Finsupp.single 1 n) 1 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]

private lemma monomial_fin_two_eq_smul {R : Type*} [CommSemiring R] (s : Fin 2 →₀ ℕ) (a : R) :
    monomial s a = a • (X 0 ^ s 0 * X 1 ^ s 1 : MvPolynomial (Fin 2) R) := by
  rw [X_zero_pow_mul_X_one_pow_eq_monomial, fin_two_finsupp_eq, smul_monomial, smul_eq_mul,
    mul_one]

end MonomialFinTwo

section Definitions

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Explicit `X 0`-swept polynomial anti-Laplacian of the monomial `X 0 ^ m * X 1 ^ n`, given by
integrating twice in `X 0` and canceling `∂₁²` via an alternating series of length `n / 2 + 1`. -/
def antiLaplacianMonomX (m n : ℕ) : MvPolynomial (Fin 2) R :=
  ∑ k ∈ Finset.range (n / 2 + 1),
    algebraMap ℚ R
        ((-1 : ℚ) ^ k *
          (((m ! : ℚ) * (n ! : ℚ)) /
            (((m + 2 * k + 2)! : ℚ) * ((n - 2 * k)! : ℚ)))) •
      (X 0 ^ (m + 2 * k + 2) * X 1 ^ (n - 2 * k))

theorem antiLaplacianMonomX_def (m n : ℕ) :
    antiLaplacianMonomX R m n =
      ∑ k ∈ Finset.range (n / 2 + 1),
        algebraMap ℚ R
            ((-1 : ℚ) ^ k *
              (((m ! : ℚ) * (n ! : ℚ)) /
                (((m + 2 * k + 2)! : ℚ) * ((n - 2 * k)! : ℚ)))) •
          (X 0 ^ (m + 2 * k + 2) * X 1 ^ (n - 2 * k)) := rfl

/-- Explicit `X 1`-swept polynomial anti-Laplacian of the monomial `X 0 ^ m * X 1 ^ n`, given by
integrating twice in `X 1` and canceling `∂₀²` via an alternating series of length `m / 2 + 1`. -/
def antiLaplacianMonomY (m n : ℕ) : MvPolynomial (Fin 2) R :=
  ∑ k ∈ Finset.range (m / 2 + 1),
    algebraMap ℚ R
        ((-1 : ℚ) ^ k *
          (((m ! : ℚ) * (n ! : ℚ)) /
            (((m - 2 * k)! : ℚ) * ((n + 2 * k + 2)! : ℚ)))) •
      (X 0 ^ (m - 2 * k) * X 1 ^ (n + 2 * k + 2))

theorem antiLaplacianMonomY_def (m n : ℕ) :
    antiLaplacianMonomY R m n =
      ∑ k ∈ Finset.range (m / 2 + 1),
        algebraMap ℚ R
            ((-1 : ℚ) ^ k *
              (((m ! : ℚ) * (n ! : ℚ)) /
                (((m - 2 * k)! : ℚ) * ((n + 2 * k + 2)! : ℚ)))) •
          (X 0 ^ (m - 2 * k) * X 1 ^ (n + 2 * k + 2)) := rfl

/-- Support-balanced polynomial anti-Laplacian of `X 0 ^ m * X 1 ^ n`, sweeping in `X 0` when
`n ≤ m` and in `X 1` when `m < n` so that at most `min m n / 2 + 1` monomials appear. -/
def antiLaplacianMonomBalanced (m n : ℕ) : MvPolynomial (Fin 2) R :=
  if n ≤ m then antiLaplacianMonomX R m n else antiLaplacianMonomY R m n

theorem antiLaplacianMonomBalanced_def (m n : ℕ) :
    antiLaplacianMonomBalanced R m n =
      if n ≤ m then antiLaplacianMonomX R m n else antiLaplacianMonomY R m n := rfl

variable {R}

/-- When `n ≤ m`, `antiLaplacianMonomBalanced` agrees with `antiLaplacianMonomX`. -/
theorem antiLaplacianMonomBalanced_of_le {m n : ℕ} (h : n ≤ m) :
    antiLaplacianMonomBalanced R m n = antiLaplacianMonomX R m n := by
  simp [antiLaplacianMonomBalanced_def, h]

/-- When `m < n`, `antiLaplacianMonomBalanced` agrees with `antiLaplacianMonomY`. -/
theorem antiLaplacianMonomBalanced_of_lt {m n : ℕ} (h : m < n) :
    antiLaplacianMonomBalanced R m n = antiLaplacianMonomY R m n := by
  simp [antiLaplacianMonomBalanced_def, not_le_of_gt h]

/-- `R`-linear extension of `antiLaplacianMonomX` along the monomial basis of
`MvPolynomial (Fin 2) R`. -/
def antiLaplacianX : MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 2) R :=
  Finsupp.linearCombination R (fun s : Fin 2 →₀ ℕ ↦ antiLaplacianMonomX R (s 0) (s 1)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

theorem antiLaplacianX_def :
    (antiLaplacianX : MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 2) R) =
      Finsupp.linearCombination R (fun s : Fin 2 →₀ ℕ ↦ antiLaplacianMonomX R (s 0) (s 1)) ∘ₗ
        (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap := rfl

/-- `R`-linear extension of `antiLaplacianMonomY` along the monomial basis of
`MvPolynomial (Fin 2) R`. -/
def antiLaplacianY : MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 2) R :=
  Finsupp.linearCombination R (fun s : Fin 2 →₀ ℕ ↦ antiLaplacianMonomY R (s 0) (s 1)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

theorem antiLaplacianY_def :
    (antiLaplacianY : MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 2) R) =
      Finsupp.linearCombination R (fun s : Fin 2 →₀ ℕ ↦ antiLaplacianMonomY R (s 0) (s 1)) ∘ₗ
        (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap := rfl

/-- `R`-linear extension of `antiLaplacianMonomBalanced` along the monomial basis of
`MvPolynomial (Fin 2) R`. -/
def antiLaplacianBalanced : MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 2) R :=
  Finsupp.linearCombination R (fun s : Fin 2 →₀ ℕ ↦ antiLaplacianMonomBalanced R (s 0) (s 1)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

theorem antiLaplacianBalanced_def :
    (antiLaplacianBalanced : MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 2) R) =
      Finsupp.linearCombination R
          (fun s : Fin 2 →₀ ℕ ↦ antiLaplacianMonomBalanced R (s 0) (s 1)) ∘ₗ
        (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap := rfl

@[simp, grind =]
theorem antiLaplacianX_monomial (s : Fin 2 →₀ ℕ) (a : R) :
    antiLaplacianX (monomial s a) = a • antiLaplacianMonomX R (s 0) (s 1) := by
  change Finsupp.linearCombination R _ (Finsupp.single s a) = _; simp

@[simp, grind =]
theorem antiLaplacianY_monomial (s : Fin 2 →₀ ℕ) (a : R) :
    antiLaplacianY (monomial s a) = a • antiLaplacianMonomY R (s 0) (s 1) := by
  change Finsupp.linearCombination R _ (Finsupp.single s a) = _; simp

@[simp, grind =]
theorem antiLaplacianBalanced_monomial (s : Fin 2 →₀ ℕ) (a : R) :
    antiLaplacianBalanced (monomial s a) = a • antiLaplacianMonomBalanced R (s 0) (s 1) := by
  change Finsupp.linearCombination R _ (Finsupp.single s a) = _; simp

theorem antiLaplacianX_apply (p : MvPolynomial (Fin 2) R) :
    antiLaplacianX p = ∑ s ∈ p.support, p.coeff s • antiLaplacianMonomX R (s 0) (s 1) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]; simp only [antiLaplacianX_monomial]

theorem antiLaplacianY_apply (p : MvPolynomial (Fin 2) R) :
    antiLaplacianY p = ∑ s ∈ p.support, p.coeff s • antiLaplacianMonomY R (s 0) (s 1) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]; simp only [antiLaplacianY_monomial]

theorem antiLaplacianBalanced_apply (p : MvPolynomial (Fin 2) R) :
    antiLaplacianBalanced p =
      ∑ s ∈ p.support, p.coeff s • antiLaplacianMonomBalanced R (s 0) (s 1) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]; simp only [antiLaplacianBalanced_monomial]

@[simp, grind =]
theorem antiLaplacianX_X_zero_pow_mul_X_one_pow (m n : ℕ) :
    antiLaplacianX (X 0 ^ m * X 1 ^ n : MvPolynomial (Fin 2) R) = antiLaplacianMonomX R m n := by
  rw [X_zero_pow_mul_X_one_pow_eq_monomial, antiLaplacianX_monomial]; simp

@[simp, grind =]
theorem antiLaplacianY_X_zero_pow_mul_X_one_pow (m n : ℕ) :
    antiLaplacianY (X 0 ^ m * X 1 ^ n : MvPolynomial (Fin 2) R) = antiLaplacianMonomY R m n := by
  rw [X_zero_pow_mul_X_one_pow_eq_monomial, antiLaplacianY_monomial]; simp

@[simp, grind =]
theorem antiLaplacianBalanced_X_zero_pow_mul_X_one_pow (m n : ℕ) :
    antiLaplacianBalanced (X 0 ^ m * X 1 ^ n : MvPolynomial (Fin 2) R) =
      antiLaplacianMonomBalanced R m n := by
  rw [X_zero_pow_mul_X_one_pow_eq_monomial, antiLaplacianBalanced_monomial]; simp

@[simp, grind =]
theorem antiLaplacianX_C (c : R) :
    antiLaplacianX (C c : MvPolynomial (Fin 2) R) = c • antiLaplacianMonomX R 0 0 := by
  rw [← monomial_zero', antiLaplacianX_monomial]; simp

@[simp, grind =]
theorem antiLaplacianY_C (c : R) :
    antiLaplacianY (C c : MvPolynomial (Fin 2) R) = c • antiLaplacianMonomY R 0 0 := by
  rw [← monomial_zero', antiLaplacianY_monomial]; simp

@[simp, grind =]
theorem antiLaplacianBalanced_C (c : R) :
    antiLaplacianBalanced (C c : MvPolynomial (Fin 2) R) =
      c • antiLaplacianMonomBalanced R 0 0 := by
  rw [← monomial_zero', antiLaplacianBalanced_monomial]; simp

@[simp, grind =]
theorem antiLaplacianX_one :
    antiLaplacianX (1 : MvPolynomial (Fin 2) R) = antiLaplacianMonomX R 0 0 := by
  rw [← C_1, antiLaplacianX_C, one_smul]

@[simp, grind =]
theorem antiLaplacianY_one :
    antiLaplacianY (1 : MvPolynomial (Fin 2) R) = antiLaplacianMonomY R 0 0 := by
  rw [← C_1, antiLaplacianY_C, one_smul]

@[simp, grind =]
theorem antiLaplacianBalanced_one :
    antiLaplacianBalanced (1 : MvPolynomial (Fin 2) R) = antiLaplacianMonomBalanced R 0 0 := by
  rw [← C_1, antiLaplacianBalanced_C, one_smul]

/-- Swapping `X 0` and `X 1` carries `antiLaplacianMonomX R n m` to `antiLaplacianMonomY R m n`. -/
theorem rename_swap_antiLaplacianMonomX (m n : ℕ) :
    rename (Equiv.swap (0 : Fin 2) 1) (antiLaplacianMonomX R n m) = antiLaplacianMonomY R m n := by
  rw [antiLaplacianMonomX_def, antiLaplacianMonomY_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [AlgHom.map_smul_of_tower]
  congr 1
  · congr 2
    ring
  · simp [Equiv.swap_apply_left, Equiv.swap_apply_right, mul_comm]

/-- Swapping `X 0` and `X 1` carries `antiLaplacianMonomY R n m` to `antiLaplacianMonomX R m n`. -/
theorem rename_swap_antiLaplacianMonomY (m n : ℕ) :
    rename (Equiv.swap (0 : Fin 2) 1) (antiLaplacianMonomY R n m) = antiLaplacianMonomX R m n := by
  have hswap : (Equiv.swap (0 : Fin 2) 1 : Fin 2 → Fin 2) ∘ Equiv.swap 0 1 = id :=
    funext (Equiv.swap_apply_self 0 1)
  rw [← rename_swap_antiLaplacianMonomX, rename_rename, hswap, rename_id_apply]

/-- Coordinate-swap intertwining between `antiLaplacianX` and `antiLaplacianY`. -/
theorem rename_swap_antiLaplacianX (p : MvPolynomial (Fin 2) R) :
    rename (Equiv.swap (0 : Fin 2) 1) (antiLaplacianX p) =
      antiLaplacianY (rename (Equiv.swap (0 : Fin 2) 1) p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [monomial_fin_two_eq_smul, map_smul, AlgHom.map_smul_of_tower, AlgHom.map_smul_of_tower,
      antiLaplacianX_X_zero_pow_mul_X_one_pow, rename_swap_antiLaplacianMonomX]
    simp [Equiv.swap_apply_left, Equiv.swap_apply_right, mul_comm]
  | add p q hp hq =>
    simp [map_add, hp, hq]

/-- Coordinate-swap intertwining between `antiLaplacianY` and `antiLaplacianX`. -/
theorem rename_swap_antiLaplacianY (p : MvPolynomial (Fin 2) R) :
    rename (Equiv.swap (0 : Fin 2) 1) (antiLaplacianY p) =
      antiLaplacianX (rename (Equiv.swap (0 : Fin 2) 1) p) := by
  have hswap : (Equiv.swap (0 : Fin 2) 1 : Fin 2 → Fin 2) ∘ Equiv.swap 0 1 = id :=
    funext (Equiv.swap_apply_self 0 1)
  have h := rename_swap_antiLaplacianX (rename (Equiv.swap (0 : Fin 2) 1) p)
  rw [rename_rename, hswap, rename_id_apply] at h
  rw [← h, rename_rename, hswap, rename_id_apply]

end Definitions

/-! ### Section 2: Unconditional Two-Term Recurrences -/

section Recurrence

variable (R : Type*) [CommRing R] [Algebra ℚ R]

private lemma factorial_add_two_cast (m : ℕ) :
    ((m + 2)! : ℚ) = ((m : ℚ) + 1) * ((m : ℚ) + 2) * (m ! : ℚ) := by
  rw [Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  ring

private lemma init_coeff_eq (m n : ℕ) :
    (-1 : ℚ) ^ 0 * (((m ! : ℚ) * (n ! : ℚ)) / (((m + 2 * 0 + 2)! : ℚ) * ((n - 2 * 0)! : ℚ))) =
      1 / (((m : ℚ) + 1) * ((m : ℚ) + 2)) := by
  have hm : (m ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hn : (n ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp only [pow_zero, mul_zero, add_zero, tsub_zero, one_mul]
  rw [factorial_add_two_cast]
  field_simp

/-- Unconditional two-term recurrence for `antiLaplacianMonomX`, holding for all `m n : ℕ` without
`n ≥ 2` guards since `(n : ℚ) * ((n : ℚ) - 1) = 0` at `n = 0` and `n = 1`. -/
theorem antiLaplacianMonomX_rec (m n : ℕ) :
    antiLaplacianMonomX R m n =
      algebraMap ℚ R (1 / (((m : ℚ) + 1) * ((m : ℚ) + 2))) • (X 0 ^ (m + 2) * X 1 ^ n) -
        algebraMap ℚ R (((n : ℚ) * ((n : ℚ) - 1)) / (((m : ℚ) + 1) * ((m : ℚ) + 2))) •
          antiLaplacianMonomX R (m + 2) (n - 2) := by
  rcases lt_or_ge n 2 with hn | hn
  · have hr : n / 2 + 1 = 1 := by omega
    have hn0 : (n : ℚ) * ((n : ℚ) - 1) = 0 := by interval_cases n <;> norm_num
    rw [antiLaplacianMonomX_def, hr, Finset.sum_range_one, init_coeff_eq, hn0]
    simp only [mul_zero, add_zero, tsub_zero, zero_div, map_zero, zero_smul, sub_zero]
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
    rw [antiLaplacianMonomX_def, Nat.add_div_right n' two_pos, Finset.sum_range_succ', add_comm,
      init_coeff_eq]
    simp only [mul_zero, add_zero, tsub_zero, Nat.add_sub_cancel, sub_eq_add_neg]
    congr 1
    rw [antiLaplacianMonomX_def, ← neg_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp1 : m + 2 * (k + 1) + 2 = m + 2 + 2 * k + 2 := by omega
    have hexp2 : n' + 2 - 2 * (k + 1) = n' - 2 * k := by omega
    rw [hexp1, hexp2, smul_smul, ← map_neg, ← map_mul]
    congr 2
    have hm12 : ((m : ℚ) + 1) * ((m : ℚ) + 2) ≠ 0 := by positivity
    rw [pow_succ, factorial_add_two_cast m, factorial_add_two_cast n']
    push_cast
    field_simp
    ring

/-- Unconditional two-term recurrence for `antiLaplacianMonomY`, holding for all `m n : ℕ` without
`m ≥ 2` guards since `(m : ℚ) * ((m : ℚ) - 1) = 0` at `m = 0` and `m = 1`. -/
theorem antiLaplacianMonomY_rec (m n : ℕ) :
    antiLaplacianMonomY R m n =
      algebraMap ℚ R (1 / (((n : ℚ) + 1) * ((n : ℚ) + 2))) • (X 0 ^ m * X 1 ^ (n + 2)) -
        algebraMap ℚ R (((m : ℚ) * ((m : ℚ) - 1)) / (((n : ℚ) + 1) * ((n : ℚ) + 2))) •
          antiLaplacianMonomY R (m - 2) (n + 2) := by
  rw [← rename_swap_antiLaplacianMonomX, antiLaplacianMonomX_rec R n m, map_sub,
    AlgHom.map_smul_of_tower, AlgHom.map_smul_of_tower, rename_swap_antiLaplacianMonomX]
  simp [Equiv.swap_apply_left, Equiv.swap_apply_right, mul_comm]

end Recurrence

/-! ### Section 3: Algebraic and Differential Right-Inverse Theorems -/

section RightInverse

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma nat_mul_pred_eq_rat (a : ℕ) :
    ((a : R) * ((a - 1 : ℕ) : R)) = algebraMap ℚ R ((a : ℚ) * ((a : ℚ) - 1)) := by
  cases a with
  | zero => simp
  | succ k => simp [map_mul]

private lemma pderiv_twice_X_zero_pow_mul_X_one_pow (m n : ℕ) :
    pderiv 0 (pderiv 0 (X 0 ^ (m + 2) * X 1 ^ n : MvPolynomial (Fin 2) R)) =
      algebraMap ℚ R (((m : ℚ) + 1) * ((m : ℚ) + 2)) • (X 0 ^ m * X 1 ^ n) := by
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  rw [pderiv_mul, pderiv_pow, pderiv_X_self, pderiv_pow, pderiv_X_of_ne h01]
  simp only [mul_zero, add_zero, mul_one]
  change pderiv 0 (((m + 2 : ℕ) : MvPolynomial (Fin 2) R) * X 0 ^ (m + 1) * X 1 ^ n) = _
  rw [pderiv_mul, pderiv_mul]
  have hc : pderiv (0 : Fin 2) ((m + 2 : ℕ) : MvPolynomial (Fin 2) R) = 0 :=
    (pderiv (0 : Fin 2)).map_natCast (m + 2)
  rw [hc, pderiv_pow, pderiv_X_self, pderiv_pow, pderiv_X_of_ne h01]
  simp only [zero_mul, zero_add, mul_one, mul_zero, add_zero, Nat.add_sub_cancel]
  rw [Algebra.smul_def, ← C_eq_algebraMap]
  simp only [map_mul, map_add, map_one, map_natCast, map_ofNat, Nat.cast_add, Nat.cast_ofNat,
    Nat.cast_one]
  ring

private lemma pderiv_twice_X_one_on_monom (m n : ℕ) :
    pderiv 1 (pderiv 1 (X 0 ^ (m + 2) * X 1 ^ n : MvPolynomial (Fin 2) R)) =
      algebraMap ℚ R ((n : ℚ) * ((n : ℚ) - 1)) • (X 0 ^ (m + 2) * X 1 ^ (n - 2)) := by
  have h10 : (0 : Fin 2) ≠ 1 := by decide
  rw [pderiv_mul, pderiv_pow, pderiv_X_of_ne h10, pderiv_pow, pderiv_X_self]
  simp only [mul_zero, zero_mul, zero_add, mul_one]
  rw [pderiv_mul, pderiv_mul, pderiv_pow, pderiv_X_of_ne h10]
  have hc : pderiv (1 : Fin 2) ((n : ℕ) : MvPolynomial (Fin 2) R) = 0 :=
    (pderiv (1 : Fin 2)).map_natCast n
  rw [hc, pderiv_pow, pderiv_X_self]
  simp only [mul_zero, zero_mul, zero_add, mul_one, Nat.sub_sub]
  have hcast : ((n : MvPolynomial (Fin 2) R) * ((n - 1 : ℕ) : MvPolynomial (Fin 2) R)) =
      C (algebraMap ℚ R ((n : ℚ) * ((n : ℚ) - 1))) := by
    rw [← nat_mul_pred_eq_rat (R := R) n, map_mul, map_natCast, map_natCast]
  have h11 : (1 + 1 : ℕ) = 2 := rfl
  rw [h11, Algebra.smul_def, ← C_eq_algebraMap, ← hcast]
  ring

private lemma laplacian_X_zero_pow_add_two_mul_X_one_pow (m n : ℕ) :
    laplacian (X 0 ^ (m + 2) * X 1 ^ n : MvPolynomial (Fin 2) R) =
      algebraMap ℚ R (((m : ℚ) + 1) * ((m : ℚ) + 2)) • (X 0 ^ m * X 1 ^ n) +
        algebraMap ℚ R ((n : ℚ) * ((n : ℚ) - 1)) • (X 0 ^ (m + 2) * X 1 ^ (n - 2)) := by
  rw [laplacian_apply, Fin.sum_univ_two, pderiv_twice_X_zero_pow_mul_X_one_pow,
    pderiv_twice_X_one_on_monom]

/-- `antiLaplacianMonomX` is a formal right-inverse of `laplacian` on every monomial
`X 0 ^ m * X 1 ^ n`. -/
@[simp, grind =]
theorem laplacian_antiLaplacianMonomX (m n : ℕ) :
    laplacian (antiLaplacianMonomX R m n) = X 0 ^ m * X 1 ^ n := by
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    rw [antiLaplacianMonomX_rec, map_sub, map_smul, map_smul,
      laplacian_X_zero_pow_add_two_mul_X_one_pow, smul_add, smul_smul, smul_smul, ← map_mul,
      ← map_mul]
    have hm12 : ((m : ℚ) + 1) * ((m : ℚ) + 2) ≠ 0 := by positivity
    have h1 : (1 / (((m : ℚ) + 1) * ((m : ℚ) + 2))) * (((m : ℚ) + 1) * ((m : ℚ) + 2)) = 1 :=
      one_div_mul_cancel hm12
    have h2 : (1 / (((m : ℚ) + 1) * ((m : ℚ) + 2))) * ((n : ℚ) * ((n : ℚ) - 1)) =
        ((n : ℚ) * ((n : ℚ) - 1)) / (((m : ℚ) + 1) * ((m : ℚ) + 2)) :=
      one_div_mul_eq_div _ _
    rw [h1, h2, map_one, one_smul]
    rcases lt_or_ge n 2 with hn | hn
    · interval_cases n <;> simp
    · rw [ih (n - 2) (by omega) (m + 2), add_sub_cancel_right]

/-- `antiLaplacianMonomY` is a formal right-inverse of `laplacian` on every monomial
`X 0 ^ m * X 1 ^ n`. -/
@[simp, grind =]
theorem laplacian_antiLaplacianMonomY (m n : ℕ) :
    laplacian (antiLaplacianMonomY R m n) = X 0 ^ m * X 1 ^ n := by
  rw [← rename_swap_antiLaplacianMonomX, laplacian_rename (Equiv.swap (0 : Fin 2) 1).injective,
    laplacian_antiLaplacianMonomX]
  simp [Equiv.swap_apply_left, Equiv.swap_apply_right, mul_comm]

/-- `antiLaplacianMonomBalanced` is a formal right-inverse of `laplacian` on every monomial
`X 0 ^ m * X 1 ^ n`. -/
@[simp, grind =]
theorem laplacian_antiLaplacianMonomBalanced (m n : ℕ) :
    laplacian (antiLaplacianMonomBalanced R m n) = X 0 ^ m * X 1 ^ n := by
  rw [antiLaplacianMonomBalanced_def]
  split_ifs <;> simp

/-- `antiLaplacianX` is a right-inverse of the formal Laplacian on `MvPolynomial (Fin 2) R`. -/
@[simp, grind =]
theorem laplacian_antiLaplacianX (p : MvPolynomial (Fin 2) R) :
    laplacian (antiLaplacianX p) = p := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [antiLaplacianX_monomial, map_smul, laplacian_antiLaplacianMonomX,
      ← monomial_fin_two_eq_smul]
  | add p q hp hq =>
    simp [map_add, hp, hq]

/-- `antiLaplacianY` is a right-inverse of the formal Laplacian on `MvPolynomial (Fin 2) R`. -/
@[simp, grind =]
theorem laplacian_antiLaplacianY (p : MvPolynomial (Fin 2) R) :
    laplacian (antiLaplacianY p) = p := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [antiLaplacianY_monomial, map_smul, laplacian_antiLaplacianMonomY,
      ← monomial_fin_two_eq_smul]
  | add p q hp hq =>
    simp [map_add, hp, hq]

/-- `antiLaplacianBalanced` is a right-inverse of the formal Laplacian on
`MvPolynomial (Fin 2) R`. -/
@[simp, grind =]
theorem laplacian_antiLaplacianBalanced (p : MvPolynomial (Fin 2) R) :
    laplacian (antiLaplacianBalanced p) = p := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [antiLaplacianBalanced_monomial, map_smul, laplacian_antiLaplacianMonomBalanced,
      ← monomial_fin_two_eq_smul]
  | add p q hp hq =>
    simp [map_add, hp, hq]

/-- Operator-level right-inverse identity `laplacian ∘ₗ antiLaplacianX = LinearMap.id`. -/
@[simp]
theorem laplacian_comp_antiLaplacianX :
    (laplacian : MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 2) R).comp antiLaplacianX =
      LinearMap.id :=
  LinearMap.ext laplacian_antiLaplacianX

/-- Operator-level right-inverse identity `laplacian ∘ₗ antiLaplacianY = LinearMap.id`. -/
@[simp]
theorem laplacian_comp_antiLaplacianY :
    (laplacian : MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 2) R).comp antiLaplacianY =
      LinearMap.id :=
  LinearMap.ext laplacian_antiLaplacianY

/-- Operator-level right-inverse identity `laplacian ∘ₗ antiLaplacianBalanced = LinearMap.id`. -/
@[simp]
theorem laplacian_comp_antiLaplacianBalanced :
    (laplacian : MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 2) R).comp antiLaplacianBalanced =
      LinearMap.id :=
  LinearMap.ext laplacian_antiLaplacianBalanced

/-- `antiLaplacianX` is injective on `MvPolynomial (Fin 2) R`. -/
theorem injective_antiLaplacianX :
    Function.Injective (antiLaplacianX : MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 2) R) :=
  Function.LeftInverse.injective laplacian_antiLaplacianX

/-- `antiLaplacianY` is injective on `MvPolynomial (Fin 2) R`. -/
theorem injective_antiLaplacianY :
    Function.Injective (antiLaplacianY : MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 2) R) :=
  Function.LeftInverse.injective laplacian_antiLaplacianY

/-- `antiLaplacianBalanced` is injective on `MvPolynomial (Fin 2) R`. -/
theorem injective_antiLaplacianBalanced :
    Function.Injective
      (antiLaplacianBalanced : MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 2) R) :=
  Function.LeftInverse.injective laplacian_antiLaplacianBalanced

@[simp, grind =]
theorem antiLaplacianX_eq_zero_iff (p : MvPolynomial (Fin 2) R) :
    antiLaplacianX p = 0 ↔ p = 0 :=
  map_eq_zero_iff antiLaplacianX injective_antiLaplacianX

@[simp, grind =]
theorem antiLaplacianY_eq_zero_iff (p : MvPolynomial (Fin 2) R) :
    antiLaplacianY p = 0 ↔ p = 0 :=
  map_eq_zero_iff antiLaplacianY injective_antiLaplacianY

@[simp, grind =]
theorem antiLaplacianBalanced_eq_zero_iff (p : MvPolynomial (Fin 2) R) :
    antiLaplacianBalanced p = 0 ↔ p = 0 :=
  map_eq_zero_iff antiLaplacianBalanced injective_antiLaplacianBalanced

/-- Surjectivity of the formal polynomial Laplacian on `MvPolynomial (Fin 2) R` over any
commutative `ℚ`-algebra `R`. -/
theorem surjective_laplacian_fin_two :
    Function.Surjective (laplacian : MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 2) R) :=
  fun p ↦ ⟨antiLaplacianBalanced p, laplacian_antiLaplacianBalanced p⟩

/-- The harmonic kernel `LinearMap.ker laplacian` is disjoint from the range of
`antiLaplacianBalanced`. -/
theorem disjoint_ker_laplacian_range_antiLaplacianBalanced :
    Disjoint (LinearMap.ker (laplacian : MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 2) R))
      (LinearMap.range antiLaplacianBalanced) := by
  rw [Submodule.disjoint_def]
  rintro _ hker ⟨p, rfl⟩
  have hp : p = 0 := by simpa [LinearMap.mem_ker] using hker
  simp [hp]

/-- Internal `R`-module direct-sum decomposition of `MvPolynomial (Fin 2) R` into the harmonic
kernel of `laplacian` and the image of `antiLaplacianBalanced`. -/
theorem ker_laplacian_sup_range_antiLaplacianBalanced :
    LinearMap.ker (laplacian : MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 2) R) ⊔
        LinearMap.range antiLaplacianBalanced =
      ⊤ := by
  rw [eq_top_iff]
  intro q _
  refine Submodule.mem_sup.mpr ⟨q - antiLaplacianBalanced (laplacian q), ?_,
    antiLaplacianBalanced (laplacian q), ⟨laplacian q, rfl⟩, sub_add_cancel q _⟩
  simp [LinearMap.mem_ker]

/-- Evaluating `antiLaplacianX p` on `EuclideanSpace ℝ (Fin 2)` solves Poisson's equation
`Δ u = eval · p` for the Euclidean differential Laplacian. -/
theorem laplacian_eval_antiLaplacianX (p : MvPolynomial (Fin 2) ℝ) :
    Laplacian.laplacian (fun x : EuclideanSpace ℝ (Fin 2) ↦ eval x (antiLaplacianX p)) =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ eval x p := by
  rw [laplacian_eval_euclidean, laplacian_antiLaplacianX]

/-- Evaluating `antiLaplacianY p` on `EuclideanSpace ℝ (Fin 2)` solves Poisson's equation
`Δ u = eval · p` for the Euclidean differential Laplacian. -/
theorem laplacian_eval_antiLaplacianY (p : MvPolynomial (Fin 2) ℝ) :
    Laplacian.laplacian (fun x : EuclideanSpace ℝ (Fin 2) ↦ eval x (antiLaplacianY p)) =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ eval x p := by
  rw [laplacian_eval_euclidean, laplacian_antiLaplacianY]

/-- Evaluating `antiLaplacianBalanced p` on `EuclideanSpace ℝ (Fin 2)` solves Poisson's equation
`Δ u = eval · p` for the Euclidean differential Laplacian. -/
theorem laplacian_eval_antiLaplacianBalanced (p : MvPolynomial (Fin 2) ℝ) :
    Laplacian.laplacian (fun x : EuclideanSpace ℝ (Fin 2) ↦ eval x (antiLaplacianBalanced p)) =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ eval x p := by
  rw [laplacian_eval_euclidean, laplacian_antiLaplacianBalanced]

end RightInverse

/-! ### Section 4: Homogeneity and Exact Total-Degree Shift -/

section HomogeneityAndDegree

/-- Every monomial in `(laplacian q).support` has weight at most `q.totalDegree - 2` in
subtraction-free form `(m.sum fun _ e ↦ e) + 2 ≤ q.totalDegree`. -/
private lemma weight_add_two_le_totalDegree_of_mem_support_laplacian
    {σ R : Type*} [Fintype σ] [CommSemiring R] {q : MvPolynomial σ R} {m : σ →₀ ℕ}
    (hm : m ∈ (laplacian q).support) :
    (m.sum fun _ e ↦ e) + 2 ≤ q.totalDegree := by
  classical
  rw [mem_support_iff, laplacian_apply, coeff_sum] at hm
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [coeff_pderiv] at hi
  have hi1 : (pderiv i q).coeff (m + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hi
  rw [coeff_pderiv] at hi1
  have hi2 : q.coeff (m + Finsupp.single i 1 + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hi1
  have hle : ((m + Finsupp.single i 1 + Finsupp.single i 1).sum fun _ e ↦ e) ≤ q.totalDegree :=
    le_totalDegree (mem_support_iff.mpr hi2)
  have hsum : ((m + Finsupp.single i 1 + Finsupp.single i 1).sum fun _ e ↦ e) =
      (m.sum fun _ e ↦ e) + 2 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
  omega

/-- The formal polynomial Laplacian lowers `totalDegree` by at least `2`. -/
theorem totalDegree_laplacian_le {σ R : Type*} [Fintype σ] [CommSemiring R]
    (q : MvPolynomial σ R) :
    (laplacian q).totalDegree ≤ q.totalDegree - 2 := by
  rw [totalDegree]
  refine Finset.sup_le fun m hm ↦ ?_
  have h := weight_add_two_le_totalDegree_of_mem_support_laplacian hm
  omega

private lemma totalDegree_laplacian_add_two_le {σ R : Type*} [Fintype σ] [CommSemiring R]
    {q : MvPolynomial σ R} (hq : laplacian q ≠ 0) :
    (laplacian q).totalDegree + 2 ≤ q.totalDegree := by
  obtain ⟨m, hm, hsup⟩ :=
    Finset.exists_mem_eq_sup _ (support_nonempty.mpr hq) fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e
  change (laplacian q).totalDegree = _ at hsup
  rw [hsup]
  exact weight_add_two_le_totalDegree_of_mem_support_laplacian hm

private lemma totalDegree_le_of_isHomogeneous {σ R : Type*} [CommSemiring R]
    {q : MvPolynomial σ R} {d : ℕ} (hq : q.IsHomogeneous d) :
    q.totalDegree ≤ d := by
  rw [totalDegree]
  refine Finset.sup_le fun s hs ↦ ?_
  have hw := hq (mem_support_iff.mp hs)
  have hsum : (s.sum fun _ e ↦ e) = d := by
    simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply, Finsupp.sum] using hw
  exact hsum.le

private lemma sum_fin_two_le_totalDegree {R : Type*} [CommSemiring R]
    {p : MvPolynomial (Fin 2) R} {s : Fin 2 →₀ ℕ} (hs : s ∈ p.support) :
    s 0 + s 1 ≤ p.totalDegree := by
  have hle := le_totalDegree hs
  have hsum : (s.sum fun _ e ↦ e) = s 0 + s 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
  omega

private lemma isHomogeneous_sum_support_smul {R : Type*} [CommSemiring R]
    {p : MvPolynomial (Fin 2) R} {d : ℕ} (hp : p.IsHomogeneous d)
    (f : ℕ → ℕ → MvPolynomial (Fin 2) R)
    (hf : ∀ m n, (f m n).IsHomogeneous (m + n + 2)) :
    (∑ s ∈ p.support, p.coeff s • f (s 0) (s 1)).IsHomogeneous (d + 2) := by
  rw [← mem_homogeneousSubmodule]
  refine Submodule.sum_mem _ fun s hs ↦ Submodule.smul_mem _ _ ?_
  rw [mem_homogeneousSubmodule]
  have hsdeg : s 0 + s 1 = d := by
    simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply, Finsupp.sum_fintype,
      Fin.sum_univ_two] using hp (mem_support_iff.mp hs)
  exact hsdeg ▸ hf (s 0) (s 1)

private lemma totalDegree_sum_support_smul_le {R : Type*} [CommSemiring R]
    (p : MvPolynomial (Fin 2) R) (f : ℕ → ℕ → MvPolynomial (Fin 2) R)
    (hf : ∀ m n, (f m n).IsHomogeneous (m + n + 2)) :
    (∑ s ∈ p.support, p.coeff s • f (s 0) (s 1)).totalDegree ≤ p.totalDegree + 2 :=
  totalDegree_finsetSum_le fun s hs ↦ (totalDegree_smul_le _ _).trans <|
    (totalDegree_le_of_isHomogeneous (hf (s 0) (s 1))).trans
      (Nat.add_le_add_right (sum_fin_two_le_totalDegree hs) 2)

section CommRing

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- `antiLaplacianMonomX R m n` is homogeneous of total degree `m + n + 2`. -/
theorem isHomogeneous_antiLaplacianMonomX (m n : ℕ) :
    (antiLaplacianMonomX R m n).IsHomogeneous (m + n + 2) := by
  rw [← mem_homogeneousSubmodule, antiLaplacianMonomX_def]
  refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
  rw [mem_homogeneousSubmodule]
  rw [Finset.mem_range] at hk
  have hdeg : 1 * (m + 2 * k + 2) + 1 * (n - 2 * k) = m + n + 2 := by omega
  exact hdeg ▸ ((isHomogeneous_X R (0 : Fin 2)).pow _).mul ((isHomogeneous_X R (1 : Fin 2)).pow _)

/-- `antiLaplacianMonomY R m n` is homogeneous of total degree `m + n + 2`. -/
theorem isHomogeneous_antiLaplacianMonomY (m n : ℕ) :
    (antiLaplacianMonomY R m n).IsHomogeneous (m + n + 2) := by
  rw [← mem_homogeneousSubmodule, antiLaplacianMonomY_def]
  refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
  rw [mem_homogeneousSubmodule]
  rw [Finset.mem_range] at hk
  have hdeg : 1 * (m - 2 * k) + 1 * (n + 2 * k + 2) = m + n + 2 := by omega
  exact hdeg ▸ ((isHomogeneous_X R (0 : Fin 2)).pow _).mul ((isHomogeneous_X R (1 : Fin 2)).pow _)

/-- `antiLaplacianMonomBalanced R m n` is homogeneous of total degree `m + n + 2`. -/
theorem isHomogeneous_antiLaplacianMonomBalanced (m n : ℕ) :
    (antiLaplacianMonomBalanced R m n).IsHomogeneous (m + n + 2) := by
  rw [antiLaplacianMonomBalanced_def]
  split_ifs
  · exact isHomogeneous_antiLaplacianMonomX m n
  · exact isHomogeneous_antiLaplacianMonomY m n

/-- `antiLaplacianX` shifts homogeneous degree by `+ 2`. -/
protected theorem IsHomogeneous.antiLaplacianX {p : MvPolynomial (Fin 2) R} {d : ℕ}
    (hp : p.IsHomogeneous d) :
    (antiLaplacianX p).IsHomogeneous (d + 2) := by
  rw [antiLaplacianX_apply]
  exact isHomogeneous_sum_support_smul hp (antiLaplacianMonomX R) isHomogeneous_antiLaplacianMonomX

/-- `antiLaplacianY` shifts homogeneous degree by `+ 2`. -/
protected theorem IsHomogeneous.antiLaplacianY {p : MvPolynomial (Fin 2) R} {d : ℕ}
    (hp : p.IsHomogeneous d) :
    (antiLaplacianY p).IsHomogeneous (d + 2) := by
  rw [antiLaplacianY_apply]
  exact isHomogeneous_sum_support_smul hp (antiLaplacianMonomY R) isHomogeneous_antiLaplacianMonomY

/-- `antiLaplacianBalanced` shifts homogeneous degree by `+ 2`. -/
protected theorem IsHomogeneous.antiLaplacianBalanced {p : MvPolynomial (Fin 2) R} {d : ℕ}
    (hp : p.IsHomogeneous d) :
    (antiLaplacianBalanced p).IsHomogeneous (d + 2) := by
  rw [antiLaplacianBalanced_apply]
  exact isHomogeneous_sum_support_smul hp (antiLaplacianMonomBalanced R)
    isHomogeneous_antiLaplacianMonomBalanced

/-- Upper bound `(antiLaplacianX p).totalDegree ≤ p.totalDegree + 2` for every bivariate
polynomial `p`. -/
theorem totalDegree_antiLaplacianX_le (p : MvPolynomial (Fin 2) R) :
    (antiLaplacianX p).totalDegree ≤ p.totalDegree + 2 := by
  rw [antiLaplacianX_apply]
  exact totalDegree_sum_support_smul_le p (antiLaplacianMonomX R) isHomogeneous_antiLaplacianMonomX

/-- Upper bound `(antiLaplacianY p).totalDegree ≤ p.totalDegree + 2` for every bivariate
polynomial `p`. -/
theorem totalDegree_antiLaplacianY_le (p : MvPolynomial (Fin 2) R) :
    (antiLaplacianY p).totalDegree ≤ p.totalDegree + 2 := by
  rw [antiLaplacianY_apply]
  exact totalDegree_sum_support_smul_le p (antiLaplacianMonomY R) isHomogeneous_antiLaplacianMonomY

/-- Upper bound `(antiLaplacianBalanced p).totalDegree ≤ p.totalDegree + 2` for every bivariate
polynomial `p`. -/
theorem totalDegree_antiLaplacianBalanced_le (p : MvPolynomial (Fin 2) R) :
    (antiLaplacianBalanced p).totalDegree ≤ p.totalDegree + 2 := by
  rw [antiLaplacianBalanced_apply]
  exact totalDegree_sum_support_smul_le p (antiLaplacianMonomBalanced R)
    isHomogeneous_antiLaplacianMonomBalanced

/-- Exact total-degree shift `(antiLaplacianX p).totalDegree = p.totalDegree + 2` whenever
`p ≠ 0`. -/
theorem totalDegree_antiLaplacianX_of_ne_zero {p : MvPolynomial (Fin 2) R} (hp : p ≠ 0) :
    (antiLaplacianX p).totalDegree = p.totalDegree + 2 := by
  refine le_antisymm (totalDegree_antiLaplacianX_le p) ?_
  simpa using totalDegree_laplacian_add_two_le (q := antiLaplacianX p) (by simpa using hp)

/-- Exact total-degree shift `(antiLaplacianY p).totalDegree = p.totalDegree + 2` whenever
`p ≠ 0`. -/
theorem totalDegree_antiLaplacianY_of_ne_zero {p : MvPolynomial (Fin 2) R} (hp : p ≠ 0) :
    (antiLaplacianY p).totalDegree = p.totalDegree + 2 := by
  refine le_antisymm (totalDegree_antiLaplacianY_le p) ?_
  simpa using totalDegree_laplacian_add_two_le (q := antiLaplacianY p) (by simpa using hp)

/-- Exact total-degree shift `(antiLaplacianBalanced p).totalDegree = p.totalDegree + 2` whenever
`p ≠ 0`. -/
theorem totalDegree_antiLaplacianBalanced_of_ne_zero {p : MvPolynomial (Fin 2) R} (hp : p ≠ 0) :
    (antiLaplacianBalanced p).totalDegree = p.totalDegree + 2 := by
  refine le_antisymm (totalDegree_antiLaplacianBalanced_le p) ?_
  simpa using totalDegree_laplacian_add_two_le (q := antiLaplacianBalanced p) (by simpa using hp)

end CommRing

end HomogeneityAndDegree

/-! ### Section 5: Harmonic Kernel Difference and Explicit Non-Coincidence Witness -/

section HarmonicDifference

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The difference between the `X 0`-swept and `X 1`-swept anti-Laplacians of any polynomial is
formally harmonic. -/
@[simp, grind =]
theorem laplacian_antiLaplacianX_sub_antiLaplacianY (p : MvPolynomial (Fin 2) R) :
    laplacian (antiLaplacianX p - antiLaplacianY p) = 0 := by
  rw [map_sub, laplacian_antiLaplacianX, laplacian_antiLaplacianY, sub_self]

/-- For every `p : MvPolynomial (Fin 2) R`, `antiLaplacianX p - antiLaplacianY p` lies in the
harmonic kernel `LinearMap.ker laplacian`. -/
theorem antiLaplacianX_sub_antiLaplacianY_mem_harmonic (p : MvPolynomial (Fin 2) R) :
    antiLaplacianX p - antiLaplacianY p ∈
      LinearMap.ker (laplacian : MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 2) R) :=
  laplacian_antiLaplacianX_sub_antiLaplacianY p

/-- For every bidegree `(m, n)`, the difference
`antiLaplacianMonomX R m n - antiLaplacianMonomY R m n` belongs to
`harmonicSubmodule (Fin 2) R (m + n + 2)`. -/
theorem antiLaplacianMonomX_sub_antiLaplacianMonomY_mem_harmonicSubmodule (m n : ℕ) :
    antiLaplacianMonomX R m n - antiLaplacianMonomY R m n ∈
      harmonicSubmodule (Fin 2) R (m + n + 2) := by
  rw [mem_harmonicSubmodule_iff]
  refine ⟨?_, ?_⟩
  · rw [← mem_homogeneousSubmodule]
    exact Submodule.sub_mem _ (isHomogeneous_antiLaplacianMonomX m n)
      (isHomogeneous_antiLaplacianMonomY m n)
  · rw [map_sub, laplacian_antiLaplacianMonomX, laplacian_antiLaplacianMonomY, sub_self]

/-- For `p` homogeneous of degree `d`, `antiLaplacianX p - antiLaplacianY p` lies in
`harmonicSubmodule (Fin 2) R (d + 2)`. -/
protected theorem IsHomogeneous.antiLaplacianX_sub_antiLaplacianY_mem_harmonicSubmodule
    {p : MvPolynomial (Fin 2) R} {d : ℕ} (hp : p.IsHomogeneous d) :
    antiLaplacianX p - antiLaplacianY p ∈ harmonicSubmodule (Fin 2) R (d + 2) := by
  rw [mem_harmonicSubmodule_iff]
  refine ⟨?_, laplacian_antiLaplacianX_sub_antiLaplacianY p⟩
  rw [← mem_homogeneousSubmodule]
  exact Submodule.sub_mem _ hp.antiLaplacianX hp.antiLaplacianY

/-- Over `ℝ`, `eval · (antiLaplacianX p - antiLaplacianY p)` is a smooth harmonic function on the
entire Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
theorem harmonicOnNhd_eval_antiLaplacianX_sub_antiLaplacianY (p : MvPolynomial (Fin 2) ℝ) :
    InnerProductSpace.HarmonicOnNhd
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ eval x (antiLaplacianX p - antiLaplacianY p))
      Set.univ :=
  (harmonicOnNhd_eval_euclidean_iff _).mpr (laplacian_antiLaplacianX_sub_antiLaplacianY p)

/-- Closed form of `antiLaplacianMonomX R 0 0`. -/
theorem antiLaplacianMonomX_zero_zero :
    antiLaplacianMonomX R 0 0 = algebraMap ℚ R (1 / 2) • X 0 ^ 2 := by
  simp [antiLaplacianMonomX_def]

/-- Closed form of `antiLaplacianMonomY R 0 0`. -/
theorem antiLaplacianMonomY_zero_zero :
    antiLaplacianMonomY R 0 0 = algebraMap ℚ R (1 / 2) • X 1 ^ 2 := by
  simp [antiLaplacianMonomY_def]

/-- Closed form of `antiLaplacianMonomBalanced R 0 0`. -/
theorem antiLaplacianMonomBalanced_zero_zero :
    antiLaplacianMonomBalanced R 0 0 = algebraMap ℚ R (1 / 2) • X 0 ^ 2 := by
  rw [antiLaplacianMonomBalanced_of_le le_rfl, antiLaplacianMonomX_zero_zero]

/-- Explicit bidegree-`(2, 0)` value `antiLaplacianMonomX R 2 0 = (1 / 12) • X 0 ^ 4`. -/
theorem antiLaplacianMonomX_two_zero :
    antiLaplacianMonomX R 2 0 = algebraMap ℚ R (1 / 12) • X 0 ^ 4 := by
  rw [antiLaplacianMonomX_def]
  simp only [Nat.zero_div, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_zero,
    add_zero, tsub_zero, one_mul, mul_one]
  congr 2
  norm_num [Nat.factorial]

/-- Explicit bidegree-`(2, 0)` value
`antiLaplacianMonomY R 2 0 = (1 / 2) • (X 0 ^ 2 * X 1 ^ 2) - (1 / 12) • X 1 ^ 4`. -/
theorem antiLaplacianMonomY_two_zero :
    antiLaplacianMonomY R 2 0 =
      algebraMap ℚ R (1 / 2) • (X 0 ^ 2 * X 1 ^ 2) - algebraMap ℚ R (1 / 12) • X 1 ^ 4 := by
  rw [antiLaplacianMonomY_def]
  have hr : (2 : ℕ) / 2 + 1 = 2 := by norm_num
  rw [hr, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, mul_zero, tsub_zero, zero_add, one_mul, pow_one, mul_one, tsub_self, one_mul]
  have h1 : (((2 ! : ℚ) * (0 ! : ℚ)) / (((2 ! : ℚ) * (2 ! : ℚ)))) = 1 / 2 := by
    norm_num [Nat.factorial]
  have h2 : (-1 : ℚ) * (((2 ! : ℚ) * (0 ! : ℚ)) / (((0 ! : ℚ) * (4 ! : ℚ)))) = -(1 / 12) := by
    norm_num [Nat.factorial]
  rw [h1, h2, map_neg, neg_smul, ← sub_eq_add_neg]

/-- Over any nontrivial commutative `ℚ`-algebra `R`, `antiLaplacianMonomX R 2 0` and
`antiLaplacianMonomY R 2 0` are distinct polynomial solutions of `Δ u = X 0 ^ 2`. -/
theorem antiLaplacianMonomX_two_zero_ne_antiLaplacianMonomY_two_zero [Nontrivial R] :
    antiLaplacianMonomX R 2 0 ≠ antiLaplacianMonomY R 2 0 := by
  intro h
  have heval := congrArg (eval ![1, 0]) h
  rw [antiLaplacianMonomX_two_zero, antiLaplacianMonomY_two_zero] at heval
  simp only [Algebra.smul_def, ← C_eq_algebraMap, map_sub, map_mul, map_pow, eval_C, eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow, mul_one,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at heval
  exact (map_ne_zero_iff (algebraMap ℚ R) (algebraMap ℚ R).injective).mpr (by norm_num) heval

/-- Over any nontrivial commutative `ℚ`-algebra `R`, the linear right-inverses `antiLaplacianX`
and `antiLaplacianY` are distinct operators. -/
theorem antiLaplacianX_ne_antiLaplacianY [Nontrivial R] :
    (antiLaplacianX : MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 2) R) ≠ antiLaplacianY := by
  intro h
  have h20 := LinearMap.congr_fun h (X 0 ^ 2 * X 1 ^ 0 : MvPolynomial (Fin 2) R)
  rw [antiLaplacianX_X_zero_pow_mul_X_one_pow, antiLaplacianY_X_zero_pow_mul_X_one_pow] at h20
  exact antiLaplacianMonomX_two_zero_ne_antiLaplacianMonomY_two_zero h20

/-- Negative witness for `harmonicSubmodule (Fin 2) R 4`: while
`antiLaplacianMonomX R 2 0 - antiLaplacianMonomY R 2 0 ∈ harmonicSubmodule (Fin 2) R 4`, the
individual right-inverse `antiLaplacianMonomX R 2 0` is homogeneous of degree `4` yet not
harmonic over any nontrivial `ℚ`-algebra `R`. -/
theorem antiLaplacianMonomX_two_zero_notMem_harmonicSubmodule [Nontrivial R] :
    antiLaplacianMonomX R 2 0 ∉ harmonicSubmodule (Fin 2) R 4 := by
  rw [mem_harmonicSubmodule_iff]
  rintro ⟨_, hΔ⟩
  rw [laplacian_antiLaplacianMonomX, pow_zero, mul_one] at hΔ
  have heval := congrArg (eval ![1, 0]) hΔ
  simp at heval

end HarmonicDifference

/-! ### Section 6: Exact Monomial Support Sparsity Over Nontrivial `ℚ`-Algebras -/

section SupportSparsity

private lemma support_sum_monomial_eq_image {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (s : Finset ℕ) (idx : ℕ → σ →₀ ℕ) (c : ℕ → R) (hidx : Set.InjOn idx s)
    (hc : ∀ k ∈ s, c k ≠ 0) :
    (∑ k ∈ s, monomial (idx k) (c k)).support = s.image idx := by
  classical
  ext u
  rw [mem_support_iff, coeff_sum, Finset.mem_image]
  constructor
  · intro hne
    obtain ⟨k, hk, hkne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [coeff_monomial] at hkne
    split_ifs at hkne with hku
    · exact ⟨k, hk, hku.symm⟩
    · exact absurd rfl hkne
  · rintro ⟨k, hk, rfl⟩
    rw [Finset.sum_eq_single k]
    · simp [hc k hk]
    · intro j hj hjk
      rw [coeff_monomial, ite_eq_right_iff]
      exact fun heq ↦ absurd (hidx hj hk heq.symm) hjk
    · exact fun hk' ↦ absurd hk hk'

variable (R : Type*) [CommRing R] [Algebra ℚ R]

private lemma factorial_ratio_ne_zero [Nontrivial R] (a b c d k : ℕ) :
    algebraMap ℚ R ((-1 : ℚ) ^ k * (((a ! : ℚ) * (b ! : ℚ)) / (((c ! : ℚ) * (d ! : ℚ))))) ≠ 0 := by
  rw [map_ne_zero_iff _ (algebraMap ℚ R).injective]
  refine mul_ne_zero (pow_ne_zero k (by norm_num)) (div_ne_zero ?_ ?_) <;>
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- Exact support cardinality `(antiLaplacianMonomX R m n).support.card = n / 2 + 1` over any
nontrivial commutative `ℚ`-algebra `R`. -/
@[simp, grind =]
theorem card_support_antiLaplacianMonomX [Nontrivial R] (m n : ℕ) :
    (antiLaplacianMonomX R m n).support.card = n / 2 + 1 := by
  let idx : ℕ → Fin 2 →₀ ℕ := fun k ↦
    Finsupp.single 0 (m + 2 * k + 2) + Finsupp.single 1 (n - 2 * k)
  have hidx : Function.Injective idx := by
    intro j k hjk
    have h0 := congrArg (fun s : Fin 2 →₀ ℕ ↦ s 0) hjk
    simp only [idx, add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide)] at h0
    omega
  have heq : antiLaplacianMonomX R m n =
      ∑ k ∈ Finset.range (n / 2 + 1),
        monomial (idx k)
          (algebraMap ℚ R
            ((-1 : ℚ) ^ k *
              (((m ! : ℚ) * (n ! : ℚ)) /
                (((m + 2 * k + 2)! : ℚ) * ((n - 2 * k)! : ℚ))))) := by
    rw [antiLaplacianMonomX_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [X_zero_pow_mul_X_one_pow_eq_monomial, smul_monomial, smul_eq_mul, mul_one]
  rw [heq, support_sum_monomial_eq_image _ idx _ hidx.injOn
      (fun k _ ↦ factorial_ratio_ne_zero R m n (m + 2 * k + 2) (n - 2 * k) k),
    Finset.card_image_of_injective _ hidx, Finset.card_range]

/-- Exact support cardinality `(antiLaplacianMonomY R m n).support.card = m / 2 + 1` over any
nontrivial commutative `ℚ`-algebra `R`. -/
@[simp, grind =]
theorem card_support_antiLaplacianMonomY [Nontrivial R] (m n : ℕ) :
    (antiLaplacianMonomY R m n).support.card = m / 2 + 1 := by
  let idx : ℕ → Fin 2 →₀ ℕ := fun k ↦
    Finsupp.single 0 (m - 2 * k) + Finsupp.single 1 (n + 2 * k + 2)
  have hidx : Function.Injective idx := by
    intro j k hjk
    have h1 := congrArg (fun s : Fin 2 →₀ ℕ ↦ s 1) hjk
    simp only [idx, add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide)] at h1
    omega
  have heq : antiLaplacianMonomY R m n =
      ∑ k ∈ Finset.range (m / 2 + 1),
        monomial (idx k)
          (algebraMap ℚ R
            ((-1 : ℚ) ^ k *
              (((m ! : ℚ) * (n ! : ℚ)) /
                (((m - 2 * k)! : ℚ) * ((n + 2 * k + 2)! : ℚ))))) := by
    rw [antiLaplacianMonomY_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [X_zero_pow_mul_X_one_pow_eq_monomial, smul_monomial, smul_eq_mul, mul_one]
  rw [heq, support_sum_monomial_eq_image _ idx _ hidx.injOn
      (fun k _ ↦ factorial_ratio_ne_zero R m n (m - 2 * k) (n + 2 * k + 2) k),
    Finset.card_image_of_injective _ hidx, Finset.card_range]

/-- Exact support cardinality `(antiLaplacianMonomBalanced R m n).support.card = min m n / 2 + 1`
over any nontrivial commutative `ℚ`-algebra `R`. -/
@[simp, grind =]
theorem card_support_antiLaplacianMonomBalanced [Nontrivial R] (m n : ℕ) :
    (antiLaplacianMonomBalanced R m n).support.card = min m n / 2 + 1 := by
  rw [antiLaplacianMonomBalanced_def]
  split_ifs with h
  · rw [card_support_antiLaplacianMonomX, min_eq_right h]
  · rw [card_support_antiLaplacianMonomY, min_eq_left (le_of_not_ge h)]

/-- `antiLaplacianMonomBalanced` achieves the minimum support cardinality of the two coordinate
sweeps `antiLaplacianMonomX` and `antiLaplacianMonomY`. -/
theorem card_support_antiLaplacianMonomBalanced_eq_min [Nontrivial R] (m n : ℕ) :
    (antiLaplacianMonomBalanced R m n).support.card =
      min (antiLaplacianMonomX R m n).support.card (antiLaplacianMonomY R m n).support.card := by
  rw [card_support_antiLaplacianMonomBalanced, card_support_antiLaplacianMonomX,
    card_support_antiLaplacianMonomY]
  omega

/-- Over any nontrivial `ℚ`-algebra `R`, `antiLaplacianMonomX R m n` is nonzero. -/
theorem antiLaplacianMonomX_ne_zero [Nontrivial R] (m n : ℕ) :
    antiLaplacianMonomX R m n ≠ 0 := by
  intro h; have hc := card_support_antiLaplacianMonomX R m n; simp [h] at hc

/-- Over any nontrivial `ℚ`-algebra `R`, `antiLaplacianMonomY R m n` is nonzero. -/
theorem antiLaplacianMonomY_ne_zero [Nontrivial R] (m n : ℕ) :
    antiLaplacianMonomY R m n ≠ 0 := by
  intro h; have hc := card_support_antiLaplacianMonomY R m n; simp [h] at hc

/-- Over any nontrivial `ℚ`-algebra `R`, `antiLaplacianMonomBalanced R m n` is nonzero. -/
theorem antiLaplacianMonomBalanced_ne_zero [Nontrivial R] (m n : ℕ) :
    antiLaplacianMonomBalanced R m n ≠ 0 := by
  intro h; have hc := card_support_antiLaplacianMonomBalanced R m n; simp [h] at hc

/-- Exact total degree `(antiLaplacianMonomX R m n).totalDegree = m + n + 2` over any nontrivial
`ℚ`-algebra `R`. -/
@[simp, grind =]
theorem totalDegree_antiLaplacianMonomX [Nontrivial R] (m n : ℕ) :
    (antiLaplacianMonomX R m n).totalDegree = m + n + 2 :=
  (isHomogeneous_antiLaplacianMonomX m n).totalDegree (antiLaplacianMonomX_ne_zero R m n)

/-- Exact total degree `(antiLaplacianMonomY R m n).totalDegree = m + n + 2` over any nontrivial
`ℚ`-algebra `R`. -/
@[simp, grind =]
theorem totalDegree_antiLaplacianMonomY [Nontrivial R] (m n : ℕ) :
    (antiLaplacianMonomY R m n).totalDegree = m + n + 2 :=
  (isHomogeneous_antiLaplacianMonomY m n).totalDegree (antiLaplacianMonomY_ne_zero R m n)

/-- Exact total degree `(antiLaplacianMonomBalanced R m n).totalDegree = m + n + 2` over any
nontrivial `ℚ`-algebra `R`. -/
@[simp, grind =]
theorem totalDegree_antiLaplacianMonomBalanced [Nontrivial R] (m n : ℕ) :
    (antiLaplacianMonomBalanced R m n).totalDegree = m + n + 2 :=
  (isHomogeneous_antiLaplacianMonomBalanced m n).totalDegree
    (antiLaplacianMonomBalanced_ne_zero R m n)

end SupportSparsity

end MvPolynomial

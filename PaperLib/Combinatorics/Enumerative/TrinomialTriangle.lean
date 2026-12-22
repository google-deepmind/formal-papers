module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Nat.Choose.Multinomial
public import PaperLib.Combinatorics.Enumerative.CentralTrinomial
public import PaperLib.Combinatorics.Enumerative.Multinomial.Trinomial

/-!
# Trinomial Triangle Coefficients and Laurent Generating Function

This module develops Andrews's trinomial triangle coefficients $\binom{n}{k}_2$ (OEIS A027907),
indexed by row $n \in \mathbb{N}$ and column $k \in \mathbb{Z}$, defined as the coefficient of
$T^k$ in $(1 + T + T^{-1})^n$ — equivalently, the coefficient of $X^{n+k}$ in $(1 + X + X^2)^n$
for $-n \le k \le n$ and $0$ otherwise.

## Main declarations

- `Nat.trinomialTriangle`, `Nat.trinomialTriangle_def`, `Nat.trinomialTriangle_zero`,
  `Nat.trinomialTriangle_one`, `Nat.trinomialTriangle_succ`: definition via the Laurent polynomial
  $(1 + T + T^{-1})^n$, initial rows, and the three-term trinomial triangle recurrence
  $\binom{n+1}{k}_2 = \binom{n}{k-1}_2 + \binom{n}{k}_2 + \binom{n}{k+1}_2$.
- `Nat.trinomialTriangle_neg`, `Nat.trinomialTriangle_self`, `Nat.trinomialTriangle_neg_self`,
  `Nat.trinomialTriangle_zero_right`, `Nat.trinomialTriangle_eq_zero_of_lt_neg`,
  `Nat.trinomialTriangle_eq_zero_of_gt`, `Nat.trinomialTriangle_eq_zero_of_lt_abs`,
  `Nat.trinomialTriangle_pos_of_abs_le`, `Nat.trinomialTriangle_pos_iff`,
  `Nat.trinomialTriangle_eq_zero_iff`, `Nat.sum_Icc_trinomialTriangle`: reflection symmetry
  $\binom{n}{-k}_2 = \binom{n}{k}_2$, boundary entries $\binom{n}{\pm n}_2 = 1$, bridge
  $\binom{n}{0}_2 = \mathrm{Nat.centralTrinomial}\;n$, exact support $[-n, n]$, and row-sum
  identity $\sum_{k=-n}^{n} \binom{n}{k}_2 = 3^n$.
- `Nat.coeff_one_add_T_add_T_inv_pow`, `Nat.one_add_T_add_T_inv_pow_eq_sum`,
  `Nat.trinomialTriangle_eq_coeff_polynomial_of_nonneg`,
  `Nat.trinomialTriangle_eq_coeff_polynomial`,
  `Nat.coeff_one_add_X_add_X_sq_pow_eq_trinomialTriangle`: Laurent and ordinary polynomial
  generating-function identities over arbitrary semirings.
- `Nat.mem_trinomial_pairs_iff`, `Nat.trinomialTriangle_eq_sum_trinomial`,
  `Nat.trinomialTriangle_eq_sum_multinomial`, `Nat.trinomialTriangle_eq_sum_Icc_multinomial`,
  `Nat.trinomialTriangle_small_values`: Pascal-pyramid multinomial decompositions and concrete
  small-row evaluations.

## References

* Sima Mehri, *The Hockey Stick Theorems in Pascal and Trinomial Triangles*, arXiv:1404.5106
  (2014) (source licensed under CC BY 4.0).
-/

public section

open Finset LaurentPolynomial

namespace Nat

/-! ### Definition and fundamental recurrence -/

/-- Andrews's trinomial triangle coefficient $\binom{n}{k}_2$, defined as the coefficient of
$T^k$ in $(1 + T + T^{-1})^n$ over `ℕ` (equivalently, $[X^{n+k}](1 + X + X^2)^n$ for
$-n \le k \le n$ and $0$ outside $[-n, n]$). -/
noncomputable def trinomialTriangle (n : ℕ) (k : ℤ) : ℕ :=
  ((1 + LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℕ) ^ n).coeff k

/-- Definitional unfolding of `Nat.trinomialTriangle`. -/
theorem trinomialTriangle_def (n : ℕ) (k : ℤ) :
    trinomialTriangle n k =
      ((1 + LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℕ) ^ n).coeff k :=
  by rfl

private lemma laurent_coeff_mul_T {R : Type*} [Semiring R] (f : LaurentPolynomial R) (m k : ℤ) :
    (f * LaurentPolynomial.T m).coeff k = f.coeff (k - m) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp [add_mul, hp, hq]
  | C_mul_T j a =>
    rw [LaurentPolynomial.mul_T_assoc, ← LaurentPolynomial.single_eq_C_mul_T,
      ← LaurentPolynomial.single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : k = j + m
    · simp [h]
    · have h' : k - m ≠ j := by omega
      simp [h, h']

private lemma laurent_coeff_mul_trinomial_step {R : Type*} [Semiring R]
    (f : LaurentPolynomial R) (k : ℤ) :
    (f * (1 + LaurentPolynomial.T 1 + LaurentPolynomial.T (-1))).coeff k =
      f.coeff (k - 1) + f.coeff k + f.coeff (k + 1) := by
  have h : f * (1 + LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) =
      f + f * LaurentPolynomial.T 1 + f * LaurentPolynomial.T (-1) := by
    simp only [mul_add, mul_one]
  rw [h, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, add_apply,
    add_apply, laurent_coeff_mul_T, laurent_coeff_mul_T, sub_neg_eq_add,
    add_comm (f.coeff k)]

/-- Row `0` of the trinomial triangle consists of a single `1` at column `0`. -/
@[simp, grind =]
theorem trinomialTriangle_zero (k : ℤ) :
    trinomialTriangle 0 k = if k = 0 then 1 else 0 := by
  rw [trinomialTriangle_def, pow_zero, ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]

/-- Row `1` of the trinomial triangle consists of three `1`s at columns `-1, 0, 1`. -/
theorem trinomialTriangle_one (k : ℤ) :
    trinomialTriangle 1 k = if k = -1 ∨ k = 0 ∨ k = 1 then 1 else 0 := by
  rw [trinomialTriangle_def, pow_one, ← LaurentPolynomial.T_zero]
  simp only [AddMonoidAlgebra.coeff_add, add_apply, LaurentPolynomial.T_apply]
  by_cases h1 : k = -1
  · subst h1; decide
  · by_cases h0 : k = 0
    · subst h0; decide
    · by_cases hp : k = 1
      · subst hp; decide
      · simp [h1, h0, hp]

/-- The three-term trinomial triangle recurrence: each entry is the sum of the three entries
above it at columns `k - 1`, `k`, and `k + 1`. -/
theorem trinomialTriangle_succ (n : ℕ) (k : ℤ) :
    trinomialTriangle (n + 1) k =
      trinomialTriangle n (k - 1) + trinomialTriangle n k + trinomialTriangle n (k + 1) := by
  rw [trinomialTriangle_def, pow_succ, laurent_coeff_mul_trinomial_step,
    trinomialTriangle_def, trinomialTriangle_def, trinomialTriangle_def]

/-! ### Support, symmetry, boundary entries, and row sums -/

/-- Entries strictly to the left of `-n` in row `n` vanish. -/
theorem trinomialTriangle_eq_zero_of_lt_neg {n : ℕ} {k : ℤ} (hk : k < -(n : ℤ)) :
    trinomialTriangle n k = 0 := by
  induction n generalizing k with
  | zero =>
    rw [trinomialTriangle_zero]
    have hne : k ≠ 0 := by omega
    simp [hne]
  | succ n ih =>
    rw [trinomialTriangle_succ, ih (by omega), ih (by omega), ih (by omega)]

/-- Entries strictly to the right of `n` in row `n` vanish. -/
theorem trinomialTriangle_eq_zero_of_gt {n : ℕ} {k : ℤ} (hk : (n : ℤ) < k) :
    trinomialTriangle n k = 0 := by
  induction n generalizing k with
  | zero =>
    rw [trinomialTriangle_zero]
    have hne : k ≠ 0 := by omega
    simp [hne]
  | succ n ih =>
    rw [trinomialTriangle_succ, ih (by omega), ih (by omega), ih (by omega)]

/-- Entries outside `[-n, n]` vanish. -/
theorem trinomialTriangle_eq_zero_of_lt_abs {n : ℕ} {k : ℤ} (hk : (n : ℤ) < |k|) :
    trinomialTriangle n k = 0 := by
  rcases lt_abs.mp hk with hgt | hlt
  · exact trinomialTriangle_eq_zero_of_gt hgt
  · exact trinomialTriangle_eq_zero_of_lt_neg (by omega)

/-- Reflection symmetry $\binom{n}{-k}_2 = \binom{n}{k}_2$ of the trinomial triangle. -/
@[simp]
theorem trinomialTriangle_neg (n : ℕ) (k : ℤ) :
    trinomialTriangle n (-k) = trinomialTriangle n k := by
  induction n generalizing k with
  | zero =>
    simp [trinomialTriangle_zero]
  | succ n ih =>
    rw [trinomialTriangle_succ, trinomialTriangle_succ]
    have h1 : -k - 1 = -(k + 1) := by omega
    have h2 : -k + 1 = -(k - 1) := by omega
    rw [h1, h2, ih (k + 1), ih k, ih (k - 1)]
    omega

/-- The right-edge entry $\binom{n}{n}_2$ equals `1` for every `n : ℕ`. -/
@[simp, grind =]
theorem trinomialTriangle_self (n : ℕ) : trinomialTriangle n n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [trinomialTriangle_succ]
    have h0 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
    have h1 : trinomialTriangle n (n + 1 : ℕ) = 0 :=
      trinomialTriangle_eq_zero_of_gt (by omega)
    have h2 : trinomialTriangle n (((n + 1 : ℕ) : ℤ) + 1) = 0 :=
      trinomialTriangle_eq_zero_of_gt (by omega)
    rw [h0, ih, h1, h2]

/-- The left-edge entry $\binom{n}{-n}_2$ equals `1` for every `n : ℕ`. -/
theorem trinomialTriangle_neg_self (n : ℕ) : trinomialTriangle n (-(n : ℤ)) = 1 := by
  rw [trinomialTriangle_neg, trinomialTriangle_self]

/-- Every entry in row `n` with `|k| ≤ n` is strictly positive. -/
theorem trinomialTriangle_pos_of_abs_le {n : ℕ} {k : ℤ} (hk : |k| ≤ (n : ℤ)) :
    0 < trinomialTriangle n k := by
  induction n generalizing k with
  | zero =>
    have hbounds := abs_le.mp hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp
  | succ n ih =>
    have hbounds := abs_le.mp hk
    rw [trinomialTriangle_succ]
    by_cases hle : -(n : ℤ) ≤ k ∧ k ≤ (n : ℤ)
    · have := ih (abs_le.mpr hle)
      omega
    · by_cases hpos : k = ((n + 1 : ℕ) : ℤ)
      · have h1 : |k - 1| ≤ (n : ℤ) := abs_le.mpr (by omega)
        have := ih h1
        omega
      · have h1 : |k + 1| ≤ (n : ℤ) := abs_le.mpr (by omega)
        have := ih h1
        omega

/-- A trinomial triangle entry is strictly positive if and only if `|k| ≤ n`. -/
theorem trinomialTriangle_pos_iff {n : ℕ} {k : ℤ} :
    0 < trinomialTriangle n k ↔ |k| ≤ (n : ℤ) :=
  ⟨fun hpos ↦ not_lt.mp fun hlt ↦ hpos.ne' (trinomialTriangle_eq_zero_of_lt_abs hlt),
    trinomialTriangle_pos_of_abs_le⟩

/-- A trinomial triangle entry vanishes if and only if `n < |k|`. -/
theorem trinomialTriangle_eq_zero_iff {n : ℕ} {k : ℤ} :
    trinomialTriangle n k = 0 ↔ (n : ℤ) < |k| :=
  ⟨fun h0 ↦ lt_of_not_ge fun hle ↦ (trinomialTriangle_pos_of_abs_le hle).ne' h0,
    trinomialTriangle_eq_zero_of_lt_abs⟩

/-- The sum of the entries in row `n` of the trinomial triangle equals `3 ^ n`. -/
theorem sum_Icc_trinomialTriangle (n : ℕ) :
    ∑ k ∈ Finset.Icc (-(n : ℤ)) n, trinomialTriangle n k = 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit :
        ∑ k ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ), trinomialTriangle (n + 1) k =
          (∑ k ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ), trinomialTriangle n (k - 1)) +
          (∑ k ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ), trinomialTriangle n k) +
          (∑ k ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ), trinomialTriangle n (k + 1)) := by
      simp_rw [trinomialTriangle_succ, Finset.sum_add_distrib]
    have hmid :
        ∑ k ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ), trinomialTriangle n k =
          ∑ k ∈ Finset.Icc (-(n : ℤ)) n, trinomialTriangle n k := by
      symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) ?_
      intro k hk hnot
      rw [Finset.mem_Icc] at hk hnot
      exact trinomialTriangle_eq_zero_of_lt_abs (lt_abs.mpr (by omega))
    have hleft :
        ∑ k ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ), trinomialTriangle n (k - 1) =
          ∑ k ∈ Finset.Icc (-(n : ℤ)) n, trinomialTriangle n k := by
      have hsub :
          ∑ k ∈ Finset.Icc (-(n : ℤ) + 1) ((n : ℤ) + 1), trinomialTriangle n (k - 1) =
            ∑ k ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ), trinomialTriangle n (k - 1) := by
        refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) ?_
        intro k hk hnot
        rw [Finset.mem_Icc] at hk hnot
        exact trinomialTriangle_eq_zero_of_lt_neg (by omega)
      rw [← hsub]
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk ⊢
        omega
      · intro a _ b _ hab
        omega
      · intro b hb
        refine ⟨b + 1, ?_, by omega⟩
        rw [Finset.mem_Icc] at hb ⊢
        omega
      · intro k _
        rfl
    have hright :
        ∑ k ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ), trinomialTriangle n (k + 1) =
          ∑ k ∈ Finset.Icc (-(n : ℤ)) n, trinomialTriangle n k := by
      have hsub :
          ∑ k ∈ Finset.Icc (-((n : ℤ) + 1)) ((n : ℤ) - 1), trinomialTriangle n (k + 1) =
            ∑ k ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ), trinomialTriangle n (k + 1) := by
        refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) ?_
        intro k hk hnot
        rw [Finset.mem_Icc] at hk hnot
        exact trinomialTriangle_eq_zero_of_gt (by omega)
      rw [← hsub]
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk ⊢
        omega
      · intro a _ b _ hab
        omega
      · intro b hb
        refine ⟨b - 1, ?_, by omega⟩
        rw [Finset.mem_Icc] at hb ⊢
        omega
      · intro k _
        rfl
    rw [hsplit, hleft, hmid, hright, ih, pow_succ]
    ring

/-! ### Laurent and ordinary polynomial generating functions -/

/-- Over any semiring `R`, the coefficient of $T^k$ in $(1 + T + T^{-1})^n$ is the cast of
`Nat.trinomialTriangle n k`. -/
theorem coeff_one_add_T_add_T_inv_pow {R : Type*} [Semiring R] (n : ℕ) (k : ℤ) :
    ((1 + LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial R) ^ n).coeff k =
      (trinomialTriangle n k : R) := by
  induction n generalizing k with
  | zero =>
    rw [pow_zero, ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply, trinomialTriangle_zero]
    by_cases hk : k = 0 <;> simp [hk]
  | succ n ih =>
    rw [pow_succ, laurent_coeff_mul_trinomial_step, ih, ih, ih, trinomialTriangle_succ]
    push_cast
    rfl

/-- Laurent polynomial generating function for the trinomial triangle:
$(1 + T + T^{-1})^n = \sum_{k=-n}^{n} \binom{n}{k}_2 T^k$ over any semiring `R`. -/
theorem one_add_T_add_T_inv_pow_eq_sum {R : Type*} [Semiring R] (n : ℕ) :
    (1 + LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial R) ^ n =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        LaurentPolynomial.C (trinomialTriangle n k : R) * LaurentPolynomial.T k := by
  ext m
  rw [coeff_one_add_T_add_T_inv_pow]
  simp_rw [← LaurentPolynomial.single_eq_C_mul_T]
  rw [AddMonoidAlgebra.coeff_sum, sum_apply]
  simp_rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hm : m ∈ Finset.Icc (-(n : ℤ)) n
  · rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm
      simp [hkm.symm]
    · intro hnot
      exact absurd hm hnot
  · rw [Finset.sum_eq_zero]
    · rw [Finset.mem_Icc] at hm
      rw [trinomialTriangle_eq_zero_of_lt_abs (lt_abs.mpr (by omega)), Nat.cast_zero]
    · intro k hk
      have hkm : k ≠ m := fun h ↦ hm (h ▸ hk)
      simp [hkm.symm]

private lemma toLaurent_one_add_X_add_X_sq {R : Type*} [Semiring R] :
    Polynomial.toLaurent (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial R) =
      (1 + LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) * LaurentPolynomial.T 1 := by
  simp only [map_add, map_one, Polynomial.toLaurent_X, Polynomial.toLaurent_X_pow, add_mul,
    one_mul, ← LaurentPolynomial.T_add, Nat.cast_ofNat]
  have h1 : (1 : ℤ) + 1 = 2 := rfl
  have h2 : (-1 : ℤ) + 1 = 0 := rfl
  rw [h1, h2, LaurentPolynomial.T_zero]
  ac_rfl

private lemma toLaurent_one_add_X_add_X_sq_pow {R : Type*} [Semiring R] (n : ℕ) :
    Polynomial.toLaurent ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial R) ^ n) =
      (1 + LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ n * LaurentPolynomial.T n := by
  rw [map_pow, toLaurent_one_add_X_add_X_sq]
  have hcomm : Commute (1 + LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial R)
      (LaurentPolynomial.T 1) := (LaurentPolynomial.commute_T 1 _).symm
  rw [hcomm.mul_pow, LaurentPolynomial.T_pow, mul_one]

/-- Over any semiring `R`, the coefficient of $X^m$ in $(1 + X + X^2)^n$ equals the cast of
`Nat.trinomialTriangle n (m - n)`. -/
theorem coeff_one_add_X_add_X_sq_pow_eq_trinomialTriangle {R : Type*} [Semiring R] (n m : ℕ) :
    ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial R) ^ n).coeff m =
      (trinomialTriangle n ((m : ℤ) - n) : R) := by
  have hcoeff :
      (Polynomial.toLaurent ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial R) ^ n)).coeff
        (m : ℤ) =
        ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial R) ^ n).coeff m := by
    rw [LaurentPolynomial.coeff_toLaurent]
    exact Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _)
      (Set.injOn_of_injective Nat.castEmbedding.injective) (Set.mem_univ m)
  rw [← hcoeff, toLaurent_one_add_X_add_X_sq_pow, laurent_coeff_mul_T,
    coeff_one_add_T_add_T_inv_pow]

/-- For `0 ≤ n + k`, `Nat.trinomialTriangle n k` equals the coefficient of $X^{n+k}$ in
$(1 + X + X^2)^n$. -/
theorem trinomialTriangle_eq_coeff_polynomial_of_nonneg {n : ℕ} {k : ℤ} (hk : 0 ≤ (n : ℤ) + k) :
    trinomialTriangle n k =
      ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n).coeff ((n : ℤ) + k).toNat := by
  rw [coeff_one_add_X_add_X_sq_pow_eq_trinomialTriangle]
  have hidx : ((((n : ℤ) + k).toNat : ℕ) : ℤ) - n = k := by omega
  rw [hidx, Nat.cast_id]

/-- Characterization of `Nat.trinomialTriangle n k` via the ordinary polynomial
$(1 + X + X^2)^n$ for all `k : ℤ`. -/
theorem trinomialTriangle_eq_coeff_polynomial (n : ℕ) (k : ℤ) :
    trinomialTriangle n k =
      if 0 ≤ (n : ℤ) + k then
        ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n).coeff ((n : ℤ) + k).toNat
      else 0 := by
  split_ifs with hk
  · exact trinomialTriangle_eq_coeff_polynomial_of_nonneg hk
  · exact trinomialTriangle_eq_zero_of_lt_neg (by omega)

/-- The central column `k = 0` of the trinomial triangle coincides with `Nat.centralTrinomial`. -/
@[simp, grind =]
theorem trinomialTriangle_zero_right (n : ℕ) :
    trinomialTriangle n 0 = centralTrinomial n := by
  rw [trinomialTriangle_eq_coeff_polynomial_of_nonneg (by omega), centralTrinomial_def]
  simp

/-! ### Multinomial and Pascal-pyramid decomposition -/

/-- Every nonnegative integer pair `(r, s)` satisfying `2 * r + s = n + m` and `m ≤ r` lies
inside `Finset.range (n + 1) ×ˢ Finset.range (n + 1)`. -/
theorem mem_trinomial_pairs_iff (n m : ℕ) (p : ℕ × ℕ) :
    p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
        (fun q ↦ 2 * q.1 + q.2 = n + m ∧ m ≤ q.1) ↔
      2 * p.1 + p.2 = n + m ∧ m ≤ p.1 := by
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h ↦ h.2
  · rintro ⟨h1, h2⟩
    refine ⟨⟨?_, ?_⟩, h1, h2⟩ <;> omega

/-- Expansion of `Nat.trinomialTriangle n m` (for `m : ℕ`) as a sum of three-part trinomial
coefficients `PaperLib.Nat.trinomial n r s` over nonnegative integer pairs `(r, s)` with
`2 * r + s = n + m` and `m ≤ r`. -/
theorem trinomialTriangle_eq_sum_trinomial (n m : ℕ) :
    trinomialTriangle n m =
      ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
          (fun p ↦ 2 * p.1 + p.2 = n + m ∧ m ≤ p.1),
        PaperLib.Nat.trinomial n p.1 p.2 := by
  have hgen :
      (1 + LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℕ) ^ n =
        ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1 - r),
          LaurentPolynomial.C (PaperLib.Nat.trinomial n r s) *
            LaurentPolynomial.T ((r : ℤ) - ((n - r - s : ℕ) : ℤ)) := by
    have hreord :
        (1 + LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℕ) =
          LaurentPolynomial.T 1 + 1 + LaurentPolynomial.T (-1) := by ac_rfl
    rw [hreord, PaperLib.add_add_pow_eq_sum_trinomial]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [one_pow, mul_one, LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, mul_one,
      mul_neg_one, LaurentPolynomial.mul_T_assoc, ← sub_eq_add_neg]
    have hcast : (PaperLib.Nat.trinomial n r s : LaurentPolynomial ℕ) =
        LaurentPolynomial.C (PaperLib.Nat.trinomial n r s) := by
      simp
    rw [hcast]
  rw [trinomialTriangle_def, hgen]
  simp_rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_sum,
    sum_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hinner :
      ∀ r ∈ Finset.range (n + 1),
        (∑ s ∈ Finset.range (n + 1 - r),
          if (m : ℤ) = (r : ℤ) - ((n - r - s : ℕ) : ℤ) then
            PaperLib.Nat.trinomial n r s
          else 0) =
        ∑ s ∈ Finset.range (n + 1),
          if 2 * r + s = n + m ∧ m ≤ r then PaperLib.Nat.trinomial n r s else 0 := by
    intro r hr
    rw [Finset.mem_range] at hr
    have hsub :
        (∑ s ∈ Finset.range (n + 1 - r),
          if (m : ℤ) = (r : ℤ) - ((n - r - s : ℕ) : ℤ) then
            PaperLib.Nat.trinomial n r s
          else 0) =
        ∑ s ∈ Finset.range (n + 1 - r),
          if 2 * r + s = n + m ∧ m ≤ r then PaperLib.Nat.trinomial n r s else 0 := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_range] at hs
      have hcond : ((m : ℤ) = (r : ℤ) - ((n - r - s : ℕ) : ℤ)) ↔
          (2 * r + s = n + m ∧ m ≤ r) := by
        omega
      simp [hcond]
    rw [hsub]
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro s hs hnot
    rw [Finset.mem_range] at hs hnot
    have hfalse : ¬ (2 * r + s = n + m ∧ m ≤ r) := by omega
    simp [hfalse]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_product', Finset.sum_filter]

/-- Pascal-pyramid multinomial expansion of `Nat.trinomialTriangle n m` (for `m : ℕ`):
$\binom{n}{m}_2 = \sum_{2r + s = n + m,\, m \le r} \binom{n}{r, s, r - m}$. -/
theorem trinomialTriangle_eq_sum_multinomial (n m : ℕ) :
    trinomialTriangle n m =
      ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
          (fun p ↦ 2 * p.1 + p.2 = n + m ∧ m ≤ p.1),
        multinomial Finset.univ ![p.1, p.2, p.1 - m] := by
  rw [trinomialTriangle_eq_sum_trinomial]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [mem_trinomial_pairs_iff] at hp
  have hle : p.1 + p.2 ≤ n := by omega
  have hsub : n - p.1 - p.2 = p.1 - m := by omega
  rw [PaperLib.Nat.trinomial_eq_multinomial hle, hsub]

/-- Single-index multinomial expansion of `Nat.trinomialTriangle n m` over
$r \in [m, \lfloor (n + m) / 2 \rfloor]$. -/
theorem trinomialTriangle_eq_sum_Icc_multinomial (n m : ℕ) :
    trinomialTriangle n m =
      ∑ r ∈ Finset.Icc m ((n + m) / 2),
        multinomial Finset.univ ![r, n + m - 2 * r, r - m] := by
  rw [trinomialTriangle_eq_sum_multinomial]
  symm
  refine Finset.sum_bij (fun r _ ↦ (r, n + m - 2 * r)) ?_ ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_Icc] at hr
    rw [mem_trinomial_pairs_iff]
    omega
  · intro a _ b _ hab
    exact congrArg Prod.fst hab
  · intro p hp
    rw [mem_trinomial_pairs_iff] at hp
    refine ⟨p.1, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      omega
    · ext
      · rfl
      · dsimp; omega
  · intro r _
    rfl

/-! ### Concrete small-row evaluations -/

/-- Concrete evaluations of entries in rows `0` through `6` of the trinomial triangle. -/
theorem trinomialTriangle_small_values :
    trinomialTriangle 0 0 = 1 ∧
    trinomialTriangle 1 1 = 1 ∧
    trinomialTriangle 2 1 = 2 ∧
    trinomialTriangle 3 1 = 6 ∧
    trinomialTriangle 4 1 = 16 ∧
    trinomialTriangle 5 1 = 45 ∧
    trinomialTriangle 6 2 = 90 ∧
    trinomialTriangle 6 4 = 21 ∧
    trinomialTriangle 6 6 = 1 := by
  have h20 : trinomialTriangle 2 0 = 3 := by simp
  have h21 : trinomialTriangle 2 1 = 2 := by
    rw [trinomialTriangle_succ, trinomialTriangle_one, trinomialTriangle_one,
      trinomialTriangle_one]; decide
  have h22 : trinomialTriangle 2 2 = 1 := trinomialTriangle_self 2
  have h30 : trinomialTriangle 3 0 = 7 := by simp
  have h31 : trinomialTriangle 3 1 = 6 := by
    rw [trinomialTriangle_succ]; norm_num [h20, h21, h22]
  have h32 : trinomialTriangle 3 2 = 3 := by
    rw [trinomialTriangle_succ]
    have h23 : trinomialTriangle 2 3 = 0 := trinomialTriangle_eq_zero_of_gt (by omega)
    norm_num [h21, h22, h23]
  have h33 : trinomialTriangle 3 3 = 1 := trinomialTriangle_self 3
  have h40 : trinomialTriangle 4 0 = 19 := by simp
  have h41 : trinomialTriangle 4 1 = 16 := by
    rw [trinomialTriangle_succ]; norm_num [h30, h31, h32]
  have h42 : trinomialTriangle 4 2 = 10 := by
    rw [trinomialTriangle_succ]; norm_num [h31, h32, h33]
  have h43 : trinomialTriangle 4 3 = 4 := by
    rw [trinomialTriangle_succ]
    have h34 : trinomialTriangle 3 4 = 0 := trinomialTriangle_eq_zero_of_gt (by omega)
    norm_num [h32, h33, h34]
  have h44 : trinomialTriangle 4 4 = 1 := trinomialTriangle_self 4
  have h51 : trinomialTriangle 5 1 = 45 := by
    rw [trinomialTriangle_succ]; norm_num [h40, h41, h42]
  have h52 : trinomialTriangle 5 2 = 30 := by
    rw [trinomialTriangle_succ]; norm_num [h41, h42, h43]
  have h53 : trinomialTriangle 5 3 = 15 := by
    rw [trinomialTriangle_succ]; norm_num [h42, h43, h44]
  have h54 : trinomialTriangle 5 4 = 5 := by
    rw [trinomialTriangle_succ]
    have h45 : trinomialTriangle 4 5 = 0 := trinomialTriangle_eq_zero_of_gt (by omega)
    norm_num [h43, h44, h45]
  have h55 : trinomialTriangle 5 5 = 1 := trinomialTriangle_self 5
  have h62 : trinomialTriangle 6 2 = 90 := by
    rw [trinomialTriangle_succ]; norm_num [h51, h52, h53]
  have h64 : trinomialTriangle 6 4 = 21 := by
    rw [trinomialTriangle_succ]; norm_num [h53, h54, h55]
  exact ⟨by simp, trinomialTriangle_self 1, h21, h31, h41, h51, h62, h64, trinomialTriangle_self 6⟩

end Nat

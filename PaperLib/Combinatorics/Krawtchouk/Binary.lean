module

public import PaperLib.Combinatorics.Krawtchouk.Orthogonality

/-!
# Binary Krawtchouk Identities, Inequalities, and Row Independence

Specialization of Krawtchouk theory to binary coding theory (`q = 2`), unifying
`TauCeti.krawtchouk 2 n j i` with `Krawtchouk.coeff (1 : R) 1 1 j i n` and deriving the core
binary identities, inequalities, and nonsingularity results:

1. **Boundary evaluations, reciprocity, and symmetry**: `K_0(i; n) = 1`,
   `K_j(0; n) = \binom{n}{j}`, `K_1(i; n) = n - 2i`,
   `n K_j(1; n) = \binom{n}{j} (n - 2j)`, `K_n(i; n) = (-1)^i`,
   `K_j(n - i; n) = (-1)^j K_j(i; n)`, `K_{n - j}(i; n) = (-1)^i K_j(i; n)`, and MacWilliams
   reciprocity `\binom{n}{i} K_j(i; n) = \binom{n}{j} K_i(j; n)`.
2. **Orthogonality, matrix involution, and column sums**: integer orthogonality
   `\sum_i \binom{n}{i} K_j(i) K_k(i) = 2^n \binom{n}{j} \delta_{jk}`, matrix involution
   `K^2 = 2^n I_{n+1}` over arbitrary commutative rings, zero column sums
   `\sum_j K_j(i) = 0` (`1 ≤ i ≤ n`), and weighted column sums `\sum_j j K_j(i) = 0` (`2 ≤ i ≤ n`).
3. **Recurrences and parity-extension identity**: three-term recurrence, Pascal block-length
   recurrence, doubling identity `2 K_j(i; n) = K_j(i; n + 1) + K_j(i + 1; n + 1)`, and the
   extension identity `K_j(2 \lceil i / 2 \rceil; n + 1) = K_j(i; n) + K_{n + 1 - j}(i; n)`.
4. **Dumer–Kapralova interior maximum bound**: for `2j ≠ n` and `1 ≤ i ≤ n - 1`,
   `|K_j(i; n)| ≤ |K_j(1; n)|`.
5. **Submatrix row and column linear independence**: nonsingularity and linear independence of the
   full binary Krawtchouk matrix, the `d = 1` deleted submatrix `(K_j(i))_{1 ≤ i, j ≤ n}`, and
   the `d = 2` deleted submatrix `(K_j(i))_{1 ≤ j ≤ n - 1, 2 ≤ i ≤ n}`.

## Main declarations

- `Krawtchouk.coeff_two_half_eq_tauCeti_two`, `Krawtchouk.tauCeti_two_zero`,
  `Krawtchouk.tauCeti_two_eval_zero`, `Krawtchouk.tauCeti_two_one`,
  `Krawtchouk.tauCeti_two_eval_one`, `Krawtchouk.tauCeti_two_eval_one_div`,
  `Krawtchouk.tauCeti_two_self_top`, `Krawtchouk.tauCeti_two_eval_self`,
  `Krawtchouk.tauCeti_two_reciprocity`, `Krawtchouk.tauCeti_two_sub_right`,
  `Krawtchouk.tauCeti_two_sub_left`, `Krawtchouk.tauCeti_two_pred_left`,
  `Krawtchouk.tauCeti_two_gt`.
- `Krawtchouk.tauCeti_two_orthogonality`, `Krawtchouk.tauCeti_two_orthogonality_fin`,
  `Krawtchouk.matrix_one_one_one_sq`, `Krawtchouk.sum_tauCeti_two_mul_tauCeti_two`,
  `Krawtchouk.sum_tauCeti_two_col`, `Krawtchouk.sum_mul_tauCeti_two_col`.
- `Krawtchouk.tauCeti_two_three_term`, `Krawtchouk.tauCeti_two_succ_n`,
  `Krawtchouk.tauCeti_two_pred_n`, `Krawtchouk.two_mul_tauCeti_two_eq_add`,
  `Krawtchouk.tauCeti_two_extension`.
- `Krawtchouk.abs_mul_tauCeti_two_le`, `Krawtchouk.abs_tauCeti_two_le_abs_eval_one`,
  `Krawtchouk.tauCeti_two_ge_eval_one_of_two_mul_gt`.
- `Krawtchouk.eq_zero_of_sum_tauCeti_two_eq_zero`,
  `Krawtchouk.eq_zero_of_sum_tauCeti_two_dropZero_eq_zero`,
  `Krawtchouk.eq_zero_of_sum_tauCeti_two_arg_dropZero_eq_zero`,
  `Krawtchouk.eq_zero_of_sum_tauCeti_two_dropZeroOne_eq_zero`,
  `Krawtchouk.eq_zero_of_sum_tauCeti_two_arg_dropZeroOne_eq_zero`,
  `Krawtchouk.linearIndependent_tauCeti_two_dropZero`,
  `Krawtchouk.linearIndependent_tauCeti_two_dropZeroOne`.

## References

* Rupert Li, *Unique Optima of the Delsarte Linear Program*, arXiv:2204.06090 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Krawtchouk

open Finset Nat Polynomial
open scoped Matrix

/-! ### Probabilistic Bridge, Boundary Values, Reciprocity, and Symmetry -/

section BasicBinary

private lemma coeff_one_one_one_int (n j N : ℕ) :
    coeff (1 : ℤ) 1 1 n j N = TauCeti.krawtchouk 2 N n j := by
  simpa using coeff_one_one_one_eq_tauCeti_two (R := ℤ) n j N

/-- Vanishing above ambient length: for `i ≤ n < j`, `K_j(i; n) = 0`. -/
theorem tauCeti_two_gt {n j i : ℕ} (hi : i ≤ n) (hj : n < j) :
    TauCeti.krawtchouk 2 n j i = 0 :=
  TauCeti.krawtchouk_eq_zero_of_lt 2 n j i hi hj

private lemma intCast_eq_C (z : ℤ) : (z : Polynomial ℤ) = C z :=
  (eq_intCast (C : ℤ →+* Polynomial ℤ) z).symm

private lemma coeff_krawtchouk_generating_two {n i : ℕ} (hi : i ≤ n) (k : ℕ) :
    (((1 + (X : Polynomial ℤ)) ^ (n - i) * (1 - X) ^ i).coeff k) =
      TauCeti.krawtchouk 2 n k i := by
  have hg := genFun_eq_sum (1 : Polynomial ℤ) 1 1 X hi
  simp only [genFun_def, one_mul] at hg
  rw [hg, Polynomial.finsetSum_coeff]
  have hterm (m : ℕ) :
      ((X : Polynomial ℤ) ^ m * coeff (1 : Polynomial ℤ) 1 1 m i n).coeff k =
        if m = k then TauCeti.krawtchouk 2 n k i else 0 := by
    rw [coeff_one_one_one_eq_tauCeti_two, intCast_eq_C, mul_comm, Polynomial.coeff_C_mul_X_pow]
    by_cases hmk : m = k
    · subst hmk; simp
    · simp [hmk, Ne.symm hmk]
  simp_rw [hterm]
  by_cases hk : k ≤ n
  · simp [Nat.lt_succ_of_le hk]
  · have hlt : n < k := by omega
    rw [Finset.sum_eq_zero, tauCeti_two_gt hi hlt]
    intro m hm
    have := Finset.mem_range.mp hm
    simp [show m ≠ k by omega]

/-- Over any field with `2 ≠ 0`, the probabilistic parameters `(λ, p, q) = (2, 1/2, 1/2)`
reproduce the binary coding-theoretic Krawtchouk value `TauCeti.krawtchouk 2 N n j`. -/
theorem coeff_two_half_eq_tauCeti_two {K : Type*} [Field K] [NeZero (2 : K)] (n j N : ℕ) :
    coeff (2 : K) (1 / 2) (1 / 2) n j N = (TauCeti.krawtchouk 2 N n j : K) := by
  rw [← coeff_one_one_one_eq_tauCeti_two, coeff_def, coeff_def, one_pow, one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have hpow : (2 : K) ^ n * ((1 / 2 : K) ^ i * (1 / 2 : K) ^ (n - i)) = 1 := by
    rw [one_div, inv_pow, inv_pow, ← mul_inv, ← pow_add, Nat.add_sub_cancel' hin]
    exact mul_inv_cancel₀ (pow_ne_zero n h2)
  calc
    (2 : K) ^ n * (((N - j).choose (n - i) : K) * (j.choose i : K) * (-1 : K) ^ i *
        (1 / 2 : K) ^ i * (1 / 2 : K) ^ (n - i))
      = ((N - j).choose (n - i) : K) * (j.choose i : K) * (-1 : K) ^ i *
          ((2 : K) ^ n * ((1 / 2 : K) ^ i * (1 / 2 : K) ^ (n - i))) := by ring
    _ = ((N - j).choose (n - i) : K) * (j.choose i : K) * (-1 : K) ^ i * 1 ^ i * 1 ^ (n - i) := by
          rw [hpow, one_pow, one_pow, mul_one, mul_one]

/-- Degree-zero binary Krawtchouk evaluation: `K_0(i; n) = 1`. -/
theorem tauCeti_two_zero (n i : ℕ) : TauCeti.krawtchouk 2 n 0 i = 1 :=
  TauCeti.krawtchouk_zero 2 n i

/-- Evaluation at weight `0`: `K_j(0; n) = \binom{n}{j}`. -/
@[simp]
theorem tauCeti_two_eval_zero (n j : ℕ) : TauCeti.krawtchouk 2 n j 0 = (n.choose j : ℤ) := by
  rw [← coeff_one_one_one_int, coeff_def]
  simp only [Nat.sub_zero, one_pow, one_mul, mul_one]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro a _ ha
    simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero ha)]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos j)) h0

/-- Degree-one binary Krawtchouk evaluation: for `i ≤ n`, `K_1(i; n) = n - 2 i`. -/
theorem tauCeti_two_one {n i : ℕ} (hi : i ≤ n) :
    TauCeti.krawtchouk 2 n 1 i = (n : ℤ) - 2 * (i : ℤ) := by
  rw [← coeff_one_one_one_int, coeff_one (1 : ℤ) 1 1 hi]
  ring

private lemma choose_mul_choose_choose_eq (n x y a : ℕ) (hx : a ≤ x) (hy : a ≤ y)
    (_hnx : x ≤ n) (_hny : y ≤ n) :
    n.choose y * y.choose a * (n - y).choose (x - a) =
      n.choose x * x.choose a * (n - x).choose (y - a) := by
  by_cases hsum : x + y ≤ n + a
  · have h1 : n.choose y * y.choose a = n.choose a * (n - a).choose (y - a) :=
      Nat.choose_mul hy
    have h2 : (n - a).choose ((y - a) + (x - a)) * ((y - a) + (x - a)).choose (y - a) =
        (n - a).choose (y - a) * (n - y).choose (x - a) := by
      have h := @Nat.choose_mul (n - a) ((y - a) + (x - a)) (y - a)
        (Nat.le_add_right (y - a) (x - a))
      have hsub1 : (n - a) - (y - a) = n - y := by omega
      have hsub2 : (y - a) + (x - a) - (y - a) = x - a := by omega
      rwa [hsub1, hsub2] at h
    have h1' : n.choose x * x.choose a = n.choose a * (n - a).choose (x - a) :=
      Nat.choose_mul hx
    have h2' : (n - a).choose ((y - a) + (x - a)) * ((y - a) + (x - a)).choose (x - a) =
        (n - a).choose (x - a) * (n - x).choose (y - a) := by
      have h := @Nat.choose_mul (n - a) ((y - a) + (x - a)) (x - a)
        (Nat.le_add_left (x - a) (y - a))
      have hsub1 : (n - a) - (x - a) = n - x := by omega
      have hsub2 : (y - a) + (x - a) - (x - a) = y - a := by omega
      rwa [hsub1, hsub2] at h
    have hsym : ((y - a) + (x - a)).choose (y - a) = ((y - a) + (x - a)).choose (x - a) := by
      have h := Nat.choose_symm (Nat.le_add_left (x - a) (y - a))
      rw [Nat.add_sub_cancel_right] at h
      exact h
    calc
      n.choose y * y.choose a * (n - y).choose (x - a)
        = n.choose a * ((n - a).choose (y - a) * (n - y).choose (x - a)) := by
            rw [h1, mul_assoc]
      _ = n.choose a * ((n - a).choose ((y - a) + (x - a)) *
            ((y - a) + (x - a)).choose (y - a)) := by rw [← h2]
      _ = n.choose a * ((n - a).choose ((y - a) + (x - a)) *
            ((y - a) + (x - a)).choose (x - a)) := by rw [hsym]
      _ = n.choose a * ((n - a).choose (x - a) * (n - x).choose (y - a)) := by rw [h2']
      _ = n.choose x * x.choose a * (n - x).choose (y - a) := by rw [h1', mul_assoc]
  · have hgt1 : n - y < x - a := by omega
    have hgt2 : n - x < y - a := by omega
    simp [Nat.choose_eq_zero_of_lt hgt1, Nat.choose_eq_zero_of_lt hgt2]

/-- **MacWilliams reciprocity** for binary Krawtchouk polynomials: for `j ≤ n` and `i ≤ n`,
`\binom{n}{i} K_j(i; n) = \binom{n}{j} K_i(j; n)`. -/
theorem tauCeti_two_reciprocity {n j i : ℕ} (hj : j ≤ n) (hi : i ≤ n) :
    (n.choose i : ℤ) * TauCeti.krawtchouk 2 n j i =
      (n.choose j : ℤ) * TauCeti.krawtchouk 2 n i j := by
  have htrunc (x y : ℕ) :
      (n.choose y : ℤ) * TauCeti.krawtchouk 2 n x y =
        ∑ a ∈ Finset.range (min x y + 1),
          (-1 : ℤ) ^ a * ((n.choose y * y.choose a * (n - y).choose (x - a) : ℕ) : ℤ) := by
    rw [TauCeti.krawtchouk_def, Finset.mul_sum]
    have hsub : Finset.range (min x y + 1) ⊆ Finset.range (x + 1) := by
      intro a ha
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp ha; omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      push_cast
      ring
    · intro a ha hnot
      have hya : y < a := by
        simp only [Finset.mem_range, not_lt] at ha hnot
        omega
      simp [Nat.choose_eq_zero_of_lt hya]
  rw [htrunc j i, htrunc i j, min_comm j i]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha_lt := Finset.mem_range.mp ha
  rw [choose_mul_choose_choose_eq n j i a (by omega) (by omega) hj hi]

/-- Integer form of weight-`1` binary Krawtchouk evaluation: for `j ≤ n`,
`n K_j(1; n) = \binom{n}{j} (n - 2 j)`. -/
theorem tauCeti_two_eval_one {n j : ℕ} (hj : j ≤ n) :
    (n : ℤ) * TauCeti.krawtchouk 2 n j 1 = (n.choose j : ℤ) * ((n : ℤ) - 2 * (j : ℤ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : j = 0 := Nat.le_zero.mp hj
    simp
  · calc
      (n : ℤ) * TauCeti.krawtchouk 2 n j 1
        = (n.choose 1 : ℤ) * TauCeti.krawtchouk 2 n j 1 := by simp
      _ = (n.choose j : ℤ) * TauCeti.krawtchouk 2 n 1 j := tauCeti_two_reciprocity hj hn
      _ = (n.choose j : ℤ) * ((n : ℤ) - 2 * (j : ℤ)) := by rw [tauCeti_two_one hj]

/-- Characteristic-zero field formula for weight-`1` binary Krawtchouk evaluation:
for `j ≤ n` and `n ≠ 0`, `K_j(1; n) = \binom{n}{j} (n - 2j) / n`. -/
theorem tauCeti_two_eval_one_div {K : Type*} [Field K] [CharZero K] {n j : ℕ}
    (hj : j ≤ n) (hn : n ≠ 0) :
    (TauCeti.krawtchouk 2 n j 1 : K) =
      (n.choose j : K) * ((n : K) - 2 * (j : K)) / (n : K) := by
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  refine eq_div_of_mul_eq hnK ?_
  have h := congrArg (Int.castRingHom K) (tauCeti_two_eval_one hj)
  simpa [mul_comm] using h

/-- Reflection of the weight argument: for `i ≤ n`,
`K_j(n - i; n) = (-1)^j K_j(i; n)`. -/
theorem tauCeti_two_sub_right {n j i : ℕ} (hi : i ≤ n) :
    TauCeti.krawtchouk 2 n j (n - i) = (-1 : ℤ) ^ j * TauCeti.krawtchouk 2 n j i := by
  by_cases hj : j ≤ n
  · have hL := genFun_eq_sum (1 : Polynomial ℤ) 1 1 X (Nat.sub_le n i)
    have hR := genFun_eq_sum (1 : Polynomial ℤ) 1 1 (-X) hi
    have heq : genFun (1 : Polynomial ℤ) 1 1 X (n - i) n =
        genFun (1 : Polynomial ℤ) 1 1 (-X) i n := by
      simp only [genFun_def, one_mul, Nat.sub_sub_self hi]
      rw [← sub_eq_add_neg, sub_neg_eq_add, mul_comm]
    have hpoly :
        (∑ k : Fin (n + 1), (X : Polynomial ℤ) ^ (k : ℕ) *
            C (TauCeti.krawtchouk 2 n (k : ℕ) (n - i))) =
        ∑ k : Fin (n + 1), (X : Polynomial ℤ) ^ (k : ℕ) *
            C ((-1 : ℤ) ^ (k : ℕ) * TauCeti.krawtchouk 2 n (k : ℕ) i) := by
      calc
        ∑ k : Fin (n + 1), (X : Polynomial ℤ) ^ (k : ℕ) *
            C (TauCeti.krawtchouk 2 n (k : ℕ) (n - i))
          = ∑ k ∈ Finset.range (n + 1),
              (X : Polynomial ℤ) ^ k * C (TauCeti.krawtchouk 2 n k (n - i)) :=
              Fin.sum_univ_eq_sum_range
                (fun k ↦ (X : Polynomial ℤ) ^ k * C (TauCeti.krawtchouk 2 n k (n - i))) (n + 1)
        _ = ∑ k ∈ Finset.range (n + 1),
              (X : Polynomial ℤ) ^ k * coeff (1 : Polynomial ℤ) 1 1 k (n - i) n := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [coeff_one_one_one_eq_tauCeti_two, eq_intCast]
        _ = genFun (1 : Polynomial ℤ) 1 1 X (n - i) n := hL.symm
        _ = genFun (1 : Polynomial ℤ) 1 1 (-X) i n := heq
        _ = ∑ k ∈ Finset.range (n + 1),
              (-X : Polynomial ℤ) ^ k * coeff (1 : Polynomial ℤ) 1 1 k i n := hR
        _ = ∑ k ∈ Finset.range (n + 1), (X : Polynomial ℤ) ^ k *
              C ((-1 : ℤ) ^ k * TauCeti.krawtchouk 2 n k i) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [coeff_one_one_one_eq_tauCeti_two, intCast_eq_C,
                show (-X : Polynomial ℤ) = X * (-1 : Polynomial ℤ) by ring, mul_pow,
                show (-1 : Polynomial ℤ) ^ k = C ((-1 : ℤ) ^ k) by simp]
              rw [mul_assoc, ← C_mul]
        _ = ∑ k : Fin (n + 1), (X : Polynomial ℤ) ^ (k : ℕ) *
              C ((-1 : ℤ) ^ (k : ℕ) * TauCeti.krawtchouk 2 n (k : ℕ) i) :=
              (Fin.sum_univ_eq_sum_range (fun k ↦
                (X : Polynomial ℤ) ^ k * C ((-1 : ℤ) ^ k * TauCeti.krawtchouk 2 n k i))
                (n + 1)).symm
    exact eq_of_sum_X_pow_mul_C_eq _ _ hpoly ⟨j, Nat.lt_succ_of_le hj⟩
  · have hlt : n < j := Nat.lt_of_not_ge hj
    rw [tauCeti_two_gt (Nat.sub_le n i) hlt, tauCeti_two_gt hi hlt, mul_zero]

/-- Reflection of the degree argument: for `j ≤ n` and `i ≤ n`,
`K_{n - j}(i; n) = (-1)^i K_j(i; n)`. -/
theorem tauCeti_two_sub_left {n j i : ℕ} (hj : j ≤ n) (hi : i ≤ n) :
    TauCeti.krawtchouk 2 n (n - j) i = (-1 : ℤ) ^ i * TauCeti.krawtchouk 2 n j i := by
  have hpos : (n.choose i : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.choose_pos hi).ne'
  apply mul_left_cancel₀ hpos
  calc
    (n.choose i : ℤ) * TauCeti.krawtchouk 2 n (n - j) i
      = (n.choose (n - j) : ℤ) * TauCeti.krawtchouk 2 n i (n - j) :=
          tauCeti_two_reciprocity (Nat.sub_le n j) hi
    _ = (n.choose j : ℤ) * ((-1 : ℤ) ^ i * TauCeti.krawtchouk 2 n i j) := by
          rw [Nat.choose_symm hj, tauCeti_two_sub_right hj]
    _ = (-1 : ℤ) ^ i * ((n.choose j : ℤ) * TauCeti.krawtchouk 2 n i j) := by ring
    _ = (-1 : ℤ) ^ i * ((n.choose i : ℤ) * TauCeti.krawtchouk 2 n j i) := by
          rw [tauCeti_two_reciprocity hj hi]
    _ = (n.choose i : ℤ) * ((-1 : ℤ) ^ i * TauCeti.krawtchouk 2 n j i) := by ring

/-- Top-degree evaluation: for `i ≤ n`, `K_n(i; n) = (-1)^i`. -/
theorem tauCeti_two_self_top {n i : ℕ} (hi : i ≤ n) :
    TauCeti.krawtchouk 2 n n i = (-1 : ℤ) ^ i := by
  simpa using tauCeti_two_sub_left (Nat.zero_le n) hi

/-- Full-weight evaluation: `K_j(n; n) = (-1)^j \binom{n}{j}`. -/
theorem tauCeti_two_eval_self (n j : ℕ) :
    TauCeti.krawtchouk 2 n j n = (-1 : ℤ) ^ j * (n.choose j : ℤ) := by
  simpa using tauCeti_two_sub_right (n := n) (j := j) (Nat.zero_le n)

/-- Penultimate-degree evaluation: for `1 ≤ n` and `i ≤ n`,
`K_{n - 1}(i; n) = (-1)^i (n - 2 i)`. -/
theorem tauCeti_two_pred_left {n i : ℕ} (hn : 1 ≤ n) (hi : i ≤ n) :
    TauCeti.krawtchouk 2 n (n - 1) i = (-1 : ℤ) ^ i * ((n : ℤ) - 2 * (i : ℤ)) := by
  rw [tauCeti_two_sub_left hn hi, tauCeti_two_one hi]

end BasicBinary

/-! ### Orthogonality, Matrix Involution, and Column Sums -/

section OrthogonalityAndColumns

private lemma krawtchouk_two_half_matrix_eq {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ) :
    matrix (2 : K) (1 / 2) (1 / 2) n = matrix (1 : K) 1 1 n := by
  ext j i
  rw [matrix_apply, matrix_apply, coeff_two_half_eq_tauCeti_two, coeff_one_one_one_eq_tauCeti_two]

/-- Integer orthogonality of binary Krawtchouk polynomials: for `j ≤ n` and `k ≤ n`,
`\sum_{i=0}^n \binom{n}{i} K_j(i; n) K_k(i; n) = 2^n \binom{n}{j} \delta_{jk}`. -/
theorem tauCeti_two_orthogonality {n j k : ℕ} (hj : j ≤ n) (hk : k ≤ n) :
    (∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℤ) * TauCeti.krawtchouk 2 n j i * TauCeti.krawtchouk 2 n k i) =
      if j = k then (2 : ℤ) ^ n * (n.choose j : ℤ) else 0 := by
  apply Int.cast_injective (α := ℚ)
  let jf : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  let kf : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  have horth := binomialInner_coeff (2 : ℚ) jf kf (by norm_num : (1 / 2 : ℚ) + 1 / 2 = 1)
  rw [binomialInner_def, binomialExpectation_def] at horth
  have hmul := congrArg ((2 : ℚ) ^ n * ·) horth
  have hvar : bernoulliVar (2 : ℚ) (1 / 2) (1 / 2) = 1 := by norm_num [bernoulliVar_eq]
  rw [hvar, one_pow, mul_one, Finset.mul_sum] at hmul
  have hlhs :
      (∑ i : Fin (n + 1), (2 : ℚ) ^ n * ((n.choose (i : ℕ) : ℚ) *
        (coeff (2 : ℚ) (1 / 2) (1 / 2) (jf : ℕ) (i : ℕ) n *
          coeff (2 : ℚ) (1 / 2) (1 / 2) (kf : ℕ) (i : ℕ) n) *
        (1 / 2 : ℚ) ^ (n - (i : ℕ)) * (1 / 2 : ℚ) ^ (i : ℕ))) =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℚ) * (TauCeti.krawtchouk 2 n j i : ℚ) *
          (TauCeti.krawtchouk 2 n k i : ℚ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hin : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
    have hpow : (2 : ℚ) ^ n * ((1 / 2 : ℚ) ^ (n - (i : ℕ)) * (1 / 2 : ℚ) ^ (i : ℕ)) = 1 := by
      rw [one_div, inv_pow, inv_pow, ← mul_inv, ← pow_add, Nat.sub_add_cancel hin]
      exact mul_inv_cancel₀ (pow_ne_zero n (by norm_num))
    rw [coeff_two_half_eq_tauCeti_two, coeff_two_half_eq_tauCeti_two]
    calc
      (2 : ℚ) ^ n * ((n.choose (i : ℕ) : ℚ) *
          ((TauCeti.krawtchouk 2 n j (i : ℕ) : ℚ) * (TauCeti.krawtchouk 2 n k (i : ℕ) : ℚ)) *
          (1 / 2 : ℚ) ^ (n - (i : ℕ)) * (1 / 2 : ℚ) ^ (i : ℕ))
        = (n.choose (i : ℕ) : ℚ) * (TauCeti.krawtchouk 2 n j (i : ℕ) : ℚ) *
            (TauCeti.krawtchouk 2 n k (i : ℕ) : ℚ) *
            ((2 : ℚ) ^ n * ((1 / 2 : ℚ) ^ (n - (i : ℕ)) * (1 / 2 : ℚ) ^ (i : ℕ))) := by ring
      _ = (n.choose (i : ℕ) : ℚ) * (TauCeti.krawtchouk 2 n j (i : ℕ) : ℚ) *
            (TauCeti.krawtchouk 2 n k (i : ℕ) : ℚ) := by rw [hpow, mul_one]
  rw [hlhs] at hmul
  have hiff : jf = kf ↔ j = k := Fin.ext_iff
  by_cases hjk : j = k
  · subst hjk
    simpa [hiff] using hmul
  · have hjf : jf ≠ kf := fun h ↦ hjk (hiff.mp h)
    simpa [hjk, hjf] using hmul

/-- `Fin (n + 1)` orthogonality of binary Krawtchouk polynomials over any commutative ring `R`. -/
theorem tauCeti_two_orthogonality_fin {R : Type*} [CommRing R] (n : ℕ) (j k : Fin (n + 1)) :
    (∑ i : Fin (n + 1),
      (n.choose (i : ℕ) : R) * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : R) *
        (TauCeti.krawtchouk 2 n (k : ℕ) (i : ℕ) : R)) =
      if j = k then (2 : R) ^ n * (n.choose (j : ℕ) : R) else 0 := by
  have hZ := tauCeti_two_orthogonality (Nat.lt_succ_iff.mp j.isLt) (Nat.lt_succ_iff.mp k.isLt)
  have hcast := congrArg (Int.castRingHom R) hZ
  rw [← Fin.sum_univ_eq_sum_range] at hcast
  by_cases hjk : j = k
  · subst hjk
    simpa using hcast
  · have hjne : (j : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hjk
    simpa [hjk, hjne] using hcast

/-- Involution identity `K^2 = 2^n I_{n+1}` for the binary Krawtchouk matrix over an arbitrary
commutative ring `R`. -/
theorem matrix_one_one_one_sq {R : Type*} [CommRing R] (n : ℕ) :
    matrix (1 : R) 1 1 n * matrix (1 : R) 1 1 n =
      (2 : R) ^ n • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) := by
  have hQ : matrix (1 : ℚ) 1 1 n * matrix (1 : ℚ) 1 1 n =
      (2 : ℚ) ^ n • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) := by
    have hm := matrix_mul_probDiag_mul_matrix (2 : ℚ) n (by norm_num : (1 / 2 : ℚ) + 1 / 2 = 1)
    have hp1 : probDiag (2 : ℚ) (1 / 2) n = 1 := by
      ext a b
      by_cases hab : a = b <;> simp [probDiag_apply, Matrix.one_apply, hab]
    have hp2 : probSwapDiag (2 : ℚ) (1 / 2) n = 1 := by
      ext a b
      by_cases hab : a = b <;> simp [probSwapDiag_apply, Matrix.one_apply, hab]
    rwa [krawtchouk_two_half_matrix_eq, hp1, hp2, Matrix.mul_one] at hm
  have hZ : matrix (1 : ℤ) 1 1 n * matrix (1 : ℤ) 1 1 n =
      (2 : ℤ) ^ n • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) := by
    ext j i
    apply Int.cast_injective (α := ℚ)
    have hc := congrFun (congrFun hQ j) i
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, matrix_apply,
      coeff_one_one_one_eq_tauCeti_two, smul_eq_mul] at hc ⊢
    by_cases hji : j = i
    · subst hji; simpa using hc
    · simpa [hji] using hc
  ext j i
  have hc := congrArg (Int.castRingHom R) (congrFun (congrFun hZ j) i)
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, matrix_apply,
    coeff_one_one_one_eq_tauCeti_two, smul_eq_mul] at hc ⊢
  by_cases hji : j = i
  · subst hji; simpa using hc
  · simpa [hji] using hc

/-- Entrywise involution identity: for `j ≤ n` and `i ≤ n`,
`\sum_{k=0}^n K_j(k; n) K_k(i; n) = 2^n \delta_{ji}`. -/
theorem sum_tauCeti_two_mul_tauCeti_two {n j i : ℕ} (hj : j ≤ n) (hi : i ≤ n) :
    (∑ k ∈ Finset.range (n + 1), TauCeti.krawtchouk 2 n j k * TauCeti.krawtchouk 2 n k i) =
      if j = i then (2 : ℤ) ^ n else 0 := by
  let jf : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  let kf : Fin (n + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
  have hsq := congrFun (congrFun (matrix_one_one_one_sq (R := ℤ) n) jf) kf
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, matrix_apply,
    coeff_one_one_one_eq_tauCeti_two, smul_eq_mul, Int.cast_id, jf, kf] at hsq
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ TauCeti.krawtchouk 2 n j k * TauCeti.krawtchouk 2 n k i) (n + 1)] at hsq
  by_cases hji : j = i
  · subst hji; simpa using hsq
  · have hjf : (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (n + 1)) ≠ ⟨i, Nat.lt_succ_of_le hi⟩ := by
      simpa [Fin.ext_iff] using hji
    simpa [hji, hjf] using hsq

/-- Column sum of the binary Krawtchouk matrix: for `i ≤ n`,
`\sum_{j=0}^n K_j(i; n) = 2^n \delta_{i,0}`. -/
theorem sum_tauCeti_two_col {n i : ℕ} (hi : i ≤ n) :
    ∑ j ∈ Finset.range (n + 1), TauCeti.krawtchouk 2 n j i =
      if i = 0 then (2 : ℤ) ^ n else 0 := by
  have hgen := (genFun_eq_sum (1 : ℤ) 1 1 1 hi).symm
  simp only [one_pow, one_mul, coeff_one_one_one_int] at hgen
  rw [hgen, genFun_def]
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · simp
  · simp [Nat.ne_of_gt hipos]

/-- First-moment column sum of the binary Krawtchouk matrix: for `2 ≤ i ≤ n`,
`\sum_{j=0}^n j K_j(i; n) = 0`. -/
theorem sum_mul_tauCeti_two_col {n i : ℕ} (hi2 : 2 ≤ i) (hin : i ≤ n) :
    ∑ j ∈ Finset.range (n + 1), (j : ℤ) * TauCeti.krawtchouk 2 n j i = 0 := by
  have hpos : 2 * (n.choose i : ℤ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Int.natCast_ne_zero.mpr (Nat.choose_pos hin).ne')
  apply mul_left_cancel₀ hpos
  have hrec :
      2 * (n.choose i : ℤ) * ∑ j ∈ Finset.range (n + 1), (j : ℤ) * TauCeti.krawtchouk 2 n j i =
        (n : ℤ) * (∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℤ) * TauCeti.krawtchouk 2 n 0 j * TauCeti.krawtchouk 2 n i j) -
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℤ) * TauCeti.krawtchouk 2 n 1 j * TauCeti.krawtchouk 2 n i j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h0 : TauCeti.krawtchouk 2 n 0 j = 1 := tauCeti_two_zero n j
    have h1 : TauCeti.krawtchouk 2 n 1 j = (n : ℤ) - 2 * (j : ℤ) := tauCeti_two_one hj_le
    have hr := tauCeti_two_reciprocity hj_le hin
    calc
      2 * (n.choose i : ℤ) * ((j : ℤ) * TauCeti.krawtchouk 2 n j i)
        = 2 * (j : ℤ) * ((n.choose i : ℤ) * TauCeti.krawtchouk 2 n j i) := by ring
      _ = 2 * (j : ℤ) * ((n.choose j : ℤ) * TauCeti.krawtchouk 2 n i j) := by rw [hr]
      _ = (n : ℤ) * ((n.choose j : ℤ) * 1 * TauCeti.krawtchouk 2 n i j) -
            (n.choose j : ℤ) * ((n : ℤ) - 2 * (j : ℤ)) * TauCeti.krawtchouk 2 n i j := by ring
      _ = (n : ℤ) * ((n.choose j : ℤ) * TauCeti.krawtchouk 2 n 0 j * TauCeti.krawtchouk 2 n i j) -
            (n.choose j : ℤ) * TauCeti.krawtchouk 2 n 1 j * TauCeti.krawtchouk 2 n i j := by
          rw [h0, h1]
  have hn1 : 1 ≤ n := by omega
  have h0i : (0 : ℕ) ≠ i := by omega
  have h1i : (1 : ℕ) ≠ i := by omega
  rw [hrec, tauCeti_two_orthogonality (Nat.zero_le n) hin,
    tauCeti_two_orthogonality hn1 hin]
  simp [h0i, h1i]

end OrthogonalityAndColumns

/-! ### Three-Term, Block-Length, Doubling, and Extension Recurrences -/

section RecurrencesBinary

private lemma one_add_X_mul_derivative_pow (k : ℕ) :
    (1 + (X : Polynomial ℤ)) * Polynomial.derivative ((1 + (X : Polynomial ℤ)) ^ k) =
      C (k : ℤ) * (1 + (X : Polynomial ℤ)) ^ k := by
  cases k with
  | zero => simp
  | succ m =>
    rw [Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_one,
      Polynomial.derivative_X, zero_add, mul_one, Nat.add_sub_cancel, pow_succ]
    push_cast
    ring

private lemma one_sub_X_mul_derivative_pow (k : ℕ) :
    (1 - (X : Polynomial ℤ)) * Polynomial.derivative ((1 - (X : Polynomial ℤ)) ^ k) =
      -C (k : ℤ) * (1 - (X : Polynomial ℤ)) ^ k := by
  cases k with
  | zero => simp
  | succ m =>
    rw [Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, zero_sub, mul_neg_one, Nat.add_sub_cancel, pow_succ]
    push_cast
    ring

/-- **Three-term recurrence** for binary Krawtchouk polynomials: for `i ≤ n` and `1 ≤ j`,
`(j + 1) K_{j + 1}(i; n) = (n - 2i) K_j(i; n) - (n - j + 1) K_{j - 1}(i; n)`. -/
theorem tauCeti_two_three_term {n j i : ℕ} (hi : i ≤ n) (hj : 1 ≤ j) :
    ((j : ℤ) + 1) * TauCeti.krawtchouk 2 n (j + 1) i =
      ((n : ℤ) - 2 * (i : ℤ)) * TauCeti.krawtchouk 2 n j i -
        ((n : ℤ) - (j : ℤ) + 1) * TauCeti.krawtchouk 2 n (j - 1) i := by
  let A : Polynomial ℤ := (1 + X) ^ (n - i)
  let B : Polynomial ℤ := (1 - X) ^ i
  let G : Polynomial ℤ := A * B
  have hGcoeff (k : ℕ) : G.coeff k = TauCeti.krawtchouk 2 n k i := by
    simpa [G, A, B] using coeff_krawtchouk_generating_two hi k
  have hode : (1 - (X : Polynomial ℤ) ^ 2) * Polynomial.derivative G =
      (C ((n : ℤ) - 2 * (i : ℤ)) - C (n : ℤ) * X) * G := by
    have hfac : (1 - (X : Polynomial ℤ) ^ 2) = (1 + X) * (1 - X) := by ring
    have hderiv : Polynomial.derivative G =
        Polynomial.derivative A * B + A * Polynomial.derivative B := by
      simp [G, Polynomial.derivative_mul]
    rw [hfac, hderiv]
    calc
      (1 + X) * (1 - X) * (Polynomial.derivative A * B + A * Polynomial.derivative B)
        = (1 - X) * ((1 + X) * Polynomial.derivative A) * B +
            (1 + X) * A * ((1 - X) * Polynomial.derivative B) := by ring
      _ = (1 - X) * (C ((n - i : ℕ) : ℤ) * A) * B +
            (1 + X) * A * (-C (i : ℤ) * B) := by
          rw [one_add_X_mul_derivative_pow (n - i), one_sub_X_mul_derivative_pow i]
      _ = (C ((n : ℤ) - 2 * (i : ℤ)) - C (n : ℤ) * X) * G := by
          rw [Nat.cast_sub hi, Polynomial.C_sub, show G = A * B from rfl]
          simp only [map_sub, map_mul, map_ofNat]
          ring
  have hc := congrArg (fun P : Polynomial ℤ ↦ P.coeff j) hode
  have hLHS :
      ((1 - (X : Polynomial ℤ) ^ 2) * Polynomial.derivative G).coeff j =
        ((j : ℤ) + 1) * TauCeti.krawtchouk 2 n (j + 1) i -
          (if 2 ≤ j then ((j : ℤ) - 1) * TauCeti.krawtchouk 2 n (j - 1) i else 0) := by
    rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_derivative, hGcoeff]
    have hX2 : (X ^ 2 * Polynomial.derivative G).coeff j =
        if 2 ≤ j then ((j : ℤ) - 1) * TauCeti.krawtchouk 2 n (j - 1) i else 0 := by
      split_ifs with hj2
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
        rw [Polynomial.coeff_X_pow_mul, Polynomial.coeff_derivative, hGcoeff]
        push_cast
        ring
      · have hj1 : j = 1 := by omega
        subst hj1
        rw [pow_two, mul_assoc, show (1 : ℕ) = 0 + 1 from rfl, Polynomial.coeff_X_mul,
          Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul]
    rw [hX2]
    ring
  have hRHS :
      ((C ((n : ℤ) - 2 * (i : ℤ)) - C (n : ℤ) * X) * G).coeff j =
        ((n : ℤ) - 2 * (i : ℤ)) * TauCeti.krawtchouk 2 n j i -
          (n : ℤ) * TauCeti.krawtchouk 2 n (j - 1) i := by
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hGcoeff, mul_assoc,
      Polynomial.coeff_C_mul]
    nth_rw 2 [← Nat.sub_add_cancel hj]
    rw [Polynomial.coeff_X_mul, hGcoeff]
  rw [hLHS, hRHS] at hc
  split_ifs at hc with hj2
  · linarith
  · have hj1 : j = 1 := by omega
    subst hj1
    simp only [sub_zero, Nat.cast_one] at hc ⊢
    linarith

/-- Binary block-length Pascal recurrence: for `i ≤ n`,
`K_{j + 1}(i; n + 1) = K_{j + 1}(i; n) + K_j(i; n)`. -/
theorem tauCeti_two_succ_n {n j i : ℕ} (hi : i ≤ n) :
    TauCeti.krawtchouk 2 (n + 1) (j + 1) i =
      TauCeti.krawtchouk 2 n (j + 1) i + TauCeti.krawtchouk 2 n j i := by
  have h := coeff_succ_N (1 : ℤ) 1 1 j hi
  simpa [coeff_one_one_one_int] using h

/-- Positive-degree block-length Pascal recurrence: for `1 ≤ n`, `1 ≤ j`, and `i ≤ n - 1`,
`K_j(i; n) = K_j(i; n - 1) + K_{j - 1}(i; n - 1)`. -/
theorem tauCeti_two_pred_n {n j i : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j) (hi : i ≤ n - 1) :
    TauCeti.krawtchouk 2 n j i =
      TauCeti.krawtchouk 2 (n - 1) j i + TauCeti.krawtchouk 2 (n - 1) (j - 1) i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact tauCeti_two_succ_n (n := m) (j := k) (by omega)

/-- Block-length doubling identity: for `i ≤ n`,
`2 K_j(i; n) = K_j(i; n + 1) + K_j(i + 1; n + 1)`. -/
theorem two_mul_tauCeti_two_eq_add {n j i : ℕ} (hi : i ≤ n) :
    2 * TauCeti.krawtchouk 2 n j i =
      TauCeti.krawtchouk 2 (n + 1) j i + TauCeti.krawtchouk 2 (n + 1) j (i + 1) := by
  have hpoly :
      (2 : Polynomial ℤ) * ((1 + X) ^ (n - i) * (1 - X) ^ i) =
        (1 + X) ^ (n + 1 - i) * (1 - X) ^ i +
          (1 + X) ^ (n + 1 - (i + 1)) * (1 - X) ^ (i + 1) := by
    rw [Nat.succ_sub hi, Nat.succ_sub_succ_eq_sub, pow_succ, pow_succ]
    ring
  have hc := congrArg (fun P : Polynomial ℤ ↦ P.coeff j) hpoly
  simp only [Polynomial.coeff_add, show (2 : Polynomial ℤ) = C 2 from rfl,
    Polynomial.coeff_C_mul] at hc
  rwa [coeff_krawtchouk_generating_two hi j,
    coeff_krawtchouk_generating_two (by omega : i ≤ n + 1) j,
    coeff_krawtchouk_generating_two (by omega : i + 1 ≤ n + 1) j] at hc

/-- **Extension Krawtchouk identity**: for `1 ≤ j ≤ n + 1` and `i ≤ n`,
`K_j(2 \lceil i / 2 \rceil; n + 1) = K_j(i; n) + K_{n + 1 - j}(i; n)`. -/
theorem tauCeti_two_extension {n j i : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ n + 1) (hi : i ≤ n) :
    TauCeti.krawtchouk 2 (n + 1) j (2 * ((i + 1) / 2)) =
      TauCeti.krawtchouk 2 n j i + TauCeti.krawtchouk 2 n (n + 1 - j) i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hk_le : k ≤ n := by omega
  have hsub : n + 1 - (k + 1) = n - k := by omega
  rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
  · have hceil : 2 * ((2 * m + 1) / 2) = 2 * m := by omega
    rw [hceil, tauCeti_two_succ_n hi, hsub, tauCeti_two_sub_left hk_le hi]
    have hev : (-1 : ℤ) ^ (2 * m) = 1 := by simp [pow_mul]
    rw [hev, one_mul]
  · have hceil : 2 * ((2 * m + 1 + 1) / 2) = 2 * m + 2 := by omega
    rw [hceil, show 2 * m + 2 = (2 * m + 1) + 1 by omega]
    have hstep := coeff_succ_j_succ_N (1 : ℤ) 1 1 k (2 * m + 1) n
    simp only [one_mul, coeff_one_one_one_int] at hstep
    rw [hstep, hsub, tauCeti_two_sub_left hk_le hi]
    have hodd : (-1 : ℤ) ^ (2 * m + 1) = -1 := by simp [pow_add, pow_mul]
    rw [hodd, neg_one_mul, sub_eq_add_neg]

end RecurrencesBinary

/-! ### Dumer–Kapralova Interior Maximum Bound -/

section DumerKapralova

private lemma natCast_choose_succ_sub_mul (m j : ℕ) (hj : j ≤ m + 1) :
    ((m + 1 : ℤ) * (m.choose j : ℤ)) = ((m + 1 - j : ℤ) * ((m + 1).choose j : ℤ)) := by
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simp
  · have h1 := congrArg (Nat.cast (R := ℤ)) (Nat.add_one_mul_choose_eq m (j - 1))
    rw [Nat.sub_add_cancel hjpos] at h1
    have h2 : ((m + 1).choose j : ℤ) = (m.choose (j - 1) : ℤ) + (m.choose j : ℤ) := by
      have hc := Nat.choose_succ_succ m (j - 1)
      simp only [Nat.succ_eq_add_one, Nat.sub_add_cancel hjpos] at hc
      exact_mod_cast hc
    push_cast at h1
    calc
      ((m : ℤ) + 1) * (m.choose j : ℤ)
        = ((m : ℤ) + 1) * ((m + 1).choose j : ℤ) - ((m : ℤ) + 1) * (m.choose (j - 1) : ℤ) := by
            rw [h2]; ring
      _ = ((m : ℤ) + 1) * ((m + 1).choose j : ℤ) - ((m + 1).choose j : ℤ) * (j : ℤ) := by
            rw [h1]
      _ = ((m : ℤ) + 1 - (j : ℤ)) * ((m + 1).choose j : ℤ) := by ring

private lemma natCast_choose_succ_mul_pred (m j : ℕ) (hj : 1 ≤ j) :
    ((m + 1 : ℤ) * (m.choose (j - 1) : ℤ)) = ((j : ℤ) * ((m + 1).choose j : ℤ)) := by
  have h := congrArg (Nat.cast (R := ℤ)) (Nat.add_one_mul_choose_eq m (j - 1))
  rw [Nat.sub_add_cancel hj] at h
  push_cast at h ⊢
  linarith

private lemma tauCeti_two_half_odd_zero {k i : ℕ} (hi : i ≤ 2 * k) (hodd : i % 2 = 1) :
    TauCeti.krawtchouk 2 (2 * k) k i = 0 := by
  have href := tauCeti_two_sub_left (n := 2 * k) (j := k) (i := i) (by omega) hi
  rw [show 2 * k - k = k by omega] at href
  have hp : (-1 : ℤ) ^ i = -1 := by
    obtain ⟨m, rfl⟩ : ∃ m, i = 2 * m + 1 := ⟨i / 2, by omega⟩
    simp [pow_add, pow_mul]
  rw [hp] at href
  linarith

private lemma abs_mul_tauCeti_two_le_of_gt :
    ∀ n j i : ℕ, j ≤ n → n < 2 * j → 1 ≤ i → i ≤ n - 1 →
      (n : ℤ) * |TauCeti.krawtchouk 2 n j i| ≤
        (n.choose j : ℤ) * (2 * (j : ℤ) - (n : ℤ))
  | 0, _, _, _, _, hi1, _ => by omega
  | m + 1, j, i, hj, h2j, hi1, him => by
    by_cases him_eq : i = m
    · subst i
      have hsym : TauCeti.krawtchouk 2 (m + 1) j m =
          (-1 : ℤ) ^ j * TauCeti.krawtchouk 2 (m + 1) j 1 := by
        simpa [Nat.succ_sub_one] using
          tauCeti_two_sub_right (n := m + 1) (j := j) (i := 1) (by omega)
      have h1 := tauCeti_two_eval_one (n := m + 1) (j := j) hj
      have habs : |((m + 1 : ℕ) : ℤ) * TauCeti.krawtchouk 2 (m + 1) j m| =
          ((m + 1).choose j : ℤ) * (2 * (j : ℤ) - ((m + 1 : ℕ) : ℤ)) := by
        rw [hsym, ← mul_assoc, mul_comm ((m + 1 : ℕ) : ℤ) ((-1 : ℤ) ^ j), mul_assoc, abs_mul,
          abs_pow, abs_neg, abs_one, one_pow, one_mul, h1, abs_mul]
        have hc0 : (0 : ℤ) ≤ ((m + 1).choose j : ℤ) := Int.natCast_nonneg _
        have hd0 : ((m + 1 : ℕ) : ℤ) - 2 * (j : ℤ) ≤ 0 := by omega
        rw [abs_of_nonneg hc0, abs_of_nonpos hd0]
        ring
      have hpos : (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) := by omega
      exact le_of_eq (calc
        ((m + 1 : ℕ) : ℤ) * |TauCeti.krawtchouk 2 (m + 1) j m|
          = |((m + 1 : ℕ) : ℤ)| * |TauCeti.krawtchouk 2 (m + 1) j m| := by
              rw [abs_of_nonneg hpos]
        _ = |((m + 1 : ℕ) : ℤ) * TauCeti.krawtchouk 2 (m + 1) j m| := (abs_mul _ _).symm
        _ = ((m + 1).choose j : ℤ) * (2 * (j : ℤ) - ((m + 1 : ℕ) : ℤ)) := habs)
    · by_cases hjm : j = m + 1
      · subst hjm
        rw [tauCeti_two_self_top (by omega)]
        simp
        omega
      · have hj_le_m : j ≤ m := by omega
        have hi_le_m : i ≤ m - 1 := by omega
        have hm_ge2 : 2 ≤ m := by omega
        have hm_pos : (0 : ℤ) < (m : ℤ) := by omega
        have hm1_pos : (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) := by omega
        by_cases h2jm : m < 2 * (j - 1)
        · have hj_ge1 : 1 ≤ j := by omega
          have ih1 := abs_mul_tauCeti_two_le_of_gt m j i hj_le_m (by omega) hi1 hi_le_m
          have ih2 := abs_mul_tauCeti_two_le_of_gt m (j - 1) i (by omega) h2jm hi1 hi_le_m
          have hstep := tauCeti_two_pred_n (n := m + 1) (j := j) (i := i)
            (by omega) hj_ge1 (by omega)
          have htri : |TauCeti.krawtchouk 2 (m + 1) j i| ≤
              |TauCeti.krawtchouk 2 m j i| + |TauCeti.krawtchouk 2 m (j - 1) i| := by
            rw [hstep, show m + 1 - 1 = m by omega]
            exact abs_add_le _ _
          have hmul : (m : ℤ) * ((m + 1 : ℤ) * |TauCeti.krawtchouk 2 (m + 1) j i|) ≤
              (m : ℤ) * (((m + 1).choose j : ℤ) * (2 * (j : ℤ) - (m + 1 : ℤ))) := by
            have hbound : (m : ℤ) * |TauCeti.krawtchouk 2 (m + 1) j i| ≤
                (m.choose j : ℤ) * (2 * (j : ℤ) - (m : ℤ)) +
                  (m.choose (j - 1) : ℤ) * (2 * ((j - 1 : ℕ) : ℤ) - (m : ℤ)) := by
              calc
                (m : ℤ) * |TauCeti.krawtchouk 2 (m + 1) j i|
                  ≤ (m : ℤ) * (|TauCeti.krawtchouk 2 m j i| +
                      |TauCeti.krawtchouk 2 m (j - 1) i|) :=
                      mul_le_mul_of_nonneg_left htri hm_pos.le
                _ = (m : ℤ) * |TauCeti.krawtchouk 2 m j i| +
                      (m : ℤ) * |TauCeti.krawtchouk 2 m (j - 1) i| := by ring
                _ ≤ (m.choose j : ℤ) * (2 * (j : ℤ) - (m : ℤ)) +
                      (m.choose (j - 1) : ℤ) * (2 * ((j - 1 : ℕ) : ℤ) - (m : ℤ)) :=
                    add_le_add ih1 ih2
            have hc1 := natCast_choose_succ_sub_mul m j hj
            have hc2 := natCast_choose_succ_mul_pred m j hj_ge1
            have hid :
                (m + 1 : ℤ) * ((m.choose j : ℤ) * (2 * (j : ℤ) - (m : ℤ)) +
                    (m.choose (j - 1) : ℤ) * (2 * ((j - 1 : ℕ) : ℤ) - (m : ℤ))) =
                  (m : ℤ) * (((m + 1).choose j : ℤ) * (2 * (j : ℤ) - (m + 1 : ℤ))) := by
              rw [show ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 by exact Nat.cast_pred hj_ge1]
              calc
                (m + 1 : ℤ) * ((m.choose j : ℤ) * (2 * (j : ℤ) - (m : ℤ)) +
                    (m.choose (j - 1) : ℤ) * (2 * ((j : ℤ) - 1) - (m : ℤ)))
                  = ((m + 1 : ℤ) * (m.choose j : ℤ)) * (2 * (j : ℤ) - (m : ℤ)) +
                      ((m + 1 : ℤ) * (m.choose (j - 1) : ℤ)) *
                        (2 * ((j : ℤ) - 1) - (m : ℤ)) := by ring
                _ = ((m + 1 - j : ℤ) * ((m + 1).choose j : ℤ)) * (2 * (j : ℤ) - (m : ℤ)) +
                      ((j : ℤ) * ((m + 1).choose j : ℤ)) *
                        (2 * ((j : ℤ) - 1) - (m : ℤ)) := by rw [hc1, hc2]
                _ = (m : ℤ) * (((m + 1).choose j : ℤ) * (2 * (j : ℤ) - (m + 1 : ℤ))) := by ring
            calc
              (m : ℤ) * ((m + 1 : ℤ) * |TauCeti.krawtchouk 2 (m + 1) j i|)
                = (m + 1 : ℤ) * ((m : ℤ) * |TauCeti.krawtchouk 2 (m + 1) j i|) := by ring
              _ ≤ (m + 1 : ℤ) * ((m.choose j : ℤ) * (2 * (j : ℤ) - (m : ℤ)) +
                    (m.choose (j - 1) : ℤ) * (2 * ((j - 1 : ℕ) : ℤ) - (m : ℤ))) :=
                  mul_le_mul_of_nonneg_left hbound hm1_pos
              _ = (m : ℤ) * (((m + 1).choose j : ℤ) * (2 * (j : ℤ) - (m + 1 : ℤ))) := hid
          simpa [Nat.cast_add, Nat.cast_one] using le_of_mul_le_mul_left hmul hm_pos
        · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
          have hj_eq : j = k + 1 := by omega
          subst hj_eq
          have hk1 : 1 ≤ k := by omega
          have hbound : (2 * (k : ℤ)) * |TauCeti.krawtchouk 2 (2 * k + 1) (k + 1) i| ≤
              ((2 * k).choose (k + 1) : ℤ) * 2 := by
            by_cases hpar : i % 2 = 1
            · have hK_eq : |TauCeti.krawtchouk 2 (2 * k + 1) (k + 1) i| =
                  |TauCeti.krawtchouk 2 (2 * k) (k + 1) i| := by
                rw [tauCeti_two_succ_n (n := 2 * k) (j := k) (i := i) (by omega),
                  tauCeti_two_half_odd_zero (by omega) hpar, add_zero]
              have ih := abs_mul_tauCeti_two_le_of_gt (2 * k) (k + 1) i (by omega) (by omega) hi1
                hi_le_m
              rw [hK_eq]
              push_cast at ih ⊢
              linarith
            · have hK_eq : |TauCeti.krawtchouk 2 (2 * k + 1) (k + 1) i| =
                  |TauCeti.krawtchouk 2 (2 * k) (k + 1) (i - 1)| := by
                have hstep := coeff_succ_j_succ_N (1 : ℤ) 1 1 k (i - 1) (2 * k)
                simp only [one_mul, coeff_one_one_one_int, Nat.sub_add_cancel hi1] at hstep
                rw [hstep, tauCeti_two_half_odd_zero (by omega) (by omega), sub_zero]
              have ih := abs_mul_tauCeti_two_le_of_gt (2 * k) (k + 1) (i - 1)
                (by omega) (by omega) (by omega) (by omega)
              rw [hK_eq]
              push_cast at ih ⊢
              linarith
          have hc := natCast_choose_succ_sub_mul (2 * k) (k + 1) (by omega)
          have hid :
              (2 * (k : ℤ) + 1) * (((2 * k).choose (k + 1) : ℤ) * 2) =
                (2 * (k : ℤ)) * (((2 * k + 1).choose (k + 1) : ℤ) *
                  (2 * ((k + 1 : ℕ) : ℤ) - ((2 * k + 1 : ℕ) : ℤ))) := by
            push_cast at hc ⊢
            nlinarith
          have hmul : (2 * (k : ℤ)) * ((2 * (k : ℤ) + 1) *
              |TauCeti.krawtchouk 2 (2 * k + 1) (k + 1) i|) ≤
              (2 * (k : ℤ)) * (((2 * k + 1).choose (k + 1) : ℤ) *
                (2 * ((k + 1 : ℕ) : ℤ) - ((2 * k + 1 : ℕ) : ℤ))) := by
            calc
              (2 * (k : ℤ)) * ((2 * (k : ℤ) + 1) * |TauCeti.krawtchouk 2 (2 * k + 1) (k + 1) i|)
                = (2 * (k : ℤ) + 1) * ((2 * (k : ℤ)) *
                    |TauCeti.krawtchouk 2 (2 * k + 1) (k + 1) i|) := by ring
              _ ≤ (2 * (k : ℤ) + 1) * (((2 * k).choose (k + 1) : ℤ) * 2) :=
                  mul_le_mul_of_nonneg_left hbound (by omega)
              _ = (2 * (k : ℤ)) * (((2 * k + 1).choose (k + 1) : ℤ) *
                    (2 * ((k + 1 : ℕ) : ℤ) - ((2 * k + 1 : ℕ) : ℤ))) := hid
          have h2k_pos : (0 : ℤ) < 2 * (k : ℤ) := by omega
          simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using
            le_of_mul_le_mul_left hmul h2k_pos

/-- **Dumer–Kapralova interior bound (integer form)**: whenever `j ≤ n`, `2 * j ≠ n`, and
`1 ≤ i ≤ n - 1`, `n |K_j(i; n)| ≤ \binom{n}{j} |n - 2j|`. -/
theorem abs_mul_tauCeti_two_le {n j i : ℕ} (hj : j ≤ n) (h2j : 2 * j ≠ n)
    (hi1 : 1 ≤ i) (hin : i ≤ n - 1) :
    (n : ℤ) * |TauCeti.krawtchouk 2 n j i| ≤
      (n.choose j : ℤ) * |(n : ℤ) - 2 * (j : ℤ)| := by
  rcases lt_or_gt_of_ne h2j with hlt | hgt
  · have hlt' : n < 2 * (n - j) := by omega
    have h := abs_mul_tauCeti_two_le_of_gt n (n - j) i (Nat.sub_le n j) hlt' hi1 hin
    have hsym : TauCeti.krawtchouk 2 n (n - j) i = (-1 : ℤ) ^ i * TauCeti.krawtchouk 2 n j i :=
      tauCeti_two_sub_left hj (by omega)
    rw [hsym, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.choose_symm hj] at h
    have hcast : 2 * ((n - j : ℕ) : ℤ) - (n : ℤ) = (n : ℤ) - 2 * (j : ℤ) := by
      rw [Nat.cast_sub hj]
      ring
    rw [hcast] at h
    have hpos : (0 : ℤ) ≤ (n : ℤ) - 2 * (j : ℤ) := by omega
    rwa [abs_of_nonneg hpos]
  · have h := abs_mul_tauCeti_two_le_of_gt n j i hj hgt hi1 hin
    have hneg : (n : ℤ) - 2 * (j : ℤ) ≤ 0 := by omega
    rwa [abs_of_nonpos hneg, neg_sub]

/-- **Dumer–Kapralova interior bound**: whenever `j ≤ n`, `2 * j ≠ n`, and `1 ≤ i ≤ n - 1`,
`|K_j(i; n)| ≤ |K_j(1; n)|`. -/
theorem abs_tauCeti_two_le_abs_eval_one {n j i : ℕ} (hj : j ≤ n) (h2j : 2 * j ≠ n)
    (hi1 : 1 ≤ i) (hin : i ≤ n - 1) :
    |TauCeti.krawtchouk 2 n j i| ≤ |TauCeti.krawtchouk 2 n j 1| := by
  have hn_pos : (0 : ℤ) < (n : ℤ) := by omega
  have h := abs_mul_tauCeti_two_le hj h2j hi1 hin
  have h1 : (n : ℤ) * |TauCeti.krawtchouk 2 n j 1| =
      (n.choose j : ℤ) * |(n : ℤ) - 2 * (j : ℤ)| := by
    calc
      (n : ℤ) * |TauCeti.krawtchouk 2 n j 1|
        = |(n : ℤ)| * |TauCeti.krawtchouk 2 n j 1| := by rw [abs_of_nonneg hn_pos.le]
      _ = |(n : ℤ) * TauCeti.krawtchouk 2 n j 1| := (abs_mul _ _).symm
      _ = |(n.choose j : ℤ) * ((n : ℤ) - 2 * (j : ℤ))| := by rw [tauCeti_two_eval_one hj]
      _ = (n.choose j : ℤ) * |(n : ℤ) - 2 * (j : ℤ)| := by
            rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
  exact le_of_mul_le_mul_left (h.trans_eq h1.symm) hn_pos

/-- Signed lower-bound form of Dumer–Kapralova: when `2 * j > n` and `j ≤ n`,
`K_j(i; n) ≥ \binom{n}{j} (n - 2j) / n` for every `1 ≤ i ≤ n - 1` over a strictly ordered
field `K`. -/
theorem tauCeti_two_ge_eval_one_of_two_mul_gt {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n j i : ℕ} (hj : j ≤ n) (h2j : n < 2 * j) (hi1 : 1 ≤ i)
    (hin : i ≤ n - 1) :
    (n.choose j : K) * ((n : K) - 2 * (j : K)) / (n : K) ≤ (TauCeti.krawtchouk 2 n j i : K) := by
  have hn0 : n ≠ 0 := by omega
  have hnK : (0 : K) < (n : K) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hZ := abs_mul_tauCeti_two_le hj (by omega) hi1 hin
  have hneg : (n : ℤ) - 2 * (j : ℤ) ≤ 0 := by omega
  rw [abs_of_nonpos hneg] at hZ
  have hZ' : (n.choose j : ℤ) * ((n : ℤ) - 2 * (j : ℤ)) ≤ (n : ℤ) * TauCeti.krawtchouk 2 n j i := by
    nlinarith [neg_abs_le (TauCeti.krawtchouk 2 n j i), (by omega : (0 : ℤ) ≤ (n : ℤ))]
  have hK := (Int.cast_le (R := K)).mpr hZ'
  push_cast at hK
  exact (div_le_iff₀' hnK).mpr hK

end DumerKapralova

/-! ### Full and Deleted Submatrix Row and Column Independence -/

section SubmatrixIndependence

/-- Nonsingularity of the full `(n + 1) × (n + 1)` binary Krawtchouk matrix over any field with
`2 ≠ 0`: if `\sum_{j=0}^n b_j K_j(i; n) = 0` for all `0 ≤ i ≤ n`, then `b = 0`. -/
theorem eq_zero_of_sum_tauCeti_two_eq_zero {K : Type*} [Field K] [NeZero (2 : K)] {n : ℕ}
    {b : Fin (n + 1) → K}
    (hb : ∀ i : Fin (n + 1),
      (∑ j : Fin (n + 1), b j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : K)) = 0) :
    b = 0 := by
  have hmul : b ᵥ* matrix (1 : K) 1 1 n = 0 := by
    ext i
    simpa [Matrix.vecMul, dotProduct, matrix_apply, coeff_one_one_one_eq_tauCeti_two] using hb i
  have hsq := congrArg (· ᵥ* matrix (1 : K) 1 1 n) hmul
  rw [Matrix.vecMul_vecMul, matrix_one_one_one_sq, Matrix.vecMul_smul, Matrix.vecMul_one,
    Matrix.zero_vecMul] at hsq
  exact smul_eq_zero_iff_right (pow_ne_zero n (NeZero.ne 2)) |>.mp hsq

/-- Dual-side nonsingularity of the full `(n + 1) × (n + 1)` binary Krawtchouk matrix:
if `\sum_{i=0}^n a_i K_j(i; n) = 0` for all `0 ≤ j ≤ n`, then `a = 0`. -/
theorem eq_zero_of_sum_tauCeti_two_arg_eq_zero {K : Type*} [Field K] [NeZero (2 : K)] {n : ℕ}
    {a : Fin (n + 1) → K}
    (ha : ∀ j : Fin (n + 1),
      (∑ i : Fin (n + 1), a i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : K)) = 0) :
    a = 0 := by
  have hmul : matrix (1 : K) 1 1 n *ᵥ a = 0 := by
    ext j
    simpa [Matrix.mulVec, dotProduct, matrix_apply, coeff_one_one_one_eq_tauCeti_two,
      mul_comm] using ha j
  have hsq := congrArg (matrix (1 : K) 1 1 n *ᵥ ·) hmul
  rw [Matrix.mulVec_mulVec, matrix_one_one_one_sq, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hsq
  exact smul_eq_zero_iff_right (pow_ne_zero n (NeZero.ne 2)) |>.mp hsq

/-- Degree-zero deleted `(n × n)` Krawtchouk linear independence (`d = 1` dual): over any
characteristic-zero field `K`, if `\sum_{j=1}^n b_j K_j(i; n) = 0` for all `1 ≤ i ≤ n`, then
`b = 0`. -/
theorem eq_zero_of_sum_tauCeti_two_dropZero_eq_zero {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {b : Fin n → K}
    (hb : ∀ i : Fin n,
      (∑ j : Fin n, b j * (TauCeti.krawtchouk 2 n ((j : ℕ) + 1) ((i : ℕ) + 1) : K)) = 0) :
    b = 0 := by
  let bFull : Fin (n + 1) → K := fun j ↦ if hj : j = 0 then 0 else b ⟨(j : ℕ) - 1, by omega⟩
  let v : Fin (n + 1) → K := fun i ↦
    ∑ j : Fin (n + 1), bFull j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : K)
  have hv_pos (i : Fin n) : v i.succ = 0 := by
    have hsum : (∑ j : Fin n, bFull j.succ *
        (TauCeti.krawtchouk 2 n (j.succ : ℕ) (i.succ : ℕ) : K)) = 0 := by
      simpa [bFull, Fin.succ_ne_zero] using hb i
    dsimp only [v]
    rw [Fin.sum_univ_succ]
    simpa [bFull] using hsum
  have horth (j : Fin n) :
      (n.choose ((j : ℕ) + 1) : K) * v 0 = (2 : K) ^ n * (n.choose ((j : ℕ) + 1) : K) * b j := by
    have hsum1 :
        ∑ i : Fin (n + 1), (n.choose (i : ℕ) : K) * v i *
            (TauCeti.krawtchouk 2 n ((j : ℕ) + 1) (i : ℕ) : K) =
          (n.choose ((j : ℕ) + 1) : K) * v 0 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, tauCeti_two_eval_zero,
        Int.cast_natCast]
      have hrest :
          ∑ i : Fin n, (n.choose (i.succ : ℕ) : K) * v i.succ *
              (TauCeti.krawtchouk 2 n ((j : ℕ) + 1) (i.succ : ℕ) : K) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hv_pos i, mul_zero, zero_mul]
      rw [hrest, add_zero, mul_comm]
    have hsum2 :
        ∑ i : Fin (n + 1), (n.choose (i : ℕ) : K) * v i *
            (TauCeti.krawtchouk 2 n ((j : ℕ) + 1) (i : ℕ) : K) =
          (2 : K) ^ n * (n.choose ((j : ℕ) + 1) : K) * b j := by
      simp_rw [v, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hterm (k : Fin (n + 1)) :
          ∑ i : Fin (n + 1), (n.choose (i : ℕ) : K) * (bFull k *
              (TauCeti.krawtchouk 2 n (k : ℕ) (i : ℕ) : K)) *
              (TauCeti.krawtchouk 2 n ((j : ℕ) + 1) (i : ℕ) : K) =
            if k = j.succ then (2 : K) ^ n * (n.choose ((j : ℕ) + 1) : K) * b j else 0 := by
        have hpull :
            ∑ i : Fin (n + 1), (n.choose (i : ℕ) : K) * (bFull k *
                (TauCeti.krawtchouk 2 n (k : ℕ) (i : ℕ) : K)) *
                (TauCeti.krawtchouk 2 n ((j : ℕ) + 1) (i : ℕ) : K) =
              bFull k * ∑ i : Fin (n + 1), (n.choose (i : ℕ) : K) *
                (TauCeti.krawtchouk 2 n (k : ℕ) (i : ℕ) : K) *
                (TauCeti.krawtchouk 2 n (j.succ : ℕ) (i : ℕ) : K) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Fin.val_succ]
          ring
        rw [hpull, tauCeti_two_orthogonality_fin n k j.succ]
        by_cases hkj : k = j.succ
        · subst hkj
          simp only [↓reduceIte, bFull, Fin.succ_ne_zero, ↓reduceDIte, Fin.val_succ,
            Nat.add_sub_cancel, Fin.eta]
          ring
        · simp [hkj]
      simp [hterm]
    exact hsum1.symm.trans hsum2
  have hb_const (j : Fin n) : v 0 = (2 : K) ^ n * b j := by
    have h := horth j
    have hc_ne : (n.choose ((j : ℕ) + 1) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have h' : (n.choose ((j : ℕ) + 1) : K) * v 0 =
        (n.choose ((j : ℕ) + 1) : K) * ((2 : K) ^ n * b j) := by
      rw [h]
      ring
    exact mul_left_cancel₀ hc_ne h'
  have hv0_eq : v 0 = ∑ j : Fin n, (n.choose ((j : ℕ) + 1) : K) * b j := by
    dsimp only [v]
    rw [Fin.sum_univ_succ]
    simp only [bFull, ↓reduceDIte, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Fin.succ_ne_zero, tauCeti_two_eval_zero, mul_comm]
  have heq : (∑ j : Fin n, (n.choose ((j : ℕ) + 1) : K)) * v 0 = (2 : K) ^ n * v 0 := by
    calc
      (∑ j : Fin n, (n.choose ((j : ℕ) + 1) : K)) * v 0
        = ∑ j : Fin n, (n.choose ((j : ℕ) + 1) : K) * v 0 := Finset.sum_mul _ _ _
      _ = ∑ j : Fin n, (n.choose ((j : ℕ) + 1) : K) * ((2 : K) ^ n * b j) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hb_const j]
      _ = (2 : K) ^ n * ∑ j : Fin n, (n.choose ((j : ℕ) + 1) : K) * b j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (2 : K) ^ n * v 0 := by rw [← hv0_eq]
  have hbin : ∑ j : Fin n, (n.choose ((j : ℕ) + 1) : K) = (2 : K) ^ n - 1 := by
    have htot : (∑ j : Fin (n + 1), (n.choose (j : ℕ) : K)) = (2 : K) ^ n := by
      have hK := congrArg (Nat.cast (R := K)) (Nat.sum_range_choose n)
      push_cast at hK
      rwa [← Fin.sum_univ_eq_sum_range] at hK
    rw [Fin.sum_univ_succ] at htot
    simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, Fin.val_succ] at htot
    linear_combination htot
  rw [hbin] at heq
  have hv0 : v 0 = 0 := by
    have hneg1 : (-1 : K) * v 0 = 0 := by linear_combination heq
    simpa using hneg1
  ext j
  have h2b := (hb_const j).symm.trans hv0
  exact (mul_eq_zero.mp h2b).resolve_left (pow_ne_zero n (by norm_num))

/-- Argument-slot version of `d = 1` deleted Krawtchouk linear independence (`d = 1` primal):
if `\sum_{i=1}^n a_i K_j(i; n) = 0` for all `1 ≤ j ≤ n`, then `a = 0`. -/
theorem eq_zero_of_sum_tauCeti_two_arg_dropZero_eq_zero {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {a : Fin n → K}
    (ha : ∀ j : Fin n,
      (∑ i : Fin n, a i * (TauCeti.krawtchouk 2 n ((j : ℕ) + 1) ((i : ℕ) + 1) : K)) = 0) :
    a = 0 := by
  let b : Fin n → K := fun i ↦ a i / (n.choose ((i : ℕ) + 1) : K)
  have hb : ∀ j : Fin n,
      (∑ i : Fin n, b i * (TauCeti.krawtchouk 2 n ((i : ℕ) + 1) ((j : ℕ) + 1) : K)) = 0 := by
    intro j
    have hc_ne : (n.choose ((j : ℕ) + 1) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hmul : (n.choose ((j : ℕ) + 1) : K) *
        (∑ i : Fin n, b i * (TauCeti.krawtchouk 2 n ((i : ℕ) + 1) ((j : ℕ) + 1) : K)) = 0 := by
      rw [Finset.mul_sum]
      calc
        ∑ i : Fin n, (n.choose ((j : ℕ) + 1) : K) *
            (b i * (TauCeti.krawtchouk 2 n ((i : ℕ) + 1) ((j : ℕ) + 1) : K))
          = ∑ i : Fin n, a i * (TauCeti.krawtchouk 2 n ((j : ℕ) + 1) ((i : ℕ) + 1) : K) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hi_ne : (n.choose ((i : ℕ) + 1) : K) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
              have hr := congrArg (Int.cast (R := K))
                (tauCeti_two_reciprocity (n := n) (j := (j : ℕ) + 1) (i := (i : ℕ) + 1)
                  (by omega) (by omega))
              push_cast at hr
              calc
                (n.choose ((j : ℕ) + 1) : K) *
                    (a i / (n.choose ((i : ℕ) + 1) : K) *
                      (TauCeti.krawtchouk 2 n ((i : ℕ) + 1) ((j : ℕ) + 1) : K))
                  = (a i / (n.choose ((i : ℕ) + 1) : K)) *
                      ((n.choose ((j : ℕ) + 1) : K) *
                        (TauCeti.krawtchouk 2 n ((i : ℕ) + 1) ((j : ℕ) + 1) : K)) := by ring
                _ = (a i / (n.choose ((i : ℕ) + 1) : K)) *
                      ((n.choose ((i : ℕ) + 1) : K) *
                        (TauCeti.krawtchouk 2 n ((j : ℕ) + 1) ((i : ℕ) + 1) : K)) := by rw [← hr]
                _ = a i * (TauCeti.krawtchouk 2 n ((j : ℕ) + 1) ((i : ℕ) + 1) : K) := by
                      field_simp [hi_ne]
        _ = 0 := ha j
    exact (mul_eq_zero.mp hmul).resolve_left hc_ne
  have hb0 := eq_zero_of_sum_tauCeti_two_dropZero_eq_zero hb
  ext i
  have hi_ne : (n.choose ((i : ℕ) + 1) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  exact (div_eq_zero_iff.mp (congrFun hb0 i)).resolve_right hi_ne

/-- `LinearIndependent` formulation of `Krawtchouk.eq_zero_of_sum_tauCeti_two_dropZero_eq_zero`. -/
theorem linearIndependent_tauCeti_two_dropZero (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    LinearIndependent K
      (fun j i : Fin n ↦ (TauCeti.krawtchouk 2 n ((j : ℕ) + 1) ((i : ℕ) + 1) : K)) := by
  rw [Fintype.linearIndependent_iff]
  intro b hb j
  have hb0 := eq_zero_of_sum_tauCeti_two_dropZero_eq_zero fun i ↦ by
    have h := congrFun hb i
    simpa [Finset.sum_apply, smul_eq_mul] using h
  exact congrFun hb0 j

private lemma sum_fin_eq_zero_add_one {K : Type*} [AddCommMonoid K] {n : ℕ} (hn : 2 ≤ n)
    (f : Fin (n + 1) → K) (hf : ∀ i : Fin (n + 1), 2 ≤ (i : ℕ) → f i = 0) :
    ∑ i : Fin (n + 1), f i = f 0 + f ⟨1, by omega⟩ := by
  have hsub : ({0, (⟨1, by omega⟩ : Fin (n + 1))} : Finset (Fin (n + 1))) ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)]
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact hf i (by
      have h0 : (i : ℕ) ≠ 0 := fun h ↦ hi.1 (Fin.ext h)
      have h1 : (i : ℕ) ≠ 1 := fun h ↦ hi.2 (Fin.ext h)
      omega)

private lemma sum_fin_eq_zero_add_last {K : Type*} [AddCommMonoid K] {n : ℕ} (hn : 2 ≤ n)
    (f : Fin (n + 1) → K)
    (hf : ∀ i : Fin (n + 1), 1 ≤ (i : ℕ) → (i : ℕ) ≤ n - 1 → f i = 0) :
    ∑ i : Fin (n + 1), f i = f 0 + f ⟨n, Nat.lt_succ_self n⟩ := by
  have hsub : ({0, (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1))} : Finset (Fin (n + 1))) ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this; omega)]
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact hf i
      (by have h0 : (i : ℕ) ≠ 0 := fun h ↦ hi.1 (Fin.ext h); omega)
      (by have hn' : (i : ℕ) ≠ n := fun h ↦ hi.2 (Fin.ext h); have := i.isLt; omega)

/-- Deleted `(n - 1) × (n - 1)` Krawtchouk row linear independence (`d = 2` dual / `K_j^{(2)}`):
for `2 ≤ n`, if `\sum_{j=1}^{n-1} b_j K_j(i; n) = 0` for all `2 ≤ i ≤ n`, then `b = 0`. -/
theorem eq_zero_of_sum_tauCeti_two_dropZeroOne_eq_zero {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 2 ≤ n) {b : Fin (n - 1) → K}
    (hb : ∀ i : Fin (n - 1),
      (∑ j : Fin (n - 1), b j * (TauCeti.krawtchouk 2 n ((j : ℕ) + 1) ((i : ℕ) + 2) : K)) = 0) :
    b = 0 := by
  let bFull : Fin (n + 1) → K := fun j ↦
    if h1 : 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ n - 1 then b ⟨(j : ℕ) - 1, by omega⟩ else 0
  let v : Fin (n + 1) → K := fun i ↦
    ∑ j : Fin (n + 1), bFull j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : K)
  have hv_ge2 (i : Fin (n + 1)) (hi2 : 2 ≤ (i : ℕ)) : v i = 0 := by
    let idx : Fin (n - 1) := ⟨(i : ℕ) - 2, by omega⟩
    have hidx : (idx : ℕ) + 2 = (i : ℕ) := by dsimp [idx]; omega
    let f : ℕ → K := fun j ↦
      if h1 : 1 ≤ j ∧ j ≤ n - 1 then
        b ⟨j - 1, by omega⟩ * (TauCeti.krawtchouk 2 n j ((idx : ℕ) + 2) : K)
      else 0
    calc
      v i = ∑ j : Fin (n + 1), bFull j * (TauCeti.krawtchouk 2 n (j : ℕ) ((idx : ℕ) + 2) : K) := by
          simp [v, hidx]
      _ = ∑ j : Fin (n + 1), f (j : ℕ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases h1 : 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ n - 1
          · simp [bFull, f, h1]
          · simp [bFull, f, h1]
      _ = ∑ j ∈ Finset.range (n + 1), f j := Fin.sum_univ_eq_sum_range f (n + 1)
      _ = ∑ j ∈ Finset.range (n - 1), f (j + 1) := by
          rw [show n + 1 = ((n - 1) + 1) + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ']
          have hlast : f (n - 1 + 1) = 0 := by
            simp [f, show ¬ (n - 1 + 1 ≤ n - 1) by omega]
          have hzero : f 0 = 0 := by simp [f]
          rw [hlast, add_zero, hzero, add_zero]
      _ = ∑ j : Fin (n - 1), f ((j : ℕ) + 1) :=
          (Fin.sum_univ_eq_sum_range (fun j ↦ f (j + 1)) (n - 1)).symm
      _ = ∑ j : Fin (n - 1),
            b j * (TauCeti.krawtchouk 2 n ((j : ℕ) + 1) ((idx : ℕ) + 2) : K) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hr : 1 ≤ (j : ℕ) + 1 ∧ (j : ℕ) + 1 ≤ n - 1 := ⟨Nat.succ_pos _, by omega⟩
          simp [f, hr]
      _ = 0 := hb idx
  have hv_orth (k : Fin (n + 1)) :
      ∑ i : Fin (n + 1), (n.choose (i : ℕ) : K) * v i *
          (TauCeti.krawtchouk 2 n (k : ℕ) (i : ℕ) : K) =
        (2 : K) ^ n * (n.choose (k : ℕ) : K) * bFull k := by
    simp_rw [v, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm (m : Fin (n + 1)) :
        ∑ i : Fin (n + 1), (n.choose (i : ℕ) : K) *
            (bFull m * (TauCeti.krawtchouk 2 n (m : ℕ) (i : ℕ) : K)) *
            (TauCeti.krawtchouk 2 n (k : ℕ) (i : ℕ) : K) =
          if m = k then (2 : K) ^ n * (n.choose (k : ℕ) : K) * bFull k else 0 := by
      have hpull :
          ∑ i : Fin (n + 1), (n.choose (i : ℕ) : K) *
              (bFull m * (TauCeti.krawtchouk 2 n (m : ℕ) (i : ℕ) : K)) *
              (TauCeti.krawtchouk 2 n (k : ℕ) (i : ℕ) : K) =
            bFull m * ∑ i : Fin (n + 1), (n.choose (i : ℕ) : K) *
              (TauCeti.krawtchouk 2 n (m : ℕ) (i : ℕ) : K) *
              (TauCeti.krawtchouk 2 n (k : ℕ) (i : ℕ) : K) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hpull, tauCeti_two_orthogonality_fin n m k]
      by_cases hmk : m = k
      · subst hmk
        simp only [↓reduceIte]
        ring
      · simp [hmk]
    simp [hterm]
  have hcollapse (k : Fin (n + 1)) :
      (n.choose (k : ℕ) : K) * v 0 +
          (n : K) * v ⟨1, by omega⟩ * (TauCeti.krawtchouk 2 n (k : ℕ) 1 : K) =
        (2 : K) ^ n * (n.choose (k : ℕ) : K) * bFull k := by
    have hsum := sum_fin_eq_zero_add_one hn
      (fun i ↦ (n.choose (i : ℕ) : K) * v i * (TauCeti.krawtchouk 2 n (k : ℕ) (i : ℕ) : K))
      fun i hi2 ↦ by rw [hv_ge2 i hi2, mul_zero, zero_mul]
    rw [← hv_orth k, hsum]
    simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_one_right,
      tauCeti_two_eval_zero, Int.cast_natCast]
    ring
  have heq0 : v 0 + (n : K) * v ⟨1, by omega⟩ = 0 := by
    have h := hcollapse 0
    have hbf : bFull 0 = 0 := by simp [bFull]
    simpa [hbf, tauCeti_two_zero] using h
  have heqn : v 0 - (n : K) * v ⟨1, by omega⟩ = 0 := by
    have h := hcollapse ⟨n, Nat.lt_succ_self n⟩
    have hbf : bFull ⟨n, Nat.lt_succ_self n⟩ = 0 := by
      simp [bFull, show ¬ n ≤ n - 1 by omega]
    have hkn : TauCeti.krawtchouk 2 n n 1 = -1 := by
      simpa using tauCeti_two_self_top (n := n) (i := 1) (by omega)
    simp only [Nat.choose_self, Nat.cast_one, one_mul, hkn, Int.cast_neg, Int.cast_one,
      mul_neg_one, hbf, mul_zero] at h
    linear_combination h
  have hv0 : v 0 = 0 := by
    have h2 : (2 : K) * v 0 = 0 := by linear_combination heq0 + heqn
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hv1 : v ⟨1, by omega⟩ = 0 := by
    have h' : (n : K) * v ⟨1, by omega⟩ = 0 := by linear_combination heq0 - hv0
    exact (mul_eq_zero.mp h').resolve_left hnK
  have hv_all (i : Fin (n + 1)) : v i = 0 := by
    by_cases hi0 : (i : ℕ) = 0
    · rw [show i = 0 from Fin.ext hi0]
      exact hv0
    · by_cases hi1 : (i : ℕ) = 1
      · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1]
        exact hv1
      · exact hv_ge2 i (by omega)
  ext j
  have hk := hv_orth ⟨(j : ℕ) + 1, by omega⟩
  have hsum0 :
      ∑ i : Fin (n + 1), (n.choose (i : ℕ) : K) * v i *
          (TauCeti.krawtchouk 2 n (((⟨(j : ℕ) + 1, by omega⟩ : Fin (n + 1)) : ℕ)) (i : ℕ) : K) =
        0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hv_all i, mul_zero, zero_mul]
  rw [hsum0] at hk
  have hj_range : 1 ≤ (j : ℕ) + 1 ∧ (j : ℕ) + 1 ≤ n - 1 := ⟨Nat.succ_pos _, by omega⟩
  have hbf : bFull ⟨(j : ℕ) + 1, by omega⟩ = b j := by simp [bFull, hj_range]
  rw [hbf] at hk
  have hprod : (2 : K) ^ n * (n.choose ((j : ℕ) + 1) : K) ≠ 0 :=
    mul_ne_zero (pow_ne_zero n (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
  exact (mul_eq_zero.mp hk.symm).resolve_left hprod

/-- Argument-slot version of `d = 2` deleted Krawtchouk linear independence (`d = 2` dual
columns): for `2 ≤ n`, if `\sum_{i=2}^n a_i K_j(i; n) = 0` for all `1 ≤ j ≤ n - 1`, then
`a = 0`. -/
theorem eq_zero_of_sum_tauCeti_two_arg_dropZeroOne_eq_zero {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 2 ≤ n) {a : Fin (n - 1) → K}
    (ha : ∀ j : Fin (n - 1),
      (∑ i : Fin (n - 1), a i * (TauCeti.krawtchouk 2 n ((j : ℕ) + 1) ((i : ℕ) + 2) : K)) = 0) :
    a = 0 := by
  let aFull : Fin (n + 1) → K := fun i ↦
    if hi : 2 ≤ (i : ℕ) then a ⟨(i : ℕ) - 2, by omega⟩ else 0
  let w : Fin (n + 1) → K := fun j ↦
    ∑ i : Fin (n + 1), aFull i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : K)
  have hw_mid (j : Fin (n + 1)) (hj1 : 1 ≤ (j : ℕ)) (hjn : (j : ℕ) ≤ n - 1) : w j = 0 := by
    let idx : Fin (n - 1) := ⟨(j : ℕ) - 1, by omega⟩
    have hidx : (idx : ℕ) + 1 = (j : ℕ) := by dsimp [idx]; omega
    let f : ℕ → K := fun i ↦
      if hi : 2 ≤ i ∧ i ≤ n then
        a ⟨i - 2, by omega⟩ * (TauCeti.krawtchouk 2 n ((idx : ℕ) + 1) i : K)
      else 0
    calc
      w j = ∑ i : Fin (n + 1), aFull i *
            (TauCeti.krawtchouk 2 n ((idx : ℕ) + 1) (i : ℕ) : K) := by
          simp [w, hidx]
      _ = ∑ i : Fin (n + 1), f (i : ℕ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hin : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
          by_cases hi : 2 ≤ (i : ℕ)
          · simp [aFull, f, hi, hin]
          · simp [aFull, f, hi]
      _ = ∑ i ∈ Finset.range (n + 1), f i := Fin.sum_univ_eq_sum_range f (n + 1)
      _ = ∑ i ∈ Finset.range (n - 1), f (i + 2) := by
          rw [show n + 1 = ((n - 1) + 1) + 1 by omega, Finset.sum_range_succ',
            Finset.sum_range_succ']
          have h0 : f 0 = 0 := by simp [f]
          have h1 : f (0 + 1) = 0 := by simp [f]
          rw [h1, h0, add_zero, add_zero]
      _ = ∑ i : Fin (n - 1), f ((i : ℕ) + 2) :=
          (Fin.sum_univ_eq_sum_range (fun i ↦ f (i + 2)) (n - 1)).symm
      _ = ∑ i : Fin (n - 1),
            a i * (TauCeti.krawtchouk 2 n ((idx : ℕ) + 1) ((i : ℕ) + 2) : K) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hr : 2 ≤ (i : ℕ) + 2 ∧ (i : ℕ) + 2 ≤ n := by omega
          simp [f, hr]
      _ = 0 := ha idx
  have hw_orth (i : Fin (n + 1)) :
      ∑ j : Fin (n + 1), w j * (TauCeti.krawtchouk 2 n (i : ℕ) (j : ℕ) : K) =
        (2 : K) ^ n * aFull i := by
    simp_rw [w, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm (m : Fin (n + 1)) :
        ∑ j : Fin (n + 1),
            aFull m * (TauCeti.krawtchouk 2 n (j : ℕ) (m : ℕ) : K) *
              (TauCeti.krawtchouk 2 n (i : ℕ) (j : ℕ) : K) =
          if i = m then (2 : K) ^ n * aFull m else 0 := by
      have hpull :
          ∑ j : Fin (n + 1),
              aFull m * (TauCeti.krawtchouk 2 n (j : ℕ) (m : ℕ) : K) *
                (TauCeti.krawtchouk 2 n (i : ℕ) (j : ℕ) : K) =
            aFull m * ∑ j ∈ Finset.range (n + 1),
              (TauCeti.krawtchouk 2 n (i : ℕ) j : K) *
                (TauCeti.krawtchouk 2 n j (m : ℕ) : K) := by
        calc
          ∑ j : Fin (n + 1),
              aFull m * (TauCeti.krawtchouk 2 n (j : ℕ) (m : ℕ) : K) *
                (TauCeti.krawtchouk 2 n (i : ℕ) (j : ℕ) : K)
            = aFull m * ∑ j : Fin (n + 1),
                (TauCeti.krawtchouk 2 n (i : ℕ) (j : ℕ) : K) *
                  (TauCeti.krawtchouk 2 n (j : ℕ) (m : ℕ) : K) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = aFull m * ∑ j ∈ Finset.range (n + 1),
                (TauCeti.krawtchouk 2 n (i : ℕ) j : K) *
                  (TauCeti.krawtchouk 2 n j (m : ℕ) : K) := by
                rw [Fin.sum_univ_eq_sum_range (fun j ↦ (TauCeti.krawtchouk 2 n (i : ℕ) j : K) *
                  (TauCeti.krawtchouk 2 n j (m : ℕ) : K)) (n + 1)]
      have hid := congrArg (Int.cast (R := K))
        (sum_tauCeti_two_mul_tauCeti_two (n := n) (Nat.lt_succ_iff.mp i.isLt)
          (Nat.lt_succ_iff.mp m.isLt))
      push_cast at hid
      rw [hpull, hid]
      by_cases him : i = m
      · subst him
        simp only [↓reduceIte]
        ring
      · have hne : (i : ℕ) ≠ (m : ℕ) := Fin.val_ne_of_ne him
        simp [him, hne]
    simp [hterm]
  have hcollapse (i : Fin (n + 1)) :
      w 0 * (TauCeti.krawtchouk 2 n (i : ℕ) 0 : K) +
          w ⟨n, Nat.lt_succ_self n⟩ * (TauCeti.krawtchouk 2 n (i : ℕ) n : K) =
        (2 : K) ^ n * aFull i := by
    have hsum := sum_fin_eq_zero_add_last hn
      (fun j ↦ w j * (TauCeti.krawtchouk 2 n (i : ℕ) (j : ℕ) : K))
      fun j hj1 hjn ↦ by rw [hw_mid j hj1 hjn, zero_mul]
    rw [← hw_orth i, hsum]
    simp only [Fin.val_zero]
  have heq0 : w 0 + w ⟨n, Nat.lt_succ_self n⟩ = 0 := by
    have h := hcollapse 0
    have ha0 : aFull 0 = 0 := by simp [aFull]
    simp only [Fin.val_zero, tauCeti_two_zero, Int.cast_one, mul_one, ha0, mul_zero] at h
    exact h
  have heq1 : (n : K) * w 0 - (n : K) * w ⟨n, Nat.lt_succ_self n⟩ = 0 := by
    have h := hcollapse ⟨1, by omega⟩
    have ha1 : aFull ⟨1, by omega⟩ = 0 := by simp [aFull]
    have h1n : TauCeti.krawtchouk 2 n 1 n = -(n : ℤ) := by
      have ht := tauCeti_two_one (n := n) (i := n) le_rfl
      omega
    simp only [tauCeti_two_eval_zero, Nat.choose_one_right, h1n, Int.cast_natCast, Int.cast_neg,
      ha1, mul_zero] at h
    linear_combination h
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw_sub : w 0 - w ⟨n, Nat.lt_succ_self n⟩ = 0 := by
    have h : (n : K) * (w 0 - w ⟨n, Nat.lt_succ_self n⟩) = 0 := by linear_combination heq1
    exact (mul_eq_zero.mp h).resolve_left hnK
  have hw0 : w 0 = 0 := by
    have h2 : (2 : K) * w 0 = 0 := by linear_combination heq0 + hw_sub
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hwn : w ⟨n, Nat.lt_succ_self n⟩ = 0 := by linear_combination heq0 - hw0
  have hw_all (j : Fin (n + 1)) : w j = 0 := by
    by_cases hj0 : (j : ℕ) = 0
    · rw [show j = 0 from Fin.ext hj0]
      exact hw0
    · by_cases hjn : (j : ℕ) = n
      · rw [show j = ⟨n, Nat.lt_succ_self n⟩ from Fin.ext hjn]
        exact hwn
      · exact hw_mid j (by omega) (by have := j.isLt; omega)
  ext i
  have h := hw_orth ⟨(i : ℕ) + 2, by omega⟩
  have hsum0 :
      ∑ j : Fin (n + 1), w j *
          (TauCeti.krawtchouk 2 n (((⟨(i : ℕ) + 2, by omega⟩ : Fin (n + 1)) : ℕ)) (j : ℕ) : K) =
        0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hw_all j, zero_mul]
  rw [hsum0] at h
  have haf : aFull ⟨(i : ℕ) + 2, by omega⟩ = a i := by
    simp [aFull]
  rw [haf] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero n (by norm_num))

/-- `LinearIndependent` formulation of
`Krawtchouk.eq_zero_of_sum_tauCeti_two_dropZeroOne_eq_zero`. -/
theorem linearIndependent_tauCeti_two_dropZeroOne (K : Type*) [Field K] [CharZero K]
    {n : ℕ} (hn : 2 ≤ n) :
    LinearIndependent K
      (fun j i : Fin (n - 1) ↦ (TauCeti.krawtchouk 2 n ((j : ℕ) + 1) ((i : ℕ) + 2) : K)) := by
  rw [Fintype.linearIndependent_iff]
  intro b hb j
  have hb0 := eq_zero_of_sum_tauCeti_two_dropZeroOne_eq_zero hn fun i ↦ by
    have h := congrFun hb i
    simpa [Finset.sum_apply, smul_eq_mul] using h
  exact congrFun hb0 j

end SubmatrixIndependence

/-! ### Explicit `[Nontrivial]` Positive and Sharpness Witnesses -/

section ConcreteWitnesses

/-- Concrete positive witnesses on `[Nontrivial]` rings `ℤ` and `ℚ` for binary reciprocity,
involution `K^2 = 2^n I`, extension identity, and `d = 1, 2` row linear independence. -/
theorem exists_tauCeti_two_binary_witnesses :
    ((4 : ℕ).choose 1 : ℤ) * TauCeti.krawtchouk 2 4 2 1 =
        ((4 : ℕ).choose 2 : ℤ) * TauCeti.krawtchouk 2 4 1 2 ∧
      matrix (1 : ℚ) 1 1 3 * matrix (1 : ℚ) 1 1 3 = (2 : ℚ) ^ 3 • 1 ∧
      TauCeti.krawtchouk 2 4 2 2 =
        TauCeti.krawtchouk 2 3 2 1 + TauCeti.krawtchouk 2 3 2 1 ∧
      LinearIndependent ℚ
        (fun j i : Fin 2 ↦ (TauCeti.krawtchouk 2 3 ((j : ℕ) + 1) ((i : ℕ) + 2) : ℚ)) := by
  refine ⟨tauCeti_two_reciprocity (n := 4) (j := 2) (i := 1) (by omega) (by omega),
    matrix_one_one_one_sq (R := ℚ) 3, ?_,
    linearIndependent_tauCeti_two_dropZeroOne ℚ (n := 3) (by omega)⟩
  have hext := tauCeti_two_extension (n := 3) (j := 2) (i := 1) (by omega) (by omega) (by omega)
  simpa using hext

/-- Sharpness witnesses for Dumer–Kapralova (`Krawtchouk.abs_tauCeti_two_le_abs_eval_one`):
1. When `2j = n` (`n = 4, j = 2, i = 2`), `|K_2(2; 4)| = 2 > 0 = |K_2(1; 4)|`.
2. At the boundary `i = 0` (`n = 3, j = 1`), `|K_1(0; 3)| = 3 > 1 = |K_1(1; 3)|`. -/
theorem exists_tauCeti_two_dumer_kapralova_sharpness :
    |TauCeti.krawtchouk 2 4 2 1| < |TauCeti.krawtchouk 2 4 2 2| ∧
      |TauCeti.krawtchouk 2 3 1 1| < |TauCeti.krawtchouk 2 3 1 0| := by
  simp only [TauCeti.krawtchouk_def, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

end ConcreteWitnesses

end Krawtchouk

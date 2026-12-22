module

public import PaperLib.NumberTheory.QuadraticForm.TernaryIntegral.Basic

import PaperLib.NumberTheory.QuadraticForm.TernaryDiagonal.Dickson
import PaperLib.NumberTheory.QuadraticForm.ThreeSquares.GaussLegendre
import PaperLib.NumberTheory.QuadraticForm.ThreeSquares.Reduction
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.SumFourSquares

/-!
# Universal Mixed Sums and Binary Quadratic Norm Sums

This module proves unconditional universality theorems for mixed sums of triangular numbers and
squares, quaternary diagonal forms $x^2 + y^2 + z^2 + c w^2$ ($c \in \{5, 6\}$), sums of three
binary norms $a^2 + ab + k b^2$ ($0 \le k \le 7$), and sums of two imaginary quadratic norms for
$d \in \{1, 2, 3, 7, 11\}$.

The $d \in \{7, 11\}$ universality results combine Cayley–Dickson multiplicativity on binary norm
sums, Hermite ternary reduction for positive-definite integral ternary quadratic forms of
discriminant $\le 13$, exact classification and parity representations at discriminants $7$ and
$11$, and bordered ternary forms constructed via Dirichlet's theorem on primes in arithmetic
progressions and Jacobi reciprocity.

## Main declarations

- `Nat.exists_two_mul_triangular_add_sq_add_sq`,
  `Nat.exists_two_mul_triangular_add_two_mul_triangular_add_sq`,
  `Nat.exists_two_mul_sq_add_add_three_mul_sq_add_add_three_mul_sq_add`,
  `Nat.exists_sum_three_sq_add_five_mul_sq`, `Nat.exists_sum_three_sq_add_six_mul_sq`:
  universal mixed sums of triangular numbers and squares and universal diagonal forms
  $\langle 1, 1, 1, 5 \rangle$ and $\langle 1, 1, 1, 6 \rangle$.
- `Nat.exists_sum_three_quadNorm_of_le_seven`:
  every $n \in \mathbb{N}$ is a sum of three values of $a^2 + a b + k b^2$ for $k \le 7$.
- `Nat.exists_sum_two_norm_neg_one`, `Nat.exists_sum_two_norm_neg_two`,
  `Nat.exists_sum_two_norm_neg_three`:
  universal sums of two imaginary quadratic norms for $d \in \{1, 2, 3\}$.
- `Int.exists_sum_two_quadNorm_mul`:
  Cayley–Dickson multiplicativity of sums of two values of $a^2 + a b + k b^2$.
- `TernaryIntegral.TernaryForm.exists_eval_eq_one_of_discriminant_le_thirteen`,
  `TernaryIntegral.TernaryForm.exists_sum_two_norm_neg_seven_of_discriminant_eq_seven`,
  `TernaryIntegral.TernaryForm.exists_sum_two_norm_neg_eleven_of_discriminant_eq_eleven`:
  Hermite minimum theorem for positive-definite integral ternary forms of discriminant $\le 13$ and
  representation of all values of discriminant-$7$ and discriminant-$11$ forms by sums of two
  norms of discriminants $-7$ and $-11$.
- `Nat.exists_sum_two_norm_neg_seven`, `Nat.exists_sum_two_norm_neg_eleven`:
  universal sums of two binary norms of discriminants $-7$ and $-11$.

## References

* Jingbo Liu, *$g$-invariant on unary Hermitian lattices over imaginary quadratic fields with
  class number $2$ or $3$*, arXiv:2111.10825 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

section UniversalMixedSums

namespace Nat

/-- Every natural number $n$ is representable as $x^2 + x + y^2 + z^2 = n$ with
$x, y, z \in \mathbb{Z}$. -/
theorem exists_two_mul_triangular_add_sq_add_sq (n : ℕ) :
    ∃ x y z : ℤ, x ^ 2 + x + y ^ 2 + z ^ 2 = (n : ℤ) := by
  obtain ⟨a, b, c, habc_raw⟩ :=
    (isSumThreeSquares_iff_int (4 * n + 1)).mp (isSumThreeSquares_of_mod_four_eq_one (by omega))
  have habc : a ^ 2 + b ^ 2 + c ^ 2 = 4 * (n : ℤ) + 1 := by push_cast at habc_raw; linarith
  have ha4 := Int.sq_emod_four a; have hb4 := Int.sq_emod_four b; have hc4 := Int.sq_emod_four c
  suffices hperm : ∃ u v w : ℤ, u % 2 = 1 ∧ v % 2 = 0 ∧ w % 2 = 0 ∧
      u ^ 2 + v ^ 2 + w ^ 2 = 4 * (n : ℤ) + 1 by
    obtain ⟨u, v, w, hu, hv, hw, huvw⟩ := hperm
    refine ⟨(u - 1) / 2, v / 2, w / 2, ?_⟩
    rw [show u = 2 * ((u - 1) / 2) + 1 by omega, show v = 2 * (v / 2) by omega,
      show w = 2 * (w / 2) by omega] at huvw
    linarith [huvw, show (2 * ((u - 1) / 2) + 1) ^ 2 + (2 * (v / 2)) ^ 2 + (2 * (w / 2)) ^ 2 =
      4 * (((u - 1) / 2) ^ 2 + (u - 1) / 2 + (v / 2) ^ 2 + (w / 2) ^ 2) + 1 by ring]
  rcases Int.emod_two_eq_zero_or_one a with ha | ha
  · rcases Int.emod_two_eq_zero_or_one b with hb | hb
    · exact ⟨c, a, b, by omega, ha, hb, by linarith⟩
    · exact ⟨b, a, c, hb, ha, by omega, by linarith⟩
  · exact ⟨a, b, c, ha, by omega, by omega, habc⟩

/-- Every natural number $n$ is representable as $x^2 + x + y^2 + y + z^2 = n$ with
$x, y, z \in \mathbb{Z}$. -/
theorem exists_two_mul_triangular_add_two_mul_triangular_add_sq (n : ℕ) :
    ∃ x y z : ℤ, x ^ 2 + x + y ^ 2 + y + z ^ 2 = (n : ℤ) := by
  obtain ⟨a, b, c, habc_raw⟩ :=
    (isSumThreeSquares_iff_int (4 * n + 2)).mp (isSumThreeSquares_of_mod_four_eq_two (by omega))
  have habc : a ^ 2 + b ^ 2 + c ^ 2 = 4 * (n : ℤ) + 2 := by push_cast at habc_raw; linarith
  have ha4 := Int.sq_emod_four a; have hb4 := Int.sq_emod_four b; have hc4 := Int.sq_emod_four c
  suffices hperm : ∃ u v w : ℤ, u % 2 = 1 ∧ v % 2 = 1 ∧ w % 2 = 0 ∧
      u ^ 2 + v ^ 2 + w ^ 2 = 4 * (n : ℤ) + 2 by
    obtain ⟨u, v, w, hu, hv, hw, huvw⟩ := hperm
    refine ⟨(u - 1) / 2, (v - 1) / 2, w / 2, ?_⟩
    rw [show u = 2 * ((u - 1) / 2) + 1 by omega, show v = 2 * ((v - 1) / 2) + 1 by omega,
      show w = 2 * (w / 2) by omega] at huvw
    linarith [huvw, show (2 * ((u - 1) / 2) + 1) ^ 2 + (2 * ((v - 1) / 2) + 1) ^ 2 +
      (2 * (w / 2)) ^ 2 =
      4 * (((u - 1) / 2) ^ 2 + (u - 1) / 2 + ((v - 1) / 2) ^ 2 + (v - 1) / 2 + (w / 2) ^ 2) + 2
      by ring]
  rcases Int.emod_two_eq_zero_or_one a with ha | ha
  · exact ⟨b, c, a, by omega, by omega, ha, by linarith⟩
  · rcases Int.emod_two_eq_zero_or_one b with hb | hb
    · exact ⟨a, c, b, ha, by omega, hb, by linarith⟩
    · exact ⟨a, b, c, ha, hb, by omega, habc⟩

private lemma sq_emod_eight_int (x : ℤ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  have h : ((x.natAbs ^ 2 : ℕ) : ℤ) = x ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
  rcases Nat.sq_emod_eight_mem x.natAbs with h8 | h8 | h8 <;> omega

private lemma sq_emod_three_int (x : ℤ) : x ^ 2 % 3 = 0 ∨ x ^ 2 % 3 = 1 := by
  rw [sq, Int.mul_emod]
  have := Int.emod_nonneg x (by decide : (3 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 3)
  interval_cases x % 3 <;> decide

private lemma exists_sign_emod_six_eq_one {t : ℤ} (h2 : t % 2 = 1) (h3 : t % 3 ≠ 0) :
    ∃ t' : ℤ, t' ^ 2 = t ^ 2 ∧ t' % 6 = 1 := by
  have h6 : t % 6 = 1 ∨ t % 6 = 5 := by omega
  rcases h6 with h | h
  · exact ⟨t, rfl, h⟩
  · exact ⟨-t, by ring, by omega⟩

/-- Every natural number $n$ is representable as $2 x^2 + x + 3 y^2 + y + 3 z^2 + z = n$ with
$x, y, z \in \mathbb{Z}$. -/
theorem exists_two_mul_sq_add_add_three_mul_sq_add_add_three_mul_sq_add (n : ℕ) :
    ∃ x y z : ℤ, 2 * x ^ 2 + x + 3 * y ^ 2 + y + 3 * z ^ 2 + z = (n : ℤ) := by
  have hrep : IsDiagTernaryRepr 1 1 3 (24 * n + 7) := by
    by_contra hnot
    have hmem : 24 * n + 7 ∈ diagTernaryExceptionalSet 1 1 3 := hnot
    rw [diagTernaryExceptionalSet_one_one_three, Set.mem_ofPred_eq] at hmem
    obtain ⟨k, l, hk⟩ := hmem
    have h3 : (24 * n + 7) % 3 = 0 := by
      rw [hk, show 9 ^ k * (9 * l + 6) = 3 * (9 ^ k * (3 * l + 2)) by ring, Nat.mul_mod_right]
    omega
  obtain ⟨X, Y, w, hXYw_raw⟩ := (isDiagTernaryRepr_iff 1 1 3 (24 * n + 7)).mp hrep
  have hXYw : X ^ 2 + Y ^ 2 + 3 * w ^ 2 = 24 * (n : ℤ) + 7 := by push_cast at hXYw_raw; linarith
  have hX4 := Int.sq_emod_four X; have hY4 := Int.sq_emod_four Y; have hw4 := Int.sq_emod_four w
  have hw_odd : Odd w := Int.odd_iff.mpr (by omega)
  have hw8 : w ^ 2 % 8 = 1 := Int.odd_sq_emod_eight hw_odd
  have hX8 := sq_emod_eight_int X; have hY8 := sq_emod_eight_int Y
  obtain ⟨X₁, rfl⟩ := Int.dvd_of_emod_eq_zero (by omega : X % 2 = 0)
  obtain ⟨Y₁, rfl⟩ := Int.dvd_of_emod_eq_zero (by omega : Y % 2 = 0)
  have hXY₁ : 4 * (X₁ ^ 2 + Y₁ ^ 2) + 3 * w ^ 2 = 24 * (n : ℤ) + 7 := by
    linarith [hXYw, show (2 * X₁) ^ 2 + (2 * Y₁) ^ 2 = 4 * (X₁ ^ 2 + Y₁ ^ 2) by ring]
  have hX₁2 := Int.sq_emod_two X₁; have hY₁2 := Int.sq_emod_two Y₁
  have hpar : (X₁ ^ 2 + Y₁ ^ 2) % 2 = 1 := by omega
  set u := X₁ + Y₁; set v := X₁ - Y₁
  have huv_eq : 2 * u ^ 2 + 2 * v ^ 2 + 3 * w ^ 2 = 24 * (n : ℤ) + 7 := by
    linarith [hXY₁, show 2 * (X₁ + Y₁) ^ 2 + 2 * (X₁ - Y₁) ^ 2 = 4 * (X₁ ^ 2 + Y₁ ^ 2) by ring]
  have hu_odd : u % 2 = 1 := by dsimp only [u]; omega
  have hv_odd : v % 2 = 1 := by dsimp only [v]; omega
  have hu3_sq := sq_emod_three_int u; have hv3_sq := sq_emod_three_int v
  have h3_ne : ∀ t : ℤ, t ^ 2 % 3 = 1 → t % 3 ≠ 0 := fun t ht h0 ↦ by
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero h0
    have : t ^ 2 = 9 * q ^ 2 := by rw [hq]; ring
    omega
  set w' := if w % 4 = 1 then w else -w
  have hw'_sq : w' ^ 2 = w ^ 2 := by dsimp only [w']; split_ifs <;> ring
  have hw'4 : w' % 4 = 1 := by
    dsimp only [w']; have hw2 : w % 2 = 1 := Int.odd_iff.mp hw_odd; split_ifs <;> omega
  obtain ⟨u', hu'_sq, hu'6⟩ := exists_sign_emod_six_eq_one hu_odd (h3_ne u (by omega))
  obtain ⟨v', hv'_sq, hv'6⟩ := exists_sign_emod_six_eq_one hv_odd (h3_ne v (by omega))
  refine ⟨(w' - 1) / 4, (u' - 1) / 6, (v' - 1) / 6, ?_⟩
  have hid : 24 * (2 * ((w' - 1) / 4) ^ 2 + (w' - 1) / 4 + 3 * ((u' - 1) / 6) ^ 2 + (u' - 1) / 6 +
      3 * ((v' - 1) / 6) ^ 2 + (v' - 1) / 6) + 7 =
      3 * (4 * ((w' - 1) / 4) + 1) ^ 2 + 2 * (6 * ((u' - 1) / 6) + 1) ^ 2 +
      2 * (6 * ((v' - 1) / 6) + 1) ^ 2 := by ring
  rw [show 4 * ((w' - 1) / 4) + 1 = w' by omega, show 6 * ((u' - 1) / 6) + 1 = u' by omega,
    show 6 * ((v' - 1) / 6) + 1 = v' by omega, hw'_sq, hu'_sq, hv'_sq] at hid
  linarith [hid, huv_eq]

private lemma exists_sum_three_sq_add_mul_sq_of_c {c : ℕ} (hc7 : c ≤ 7)
    (hc_rem : (7 - c) % 4 = 1 ∨ (7 - c) % 4 = 2) (n : ℕ) :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + (c : ℤ) * w ^ 2 = (n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · exact ⟨0, 0, 0, 0, by simp⟩
    · by_cases h4 : 4 ∣ n
      · obtain ⟨m, rfl⟩ := h4; obtain ⟨x, y, z, w, h⟩ := ih m (by omega)
        refine ⟨2 * x, 2 * y, 2 * z, 2 * w, ?_⟩
        push_cast; linarith [h, show (2 * x) ^ 2 + (2 * y) ^ 2 + (2 * z) ^ 2 +
          (c : ℤ) * (2 * w) ^ 2 = 4 * (x ^ 2 + y ^ 2 + z ^ 2 + (c : ℤ) * w ^ 2) by ring]
      · by_cases h7 : n % 8 = 7
        · have hnot : ¬ (n - c).IsThreeSquareExceptional := hc_rem.elim
            (fun _ ↦ not_isThreeSquareExceptional_of_mod_four_eq_one (by omega))
            (fun _ ↦ not_isThreeSquareExceptional_of_mod_four_eq_two (by omega))
          obtain ⟨x, y, z, h⟩ := (isSumThreeSquares_iff_int (n - c)).mp
            (isSumThreeSquares_of_not_isThreeSquareExceptional hnot)
          exact ⟨x, y, z, 1, by linarith [h, show ((n - c : ℕ) : ℤ) = (n : ℤ) - (c : ℤ) by omega]⟩
        · have hnot : ¬ n.IsThreeSquareExceptional := by
            rw [isThreeSquareExceptional_iff_mod_eight_eq_seven h4]; exact h7
          obtain ⟨x, y, z, h⟩ := (isSumThreeSquares_iff_int n).mp
            (isSumThreeSquares_of_not_isThreeSquareExceptional hnot)
          exact ⟨x, y, z, 0, by linarith⟩

/-- Every natural number $n$ is representable by the universal diagonal quaternary form
$x^2 + y^2 + z^2 + 5 w^2 = n$ with $x, y, z, w \in \mathbb{Z}$. -/
theorem exists_sum_three_sq_add_five_mul_sq (n : ℕ) :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + 5 * w ^ 2 = (n : ℤ) := by
  simpa using exists_sum_three_sq_add_mul_sq_of_c (c := 5) (by decide) (Or.inr rfl) n

/-- Every natural number $n$ is representable by the universal diagonal quaternary form
$x^2 + y^2 + z^2 + 6 w^2 = n$ with $x, y, z, w \in \mathbb{Z}$. -/
theorem exists_sum_three_sq_add_six_mul_sq (n : ℕ) :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + 6 * w ^ 2 = (n : ℤ) := by
  simpa using exists_sum_three_sq_add_mul_sq_of_c (c := 6) (by decide) (Or.inl rfl) n

/-- For every $k \in \mathbb{N}$ with $k \le 7$ and every $n \in \mathbb{N}$, $n$ is a sum of
three values of $a^2 + a b + k b^2$ over $\mathbb{Z}$. -/
theorem exists_sum_three_quadNorm_of_le_seven {k : ℕ} (hk : k ≤ 7) (n : ℕ) :
    ∃ a₁ b₁ a₂ b₂ a₃ b₃ : ℤ,
      (a₁ ^ 2 + a₁ * b₁ + (k : ℤ) * b₁ ^ 2) +
        (a₂ ^ 2 + a₂ * b₂ + (k : ℤ) * b₂ ^ 2) +
        (a₃ ^ 2 + a₃ * b₃ + (k : ℤ) * b₃ ^ 2) = (n : ℤ) := by
  by_cases hkn : k ≤ n
  · obtain ⟨x, y, z, h⟩ := exists_two_mul_triangular_add_sq_add_sq (n - k)
    refine ⟨x, 1, y, 0, z, 0, ?_⟩
    have hsub : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := by omega
    linarith [h, hsub]
  · have hnot : ¬ n.IsThreeSquareExceptional := by
      rintro ⟨j, l, rfl⟩
      have h1 : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by decide)
      nlinarith [hk]
    obtain ⟨a₁, a₂, a₃, h⟩ :=
      (isSumThreeSquares_iff_int n).mp (isSumThreeSquares_of_not_isThreeSquareExceptional hnot)
    exact ⟨a₁, 0, a₂, 0, a₃, 0, by simpa using h⟩

/-- Every natural number $n$ is a sum of two norms in $\mathbb{Z}[i]$:
$(a_1^2 + b_1^2) + (a_2^2 + b_2^2) = n$. -/
theorem exists_sum_two_norm_neg_one (n : ℕ) :
    ∃ a₁ b₁ a₂ b₂ : ℤ, (a₁ ^ 2 + b₁ ^ 2) + (a₂ ^ 2 + b₂ ^ 2) = (n : ℤ) := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
  exact ⟨a, b, c, d, by exact_mod_cast (by linarith : (a ^ 2 + b ^ 2) + (c ^ 2 + d ^ 2) = n)⟩

/-- Every natural number $n$ is a sum of two norms in $\mathbb{Z}[\sqrt{-2}]$:
$(a_1^2 + 2 b_1^2) + (a_2^2 + 2 b_2^2) = n$. -/
theorem exists_sum_two_norm_neg_two (n : ℕ) :
    ∃ a₁ b₁ a₂ b₂ : ℤ, (a₁ ^ 2 + 2 * b₁ ^ 2) + (a₂ ^ 2 + 2 * b₂ ^ 2) = (n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · exact ⟨0, 0, 0, 0, by simp⟩
    · by_cases h4 : 4 ∣ n
      · obtain ⟨m, rfl⟩ := h4
        obtain ⟨a₁, b₁, a₂, b₂, h⟩ := ih m (by omega)
        refine ⟨2 * a₁, 2 * b₁, 2 * a₂, 2 * b₂, ?_⟩
        push_cast; linarith [h, show ((2 * a₁) ^ 2 + 2 * (2 * b₁) ^ 2) +
          ((2 * a₂) ^ 2 + 2 * (2 * b₂) ^ 2) =
          4 * ((a₁ ^ 2 + 2 * b₁ ^ 2) + (a₂ ^ 2 + 2 * b₂ ^ 2)) by ring]
      · by_cases h14 : n % 16 = 14
        · have hm_rep : IsDiagTernaryRepr 1 1 2 ((n - 2) / 4) :=
            (isDiagTernaryRepr_one_one_two_iff _).mpr
              (isSumThreeSquares_of_mod_four_eq_two (by omega))
          have hsub_rep : IsDiagTernaryRepr 1 1 2 (n - 2) :=
            (show n - 2 = 2 ^ 2 * ((n - 2) / 4) by omega) ▸ hm_rep.sq_mul 2
          obtain ⟨a₁, a₂, b₁, h⟩ := (isDiagTernaryRepr_iff 1 1 2 (n - 2)).mp hsub_rep
          push_cast at h
          exact ⟨a₁, b₁, a₂, 1, by linarith [h, show ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 by omega]⟩
        · have hnot : ¬ (2 * n).IsThreeSquareExceptional := by
            rintro ⟨k, l, hk⟩
            rcases k with _ | _ | k
            · omega
            · omega
            · exact h4 ⟨2 * (4 ^ k * (8 * l + 7)), by
                have : 4 ^ (k + 1 + 1) * (8 * l + 7) = 16 * (4 ^ k * (8 * l + 7)) := by
                  rw [pow_succ', pow_succ']; ring
                omega⟩
          obtain ⟨a₁, a₂, b₁, h⟩ := (isDiagTernaryRepr_iff 1 1 2 n).mp
            ((isDiagTernaryRepr_one_one_two_iff n).mpr
              (isSumThreeSquares_of_not_isThreeSquareExceptional hnot))
          exact ⟨a₁, b₁, a₂, 0, by push_cast at h; linarith⟩

/-- Every natural number $n$ is a sum of two Eisenstein norms:
$(a_1^2 + a_1 b_1 + b_1^2) + (a_2^2 + a_2 b_2 + b_2^2) = n$. -/
theorem exists_sum_two_norm_neg_three (n : ℕ) :
    ∃ a₁ b₁ a₂ b₂ : ℤ, (a₁ ^ 2 + a₁ * b₁ + b₁ ^ 2) + (a₂ ^ 2 + a₂ * b₂ + b₂ ^ 2) = (n : ℤ) := by
  suffices h : ∀ m : ℕ, ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + 3 * z ^ 2 + 3 * w ^ 2 = (m : ℤ) by
    obtain ⟨x, y, z, w, hxyzw⟩ := h n
    refine ⟨x - z, 2 * z, y - w, 2 * w, ?_⟩
    linarith [hxyzw, show ((x - z) ^ 2 + (x - z) * (2 * z) + (2 * z) ^ 2) +
      ((y - w) ^ 2 + (y - w) * (2 * w) + (2 * w) ^ 2) =
      x ^ 2 + y ^ 2 + 3 * z ^ 2 + 3 * w ^ 2 by ring]
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · exact ⟨0, 0, 0, 0, by simp⟩
    · by_cases h9 : 9 ∣ m
      · obtain ⟨m', rfl⟩ := h9
        obtain ⟨x, y, z, w, h⟩ := ih m' (by omega)
        refine ⟨3 * x, 3 * y, 3 * z, 3 * w, ?_⟩
        push_cast; linarith [h, show (3 * x) ^ 2 + (3 * y) ^ 2 + 3 * (3 * z) ^ 2 +
          3 * (3 * w) ^ 2 = 9 * (x ^ 2 + y ^ 2 + 3 * z ^ 2 + 3 * w ^ 2) by ring]
      · have hrep_of_mod : ∀ t : ℕ, ¬ 9 ∣ t → t % 9 ≠ 6 → IsDiagTernaryRepr 1 1 3 t := by
          intro t ht9 ht6
          by_contra hnot
          have hmem : t ∈ diagTernaryExceptionalSet 1 1 3 := hnot
          rw [diagTernaryExceptionalSet_one_one_three, Set.mem_ofPred_eq] at hmem
          obtain ⟨k, l, rfl⟩ := hmem
          rcases k with _ | k
          · omega
          · exact ht9 ⟨9 ^ k * (9 * l + 6), by rw [pow_succ']; ring⟩
        by_cases hm6 : m % 9 = 6
        · obtain ⟨x, y, z, h⟩ := (isDiagTernaryRepr_iff 1 1 3 (m - 3)).mp
            (hrep_of_mod (m - 3) (by omega) (by omega))
          refine ⟨x, y, z, 1, ?_⟩
          have hsub : ((m - 3 : ℕ) : ℤ) = (m : ℤ) - 3 := by omega
          push_cast at h; linarith [h, hsub]
        · obtain ⟨x, y, z, h⟩ := (isDiagTernaryRepr_iff 1 1 3 m).mp (hrep_of_mod m h9 hm6)
          exact ⟨x, y, z, 0, by push_cast at h; linarith⟩

end Nat

end UniversalMixedSums

section CayleyDicksonAndHermite

namespace Int

/-- Cayley–Dickson multiplicativity: for any $k \in \mathbb{Z}$, integers representable as sums of
two values of $a^2 + a b + k b^2$ are closed under multiplication. -/
theorem exists_sum_two_quadNorm_mul {k m n : ℤ}
    (hm : ∃ a₁ b₁ a₂ b₂ : ℤ,
      (a₁ ^ 2 + a₁ * b₁ + k * b₁ ^ 2) + (a₂ ^ 2 + a₂ * b₂ + k * b₂ ^ 2) = m)
    (hn : ∃ a₁ b₁ a₂ b₂ : ℤ,
      (a₁ ^ 2 + a₁ * b₁ + k * b₁ ^ 2) + (a₂ ^ 2 + a₂ * b₂ + k * b₂ ^ 2) = n) :
    ∃ a₁ b₁ a₂ b₂ : ℤ,
      (a₁ ^ 2 + a₁ * b₁ + k * b₁ ^ 2) + (a₂ ^ 2 + a₂ * b₂ + k * b₂ ^ 2) = m * n := by
  obtain ⟨a₁, b₁, c₁, d₁, rfl⟩ := hm
  obtain ⟨a₂, b₂, c₂, d₂, rfl⟩ := hn
  refine ⟨a₁ * a₂ - k * b₁ * b₂ - c₁ * c₂ - c₁ * d₂ - k * d₁ * d₂,
    a₁ * b₂ + b₁ * a₂ + b₁ * b₂ + c₁ * d₂ - d₁ * c₂,
    a₁ * c₂ - k * b₁ * d₂ + c₁ * a₂ + c₁ * b₂ + k * d₁ * b₂,
    a₁ * d₂ + b₁ * c₂ + b₁ * d₂ - c₁ * b₂ + d₁ * a₂, ?_⟩
  ring

end Int

namespace TernaryIntegral

namespace TernaryForm

private lemma eval_pos_of_isPosDef {f : TernaryForm} (hf : f.IsPosDef) {v : Fin 3 → ℤ}
    (hv : v ≠ 0) : 0 < f.eval v := by
  have hvR : (fun i ↦ (v i : ℝ)) ≠ 0 := fun h ↦
    hv (funext fun i ↦ by have hi : (v i : ℝ) = 0 := congr_fun h i; exact_mod_cast hi)
  have hpos := (isPosDef_iff.mp hf) (fun i ↦ (v i : ℝ)) hvR
  have hcast : f.evalReal (fun i ↦ (v i : ℝ)) = (f.eval v : ℝ) := by
    simp only [evalReal_apply, eval_apply]; push_cast; rfl
  rw [hcast] at hpos
  exact_mod_cast hpos

private lemma discriminant_eq_formula (f : TernaryForm) :
    f.discriminant = 4 * f.a * f.b * f.c + f.r * f.s * f.t -
      f.a * f.r ^ 2 - f.b * f.s ^ 2 - f.c * f.t ^ 2 := by
  have hdet := f.det_gramMatrix
  rw [Matrix.det_fin_three] at hdet
  simp only [gramMatrix_apply] at hdet
  linarith

private def transform (f : TernaryForm) (P : Matrix (Fin 3) (Fin 3) ℤ) : TernaryForm where
  a := f.eval (fun i ↦ P i 0)
  b := f.eval (fun i ↦ P i 1)
  c := f.eval (fun i ↦ P i 2)
  r := (Pᵀ * f.gramMatrix * P) 1 2
  s := (Pᵀ * f.gramMatrix * P) 0 2
  t := (Pᵀ * f.gramMatrix * P) 0 1

private lemma gramMatrix_transform (f : TernaryForm) (P : Matrix (Fin 3) (Fin 3) ℤ) :
    (transform f P).gramMatrix = Pᵀ * f.gramMatrix * P := by
  have hsymm : (Pᵀ * f.gramMatrix * P).IsSymm :=
    Matrix.isSymm_transpose_mul_mul f.gramMatrix_isSymm P
  have hdiag (k : Fin 3) : 2 * f.eval (fun i ↦ P i k) = (Pᵀ * f.gramMatrix * P) k k := by
    rw [f.two_mul_eval]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
      Fin.sum_univ_three]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [gramMatrix_apply, transform, Fin.isValue]
  · exact hdiag 0
  · rfl
  · rfl
  · exact (hsymm.apply 0 1).symm
  · exact hdiag 1
  · rfl
  · exact (hsymm.apply 0 2).symm
  · exact (hsymm.apply 1 2).symm
  · exact hdiag 2

private lemma eval_transform (f : TernaryForm) (P : Matrix (Fin 3) (Fin 3) ℤ) (w : Fin 3 → ℤ) :
    (transform f P).eval w = f.eval (P.mulVec w) := by
  apply mul_left_cancel₀ (two_ne_zero (α := ℤ))
  rw [(transform f P).two_mul_eval, f.two_mul_eval, gramMatrix_transform,
    Matrix.dotProduct_congr_transpose_mul_mul]

private lemma equiv_transform (f : TernaryForm) {P : Matrix (Fin 3) (Fin 3) ℤ}
    (hdet : P.det = 1) : Equiv f (transform f P) :=
  equiv_iff.mpr ⟨P, by rw [hdet]; exact isUnit_one, (gramMatrix_transform f P).symm⟩

private lemma eval_eq_transform_adjugate (f : TernaryForm) {P : Matrix (Fin 3) (Fin 3) ℤ}
    (hdet : P.det = 1) (v : Fin 3 → ℤ) :
    f.eval v = (transform f P).eval (P.adjugate.mulVec v) := by
  rw [eval_transform, Matrix.mulVec_mulVec, Matrix.mul_adjugate, hdet, one_smul, Matrix.one_mulVec]

private lemma exists_smul_and_eval_eq_gcd_sq_mul (f : TernaryForm) (v : Fin 3 → ℤ) :
    ∃ w : Fin 3 → ℤ, v = (Int.gcd (Int.gcd (v 0) (v 1)) (v 2) : ℤ) • w ∧
      f.eval v = (Int.gcd (Int.gcd (v 0) (v 1)) (v 2) : ℤ) ^ 2 * f.eval w := by
  obtain ⟨w, hv, hdot⟩ := Matrix.exists_smul_and_dotProduct_eq_gcd_sq_mul f.gramMatrix v
  refine ⟨w, hv, ?_⟩
  apply mul_left_cancel₀ (two_ne_zero (α := ℤ))
  rw [f.two_mul_eval, hdot, ← f.two_mul_eval]; ring

private lemma schur_identity (f : TernaryForm) (x y z : ℤ) :
    4 * f.a * f.eval ![x, y, z] =
      (2 * f.a * x + f.t * y + f.s * z) ^ 2 +
        ((4 * f.a * f.b - f.t ^ 2) * y ^ 2 +
          2 * (2 * f.a * f.r - f.s * f.t) * y * z +
          (4 * f.a * f.c - f.s ^ 2) * z ^ 2) := by
  simp only [eval_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma schur_pos_of_isPosDef {f : TernaryForm} (hf : f.IsPosDef) :
    ∀ y z : ℤ, y ≠ 0 ∨ z ≠ 0 →
      0 < (4 * f.a * f.b - f.t ^ 2) * y ^ 2 +
        2 * (2 * f.a * f.r - f.s * f.t) * y * z +
        (4 * f.a * f.c - f.s ^ 2) * z ^ 2 := by
  have ha : 0 < f.a := (isPosDef_iff_sylvester f).mp hf |>.1
  intro y z hyz
  let w : Fin 3 → ℤ := ![-(f.t * y + f.s * z), 2 * f.a * y, 2 * f.a * z]
  have hw_ne : w ≠ 0 := hyz.elim
    (fun hy h ↦ mul_ne_zero (by omega : 2 * f.a ≠ 0) hy (congr_fun h 1))
    (fun hz h ↦ mul_ne_zero (by omega : 2 * f.a ≠ 0) hz (congr_fun h 2))
  have hpos_w := eval_pos_of_isPosDef hf hw_ne
  have hsw := schur_identity f (-(f.t * y + f.s * z)) (2 * f.a * y) (2 * f.a * z)
  have hid : 4 * f.a * f.eval w =
      4 * f.a ^ 2 * ((4 * f.a * f.b - f.t ^ 2) * y ^ 2 +
        2 * (2 * f.a * f.r - f.s * f.t) * y * z + (4 * f.a * f.c - f.s ^ 2) * z ^ 2) := by
    linear_combination hsw
  nlinarith

/-- Hermite minimum theorem for integral ternary quadratic forms: every positive-definite
`f : TernaryForm` with `f.discriminant ≤ 13` represents `1` over `ℤ`. -/
theorem exists_eval_eq_one_of_discriminant_le_thirteen {f : TernaryForm}
    (hf : f.IsPosDef) (hd : f.discriminant ≤ 13) :
    ∃ v : Fin 3 → ℤ, f.eval v = 1 := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ v : Fin 3 → ℤ, v ≠ 0 ∧ f.eval v = (n : ℤ) := by
    have he0 : (![1, 0, 0] : Fin 3 → ℤ) ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
    have hq0 := eval_pos_of_isPosDef hf he0
    exact ⟨(f.eval ![1, 0, 0]).toNat, by omega, ![1, 0, 0], he0, by omega⟩
  obtain ⟨hμ_pos, v₀, hv₀, hμ_eq⟩ := Nat.find_spec hex
  have hμ_min : ∀ v : Fin 3 → ℤ, v ≠ 0 → (Nat.find hex : ℤ) ≤ f.eval v := by
    intro v hv
    have hq_pos := eval_pos_of_isPosDef hf hv
    have hle := Nat.find_min' (m := (f.eval v).toNat) hex ⟨by omega, v, hv, by omega⟩
    omega
  generalize Nat.find hex = μ at hμ_pos hμ_eq hμ_min
  have hgcd : Int.gcd (Int.gcd (v₀ 0) (v₀ 1)) (v₀ 2) = 1 := by
    obtain ⟨w, hv_eq, hscale⟩ := exists_smul_and_eval_eq_gcd_sq_mul f v₀
    have hw_ne : w ≠ 0 := fun h ↦ hv₀ (by rw [hv_eq, h, smul_zero])
    exact Int.eq_one_of_mul_sq_le (by exact_mod_cast hμ_pos) (hμ_min w hw_ne) (hμ_eq ▸ hscale)
  obtain ⟨P, hP_det, hP_col⟩ := Matrix.exists_det_eq_one_col_zero_eq hgcd
  set f' := transform f P
  have hf'_a : f'.a = (μ : ℤ) := by
    change f.eval (fun i ↦ P i 0) = (μ : ℤ)
    rw [show (fun i ↦ P i 0) = v₀ from funext hP_col, hμ_eq]
  have hf'_disc : f'.discriminant = f.discriminant :=
    (equiv_transform f hP_det).discriminant_eq.symm
  have hf'_min : ∀ w : Fin 3 → ℤ, w ≠ 0 → (μ : ℤ) ≤ f'.eval w := fun w hw ↦ by
    rw [eval_transform]
    exact hμ_min (P.mulVec w) (Matrix.mulVec_ne_zero_of_det_eq_one hP_det hw)
  have hf'_pos : f'.IsPosDef := (equiv_transform f hP_det).isPosDef_iff.mp hf
  let α := 4 * (μ : ℤ) * f'.b - f'.t ^ 2
  let β := 2 * (μ : ℤ) * f'.r - f'.s * f'.t
  let γ := 4 * (μ : ℤ) * f'.c - f'.s ^ 2
  have hschur : ∀ x y z : ℤ, 4 * (μ : ℤ) * f'.eval ![x, y, z] =
      (2 * (μ : ℤ) * x + f'.t * y + f'.s * z) ^ 2 + (α * y ^ 2 + 2 * β * y * z + γ * z ^ 2) :=
    fun x y z ↦ by simpa only [hf'_a, α, β, γ] using schur_identity f' x y z
  have hschur_det : α * γ - β ^ 2 = 4 * (μ : ℤ) * f.discriminant := by
    have hdf := discriminant_eq_formula f'; rw [hf'_disc, hf'_a] at hdf
    dsimp only [α, β, γ]; linear_combination -4 * (μ : ℤ) * hdf
  have hschur_pos : ∀ y z : ℤ, y ≠ 0 ∨ z ≠ 0 → 0 < α * y ^ 2 + 2 * β * y * z + γ * z ^ 2 :=
    fun y z hyz ↦ by simpa only [hf'_a, α, β, γ] using schur_pos_of_isPosDef hf'_pos y z hyz
  obtain ⟨y, z, hyz, h2d⟩ := Int.exists_three_mul_sq_le_four_mul_sub_sq hschur_pos
  let x := (2 * -(f'.t * y + f'.s * z) + 2 * (μ : ℤ)) / (2 * (2 * (μ : ℤ)))
  have hx_bound : (2 * (μ : ℤ) * x + f'.t * y + f'.s * z) ^ 2 ≤ (μ : ℤ) ^ 2 := by
    have h0 := Int.four_mul_sub_mul_ediv_sq_le (-(f'.t * y + f'.s * z))
      (m := 2 * (μ : ℤ)) (by omega)
    dsimp only [x]
    nlinarith [h0, show (-(f'.t * y + f'.s * z) - 2 * (μ : ℤ) *
      ((2 * -(f'.t * y + f'.s * z) + 2 * (μ : ℤ)) / (2 * (2 * (μ : ℤ))))) ^ 2 =
      (2 * (μ : ℤ) * ((2 * -(f'.t * y + f'.s * z) + 2 * (μ : ℤ)) / (2 * (2 * (μ : ℤ)))) +
        f'.t * y + f'.s * z) ^ 2 by ring]
  let w : Fin 3 → ℤ := ![x, y, z]
  have hw_ne : w ≠ 0 := hyz.elim (fun hy h ↦ hy (congr_fun h 1)) (fun hz h ↦ hz (congr_fun h 2))
  have hfw_ge : (μ : ℤ) ≤ f'.eval w := hf'_min w hw_ne
  have hsw := hschur x y z
  have hμ1 : μ = 1 := by
    by_contra hne
    have h2 : (2 : ℤ) ≤ (μ : ℤ) := by omega
    rw [hschur_det] at h2d
    generalize α * y ^ 2 + 2 * β * y * z + γ * z ^ 2 = s₂ at h2d hsw
    have h3μ2 : 3 * (μ : ℤ) ^ 2 ≤ s₂ := by nlinarith [hfw_ge, hsw, hx_bound, h2]
    have h27 : 27 * (μ : ℤ) ^ 4 ≤ 16 * (μ : ℤ) * f.discriminant := by
      have hsq : 9 * (μ : ℤ) ^ 4 ≤ s₂ ^ 2 := by nlinarith [h3μ2, h2]
      nlinarith [h2d, hsq]
    have hcube : (8 : ℤ) ≤ (μ : ℤ) ^ 3 := by
      have hsq4 : (4 : ℤ) ≤ (μ : ℤ) ^ 2 := by nlinarith [h2]
      nlinarith [h2, hsq4, show (μ : ℤ) ^ 3 = (μ : ℤ) * (μ : ℤ) ^ 2 by ring]
    have h4 : 27 * (μ : ℤ) ^ 4 = (μ : ℤ) * (27 * (μ : ℤ) ^ 3) := by ring
    nlinarith [h2, h27, h4, hcube, hd]
  exact ⟨v₀, by simpa [hμ1] using hμ_eq⟩

private lemma transform_block_schur (h : TernaryForm) (ha : h.a = 1) (p q r' s' : ℤ) :
    let P : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![1, 0, 0], ![0, p, q], ![0, r', s']]
    (transform h P).a = 1 ∧
      ∀ y z : ℤ,
        (4 * (transform h P).b - (transform h P).t ^ 2) * y ^ 2 +
        2 * (2 * (transform h P).r - (transform h P).s * (transform h P).t) * y * z +
        (4 * (transform h P).c - (transform h P).s ^ 2) * z ^ 2 =
        (4 * h.b - h.t ^ 2) * (p * y + q * z) ^ 2 +
        2 * (2 * h.r - h.s * h.t) * (p * y + q * z) * (r' * y + s' * z) +
        (4 * h.c - h.s ^ 2) * (r' * y + s' * z) ^ 2 := by
  intro P
  have h2 : (transform h P).t = h.t * p + h.s * r' := by
    simp [P, transform, Matrix.mul_apply, Fin.sum_univ_three, gramMatrix_apply, ha]
  have h3 : (transform h P).s = h.t * q + h.s * s' := by
    simp [P, transform, Matrix.mul_apply, Fin.sum_univ_three, gramMatrix_apply, ha]
  have h4 : (transform h P).a = 1 := by
    change h.eval (fun i ↦ P i 0) = 1
    have hcol : (fun i ↦ P i 0) = ![1, 0, 0] := by ext i; fin_cases i <;> rfl
    rw [hcol]; simp [eval_apply, ha]
  refine ⟨h4, fun y z ↦ ?_⟩
  have h1 := eval_transform h P
    ![-((transform h P).t * y + (transform h P).s * z), 2 * y, 2 * z]
  have hlhs : 4 * (transform h P).eval
      ![-((transform h P).t * y + (transform h P).s * z), 2 * y, 2 * z] =
      4 * ((4 * (transform h P).b - (transform h P).t ^ 2) * y ^ 2 +
        2 * (2 * (transform h P).r - (transform h P).s * (transform h P).t) * y * z +
        (4 * (transform h P).c - (transform h P).s ^ 2) * z ^ 2) := by
    simp only [eval_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h4]; ring
  have hrhs : 4 * h.eval (P.mulVec
      ![-((transform h P).t * y + (transform h P).s * z), 2 * y, 2 * z]) =
      4 * ((4 * h.b - h.t ^ 2) * (p * y + q * z) ^ 2 +
        2 * (2 * h.r - h.s * h.t) * (p * y + q * z) * (r' * y + s' * z) +
        (4 * h.c - h.s ^ 2) * (r' * y + s' * z) ^ 2) := by
    simp only [P, eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h2, h3, ha]; ring
  linarith [h1, hlhs, hrhs]

private lemma exists_a_eq_one_of_discriminant_le_thirteen {f : TernaryForm}
    (hf : f.IsPosDef) (hd : f.discriminant ≤ 13) :
    ∃ f₁ : TernaryForm, f₁.a = 1 ∧ f₁.IsPosDef ∧ f₁.discriminant = f.discriminant ∧
      ∀ v : Fin 3 → ℤ, ∃ w : Fin 3 → ℤ, f.eval v = f₁.eval w := by
  obtain ⟨v₀, hv₀⟩ := exists_eval_eq_one_of_discriminant_le_thirteen hf hd
  have hgcd₀ : Int.gcd (Int.gcd (v₀ 0) (v₀ 1)) (v₀ 2) = 1 := by
    obtain ⟨w, _, hscale⟩ := exists_smul_and_eval_eq_gcd_sq_mul f v₀
    exact Int.eq_one_of_sq_mul_eq_one (hv₀ ▸ hscale)
  obtain ⟨P, hP_det, hP_col⟩ := Matrix.exists_det_eq_one_col_zero_eq hgcd₀
  refine ⟨transform f P, ?_, (equiv_transform f hP_det).isPosDef_iff.mp hf,
    (equiv_transform f hP_det).discriminant_eq.symm,
    fun v ↦ ⟨P.adjugate.mulVec v, eval_eq_transform_adjugate f hP_det v⟩⟩
  change f.eval (fun i ↦ P i 0) = 1
  rw [show (fun i ↦ P i 0) = v₀ from funext hP_col, hv₀]

private lemma exists_schur_reduced_of_a_eq_one {f₁ : TernaryForm}
    (hf₁_a : f₁.a = 1) (hf₁_pos : f₁.IsPosDef) :
    ∃ f₃ : TernaryForm, f₃.a = 1 ∧ f₃.discriminant = f₁.discriminant ∧
      0 < 4 * f₃.b - f₃.t ^ 2 ∧
      4 * f₃.b - f₃.t ^ 2 ≤ 4 * f₃.c - f₃.s ^ 2 ∧
      4 * (2 * f₃.r - f₃.s * f₃.t) ^ 2 ≤ (4 * f₃.b - f₃.t ^ 2) ^ 2 ∧
      ∀ v : Fin 3 → ℤ, ∃ w : Fin 3 → ℤ, f₁.eval v = f₃.eval w := by
  classical
  let A₁ := 4 * f₁.b - f₁.t ^ 2
  let E₁ := 2 * f₁.r - f₁.s * f₁.t
  let C₁ := 4 * f₁.c - f₁.s ^ 2
  have hQ₁_pos : ∀ y z : ℤ, y ≠ 0 ∨ z ≠ 0 → 0 < A₁ * y ^ 2 + 2 * E₁ * y * z + C₁ * z ^ 2 :=
    fun y z hyz ↦ by
      simpa only [hf₁_a, mul_one, A₁, E₁, C₁] using schur_pos_of_isPosDef hf₁_pos y z hyz
  have hexQ : ∃ n : ℕ, 0 < n ∧ ∃ y z : ℤ, (y ≠ 0 ∨ z ≠ 0) ∧
      A₁ * y ^ 2 + 2 * E₁ * y * z + C₁ * z ^ 2 = (n : ℤ) := by
    have hA₁ : 0 < A₁ := by simpa using hQ₁_pos 1 0 (Or.inl one_ne_zero)
    exact ⟨A₁.toNat, by omega, 1, 0, Or.inl one_ne_zero, by simp; omega⟩
  obtain ⟨hA_pos, y₀, z₀, hyz₀, hA_eq⟩ := Nat.find_spec hexQ
  have hA_min : ∀ y z : ℤ, y ≠ 0 ∨ z ≠ 0 →
      (Nat.find hexQ : ℤ) ≤ A₁ * y ^ 2 + 2 * E₁ * y * z + C₁ * z ^ 2 := by
    intro y z hyz
    have hq := hQ₁_pos y z hyz
    have hle := Nat.find_min' (m := (A₁ * y ^ 2 + 2 * E₁ * y * z + C₁ * z ^ 2).toNat) hexQ
      ⟨by omega, y, z, hyz, by omega⟩
    omega
  generalize Nat.find hexQ = A_nat at hA_pos hA_eq hA_min
  have hgcd2 : Int.gcd y₀ z₀ = 1 := by
    obtain ⟨y', hy'⟩ := Int.gcd_dvd_left y₀ z₀
    obtain ⟨z', hz'⟩ := Int.gcd_dvd_right y₀ z₀
    generalize Int.gcd y₀ z₀ = d at hy' hz'
    have hyz' : y' ≠ 0 ∨ z' ≠ 0 :=
      hyz₀.imp (fun hy h ↦ hy (by rw [hy', h, mul_zero]))
        (fun hz h ↦ hz (by rw [hz', h, mul_zero]))
    have hscale : (A_nat : ℤ) = (d : ℤ) ^ 2 * (A₁ * y' ^ 2 + 2 * E₁ * y' * z' + C₁ * z' ^ 2) := by
      rw [← hA_eq, hy', hz']; ring
    exact Int.eq_one_of_mul_sq_le (by exact_mod_cast hA_pos) (hA_min y' z' hyz') hscale
  have hbez := Int.gcd_eq_gcd_ab y₀ z₀
  rw [hgcd2, Nat.cast_one] at hbez
  let u₀ := y₀.gcdA z₀
  let v₀' := y₀.gcdB z₀
  have hbez' : y₀ * u₀ + z₀ * v₀' = 1 := hbez.symm
  let E₂ := -A₁ * y₀ * v₀' + E₁ * (y₀ * u₀ - z₀ * v₀') + C₁ * z₀ * u₀
  let q_sh := (2 * -E₂ + (A_nat : ℤ)) / (2 * (A_nat : ℤ))
  have hq_sh : 4 * (E₂ + (A_nat : ℤ) * q_sh) ^ 2 ≤ (A_nat : ℤ) ^ 2 := by
    have h0 := Int.four_mul_sub_mul_ediv_sq_le (-E₂) (m := (A_nat : ℤ)) (by exact_mod_cast hA_pos)
    linarith [h0, show (-E₂ - (A_nat : ℤ) * q_sh) ^ 2 = (E₂ + (A_nat : ℤ) * q_sh) ^ 2 by ring]
  let y₁ := y₀ * q_sh - v₀'
  let z₁ := z₀ * q_sh + u₀
  let P : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![1, 0, 0], ![0, y₀, y₁], ![0, z₀, z₁]]
  have hP_det : P.det = 1 := by
    rw [Matrix.det_fin_three]
    simp only [P, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp only [y₁, z₁]; linear_combination hbez'
  obtain ⟨hf₃_a, hf₃_Q_raw⟩ := transform_block_schur f₁ hf₁_a y₀ y₁ z₀ z₁
  set f₃ := transform f₁ P
  have hf₃_Q : ∀ y z : ℤ,
      (4 * f₃.b - f₃.t ^ 2) * y ^ 2 + 2 * (2 * f₃.r - f₃.s * f₃.t) * y * z +
        (4 * f₃.c - f₃.s ^ 2) * z ^ 2 =
      A₁ * (y₀ * y + y₁ * z) ^ 2 + 2 * E₁ * (y₀ * y + y₁ * z) * (z₀ * y + z₁ * z) +
        C₁ * (z₀ * y + z₁ * z) ^ 2 := fun y z ↦ by
    simpa [f₃, P, A₁, E₁, C₁] using hf₃_Q_raw y z
  have hA₃_eq : 4 * f₃.b - f₃.t ^ 2 = (A_nat : ℤ) := by simpa [hA_eq] using hf₃_Q 1 0
  have hC₃_eq : 4 * f₃.c - f₃.s ^ 2 =
      A₁ * y₁ ^ 2 + 2 * E₁ * y₁ * z₁ + C₁ * z₁ ^ 2 := by simpa using hf₃_Q 0 1
  have hC₃_ge : (A_nat : ℤ) ≤ 4 * f₃.c - f₃.s ^ 2 := by
    have hne : y₁ ≠ 0 ∨ z₁ ≠ 0 := by
      by_contra! h0
      have hdet : y₀ * z₁ - z₀ * y₁ = y₀ * u₀ + z₀ * v₀' := by dsimp only [y₁, z₁]; ring
      rw [h0.1, h0.2, hbez'] at hdet; norm_num at hdet
    rw [hC₃_eq]; exact hA_min y₁ z₁ hne
  have hE₃_eq : 2 * f₃.r - f₃.s * f₃.t = E₂ + (A_nat : ℤ) * q_sh := by
    have h11 := hf₃_Q 1 1
    simp only [one_pow, mul_one] at h11
    rw [hA₃_eq, hC₃_eq] at h11
    have h2 : 2 * (2 * f₃.r - f₃.s * f₃.t) = 2 * (E₂ + (A_nat : ℤ) * q_sh) := by
      dsimp only [E₂, y₁, z₁] at h11 ⊢
      linear_combination h11 + (2 * q_sh + 1) * hA_eq
    linarith
  refine ⟨f₃, hf₃_a, (equiv_transform f₁ hP_det).discriminant_eq.symm,
    by rw [hA₃_eq]; exact_mod_cast hA_pos, by rw [hA₃_eq]; exact hC₃_ge,
    by rw [hA₃_eq, hE₃_eq]; exact hq_sh,
    fun v ↦ ⟨P.adjugate.mulVec v, eval_eq_transform_adjugate f₁ hP_det v⟩⟩

private lemma exists_sign_shear_normalized {f₃ : TernaryForm} (hf₃_a : f₃.a = 1) :
    ∃ g : TernaryForm, g.a = 1 ∧ (g.s = 0 ∨ g.s = 1) ∧ (g.t = 0 ∨ g.t = 1) ∧
      g.discriminant = f₃.discriminant ∧
      4 * g.b - g.t ^ 2 = 4 * f₃.b - f₃.t ^ 2 ∧
      4 * g.c - g.s ^ 2 = 4 * f₃.c - f₃.s ^ 2 ∧
      0 ≤ 2 * g.r - g.s * g.t ∧
      (2 * g.r - g.s * g.t) ^ 2 = (2 * f₃.r - f₃.s * f₃.t) ^ 2 ∧
      ∀ v : Fin 3 → ℤ, ∃ w : Fin 3 → ℤ, f₃.eval v = g.eval w := by
  let sg : ℤ := if 0 ≤ 2 * f₃.r - f₃.s * f₃.t then 1 else -1
  have hsg_sq : sg ^ 2 = 1 := by dsimp only [sg]; split_ifs <;> norm_num
  let k₁ := -(f₃.t / 2)
  let k₂ := -(sg * f₃.s / 2)
  let P : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![sg, sg * k₁, sg * k₂], ![0, sg, 0], ![0, 0, 1]]
  have hP_det : P.det = 1 := by
    rw [Matrix.det_fin_three]
    simp only [P, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination hsg_sq
  let g : TernaryForm :=
    ⟨1, f₃.b + k₁ * f₃.t + k₁ ^ 2, f₃.c + k₂ * (sg * f₃.s) + k₂ ^ 2,
      sg * f₃.r + k₁ * (sg * f₃.s) + k₂ * f₃.t + 2 * k₁ * k₂,
      sg * f₃.s + 2 * k₂, f₃.t + 2 * k₁⟩
  have hgram : Pᵀ * f₃.gramMatrix * P = g.gramMatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [P, g, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, gramMatrix_apply, hf₃_a]
    · linear_combination 2 * hsg_sq
    · linear_combination (f₃.t + 2 * k₁) * hsg_sq
    · linear_combination 2 * k₂ * hsg_sq
    · linear_combination (f₃.t + 2 * k₁) * hsg_sq
    · linear_combination (2 * f₃.b + 2 * k₁ * f₃.t + 2 * k₁ ^ 2) * hsg_sq
    · linear_combination (k₂ * f₃.t + 2 * k₁ * k₂) * hsg_sq
    · linear_combination 2 * k₂ * hsg_sq
    · linear_combination (k₂ * f₃.t + 2 * k₁ * k₂) * hsg_sq
    · linear_combination 2 * k₂ ^ 2 * hsg_sq
  have heq : Equiv f₃ g := equiv_iff.mpr ⟨P, by rw [hP_det]; exact isUnit_one, hgram⟩
  have hg_E : 2 * g.r - g.s * g.t = sg * (2 * f₃.r - f₃.s * f₃.t) := by dsimp only [g]; ring
  refine ⟨g, rfl, by dsimp only [g, k₂]; omega, by dsimp only [g, k₁]; omega,
    heq.discriminant_eq.symm, by dsimp only [g]; ring,
    by dsimp only [g]; linear_combination -f₃.s ^ 2 * hsg_sq,
    by rw [hg_E]; dsimp only [sg]; split_ifs <;> omega,
    by rw [hg_E]; linear_combination (2 * f₃.r - f₃.s * f₃.t) ^ 2 * hsg_sq,
    fun v ↦ ⟨P.adjugate.mulVec v, ?_⟩⟩
  apply mul_left_cancel₀ (two_ne_zero (α := ℤ))
  rw [g.two_mul_eval, f₃.two_mul_eval, ← hgram, Matrix.dotProduct_congr_transpose_mul_mul,
    Matrix.mulVec_mulVec, Matrix.mul_adjugate, hP_det, one_smul, Matrix.one_mulVec]

private lemma exists_reduced_of_discriminant_le_thirteen {f : TernaryForm}
    (hf : f.IsPosDef) (hd : f.discriminant ≤ 13) :
    ∃ g : TernaryForm,
      g.a = 1 ∧ (g.s = 0 ∨ g.s = 1) ∧ (g.t = 0 ∨ g.t = 1) ∧
      0 < 4 * g.b - g.t ^ 2 ∧
      4 * g.b - g.t ^ 2 ≤ 4 * g.c - g.s ^ 2 ∧
      0 ≤ 2 * g.r - g.s * g.t ∧
      2 * (2 * g.r - g.s * g.t) ≤ 4 * g.b - g.t ^ 2 ∧
      (4 * g.b - g.t ^ 2) * (4 * g.c - g.s ^ 2) - (2 * g.r - g.s * g.t) ^ 2 =
        4 * f.discriminant ∧
      ∀ v : Fin 3 → ℤ, ∃ w : Fin 3 → ℤ, f.eval v = g.eval w := by
  obtain ⟨f₁, hf₁_a, hf₁_pos, hf₁_disc, hf₁_val⟩ :=
    exists_a_eq_one_of_discriminant_le_thirteen hf hd
  obtain ⟨f₃, hf₃_a, hf₃_disc, hA₃_pos, hAC₃, hE₃_sq, hf₃_val⟩ :=
    exists_schur_reduced_of_a_eq_one hf₁_a hf₁_pos
  obtain ⟨g, hg_a, hg_s, hg_t, hg_disc, hg_A, hg_C, hg_E_nn, hg_E_sq, hg_val⟩ :=
    exists_sign_shear_normalized hf₃_a
  have hdet_g : (4 * g.b - g.t ^ 2) * (4 * g.c - g.s ^ 2) - (2 * g.r - g.s * g.t) ^ 2 =
      4 * f.discriminant := by
    have hdg := discriminant_eq_formula g
    rw [hg_disc, hf₃_disc, hf₁_disc, hg_a] at hdg
    linear_combination -4 * hdg
  have hg_EA : 2 * (2 * g.r - g.s * g.t) ≤ 4 * g.b - g.t ^ 2 := by
    have h4 : 4 * (2 * g.r - g.s * g.t) ^ 2 ≤ (4 * g.b - g.t ^ 2) ^ 2 := by
      rw [hg_E_sq, hg_A]; exact hE₃_sq
    nlinarith [hg_E_nn, hg_A, hA₃_pos]
  refine ⟨g, hg_a, hg_s, hg_t, by rw [hg_A]; exact hA₃_pos, by rw [hg_A, hg_C]; exact hAC₃,
    hg_E_nn, hg_EA, hdet_g, fun v ↦ ?_⟩
  obtain ⟨w₁, hw₁⟩ := hf₁_val v
  obtain ⟨w₂, hw₂⟩ := hf₃_val w₁
  obtain ⟨w₃, hw₃⟩ := hg_val w₂
  exact ⟨w₃, by rw [hw₁, hw₂, hw₃]⟩

/-- Every value of a positive-definite integral ternary quadratic form of discriminant $7$ is
representable as a sum of two binary norms $(a_1^2 + a_1 b_1 + 2 b_1^2) +
(a_2^2 + a_2 b_2 + 2 b_2^2)$. -/
theorem exists_sum_two_norm_neg_seven_of_discriminant_eq_seven {f : TernaryForm}
    (hf : f.IsPosDef) (hd : f.discriminant = 7) (v : Fin 3 → ℤ) :
    ∃ a₁ b₁ a₂ b₂ : ℤ,
      (a₁ ^ 2 + a₁ * b₁ + 2 * b₁ ^ 2) + (a₂ ^ 2 + a₂ * b₂ + 2 * b₂ ^ 2) = f.eval v := by
  obtain ⟨g, ha, hs, ht, hA_pos, hAC, hE_nn, hEA, hdet, heval⟩ :=
    exists_reduced_of_discriminant_le_thirteen hf (by omega)
  rw [hd] at hdet
  obtain ⟨w, hfw⟩ := heval v
  rw [hfw, eval_apply, ha]
  obtain ⟨A, hA⟩ : ∃ A : ℤ, 4 * g.b - g.t ^ 2 = A := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℤ, 4 * g.c - g.s ^ 2 = C := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℤ, 2 * g.r - g.s * g.t = E := ⟨_, rfl⟩
  rw [hA] at hA_pos hAC hEA hdet
  rw [hC] at hAC hdet
  rw [hE] at hE_nn hEA hdet
  have h3A2 : 3 * A ^ 2 ≤ 112 := by nlinarith
  have hA_le : A ≤ 6 := by nlinarith
  have hA_mod : A % 4 = 0 ∨ A % 4 = 3 := by rcases ht with h | h <;> simp [h] at hA <;> omega
  interval_cases A
  · omega
  · omega
  · have hE_le : E ≤ 1 := by omega
    interval_cases E <;> omega
  · have ht0 : g.t = 0 := by rcases ht with h | h <;> simp [h] at hA <;> omega
    have hb1 : g.b = 1 := by rw [ht0] at hA; omega
    have hE_le : E ≤ 2 := by omega
    interval_cases E
    · have hr0 : g.r = 0 := by rw [ht0] at hE; omega
      have hC7 : C = 7 := by omega
      have hs1 : g.s = 1 := by rcases hs with h | h <;> simp [h, hC7] at hC <;> omega
      have hc2 : g.c = 2 := by rw [hs1, hC7] at hC; omega
      refine ⟨w 0, w 2, w 1, 0, ?_⟩; rw [hb1, hc2, hr0, hs1, ht0]; ring
    · rw [ht0] at hE; omega
    · have hr1 : g.r = 1 := by rw [ht0] at hE; omega
      have hC8 : C = 8 := by omega
      have hs0 : g.s = 0 := by rcases hs with h | h <;> simp [h, hC8] at hC <;> omega
      have hc2 : g.c = 2 := by rw [hs0, hC8] at hC; omega
      refine ⟨w 1, w 2, w 0, 0, ?_⟩; rw [hb1, hc2, hr1, hs0, ht0]; ring
  · omega
  · omega

private lemma exists_sum_two_norm_neg_eleven_g11 (x y z : ℤ) :
    ∃ a₁ b₁ a₂ b₂ : ℤ,
      (a₁ ^ 2 + a₁ * b₁ + 3 * b₁ ^ 2) + (a₂ ^ 2 + a₂ * b₂ + 3 * b₂ ^ 2) =
        x ^ 2 + y ^ 2 + 4 * z ^ 2 + x * z + x * y := by
  rcases Int.emod_two_eq_zero_or_one y with hy0 | hy1
  · obtain ⟨y', rfl⟩ := Int.dvd_of_emod_eq_zero hy0
    exact ⟨-x - y' - z, z, -y' + z, y', by ring⟩
  · rcases Int.emod_two_eq_zero_or_one x with hx0 | hx1
    · obtain ⟨x', rfl⟩ := Int.dvd_of_emod_eq_zero hx0
      exact ⟨-x' - y, 0, -x' - 2 * z, x', by ring⟩
    · set v := (x + y) / 2
      set u := (x - y) / 2
      have hxu : x = v + u := by dsimp only [v, u]; omega
      have hyu : y = v - u := by dsimp only [v, u]; omega
      refine ⟨-u - z, z, -v - z, v, ?_⟩
      rw [hxu, hyu]; ring

/-- Every value of a positive-definite integral ternary quadratic form of discriminant $11$ is
representable as a sum of two binary norms $(a_1^2 + a_1 b_1 + 3 b_1^2) +
(a_2^2 + a_2 b_2 + 3 b_2^2)$. -/
theorem exists_sum_two_norm_neg_eleven_of_discriminant_eq_eleven {f : TernaryForm}
    (hf : f.IsPosDef) (hd : f.discriminant = 11) (v : Fin 3 → ℤ) :
    ∃ a₁ b₁ a₂ b₂ : ℤ,
      (a₁ ^ 2 + a₁ * b₁ + 3 * b₁ ^ 2) + (a₂ ^ 2 + a₂ * b₂ + 3 * b₂ ^ 2) = f.eval v := by
  obtain ⟨g, ha, hs, ht, hA_pos, hAC, hE_nn, hEA, hdet, heval⟩ :=
    exists_reduced_of_discriminant_le_thirteen hf (by omega)
  rw [hd] at hdet
  obtain ⟨w, hfw⟩ := heval v
  rw [hfw, eval_apply, ha]
  obtain ⟨A, hA⟩ : ∃ A : ℤ, 4 * g.b - g.t ^ 2 = A := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℤ, 4 * g.c - g.s ^ 2 = C := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℤ, 2 * g.r - g.s * g.t = E := ⟨_, rfl⟩
  rw [hA] at hA_pos hAC hEA hdet
  rw [hC] at hAC hdet
  rw [hE] at hE_nn hEA hdet
  have h3A2 : 3 * A ^ 2 ≤ 176 := by nlinarith
  have hA_le : A ≤ 7 := by nlinarith
  have hA_mod : A % 4 = 0 ∨ A % 4 = 3 := by rcases ht with h | h <;> simp [h] at hA <;> omega
  interval_cases A
  · omega
  · omega
  · have ht1 : g.t = 1 := by rcases ht with h | h <;> simp [h] at hA <;> omega
    have hb1 : g.b = 1 := by rw [ht1] at hA; omega
    have hE_le : E ≤ 1 := by omega
    interval_cases E
    · omega
    · have hC15 : C = 15 := by omega
      have hs1 : g.s = 1 := by rcases hs with h | h <;> simp [h, hC15] at hC <;> omega
      have hr1 : g.r = 1 := by rw [hs1, ht1] at hE; omega
      have hc4 : g.c = 4 := by rw [hs1, hC15] at hC; omega
      obtain ⟨a₁, b₁, a₂, b₂, h⟩ :=
        exists_sum_two_norm_neg_eleven_g11 (w 0 + w 1) (-w 1) (w 2)
      refine ⟨a₁, b₁, a₂, b₂, ?_⟩
      rw [hb1, hc4, hr1, hs1, ht1]; linarith [h, show (w 0 + w 1) ^ 2 + (-w 1) ^ 2 +
        4 * w 2 ^ 2 + (w 0 + w 1) * w 2 + (w 0 + w 1) * (-w 1) =
        1 * w 0 ^ 2 + 1 * w 1 ^ 2 + 4 * w 2 ^ 2 + 1 * w 1 * w 2 + 1 * w 0 * w 2 +
        1 * w 0 * w 1 by ring]
  · have ht0 : g.t = 0 := by rcases ht with h | h <;> simp [h] at hA <;> omega
    have hb1 : g.b = 1 := by rw [ht0] at hA; omega
    have hE_le : E ≤ 2 := by omega
    interval_cases E
    · have hr0 : g.r = 0 := by rw [ht0] at hE; omega
      have hC11 : C = 11 := by omega
      have hs1 : g.s = 1 := by rcases hs with h | h <;> simp [h, hC11] at hC <;> omega
      have hc3 : g.c = 3 := by rw [hs1, hC11] at hC; omega
      refine ⟨w 0, w 2, w 1, 0, ?_⟩; rw [hb1, hc3, hr0, hs1, ht0]; ring
    · rw [ht0] at hE; omega
    · have hr1 : g.r = 1 := by rw [ht0] at hE; omega
      have hC12 : C = 12 := by omega
      have hs0 : g.s = 0 := by rcases hs with h | h <;> simp [h, hC12] at hC <;> omega
      have hc3 : g.c = 3 := by rw [hs0, hC12] at hC; omega
      refine ⟨w 1, w 2, w 0, 0, ?_⟩; rw [hb1, hc3, hr1, hs0, ht0]; ring
  · omega
  · omega
  · have hE_le : E ≤ 3 := by omega
    interval_cases E <;> omega

end TernaryForm

end TernaryIntegral

end CayleyDicksonAndHermite

section UniversalBinaryNormsSevenEleven

namespace Nat

private lemma exists_posDef_ternaryForm_eval_eq_prime {d q rNeg : ℕ}
    (hd_prime : d.Prime) (hd4 : d % 4 = 3)
    (hrNeg_cop : rNeg.Coprime d) (hrNeg_J : jacobiSym (rNeg : ℤ) d = -1)
    (hq_prime : q.Prime) (hq2 : q ≠ 2) (hqd : q ≠ d) :
    ∃ f : TernaryIntegral.TernaryForm,
      f.IsPosDef ∧ f.discriminant = (d : ℤ) ∧ f.eval ![0, 0, 1] = (q : ℤ) := by
  have hq_odd : Odd q := hq_prime.odd_of_ne_two hq2
  have hd_odd : Odd d := Nat.odd_iff.mpr (by omega)
  have hqd_cop : q.Coprime d := (Nat.coprime_primes hq_prime hd_prime).mpr hqd
  have hcop4q : (4 : ℕ).Coprime q := (Nat.coprime_two_left.mpr hq_odd).pow_left 2
  have hcop4q_d : (4 * q).Coprime d :=
    ((Nat.coprime_two_left.mpr hd_odd).pow_left 2).mul_left hqd_cop
  have hε : jacobiSym (-(d : ℤ)) q = 1 ∨ jacobiSym (-(d : ℤ)) q = -1 :=
    jacobiSym.eq_one_or_neg_one (by
      rw [Int.neg_gcd, show Int.gcd (d : ℤ) q = d.gcd q by rfl]; exact hqd_cop.symm.gcd_eq_one)
  let rd : ℕ := if jacobiSym (-(d : ℤ)) q = 1 then 1 else rNeg
  have hrd_cop : rd.Coprime d := by
    dsimp only [rd]; split_ifs <;> [exact Nat.coprime_one_left d; exact hrNeg_cop]
  have hrd_J : jacobiSym (rd : ℤ) d = jacobiSym (-(d : ℤ)) q := by
    dsimp only [rd]; split_ifs with h1
    · rw [Nat.cast_one, jacobiSym.one_left, h1]
    · rw [hrNeg_J]; rcases hε with h | h <;> [exact (h1 h).elim; exact h.symm]
  have hd_mod_q_pos : 0 < d % q := by
    by_contra h0
    exact hqd ((hd_prime.eq_one_or_self_of_dvd q
      (Nat.dvd_of_mod_eq_zero (by omega))).resolve_left hq_prime.ne_one)
  have hd_mod_q_lt : d % q < q := Nat.mod_lt d hq_prime.pos
  let rq : ℕ := q - d % q
  have hrq_cop : rq.Coprime q := (hq_prime.coprime_iff_not_dvd.mpr fun hdvd ↦ by
    have := Nat.le_of_dvd (by omega) hdvd; omega).symm
  obtain ⟨r₁, hr₁_4, hr₁_q⟩ := Nat.chineseRemainder hcop4q 1 rq
  obtain ⟨r, hr_4q, hr_d⟩ := Nat.chineseRemainder hcop4q_d r₁ rd
  have hr_4 : r % 4 = 1 := by
    simpa [Nat.ModEq] using (Nat.ModEq.of_mul_right q hr_4q).trans hr₁_4
  have hr_q : r % q = rq := by
    have h1 := (Nat.ModEq.of_mul_left 4 hr_4q).trans hr₁_q
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : rq < q)] at h1; exact h1
  have hcop_mod (a m : ℕ) : a.Coprime m ↔ (a % m).Coprime m := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, ← Nat.gcd_rec,
      Nat.gcd_comm]
  have hr_cop4 : r.Coprime 4 :=
    Nat.coprime_comm.mp ((Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))).pow_left 2)
  have hr_cop : r.Coprime (4 * q * d) :=
    (hr_cop4.mul_right ((hcop_mod r q).mpr (hr_q ▸ hrq_cop))).mul_right
      ((hcop_mod r d).mpr (hr_d ▸ (hcop_mod rd d).mp hrd_cop))
  obtain ⟨p, _, hp_prime, hp_mod⟩ := Nat.forall_exists_prime_gt_and_modEq q
    (mul_ne_zero (mul_ne_zero (by decide) hq_prime.ne_zero) hd_prime.ne_zero) hr_cop
  have hp4 : p % 4 = 1 := by
    have h1 := Nat.ModEq.of_mul_right q (Nat.ModEq.of_mul_right d hp_mod)
    rw [Nat.ModEq] at h1; omega
  have hp_odd : Odd p := Nat.odd_iff.mpr (by omega)
  have hp_q : p % q = rq := by
    have h1 := Nat.ModEq.of_mul_left 4 (Nat.ModEq.of_mul_right d hp_mod)
    rw [Nat.ModEq] at h1; omega
  have hp_d : p % d = rd % d := (Nat.ModEq.of_mul_left (4 * q) hp_mod).trans hr_d
  have hdvdq : q ∣ p + d := Nat.dvd_of_mod_eq_zero <| by
    rw [Nat.add_mod, hp_q]; dsimp only [rq]
    rw [show q - d % q + d % q = q by omega, Nat.mod_self]
  obtain ⟨K₀, hK₀⟩ := hcop4q.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mod_eq_zero (by omega)) hdvdq
  have hK₀_pos : 0 < K₀ := by
    rcases eq_or_ne K₀ 0 with rfl | h0 <;> [omega; exact Nat.pos_of_ne_zero h0]
  have hK₀_int : (p : ℤ) + (d : ℤ) = 4 * (q : ℤ) * (K₀ : ℤ) := by exact_mod_cast hK₀
  have hJ_negK : jacobiSym (-(K₀ : ℤ)) p = 1 := by
    have hmod_p : ((2 * (q : ℤ)) ^ 2 * (-(K₀ : ℤ))) % (p : ℤ) =
        (-((q : ℤ) * (d : ℤ))) % (p : ℤ) := by
      rw [show (2 * (q : ℤ)) ^ 2 * (-(K₀ : ℤ)) = -((q : ℤ) * (d : ℤ)) + (p : ℤ) * (-(q : ℤ)) by
        linear_combination (q : ℤ) * hK₀_int, Int.add_mul_emod_self_left]
    have hJ_rhs : jacobiSym (-((q : ℤ) * (d : ℤ))) p = 1 := by
      rw [jacobiSym.neg _ hp_odd, ZMod.χ₄_nat_one_mod_four hp4, one_mul, jacobiSym.mul_left,
        jacobiSym.quadratic_reciprocity_one_mod_four' hq_odd hp4,
        jacobiSym.quadratic_reciprocity_one_mod_four' hd_odd hp4]
      have hp_mod_q : (p : ℤ) % (q : ℤ) = (-(d : ℤ)) % (q : ℤ) := by
        rw [show (p : ℤ) = -(d : ℤ) + (q : ℤ) * (4 * (K₀ : ℤ)) by linarith,
          Int.add_mul_emod_self_left]
      have hp_mod_d : (p : ℤ) % (d : ℤ) = (rd : ℤ) % (d : ℤ) := by exact_mod_cast hp_d
      rw [jacobiSym.mod_left' hp_mod_q, jacobiSym.mod_left' hp_mod_d, hrd_J]
      rcases hε with h | h <;> rw [h] <;> norm_num
    have hJprod : jacobiSym (2 * (q : ℤ)) p ^ 2 * jacobiSym (-(K₀ : ℤ)) p = 1 := by
      rw [← jacobiSym.pow_left, ← jacobiSym.mul_left, jacobiSym.mod_left' hmod_p, hJ_rhs]
    have hJ_le : jacobiSym (-(K₀ : ℤ)) p ≤ 1 :=
      Int.le_of_dvd zero_lt_one ⟨jacobiSym (2 * (q : ℤ)) p ^ 2, by rw [mul_comm, hJprod]⟩
    nlinarith [sq_nonneg (jacobiSym (2 * (q : ℤ)) p)]
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨r_sq, hr_sq⟩ := ZMod.isSquare_of_jacobiSym_eq_one hJ_negK
  obtain ⟨b, hb⟩ : (p : ℤ) ∣ (r_sq.val : ℤ) ^ 2 + (K₀ : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    rw [ZMod.natCast_zmod_val, sq, ← hr_sq]; simp
  set t₀ : ℤ := (r_sq.val : ℤ)
  have hpb : (p : ℤ) * b - t₀ ^ 2 = (K₀ : ℤ) := by linarith
  let f : TernaryIntegral.TernaryForm := ⟨(p : ℤ), b, (q : ℤ), 1, 0, 2 * t₀⟩
  have hf_disc : f.discriminant = (d : ℤ) := by
    have hdet := f.det_gramMatrix
    rw [Matrix.det_fin_three] at hdet
    simp only [f, TernaryIntegral.TernaryForm.gramMatrix_apply] at hdet
    have hf_d : f.discriminant = 4 * (p : ℤ) * b * (q : ℤ) - (p : ℤ) - (q : ℤ) * (2 * t₀) ^ 2 := by
      linarith [hdet, show 2 * (p : ℤ) * (2 * b) * (2 * (q : ℤ)) - 2 * (p : ℤ) * 1 * 1 -
        2 * t₀ * (2 * t₀) * (2 * (q : ℤ)) + 2 * t₀ * 1 * 0 + 0 * (2 * t₀) * 1 - 0 * (2 * b) * 0 =
        2 * (4 * (p : ℤ) * b * (q : ℤ) - (p : ℤ) - (q : ℤ) * (2 * t₀) ^ 2) by ring]
    linear_combination hf_d + 4 * (q : ℤ) * hpb - hK₀_int
  have hf_pos : f.IsPosDef := by
    rw [TernaryIntegral.TernaryForm.isPosDef_iff_sylvester]
    refine ⟨by change 0 < (p : ℤ); exact_mod_cast hp_prime.pos, ?_,
      by rw [hf_disc]; exact_mod_cast hd_prime.pos⟩
    change 0 < 4 * (p : ℤ) * b - (2 * t₀) ^ 2
    have hK₀_int_pos : (0 : ℤ) < (K₀ : ℤ) := by exact_mod_cast hK₀_pos
    linarith [hpb, show 4 * (p : ℤ) * b - (2 * t₀) ^ 2 = 4 * ((p : ℤ) * b - t₀ ^ 2) by ring]
  exact ⟨f, hf_pos, hf_disc, by simp [f, TernaryIntegral.TernaryForm.eval_apply]⟩

private lemma exists_sum_two_quadNorm_of_primes {k : ℤ}
    (hprime : ∀ q : ℕ, q.Prime →
      ∃ a₁ b₁ a₂ b₂ : ℤ,
        (a₁ ^ 2 + a₁ * b₁ + k * b₁ ^ 2) + (a₂ ^ 2 + a₂ * b₂ + k * b₂ ^ 2) = (q : ℤ))
    (n : ℕ) :
    ∃ a₁ b₁ a₂ b₂ : ℤ,
      (a₁ ^ 2 + a₁ * b₁ + k * b₁ ^ 2) + (a₂ ^ 2 + a₂ * b₂ + k * b₂ ^ 2) = (n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · exact ⟨0, 0, 0, 0, by simp⟩
    · rcases eq_or_ne n 1 with rfl | hn1
      · exact ⟨1, 0, 0, 0, by simp⟩
      · have hq_prime : n.minFac.Prime := Nat.minFac_prime hn1
        obtain ⟨m, hm⟩ := Nat.minFac_dvd n
        have hm_lt : m < n := by
          have h2 : 2 ≤ n.minFac := hq_prime.two_le
          have hm_pos : 0 < m := by rcases eq_or_ne m 0 with rfl | h <;> omega
          nlinarith
        have hcast : (n : ℤ) = (n.minFac : ℤ) * (m : ℤ) := by exact_mod_cast hm
        rw [hcast]
        exact Int.exists_sum_two_quadNorm_mul (hprime n.minFac hq_prime) (ih m hm_lt)

/-- Every natural number $n$ is a sum of two binary norms of discriminant $-7$:
$(a_1^2 + a_1 b_1 + 2 b_1^2) + (a_2^2 + a_2 b_2 + 2 b_2^2) = n$. -/
theorem exists_sum_two_norm_neg_seven (n : ℕ) :
    ∃ a₁ b₁ a₂ b₂ : ℤ,
      (a₁ ^ 2 + a₁ * b₁ + 2 * b₁ ^ 2) + (a₂ ^ 2 + a₂ * b₂ + 2 * b₂ ^ 2) = (n : ℤ) := by
  refine exists_sum_two_quadNorm_of_primes (fun q hq ↦ ?_) n
  by_cases hq2 : q = 2
  · subst hq2; exact ⟨0, 1, 0, 0, by norm_num⟩
  · by_cases hq7 : q = 7
    · subst hq7; exact ⟨-1, 2, 0, 0, by norm_num⟩
    · have hJ37 : jacobiSym (3 : ℤ) 7 = -1 := by
        rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl,
          jacobiSym.quadratic_reciprocity_three_mod_four (by decide) (by decide),
          jacobiSym.mod_left' (show ((7 : ℕ) : ℤ) % (3 : ℕ) = (1 : ℤ) % (3 : ℕ) by decide),
          jacobiSym.one_left]
      obtain ⟨f, hf_pos, hf_disc, hf_eval⟩ :=
        exists_posDef_ternaryForm_eval_eq_prime (d := 7) (rNeg := 3) (by decide) (by decide)
          (by decide) hJ37 hq hq2 hq7
      rw [← hf_eval]
      exact TernaryIntegral.TernaryForm.exists_sum_two_norm_neg_seven_of_discriminant_eq_seven
        hf_pos hf_disc ![0, 0, 1]

/-- Every natural number $n$ is a sum of two binary norms of discriminant $-11$:
$(a_1^2 + a_1 b_1 + 3 b_1^2) + (a_2^2 + a_2 b_2 + 3 b_2^2) = n$. -/
theorem exists_sum_two_norm_neg_eleven (n : ℕ) :
    ∃ a₁ b₁ a₂ b₂ : ℤ,
      (a₁ ^ 2 + a₁ * b₁ + 3 * b₁ ^ 2) + (a₂ ^ 2 + a₂ * b₂ + 3 * b₂ ^ 2) = (n : ℤ) := by
  refine exists_sum_two_quadNorm_of_primes (fun q hq ↦ ?_) n
  by_cases hq2 : q = 2
  · subst hq2; exact ⟨1, 0, 1, 0, by norm_num⟩
  · by_cases hq11 : q = 11
    · subst hq11; exact ⟨-1, 2, 0, 0, by norm_num⟩
    · have hJ211 : jacobiSym (2 : ℤ) 11 = -1 := by
        rw [jacobiSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight]; decide
      obtain ⟨f, hf_pos, hf_disc, hf_eval⟩ :=
        exists_posDef_ternaryForm_eval_eq_prime (d := 11) (rNeg := 2) (by decide) (by decide)
          (by decide) hJ211 hq hq2 hq11
      rw [← hf_eval]
      exact TernaryIntegral.TernaryForm.exists_sum_two_norm_neg_eleven_of_discriminant_eq_eleven
        hf_pos hf_disc ![0, 0, 1]

end Nat

end UniversalBinaryNormsSevenEleven

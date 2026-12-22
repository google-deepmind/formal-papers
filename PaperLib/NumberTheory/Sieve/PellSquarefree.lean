module

public import Mathlib.Data.Nat.Squarefree

import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Pell-Determinant Gap Bounds and Squarefree Values of Polynomials

This module establishes the Brahmagupta–Pell determinant method of Nagel and Erdős for bounding
large square divisors of quadratic polynomials $(u k + v)^2 + c$, together with applications to
squarefree values of quadratic and cubic polynomials:
* the Brahmagupta–Pell bilinear determinant invariants `Int.pellDetA` and `Int.pellDetB`, the
  polynomial identity $A_r^2 - r B^2 = (r y_1^2 - x_1^2)(r y_2^2 - x_2^2)$, and the Nagel–Erdős
  gap inequality $y_1 < c (x_2 - x_1)$ (`Int.lt_mul_sub_of_sq_add_eq`) for ordered positive
  integer solutions to $x^2 + c = r y^2$;
* telescoping floor-sum tail bounds (`Nat.div_sq_add_div_le_div_sub_one`, `Nat.sum_Ico_div_sq_le`),
  modulo-$p^2$ quadratic congruence root counts (`Int.card_filter_dvd_sq_add_le`), and the Pell
  large-square-divisor sieve bound (`Nat.card_filter_exists_large_sq_dvd_le`);
* the Nagel quadratic polynomial `Int.nagelQuadratic` ($2k^2 + 2k + 1$) and the infinitude of its
  squarefree values (`Int.exists_ge_squarefree_nagelQuadratic`,
  `Int.infinite_nat_squarefree_nagelQuadratic`);
* the reducible Erdős cubic `Int.erdosCubic` ($27k^3 - 1$), its cyclotomic quadratic factor
  `Int.erdosQuadratic` ($9k^2 + 3k + 1$), coprimality of the factors, and the squarefree
  characterization `Int.squarefree_erdosCubic_iff`.

## Main declarations

- `Int.pellDetA`, `Int.pellDetB`, `Int.pellDetA_sq_sub_mul_pellDetB_sq`,
  `Int.one_le_pellDetB_of_sq_add_eq`, `Int.add_one_le_pellDetA_of_sq_add_eq`,
  `Int.lt_mul_sub_of_sq_add_eq`: Brahmagupta–Pell determinant invariants, norm identity, and
  Nagel–Erdős gap inequality
- `Nat.div_sq_add_div_le_div_sub_one`, `Nat.sum_Ico_div_sq_le`, `Int.card_filter_dvd_sq_add_le`,
  `Nat.card_filter_exists_large_sq_dvd_le`: telescoping floor inequality, reciprocal-square floor
  tail bound, local modulo-$p^2$ congruence count, and Pell large-square sieve bound
- `Int.nagelQuadratic`, `Int.exists_ge_squarefree_nagelQuadratic`,
  `Int.infinite_nat_squarefree_nagelQuadratic`: Nagel quadratic polynomial and infinitude of its
  squarefree values
- `Int.erdosCubic`, `Int.erdosQuadratic`, `Int.isCoprime_three_mul_sub_one_erdosQuadratic`,
  `Int.squarefree_erdosCubic_iff`: reducible Erdős cubic, coprimality of linear and cyclotomic
  factors, and squarefree equivalence

## References

* Mohammed Seddik, *Index, Prime Ideal Factorization in simplest Quartic Fields and counting
  their discriminants*, arXiv:1801.02232 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Brahmagupta–Pell Determinants and the Nagel–Erdős Gap Inequality -/

namespace Int

/-- First Brahmagupta–Pell bilinear determinant invariant
$A_r(x_1, y_1, x_2, y_2) = r y_1 y_2 - x_1 x_2$. -/
def pellDetA (r x₁ y₁ x₂ y₂ : ℤ) : ℤ := r * y₁ * y₂ - x₁ * x₂

/-- Simp evaluation of `Int.pellDetA`. -/
@[simp, grind =]
theorem pellDetA_apply (r x₁ y₁ x₂ y₂ : ℤ) : pellDetA r x₁ y₁ x₂ y₂ = r * y₁ * y₂ - x₁ * x₂ := rfl

/-- Second Brahmagupta–Pell bilinear determinant invariant
$B(x_1, y_1, x_2, y_2) = x_2 y_1 - x_1 y_2$. -/
def pellDetB (x₁ y₁ x₂ y₂ : ℤ) : ℤ := x₂ * y₁ - x₁ * y₂

/-- Simp evaluation of `Int.pellDetB`. -/
@[simp, grind =]
theorem pellDetB_apply (x₁ y₁ x₂ y₂ : ℤ) : pellDetB x₁ y₁ x₂ y₂ = x₂ * y₁ - x₁ * y₂ := rfl

/-- Brahmagupta–Pell determinant identity: for all integers $r, x_1, y_1, x_2, y_2 \in \mathbb{Z}$,
$A_r(x_1, y_1, x_2, y_2)^2 - r B(x_1, y_1, x_2, y_2)^2 = (r y_1^2 - x_1^2)(r y_2^2 - x_2^2)$. -/
theorem pellDetA_sq_sub_mul_pellDetB_sq (r x₁ y₁ x₂ y₂ : ℤ) :
    (pellDetA r x₁ y₁ x₂ y₂) ^ 2 - r * (pellDetB x₁ y₁ x₂ y₂) ^ 2 =
      (r * y₁ ^ 2 - x₁ ^ 2) * (r * y₂ ^ 2 - x₂ ^ 2) := by
  simp only [pellDetA_apply, pellDetB_apply]; ring

/-- For integers $c, r, x_1, y_1, x_2, y_2 \in \mathbb{Z}$ with $1 \le c$, $1 \le r$,
$0 < x_1 < x_2$, $0 < y_1$, $0 < y_2$, $x_1^2 + c = r y_1^2$, and $x_2^2 + c = r y_2^2$, the
determinant $B(x_1, y_1, x_2, y_2)$ satisfies $1 \le B(x_1, y_1, x_2, y_2)$. -/
theorem one_le_pellDetB_of_sq_add_eq {c r x₁ y₁ x₂ y₂ : ℤ} (hc : 1 ≤ c) (hr : 1 ≤ r)
    (hx₁ : 0 < x₁) (hx : x₁ < x₂) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (h₁ : x₁ ^ 2 + c = r * y₁ ^ 2) (h₂ : x₂ ^ 2 + c = r * y₂ ^ 2) :
    1 ≤ pellDetB x₁ y₁ x₂ y₂ := by
  have hid : pellDetB x₁ y₁ x₂ y₂ * (r * (x₂ * y₁ + x₁ * y₂)) = c * x₂ ^ 2 - c * x₁ ^ 2 := by
    simp only [pellDetB_apply]; linear_combination -x₂ ^ 2 * h₁ + x₁ ^ 2 * h₂
  have hsq : x₁ ^ 2 < x₂ ^ 2 := by nlinarith
  have hpos : 0 < c * x₂ ^ 2 - c * x₁ ^ 2 := by nlinarith
  have hsum : 0 < x₂ * y₁ + x₁ * y₂ := by nlinarith
  have hrsum : 0 < r * (x₂ * y₁ + x₁ * y₂) := by nlinarith
  nlinarith

/-- For integers $c, r, x_1, y_1, x_2, y_2 \in \mathbb{Z}$ with $1 \le c$, $1 \le r$,
$0 < x_1 < x_2$, $0 < y_1$, $0 < y_2$, $x_1^2 + c = r y_1^2$, and $x_2^2 + c = r y_2^2$, the
determinant $A_r(x_1, y_1, x_2, y_2)$ satisfies $c + 1 \le A_r(x_1, y_1, x_2, y_2)$. -/
theorem add_one_le_pellDetA_of_sq_add_eq {c r x₁ y₁ x₂ y₂ : ℤ} (hc : 1 ≤ c) (hr : 1 ≤ r)
    (hx₁ : 0 < x₁) (hx : x₁ < x₂) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (h₁ : x₁ ^ 2 + c = r * y₁ ^ 2) (h₂ : x₂ ^ 2 + c = r * y₂ ^ 2) :
    c + 1 ≤ pellDetA r x₁ y₁ x₂ y₂ := by
  have hB := one_le_pellDetB_of_sq_add_eq hc hr hx₁ hx hy₁ hy₂ h₁ h₂
  have hidA : y₂ * pellDetA r x₁ y₁ x₂ y₂ = c * y₁ + x₂ * pellDetB x₁ y₁ x₂ y₂ := by
    simp only [pellDetA_apply, pellDetB_apply]; linear_combination -y₁ * h₂
  have hidSq := pellDetA_sq_sub_mul_pellDetB_sq r x₁ y₁ x₂ y₂
  rw [show r * y₁ ^ 2 - x₁ ^ 2 = c by linarith, show r * y₂ ^ 2 - x₂ ^ 2 = c by linarith] at hidSq
  have hA_pos : 0 < pellDetA r x₁ y₁ x₂ y₂ := by nlinarith
  have hB_sq : 1 ≤ r * (pellDetB x₁ y₁ x₂ y₂) ^ 2 := by nlinarith
  nlinarith

/-- Nagel–Erdős Pell gap inequality: for integers $c, r, x_1, y_1, x_2, y_2 \in \mathbb{Z}$ with
$1 \le c$, $1 \le r$, $0 < x_1 < x_2$, $0 < y_1$, $0 < y_2$, $x_1^2 + c = r y_1^2$, and
$x_2^2 + c = r y_2^2$, we have $y_1 < c (x_2 - x_1)$. -/
theorem lt_mul_sub_of_sq_add_eq {c r x₁ y₁ x₂ y₂ : ℤ} (hc : 1 ≤ c) (hr : 1 ≤ r)
    (hx₁ : 0 < x₁) (hx : x₁ < x₂) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (h₁ : x₁ ^ 2 + c = r * y₁ ^ 2) (h₂ : x₂ ^ 2 + c = r * y₂ ^ 2) :
    y₁ < c * (x₂ - x₁) := by
  have hB := one_le_pellDetB_of_sq_add_eq hc hr hx₁ hx hy₁ hy₂ h₁ h₂
  have hA := add_one_le_pellDetA_of_sq_add_eq hc hr hx₁ hx hy₁ hy₂ h₁ h₂
  have hgap : c * (x₂ - x₁) =
      (pellDetA r x₁ y₁ x₂ y₂ - c) * x₁ + r * pellDetB x₁ y₁ x₂ y₂ * y₁ := by
    simp only [pellDetA_apply, pellDetB_apply]; linear_combination x₂ * h₁
  have hAx : x₁ ≤ (pellDetA r x₁ y₁ x₂ y₂ - c) * x₁ := by nlinarith
  have hBy : r * y₁ ≤ pellDetB x₁ y₁ x₂ y₂ * (r * y₁) := by nlinarith
  nlinarith

/-- Active witness on `ℤ` for the Nagel–Erdős Pell gap hypotheses: $(x_1, y_1) = (1, 1)$ and
$(x_2, y_2) = (7, 5)$ solve $x^2 + 1 = 2 y^2$ with $1 < 1 \cdot (7 - 1)$. -/
theorem exists_pell_sq_add_eq_witness :
    ∃ c r x₁ y₁ x₂ y₂ : ℤ,
      1 ≤ c ∧ 1 ≤ r ∧ 0 < x₁ ∧ x₁ < x₂ ∧ 0 < y₁ ∧ 0 < y₂ ∧
        x₁ ^ 2 + c = r * y₁ ^ 2 ∧ x₂ ^ 2 + c = r * y₂ ^ 2 ∧ y₁ < c * (x₂ - x₁) :=
  ⟨1, 2, 1, 1, 7, 5, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

private lemma isCoprime_sq_of_prime_not_int_dvd {p : ℕ} {z : ℤ} (hp : Nat.Prime p)
    (hnd : ¬ (p : ℤ) ∣ z) : IsCoprime ((p ^ 2 : ℕ) : ℤ) z := by
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
  exact (hp.coprime_iff_not_dvd.mpr fun hd ↦ hnd (Int.ofNat_dvd_left.mpr hd)).pow_left 2

private lemma dvd_sub_or_dvd_add_of_prime_sq_dvd_sq_add {p : ℕ} {c x₁ x₂ : ℤ} (hp : Nat.Prime p)
    (hp2 : p ≠ 2) (hpc : ¬ (p : ℤ) ∣ c)
    (h1 : ((p ^ 2 : ℕ) : ℤ) ∣ (x₁ ^ 2 + c)) (h2 : ((p ^ 2 : ℕ) : ℤ) ∣ (x₂ ^ 2 + c)) :
    ((p ^ 2 : ℕ) : ℤ) ∣ (x₁ - x₂) ∨ ((p ^ 2 : ℕ) : ℤ) ∣ (x₁ + x₂) := by
  have hsub : ((p ^ 2 : ℕ) : ℤ) ∣ (x₁ - x₂) * (x₁ + x₂) :=
    (show (x₁ - x₂) * (x₁ + x₂) = (x₁ ^ 2 + c) - (x₂ ^ 2 + c) by ring) ▸ dvd_sub h1 h2
  by_cases hd1 : (p : ℤ) ∣ (x₁ - x₂)
  · by_cases hd2 : (p : ℤ) ∣ (x₁ + x₂)
    · have h2x : (p : ℤ) ∣ 2 * x₁ :=
        (show 2 * x₁ = (x₁ - x₂) + (x₁ + x₂) by ring) ▸ dvd_add hd1 hd2
      have hcop2 : IsCoprime (p : ℤ) 2 := by
        rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, hp.coprime_iff_not_dvd]
        exact fun hd ↦ hp2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one)
      have hx1 : (p : ℤ) ∣ x₁ := hcop2.dvd_of_dvd_mul_left h2x
      have hpc1 : (p : ℤ) ∣ (x₁ ^ 2 + c) := dvd_trans ⟨p, by push_cast; ring⟩ h1
      exact False.elim (hpc ((dvd_add_right (sq x₁ ▸ _root_.dvd_mul_of_dvd_left hx1 x₁)).mp hpc1))
    · exact Or.inl ((isCoprime_sq_of_prime_not_int_dvd hp hd2).dvd_of_dvd_mul_right hsub)
  · exact Or.inr ((isCoprime_sq_of_prime_not_int_dvd hp hd1).dvd_of_dvd_mul_left hsub)

/-- Local modulo-$p^2$ root-count bound: for integers $u, v, c \in \mathbb{Z}$, a natural number
$M \in \mathbb{N}$, and an odd prime $p$ dividing neither $u$ nor $c$, at most
$2(\lfloor M / p^2 \rfloor + 1)$ integers $k \in [1, M]$ satisfy $p^2 \mid ((u k + v)^2 + c)$. -/
theorem card_filter_dvd_sq_add_le (u v c : ℤ) (M : ℕ) {p : ℕ} (hp : Nat.Prime p)
    (hp2 : p ≠ 2) (hpu : ¬ (p : ℤ) ∣ u) (hpc : ¬ (p : ℤ) ∣ c) :
    ((Finset.Icc 1 M).filter (fun k : ℕ ↦
      ((p ^ 2 : ℕ) : ℤ) ∣ ((u * (k : ℤ) + v) ^ 2 + c))).card ≤
      2 * (M / p ^ 2 + 1) := by
  classical
  have eq_of_dvd_sub_of_div_eq {m k₁ k₂ : ℕ} (hm : 1 ≤ m)
      (hdvd : (m : ℤ) ∣ ((k₁ : ℤ) - (k₂ : ℤ))) (hdiv : k₁ / m = k₂ / m) : k₁ = k₂ := by
    rcases hdvd with ⟨q, hq⟩
    have h1 := Nat.div_add_mod k₁ m; have h2 := Nat.div_add_mod k₂ m; rw [hdiv] at h1
    have h3 : k₁ % m < m := Nat.mod_lt k₁ (by omega)
    have h4 : k₂ % m < m := Nat.mod_lt k₂ (by omega)
    have hlt1 : (k₁ : ℤ) - (k₂ : ℤ) < m := by omega
    have hlt2 : -(m : ℤ) < (k₁ : ℤ) - (k₂ : ℤ) := by omega
    have hq0 : q = 0 := by nlinarith
    have hzero : (k₁ : ℤ) - (k₂ : ℤ) = 0 := by rw [hq, hq0, mul_zero]
    omega
  rcases ((Finset.Icc 1 M).filter (fun k : ℕ ↦
    ((p ^ 2 : ℕ) : ℤ) ∣ ((u * (k : ℤ) + v) ^ 2 + c))).eq_empty_or_nonempty
    with hS | ⟨k₀, hk₀⟩
  · rw [hS, Finset.card_empty]; omega
  · have hk₀_mem := (Finset.mem_filter.mp hk₀).2
    have hcard : ((Finset.Icc 0 1) ×ˢ (Finset.Icc 0 (M / p ^ 2))).card = 2 * (M / p ^ 2 + 1) := by
      rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc, Nat.sub_zero, Nat.sub_zero]
    rw [← hcard]
    apply Finset.card_le_card_of_injOn (fun k : ℕ ↦
      (if ((p ^ 2 : ℕ) : ℤ) ∣ ((k : ℤ) - (k₀ : ℤ)) then 0 else 1, k / p ^ 2))
    · intro k hk
      have hk_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
      exact ⟨by split_ifs <;> omega, Nat.zero_le _, Nat.div_le_div_right hk_mem.2⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      have hk₁_f := Finset.mem_filter.mp (Finset.mem_coe.mp hk₁)
      have hk₂_f := Finset.mem_filter.mp (Finset.mem_coe.mp hk₂)
      have hfst := (Prod.ext_iff.mp heq).1; have hsnd := (Prod.ext_iff.mp heq).2
      have hp1 : 1 ≤ p ^ 2 := by have := hp.one_lt; nlinarith
      have hcop_u := isCoprime_sq_of_prime_not_int_dvd hp hpu
      by_cases hd₁ : ((p ^ 2 : ℕ) : ℤ) ∣ ((k₁ : ℤ) - (k₀ : ℤ))
      · have hd₂ : ((p ^ 2 : ℕ) : ℤ) ∣ ((k₂ : ℤ) - (k₀ : ℤ)) := by
          by_contra hnd₂; simp only [hd₁, hnd₂, ↓reduceIte] at hfst; omega
        exact eq_of_dvd_sub_of_div_eq hp1
          ((show (k₁ : ℤ) - (k₂ : ℤ) = ((k₁ : ℤ) - (k₀ : ℤ)) - ((k₂ : ℤ) - (k₀ : ℤ)) by ring) ▸
            dvd_sub hd₁ hd₂) hsnd
      · have hd₂ : ¬ ((p ^ 2 : ℕ) : ℤ) ∣ ((k₂ : ℤ) - (k₀ : ℤ)) := by
          intro hd₂; simp only [hd₁, hd₂, ↓reduceIte] at hfst; omega
        have hadd {k : ℕ} (hk : ((p ^ 2 : ℕ) : ℤ) ∣ ((u * (k : ℤ) + v) ^ 2 + c))
            (hnd : ¬ ((p ^ 2 : ℕ) : ℤ) ∣ ((k : ℤ) - (k₀ : ℤ))) :
            ((p ^ 2 : ℕ) : ℤ) ∣ ((u * (k : ℤ) + v) + (u * (k₀ : ℤ) + v)) :=
          (dvd_sub_or_dvd_add_of_prime_sq_dvd_sq_add hp hp2 hpc hk hk₀_mem).resolve_left fun h1 ↦
            hnd <| hcop_u.dvd_of_dvd_mul_left <| (show u * ((k : ℤ) - (k₀ : ℤ)) =
              (u * (k : ℤ) + v) - (u * (k₀ : ℤ) + v) by ring) ▸ h1
        have hu12 : ((p ^ 2 : ℕ) : ℤ) ∣ u * ((k₁ : ℤ) - (k₂ : ℤ)) :=
          (show u * ((k₁ : ℤ) - (k₂ : ℤ)) =
            ((u * (k₁ : ℤ) + v) + (u * (k₀ : ℤ) + v)) -
            ((u * (k₂ : ℤ) + v) + (u * (k₀ : ℤ) + v)) by ring) ▸
            dvd_sub (hadd hk₁_f.2 hd₁) (hadd hk₂_f.2 hd₂)
        exact eq_of_dvd_sub_of_div_eq hp1 (hcop_u.dvd_of_dvd_mul_left hu12) hsnd

end Int

/-! ### Floor-Sum Tail Bounds and Pell Large-Square Sieve Bound -/

namespace Nat

/-- Telescoping floor inequality: for natural numbers $M, n \in \mathbb{N}$ with $2 \le n$,
$\lfloor M / n^2 \rfloor + \lfloor M / n \rfloor \le \lfloor M / (n - 1) \rfloor$. -/
theorem div_sq_add_div_le_div_sub_one (M : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    M / n ^ 2 + M / n ≤ M / (n - 1) := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  have h1 : (M / n) * n ≤ M := Nat.div_mul_le_self M n
  have h2 : (M / n ^ 2) * n ≤ M / n := by
    rw [sq, ← Nat.div_div_eq_div_mul]; exact Nat.div_mul_le_self (M / n) n
  have h3 : (M / n ^ 2) * (n - 1) ≤ (M / n ^ 2) * n := Nat.mul_le_mul_left _ (by omega)
  have h4 : (M / n) * (n - 1) + M / n = (M / n) * n := by
    cases n with
    | zero => omega
    | succ k => simp only [Nat.add_sub_cancel, Nat.mul_succ]
  linarith

/-- Reciprocal-square floor tail bound: for natural numbers $M, P_0 \in \mathbb{N}$ with
$5 \le P_0$, $\sum_{n=5}^{P_0 - 1} \lfloor M / n^2 \rfloor \le \lfloor M / 4 \rfloor$. -/
theorem sum_Ico_div_sq_le (M : ℕ) {P₀ : ℕ} (hP : 5 ≤ P₀) :
    ∑ n ∈ Finset.Ico 5 P₀, (M / n ^ 2) ≤ M / 4 := by
  have h_add : (∑ n ∈ Finset.Ico 5 P₀, (M / n ^ 2)) + M / (P₀ - 1) ≤ M / 4 := by
    induction P₀, hP using Nat.le_induction with
    | base => simp only [Finset.Ico_self, Finset.sum_empty, zero_add, Nat.reduceSubDiff, le_refl]
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk, Nat.add_sub_cancel]
      have hstep := div_sq_add_div_le_div_sub_one M (n := k) (by omega)
      omega
  exact le_trans (Nat.le_add_right _ _) h_add

private lemma div_lt_div_of_sq_add_eq_mul_sq {u v c P₀ k₁ k₂ r y₁ y₂ : ℕ} (hu : 1 ≤ u)
    (hc : 1 ≤ c) (hP : 1 ≤ P₀) (hr : 1 ≤ r) (hk₁ : 1 ≤ k₁) (hlt : k₁ < k₂)
    (hy₁ : P₀ ≤ y₁) (hy₂ : P₀ ≤ y₂)
    (h1 : (u * k₁ + v) ^ 2 + c = r * y₁ ^ 2) (h2 : (u * k₂ + v) ^ 2 + c = r * y₂ ^ 2) :
    (c * (u * k₁ + v)) / P₀ < (c * (u * k₂ + v)) / P₀ := by
  have hx1_pos : (0 : ℤ) < ((u * k₁ + v : ℕ) : ℤ) := by have := Nat.mul_le_mul hu hk₁; omega
  have hx_lt : ((u * k₂ + v : ℕ) : ℤ) > ((u * k₁ + v : ℕ) : ℤ) := by
    have := Nat.mul_lt_mul_of_pos_left hlt (by omega : 0 < u); omega
  have h1_int : ((u * k₁ + v : ℕ) : ℤ) ^ 2 + (c : ℤ) = (r : ℤ) * (y₁ : ℤ) ^ 2 := by
    exact_mod_cast h1
  have h2_int : ((u * k₂ + v : ℕ) : ℤ) ^ 2 + (c : ℤ) = (r : ℤ) * (y₂ : ℤ) ^ 2 := by
    exact_mod_cast h2
  have hgap := Int.lt_mul_sub_of_sq_add_eq (c := (c : ℤ)) (r := (r : ℤ))
    (x₁ := ((u * k₁ + v : ℕ) : ℤ)) (y₁ := (y₁ : ℤ))
    (x₂ := ((u * k₂ + v : ℕ) : ℤ)) (y₂ := (y₂ : ℤ))
    (by omega) (by omega) hx1_pos hx_lt (by omega) (by omega) h1_int h2_int
  have hadd_le : c * (u * k₁ + v) + P₀ ≤ c * (u * k₂ + v) := by
    have hy1_int : (P₀ : ℤ) ≤ (y₁ : ℤ) := by exact_mod_cast hy₁
    have hgap' : ((c * (u * k₁ + v) + P₀ : ℕ) : ℤ) ≤ ((c * (u * k₂ + v) : ℕ) : ℤ) := by
      push_cast at hgap ⊢; linarith
    exact_mod_cast hgap'
  have h1' := Nat.div_le_div_right (c := P₀) hadd_le
  rw [Nat.add_div_right _ hP] at h1'; omega

/-- Pell large-square sieve bound: for natural numbers $u, v, c, M, P_0 \in \mathbb{N}$ with
$1 \le u$, $1 \le c$, and $1 \le P_0$, any finite subset $S \subseteq [1, M]$ of integers $k$ for
which there exists $y \ge P_0$ with $y^2 \mid ((u k + v)^2 + c)$ has cardinality at most
$\lfloor ((u M + v)^2 + c) / P_0^2 \rfloor \cdot (\lfloor c(u M + v) / P_0 \rfloor + 1)$. -/
theorem card_filter_exists_large_sq_dvd_le {u v c M P₀ : ℕ} (S : Finset ℕ) (hu : 1 ≤ u)
    (hc : 1 ≤ c) (hP : 1 ≤ P₀)
    (hS : ∀ k ∈ S, k ∈ Finset.Icc 1 M ∧ ∃ y : ℕ, P₀ ≤ y ∧ y ^ 2 ∣ ((u * k + v) ^ 2 + c)) :
    S.card ≤ (((u * M + v) ^ 2 + c) / P₀ ^ 2) * ((c * (u * M + v)) / P₀ + 1) := by
  classical
  set R := ((u * M + v) ^ 2 + c) / P₀ ^ 2; set Q := (c * (u * M + v)) / P₀
  have hcard : ((Finset.Icc 1 R) ×ˢ (Finset.Icc 0 Q)).card = R * (Q + 1) := by
    rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel_right, Nat.sub_zero]
  rw [← hcard]
  let getY (k : ℕ) : ℕ :=
    if h : ∃ y : ℕ, P₀ ≤ y ∧ y ^ 2 ∣ ((u * k + v) ^ 2 + c) then Classical.choose h else P₀
  let getR (k : ℕ) : ℕ := ((u * k + v) ^ 2 + c) / (getY k) ^ 2
  have hY_spec {k : ℕ} (hk : k ∈ S) : P₀ ≤ getY k ∧ (getY k) ^ 2 ∣ ((u * k + v) ^ 2 + c) := by
    dsimp only [getY]; rw [dite_eq_left_of_eq_true (eq_true (hS k hk).2)]
    exact Classical.choose_spec (hS k hk).2
  have hR_ge {k : ℕ} (hk : k ∈ S) : 1 ≤ getR k := by
    have hy_pos : 1 ≤ (getY k) ^ 2 := Nat.one_le_pow 2 (getY k) (le_trans hP (hY_spec hk).1)
    have hnum_pos : (getY k) ^ 2 ≤ (u * k + v) ^ 2 + c := Nat.le_of_dvd (by omega) (hY_spec hk).2
    exact (Nat.le_div_iff_mul_le hy_pos).mpr (by omega)
  apply Finset.card_le_card_of_injOn (fun k : ℕ ↦ (getR k, (c * (u * k + v)) / P₀))
  · intro k hk
    have hk_mem := Finset.mem_Icc.mp (hS k hk).1
    have huk_le : u * k + v ≤ u * M + v := Nat.add_le_add_right (Nat.mul_le_mul_left u hk_mem.2) v
    have hr_le : getR k ≤ R :=
      le_trans (Nat.div_le_div_left (Nat.pow_le_pow_left (hY_spec hk).1 2) (Nat.pow_pos (by omega)))
        (Nat.div_le_div_right (Nat.add_le_add_right (Nat.pow_le_pow_left huk_le 2) c))
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨hR_ge hk, hr_le⟩, ⟨Nat.zero_le _, Nat.div_le_div_right (Nat.mul_le_mul_left c huk_le)⟩⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    have hk₁_s := Finset.mem_coe.mp hk₁; have hk₂_s := Finset.mem_coe.mp hk₂
    have hk₁_mem := Finset.mem_Icc.mp (hS k₁ hk₁_s).1
    have hk₂_mem := Finset.mem_Icc.mp (hS k₂ hk₂_s).1
    have hr_eq : getR k₁ = getR k₂ := (Prod.ext_iff.mp heq).1
    have hq_eq : (c * (u * k₁ + v)) / P₀ = (c * (u * k₂ + v)) / P₀ := (Prod.ext_iff.mp heq).2
    have h1_nat : (u * k₁ + v) ^ 2 + c = getR k₁ * (getY k₁) ^ 2 :=
      (Nat.div_mul_cancel (hY_spec hk₁_s).2).symm
    have h2_nat : (u * k₂ + v) ^ 2 + c = getR k₁ * (getY k₂) ^ 2 :=
      hr_eq ▸ (Nat.div_mul_cancel (hY_spec hk₂_s).2).symm
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact False.elim <| (ne_of_lt (div_lt_div_of_sq_add_eq_mul_sq hu hc hP (hR_ge hk₁_s)
        hk₁_mem.1 hlt (hY_spec hk₁_s).1 (hY_spec hk₂_s).1 h1_nat h2_nat)) hq_eq
    · rfl
    · exact False.elim <| (ne_of_gt (div_lt_div_of_sq_add_eq_mul_sq hu hc hP (hR_ge hk₁_s)
        hk₂_mem.1 hgt (hY_spec hk₂_s).1 (hY_spec hk₁_s).1 h2_nat h1_nat)) hq_eq

end Nat

/-! ### Squarefree Values of the Nagel Quadratic and Reducible Erdős Cubic -/

namespace Int

/-- The Nagel quadratic polynomial $q_{\mathrm{Nagel}}(k) = 2k^2 + 2k + 1$. -/
def nagelQuadratic (k : ℤ) : ℤ := 2 * k ^ 2 + 2 * k + 1

/-- Simp evaluation of `Int.nagelQuadratic`. -/
@[simp, grind =]
theorem nagelQuadratic_apply (k : ℤ) : nagelQuadratic k = 2 * k ^ 2 + 2 * k + 1 := rfl

/-- Completing the square for `Int.nagelQuadratic`: $2(2k^2 + 2k + 1) = (2k + 1)^2 + 1$. -/
theorem two_mul_nagelQuadratic_eq (k : ℤ) :
    2 * nagelQuadratic k = (2 * k + 1) ^ 2 + 1 := by
  simp only [nagelQuadratic_apply]; ring

/-- For every integer $k \in \mathbb{Z}$, $2 \nmid (2k^2 + 2k + 1)$. -/
theorem not_two_dvd_nagelQuadratic (k : ℤ) : ¬ (2 : ℤ) ∣ nagelQuadratic k := by
  have hodd : nagelQuadratic k = 2 * (k ^ 2 + k) + 1 := by simp only [nagelQuadratic_apply]; ring
  rw [hodd]; omega

/-- For every integer $k \in \mathbb{Z}$, $3 \nmid (2k^2 + 2k + 1)$. -/
theorem not_three_dvd_nagelQuadratic (k : ℤ) : ¬ (3 : ℤ) ∣ nagelQuadratic k := by
  intro hd
  rcases two_mul_nagelQuadratic_eq k ▸ _root_.dvd_mul_of_dvd_right hd 2 with ⟨q, hq⟩
  rcases (show (2 * k + 1) % 3 = 0 ∨ (2 * k + 1) % 3 = 1 ∨ (2 * k + 1) % 3 = 2 by omega)
    with h0 | h1 | h2
  · have : ((2 * k + 1) ^ 2 + 1) % 3 = 1 := by rw [sq, Int.add_emod, Int.mul_emod, h0]; decide
    omega
  · have : ((2 * k + 1) ^ 2 + 1) % 3 = 2 := by rw [sq, Int.add_emod, Int.mul_emod, h1]; decide
    omega
  · have : ((2 * k + 1) ^ 2 + 1) % 3 = 2 := by rw [sq, Int.add_emod, Int.mul_emod, h2]; decide
    omega

/-- Positive witness on `ℤ`: `nagelQuadratic 1 = 5` is squarefree. -/
theorem squarefree_nagelQuadratic_one : Squarefree (nagelQuadratic 1) := by
  rw [← Int.squarefree_natAbs]
  exact (by decide : Nat.Prime 5).squarefree

/-- Negative witness on `ℤ`: `nagelQuadratic 3 = 25` is not squarefree. -/
theorem not_squarefree_nagelQuadratic_three : ¬ Squarefree (nagelQuadratic 3) :=
  fun h ↦ absurd (Int.isUnit_iff.mp (h 5 ⟨1, by decide⟩)) (by decide)

private lemma not_int_dvd_of_gt {p : ℕ} (a : ℕ) (ha : 1 ≤ a) (hgt : a < p) :
    ¬ (p : ℤ) ∣ (a : ℤ) := by
  intro hd; have := Nat.le_of_dvd ha (Int.ofNat_dvd.mp hd); omega

/-- For every $N \in \mathbb{N}$, there exists $k \in \mathbb{N}$ with $N \le k$ such that
`nagelQuadratic (k : ℤ)` ($= 2k^2 + 2k + 1$) is squarefree. -/
theorem exists_ge_squarefree_nagelQuadratic (N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ Squarefree (nagelQuadratic (k : ℤ)) := by
  classical
  set N₁ := max N 100; have hN₁ : 100 ≤ N₁ := le_max_right N 100
  set P₀ := N₁ ^ 4; set M := N₁ ^ 5
  have hP1 : 1 ≤ P₀ := Nat.one_le_pow 4 N₁ (by omega)
  have hN_le_P : N₁ ≤ P₀ := by
    simpa only [pow_one] using
      Nat.pow_le_pow_right (n := N₁) (by omega) (i := 1) (j := 4) (by omega)
  have hN3_le_P : N₁ ^ 3 ≤ P₀ :=
    Nat.pow_le_pow_right (n := N₁) (by omega) (i := 3) (j := 4) (by omega)
  have hP₀ : 5 ≤ P₀ := by
    have : 100 ^ 3 ≤ P₀ := le_trans (Nat.pow_le_pow_left hN₁ 3) hN3_le_P; omega
  have hM1 : 1 ≤ M := Nat.one_le_pow 5 N₁ (by omega)
  set B₀ := Finset.Icc 1 (N₁ - 1)
  set B₁ := ((Finset.Ico 5 P₀).filter (fun p : ℕ ↦
      Nat.Prime p ∧ p ≠ 2 ∧ ¬ (p : ℤ) ∣ (2 : ℤ) ∧ ¬ (p : ℤ) ∣ (1 : ℤ))).biUnion
      (fun p : ℕ ↦ (Finset.Icc 1 M).filter (fun k : ℕ ↦
        ((p ^ 2 : ℕ) : ℤ) ∣ (((2 : ℤ) * (k : ℤ) + 1) ^ 2 + 1)))
  set B₂ := ((Finset.Icc 1 M).filter (fun k : ℕ ↦ ¬ Squarefree (nagelQuadratic (k : ℤ)))) \ B₁
  have hB₀_card : B₀.card ≤ N₁ - 1 := by rw [Nat.card_Icc]; omega
  have hB₁_card : B₁.card ≤ 2 * (M / 4 + P₀) := by
    have h_sum_add : ∑ n ∈ Finset.Ico 5 P₀, (M / n ^ 2 + 1) ≤ M / 4 + P₀ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
      have := Nat.sum_Ico_div_sq_le M hP₀; omega
    calc B₁.card
      _ ≤ ∑ p ∈ (Finset.Ico 5 P₀).filter (fun p : ℕ ↦
          Nat.Prime p ∧ p ≠ 2 ∧ ¬ (p : ℤ) ∣ (2 : ℤ) ∧ ¬ (p : ℤ) ∣ (1 : ℤ)),
          2 * (M / p ^ 2 + 1) := Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun p hp ↦ by
        rcases (Finset.mem_filter.mp hp).2 with ⟨hp_pr, hp2, hpu, hpc⟩
        exact card_filter_dvd_sq_add_le 2 1 1 M hp_pr hp2 hpu hpc
      _ ≤ ∑ p ∈ Finset.Ico 5 P₀, 2 * (M / p ^ 2 + 1) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ 2 * (M / 4 + P₀) := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left 2 h_sum_add
  have hB₂_card : B₂.card ≤ (((2 * M + 1) ^ 2 + 1) / P₀ ^ 2) * ((1 * (2 * M + 1)) / P₀ + 1) := by
    apply Nat.card_filter_exists_large_sq_dvd_le B₂ (by omega) (by omega) hP1
    intro k hk; rw [Finset.mem_sdiff, Finset.mem_filter] at hk; refine ⟨hk.1.1, ?_⟩
    have hnsqf : ¬ Squarefree (nagelQuadratic (k : ℤ)) := hk.1.2
    rw [← Int.squarefree_natAbs, Nat.squarefree_iff_prime_squarefree] at hnsqf
    push Not at hnsqf; rcases hnsqf with ⟨p, hp, hdvd⟩
    have hdvd_int : ((p ^ 2 : ℕ) : ℤ) ∣ nagelQuadratic (k : ℤ) := by
      rw [sq, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
      simpa only [sq, Int.natAbs_mul] using hdvd
    have hp_dvd : (p : ℤ) ∣ nagelQuadratic (k : ℤ) := dvd_trans ⟨p, by push_cast; ring⟩ hdvd_int
    have hp2 : p ≠ 2 := by rintro rfl; exact not_two_dvd_nagelQuadratic k hp_dvd
    have hp3 : p ≠ 3 := by rintro rfl; exact not_three_dvd_nagelQuadratic k hp_dvd
    have hp5 : 5 ≤ p := by
      have := hp.two_le; by_contra hlt
      rcases (show p = 2 ∨ p = 3 ∨ p = 4 by omega) with rfl | rfl | rfl
      · exact hp2 rfl
      · exact hp3 rfl
      · exact absurd hp (by decide)
    have hdvd2 : ((p ^ 2 : ℕ) : ℤ) ∣ ((2 * (k : ℤ) + 1) ^ 2 + 1) := by
      rw [← two_mul_nagelQuadratic_eq]; exact _root_.dvd_mul_of_dvd_right hdvd_int 2
    have hdvd_nat : p ^ 2 ∣ ((2 * k + 1) ^ 2 + 1) := Int.ofNat_dvd.mp (by push_cast; exact hdvd2)
    refine ⟨p, ?_, hdvd_nat⟩; by_contra hlt; push Not at hlt
    exact hk.2 <| Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp5, hlt⟩,
      hp, hp2, not_int_dvd_of_gt 2 (by omega) (by omega),
      not_int_dvd_of_gt 1 (by omega) (by omega)⟩,
      Finset.mem_filter.mpr ⟨hk.1.1, by exact_mod_cast hdvd_nat⟩⟩
  have hR_le : ((2 * M + 1) ^ 2 + 1) / P₀ ^ 2 ≤ 10 * N₁ ^ 2 := by
    apply Nat.div_le_of_le_mul; have := Nat.pow_le_pow_left (by omega : 2 * M + 1 ≤ 3 * M) 2
    have : (3 * M) ^ 2 + M ^ 2 = P₀ ^ 2 * (10 * N₁ ^ 2) := by dsimp only [M, P₀]; ring
    have := Nat.one_le_pow 2 M hM1; omega
  have hQ_le : (1 * (2 * M + 1)) / P₀ + 1 ≤ 4 * N₁ := by
    have : (1 * (2 * M + 1)) / P₀ ≤ 3 * N₁ :=
      Nat.div_le_of_le_mul (by have : P₀ * (3 * N₁) = 3 * M := by dsimp only [M, P₀]; ring
                               omega)
    omega
  have hB₂_le : B₂.card ≤ 40 * P₀ := by
    have := Nat.mul_le_mul hR_le hQ_le; have : (10 * N₁ ^ 2) * (4 * N₁) = 40 * N₁ ^ 3 := by ring
    omega
  have hunion_card : (B₀ ∪ B₁ ∪ B₂).card < (Finset.Icc 1 M).card := by
    have := le_trans (Finset.card_union_le (B₀ ∪ B₁) B₂)
      (Nat.add_le_add_right (Finset.card_union_le B₀ B₁) _)
    rw [Nat.card_Icc]; have := Nat.div_mul_le_self M 4
    have : 100 * P₀ ≤ M :=
      (show M = N₁ * P₀ by dsimp only [M, P₀]; ring) ▸ Nat.mul_le_mul_right P₀ hN₁
    omega
  rcases Finset.exists_mem_notMem_of_card_lt_card hunion_card with ⟨k, hkI, hk_not⟩
  simp only [Finset.mem_union, not_or] at hk_not
  have hk_ge_N₁ : N₁ ≤ k := by
    have := Finset.mem_Icc.mp hkI
    have : ¬ (1 ≤ k ∧ k ≤ N₁ - 1) := by simpa only [B₀, Finset.mem_Icc] using hk_not.1.1
    omega
  refine ⟨k, le_trans (le_max_left N 100) hk_ge_N₁, by_contra fun hnsqf ↦ ?_⟩
  have hk_filt : k ∈ (Finset.Icc 1 M).filter (fun k : ℕ ↦ ¬ Squarefree (nagelQuadratic (k : ℤ))) :=
    Finset.mem_filter.mpr ⟨hkI, hnsqf⟩
  exact if hkB₁ : k ∈ B₁ then hk_not.1.2 hkB₁ else hk_not.2 (Finset.mem_sdiff.mpr ⟨hk_filt, hkB₁⟩)

/-- Infinitude of squarefree values of the Nagel quadratic:
`{k : ℕ | Squarefree (nagelQuadratic (k : ℤ))}` is infinite. -/
theorem infinite_nat_squarefree_nagelQuadratic :
    {k : ℕ | Squarefree (nagelQuadratic (k : ℤ))}.Infinite := by
  rw [Set.infinite_iff_exists_gt]; intro n
  rcases exists_ge_squarefree_nagelQuadratic (n + 1) with ⟨k, hnk, hsqf⟩
  exact ⟨k, hsqf, by omega⟩

/-- The reducible Erdős cubic polynomial $c_{\mathrm{Erdos}}(k) = 27k^3 - 1$. -/
def erdosCubic (k : ℤ) : ℤ := 27 * k ^ 3 - 1

/-- Simp evaluation of `Int.erdosCubic`. -/
@[simp, grind =]
theorem erdosCubic_apply (k : ℤ) : erdosCubic k = 27 * k ^ 3 - 1 := rfl

/-- The cyclotomic quadratic factor $q_{\mathrm{Erdos}}(k) = 9k^2 + 3k + 1$ of $27k^3 - 1$. -/
def erdosQuadratic (k : ℤ) : ℤ := 9 * k ^ 2 + 3 * k + 1

/-- Simp evaluation of `Int.erdosQuadratic`. -/
@[simp, grind =]
theorem erdosQuadratic_apply (k : ℤ) : erdosQuadratic k = 9 * k ^ 2 + 3 * k + 1 := rfl

/-- Factorization of the Erdős cubic: $27k^3 - 1 = (3k - 1)(9k^2 + 3k + 1)$. -/
theorem erdosCubic_eq_mul_erdosQuadratic (k : ℤ) :
    erdosCubic k = (3 * k - 1) * erdosQuadratic k := by
  simp only [erdosCubic_apply, erdosQuadratic_apply]; ring

/-- Completing the square for `Int.erdosQuadratic`: $4(9k^2 + 3k + 1) = (6k + 1)^2 + 3$. -/
theorem four_mul_erdosQuadratic_eq (k : ℤ) :
    4 * erdosQuadratic k = (6 * k + 1) ^ 2 + 3 := by
  simp only [erdosQuadratic_apply]; ring

/-- For every integer $k \in \mathbb{Z}$, $3 \nmid (9k^2 + 3k + 1)$. -/
theorem not_three_dvd_erdosQuadratic (k : ℤ) : ¬ (3 : ℤ) ∣ erdosQuadratic k := by
  have hmod : erdosQuadratic k = 3 * (3 * k ^ 2 + k) + 1 := by
    simp only [erdosQuadratic_apply]; ring
  rw [hmod]; omega

/-- Coprimality of the linear and cyclotomic factors of $27k^3 - 1$: for every $k \in \mathbb{Z}$,
`IsCoprime (3 * k - 1) (erdosQuadratic k)`. -/
theorem isCoprime_three_mul_sub_one_erdosQuadratic (k : ℤ) :
    IsCoprime (3 * k - 1) (erdosQuadratic k) := by
  refine isCoprime_of_prime_dvd (fun ⟨h1, _⟩ ↦ by omega) fun p hp hp1 hp2 ↦ ?_
  have hlin : erdosQuadratic k - (3 * k + 2) * (3 * k - 1) = 3 := by
    simp only [erdosQuadratic_apply]; ring
  have hp3 : p ∣ 3 := hlin ▸ dvd_sub hp2 (_root_.dvd_mul_of_dvd_right hp1 (3 * k + 2))
  have hp_nat : p.natAbs.Prime := Int.prime_iff_natAbs_prime.mp hp
  have hdvd_nat : p.natAbs ∣ 3 := Int.natAbs_dvd_natAbs.mpr hp3
  have heq : p.natAbs = 3 :=
    ((Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 3) hp_nat.ne_one).mp hdvd_nat).symm
  have h3p : (3 : ℤ) ∣ p := by have h := Int.natAbs_dvd_self (a := p); rwa [heq] at h
  exact not_three_dvd_erdosQuadratic k (dvd_trans h3p hp2)

/-- Squarefree characterization for the reducible Erdős cubic: $27k^3 - 1$ is squarefree if and
only if both $3k - 1$ and $9k^2 + 3k + 1$ are squarefree. -/
theorem squarefree_erdosCubic_iff (k : ℤ) :
    Squarefree (erdosCubic k) ↔ Squarefree (3 * k - 1) ∧ Squarefree (erdosQuadratic k) := by
  rw [erdosCubic_eq_mul_erdosQuadratic, ← Int.squarefree_natAbs, Int.natAbs_mul,
    Nat.squarefree_mul (Int.isCoprime_iff_nat_coprime.mp
      (isCoprime_three_mul_sub_one_erdosQuadratic k)),
    Int.squarefree_natAbs, Int.squarefree_natAbs]

/-- Positive witness on `ℤ`: `erdosCubic 1 = 26` is squarefree. -/
theorem squarefree_erdosCubic_one : Squarefree (erdosCubic 1) := by
  rw [squarefree_erdosCubic_iff, ← Int.squarefree_natAbs, ← Int.squarefree_natAbs]
  exact ⟨(by decide : Nat.Prime 2).squarefree, (by decide : Nat.Prime 13).squarefree⟩

/-- Negative witness on `ℤ`: `erdosCubic 3 = 728` is not squarefree. -/
theorem not_squarefree_erdosCubic_three : ¬ Squarefree (erdosCubic 3) :=
  fun h ↦ absurd (Int.isUnit_iff.mp (h 2 ⟨182, by decide⟩)) (by decide)

end Int

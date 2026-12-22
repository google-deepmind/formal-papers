module

public import PaperLib.Combinatorics.Enumerative.PartMultiplicity.BivariateJacobi
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# MacMahon's $k = 2$ Divisor-Sum Formula and Ramanujan's $\sigma_1$ Convolution

This module formalizes MacMahon's divisor-sum identity for
`PaperLib.Nat.Partition.partMultSum 2 n` and Ramanujan's convolution identity for
`ArithmeticFunction.sigma 1` from the bivariate Chebyshev generating relation
`PaperLib.Nat.Partition.coeff_macMahonChebyshev_series_jacobiCubeSeries`:

- **Initial $W$-coefficients of `PaperLib.Nat.Partition.macMahonChebyshev`**:
  Evaluates `[W^0] P_n(W)`, `3 * [W^1] P_n(W)`, and `30 * [W^2] P_n(W)` explicitly in terms of
  triangular numbers $t_n = n(n + 1)/2 = \binom{n + 1}{2}$.
- **Formal differential identities in `PowerSeries`**:
  Extracts `[W^1]` and `[W^2]` from `coeff_macMahonChebyshev_series_jacobiCubeSeries` to prove
  $X \frac{d}{d X} J(X) = -3 J(X) A_1(X)$ (for `jacobiCubeSeries` and `pentagonalSeries ^ 3`) and
  $10 A_2(X) = 3 A_1(X)^2 - X A_1'(X) + A_1(X)$ over every commutative ring `R`.
- **Convolution decomposition of $A_1(X)^2$**:
  Proves $6 \sum_{m = 1}^{d - 1} m(d - m) = d^3 - d$ and decomposes the finite divisor-sum
  convolution $\sum_{j = 1}^{n - 1} \sigma_1(j) \sigma_1(n - j)$ into strict-chain contributions
  $2\, \mathfrak{m}(2; n)$ plus the diagonal sum $\frac{1}{6}(\sigma_3(n) - \sigma_1(n))$.
- **MacMahon's $k = 2$ formula, Ramanujan's $\sigma_1$ convolution, and small witnesses**:
  Combines coefficient extraction from $10 A_2(X) = 3 A_1(X)^2 - X A_1'(X) + A_1(X)$ with the
  $A_1(X)^2$ decomposition to derive $8\, \mathfrak{m}(2; n) = (-2n + 1)\sigma_1(n) + \sigma_3(n)$
  and $12 \sum_{j = 1}^{n - 1} \sigma_1(j)\sigma_1(n - j) = 5\sigma_3(n) - (6n - 1)\sigma_1(n)$,
  together with subtraction-free `ℕ` versions and concrete evaluations for `3 ≤ n ≤ 7`.

## Main declarations

- `PaperLib.Nat.Partition.coeff_macMahonChebyshev_zero`,
  `PaperLib.Nat.Partition.three_mul_coeff_macMahonChebyshev_one`,
  `PaperLib.Nat.Partition.three_mul_coeff_macMahonChebyshev_one_choose`,
  `PaperLib.Nat.Partition.thirty_mul_coeff_macMahonChebyshev_two`,
  `PaperLib.Nat.Partition.thirty_mul_coeff_macMahonChebyshev_two_choose`: initial $W$-coefficients
  of `macMahonChebyshev n`.
- `PaperLib.Nat.Partition.coeff_jacobiCubeSeries_mul_partMultSeries`,
  `PaperLib.Nat.Partition.X_mul_derivative_jacobiCubeSeries`,
  `PaperLib.Nat.Partition.X_mul_derivative_pentagonalSeries_cube`,
  `PaperLib.Nat.Partition.thirty_mul_jacobiCubeSeries_mul_partMultSeries_two`,
  `PaperLib.Nat.Partition.ten_mul_partMultSeries_two`: formal differential identities for
  `jacobiCubeSeries`, `pentagonalSeries ^ 3`, and `partMultSeries`.
- `PaperLib.Nat.Partition.six_mul_sum_Ico_mul_sub`,
  `PaperLib.Nat.Partition.six_mul_sum_Ico_mul_sub_int`,
  `PaperLib.Nat.Partition.coeff_partMultSeries_one_sq`,
  `PaperLib.Nat.Partition.six_mul_sum_sigma_conv_add`,
  `PaperLib.Nat.Partition.six_mul_sum_sigma_conv`,
  `PaperLib.Nat.Partition.six_mul_sum_sigma_conv_int`: convolution decomposition of $A_1(X)^2$.
- `PaperLib.Nat.Partition.ten_mul_partMultSum_two_int`,
  `PaperLib.Nat.Partition.ten_mul_partMultSum_two_add`,
  `PaperLib.Nat.Partition.eight_mul_partMultSum_two_int`,
  `PaperLib.Nat.Partition.eight_mul_partMultSum_two_add`,
  `PaperLib.Nat.Partition.twelve_mul_sum_sigma_conv_int`,
  `PaperLib.Nat.Partition.twelve_mul_sum_sigma_conv_add`,
  `PaperLib.Nat.Partition.partMultSum_two_three`, `PaperLib.Nat.Partition.partMultSum_two_four`,
  `PaperLib.Nat.Partition.partMultSum_two_five`, `PaperLib.Nat.Partition.partMultSum_two_six`,
  `PaperLib.Nat.Partition.partMultSum_two_seven`: MacMahon's $k = 2$ divisor-sum formula,
  Ramanujan's $\sigma_1$ convolution identity, and small-value witnesses.

## References

* Ken Ono, Ajit Singh, *Remarks on MacMahon's q-series*, arXiv:2402.08783 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open PowerSeries (X C coeff pentagonalSeries jacobiCubeSeries)
open Nat (Partition)
open Nat.Partition
open scoped Finset PowerSeries

namespace PaperLib.Nat.Partition

/-! ### Section 1: Initial W-Coefficients of macMahonChebyshev -/

section ChebyshevCoefficients

private lemma two_mul_nat_tri (m : ℕ) : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))

private lemma two_mul_int_tri (m : ℕ) :
    (2 : ℤ) * ((m * (m + 1) / 2 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by
  exact_mod_cast two_mul_nat_tri m

private lemma coeff_zero_macMahonChebyshev_add_two (n : ℕ) :
    (macMahonChebyshev (n + 2)).coeff 0 =
      -2 * (macMahonChebyshev (n + 1)).coeff 0 - (macMahonChebyshev n).coeff 0 := by
  rw [macMahonChebyshev_add_two, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_sub,
    Polynomial.coeff_X_mul_zero, zero_sub,
    show (2 : Polynomial ℤ) = Polynomial.C 2 from rfl, Polynomial.coeff_C_mul]
  ring

private lemma coeff_succ_macMahonChebyshev_add_two (n j : ℕ) :
    (macMahonChebyshev (n + 2)).coeff (j + 1) =
      (macMahonChebyshev (n + 1)).coeff j - 2 * (macMahonChebyshev (n + 1)).coeff (j + 1) -
        (macMahonChebyshev n).coeff (j + 1) := by
  rw [macMahonChebyshev_add_two, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_sub,
    Polynomial.coeff_X_mul, show (2 : Polynomial ℤ) = Polynomial.C 2 from rfl,
    Polynomial.coeff_C_mul]

/-- Constant $W$-coefficient of `PaperLib.Nat.Partition.macMahonChebyshev n`:
$[W^0] P_n(W) = (-1)^n (2 n + 1)$. -/
theorem coeff_macMahonChebyshev_zero (n : ℕ) :
    (macMahonChebyshev n).coeff 0 = (-1 : ℤ) ^ n * (2 * (n : ℤ) + 1) := by
  suffices h :
      (macMahonChebyshev n).coeff 0 = (-1 : ℤ) ^ n * (2 * (n : ℤ) + 1) ∧
        (macMahonChebyshev (n + 1)).coeff 0 =
          (-1 : ℤ) ^ (n + 1) * (2 * ((n + 1 : ℕ) : ℤ) + 1) from h.1
  induction n with
  | zero =>
    refine ⟨by simp [macMahonChebyshev_zero], ?_⟩
    rw [macMahonChebyshev_one]
    norm_num
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [coeff_zero_macMahonChebyshev_add_two, ih.1, ih.2]
    push_cast
    ring

/-- Linear $W$-coefficient of `PaperLib.Nat.Partition.macMahonChebyshev n`:
$3\, [W^1] P_n(W) = -(-1)^n (2 n + 1)\, n(n + 1)/2$. -/
theorem three_mul_coeff_macMahonChebyshev_one (n : ℕ) :
    3 * (macMahonChebyshev n).coeff 1 =
      -(-1 : ℤ) ^ n * (2 * (n : ℤ) + 1) * ((n * (n + 1) / 2 : ℕ) : ℤ) := by
  suffices h :
      (3 * (macMahonChebyshev n).coeff 1 =
        -(-1 : ℤ) ^ n * (2 * (n : ℤ) + 1) * ((n * (n + 1) / 2 : ℕ) : ℤ)) ∧
        (3 * (macMahonChebyshev (n + 1)).coeff 1 =
          -(-1 : ℤ) ^ (n + 1) * (2 * ((n + 1 : ℕ) : ℤ) + 1) *
            (((n + 1) * (n + 1 + 1) / 2 : ℕ) : ℤ)) from h.1
  induction n with
  | zero =>
    refine ⟨by simp [macMahonChebyshev_zero, Polynomial.coeff_one], ?_⟩
    rw [macMahonChebyshev_one]
    norm_num
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have hstep : 3 * (macMahonChebyshev (n + 2)).coeff 1 =
        3 * (macMahonChebyshev (n + 1)).coeff 0 - 2 * (3 * (macMahonChebyshev (n + 1)).coeff 1) -
          3 * (macMahonChebyshev n).coeff 1 := by
      rw [coeff_succ_macMahonChebyshev_add_two]
      ring
    rw [hstep, coeff_macMahonChebyshev_zero, ih.1, ih.2]
    refine mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) ?_
    have h2 :
        2 * (3 * ((-1 : ℤ) ^ (n + 1) * (2 * ↑(n + 1) + 1)) -
            2 * (-(-1 : ℤ) ^ (n + 1) * (2 * ↑(n + 1) + 1) * ↑((n + 1) * (n + 1 + 1) / 2)) -
            -(-1 : ℤ) ^ n * (2 * ↑n + 1) * ↑(n * (n + 1) / 2)) =
          6 * (-1 : ℤ) ^ (n + 1) * (2 * ↑(n + 1) + 1) +
            2 * (-1 : ℤ) ^ (n + 1) * (2 * ↑(n + 1) + 1) *
              (2 * ((n + 1) * (n + 1 + 1) / 2 : ℕ) : ℤ) +
            (-1 : ℤ) ^ n * (2 * ↑n + 1) * (2 * (n * (n + 1) / 2 : ℕ) : ℤ) := by
      ring
    have h2' :
        2 * (-(-1 : ℤ) ^ (n + 2) * (2 * ↑(n + 2) + 1) * ↑((n + 2) * (n + 2 + 1) / 2)) =
          -(-1 : ℤ) ^ (n + 2) * (2 * ↑(n + 2) + 1) *
            (2 * ((n + 2) * (n + 2 + 1) / 2 : ℕ) : ℤ) := by
      ring
    rw [h2, h2', two_mul_int_tri n, two_mul_int_tri (n + 1), two_mul_int_tri (n + 2)]
    push_cast
    ring

/-- Binomial-coefficient form of `PaperLib.Nat.Partition.three_mul_coeff_macMahonChebyshev_one`:
$3\, [W^1] P_n(W) = -(-1)^n (2 n + 1) \binom{n + 1}{2}$. -/
theorem three_mul_coeff_macMahonChebyshev_one_choose (n : ℕ) :
    3 * (macMahonChebyshev n).coeff 1 =
      -(-1 : ℤ) ^ n * (2 * (n : ℤ) + 1) * (Nat.choose (n + 1) 2 : ℤ) := by
  rw [three_mul_coeff_macMahonChebyshev_one, Nat.choose_two_right, Nat.add_sub_cancel,
    Nat.mul_comm (n + 1) n]

/-- Quadratic $W$-coefficient of `PaperLib.Nat.Partition.macMahonChebyshev n`:
$30\, [W^2] P_n(W) = (-1)^n (2 n + 1)\, \bigl(n(n + 1)/2\bigr)\bigl(n(n + 1)/2 - 1\bigr)$. -/
theorem thirty_mul_coeff_macMahonChebyshev_two (n : ℕ) :
    30 * (macMahonChebyshev n).coeff 2 =
      (-1 : ℤ) ^ n * (2 * (n : ℤ) + 1) * ((n * (n + 1) / 2 : ℕ) : ℤ) *
        (((n * (n + 1) / 2 : ℕ) : ℤ) - 1) := by
  suffices h :
      (30 * (macMahonChebyshev n).coeff 2 =
        (-1 : ℤ) ^ n * (2 * (n : ℤ) + 1) * ((n * (n + 1) / 2 : ℕ) : ℤ) *
          (((n * (n + 1) / 2 : ℕ) : ℤ) - 1)) ∧
        (30 * (macMahonChebyshev (n + 1)).coeff 2 =
          (-1 : ℤ) ^ (n + 1) * (2 * ((n + 1 : ℕ) : ℤ) + 1) *
            (((n + 1) * (n + 1 + 1) / 2 : ℕ) : ℤ) *
            ((((n + 1) * (n + 1 + 1) / 2 : ℕ) : ℤ) - 1)) from h.1
  induction n with
  | zero =>
    refine ⟨by simp [macMahonChebyshev_zero, Polynomial.coeff_one], ?_⟩
    rw [macMahonChebyshev_one]
    simp [Polynomial.coeff_X]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have hstep : 30 * (macMahonChebyshev (n + 2)).coeff 2 =
        10 * (3 * (macMahonChebyshev (n + 1)).coeff 1) -
          2 * (30 * (macMahonChebyshev (n + 1)).coeff 2) -
          30 * (macMahonChebyshev n).coeff 2 := by
      rw [coeff_succ_macMahonChebyshev_add_two]
      ring
    rw [hstep, three_mul_coeff_macMahonChebyshev_one, ih.1, ih.2]
    refine mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) ?_
    set t0 : ℤ := ((n * (n + 1) / 2 : ℕ) : ℤ)
    set t1 : ℤ := (((n + 1) * (n + 1 + 1) / 2 : ℕ) : ℤ)
    set t2 : ℤ := (((n + 2) * (n + 2 + 1) / 2 : ℕ) : ℤ)
    have h4L :
        4 * (10 * (-(-1 : ℤ) ^ (n + 1) * (2 * ↑(n + 1) + 1) * t1) -
            2 * ((-1 : ℤ) ^ (n + 1) * (2 * ↑(n + 1) + 1) * t1 * (t1 - 1)) -
            (-1 : ℤ) ^ n * (2 * ↑n + 1) * t0 * (t0 - 1)) =
          -20 * (-1 : ℤ) ^ (n + 1) * (2 * ↑(n + 1) + 1) * (2 * t1) -
            2 * (-1 : ℤ) ^ (n + 1) * (2 * ↑(n + 1) + 1) * (2 * t1) * (2 * t1 - 2) -
            (-1 : ℤ) ^ n * (2 * ↑n + 1) * (2 * t0) * (2 * t0 - 2) := by
      ring
    have h4R :
        4 * ((-1 : ℤ) ^ (n + 2) * (2 * ↑(n + 2) + 1) * t2 * (t2 - 1)) =
          (-1 : ℤ) ^ (n + 2) * (2 * ↑(n + 2) + 1) * (2 * t2) * (2 * t2 - 2) := by
      ring
    rw [h4L, h4R]
    have ht0 : 2 * t0 = (n : ℤ) * ((n : ℤ) + 1) := two_mul_int_tri n
    have ht1 : 2 * t1 = ((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) + 1) := two_mul_int_tri (n + 1)
    have ht2 : 2 * t2 = ((n + 2 : ℕ) : ℤ) * (((n + 2 : ℕ) : ℤ) + 1) := two_mul_int_tri (n + 2)
    rw [ht0, ht1, ht2]
    push_cast
    ring

/-- Binomial-coefficient form of `PaperLib.Nat.Partition.thirty_mul_coeff_macMahonChebyshev_two`:
$30\, [W^2] P_n(W) = (-1)^n (2 n + 1) \binom{n + 1}{2}\bigl(\binom{n + 1}{2} - 1\bigr)$. -/
theorem thirty_mul_coeff_macMahonChebyshev_two_choose (n : ℕ) :
    30 * (macMahonChebyshev n).coeff 2 =
      (-1 : ℤ) ^ n * (2 * (n : ℤ) + 1) * (Nat.choose (n + 1) 2 : ℤ) *
        ((Nat.choose (n + 1) 2 : ℤ) - 1) := by
  rw [thirty_mul_coeff_macMahonChebyshev_two, Nat.choose_two_right, Nat.add_sub_cancel,
    Nat.mul_comm (n + 1) n]

end ChebyshevCoefficients

/-! ### Section 2: Differential Identities in PowerSeries -/

section DifferentialIdentities

private lemma coeff_X_mul_derivative {R : Type*} [CommSemiring R] (f : R⟦X⟧) (d : ℕ) :
    coeff d (X * d⁄dX f) = (d : R) * coeff d f := by
  rcases d with _ | d
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

private lemma map_derivative {A B : Type*} [CommSemiring A] [CommSemiring B] (g : A →+* B)
    (f : A⟦X⟧) :
    PowerSeries.map g (d⁄dX f) = d⁄dX (PowerSeries.map g f) := by
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_derivative, map_mul, PowerSeries.coeff_derivative,
    PowerSeries.coeff_map, map_add, map_natCast, map_one]

private lemma map_jacobiCubeSeries {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B) :
    PowerSeries.map g (jacobiCubeSeries A) = jacobiCubeSeries B := by
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_jacobiCubeSeries,
    PowerSeries.coeff_jacobiCubeSeries]
  dsimp only
  split_ifs <;> simp [map_ofNat]

private lemma tri_injective : Function.Injective fun k : ℕ ↦ k * (k + 1) / 2 :=
  (strictMono_nat_of_lt_succ fun k ↦ by
    have h1 := two_mul_nat_tri k
    have h2 := two_mul_nat_tri (k + 1)
    nlinarith).injective

private lemma self_le_nat_tri (m : ℕ) : m ≤ m * (m + 1) / 2 := by
  rcases m with _ | k
  · simp
  · have h := two_mul_nat_tri (k + 1)
    nlinarith

/-- Extracts the $[W^k] [X^d]$ coefficient identity from
`PaperLib.Nat.Partition.coeff_macMahonChebyshev_series_jacobiCubeSeries`: in every degree `d` and
every `k`, `[X^d]\bigl(J(X) A_k(X)\bigr)` equals the triangular-number sum of `[W^k] P_n(W)`. -/
theorem coeff_jacobiCubeSeries_mul_partMultSeries (d k : ℕ) :
    coeff d (jacobiCubeSeries ℤ * partMultSeries ℤ k) =
      ∑ n ∈ Finset.range (d + 1),
        if n * (n + 1) / 2 = d then (macMahonChebyshev n).coeff k else 0 := by
  have hmc := congrArg (fun p : Polynomial ℤ ↦ p.coeff k)
    (coeff_macMahonChebyshev_series_jacobiCubeSeries d)
  have hL :
      (coeff d
          (∑ n ∈ Finset.range (d + 1),
            C (macMahonChebyshev n) * (X : (Polynomial ℤ)⟦X⟧) ^ (n * (n + 1) / 2))).coeff k =
        ∑ n ∈ Finset.range (d + 1),
          if n * (n + 1) / 2 = d then (macMahonChebyshev n).coeff k else 0 := by
    rw [map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [PowerSeries.coeff_C_mul_X_pow]
    by_cases hnd : n * (n + 1) / 2 = d
    · simp [hnd]
    · simp [hnd, Ne.symm hnd]
  have hJ : jacobiCubeSeries (Polynomial ℤ) = PowerSeries.map Polynomial.C (jacobiCubeSeries ℤ) :=
    (map_jacobiCubeSeries (Polynomial.C : ℤ →+* Polynomial ℤ)).symm
  have hA : ∀ j : ℕ, partMultSeries (Polynomial ℤ) j =
      PowerSeries.map Polynomial.C (partMultSeries ℤ j) := fun j ↦
    (map_partMultSeries Polynomial.C j).symm
  have hR :
      (coeff d
          (jacobiCubeSeries (Polynomial ℤ) *
            ∑ j ∈ Finset.range (d + 1),
              C ((Polynomial.X : Polynomial ℤ) ^ j) * partMultSeries (Polynomial ℤ) j)).coeff k =
        ∑ j ∈ Finset.range (d + 1),
          if j = k then coeff d (jacobiCubeSeries ℤ * partMultSeries ℤ j) else 0 := by
    rw [Finset.mul_sum, map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, mul_comm (jacobiCubeSeries (Polynomial ℤ)), mul_assoc,
      PowerSeries.coeff_C_mul, hJ, hA j, ← map_mul, PowerSeries.coeff_map,
      mul_comm (Polynomial.X ^ j), Polynomial.coeff_C_mul_X_pow]
    by_cases hjk : j = k
    · simp [hjk]
    · simp [hjk, Ne.symm hjk]
  rw [hL, hR] at hmc
  by_cases hkd : k ≤ d
  · have hR_eval :
        (∑ j ∈ Finset.range (d + 1),
            if j = k then coeff d (jacobiCubeSeries ℤ * partMultSeries ℤ j) else 0) =
          coeff d (jacobiCubeSeries ℤ * partMultSeries ℤ k) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [hjk]
      · intro hk
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkd)) hk
    rw [hR_eval] at hmc
    exact hmc.symm
  · have hdk : d < k := Nat.lt_of_not_ge hkd
    have hR0 :
        (∑ j ∈ Finset.range (d + 1),
            if j = k then coeff d (jacobiCubeSeries ℤ * partMultSeries ℤ j) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      simp [show j ≠ k by omega]
    have hLHS0 : coeff d (jacobiCubeSeries ℤ * partMultSeries ℤ k) = 0 := by
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      have hlt : p.2 < k * (k + 1) / 2 :=
        lt_of_le_of_lt (by omega : p.2 ≤ d) (lt_of_lt_of_le hdk (self_le_nat_tri k))
      rw [coeff_partMultSeries_eq_zero_of_lt_tri ℤ hlt, mul_zero]
    rw [hR0] at hmc
    rw [hLHS0, hmc]

private lemma sum_range_tri_ite_eq {g f : ℕ → ℤ} (d : ℕ)
    (hf : ∀ n : ℕ, f n = g (n * (n + 1) / 2) * ((-1 : ℤ) ^ n * (2 * (n : ℤ) + 1))) :
    (∑ n ∈ Finset.range (d + 1), if n * (n + 1) / 2 = d then f n else 0) =
      g d * coeff d (jacobiCubeSeries ℤ) := by
  by_cases htri : ∃ n : ℕ, n * (n + 1) / 2 = d
  · obtain ⟨n, rfl⟩ := htri
    have hn_le : n ≤ n * (n + 1) / 2 := self_le_nat_tri n
    rw [Finset.sum_eq_single n]
    · simp only [↓reduceIte]
      rw [hf n, PowerSeries.coeff_jacobiCubeSeries_tri]
    · intro m _ hmn
      have hne : m * (m + 1) / 2 ≠ n * (n + 1) / 2 := fun h ↦ hmn (tri_injective h)
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn_le)) hnot
  · push Not at htri
    rw [PowerSeries.coeff_jacobiCubeSeries_eq_zero ℤ htri, mul_zero]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    simp [htri n]

private lemma X_mul_derivative_jacobiCubeSeries_int :
    X * d⁄dX (jacobiCubeSeries ℤ) = -3 * jacobiCubeSeries ℤ * partMultSeries ℤ 1 := by
  ext d
  rw [coeff_X_mul_derivative, mul_assoc,
    show (-3 : ℤ⟦X⟧) = C (-3) from by rw [map_neg, map_ofNat], PowerSeries.coeff_C_mul,
    coeff_jacobiCubeSeries_mul_partMultSeries d 1]
  have h3 : -3 * ∑ n ∈ Finset.range (d + 1),
        (if n * (n + 1) / 2 = d then (macMahonChebyshev n).coeff 1 else 0) =
      ∑ n ∈ Finset.range (d + 1),
        if n * (n + 1) / 2 = d then -(3 * (macMahonChebyshev n).coeff 1) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs <;> ring
  rw [h3]
  symm
  refine sum_range_tri_ite_eq (g := fun m ↦ (m : ℤ)) d fun n ↦ ?_
  rw [three_mul_coeff_macMahonChebyshev_one]
  ring

/-- First differential identity for `PowerSeries.jacobiCubeSeries R`:
$X \frac{d}{d X}\bigl(\sum_{n = 0}^{\infty} (-1)^n (2 n + 1) X^{n(n + 1)/2}\bigr) =
-3 \bigl(\sum_{n = 0}^{\infty} (-1)^n (2 n + 1) X^{n(n + 1)/2}\bigr) A_1(X)$ over any commutative
ring `R`. -/
theorem X_mul_derivative_jacobiCubeSeries (R : Type*) [CommRing R] :
    X * d⁄dX (jacobiCubeSeries R) = -3 * jacobiCubeSeries R * partMultSeries R 1 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) X_mul_derivative_jacobiCubeSeries_int
  simpa only [map_mul, map_neg, map_ofNat, PowerSeries.map_X, map_derivative,
    map_jacobiCubeSeries, map_partMultSeries] using h

/-- First differential identity written in terms of `PowerSeries.pentagonalSeries R ^ 3`:
$X \frac{d}{d X}\bigl((X; X)_{\infty}^3\bigr) = -3 (X; X)_{\infty}^3 A_1(X)$ over any commutative
ring `R`. -/
theorem X_mul_derivative_pentagonalSeries_cube (R : Type*) [CommRing R] :
    X * d⁄dX (pentagonalSeries R ^ 3) = -3 * pentagonalSeries R ^ 3 * partMultSeries R 1 := by
  rw [PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries]
  exact X_mul_derivative_jacobiCubeSeries R

private lemma thirty_mul_jacobiCubeSeries_mul_partMultSeries_two_int :
    30 * jacobiCubeSeries ℤ * partMultSeries ℤ 2 =
      X * d⁄dX (X * d⁄dX (jacobiCubeSeries ℤ)) - X * d⁄dX (jacobiCubeSeries ℤ) := by
  ext d
  rw [mul_assoc, show (30 : ℤ⟦X⟧) = C 30 from by rw [map_ofNat], PowerSeries.coeff_C_mul,
    coeff_jacobiCubeSeries_mul_partMultSeries d 2, map_sub, coeff_X_mul_derivative,
    coeff_X_mul_derivative]
  have h30 :
      30 * ∑ n ∈ Finset.range (d + 1),
          (if n * (n + 1) / 2 = d then (macMahonChebyshev n).coeff 2 else 0) =
        ∑ n ∈ Finset.range (d + 1),
          if n * (n + 1) / 2 = d then 30 * (macMahonChebyshev n).coeff 2 else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs <;> ring
  rw [h30, show (d : ℤ) * ((d : ℤ) * coeff d (jacobiCubeSeries ℤ)) -
      (d : ℤ) * coeff d (jacobiCubeSeries ℤ) =
    ((d : ℤ) * ((d : ℤ) - 1)) * coeff d (jacobiCubeSeries ℤ) by ring]
  refine sum_range_tri_ite_eq (g := fun m ↦ (m : ℤ) * ((m : ℤ) - 1)) d fun n ↦ ?_
  rw [thirty_mul_coeff_macMahonChebyshev_two]
  ring

/-- Second-order differential identity for `PowerSeries.jacobiCubeSeries R`:
$30\, J(X) A_2(X) = \theta_X^2 J(X) - \theta_X J(X)$ where $\theta_X = X \frac{d}{d X}$, over any
commutative ring `R`. -/
theorem thirty_mul_jacobiCubeSeries_mul_partMultSeries_two (R : Type*) [CommRing R] :
    30 * jacobiCubeSeries R * partMultSeries R 2 =
      X * d⁄dX (X * d⁄dX (jacobiCubeSeries R)) - X * d⁄dX (jacobiCubeSeries R) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R))
    thirty_mul_jacobiCubeSeries_mul_partMultSeries_two_int
  simpa only [map_mul, map_sub, map_ofNat, PowerSeries.map_X, map_derivative,
    map_jacobiCubeSeries, map_partMultSeries] using h

private lemma ten_mul_partMultSeries_two_int :
    10 * partMultSeries ℤ 2 =
      3 * partMultSeries ℤ 1 ^ 2 - X * d⁄dX (partMultSeries ℤ 1) + partMultSeries ℤ 1 := by
  set J : ℤ⟦X⟧ := jacobiCubeSeries ℤ
  set A₁ : ℤ⟦X⟧ := partMultSeries ℤ 1
  set A₂ : ℤ⟦X⟧ := partMultSeries ℤ 2
  have h1 : X * d⁄dX J = -3 * J * A₁ := X_mul_derivative_jacobiCubeSeries_int
  have h2 : 30 * J * A₂ = X * d⁄dX (X * d⁄dX J) - X * d⁄dX J :=
    thirty_mul_jacobiCubeSeries_mul_partMultSeries_two_int
  have hleib : X * d⁄dX (-3 * J * A₁) =
      -3 * ((X * d⁄dX J) * A₁ + J * (X * d⁄dX A₁)) := by
    rw [mul_assoc, show (-3 : ℤ⟦X⟧) = C (-3) from by rw [map_neg, map_ofNat],
      Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  have htheta2 : X * d⁄dX (X * d⁄dX J) = J * (9 * A₁ ^ 2 - 3 * (X * d⁄dX A₁)) := by
    rw [h1, hleib, h1]
    ring
  have hmul : J * (30 * A₂) = J * (3 * (3 * A₁ ^ 2 - X * d⁄dX A₁ + A₁)) := by
    calc J * (30 * A₂)
        = 30 * J * A₂ := by ring
      _ = X * d⁄dX (X * d⁄dX J) - X * d⁄dX J := h2
      _ = J * (9 * A₁ ^ 2 - 3 * (X * d⁄dX A₁)) - (-3 * J * A₁) := by rw [htheta2, h1]
      _ = J * (3 * (3 * A₁ ^ 2 - X * d⁄dX A₁ + A₁)) := by ring
  have h30 : 30 * A₂ = 3 * (3 * A₁ ^ 2 - X * d⁄dX A₁ + A₁) :=
    (PowerSeries.isUnit_jacobiCubeSeries ℤ).mul_left_cancel hmul
  ext d
  have hd := congrArg (coeff d) h30
  rw [show (30 : ℤ⟦X⟧) * A₂ = C 3 * (10 * A₂) from by rw [map_ofNat]; ring,
    show (3 : ℤ⟦X⟧) * (3 * A₁ ^ 2 - X * d⁄dX A₁ + A₁) =
      C 3 * (3 * A₁ ^ 2 - X * d⁄dX A₁ + A₁) from by rw [map_ofNat],
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hd
  exact mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) hd

/-- MacMahon's differential relation expressing $10 A_2(X)$ in terms of $A_1(X)$ over any
commutative ring `R`:
$10 A_2(X) = 3 A_1(X)^2 - X A_1'(X) + A_1(X)$. -/
theorem ten_mul_partMultSeries_two (R : Type*) [CommRing R] :
    10 * partMultSeries R 2 =
      3 * partMultSeries R 1 ^ 2 - X * d⁄dX (partMultSeries R 1) + partMultSeries R 1 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) ten_mul_partMultSeries_two_int
  simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, PowerSeries.map_X, map_derivative,
    map_partMultSeries] using h

end DifferentialIdentities

/-! ### Section 3: Convolution Decomposition of A₁(X)² -/

section ConvolutionDecomposition

/-- Elementary cubic sum identity in `ℕ`:
$6 \sum_{m = 1}^{d - 1} m (d - m) = d^3 - d$ for every `d : ℕ`. -/
theorem six_mul_sum_Ico_mul_sub (d : ℕ) :
    6 * ∑ m ∈ Finset.Ico 1 d, m * (d - m) = d ^ 3 - d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      have hsplit :
          (∑ m ∈ Finset.Ico 1 (d + 1), m * (d + 1 - m)) =
            (∑ m ∈ Finset.Ico 1 d, m * (d - m)) + ∑ m ∈ Finset.Ico 1 (d + 1), m := by
        rw [Finset.sum_Ico_succ_top hd1, Finset.sum_Ico_succ_top hd1, Nat.add_sub_cancel_left,
          mul_one]
        have hstep :
            (∑ m ∈ Finset.Ico 1 d, m * (d + 1 - m)) =
              (∑ m ∈ Finset.Ico 1 d, m * (d - m)) + ∑ m ∈ Finset.Ico 1 d, m := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Finset.mem_Ico] at hm
          rw [show d + 1 - m = d - m + 1 by omega, mul_add, mul_one]
        rw [hstep]
        ring
      have hlin : 2 * ∑ m ∈ Finset.Ico 1 (d + 1), m = d * (d + 1) := by
        clear ih hsplit hd0 hd1
        induction d with
        | zero => simp
        | succ k ihk =>
          rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1), mul_add, ihk]
          ring
      have hd_le : d ≤ d ^ 3 := by
        calc d = d * 1 := (mul_one d).symm
          _ ≤ d * d ^ 2 := Nat.mul_le_mul_left d (Nat.one_le_pow 2 d hd1)
          _ = d ^ 3 := by ring
      have hd1_le : d + 1 ≤ (d + 1) ^ 3 := by
        calc d + 1 = (d + 1) * 1 := (mul_one (d + 1)).symm
          _ ≤ (d + 1) * (d + 1) ^ 2 :=
            Nat.mul_le_mul_left (d + 1) (Nat.one_le_pow 2 (d + 1) (Nat.succ_pos d))
          _ = (d + 1) ^ 3 := by ring
      have hmul :
          6 * ∑ m ∈ Finset.Ico 1 (d + 1), m * (d + 1 - m) =
            (d ^ 3 - d) + 3 * (d * (d + 1)) := by
        rw [hsplit, mul_add, ih, show 6 * ∑ m ∈ Finset.Ico 1 (d + 1), m =
            3 * (2 * ∑ m ∈ Finset.Ico 1 (d + 1), m) by ring, hlin]
      rw [hmul]
      zify [hd_le, hd1_le]
      ring

/-- Elementary cubic sum identity in `ℤ`:
$6 \sum_{m = 1}^{d - 1} m (d - m) = d^3 - d$ for every `d : ℕ`. -/
theorem six_mul_sum_Ico_mul_sub_int (d : ℕ) :
    (6 : ℤ) * ∑ m ∈ Finset.Ico 1 d, (m : ℤ) * ((d : ℤ) - m) = (d : ℤ) ^ 3 - d := by
  have hcast :
      (∑ m ∈ Finset.Ico 1 d, (m : ℤ) * ((d : ℤ) - m)) =
        ((∑ m ∈ Finset.Ico 1 d, m * (d - m) : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Ico] at hm
    rw [Nat.cast_mul, Nat.cast_sub hm.2.le]
  have hd_le : d ≤ d ^ 3 := by
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · calc d = d * 1 := (mul_one d).symm
        _ ≤ d * d ^ 2 := Nat.mul_le_mul_left d (Nat.one_le_pow 2 d (Nat.pos_of_ne_zero hd0))
        _ = d ^ 3 := by ring
  rw [hcast, show (6 : ℤ) * ((∑ m ∈ Finset.Ico 1 d, m * (d - m) : ℕ) : ℤ) =
      ((6 * ∑ m ∈ Finset.Ico 1 d, m * (d - m) : ℕ) : ℤ) by push_cast; rfl,
    six_mul_sum_Ico_mul_sub, Nat.cast_sub hd_le]
  push_cast
  rfl

/-- Coefficient extraction for `partMultSeries R 1 ^ 2` over any semiring `R`:
$[X^n]\bigl(A_1(X)^2\bigr) = \sum_{j = 1}^{n - 1} \sigma_1(j)\, \sigma_1(n - j)$ for all `n : ℕ`. -/
theorem coeff_partMultSeries_one_sq (R : Type*) [Semiring R] (n : ℕ) :
    coeff n (partMultSeries R 1 ^ 2) =
      ∑ j ∈ Finset.Ico 1 n,
        (ArithmeticFunction.sigma 1 j : R) * (ArithmeticFunction.sigma 1 (n - j) : R) := by
  rw [sq, PowerSeries.coeff_mul]
  have hcongr :
      (∑ p ∈ Finset.antidiagonal n,
          coeff p.1 (partMultSeries R 1) * coeff p.2 (partMultSeries R 1)) =
        ∑ p ∈ Finset.antidiagonal n,
          (ArithmeticFunction.sigma 1 p.1 : R) * (ArithmeticFunction.sigma 1 p.2 : R) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [coeff_partMultSeries, coeff_partMultSeries, partMultSum_one, partMultSum_one]
  rw [hcongr]
  rw [← Finset.sum_filter_of_ne (p := fun p : ℕ × ℕ ↦ 1 ≤ p.1 ∧ p.1 < n) fun p hp hne ↦ by
    rw [Finset.mem_antidiagonal] at hp
    by_contra hnot
    rw [not_and_or] at hnot
    rcases hnot with h0 | hn
    · have hp1 : p.1 = 0 := by omega
      simp [hp1] at hne
    · have hp2 : p.2 = 0 := by omega
      simp [hp2] at hne]
  refine Finset.sum_nbij' Prod.fst (fun j ↦ (j, n - j)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp
    exact Finset.mem_Ico.mpr hp.2
  · intro j hj
    rw [Finset.mem_Ico] at hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by omega), hj⟩
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
    exact Prod.ext rfl (by omega)
  · intro _ _; rfl
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
    rw [show n - p.1 = p.2 by omega]

private lemma sigma_one_eq_sum_box {j n : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    ArithmeticFunction.sigma 1 j =
      ∑ s ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 n, if m * s = j then m else 0 := by
  simp only [ArithmeticFunction.sigma_eq_sum_div, pow_one]
  have hinner : ∀ s : ℕ,
      (∑ m ∈ Finset.Icc 1 n, if m * s = j then m else 0) =
        if s ∈ j.divisors then j / s else 0 := fun s ↦ by
    by_cases hsd : s ∈ j.divisors
    · obtain ⟨hs_dvd, _⟩ := Nat.mem_divisors.mp hsd
      have hs1 : 1 ≤ s := Nat.pos_of_dvd_of_pos hs_dvd hj1
      have hq1 : 1 ≤ j / s := Nat.div_pos (Nat.le_of_dvd hj1 hs_dvd) hs1
      have hqn : j / s ≤ n := (Nat.div_le_self j s).trans hjn
      simp only [hsd, ↓reduceIte]
      rw [Finset.sum_eq_single (j / s)]
      · simp [Nat.div_mul_cancel hs_dvd]
      · intro m _ hm
        simp only [ite_eq_right_iff]
        intro hmul
        exact absurd (calc m = m * s / s := (Nat.mul_div_cancel m hs1).symm
          _ = j / s := by rw [hmul]) hm
      · intro hnot
        exact absurd (Finset.mem_Icc.mpr ⟨hq1, hqn⟩) hnot
    · simp only [hsd, ↓reduceIte]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      simp only [ite_eq_right_iff]
      intro hmul
      exact absurd (Nat.mem_divisors.mpr ⟨⟨m, by rw [← hmul, mul_comm]⟩, by omega⟩) hsd
  simp_rw [hinner]
  conv_rhs =>
    rw [← Finset.sum_filter_of_ne (p := fun s ↦ s ∈ j.divisors) fun s _ hne ↦ by
      by_contra hnot
      simp only [hnot, ↓reduceIte] at hne
      exact hne rfl]
  have hsub : (Finset.Icc 1 n).filter (· ∈ j.divisors) = j.divisors := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun h ↦ h.2, fun hs ↦ ⟨?_, hs⟩⟩
    obtain ⟨hs_dvd, _⟩ := Nat.mem_divisors.mp hs
    exact ⟨Nat.pos_of_dvd_of_pos hs_dvd hj1, (Nat.divisor_le hs).trans hjn⟩
  rw [hsub]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp only [hs, ↓reduceIte]

private lemma sum_sigma_conv_eq_quadruple (n : ℕ) :
    (∑ j ∈ Finset.Ico 1 n, ArithmeticFunction.sigma 1 j * ArithmeticFunction.sigma 1 (n - j)) =
      ∑ s ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n,
        ∑ m ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n,
          if m.1 * s.1 + m.2 * s.2 = n then m.1 * m.2 else 0 := by
  have hrew :
      (∑ j ∈ Finset.Ico 1 n,
          ArithmeticFunction.sigma 1 j * ArithmeticFunction.sigma 1 (n - j)) =
        ∑ j ∈ Finset.Ico 1 n,
          ∑ s₁ ∈ Finset.Icc 1 n, ∑ s₂ ∈ Finset.Icc 1 n,
            ∑ m₁ ∈ Finset.Icc 1 n, ∑ m₂ ∈ Finset.Icc 1 n,
              (if m₁ * s₁ = j then m₁ else 0) * (if m₂ * s₂ = n - j then m₂ else 0) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [sigma_one_eq_sum_box hj.1 hj.2.le,
      sigma_one_eq_sum_box (by omega : 1 ≤ n - j) (by omega : n - j ≤ n),
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ ?_
    exact Finset.sum_mul_sum _ _ _ _
  rw [hrew]
  simp_rw [Finset.sum_product]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s₁ hs₁ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s₂ hs₂ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m₂ hm₂ ↦ ?_
  rw [Finset.mem_Icc] at hs₁ hs₂ hm₁ hm₂
  by_cases heq : m₁ * s₁ + m₂ * s₂ = n
  · simp only [heq, ↓reduceIte]
    have h1 : 1 ≤ m₁ * s₁ := Nat.mul_pos hm₁.1 hs₁.1
    have h2 : 1 ≤ m₂ * s₂ := Nat.mul_pos hm₂.1 hs₂.1
    rw [Finset.sum_eq_single (m₁ * s₁)]
    · simp [show m₂ * s₂ = n - m₁ * s₁ by omega]
    · intro j _ hjne
      simp [hjne.symm]
    · intro hnot
      exact absurd (Finset.mem_Ico.mpr ⟨h1, by omega⟩) hnot
  · simp only [heq, ↓reduceIte]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    split_ifs with h1 h2
    · omega
    · simp
    · simp
    · simp

private lemma partMultSum_two_eq_sum_filter (n : ℕ) :
    partMultSum 2 n =
      ∑ s ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun s ↦ s.1 < s.2),
        ∑ m ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n,
          if m.1 * s.1 + m.2 * s.2 = n then m.1 * m.2 else 0 := by
  rw [partMultSum_eq_sum_strictChains (k := 2) (n := n) (N := n) le_rfl]
  let toPair : (Fin 2 → ℕ) → ℕ × ℕ := fun f ↦ (f 0, f 1)
  let ofPair : ℕ × ℕ → Fin 2 → ℕ := fun p i ↦ if i = 0 then p.1 else p.2
  have hbij_m : ∀ s : Fin 2 → ℕ,
      (∑ m ∈ (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc 1 n).filter
          (fun m ↦ ∑ i, m i * s i = n), ∏ i, m i) =
        ∑ m ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n,
          if m.1 * s 0 + m.2 * s 1 = n then m.1 * m.2 else 0 := fun s ↦ by
    rw [Finset.sum_filter]
    refine Finset.sum_nbij' toPair ofPair ?_ ?_ ?_ ?_ ?_
    · intro m hm
      rw [Fintype.mem_piFinset] at hm
      exact Finset.mem_product.mpr ⟨hm 0, hm 1⟩
    · intro p hp
      rw [Finset.mem_product] at hp
      rw [Fintype.mem_piFinset]
      intro i
      fin_cases i
      · exact hp.1
      · exact hp.2
    · intro m _
      ext i
      fin_cases i <;> rfl
    · intro p _; rfl
    · intro m _
      rw [Fin.sum_univ_two, Fin.prod_univ_two]
  refine Finset.sum_nbij' toPair ofPair ?_ ?_ ?_ ?_ ?_
  · intro s hs
    rw [mem_strictChains] at hs
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (hs.2 0), Finset.mem_Icc.mpr (hs.2 1)⟩,
        hs.1 (by decide : (0 : Fin 2) < 1)⟩
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    refine mem_strictChains.mpr ⟨fun a b hab ↦ ?_, fun i ↦ ?_⟩
    · fin_cases a <;> fin_cases b <;> first | exact hp.2 | exact absurd hab (by decide)
    · fin_cases i
      · exact hp.1.1
      · exact hp.1.2
  · intro s _
    ext i
    fin_cases i <;> rfl
  · intro p _; rfl
  · intro s _
    exact hbij_m s

private lemma partMultSum_two_eq_sum_filter_gt (n : ℕ) :
    partMultSum 2 n =
      ∑ s ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun s ↦ s.2 < s.1),
        ∑ m ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n,
          if m.1 * s.1 + m.2 * s.2 = n then m.1 * m.2 else 0 := by
  rw [partMultSum_two_eq_sum_filter]
  refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.fst_swap,
      Prod.snd_swap] at hs ⊢
    exact ⟨⟨hs.1.2, hs.1.1⟩, hs.2⟩
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.fst_swap,
      Prod.snd_swap] at hs ⊢
    exact ⟨⟨hs.1.2, hs.1.1⟩, hs.2⟩
  · intro s _; exact Prod.swap_swap s
  · intro s _; exact Prod.swap_swap s
  · intro s _
    refine Finset.sum_nbij' Prod.swap Prod.swap
      (fun _ hm ↦ Finset.mem_product.mpr ⟨(Finset.mem_product.mp hm).2,
        (Finset.mem_product.mp hm).1⟩)
      (fun _ hm ↦ Finset.mem_product.mpr ⟨(Finset.mem_product.mp hm).2,
        (Finset.mem_product.mp hm).1⟩)
      (fun _ _ ↦ Prod.swap_swap _) (fun _ _ ↦ Prod.swap_swap _) (fun m _ ↦ ?_)
    simp only [Prod.fst_swap, Prod.snd_swap, add_comm, mul_comm m.1 m.2]

private lemma sum_diag_sigma_conv (n : ℕ) :
    (∑ s ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun s ↦ s.1 = s.2),
        ∑ m ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n,
          if m.1 * s.1 + m.2 * s.2 = n then m.1 * m.2 else 0) =
      ∑ s ∈ n.divisors, ∑ m ∈ Finset.Ico 1 (n / s), m * (n / s - m) := by
  have hdiag :
      (∑ s ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun s ↦ s.1 = s.2),
          ∑ m ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n,
            if m.1 * s.1 + m.2 * s.2 = n then m.1 * m.2 else 0) =
        ∑ s ∈ Finset.Icc 1 n,
          ∑ m ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n,
            if m.1 * s + m.2 * s = n then m.1 * m.2 else 0 := by
    refine Finset.sum_nbij' Prod.fst (fun s ↦ (s, s)) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_filter, Finset.mem_product] at hs
      exact hs.1.1
    · intro s hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs, hs⟩, rfl⟩
    · intro s hs
      rw [Finset.mem_filter] at hs
      exact Prod.ext rfl hs.2
    · intro _ _; rfl
    · intro s hs
      rw [Finset.mem_filter] at hs
      simp [hs.2]
  rw [hdiag]
  have hinner : ∀ s ∈ Finset.Icc 1 n,
      (∑ m ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n,
          if m.1 * s + m.2 * s = n then m.1 * m.2 else 0) =
        if s ∈ n.divisors then ∑ m ∈ Finset.Ico 1 (n / s), m * (n / s - m) else 0 := by
    intro s hs
    rw [Finset.mem_Icc] at hs
    by_cases hsd : s ∈ n.divisors
    · obtain ⟨hs_dvd, _⟩ := Nat.mem_divisors.mp hsd
      simp only [hsd, ↓reduceIte]
      set d := n / s
      have hds : d * s = n := Nat.div_mul_cancel hs_dvd
      have hdn : d ≤ n := Nat.div_le_self n s
      rw [← Finset.sum_filter_of_ne
        (p := fun m : ℕ × ℕ ↦ m.1 * s + m.2 * s = n) fun m _ hne ↦ by
          by_contra hnot; simp [hnot] at hne]
      refine Finset.sum_nbij' Prod.fst (fun m₁ ↦ (m₁, d - m₁)) ?_ ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hm
        have hm12 : m.1 + m.2 = d := by
          refine Nat.eq_of_mul_eq_mul_right hs.1 ?_
          rw [add_mul, hm.2, hds]
        exact Finset.mem_Ico.mpr ⟨hm.1.1.1, by omega⟩
      · intro m₁ hm₁
        rw [Finset.mem_Ico] at hm₁
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        refine ⟨⟨⟨hm₁.1, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
        rw [← add_mul, Nat.add_sub_of_le hm₁.2.le, hds]
      · intro m hm
        rw [Finset.mem_filter] at hm
        have hm12 : m.1 + m.2 = d := by
          refine Nat.eq_of_mul_eq_mul_right hs.1 ?_
          rw [add_mul, hm.2, hds]
        exact Prod.ext rfl (by omega)
      · intro _ _; rfl
      · intro m hm
        rw [Finset.mem_filter] at hm
        have hm12 : m.1 + m.2 = d := by
          refine Nat.eq_of_mul_eq_mul_right hs.1 ?_
          rw [add_mul, hm.2, hds]
        simp only [hm.2, ↓reduceIte]
        rw [show d - m.1 = m.2 by omega]
    · simp only [hsd, ↓reduceIte]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      simp only [ite_eq_right_iff]
      intro heq
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hm
      exact absurd (Nat.mem_divisors.mpr ⟨⟨m.1 + m.2, by rw [← heq]; ring⟩, by
        have hpos : 0 < m.1 * s + m.2 * s := Nat.add_pos_left (Nat.mul_pos hm.1.1 hs.1) _
        omega⟩) hsd
  rw [Finset.sum_congr rfl hinner]
  rw [← Finset.sum_filter_of_ne (p := fun s ↦ s ∈ n.divisors) fun s _ hne ↦ by
    by_contra hnot
    simp only [hnot, ↓reduceIte] at hne
    exact hne rfl]
  have hsub : (Finset.Icc 1 n).filter (· ∈ n.divisors) = n.divisors := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    obtain ⟨hd, hn0⟩ := Nat.mem_divisors.mp h
    exact ⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn0), Nat.divisor_le h⟩
  rw [hsub]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp only [hs, ↓reduceIte]

/-- Subtraction-free `ℕ` convolution decomposition of $A_1(X)^2$:
$6 \sum_{j = 1}^{n - 1} \sigma_1(j)\, \sigma_1(n - j) + \sigma_1(n) =
12\, \mathfrak{m}(2; n) + \sigma_3(n)$ for all `n : ℕ`. -/
theorem six_mul_sum_sigma_conv_add (n : ℕ) :
    6 * (∑ j ∈ Finset.Ico 1 n,
        ArithmeticFunction.sigma 1 j * ArithmeticFunction.sigma 1 (n - j)) +
      ArithmeticFunction.sigma 1 n =
      12 * partMultSum 2 n + ArithmeticFunction.sigma 3 n := by
  let B := Finset.Icc 1 n ×ˢ Finset.Icc 1 n
  let f : ℕ × ℕ → ℕ := fun s ↦
    ∑ m ∈ B, if m.1 * s.1 + m.2 * s.2 = n then m.1 * m.2 else 0
  have hquad :
      (∑ j ∈ Finset.Ico 1 n, ArithmeticFunction.sigma 1 j * ArithmeticFunction.sigma 1 (n - j)) =
        ∑ s ∈ B, f s :=
    sum_sigma_conv_eq_quadruple n
  have hsplit1 : (∑ s ∈ B, f s) =
      (∑ s ∈ B.filter (fun s ↦ s.1 < s.2), f s) +
        ∑ s ∈ B.filter (fun s ↦ ¬ s.1 < s.2), f s :=
    (Finset.sum_filter_add_sum_filter_not B (fun s ↦ s.1 < s.2) f).symm
  have hsplit2 :
      (∑ s ∈ B.filter (fun s ↦ ¬ s.1 < s.2), f s) =
        (∑ s ∈ B.filter (fun s ↦ s.2 < s.1), f s) +
          ∑ s ∈ B.filter (fun s ↦ s.1 = s.2), f s := by
    have h := (Finset.sum_filter_add_sum_filter_not (B.filter (fun s ↦ ¬ s.1 < s.2))
      (fun s ↦ s.2 < s.1) f).symm
    have hlt : (B.filter (fun s ↦ ¬ s.1 < s.2)).filter (fun s ↦ s.2 < s.1) =
        B.filter (fun s ↦ s.2 < s.1) := by
      ext s
      simp only [Finset.mem_filter, and_assoc]
      refine and_congr_right fun _ ↦ ?_
      omega
    have heq : (B.filter (fun s ↦ ¬ s.1 < s.2)).filter (fun s ↦ ¬ s.2 < s.1) =
        B.filter (fun s ↦ s.1 = s.2) := by
      ext s
      simp only [Finset.mem_filter, and_assoc]
      refine and_congr_right fun _ ↦ ?_
      omega
    rwa [hlt, heq] at h
  have hconv_eq :
      (∑ j ∈ Finset.Ico 1 n, ArithmeticFunction.sigma 1 j * ArithmeticFunction.sigma 1 (n - j)) =
        2 * partMultSum 2 n +
          ∑ s ∈ n.divisors, ∑ m ∈ Finset.Ico 1 (n / s), m * (n / s - m) := by
    rw [hquad, hsplit1, hsplit2, ← partMultSum_two_eq_sum_filter,
      ← partMultSum_two_eq_sum_filter_gt, sum_diag_sigma_conv]
    ring
  rw [hconv_eq, mul_add, Finset.mul_sum]
  have hdiag6 :
      (∑ s ∈ n.divisors, 6 * ∑ m ∈ Finset.Ico 1 (n / s), m * (n / s - m)) +
          ArithmeticFunction.sigma 1 n =
        ArithmeticFunction.sigma 3 n := by
    rw [ArithmeticFunction.sigma_eq_sum_div 1 n, ArithmeticFunction.sigma_eq_sum_div 3 n,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [six_mul_sum_Ico_mul_sub]
    have hle : n / s ≤ (n / s) ^ 3 := by
      rcases eq_or_ne (n / s) 0 with h0 | hne
      · simp [h0]
      · calc n / s = (n / s) * 1 := (mul_one _).symm
          _ ≤ (n / s) * (n / s) ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.one_le_pow 2 (n / s) (Nat.pos_of_ne_zero hne))
          _ = (n / s) ^ 3 := by ring
    simpa only [pow_one] using Nat.sub_add_cancel hle
  omega

/-- Convolution decomposition of $A_1(X)^2$ in `ℕ`:
$6 \sum_{j = 1}^{n - 1} \sigma_1(j)\, \sigma_1(n - j) =
12\, \mathfrak{m}(2; n) + \sigma_3(n) - \sigma_1(n)$ for all `n : ℕ`. -/
theorem six_mul_sum_sigma_conv (n : ℕ) :
    6 * ∑ j ∈ Finset.Ico 1 n,
        ArithmeticFunction.sigma 1 j * ArithmeticFunction.sigma 1 (n - j) =
      12 * partMultSum 2 n + ArithmeticFunction.sigma 3 n - ArithmeticFunction.sigma 1 n := by
  have h := six_mul_sum_sigma_conv_add n
  omega

/-- Convolution decomposition of $A_1(X)^2$ in `ℤ`:
$6 \sum_{j = 1}^{n - 1} \sigma_1(j)\, \sigma_1(n - j) =
12\, \mathfrak{m}(2; n) + \sigma_3(n) - \sigma_1(n)$ for all `n : ℕ`. -/
theorem six_mul_sum_sigma_conv_int (n : ℕ) :
    (6 : ℤ) * ∑ j ∈ Finset.Ico 1 n,
        (ArithmeticFunction.sigma 1 j : ℤ) * (ArithmeticFunction.sigma 1 (n - j) : ℤ) =
      12 * (partMultSum 2 n : ℤ) + (ArithmeticFunction.sigma 3 n : ℤ) -
        (ArithmeticFunction.sigma 1 n : ℤ) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (six_mul_sum_sigma_conv_add n)
  push_cast at h
  linarith

end ConvolutionDecomposition

/-! ### Section 4: MacMahon's k = 2 Formula, Ramanujan's Convolution, and Witnesses -/

section MacMahonAndRamanujan

/-- Degree-`n` coefficient identity extracted from
`PaperLib.Nat.Partition.ten_mul_partMultSeries_two`:
$10\, \mathfrak{m}(2; n) = 3 \sum_{j = 1}^{n - 1} \sigma_1(j)\, \sigma_1(n - j) -
(n - 1)\, \sigma_1(n)$ in `ℤ` for all `n : ℕ`. -/
theorem ten_mul_partMultSum_two_int (n : ℕ) :
    (10 : ℤ) * (partMultSum 2 n : ℤ) =
      3 * ∑ j ∈ Finset.Ico 1 n,
          (ArithmeticFunction.sigma 1 j : ℤ) * (ArithmeticFunction.sigma 1 (n - j) : ℤ) -
        ((n : ℤ) - 1) * (ArithmeticFunction.sigma 1 n : ℤ) := by
  have hc := congrArg (coeff n) ten_mul_partMultSeries_two_int
  rw [show (10 : ℤ⟦X⟧) = C 10 from by rw [map_ofNat], PowerSeries.coeff_C_mul,
    coeff_partMultSeries, map_add, map_sub,
    show (3 : ℤ⟦X⟧) = C 3 from by rw [map_ofNat], PowerSeries.coeff_C_mul,
    coeff_partMultSeries_one_sq ℤ n, coeff_X_mul_derivative,
    coeff_partMultSeries, partMultSum_one] at hc
  linarith

/-- Subtraction-free `ℕ` coefficient identity extracted from
`PaperLib.Nat.Partition.ten_mul_partMultSeries_two`:
$10\, \mathfrak{m}(2; n) + n\, \sigma_1(n) =
3 \sum_{j = 1}^{n - 1} \sigma_1(j)\, \sigma_1(n - j) + \sigma_1(n)$ for all `n : ℕ`. -/
theorem ten_mul_partMultSum_two_add (n : ℕ) :
    10 * partMultSum 2 n + n * ArithmeticFunction.sigma 1 n =
      3 * (∑ j ∈ Finset.Ico 1 n,
          ArithmeticFunction.sigma 1 j * ArithmeticFunction.sigma 1 (n - j)) +
        ArithmeticFunction.sigma 1 n := by
  have h := ten_mul_partMultSum_two_int n
  zify
  linarith

/-- **MacMahon's $k = 2$ divisor-sum formula** in `ℤ`:
$8\, \mathfrak{m}(2; n) = (-2 n + 1)\, \sigma_1(n) + \sigma_3(n)$ for all `n : ℕ`. -/
theorem eight_mul_partMultSum_two_int (n : ℕ) :
    8 * (partMultSum 2 n : ℤ) =
      (-2 * (n : ℤ) + 1) * (ArithmeticFunction.sigma 1 n : ℤ) +
        (ArithmeticFunction.sigma 3 n : ℤ) := by
  have h1 := ten_mul_partMultSum_two_int n
  have h2 := six_mul_sum_sigma_conv_int n
  linarith

/-- Subtraction-free `ℕ` form of **MacMahon's $k = 2$ divisor-sum formula**:
$8\, \mathfrak{m}(2; n) + 2 n\, \sigma_1(n) = \sigma_1(n) + \sigma_3(n)$ for all `n : ℕ`. -/
theorem eight_mul_partMultSum_two_add (n : ℕ) :
    8 * partMultSum 2 n + 2 * n * ArithmeticFunction.sigma 1 n =
      ArithmeticFunction.sigma 1 n + ArithmeticFunction.sigma 3 n := by
  have h := eight_mul_partMultSum_two_int n
  zify
  linarith

/-- **Ramanujan's $\sigma_1$ convolution identity** in `ℤ`:
$12 \sum_{j = 1}^{n - 1} \sigma_1(j)\, \sigma_1(n - j) =
5\, \sigma_3(n) - (6 n - 1)\, \sigma_1(n)$ for all `n : ℕ`. -/
theorem twelve_mul_sum_sigma_conv_int (n : ℕ) :
    (12 : ℤ) * ∑ j ∈ Finset.Ico 1 n,
        (ArithmeticFunction.sigma 1 j : ℤ) * (ArithmeticFunction.sigma 1 (n - j) : ℤ) =
      5 * (ArithmeticFunction.sigma 3 n : ℤ) -
        (6 * (n : ℤ) - 1) * (ArithmeticFunction.sigma 1 n : ℤ) := by
  have h1 := ten_mul_partMultSum_two_int n
  have h2 := six_mul_sum_sigma_conv_int n
  linarith

/-- Subtraction-free `ℕ` form of **Ramanujan's $\sigma_1$ convolution identity**:
$12 \sum_{j = 1}^{n - 1} \sigma_1(j)\, \sigma_1(n - j) + 6 n\, \sigma_1(n) =
5\, \sigma_3(n) + \sigma_1(n)$ for all `n : ℕ`. -/
theorem twelve_mul_sum_sigma_conv_add (n : ℕ) :
    12 * (∑ j ∈ Finset.Ico 1 n,
        ArithmeticFunction.sigma 1 j * ArithmeticFunction.sigma 1 (n - j)) +
      6 * n * ArithmeticFunction.sigma 1 n =
      5 * ArithmeticFunction.sigma 3 n + ArithmeticFunction.sigma 1 n := by
  have h := twelve_mul_sum_sigma_conv_int n
  zify
  linarith

/-- Small-value witness: `partMultSum 2 3 = 1` (unique partition `2 + 1`). -/
theorem partMultSum_two_three : partMultSum 2 3 = 1 := by
  rw [← partMultSumCompute_eq]
  decide

/-- Small-value witness: `partMultSum 2 4 = 3` (partitions `2 + 1 + 1` and `3 + 1`). -/
theorem partMultSum_two_four : partMultSum 2 4 = 3 := by
  rw [← partMultSumCompute_eq]
  decide

/-- Small-value witness: `partMultSum 2 5 = 9` (computed via
`eight_mul_partMultSum_two_add`). -/
theorem partMultSum_two_five : partMultSum 2 5 = 9 := by
  have h := eight_mul_partMultSum_two_add 5
  have hs1 : ArithmeticFunction.sigma 1 5 = 6 := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.Prime.divisors (by decide)]
    norm_num
  have hs3 : ArithmeticFunction.sigma 3 5 = 126 := by
    rw [ArithmeticFunction.sigma_apply, Nat.Prime.divisors (by decide)]
    norm_num
  rw [hs1, hs3] at h
  omega

/-- Small-value witness: `partMultSum 2 6 = 15`. -/
theorem partMultSum_two_six : partMultSum 2 6 = 15 := by
  rw [← partMultSumCompute_eq]
  decide

/-- Small-value witness: `partMultSum 2 7 = 30` (computed via
`eight_mul_partMultSum_two_add`). -/
theorem partMultSum_two_seven : partMultSum 2 7 = 30 := by
  have h := eight_mul_partMultSum_two_add 7
  have hs1 : ArithmeticFunction.sigma 1 7 = 8 := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.Prime.divisors (by decide)]
    norm_num
  have hs3 : ArithmeticFunction.sigma 3 7 = 344 := by
    rw [ArithmeticFunction.sigma_apply, Nat.Prime.divisors (by decide)]
    norm_num
  rw [hs1, hs3] at h
  omega

end MacMahonAndRamanujan

end PaperLib.Nat.Partition

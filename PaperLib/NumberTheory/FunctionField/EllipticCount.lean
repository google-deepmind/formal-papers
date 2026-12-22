module

public import PaperLib.NumberTheory.FunctionField.ClosedPoint
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Genus

import PaperLib.AlgebraicGeometry.EllipticCurve.QuadraticTwistTrace
import PaperLib.AlgebraicGeometry.EllipticCurve.WaterhouseTraces
import PaperLib.NumberTheory.ClassFieldHecke.DeuringExistence
import TauCeti.FieldTheory.FunctionField.Elliptic.Weierstrass.Model
import TauCeti.FieldTheory.RatFunc.Map

/-!
# Effective Divisor Expansions, High-Degree Places, and Genus-One Maximal Counts

This module develops three classical results on rational and higher-degree places of algebraic
function fields $F / k$ of one variable over a finite exact constant field $k$ ($q = |k|$):

1. **$L$-polynomial effective divisor expansion**: exact integer and real formulas expressing
   $A_i(F / k)$ as a finite linear combination of coefficients of $L_{F/k}(T)$, together with the
   explicit degree-$2$ coefficient expansion in genus $1$.
2. **Stichtenoth's existence theorem for high-degree places**: for every integer $r \ge 4 g + 3$,
   $F / k$ admits at least one place $P$ of exact degree $r$.
3. **Maximal rational place counts in genus $1$ ($N_q(1)$)**: characterization of exceptional prime
   powers (`IsExceptionalPrimePower q`, i.e., $q = p^a$ with $a \ge 3$ odd and
   $p \mid \lfloor 2\sqrt{q} \rfloor$), the sharp upper bound `ellipticMaxRationalPlaceBound q`,
   realization by an elliptic curve over any finite field $k$, and the `sSup` identification
   $N_q(1)$ (`maxRationalPlaceCount q 1`).

## Main declarations

* `FunctionField.intCast_card_sub_one_mul_effectiveDivisorCount_eq_sum_zetaPolynomial`,
  `FunctionField.effectiveDivisorCount_eq_sum_zetaPolynomial`,
  `FunctionField.coeff_zetaPolynomial_genus_eq_one`,
  `FunctionField.zetaPolynomial_eq_of_genus_eq_one`.
* `FunctionField.abs_placeDegreeDivSum_sub_le`,
  `FunctionField.exists_place_degree_eq_of_four_mul_genus_add_three_le`.
* `FunctionField.IsExceptionalPrimePower`, `FunctionField.isExceptionalPrimePower_def`,
  `FunctionField.isExceptionalPrimePower_iff`, `FunctionField.ellipticMaxRationalPlaceBound`,
  `FunctionField.ellipticMaxRationalPlaceBound_def`,
  `FunctionField.ellipticMaxRationalPlaceBound_of_isExceptionalPrimePower`,
  `FunctionField.ellipticMaxRationalPlaceBound_of_not_isExceptionalPrimePower`,
  `FunctionField.ellipticMaxRationalPlaceBound_le`,
  `FunctionField.le_ellipticMaxRationalPlaceBound`.
* `FunctionField.closedPointCount_pos_of_genus_eq_one`,
  `FunctionField.closedPointCount_le_ellipticMaxRationalPlaceBound`,
  `FunctionField.exists_elliptic_closedPointCount_eq_ellipticMaxRationalPlaceBound`,
  `FunctionField.maxRationalPlaceCount`, `FunctionField.maxRationalPlaceCount_def`,
  `FunctionField.closedPointCount_le_maxRationalPlaceCount`,
  `FunctionField.maxRationalPlaceCount_le_hasse_weil_serre`,
  `FunctionField.maxRationalPlaceCount_one_eq_ellipticMaxRationalPlaceBound`,
  `FunctionField.maxRationalPlaceCount_natCard_one`.
* Concrete witnesses:
  `FunctionField.isExceptionalPrimePower_128`, `FunctionField.not_isExceptionalPrimePower_8`,
  `FunctionField.not_isExceptionalPrimePower_9`,
  `FunctionField.ellipticMaxRationalPlaceBound_five`,
  `FunctionField.ellipticMaxRationalPlaceBound_eight`,
  `FunctionField.ellipticMaxRationalPlaceBound_nine`,
  `FunctionField.ellipticMaxRationalPlaceBound_128`,
  `FunctionField.maxRationalPlaceCount_five_one`,
  `FunctionField.maxRationalPlaceCount_nine_one`,
  `FunctionField.maxRationalPlaceCount_128_one`.

## References

* Shu Liu, Liming Ma, Ting-Yi Wu, Chaoping Xing, *A new construction of nonlinear codes via
  algebraic function fields*, arXiv:2208.14569 (2022) (source licensed under CC BY 4.0).
-/

public section

open Polynomial
open scoped BigOperators ArithmeticFunction.Moebius IntermediateField

namespace FunctionField

open TauCeti

/-! ### 1. $L$-polynomial expansion of effective divisor counts and genus-one coefficients -/

section EffectiveDivisorExpansion

variable {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]

omit [Finite k] in
private lemma closedPointCount_one_eq_rationalPlaceCount :
    closedPointCount k F 1 = rationalPlaceCount k F := by
  rw [closedPointCount_def, rationalPlaceCount_def]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)

private lemma intCast_effectiveDivisorCount_full_sum
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    ∀ i : ℕ,
      ((Nat.card k : ℤ) - 1) * (Divisor.effectiveDivisorCount k F i : ℤ) =
        ∑ j ∈ Finset.range (i + 1),
          ((Nat.card k : ℤ) ^ (i + 1 - j) - 1) * (zetaPolynomial k F).coeff j := by
  have hD₁ := exists_divisor_degree_eq_one hF hex
  have hcoe : ∀ m : ℕ, (zetaPolynomial k F).coeff m =
      (PowerSeries.coeff m) (clearedZetaSeries k F) := fun m ↦ by
    rw [← coe_zetaPolynomial hF hD₁, Polynomial.coeff_coe]
  let S : ℕ → ℤ := fun i ↦ ∑ j ∈ Finset.range (i + 1),
    ((Nat.card k : ℤ) ^ (i + 1 - j) - 1) * (zetaPolynomial k F).coeff j
  have hS_rec : ∀ n : ℕ,
      S (n + 2) - ((Nat.card k : ℤ) + 1) * S (n + 1) + (Nat.card k : ℤ) * S n =
        ((Nat.card k : ℤ) - 1) * (PowerSeries.coeff (n + 2)) (clearedZetaSeries k F) := by
    intro n
    have hS2 : S (n + 2) =
        (∑ j ∈ Finset.range (n + 1),
          ((Nat.card k : ℤ) ^ (n + 2 + 1 - j) - 1) * (zetaPolynomial k F).coeff j) +
        ((Nat.card k : ℤ) ^ 2 - 1) * (zetaPolynomial k F).coeff (n + 1) +
        ((Nat.card k : ℤ) - 1) * (zetaPolynomial k F).coeff (n + 2) := by
      dsimp only [S]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp
    have hS1 : S (n + 1) =
        (∑ j ∈ Finset.range (n + 1),
          ((Nat.card k : ℤ) ^ (n + 1 + 1 - j) - 1) * (zetaPolynomial k F).coeff j) +
        ((Nat.card k : ℤ) - 1) * (zetaPolynomial k F).coeff (n + 1) := by
      dsimp only [S]
      rw [Finset.sum_range_succ]
      simp
    have h1 :
        ∑ j ∈ Finset.range (n + 1),
          ((Nat.card k : ℤ) ^ (n + 2 + 1 - j) - 1) * (zetaPolynomial k F).coeff j -
        ((Nat.card k : ℤ) + 1) *
          ∑ j ∈ Finset.range (n + 1),
            ((Nat.card k : ℤ) ^ (n + 1 + 1 - j) - 1) * (zetaPolynomial k F).coeff j +
        (Nat.card k : ℤ) * S n = 0 := by
      dsimp only [S]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hp1 : (Nat.card k : ℤ) ^ (n + 1 + 1 - j) =
          (Nat.card k : ℤ) * (Nat.card k : ℤ) ^ (n + 1 - j) := by
        rw [show n + 1 + 1 - j = (n + 1 - j) + 1 by omega, pow_succ']
      have hp2 : (Nat.card k : ℤ) ^ (n + 2 + 1 - j) =
          (Nat.card k : ℤ) ^ 2 * (Nat.card k : ℤ) ^ (n + 1 - j) := by
        rw [show n + 2 + 1 - j = (n + 1 - j) + 2 by omega, pow_add, mul_comm]
      rw [hp1, hp2]
      ring
    rw [hS2, hS1, hcoe (n + 2)]
    linear_combination h1
  suffices hS : ∀ i : ℕ,
      ((Nat.card k : ℤ) - 1) * (Divisor.effectiveDivisorCount k F i : ℤ) = S i from hS
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases i with _ | _ | n
    · dsimp only [S]
      rw [Finset.sum_range_one, hcoe 0, coeff_clearedZetaSeries_zero]
      simp
    · dsimp only [S]
      rw [Finset.sum_range_succ, Finset.sum_range_one, hcoe 0, hcoe 1,
        coeff_clearedZetaSeries_zero, coeff_clearedZetaSeries_one]
      simp only [tsub_zero]
      ring
    · have ih1 := ih (n + 1) (by omega)
      have ih0 := ih n (by omega)
      have hrec := hS_rec n
      rw [coeff_clearedZetaSeries_add_two] at hrec
      change ((Nat.card k : ℤ) - 1) * (Divisor.effectiveDivisorCount k F (n + 2) : ℤ) = S (n + 2)
      linear_combination -hrec + ((Nat.card k : ℤ) + 1) * ih1 - (Nat.card k : ℤ) * ih0

/-- **Effective-divisor $L$-polynomial expansion (integer form)**: for any algebraic function
field $F / k$ of genus $g$ over an exact finite constant field $k$ of order $q$,
$(q - 1) A_i(F / k) = \sum_{j = 0}^{\min(i, 2g)} (q^{i + 1 - j} - 1) L_{F/k, j}$. -/
theorem intCast_card_sub_one_mul_effectiveDivisorCount_eq_sum_zetaPolynomial
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (i : ℕ) :
    ((Nat.card k : ℤ) - 1) * (Divisor.effectiveDivisorCount k F i : ℤ) =
      ∑ j ∈ Finset.range (min i (2 * genus k F) + 1),
        ((Nat.card k : ℤ) ^ (i + 1 - j) - 1) * (zetaPolynomial k F).coeff j := by
  rw [intCast_effectiveDivisorCount_full_sum hF hex i]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left i (2 * genus k F))))
    fun j hj1 hj2 ↦ ?_
  simp only [Finset.mem_range, not_lt] at hj1 hj2
  have hgt : 2 * genus k F < j := by omega
  rw [coeff_zetaPolynomial_of_gt k F hgt, mul_zero]

/-- **Effective-divisor $L$-polynomial expansion (real form)**: dividing by $q - 1 \neq 0$,
$A_i(F / k) = \frac{1}{q - 1} \sum_{j = 0}^{\min(i, 2g)} (q^{i + 1 - j} - 1) L_{F/k, j}$
in $\mathbb{R}$. -/
theorem effectiveDivisorCount_eq_sum_zetaPolynomial
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (i : ℕ) :
    (Divisor.effectiveDivisorCount k F i : ℝ) =
      (∑ j ∈ Finset.range (min i (2 * genus k F) + 1),
        ((Nat.card k : ℝ) ^ (i + 1 - j) - 1) * ((zetaPolynomial k F).coeff j : ℝ)) /
        ((Nat.card k : ℝ) - 1) := by
  have hq : (1 : ℝ) < (Nat.card k : ℝ) := by exact_mod_cast Finite.one_lt_card (α := k)
  rw [eq_div_iff (by linarith : (Nat.card k : ℝ) - 1 ≠ 0), mul_comm]
  have hid := congr_arg (Int.cast : ℤ → ℝ)
    (intCast_card_sub_one_mul_effectiveDivisorCount_eq_sum_zetaPolynomial hF hex i)
  push_cast at hid
  exact hid

/-- **Genus-one $L$-polynomial coefficients**: when $g(F / k) = 1$ over an exact finite constant
field $k$ of order $q$, $L_{F/k}$ has constant coefficient $1$, linear coefficient
$a_1(F / k) - q - 1$, quadratic coefficient $q$, and vanishing coefficients in degrees $\ge 3$. -/
theorem coeff_zetaPolynomial_genus_eq_one
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1) :
    (zetaPolynomial k F).coeff 0 = 1 ∧
      (zetaPolynomial k F).coeff 1 = (closedPointCount k F 1 : ℤ) - (Nat.card k : ℤ) - 1 ∧
      (zetaPolynomial k F).coeff 2 = (Nat.card k : ℤ) ∧
      ∀ j, 3 ≤ j → (zetaPolynomial k F).coeff j = 0 := by
  have hD₁ := exists_divisor_degree_eq_one hF hex
  refine ⟨coeff_zero_zetaPolynomial hF, ?_, ?_, ?_⟩
  · rw [coeff_one_zetaPolynomial hF hD₁, effectiveDivisorCount_one_eq_rationalPlaceCount hF,
      ← closedPointCount_one_eq_rationalPlaceCount]
    ring
  · have h2 := coeff_two_mul_genus_zetaPolynomial hF hD₁
    rw [hg, mul_one, pow_one] at h2
    exact h2
  · intro j hj
    exact coeff_zetaPolynomial_of_gt k F (by omega : 2 * genus k F < j)

/-- **Genus-one $L$-polynomial closed form**:
$L_{F/k}(T) = 1 + (a_1(F / k) - q - 1) T + q T^2$. -/
theorem zetaPolynomial_eq_of_genus_eq_one
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1) :
    zetaPolynomial k F =
      1 + C ((closedPointCount k F 1 : ℤ) - (Nat.card k : ℤ) - 1) * X +
        C (Nat.card k : ℤ) * X ^ 2 := by
  obtain ⟨hc0, hc1, hc2, hge3⟩ := coeff_zetaPolynomial_genus_eq_one hF hex hg
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)
  rw [coeff_add, coeff_add, coeff_one, coeff_C_mul_X, coeff_C_mul_X_pow]
  match i with
  | 0 => simp [hc0]
  | 1 => simp [hc1]
  | 2 => simp [hc2]
  | i + 3 =>
    rw [hge3 (i + 3) (by omega)]
    omega

end EffectiveDivisorExpansion

/-! ### 2. Stichtenoth's existence theorem for high-degree places -/

section HighDegreePlaces

/-- **Serre bound on $N_d(F / k)$**: for every integer $d \ge 1$ over an exact finite constant
field $k$ of order $q$, $|N_d(F / k) - (q^d + 1)| \le g \lfloor 2 q^{d/2} \rfloor$. -/
theorem abs_placeDegreeDivSum_sub_le
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {d : ℕ} (hd : 1 ≤ d) :
    |(placeDegreeDivSum k F d : ℤ) - ((Nat.card k : ℤ) ^ d + 1)| ≤
      (genus k F : ℤ) * (Nat.sqrt (4 * Nat.card k ^ d) : ℤ) := by
  obtain ⟨F', k', hfd, hnorm, hsplit, hcomp, hcard', -, hex', hF', hg'⟩ :=
    exists_constantExtension_of_pos hF hex hd
  have _ : FiniteDimensional k k' := hfd
  have _ : Normal k k' := hnorm
  have _ : Finite k' := Module.finite_of_finite k
  have hNr := rationalPlaceCount_constantExtension hF hex hd hsplit hcomp
  have hserre := abs_natCard_rationalPlaces_sub_le_genus_mul_natSqrt_four_mul_int hF' hex'
  have hcnt : Nat.card {P : Place k' F' // P.degree = 1} = placeDegreeDivSum k F d := by
    rw [← hNr, rationalPlaceCount_def]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)
  rw [hcnt, hcard', hg'] at hserre
  exact_mod_cast hserre

private lemma geom_sum_pow_le {q : ℝ} (hq : 2 ≤ q) :
    ∀ m : ℕ, ∑ d ∈ Finset.Icc 1 m, q ^ d ≤ 2 * q ^ m - 2
  | 0 => by simp
  | m + 1 => by
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have ih := geom_sum_pow_le hq m
    have hstep : q ^ (m + 1) + 2 * q ^ m ≤ 2 * q ^ (m + 1) := by
      have hqm_nonneg : 0 ≤ q ^ m := by positivity
      calc q ^ (m + 1) + 2 * q ^ m = q ^ (m + 1) + 2 * q ^ m := rfl
        _ ≤ q ^ (m + 1) + q * q ^ m := by nlinarith
        _ = 2 * q ^ (m + 1) := by rw [← pow_succ']; ring
    linarith

private lemma geom_sum_rpow_half_le {x : ℝ} (hx : 4 ≤ 3 * x) (hx_nonneg : 0 ≤ x) :
    ∀ m : ℕ, ∑ d ∈ Finset.Icc 1 m, x ^ d ≤ 4 * x ^ m - 4
  | 0 => by simp
  | m + 1 => by
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have ih := geom_sum_rpow_half_le hx hx_nonneg m
    have hxm_nonneg : 0 ≤ x ^ m := pow_nonneg hx_nonneg m
    have hstep : x ^ (m + 1) + 4 * x ^ m ≤ 4 * x ^ (m + 1) := by
      rw [pow_succ']
      nlinarith
    linarith

private lemma nat_four_mul_le_four_pow {g : ℕ} (hg : 1 ≤ g) : 4 * g ≤ 4 ^ g := by
  induction g with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · norm_num
    · have hk1 := ih (by omega)
      calc 4 * (k + 1) ≤ 4 * (4 * k) := by omega
        _ ≤ 4 * 4 ^ k := Nat.mul_le_mul_left 4 hk1
        _ = 4 ^ (k + 1) := by rw [← pow_succ']

private lemma nat_eight_mul_le_two_pow {r : ℕ} (hr : 7 ≤ r) : 8 * r ≤ 2 ^ r := by
  obtain ⟨k, rfl⟩ : ∃ k, r = 7 + k := ⟨r - 7, by omega⟩
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 := ih (by omega)
    calc 8 * (7 + (k + 1)) ≤ 2 * (8 * (7 + k)) := by omega
      _ ≤ 2 * 2 ^ (7 + k) := Nat.mul_le_mul_left 2 h1
      _ = 2 ^ (7 + (k + 1)) := by rw [← pow_succ', add_assoc]

private lemma nat_le_pow_self {q : ℕ} (hq : 2 ≤ q) : ∀ m : ℕ, m ≤ q ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := nat_le_pow_self hq m
    have hpow : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
    calc m + 1 ≤ q ^ m + q ^ m := by omega
      _ = 2 * q ^ m := by ring
      _ ≤ q * q ^ m := Nat.mul_le_mul_right _ hq
      _ = q ^ (m + 1) := by rw [← pow_succ']

private lemma sum_properDivisors_serre_lt_main {q g r : ℕ} (hq : 2 ≤ q) (hr : 4 * g + 3 ≤ r) :
    ∑ d ∈ r.properDivisors, ((q : ℝ) ^ d + 1 + (g : ℝ) * (Nat.sqrt (4 * q ^ d) : ℝ)) <
      (q : ℝ) ^ r + 1 - (g : ℝ) * (Nat.sqrt (4 * q ^ r) : ℝ) := by
  set m : ℕ := r / 2
  have hsub : r.properDivisors ⊆ Finset.Icc 1 m := fun d hd ↦ by
    rw [Nat.mem_properDivisors] at hd
    rw [Finset.mem_Icc]
    refine ⟨Nat.pos_of_dvd_of_pos hd.1 (by omega), ?_⟩
    obtain ⟨t, ht⟩ := hd.1
    have ht2 : 2 ≤ t := by
      rcases eq_or_ne t 0 with rfl | ht0
      · rw [mul_zero] at ht; omega
      · rcases eq_or_ne t 1 with rfl | ht1
        · rw [mul_one] at ht; exact absurd ht.symm hd.2.ne
        · omega
    have h2d : 2 * d ≤ r := by nlinarith
    omega
  have hsum_sub :
      ∑ d ∈ r.properDivisors, ((q : ℝ) ^ d + 1 + (g : ℝ) * (Nat.sqrt (4 * q ^ d) : ℝ)) ≤
        ∑ d ∈ Finset.Icc 1 m, ((q : ℝ) ^ d + 1 + (g : ℝ) * (Nat.sqrt (4 * q ^ d) : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hones : ∑ _d ∈ Finset.Icc 1 m, (1 : ℝ) = (m : ℝ) := by
    simp [Finset.sum_const, Nat.card_Icc]
  rcases Nat.eq_zero_or_pos g with rfl | hgpos
  · simp only [Nat.cast_zero, zero_mul, add_zero, sub_zero] at hsum_sub ⊢
    have hsum1 : ∑ d ∈ Finset.Icc 1 m, ((q : ℝ) ^ d + 1) ≤ (2 * (q : ℝ) ^ m - 2) + (m : ℝ) := by
      rw [Finset.sum_add_distrib, hones]
      linarith [geom_sum_pow_le hqR m]
    have hlt : (2 * (q : ℝ) ^ m - 2) + (m : ℝ) < (q : ℝ) ^ r + 1 := by
      have hq2 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
      rcases eq_or_ne r 3 with rfl | hr3
      · have hm1 : m = 1 := rfl
        have hq3 : 4 * (q : ℝ) ≤ (q : ℝ) ^ 3 := by nlinarith
        rw [hm1, Nat.cast_one, pow_one]
        linarith
      · have hr4 : 4 ≤ r := by omega
        have hm2 : 2 ≤ m := by omega
        have hrm : m + 2 ≤ r := by omega
        have hqm_nonneg : 0 ≤ (q : ℝ) ^ m := by positivity
        have hqr : 4 * (q : ℝ) ^ m ≤ (q : ℝ) ^ r := by
          calc 4 * (q : ℝ) ^ m ≤ (q : ℝ) ^ 2 * (q : ℝ) ^ m := by nlinarith
            _ = (q : ℝ) ^ (m + 2) := by rw [← pow_add, add_comm]
            _ ≤ (q : ℝ) ^ r := pow_le_pow_right₀ (by linarith) hrm
        have hmq : (m : ℝ) ≤ (q : ℝ) ^ m := by exact_mod_cast nat_le_pow_self hq m
        have hqm_pos : 0 < (q : ℝ) ^ m := by positivity
        linarith
    linarith
  · set x : ℝ := Real.sqrt (q : ℝ)
    have hx_nonneg : 0 ≤ x := Real.sqrt_nonneg _
    have hx_sq : x ^ 2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
    have hx_ge_one : 1 ≤ x := by nlinarith
    have h4_le_3x : 4 ≤ 3 * x := by nlinarith
    have hsqrt_le : ∀ d : ℕ, (Nat.sqrt (4 * q ^ d) : ℝ) ≤ 2 * x ^ d := fun d ↦ by
      have hsq : ((Nat.sqrt (4 * q ^ d) : ℝ)) ^ 2 ≤ (2 * x ^ d) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm d 2, pow_mul, hx_sq]
        exact_mod_cast natSqrt_four_mul_sq_le (q ^ d)
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.sqrt (4 * q ^ d)), pow_nonneg hx_nonneg d]
    have hsum_bound :
        ∑ d ∈ Finset.Icc 1 m, ((q : ℝ) ^ d + 1 + (g : ℝ) * (Nat.sqrt (4 * q ^ d) : ℝ)) ≤
          (2 * (q : ℝ) ^ m - 2) + (m : ℝ) + (2 * (g : ℝ)) * (4 * x ^ m - 4) := by
      calc ∑ d ∈ Finset.Icc 1 m, ((q : ℝ) ^ d + 1 + (g : ℝ) * (Nat.sqrt (4 * q ^ d) : ℝ))
          ≤ ∑ d ∈ Finset.Icc 1 m, ((q : ℝ) ^ d + 1 + (2 * (g : ℝ)) * x ^ d) :=
            Finset.sum_le_sum fun d _ ↦ by
              have h1 := hsqrt_le d
              have hg_nonneg : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
              nlinarith
        _ = ∑ d ∈ Finset.Icc 1 m, (q : ℝ) ^ d + ∑ _d ∈ Finset.Icc 1 m, (1 : ℝ) +
              (2 * (g : ℝ)) * ∑ d ∈ Finset.Icc 1 m, x ^ d := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ (2 * (q : ℝ) ^ m - 2) + (m : ℝ) + (2 * (g : ℝ)) * (4 * x ^ m - 4) := by
            have h1 := geom_sum_pow_le hqR m
            have h3 := geom_sum_rpow_half_le h4_le_3x hx_nonneg m
            have hg2_nonneg : 0 ≤ 2 * (g : ℝ) := by positivity
            linarith [mul_le_mul_of_nonneg_left h3 hg2_nonneg, hones]
    have hr7 : 7 ≤ r := by omega
    have hxr_eq : x ^ (2 * r) = (q : ℝ) ^ r := by rw [pow_mul x 2 r, hx_sq]
    have hxm_eq : x ^ (2 * m) = (q : ℝ) ^ m := by rw [pow_mul x 2 m, hx_sq]
    have h8g_le_xr : 8 * (g : ℝ) ≤ x ^ r := by
      have h4g : (4 * g : ℝ) ≤ 4 ^ g := by exact_mod_cast nat_four_mul_le_four_pow hgpos
      have hq2g : (4 : ℝ) ^ g ≤ (q : ℝ) ^ (2 * g) := by
        rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by nlinarith) g
      have hqx : 2 ≤ (q : ℝ) * x := by nlinarith
      have hx4g3 : x ^ (4 * g + 3) = (q : ℝ) ^ (2 * g) * ((q : ℝ) * x) := by
        rw [pow_add, show 4 * g = 2 * (2 * g) by ring, pow_mul x 2 (2 * g), hx_sq,
          show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, hx_sq]
      have hxr_ge : x ^ (4 * g + 3) ≤ x ^ r := pow_le_pow_right₀ hx_ge_one hr
      nlinarith [pow_nonneg hx_nonneg (4 * g), show (0 : ℝ) ≤ (q : ℝ) ^ (2 * g) by positivity]
    have h1 : 2 * (g : ℝ) * (Nat.sqrt (4 * q ^ r) : ℝ) / 2 ≤ 4⁻¹ * (q : ℝ) ^ r := by
      have hsr := hsqrt_le r
      have hx2 : (g : ℝ) * (Nat.sqrt (4 * q ^ r) : ℝ) ≤ 2 * (g : ℝ) * x ^ r := by
        nlinarith [show (0 : ℝ) ≤ (g : ℝ) from Nat.cast_nonneg g]
      have hx3 : 8 * (g : ℝ) * x ^ r ≤ x ^ r * x ^ r :=
        mul_le_mul_of_nonneg_right h8g_le_xr (pow_nonneg hx_nonneg r)
      rw [← pow_two, ← pow_mul, mul_comm r 2, hxr_eq] at hx3
      linarith
    have h2 : 2 * (q : ℝ) ^ m ≤ 4⁻¹ * (q : ℝ) ^ r := by
      have h2mr : 2 * m ≤ r := by omega
      have hq3 : (8 : ℝ) ≤ (q : ℝ) ^ 3 := by exact_mod_cast
        (show 8 ≤ q ^ 3 from (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left hq 3))
      have hx67 : (q : ℝ) ^ 3 ≤ x ^ 7 := by
        rw [← hx_sq, ← pow_mul]; exact pow_le_pow_right₀ hx_ge_one (by decide)
      have hx7 : (8 : ℝ) ≤ x ^ (2 * r - 2 * m) :=
        hq3.trans (hx67.trans (pow_le_pow_right₀ hx_ge_one (by omega)))
      have hmul := mul_le_mul_of_nonneg_right hx7 (pow_nonneg hx_nonneg (2 * m))
      rw [← pow_add, Nat.sub_add_cancel (by omega : 2 * m ≤ 2 * r), hxr_eq, hxm_eq] at hmul
      linarith
    have h3 : 8 * (g : ℝ) * x ^ m ≤ 4⁻¹ * (q : ℝ) ^ r := by
      have hx4 : (4 : ℝ) ≤ x ^ (r - m) := by
        have hq2 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
        rw [← hx_sq, ← pow_mul] at hq2
        exact hq2.trans (pow_le_pow_right₀ hx_ge_one (by omega))
      have hxm_le : 4 * x ^ m ≤ x ^ r := by
        calc 4 * x ^ m ≤ x ^ (r - m) * x ^ m :=
              mul_le_mul_of_nonneg_right hx4 (pow_nonneg hx_nonneg m)
          _ = x ^ r := by rw [← pow_add, Nat.sub_add_cancel (by omega : m ≤ r)]
      have hprod := mul_le_mul h8g_le_xr hxm_le (by positivity) (pow_nonneg hx_nonneg r)
      rw [← pow_two, ← pow_mul, mul_comm r 2, hxr_eq] at hprod
      linarith
    have h4 : (m : ℝ) ≤ 8⁻¹ * (q : ℝ) ^ r := by
      have h8r : 8 * m ≤ 2 ^ r :=
        (Nat.mul_le_mul_left 8 (Nat.div_le_self r 2)).trans (nat_eight_mul_le_two_pow hr7)
      have h2q : (2 : ℝ) ^ r ≤ (q : ℝ) ^ r := pow_le_pow_left₀ (by norm_num) hqR r
      have h8m : 8 * (m : ℝ) ≤ (q : ℝ) ^ r :=
        (by exact_mod_cast h8r : 8 * (m : ℝ) ≤ 2 ^ r).trans h2q
      linarith
    have hqr_pos : (0 : ℝ) < (q : ℝ) ^ r := by positivity
    have hg_nonneg : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
    linarith [h1, h2, h3, h4]

/-- **Stichtenoth's existence theorem for high-degree places**: for any algebraic function field
$F / k$ of genus $g$ over an exact finite constant field $k$, every integer $r \ge 4 g + 3$ is
realized as the degree of at least one place $P$ of $F / k$. -/
theorem exists_place_degree_eq_of_four_mul_genus_add_three_le
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {r : ℕ} (hr : 4 * genus k F + 3 ≤ r) :
    ∃ P : Place k F, P.degree = r := by
  have hr1 : 1 ≤ r := by omega
  rw [← one_le_closedPointCount_iff hF r]
  suffices hpos : (0 : ℤ) < (r : ℤ) * (closedPointCount k F r : ℤ) by
    by_contra h0
    have hzero : closedPointCount k F r = 0 := by omega
    rw [hzero, Nat.cast_zero, mul_zero] at hpos
    omega
  rw [mul_closedPointCount_eq_sum_moebius hF hr1]
  have hmem : r ∈ r.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have hpd : r.divisors.erase r = r.properDivisors := by
    ext d; simp only [Finset.mem_erase, Nat.mem_divisors, Nat.mem_properDivisors, ne_eq]
    constructor
    · rintro ⟨hne, hdvd, _⟩; exact ⟨hdvd, Nat.lt_of_le_of_ne (Nat.le_of_dvd hr1 hdvd) hne⟩
    · rintro ⟨hdvd, hlt⟩; exact ⟨hlt.ne, hdvd, by omega⟩
  have hsplit :
      ∑ d ∈ r.divisors, μ (r / d) * (placeDegreeDivSum k F d : ℤ) =
        (placeDegreeDivSum k F r : ℤ) +
          ∑ d ∈ r.properDivisors, μ (r / d) * (placeDegreeDivSum k F d : ℤ) := by
    rw [← Finset.add_sum_erase r.divisors (fun d ↦ μ (r / d) * (placeDegreeDivSum k F d : ℤ)) hmem,
      Nat.div_self hr1, ArithmeticFunction.moebius_apply_one, one_mul, hpd]
  have hmoebius_ge :
      -(∑ d ∈ r.properDivisors, (placeDegreeDivSum k F d : ℤ)) ≤
        ∑ d ∈ r.properDivisors, μ (r / d) * (placeDegreeDivSum k F d : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    have hmu : (-1 : ℤ) ≤ μ (r / d) := (abs_le.mp ArithmeticFunction.abs_moebius_le_one).1
    have hNd : (0 : ℤ) ≤ (placeDegreeDivSum k F d : ℤ) := Nat.cast_nonneg _
    nlinarith
  have hNr_low :
      (Nat.card k : ℤ) ^ r + 1 - (genus k F : ℤ) * (Nat.sqrt (4 * Nat.card k ^ r) : ℤ) ≤
        (placeDegreeDivSum k F r : ℤ) := by
    have h := (abs_le.mp (abs_placeDegreeDivSum_sub_le hF hex hr1)).1
    omega
  have hNd_up :
      ∑ d ∈ r.properDivisors, (placeDegreeDivSum k F d : ℤ) ≤
        ∑ d ∈ r.properDivisors,
          ((Nat.card k : ℤ) ^ d + 1 + (genus k F : ℤ) * (Nat.sqrt (4 * Nat.card k ^ d) : ℤ)) := by
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hd).1 hr1
    have h := (abs_le.mp (abs_placeDegreeDivSum_sub_le hF hex hd1)).2
    omega
  have hmain :
      (∑ d ∈ r.properDivisors,
        ((Nat.card k : ℤ) ^ d + 1 + (genus k F : ℤ) * (Nat.sqrt (4 * Nat.card k ^ d) : ℤ))) <
        (Nat.card k : ℤ) ^ r + 1 - (genus k F : ℤ) * (Nat.sqrt (4 * Nat.card k ^ r) : ℤ) := by
    exact_mod_cast sum_properDivisors_serre_lt_main (Finite.one_lt_card : 2 ≤ Nat.card k) hr
  linarith

end HighDegreePlaces

/-! ### 3. Exceptional prime powers and HKT's maximal genus-one count $N_q(1)$ -/

section GenusOneMaxCount

/-- A prime power $q = p^a$ is **exceptional** (in the sense of Deuring--Waterhouse / HKT) if
$a \ge 3$ is odd and $p \mid \lfloor 2\sqrt{q} \rfloor$. -/
def IsExceptionalPrimePower (q : ℕ) : Prop :=
  ∃ p a : ℕ, p.Prime ∧ q = p ^ a ∧ Odd a ∧ 3 ≤ a ∧ p ∣ Nat.sqrt (4 * q)

/-- Definitional unfolding of `IsExceptionalPrimePower`. -/
lemma isExceptionalPrimePower_def (q : ℕ) :
    IsExceptionalPrimePower q =
      (∃ p a : ℕ, p.Prime ∧ q = p ^ a ∧ Odd a ∧ 3 ≤ a ∧ p ∣ Nat.sqrt (4 * q)) := by
  rfl

/-- Characterization of `IsExceptionalPrimePower`. -/
@[simp, grind =]
lemma isExceptionalPrimePower_iff {q : ℕ} :
    IsExceptionalPrimePower q ↔
      ∃ p a : ℕ, p.Prime ∧ q = p ^ a ∧ Odd a ∧ 3 ≤ a ∧ p ∣ Nat.sqrt (4 * q) := by
  rfl

/-- The HKT formula $q + \lfloor 2\sqrt{q} \rfloor$ (when $q$ is exceptional) or
$q + 1 + \lfloor 2\sqrt{q} \rfloor$ (otherwise) for the maximum number $N_q(1)$ of rational
places of a genus-one function field over $\mathbb{F}_q$. -/
noncomputable def ellipticMaxRationalPlaceBound (q : ℕ) : ℕ :=
  let _ := Classical.propDecidable (IsExceptionalPrimePower q)
  if IsExceptionalPrimePower q then q + Nat.sqrt (4 * q) else q + 1 + Nat.sqrt (4 * q)

/-- Definitional unfolding of `ellipticMaxRationalPlaceBound`. -/
lemma ellipticMaxRationalPlaceBound_def (q : ℕ) :
    ellipticMaxRationalPlaceBound q =
      let _ := Classical.propDecidable (IsExceptionalPrimePower q)
      if IsExceptionalPrimePower q then q + Nat.sqrt (4 * q) else q + 1 + Nat.sqrt (4 * q) := by
  rfl

/-- Evaluation of `ellipticMaxRationalPlaceBound` at an exceptional prime power. -/
theorem ellipticMaxRationalPlaceBound_of_isExceptionalPrimePower {q : ℕ}
    (hq : IsExceptionalPrimePower q) :
    ellipticMaxRationalPlaceBound q = q + Nat.sqrt (4 * q) := by
  rw [ellipticMaxRationalPlaceBound_def]
  exact ite_eq_left hq

/-- Evaluation of `ellipticMaxRationalPlaceBound` at a non-exceptional integer. -/
theorem ellipticMaxRationalPlaceBound_of_not_isExceptionalPrimePower {q : ℕ}
    (hq : ¬ IsExceptionalPrimePower q) :
    ellipticMaxRationalPlaceBound q = q + 1 + Nat.sqrt (4 * q) := by
  rw [ellipticMaxRationalPlaceBound_def]
  exact ite_eq_right hq

/-- Upper bound `ellipticMaxRationalPlaceBound q ≤ q + 1 + Nat.sqrt (4 * q)`. -/
theorem ellipticMaxRationalPlaceBound_le (q : ℕ) :
    ellipticMaxRationalPlaceBound q ≤ q + 1 + Nat.sqrt (4 * q) := by
  classical
  by_cases hq : IsExceptionalPrimePower q
  · rw [ellipticMaxRationalPlaceBound_of_isExceptionalPrimePower hq]; omega
  · rw [ellipticMaxRationalPlaceBound_of_not_isExceptionalPrimePower hq]

/-- Lower bound `q + Nat.sqrt (4 * q) ≤ ellipticMaxRationalPlaceBound q`. -/
theorem le_ellipticMaxRationalPlaceBound (q : ℕ) :
    q + Nat.sqrt (4 * q) ≤ ellipticMaxRationalPlaceBound q := by
  classical
  by_cases hq : IsExceptionalPrimePower q
  · rw [ellipticMaxRationalPlaceBound_of_isExceptionalPrimePower hq]
  · rw [ellipticMaxRationalPlaceBound_of_not_isExceptionalPrimePower hq]; omega

private lemma prime_pow_inj {p₁ p₂ a₁ a₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (ha₁ : 1 ≤ a₁) (heq : p₁ ^ a₁ = p₂ ^ a₂) :
    p₁ = p₂ ∧ a₁ = a₂ := by
  have hdvd₁ : p₁ ∣ p₂ ^ a₂ := heq ▸ dvd_pow_self p₁ (by omega)
  have hdvd₂ : p₁ ∣ p₂ := hp₁.dvd_of_dvd_pow hdvd₁
  have hp_eq : p₁ = p₂ := (hp₂.eq_one_or_self_of_dvd p₁ hdvd₂).resolve_left hp₁.ne_one
  subst hp_eq
  exact ⟨rfl, Nat.pow_right_injective hp₁.two_le heq⟩

private lemma isExceptionalPrimePower_iff_of_eq_pow {q p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (hq : q = p ^ a) :
    IsExceptionalPrimePower q ↔ Odd a ∧ 3 ≤ a ∧ p ∣ Nat.sqrt (4 * q) := by
  rw [isExceptionalPrimePower_iff]
  constructor
  · rintro ⟨p', a', hp', hq', ha'_odd, ha'_ge, hp'_dvd⟩
    obtain ⟨rfl, rfl⟩ := prime_pow_inj hp hp' ha (hq.symm.trans hq')
    exact ⟨ha'_odd, ha'_ge, hp'_dvd⟩
  · rintro ⟨ha_odd, ha_ge, hp_dvd⟩
    exact ⟨p, a, hp, hq, ha_odd, ha_ge, hp_dvd⟩

private lemma closedPointCount_one_weierstrass {k : Type*} [Field k] [Finite k]
    (W : WeierstrassCurve k) [W.IsElliptic] :
    closedPointCount k W.toAffine.FunctionField 1 = W.pointCount := by
  have _ : W.toAffine.IsElliptic := inferInstance
  have _ : Finite {p : k × k // W.toAffine.Equation p.1 p.2} := Subtype.finite
  rw [closedPointCount_def, ← Nat.card_congr W.toAffine.pointEquivDegreeOnePlace,
    ← W.pointCount_eq_card_point]

/-- Every genus-one function field over an exact finite constant field has at least one rational
place of degree $1$. -/
theorem closedPointCount_pos_of_genus_eq_one
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1) :
    1 ≤ closedPointCount k F 1 := by
  have hlow := card_add_one_le_natCard_rationalPlaces_add_genus_mul_natSqrt_four_mul hF hex
  rw [hg, one_mul, ← closedPointCount_def] at hlow
  have hq : 2 ≤ Nat.card k := Finite.one_lt_card
  have hlt : 4 * Nat.card k < (Nat.card k + 1) ^ 2 := by nlinarith
  have hsqrt_le : Nat.sqrt (4 * Nat.card k) ≤ Nat.card k :=
    Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by simpa [sq] using hlt))
  omega

private lemma four_mul_pow_odd_gt_pow_add_one_sq {p k : ℕ} (hp23 : p = 2 ∨ p = 3) (hk : 1 ≤ k) :
    (p ^ (k + 1) + 1) ^ 2 < 4 * p ^ (2 * k + 1) := by
  rcases hp23 with rfl | rfl
  · have hpow : 4 ≤ 2 ^ (k + 1) :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : 4 * 2 ^ (2 * k + 1) = 2 * (2 ^ (k + 1)) ^ 2 := by
      rw [← pow_mul]; ring
    rw [h4]
    nlinarith
  · have hpow : 3 ≤ 3 ^ k :=
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
    have h1 : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
    have h2 : 3 ^ (2 * k + 1) = 3 * (3 ^ k) ^ 2 := by
      rw [pow_succ', ← pow_mul, mul_comm k 2]
    rw [h1, h2]
    nlinarith

/-- **HKT genus-one upper bound**: every genus-one function field $F / k$ over an exact finite
constant field $k$ of cardinality $q$ satisfies $N_1(F / k) \le$ `ellipticMaxRationalPlaceBound q`.
-/
theorem closedPointCount_le_ellipticMaxRationalPlaceBound
    {k : Type*} {F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1) :
    closedPointCount k F 1 ≤ ellipticMaxRationalPlaceBound (Nat.card k) := by
  classical
  have hup := natCard_rationalPlaces_le_add_genus_mul_natSqrt_four_mul hF hex
  rw [hg, one_mul, ← closedPointCount_def] at hup
  by_cases hexcept : IsExceptionalPrimePower (Nat.card k)
  · rw [ellipticMaxRationalPlaceBound_of_isExceptionalPrimePower hexcept]
    by_contra hgt
    have heq : closedPointCount k F 1 = Nat.card k + 1 + Nat.sqrt (4 * Nat.card k) := by omega
    obtain ⟨P₀, hP₀⟩ := (one_le_closedPointCount_iff hF 1).mp
      (closedPointCount_pos_of_genus_eq_one hF hex hg)
    have _ : PerfectField k := inferInstance
    obtain ⟨W, x, y, hEll, hcoord⟩ :=
      P₀.exists_isWeierstrassCoordinates_isElliptic_of_genus_eq_one hF hex hg hP₀
    have _ : W.IsElliptic := hEll
    let e : W.toAffine.FunctionField ≃ₐ[k] F :=
      W.toAffine.functionFieldEquivOfAdjoinEqTop hcoord.equation hcoord.transcendental_x
        (hcoord.adjoin_eq_top hF hP₀)
    have he_cnt : closedPointCount k F 1 = closedPointCount k W.toAffine.FunctionField 1 := by
      rw [closedPointCount_def, closedPointCount_def]
      refine Nat.card_congr ?_
      exact
        { toFun := fun Q ↦ ⟨(Place.mapEquiv e).symm Q.val, by
            rw [Place.mapEquiv_symm_apply, Place.degree_map]; exact Q.property⟩
          invFun := fun P ↦ ⟨Place.mapEquiv e P.val, by
            rw [Place.mapEquiv_apply, Place.degree_map]; exact P.property⟩
          left_inv := fun Q ↦ Subtype.ext ((Place.mapEquiv e).apply_symm_apply Q.val)
          right_inv := fun P ↦ Subtype.ext ((Place.mapEquiv e).symm_apply_apply P.val) }
    rw [he_cnt, closedPointCount_one_weierstrass W] at heq
    have htrace : W.frobeniusTrace = -(Nat.sqrt (4 * Nat.card k) : ℤ) := by
      rw [W.frobeniusTrace_def, heq]
      push_cast; ring
    obtain ⟨p, a, hp, hq_pow, ha_odd, ha_ge, hp_dvd_m⟩ := hexcept
    have _ : Fintype k := Fintype.ofFinite k
    obtain ⟨p₀, hchar₀, n₀, hp₀, hn₀⟩ := FiniteField.card' k
    have hq_pow₀ : Nat.card k = p₀ ^ (n₀ : ℕ) := Nat.card_eq_fintype_card.trans hn₀
    obtain ⟨rfl, -⟩ := prime_pow_inj hp hp₀ (by omega) (hq_pow.symm.trans hq_pow₀)
    have _ : CharP k p := hchar₀
    have hwater := PaperLib.WeierstrassCurve.frobeniusTrace_waterhouse_cases p a W hq_pow
    have hm_pos : 0 < Nat.sqrt (4 * Nat.card k) := by
      have h4q : 4 * 8 ≤ 4 * Nat.card k := by
        have hp2 : 2 ^ 3 ≤ p ^ a :=
          (Nat.pow_le_pow_left hp.two_le 3).trans (Nat.pow_le_pow_right hp.pos ha_ge)
        omega
      exact Nat.sqrt_pos.mpr (by omega)
    rcases hwater with h1 | h2 | h3 | h4 | h5 | h6
    · have hdvdZ : (p : ℤ) ∣ W.frobeniusTrace := by
        rw [htrace]; exact dvd_neg.mpr (Int.natCast_dvd_natCast.mpr hp_dvd_m)
      have hdvd_gcd : p ∣ Int.gcd W.frobeniusTrace p :=
        Nat.dvd_gcd (Int.natCast_dvd.mp hdvdZ) dvd_rfl
      change p ∣ Int.gcd W.frobeniusTrace p at hdvd_gcd
      rw [h1] at hdvd_gcd
      exact absurd (Nat.le_of_dvd one_pos hdvd_gcd) (Nat.not_le_of_gt hp.one_lt)
    · exact (Nat.not_even_iff_odd.mpr ha_odd) h2.1
    · exact (Nat.not_even_iff_odd.mpr ha_odd) h3.1
    · rcases h4 with ⟨_, hp23, hpos | hneg⟩
      · have hgt0 : (0 : ℤ) < (p : ℤ) ^ ((a + 1) / 2) := pow_pos (by exact_mod_cast hp.pos) _
        omega
      · have hsqrt_eq : Nat.sqrt (4 * Nat.card k) = p ^ ((a + 1) / 2) := by
          have : (Nat.sqrt (4 * Nat.card k) : ℤ) = (p : ℤ) ^ ((a + 1) / 2) := by omega
          exact_mod_cast this
        obtain ⟨k₀, rfl⟩ := ha_odd
        have hk₀ : 1 ≤ k₀ := by omega
        have hdiv : (2 * k₀ + 1 + 1) / 2 = k₀ + 1 := by omega
        rw [hdiv] at hsqrt_eq
        have hlt_sq := four_mul_pow_odd_gt_pow_add_one_sq hp23 hk₀
        have hlt_nat := lt_succ_natSqrt_four_mul_sq (Nat.card k)
        rw [hsqrt_eq, hq_pow] at hlt_nat
        omega
    · omega
    · exact (Nat.not_even_iff_odd.mpr ha_odd) h6.1
  · rw [ellipticMaxRationalPlaceBound_of_not_isExceptionalPrimePower hexcept]
    exact hup

private lemma exists_fundamental_discr_factor {Δ : ℕ} (hΔ_pos : 0 < Δ)
    (hΔ_mod : Δ % 4 = 0 ∨ Δ % 4 = 3) :
    ∃ D_K f : ℕ, 0 < f ∧ 0 < D_K ∧ (D_K % 4 = 0 ∨ D_K % 4 = 3) ∧
      (∀ d : ℕ, 0 < d → d ^ 2 ∣ D_K →
        ((D_K / d ^ 2) % 4 = 0 ∨ (D_K / d ^ 2) % 4 = 3) → d = 1) ∧
      f ^ 2 * D_K = Δ := by
  classical
  let S : Finset ℕ :=
    (Finset.Icc 1 Δ).filter fun f ↦ f ^ 2 ∣ Δ ∧ ((Δ / f ^ 2) % 4 = 0 ∨ (Δ / f ^ 2) % 4 = 3)
  have h1S : 1 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc, one_pow, one_dvd, Nat.div_one, true_and]
    exact ⟨⟨le_rfl, hΔ_pos⟩, hΔ_mod⟩
  set f : ℕ := S.max' ⟨1, h1S⟩
  have hfS : f ∈ S := Finset.max'_mem S ⟨1, h1S⟩
  simp only [S, Finset.mem_filter, Finset.mem_Icc] at hfS
  have hf_pos : 0 < f := hfS.1.1
  have hf_dvd : f ^ 2 ∣ Δ := hfS.2.1
  set D_K : ℕ := Δ / f ^ 2
  have hnorm : f ^ 2 * D_K = Δ := Nat.mul_div_cancel' hf_dvd
  have hD_pos : 0 < D_K := Nat.pos_of_ne_zero fun hD0 ↦ by
    rw [hD0, mul_zero] at hnorm
    exact hΔ_pos.ne' hnorm.symm
  refine ⟨D_K, f, hf_pos, hD_pos, hfS.2.2, fun d hd_pos hd_dvd hd_mod ↦ ?_, hnorm⟩
  have hfd_dvd : (f * d) ^ 2 ∣ Δ := by
    obtain ⟨m, hm⟩ := hd_dvd
    refine ⟨m, ?_⟩
    rw [← hnorm, hm]; ring
  have hdiv_eq : Δ / (f * d) ^ 2 = D_K / d ^ 2 := by
    rw [← hnorm, mul_pow, Nat.mul_div_mul_left _ _ (pow_pos hf_pos 2)]
  have hfd_le : f * d ≤ Δ := by
    calc f * d ≤ (f * d) ^ 2 := Nat.le_self_pow (by decide) (f * d)
      _ ≤ Δ := Nat.le_of_dvd hΔ_pos hfd_dvd
  have hfd_mem : f * d ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.mul_pos hf_pos hd_pos, hfd_le⟩, hfd_dvd, hdiv_eq ▸ hd_mod⟩
  have hle : f * d ≤ f := Finset.le_max' S (f * d) hfd_mem
  have hd_le_one : d ≤ 1 := by nlinarith
  omega

private lemma exists_elliptic_frobeniusTrace_eq_via_deuring
    {k : Type*} [Field k] [Finite k] {p : ℕ} (hp : p.Prime) [CharP k p]
    {t : ℤ} (ht : ¬ (p : ℤ) ∣ t) (hlt : t ^ 2 < 4 * (Nat.card k : ℤ)) :
    ∃ (W : WeierstrassCurve k), W.IsElliptic ∧ W.frobeniusTrace = t := by
  set Δ : ℕ := (4 * (Nat.card k : ℤ) - t ^ 2).toNat
  have hΔ_int : (Δ : ℤ) = 4 * (Nat.card k : ℤ) - t ^ 2 := Int.toNat_of_nonneg (by omega)
  have hΔ_pos : 0 < Δ := by omega
  have hΔ_mod : Δ % 4 = 0 ∨ Δ % 4 = 3 := by
    rcases Int.even_or_odd t with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have h4 : (r + r) ^ 2 = 4 * r ^ 2 := by ring
      omega
    · have h4 : (2 * r + 1) ^ 2 = 4 * (r ^ 2 + r) + 1 := by ring
      omega
  obtain ⟨D_K, f, hf_pos, hD_pos, hD_mod, hfund, hnorm⟩ :=
    exists_fundamental_discr_factor hΔ_pos hΔ_mod
  have hnormZ : (f : ℤ) ^ 2 * (D_K : ℤ) = 4 * (Nat.card k : ℤ) - t ^ 2 := by
    rw [← hΔ_int]
    exact_mod_cast hnorm
  obtain ⟨c, hc⟩ :=
    DeuringExistence.nonempty_curveFiber_of_fundamental hp ht hf_pos hD_pos hD_mod hfund hnormZ
  obtain ⟨E, rfl⟩ := Quotient.exists_rep c
  rw [IdealAction.mem_curveFiber, BurnsideMass.IsoClass.frobeniusTrace_mk] at hc
  exact ⟨E.val, E.property, hc.1⟩

private lemma natSqrt_eq_of_sq_le_lt {n r : ℕ} (h1 : r ^ 2 ≤ n) (h2 : n < (r + 1) ^ 2) :
    Nat.sqrt n = r :=
  le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by simpa [sq] using h2)))
    (Nat.le_sqrt.mpr (by simpa [sq] using h1))

private lemma zmod_two_trace_zero :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let W : WeierstrassCurve (ZMod 2) := ⟨0, 0, 1, 0, 0⟩
    W.IsElliptic ∧ W.frobeniusTrace = 0 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let W : WeierstrassCurve (ZMod 2) := ⟨0, 0, 1, 0, 0⟩
  have hpc : W.pointCount = 3 := by
    rw [WeierstrassCurve.pointCount_def, Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun P : ZMod 2 × ZMod 2 ↦ P.2 ^ 2 + P.2 = P.1 ^ 3) fun P ↦ by
        rw [WeierstrassCurve.Affine.equation_iff]; simp [W]), Nat.card_eq_fintype_card]; decide
  exact ⟨by rw [WeierstrassCurve.isElliptic_iff]; decide,
    by rw [WeierstrassCurve.frobeniusTrace_def, hpc, Nat.card_zmod]; norm_num⟩

private lemma zmod_three_trace_zero :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let W : WeierstrassCurve (ZMod 3) := ⟨0, 0, 0, -1, 0⟩
    W.IsElliptic ∧ W.frobeniusTrace = 0 := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let W : WeierstrassCurve (ZMod 3) := ⟨0, 0, 0, -1, 0⟩
  have hpc : W.pointCount = 4 := by
    rw [WeierstrassCurve.pointCount_def, Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun P : ZMod 3 × ZMod 3 ↦ P.2 ^ 2 = P.1 ^ 3 - P.1) fun P ↦ by
        rw [WeierstrassCurve.Affine.equation_iff]; simp [W]), Nat.card_eq_fintype_card]; decide
  exact ⟨by rw [WeierstrassCurve.isElliptic_iff]; decide,
    by rw [WeierstrassCurve.frobeniusTrace_def, hpc, Nat.card_zmod]; norm_num⟩

private lemma exists_supersingular_zmod_trace_zero (p : ℕ) [Fact p.Prime] :
    ∃ (W : WeierstrassCurve (ZMod p)), W.IsElliptic ∧ W.frobeniusTrace = 0 := by
  have hp : p.Prime := Fact.out
  by_cases hp2 : p = 2
  · subst hp2
    exact ⟨⟨0, 0, 1, 0, 0⟩, zmod_two_trace_zero.1, zmod_two_trace_zero.2⟩
  · by_cases hp3 : p = 3
    · subst hp3
      exact ⟨⟨0, 0, 0, -1, 0⟩, zmod_three_trace_zero.1, zmod_three_trace_zero.2⟩
    · rcases hp.eq_two_or_odd with rfl | _
      · exact absurd rfl hp2
      · have hp5 : 5 ≤ p := by have := hp.two_le; omega
        obtain ⟨W, hW_ell, hW_ss⟩ := DeuringReduction.exists_supersingular_of_prime (F := ZMod p) hp
        have hq : Nat.card (ZMod p) = p ^ (2 * 0 + 1) := by rw [Nat.card_zmod]; ring
        exact ⟨W, hW_ell, SupersingularMass.frobeniusTrace_eq_zero_of_isSupersingular_odd
          hp hp5 hq W hW_ss⟩

private lemma frobeniusPowTrace_two_mul_of_trace_zero
    {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] (htr : W.frobeniusTrace = 0) :
    ∀ b : ℕ, W.frobeniusPowTrace (2 * b) = 2 * (-1 : ℤ) ^ b * (p : ℤ) ^ b
  | 0 => by
    rw [mul_zero, W.frobeniusPowTrace_zero, pow_zero, pow_zero, mul_one, mul_one]
  | b + 1 => by
    have ih := frobeniusPowTrace_two_mul_of_trace_zero W htr b
    rw [show 2 * (b + 1) = 2 * b + 2 by ring, W.frobeniusPowTrace_add_two (2 * b), htr, zero_mul,
      zero_sub, Nat.card_zmod, ih, pow_succ', pow_succ']
    ring

private lemma exists_elliptic_even_power_maximal
    {k : Type*} [Field k] [Finite k] {p b : ℕ} (hp : p.Prime) [CharP k p]
    (hq : Nat.card k = p ^ (2 * b)) :
    ∃ (W : WeierstrassCurve k), W.IsElliptic ∧ W.frobeniusTrace = -(2 * (p : ℤ) ^ b) := by
  have _ : Fact p.Prime := ⟨hp⟩
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  have hfinrank : Module.finrank (ZMod p) k = 2 * b := by
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := k)
    rw [Nat.card_zmod, hq] at h1
    exact (Nat.pow_right_injective hp.two_le h1).symm
  obtain ⟨W₀, hW₀_ell, hW₀_tr⟩ := exists_supersingular_zmod_trace_zero p
  have _ : W₀.IsElliptic := hW₀_ell
  have htrace_base : (W₀.baseChange k).frobeniusTrace = 2 * (-1 : ℤ) ^ b * (p : ℤ) ^ b := by
    rw [← W₀.frobeniusPowTrace_finrank k, hfinrank]
    exact frobeniusPowTrace_two_mul_of_trace_zero W₀ hW₀_tr b
  rcases Nat.even_or_odd b with hb_even | hb_odd
  · have hneg1 : (-1 : ℤ) ^ b = 1 := hb_even.neg_one_pow
    rw [hneg1, mul_one] at htrace_base
    have _ : NeZero 2 := ⟨by decide⟩
    let L := FiniteField.Extension k p 2
    have _ : Algebra.IsQuadraticExtension k L := ⟨FiniteField.finrank_extension k p 2⟩
    have _ : PerfectField k := inferInstance
    have _ : Algebra.IsSeparable k L := inferInstance
    refine ⟨(W₀.baseChange k).quadraticTwist L, inferInstance, ?_⟩
    rw [WeierstrassCurve.frobeniusTrace_quadraticTwist, htrace_base]
  · have hneg1 : (-1 : ℤ) ^ b = -1 := hb_odd.neg_one_pow
    rw [hneg1] at htrace_base
    refine ⟨W₀.baseChange k, inferInstanceAs (W₀.map _).IsElliptic, ?_⟩
    linarith

private lemma exists_elliptic_prime_maximal_two_three
    {k : Type*} [Field k] [Finite k] {p : ℕ} (hp23 : p = 2 ∨ p = 3) [CharP k p]
    (hq : Nat.card k = p) :
    ∃ (W : WeierstrassCurve k), W.IsElliptic ∧ W.frobeniusTrace = -(Nat.sqrt (4 * p) : ℤ) := by
  rcases hp23 with rfl | rfl
  · let _ : Algebra (ZMod 2) k := ZMod.algebra k 2
    have hfinrank : Module.finrank (ZMod 2) k = 1 := by
      have h1 := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := k)
      rw [Nat.card_zmod, hq] at h1
      exact (Nat.pow_right_injective (by decide : 2 ≤ 2) (h1.symm.trans (pow_one 2).symm))
    let W₀ : WeierstrassCurve (ZMod 2) := ⟨0, 0, 1, 1, 0⟩
    have hEll₀ : W₀.IsElliptic := by
      rw [WeierstrassCurve.isElliptic_iff]
      have hΔ : W₀.Δ = 1 := by
        simp only [W₀, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.b₆, WeierstrassCurve.b₈]
        decide
      rw [hΔ]
      exact isUnit_one
    have hcnt₀ : W₀.pointCount = 5 := by
      rw [WeierstrassCurve.pointCount_def, Nat.card_congr (Equiv.subtypeEquivRight
        (q := fun P : ZMod 2 × ZMod 2 ↦ P.2 ^ 2 + P.2 = P.1 ^ 3 + P.1) fun P ↦ by
          rw [WeierstrassCurve.Affine.equation_iff]
          change P.2 ^ 2 + 0 * P.1 * P.2 + 1 * P.2 =
            P.1 ^ 3 + 0 * P.1 ^ 2 + 1 * P.1 + 0 ↔ _
          constructor <;> intro h <;> linear_combination h),
        Nat.card_eq_fintype_card]
      decide
    have htr₀ : W₀.frobeniusTrace = -2 := by
      rw [WeierstrassCurve.frobeniusTrace_def, hcnt₀, Nat.card_zmod]
      norm_num
    refine ⟨W₀.baseChange k, inferInstanceAs (W₀.map _).IsElliptic, ?_⟩
    rw [← W₀.frobeniusPowTrace_finrank k, hfinrank, W₀.frobeniusPowTrace_one, htr₀,
      natSqrt_eq_of_sq_le_lt (r := 2) (by norm_num) (by norm_num)]
    norm_num
  · let _ : Algebra (ZMod 3) k := ZMod.algebra k 3
    have hfinrank : Module.finrank (ZMod 3) k = 1 := by
      have h1 := Module.natCard_eq_pow_finrank (K := ZMod 3) (V := k)
      rw [Nat.card_zmod, hq] at h1
      exact (Nat.pow_right_injective (by decide : 2 ≤ 3) (h1.symm.trans (pow_one 3).symm))
    let W₀ : WeierstrassCurve (ZMod 3) := ⟨0, 0, 0, -1, 1⟩
    have hEll₀ : W₀.IsElliptic := by
      rw [WeierstrassCurve.isElliptic_iff]
      have hΔ : W₀.Δ = 1 := by
        simp only [W₀, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.b₆, WeierstrassCurve.b₈]
        decide
      rw [hΔ]
      exact isUnit_one
    have hcnt₀ : W₀.pointCount = 7 := by
      rw [WeierstrassCurve.pointCount_def, Nat.card_congr (Equiv.subtypeEquivRight
        (q := fun P : ZMod 3 × ZMod 3 ↦ P.2 ^ 2 = P.1 ^ 3 - P.1 + 1) fun P ↦ by
          rw [WeierstrassCurve.Affine.equation_iff]
          change P.2 ^ 2 + 0 * P.1 * P.2 + 0 * P.2 =
            P.1 ^ 3 + 0 * P.1 ^ 2 + (-1) * P.1 + 1 ↔ _
          constructor <;> intro h <;> linear_combination h),
        Nat.card_eq_fintype_card]
      decide
    have htr₀ : W₀.frobeniusTrace = -3 := by
      rw [WeierstrassCurve.frobeniusTrace_def, hcnt₀, Nat.card_zmod]
      norm_num
    refine ⟨W₀.baseChange k, inferInstanceAs (W₀.map _).IsElliptic, ?_⟩
    rw [← W₀.frobeniusPowTrace_finrank k, hfinrank, W₀.frobeniusPowTrace_one, htr₀,
      natSqrt_eq_of_sq_le_lt (r := 3) (by norm_num) (by norm_num)]
    norm_num

/-- **Attainment of $N_q(1)$**: for every finite field $k$, there exists an elliptic curve $W / k$
whose function field has exact rational place count `ellipticMaxRationalPlaceBound (Nat.card k)`. -/
theorem exists_elliptic_closedPointCount_eq_ellipticMaxRationalPlaceBound
    {k : Type*} [Field k] [Finite k] :
    ∃ (W : WeierstrassCurve k), W.IsElliptic ∧
      closedPointCount k W.toAffine.FunctionField 1 =
        ellipticMaxRationalPlaceBound (Nat.card k) := by
  have _ : Fintype k := Fintype.ofFinite k
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' k
  set q : ℕ := Nat.card k
  set a : ℕ := (n : ℕ)
  set m : ℕ := Nat.sqrt (4 * q)
  have ha_pos : 1 ≤ a := n.pos
  have hq : q = p ^ a := Nat.card_eq_fintype_card.trans hcard
  have hq_ge : 2 ≤ q := Finite.one_lt_card
  have hm_pos : 1 ≤ m := Nat.sqrt_pos.mpr (by omega)
  suffices htr : ∃ (W : WeierstrassCurve k), W.IsElliptic ∧
      W.frobeniusTrace = (q : ℤ) + 1 - (ellipticMaxRationalPlaceBound q : ℤ) by
    obtain ⟨W, hEll, hW⟩ := htr
    refine ⟨W, hEll, ?_⟩
    have _ : W.IsElliptic := hEll
    rw [closedPointCount_one_weierstrass W]
    rw [W.frobeniusTrace_def] at hW
    omega
  by_cases hexcept : IsExceptionalPrimePower q
  · rw [ellipticMaxRationalPlaceBound_of_isExceptionalPrimePower hexcept]
    obtain ⟨_, _, hp_dvd⟩ := (isExceptionalPrimePower_iff_of_eq_pow hp ha_pos hq).mp hexcept
    set t : ℤ := -((m : ℤ) - 1)
    have ht_ndvd : ¬ (p : ℤ) ∣ t := by
      intro ⟨r, hr⟩
      have hpm : (p : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hp_dvd
      have hp1 : (p : ℤ) ∣ 1 := by
        have h1 : (1 : ℤ) = (m : ℤ) + t := by simp only [t]; ring
        rw [h1]
        exact dvd_add hpm ⟨r, hr⟩
      exact hp.not_dvd_one (Int.natCast_dvd.mp hp1)
    have ht_sq : t ^ 2 < 4 * (q : ℤ) := by
      have hm_lt : (m - 1) ^ 2 < m ^ 2 := by zify [hm_pos]; nlinarith
      have hmsq : m ^ 2 ≤ 4 * q := natSqrt_four_mul_sq_le q
      have hlt : ((m - 1 : ℕ) : ℤ) ^ 2 < 4 * (q : ℤ) := by exact_mod_cast hm_lt.trans_le hmsq
      have htsq : t ^ 2 = ((m - 1 : ℕ) : ℤ) ^ 2 := by
        dsimp only [t]; rw [Int.natCast_sub hm_pos]; ring
      rwa [htsq]
    obtain ⟨W, hEll, hW⟩ := exists_elliptic_frobeniusTrace_eq_via_deuring hp ht_ndvd ht_sq
    refine ⟨W, hEll, ?_⟩
    rw [hW]
    push_cast
    ring
  · rw [ellipticMaxRationalPlaceBound_of_not_isExceptionalPrimePower hexcept]
    rcases Nat.even_or_odd a with ha_even | ha_odd
    · obtain ⟨b, hb⟩ := ha_even
      have hb_pos : 1 ≤ b := by omega
      have hq2b : q = p ^ (2 * b) := by rw [hq, hb, two_mul]
      have hm_eq : Nat.sqrt (4 * q) = 2 * p ^ b := by
        have h4q : 4 * q = (2 * p ^ b) * (2 * p ^ b) := by
          rw [hq2b]
          calc 4 * p ^ (2 * b) = 2 ^ 2 * (p ^ b) ^ 2 := by
                rw [← pow_mul, mul_comm b 2]; norm_num
            _ = (2 * p ^ b) * (2 * p ^ b) := by ring
        rw [h4q, Nat.sqrt_eq]
      obtain ⟨W, hEll, hW⟩ := exists_elliptic_even_power_maximal hp hq2b
      refine ⟨W, hEll, ?_⟩
      rw [hW, hm_eq]
      push_cast
      ring
    · by_cases hpm : p ∣ m
      · obtain ⟨k₀, hk₀⟩ := ha_odd
        have hk₀_zero : k₀ = 0 := by
          by_contra hk0
          exact hexcept ((isExceptionalPrimePower_iff_of_eq_pow hp ha_pos hq).mpr
            ⟨⟨k₀, hk₀⟩, by omega, hpm⟩)
        have ha1 : a = 1 := by omega
        have hqp : q = p := by rw [hq, ha1, pow_one]
        have hp_le_4 : p ≤ 4 := by
          have hp_le_m : p ≤ m := Nat.le_of_dvd hm_pos hpm
          have hsq : p ^ 2 ≤ 4 * p := by
            calc p ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hp_le_m 2
              _ ≤ 4 * q := natSqrt_four_mul_sq_le q
              _ = 4 * p := by rw [hqp]
          nlinarith [hp.two_le]
        have hp23 : p = 2 ∨ p = 3 := by
          rcases hp.eq_two_or_odd with rfl | hodd
          · exact Or.inl rfl
          · right; have := hp.two_le; omega
        obtain ⟨W, hEll, hW⟩ := exists_elliptic_prime_maximal_two_three hp23 hqp
        refine ⟨W, hEll, ?_⟩
        rw [hW, ← hqp]
        push_cast
        ring
      · have ht_ndvd : ¬ (p : ℤ) ∣ -(m : ℤ) := fun hdvd ↦
          hpm (Int.natCast_dvd.mp (dvd_neg.mp hdvd))
        have hnot_sq : ¬ IsSquare q := by
          rintro ⟨r, hr⟩
          have hr_sq : q = r ^ 2 := by rw [hr, sq]
          have hfact := congrArg (fun x : ℕ ↦ x.factorization p) (hq.symm.trans hr_sq)
          rw [hp.factorization_pow, Nat.factorization_pow, Finsupp.single_eq_same,
            smul_apply, smul_eq_mul] at hfact
          obtain ⟨j, hj⟩ := ha_odd
          omega
        have hdisc_ne : finiteFieldDisc q ≠ 0 := by
          rwa [ne_eq, finiteFieldDisc_eq_zero_iff]
        have hdisc_neg : finiteFieldDisc q < 0 :=
          lt_of_le_of_ne (finiteFieldDisc_nonpos q) hdisc_ne
        have ht_sq : (-(m : ℤ)) ^ 2 < 4 * (q : ℤ) := by
          rw [finiteFieldDisc_def] at hdisc_neg
          linarith [neg_sq (m : ℤ)]
        obtain ⟨W, hEll, hW⟩ := exists_elliptic_frobeniusTrace_eq_via_deuring hp ht_ndvd ht_sq
        refine ⟨W, hEll, ?_⟩
        rw [hW]
        push_cast
        ring

private structure SmallCarrier (k : Type) [Field k] (d : ℕ) : Type where
  val : Fin d → RatFunc k

private lemma exists_type_zero_iso_of_isFunctionField
    {k : Type*} {F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    ∃ (k₀ F₀ : Type) (_ : Field k₀) (_ : Finite k₀) (_ : Field F₀) (_ : Algebra k₀ F₀),
      Nat.card k₀ = Nat.card k ∧ IsFunctionField k₀ F₀ ∧ IsIntegrallyClosedIn k₀ F₀ ∧
        genus k₀ F₀ = genus k F ∧ closedPointCount k₀ F₀ 1 = closedPointCount k F 1 := by
  classical
  have _ : Fintype k := Fintype.ofFinite k
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' k
  have _ : Fact p.Prime := ⟨hp⟩
  let k₀ : Type := GaloisField p (n : ℕ)
  have _ : Fintype k₀ := Fintype.ofFinite k₀
  have hcard₀ : Nat.card k₀ = Nat.card k := by
    rw [GaloisField.card (p := p) (n := (n : ℕ)) n.pos.ne', Nat.card_eq_fintype_card, hcard]
  have hcard_fin : Fintype.card k = Fintype.card k₀ := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard₀]
  let σ : k ≃+* k₀ := FiniteField.ringEquivOfCardEq hcard_fin
  obtain ⟨x, hx⟩ := hF.exists_transcendental
  have _ : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
  let φ : RatFunc k₀ ≃+* k⟮x⟯ :=
    (RatFunc.mapRingEquiv σ.symm).trans (RatFunc.algEquivOfTranscendental x hx).toRingEquiv
  let _ : Algebra (RatFunc k₀) F := ((algebraMap k⟮x⟯ F).comp φ.toRingHom).toAlgebra
  have _ : FiniteDimensional (RatFunc k₀) F :=
    Module.Finite.of_equiv_equiv φ.symm (RingEquiv.refl F) (RingHom.ext fun z ↦ by
      simp only [RingHom.comp_apply]
      change (algebraMap k⟮x⟯ F) (φ (φ.symm z)) = algebraMap k⟮x⟯ F z
      rw [φ.apply_symm_apply])
  let b := Module.finBasis (RatFunc k₀) F
  let d : ℕ := Module.finrank (RatFunc k₀) F
  let F₀ : Type := SmallCarrier k₀ d
  let e_small : F₀ ≃ (Fin d → RatFunc k₀) :=
    ⟨SmallCarrier.val, SmallCarrier.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
  let e : F₀ ≃ F := e_small.trans b.equivFun.toEquiv.symm
  let _ : Field F₀ := e.field
  let τ : F ≃+* F₀ := e.ringEquiv.symm
  let _ : Algebra k₀ F₀ := ((τ.toRingHom.comp (algebraMap k F)).comp σ.symm.toRingHom).toAlgebra
  have hcompat : ∀ c : k, τ (algebraMap k F c) = algebraMap k₀ F₀ (σ c) := fun c ↦ by
    change τ (algebraMap k F c) = τ (algebraMap k F (σ.symm (σ c)))
    rw [σ.symm_apply_apply]
  have hx₀ : Transcendental k₀ (τ x) := fun ⟨q, hq0, hq⟩ ↦ by
    refine hx ⟨q.map σ.symm.toRingHom, (Polynomial.map_ne_zero_iff σ.symm.injective).mpr hq0, ?_⟩
    have hcomp_ring :
        τ.toRingHom.comp ((algebraMap k F).comp σ.symm.toRingHom) = algebraMap k₀ F₀ :=
      RingHom.ext fun c ↦ by simp [hcompat]
    have h_ev := Polynomial.hom_eval₂ q ((algebraMap k F).comp σ.symm.toRingHom) τ.toRingHom x
    rw [hcomp_ring] at h_ev
    apply τ.injective
    rw [map_zero, Polynomial.aeval_def, Polynomial.eval₂_map]
    change τ.toRingHom (Polynomial.eval₂ ((algebraMap k F).comp σ.symm.toRingHom) x q) = 0
    rw [h_ev]
    simpa [Polynomial.aeval_def] using hq
  let ψ_kx : k⟮x⟯ ≃+* k₀⟮τ x⟯ :=
    (RatFunc.algEquivOfTranscendental x hx).symm.toRingEquiv.trans
      ((RatFunc.mapRingEquiv σ).trans (RatFunc.algEquivOfTranscendental (τ x) hx₀).toRingEquiv)
  let f₁ := ((algebraMap k₀⟮τ x⟯ F₀).comp ψ_kx.toRingHom).comp
    (RatFunc.algEquivOfTranscendental x hx).toRingEquiv.toRingHom
  let f₂ := (τ.toRingHom.comp (algebraMap k⟮x⟯ F)).comp
    (RatFunc.algEquivOfTranscendental x hx).toRingEquiv.toRingHom
  have hψ_compat :
      (algebraMap k₀⟮τ x⟯ F₀).comp ψ_kx.toRingHom = τ.toRingHom.comp (algebraMap k⟮x⟯ F) := by
    have h1 : f₁ = f₂ := IsFractionRing.ringHom_ext (A := k[X]) fun p ↦ RingHom.congr_fun
      (Polynomial.ringHom_ext (f := f₁.comp (algebraMap k[X] (RatFunc k)))
        (g := f₂.comp (algebraMap k[X] (RatFunc k))) (fun c ↦ by
          change ((RatFunc.algEquivOfTranscendental (τ x) hx₀) (RatFunc.mapRingEquiv σ
              ((RatFunc.algEquivOfTranscendental x hx).symm ((RatFunc.algEquivOfTranscendental x hx)
                (algebraMap k[X] (RatFunc k) (C c))))) : F₀) =
            τ (((RatFunc.algEquivOfTranscendental x hx)
              (algebraMap k[X] (RatFunc k) (C c)) : k⟮x⟯) : F)
          rw [AlgEquiv.symm_apply_apply, RatFunc.mapRingEquiv_algebraMap, Polynomial.map_C,
            RatFunc.algEquivOfTranscendental_algebraMap,
            RatFunc.algEquivOfTranscendental_algebraMap, Polynomial.aeval_C, Polynomial.aeval_C]
          exact (hcompat c).symm) (by simp [f₁, f₂, ψ_kx])) p
    exact RingHom.ext fun z ↦ by
      simpa [f₁, f₂] using RingHom.congr_fun h1 ((RatFunc.algEquivOfTranscendental x hx).symm z)
  have _ : FiniteDimensional k₀⟮τ x⟯ F₀ := Module.Finite.of_equiv_equiv ψ_kx τ hψ_compat
  have hF₀ : IsFunctionField k₀ F₀ := IsFunctionField.of_finiteDimensional_adjoin hx₀
  have hex₀ : IsIntegrallyClosedIn k₀ F₀ := by
    rw [isIntegrallyClosedIn_iff]
    refine ⟨(algebraMap k₀ F₀).injective, fun {y} hy ↦ ?_⟩
    obtain ⟨q, hq_mon, hqy⟩ := hy
    have hinv : IsIntegral k (τ.symm y) := by
      refine ⟨q.map σ.symm.toRingHom, hq_mon.map σ.symm.toRingHom, ?_⟩
      apply τ.injective
      rw [map_zero, Polynomial.eval₂_map]
      have hcomp_ring :
          τ.toRingHom.comp ((algebraMap k F).comp σ.symm.toRingHom) = algebraMap k₀ F₀ :=
        RingHom.ext fun c ↦ by simp [hcompat]
      have h2 :=
        Polynomial.hom_eval₂ q ((algebraMap k F).comp σ.symm.toRingHom) τ.toRingHom (τ.symm y)
      rw [hcomp_ring] at h2
      change τ.toRingHom
        (Polynomial.eval₂ ((algebraMap k F).comp σ.symm.toRingHom) (τ.symm y) q) = 0
      rw [h2]
      simpa using hqy
    obtain ⟨c, hc⟩ := (isIntegrallyClosedIn_iff.mp hex).2 hinv
    exact ⟨σ c, by rw [← hcompat, hc, τ.apply_symm_apply]⟩
  have hg₀ : genus k₀ F₀ = genus k F := genus_eq_of_ringEquiv σ τ hcompat
  have hcnt₀ : closedPointCount k₀ F₀ 1 = closedPointCount k F 1 := by
    rw [closedPointCount_def, closedPointCount_def]
    refine (Nat.card_congr ?_).symm
    let ep := Place.equivOfRingEquiv σ τ hcompat
    exact
      { toFun := fun P ↦ ⟨ep P.val, by rw [Place.degree_equivOfRingEquiv]; exact P.property⟩
        invFun := fun Q ↦ ⟨ep.symm Q.val, by
          have h := Place.degree_equivOfRingEquiv σ τ hcompat (ep.symm Q.val)
          rw [ep.apply_symm_apply] at h
          exact h.symm.trans Q.property⟩
        left_inv := fun P ↦ Subtype.ext (ep.left_inv P.val)
        right_inv := fun Q ↦ Subtype.ext (ep.right_inv Q.val) }
  exact ⟨k₀, F₀, inferInstance, inferInstance, inferInstance, inferInstance, hcard₀, hF₀, hex₀,
    hg₀, hcnt₀⟩

/-- **Ihara / HKT maximal rational place count $N_q(g)$**: the supremum of rational place counts
$N_1(F / k)$ over all algebraic function fields $F / k$ of genus $g$ with exact finite constant
field $k$ of cardinality $q$. -/
noncomputable def maxRationalPlaceCount (q g : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ (k F : Type) (_ : Field k) (_ : Finite k) (_ : Field F) (_ : Algebra k F),
    Nat.card k = q ∧ IsFunctionField k F ∧ IsIntegrallyClosedIn k F ∧ genus k F = g ∧
      closedPointCount k F 1 = n}

/-- Definitional unfolding of `maxRationalPlaceCount`. -/
lemma maxRationalPlaceCount_def (q g : ℕ) :
    maxRationalPlaceCount q g =
      sSup {n : ℕ | ∃ (k F : Type) (_ : Field k) (_ : Finite k) (_ : Field F) (_ : Algebra k F),
        Nat.card k = q ∧ IsFunctionField k F ∧ IsIntegrallyClosedIn k F ∧ genus k F = g ∧
          closedPointCount k F 1 = n} := by
  rfl

private lemma bddAbove_maxRationalPlaceCount_set (q g : ℕ) :
    BddAbove {n : ℕ | ∃ (k F : Type) (_ : Field k) (_ : Finite k) (_ : Field F) (_ : Algebra k F),
      Nat.card k = q ∧ IsFunctionField k F ∧ IsIntegrallyClosedIn k F ∧ genus k F = g ∧
        closedPointCount k F 1 = n} := by
  refine ⟨q + 1 + g * Nat.sqrt (4 * q), ?_⟩
  rintro n ⟨k, F, _, _, _, _, rfl, hF, hex, rfl, rfl⟩
  rw [closedPointCount_def]
  exact natCard_rationalPlaces_le_add_genus_mul_natSqrt_four_mul hF hex

/-- Every function field $F / k$ over an exact finite constant field satisfies
$a_1(F / k) \le N_{\lvert k \rvert}(g(F / k))$. -/
theorem closedPointCount_le_maxRationalPlaceCount
    {k : Type*} {F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    closedPointCount k F 1 ≤ maxRationalPlaceCount (Nat.card k) (genus k F) := by
  obtain ⟨k₀, F₀, _, _, _, _, hcard₀, hF₀, hex₀, hg₀, hcnt₀⟩ :=
    exists_type_zero_iso_of_isFunctionField hF hex
  rw [maxRationalPlaceCount_def, ← hcnt₀]
  exact le_csSup (bddAbove_maxRationalPlaceCount_set (Nat.card k) (genus k F))
    ⟨k₀, F₀, inferInstance, inferInstance, inferInstance, inferInstance,
      hcard₀, hF₀, hex₀, hg₀, rfl⟩

/-- **Global Serre upper bound on $N_q(g)$**: $N_q(g) \le q + 1 + g \lfloor 2\sqrt{q} \rfloor$ for
every $q, g \in \mathbb{N}$. -/
theorem maxRationalPlaceCount_le_hasse_weil_serre (q g : ℕ) :
    maxRationalPlaceCount q g ≤ q + 1 + g * Nat.sqrt (4 * q) := by
  classical
  rw [maxRationalPlaceCount_def]
  set S : Set ℕ :=
    {n : ℕ | ∃ (k F : Type) (_ : Field k) (_ : Finite k) (_ : Field F) (_ : Algebra k F),
      Nat.card k = q ∧ IsFunctionField k F ∧ IsIntegrallyClosedIn k F ∧ genus k F = g ∧
        closedPointCount k F 1 = n}
  by_cases hne : S.Nonempty
  · refine csSup_le hne ?_
    rintro n ⟨k, F, _, _, _, _, rfl, hF, hex, rfl, rfl⟩
    rw [closedPointCount_def]
    exact natCard_rationalPlaces_le_add_genus_mul_natSqrt_four_mul hF hex
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, sSup_empty, Nat.bot_eq_zero]
    omega

/-- **HKT formula for $N_q(1)$**: for every prime power $q$,
`maxRationalPlaceCount q 1 = ellipticMaxRationalPlaceBound q`. -/
theorem maxRationalPlaceCount_one_eq_ellipticMaxRationalPlaceBound
    {q : ℕ} (hq : IsPrimePow q) :
    maxRationalPlaceCount q 1 = ellipticMaxRationalPlaceBound q := by
  obtain ⟨p, a, hp, ha_pos, hpa⟩ := (isPrimePow_nat_iff q).mp hq
  have _ : Fact p.Prime := ⟨hp⟩
  let k : Type := GaloisField p a
  have hcard : Nat.card k = q := (GaloisField.card p a ha_pos.ne').trans hpa
  obtain ⟨W, hEll, hcnt⟩ :=
    exists_elliptic_closedPointCount_eq_ellipticMaxRationalPlaceBound (k := k)
  have _ : W.toAffine.IsElliptic := hEll
  rw [hcard] at hcnt
  have hmem : ellipticMaxRationalPlaceBound q ∈
      {n : ℕ | ∃ (k₀ F₀ : Type) (_ : Field k₀) (_ : Finite k₀) (_ : Field F₀) (_ : Algebra k₀ F₀),
        Nat.card k₀ = q ∧ IsFunctionField k₀ F₀ ∧ IsIntegrallyClosedIn k₀ F₀ ∧ genus k₀ F₀ = 1 ∧
          closedPointCount k₀ F₀ 1 = n} :=
    ⟨k, W.toAffine.FunctionField, inferInstance, inferInstance, inferInstance, inferInstance,
      hcard, W.toAffine.isFunctionField, W.toAffine.isIntegrallyClosedIn_functionField,
      W.toAffine.genus_functionField, hcnt⟩
  rw [maxRationalPlaceCount_def]
  refine le_antisymm (csSup_le ⟨_, hmem⟩ ?_)
    (le_csSup (bddAbove_maxRationalPlaceCount_set q 1) hmem)
  rintro n ⟨k₀, F₀, _, _, _, _, rfl, hF₀, hex₀, hg₀, rfl⟩
  exact closedPointCount_le_ellipticMaxRationalPlaceBound hF₀ hex₀ hg₀

/-- Over any finite field $k$, $N_{|k|}(1) = \mathrm{ellipticMaxRationalPlaceBound}(|k|)$. -/
theorem maxRationalPlaceCount_natCard_one (k : Type*) [Field k] [Finite k] :
    maxRationalPlaceCount (Nat.card k) 1 = ellipticMaxRationalPlaceBound (Nat.card k) := by
  have _ : Fintype k := Fintype.ofFinite k
  have hpp : IsPrimePow (Nat.card k) := by
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.isPrimePow_card k
  exact maxRationalPlaceCount_one_eq_ellipticMaxRationalPlaceBound hpp

end GenusOneMaxCount

/-! ### 4. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- $128 = 2^7$ is an exceptional prime power: $a = 7 \ge 3$ is odd and
$2 \mid \lfloor 2\sqrt{128} \rfloor = 22$. -/
theorem isExceptionalPrimePower_128 : IsExceptionalPrimePower 128 := by
  rw [isExceptionalPrimePower_iff]
  refine ⟨2, 7, Nat.prime_two, by norm_num, ⟨3, by norm_num⟩, by decide, ?_⟩
  rw [natSqrt_eq_of_sq_le_lt (r := 22) (by norm_num) (by norm_num)]
  decide

/-- $8 = 2^3$ is not an exceptional prime power: $\lfloor 2\sqrt{8} \rfloor = 5$ is not divisible
by $2$. -/
theorem not_isExceptionalPrimePower_8 : ¬ IsExceptionalPrimePower 8 := by
  intro hex
  obtain ⟨-, -, hp_dvd⟩ := (isExceptionalPrimePower_iff_of_eq_pow Nat.prime_two
    (by decide : 1 ≤ 3) (by norm_num : 8 = 2 ^ 3)).mp hex
  rw [natSqrt_eq_of_sq_le_lt (r := 5) (by norm_num) (by norm_num)] at hp_dvd
  omega

/-- $9 = 3^2$ is not an exceptional prime power: although $3 \mid \lfloor 2\sqrt{9} \rfloor = 6$,
the exponent $a = 2$ is even. -/
theorem not_isExceptionalPrimePower_9 : ¬ IsExceptionalPrimePower 9 := by
  intro hex
  obtain ⟨ha_odd, -⟩ := (isExceptionalPrimePower_iff_of_eq_pow Nat.prime_three
    (by decide : 1 ≤ 2) (by norm_num : 9 = 3 ^ 2)).mp hex
  exact (Nat.not_even_iff_odd.mpr ha_odd) even_two

/-- $N_5(1) = 5 + 1 + \lfloor 2\sqrt{5} \rfloor = 10$. -/
theorem ellipticMaxRationalPlaceBound_five : ellipticMaxRationalPlaceBound 5 = 10 := by
  have hnot : ¬ IsExceptionalPrimePower 5 := by
    intro hex
    obtain ⟨_, ha3, _⟩ := (isExceptionalPrimePower_iff_of_eq_pow Nat.prime_five
      (by decide : 1 ≤ 1) (by norm_num : 5 = 5 ^ 1)).mp hex
    omega
  rw [ellipticMaxRationalPlaceBound_of_not_isExceptionalPrimePower hnot,
    natSqrt_eq_of_sq_le_lt (r := 4) (by norm_num) (by norm_num)]

/-- $N_8(1) = 8 + 1 + \lfloor 2\sqrt{8} \rfloor = 14$. -/
theorem ellipticMaxRationalPlaceBound_eight : ellipticMaxRationalPlaceBound 8 = 14 := by
  rw [ellipticMaxRationalPlaceBound_of_not_isExceptionalPrimePower not_isExceptionalPrimePower_8,
    natSqrt_eq_of_sq_le_lt (r := 5) (by norm_num) (by norm_num)]

/-- $N_9(1) = 9 + 1 + \lfloor 2\sqrt{9} \rfloor = 16$. -/
theorem ellipticMaxRationalPlaceBound_nine : ellipticMaxRationalPlaceBound 9 = 16 := by
  rw [ellipticMaxRationalPlaceBound_of_not_isExceptionalPrimePower not_isExceptionalPrimePower_9,
    natSqrt_eq_of_sq_le_lt (r := 6) (by norm_num) (by norm_num)]

/-- $N_{128}(1) = 128 + \lfloor 2\sqrt{128} \rfloor = 150$. -/
theorem ellipticMaxRationalPlaceBound_128 : ellipticMaxRationalPlaceBound 128 = 150 := by
  rw [ellipticMaxRationalPlaceBound_of_isExceptionalPrimePower isExceptionalPrimePower_128,
    natSqrt_eq_of_sq_le_lt (r := 22) (by norm_num) (by norm_num)]

/-- `sSup` evaluation: $N_5(1) = 10$. -/
theorem maxRationalPlaceCount_five_one : maxRationalPlaceCount 5 1 = 10 := by
  rw [maxRationalPlaceCount_one_eq_ellipticMaxRationalPlaceBound Nat.prime_five.isPrimePow,
    ellipticMaxRationalPlaceBound_five]

/-- `sSup` evaluation: $N_9(1) = 16$. -/
theorem maxRationalPlaceCount_nine_one : maxRationalPlaceCount 9 1 = 16 := by
  have hpp : IsPrimePow 9 := (by norm_num : 9 = 3 ^ 2) ▸ Nat.prime_three.isPrimePow.pow (by decide)
  rw [maxRationalPlaceCount_one_eq_ellipticMaxRationalPlaceBound hpp,
    ellipticMaxRationalPlaceBound_nine]

/-- `sSup` evaluation: $N_{128}(1) = 150$. -/
theorem maxRationalPlaceCount_128_one : maxRationalPlaceCount 128 1 = 150 := by
  have hpp : IsPrimePow 128 :=
    (by norm_num : 128 = 2 ^ 7) ▸ Nat.prime_two.isPrimePow.pow (by decide)
  rw [maxRationalPlaceCount_one_eq_ellipticMaxRationalPlaceBound hpp,
    ellipticMaxRationalPlaceBound_128]

end Witnesses

end FunctionField

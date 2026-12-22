module

public import PaperLib.NumberTheory.MultipleZeta.QHarmonicSum

import PaperLib.NumberTheory.MultipleZeta.HomogeneousQHarmonic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Homogeneous All-Threes Cyclotomic Multiple $q$-Harmonic Sums

This module establishes the exact closed binomial formula for the homogeneous all-threes
cyclotomic multiple $q$-harmonic sum $z_n(\{3\}^r; \zeta)$ over any characteristic-zero
field $K$ via rational-function factorizations over `RatFunc K` and formal power series
expansions over `PowerSeries K`:
* the generating-polynomial coefficient identity
  $n^3 z_n(\{3\}^r; \zeta) = ([X^r] P_3)(1 - \zeta)^{3r}$ specialized at a cubic rational
  function $Y = -(3 + Z^2)^3 / (4(1 - Z^2)^2) \in K(Z)$ factoring $(1 - w)^3 + w^2 Y$
  into three linear terms $(1 - aw)(1 - bw)(1 - cw)$;
* recursive polynomial sequences $p_n, q_n \in K[W]$ evaluating to power sums
  $a^n + b^n + c^n$ and $a^{-n} + b^{-n} + c^{-n}$, whose $W$-coefficient formal power series
  $P^{(r)}, Q^{(r)} \in K[[X]]$ yield $[W^{r+1}](q_n - p_n) =
    \frac{n}{r+1}\bigl(\binom{n+2r+1}{3r+2} + (-1)^r\binom{n+r}{3r+2}\bigr)$;
* injectivity of $W \mapsto Y$ from $K[W]$ to `RatFunc K`, yielding the closed form for
  $z_n(\{3\}^r; \zeta)$.

## Main declarations

- `MultipleZeta.cyclotomicQHarmonic_replicate_three`: exact closed form for
  $z_n(\{3\}^r; \zeta)$

## References

* Khodabakhsh Hessami Pilehrood, Tatiana Hessami Pilehrood, Roberto Tauraso, *On $3-2-1$ values
  of finite multiple harmonic $q$-series at roots of unity*, arXiv:2101.03576 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace MultipleZeta

open Finset
open scoped Polynomial

section HomogeneousAllThrees

private lemma coeff_sum_C_mul_X_pow {K : Type*} [CommRing K] (n r : ℕ) (f : ℕ → K) :
    (∑ j ∈ Finset.range n, Polynomial.C (f j) * Polynomial.X ^ j).coeff r =
      if r < n then f r else 0 := by
  rw [← Polynomial.lcoeff_apply, map_sum]; simp only [Polynomial.lcoeff_apply]
  split_ifs with hr
  · rw [Finset.sum_eq_single r (fun j _ hjn ↦ by simp [Ne.symm hjn])
      (fun hrm ↦ absurd (Finset.mem_range.mpr hr) hrm)]; simp
  · exact Finset.sum_eq_zero fun j hj ↦ by
      simp [show r ≠ j by rw [Finset.mem_range] at hj; omega]

private noncomputable def pPoly (K : Type*) [Field K] : ℕ → K[X]
  | 0 => 3
  | 1 => 3
  | 2 => 3 - 2 * Polynomial.X
  | n + 3 => 3 * pPoly K (n + 2) - (3 + Polynomial.X) * pPoly K (n + 1) + pPoly K n

private noncomputable def qPoly (K : Type*) [Field K] : ℕ → K[X]
  | 0 => 3
  | 1 => 3 + Polynomial.X
  | 2 => Polynomial.X ^ 2 + 6 * Polynomial.X + 3
  | n + 3 => (3 + Polynomial.X) * qPoly K (n + 2) - 3 * qPoly K (n + 1) + qPoly K n

private noncomputable def pSeries (K : Type*) [Field K] (r : ℕ) : PowerSeries K :=
  PowerSeries.mk fun n ↦ (pPoly K n).coeff r

private noncomputable def qSeries (K : Type*) [Field K] (r : ℕ) : PowerSeries K :=
  PowerSeries.mk fun n ↦ (qPoly K n).coeff r

private lemma coeff_one_sub_cube_mul {K : Type*} [Field K] (f : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.X) ^ 3 * f) =
      PowerSeries.coeff n f - (if 1 ≤ n then 3 * PowerSeries.coeff (n - 1) f else 0) +
        (if 2 ≤ n then 3 * PowerSeries.coeff (n - 2) f else 0) -
        (if 3 ≤ n then PowerSeries.coeff (n - 3) f else 0) := by
  have h : (1 - PowerSeries.X : PowerSeries K) ^ 3 * f =
      f - PowerSeries.C 3 * (PowerSeries.X ^ 1 * f) +
        PowerSeries.C 3 * (PowerSeries.X ^ 2 * f) - PowerSeries.X ^ 3 * f := by
    simp only [map_ofNat]; ring
  rw [h]; simp only [map_sub, map_add, PowerSeries.coeff_C_mul]
  rw [PowerSeries.coeff_X_pow_mul' f 1 n, PowerSeries.coeff_X_pow_mul' f 2 n,
    PowerSeries.coeff_X_pow_mul' f 3 n]
  split_ifs <;> simp

private lemma invOneSubPow_one_mul_one_sub (K : Type*) [Field K] :
    (PowerSeries.invOneSubPow K 1).val * (1 - PowerSeries.X) = 1 := by
  have h := (PowerSeries.invOneSubPow K 1).val_inv
  rwa [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one] at h

private lemma derivative_invOneSubPow_one {K : Type*} [Field K] :
    PowerSeries.derivative (PowerSeries.invOneSubPow K 1).val =
      (PowerSeries.invOneSubPow K 1).val ^ 2 := by
  let u₁ : PowerSeries K := (PowerSeries.invOneSubPow K 1).val
  have hu₁ := invOneSubPow_one_mul_one_sub K
  have hd := congrArg PowerSeries.derivative hu₁
  rw [Derivation.leibniz, PowerSeries.derivative_one, map_sub, PowerSeries.derivative_one,
    PowerSeries.derivative_X, zero_sub, smul_eq_mul, smul_eq_mul, mul_neg, mul_one] at hd
  have hmul : PowerSeries.derivative u₁ * (1 - PowerSeries.X) = u₁ := by
    have hd' : u₁ * (-1 : PowerSeries K) +
        (1 - PowerSeries.X) * PowerSeries.derivative u₁ = 0 := by
      simpa [u₁] using hd
    linear_combination hd'
  calc PowerSeries.derivative u₁
    _ = (PowerSeries.derivative u₁ * (1 - PowerSeries.X)) * u₁ := by
          change _ = (_ * (1 - PowerSeries.X)) * (PowerSeries.invOneSubPow K 1).val
          rw [mul_assoc, mul_comm (1 - PowerSeries.X), hu₁, mul_one]
    _ = u₁ ^ 2 := by rw [hmul, sq]

private lemma series_zero_common {K : Type*} [Field K] (S : PowerSeries K)
    (h1 : (1 - PowerSeries.X : PowerSeries K) ^ 3 * S =
      PowerSeries.C 3 * (1 - PowerSeries.X) ^ 2) :
    S = 3 * (PowerSeries.invOneSubPow K 1).val := by
  have hinv3 : (PowerSeries.invOneSubPow K 3).val * (1 - PowerSeries.X) ^ 3 = 1 := by
    have h := (PowerSeries.invOneSubPow K 3).val_inv
    rwa [PowerSeries.invOneSubPow_inv_eq_one_sub_pow] at h
  calc S = (PowerSeries.invOneSubPow K 3).val * ((1 - PowerSeries.X) ^ 3 * S) := by
        rw [← mul_assoc, hinv3, one_mul]
    _ = 3 * ((1 - PowerSeries.X) ^ 2 * (PowerSeries.invOneSubPow K 3).val) := by
        rw [h1, show (PowerSeries.C (3 : K) : PowerSeries K) = 3 by simp only [map_ofNat]]; ring
    _ = 3 * (PowerSeries.invOneSubPow K 1).val := by
        rw [PowerSeries.one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val]

private lemma coeff_three_add_X_mul_zero {K : Type*} [Field K] (P : K[X]) :
    ((3 + Polynomial.X) * P).coeff 0 = 3 * P.coeff 0 := by
  rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_mul_zero,
    add_zero]

private lemma coeff_three_add_X_mul_succ {K : Type*} [Field K] (P : K[X]) (k : ℕ) :
    ((3 + Polynomial.X) * P).coeff (k + 1) = 3 * P.coeff (k + 1) + P.coeff k := by
  rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_mul]

private lemma pSeries_zero {K : Type*} [Field K] :
    pSeries K 0 = 3 * (PowerSeries.invOneSubPow K 1).val := by
  refine series_zero_common _ (PowerSeries.ext fun n ↦ ?_)
  rw [coeff_one_sub_cube_mul, show PowerSeries.C (3 : K) * (1 - PowerSeries.X) ^ 2 =
    PowerSeries.C 3 - PowerSeries.C 6 * PowerSeries.X ^ 1 + PowerSeries.C 3 * PowerSeries.X ^ 2 by
      simp only [map_ofNat]; ring]
  rcases n with _ | _ | _ | m
  · simp [pSeries, pPoly]
  · simp [pSeries, pPoly, PowerSeries.coeff_X_pow]; norm_num
  · simp [pSeries, pPoly, PowerSeries.coeff_X_pow]
  · simp only [pSeries, PowerSeries.coeff_mk, show 1 ≤ m + 3 by omega,
      show 2 ≤ m + 3 by omega, show 3 ≤ m + 3 by omega, ↓reduceIte,
      show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
      show m + 3 - 3 = m by omega, map_sub, map_add, PowerSeries.coeff_C_mul_X_pow,
      show m + 3 ≠ 0 by omega, show m + 3 ≠ 1 by omega, show m + 3 ≠ 2 by omega,
      PowerSeries.coeff_C]
    dsimp only [pPoly]; simp only [Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_ofNat_mul, coeff_three_add_X_mul_zero]; ring

private lemma qSeries_zero {K : Type*} [Field K] :
    qSeries K 0 = 3 * (PowerSeries.invOneSubPow K 1).val := by
  refine series_zero_common _ (PowerSeries.ext fun n ↦ ?_)
  rw [coeff_one_sub_cube_mul, show PowerSeries.C (3 : K) * (1 - PowerSeries.X) ^ 2 =
    PowerSeries.C 3 - PowerSeries.C 6 * PowerSeries.X ^ 1 + PowerSeries.C 3 * PowerSeries.X ^ 2 by
      simp only [map_ofNat]; ring]
  rcases n with _ | _ | _ | m
  · simp [qSeries, qPoly]
  · simp [qSeries, qPoly, PowerSeries.coeff_X_pow]; norm_num
  · simp [qSeries, qPoly, PowerSeries.coeff_X_pow]
  · simp only [qSeries, PowerSeries.coeff_mk, show 1 ≤ m + 3 by omega,
      show 2 ≤ m + 3 by omega, show 3 ≤ m + 3 by omega, ↓reduceIte,
      show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
      show m + 3 - 3 = m by omega, map_sub, map_add, PowerSeries.coeff_C_mul_X_pow,
      show m + 3 ≠ 0 by omega, show m + 3 ≠ 1 by omega, show m + 3 ≠ 2 by omega,
      PowerSeries.coeff_C]
    dsimp only [qPoly]; simp only [Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_ofNat_mul, coeff_three_add_X_mul_zero]; ring

private lemma invOneSubPow_three_eq_cube (K : Type*) [Field K] :
    (PowerSeries.invOneSubPow K 3).val = (PowerSeries.invOneSubPow K 1).val ^ 3 := by
  simp only [PowerSeries.invOneSubPow_eq_inv_one_sub_pow, pow_one, Units.val_pow_eq_pow_val]

private lemma invOneSubPow_three_mul_one_sub_cube (K : Type*) [Field K] :
    (PowerSeries.invOneSubPow K 1).val ^ 3 * (1 - PowerSeries.X) ^ 3 = 1 := by
  have h := (PowerSeries.invOneSubPow K 3).val_inv
  rwa [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, invOneSubPow_three_eq_cube] at h

private lemma pSeries_one {K : Type*} [Field K] :
    pSeries K 1 = -(PowerSeries.X * PowerSeries.derivative
      (PowerSeries.X ^ 2 * (PowerSeries.invOneSubPow K 3).val)) := by
  let u₁ : PowerSeries K := (PowerSeries.invOneSubPow K 1).val
  have hu₁ : u₁ * (1 - PowerSeries.X) = 1 := invOneSubPow_one_mul_one_sub K
  have hdu3 : PowerSeries.derivative (PowerSeries.X ^ 2 * u₁ ^ 3) =
      2 * PowerSeries.X * u₁ ^ 3 + 3 * PowerSeries.X ^ 2 * u₁ ^ 4 := by
    rw [Derivation.leibniz, PowerSeries.derivative_pow, PowerSeries.derivative_pow,
      PowerSeries.derivative_X, derivative_invOneSubPow_one]; simp only [smul_eq_mul]; ring
  have hP1_cube : (1 - PowerSeries.X : PowerSeries K) ^ 3 * pSeries K 1 =
      -(2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3) * u₁ := by
    have h_eq : (1 - PowerSeries.X : PowerSeries K) ^ 3 * pSeries K 1 =
        PowerSeries.X ^ 2 - PowerSeries.X ^ 2 * pSeries K 0 := by
      ext n; rw [coeff_one_sub_cube_mul, map_sub, PowerSeries.coeff_X_pow,
        PowerSeries.coeff_X_pow_mul' (pSeries K 0) 2 n]
      rcases n with _ | _ | _ | m
      · simp [pSeries, pPoly]
      · simp [pSeries, pPoly]
      · simp [pSeries, pPoly, Polynomial.coeff_X]; norm_num
      · simp only [pSeries, PowerSeries.coeff_mk, show 1 ≤ m + 3 by omega,
          show 2 ≤ m + 3 by omega, show 3 ≤ m + 3 by omega, ↓reduceIte,
          show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
          show m + 3 - 3 = m by omega, ite_eq_right (show m + 3 ≠ 2 by omega), zero_sub,
          pPoly, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul,
          coeff_three_add_X_mul_succ]
        ring
    rw [h_eq, pSeries_zero]; linear_combination -PowerSeries.X ^ 2 * hu₁
  calc pSeries K 1 = u₁ ^ 3 * ((1 - PowerSeries.X) ^ 3 * pSeries K 1) := by
        rw [← mul_assoc, invOneSubPow_three_mul_one_sub_cube K, one_mul]
    _ = -(PowerSeries.X * (2 * PowerSeries.X * u₁ ^ 3 + 3 * PowerSeries.X ^ 2 * u₁ ^ 4)) := by
        rw [hP1_cube]; linear_combination -2 * PowerSeries.X ^ 2 * u₁ ^ 3 * hu₁
    _ = -(PowerSeries.X * PowerSeries.derivative (PowerSeries.X ^ 2 * u₁ ^ 3)) := by rw [hdu3]
    _ = -(PowerSeries.X * PowerSeries.derivative
          (PowerSeries.X ^ 2 * (PowerSeries.invOneSubPow K 3).val)) := by
        rw [invOneSubPow_three_eq_cube]

private lemma qSeries_one {K : Type*} [Field K] :
    qSeries K 1 = PowerSeries.X * PowerSeries.derivative
      (PowerSeries.X * (PowerSeries.invOneSubPow K 3).val) := by
  let u₁ : PowerSeries K := (PowerSeries.invOneSubPow K 1).val
  have hu₁ : u₁ * (1 - PowerSeries.X) = 1 := invOneSubPow_one_mul_one_sub K
  have hdu3 : PowerSeries.derivative (PowerSeries.X * u₁ ^ 3) =
      u₁ ^ 3 + 3 * PowerSeries.X * u₁ ^ 4 := by
    rw [Derivation.leibniz, PowerSeries.derivative_X, PowerSeries.derivative_pow,
      derivative_invOneSubPow_one]; simp only [smul_eq_mul]; ring
  have hQ1_cube : (1 - PowerSeries.X : PowerSeries K) ^ 3 * qSeries K 1 =
      (PowerSeries.X + 2 * PowerSeries.X ^ 2) * u₁ := by
    have h_eq : (1 - PowerSeries.X : PowerSeries K) ^ 3 * qSeries K 1 =
        PowerSeries.X ^ 1 * qSeries K 0 - PowerSeries.C 2 * PowerSeries.X := by
      ext n; rw [coeff_one_sub_cube_mul, map_sub, PowerSeries.coeff_X_pow_mul' (qSeries K 0) 1 n,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
      rcases n with _ | _ | _ | m
      · simp [qSeries, qPoly]
      · simp [qSeries, qPoly, Polynomial.coeff_X]; norm_num
      · simp [qSeries, qPoly, Polynomial.coeff_X]; norm_num
      · simp only [qSeries, PowerSeries.coeff_mk, show 1 ≤ m + 3 by omega,
          show 2 ≤ m + 3 by omega, show 3 ≤ m + 3 by omega, ↓reduceIte,
          show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
          show m + 3 - 3 = m by omega, ite_eq_right (show m + 3 ≠ 1 by omega),
          mul_zero, sub_zero, qPoly, Polynomial.coeff_add, Polynomial.coeff_sub,
          Polynomial.coeff_ofNat_mul, coeff_three_add_X_mul_succ]
        ring
    rw [h_eq, qSeries_zero]
    rw [show (PowerSeries.C (2 : K) : PowerSeries K) = 2 by simp only [map_ofNat]]
    linear_combination 2 * PowerSeries.X * hu₁
  calc qSeries K 1 = u₁ ^ 3 * ((1 - PowerSeries.X) ^ 3 * qSeries K 1) := by
        rw [← mul_assoc, invOneSubPow_three_mul_one_sub_cube K, one_mul]
    _ = PowerSeries.X * (u₁ ^ 3 + 3 * PowerSeries.X * u₁ ^ 4) := by
        rw [hQ1_cube]; linear_combination PowerSeries.X * u₁ ^ 3 * hu₁
    _ = PowerSeries.X * PowerSeries.derivative (PowerSeries.X * u₁ ^ 3) := by rw [hdu3]
    _ = PowerSeries.X * PowerSeries.derivative
          (PowerSeries.X * (PowerSeries.invOneSubPow K 3).val) := by
        rw [invOneSubPow_three_eq_cube]

private lemma pSeries_succ_cube {K : Type*} [Field K] (r : ℕ) :
    (1 - PowerSeries.X : PowerSeries K) ^ 3 * pSeries K (r + 2) =
      -(PowerSeries.X ^ 2 * pSeries K (r + 1)) := by
  have hX : (Polynomial.X : K[X]).coeff (r + 2) = 0 := by
    rw [Polynomial.coeff_X, ite_eq_right (by omega : r + 2 ≠ 1)]
  ext n
  rw [coeff_one_sub_cube_mul, map_neg, PowerSeries.coeff_X_pow_mul' (pSeries K (r + 1)) 2 n]
  rcases n with _ | _ | _ | m
  · simp [pSeries, pPoly]
  · simp [pSeries, pPoly]
  · simp [pSeries, pPoly, hX]
  · simp only [pSeries, PowerSeries.coeff_mk, show 1 ≤ m + 3 by omega,
      show 2 ≤ m + 3 by omega, show 3 ≤ m + 3 by omega, ↓reduceIte,
      show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
      show m + 3 - 3 = m by omega, pPoly, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_ofNat_mul, coeff_three_add_X_mul_succ]
    ring

private lemma qSeries_succ_cube {K : Type*} [Field K] (r : ℕ) :
    (1 - PowerSeries.X : PowerSeries K) ^ 3 * qSeries K (r + 2) =
      PowerSeries.X * qSeries K (r + 1) := by
  have hX : (Polynomial.X : K[X]).coeff (r + 2) = 0 := by
    rw [Polynomial.coeff_X, ite_eq_right (by omega : r + 2 ≠ 1)]
  ext n; rw [coeff_one_sub_cube_mul, ← pow_one (PowerSeries.X : PowerSeries K),
    PowerSeries.coeff_X_pow_mul' (qSeries K (r + 1)) 1 n]
  rcases n with _ | _ | _ | m
  · simp [qSeries, qPoly]
  · simp [qSeries, qPoly, hX]
  · simp only [qSeries, PowerSeries.coeff_mk, show 1 ≤ 2 by omega, show 2 ≤ 2 by omega,
      show ¬ (3 ≤ 2) by omega, ↓reduceIte, sub_zero, show 2 - 1 = 1 by rfl,
      show 2 - 2 = 0 by rfl, qPoly, Polynomial.coeff_add, Polynomial.coeff_ofNat_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X,
      show (3 : K[X]) = Polynomial.C 3 by simp only [map_ofNat], Polynomial.coeff_C]
    rcases eq_or_ne r 0 with rfl | hr0
    · norm_num
    · rw [ite_eq_right (by omega : r + 2 ≠ 2), ite_eq_right (by omega : r + 2 ≠ 1),
        ite_eq_right (by omega : r + 2 ≠ 0), ite_eq_right (by omega : r + 1 ≠ 1),
        ite_eq_right (by omega : r + 1 ≠ 0)]; simp
  · simp only [qSeries, PowerSeries.coeff_mk, show 1 ≤ m + 3 by omega,
      show 2 ≤ m + 3 by omega, show 3 ≤ m + 3 by omega, ↓reduceIte,
      show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
      show m + 3 - 3 = m by omega, qPoly, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_ofNat_mul, coeff_three_add_X_mul_succ]
    ring

private lemma invOneSubPow_three_pow {K : Type*} [Field K] (k : ℕ) :
    (PowerSeries.invOneSubPow K 3) ^ k = PowerSeries.invOneSubPow K (3 * k) := by
  induction k with
  | zero => simp [PowerSeries.invOneSubPow_zero]
  | succ k ih => rw [pow_succ, ih, ← PowerSeries.invOneSubPow_add, mul_add, mul_one]

private lemma qPoly_sub_pPoly_coeff_succ {K : Type*} [Field K] [CharZero K] (n r : ℕ) :
    (qPoly K n - pPoly K n).coeff (r + 1) = ((n : K) / ((r + 1 : ℕ) : K)) *
      ((((n + 2 * r + 1).choose (3 * r + 2) : ℕ) : K) +
        (-1 : K) ^ r * (((n + r).choose (3 * r + 2) : ℕ) : K)) := by
  let u₃ : PowerSeries K := (PowerSeries.invOneSubPow K 3).val
  let U : PowerSeries K := PowerSeries.X ^ 2 * u₃
  let V : PowerSeries K := PowerSeries.X * u₃
  have hinv3 : u₃ * (1 - PowerSeries.X) ^ 3 = 1 := by
    have h := (PowerSeries.invOneSubPow K 3).val_inv
    rwa [PowerSeries.invOneSubPow_inv_eq_one_sub_pow] at h
  have hP_step : ∀ k : ℕ, pSeries K (k + 2) = -U * pSeries K (k + 1) := fun k ↦ by
    calc pSeries K (k + 2) = u₃ * ((1 - PowerSeries.X) ^ 3 * pSeries K (k + 2)) := by
          rw [← mul_assoc, hinv3, one_mul]
      _ = -U * pSeries K (k + 1) := by rw [pSeries_succ_cube]; dsimp [U]; ring
  have hQ_step : ∀ k : ℕ, qSeries K (k + 2) = V * qSeries K (k + 1) := fun k ↦ by
    calc qSeries K (k + 2) = u₃ * ((1 - PowerSeries.X) ^ 3 * qSeries K (k + 2)) := by
          rw [← mul_assoc, hinv3, one_mul]
      _ = V * qSeries K (k + 1) := by rw [qSeries_succ_cube]; dsimp [V]; ring
  have hP_ind : ∀ k : ℕ, pSeries K (k + 1) =
      (-1 : PowerSeries K) ^ (k + 1) * PowerSeries.X * U ^ k * PowerSeries.derivative U := by
    intro k; induction k with
    | zero => rw [pow_zero, pow_one, mul_one]; dsimp [U, u₃]; rw [pSeries_one]; ring
    | succ k ih => rw [hP_step k, ih, pow_succ, pow_succ]; ring
  have hQ_ind : ∀ k : ℕ, qSeries K (k + 1) =
      PowerSeries.X * V ^ k * PowerSeries.derivative V := by
    intro k; induction k with
    | zero => rw [pow_zero, mul_one]; dsimp [V, u₃]; rw [qSeries_one]
    | succ k ih => rw [hQ_step k, ih, pow_succ]; ring
  have hP_deriv : ((r + 1 : ℕ) : PowerSeries K) * pSeries K (r + 1) =
      (-1 : PowerSeries K) ^ (r + 1) *
        (PowerSeries.X * PowerSeries.derivative (U ^ (r + 1))) := by
    rw [hP_ind r, PowerSeries.derivative_pow, Nat.add_sub_cancel]; ring
  have hQ_deriv : ((r + 1 : ℕ) : PowerSeries K) * qSeries K (r + 1) =
      PowerSeries.X * PowerSeries.derivative (V ^ (r + 1)) := by
    rw [hQ_ind r, PowerSeries.derivative_pow, Nat.add_sub_cancel]; ring
  have hu3_pow : u₃ ^ (r + 1) = (PowerSeries.invOneSubPow K (3 * r + 3)).val := by
    dsimp [u₃]; rw [← Units.val_pow_eq_pow_val, invOneSubPow_three_pow,
      show 3 * (r + 1) = 3 * r + 3 by omega]
  have hU_pow : U ^ (r + 1) = PowerSeries.X ^ (2 * r + 2) *
      (PowerSeries.invOneSubPow K (3 * r + 3)).val := by
    dsimp [U]; rw [mul_pow, ← pow_mul, hu3_pow, show 2 * (r + 1) = 2 * r + 2 by omega]
  have hV_pow : V ^ (r + 1) = PowerSeries.X ^ (r + 1) *
      (PowerSeries.invOneSubPow K (3 * r + 3)).val := by dsimp [V]; rw [mul_pow, hu3_pow]
  have hcoeff_X_deriv (f : PowerSeries K) : PowerSeries.coeff n
      (PowerSeries.X * PowerSeries.derivative f) = (n : K) * PowerSeries.coeff n f := by
    cases n with | zero => simp | succ m =>
      rw [← pow_one (PowerSeries.X : PowerSeries K), PowerSeries.coeff_X_pow_mul' _ 1 (m + 1)]
      simp [PowerSeries.coeff_derivative]; ring
  have hcoeff_inv (a : ℕ) (ha : a ≤ 3 * r + 2) : PowerSeries.coeff n
      (PowerSeries.X ^ a * (PowerSeries.invOneSubPow K (3 * r + 3)).val) =
        (((n + (3 * r + 2 - a)).choose (3 * r + 2) : ℕ) : K) := by
    rw [PowerSeries.coeff_X_pow_mul' _ a n]
    by_cases hna : a ≤ n
    · rw [ite_eq_left hna, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
        PowerSeries.coeff_mk]
      exact congrArg (fun x : ℕ ↦ ((x.choose (3 * r + 2) : ℕ) : K)) (by omega)
    · rw [ite_eq_right hna,
        Nat.choose_eq_zero_of_lt (by omega : n + (3 * r + 2 - a) < 3 * r + 2), Nat.cast_zero]
  have hcoeff_Q := congrArg (PowerSeries.coeff n) hQ_deriv
  have hcoeff_P := congrArg (PowerSeries.coeff n) hP_deriv
  rw [PowerSeries.coeff_natCast_mul, hcoeff_X_deriv, hV_pow, hcoeff_inv (r + 1) (by omega)]
    at hcoeff_Q
  rw [PowerSeries.coeff_natCast_mul,
    show (-1 : PowerSeries K) ^ (r + 1) = PowerSeries.C ((-1 : K) ^ (r + 1)) by simp,
    PowerSeries.coeff_C_mul, hcoeff_X_deriv, hU_pow, hcoeff_inv (2 * r + 2) (by omega)]
    at hcoeff_P
  simp only [qSeries, pSeries, PowerSeries.coeff_mk] at hcoeff_Q hcoeff_P
  have hr_ne : ((r + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
  have hsub : ((r + 1 : ℕ) : K) * (qPoly K n - pPoly K n).coeff (r + 1) =
      (n : K) * ((((n + 2 * r + 1).choose (3 * r + 2) : ℕ) : K) +
        (-1 : K) ^ r * (((n + r).choose (3 * r + 2) : ℕ) : K)) := by
    rw [Polynomial.coeff_sub, mul_sub, hcoeff_Q, hcoeff_P,
      show n + (3 * r + 2 - (r + 1)) = n + 2 * r + 1 by omega,
      show n + (3 * r + 2 - (2 * r + 2)) = n + r by omega, pow_succ]; ring
  apply mul_left_cancel₀ hr_ne; rw [hsub]; field_simp [hr_ne]

private lemma pPoly_aeval_ratFunc {K : Type*} [Field K] (a b c Y : RatFunc K)
    (habc_sum : a + b + c = 3) (habc_pair : a * b + b * c + c * a = 3 + Y)
    (habc_prod : a * b * c = 1) (m : ℕ) :
    Polynomial.aeval Y (pPoly K m) = a ^ m + b ^ m + c ^ m := by
  have hcubic : ∀ x : RatFunc K, (x - a) * (x - b) * (x - c) = 0 →
      x ^ 3 = 3 * x ^ 2 - (3 + Y) * x + 1 := fun x hx ↦ by
    have hexp : (x - a) * (x - b) * (x - c) =
        x ^ 3 - (a + b + c) * x ^ 2 + (a * b + b * c + c * a) * x - a * b * c := by ring
    rw [habc_sum, habc_pair, habc_prod] at hexp; linear_combination hx - hexp
  have ha3 := hcubic a (by simp); have hb3 := hcubic b (by simp); have hc3 := hcubic c (by simp)
  induction m using Nat.strong_induction_on with
  | ind m ih => match m with
    | 0 => simp [pPoly, map_ofNat]; norm_num
    | 1 => simp [pPoly, map_ofNat, habc_sum]
    | 2 =>
      simp only [pPoly, map_sub, map_mul, map_ofNat, Polynomial.aeval_X]
      have h : (a + b + c) ^ 2 - 2 * (a * b + b * c + c * a - 3) - 6 = a ^ 2 + b ^ 2 + c ^ 2 := by
        ring
      rw [habc_sum, habc_pair] at h; linear_combination h
    | k + 3 =>
      simp only [pPoly, map_add, map_sub, map_mul, map_ofNat, Polynomial.aeval_X]
      rw [ih (k + 2) (by omega), ih (k + 1) (by omega), ih k (by omega)]
      have hstep (x : RatFunc K) (hx3 : x ^ 3 = 3 * x ^ 2 - (3 + Y) * x + 1) :
          x ^ (k + 3) = 3 * x ^ (k + 2) - (3 + Y) * x ^ (k + 1) + x ^ k := by
        calc x ^ (k + 3) = x ^ k * x ^ 3 := by rw [pow_add]
          _ = 3 * x ^ (k + 2) - (3 + Y) * x ^ (k + 1) + x ^ k := by
                rw [hx3, pow_add, pow_add]; ring
      rw [hstep a ha3, hstep b hb3, hstep c hc3]; ring

private lemma qPoly_aeval_ratFunc {K : Type*} [Field K] (a b c Y : RatFunc K)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (habc_sum : a + b + c = 3)
    (habc_pair : a * b + b * c + c * a = 3 + Y) (habc_prod : a * b * c = 1) (m : ℕ) :
    Polynomial.aeval Y (qPoly K m) = (a⁻¹) ^ m + (b⁻¹) ^ m + (c⁻¹) ^ m := by
  have hcubic : ∀ x : RatFunc K, x ≠ 0 → (x - a) * (x - b) * (x - c) = 0 →
      (x⁻¹) ^ 3 = (3 + Y) * (x⁻¹) ^ 2 - 3 * x⁻¹ + 1 := fun x hx0 hx ↦ by
    have hexp : (x - a) * (x - b) * (x - c) =
        x ^ 3 - (a + b + c) * x ^ 2 + (a * b + b * c + c * a) * x - a * b * c := by ring
    rw [habc_sum, habc_pair, habc_prod] at hexp; field_simp [hx0]
    linear_combination -hx + hexp
  have ha3 := hcubic a ha0 (by simp); have hb3 := hcubic b hb0 (by simp)
  have hc3 := hcubic c hc0 (by simp)
  have hinv_sum : a⁻¹ + b⁻¹ + c⁻¹ = 3 + Y := by
    rw [show a⁻¹ + b⁻¹ + c⁻¹ = (a * b + b * c + c * a) / (a * b * c) by
      field_simp [ha0, hb0, hc0]; ring, habc_pair, habc_prod, div_one]
  have hinv_pair : a⁻¹ * b⁻¹ + b⁻¹ * c⁻¹ + c⁻¹ * a⁻¹ = 3 := by
    rw [show a⁻¹ * b⁻¹ + b⁻¹ * c⁻¹ + c⁻¹ * a⁻¹ = (a + b + c) / (a * b * c) by
      field_simp [ha0, hb0, hc0]; ring, habc_sum, habc_prod, div_one]
  induction m using Nat.strong_induction_on with
  | ind m ih => match m with
    | 0 => simp [qPoly, map_ofNat]; norm_num
    | 1 => simp [qPoly, map_ofNat, hinv_sum]
    | 2 =>
      simp only [qPoly, map_add, map_pow, map_mul, map_ofNat, Polynomial.aeval_X]
      have h : (a⁻¹ + b⁻¹ + c⁻¹) ^ 2 - 2 * (a⁻¹ * b⁻¹ + b⁻¹ * c⁻¹ + c⁻¹ * a⁻¹) =
          (a⁻¹) ^ 2 + (b⁻¹) ^ 2 + (c⁻¹) ^ 2 := by ring
      rw [hinv_sum, hinv_pair] at h; linear_combination h
    | k + 3 =>
      simp only [qPoly, map_add, map_sub, map_mul, map_ofNat, Polynomial.aeval_X]
      rw [ih (k + 2) (by omega), ih (k + 1) (by omega), ih k (by omega)]
      have hstep (x : RatFunc K) (hx3 : (x⁻¹) ^ 3 = (3 + Y) * (x⁻¹) ^ 2 - 3 * x⁻¹ + 1) :
          (x⁻¹) ^ (k + 3) = (3 + Y) * (x⁻¹) ^ (k + 2) - 3 * (x⁻¹) ^ (k + 1) + (x⁻¹) ^ k := by
        calc (x⁻¹) ^ (k + 3) = (x⁻¹) ^ k * (x⁻¹) ^ 3 := by rw [pow_add]
          _ = (3 + Y) * (x⁻¹) ^ (k + 2) - 3 * (x⁻¹) ^ (k + 1) + (x⁻¹) ^ k := by
                rw [hx3, pow_add, pow_add]; ring
      rw [hstep a ha3, hstep b hb3, hstep c hc3]; ring

private lemma cubicRatFunc_props {K : Type*} [Field K] [CharZero K] :
    let Z : RatFunc K := RatFunc.X; let N₃ : K[X] := -(3 + Polynomial.X ^ 2) ^ 3
    let D₃ : K[X] := 4 * (1 - Polynomial.X ^ 2) ^ 2
    let Y : RatFunc K := algebraMap K[X] (RatFunc K) N₃ / algebraMap K[X] (RatFunc K) D₃
    let a : RatFunc K := 4 / (1 - Z ^ 2); let b : RatFunc K := -(1 - Z) ^ 2 / (2 * (1 + Z))
    let c : RatFunc K := -(1 + Z) ^ 2 / (2 * (1 - Z))
    (a + b + c = 3) ∧ (a * b * c = 1) ∧ (a * b + b * c + c * a = 3 + Y) ∧
      ((1 - a) * (1 - b) * (1 - c) = Y) ∧ (D₃ ≠ 0) ∧ (D₃.natDegree < N₃.natDegree) ∧
      (Y ≠ 0) ∧ (a ≠ 1) ∧ (b ≠ 1) ∧ (c ≠ 1) ∧ (a ≠ 0) ∧ (b ≠ 0) ∧ (c ≠ 0) := by
  intro Z N₃ D₃ Y a b c
  have hZ1 : 1 - Z ≠ 0 := fun h0 ↦ by
    have h2 : (Polynomial.X : K[X]) = 1 := RatFunc.algebraMap_injective K
      (by simpa [Z, RatFunc.algebraMap_X] using (sub_eq_zero.mp h0).symm)
    simpa using congrArg Polynomial.natDegree h2
  have hZp1 : 1 + Z ≠ 0 := fun h0 ↦ by
    have h2 : (Polynomial.X : K[X]) = -1 := RatFunc.algebraMap_injective K
      (by simpa [Z, RatFunc.algebraMap_X] using eq_neg_of_add_eq_zero_right h0)
    simpa using congrArg Polynomial.natDegree h2
  have hZsq : 1 - Z ^ 2 ≠ 0 := by
    rw [show (1 - Z ^ 2 : RatFunc K) = (1 - Z) * (1 + Z) by ring]; exact mul_ne_zero hZ1 hZp1
  have h2_ne : (2 : RatFunc K) ≠ 0 := by norm_num
  have h4_ne : (4 : RatFunc K) ≠ 0 := by norm_num
  have hY_eq : Y = -(3 + Z ^ 2) ^ 3 / (4 * (1 - Z ^ 2) ^ 2) := by
    simp only [Y, N₃, D₃, map_neg, map_pow, map_add, map_sub, map_one, map_mul, map_ofNat,
      RatFunc.algebraMap_X, Z]
  have habc_sum : a + b + c = 3 := by
    dsimp [a, b, c]; field_simp [hZ1, hZp1, hZsq, h2_ne]; ring
  have habc_prod : a * b * c = 1 := by
    dsimp [a, b, c]; field_simp [hZ1, hZp1, hZsq, h2_ne]; ring
  have habc_pair : a * b + b * c + c * a = 3 + Y := by
    dsimp [a, b, c]; rw [hY_eq]; field_simp [hZ1, hZp1, hZsq, h2_ne, h4_ne]; ring
  have h1abc : (1 - a) * (1 - b) * (1 - c) = Y := by
    calc (1 - a) * (1 - b) * (1 - c)
      _ = 1 - (a + b + c) + (a * b + b * c + c * a) - a * b * c := by ring
      _ = Y := by rw [habc_sum, habc_pair, habc_prod]; ring
  have hD3_ne : D₃ ≠ 0 := mul_ne_zero (by norm_num : (4 : K[X]) ≠ 0) (pow_ne_zero 2 fun hx ↦ by
    have hdeg := congrArg Polynomial.natDegree (sub_eq_zero.mp hx).symm; simp at hdeg)
  have hN3_ne : N₃ ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 3 (by
    rw [add_comm, show (Polynomial.X ^ 2 + 3 : K[X]) = Polynomial.X ^ 2 + Polynomial.C 3 by
      simp only [map_ofNat]]
    exact (Polynomial.monic_X_pow_add_C 3 (by decide)).ne_zero))
  have hY_ne : Y ≠ 0 :=
    div_ne_zero (RatFunc.algebraMap_ne_zero hN3_ne) (RatFunc.algebraMap_ne_zero hD3_ne)
  have hD3_deg : D₃.natDegree < N₃.natDegree := by
    have hadd : (3 + Polynomial.X ^ 2 : K[X]).natDegree = 2 := by
      rw [add_comm, show (Polynomial.X ^ 2 + 3 : K[X]) = Polynomial.X ^ 2 + Polynomial.C 3 by
        simp only [map_ofNat], Polynomial.natDegree_X_pow_add_C]
    have hdegN : N₃.natDegree = 6 := by
      rw [show N₃ = -(3 + Polynomial.X ^ 2) ^ 3 from rfl, Polynomial.natDegree_neg,
        Polynomial.natDegree_pow, hadd]
    have hdegD : D₃.natDegree ≤ 4 := by
      have h1x : (1 - Polynomial.X ^ 2 : K[X]).natDegree ≤ 2 :=
        (Polynomial.natDegree_sub_le _ _).trans (by simp)
      calc D₃.natDegree = (Polynomial.C (4 : K) * (1 - Polynomial.X ^ 2) ^ 2).natDegree := by
            simp only [D₃, map_ofNat]
        _ ≤ ((1 - Polynomial.X ^ 2 : K[X]) ^ 2).natDegree := Polynomial.natDegree_C_mul_le _ _
        _ ≤ 4 := Polynomial.natDegree_pow_le.trans (by omega)
    omega
  exact ⟨habc_sum, habc_prod, habc_pair, h1abc, hD3_ne, hD3_deg, hY_ne,
    fun h ↦ hY_ne (by rw [← h1abc, h, sub_self, zero_mul, zero_mul]),
    fun h ↦ hY_ne (by rw [← h1abc, h, sub_self, mul_zero, zero_mul]),
    fun h ↦ hY_ne (by rw [← h1abc, h, sub_self, mul_zero]),
    fun h ↦ by rw [h, zero_mul, zero_mul] at habc_prod; exact zero_ne_one habc_prod,
    fun h ↦ by rw [h, mul_zero, zero_mul] at habc_prod; exact zero_ne_one habc_prod,
    fun h ↦ by rw [h, mul_zero] at habc_prod; exact zero_ne_one habc_prod⟩

/-- Exact closed form for $z_n(\{3\}^r; \zeta)$ over any characteristic-zero field $K$
($n > 0$):
$z_n(\{3\}^r; \zeta) =
  \frac{1}{n^2 (r + 1)}
    \left(\binom{n + 2r + 1}{3r + 2} + (-1)^r \binom{n + r}{3r + 2}\right)
    (1 - \zeta)^{3r}$. -/
theorem cyclotomicQHarmonic_replicate_three {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) (r : ℕ) :
    cyclotomicQHarmonic n (List.replicate r 3) ζ =
      (1 / ((n : K) ^ 2 * ((r + 1 : ℕ) : K))) *
        ((((n + 2 * r + 1).choose (3 * r + 2) : ℕ) : K) +
          (-1 : K) ^ r * (((n + r).choose (3 * r + 2) : ℕ) : K)) *
        (1 - ζ) ^ (3 * r) := by
  have hrel := cyclotomicQHarmonic_replicate_eq_coeff hn hζ 3 r (by decide)
  simp only [show (3 : ℕ) - 1 = 2 from rfl] at hrel
  let P₃ : K[X] := ∏ k ∈ Finset.Icc 1 (n - 1),
    (Polynomial.C ((1 - ζ ^ k) ^ 3) + Polynomial.C (ζ ^ (k * 2)) * Polynomial.X)
  let c₃ : ℕ → K := fun j ↦ ((n : K) / ((j + 1 : ℕ) : K)) *
    ((((n + 2 * j + 1).choose (3 * j + 2) : ℕ) : K) +
      (-1 : K) ^ j * (((n + j).choose (3 * j + 2) : ℕ) : K))
  let P₃' : K[X] := ∑ j ∈ Finset.range n, Polynomial.C (c₃ j) * Polynomial.X ^ j
  have hP₃'_eq : Polynomial.X * P₃' = qPoly K n - pPoly K n := by
    ext k; cases k with
    | zero =>
      have hq0 : (qPoly K n).coeff 0 = 3 := by
        simpa [qSeries, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose] using
          congrArg (PowerSeries.coeff n) (qSeries_zero (K := K))
      have hp0 : (pPoly K n).coeff 0 = 3 := by
        simpa [pSeries, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose] using
          congrArg (PowerSeries.coeff n) (pSeries_zero (K := K))
      simp [hq0, hp0]
    | succ j =>
      rw [Polynomial.coeff_X_mul, qPoly_sub_pPoly_coeff_succ]; dsimp only [P₃']
      rw [coeff_sum_C_mul_X_pow]; split_ifs with hj
      · rfl
      · have hge : n ≤ j := Nat.not_lt.mp hj
        rw [Nat.choose_eq_zero_of_lt (by omega : n + 2 * j + 1 < 3 * j + 2),
          Nat.choose_eq_zero_of_lt (by omega : n + j < 3 * j + 2)]; simp
  let Z : RatFunc K := RatFunc.X
  let N₃ : K[X] := -(3 + Polynomial.X ^ 2) ^ 3
  let D₃ : K[X] := 4 * (1 - Polynomial.X ^ 2) ^ 2
  let Y : RatFunc K := algebraMap K[X] (RatFunc K) N₃ / algebraMap K[X] (RatFunc K) D₃
  let a : RatFunc K := 4 / (1 - Z ^ 2)
  let b : RatFunc K := -(1 - Z) ^ 2 / (2 * (1 + Z))
  let c : RatFunc K := -(1 + Z) ^ 2 / (2 * (1 - Z))
  obtain ⟨habc_sum, habc_prod, habc_pair, h1abc, hD3_ne, hD3_deg, hY_ne,
    ha1, hb1, hc1, ha0, hb0, hc0⟩ := cubicRatFunc_props (K := K)
  have hLHS : Polynomial.aeval Y P₃ =
      ((a⁻¹) ^ n + (b⁻¹) ^ n + (c⁻¹) ^ n - (a ^ n + b ^ n + c ^ n)) / Y := by
    dsimp only [P₃]; rw [map_prod]
    have hfactor : ∀ k ∈ Finset.Icc 1 (n - 1),
        Polynomial.aeval Y (Polynomial.C ((1 - ζ ^ k) ^ 3) +
          Polynomial.C (ζ ^ (k * 2)) * Polynomial.X) =
          (1 - a * algebraMap K (RatFunc K) (ζ ^ k)) *
            (1 - b * algebraMap K (RatFunc K) (ζ ^ k)) *
            (1 - c * algebraMap K (RatFunc K) (ζ ^ k)) := fun k _ ↦ by
      let w : RatFunc K := algebraMap K (RatFunc K) (ζ ^ k)
      have hw2 : algebraMap K (RatFunc K) (ζ ^ (k * 2)) = w ^ 2 := by simp [w, pow_mul]
      have hw3 : algebraMap K (RatFunc K) ((1 - ζ ^ k) ^ 3) = (1 - w) ^ 3 := by simp [w]
      simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, hw2, hw3]
      calc (1 - w) ^ 3 + w ^ 2 * Y
        _ = 1 - (a + b + c) * w + (a * b + b * c + c * a) * w ^ 2 - (a * b * c) * w ^ 3 := by
              rw [habc_sum, habc_pair, habc_prod]; ring
        _ = (1 - a * w) * (1 - b * w) * (1 - c * w) := by ring
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      prod_Icc_one_sub_mul_pow_eq_div hn hζ ha1, prod_Icc_one_sub_mul_pow_eq_div hn hζ hb1,
      prod_Icc_one_sub_mul_pow_eq_div hn hζ hc1, div_mul_div_comm, div_mul_div_comm, h1abc]
    have hprod_n : a ^ n * b ^ n * c ^ n = 1 := by rw [← mul_pow, ← mul_pow, habc_prod, one_pow]
    congr 1
    have hinv_ab : a ^ n * b ^ n = (c⁻¹) ^ n := by
      rw [inv_pow]; exact eq_inv_of_mul_eq_one_left hprod_n
    have hinv_bc : b ^ n * c ^ n = (a⁻¹) ^ n := by
      rw [inv_pow]; exact eq_inv_of_mul_eq_one_right (by rw [← mul_assoc, hprod_n])
    have hinv_ca : c ^ n * a ^ n = (b⁻¹) ^ n := by
      rw [inv_pow]; exact eq_inv_of_mul_eq_one_left (by linear_combination hprod_n)
    calc (1 - a ^ n) * (1 - b ^ n) * (1 - c ^ n)
      _ = (1 - a ^ n * b ^ n * c ^ n) + (b ^ n * c ^ n + c ^ n * a ^ n + a ^ n * b ^ n) -
            (a ^ n + b ^ n + c ^ n) := by ring
      _ = (a⁻¹) ^ n + (b⁻¹) ^ n + (c⁻¹) ^ n - (a ^ n + b ^ n + c ^ n) := by
            rw [hprod_n, sub_self, zero_add, hinv_bc, hinv_ca, hinv_ab]
  have hRHS : Polynomial.aeval Y P₃' =
      ((a⁻¹) ^ n + (b⁻¹) ^ n + (c⁻¹) ^ n - (a ^ n + b ^ n + c ^ n)) / Y := by
    apply eq_div_of_mul_eq hY_ne
    calc Polynomial.aeval Y P₃' * Y
      _ = Polynomial.aeval Y (Polynomial.X * P₃') := by rw [map_mul, Polynomial.aeval_X, mul_comm]
      _ = (a⁻¹) ^ n + (b⁻¹) ^ n + (c⁻¹) ^ n - (a ^ n + b ^ n + c ^ n) := by
            rw [hP₃'_eq, map_sub, qPoly_aeval_ratFunc a b c Y ha0 hb0 hc0 habc_sum habc_pair
              habc_prod n, pPoly_aeval_ratFunc a b c Y habc_sum habc_pair habc_prod n]
  have hP_eq : P₃ = P₃' :=
    aeval_div_injective_of_natDegree_lt hD3_ne hD3_deg (hLHS.trans hRHS.symm)
  have hcoeff : P₃.coeff r = c₃ r := by
    rw [hP_eq]; dsimp only [P₃']; rw [coeff_sum_C_mul_X_pow]; split_ifs with hr
    · rfl
    · have hge : n ≤ r := Nat.not_lt.mp hr; dsimp only [c₃]
      rw [Nat.choose_eq_zero_of_lt (by omega : n + 2 * r + 1 < 3 * r + 2),
        Nat.choose_eq_zero_of_lt (by omega : n + r < 3 * r + 2)]; simp
  have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hr_ne : ((r + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hn_ne) hr_ne)
  calc ((n : K) ^ 3 * ((r + 1 : ℕ) : K)) * cyclotomicQHarmonic n (List.replicate r 3) ζ
    _ = ((r + 1 : ℕ) : K) *
          ((n : K) ^ 3 * cyclotomicQHarmonic n (List.replicate r 3) ζ) := by ring
    _ = ((r + 1 : ℕ) : K) * (c₃ r * (1 - ζ) ^ (3 * r)) := by rw [hrel, hcoeff]
    _ = ((n : K) ^ 3 * ((r + 1 : ℕ) : K)) *
          ((1 / ((n : K) ^ 2 * ((r + 1 : ℕ) : K))) *
            ((((n + 2 * r + 1).choose (3 * r + 2) : ℕ) : K) +
              (-1 : K) ^ r * (((n + r).choose (3 * r + 2) : ℕ) : K)) *
            (1 - ζ) ^ (3 * r)) := by dsimp [c₃]; field_simp [hn_ne, hr_ne]

end HomogeneousAllThrees

end MultipleZeta

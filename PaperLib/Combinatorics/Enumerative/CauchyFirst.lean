/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.NumberTheory.Padics.DegenerateExp
public import Mathlib.NumberTheory.Padics.Complex

import TauCeti.NumberTheory.Padics.Basic

/-!
# Cauchy Numbers of the First Kind

Formal exponential generating series, rational evaluations, binomial convolution recurrence, and
$p$-adic ultrametric convergence on $0 < \|t\|_p < r_p = p^{-1 / (p - 1)}$ for the Cauchy numbers
of the first kind $C_n$ (also known as Bernoulli numbers of the second kind), defined by
$$
  \sum_{n=0}^{\infty} C_n \frac{X^n}{n!} = \frac{X}{\log(1 + X)}
  = \Bigl(\sum_{n=0}^{\infty} d_n \frac{X^n}{n!}\Bigr)^{-1} \in R\llbracket X \rrbracket
$$
over any commutative $\mathbb{Q}$-algebra $R$. All results are proved using standard Lean axioms.

## Main declarations
* `PowerSeries.cauchyFirst`, `PowerSeries.cauchyFirst_def`,
  `PowerSeries.constantCoeff_cauchyFirst`, `PowerSeries.map_cauchyFirst`,
  `PowerSeries.daehee_mul_cauchyFirst`, `PowerSeries.cauchyFirst_mul_daehee`,
  `PowerSeries.log_mul_cauchyFirst`, `PowerSeries.coeff_cauchyFirst`:
  formal exponential generating series of the Cauchy numbers of the first kind.
* `Combinatorics.cauchyFirstNumber`, `Combinatorics.cauchyFirstNumber_def`,
  `Combinatorics.sum_choose_daeheeNumber_mul_cauchyFirstNumber`,
  `Combinatorics.cauchyFirstNumber_zero`, `Combinatorics.cauchyFirstNumber_one`,
  `Combinatorics.cauchyFirstNumber_two`, `Combinatorics.cauchyFirstNumber_three`,
  `Combinatorics.cauchyFirstNumber_four`:
  rational Cauchy numbers $C_n \in \mathbb{Q}$, their convolution recurrence with the Daehee
  numbers $d_n$, and low-order evaluations.
* `PowerSeries.isBoundedPadic_cauchyFirst`, `Padic.ultrametricEval_cauchyFirst`,
  `Padic.tsum_cauchyFirst_div_factorial`, `Padic.exists_cauchyFirst_witness_padicComplex_three`:
  sharp $p$-adic boundedness at radius $r_p = p^{-1 / (p - 1)}$, ultrametric generating identity
  on $0 < \|t\|_p < r_p$, and a concrete non-vacuity witness in $\mathbb{C}_3$.

## References

* Taekyun Kim, Dae San Kim, Hye Kyung Kim, *Some identities on degenerate hyperbolic functions
  arising from $p$-adic integrals on $\mathbb{Z}_p$*, arXiv:2303.02295 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Topology
open scoped Nat PowerSeries

/-! ### 1. Formal exponential generating series -/

namespace PowerSeries

section FormalSeries

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The exponential generating series
$\sum_{n=0}^{\infty} C_n \frac{X^n}{n!} \in R\llbracket X \rrbracket$ of the Cauchy numbers of
the first kind, defined as the multiplicative inverse of the Daehee series $\log(1 + X) / X$. -/
noncomputable def cauchyFirst : R⟦X⟧ :=
  PowerSeries.invOfUnit (PowerSeries.daehee R) 1

variable {R}

/-- Definitional unfolding of `PowerSeries.cauchyFirst`. -/
theorem cauchyFirst_def :
    cauchyFirst R = PowerSeries.invOfUnit (PowerSeries.daehee R) 1 := by rfl

/-- Constant term of `PowerSeries.cauchyFirst` is `1`. -/
@[simp] theorem constantCoeff_cauchyFirst : constantCoeff (cauchyFirst R) = 1 := by
  rw [cauchyFirst_def]
  simp

/-- Multiplicative inverse identity `daehee R * cauchyFirst R = 1`. -/
theorem daehee_mul_cauchyFirst : daehee R * cauchyFirst R = 1 :=
  PowerSeries.mul_invOfUnit (daehee R) 1 (by simp)

/-- Multiplicative inverse identity `cauchyFirst R * daehee R = 1`. -/
theorem cauchyFirst_mul_daehee : cauchyFirst R * daehee R = 1 := by
  rw [mul_comm, daehee_mul_cauchyFirst]

/-- Formal generating relation $\log(1 + X) \cdot \sum_{n=0}^{\infty} C_n \frac{X^n}{n!} = X$. -/
theorem log_mul_cauchyFirst : PowerSeries.log R * cauchyFirst R = (X : R⟦X⟧) := by
  rw [← X_mul_daehee_eq_log, mul_assoc, daehee_mul_cauchyFirst, mul_one]

/-- Base change of `PowerSeries.cauchyFirst` along a ring homomorphism of `ℚ`-algebras. -/
@[simp] theorem map_cauchyFirst {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    map f (cauchyFirst R) = cauchyFirst S := by
  have h1 : map f (daehee R * cauchyFirst R) = map f 1 := by
    rw [daehee_mul_cauchyFirst]
  rw [map_mul, map_one, map_daehee] at h1
  calc
    map f (cauchyFirst R) = (cauchyFirst S * daehee S) * map f (cauchyFirst R) := by
      rw [cauchyFirst_mul_daehee, one_mul]
    _ = cauchyFirst S * (daehee S * map f (cauchyFirst R)) := mul_assoc _ _ _
    _ = cauchyFirst S := by rw [h1, mul_one]

end FormalSeries

end PowerSeries

/-! ### 2. Rational Cauchy numbers and binomial convolution recurrence -/

namespace Combinatorics

/-- The $n$-th Cauchy number of the first kind $C_n \in \mathbb{Q}$, defined by
$\frac{X}{\log(1 + X)} = \sum_{n=0}^{\infty} C_n \frac{X^n}{n!}$. -/
noncomputable def cauchyFirstNumber (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * PowerSeries.coeff n (PowerSeries.cauchyFirst ℚ)

/-- Definitional unfolding of `Combinatorics.cauchyFirstNumber`. -/
theorem cauchyFirstNumber_def (n : ℕ) :
    cauchyFirstNumber n = (n.factorial : ℚ) * PowerSeries.coeff n (PowerSeries.cauchyFirst ℚ) := by
  rfl

end Combinatorics

namespace PowerSeries

/-- Coefficient formula for `PowerSeries.cauchyFirst`:
`coeff n (cauchyFirst R) = algebraMap ℚ R (cauchyFirstNumber n / n!)`. -/
@[simp, grind =] theorem coeff_cauchyFirst {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    coeff n (cauchyFirst R) =
      algebraMap ℚ R (Combinatorics.cauchyFirstNumber n / (n.factorial : ℚ)) := by
  have h0 : coeff n (cauchyFirst ℚ) = Combinatorics.cauchyFirstNumber n / (n.factorial : ℚ) := by
    rw [Combinatorics.cauchyFirstNumber_def]
    have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hn]
  rw [← map_cauchyFirst (algebraMap ℚ R), coeff_map, h0]

end PowerSeries

namespace Combinatorics

/-- Binomial convolution identity $\sum_{k=0}^{n} \binom{n}{k} d_k C_{n - k} = \delta_{n, 0}$
linking the Daehee numbers $d_k$ and the Cauchy numbers of the first kind $C_{n - k}$. -/
theorem sum_choose_daeheeNumber_mul_cauchyFirstNumber (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℚ) * daeheeNumber k * cauchyFirstNumber (n - k) =
      if n = 0 then 1 else 0 := by
  have h := congrArg (fun g ↦ (n.factorial : ℚ) * PowerSeries.coeff n g)
    (PowerSeries.daehee_mul_cauchyFirst (R := ℚ))
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (PowerSeries.daehee ℚ) *
      PowerSeries.coeff j (PowerSeries.cauchyFirst ℚ)),
    Finset.mul_sum, PowerSeries.coeff_one] at h
  have hlhs :
      ∑ k ∈ Finset.range (n + 1),
          (n.factorial : ℚ) *
            (PowerSeries.coeff k (PowerSeries.daehee ℚ) *
              PowerSeries.coeff (n - k) (PowerSeries.cauchyFirst ℚ)) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℚ) * daeheeNumber k * cauchyFirstNumber (n - k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
        (n.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
    have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnk0 : ((n - k).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    simp only [PowerSeries.coeff_daehee, PowerSeries.coeff_cauchyFirst,
      Algebra.algebraMap_self_apply]
    rw [← hch]
    field_simp [hk0, hnk0]
  rw [hlhs] at h
  by_cases hn : n = 0
  · subst hn; simpa using h
  · simpa [hn] using h

/-- Base value $C_0 = 1$. -/
@[simp, grind =] theorem cauchyFirstNumber_zero : cauchyFirstNumber 0 = 1 := by
  rw [cauchyFirstNumber_def, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_cauchyFirst]
  norm_num

/-- First Cauchy number $C_1 = 1 / 2$. -/
@[simp, grind =] theorem cauchyFirstNumber_one : cauchyFirstNumber 1 = 1 / 2 := by
  have h := sum_choose_daeheeNumber_mul_cauchyFirstNumber 1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.sub_zero, Nat.sub_self, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one,
    daeheeNumber_zero, daeheeNumber_one, cauchyFirstNumber_zero, one_ne_zero, ↓reduceIte] at h
  linarith

/-- Second Cauchy number $C_2 = -1 / 6$. -/
theorem cauchyFirstNumber_two : cauchyFirstNumber 2 = -1 / 6 := by
  have h := sum_choose_daeheeNumber_mul_cauchyFirstNumber 2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num [Nat.choose, daeheeNumber_def, Nat.factorial, cauchyFirstNumber_zero,
    cauchyFirstNumber_one] at h
  linarith

/-- Third Cauchy number $C_3 = 1 / 4$. -/
theorem cauchyFirstNumber_three : cauchyFirstNumber 3 = 1 / 4 := by
  have h := sum_choose_daeheeNumber_mul_cauchyFirstNumber 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num [Nat.choose, daeheeNumber_def, Nat.factorial, cauchyFirstNumber_zero,
    cauchyFirstNumber_one, cauchyFirstNumber_two] at h
  linarith

/-- Fourth Cauchy number $C_4 = -19 / 30$. -/
theorem cauchyFirstNumber_four : cauchyFirstNumber 4 = -19 / 30 := by
  have h := sum_choose_daeheeNumber_mul_cauchyFirstNumber 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num [Nat.choose, daeheeNumber_def, Nat.factorial, cauchyFirstNumber_zero,
    cauchyFirstNumber_one, cauchyFirstNumber_two, cauchyFirstNumber_three] at h
  linarith

end Combinatorics

/-! ### 3. $p$-adic ultrametric boundedness and generating identity -/

private lemma norm_coeff_daehee_mul_expRadius_pow_le_one {p : ℕ} [Fact p.Prime]
    {K : Type*} [NormedField K] [CharZero K] [NormedAlgebra ℚ_[p] K] (k : ℕ) :
    ‖PowerSeries.coeff k (PowerSeries.daehee K)‖ * Padic.expRadius p ^ k ≤ 1 := by
  cases k with
  | zero => simp
  | succ m =>
    rw [PowerSeries.coeff_daehee, daeheeNumber_div_factorial, map_div₀, map_pow, map_neg,
      map_one, map_add, map_natCast, map_one, norm_div, norm_pow, norm_neg, norm_one, one_pow,
      one_div, Nat.cast_succ,
      show (m : K) + 1 + 1 = ((m + 1 + 1 : ℕ) : K) by push_cast; rfl]
    simpa only [norm_inv] using
      Padic.norm_inv_natCast_mul_expRadius_pow_le_one (p := p) (K := K) (m + 1)

namespace PowerSeries

/-- `PowerSeries.cauchyFirst K` is bounded at the sharp $p$-adic exponential convergence radius
`Padic.expRadius p`. -/
theorem isBoundedPadic_cauchyFirst {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [CharZero K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] :
    IsBoundedPadic (Padic.expRadius p) (cauchyFirst K) := by
  rw [cauchyFirst_def]
  refine IsBoundedPadic.invOfUnit Padic.expRadius_pos.le 1 fun k _ ↦ ?_
  simpa only [Units.val_one, norm_one] using
    norm_coeff_daehee_mul_expRadius_pow_le_one (p := p) (K := K) k

end PowerSeries

namespace Padic

section PadicConvergence

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- For `0 < ‖t‖ < Padic.expRadius p`, `ultrametricEval (cauchyFirst K) t = t / degLog 1 t`. -/
theorem ultrametricEval_cauchyFirst {t : K} (ht0 : t ≠ 0) (ht : ‖t‖ < Padic.expRadius p) :
    PowerSeries.ultrametricEval (PowerSeries.cauchyFirst K) t = t / Padic.degLog 1 t := by
  have hlog_ne : Padic.degLog (1 : K) t ≠ 0 :=
    Padic.degLog_ne_zero ht0 (by simpa using ht)
  have hdaehee_bdd : PowerSeries.IsBoundedPadic (Padic.expRadius p) (PowerSeries.daehee K) :=
    ⟨1, zero_le_one, fun n ↦ norm_coeff_daehee_mul_expRadius_pow_le_one (p := p) (K := K) n⟩
  have hmul := PowerSeries.ultrametricEval_mul hdaehee_bdd
    (PowerSeries.isBoundedPadic_cauchyFirst (p := p) (K := K)) ht
  rw [PowerSeries.daehee_mul_cauchyFirst, PowerSeries.ultrametricEval_one] at hmul
  have ht_mul := congrArg (fun z : K ↦ t * z) hmul
  rw [mul_one, ← mul_assoc] at ht_mul
  have hxlog : t * PowerSeries.ultrametricEval (PowerSeries.daehee K) t =
      Padic.degLog (1 : K) t := by
    conv_lhs => arg 1; rw [← PowerSeries.ultrametricEval_X t]
    rw [← PowerSeries.ultrametricEval_mul (PowerSeries.IsBoundedPadic.X _) hdaehee_bdd ht,
      PowerSeries.X_mul_daehee_eq_log, Padic.degLog_eq_ultrametricEval,
      PowerSeries.degLog_def, PowerSeries.rescale_one, RingHom.id_apply,
      PowerSeries.X_mul_daehee_eq_log]
  rw [hxlog] at ht_mul
  exact eq_div_of_mul_eq hlog_ne ((mul_comm _ _).trans ht_mul.symm)

/-- For `0 < ‖t‖ < Padic.expRadius p`,
$\sum_{n=0}^{\infty} C_n \frac{t^n}{n!} = \frac{t}{\log(1 + t)}$. -/
theorem tsum_cauchyFirst_div_factorial {t : K} (ht0 : t ≠ 0) (ht : ‖t‖ < Padic.expRadius p) :
    ∑' n : ℕ, algebraMap ℚ K (Combinatorics.cauchyFirstNumber n) * (t ^ n / (n.factorial : K)) =
      t / Padic.degLog 1 t := by
  have h := ultrametricEval_cauchyFirst (p := p) (K := K) ht0 ht
  rw [PowerSeries.ultrametricEval_def] at h
  rw [← h]
  refine tsum_congr fun n ↦ ?_
  rw [PowerSeries.coeff_cauchyFirst, map_div₀, map_natCast, div_mul_eq_mul_div, mul_div_assoc]

end PadicConvergence

/-! ### 4. Positive non-vacuity and sharpness witness on $\mathbb{C}_3$ -/

private instance instFactPrimeThreeCauchyFirst : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Concrete non-vacuity and sharpness witness on $\mathbb{C}_3$ at $t = 3$:
$t \neq 0$, $\|t\|_3 = 1 / 3 < r_3$, $\sum_{n=0}^{\infty} C_n 3^n / n! = 3 / \log(1 + 3)$,
and $C_2 = -1 / 6 \neq 0$. -/
theorem exists_cauchyFirst_witness_padicComplex_three :
    ∃ t : ℂ_[3], t ≠ 0 ∧ ‖t‖ < Padic.expRadius 3 ∧
      (∑' n : ℕ, algebraMap ℚ ℂ_[3] (Combinatorics.cauchyFirstNumber n) *
          (t ^ n / (n.factorial : ℂ_[3])) = t / Padic.degLog 1 t) ∧
      Combinatorics.cauchyFirstNumber 2 ≠ 0 := by
  have hnorm : ‖(3 : ℂ_[3])‖ = (3 : ℝ)⁻¹ := by
    simpa using (TauCeti.norm_natCast_eq_norm_padic (p := 3) (K := ℂ_[3]) 3).trans
      (by simpa using Padic.norm_p (p := 3))
  have ht0 : (3 : ℂ_[3]) ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; norm_num)
  have ht : ‖(3 : ℂ_[3])‖ < Padic.expRadius 3 := by
    rw [hnorm]
    exact Padic.inv_lt_expRadius (p := 3) (by decide)
  refine ⟨3, ht0, ht, tsum_cauchyFirst_div_factorial (p := 3) (K := ℂ_[3]) ht0 ht, ?_⟩
  rw [Combinatorics.cauchyFirstNumber_two]
  norm_num

end Padic

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.RingTheory.PowerSeries.Exp

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import PaperLib.Combinatorics.Enumerative.BinomialInversion

/-!
# Classical Simsek Numbers, Stirling Inversion, and Exponential Generating Series

This module develops the algebraic and analytic theory of the classical Simsek numbers
$y_1(n, k; \lambda)$ over commutative $\mathbb{Q}$-algebras $R$, defined by
$$y_1(n, k; \lambda) = \frac{1}{k!} \sum_{j=0}^{k} \binom{k}{j} j^n \lambda^j$$
(with the standard convention $0^0 = 1$), including boundary and parameter specializations,
ring-homomorphism functoriality, the column recurrence, Simsek's Stirling inversion identity, the
formal exponential generating series in $R\llbracket X \rrbracket$, and convergent real and complex
exponential generating series. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `Combinatorics.simsekNumber`: classical Simsek number
  $y_1(n, k; \lambda) = \frac{1}{k!} \sum_{j=0}^{k} \binom{k}{j} j^n \lambda^j$ over a commutative
  $\mathbb{Q}$-algebra $R$.
* `PowerSeries.simsekSeries`: formal exponential generating series
  $\sum_{n=0}^{\infty} \frac{y_1(n, k; \lambda)}{n!} X^n \in R\llbracket X \rrbracket$.

## Main results

* `Combinatorics.simsekNumber_def`, `Combinatorics.simsekNumber_zero_right`,
  `Combinatorics.simsekNumber_one_right`, `Combinatorics.simsekNumber_zero_left`,
  `Combinatorics.simsekNumber_zero_arg`, `RingHom.map_simsekNumber`: unfolding, boundary and
  parameter evaluations, and ring-homomorphism functoriality.
* `Combinatorics.simsekNumber_succ_right`,
  `Combinatorics.sum_neg_one_pow_choose_factorial_mul_simsekNumber`: column recurrence and Simsek's
  Stirling inversion identity.
* `PowerSeries.simsekSeries_def`, `PowerSeries.coeff_simsekSeries`, `PowerSeries.map_simsekSeries`,
  `PowerSeries.factorial_smul_simsekSeries`, `PowerSeries.simsekSeries_eq`: formal exponential
  generating series identity $k!\, \mathcal{Y}_k(X; \lambda) = (\lambda e^X + 1)^k$ and its
  coefficient and functoriality API.
* `Real.hasSum_simsekNumber_div_factorial`, `Real.tsum_simsekNumber_div_factorial`,
  `Complex.hasSum_simsekNumber_div_factorial`, `Complex.tsum_simsekNumber_div_factorial`:
  unconditionally convergent real and complex exponential generating series.
* `Combinatorics.exists_simsekNumber_witness`: non-vacuity witness on $\mathbb{Q}$.

## References

* Y. Simsek, *Generating functions for generalized Stirling type numbers, Array type polynomials,
  Eulerian type polynomials and their applications*, Fixed Point Theory Appl. **2013**, 87,
  `doi:10.1186/1687-1812-2013-87`.
* L. C. Hsu and P. J.-S. Shiue, *A unified approach to generalized Stirling numbers*, Adv. Appl.
  Math. **20** (1998), 366–384, `doi:10.1006/aama.1998.0586`.
* L. Comtet, *Advanced Combinatorics*, D. Reidel / Springer, 1974,
  `doi:10.1007/978-94-010-2196-8`.
* C. A. Charalambides, *Combinatorial Methods in Discrete Distributions*, Wiley, 2005,
  `doi:10.1002/0471733180`.
* Lahcen Oussi, *New type degenerate Simsek numbers and related aspects*, arXiv:2508.11720
  (2025) (source licensed under CC BY 4.0).

## Tags

Simsek numbers, generalized Stirling numbers, Stirling inversion, exponential generating function
-/

public section

private lemma natCast_mul_inv_factorial {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) :
    (k.factorial : R) * algebraMap ℚ R (k.factorial : ℚ)⁻¹ = 1 := by
  rw [← map_natCast (algebraMap ℚ R), ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one]

namespace Combinatorics

section SimsekNumbers

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The classical Simsek number
$y_1(n, k; \lambda) = \frac{1}{k!} \sum_{j=0}^{k} \binom{k}{j} j^n \lambda^j$
over a commutative $\mathbb{Q}$-algebra $R$, with $0^0 = 1$. -/
@[expose] def simsekNumber (n k : ℕ) (lam : R) : R :=
  algebraMap ℚ R (k.factorial : ℚ)⁻¹ *
    ∑ j ∈ Finset.range (k + 1), (k.choose j : R) * (j : R) ^ n * lam ^ j

/-- Definitional unfolding of `Combinatorics.simsekNumber`. -/
theorem simsekNumber_def (n k : ℕ) (lam : R) :
    simsekNumber n k lam =
      algebraMap ℚ R (k.factorial : ℚ)⁻¹ *
        ∑ j ∈ Finset.range (k + 1), (k.choose j : R) * (j : R) ^ n * lam ^ j :=
  rfl

private lemma succ_mul_inv_factorial_succ (k : ℕ) :
    ((k + 1 : ℕ) : R) * algebraMap ℚ R ((k + 1).factorial : ℚ)⁻¹ =
      algebraMap ℚ R (k.factorial : ℚ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ R), ← map_mul]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp

/-- Evaluation of `Combinatorics.simsekNumber` at $k = 0$: $y_1(n, 0; \lambda) = 0^n$. -/
@[simp, grind =]
theorem simsekNumber_zero_right (n : ℕ) (lam : R) :
    simsekNumber n 0 lam = if n = 0 then 1 else 0 := by
  cases n <;> simp [simsekNumber_def]

/-- Evaluation of `Combinatorics.simsekNumber` at $k = 1$:
$y_1(n, 1; \lambda) = 0^n + \lambda$. -/
@[simp, grind =]
theorem simsekNumber_one_right (n : ℕ) (lam : R) :
    simsekNumber n 1 lam = (if n = 0 then 1 else 0) + lam := by
  cases n <;> simp [simsekNumber_def, Finset.sum_range_succ]

/-- Evaluation of `Combinatorics.simsekNumber` at $n = 0$:
$y_1(0, k; \lambda) = \frac{1}{k!} (\lambda + 1)^k$. -/
theorem simsekNumber_zero_left (k : ℕ) (lam : R) :
    simsekNumber 0 k lam = algebraMap ℚ R (k.factorial : ℚ)⁻¹ * (lam + 1) ^ k := by
  rw [simsekNumber_def, add_pow]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_zero, mul_one, one_pow, mul_one, mul_comm]

/-- Evaluation of `Combinatorics.simsekNumber` at $\lambda = 0$:
$y_1(n, k; 0) = \frac{1}{k!}$ if $n = 0$, and $0$ otherwise. -/
@[simp, grind =]
theorem simsekNumber_zero_arg (n k : ℕ) :
    simsekNumber n k (0 : R) = if n = 0 then algebraMap ℚ R (k.factorial : ℚ)⁻¹ else 0 := by
  rw [simsekNumber_def, Finset.sum_range_succ']
  have hsum : ∑ j ∈ Finset.range k,
      (k.choose (j + 1) : R) * ((j + 1 : ℕ) : R) ^ n * (0 : R) ^ (j + 1) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp
  rw [hsum, zero_add]
  cases n <;> simp

omit [Algebra ℚ R] in
private lemma sum_choose_succ_split (n k : ℕ) (lam : R) :
    ∑ j ∈ Finset.range (k + 2), ((k + 1).choose j : R) * (j : R) ^ n * lam ^ j =
      (∑ j ∈ Finset.range (k + 1),
        (k.choose j : R) * ((j + 1 : ℕ) : R) ^ n * lam ^ (j + 1)) +
        ∑ j ∈ Finset.range (k + 1), (k.choose j : R) * (j : R) ^ n * lam ^ j := by
  have hpas :
      ∑ j ∈ Finset.range (k + 1),
          ((k + 1).choose (j + 1) : R) * ((j + 1 : ℕ) : R) ^ n * lam ^ (j + 1) =
        (∑ j ∈ Finset.range (k + 1),
          (k.choose (j + 1) : R) * ((j + 1 : ℕ) : R) ^ n * lam ^ (j + 1)) +
          ∑ j ∈ Finset.range (k + 1),
            (k.choose j : R) * ((j + 1 : ℕ) : R) ^ n * lam ^ (j + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.cast_add]
    ring
  have htail :
      (∑ j ∈ Finset.range (k + 1),
        (k.choose (j + 1) : R) * ((j + 1 : ℕ) : R) ^ n * lam ^ (j + 1)) + (0 : R) ^ n =
        ∑ j ∈ Finset.range (k + 1), (k.choose j : R) * (j : R) ^ n * lam ^ j := by
    rw [Finset.sum_range_succ (fun j ↦
        (k.choose (j + 1) : R) * ((j + 1 : ℕ) : R) ^ n * lam ^ (j + 1)) k,
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [Finset.sum_range_succ' (fun j ↦ (k.choose j : R) * (j : R) ^ n * lam ^ j) k]
    simp
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero, pow_zero, mul_one]
  rw [hpas, add_comm, ← add_assoc, add_comm (0 ^ n), htail, add_comm]

/-- Column recurrence for `Combinatorics.simsekNumber`:
$(k + 1)\, y_1(n, k + 1; \lambda) = \lambda \sum_{l=0}^{n} \binom{n}{l} y_1(l, k; \lambda)
+ y_1(n, k; \lambda)$. -/
theorem simsekNumber_succ_right (n k : ℕ) (lam : R) :
    ((k + 1 : ℕ) : R) * simsekNumber n (k + 1) lam =
      lam * ∑ l ∈ Finset.range (n + 1), (n.choose l : R) * simsekNumber l k lam +
        simsekNumber n k lam := by
  -- Step 1: Clear `(k + 1)` against `((k + 1)!)⁻¹` and split via Pascal's identity.
  rw [simsekNumber_def, ← mul_assoc, succ_mul_inv_factorial_succ, sum_choose_succ_split, mul_add,
    ← simsekNumber_def]
  congr 1
  -- Step 2: Expand `(j + 1) ^ n` via the binomial theorem and interchange finite sums.
  calc
    algebraMap ℚ R (k.factorial : ℚ)⁻¹ *
        ∑ j ∈ Finset.range (k + 1), (k.choose j : R) * ((j + 1 : ℕ) : R) ^ n * lam ^ (j + 1)
      = algebraMap ℚ R (k.factorial : ℚ)⁻¹ *
          ∑ j ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (n + 1),
            lam * ((n.choose l : R) * ((k.choose j : R) * (j : R) ^ l * lam ^ j)) := by
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Nat.cast_add, Nat.cast_one, add_pow, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [one_pow, mul_one, pow_succ]
        ring
    _ = algebraMap ℚ R (k.factorial : ℚ)⁻¹ *
          ∑ l ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
            lam * ((n.choose l : R) * ((k.choose j : R) * (j : R) ^ l * lam ^ j)) := by
        rw [Finset.sum_comm]
    _ = lam * ∑ l ∈ Finset.range (n + 1), (n.choose l : R) * simsekNumber l k lam := by
        simp_rw [simsekNumber_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring

/-- Simsek's Stirling inversion identity:
$\sum_{l=0}^{k} (-1)^{k - l} \binom{k}{l} l!\, y_1(n, l; \lambda) = \lambda^k k^n$. -/
theorem sum_neg_one_pow_choose_factorial_mul_simsekNumber (n k : ℕ) (lam : R) :
    ∑ l ∈ Finset.range (k + 1),
        (-1 : R) ^ (k - l) * (k.choose l : R) * (l.factorial : R) * simsekNumber n l lam =
      lam ^ k * (k : R) ^ n := by
  have hinner : ∀ l ∈ Finset.range (k + 1),
      (l.factorial : R) * simsekNumber n l lam =
        ∑ j ∈ Finset.range (k + 1), (l.choose j : R) * (j : R) ^ n * lam ^ j := by
    intro l hl
    rw [simsekNumber_def, ← mul_assoc, natCast_mul_inv_factorial, one_mul]
    refine Finset.sum_subset
      (Finset.range_mono (Nat.succ_le_succ (Finset.mem_range_succ_iff.mp hl))) fun j _ hj ↦ ?_
    rw [Nat.choose_eq_zero_of_lt (by rw [Finset.mem_range, not_lt] at hj; exact hj)]
    simp
  calc
    ∑ l ∈ Finset.range (k + 1),
        (-1 : R) ^ (k - l) * (k.choose l : R) * (l.factorial : R) * simsekNumber n l lam
      = ∑ l ∈ Finset.range (k + 1),
          ∑ j ∈ Finset.range (k + 1),
            (-1 : R) ^ (k - l) * (k.choose l : R) * (l.choose j : R) *
              ((j : R) ^ n * lam ^ j) := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [mul_assoc _ (l.factorial : R), hinner l hl, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ = ∑ j ∈ Finset.range (k + 1),
          (∑ l ∈ Finset.range (k + 1),
            (-1 : R) ^ (k - l) * (k.choose l : R) * (l.choose j : R)) *
            ((j : R) ^ n * lam ^ j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_mul]
    _ = ∑ j ∈ Finset.range (k + 1),
          (if k = j then (1 : R) else 0) * ((j : R) ^ n * lam ^ j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sum_neg_one_pow_choose_mul_choose_range (R := R) k j]
    _ = lam ^ k * (k : R) ^ n := by
        simp [mul_comm]

end SimsekNumbers

end Combinatorics

section RingHomSimsek

open Combinatorics

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras commute with
`Combinatorics.simsekNumber`. -/
theorem RingHom.map_simsekNumber {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S]
    [Algebra ℚ S] (f : R →+* S) (n k : ℕ) (lam : R) :
    f (simsekNumber n k lam) = simsekNumber n k (f lam) := by
  simp [simsekNumber_def, RingHom.map_rat_algebraMap]

end RingHomSimsek

namespace PowerSeries

section SimsekSeries

open Combinatorics

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The $k$-th formal exponential generating series
$\sum_{n=0}^{\infty} \frac{y_1(n, k; \lambda)}{n!} X^n \in R\llbracket X \rrbracket$ of the
classical Simsek numbers over a commutative $\mathbb{Q}$-algebra $R$. -/
@[expose] def simsekSeries (k : ℕ) (lam : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R (n.factorial : ℚ)⁻¹ * simsekNumber n k lam

variable {R}

/-- Definitional unfolding of `PowerSeries.simsekSeries`. -/
theorem simsekSeries_def (k : ℕ) (lam : R) :
    simsekSeries R k lam =
      PowerSeries.mk fun n ↦ algebraMap ℚ R (n.factorial : ℚ)⁻¹ * simsekNumber n k lam :=
  rfl

/-- Coefficient of $X^n$ in `PowerSeries.simsekSeries R k lam`. -/
@[simp, grind =]
theorem coeff_simsekSeries (k n : ℕ) (lam : R) :
    coeff n (simsekSeries R k lam) =
      algebraMap ℚ R (n.factorial : ℚ)⁻¹ * simsekNumber n k lam :=
  coeff_mk _ _

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`PowerSeries.simsekSeries`. -/
@[simp]
theorem map_simsekSeries {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (k : ℕ) (lam : R) :
    map f (simsekSeries R k lam) = simsekSeries S k (f lam) := by
  ext n
  simp [RingHom.map_rat_algebraMap, RingHom.map_simsekNumber]

/-- Factorial-cleared formal exponential generating series identity:
$k!\, \sum_{n=0}^{\infty} \frac{y_1(n, k; \lambda)}{n!} X^n = (\lambda e^X + 1)^k$ in
$R\llbracket X \rrbracket$. -/
theorem factorial_smul_simsekSeries (k : ℕ) (lam : R) :
    (k.factorial : R) • simsekSeries R k lam = (C lam * exp R + 1) ^ k := by
  ext n
  rw [coeff_smul, coeff_simsekSeries, smul_eq_mul, simsekNumber_def,
    mul_left_comm (k.factorial : R), ← mul_assoc (k.factorial : R), natCast_mul_inv_factorial,
    one_mul, add_pow, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [one_pow, mul_one, mul_pow, ← map_pow, ← map_natCast (C : R →+* R⟦X⟧),
    mul_right_comm (C (lam ^ j)), ← map_mul, coeff_C_mul, exp_pow_eq_rescale_exp,
    coeff_rescale, coeff_exp, one_div]
  ring

/-- Formal exponential generating series identity:
$\sum_{n=0}^{\infty} \frac{y_1(n, k; \lambda)}{n!} X^n = \frac{1}{k!} (\lambda e^X + 1)^k$ in
$R\llbracket X \rrbracket$. -/
theorem simsekSeries_eq (k : ℕ) (lam : R) :
    simsekSeries R k lam =
      algebraMap ℚ R (k.factorial : ℚ)⁻¹ • (C lam * exp R + 1) ^ k := by
  rw [← factorial_smul_simsekSeries, smul_smul, mul_comm, natCast_mul_inv_factorial, one_smul]

end SimsekSeries

end PowerSeries

section AnalyticGenerating

open Combinatorics

private lemma hasSum_simsek_aux {𝕂 : Type*} [NormedField 𝕂]
    [Algebra ℚ 𝕂] (expFn : 𝕂 → 𝕂)
    (hexp_sum : ∀ y : 𝕂, HasSum (fun n : ℕ ↦ y ^ n / (n.factorial : 𝕂)) (expFn y))
    (hexp_nat_mul : ∀ (y : 𝕂) (j : ℕ), expFn ((j : 𝕂) * y) = expFn y ^ j)
    (k : ℕ) (lam x : 𝕂) :
    HasSum (fun n : ℕ ↦ simsekNumber n k lam * (x ^ n / (n.factorial : 𝕂)))
      ((lam * expFn x + 1) ^ k / (k.factorial : 𝕂)) := by
  have hterm : ∀ j ∈ Finset.range (k + 1),
      HasSum (fun n : ℕ ↦ ((k.factorial : 𝕂)⁻¹ * (k.choose j : 𝕂) * lam ^ j) *
          (((j : 𝕂) * x) ^ n / (n.factorial : 𝕂)))
        (((k.factorial : 𝕂)⁻¹ * (k.choose j : 𝕂) * lam ^ j) * expFn ((j : 𝕂) * x)) :=
    fun j _ ↦ (hexp_sum ((j : 𝕂) * x)).mul_left _
  convert hasSum_sum hterm using 1
  · ext n
    rw [simsekNumber_def, map_inv₀, map_natCast, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow]
    ring
  · rw [add_pow, div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hexp_nat_mul, mul_pow, one_pow, mul_one]
    ring

end AnalyticGenerating

namespace Real

open Combinatorics

/-- Convergent real exponential generating series for `Combinatorics.simsekNumber`:
$\sum_{n=0}^{\infty} y_1(n, k; \lambda) \frac{t^n}{n!} = \frac{(\lambda e^t + 1)^k}{k!}$
(`HasSum` form). -/
theorem hasSum_simsekNumber_div_factorial (k : ℕ) (lam t : ℝ) :
    HasSum (fun n : ℕ ↦ simsekNumber n k lam * (t ^ n / (n.factorial : ℝ)))
      ((lam * Real.exp t + 1) ^ k / (k.factorial : ℝ)) :=
  hasSum_simsek_aux Real.exp
    (fun y ↦ by simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp y)
    (fun y j ↦ exp_natCast_mul j y) k lam t

/-- Convergent real exponential generating series for `Combinatorics.simsekNumber`:
$\sum_{n=0}^{\infty} y_1(n, k; \lambda) \frac{t^n}{n!} = \frac{(\lambda e^t + 1)^k}{k!}$
(`tsum` form). -/
theorem tsum_simsekNumber_div_factorial (k : ℕ) (lam t : ℝ) :
    ∑' n : ℕ, simsekNumber n k lam * (t ^ n / (n.factorial : ℝ)) =
      (lam * Real.exp t + 1) ^ k / (k.factorial : ℝ) :=
  (hasSum_simsekNumber_div_factorial k lam t).tsum_eq

end Real

namespace Complex

open Combinatorics

/-- Convergent complex exponential generating series for `Combinatorics.simsekNumber`:
$\sum_{n=0}^{\infty} y_1(n, k; \lambda) \frac{z^n}{n!} = \frac{(\lambda e^z + 1)^k}{k!}$
(`HasSum` form). -/
theorem hasSum_simsekNumber_div_factorial (k : ℕ) (lam z : ℂ) :
    HasSum (fun n : ℕ ↦ simsekNumber n k lam * (z ^ n / (n.factorial : ℂ)))
      ((lam * Complex.exp z + 1) ^ k / (k.factorial : ℂ)) :=
  hasSum_simsek_aux Complex.exp
    (fun y ↦ by simpa [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp y)
    (fun y j ↦ exp_natCast_mul j y) k lam z

/-- Convergent complex exponential generating series for `Combinatorics.simsekNumber`:
$\sum_{n=0}^{\infty} y_1(n, k; \lambda) \frac{z^n}{n!} = \frac{(\lambda e^z + 1)^k}{k!}$
(`tsum` form). -/
theorem tsum_simsekNumber_div_factorial (k : ℕ) (lam z : ℂ) :
    ∑' n : ℕ, simsekNumber n k lam * (z ^ n / (n.factorial : ℂ)) =
      (lam * Complex.exp z + 1) ^ k / (k.factorial : ℂ) :=
  (hasSum_simsekNumber_div_factorial k lam z).tsum_eq

end Complex

namespace Combinatorics

/-- Non-vacuity witness on $\mathbb{Q}$: exhibits the nontrivial $\mathbb{Q}$-algebra $\mathbb{Q}$,
the non-zero Simsek number $y_1(2, 2; 3) = 21$ (with degree-$2$ generating series coefficient
$21 / 2$), and the vanishing value $y_1(2, 2; 0) = 0$. -/
theorem exists_simsekNumber_witness :
    Nontrivial ℚ ∧ simsekNumber 2 2 (3 : ℚ) = 21 ∧
      PowerSeries.coeff 2 (PowerSeries.simsekSeries ℚ 2 (3 : ℚ)) = 21 / 2 ∧
      simsekNumber 2 2 (0 : ℚ) = 0 := by
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · simp [simsekNumber_def, Finset.sum_range_succ]
    norm_num
  · simp [simsekNumber_def, Finset.sum_range_succ]
    norm_num
  · simp

end Combinatorics

module

public import PaperLib.Combinatorics.Enumerative.AssociatedStirling
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.Log

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Two-Associated Stirling Generating Series and Binomial Reflection-Convolution

This module develops three related algebraic and analytic components:

1. A binomial reflection-convolution identity `Ring.choose_add_sub_one_eq` over arbitrary
   commutative binomial rings, together with boundary evaluations and the rising Pochhammer link
   `Ring.factorial_mul_choose_add_sub_one`.
2. Formal exponential generating series `PowerSeries.stirlingFirstAssoc2Pow` for the
   $2$-associated Stirling numbers of the first kind `Nat.stirlingFirstAssoc2` over arbitrary
   commutative $\mathbb{Q}$-algebras, their differential recurrence, power formula, and alternating
   twist to $(\log(1 + X) - X)^k$.
3. Convergent complex and real univariate and bivariate (double) generating functions on $|t| < 1$
   for both unsigned and alternating $2$-associated Stirling numbers of the first kind, with
   concrete evaluation and separation witnesses.

## Main declarations

- `Ring.choose_neg_one_zero`, `Ring.choose_natCast_sub_one_self`,
  `Ring.factorial_mul_choose_add_sub_one`, `Ring.choose_add_sub_one_eq`: reflection-convolution
  identity and binomial/Pochhammer helper lemmas over commutative binomial rings.
- `Nat.stirlingFirstAssoc2_one_right`: exact evaluation $s_2(n, 1) = (n - 1)!$ for $n \ge 2$.
- `PowerSeries.stirlingFirstAssoc2Pow`, `PowerSeries.stirlingFirstAssoc2Pow_def`,
  `PowerSeries.coeff_stirlingFirstAssoc2Pow`, `PowerSeries.constantCoeff_stirlingFirstAssoc2Pow`,
  `PowerSeries.map_stirlingFirstAssoc2Pow`, `PowerSeries.stirlingFirstAssoc2Pow_zero`,
  `PowerSeries.stirlingFirstAssoc2Pow_one`: formal EGFs for $s_2(n, k)$ and `@[simp]` API.
- `PowerSeries.one_sub_X_mul_derivative_stirlingFirstAssoc2Pow_succ`,
  `PowerSeries.factorial_smul_stirlingFirstAssoc2Pow`,
  `PowerSeries.stirlingFirstAssoc2Pow_eq_inv_factorial_smul_pow`,
  `PowerSeries.stirlingFirstAssoc2Pow_mul`,
  `PowerSeries.neg_one_pow_mul_factorial_smul_subst_stirlingFirstAssoc2Pow`,
  `PowerSeries.coeff_log_sub_X_pow`: differential recurrence, power formula, binomial product law,
  and alternating twist to $(\log(1 + X) - X)^k$.
- `Complex.hasSum_stirlingFirstAssoc2_div_factorial`,
  `Complex.hasSum_signedStirlingFirstAssoc2_div_factorial`,
  `Real.hasSum_stirlingFirstAssoc2_div_factorial`, `Real.tsum_stirlingFirstAssoc2_div_factorial`,
  `Real.hasSum_signedStirlingFirstAssoc2_div_factorial`,
  `Real.tsum_signedStirlingFirstAssoc2_div_factorial`: convergent univariate series on $|t| < 1$.
- `Real.summable_stirlingFirstAssoc2_double`, `Real.hasSum_stirlingFirstAssoc2_double`,
  `Real.tsum_stirlingFirstAssoc2_double`, `Real.summable_signedStirlingFirstAssoc2_double`,
  `Real.hasSum_signedStirlingFirstAssoc2_double`, `Real.tsum_signedStirlingFirstAssoc2_double`:
  convergent bivariate double generating functions on $|t| < 1$ and $u \in \mathbb{R}$.
- `exists_associatedStirlingSeries_witness`: concrete evaluations at $(k, n) = (1, 2)$ and
  separation witness at $(t, u) = (1 / 2, 1)$.

## References

* Ulrich Abel, Octavian Agratini, Radu Paltanea, *A complete asymptotic expansion for the
  semi-exponential Post-Widder operators*, arXiv:2509.12270 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Finset
open scoped PowerSeries

/-! ### Binomial reflection-convolution identity -/

namespace Ring

section BinomialReflection

/-- Boundary binomial value $\binom{-1}{0} = 1$ in any binomial ring. -/
theorem choose_neg_one_zero {R : Type*} [Ring R] [BinomialRing R] :
    Ring.choose (-1 : R) 0 = 1 :=
  Ring.choose_zero_right (-1 : R)

/-- Vanishing of $\binom{i - 1}{i} = 0$ for every integer $i \ge 1$ in a binomial ring. -/
theorem choose_natCast_sub_one_self {R : Type*} [Ring R] [BinomialRing R]
    {i : ℕ} (hi : 1 ≤ i) :
    Ring.choose ((i : R) - 1) i = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Ring.choose_natCast,
    Nat.choose_eq_zero_of_lt (Nat.lt_succ_self j), Nat.cast_zero]

/-- Rising Pochhammer relation $m!\, \binom{a + m - 1}{m} = a^{\overline{m}}$ in any binomial
ring. -/
theorem factorial_mul_choose_add_sub_one {R : Type*} [Ring R] [BinomialRing R]
    (a : R) (m : ℕ) :
    (m.factorial : R) * Ring.choose (a + m - 1) m = (ascPochhammer R m).eval a := by
  rw [← nsmul_eq_mul, ← Ring.multichoose_eq, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval]

/-- Binomial reflection-convolution identity
$\binom{a + b - 1}{m} = \sum_{i=0}^{m} \binom{a - 1 - i}{m - i} \binom{b - 1 + i}{i}$
over any commutative binomial ring $R$. -/
theorem choose_add_sub_one_eq {R : Type*} [CommRing R] [BinomialRing R] (a b : R) (m : ℕ) :
    Ring.choose (a + b - 1) m =
      ∑ i ∈ Finset.range (m + 1),
        Ring.choose (a - 1 - i) (m - i) * Ring.choose (b - 1 + i) i := by
  have hcv := Ring.add_choose_eq (r := -b) (s := -(a - (m : R))) m (Commute.all _ _)
  have hlhs : Ring.choose (-b + -(a - (m : R))) m =
      Int.negOnePow m • Ring.choose (a + b - 1) m := by
    have harg : -b + -(a - (m : R)) = -((a + b) - (m : R)) := by ring
    have harg2 : (a + b - (m : R)) + (m : R) - 1 = a + b - 1 := by ring
    rw [harg, Ring.choose_neg, harg2]
  rw [hlhs, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ Ring.choose (-b) i * Ring.choose (-(a - (m : R))) j)] at hcv
  have hrhs :
      (∑ i ∈ Finset.range (m + 1), Ring.choose (-b) i * Ring.choose (-(a - (m : R))) (m - i)) =
        Int.negOnePow m •
          ∑ i ∈ Finset.range (m + 1),
            Ring.choose (a - 1 - i) (m - i) * Ring.choose (b - 1 + i) i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : Ring.choose (-b) i = Int.negOnePow i • Ring.choose (b - 1 + i) i := by
      rw [Ring.choose_neg]
      congr 2
      ring
    have h2 : Ring.choose (-(a - (m : R))) (m - i) =
        Int.negOnePow (m - i : ℕ) • Ring.choose (a - 1 - i) (m - i) := by
      have harg : (a - (m : R)) + ((m - i : ℕ) : R) - 1 = a - 1 - i := by
        rw [Nat.cast_sub him]
        ring
      rw [Ring.choose_neg, harg]
    have hpow : Int.negOnePow (i : ℤ) * Int.negOnePow ((m - i : ℕ) : ℤ) =
        Int.negOnePow (m : ℤ) := by
      rw [← Int.negOnePow_add, ← Nat.cast_add, Nat.add_sub_of_le him]
    rw [h1, h2, Units.smul_def, Units.smul_def, Units.smul_def, smul_mul_smul_comm,
      mul_comm (Ring.choose (b - 1 + i) i), ← Units.val_mul, hpow]
  rw [hrhs] at hcv
  have hcancel := congrArg (Int.negOnePow m • ·) hcv
  have hsq : Int.negOnePow (m : ℤ) * Int.negOnePow (m : ℤ) = 1 := by
    rw [← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul]
  simpa only [smul_smul, hsq, one_smul] using hcancel

end BinomialReflection

end Ring

/-! ### Formal exponential generating series for `Nat.stirlingFirstAssoc2` -/

namespace Nat

/-- First-column evaluation $s_2(n, 1) = (n - 1)!$ for all $n \ge 2$. -/
theorem stirlingFirstAssoc2_one_right {n : ℕ} (hn : 2 ≤ n) :
    stirlingFirstAssoc2 n 1 = (n - 1).factorial := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [show m' + 2 + 1 = (m' + 1) + 2 by ring, stirlingFirstAssoc2_add_two_succ,
      stirlingFirstAssoc2_succ_zero, add_zero, ih,
      show m' + 1 + 2 - 1 = (m' + 1) + 1 by omega, Nat.factorial_succ (m' + 1),
      show m' + 2 - 1 = m' + 1 by omega]

end Nat

namespace PowerSeries

section StirlingFirstAssoc2Series

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The $k$-th formal exponential generating series
$\sum_{n=0}^{\infty} \frac{s_2(n, k)}{n!} X^n \in R\llbracket X \rrbracket$ of the $2$-associated
Stirling numbers of the first kind over a commutative $\mathbb{Q}$-algebra $R$. -/
def stirlingFirstAssoc2Pow (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R ((Nat.stirlingFirstAssoc2 n k : ℚ) / (n.factorial : ℚ))

variable {R}

/-- Definitional unfolding of `PowerSeries.stirlingFirstAssoc2Pow`. -/
theorem stirlingFirstAssoc2Pow_def (k : ℕ) :
    stirlingFirstAssoc2Pow R k =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R ((Nat.stirlingFirstAssoc2 n k : ℚ) / (n.factorial : ℚ)) :=
  rfl

/-- Coefficient of $X^n$ in `PowerSeries.stirlingFirstAssoc2Pow R k`. -/
@[simp, grind =]
theorem coeff_stirlingFirstAssoc2Pow (k n : ℕ) :
    coeff n (stirlingFirstAssoc2Pow R k) =
      algebraMap ℚ R ((Nat.stirlingFirstAssoc2 n k : ℚ) / (n.factorial : ℚ)) :=
  coeff_mk _ _

/-- Constant term of `PowerSeries.stirlingFirstAssoc2Pow R k`. -/
@[simp]
theorem constantCoeff_stirlingFirstAssoc2Pow (k : ℕ) :
    constantCoeff (stirlingFirstAssoc2Pow R k) = if k = 0 then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_stirlingFirstAssoc2Pow]
  cases k <;> simp

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`stirlingFirstAssoc2Pow`. -/
@[simp]
theorem map_stirlingFirstAssoc2Pow {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (k : ℕ) :
    map f (stirlingFirstAssoc2Pow R k) = stirlingFirstAssoc2Pow S k := by
  ext n
  simp [RingHom.map_rat_algebraMap]

/-- Base identity `stirlingFirstAssoc2Pow R 0 = 1`. -/
@[simp]
theorem stirlingFirstAssoc2Pow_zero : stirlingFirstAssoc2Pow R 0 = 1 := by
  ext n
  cases n <;> simp

omit [Algebra ℚ R] in
private lemma subst_neg_X_eq_rescale (f : R⟦X⟧) :
    f.subst (-X) = rescale (-1 : R) f := by
  rw [rescale_eq_subst, neg_one_smul]

/-- First-power identity
`stirlingFirstAssoc2Pow R 1 = -(PowerSeries.log R).subst (-X) - X`. -/
@[simp]
theorem stirlingFirstAssoc2Pow_one :
    stirlingFirstAssoc2Pow R 1 = -(PowerSeries.log R).subst (-X) - X := by
  rw [subst_neg_X_eq_rescale]
  ext n
  rcases n with _ | _ | n
  · have hc0 : constantCoeff (rescale (-1 : R) (log R)) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
      simp
    simp [hc0]
  · simp
  · simp only [coeff_stirlingFirstAssoc2Pow, map_sub, map_neg, coeff_rescale, coeff_log,
      coeff_X, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_eq_right, sub_zero]
    rw [Nat.stirlingFirstAssoc2_one_right (by omega : 2 ≤ n + 2),
      show n + 2 - 1 = n + 1 by omega]
    have hpow : (-1 : R) ^ (n + 2) * algebraMap ℚ R ((-1 : ℚ) ^ (n + 2 + 1) / (n + 2 : ℕ)) =
        algebraMap ℚ R (-(1 / (n + 2 : ℚ))) := by
      have h1 : (-1 : R) ^ (n + 2) = algebraMap ℚ R ((-1 : ℚ) ^ (n + 2)) := by simp
      rw [h1, ← map_mul]
      congr 1
      have hneg : (-1 : ℚ) ^ (n + 2) * (-1 : ℚ) ^ (n + 2 + 1) = -1 := by
        rw [← pow_add, show (n + 2) + (n + 2 + 1) = 2 * (n + 2) + 1 by ring, pow_add, pow_mul]
        norm_num
      rw [mul_div_assoc', hneg]
      push_cast
      ring
    rw [hpow, ← map_neg, neg_neg]
    congr 1
    rw [show n + 2 = (n + 1) + 1 by rfl, Nat.factorial_succ (n + 1)]
    push_cast
    have hn : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
    ring

/-- Differential recurrence
$(1 - X)\, \frac{\mathrm{d}}{\mathrm{d}X} s_{2, R}(k + 1) = X\, s_{2, R}(k)$ satisfied by
`PowerSeries.stirlingFirstAssoc2Pow`. -/
theorem one_sub_X_mul_derivative_stirlingFirstAssoc2Pow_succ (k : ℕ) :
    (1 - X) * d⁄dX (stirlingFirstAssoc2Pow R (k + 1)) = X * stirlingFirstAssoc2Pow R k := by
  ext n
  cases n with
  | zero =>
    rw [sub_mul, one_mul, map_sub, coeff_zero_X_mul, sub_zero, coeff_zero_X_mul,
      coeff_derivative, coeff_stirlingFirstAssoc2Pow]
    simp
  | succ n =>
    simp only [sub_mul, one_mul, map_sub, coeff_succ_X_mul, coeff_derivative,
      coeff_stirlingFirstAssoc2Pow]
    have hq (m : ℕ) : ((m : R) + 1) = algebraMap ℚ R ((m : ℚ) + 1) := by simp
    rw [hq (n + 1), hq n, ← map_mul, ← map_mul, ← map_sub]
    congr 1
    rw [show n + 1 + 1 = n + 2 by rfl, Nat.stirlingFirstAssoc2_add_two_succ n k,
      Nat.factorial_succ (n + 1), Nat.factorial_succ n]
    push_cast
    have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp
    ring

/-- Power identity $k!\, s_{2, R}(k) = \bigl(s_{2, R}(1)\bigr)^k$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem factorial_smul_stirlingFirstAssoc2Pow (k : ℕ) :
    k.factorial • stirlingFirstAssoc2Pow R k = (stirlingFirstAssoc2Pow R 1) ^ k := by
  have : HasUniqueDiv R := .of_module_rat R
  induction k with
  | zero => simp
  | succ k ih =>
    set f : R⟦X⟧ := (k + 1).factorial • stirlingFirstAssoc2Pow R (k + 1)
    set g : R⟦X⟧ := (stirlingFirstAssoc2Pow R 1) ^ (k + 1)
    have h1 : (1 - X) * d⁄dX (stirlingFirstAssoc2Pow R 1) = X := by
      simpa using one_sub_X_mul_derivative_stirlingFirstAssoc2Pow_succ (R := R) 0
    have hmul : (1 - X) * d⁄dX f = (1 - X) * d⁄dX g := by
      have hf : (1 - X) * d⁄dX f =
          ((k + 1 : ℕ) : R⟦X⟧) * (X * (stirlingFirstAssoc2Pow R 1) ^ k) := by
        dsimp only [f]
        have hsmul : k.factorial • (X * stirlingFirstAssoc2Pow R k) =
            X * (k.factorial • stirlingFirstAssoc2Pow R k) :=
          (mul_smul_comm _ _ _).symm
        rw [map_nsmul, mul_smul_comm, one_sub_X_mul_derivative_stirlingFirstAssoc2Pow_succ,
          Nat.factorial_succ, mul_smul, hsmul, ih, nsmul_eq_mul]
      have hg : (1 - X) * d⁄dX g =
          ((k + 1 : ℕ) : R⟦X⟧) * (X * (stirlingFirstAssoc2Pow R 1) ^ k) := by
        dsimp only [g]
        rw [derivative_pow, Nat.add_sub_cancel]
        calc
          (1 - X) * (↑(k + 1) * stirlingFirstAssoc2Pow R 1 ^ k *
              d⁄dX (stirlingFirstAssoc2Pow R 1))
              = ↑(k + 1) * stirlingFirstAssoc2Pow R 1 ^ k *
                  ((1 - X) * d⁄dX (stirlingFirstAssoc2Pow R 1)) := by ring
          _ = ↑(k + 1) * (X * stirlingFirstAssoc2Pow R 1 ^ k) := by rw [h1]; ring
      rw [hf, hg]
    have hderiv : d⁄dX f = d⁄dX g := by
      calc
        d⁄dX f = (mk 1 : R⟦X⟧) * (1 - X) * d⁄dX f := by
          rw [mk_one_mul_one_sub_eq_one, one_mul]
        _ = (mk 1 : R⟦X⟧) * ((1 - X) * d⁄dX f) := by rw [mul_assoc]
        _ = (mk 1 : R⟦X⟧) * ((1 - X) * d⁄dX g) := by rw [hmul]
        _ = (mk 1 : R⟦X⟧) * (1 - X) * d⁄dX g := by rw [mul_assoc]
        _ = d⁄dX g := by rw [mk_one_mul_one_sub_eq_one, one_mul]
    have hc1 : constantCoeff (stirlingFirstAssoc2Pow R 1) = 0 := by
      rw [constantCoeff_stirlingFirstAssoc2Pow]
      simp
    refine derivative.ext hderiv ?_
    simp only [f, g, map_nsmul, constantCoeff_stirlingFirstAssoc2Pow, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceIte, smul_zero, map_pow, hc1, zero_pow (Nat.succ_ne_zero k)]

/-- Divided form $s_{2, R}(k) = \frac{1}{k!} \bigl(s_{2, R}(1)\bigr)^k$. -/
theorem stirlingFirstAssoc2Pow_eq_inv_factorial_smul_pow (k : ℕ) :
    stirlingFirstAssoc2Pow R k =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) • (stirlingFirstAssoc2Pow R 1) ^ k := by
  rw [← factorial_smul_stirlingFirstAssoc2Pow, ← Nat.cast_smul_eq_nsmul R, smul_smul,
    ← map_natCast (algebraMap ℚ R), ← map_mul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one, one_smul]

/-- Binomial product law $s_{2, R}(k)\, s_{2, R}(m) = \binom{k + m}{k}\, s_{2, R}(k + m)$. -/
theorem stirlingFirstAssoc2Pow_mul (k m : ℕ) :
    stirlingFirstAssoc2Pow R k * stirlingFirstAssoc2Pow R m =
      ((k + m).choose k : R) • stirlingFirstAssoc2Pow R (k + m) := by
  have h1 : stirlingFirstAssoc2Pow R k * stirlingFirstAssoc2Pow R m =
      algebraMap ℚ R (1 / (k.factorial : ℚ) * (1 / (m.factorial : ℚ))) •
        (stirlingFirstAssoc2Pow R 1) ^ (k + m) := by
    rw [stirlingFirstAssoc2Pow_eq_inv_factorial_smul_pow k,
      stirlingFirstAssoc2Pow_eq_inv_factorial_smul_pow m, smul_mul_smul_comm, ← pow_add, ← map_mul]
  have hch : 1 / (k.factorial : ℚ) * (1 / (m.factorial : ℚ)) * ((k + m).factorial : ℚ) =
      ((k + m).choose k : ℚ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k m)
    rw [Nat.add_sub_cancel_left] at hnat
    have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hm : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hq : ((k + m).choose k : ℚ) * (k.factorial : ℚ) * (m.factorial : ℚ) =
        ((k + m).factorial : ℚ) := by
      exact_mod_cast hnat
    field_simp [hk, hm]
    linarith
  rw [h1, ← factorial_smul_stirlingFirstAssoc2Pow (k + m), ← Nat.cast_smul_eq_nsmul R, smul_smul,
    ← map_natCast (algebraMap ℚ R), ← map_mul, hch, map_natCast]

/-- Alternating twist identity
$(-1)^k k!\, s_{2, R}(k)(-X) = (\log(1 + X) - X)^k$ in $R\llbracket X \rrbracket$. -/
theorem neg_one_pow_mul_factorial_smul_subst_stirlingFirstAssoc2Pow (k : ℕ) :
    ((-1 : ℤ) ^ k * (k.factorial : ℤ)) • (stirlingFirstAssoc2Pow R k).subst (-X) =
      (PowerSeries.log R - X) ^ k := by
  have hsub : HasSubst (-X : R⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  have h1 : (stirlingFirstAssoc2Pow R 1).subst (-X) = -(PowerSeries.log R - X) := by
    rw [stirlingFirstAssoc2Pow_one, subst_sub hsub, subst_X hsub, ← coe_substAlgHom hsub,
      map_neg, coe_substAlgHom hsub, subst_neg_X_eq_rescale, subst_neg_X_eq_rescale,
      rescale_rescale, neg_one_mul, neg_neg, rescale_one, RingHom.id_apply]
    ring
  have hfact : k.factorial • (stirlingFirstAssoc2Pow R k).subst (-X) =
      (-1 : ℤ) ^ k • (PowerSeries.log R - X) ^ k := by
    rw [← coe_substAlgHom hsub, ← map_nsmul, coe_substAlgHom hsub,
      factorial_smul_stirlingFirstAssoc2Pow, subst_pow hsub, h1, neg_pow, zsmul_eq_mul,
      Int.cast_pow, Int.cast_neg, Int.cast_one]
  calc
    ((-1 : ℤ) ^ k * (k.factorial : ℤ)) • (stirlingFirstAssoc2Pow R k).subst (-X)
        = (-1 : ℤ) ^ k • (k.factorial • (stirlingFirstAssoc2Pow R k).subst (-X)) := by
          rw [← natCast_zsmul, smul_smul]
    _ = (-1 : ℤ) ^ k • ((-1 : ℤ) ^ k • (PowerSeries.log R - X) ^ k) := by rw [hfact]
    _ = (PowerSeries.log R - X) ^ k := by
          rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

/-- Explicit coefficient formula
$[X^n](\log(1 + X) - X)^k = (-1)^{n + k} \frac{k!\, s_2(n, k)}{n!}$ in a commutative
$\mathbb{Q}$-algebra $R$. -/
theorem coeff_log_sub_X_pow (k n : ℕ) :
    coeff n ((PowerSeries.log R - X) ^ k) =
      algebraMap ℚ R
        ((-1 : ℚ) ^ (n + k) * (k.factorial : ℚ) * (Nat.stirlingFirstAssoc2 n k : ℚ) /
          (n.factorial : ℚ)) := by
  rw [← neg_one_pow_mul_factorial_smul_subst_stirlingFirstAssoc2Pow, map_zsmul,
    subst_neg_X_eq_rescale, coeff_rescale, coeff_stirlingFirstAssoc2Pow, zsmul_eq_mul]
  have hz : (((-1 : ℤ) ^ k * (k.factorial : ℤ) : ℤ) : R) =
      algebraMap ℚ R ((-1 : ℚ) ^ k * (k.factorial : ℚ)) := by
    push_cast
    simp
  have h1 : (-1 : R) ^ n = algebraMap ℚ R ((-1 : ℚ) ^ n) := by simp
  rw [hz, h1, ← map_mul, ← map_mul]
  congr 1
  rw [pow_add]
  ring

end StirlingFirstAssoc2Series

end PowerSeries

/-! ### Convergent univariate and bivariate generating functions -/

section Analytic

private lemma taylorSeries_complex_log_one_sub_zero :
    TauCeti.taylorSeries (fun w : ℂ ↦ Complex.log (1 - w)) 0 =
      (PowerSeries.log ℂ).subst (-PowerSeries.X) := by
  have h0 := hasFPowerSeriesAt_clog_one_add
  rw [← map_zero (-ContinuousLinearMap.id ℂ ℂ)] at h0
  have hs : HasFPowerSeriesAt (fun w : ℂ ↦ Complex.log (1 - w))
      ((FormalMultilinearSeries.ofScalars ℂ (fun n ↦ -(-1 : ℂ) ^ n / n)).compContinuousLinearMap
        (-ContinuousLinearMap.id ℂ ℂ)) 0 := by
    simpa [Function.comp_def, sub_eq_add_neg] using h0.compContinuousLinearMap
  have hsub : (PowerSeries.log ℂ).subst (-PowerSeries.X) =
      PowerSeries.rescale (-1 : ℂ) (PowerSeries.log ℂ) := by
    rw [PowerSeries.rescale_eq_subst, neg_one_smul]
  rw [hsub]
  ext n
  rw [hs.coeff_taylorSeries, FormalMultilinearSeries.ofScalars_comp_neg_id,
    FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_rescale, PowerSeries.coeff_log]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, eq_ratCast]
    push_cast
    have hpow1 : (-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ (n + 1) = 1 := by
      rw [← mul_pow]; simp
    have hpow2 : (-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ (n + 1 + 1) = -1 := by
      rw [← pow_add, show n + 1 + (n + 1 + 1) = 2 * (n + 1) + 1 by ring, pow_add, pow_mul]
      norm_num
    rw [neg_div, mul_neg, mul_div_assoc', hpow1, mul_div_assoc', hpow2]
    ring

private lemma taylorSeries_complex_assoc2_one_zero :
    TauCeti.taylorSeries (fun w : ℂ ↦ -Complex.log (1 - w) - w) 0 =
      PowerSeries.stirlingFirstAssoc2Pow ℂ 1 := by
  have ha_log : AnalyticAt ℂ (fun w : ℂ ↦ Complex.log (1 - w)) 0 :=
    (by fun_prop : AnalyticAt ℂ (fun w : ℂ ↦ 1 - w) 0).clog (by simp)
  have ha_neg_log : AnalyticAt ℂ ((fun _ : ℂ ↦ (-1 : ℂ)) * (fun w ↦ Complex.log (1 - w))) 0 :=
    analyticAt_const.mul ha_log
  have ha_neg_id : AnalyticAt ℂ ((fun _ : ℂ ↦ (-1 : ℂ)) * (fun w : ℂ ↦ w - 0)) 0 :=
    analyticAt_const.mul (by fun_prop)
  have hfn : (fun w : ℂ ↦ -Complex.log (1 - w) - w) =
      (fun _ : ℂ ↦ (-1 : ℂ)) * (fun w ↦ Complex.log (1 - w)) +
        (fun _ : ℂ ↦ (-1 : ℂ)) * (fun w : ℂ ↦ w - 0) := by
    ext w
    simp [sub_eq_add_neg]
  rw [hfn, TauCeti.taylorSeries_add ha_neg_log ha_neg_id,
    TauCeti.taylorSeries_mul analyticAt_const ha_log,
    TauCeti.taylorSeries_mul analyticAt_const (by fun_prop),
    TauCeti.taylorSeries_const, TauCeti.taylorSeries_sub_const,
    taylorSeries_complex_log_one_sub_zero, PowerSeries.stirlingFirstAssoc2Pow_one]
  simp only [map_neg, map_one, neg_one_mul]
  ring

private lemma hasSum_div_factorial_of_taylorSeries {f : ℂ → ℂ} (a : ℕ → ℤ) (k : ℕ) (z : ℂ)
    (ha : AnalyticAt ℂ f 0)
    (hts : TauCeti.taylorSeries f 0 =
      k.factorial • PowerSeries.mk fun n ↦ algebraMap ℚ ℂ ((a n : ℚ) / (n.factorial : ℚ)))
    (hsum : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (z - 0) ^ n • iteratedDeriv n f 0)
      (f z)) :
    HasSum (fun n : ℕ ↦ (a n : ℂ) * z ^ n / (n.factorial : ℂ)) (f z / (k.factorial : ℂ)) := by
  have hsum' : HasSum (fun n : ℕ ↦
      (k.factorial : ℂ) * ((a n : ℂ) * z ^ n / (n.factorial : ℂ))) (f z) := by
    refine hsum.congr_fun fun n ↦ ?_
    have hcoeff : (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 =
        PowerSeries.coeff n (TauCeti.taylorSeries f 0) := by
      rw [ha.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
        div_eq_inv_mul]
    rw [sub_zero, smul_eq_mul, smul_eq_mul, mul_left_comm, hcoeff, hts, map_nsmul,
      PowerSeries.coeff_mk, nsmul_eq_mul, eq_ratCast]
    push_cast
    ring
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  simpa [mul_div_cancel_left₀ _ hk0] using hsum'.div_const (k.factorial : ℂ)

namespace Complex

/-- Complex exponential generating series for $2$-associated Stirling numbers of the first kind:
$\sum_{n=0}^{\infty} s_2(n, k) \frac{z^n}{n!} = \frac{(-\log(1 - z) - z)^k}{k!}$ on
$\lVert z \rVert < 1$. -/
theorem hasSum_stirlingFirstAssoc2_div_factorial (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (Nat.stirlingFirstAssoc2 n k : ℂ) * z ^ n / (n.factorial : ℂ))
      ((-Complex.log (1 - z) - z) ^ k / (k.factorial : ℂ)) := by
  let h : ℂ → ℂ := fun w ↦ (-Complex.log (1 - w) - w) ^ k
  have hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1) := by
    intro w hw
    have hw_slit : 1 - w ∈ Complex.slitPlane := by
      rw [sub_eq_add_neg]
      exact Complex.mem_slitPlane_of_norm_lt_one
        (by simpa [Metric.mem_ball, dist_zero_right] using hw)
    have ha1 : AnalyticAt ℂ (fun w : ℂ ↦ 1 - w) w := by fun_prop
    exact (((ha1.clog hw_slit).neg.sub analyticAt_id).pow k).differentiableAt
      |>.differentiableWithinAt
  have ha : AnalyticAt ℂ (fun w : ℂ ↦ -Complex.log (1 - w) - w) 0 :=
    ((by fun_prop : AnalyticAt ℂ (fun w : ℂ ↦ 1 - w) 0).clog (by simp)).neg.sub analyticAt_id
  have hts : TauCeti.taylorSeries h 0 = k.factorial •
      PowerSeries.mk fun n ↦
        algebraMap ℚ ℂ (((Nat.stirlingFirstAssoc2 n k : ℤ) : ℚ) / (n.factorial : ℚ)) := by
    change TauCeti.taylorSeries ((fun w : ℂ ↦ -Complex.log (1 - w) - w) ^ k) 0 =
      k.factorial • PowerSeries.stirlingFirstAssoc2Pow ℂ k
    rw [TauCeti.taylorSeries_pow ha k, taylorSeries_complex_assoc2_one_zero,
      PowerSeries.factorial_smul_stirlingFirstAssoc2Pow]
  exact hasSum_div_factorial_of_taylorSeries (fun n ↦ (Nat.stirlingFirstAssoc2 n k : ℤ)) k z
    (ha.pow k) hts (Complex.hasSum_taylorSeries_on_ball hh_diff (mem_ball_zero_iff.mpr hz))

/-- Alternating complex exponential generating series for $2$-associated Stirling numbers of the
first kind:
$\sum_{n=0}^{\infty} (-1)^n s_2(n, k) \frac{z^n}{n!} = \frac{(z - \log(1 + z))^k}{k!}$
on $\lVert z \rVert < 1$. -/
theorem hasSum_signedStirlingFirstAssoc2_div_factorial (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦
        (-1 : ℂ) ^ n * (Nat.stirlingFirstAssoc2 n k : ℂ) * z ^ n / (n.factorial : ℂ))
      ((z - Complex.log (1 + z)) ^ k / (k.factorial : ℂ)) := by
  have h := hasSum_stirlingFirstAssoc2_div_factorial k (z := -z) (by simpa using hz)
  refine (h.congr_fun fun n ↦ ?_).trans_eq ?_
  · rw [neg_pow]
    ring
  · rw [sub_neg_eq_add, sub_neg_eq_add, add_comm (-Complex.log (1 + z)) z, sub_eq_add_neg]

end Complex

namespace Real

/-- Real exponential generating series for $2$-associated Stirling numbers of the first kind:
$\sum_{n=0}^{\infty} s_2(n, k) \frac{t^n}{n!} = \frac{(-\log(1 - t) - t)^k}{k!}$ on $(-1, 1)$. -/
theorem hasSum_stirlingFirstAssoc2_div_factorial (k : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (Nat.stirlingFirstAssoc2 n k : ℝ) * t ^ n / (n.factorial : ℝ))
      ((-Real.log (1 - t) - t) ^ k / (k.factorial : ℝ)) := by
  have hC := Complex.hasSum_re
    (Complex.hasSum_stirlingFirstAssoc2_div_factorial k (by simpa using ht : ‖(t : ℂ)‖ < 1))
  have hpos : 0 ≤ 1 - t := by linarith [(abs_lt.mp ht).2]
  have hlog : Complex.log (1 - (t : ℂ)) = (Real.log (1 - t) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_log hpos]
  refine (hC.congr_fun fun n ↦ ?_).trans_eq ?_
  · have hterm : (Nat.stirlingFirstAssoc2 n k : ℂ) * (t : ℂ) ^ n / (n.factorial : ℂ) =
        (((Nat.stirlingFirstAssoc2 n k : ℝ) * t ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hterm, Complex.ofReal_re]
  · have hlim : (-(Real.log (1 - t) : ℂ) - (t : ℂ)) ^ k / (k.factorial : ℂ) =
        (((-Real.log (1 - t) - t) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hlog, hlim, Complex.ofReal_re]

/-- `tsum` form $\sum_{n=0}^{\infty} s_2(n, k) \frac{t^n}{n!} = \frac{(-\log(1 - t) - t)^k}{k!}$
on $(-1, 1)$. -/
theorem tsum_stirlingFirstAssoc2_div_factorial (k : ℕ) {t : ℝ} (ht : |t| < 1) :
    ∑' n : ℕ, (Nat.stirlingFirstAssoc2 n k : ℝ) * t ^ n / (n.factorial : ℝ) =
      (-Real.log (1 - t) - t) ^ k / (k.factorial : ℝ) :=
  (hasSum_stirlingFirstAssoc2_div_factorial k ht).tsum_eq

/-- Alternating real exponential generating series for $2$-associated Stirling numbers of the first
kind:
$\sum_{n=0}^{\infty} (-1)^n s_2(n, k) \frac{t^n}{n!} = \frac{(t - \log(1 + t))^k}{k!}$
on $(-1, 1)$. -/
theorem hasSum_signedStirlingFirstAssoc2_div_factorial (k : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦
        (-1 : ℝ) ^ n * (Nat.stirlingFirstAssoc2 n k : ℝ) * t ^ n / (n.factorial : ℝ))
      ((t - Real.log (1 + t)) ^ k / (k.factorial : ℝ)) := by
  have h := hasSum_stirlingFirstAssoc2_div_factorial k (t := -t) (by simpa using ht)
  refine (h.congr_fun fun n ↦ ?_).trans_eq ?_
  · rw [neg_pow]
    ring
  · rw [sub_neg_eq_add, sub_neg_eq_add, add_comm (-Real.log (1 + t)) t, sub_eq_add_neg]

/-- `tsum` form
$\sum_{n=0}^{\infty} (-1)^n s_2(n, k) \frac{t^n}{n!} = \frac{(t - \log(1 + t))^k}{k!}$
on $(-1, 1)$. -/
theorem tsum_signedStirlingFirstAssoc2_div_factorial (k : ℕ) {t : ℝ} (ht : |t| < 1) :
    ∑' n : ℕ, (-1 : ℝ) ^ n * (Nat.stirlingFirstAssoc2 n k : ℝ) * t ^ n / (n.factorial : ℝ) =
      (t - Real.log (1 + t)) ^ k / (k.factorial : ℝ) :=
  (hasSum_signedStirlingFirstAssoc2_div_factorial k ht).tsum_eq

private lemma hasSum_stirlingFirstAssoc2_fiber (u : ℝ) {t : ℝ} (ht : |t| < 1) (k : ℕ) :
    HasSum (fun n : ℕ ↦ (Nat.stirlingFirstAssoc2 n k : ℝ) * t ^ n / (n.factorial : ℝ) * u ^ k)
      (((-Real.log (1 - t) - t) * u) ^ k / (k.factorial : ℝ)) := by
  refine ((hasSum_stirlingFirstAssoc2_div_factorial k ht).mul_right (u ^ k)).trans_eq ?_
  rw [div_mul_eq_mul_div, ← mul_pow]

private lemma summable_stirlingFirstAssoc2_double_swap (u : ℝ) {t : ℝ} (ht : |t| < 1) :
    Summable (fun q : ℕ × ℕ ↦
      (Nat.stirlingFirstAssoc2 q.2 q.1 : ℝ) * t ^ q.2 / (q.2.factorial : ℝ) * u ^ q.1) := by
  have hnonneg : 0 ≤ fun q : ℕ × ℕ ↦
      (Nat.stirlingFirstAssoc2 q.2 q.1 : ℝ) * |t| ^ q.2 / (q.2.factorial : ℝ) * |u| ^ q.1 := by
    intro q
    positivity
  have hsum_abs : Summable (fun q : ℕ × ℕ ↦
      (Nat.stirlingFirstAssoc2 q.2 q.1 : ℝ) * |t| ^ q.2 / (q.2.factorial : ℝ) * |u| ^ q.1) := by
    rw [summable_prod_of_nonneg hnonneg]
    refine ⟨fun k ↦ (hasSum_stirlingFirstAssoc2_fiber |u| (by simpa using ht) k).summable, ?_⟩
    have hfib : ∀ k, ∑' n : ℕ,
        (Nat.stirlingFirstAssoc2 n k : ℝ) * |t| ^ n / (n.factorial : ℝ) * |u| ^ k =
        ((-Real.log (1 - |t|) - |t|) * |u|) ^ k / (k.factorial : ℝ) :=
      fun k ↦ (hasSum_stirlingFirstAssoc2_fiber |u| (by simpa using ht) k).tsum_eq
    simp_rw [hfib]
    exact (NormedSpace.expSeries_div_hasSum_exp
      ((-Real.log (1 - |t|) - |t|) * |u|)).summable
  refine Summable.of_norm (hsum_abs.congr fun q ↦ ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]

/-- Joint summability of the bivariate generating series
$\sum_{(n, k) \in \mathbb{N}^2} s_2(n, k) \frac{t^n}{n!} u^k$ for $|t| < 1$ and
$u \in \mathbb{R}$. -/
theorem summable_stirlingFirstAssoc2_double (u : ℝ) {t : ℝ} (ht : |t| < 1) :
    Summable (fun p : ℕ × ℕ ↦
      (Nat.stirlingFirstAssoc2 p.1 p.2 : ℝ) * t ^ p.1 / (p.1.factorial : ℝ) * u ^ p.2) :=
  (Equiv.prodComm ℕ ℕ).summable_iff.mp (summable_stirlingFirstAssoc2_double_swap u ht)

/-- Bivariate exponential generating function for $2$-associated Stirling numbers of the first kind:
$\sum_{(n, k) \in \mathbb{N}^2} s_2(n, k) \frac{t^n}{n!} u^k = e^{-tu} (1 - t)^{-u}$
for $|t| < 1$ and $u \in \mathbb{R}$. -/
theorem hasSum_stirlingFirstAssoc2_double (u : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun p : ℕ × ℕ ↦
        (Nat.stirlingFirstAssoc2 p.1 p.2 : ℝ) * t ^ p.1 / (p.1.factorial : ℝ) * u ^ p.2)
      (Real.exp (-t * u) * (1 - t) ^ (-u)) := by
  have hs : Summable (fun s : Σ _ : ℕ, ℕ ↦
      (Nat.stirlingFirstAssoc2 s.2 s.1 : ℝ) * t ^ s.2 / (s.2.factorial : ℝ) * u ^ s.1) :=
    (Equiv.sigmaEquivProd ℕ ℕ).summable_iff.mpr (summable_stirlingFirstAssoc2_double_swap u ht)
  have hexp : HasSum (fun k : ℕ ↦ ((-Real.log (1 - t) - t) * u) ^ k / (k.factorial : ℝ))
      (Real.exp ((-Real.log (1 - t) - t) * u)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hsigma : HasSum (fun s : Σ _ : ℕ, ℕ ↦
      (Nat.stirlingFirstAssoc2 s.2 s.1 : ℝ) * t ^ s.2 / (s.2.factorial : ℝ) * u ^ s.1)
      (Real.exp ((-Real.log (1 - t) - t) * u)) :=
    HasSum.sigma_of_hasSum hexp (hasSum_stirlingFirstAssoc2_fiber u ht) hs
  have hswap : HasSum (fun q : ℕ × ℕ ↦
      (Nat.stirlingFirstAssoc2 q.2 q.1 : ℝ) * t ^ q.2 / (q.2.factorial : ℝ) * u ^ q.1)
      (Real.exp ((-Real.log (1 - t) - t) * u)) :=
    (Equiv.sigmaEquivProd ℕ ℕ).hasSum_iff.mp hsigma
  have hprod : HasSum (fun p : ℕ × ℕ ↦
      (Nat.stirlingFirstAssoc2 p.1 p.2 : ℝ) * t ^ p.1 / (p.1.factorial : ℝ) * u ^ p.2)
      (Real.exp ((-Real.log (1 - t) - t) * u)) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mp hswap
  have hlim : Real.exp ((-Real.log (1 - t) - t) * u) = Real.exp (-t * u) * (1 - t) ^ (-u) := by
    have hpos : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
    rw [Real.rpow_def_of_pos hpos, ← Real.exp_add]
    congr 1
    ring
  exact hlim ▸ hprod

/-- `tsum` form of the bivariate exponential generating function
$\sum_{(n, k) \in \mathbb{N}^2} s_2(n, k) \frac{t^n}{n!} u^k = e^{-tu} (1 - t)^{-u}$
for $|t| < 1$ and $u \in \mathbb{R}$. -/
theorem tsum_stirlingFirstAssoc2_double (u : ℝ) {t : ℝ} (ht : |t| < 1) :
    ∑' p : ℕ × ℕ,
        (Nat.stirlingFirstAssoc2 p.1 p.2 : ℝ) * t ^ p.1 / (p.1.factorial : ℝ) * u ^ p.2 =
      Real.exp (-t * u) * (1 - t) ^ (-u) :=
  (hasSum_stirlingFirstAssoc2_double u ht).tsum_eq

/-- Alternating bivariate exponential generating function for $2$-associated Stirling numbers of the
first kind:
$\sum_{(n, k) \in \mathbb{N}^2} (-1)^{n + k} s_2(n, k) \frac{t^n}{n!} u^k = e^{-tu} (1 + t)^u$
for $|t| < 1$ and $u \in \mathbb{R}$. -/
theorem hasSum_signedStirlingFirstAssoc2_double (u : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun p : ℕ × ℕ ↦
        (-1 : ℝ) ^ (p.1 + p.2) * (Nat.stirlingFirstAssoc2 p.1 p.2 : ℝ) * t ^ p.1 /
          (p.1.factorial : ℝ) * u ^ p.2)
      (Real.exp (-t * u) * (1 + t) ^ u) := by
  have h := hasSum_stirlingFirstAssoc2_double (-u) (t := -t) (by simpa using ht)
  have hlim : Real.exp (-(-t) * (-u)) * (1 - (-t)) ^ (-(-u)) =
      Real.exp (-t * u) * (1 + t) ^ u := by
    rw [sub_neg_eq_add, neg_neg, neg_neg, mul_neg, neg_mul]
  refine hlim ▸ h.congr_fun fun p ↦ ?_
  rw [neg_pow t, neg_pow u, pow_add]
  ring

/-- Joint summability of the alternating bivariate generating series
$\sum_{(n, k) \in \mathbb{N}^2} (-1)^{n + k} s_2(n, k) \frac{t^n}{n!} u^k$ for $|t| < 1$ and
$u \in \mathbb{R}$. -/
theorem summable_signedStirlingFirstAssoc2_double (u : ℝ) {t : ℝ} (ht : |t| < 1) :
    Summable (fun p : ℕ × ℕ ↦
      (-1 : ℝ) ^ (p.1 + p.2) * (Nat.stirlingFirstAssoc2 p.1 p.2 : ℝ) * t ^ p.1 /
        (p.1.factorial : ℝ) * u ^ p.2) :=
  (hasSum_signedStirlingFirstAssoc2_double u ht).summable

/-- `tsum` form of the alternating bivariate exponential generating function
$\sum_{(n, k) \in \mathbb{N}^2} (-1)^{n + k} s_2(n, k) \frac{t^n}{n!} u^k = e^{-tu} (1 + t)^u$
for $|t| < 1$ and $u \in \mathbb{R}$. -/
theorem tsum_signedStirlingFirstAssoc2_double (u : ℝ) {t : ℝ} (ht : |t| < 1) :
    ∑' p : ℕ × ℕ,
        (-1 : ℝ) ^ (p.1 + p.2) * (Nat.stirlingFirstAssoc2 p.1 p.2 : ℝ) * t ^ p.1 /
          (p.1.factorial : ℝ) * u ^ p.2 =
      Real.exp (-t * u) * (1 + t) ^ u :=
  (hasSum_signedStirlingFirstAssoc2_double u ht).tsum_eq

end Real

end Analytic

/-! ### Non-vacuity and separation witness -/

/-- Non-vacuity and separation witness on $\mathbb{Q}$, $\mathbb{Q}\llbracket X \rrbracket$, and
$\mathbb{R}$: evaluates `Nat.stirlingFirstAssoc2 2 1 = 1` and the degree-$2$ coefficients of
`PowerSeries.stirlingFirstAssoc2Pow ℚ 1` ($1 / 2$) and `PowerSeries.log ℚ - PowerSeries.X`
($-1 / 2$), and separates the unsigned and alternating bivariate generating functions at
$(t, u) = (1 / 2, 1)$ across $1$. -/
theorem exists_associatedStirlingSeries_witness :
    Nontrivial ℚ ∧ Nontrivial ℚ⟦X⟧ ∧ Nontrivial ℝ ∧
      Nat.stirlingFirstAssoc2 2 1 = 1 ∧
      PowerSeries.coeff 2 (PowerSeries.stirlingFirstAssoc2Pow ℚ 1) = 1 / 2 ∧
      PowerSeries.coeff 2 ((PowerSeries.log ℚ - PowerSeries.X) ^ 1) = -1 / 2 ∧
      PowerSeries.stirlingFirstAssoc2Pow ℚ 1 ≠ 0 ∧
      |(1 / 2 : ℝ)| < 1 ∧
      Real.exp (-(1 / 2 : ℝ) * 1) * (1 + 1 / 2) ^ (1 : ℝ) < 1 ∧
      1 < Real.exp (-(1 / 2 : ℝ) * 1) * (1 - 1 / 2) ^ (-(1 : ℝ)) := by
  have hs21 : Nat.stirlingFirstAssoc2 2 1 = 1 := by
    rw [Nat.stirlingFirstAssoc2_one_right (by omega)]
    rfl
  have hc1 : PowerSeries.coeff 2 (PowerSeries.stirlingFirstAssoc2Pow ℚ 1) = 1 / 2 := by
    rw [PowerSeries.coeff_stirlingFirstAssoc2Pow, hs21]
    norm_num [Nat.factorial]
  have hc2 : PowerSeries.coeff 2 ((PowerSeries.log ℚ - PowerSeries.X) ^ 1) = -1 / 2 := by
    rw [PowerSeries.coeff_log_sub_X_pow, hs21]
    norm_num [Nat.factorial]
  have hne : PowerSeries.stirlingFirstAssoc2Pow ℚ 1 ≠ 0 := by
    intro h0
    have h2 := congrArg (PowerSeries.coeff 2) h0
    rw [hc1, map_zero] at h2
    norm_num at h2
  have hlt1 : Real.exp (-(1 / 2 : ℝ) * 1) * (1 + 1 / 2) ^ (1 : ℝ) < 1 := by
    have hexp : (3 / 2 : ℝ) < Real.exp (1 / 2 : ℝ) := by
      have h := Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)
      linarith
    have hmul : Real.exp (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) <
        Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) :=
      mul_lt_mul_of_pos_left hexp (Real.exp_pos _)
    have hval : Real.exp (-(1 / 2 : ℝ) * 1) * (1 + 1 / 2) ^ (1 : ℝ) =
        Real.exp (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) := by
      rw [Real.rpow_one]
      norm_num
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    rw [hval]
    exact hmul
  have hlt2 : 1 < Real.exp (-(1 / 2 : ℝ) * 1) * (1 - 1 / 2) ^ (-(1 : ℝ)) := by
    have hexp : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
      have h := Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)
      linarith
    have hmul : (1 / 2 : ℝ) * 2 < Real.exp (-(1 / 2 : ℝ)) * 2 :=
      mul_lt_mul_of_pos_right hexp (by norm_num)
    have hrpow : (1 - (1 / 2 : ℝ)) ^ (-(1 : ℝ)) = 2 := by
      rw [show (1 - 1 / 2 : ℝ) = (1 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_one]
      norm_num
    rw [hrpow, show -(1 / 2 : ℝ) * 1 = -(1 / 2 : ℝ) by ring]
    linarith
  exact ⟨inferInstance, inferInstance, inferInstance, hs21, hc1, hc2, hne, by norm_num, hlt1, hlt2⟩

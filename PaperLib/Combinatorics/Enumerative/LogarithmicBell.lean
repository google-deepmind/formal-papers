module

public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Log

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.RingTheory.PowerSeries.Log.Eval
import TauCeti.RingTheory.PowerSeries.Log.PiTopology
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Logarithmic Bell Polynomials, Hurwitz Product, and Binomial Product Series

This module develops logarithmic Bell polynomials $\overline{B}_n(x)$ over arbitrary commutative
rings, their exponential generating identity $\log(1 + E_x(X))$ over commutative
$\mathbb{Q}$-algebras, their triangular
inversion recurrence and mutual compositional inversion with complete exponential Bell polynomials,
the Hurwitz (binomial-convolution) product of sequences together with its logarithmic additivity,
and the formal binomial product series $\prod_{k=1}^n (1 + X^k)^{x_k}$ over commutative
$\mathbb{Q}$-algebra binomial rings.

## Main declarations

- `Combinatorics.logarithmicBellPoly`, `Combinatorics.logarithmicBellPoly_def`,
  `Combinatorics.logarithmicBellPoly_zero`, `Combinatorics.logarithmicBellPoly_congr`,
  `Combinatorics.map_logarithmicBellPoly`, `Combinatorics.logarithmicBellPoly_pow_mul`,
  `Combinatorics.logarithmicBellPoly_one`, `Combinatorics.logarithmicBellPoly_two`,
  `Combinatorics.logarithmicBellPoly_three`, `Combinatorics.logarithmicBellPoly_four`:
  logarithmic Bell polynomials, support congruence, base change, weight homogeneity, and low-degree
  evaluations.
- `PowerSeries.logarithmicBellSeries`, `PowerSeries.logOf_one_add_expGenSeries`,
  `PowerSeries.coeff_logOf_one_add_expGenSeries`: formal logarithm generating identity
  $\log(1 + E_x(X)) = \sum_{n=0}^{\infty} \frac{\overline{B}_n(x)}{n!} X^n$.
- `Combinatorics.succ_eq_sum_choose_mul_logarithmicBellPoly`,
  `Combinatorics.logarithmicBellPoly_succ`, `Combinatorics.eq_logarithmicBellPoly_of_rec`,
  `Combinatorics.completeBellPoly_comp_logarithmicBellPoly`,
  `Combinatorics.logarithmicBellPoly_comp_completeBellPoly`: triangular recurrence, uniqueness, and
  mutual inversion between complete and logarithmic Bell polynomials.
- `Combinatorics.hurwitzProd`, `Combinatorics.hurwitzProd_comm`, `Combinatorics.hurwitzProd_assoc`,
  `Combinatorics.hurwitzProd_zero_left`, `Combinatorics.hurwitzProd_zero_right`,
  `Combinatorics.map_hurwitzProd`, `PowerSeries.one_add_expGenSeries_mul`,
  `Combinatorics.logarithmicBellPoly_hurwitzProd`: Hurwitz product over commutative semirings and
  additivity $\overline{B}_n(a \star b) = \overline{B}_n(a) + \overline{B}_n(b)$.
- `PowerSeries.binomialProdSeries`, `PowerSeries.binomialProdSeries_add`,
  `PowerSeries.logOf_binomialProdSeries`, `PowerSeries.coeff_logOf_binomialProdSeries`,
  `PowerSeries.coeff_binomialProdSeries_succ`, `PowerSeries.coeff_binomialProdSeries_congr`,
  `Combinatorics.logarithmicBellPoly_binomialProdSeries`,
  `Combinatorics.logarithmicBellPoly_binomialProdSeries_of_pos`: binomial product series, formal
  logarithm divisor-sum expansion, triangular coordinates, and logarithmic Bell evaluation.
- `Combinatorics.exists_logarithmicBell_witness`: concrete non-vacuity and separation witness
  over $\mathbb{Q}$.

## References

- L. Comtet, *Advanced Combinatorics*, Springer, 1974.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge Univ. Press, 1999.
- G. N. Raney, *Functional composition patterns and power series reversion*, Trans. Amer. Math.
  Soc. **94** (1960), 441–451.
- L. C. Hsu and P. J.-S. Shiue, *A unified approach to generalized Stirling numbers*, Adv. in Appl.
  Math. **20** (1998), 366–384.
- S. M. Tanny, *On some numbers related to the Bell numbers*, Canad. Math. Bull. **17** (1975),
  733–738.
-/

public section

open Finset

/-! ### Logarithmic Bell polynomials -/

namespace Combinatorics

section LogarithmicBell

variable {R : Type*} [CommRing R]

/-- The $n$-th logarithmic Bell polynomial
$\overline{B}_n(x) = \sum_{k=1}^{n} (-1)^{k-1} (k - 1)!\, B_{n, k}(x)$ over a commutative
ring $R$. For $n = 0$, the empty sum vanishes. -/
@[expose] def logarithmicBellPoly (n : ℕ) (x : ℕ → R) : R :=
  ∑ k ∈ Finset.Icc 1 n, (-1 : R) ^ (k - 1) * ((k - 1).factorial : R) * incompleteBellPoly n k x

/-- Definitional unfolding of `Combinatorics.logarithmicBellPoly`. -/
theorem logarithmicBellPoly_def (n : ℕ) (x : ℕ → R) :
    logarithmicBellPoly n x =
      ∑ k ∈ Finset.Icc 1 n,
        (-1 : R) ^ (k - 1) * ((k - 1).factorial : R) * incompleteBellPoly n k x :=
  rfl

/-- Base evaluation $\overline{B}_0(x) = 0$. -/
@[simp, grind =]
theorem logarithmicBellPoly_zero (x : ℕ → R) : logarithmicBellPoly 0 x = 0 := by
  simp [logarithmicBellPoly_def]

/-- Support congruence: $\overline{B}_n(x)$ depends only on $x_1, \dots, x_n$. -/
theorem logarithmicBellPoly_congr {n : ℕ} {x y : ℕ → R}
    (h : ∀ m, 1 ≤ m → m ≤ n → x m = y m) :
    logarithmicBellPoly n x = logarithmicBellPoly n y := by
  rw [logarithmicBellPoly_def, logarithmicBellPoly_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [incompleteBellPoly_congr h]

/-- Ring homomorphism compatibility of `Combinatorics.logarithmicBellPoly`. -/
theorem map_logarithmicBellPoly {S : Type*} [CommRing S]
    (f : R →+* S) (n : ℕ) (x : ℕ → R) :
    f (logarithmicBellPoly n x) = logarithmicBellPoly n (fun m ↦ f (x m)) := by
  rw [logarithmicBellPoly_def, logarithmicBellPoly_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_mul, map_pow, map_neg, map_one, map_natCast, map_incompleteBellPoly]

/-- Weight homogeneity: $\overline{B}_n(r^m x_m) = r^n \overline{B}_n(x)$. -/
theorem logarithmicBellPoly_pow_mul (n : ℕ) (r : R) (x : ℕ → R) :
    logarithmicBellPoly n (fun m ↦ r ^ m * x m) = r ^ n * logarithmicBellPoly n x := by
  rw [logarithmicBellPoly_def, logarithmicBellPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [incompleteBellPoly_pow_mul]
  ring

/-- Concrete evaluation $\overline{B}_1(x) = x_1$. -/
theorem logarithmicBellPoly_one (x : ℕ → R) : logarithmicBellPoly 1 x = x 1 := by
  rw [logarithmicBellPoly_def, Finset.Icc_self, Finset.sum_singleton, incompleteBellPoly_self]
  simp

/-- Concrete evaluation $\overline{B}_2(x) = x_2 - x_1^2$. -/
theorem logarithmicBellPoly_two (x : ℕ → R) : logarithmicBellPoly 2 x = x 2 - x 1 ^ 2 := by
  rw [logarithmicBellPoly_def, show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.sum_pair (by decide), incompleteBellPoly_two_one, incompleteBellPoly_two_two]
  simp [sub_eq_add_neg]

/-- Concrete evaluation $\overline{B}_3(x) = x_3 - 3 x_1 x_2 + 2 x_1^3$. -/
theorem logarithmicBellPoly_three (x : ℕ → R) :
    logarithmicBellPoly 3 x = x 3 - 3 * x 1 * x 2 + 2 * x 1 ^ 3 := by
  rw [logarithmicBellPoly_def, show Finset.Icc 1 3 = {1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    incompleteBellPoly_three_one, incompleteBellPoly_three_two, incompleteBellPoly_three_three]
  norm_num [Nat.factorial]
  ring

private lemma incompleteBellPoly_four_two (x : ℕ → R) :
    incompleteBellPoly 4 2 x = 4 * x 3 * x 1 + 3 * x 2 ^ 2 := by
  rw [incompleteBellPoly_succ_succ 3 1 x, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  rw [incompleteBellPoly_three_one, incompleteBellPoly_two_one, incompleteBellPoly_one le_rfl,
    incompleteBellPoly_eq_zero_of_lt (by decide : 0 < 1)]
  norm_num [Nat.choose]
  ring

private lemma incompleteBellPoly_four_three (x : ℕ → R) :
    incompleteBellPoly 4 3 x = 6 * x 2 * x 1 ^ 2 := by
  rw [incompleteBellPoly_succ_succ 3 2 x, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  rw [incompleteBellPoly_three_two, incompleteBellPoly_two_two,
    incompleteBellPoly_eq_zero_of_lt (by decide : 1 < 2),
    incompleteBellPoly_eq_zero_of_lt (by decide : 0 < 2)]
  norm_num [Nat.choose]
  ring

/-- Concrete evaluation $\overline{B}_4(x) = x_4 - 4 x_3 x_1 - 3 x_2^2 + 12 x_2 x_1^2 - 6 x_1^4$. -/
theorem logarithmicBellPoly_four (x : ℕ → R) :
    logarithmicBellPoly 4 x =
      x 4 - 4 * x 3 * x 1 - 3 * x 2 ^ 2 + 12 * x 2 * x 1 ^ 2 - 6 * x 1 ^ 4 := by
  rw [logarithmicBellPoly_def, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    incompleteBellPoly_one (by decide), incompleteBellPoly_four_two,
    incompleteBellPoly_four_three, incompleteBellPoly_self 4 x]
  norm_num [Nat.factorial]
  ring

end LogarithmicBell

end Combinatorics

/-! ### Formal logarithm generating identity -/

namespace PowerSeries

section LogarithmicBellSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The formal exponential generating series
$\sum_{n=0}^{\infty} \frac{\overline{B}_n(x)}{n!} X^n$ of the logarithmic Bell polynomials. -/
@[expose] def logarithmicBellSeries (x : ℕ → R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * Combinatorics.logarithmicBellPoly n x

/-- Definitional unfolding of `PowerSeries.logarithmicBellSeries`. -/
theorem logarithmicBellSeries_def (x : ℕ → R) :
    logarithmicBellSeries x = PowerSeries.mk fun n ↦
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * Combinatorics.logarithmicBellPoly n x :=
  rfl

/-- Coefficient of $X^n$ in `PowerSeries.logarithmicBellSeries`. -/
@[simp, grind =]
theorem coeff_logarithmicBellSeries (n : ℕ) (x : ℕ → R) :
    PowerSeries.coeff n (logarithmicBellSeries x) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * Combinatorics.logarithmicBellPoly n x :=
  coeff_mk _ _

/-- Constant term of `PowerSeries.logarithmicBellSeries` vanishes. -/
@[simp]
theorem constantCoeff_logarithmicBellSeries (x : ℕ → R) :
    PowerSeries.constantCoeff (logarithmicBellSeries x) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_logarithmicBellSeries]
  simp

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`PowerSeries.logarithmicBellSeries`. -/
@[simp]
theorem map_logarithmicBellSeries {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (x : ℕ → R) :
    PowerSeries.map f (logarithmicBellSeries x) = logarithmicBellSeries (fun m ↦ f (x m)) := by
  ext n
  simp [RingHom.map_rat_algebraMap, Combinatorics.map_logarithmicBellPoly]

/-- Formal logarithmic Bell generating identity:
$\log(1 + E_x(X)) = \sum_{n=0}^{\infty} \frac{\overline{B}_n(x)}{n!} X^n$. -/
theorem logOf_one_add_expGenSeries (x : ℕ → R) :
    logOf (1 + expGenSeries x) = logarithmicBellSeries x := by
  ext n
  rw [logOf_eq, add_sub_cancel_left,
    PowerSeries.coeff_subst_eq_sum_range _ (constantCoeff_expGenSeries x) n,
    coeff_logarithmicBellSeries, Combinatorics.logarithmicBellPoly_def, Finset.mul_sum,
    Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n),
    show Finset.Ico 1 (n + 1) = Finset.Icc 1 n by ext; simp, coeff_log,
    ite_eq_left (rfl : (0 : ℕ) = 0), zero_smul, zero_add]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk1
  have hbell := coeff_inv_factorial_smul_expGenSeries_pow n k x
  rw [coeff_smul, smul_eq_mul] at hbell
  have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hq : (-1 : ℚ) ^ (k + 1) / (k : ℚ) * (k.factorial : ℚ) =
      (-1 : ℚ) ^ (k - 1) * ((k - 1).factorial : ℚ) := by
    have hpow : (-1 : ℚ) ^ (k + 1) = (-1 : ℚ) ^ (k - 1) := by
      rw [show k + 1 = (k - 1) + 2 by omega, pow_add]
      norm_num
    have hfac : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
      exact_mod_cast (Nat.mul_factorial_pred hk0).symm
    have hkq : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
    rw [hpow, hfac]
    field_simp
  have hterm : (-1 : R) ^ (k - 1) * ((k - 1).factorial : R) =
      algebraMap ℚ R ((-1 : ℚ) ^ (k + 1) / (k : ℚ) * (k.factorial : ℚ)) := by
    rw [hq, map_mul, map_pow, map_neg, map_one, map_natCast]
  calc
    coeff k (log R) • coeff n ((expGenSeries x) ^ k)
      = algebraMap ℚ R ((-1 : ℚ) ^ (k + 1) / (k : ℚ)) * coeff n ((expGenSeries x) ^ k) := by
          rw [smul_eq_mul, coeff_log, ite_eq_right hk0]
    _ = algebraMap ℚ R ((-1 : ℚ) ^ (k + 1) / (k : ℚ) * (k.factorial : ℚ)) *
          (algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * coeff n ((expGenSeries x) ^ k)) := by
          rw [map_mul, mul_assoc, ← mul_assoc (algebraMap ℚ R (k.factorial : ℚ)), ← map_mul,
            mul_inv_cancel₀ hkf, map_one, one_mul]
    _ = algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
          ((-1 : R) ^ (k - 1) * ((k - 1).factorial : R) *
            Combinatorics.incompleteBellPoly n k x) := by
          rw [hbell, ← hterm]
          ring

/-- Coefficient form of `PowerSeries.logOf_one_add_expGenSeries`:
$[X^n] \log(1 + E_x(X)) = \frac{1}{n!} \overline{B}_n(x)$. -/
theorem coeff_logOf_one_add_expGenSeries (n : ℕ) (x : ℕ → R) :
    PowerSeries.coeff n (logOf (1 + expGenSeries x)) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * Combinatorics.logarithmicBellPoly n x := by
  rw [logOf_one_add_expGenSeries, coeff_logarithmicBellSeries]

end LogarithmicBellSeries

end PowerSeries

/-! ### Logarithmic triangular recurrence, uniqueness, and mutual inversion -/

namespace Combinatorics

section RecurrenceAndInversion

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma mul_inv_factorial_cancel (n : ℕ) :
    (n.factorial : R) * algebraMap ℚ R ((n.factorial : ℚ)⁻¹) = 1 := by
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [show (n.factorial : R) = algebraMap ℚ R (n.factorial : ℚ) by simp, ← map_mul,
    mul_inv_cancel₀ hn, map_one]

private lemma inv_factorial_succ_mul_succ (m : ℕ) :
    algebraMap ℚ R (((m + 1).factorial : ℚ)⁻¹) * ((m : R) + 1) =
      algebraMap ℚ R ((m.factorial : ℚ)⁻¹) := by
  have hm1 : ((m : R) + 1) = algebraMap ℚ R ((m : ℚ) + 1) := by simp
  rw [hm1, ← map_mul]
  congr 1
  have hm0 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [Nat.factorial_succ]
  push_cast
  field_simp

private lemma factorial_mul_inv_mul_inv_eq_choose {k j : ℕ} (hjk : j ≤ k) :
    (k.factorial : ℚ) * ((j.factorial : ℚ)⁻¹ * ((k - j).factorial : ℚ)⁻¹) = (k.choose j : ℚ) := by
  have hch : (k.choose j : ℚ) * (j.factorial : ℚ) * ((k - j).factorial : ℚ) =
      (k.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
  have hj0 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hkj0 : ((k - j).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j))
  field_simp
  linarith

/-- Triangular convolution recurrence relating a sequence $x$ and its logarithmic Bell polynomials:
$x_{k + 1} = \sum_{j = 0}^{k} \binom{k}{j} \tilde{x}_{k - j}\, \overline{B}_{j + 1}(x)$, where
$\tilde{x}_0 = 1$ and $\tilde{x}_m = x_m$ for $m \ge 1$. -/
theorem succ_eq_sum_choose_mul_logarithmicBellPoly (k : ℕ) (x : ℕ → R) :
    x (k + 1) =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : R) * (if k - j = 0 then 1 else x (k - j)) *
          logarithmicBellPoly (j + 1) x := by
  have hld := congrArg (PowerSeries.coeff k)
    (PowerSeries.logDeriv_mul (1 + PowerSeries.expGenSeries x) (by simp))
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.logDeriv_def, PowerSeries.logOf_one_add_expGenSeries, map_add,
    PowerSeries.derivative_one, zero_add, PowerSeries.coeff_derivative,
    PowerSeries.coeff_expGenSeries_succ, mul_assoc (algebraMap ℚ R _),
    mul_comm (x (k + 1)) ((k : R) + 1), ← mul_assoc (algebraMap ℚ R _),
    inv_factorial_succ_mul_succ] at hld
  have hmul := congrArg (fun a : R ↦ (k.factorial : R) * a) hld
  rw [← mul_assoc, mul_inv_factorial_cancel, one_mul, Finset.mul_sum] at hmul
  rw [← hmul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hL : PowerSeries.coeff j (PowerSeries.derivative (PowerSeries.logarithmicBellSeries x)) =
      algebraMap ℚ R ((j.factorial : ℚ)⁻¹) * logarithmicBellPoly (j + 1) x := by
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_logarithmicBellSeries,
      mul_assoc, mul_comm (logarithmicBellPoly (j + 1) x), ← mul_assoc,
      inv_factorial_succ_mul_succ]
  have hR : PowerSeries.coeff (k - j) (1 + PowerSeries.expGenSeries x) =
      algebraMap ℚ R (((k - j).factorial : ℚ)⁻¹) * (if k - j = 0 then 1 else x (k - j)) := by
    cases hkj : k - j with
    | zero => simp
    | succ m =>
      rw [map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m), zero_add,
        PowerSeries.coeff_expGenSeries_succ, ite_eq_right (Nat.succ_ne_zero m)]
  rw [hL, hR]
  calc
    (k.factorial : R) *
        (algebraMap ℚ R ((j.factorial : ℚ)⁻¹) * logarithmicBellPoly (j + 1) x *
          (algebraMap ℚ R (((k - j).factorial : ℚ)⁻¹) *
            (if k - j = 0 then 1 else x (k - j))))
      = (algebraMap ℚ R (k.factorial : ℚ) *
          (algebraMap ℚ R ((j.factorial : ℚ)⁻¹) *
            algebraMap ℚ R (((k - j).factorial : ℚ)⁻¹))) *
          ((if k - j = 0 then 1 else x (k - j)) * logarithmicBellPoly (j + 1) x) := by
          rw [map_natCast]; ring
    _ = (k.choose j : R) * (if k - j = 0 then 1 else x (k - j)) *
          logarithmicBellPoly (j + 1) x := by
          rw [← map_mul, ← map_mul, factorial_mul_inv_mul_inv_eq_choose hjk, map_natCast,
            mul_assoc]

/-- Triangular inversion recurrence isolating $\overline{B}_{k + 1}(x)$:
$\overline{B}_{k + 1}(x) =
x_{k + 1} - \sum_{j = 0}^{k - 1} \binom{k}{j} x_{k - j}\, \overline{B}_{j + 1}(x)$. -/
theorem logarithmicBellPoly_succ (k : ℕ) (x : ℕ → R) :
    logarithmicBellPoly (k + 1) x =
      x (k + 1) -
        ∑ j ∈ Finset.range k,
          (k.choose j : R) * x (k - j) * logarithmicBellPoly (j + 1) x := by
  have hrec := succ_eq_sum_choose_mul_logarithmicBellPoly k x
  rw [Finset.sum_range_succ, Nat.sub_self, ite_eq_left (rfl : 0 = 0), Nat.choose_self,
    Nat.cast_one, one_mul, one_mul] at hrec
  have hsum :
      ∑ j ∈ Finset.range k,
          (k.choose j : R) * (if k - j = 0 then 1 else x (k - j)) *
            logarithmicBellPoly (j + 1) x =
        ∑ j ∈ Finset.range k,
          (k.choose j : R) * x (k - j) * logarithmicBellPoly (j + 1) x := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    rw [ite_eq_right (Nat.sub_ne_zero_of_lt hjk)]
  rw [hsum] at hrec
  exact eq_sub_of_add_eq' hrec.symm

/-- Uniqueness from the triangular recurrence: any sequence $\kappa$ satisfying the logarithmic
triangular recurrence up to $N$ coincides with $\overline{B}_\ell(x)$ for all $1 \le \ell \le N$. -/
theorem eq_logarithmicBellPoly_of_rec {x κ : ℕ → R} {N : ℕ}
    (h : ∀ k < N, x (k + 1) =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : R) * (if k - j = 0 then 1 else x (k - j)) * κ (j + 1)) :
    ∀ ℓ, 1 ≤ ℓ → ℓ ≤ N → κ ℓ = logarithmicBellPoly ℓ x := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | ind ℓ ih =>
    intro h1 hN
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1
    have hrec_k := h k (by omega)
    have hrec_B := succ_eq_sum_choose_mul_logarithmicBellPoly k x
    rw [Finset.sum_range_succ, Nat.sub_self, ite_eq_left (rfl : 0 = 0), Nat.choose_self,
      Nat.cast_one, one_mul, one_mul] at hrec_k hrec_B
    have hsum :
        ∑ j ∈ Finset.range k,
            (k.choose j : R) * (if k - j = 0 then 1 else x (k - j)) * κ (j + 1) =
          ∑ j ∈ Finset.range k,
            (k.choose j : R) * (if k - j = 0 then 1 else x (k - j)) *
              logarithmicBellPoly (j + 1) x := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      rw [ih (j + 1) (by omega) (Nat.succ_pos j) (by omega)]
    rw [hsum] at hrec_k
    exact add_left_cancel (hrec_k.symm.trans hrec_B)

/-- Mutual compositional inversion:
$B_n(\overline{B}_1(x), \dots, \overline{B}_n(x)) = x_n$ for $n \ge 1$ (and $1$ at $n = 0$). -/
theorem completeBellPoly_comp_logarithmicBellPoly (n : ℕ) (x : ℕ → R) :
    completeBellPoly n (fun m ↦ logarithmicBellPoly m x) = if n = 0 then 1 else x n := by
  have hexp :
      PowerSeries.expGenSeries (fun m ↦ logarithmicBellPoly m x) =
        PowerSeries.logarithmicBellSeries x := by
    ext m
    cases m with
    | zero => simp
    | succ m => simp
  have hcomp :
      PowerSeries.completeBellSeries (fun m ↦ logarithmicBellPoly m x) =
        1 + PowerSeries.expGenSeries x := by
    rw [← PowerSeries.subst_exp_expGenSeries_eq_completeBellSeries, hexp,
      ← PowerSeries.logOf_one_add_expGenSeries, PowerSeries.subst_exp_logOf (by simp)]
  have hcoeff := congrArg (PowerSeries.coeff n) hcomp
  rw [PowerSeries.coeff_completeBellSeries] at hcoeff
  have hmul := congrArg (fun a : R ↦ (n.factorial : R) * a) hcoeff
  rw [← mul_assoc, mul_inv_factorial_cancel, one_mul] at hmul
  cases n with
  | zero => simp [hmul]
  | succ m =>
    rw [hmul, map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m), zero_add,
      PowerSeries.coeff_expGenSeries_succ, ← mul_assoc, mul_inv_factorial_cancel, one_mul,
      ite_eq_right (Nat.succ_ne_zero m)]

/-- Mutual compositional inversion:
$\overline{B}_n(B_1(x), \dots, B_n(x)) = x_n$ for $n \ge 1$ (and $0$ at $n = 0$). -/
theorem logarithmicBellPoly_comp_completeBellPoly (n : ℕ) (x : ℕ → R) :
    logarithmicBellPoly n (fun m ↦ completeBellPoly m x) = if n = 0 then 0 else x n := by
  have hcomp :
      1 + PowerSeries.expGenSeries (fun m ↦ completeBellPoly m x) =
        PowerSeries.completeBellSeries x := by
    ext m
    cases m with
    | zero => simp
    | succ m => simp
  have hlog :
      PowerSeries.logarithmicBellSeries (fun m ↦ completeBellPoly m x) =
        PowerSeries.expGenSeries x := by
    rw [← PowerSeries.logOf_one_add_expGenSeries, hcomp,
      ← PowerSeries.subst_exp_expGenSeries_eq_completeBellSeries,
      PowerSeries.logOf_subst_exp (PowerSeries.constantCoeff_expGenSeries x)]
  have hcoeff := congrArg (PowerSeries.coeff n) hlog
  rw [PowerSeries.coeff_logarithmicBellSeries] at hcoeff
  have hmul := congrArg (fun a : R ↦ (n.factorial : R) * a) hcoeff
  rw [← mul_assoc, mul_inv_factorial_cancel, one_mul] at hmul
  cases n with
  | zero => simp
  | succ m =>
    rw [hmul, PowerSeries.coeff_expGenSeries_succ, ← mul_assoc, mul_inv_factorial_cancel,
      one_mul, ite_eq_right (Nat.succ_ne_zero m)]

end RecurrenceAndInversion

end Combinatorics

/-! ### Hurwitz product and logarithmic additivity -/

namespace Combinatorics

section HurwitzProd

variable {R : Type*} [CommSemiring R]

/-- The Hurwitz (binomial-convolution) product $(a \star b)_n$ of two $1$-indexed sequences
$a, b : \mathbb{N} \to R$ over a commutative semiring $R$, corresponding to multiplication of
$1 + E_a(X)$ and $1 + E_b(X)$. -/
@[expose] def hurwitzProd (a b : ℕ → R) (n : ℕ) : R :=
  if n = 0 then 0
  else
    ∑ k ∈ Finset.range (n + 1),
      (n.choose k : R) * (if k = 0 then 1 else a k) * (if n - k = 0 then 1 else b (n - k))

/-- Definitional unfolding of `Combinatorics.hurwitzProd`. -/
theorem hurwitzProd_def (a b : ℕ → R) (n : ℕ) :
    hurwitzProd a b n =
      if n = 0 then 0
      else
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : R) * (if k = 0 then 1 else a k) *
            (if n - k = 0 then 1 else b (n - k)) :=
  rfl

/-- Base evaluation $(a \star b)_0 = 0$. -/
@[simp, grind =]
theorem hurwitzProd_zero (a b : ℕ → R) : hurwitzProd a b 0 = 0 := by
  simp [hurwitzProd_def]

/-- Positive-index formula for `Combinatorics.hurwitzProd`. -/
theorem hurwitzProd_succ (a b : ℕ → R) (n : ℕ) :
    hurwitzProd a b (n + 1) =
      ∑ k ∈ Finset.range (n + 2),
        ((n + 1).choose k : R) * (if k = 0 then 1 else a k) *
          (if n + 1 - k = 0 then 1 else b (n + 1 - k)) := by
  simp [hurwitzProd_def]

/-- Commutativity of `Combinatorics.hurwitzProd`: $(a \star b)_n = (b \star a)_n$. -/
theorem hurwitzProd_comm (a b : ℕ → R) (n : ℕ) :
    hurwitzProd a b n = hurwitzProd b a n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [hurwitzProd_succ, hurwitzProd_succ, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show n + 2 - 1 - k = n + 1 - k by omega, Nat.choose_symm hk_le,
      Nat.sub_sub_self hk_le]
    ring

private lemma one_head_hurwitzProd (a b : ℕ → R) (k : ℕ) :
    (if k = 0 then (1 : R) else hurwitzProd a b k) =
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : R) * (if i = 0 then 1 else a i) *
          (if k - i = 0 then 1 else b (k - i)) := by
  cases k with
  | zero => simp
  | succ k => rw [ite_eq_right (Nat.succ_ne_zero k), hurwitzProd_succ]

/-- Associativity of `Combinatorics.hurwitzProd`:
$((a \star b) \star c)_n = (a \star (b \star c))_n$. -/
theorem hurwitzProd_assoc (a b c : ℕ → R) (n : ℕ) :
    hurwitzProd (hurwitzProd a b) c n = hurwitzProd a (hurwitzProd b c) n := by
  cases n with
  | zero => simp
  | succ n =>
    let A : ℕ → R := fun m ↦ if m = 0 then 1 else a m
    let B : ℕ → R := fun m ↦ if m = 0 then 1 else b m
    let C : ℕ → R := fun m ↦ if m = 0 then 1 else c m
    have hL :
        hurwitzProd (hurwitzProd a b) c (n + 1) =
          ∑ p ∈ (Finset.range (n + 2)).sigma (fun k ↦ Finset.range (k + 1)),
            ((n + 1).choose p.1 : R) * (p.1.choose p.2 : R) *
              A p.2 * B (p.1 - p.2) * C (n + 1 - p.1) := by
      rw [hurwitzProd_succ]
      trans ∑ k ∈ Finset.range (n + 2), ∑ i ∈ Finset.range (k + 1),
          ((n + 1).choose k : R) * (k.choose i : R) * A i * B (k - i) * C (n + 1 - k)
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [one_head_hurwitzProd, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [A, B, C]
        ring
      · rw [Finset.sum_sigma']
    have hR :
        hurwitzProd a (hurwitzProd b c) (n + 1) =
          ∑ q ∈ (Finset.range (n + 2)).sigma (fun i ↦ Finset.range (n + 1 - i + 1)),
            ((n + 1).choose q.1 : R) * ((n + 1 - q.1).choose q.2 : R) *
              A q.1 * B q.2 * C (n + 1 - q.1 - q.2) := by
      rw [hurwitzProd_succ]
      trans ∑ i ∈ Finset.range (n + 2), ∑ j ∈ Finset.range (n + 1 - i + 1),
          ((n + 1).choose i : R) * ((n + 1 - i).choose j : R) * A i * B j * C (n + 1 - i - j)
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [one_head_hurwitzProd, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [A, B, C]
        ring
      · rw [Finset.sum_sigma']
    rw [hL, hR]
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      exact ⟨by omega, by omega⟩
    · rintro ⟨k₁, i₁⟩ hp₁ ⟨k₂, i₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      have h1 : i₁ = i₂ := congrArg Sigma.fst heq
      have h2 : k₁ - i₁ = k₂ - i₂ := by
        simpa [h1] using congrArg Sigma.snd heq
      have hk : k₁ = k₂ := by omega
      subst h1; subst hk; rfl
    · rintro ⟨i, j⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      refine ⟨⟨i + j, i⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]
        exact ⟨by omega, by omega⟩
      · simp
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      have hp_le : p.2 ≤ p.1 := Nat.lt_succ_iff.mp hp.2
      have hch : ((n + 1).choose p.1 : R) * (p.1.choose p.2 : R) =
          ((n + 1).choose p.2 : R) * ((n + 1 - p.2).choose (p.1 - p.2) : R) := by
        rw [← Nat.cast_mul, Nat.choose_mul hp_le, Nat.cast_mul]
      rw [hch, show n + 1 - p.1 = n + 1 - p.2 - (p.1 - p.2) by omega]

/-- Left unit law: $(0 \star a)_n = a_n$ for $n \ge 1$ (and $0$ at $n = 0$). -/
theorem hurwitzProd_zero_left (a : ℕ → R) (n : ℕ) :
    hurwitzProd 0 a n = if n = 0 then 0 else a n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero n), hurwitzProd_succ, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      rw [ite_eq_right hk0, Pi.zero_apply, mul_zero, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h

/-- Right unit law: $(a \star 0)_n = a_n$ for $n \ge 1$ (and $0$ at $n = 0$). -/
theorem hurwitzProd_zero_right (a : ℕ → R) (n : ℕ) :
    hurwitzProd a 0 n = if n = 0 then 0 else a n := by
  rw [hurwitzProd_comm, hurwitzProd_zero_left]

/-- Semiring homomorphism compatibility of `Combinatorics.hurwitzProd`. -/
theorem map_hurwitzProd {S : Type*} [CommSemiring S] (f : R →+* S) (a b : ℕ → R) (n : ℕ) :
    f (hurwitzProd a b n) = hurwitzProd (fun m ↦ f (a m)) (fun m ↦ f (b m)) n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [hurwitzProd_succ, hurwitzProd_succ, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_mul, map_natCast]
    by_cases hk : k = 0 <;> by_cases hnk : n + 1 - k = 0 <;> simp [hk, hnk]

end HurwitzProd

end Combinatorics

namespace PowerSeries

section HurwitzSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma coeff_one_add_expGenSeries (x : ℕ → R) (m : ℕ) :
    coeff m (1 + expGenSeries x) =
      algebraMap ℚ R ((m.factorial : ℚ)⁻¹) * (if m = 0 then 1 else x m) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [map_add, coeff_one, ite_eq_right (Nat.succ_ne_zero m), zero_add,
      coeff_expGenSeries_succ, ite_eq_right (Nat.succ_ne_zero m)]

private lemma inv_factorial_mul_choose_eq_inv_mul_inv {n k : ℕ} (hkn : k ≤ n) :
    (n.factorial : ℚ)⁻¹ * (n.choose k : ℚ) = (k.factorial : ℚ)⁻¹ * ((n - k).factorial : ℚ)⁻¹ := by
  have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  field_simp
  linarith

/-- Hurwitz product generating identity:
$(1 + E_a(X))(1 + E_b(X)) = 1 + E_{a \star b}(X)$. -/
theorem one_add_expGenSeries_mul (a b : ℕ → R) :
    (1 + expGenSeries a) * (1 + expGenSeries b) =
      1 + expGenSeries (Combinatorics.hurwitzProd a b) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_add, coeff_one,
      ite_eq_right (Nat.succ_ne_zero n), zero_add, coeff_expGenSeries_succ,
      Combinatorics.hurwitzProd_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [coeff_one_add_expGenSeries, coeff_one_add_expGenSeries]
    calc
      algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * (if k = 0 then 1 else a k) *
          (algebraMap ℚ R (((n + 1 - k).factorial : ℚ)⁻¹) *
            (if n + 1 - k = 0 then 1 else b (n + 1 - k)))
        = (algebraMap ℚ R ((k.factorial : ℚ)⁻¹) *
            algebraMap ℚ R (((n + 1 - k).factorial : ℚ)⁻¹)) *
            ((if k = 0 then 1 else a k) * (if n + 1 - k = 0 then 1 else b (n + 1 - k))) := by
            ring
      _ = (algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) * ((n + 1).choose k : R)) *
            ((if k = 0 then 1 else a k) * (if n + 1 - k = 0 then 1 else b (n + 1 - k))) := by
            rw [← map_mul, ← inv_factorial_mul_choose_eq_inv_mul_inv hkn, map_mul, map_natCast]
      _ = algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) *
            (((n + 1).choose k : R) * (if k = 0 then 1 else a k) *
              (if n + 1 - k = 0 then 1 else b (n + 1 - k))) := by ring

end HurwitzSeries

end PowerSeries

namespace Combinatorics

section HurwitzLog

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Logarithmic Bell polynomials map Hurwitz products to sums:
$\overline{B}_n(a \star b) = \overline{B}_n(a) + \overline{B}_n(b)$. -/
theorem logarithmicBellPoly_hurwitzProd (n : ℕ) (a b : ℕ → R) :
    logarithmicBellPoly n (hurwitzProd a b) =
      logarithmicBellPoly n a + logarithmicBellPoly n b := by
  have hlog :
      PowerSeries.logOf (1 + PowerSeries.expGenSeries (hurwitzProd a b)) =
        PowerSeries.logOf (1 + PowerSeries.expGenSeries a) +
          PowerSeries.logOf (1 + PowerSeries.expGenSeries b) := by
    rw [← PowerSeries.one_add_expGenSeries_mul,
      PowerSeries.logOf_mul (by simp) (by simp)]
  rw [PowerSeries.logOf_one_add_expGenSeries, PowerSeries.logOf_one_add_expGenSeries,
    PowerSeries.logOf_one_add_expGenSeries] at hlog
  have hcoeff := congrArg (PowerSeries.coeff n) hlog
  simp only [map_add, PowerSeries.coeff_logarithmicBellSeries] at hcoeff
  have hmul := congrArg (fun r : R ↦ (n.factorial : R) * r) hcoeff
  rw [mul_add, ← mul_assoc, mul_inv_factorial_cancel, one_mul, ← mul_assoc,
    mul_inv_factorial_cancel, one_mul, ← mul_assoc, mul_inv_factorial_cancel, one_mul] at hmul
  exact hmul

end HurwitzLog

end Combinatorics

/-! ### Binomial product series and divisor-sum logarithm -/

namespace PowerSeries

section BinomialProdSeries

variable {R : Type*} [CommRing R] [BinomialRing R]

/-- The finite binomial product series $\prod_{k=1}^{n} (1 + X^k)^{x_k}$ over a commutative
binomial ring $R$. -/
@[expose] noncomputable def binomialProdSeries (n : ℕ) (x : ℕ → R) : R⟦X⟧ :=
  ∏ k ∈ Finset.Icc 1 n, (binomialSeries R (x k)).subst (X ^ k)

/-- Definitional unfolding of `PowerSeries.binomialProdSeries`. -/
theorem binomialProdSeries_def (n : ℕ) (x : ℕ → R) :
    binomialProdSeries n x =
      ∏ k ∈ Finset.Icc 1 n, (binomialSeries R (x k)).subst (X ^ k) :=
  rfl

/-- Base evaluation $\prod_{k=1}^{0} (1 + X^k)^{x_k} = 1$. -/
@[simp, grind =]
theorem binomialProdSeries_zero (x : ℕ → R) : binomialProdSeries 0 x = 1 := by
  simp [binomialProdSeries_def]

/-- Successor recurrence for `PowerSeries.binomialProdSeries`:
$\prod_{k=1}^{n+1} (1 + X^k)^{x_k} = \bigl(\prod_{k=1}^{n} (1 + X^k)^{x_k}\bigr)
(1 + X^{n+1})^{x_{n+1}}$. -/
theorem binomialProdSeries_succ (n : ℕ) (x : ℕ → R) :
    binomialProdSeries (n + 1) x =
      binomialProdSeries n x * (binomialSeries R (x (n + 1))).subst (X ^ (n + 1)) := by
  rw [binomialProdSeries_def, Finset.prod_Icc_succ_top (Nat.succ_pos n)]
  rfl

/-- Constant term of `PowerSeries.binomialProdSeries` equals `1`. -/
@[simp]
theorem constantCoeff_binomialProdSeries (n : ℕ) (x : ℕ → R) :
    constantCoeff (binomialProdSeries n x) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [binomialProdSeries_succ, map_mul, ih, one_mul,
      constantCoeff_subst_X_pow (Nat.succ_ne_zero n) (binomialSeries R (x (n + 1)))]
    simp

/-- Support congruence: `PowerSeries.binomialProdSeries n x` depends only on
$x_1, \dots, x_n$. -/
theorem binomialProdSeries_congr {n : ℕ} {x y : ℕ → R}
    (h : ∀ k, 1 ≤ k → k ≤ n → x k = y k) :
    binomialProdSeries n x = binomialProdSeries n y := by
  rw [binomialProdSeries_def, binomialProdSeries_def]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [h k hk.1 hk.2]

private lemma coeff_mul_eq_left_of_coeff_eq_zero {S : Type*} [CommRing S] {f g : S⟦X⟧} {m : ℕ}
    (hg0 : constantCoeff g = 1) (hg : ∀ r, 1 ≤ r → r ≤ m → coeff r g = 0) :
    coeff m (f * g) = coeff m f := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Nat.sub_self, coeff_zero_eq_constantCoeff_apply, hg0, mul_one]
  have hzero : ∑ i ∈ Finset.range m, coeff i f * coeff (m - i) g = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have him : i < m := Finset.mem_range.mp hi
    rw [hg (m - i) (by omega) (by omega), mul_zero]
  rw [hzero, zero_add]

/-- Stabilization of coefficients: for $\ell \le m \le n$, $[X^\ell] \prod_{k=1}^n (1+X^k)^{x_k}$
equals $[X^\ell] \prod_{k=1}^m (1+X^k)^{x_k}$. -/
theorem coeff_binomialProdSeries_eq_of_le {n m ℓ : ℕ} (hℓm : ℓ ≤ m) (hmn : m ≤ n) (x : ℕ → R) :
    coeff ℓ (binomialProdSeries n x) = coeff ℓ (binomialProdSeries m x) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← add_assoc, binomialProdSeries_succ]
    refine (coeff_mul_eq_left_of_coeff_eq_zero ?_ ?_).trans ih
    · rw [constantCoeff_subst_X_pow (Nat.succ_ne_zero _) (binomialSeries R (x (m + d + 1)))]
      simp
    · intro r hr1 hrℓ
      rw [coeff_subst_X_pow (Nat.succ_ne_zero _) (binomialSeries R (x (m + d + 1))),
        ite_eq_right (Nat.not_dvd_of_pos_of_lt hr1 (by omega))]

/-- Sharp coefficient congruence: $[X^m] \prod_{k=1}^n (1 + X^k)^{x_k}$ depends only on
$x_1, \dots, x_{\min(n, m)}$. -/
theorem coeff_binomialProdSeries_congr {n m : ℕ} {x y : ℕ → R}
    (h : ∀ k, 1 ≤ k → k ≤ min n m → x k = y k) :
    coeff m (binomialProdSeries n x) = coeff m (binomialProdSeries n y) := by
  rcases le_or_gt m n with hmn | hnm
  · rw [coeff_binomialProdSeries_eq_of_le le_rfl hmn,
      coeff_binomialProdSeries_eq_of_le le_rfl hmn,
      binomialProdSeries_congr fun k hk1 hkm ↦ h k hk1 (le_min (hkm.trans hmn) hkm)]
  · rw [binomialProdSeries_congr fun k hk1 hkn ↦ h k hk1 (le_min hkn (hkn.trans hnm.le))]

/-- Triangular coordinate formula: for $1 \le \ell \le n$,
$[X^\ell] \prod_{k=1}^n (1 + X^k)^{x_k} =
x_\ell + [X^\ell] \prod_{k=1}^{\ell - 1} (1 + X^k)^{x_k}$. -/
theorem coeff_binomialProdSeries_succ {n ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ n) (x : ℕ → R) :
    coeff ℓ (binomialProdSeries n x) = x ℓ + coeff ℓ (binomialProdSeries (ℓ - 1) x) := by
  rw [coeff_binomialProdSeries_eq_of_le le_rfl hℓ]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1
  rw [Nat.add_sub_cancel, binomialProdSeries_succ, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.sub_self,
    Finset.sum_range_succ']
  simp only [Nat.sub_zero, coeff_zero_eq_constantCoeff_apply, constantCoeff_binomialProdSeries,
    one_mul, constantCoeff_subst_X_pow (Nat.succ_ne_zero k) (binomialSeries R (x (k + 1))),
    binomialSeries_constantCoeff, Algebra.algebraMap_self, RingHom.id_apply, mul_one]
  have hfirst :
      coeff (k + 1) ((binomialSeries R (x (k + 1))).subst (X ^ (k + 1))) = x (k + 1) := by
    rw [coeff_subst_X_pow (Nat.succ_ne_zero k) (binomialSeries R (x (k + 1))),
      ite_eq_left (dvd_refl _), Nat.div_self (Nat.succ_pos k)]
    simp
  have hmid :
      ∑ j ∈ Finset.range k,
          coeff (j + 1) (binomialProdSeries k x) *
            coeff (k + 1 - (j + 1)) ((binomialSeries R (x (k + 1))).subst (X ^ (k + 1))) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    rw [coeff_subst_X_pow (Nat.succ_ne_zero k) (binomialSeries R (x (k + 1))),
      ite_eq_right (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)), mul_zero]
  rw [hfirst, hmid, zero_add]

/-- Exponent additivity for `PowerSeries.binomialProdSeries`:
$\prod_{k=1}^n (1 + X^k)^{x_k + y_k} =
\bigl(\prod_{k=1}^n (1 + X^k)^{x_k}\bigr) \bigl(\prod_{k=1}^n (1 + X^k)^{y_k}\bigr)$. -/
theorem binomialProdSeries_add (n : ℕ) (x y : ℕ → R) :
    binomialProdSeries n (fun k ↦ x k + y k) =
      binomialProdSeries n x * binomialProdSeries n y := by
  simp only [binomialProdSeries_def, binomialSeries_add]
  have hsub :
      ∏ k ∈ Finset.Icc 1 n,
          (binomialSeries R (x k) * binomialSeries R (y k)).subst (X ^ k : R⟦X⟧) =
        ∏ k ∈ Finset.Icc 1 n,
          ((binomialSeries R (x k)).subst (X ^ k : R⟦X⟧) *
            (binomialSeries R (y k)).subst (X ^ k : R⟦X⟧)) := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hk).1
    exact subst_mul (HasSubst.X_pow hk0 (R := R)) _ _
  rw [hsub, Finset.prod_mul_distrib]

section BinomialProdLog

variable [Algebra ℚ R]

/-- Formal logarithm of `PowerSeries.binomialProdSeries`:
$\log \prod_{k=1}^n (1 + X^k)^{x_k} = \sum_{k=1}^n x_k \log(1 + X^k)$. -/
theorem logOf_binomialProdSeries (n : ℕ) (x : ℕ → R) :
    logOf (binomialProdSeries n x) = ∑ k ∈ Finset.Icc 1 n, C (x k) * (log R).subst (X ^ k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsubst_const :
        constantCoeff ((binomialSeries R (x (n + 1))).subst (X ^ (n + 1) : R⟦X⟧)) = 1 := by
      rw [constantCoeff_subst_X_pow (Nat.add_one_ne_zero n) (binomialSeries R (x (n + 1)))]
      simp
    have hlog_factor :
        logOf ((binomialSeries R (x (n + 1))).subst (X ^ (n + 1) : R⟦X⟧)) =
          C (x (n + 1)) * (log R).subst (X ^ (n + 1) : R⟦X⟧) := by
      have hsub_mul : HasSubst (C (x (n + 1)) * log R) := HasSubst.log.mul_right
      have hsub_pow : HasSubst (X ^ (n + 1) : R⟦X⟧) := HasSubst.X_pow (Nat.add_one_ne_zero n)
      have hconst0 :
          constantCoeff (C (x (n + 1)) * (log R).subst (X ^ (n + 1) : R⟦X⟧)) = 0 := by
        rw [map_mul, constantCoeff_subst_X_pow (Nat.add_one_ne_zero n) (log R)]
        simp
      have hmul_eq :
          (C (x (n + 1)) * log R).subst (X ^ (n + 1) : R⟦X⟧) =
            C (x (n + 1)) * (log R).subst (X ^ (n + 1) : R⟦X⟧) := by
        rw [subst_mul hsub_pow, subst_C]
        rfl
      rw [← subst_exp_C_mul_log (x (n + 1)), subst_comp_subst_apply hsub_mul hsub_pow, hmul_eq,
        logOf_subst_exp hconst0]
    rw [binomialProdSeries_succ n x,
      logOf_mul (constantCoeff_binomialProdSeries n x) hsubst_const,
      ih, hlog_factor, Finset.sum_Icc_succ_top (Nat.succ_pos n)]

/-- Divisor-sum formula for the coefficients of $\log \prod_{k=1}^n (1 + X^k)^{x_k}$ at every
positive degree $\ell \ge 1$. -/
theorem coeff_logOf_binomialProdSeries {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : ℕ → R) :
    coeff ℓ (logOf (binomialProdSeries n x)) =
      algebraMap ℚ R ((ℓ : ℚ)⁻¹) *
        ∑ d ∈ (Finset.Icc 1 n).filter (· ∣ ℓ), (-1 : R) ^ (ℓ / d + 1) * (d : R) * x d := by
  rw [logOf_binomialProdSeries, map_sum, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hd0 : d ≠ 0 := Nat.ne_of_gt hd1
  rw [coeff_C_mul, coeff_subst_X_pow hd0 (log R)]
  by_cases hdvd : d ∣ ℓ
  · rw [ite_eq_left hdvd, Algebra.algebraMap_self, RingHom.id_apply]
    have hq_div : ((ℓ / d : ℕ) : ℚ) = (ℓ : ℚ) / (d : ℚ) := by
      rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr hd0)]
    have hdiv_pos : 0 < ℓ / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega)
    have hℓ0 : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdq0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
    have hq : (-1 : ℚ) ^ (ℓ / d + 1) / ((ℓ / d : ℕ) : ℚ) =
        (ℓ : ℚ)⁻¹ * ((-1 : ℚ) ^ (ℓ / d + 1) * (d : ℚ)) := by
      rw [hq_div]
      field_simp
    rw [coeff_log, ite_eq_right (Nat.ne_of_gt hdiv_pos), hq, map_mul, map_mul, map_pow,
      map_neg, map_one, map_natCast, ite_eq_left hdvd]
    ring
  · rw [ite_eq_right hdvd, ite_eq_right hdvd, mul_zero]

end BinomialProdLog

end BinomialProdSeries

end PowerSeries

namespace Combinatorics

section LogarithmicBellBinomialProd

variable {R : Type*} [CommRing R] [Algebra ℚ R] [BinomialRing R]

/-- Divisor-sum evaluation of the logarithmic Bell polynomials on the factorial-rescaled
coefficients of `PowerSeries.binomialProdSeries`: for $\ell \le n$,
$\overline{B}_\ell\bigl((m!\, [X^m] \prod_{k=1}^n (1 + X^k)^{x_k})_{m \ge 1}\bigr) =
(\ell - 1)! \sum_{d \mid \ell} (-1)^{\ell / d + 1} d\, x_d$ for $\ell \ge 1$ (and $0$ at
$\ell = 0$). -/
theorem logarithmicBellPoly_binomialProdSeries {n ℓ : ℕ} (hℓn : ℓ ≤ n) (x : ℕ → R) :
    logarithmicBellPoly ℓ
        (fun m ↦ (m.factorial : R) * PowerSeries.coeff m (PowerSeries.binomialProdSeries n x)) =
      if ℓ = 0 then 0
      else
        ((ℓ - 1).factorial : R) *
          ∑ d ∈ (Finset.Icc 1 ℓ).filter (· ∣ ℓ), (-1 : R) ^ (ℓ / d + 1) * (d : R) * x d := by
  cases ℓ with
  | zero => simp
  | succ ℓ =>
    have h1 : 1 ≤ ℓ + 1 := Nat.succ_pos ℓ
    have hgen :
        1 + PowerSeries.expGenSeries
            (fun m ↦ (m.factorial : R) * PowerSeries.coeff m (PowerSeries.binomialProdSeries n x)) =
          PowerSeries.binomialProdSeries n x := by
      ext m
      cases m with
      | zero => simp
      | succ m =>
        rw [map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m), zero_add,
          PowerSeries.coeff_expGenSeries_succ, ← mul_assoc, ← map_natCast (algebraMap ℚ R),
          ← map_mul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))), map_one,
          one_mul]
    have hcoeff := congrArg (PowerSeries.coeff (ℓ + 1) ∘ PowerSeries.logOf) hgen
    dsimp only [Function.comp_apply] at hcoeff
    rw [PowerSeries.coeff_logOf_one_add_expGenSeries,
      PowerSeries.coeff_logOf_binomialProdSeries h1 x] at hcoeff
    have hmul := congrArg (fun r : R ↦ ((ℓ + 1).factorial : R) * r) hcoeff
    rw [← mul_assoc, mul_inv_factorial_cancel, one_mul, ← mul_assoc] at hmul
    have hfac_cancel :
        ((ℓ + 1).factorial : R) * algebraMap ℚ R (((ℓ + 1 : ℕ) : ℚ)⁻¹) = (ℓ.factorial : R) := by
      have hq : ((ℓ + 1).factorial : ℚ) * ((ℓ + 1 : ℕ) : ℚ)⁻¹ = (ℓ.factorial : ℚ) := by
        rw [Nat.factorial_succ]
        push_cast
        field_simp
      rw [show ((ℓ + 1).factorial : R) = algebraMap ℚ R ((ℓ + 1).factorial : ℚ) by simp,
        ← map_mul, hq, map_natCast]
    have hfilter :
        (Finset.Icc 1 n).filter (· ∣ ℓ + 1) = (Finset.Icc 1 (ℓ + 1)).filter (· ∣ ℓ + 1) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨⟨hd1, _⟩, hdvd⟩ ↦ ⟨⟨hd1, Nat.le_of_dvd h1 hdvd⟩, hdvd⟩,
        fun ⟨⟨hd1, hdℓ⟩, hdvd⟩ ↦ ⟨⟨hd1, hdℓ.trans hℓn⟩, hdvd⟩⟩
    rw [hmul, hfac_cancel, hfilter, ite_eq_right (Nat.succ_ne_zero ℓ), Nat.add_sub_cancel]

/-- Divisor-finset form of `Combinatorics.logarithmicBellPoly_binomialProdSeries` using
`Nat.divisors` for $1 \le \ell \le n$. -/
theorem logarithmicBellPoly_binomialProdSeries_of_pos {n ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n)
    (x : ℕ → R) :
    logarithmicBellPoly ℓ
        (fun m ↦ (m.factorial : R) * PowerSeries.coeff m (PowerSeries.binomialProdSeries n x)) =
      ((ℓ - 1).factorial : R) *
        ∑ d ∈ ℓ.divisors, (-1 : R) ^ (ℓ / d + 1) * (d : R) * x d := by
  rw [logarithmicBellPoly_binomialProdSeries hℓn x, ite_eq_right (Nat.ne_of_gt h1)]
  refine congrArg
    (fun S ↦ ((ℓ - 1).factorial : R) * ∑ d ∈ S, (-1 : R) ^ (ℓ / d + 1) * (d : R) * x d) ?_
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  exact ⟨fun ⟨⟨_, _⟩, hd⟩ ↦ ⟨hd, Nat.ne_of_gt h1⟩,
    fun ⟨hd, hℓ0⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hℓ0),
      Nat.le_of_dvd (Nat.pos_of_ne_zero hℓ0) hd⟩, hd⟩⟩

end LogarithmicBellBinomialProd

end Combinatorics

/-! ### Non-vacuity and separation witness -/

namespace Combinatorics

private lemma binomialProdSeries_witness_coeffs (b : ℕ → ℚ) :
    PowerSeries.coeff 1 (PowerSeries.binomialProdSeries 3 b) = b 1 ∧
      PowerSeries.coeff 2 (PowerSeries.binomialProdSeries 3 b) =
        b 2 + Ring.choose (b 1) 2 ∧
      PowerSeries.coeff 3 (PowerSeries.binomialProdSeries 3 b) =
        b 3 + b 1 * b 2 + Ring.choose (b 1) 3 := by
  have h1 : PowerSeries.coeff 1 (PowerSeries.binomialProdSeries 3 b) = b 1 := by
    rw [PowerSeries.coeff_binomialProdSeries_succ le_rfl (by decide : 1 ≤ 3)]
    simp
  have h2 : PowerSeries.coeff 2 (PowerSeries.binomialProdSeries 3 b) =
      b 2 + Ring.choose (b 1) 2 := by
    rw [PowerSeries.coeff_binomialProdSeries_succ (by decide : 1 ≤ 2) (by decide : 2 ≤ 3),
      PowerSeries.binomialProdSeries_def, Finset.Icc_self, Finset.prod_singleton,
      PowerSeries.coeff_subst_X_pow (by decide : 1 ≠ 0)]
    simp
  have h3 : PowerSeries.coeff 3 (PowerSeries.binomialProdSeries 3 b) =
      b 3 + b 1 * b 2 + Ring.choose (b 1) 3 := by
    rw [PowerSeries.coeff_binomialProdSeries_succ (by decide : 1 ≤ 3) le_rfl,
      PowerSeries.binomialProdSeries_def, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.prod_pair (by decide), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [PowerSeries.coeff_subst_X_pow]
    ring
  exact ⟨h1, h2, h3⟩

/-- Non-vacuity and separation witness on `ℚ`: verifies concrete evaluations of
`Combinatorics.logarithmicBellPoly` at degrees $1 \dots 4$ on $a_m = m$, mutual compositional
inversion with `Combinatorics.completeBellPoly`, Hurwitz-product additivity separating $a_m = m$
from $b_m = 2 m$, and triangular coordinates plus the divisor-sum logarithmic Bell evaluation on
`PowerSeries.binomialProdSeries 3 b` at degrees $1 \dots 3$. -/
theorem exists_logarithmicBell_witness :
    Nontrivial ℚ ∧
      let a : ℕ → ℚ := fun m ↦ (m : ℚ)
      let b : ℕ → ℚ := fun m ↦ 2 * (m : ℚ)
      let c : ℕ → ℚ :=
        fun m ↦ (m.factorial : ℚ) * PowerSeries.coeff m (PowerSeries.binomialProdSeries 3 b)
      logarithmicBellPoly 1 a = 1 ∧
        logarithmicBellPoly 2 a = 1 ∧
        logarithmicBellPoly 3 a = -1 ∧
        logarithmicBellPoly 4 a = -2 ∧
        completeBellPoly 3 (fun m ↦ logarithmicBellPoly m a) = 3 ∧
        logarithmicBellPoly 3 (fun m ↦ completeBellPoly m a) = 3 ∧
        logarithmicBellPoly 3 b = -2 ∧
        logarithmicBellPoly 3 (hurwitzProd a b) = -3 ∧
        PowerSeries.coeff 1 (PowerSeries.binomialProdSeries 3 b) = 2 ∧
        PowerSeries.coeff 2 (PowerSeries.binomialProdSeries 3 b) = 5 ∧
        PowerSeries.coeff 3 (PowerSeries.binomialProdSeries 3 b) = 14 ∧
        logarithmicBellPoly 1 c = 2 ∧
        logarithmicBellPoly 2 c = 6 ∧
        logarithmicBellPoly 3 c = 40 := by
  refine ⟨inferInstance, ?_⟩
  dsimp only
  let a : ℕ → ℚ := fun m ↦ (m : ℚ)
  let b : ℕ → ℚ := fun m ↦ 2 * (m : ℚ)
  let c : ℕ → ℚ :=
    fun m ↦ (m.factorial : ℚ) * PowerSeries.coeff m (PowerSeries.binomialProdSeries 3 b)
  have ha1 : logarithmicBellPoly 1 a = 1 := by
    rw [logarithmicBellPoly_one]; simp [a]
  have ha2 : logarithmicBellPoly 2 a = 1 := by
    rw [logarithmicBellPoly_two]; simp [a]; norm_num
  have ha3 : logarithmicBellPoly 3 a = -1 := by
    rw [logarithmicBellPoly_three]; simp [a]; norm_num
  have ha4 : logarithmicBellPoly 4 a = -2 := by
    rw [logarithmicBellPoly_four]; simp [a]; norm_num
  have hcomp1 : completeBellPoly 3 (fun m ↦ logarithmicBellPoly m a) = 3 := by
    rw [completeBellPoly_comp_logarithmicBellPoly]; simp [a]
  have hcomp2 : logarithmicBellPoly 3 (fun m ↦ completeBellPoly m a) = 3 := by
    rw [logarithmicBellPoly_comp_completeBellPoly]; simp [a]
  have hb3 : logarithmicBellPoly 3 b = -2 := by
    rw [logarithmicBellPoly_three]; simp [b]; norm_num
  have hhur : logarithmicBellPoly 3 (hurwitzProd a b) = -3 := by
    rw [logarithmicBellPoly_hurwitzProd, ha3, hb3]; norm_num
  obtain ⟨hc1_raw, hc2_raw, hc3_raw⟩ := binomialProdSeries_witness_coeffs b
  have hch2 : Ring.choose (b 1) 2 = 1 := by
    rw [show b 1 = ((2 : ℕ) : ℚ) by simp [b], Ring.choose_natCast]
    norm_num
  have hch3 : Ring.choose (b 1) 3 = 0 := by
    rw [show b 1 = ((2 : ℕ) : ℚ) by simp [b], Ring.choose_natCast]
    norm_num
  have hcoeff1 : PowerSeries.coeff 1 (PowerSeries.binomialProdSeries 3 b) = 2 := by
    rw [hc1_raw]; simp [b]
  have hcoeff2 : PowerSeries.coeff 2 (PowerSeries.binomialProdSeries 3 b) = 5 := by
    rw [hc2_raw, hch2]; simp [b]; norm_num
  have hcoeff3 : PowerSeries.coeff 3 (PowerSeries.binomialProdSeries 3 b) = 14 := by
    rw [hc3_raw, hch3]; simp [b]; norm_num
  have hdiv1 : logarithmicBellPoly 1 c = 2 := by
    rw [logarithmicBellPoly_binomialProdSeries_of_pos (by decide) (by decide) b]
    rw [show (1 : ℕ).divisors = {1} by decide, Finset.sum_singleton]
    norm_num [Nat.factorial, b]
  have hdiv2 : logarithmicBellPoly 2 c = 6 := by
    rw [logarithmicBellPoly_binomialProdSeries_of_pos (by decide) (by decide) b]
    rw [show (2 : ℕ).divisors = {1, 2} by decide, Finset.sum_pair (by decide)]
    norm_num [Nat.factorial, b]
  have hdiv3 : logarithmicBellPoly 3 c = 40 := by
    rw [logarithmicBellPoly_binomialProdSeries_of_pos (by decide) (by decide) b]
    rw [show (3 : ℕ).divisors = {1, 3} by decide, Finset.sum_pair (by decide)]
    norm_num [Nat.factorial, b]
  exact ⟨ha1, ha2, ha3, ha4, hcomp1, hcomp2, hb3, hhur,
    hcoeff1, hcoeff2, hcoeff3, hdiv1, hdiv2, hdiv3⟩

end Combinatorics

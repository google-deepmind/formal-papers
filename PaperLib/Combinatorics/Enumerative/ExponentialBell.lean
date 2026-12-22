module

public import PaperLib.Combinatorics.Enumerative.BellPolynomial
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.RingTheory.PowerSeries.Log.Basic
public import TauCeti.RingTheory.PowerSeries.Log.Eval
public import TauCeti.RingTheory.PowerSeries.Log.PiTopology

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Incomplete and Complete Exponential Bell Polynomials and Power Series Inversion

This module develops incomplete exponential Bell polynomials $B_{n, k}(x)$, complete exponential
Bell polynomials $B_n(x)$, Touchard polynomials $T_n(x)$, formal exponential generating series
$E_x(X) = \sum_{n \ge 1} \frac{x_n}{n!} X^n$, multinomial-partition expansions, exponential
composition $\exp(E_x(X)) = \sum_{n \ge 0} \frac{B_n(x)}{n!} X^n$ and its formal logarithm
inversion, and the reciprocal series $(1 + E_x(X))^{-1}$ over arbitrary semirings, commutative
semirings, and commutative $\mathbb{Q}$-algebras.

## Main declarations

- `Combinatorics.incompleteBellPoly`, `Combinatorics.incompleteBellPoly_eq_match`,
  `Combinatorics.incompleteBellPoly_succ_succ`, `Combinatorics.incompleteBellPoly_congr_sub`,
  `Combinatorics.incompleteBellPoly_const_one`, `Combinatorics.incompleteBellPoly_def`:
  incomplete Bell polynomials over commutative semirings, binomial recurrence, sharp support
  `x 1 .. x (n - k + 1)`, Stirling evaluation, and factorial bridge to `ordBellPoly`.
- `PowerSeries.expGenSeries`, `PowerSeries.coeff_expGenSeries`, `PowerSeries.expGenSeries_congr`,
  `PowerSeries.expGenSeries_add`, `PowerSeries.rescale_expGenSeries`,
  `PowerSeries.hasSubst_expGenSeries`, `PowerSeries.inv_factorial_smul_expGenSeries_pow`,
  `PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow`: formal exponential generating series
  and power generating identity.
- `Combinatorics.incompleteBellPoly_eq_sum_piAntidiag`,
  `Combinatorics.incompleteBellPoly_eq_sum_piAntidiag_Icc`,
  `Combinatorics.incompleteBellPoly_eq_sum_fin`: multinomial-partition expansions.
- `Combinatorics.completeBellPoly`, `Combinatorics.completeBellPoly_smul_pow`,
  `Combinatorics.completeBellPoly_add`, `Combinatorics.completeBellPoly_const_one_eq_bell`,
  `Combinatorics.completeBellPoly_const_one`, `Combinatorics.completeBellPoly_def`,
  `Combinatorics.completeBellPoly_succ`, `Combinatorics.completeBellPoly_four`,
  `Combinatorics.completeBellPoly_five`, `Combinatorics.completeBellPoly_eq_sum_fin`,
  `PowerSeries.completeBellSeries`, `PowerSeries.rescale_completeBellSeries`,
  `PowerSeries.subst_exp_expGenSeries_eq_completeBellSeries`,
  `PowerSeries.logOf_completeBellSeries`,
  `PowerSeries.factorial_mul_coeff_subst_exp_expGenSeries`, `Combinatorics.touchardBellPoly`,
  `Combinatorics.completeBellPoly_const_eq_touchardBellPoly`: recursive semiring theory of
  complete Bell polynomials, binomial convolution, Bell numbers, low-degree evaluations, formal
  Faà di Bruno exponential composition and logarithmic inversion, and Touchard specialization.
- `PowerSeries.invOfUnit_one_add_expGenSeries_eq`,
  `PowerSeries.coeff_invOfUnit_one_add_expGenSeries`: reciprocal Bell expansion.

## References

- E. T. Bell, *Exponential polynomials*, Ann. of Math. **35** (1934), no. 2, 258–277.
- L. Comtet, *Advanced Combinatorics*, Reidel, Dordrecht, 1974.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge Univ. Press, 1999.
- G.-C. Rota, *The number of partitions of a set*, Amer. Math. Monthly **71** (1964), no. 5,
  498–504.
- D. Cvijović, *New identities for the partial Bell polynomials*, Appl. Math. Lett. **24** (2011),
  1544–1547.
-/

public section

open Finset

/-! ### Incomplete exponential Bell polynomials -/

namespace Combinatorics

section IncompleteBell

variable {R : Type*} [CommSemiring R]

/-- The incomplete (exponential partial) Bell polynomial $B_{n, k}(x_1, x_2, \dots)$ over any
commutative semiring $R$, defined recursively by $B_{0, 0}(x) = 1$,
$B_{n + 1, 0}(x) = B_{0, k + 1}(x) = 0$, and
$B_{n + 1, k + 1}(x) = \sum_{j = 0}^{n} \binom{n}{j} x_{j + 1} B_{n - j, k}(x)$. -/
@[expose] def incompleteBellPoly : ℕ → ℕ → (ℕ → R) → R
  | 0, 0, _ => 1
  | _ + 1, 0, _ => 0
  | 0, _ + 1, _ => 0
  | n + 1, k + 1, x =>
    ∑ j ∈ Finset.range (n + 1), (n.choose j : R) * x (j + 1) * incompleteBellPoly (n - j) k x

/-- Definitional pattern-matching unfolding of `Combinatorics.incompleteBellPoly`. -/
theorem incompleteBellPoly_eq_match (n k : ℕ) (x : ℕ → R) :
    incompleteBellPoly n k x =
      match n, k with
      | 0, 0 => 1
      | _ + 1, 0 => 0
      | 0, _ + 1 => 0
      | m + 1, l + 1 =>
        ∑ j ∈ Finset.range (m + 1),
          (m.choose j : R) * x (j + 1) * incompleteBellPoly (m - j) l x := by
  cases n <;> cases k <;> rfl

/-- Base evaluation $B_{0, 0}(x) = 1$. -/
theorem incompleteBellPoly_zero_zero (x : ℕ → R) : incompleteBellPoly 0 0 x = 1 := rfl

/-- Boundary vanishing $B_{n + 1, 0}(x) = 0$. -/
@[simp, grind =]
theorem incompleteBellPoly_succ_zero (n : ℕ) (x : ℕ → R) :
    incompleteBellPoly (n + 1) 0 x = 0 := rfl

/-- Boundary vanishing $B_{0, k + 1}(x) = 0$. -/
@[simp, grind =]
theorem incompleteBellPoly_zero_succ (k : ℕ) (x : ℕ → R) :
    incompleteBellPoly 0 (k + 1) x = 0 := rfl

/-- Binomial triangular recurrence for incomplete Bell polynomials:
$B_{n + 1, k + 1}(x) = \sum_{j = 0}^{n} \binom{n}{j} x_{j + 1} B_{n - j, k}(x)$. -/
theorem incompleteBellPoly_succ_succ (n k : ℕ) (x : ℕ → R) :
    incompleteBellPoly (n + 1) (k + 1) x =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : R) * x (j + 1) * incompleteBellPoly (n - j) k x := rfl

/-- Vanishing above the diagonal: $B_{n, k}(x) = 0$ whenever $n < k$. -/
theorem incompleteBellPoly_eq_zero_of_lt {n k : ℕ} (h : n < k) (x : ℕ → R) :
    incompleteBellPoly n k x = 0 := by
  induction k generalizing n with
  | zero => exact absurd h (Nat.not_lt_zero n)
  | succ k ih =>
    cases n with
    | zero => exact incompleteBellPoly_zero_succ k x
    | succ n =>
      rw [incompleteBellPoly_succ_succ]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [ih (by omega), mul_zero]

/-- Diagonal evaluation $B_{n, n}(x) = x_1^n$. -/
@[simp, grind =]
theorem incompleteBellPoly_self (n : ℕ) (x : ℕ → R) : incompleteBellPoly n n x = x 1 ^ n := by
  induction n with
  | zero => rw [incompleteBellPoly_zero_zero, pow_zero]
  | succ n ih =>
    rw [incompleteBellPoly_succ_succ, Finset.sum_eq_single 0]
    · simp [ih, pow_succ']
    · intro j hj _
      rw [Finset.mem_range] at hj
      rw [incompleteBellPoly_eq_zero_of_lt (by omega), mul_zero]
    · exact fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0

/-- First-column evaluation: $B_{n, 1}(x) = x_n$ for $n \ge 1$. -/
theorem incompleteBellPoly_one {n : ℕ} (hn : 1 ≤ n) (x : ℕ → R) :
    incompleteBellPoly n 1 x = x n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [incompleteBellPoly_succ_succ, Finset.sum_eq_single m]
  · simp
  · intro j hj _
    rw [Finset.mem_range] at hj
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m - j by omega)
    rw [hr, incompleteBellPoly_succ_zero, mul_zero]
  · exact fun hm ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm

/-- Sharp active-variable support: for $1 \le k \le n$, $B_{n, k}(x)$ depends only on
$x_1, \dots, x_{n - k + 1}$. -/
theorem incompleteBellPoly_congr_sub {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {x y : ℕ → R}
    (h : ∀ m, 1 ≤ m → m ≤ n - k + 1 → x m = y m) :
    incompleteBellPoly n k x = incompleteBellPoly n k y := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction k' generalizing n with
  | zero =>
    rw [zero_add, incompleteBellPoly_one hkn, incompleteBellPoly_one hkn]
    exact h n hkn (by omega)
  | succ k' ih =>
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    rw [incompleteBellPoly_succ_succ, incompleteBellPoly_succ_succ]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    by_cases hlt : n' - j < k' + 1
    · rw [incompleteBellPoly_eq_zero_of_lt hlt, incompleteBellPoly_eq_zero_of_lt hlt,
        mul_zero, mul_zero]
    · have hle : k' + 1 ≤ n' - j := Nat.le_of_not_lt hlt
      rw [h (j + 1) (Nat.succ_pos j) (by omega),
        ih hle fun m hm1 hm2 ↦ h m hm1 (by omega)]

/-- Support congruence: $B_{n, k}(x)$ depends only on $x_1, \dots, x_n$. -/
theorem incompleteBellPoly_congr {n k : ℕ} {x y : ℕ → R}
    (h : ∀ m, 1 ≤ m → m ≤ n → x m = y m) :
    incompleteBellPoly n k x = incompleteBellPoly n k y := by
  rcases k with _ | k
  · cases n <;> rfl
  · rcases lt_or_ge n (k + 1) with hlt | hle
    · rw [incompleteBellPoly_eq_zero_of_lt hlt, incompleteBellPoly_eq_zero_of_lt hlt]
    · exact incompleteBellPoly_congr_sub (Nat.succ_pos k) hle
        fun m hm1 hm2 ↦ h m hm1 (by omega)

/-- Ring homomorphism compatibility of `Combinatorics.incompleteBellPoly`. -/
theorem map_incompleteBellPoly {S : Type*} [CommSemiring S]
    (f : R →+* S) (n k : ℕ) (x : ℕ → R) :
    f (incompleteBellPoly n k x) = incompleteBellPoly n k (fun m ↦ f (x m)) := by
  induction k generalizing n with
  | zero => cases n <;> simp
  | succ k ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [incompleteBellPoly_succ_succ, incompleteBellPoly_succ_succ, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [ih]

/-- Homogeneity in the variable sequence: $B_{n, k}(c x) = c^k B_{n, k}(x)$. -/
theorem incompleteBellPoly_smul (n k : ℕ) (c : R) (x : ℕ → R) :
    incompleteBellPoly n k (fun m ↦ c * x m) = c ^ k * incompleteBellPoly n k x := by
  induction k generalizing n with
  | zero => cases n <;> simp
  | succ k ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [incompleteBellPoly_succ_succ, incompleteBellPoly_succ_succ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [ih, pow_succ']; ring

/-- Weight homogeneity: $B_{n, k}(r^m x_m) = r^n B_{n, k}(x)$. -/
theorem incompleteBellPoly_pow_mul (n k : ℕ) (r : R) (x : ℕ → R) :
    incompleteBellPoly n k (fun m ↦ r ^ m * x m) = r ^ n * incompleteBellPoly n k x := by
  induction k generalizing n with
  | zero => cases n <;> simp
  | succ k ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [incompleteBellPoly_succ_succ, incompleteBellPoly_succ_succ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hjle : j ≤ n := Nat.lt_succ_iff.mp hj
      rw [ih]
      have hpow : r ^ (j + 1) * r ^ (n - j) = r ^ (n + 1) := by
        rw [← pow_add, show j + 1 + (n - j) = n + 1 by omega]
      calc
        (n.choose j : R) * (r ^ (j + 1) * x (j + 1)) *
            (r ^ (n - j) * incompleteBellPoly (n - j) k x)
          = (r ^ (j + 1) * r ^ (n - j)) *
              ((n.choose j : R) * x (j + 1) * incompleteBellPoly (n - j) k x) := by ring
        _ = r ^ (n + 1) * ((n.choose j : R) * x (j + 1) * incompleteBellPoly (n - j) k x) := by
            rw [hpow]

/-- Concrete evaluation $B_{2, 1}(x) = x_2$. -/
theorem incompleteBellPoly_two_one (x : ℕ → R) : incompleteBellPoly 2 1 x = x 2 :=
  incompleteBellPoly_one (by decide) x

/-- Concrete evaluation $B_{2, 2}(x) = x_1^2$. -/
theorem incompleteBellPoly_two_two (x : ℕ → R) : incompleteBellPoly 2 2 x = x 1 ^ 2 :=
  incompleteBellPoly_self 2 x

/-- Concrete evaluation $B_{3, 1}(x) = x_3$. -/
theorem incompleteBellPoly_three_one (x : ℕ → R) : incompleteBellPoly 3 1 x = x 3 :=
  incompleteBellPoly_one (by decide) x

/-- Concrete evaluation $B_{3, 2}(x) = 3 x_1 x_2$. -/
theorem incompleteBellPoly_three_two (x : ℕ → R) :
    incompleteBellPoly 3 2 x = 3 * x 1 * x 2 := by
  rw [incompleteBellPoly_succ_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 by rfl,
    incompleteBellPoly_one (by decide : 1 ≤ 2), incompleteBellPoly_self,
    incompleteBellPoly_zero_succ]
  simp only [show (2 : ℕ).choose 0 = 1 by decide, show (2 : ℕ).choose 1 = 2 by decide,
    Nat.cast_one, Nat.cast_ofNat, mul_zero, add_zero]
  ring

/-- Concrete evaluation $B_{3, 3}(x) = x_1^3$. -/
theorem incompleteBellPoly_three_three (x : ℕ → R) : incompleteBellPoly 3 3 x = x 1 ^ 3 :=
  incompleteBellPoly_self 3 x

end IncompleteBell

section OrdBellBridge

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Factorial bridge between `Combinatorics.incompleteBellPoly` and `ordBellPoly` over a
commutative $\mathbb{Q}$-algebra $R$:
$B_{n, k}(x) = \frac{n!}{k!} \widehat{B}_{n, k}(x_1 / 1!, x_2 / 2!, \dots)$. -/
theorem incompleteBellPoly_def (n k : ℕ) (x : ℕ → R) :
    incompleteBellPoly n k x =
      algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
        ordBellPoly n k (fun m ↦ algebraMap ℚ R ((m.factorial : ℚ)⁻¹) * x m) := by
  let y : ℕ → R := fun m ↦ algebraMap ℚ R ((m.factorial : ℚ)⁻¹) * x m
  change incompleteBellPoly n k x =
    algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) * ordBellPoly n k y
  induction k generalizing n with
  | zero => cases n <;> simp
  | succ k ih =>
    cases n with
    | zero => simp
    | succ n =>
      let f : PowerSeries R := PowerSeries.mk fun m ↦ if m = 0 then 0 else y m
      have hf0 : PowerSeries.constantCoeff f = 0 := by simp [f]
      have hpow : ∀ m r, PowerSeries.coeff m (f ^ r) = ordBellPoly m r y := fun m r ↦ by
        rw [PowerSeries.coeff_pow_of_constantCoeff_eq_zero hf0]
        exact ordBellPoly_congr fun j hj1 _ ↦ by simp [f, Nat.ne_of_gt hj1]
      have hd := congrArg (PowerSeries.coeff n) (PowerSeries.derivative_pow f (k + 1))
      rw [Nat.add_sub_cancel, PowerSeries.coeff_derivative, hpow (n + 1) (k + 1),
        ← Nat.cast_add_one] at hd
      have hd_rhs : PowerSeries.coeff n (((k + 1 : ℕ) : PowerSeries R) * f ^ k *
            PowerSeries.derivative (R := R) f) =
          ((k + 1 : ℕ) : R) * ∑ j ∈ Finset.range (n + 1),
            (y (j + 1) * ((j + 1 : ℕ) : R)) * ordBellPoly (n - j) k y := by
        rw [show ((k + 1 : ℕ) : PowerSeries R) * f ^ k * PowerSeries.derivative (R := R) f =
            PowerSeries.C ((k + 1 : ℕ) : R) * (PowerSeries.derivative (R := R) f * f ^ k) by
          rw [← map_natCast (PowerSeries.C (R := R))]; ring,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [PowerSeries.coeff_derivative, hpow (n - j) k]
        simp [f]
      have hscale : algebraMap ℚ R (((n + 1).factorial : ℚ) / ((k + 1).factorial : ℚ)) *
            ordBellPoly (n + 1) (k + 1) y =
          algebraMap ℚ R ((n.factorial : ℚ) / ((k + 1).factorial : ℚ)) *
            (ordBellPoly (n + 1) (k + 1) y * ((n + 1 : ℕ) : R)) := by
        rw [mul_comm (ordBellPoly _ _ _), ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul]
        congr 2; rw [Nat.factorial_succ n]; push_cast; ring
      rw [hd_rhs] at hd
      rw [hscale, hd, ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul,
        Finset.mul_sum, incompleteBellPoly_succ_succ]
      symm
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp hj
      rw [ih (n - j)]
      simp only [y]
      have hrat : ((n.factorial : ℚ) / ((k + 1).factorial : ℚ) * ((k + 1 : ℕ) : ℚ)) *
            ((j + 1).factorial : ℚ)⁻¹ * ((j + 1 : ℕ) : ℚ) =
          (n.choose j : ℚ) * (((n - j).factorial : ℚ) / (k.factorial : ℚ)) := by
        have hch : (n.choose j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) =
            (n.factorial : ℚ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
        have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hj0 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hj1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
        rw [Nat.factorial_succ k, Nat.factorial_succ j]
        push_cast at hch ⊢; field_simp [hk0, hj0, hk1, hj1]; linarith
      calc
        algebraMap ℚ R ((n.factorial : ℚ) / ((k + 1).factorial : ℚ) * ((k + 1 : ℕ) : ℚ)) *
            ((algebraMap ℚ R (((j + 1).factorial : ℚ)⁻¹) * x (j + 1) * ((j + 1 : ℕ) : R)) *
              ordBellPoly (n - j) k y)
          = (algebraMap ℚ R ((n.factorial : ℚ) / ((k + 1).factorial : ℚ) * ((k + 1 : ℕ) : ℚ)) *
              algebraMap ℚ R (((j + 1).factorial : ℚ)⁻¹) *
              algebraMap ℚ R ((j + 1 : ℕ) : ℚ)) * x (j + 1) * ordBellPoly (n - j) k y := by
              rw [map_natCast (algebraMap ℚ R) (j + 1)]; ring
        _ = (n.choose j : R) * x (j + 1) *
              (algebraMap ℚ R (((n - j).factorial : ℚ) / (k.factorial : ℚ)) *
                ordBellPoly (n - j) k y) := by
              rw [← map_mul, ← map_mul, hrat, map_mul, map_natCast]; ring

end OrdBellBridge

end Combinatorics

/-! ### Formal exponential generating series and power identity -/

namespace PowerSeries

section ExpGenSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The formal exponential generating series $E_x(X) = \sum_{n = 1}^{\infty} \frac{x_n}{n!} X^n$
of a $1$-indexed sequence `x : ℕ → R` over a commutative $\mathbb{Q}$-algebra $R$. -/
@[expose] def expGenSeries (x : ℕ → R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * x n

/-- Definitional unfolding of `PowerSeries.expGenSeries`. -/
theorem expGenSeries_def (x : ℕ → R) :
    expGenSeries x = PowerSeries.mk fun n ↦
      if n = 0 then 0 else algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * x n := rfl

/-- Zeroth coefficient of `PowerSeries.expGenSeries`. -/
@[simp, grind =]
theorem coeff_expGenSeries_zero (x : ℕ → R) : PowerSeries.coeff 0 (expGenSeries x) = 0 := by
  simp [expGenSeries_def]

/-- Successor coefficient $[X^{n+1}] E_x(X) = \frac{x_{n+1}}{(n+1)!}$. -/
@[simp, grind =]
theorem coeff_expGenSeries_succ (n : ℕ) (x : ℕ → R) :
    PowerSeries.coeff (n + 1) (expGenSeries x) =
      algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) * x (n + 1) := by simp [expGenSeries_def]

/-- General $k$-th coefficient of `PowerSeries.expGenSeries x`. -/
theorem coeff_expGenSeries (k : ℕ) (x : ℕ → R) :
    PowerSeries.coeff k (expGenSeries x) =
      if k = 0 then 0 else algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * x k :=
  coeff_mk _ _

/-- Constant term of `PowerSeries.expGenSeries` vanishes. -/
@[simp]
theorem constantCoeff_expGenSeries (x : ℕ → R) :
    PowerSeries.constantCoeff (expGenSeries x) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_expGenSeries_zero]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`PowerSeries.expGenSeries`. -/
@[simp]
theorem map_expGenSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (x : ℕ → R) :
    PowerSeries.map f (expGenSeries x) = expGenSeries (fun m ↦ f (x m)) := by
  ext n; cases n with | zero => simp | succ n => simp [RingHom.map_rat_algebraMap]

/-- Support congruence: `PowerSeries.expGenSeries x` depends only on `x k` for `1 ≤ k`. -/
theorem expGenSeries_congr {x y : ℕ → R} (h : ∀ k, 1 ≤ k → x k = y k) :
    expGenSeries x = expGenSeries y := by
  ext k; cases k with | zero => simp | succ k => simp [h (k + 1) (Nat.succ_pos k)]

/-- Pointwise addition of sequences corresponds to addition of `PowerSeries.expGenSeries`. -/
theorem expGenSeries_add (x y : ℕ → R) :
    expGenSeries (x + y) = expGenSeries x + expGenSeries y := by
  ext k; cases k with | zero => simp | succ k => simp [Pi.add_apply, mul_add]

/-- Rescaling the indeterminate in `PowerSeries.expGenSeries x` scales `x k` by `c ^ k`. -/
theorem rescale_expGenSeries (c : R) (x : ℕ → R) :
    PowerSeries.rescale c (expGenSeries x) = expGenSeries (fun k ↦ c ^ k * x k) := by
  ext k; cases k with
  | zero => simp
  | succ k => simp only [PowerSeries.coeff_rescale, coeff_expGenSeries_succ]; ring

/-- `PowerSeries.expGenSeries x` has zero constant term and is therefore substitutable. -/
theorem hasSubst_expGenSeries (x : ℕ → R) : PowerSeries.HasSubst (expGenSeries x) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_expGenSeries x)

/-- Exponential generating identity for incomplete Bell polynomials:
$\frac{1}{k!} E_x(X)^k = \sum_{n=0}^{\infty} \frac{B_{n, k}(x)}{n!} X^n$. -/
theorem inv_factorial_smul_expGenSeries_pow (k : ℕ) (x : ℕ → R) :
    algebraMap ℚ R ((k.factorial : ℚ)⁻¹) • (expGenSeries x) ^ k =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * Combinatorics.incompleteBellPoly n k x := by
  ext n
  rw [PowerSeries.coeff_smul, smul_eq_mul,
    PowerSeries.coeff_pow_of_constantCoeff_eq_zero (constantCoeff_expGenSeries x),
    PowerSeries.coeff_mk, Combinatorics.incompleteBellPoly_def]
  have hcongr :
      ordBellPoly n k (fun m ↦ PowerSeries.coeff m (expGenSeries x)) =
        ordBellPoly n k (fun m ↦ algebraMap ℚ R ((m.factorial : ℚ)⁻¹) * x m) :=
    ordBellPoly_congr fun m hm1 _ ↦ by cases m with | zero => omega | succ m => simp
  rw [hcongr, ← mul_assoc ((algebraMap ℚ R) _), ← map_mul]
  congr 2
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

/-- Coefficient form of `PowerSeries.inv_factorial_smul_expGenSeries_pow`:
$[X^n]\!\left(\frac{1}{k!} E_x(X)^k\right) = \frac{1}{n!} B_{n, k}(x)$. -/
theorem coeff_inv_factorial_smul_expGenSeries_pow (n k : ℕ) (x : ℕ → R) :
    PowerSeries.coeff n (algebraMap ℚ R ((k.factorial : ℚ)⁻¹) • (expGenSeries x) ^ k) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * Combinatorics.incompleteBellPoly n k x := by
  rw [inv_factorial_smul_expGenSeries_pow, PowerSeries.coeff_mk]

end ExpGenSeries

end PowerSeries

/-! ### Stirling specialization -/

namespace Combinatorics

section StirlingSpecialization

private lemma incompleteBellPoly_const_one_rat (n k : ℕ) :
    incompleteBellPoly n k (fun _ ↦ (1 : ℚ)) = (Nat.stirlingSecond n k : ℚ) := by
  have hexp : PowerSeries.expGenSeries (fun _ ↦ (1 : ℚ)) = PowerSeries.exp ℚ - 1 := by
    ext m; cases m with | zero => simp [PowerSeries.constantCoeff_exp] | succ m => simp
  have hcoeff : PowerSeries.coeff n (PowerSeries.stirlingSecondPow ℚ k) =
      algebraMap ℚ ℚ ((n.factorial : ℚ)⁻¹) * incompleteBellPoly n k (fun _ ↦ (1 : ℚ)) := by
    rw [PowerSeries.stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow, one_div, ← hexp,
      PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow]
  rw [PowerSeries.coeff_stirlingSecondPow] at hcoeff
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hcoeff
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn] at hcoeff
  exact hcoeff.symm

/-- All-ones evaluation: $B_{n, k}(1, 1, \dots) = \genfrac{\{}{\}}{0pt}{}{n}{k}$ for all
$n, k \in \mathbb{N}$ over any commutative semiring $R$. -/
theorem incompleteBellPoly_const_one {R : Type*} [CommSemiring R] (n k : ℕ) :
    incompleteBellPoly n k (fun _ ↦ (1 : R)) = (Nat.stirlingSecond n k : R) := by
  have hnat : incompleteBellPoly n k (fun _ ↦ (1 : ℕ)) = Nat.stirlingSecond n k := by
    apply Nat.cast_injective (R := ℚ)
    simpa [incompleteBellPoly_const_one_rat] using
      map_incompleteBellPoly (Nat.castRingHom ℚ) n k (fun _ ↦ (1 : ℕ))
  simpa [hnat] using (map_incompleteBellPoly (Nat.castRingHom R) n k (fun _ ↦ (1 : ℕ))).symm

end StirlingSpecialization

/-! ### Multinomial-partition expansions for incomplete Bell polynomials -/

section MultinomialExpansion

private def iccEquivFin (M : ℕ) : Finset.Icc 1 M ≃ Fin M where
  toFun i := ⟨i.val - 1, by have := Finset.mem_Icc.mp i.property; omega⟩
  invFun j := ⟨j.val + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, j.isLt⟩⟩
  left_inv i := by ext; have := Finset.mem_Icc.mp i.property; dsimp; omega
  right_inv _ := rfl

private lemma prod_Icc_one_eq_prod_fin {α : Type*} [CommMonoid α] (M : ℕ) (f : ℕ → α) :
    ∏ i ∈ Finset.Icc 1 M, f i = ∏ j : Fin M, f (j.val + 1) := by
  rw [← Finset.prod_coe_sort (Finset.Icc 1 M) f]
  exact Fintype.prod_equiv (iccEquivFin M) _ _ fun i ↦ by
    have := Finset.mem_Icc.mp i.property; dsimp [iccEquivFin]; rw [Nat.sub_add_cancel this.1]

private lemma sum_Icc_one_eq_sum_fin {α : Type*} [AddCommMonoid α] (M : ℕ) (f : ℕ → α) :
    ∑ i ∈ Finset.Icc 1 M, f i = ∑ j : Fin M, f (j.val + 1) := by
  rw [← Finset.sum_coe_sort (Finset.Icc 1 M) f]
  exact Fintype.sum_equiv (iccEquivFin M) _ _ fun i ↦ by
    have := Finset.mem_Icc.mp i.property; dsimp [iccEquivFin]; rw [Nat.sub_add_cancel this.1]

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Explicit multinomial-partition expansion of $B_{n, k}(x)$: for $k \le n$ and $n - k + 1 \le M$,
$B_{n, k}(x)$ sums $\frac{n!}{\prod_{i=1}^M l_i!} \prod_{i=1}^M (x_i / i!)^{l_i}$ over all
weak count vectors $l$ supported on $\{1, \dots, M\}$ with $\sum_{i=1}^M l_i = k$ and
$\sum_{i=1}^M i l_i = n$. -/
theorem incompleteBellPoly_eq_sum_piAntidiag {n k M : ℕ} (hk : k ≤ n) (hM : n - k + 1 ≤ M)
    (x : ℕ → R) :
    incompleteBellPoly n k x =
      ∑ l ∈ (Finset.piAntidiag (Finset.Icc 1 M) k).filter
          (fun l ↦ ∑ i ∈ Finset.Icc 1 M, i * l i = n),
        algebraMap ℚ R ((n.factorial : ℚ) / (∏ i ∈ Finset.Icc 1 M, ((l i).factorial : ℚ))) *
          ∏ i ∈ Finset.Icc 1 M, (algebraMap ℚ R ((i.factorial : ℚ)⁻¹) * x i) ^ l i := by
  let y : ℕ → R := fun m ↦ algebraMap ℚ R ((m.factorial : ℚ)⁻¹) * x m
  let xT : ℕ → R := fun m ↦ if m ≤ M then x m else 0
  have hx_eq : incompleteBellPoly n k x = incompleteBellPoly n k xT := by
    cases k with
    | zero => cases n <;> simp
    | succ k =>
      exact incompleteBellPoly_congr_sub (Nat.succ_pos k) hk fun m _ hm ↦ by
        simp [xT, show m ≤ M by omega]
  have hyT : (fun m ↦ algebraMap ℚ R ((m.factorial : ℚ)⁻¹) * xT m) =
      fun m ↦ if m ≤ M then y m else 0 := by
    ext m; simp [xT, y]
  let p : Polynomial R := ∑ i ∈ Finset.Icc 1 M, Polynomial.C (y i) * Polynomial.X ^ i
  have hpow : p ^ k =
      ∑ l ∈ Finset.piAntidiag (Finset.Icc 1 M) k,
        Polynomial.C ((Nat.multinomial (Finset.Icc 1 M) l : R) *
          ∏ i ∈ Finset.Icc 1 M, y i ^ l i) * Polynomial.X ^ (∑ i ∈ Finset.Icc 1 M, i * l i) := by
    rw [show p = ∑ i ∈ Finset.Icc 1 M, Polynomial.C (y i) * Polynomial.X ^ i from rfl,
      Finset.sum_pow_eq_sum_piAntidiag]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hprod : ∏ i ∈ Finset.Icc 1 M, (Polynomial.C (y i) * Polynomial.X ^ i) ^ l i =
        Polynomial.C (∏ i ∈ Finset.Icc 1 M, y i ^ l i) *
          Polynomial.X ^ (∑ i ∈ Finset.Icc 1 M, i * l i) := by
      simp_rw [mul_pow, ← map_pow Polynomial.C, ← pow_mul, Finset.prod_mul_distrib,
        ← map_prod Polynomial.C, Finset.prod_pow_eq_pow_sum]
    rw [hprod, ← Polynomial.C_eq_natCast, ← mul_assoc, ← map_mul]
  have hcoeff_sum :
      (p ^ k).coeff n =
        ∑ l ∈ (Finset.piAntidiag (Finset.Icc 1 M) k).filter
            (fun l ↦ ∑ i ∈ Finset.Icc 1 M, i * l i = n),
          (Nat.multinomial (Finset.Icc 1 M) l : R) * ∏ i ∈ Finset.Icc 1 M, y i ^ l i := by
    rw [hpow, Polynomial.finsetSum_coeff, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hsum : ∑ i ∈ Finset.Icc 1 M, i * l i = n
    · simp [hsum]
    · simp [hsum, Ne.symm hsum]
  rw [hx_eq, incompleteBellPoly_def, hyT, ← Polynomial.coeff_pow_sum_Icc y M k n,
    hcoeff_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlsum : ∑ i ∈ Finset.Icc 1 M, l i = k :=
    (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hl).1).1
  have hspec_q :
      (∏ i ∈ Finset.Icc 1 M, ((l i).factorial : ℚ)) *
          (Nat.multinomial (Finset.Icc 1 M) l : ℚ) = (k.factorial : ℚ) := by
    exact_mod_cast (by rw [Nat.multinomial_spec, hlsum] :
      (∏ i ∈ Finset.Icc 1 M, (l i).factorial) * Nat.multinomial (Finset.Icc 1 M) l = k.factorial)
  have hmul_q : (n.factorial : ℚ) / (k.factorial : ℚ) * (Nat.multinomial (Finset.Icc 1 M) l : ℚ) =
      (n.factorial : ℚ) / (∏ i ∈ Finset.Icc 1 M, ((l i).factorial : ℚ)) := by
    have hp0 : (∏ i ∈ Finset.Icc 1 M, ((l i).factorial : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (l i))
    have hm0 : (Nat.multinomial (Finset.Icc 1 M) l : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.multinomial_pos _ _).ne'
    rw [← hspec_q]; field_simp [hm0]
  rw [← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul, hmul_q]

/-- Tight-cutoff multinomial-partition expansion of $B_{n, k}(x)$ at $M = n - k + 1$. -/
theorem incompleteBellPoly_eq_sum_piAntidiag_Icc {n k : ℕ} (hk : k ≤ n) (x : ℕ → R) :
    incompleteBellPoly n k x =
      ∑ l ∈ (Finset.piAntidiag (Finset.Icc 1 (n - k + 1)) k).filter
          (fun l ↦ ∑ i ∈ Finset.Icc 1 (n - k + 1), i * l i = n),
        algebraMap ℚ R
            ((n.factorial : ℚ) / (∏ i ∈ Finset.Icc 1 (n - k + 1), ((l i).factorial : ℚ))) *
          ∏ i ∈ Finset.Icc 1 (n - k + 1), (algebraMap ℚ R ((i.factorial : ℚ)⁻¹) * x i) ^ l i :=
  incompleteBellPoly_eq_sum_piAntidiag hk le_rfl x

/-- Finite-tuple multinomial-partition expansion of $B_{n, k}(x)$ indexed by
`c : Fin (n - k + 1) → ℕ` in `Finset.finAntidiagonal (n - k + 1) k`. -/
theorem incompleteBellPoly_eq_sum_fin {n k : ℕ} (hk : k ≤ n) (x : ℕ → R) :
    incompleteBellPoly n k x =
      ∑ c ∈ (Finset.finAntidiagonal (n - k + 1) k).filter
          (fun c ↦ ∑ j : Fin (n - k + 1), (j.val + 1) * c j = n),
        algebraMap ℚ R
            ((n.factorial : ℚ) / (∏ j : Fin (n - k + 1), ((c j).factorial : ℚ))) *
          ∏ j : Fin (n - k + 1),
            (algebraMap ℚ R (((j.val + 1).factorial : ℚ)⁻¹) * x (j.val + 1)) ^ c j := by
  rw [incompleteBellPoly_eq_sum_piAntidiag_Icc hk x]
  refine Finset.sum_bij (fun l _ j ↦ l (j.val + 1)) ?_ ?_ ?_ ?_
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_piAntidiag, Finset.mem_finAntidiagonal] at hl ⊢
    rw [← sum_Icc_one_eq_sum_fin, ← sum_Icc_one_eq_sum_fin (n - k + 1) (fun i ↦ i * l i)]
    exact ⟨hl.1.1, hl.2⟩
  · intro l₁ hl₁ l₂ hl₂ heq
    simp only [Finset.mem_filter, Finset.mem_piAntidiag, Finset.mem_Icc] at hl₁ hl₂
    ext i
    by_cases hi : 1 ≤ i ∧ i ≤ n - k + 1
    · have hi_eq : (⟨i - 1, by omega⟩ : Fin (n - k + 1)).val + 1 = i := by dsimp; omega
      simpa [hi_eq] using congrFun heq ⟨i - 1, by omega⟩
    · rw [not_imp_comm.mp (hl₁.1.2 i) (by simp [hi]), not_imp_comm.mp (hl₂.1.2 i) (by simp [hi])]
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_finAntidiagonal] at hc
    let l : ℕ → ℕ := fun i ↦ if h : 1 ≤ i ∧ i ≤ n - k + 1 then c ⟨i - 1, by omega⟩ else 0
    have hl_eq : ∀ j : Fin (n - k + 1), l (j.val + 1) = c j := fun j ↦ by
      have hj : 1 ≤ j.val + 1 ∧ j.val + 1 ≤ n - k + 1 := ⟨Nat.succ_pos _, j.isLt⟩; simp [l, hj]
    refine ⟨l, ?_, funext hl_eq⟩
    simp only [Finset.mem_filter, Finset.mem_piAntidiag, Finset.mem_Icc]
    refine ⟨⟨?_, fun i hi ↦ ?_⟩, ?_⟩
    · rw [sum_Icc_one_eq_sum_fin, Finset.sum_congr rfl fun j _ ↦ hl_eq j]; exact hc.1
    · by_contra hmem; exact hi (dite_eq_right (fun h ↦ absurd h hmem))
    · rw [sum_Icc_one_eq_sum_fin, Finset.sum_congr rfl fun j _ ↦ by rw [hl_eq]]; exact hc.2
  · intro l _
    rw [prod_Icc_one_eq_prod_fin (n - k + 1) (fun i ↦ ((l i).factorial : ℚ)),
      prod_Icc_one_eq_prod_fin (n - k + 1)
        (fun i ↦ (algebraMap ℚ R ((i.factorial : ℚ)⁻¹) * x i) ^ l i)]

end MultinomialExpansion

/-! ### Complete Bell polynomials and Touchard polynomials -/

section CompleteBell

section Semiring

variable {R : Type*} [Semiring R]

/-- The $n$-th complete exponential Bell polynomial $B_n(x_1, \dots, x_n)$ evaluated on a
$1$-indexed sequence `x : ℕ → R` (with `x 0` unused), defined recursively over any semiring `R`
by $B_0(x) = 1$ and $B_{n + 1}(x) = \sum_{j = 0}^{n} \binom{n}{j} x_{j + 1} B_{n - j}(x)$. -/
@[expose] def completeBellPoly : ℕ → (ℕ → R) → R
  | 0, _ => 1
  | n + 1, x =>
    ∑ j ∈ Finset.range (n + 1), (n.choose j : R) * x (j + 1) * completeBellPoly (n - j) x

/-- Base evaluation $B_0(x) = 1$. -/
@[simp, grind =]
theorem completeBellPoly_zero (x : ℕ → R) : completeBellPoly 0 x = 1 := by
  simp [completeBellPoly]

/-- Binomial convolution recurrence for complete Bell polynomials:
$B_{n + 1}(x) = \sum_{j = 0}^{n} \binom{n}{j} x_{j + 1} B_{n - j}(x)$. -/
theorem completeBellPoly_succ_eq_sum_choose (n : ℕ) (x : ℕ → R) :
    completeBellPoly (n + 1) x =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : R) * x (j + 1) * completeBellPoly (n - j) x := by
  simp [completeBellPoly]

/-- Support congruence: $B_n(x)$ depends only on $x_1, \dots, x_n$. -/
theorem completeBellPoly_congr {n : ℕ} {x y : ℕ → R}
    (h : ∀ m, 1 ≤ m → m ≤ n → x m = y m) : completeBellPoly n x = completeBellPoly n y := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [completeBellPoly_succ_eq_sum_choose, completeBellPoly_succ_eq_sum_choose]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [h (j + 1) (by omega) (by omega),
        ih (m - j) (by omega) fun k hk1 hk2 ↦ h k hk1 (by omega)]

/-- Ring homomorphism compatibility of `Combinatorics.completeBellPoly`. -/
theorem map_completeBellPoly {S : Type*} [Semiring S] (f : R →+* S) (n : ℕ) (x : ℕ → R) :
    f (completeBellPoly n x) = completeBellPoly n (fun m ↦ f (x m)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [completeBellPoly_succ_eq_sum_choose, completeBellPoly_succ_eq_sum_choose, map_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [map_mul, map_mul, map_natCast, ih (m - j) (by omega)]

/-- Concrete evaluation $B_1(x) = x_1$. -/
theorem completeBellPoly_one (x : ℕ → R) : completeBellPoly 1 x = x 1 := by
  rw [completeBellPoly_succ_eq_sum_choose, Finset.sum_range_one]
  simp

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Weight homogeneity of `Combinatorics.completeBellPoly`: rescaling `x k` by `c ^ k` multiplies
`completeBellPoly n x` by `c ^ n`. -/
theorem completeBellPoly_smul_pow (n : ℕ) (c : R) (x : ℕ → R) :
    completeBellPoly n (fun k ↦ c ^ k * x k) = c ^ n * completeBellPoly n x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [completeBellPoly_succ_eq_sum_choose, completeBellPoly_succ_eq_sum_choose, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [ih (m - j) (by omega)]
      have hpow : c ^ (j + 1) * c ^ (m - j) = c ^ (m + 1) := by
        rw [← pow_add, show j + 1 + (m - j) = m + 1 by omega]
      calc
        (m.choose j : R) * (c ^ (j + 1) * x (j + 1)) * (c ^ (m - j) * completeBellPoly (m - j) x)
          = (c ^ (j + 1) * c ^ (m - j)) * ((m.choose j : R) * x (j + 1) *
              completeBellPoly (m - j) x) := by ring
        _ = c ^ (m + 1) * ((m.choose j : R) * x (j + 1) * completeBellPoly (m - j) x) := by
            rw [hpow]

private lemma choose_mul_sub_comm (m k r : ℕ) :
    m.choose k * (m - k).choose r = m.choose r * (m - r).choose k := by
  have h1 := Nat.choose_mul (n := m) (k := k + r) (s := k) (Nat.le_add_right k r)
  have h2 := Nat.choose_mul (n := m) (k := k + r) (s := r) (Nat.le_add_left r k)
  have hsym : (k + r).choose k = (k + r).choose r := by
    rw [← Nat.choose_symm (Nat.le_add_right k r), Nat.add_sub_cancel_left]
  rw [Nat.add_sub_cancel_left] at h1
  rw [Nat.add_sub_cancel_right] at h2
  rw [← h1, hsym, h2]

private lemma sum_completeBellPoly_add_left (m : ℕ) (x y : ℕ → R) :
    (∑ k ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (m - k + 1),
        (m.choose k : R) * ((m - k).choose r : R) * x (k + 1) *
          completeBellPoly r x * completeBellPoly (m - k - r) y) =
      ∑ s ∈ Finset.range (m + 1),
        (m.choose s : R) * completeBellPoly (s + 1) x * completeBellPoly (m - s) y := by
  rw [Finset.sum_sigma']
  have hsigma :
      (∑ s ∈ Finset.range (m + 1),
          (m.choose s : R) * completeBellPoly (s + 1) x * completeBellPoly (m - s) y) =
        ∑ p ∈ (Finset.range (m + 1)).sigma (fun s ↦ Finset.range (s + 1)),
          (m.choose p.1 : R) * ((p.1).choose p.2 : R) * x (p.2 + 1) *
            completeBellPoly (p.1 - p.2) x * completeBellPoly (m - p.1) y := by
    have hinner : ∀ s ∈ Finset.range (m + 1),
        (m.choose s : R) * completeBellPoly (s + 1) x * completeBellPoly (m - s) y =
          ∑ j ∈ Finset.range (s + 1),
            (m.choose s : R) * (s.choose j : R) * x (j + 1) *
              completeBellPoly (s - j) x * completeBellPoly (m - s) y := by
      intro s _
      rw [completeBellPoly_succ_eq_sum_choose, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_sigma']
  rw [hsigma]
  refine Finset.sum_nbij' (fun p ↦ ⟨p.1 + p.2, p.1⟩) (fun q ↦ ⟨q.2, q.1 - q.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
  · intro q hq; simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢; omega
  · intro p _; rcases p with ⟨k, r⟩; simp
  · intro q hq; rcases q with ⟨s, j⟩
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    simp [show j + (s - j) = s by omega]
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hch_nat : m.choose p.1 * (m - p.1).choose p.2 =
        m.choose (p.1 + p.2) * (p.1 + p.2).choose p.1 := by
      rw [Nat.choose_mul (show p.1 ≤ p.1 + p.2 by omega), Nat.add_sub_cancel_left]
    have hch : (m.choose p.1 : R) * ((m - p.1).choose p.2 : R) =
        (m.choose (p.1 + p.2) : R) * ((p.1 + p.2).choose p.1 : R) := by
      rw [← Nat.cast_mul, hch_nat, Nat.cast_mul]
    rw [show p.1 + p.2 - p.1 = p.2 by omega, show m - (p.1 + p.2) = m - p.1 - p.2 by omega]
    calc
      (m.choose p.1 : R) * ((m - p.1).choose p.2 : R) * x (p.1 + 1) *
          completeBellPoly p.2 x * completeBellPoly (m - p.1 - p.2) y
        = ((m.choose p.1 : R) * ((m - p.1).choose p.2 : R)) * x (p.1 + 1) *
            completeBellPoly p.2 x * completeBellPoly (m - p.1 - p.2) y := by ring
      _ = (m.choose (p.1 + p.2) : R) * ((p.1 + p.2).choose p.1 : R) * x (p.1 + 1) *
            completeBellPoly p.2 x * completeBellPoly (m - p.1 - p.2) y := by rw [hch]

private lemma sum_completeBellPoly_add_right (m : ℕ) (x y : ℕ → R) :
    (∑ k ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (m - k + 1),
        (m.choose k : R) * ((m - k).choose r : R) * y (k + 1) *
          completeBellPoly r x * completeBellPoly (m - k - r) y) =
      ∑ r ∈ Finset.range (m + 1),
        (m.choose r : R) * completeBellPoly r x * completeBellPoly (m + 1 - r) y := by
  rw [Finset.sum_sigma']
  have hsigma :
      (∑ r ∈ Finset.range (m + 1),
          (m.choose r : R) * completeBellPoly r x * completeBellPoly (m + 1 - r) y) =
        ∑ p ∈ (Finset.range (m + 1)).sigma (fun r ↦ Finset.range (m - r + 1)),
          (m.choose p.1 : R) * ((m - p.1).choose p.2 : R) * y (p.2 + 1) *
            completeBellPoly p.1 x * completeBellPoly (m - p.1 - p.2) y := by
    have hinner : ∀ r ∈ Finset.range (m + 1),
        (m.choose r : R) * completeBellPoly r x * completeBellPoly (m + 1 - r) y =
          ∑ k ∈ Finset.range (m - r + 1),
            (m.choose r : R) * ((m - r).choose k : R) * y (k + 1) *
              completeBellPoly r x * completeBellPoly (m - r - k) y := by
      intro r hr
      rw [Finset.mem_range] at hr
      rw [show m + 1 - r = (m - r) + 1 by omega, completeBellPoly_succ_eq_sum_choose,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_sigma']
  rw [hsigma]
  refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun q ↦ ⟨q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
  · intro q hq; simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢; omega
  · intro p _; rcases p with ⟨k, r⟩; rfl
  · intro q _; rcases q with ⟨r, k⟩; rfl
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hch : (m.choose p.1 : R) * ((m - p.1).choose p.2 : R) =
        (m.choose p.2 : R) * ((m - p.2).choose p.1 : R) := by
      rw [← Nat.cast_mul, choose_mul_sub_comm m p.1 p.2, Nat.cast_mul]
    rw [show m - p.2 - p.1 = m - p.1 - p.2 by omega]
    calc
      (m.choose p.1 : R) * ((m - p.1).choose p.2 : R) * y (p.1 + 1) *
          completeBellPoly p.2 x * completeBellPoly (m - p.1 - p.2) y
        = ((m.choose p.1 : R) * ((m - p.1).choose p.2 : R)) * y (p.1 + 1) *
            completeBellPoly p.2 x * completeBellPoly (m - p.1 - p.2) y := by ring
      _ = (m.choose p.2 : R) * ((m - p.2).choose p.1 : R) * y (p.1 + 1) *
            completeBellPoly p.2 x * completeBellPoly (m - p.1 - p.2) y := by rw [hch]

/-- Binomial convolution identity for complete Bell polynomials under sequence addition:
$B_n(x + y) = \sum_{k = 0}^{n} \binom{n}{k} B_k(x) B_{n - k}(y)$. -/
theorem completeBellPoly_add (n : ℕ) (x y : ℕ → R) :
    completeBellPoly n (x + y) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * completeBellPoly k x * completeBellPoly (n - k) y := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [completeBellPoly_succ_eq_sum_choose]
      have hsub : ∀ k ∈ Finset.range (m + 1),
          completeBellPoly (m - k) (x + y) =
            ∑ r ∈ Finset.range (m - k + 1),
              ((m - k).choose r : R) * completeBellPoly r x * completeBellPoly (m - k - r) y :=
        fun k hk ↦ ih (m - k) (by rw [Finset.mem_range] at hk; omega)
      have hsplit :
          (∑ k ∈ Finset.range (m + 1),
              (m.choose k : R) * (x + y) (k + 1) * completeBellPoly (m - k) (x + y)) =
            (∑ k ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (m - k + 1),
                (m.choose k : R) * ((m - k).choose r : R) * x (k + 1) *
                  completeBellPoly r x * completeBellPoly (m - k - r) y) +
            (∑ k ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (m - k + 1),
                (m.choose k : R) * ((m - k).choose r : R) * y (k + 1) *
                  completeBellPoly r x * completeBellPoly (m - k - r) y) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [hsub k hk, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      have hterm1_shift :
          (∑ s ∈ Finset.range (m + 1),
              (m.choose s : R) * completeBellPoly (s + 1) x * completeBellPoly (m - s) y) =
            ∑ k ∈ Finset.range (m + 2),
              (if k = 0 then (0 : R)
                else (m.choose (k - 1) : R) * completeBellPoly k x *
                  completeBellPoly (m + 1 - k) y) := by
        symm; rw [Finset.sum_range_succ']; simp only [↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [ite_eq_right (Nat.succ_ne_zero s), Nat.add_sub_cancel,
          show m + 1 - (s + 1) = m - s by omega]
      have hterm2_ext :
          (∑ r ∈ Finset.range (m + 1),
              (m.choose r : R) * completeBellPoly r x * completeBellPoly (m + 1 - r) y) =
            ∑ k ∈ Finset.range (m + 2),
              (m.choose k : R) * completeBellPoly k x * completeBellPoly (m + 1 - k) y := by
        symm
        rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul,
          add_zero]
      rw [hsplit, sum_completeBellPoly_add_left, sum_completeBellPoly_add_right,
        hterm1_shift, hterm2_ext, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      cases k with
      | zero => simp
      | succ s =>
        rw [ite_eq_right (Nat.succ_ne_zero s), Nat.add_sub_cancel,
          show (m + 1).choose (s + 1) = m.choose s + m.choose (s + 1) by
            rw [Nat.choose_succ_succ, add_comm], Nat.cast_add]
        ring

/-- Concrete evaluation $B_2(x) = x_2 + x_1^2$. -/
theorem completeBellPoly_two (x : ℕ → R) : completeBellPoly 2 x = x 2 + x 1 ^ 2 := by
  rw [completeBellPoly_succ_eq_sum_choose, Finset.sum_range_succ, Finset.sum_range_one]
  simp [completeBellPoly_one]; ring

/-- Concrete evaluation $B_3(x) = x_3 + 3 x_1 x_2 + x_1^3$. -/
theorem completeBellPoly_three (x : ℕ → R) :
    completeBellPoly 3 x = x 3 + 3 * x 1 * x 2 + x 1 ^ 3 := by
  rw [completeBellPoly_succ_eq_sum_choose, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp [completeBellPoly_one, completeBellPoly_two]; ring

/-- Concrete evaluation $B_4(x) = x_1^4 + 6 x_1^2 x_2 + 4 x_1 x_3 + 3 x_2^2 + x_4$. -/
theorem completeBellPoly_four (x : ℕ → R) :
    completeBellPoly 4 x = x 1 ^ 4 + 6 * x 1 ^ 2 * x 2 + 4 * x 1 * x 3 + 3 * x 2 ^ 2 + x 4 := by
  rw [completeBellPoly_succ_eq_sum_choose, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl,
    show 0 + 1 = 1 by rfl, show 1 + 1 = 2 by rfl, show 2 + 1 = 3 by rfl, show 3 + 1 = 4 by rfl,
    show (3 : ℕ).choose 0 = 1 by decide, show (3 : ℕ).choose 1 = 3 by decide,
    show (3 : ℕ).choose 2 = 3 by decide, show (3 : ℕ).choose 3 = 1 by decide,
    Nat.cast_one, Nat.cast_ofNat, completeBellPoly_zero, completeBellPoly_one,
    completeBellPoly_two, completeBellPoly_three]
  ring

/-- Concrete evaluation
$B_5(x) = x_1^5 + 10 x_1^3 x_2 + 10 x_1^2 x_3 + 15 x_1 x_2^2 + 5 x_1 x_4 + 10 x_2 x_3 + x_5$. -/
theorem completeBellPoly_five (x : ℕ → R) :
    completeBellPoly 5 x =
      x 1 ^ 5 + 10 * x 1 ^ 3 * x 2 + 10 * x 1 ^ 2 * x 3 + 15 * x 1 * x 2 ^ 2 + 5 * x 1 * x 4 +
        10 * x 2 * x 3 + x 5 := by
  rw [completeBellPoly_succ_eq_sum_choose, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl,
    show 4 - 3 = 1 by rfl, show 0 + 1 = 1 by rfl, show 1 + 1 = 2 by rfl, show 2 + 1 = 3 by rfl,
    show 3 + 1 = 4 by rfl, show 4 + 1 = 5 by rfl, show (4 : ℕ).choose 0 = 1 by decide,
    show (4 : ℕ).choose 1 = 4 by decide, show (4 : ℕ).choose 2 = 6 by decide,
    show (4 : ℕ).choose 3 = 4 by decide, show (4 : ℕ).choose 4 = 1 by decide,
    Nat.cast_one, Nat.cast_ofNat, completeBellPoly_zero, completeBellPoly_one,
    completeBellPoly_two, completeBellPoly_three, completeBellPoly_four]
  ring

/-- Odd-vanishing specialization at degree $3$: when $x_3 = 0$, $B_3(x) = x_1^3 + 3 x_1 x_2$. -/
theorem completeBellPoly_three_of_odd_zero (x : ℕ → R) (hx3 : x 3 = 0) :
    completeBellPoly 3 x = x 1 ^ 3 + 3 * x 1 * x 2 := by
  rw [completeBellPoly_three, hx3, zero_add]; ring

/-- Odd-vanishing specialization at degree $4$: when $x_3 = 0$,
$B_4(x) = x_1^4 + 6 x_1^2 x_2 + 3 x_2^2 + x_4$. -/
theorem completeBellPoly_four_of_odd_zero (x : ℕ → R) (hx3 : x 3 = 0) :
    completeBellPoly 4 x = x 1 ^ 4 + 6 * x 1 ^ 2 * x 2 + 3 * x 2 ^ 2 + x 4 := by
  rw [completeBellPoly_four, hx3, mul_zero, add_zero]

/-- Odd-vanishing specialization at degree $5$: when $x_3 = 0$ and $x_5 = 0$,
$B_5(x) = x_1^5 + 10 x_1^3 x_2 + 15 x_1 x_2^2 + 5 x_1 x_4$. -/
theorem completeBellPoly_five_of_odd_zero (x : ℕ → R) (hx3 : x 3 = 0) (hx5 : x 5 = 0) :
    completeBellPoly 5 x = x 1 ^ 5 + 10 * x 1 ^ 3 * x 2 + 15 * x 1 * x 2 ^ 2 + 5 * x 1 * x 4 := by
  rw [completeBellPoly_five, hx3, hx5]; ring

end CommSemiring

/-- Bell-number specialization over `ℕ`: $B_n(1, 1, \dots) = \mathrm{Bell}(n)$. -/
theorem completeBellPoly_const_one_eq_bell (n : ℕ) :
    completeBellPoly n (fun _ ↦ (1 : ℕ)) = Nat.bell n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [completeBellPoly_succ_eq_sum_choose, Nat.bell_succ, ← Nat.range_succ_eq_Iic]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [Nat.cast_id, mul_one, ih (m - k) (by omega)]

/-- Bell-number specialization over any semiring `R`: $B_n(1, 1, \dots) = \mathrm{Bell}(n)$. -/
theorem completeBellPoly_const_one {R : Type*} [Semiring R] (n : ℕ) :
    completeBellPoly n (fun _ ↦ (1 : R)) = (Nat.bell n : R) := by
  have hmap := map_completeBellPoly (Nat.castRingHom R) n (fun _ ↦ (1 : ℕ))
  simpa [completeBellPoly_const_one_eq_bell] using hmap.symm

section CompleteBellCommSemiring

variable {R : Type*} [CommSemiring R]

/-- Partial-Bell row-sum representation over any commutative semiring $R$:
$B_n(x) = \sum_{k=0}^{n} B_{n, k}(x)$. -/
theorem completeBellPoly_def (n : ℕ) (x : ℕ → R) :
    completeBellPoly n x = ∑ k ∈ Finset.range (n + 1), incompleteBellPoly n k x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [completeBellPoly_succ_eq_sum_choose]
      have hterm : ∀ j ∈ Finset.range (m + 1),
          (m.choose j : R) * x (j + 1) * completeBellPoly (m - j) x =
            ∑ k ∈ Finset.range (m + 1),
              (m.choose j : R) * x (j + 1) * incompleteBellPoly (m - j) k x := by
        intro j hj
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [ih (m - j) (by omega), ← Finset.mul_sum]
        refine congrArg ((m.choose j : R) * x (j + 1) * ·) ?_
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hknot ↦ ?_
        rw [Finset.mem_range] at hk hknot
        exact incompleteBellPoly_eq_zero_of_lt (by omega) x
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      have hcol : ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
            (m.choose j : R) * x (j + 1) * incompleteBellPoly (m - j) k x =
          ∑ k ∈ Finset.range (m + 1), incompleteBellPoly (m + 1) (k + 1) x :=
        Finset.sum_congr rfl fun k _ ↦ (incompleteBellPoly_succ_succ m k x).symm
      rw [hcol, Finset.sum_range_succ' (fun k ↦ incompleteBellPoly (m + 1) k x),
        incompleteBellPoly_succ_zero, add_zero]

/-- Positive-index form $B_{n + 1}(x) = \sum_{k=1}^{n+1} B_{n+1, k}(x)$ over any commutative
semiring $R$. -/
theorem completeBellPoly_succ (n : ℕ) (x : ℕ → R) :
    completeBellPoly (n + 1) x = ∑ k ∈ Finset.Icc 1 (n + 1), incompleteBellPoly (n + 1) k x := by
  rw [completeBellPoly_def, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos (n + 1)),
    incompleteBellPoly_succ_zero, zero_add,
    show Finset.Ico 1 (n + 1 + 1) = Finset.Icc 1 (n + 1) by ext; simp]

end CompleteBellCommSemiring

section CompleteBellAlgebraRat

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Explicit partition expansion of $B_n(x)$ for $n \ge 1$ over count vectors
`l : Finset.Icc 1 n → ℕ` with $l_i \le n$ and $\sum_{i=1}^n i l_i = n$. -/
theorem completeBellPoly_eq_sum_piAntidiag {n : ℕ} (hn : 1 ≤ n) (x : ℕ → R) :
    completeBellPoly n x =
      ∑ l ∈ (Fintype.piFinset fun _ : Finset.Icc 1 n ↦ Finset.range (n + 1)).filter
          (fun l ↦ ∑ i : Finset.Icc 1 n, i.val * l i = n),
        algebraMap ℚ R
            ((n.factorial : ℚ) / (∏ i : Finset.Icc 1 n, ((l i).factorial : ℚ))) *
          ∏ i : Finset.Icc 1 n, (algebraMap ℚ R ((i.val.factorial : ℚ)⁻¹) * x i.val) ^ l i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [completeBellPoly_succ]
  let S : ℕ → Finset (ℕ → ℕ) := fun k ↦ (Finset.piAntidiag (Finset.Icc 1 (m + 1)) k).filter
    (fun l ↦ ∑ i ∈ Finset.Icc 1 (m + 1), i * l i = m + 1)
  have hterms : ∑ k ∈ Finset.Icc 1 (m + 1), incompleteBellPoly (m + 1) k x =
      ∑ k ∈ Finset.Icc 1 (m + 1), ∑ l ∈ S k,
        algebraMap ℚ R
            (((m + 1).factorial : ℚ) / (∏ i ∈ Finset.Icc 1 (m + 1), ((l i).factorial : ℚ))) *
          ∏ i ∈ Finset.Icc 1 (m + 1), (algebraMap ℚ R ((i.factorial : ℚ)⁻¹) * x i) ^ l i :=
    Finset.sum_congr rfl fun k hk ↦
      let hkm := Finset.mem_Icc.mp hk
      incompleteBellPoly_eq_sum_piAntidiag hkm.2 (by omega) x
  have hdisj : (Finset.Icc 1 (m + 1) : Set ℕ).PairwiseDisjoint S := by
    intro k₁ _ k₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro l hl₁ hl₂; simp only [S, Finset.mem_filter, Finset.mem_piAntidiag] at hl₁ hl₂
    exact hne (hl₁.1.1.symm.trans hl₂.1.1)
  rw [hterms, ← Finset.sum_disjiUnion (Finset.Icc 1 (m + 1)) S hdisj]
  refine Finset.sum_bij (fun l _ i ↦ l i.val) ?_ ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_disjiUnion] at hl; obtain ⟨k, _, hlk⟩ := hl
    simp only [S, Finset.mem_filter, Finset.mem_piAntidiag] at hlk
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hle1 : l i.val ≤ i.val * l i.val :=
        Nat.le_mul_of_pos_left _ (Finset.mem_Icc.mp i.property).1
      have hle2 : i.val * l i.val ≤ ∑ j ∈ Finset.Icc 1 (m + 1), j * l j :=
        Finset.single_le_sum (f := fun j ↦ j * l j) (fun _ _ ↦ Nat.zero_le _) i.property
      omega
    · rw [← Finset.sum_coe_sort (Finset.Icc 1 (m + 1)) (fun j ↦ j * l j)] at hlk; exact hlk.2
  · intro l₁ hl₁ l₂ hl₂ heq
    rw [Finset.mem_disjiUnion] at hl₁ hl₂
    obtain ⟨_, _, h₁⟩ := hl₁; obtain ⟨_, _, h₂⟩ := hl₂
    simp only [S, Finset.mem_filter, Finset.mem_piAntidiag] at h₁ h₂; ext i
    by_cases hi : i ∈ Finset.Icc 1 (m + 1)
    · exact congrFun heq ⟨i, hi⟩
    · rw [not_imp_comm.mp (h₁.1.2 i) hi, not_imp_comm.mp (h₂.1.2 i) hi]
  · intro c hc
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hc
    let k : ℕ := ∑ i : Finset.Icc 1 (m + 1), c i
    have hk_le : k ≤ m + 1 := calc
      k = ∑ i : Finset.Icc 1 (m + 1), 1 * c i := by simp [k]
      _ ≤ ∑ i : Finset.Icc 1 (m + 1), i.val * c i :=
          Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (Finset.mem_Icc.mp i.property).1
      _ = m + 1 := hc.2
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hc0 : ∀ i : Finset.Icc 1 (m + 1), c i = 0 := fun i ↦ Nat.le_zero.mp
        ((by omega : k = 0) ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
      have hz : ∑ i : Finset.Icc 1 (m + 1), i.val * c i = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [hc0 i]
      omega
    let l : ℕ → ℕ := fun i ↦ if hi : i ∈ Finset.Icc 1 (m + 1) then c ⟨i, hi⟩ else 0
    have hl_eq : ∀ i : Finset.Icc 1 (m + 1), l i.val = c i := fun i ↦ by
      have hi := Finset.mem_Icc.mp i.property; simp [l, hi]
    refine ⟨l, Finset.mem_disjiUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, ?_⟩,
      funext hl_eq⟩
    simp only [S, Finset.mem_filter, Finset.mem_piAntidiag]
    refine ⟨⟨?_, fun i hi ↦ ?_⟩, ?_⟩
    · rw [← Finset.sum_coe_sort (Finset.Icc 1 (m + 1)) l]; simp [hl_eq, k]
    · by_contra hmem; exact hi (dite_eq_right (fun h ↦ absurd h hmem))
    · rw [← Finset.sum_coe_sort (Finset.Icc 1 (m + 1)) (fun j ↦ j * l j)]
      simpa [hl_eq] using hc.2
  · intro l _
    rw [← Finset.prod_coe_sort (Finset.Icc 1 (m + 1)) (fun i ↦ ((l i).factorial : ℚ)),
      ← Finset.prod_coe_sort (Finset.Icc 1 (m + 1))
        (fun i ↦ (algebraMap ℚ R ((i.factorial : ℚ)⁻¹) * x i) ^ l i)]

/-- Finite-tuple partition expansion of $B_n(x)$ for all $n \in \mathbb{N}$ indexed by
`c : Fin n → ℕ` with $c_j \le n$ and $\sum_{j=0}^{n-1} (j + 1) c_j = n$. -/
theorem completeBellPoly_eq_sum_fin (n : ℕ) (x : ℕ → R) :
    completeBellPoly n x =
      ∑ c ∈ (Fintype.piFinset fun _ : Fin n ↦ Finset.range (n + 1)).filter
          (fun c ↦ ∑ j : Fin n, (j.val + 1) * c j = n),
        algebraMap ℚ R ((n.factorial : ℚ) / (∏ j : Fin n, ((c j).factorial : ℚ))) *
          ∏ j : Fin n, (algebraMap ℚ R (((j.val + 1).factorial : ℚ)⁻¹) * x (j.val + 1)) ^ c j := by
  cases n with
  | zero =>
    rw [completeBellPoly_zero, Finset.sum_eq_single Fin.elim0]
    · simp
    · intro c _ hc; exact absurd (Subsingleton.elim c Fin.elim0) hc
    · intro h; exact absurd (Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun j ↦ Fin.elim0 j, by simp⟩) h
  | succ n =>
    rw [completeBellPoly_eq_sum_piAntidiag (Nat.succ_pos n) x]
    let e := iccEquivFin (n + 1)
    have he_val : ∀ i : Finset.Icc 1 (n + 1), (e i).val + 1 = i.val := fun i ↦ by
      have hi := Finset.mem_Icc.mp i.property; dsimp [e, iccEquivFin]; omega
    refine Finset.sum_bij (fun l _ j ↦ l (e.symm j)) ?_ ?_ ?_ ?_
    · intro l hl
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hl ⊢
      refine ⟨fun j ↦ hl.1 (e.symm j), ?_⟩
      calc
        ∑ j : Fin (n + 1), (j.val + 1) * l (e.symm j)
          = ∑ i : Finset.Icc 1 (n + 1), i.val * l i :=
              (Fintype.sum_equiv e _ _ fun i ↦ by simp [he_val i]).symm
        _ = n + 1 := hl.2
    · intro l₁ _ l₂ _ heq; ext i; simpa using congrFun heq (e i)
    · intro c hc
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hc
      refine ⟨fun i ↦ c (e i), ?_, by ext j; simp⟩
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      refine ⟨fun i ↦ hc.1 (e i), ?_⟩
      calc
        ∑ i : Finset.Icc 1 (n + 1), i.val * c (e i)
          = ∑ j : Fin (n + 1), (j.val + 1) * c j :=
              Fintype.sum_equiv e _ _ fun i ↦ by simp [he_val i]
        _ = n + 1 := hc.2
    · intro l _
      have hp1 : ∏ i : Finset.Icc 1 (n + 1), ((l i).factorial : ℚ) =
          ∏ j : Fin (n + 1), ((l (e.symm j)).factorial : ℚ) :=
        Fintype.prod_equiv e _ _ fun i ↦ by simp
      have hp2 :
          ∏ i : Finset.Icc 1 (n + 1), (algebraMap ℚ R ((i.val.factorial : ℚ)⁻¹) * x i.val) ^ l i =
            ∏ j : Fin (n + 1),
              (algebraMap ℚ R (((j.val + 1).factorial : ℚ)⁻¹) * x (j.val + 1)) ^ l (e.symm j) :=
        Fintype.prod_equiv e _ _ fun i ↦ by have hj : ((e i).val + 1) = i.val := he_val i; simp [hj]
      rw [hp1, hp2]
end CompleteBellAlgebraRat

end CompleteBell

end Combinatorics

namespace PowerSeries

section CompleteBellSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The formal exponential generating series $\sum_{n=0}^{\infty} \frac{B_n(x)}{n!} X^n$ of the
complete Bell polynomials. -/
@[expose] def completeBellSeries (x : ℕ → R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * Combinatorics.completeBellPoly n x

/-- Definitional unfolding of `PowerSeries.completeBellSeries`. -/
theorem completeBellSeries_def (x : ℕ → R) :
    completeBellSeries x = PowerSeries.mk fun n ↦
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * Combinatorics.completeBellPoly n x := rfl

/-- Coefficient of $X^n$ in `PowerSeries.completeBellSeries`. -/
@[simp, grind =]
theorem coeff_completeBellSeries (n : ℕ) (x : ℕ → R) :
    PowerSeries.coeff n (completeBellSeries x) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * Combinatorics.completeBellPoly n x := coeff_mk _ _

/-- Constant term of `PowerSeries.completeBellSeries` equals `1`. -/
@[simp]
theorem constantCoeff_completeBellSeries (x : ℕ → R) :
    PowerSeries.constantCoeff (completeBellSeries x) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_completeBellSeries]; simp

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`PowerSeries.completeBellSeries`. -/
@[simp]
theorem map_completeBellSeries {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (x : ℕ → R) :
    PowerSeries.map f (completeBellSeries x) = completeBellSeries (fun m ↦ f (x m)) := by
  ext n; simp [RingHom.map_rat_algebraMap, Combinatorics.map_completeBellPoly]

/-- Rescaling the indeterminate in `PowerSeries.completeBellSeries x` scales `x k` by `c ^ k`. -/
theorem rescale_completeBellSeries (c : R) (x : ℕ → R) :
    PowerSeries.rescale c (completeBellSeries x) = completeBellSeries (fun k ↦ c ^ k * x k) := by
  ext n
  simp only [PowerSeries.coeff_rescale, coeff_completeBellSeries,
    Combinatorics.completeBellPoly_smul_pow]
  ring

/-- Formal exponential Bell generating identity (Faà di Bruno exponential composition):
$\exp(E_x(X)) = \sum_{n=0}^{\infty} \frac{B_n(x)}{n!} X^n$. -/
theorem subst_exp_expGenSeries_eq_completeBellSeries (x : ℕ → R) :
    (PowerSeries.exp R).subst (expGenSeries x) = completeBellSeries x := by
  ext n
  rw [PowerSeries.coeff_subst_eq_sum_range _ (constantCoeff_expGenSeries x) n,
    coeff_completeBellSeries, Combinatorics.completeBellPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 := coeff_inv_factorial_smul_expGenSeries_pow n k x
  rw [PowerSeries.coeff_smul, smul_eq_mul] at h1
  rw [PowerSeries.coeff_exp, one_div, smul_eq_mul, h1]

/-- Formal logarithmic inversion for complete Bell series:
$\log\bigl(\sum_{n \ge 0} \frac{B_n(x)}{n!} X^n\bigr) = E_x(X)$. -/
theorem logOf_completeBellSeries (x : ℕ → R) :
    PowerSeries.logOf (completeBellSeries x) = expGenSeries x := by
  rw [← subst_exp_expGenSeries_eq_completeBellSeries,
    PowerSeries.logOf_subst_exp (constantCoeff_expGenSeries x)]

/-- Coefficient extraction form of `PowerSeries.subst_exp_expGenSeries_eq_completeBellSeries`:
$n! \cdot [X^n]\exp(E_x(X)) = B_n(x)$. -/
theorem factorial_mul_coeff_subst_exp_expGenSeries (n : ℕ) (x : ℕ → R) :
    algebraMap ℚ R (n.factorial : ℚ) *
        PowerSeries.coeff n ((PowerSeries.exp R).subst (expGenSeries x)) =
      Combinatorics.completeBellPoly n x := by
  rw [subst_exp_expGenSeries_eq_completeBellSeries, coeff_completeBellSeries, ← mul_assoc,
    ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

end CompleteBellSeries

end PowerSeries

namespace Combinatorics

section Touchard

/-- The $n$-th Touchard (exponential) polynomial
$T_n(x) = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k} x^k$ over any semiring $R$. -/
@[expose] def touchardBellPoly {R : Type*} [Semiring R] (n : ℕ) (x : R) : R :=
  ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : R) * x ^ k

/-- Definitional unfolding of `Combinatorics.touchardBellPoly`. -/
theorem touchardBellPoly_def {R : Type*} [Semiring R] (n : ℕ) (x : R) :
    touchardBellPoly n x = ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : R) * x ^ k := rfl

/-- Base evaluation $T_0(x) = 1$. -/
@[simp, grind =]
theorem touchardBellPoly_zero {R : Type*} [Semiring R] (x : R) : touchardBellPoly 0 x = 1 := by
  simp [touchardBellPoly_def]

/-- Ring homomorphism compatibility of `Combinatorics.touchardBellPoly`. -/
theorem map_touchardBellPoly {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (n : ℕ) (x : R) :
    f (touchardBellPoly n x) = touchardBellPoly n (f x) := by
  rw [touchardBellPoly_def, touchardBellPoly_def, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, map_natCast, map_pow]

private lemma nat_stirlingSecond_succ_succ_eq_sum_choose (n k : ℕ) :
    Nat.stirlingSecond (n + 1) (k + 1) =
      ∑ j ∈ Finset.range (n + 1), n.choose j * Nat.stirlingSecond (n - j) k := by
  have hq := incompleteBellPoly_succ_succ n k (fun _ ↦ (1 : ℚ))
  simp only [incompleteBellPoly_const_one, mul_one] at hq
  exact_mod_cast hq

/-- Constant-sequence specialization: $B_n(x, x, \dots) = T_n(x)$ over any commutative
semiring $R$. -/
theorem completeBellPoly_const_eq_touchardBellPoly {R : Type*} [CommSemiring R]
    (n : ℕ) (x : R) :
    completeBellPoly n (fun _ ↦ x) = touchardBellPoly n x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hT : touchardBellPoly (m + 1) x =
          ∑ j ∈ Finset.range (m + 1), (m.choose j : R) * x * touchardBellPoly (m - j) x := by
        rw [touchardBellPoly_def, Finset.sum_range_succ']
        simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, pow_zero, zero_mul, add_zero]
        have hstep : ∀ k ∈ Finset.range (m + 1),
            (Nat.stirlingSecond (m + 1) (k + 1) : R) * x ^ (k + 1) =
              ∑ j ∈ Finset.range (m + 1),
                (m.choose j : R) * x * ((Nat.stirlingSecond (m - j) k : R) * x ^ k) := by
          intro k _
          rw [nat_stirlingSecond_succ_succ_eq_sum_choose, Nat.cast_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Nat.cast_mul, pow_succ']; ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [← Finset.mul_sum, touchardBellPoly_def]
        congr 1; symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hknot ↦ ?_
        rw [Finset.mem_range] at hk hknot
        rw [Nat.stirlingSecond_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
      rw [completeBellPoly_succ_eq_sum_choose, hT]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [ih (m - j) (by omega)]

end Touchard

end Combinatorics

/-! ### Formal power series reciprocal Bell expansion -/

namespace PowerSeries

section ReciprocalBell

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Formal reciprocal Bell expansion of $(1 + E_x(X))^{-1}$:
$$\bigl(1 + E_x(X)\bigr)^{-1} =
  1 + \sum_{n=1}^{\infty} \frac{1}{n!} \left(\sum_{k=1}^{n} (-1)^k k!\, B_{n, k}(x)\right) X^n.$$ -/
theorem invOfUnit_one_add_expGenSeries_eq (x : ℕ → R) :
    PowerSeries.invOfUnit (1 + expGenSeries x) 1 =
      1 + PowerSeries.mk fun n ↦
        if n = 0 then 0
        else algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
          ∑ k ∈ Finset.Icc 1 n, (-1 : R) ^ k * (k.factorial : R) *
            Combinatorics.incompleteBellPoly n k x := by
  let g : R⟦X⟧ := PowerSeries.mk fun k ↦ (-1 : R) ^ k
  have hgeom : (1 + X : R⟦X⟧) * g = 1 := by
    ext n; cases n with
    | zero => simp [g, add_mul]
    | succ n =>
      rw [add_mul, one_mul, map_add, coeff_succ_X_mul, coeff_one,
        ite_eq_right (Nat.succ_ne_zero n)]
      simp only [g, coeff_mk, pow_succ]; ring
  let G : R⟦X⟧ :=
    1 + PowerSeries.mk fun n ↦ if n = 0 then 0 else algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
      ∑ k ∈ Finset.Icc 1 n, (-1 : R) ^ k * (k.factorial : R) *
        Combinatorics.incompleteBellPoly n k x
  have hG : g.subst (expGenSeries x) = G := by
    ext n; rw [PowerSeries.coeff_subst_eq_sum_range _ (constantCoeff_expGenSeries x) n]
    cases n with
    | zero => simp [g, G]
    | succ m =>
      rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos (m + 1)),
        show Finset.Ico 1 (m + 1 + 1) = Finset.Icc 1 (m + 1) by ext; simp]
      have h0 : coeff 0 g • coeff (m + 1) ((expGenSeries x) ^ 0) = 0 := by simp
      have hG_c : coeff (m + 1) G = algebraMap ℚ R (((m + 1).factorial : ℚ)⁻¹) *
          ∑ k ∈ Finset.Icc 1 (m + 1), (-1 : R) ^ k * (k.factorial : R) *
            Combinatorics.incompleteBellPoly (m + 1) k x := by simp [G]
      rw [h0, zero_add, hG_c, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk_c : (k.factorial : R) * algebraMap ℚ R ((k.factorial : ℚ)⁻¹) = 1 := by
        rw [← map_natCast (algebraMap ℚ R), ← map_mul, mul_inv_cancel₀ hk0, map_one]
      have hbell := coeff_inv_factorial_smul_expGenSeries_pow (m + 1) k x
      rw [coeff_smul, smul_eq_mul] at hbell
      calc
        coeff k g • coeff (m + 1) ((expGenSeries x) ^ k)
          = (-1 : R) ^ k * ((k.factorial : R) *
              (algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * coeff (m + 1) ((expGenSeries x) ^ k))) := by
            rw [smul_eq_mul, coeff_mk, ← mul_assoc (k.factorial : R), hk_c, one_mul]
        _ = algebraMap ℚ R (((m + 1).factorial : ℚ)⁻¹) *
              ((-1 : R) ^ k * (k.factorial : R) *
                Combinatorics.incompleteBellPoly (m + 1) k x) := by rw [hbell]; ring
  have hsub := hasSubst_expGenSeries x
  have hprod : (1 + expGenSeries x) * G = 1 := by
    rw [← hG, show 1 + expGenSeries x = (1 + X : R⟦X⟧).subst (expGenSeries x) by
      rw [subst_add hsub, subst_one, subst_X hsub], ← subst_mul hsub, hgeom, subst_one]
  have hconst : constantCoeff (1 + expGenSeries x) = ((1 : Rˣ) : R) := by simp
  calc
    PowerSeries.invOfUnit (1 + expGenSeries x) 1
      = PowerSeries.invOfUnit (1 + expGenSeries x) 1 * ((1 + expGenSeries x) * G) := by
        rw [hprod, mul_one]
    _ = G := by rw [← mul_assoc, invOfUnit_mul _ 1 hconst, one_mul]

/-- Coefficient formula for $(1 + E_x(X))^{-1}$ at every positive degree $n \ge 1$. -/
theorem coeff_invOfUnit_one_add_expGenSeries {n : ℕ} (hn : 1 ≤ n) (x : ℕ → R) :
    PowerSeries.coeff n (PowerSeries.invOfUnit (1 + expGenSeries x) 1) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
        ∑ k ∈ Finset.Icc 1 n, (-1 : R) ^ k * (k.factorial : R) *
          Combinatorics.incompleteBellPoly n k x := by
  rw [invOfUnit_one_add_expGenSeries_eq, map_add, coeff_one,
    ite_eq_right (Nat.ne_of_gt hn), zero_add, coeff_mk, ite_eq_right (Nat.ne_of_gt hn)]

end ReciprocalBell

end PowerSeries

/-! ### Non-vacuity and separation witness -/

namespace Combinatorics

private lemma coeff_two_invOfUnit_witness (x : ℕ → ℚ) :
    PowerSeries.coeff 2 (PowerSeries.invOfUnit (1 + PowerSeries.expGenSeries x) 1) =
      x 1 ^ 2 - x 2 / 2 := by
  rw [PowerSeries.coeff_invOfUnit_one_add_expGenSeries (by decide : 1 ≤ 2),
    show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
    incompleteBellPoly_two_one, incompleteBellPoly_two_two]
  simp only [eq_ratCast, Rat.cast_inv, Rat.cast_natCast, Nat.factorial]
  ring

/- Non-vacuity and separation witness on `ℚ`: exhibits `Nontrivial ℚ`, distinct incomplete Bell
evaluations $B_{3, 2}(1, 2, 3, \dots) = 6 \ne 3 = B_{3, 2}(1, 1, \dots) =
\genfrac{\{}{\}}{0pt}{}{3}{2}$, complete/Touchard agreement $B_3(1, 1, \dots) = 5 = T_3(1)$, and
degree-$2$ reciprocal Bell coefficients for both sequences. -/
example :
    Nontrivial ℚ ∧
      incompleteBellPoly 3 2 (fun i ↦ (i : ℚ)) = 6 ∧
      incompleteBellPoly 3 2 (fun _ ↦ (1 : ℚ)) = 3 ∧
      incompleteBellPoly 3 2 (fun _ ↦ (1 : ℚ)) = (Nat.stirlingSecond 3 2 : ℚ) ∧
      completeBellPoly 3 (fun _ ↦ (1 : ℚ)) = 5 ∧
      completeBellPoly 3 (fun _ ↦ (1 : ℚ)) = touchardBellPoly 3 (1 : ℚ) ∧
      PowerSeries.coeff 2
          (PowerSeries.invOfUnit (1 + PowerSeries.expGenSeries (fun _ ↦ (1 : ℚ))) 1) = 1 / 2 ∧
      PowerSeries.coeff 2
          (PowerSeries.invOfUnit (1 + PowerSeries.expGenSeries (fun i ↦ (i : ℚ))) 1) = 0 := by
  refine ⟨inferInstance, ?_, ?_, incompleteBellPoly_const_one 3 2, ?_,
    completeBellPoly_const_eq_touchardBellPoly 3 (1 : ℚ), ?_, ?_⟩
  · rw [incompleteBellPoly_three_two]; norm_num
  · rw [incompleteBellPoly_three_two]; norm_num
  · rw [completeBellPoly_three]; norm_num
  · rw [coeff_two_invOfUnit_witness]; norm_num
  · rw [coeff_two_invOfUnit_witness]; norm_num

end Combinatorics

module

public import PaperLib.Combinatorics.Enumerative.FelPolynomial.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling

import PaperLib.NumberTheory.BernoulliPolynomial.DilcherConvolution

/-!
# Generalized (Nörlund) Bernoulli Numbers

This module develops the integer-order generalized (Nörlund) Bernoulli numbers
$B_n^{(m)} \in \mathbb{Q}$ ($m \in \mathbb{Z}$) and the mutually inverse units
`PowerSeries.bernoulliPowerSeriesUnit` and `Bernoulli.expDivXUnit` built on the divided exponential
series `PaperLib.PowerSeries.dividedExp` in `PaperLib.Combinatorics.Enumerative.FelPolynomial.Basic`
and Euler's differential relation `PowerSeries.bernoulliPowerSeries_sq`.

## References

* Said Zriaa, Mohammed Mouçouf, *Explicit, recurrent, determinantal expressions of the $k$th
  power of formal power series and applications to the generalized Bernoulli numbers*,
  arXiv:2305.06072 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped PowerSeries

namespace Bernoulli

section ExpDivX

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The divided exponential power series
$\frac{e^X - 1}{X} = \sum_{n=0}^{\infty} \frac{X^n}{(n + 1)!} \in R\llbracket X \rrbracket$
over a commutative $\mathbb{Q}$-algebra $R$. -/
@[expose]
def expDivX : R⟦X⟧ :=
  PaperLib.PowerSeries.dividedExp R

/-- Definitional formula for `Bernoulli.expDivX`. -/
theorem expDivX_def :
    expDivX R = PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) :=
  PaperLib.PowerSeries.dividedExp_def

variable {R}

/-- Extracting the $n$-th coefficient of `Bernoulli.expDivX R` yields
$\frac{1}{(n + 1)!}$ in $R$. -/
@[simp, grind =]
theorem coeff_expDivX (n : ℕ) :
    PowerSeries.coeff n (expDivX R) = algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) :=
  PaperLib.PowerSeries.coeff_dividedExp n

variable (R) in
/-- Constant term of `Bernoulli.expDivX R`: $[X^0] \frac{e^X - 1}{X} = 1$. -/
@[simp, grind =]
theorem constantCoeff_expDivX : PowerSeries.constantCoeff (expDivX R) = 1 :=
  PaperLib.PowerSeries.constantCoeff_dividedExp

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `Bernoulli.expDivX`. -/
@[simp]
theorem map_expDivX {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    PowerSeries.map f (expDivX R) = expDivX S :=
  PaperLib.PowerSeries.map_dividedExp f

variable (R)

/-- Multiplying `Bernoulli.expDivX R` by `PowerSeries.X` recovers `PowerSeries.exp R - 1`. -/
theorem X_mul_expDivX :
    (PowerSeries.X : R⟦X⟧) * expDivX R = PowerSeries.exp R - 1 :=
  PaperLib.PowerSeries.X_mul_dividedExp_eq_exp_sub_one R

/-- The divided exponential series is the left inverse of `bernoulliPowerSeries R` in
$R\llbracket X \rrbracket$. -/
theorem expDivX_mul_bernoulliPowerSeries :
    expDivX R * bernoulliPowerSeries R = 1 :=
  PaperLib.PowerSeries.dividedExp_mul_bernoulliPowerSeries R

/-- The Bernoulli power series is the left inverse of `Bernoulli.expDivX R` in
$R\llbracket X \rrbracket$. -/
theorem bernoulliPowerSeries_mul_expDivX :
    bernoulliPowerSeries R * expDivX R = 1 :=
  PaperLib.PowerSeries.bernoulliPowerSeries_mul_dividedExp R

end ExpDivX

end Bernoulli

namespace PowerSeries

section Units

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The Bernoulli exponential generating series `bernoulliPowerSeries R` packaged as a unit in
$(R\llbracket X \rrbracket)^\times$, with inverse `Bernoulli.expDivX R`. -/
@[expose]
def bernoulliPowerSeriesUnit : (R⟦X⟧)ˣ where
  val := bernoulliPowerSeries R
  inv := Bernoulli.expDivX R
  val_inv := Bernoulli.bernoulliPowerSeries_mul_expDivX R
  inv_val := Bernoulli.expDivX_mul_bernoulliPowerSeries R

/-- Definitional formula for `PowerSeries.bernoulliPowerSeriesUnit`. -/
theorem bernoulliPowerSeriesUnit_def :
    bernoulliPowerSeriesUnit R =
      ⟨bernoulliPowerSeries R, Bernoulli.expDivX R,
        Bernoulli.bernoulliPowerSeries_mul_expDivX R,
        Bernoulli.expDivX_mul_bernoulliPowerSeries R⟩ :=
  rfl

/-- Underlying power series of `PowerSeries.bernoulliPowerSeriesUnit R`. -/
@[simp, grind =]
theorem val_bernoulliPowerSeriesUnit :
    ((bernoulliPowerSeriesUnit R : (R⟦X⟧)ˣ) : R⟦X⟧) = bernoulliPowerSeries R :=
  rfl

end Units

end PowerSeries

namespace Bernoulli

section Units

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The divided exponential power series `Bernoulli.expDivX R` packaged as a unit in
$(R\llbracket X \rrbracket)^\times$, inverse to `PowerSeries.bernoulliPowerSeriesUnit R`. -/
@[expose]
def expDivXUnit : (R⟦X⟧)ˣ where
  val := expDivX R
  inv := bernoulliPowerSeries R
  val_inv := expDivX_mul_bernoulliPowerSeries R
  inv_val := bernoulliPowerSeries_mul_expDivX R

/-- Definitional formula for `Bernoulli.expDivXUnit`. -/
theorem expDivXUnit_def :
    expDivXUnit R =
      ⟨expDivX R, bernoulliPowerSeries R,
        expDivX_mul_bernoulliPowerSeries R,
        bernoulliPowerSeries_mul_expDivX R⟩ :=
  rfl

/-- Underlying power series of `Bernoulli.expDivXUnit R`. -/
@[simp, grind =]
theorem val_expDivXUnit :
    ((expDivXUnit R : (R⟦X⟧)ˣ) : R⟦X⟧) = expDivX R :=
  rfl

/-- The multiplicative inverse of `PowerSeries.bernoulliPowerSeriesUnit R` is
`Bernoulli.expDivXUnit R`. -/
theorem inv_bernoulliPowerSeriesUnit :
    (PowerSeries.bernoulliPowerSeriesUnit R)⁻¹ = expDivXUnit R :=
  Units.ext rfl

/-- The multiplicative inverse of `Bernoulli.expDivXUnit R` is
`PowerSeries.bernoulliPowerSeriesUnit R`. -/
theorem inv_expDivXUnit :
    (expDivXUnit R)⁻¹ = PowerSeries.bernoulliPowerSeriesUnit R :=
  Units.ext rfl

end Units

section GeneralizedNumbers

/-- The $n$-th generalized (Nörlund) Bernoulli number $B_n^{(m)} \in \mathbb{Q}$ of integer order
$m \in \mathbb{Z}$, defined via integer powers of `PowerSeries.bernoulliPowerSeriesUnit ℚ`. -/
@[expose]
noncomputable def generalized (m : ℤ) (n : ℕ) : ℚ :=
  (n.factorial : ℚ) *
    PowerSeries.coeff n
      (((PowerSeries.bernoulliPowerSeriesUnit ℚ ^ m : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧))

/-- Definitional formula for `Bernoulli.generalized`. -/
theorem generalized_def (m : ℤ) (n : ℕ) :
    generalized m n =
      (n.factorial : ℚ) *
        PowerSeries.coeff n
          (((PowerSeries.bernoulliPowerSeriesUnit ℚ ^ m : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧)) :=
  rfl

private lemma map_bernoulliPowerSeries {R : Type*} [CommRing R] [Algebra ℚ R] :
    PowerSeries.map (algebraMap ℚ R) (bernoulliPowerSeries ℚ) = bernoulliPowerSeries R := by
  ext n
  simp [bernoulliPowerSeries]

private lemma map_bernoulliPowerSeriesUnit_zpow {R : Type*} [CommRing R] [Algebra ℚ R] (m : ℤ) :
    PowerSeries.map (algebraMap ℚ R)
        (((PowerSeries.bernoulliPowerSeriesUnit ℚ ^ m : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧)) =
      ((PowerSeries.bernoulliPowerSeriesUnit R ^ m : (R⟦X⟧)ˣ) : R⟦X⟧) := by
  let φ : (ℚ⟦X⟧)ˣ →* (R⟦X⟧)ˣ := Units.map (PowerSeries.map (algebraMap ℚ R)).toMonoidHom
  have hφ : φ (PowerSeries.bernoulliPowerSeriesUnit ℚ) =
      PowerSeries.bernoulliPowerSeriesUnit R :=
    Units.ext (map_bernoulliPowerSeries (R := R))
  have hpow : φ (PowerSeries.bernoulliPowerSeriesUnit ℚ ^ m) =
      PowerSeries.bernoulliPowerSeriesUnit R ^ m := by
    rw [map_zpow, hφ]
  exact congrArg Units.val hpow

/-- Generating series bridge over any commutative $\mathbb{Q}$-algebra $R$:
$[X^n]\bigl(\frac{X}{e^X - 1}\bigr)^m = \frac{B_n^{(m)}}{n!}$ in $R$. -/
theorem coeff_bernoulliPowerSeriesUnit_zpow {R : Type*} [CommRing R] [Algebra ℚ R]
    (m : ℤ) (n : ℕ) :
    PowerSeries.coeff n (((PowerSeries.bernoulliPowerSeriesUnit R ^ m : (R⟦X⟧)ˣ) : R⟦X⟧)) =
      algebraMap ℚ R (generalized m n / (n.factorial : ℚ)) := by
  rw [← map_bernoulliPowerSeriesUnit_zpow, PowerSeries.coeff_map, generalized_def,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Generating series bridge for negative integer powers of `Bernoulli.expDivXUnit R` over any
commutative $\mathbb{Q}$-algebra $R$:
$[X^n]\bigl(\frac{e^X - 1}{X}\bigr)^{-m} = \frac{B_n^{(m)}}{n!}$ in $R$. -/
theorem coeff_expDivXUnit_neg_zpow {R : Type*} [CommRing R] [Algebra ℚ R]
    (m : ℤ) (n : ℕ) :
    PowerSeries.coeff n (((expDivXUnit R ^ (-m) : (R⟦X⟧)ˣ) : R⟦X⟧)) =
      algebraMap ℚ R (generalized m n / (n.factorial : ℚ)) := by
  have heq : expDivXUnit R ^ (-m) = PowerSeries.bernoulliPowerSeriesUnit R ^ m := by
    rw [← inv_bernoulliPowerSeriesUnit, zpow_neg, inv_zpow, inv_inv]
  rw [heq, coeff_bernoulliPowerSeriesUnit_zpow]

/-- At degree $n = 0$, the generalized Bernoulli number is $B_0^{(m)} = 1$ for every
$m \in \mathbb{Z}$. -/
@[simp, grind =]
theorem generalized_zero_right (m : ℤ) : generalized m 0 = 1 := by
  rw [generalized_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff]
  let φ : (ℚ⟦X⟧)ˣ →* ℚˣ := Units.map (PowerSeries.constantCoeff (R := ℚ)).toMonoidHom
  have hφ : φ (PowerSeries.bernoulliPowerSeriesUnit ℚ) = 1 := by
    ext
    change PowerSeries.constantCoeff (bernoulliPowerSeries ℚ) = 1
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, bernoulliPowerSeries,
      PowerSeries.coeff_mk]
    norm_num
  have hpow : φ (PowerSeries.bernoulliPowerSeriesUnit ℚ ^ m) = 1 := by
    rw [map_zpow, hφ, one_zpow]
  exact congrArg Units.val hpow

/-- At order $m = 0$, $B_n^{(0)} = \delta_{n, 0}$. -/
@[simp, grind =]
theorem generalized_zero_left (n : ℕ) : generalized 0 n = if n = 0 then 1 else 0 := by
  rw [generalized_def, zpow_zero, Units.val_one, PowerSeries.coeff_one]
  cases n <;> simp

/-- At order $m = 1$, $B_n^{(1)}$ coincides with the classical Bernoulli number `bernoulli n`. -/
@[simp, grind =]
theorem generalized_one_left (n : ℕ) : generalized 1 n = bernoulli n := by
  rw [generalized_def, zpow_one, PowerSeries.val_bernoulliPowerSeriesUnit, bernoulliPowerSeries,
    PowerSeries.coeff_mk, Algebra.algebraMap_self, RingHom.id_apply,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- At order $m = -1$, $B_n^{(-1)} = \frac{1}{n + 1}$. -/
@[simp, grind =]
theorem generalized_neg_one_left (n : ℕ) : generalized (-1) n = 1 / (n + 1 : ℚ) := by
  rw [generalized_def, zpow_neg_one, inv_bernoulliPowerSeriesUnit, val_expDivXUnit,
    coeff_expDivX, Algebra.algebraMap_self, RingHom.id_apply, Nat.factorial_succ, Nat.cast_mul]
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  push_cast
  field_simp

private lemma generalized_add_left_aux (k m : ℤ) (n : ℕ) :
    generalized (k + m) n =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℚ) * generalized k i * generalized m (n - i) := by
  rw [generalized_def, zpow_add, Units.val_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ n := Finset.mem_range_succ_iff.mp hi
  rw [coeff_bernoulliPowerSeriesUnit_zpow, coeff_bernoulliPowerSeriesUnit_zpow,
    Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply]
  have hch : (n.choose i : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ) =
      (n.factorial : ℚ) := mod_cast Nat.choose_mul_factorial_mul_factorial hle
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))]
  linear_combination -(generalized k i * generalized m (n - i)) * hch

/-- At degree $n = 1$, the generalized Bernoulli number is $B_1^{(m)} = -\frac{m}{2}$ for every
$m \in \mathbb{Z}$. -/
@[simp, grind =]
theorem generalized_one_right (m : ℤ) : generalized m 1 = -(m : ℚ) / 2 := by
  refine Int.induction_on m ?_ ?_ ?_
  · simp
  · intro i ih
    have h := generalized_add_left_aux (i : ℤ) 1 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
      Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, Nat.sub_self, generalized_zero_right,
      mul_one, generalized_one_left, bernoulli_zero, bernoulli_one] at h
    rw [h, ih]
    push_cast
    ring
  · intro i ih
    have h := generalized_add_left_aux (-(i : ℤ)) (-1) 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
      Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, Nat.sub_self, generalized_zero_right,
      mul_one, generalized_neg_one_left] at h
    rw [sub_eq_add_neg, h, ih]
    push_cast
    ring

/-- Binomial convolution additivity in the order parameter:
$B_n^{(k + m)} = \sum_{i=0}^n \binom{n}{i} B_i^{(k)} B_{n - i}^{(m)}$ for all
$k, m \in \mathbb{Z}$ and $n \in \mathbb{N}$. -/
theorem generalized_add_left (k m : ℤ) (n : ℕ) :
    generalized (k + m) n =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℚ) * generalized k i * generalized m (n - i) :=
  generalized_add_left_aux k m n

end GeneralizedNumbers

end Bernoulli

namespace PowerSeries

/-- Formal derivative power rule for integer powers of a unit power series $u \in (R\llbracket X
\rrbracket)^\times$: $\frac{\mathrm{d}}{\mathrm{d}X} (u^k) = k u^{k - 1} u'$ for all
$k \in \mathbb{Z}$. -/
theorem derivative_units_zpow {R : Type*} [CommRing R] (u : (R⟦X⟧)ˣ) (k : ℤ) :
    d⁄dX ((u ^ k : (R⟦X⟧)ˣ) : R⟦X⟧) =
      C (k : R) * ((u ^ (k - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) * d⁄dX (u : R⟦X⟧) := by
  refine Int.induction_on k ?_ ?_ ?_
  · simp
  · intro i ih
    let m : ℤ := (i : ℤ)
    change d⁄dX ((u ^ (m + 1) : (R⟦X⟧)ˣ) : R⟦X⟧) =
      C ((m + 1 : ℤ) : R) * ((u ^ (m + 1 - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) * d⁄dX (u : R⟦X⟧)
    rw [zpow_add, zpow_one, Units.val_mul, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul]
    have hu : (u : R⟦X⟧) * ((u ^ (m - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) =
        ((u ^ m : (R⟦X⟧)ˣ) : R⟦X⟧) := by
      rw [← Units.val_mul, mul_comm u, ← zpow_add_one, sub_add_cancel]
    have hsub : ((u ^ (m + 1 - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) = ((u ^ m : (R⟦X⟧)ˣ) : R⟦X⟧) := by
      rw [add_sub_cancel_right]
    rw [hsub, Int.cast_add, Int.cast_one, map_add, map_one]
    linear_combination (C (m : R) * d⁄dX (u : R⟦X⟧)) * hu
  · intro i ih
    let m : ℤ := -(i : ℤ)
    change d⁄dX ((u ^ (m - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) =
      C ((m - 1 : ℤ) : R) * ((u ^ (m - 1 - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) * d⁄dX (u : R⟦X⟧)
    have hmul : (((u ^ (m - 1) : (R⟦X⟧)ˣ) : R⟦X⟧)) * (u : R⟦X⟧) =
        ((u ^ m : (R⟦X⟧)ˣ) : R⟦X⟧) := by
      rw [← Units.val_mul, ← zpow_add_one, sub_add_cancel]
    have hd := congrArg (PowerSeries.derivative (R := R)) hmul
    rw [Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul] at hd
    have hstep : (u : R⟦X⟧) * d⁄dX ((u ^ (m - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) =
        C ((m - 1 : ℤ) : R) * ((u ^ (m - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) * d⁄dX (u : R⟦X⟧) := by
      rw [Int.cast_sub, Int.cast_one, map_sub, map_one]
      linear_combination hd
    have hres := congrArg (((u⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) * ·) hstep
    have hinv1 : ((u⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) * (u : R⟦X⟧) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hinv2 : ((u⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) * ((u ^ (m - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) =
        ((u ^ (m - 1 - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) := by
      rw [← Units.val_mul, ← zpow_neg_one, ← zpow_add, add_comm (-1 : ℤ) (m - 1),
        ← sub_eq_add_neg]
    rw [← mul_assoc, hinv1, one_mul] at hres
    rw [hres]
    linear_combination (C ((m - 1 : ℤ) : R) * d⁄dX (u : R⟦X⟧)) * hinv2

end PowerSeries

namespace Bernoulli

section OrderShiftAndStirling

/-- Differential equation satisfied by integer powers of `PowerSeries.bernoulliPowerSeriesUnit R`
over any commutative $\mathbb{Q}$-algebra $R$: for every $k \in \mathbb{Z}$,
$k B(X)^{k + 1} = k(1 - X) B(X)^k - X \frac{\mathrm{d}}{\mathrm{d}X}(B(X)^k)$. -/
theorem intCast_smul_bernoulliPowerSeriesUnit_zpow_add_one (R : Type*) [CommRing R]
    [Algebra ℚ R] (k : ℤ) :
    (k : R) • ((PowerSeries.bernoulliPowerSeriesUnit R ^ (k + 1) : (R⟦X⟧)ˣ) : R⟦X⟧) =
      (k : R) • (1 - PowerSeries.X) *
          ((PowerSeries.bernoulliPowerSeriesUnit R ^ k : (R⟦X⟧)ˣ) : R⟦X⟧) -
        PowerSeries.X *
          PowerSeries.derivative
            ((PowerSeries.bernoulliPowerSeriesUnit R ^ k : (R⟦X⟧)ˣ) : R⟦X⟧) := by
  let u := PowerSeries.bernoulliPowerSeriesUnit R
  have hsq : (u : R⟦X⟧) * (u : R⟦X⟧) =
      (1 - PowerSeries.X) * (u : R⟦X⟧) - PowerSeries.X * PowerSeries.derivative (u : R⟦X⟧) := by
    simpa [u] using PowerSeries.bernoulliPowerSeries_sq R
  have hmul : PowerSeries.X * PowerSeries.derivative (u : R⟦X⟧) =
      (1 - PowerSeries.X) * (u : R⟦X⟧) - (u : R⟦X⟧) * (u : R⟦X⟧) := by
    linear_combination hsq
  have h1 : ((u ^ (k - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) * (u : R⟦X⟧) =
      ((u ^ k : (R⟦X⟧)ˣ) : R⟦X⟧) := by
    rw [← Units.val_mul, ← zpow_add_one, sub_add_cancel]
  have h2 : ((u ^ (k - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) * ((u : R⟦X⟧) * (u : R⟦X⟧)) =
      ((u ^ (k + 1) : (R⟦X⟧)ˣ) : R⟦X⟧) := by
    rw [← mul_assoc, h1, ← Units.val_mul, ← zpow_add_one]
  rw [PowerSeries.derivative_units_zpow u k, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]
  calc
    PowerSeries.C (k : R) * ((u ^ (k + 1) : (R⟦X⟧)ˣ) : R⟦X⟧)
        = PowerSeries.C (k : R) * ((u ^ (k - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) *
            ((u : R⟦X⟧) * (u : R⟦X⟧)) := by rw [← h2]; ring
    _ = PowerSeries.C (k : R) * (1 - PowerSeries.X) *
            (((u ^ (k - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) * (u : R⟦X⟧)) -
          PowerSeries.C (k : R) * ((u ^ (k - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) *
            (PowerSeries.X * PowerSeries.derivative (u : R⟦X⟧)) := by
          rw [hmul]; ring
    _ = PowerSeries.C (k : R) * (1 - PowerSeries.X) * ((u ^ k : (R⟦X⟧)ˣ) : R⟦X⟧) -
          PowerSeries.X *
            (PowerSeries.C (k : R) * ((u ^ (k - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) *
              PowerSeries.derivative (u : R⟦X⟧)) := by
          rw [h1]; ring

/-- Nörlund's order-shift differential recurrence: for every nonzero $k \in \mathbb{Z}$ and
every $n \in \mathbb{N}$,
$B_n^{(k + 1)} = \left(1 - \frac{n}{k}\right) B_n^{(k)} - n B_{n - 1}^{(k)}$. -/
theorem generalized_succ_order {k : ℤ} (hk : k ≠ 0) (n : ℕ) :
    generalized (k + 1) n =
      (1 - (n : ℚ) / k) * generalized k n - (n : ℚ) * generalized k (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    have hcoeff := congrArg (PowerSeries.coeff (m + 1))
      (intCast_smul_bernoulliPowerSeriesUnit_zpow_add_one ℚ k)
    simp only [smul_mul_assoc, sub_mul, one_mul, map_sub, PowerSeries.coeff_smul, smul_eq_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at hcoeff
    rw [coeff_bernoulliPowerSeriesUnit_zpow, coeff_bernoulliPowerSeriesUnit_zpow,
      coeff_bernoulliPowerSeriesUnit_zpow, Algebra.algebraMap_self, RingHom.id_apply,
      RingHom.id_apply, RingHom.id_apply] at hcoeff
    have hk0 : (k : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hfac : ((m + 1).factorial : ℚ) = ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) := by
      exact_mod_cast Nat.factorial_succ m
    rw [hfac] at hcoeff
    rw [Nat.add_sub_cancel]
    push_cast at hcoeff ⊢
    field_simp [hk0, hm0] at hcoeff ⊢
    linarith

/-- Multiplication of powers: $X^k \bigl(\frac{e^X - 1}{X}\bigr)^k = (e^X - 1)^k$ in
$R\llbracket X \rrbracket$. -/
theorem X_pow_mul_expDivX_pow (R : Type*) [CommRing R] [Algebra ℚ R] (k : ℕ) :
    (PowerSeries.X : R⟦X⟧) ^ k * expDivX R ^ k = (PowerSeries.exp R - 1) ^ k := by
  rw [← mul_pow, X_mul_expDivX]

private lemma coeff_exp_sub_one_pow (n : ℕ) :
    ∀ k : ℕ, PowerSeries.coeff n ((PowerSeries.exp ℚ - 1) ^ k) =
      (k.factorial : ℚ) * (Nat.stirlingSecond n k : ℚ) / (n.factorial : ℚ) := by
  induction n with
  | zero =>
    intro k
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, map_sub, PowerSeries.constantCoeff_exp,
      map_one, sub_self, Nat.factorial_zero, Nat.cast_one, div_one]
    cases k with
    | zero => simp
    | succ k => simp [Nat.stirlingSecond_zero_succ]
  | succ n ih =>
    intro k
    cases k with
    | zero => simp [Nat.stirlingSecond_succ_zero]
    | succ k =>
      have hd : PowerSeries.derivative ((PowerSeries.exp ℚ - 1) ^ (k + 1)) =
          ((k + 1 : ℕ) : ℚ⟦X⟧) * (PowerSeries.exp ℚ - 1) ^ (k + 1) +
            ((k + 1 : ℕ) : ℚ⟦X⟧) * (PowerSeries.exp ℚ - 1) ^ k := by
        rw [PowerSeries.derivative_pow, map_sub, PowerSeries.derivative_exp,
          Derivation.map_one_eq_zero, sub_zero, Nat.add_sub_cancel]
        ring
      have hcd := PowerSeries.coeff_derivative ((PowerSeries.exp ℚ - 1) ^ (k + 1)) n
      rw [hd, map_add, ← map_natCast (PowerSeries.C (R := ℚ)), PowerSeries.coeff_C_mul,
        PowerSeries.coeff_C_mul, ih (k + 1), ih k] at hcd
      have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hst : (Nat.stirlingSecond (n + 1) (k + 1) : ℚ) =
          ((k + 1 : ℕ) : ℚ) * (Nat.stirlingSecond n (k + 1) : ℚ) +
            (Nat.stirlingSecond n k : ℚ) := by
        exact_mod_cast Nat.stirlingSecond_succ_succ n k
      have hkfac : ((k + 1).factorial : ℚ) = ((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) := by
        exact_mod_cast Nat.factorial_succ k
      have hnfac : ((n + 1).factorial : ℚ) = ((n + 1 : ℕ) : ℚ) * (n.factorial : ℚ) := by
        exact_mod_cast Nat.factorial_succ n
      rw [hnfac, hst]
      field_simp [hn1, hnf] at hcd ⊢
      rw [hkfac] at hcd ⊢
      push_cast at hcd ⊢
      linarith

/-- Stirling bridge for negative integer orders: for all $k, n \in \mathbb{N}$,
$\binom{n + k}{k} B_n^{(-k)} = \genfrac{\{}{\}}{0pt}{}{n + k}{k}$. -/
theorem choose_mul_generalized_neg_eq_stirlingSecond (k n : ℕ) :
    ((n + k).choose k : ℚ) * generalized (-(k : ℤ)) n =
      (Nat.stirlingSecond (n + k) k : ℚ) := by
  have hc := congrArg (PowerSeries.coeff (n + k)) (X_pow_mul_expDivX_pow ℚ k)
  have hexp : expDivX ℚ ^ k = ((expDivXUnit ℚ ^ (k : ℤ) : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val, val_expDivXUnit]
  have hneg : expDivXUnit ℚ ^ (k : ℤ) = PowerSeries.bernoulliPowerSeriesUnit ℚ ^ (-(k : ℤ)) := by
    rw [← inv_bernoulliPowerSeriesUnit, inv_zpow, zpow_neg]
  rw [PowerSeries.coeff_X_pow_mul, hexp, hneg, coeff_bernoulliPowerSeriesUnit_zpow,
    Algebra.algebraMap_self, RingHom.id_apply, coeff_exp_sub_one_pow] at hc
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n + k).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + k))
  rw [Nat.cast_choose ℚ (Nat.le_add_left k n), Nat.add_sub_cancel]
  have hmul := congrArg (· * (((n + k).factorial : ℚ) / (k.factorial : ℚ))) hc
  field_simp [hn0, hk0, hnk0] at hmul ⊢
  linarith

end OrderShiftAndStirling

section Witnesses

/-- Concrete evaluation at order $2$, degree $2$: $B_2^{(2)} = \frac{5}{6}$. -/
theorem generalized_two_two : generalized 2 2 = 5 / 6 := by
  have h := generalized_succ_order (k := 1) one_ne_zero 2
  norm_num [bernoulli_two, bernoulli_one] at h
  exact h

/-- Concrete evaluation at order $-2$, degree $2$: $B_2^{(-2)} = \frac{7}{6}$. -/
theorem generalized_neg_two_two : generalized (-2) 2 = 7 / 6 := by
  have h := choose_mul_generalized_neg_eq_stirlingSecond 2 2
  have hst : Nat.stirlingSecond 4 2 = 7 := by decide
  have hch : (4 : ℕ).choose 2 = 6 := by decide
  norm_num [hst, hch] at h
  linarith

/-- Concrete evaluation at order $2$, degree $4$: $B_4^{(2)} = \frac{1}{10}$. -/
theorem generalized_two_four : generalized 2 4 = 1 / 10 := by
  have h := generalized_succ_order (k := 1) one_ne_zero 4
  norm_num [bernoulli_three, bernoulli_four] at h
  exact h

/-- Non-vacuity witness distinguishing positive and negative generalized Bernoulli orders:
$B_2^{(2)} \ne B_2^{(-2)}$. -/
theorem generalized_two_two_ne_neg_two_two : generalized 2 2 ≠ generalized (-2) 2 := by
  rw [generalized_two_two, generalized_neg_two_two]
  norm_num

end Witnesses

end Bernoulli

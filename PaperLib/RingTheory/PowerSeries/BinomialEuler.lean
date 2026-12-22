module

public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Expand

import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Binomial-Ring Formal Euler Products and Unique Recovery

Over any commutative binomial ring `R`, this module develops `(1 - X) ^ (-r)` via
`PowerSeries.invOneSubPowBinomial`, `(1 - X ^ j) ^ (-r)` via `PowerSeries.invOneSubXPowBinomial`,
and the formal Euler product `PowerSeries.eulerProdBinomial b = ∏_{j ≥ 1} (1 - X ^ j) ^ (-b j)`.
Finite truncations stabilize in each degree `d` for `N ≥ d`, expand over partitions
`p : Nat.Partition d` via `PowerSeries.partitionMultichooseProd`, and uniquely determine the
exponent sequence `b` (for `j ≥ 1`) via `PowerSeries.eulerProdExponent`.

## Main declarations

* `PowerSeries.invOneSubPowBinomial`, `PowerSeries.invOneSubPowBinomial_eq_rescale_binomialSeries`,
  `PowerSeries.invOneSubPowBinomial_add`, `PowerSeries.invOneSubPowBinomial_natCast`,
  `PowerSeries.map_invOneSubPowBinomial`: the series `(1 - X) ^ (-r)` and its algebraic laws.
* `PowerSeries.invOneSubXPowBinomial`, `PowerSeries.coeff_invOneSubXPowBinomial`,
  `PowerSeries.invOneSubXPowBinomial_one`, `PowerSeries.invOneSubXPowBinomial_neg_one`,
  `PowerSeries.invOneSubXPowBinomial_add`, `PowerSeries.X_pow_dvd_invOneSubXPowBinomial_sub_one`:
  the expanded factor `(1 - X ^ j) ^ (-r)` for `j ≠ 0`.
* `PowerSeries.eulerProdBinomial`, `PowerSeries.coeff_eulerProdBinomial_eq_coeff_prod`,
  `PowerSeries.eulerProdBinomial_add`, `PowerSeries.map_eulerProdBinomial`,
  `PowerSeries.eulerProdBinomial_eq_prod_of_support`, `PowerSeries.eulerProdBinomial_update_zero`:
  formal Euler product `∏_{j ≥ 1} (1 - X ^ j) ^ (-b j)`, stabilization, and finite support.
* `PowerSeries.partitionMultichooseProd`, `PowerSeries.coeff_eulerProdBinomial`,
  `PowerSeries.eulerProdBinomial_eq_iff`: partition expansion of `[X ^ d] eulerProdBinomial b`.
* `PowerSeries.eq_of_eulerProdBinomial_eq`, `PowerSeries.eulerProdExponent`,
  `PowerSeries.existsUnique_eulerProdBinomial`,
  `PowerSeries.existsUnique_eulerProdBinomial_of_constantCoeff_eq_one`: unique recovery of `b`.

## References

* Trevor Hyde, *Euler characteristic of the space of real multivariate irreducible polynomials*,
  arXiv:2011.05572 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace PowerSeries

section InvOneSubPowBinomial

variable {R : Type*} [CommRing R] [BinomialRing R]

/-- The formal power series `(1 - X) ^ (-r) = ∑ n, Ring.multichoose r n * X ^ n` over a
commutative binomial ring `R`. -/
def invOneSubPowBinomial (r : R) : R⟦X⟧ :=
  mk fun n ↦ Ring.multichoose r n

/-- Definitional expansion of `PowerSeries.invOneSubPowBinomial`. -/
theorem invOneSubPowBinomial_def (r : R) :
    invOneSubPowBinomial r = mk fun n ↦ Ring.multichoose r n := rfl

/-- The `n`-th coefficient of `invOneSubPowBinomial r` is `Ring.multichoose r n`. -/
@[simp, grind =]
theorem coeff_invOneSubPowBinomial (r : R) (n : ℕ) :
    coeff n (invOneSubPowBinomial r) = Ring.multichoose r n :=
  coeff_mk n _

/-- The constant coefficient of `invOneSubPowBinomial r` is `1`. -/
@[simp, grind =]
theorem constantCoeff_invOneSubPowBinomial (r : R) :
    constantCoeff (invOneSubPowBinomial r) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_invOneSubPowBinomial,
    Ring.multichoose_zero_right]

/-- `invOneSubPowBinomial 0` is `1`. -/
@[simp, grind =]
theorem invOneSubPowBinomial_zero : invOneSubPowBinomial (0 : R) = 1 := by
  ext (_ | n) <;> simp

/-- `invOneSubPowBinomial 1` is the geometric series `mk 1 = ∑ X ^ n`. -/
theorem invOneSubPowBinomial_one : invOneSubPowBinomial (1 : R) = (mk 1 : R⟦X⟧) := by
  ext n
  simp [Ring.multichoose_one]

/-- Multiplying `invOneSubPowBinomial 1` by `1 - X` yields `1`. -/
theorem invOneSubPowBinomial_one_mul_one_sub :
    invOneSubPowBinomial (1 : R) * (1 - X) = 1 := by
  rw [invOneSubPowBinomial_one, mk_one_mul_one_sub_eq_one]

/-- `invOneSubPowBinomial r` equals the signed binomial series
`rescale (-1) (binomialSeries R (-r))`. -/
theorem invOneSubPowBinomial_eq_rescale_binomialSeries (r : R) :
    invOneSubPowBinomial r = rescale (-1 : R) (binomialSeries R (-r)) := by
  ext n
  rw [coeff_invOneSubPowBinomial, coeff_rescale, binomialSeries_coeff, smul_eq_mul, mul_one,
    Ring.choose_neg', Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast, ← mul_assoc,
    ← mul_pow, neg_mul, mul_neg, neg_neg, one_mul, one_pow, one_mul]

/-- `invOneSubPowBinomial (-1)` equals `1 - X`. -/
@[simp, grind =]
theorem invOneSubPowBinomial_neg_one : invOneSubPowBinomial (-1 : R) = 1 - X := by
  rw [invOneSubPowBinomial_eq_rescale_binomialSeries, neg_neg]
  have h1 : binomialSeries R (1 : R) = 1 + X := by
    simpa using binomialSeries_nat (A := R) (R := R) 1
  rw [h1, map_add, map_one, rescale_neg_one_X, ← sub_eq_add_neg]

/-- Exponent additivity `(1 - X) ^ (-(r + s)) = (1 - X) ^ (-r) * (1 - X) ^ (-s)`. -/
theorem invOneSubPowBinomial_add (r s : R) :
    invOneSubPowBinomial (r + s) = invOneSubPowBinomial r * invOneSubPowBinomial s := by
  simp only [invOneSubPowBinomial_eq_rescale_binomialSeries, neg_add, binomialSeries_add, map_mul]

/-- Left-inverse identity `invOneSubPowBinomial (-r) * invOneSubPowBinomial r = 1`. -/
theorem invOneSubPowBinomial_neg_mul (r : R) :
    invOneSubPowBinomial (-r) * invOneSubPowBinomial r = 1 := by
  rw [← invOneSubPowBinomial_add, neg_add_cancel, invOneSubPowBinomial_zero]

/-- Right-inverse identity `invOneSubPowBinomial r * invOneSubPowBinomial (-r) = 1`. -/
theorem invOneSubPowBinomial_mul_neg (r : R) :
    invOneSubPowBinomial r * invOneSubPowBinomial (-r) = 1 := by
  rw [mul_comm, invOneSubPowBinomial_neg_mul]

/-- Every `invOneSubPowBinomial r` is a unit in `R⟦X⟧`. -/
theorem isUnit_invOneSubPowBinomial (r : R) : IsUnit (invOneSubPowBinomial r) :=
  ⟨⟨invOneSubPowBinomial r, invOneSubPowBinomial (-r),
    invOneSubPowBinomial_mul_neg r, invOneSubPowBinomial_neg_mul r⟩, rfl⟩

/-- On natural numbers `n : ℕ`, `invOneSubPowBinomial (n : R)` agrees with Mathlib's
`invOneSubPow R n`. -/
theorem invOneSubPowBinomial_natCast (n : ℕ) :
    invOneSubPowBinomial (n : R) = (invOneSubPow R n : R⟦X⟧) := by
  induction n with
  | zero => simp [invOneSubPow_zero]
  | succ n ih =>
    rw [Nat.cast_succ, invOneSubPowBinomial_add, ih, invOneSubPowBinomial_one,
      show (invOneSubPow R (n + 1) : R⟦X⟧) =
        (invOneSubPow R n : R⟦X⟧) * (invOneSubPow R 1 : R⟦X⟧) by
        rw [← Units.val_mul, ← invOneSubPow_add],
      show (1 : ℕ) = 0 + 1 from rfl, invOneSubPow_val_succ_eq_mk_add_choose]
    simp; rfl

/-- For `n : ℕ`, `invOneSubPowBinomial (n : R) * (1 - X) ^ n = 1`. -/
theorem invOneSubPowBinomial_natCast_mul_one_sub_pow (n : ℕ) :
    invOneSubPowBinomial (n : R) * (1 - X) ^ n = 1 := by
  rw [invOneSubPowBinomial_natCast, ← invOneSubPow_inv_eq_one_sub_pow]
  exact (invOneSubPow R n).val_inv

/-- For `n : ℕ`, `invOneSubPowBinomial (-(n : R)) = (1 - X) ^ n`. -/
theorem invOneSubPowBinomial_neg_natCast (n : ℕ) :
    invOneSubPowBinomial (-(n : R)) = (1 - X) ^ n := by
  calc invOneSubPowBinomial (-(n : R))
      = invOneSubPowBinomial (-(n : R)) * (invOneSubPowBinomial (n : R) * (1 - X) ^ n) := by
        rw [invOneSubPowBinomial_natCast_mul_one_sub_pow, mul_one]
    _ = (1 - X) ^ n := by rw [← mul_assoc, invOneSubPowBinomial_neg_mul, one_mul]

/-- Base change along `φ : R →+* S` preserves `invOneSubPowBinomial`. -/
@[simp]
theorem map_invOneSubPowBinomial {S : Type*} [CommRing S] [BinomialRing S]
    (φ : R →+* S) (r : R) :
    PowerSeries.map φ (invOneSubPowBinomial r) = invOneSubPowBinomial (φ r) := by
  ext n; simp [Ring.map_multichoose]

end InvOneSubPowBinomial

section InvOneSubXPowBinomial

variable {R : Type*} [CommRing R] [BinomialRing R]

/-- The expanded binomial power series
`(1 - X ^ j) ^ (-r) = ∑ m, Ring.multichoose r m * X ^ (j * m)` for `j ≠ 0`. -/
noncomputable def invOneSubXPowBinomial (j : ℕ) (hj : j ≠ 0) (r : R) : R⟦X⟧ :=
  expand j hj (invOneSubPowBinomial r)

/-- Definitional expansion of `PowerSeries.invOneSubXPowBinomial`. -/
theorem invOneSubXPowBinomial_def (j : ℕ) (hj : j ≠ 0) (r : R) :
    invOneSubXPowBinomial j hj r = expand j hj (invOneSubPowBinomial r) := rfl

/-- At `j = 1`, `invOneSubXPowBinomial 1 one_ne_zero r` reduces to `invOneSubPowBinomial r`. -/
@[simp]
theorem invOneSubXPowBinomial_one_left (r : R) :
    invOneSubXPowBinomial 1 one_ne_zero r = invOneSubPowBinomial r := by
  rw [invOneSubXPowBinomial_def, expand_one_apply]

/-- Coefficient formula for `invOneSubXPowBinomial j hj r`. -/
theorem coeff_invOneSubXPowBinomial (j : ℕ) (hj : j ≠ 0) (r : R) (n : ℕ) :
    coeff n (invOneSubXPowBinomial j hj r) =
      if j ∣ n then Ring.multichoose r (n / j) else 0 := by
  rw [invOneSubXPowBinomial_def, coeff_expand, coeff_invOneSubPowBinomial]

/-- The `(j * m)`-th coefficient of `invOneSubXPowBinomial j hj r` is `Ring.multichoose r m`. -/
@[simp, grind =]
theorem coeff_invOneSubXPowBinomial_mul (j : ℕ) (hj : j ≠ 0) (r : R) (m : ℕ) :
    coeff (j * m) (invOneSubXPowBinomial j hj r) = Ring.multichoose r m := by
  rw [invOneSubXPowBinomial_def, coeff_expand_mul, coeff_invOneSubPowBinomial]

/-- Coefficients of `invOneSubXPowBinomial j hj r` vanish in degrees not divisible by `j`. -/
theorem coeff_invOneSubXPowBinomial_of_not_dvd {j : ℕ} (hj : j ≠ 0) (r : R) {n : ℕ}
    (hn : ¬ j ∣ n) : coeff n (invOneSubXPowBinomial j hj r) = 0 := by
  simp [coeff_invOneSubXPowBinomial, hn]

/-- The constant coefficient of `invOneSubXPowBinomial j hj r` is `1`. -/
@[simp, grind =]
theorem constantCoeff_invOneSubXPowBinomial (j : ℕ) (hj : j ≠ 0) (r : R) :
    constantCoeff (invOneSubXPowBinomial j hj r) = 1 := by
  rw [invOneSubXPowBinomial_def, constantCoeff_expand, constantCoeff_invOneSubPowBinomial]

/-- `invOneSubXPowBinomial j hj 0 = 1`. -/
@[simp, grind =]
theorem invOneSubXPowBinomial_zero (j : ℕ) (hj : j ≠ 0) :
    invOneSubXPowBinomial j hj (0 : R) = 1 := by
  rw [invOneSubXPowBinomial_def, invOneSubPowBinomial_zero, map_one]

/-- Multiplying `invOneSubXPowBinomial j hj 1` by `1 - X ^ j` yields `1`. -/
theorem invOneSubXPowBinomial_one (j : ℕ) (hj : j ≠ 0) :
    invOneSubXPowBinomial j hj (1 : R) * (1 - X ^ j) = 1 := by
  have h := congrArg (expand j hj) (invOneSubPowBinomial_one_mul_one_sub (R := R))
  simpa [invOneSubXPowBinomial_def] using h

/-- `invOneSubXPowBinomial j hj (-1)` equals `1 - X ^ j`. -/
@[simp, grind =]
theorem invOneSubXPowBinomial_neg_one (j : ℕ) (hj : j ≠ 0) :
    invOneSubXPowBinomial j hj (-1 : R) = 1 - X ^ j := by
  rw [invOneSubXPowBinomial_def, invOneSubPowBinomial_neg_one, map_sub, map_one, expand_X]

/-- Exponent additivity `(1 - X ^ j) ^ (-(r + s)) = (1 - X ^ j) ^ (-r) * (1 - X ^ j) ^ (-s)`. -/
theorem invOneSubXPowBinomial_add (j : ℕ) (hj : j ≠ 0) (r s : R) :
    invOneSubXPowBinomial j hj (r + s) =
      invOneSubXPowBinomial j hj r * invOneSubXPowBinomial j hj s := by
  rw [invOneSubXPowBinomial_def, invOneSubPowBinomial_add, map_mul, ← invOneSubXPowBinomial_def,
    ← invOneSubXPowBinomial_def]

/-- Left-inverse identity `invOneSubXPowBinomial j hj (-r) * invOneSubXPowBinomial j hj r = 1`. -/
theorem invOneSubXPowBinomial_neg_mul (j : ℕ) (hj : j ≠ 0) (r : R) :
    invOneSubXPowBinomial j hj (-r) * invOneSubXPowBinomial j hj r = 1 := by
  rw [← invOneSubXPowBinomial_add, neg_add_cancel, invOneSubXPowBinomial_zero]

/-- Right-inverse identity `invOneSubXPowBinomial j hj r * invOneSubXPowBinomial j hj (-r) = 1`. -/
theorem invOneSubXPowBinomial_mul_neg (j : ℕ) (hj : j ≠ 0) (r : R) :
    invOneSubXPowBinomial j hj r * invOneSubXPowBinomial j hj (-r) = 1 := by
  rw [mul_comm, invOneSubXPowBinomial_neg_mul]

/-- Every `invOneSubXPowBinomial j hj r` is a unit in `R⟦X⟧`. -/
theorem isUnit_invOneSubXPowBinomial (j : ℕ) (hj : j ≠ 0) (r : R) :
    IsUnit (invOneSubXPowBinomial j hj r) :=
  ⟨⟨invOneSubXPowBinomial j hj r, invOneSubXPowBinomial j hj (-r),
    invOneSubXPowBinomial_mul_neg j hj r, invOneSubXPowBinomial_neg_mul j hj r⟩, rfl⟩

/-- For `n : ℕ`, `invOneSubXPowBinomial j hj (n : R) * (1 - X ^ j) ^ n = 1`. -/
theorem invOneSubXPowBinomial_natCast_mul (j : ℕ) (hj : j ≠ 0) (n : ℕ) :
    invOneSubXPowBinomial j hj (n : R) * (1 - X ^ j) ^ n = 1 := by
  have h := congrArg (expand j hj) (invOneSubPowBinomial_natCast_mul_one_sub_pow (R := R) n)
  simpa [invOneSubXPowBinomial_def] using h

/-- For `n : ℕ`, `invOneSubXPowBinomial j hj (-(n : R)) = (1 - X ^ j) ^ n`. -/
theorem invOneSubXPowBinomial_neg_natCast (j : ℕ) (hj : j ≠ 0) (n : ℕ) :
    invOneSubXPowBinomial j hj (-(n : R)) = (1 - X ^ j) ^ n := by
  rw [invOneSubXPowBinomial_def, invOneSubPowBinomial_neg_natCast, map_pow, map_sub, map_one,
    expand_X]

/-- Base change along `φ : R →+* S` commutes with `invOneSubXPowBinomial`. -/
@[simp]
theorem map_invOneSubXPowBinomial {S : Type*} [CommRing S] [BinomialRing S]
    (φ : R →+* S) (j : ℕ) (hj : j ≠ 0) (r : R) :
    PowerSeries.map φ (invOneSubXPowBinomial j hj r) = invOneSubXPowBinomial j hj (φ r) := by
  rw [invOneSubXPowBinomial_def, map_expand, map_invOneSubPowBinomial, ← invOneSubXPowBinomial_def]

/-- `invOneSubXPowBinomial j hj r` is congruent to `1` modulo `X ^ j`. -/
theorem X_pow_dvd_invOneSubXPowBinomial_sub_one (j : ℕ) (hj : j ≠ 0) (r : R) :
    X ^ j ∣ invOneSubXPowBinomial j hj r - 1 := by
  simpa [invOneSubXPowBinomial_def] using
    X_pow_dvd_expand_sub_C_constantCoeff j hj (invOneSubPowBinomial r)

end InvOneSubXPowBinomial

section EulerProdBinomial

variable {R : Type*} [CommRing R] [BinomialRing R]

/-- The formal infinite Euler product `∏_{j ≥ 1} (1 - X ^ j) ^ (-b j)` in `R⟦X⟧`, whose `d`-th
coefficient is computed from the truncation over `j ∈ Finset.range d` shifted by `j + 1`. -/
noncomputable def eulerProdBinomial (b : ℕ → R) : R⟦X⟧ :=
  mk fun d ↦ coeff d (∏ j ∈ Finset.range d,
    invOneSubXPowBinomial (j + 1) (Nat.succ_ne_zero j) (b (j + 1)))

/-- Definitional expansion of `PowerSeries.eulerProdBinomial`. -/
theorem eulerProdBinomial_def (b : ℕ → R) :
    eulerProdBinomial b = mk fun d ↦ coeff d (∏ j ∈ Finset.range d,
      invOneSubXPowBinomial (j + 1) (Nat.succ_ne_zero j) (b (j + 1))) := rfl

/-- Stabilization of finite Euler-product truncations: for every `N ≥ d`, the `d`-th coefficient of
`eulerProdBinomial b` equals that of the finite product over `Finset.range N`. -/
theorem coeff_eulerProdBinomial_eq_coeff_prod (b : ℕ → R) {d N : ℕ} (hdN : d ≤ N) :
    coeff d (eulerProdBinomial b) = coeff d (∏ j ∈ Finset.range N,
      invOneSubXPowBinomial (j + 1) (Nat.succ_ne_zero j) (b (j + 1))) := by
  rw [eulerProdBinomial_def, coeff_mk]
  refine (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono hdN) fun j hj ↦ ?_).symm
  rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range, not_lt] at hj
  have hle : d + 1 ≤ j + 1 := Nat.succ_le_succ hj.2
  exact (pow_dvd_pow (X : R⟦X⟧) hle).trans
    (X_pow_dvd_invOneSubXPowBinomial_sub_one (j + 1) (Nat.succ_ne_zero j) (b (j + 1)))

/-- The constant coefficient of `eulerProdBinomial b` is `1`. -/
@[simp, grind =]
theorem constantCoeff_eulerProdBinomial (b : ℕ → R) :
    constantCoeff (eulerProdBinomial b) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, eulerProdBinomial_def, coeff_mk,
    Finset.prod_range_zero, coeff_one]
  simp

/-- `eulerProdBinomial 0 = 1`. -/
@[simp, grind =]
theorem eulerProdBinomial_zero : eulerProdBinomial (0 : ℕ → R) = 1 := by
  ext d
  rw [eulerProdBinomial_def, coeff_mk]
  simp

/-- Exponent additivity `eulerProdBinomial (b + c) = eulerProdBinomial b * eulerProdBinomial c`. -/
theorem eulerProdBinomial_add (b c : ℕ → R) :
    eulerProdBinomial (b + c) = eulerProdBinomial b * eulerProdBinomial c := by
  ext d
  rw [eulerProdBinomial_def, coeff_mk, coeff_mul]
  have hprod : (∏ j ∈ Finset.range d,
        invOneSubXPowBinomial (j + 1) (Nat.succ_ne_zero j) ((b + c) (j + 1))) =
      (∏ j ∈ Finset.range d, invOneSubXPowBinomial (j + 1) (Nat.succ_ne_zero j) (b (j + 1))) *
      (∏ j ∈ Finset.range d, invOneSubXPowBinomial (j + 1) (Nat.succ_ne_zero j) (c (j + 1))) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦
      invOneSubXPowBinomial_add (j + 1) (Nat.succ_ne_zero j) (b (j + 1)) (c (j + 1))
  rw [hprod, coeff_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hmem := Finset.mem_antidiagonal.mp hx
  rw [coeff_eulerProdBinomial_eq_coeff_prod b (show x.1 ≤ d by omega),
    coeff_eulerProdBinomial_eq_coeff_prod c (show x.2 ≤ d by omega)]

/-- Left-inverse identity `eulerProdBinomial (-b) * eulerProdBinomial b = 1`. -/
theorem eulerProdBinomial_neg_mul (b : ℕ → R) :
    eulerProdBinomial (-b) * eulerProdBinomial b = 1 := by
  rw [← eulerProdBinomial_add, neg_add_cancel, eulerProdBinomial_zero]

/-- Right-inverse identity `eulerProdBinomial b * eulerProdBinomial (-b) = 1`. -/
theorem eulerProdBinomial_mul_neg (b : ℕ → R) :
    eulerProdBinomial b * eulerProdBinomial (-b) = 1 := by
  rw [mul_comm, eulerProdBinomial_neg_mul]

/-- Every `eulerProdBinomial b` is a unit in `R⟦X⟧`. -/
theorem isUnit_eulerProdBinomial (b : ℕ → R) : IsUnit (eulerProdBinomial b) :=
  ⟨⟨eulerProdBinomial b, eulerProdBinomial (-b),
    eulerProdBinomial_mul_neg b, eulerProdBinomial_neg_mul b⟩, rfl⟩

/-- Base change along `φ : R →+* S` commutes with `eulerProdBinomial`. -/
@[simp]
theorem map_eulerProdBinomial {S : Type*} [CommRing S] [BinomialRing S]
    (φ : R →+* S) (b : ℕ → R) :
    PowerSeries.map φ (eulerProdBinomial b) = eulerProdBinomial (φ ∘ b) := by
  ext d
  rw [coeff_map, eulerProdBinomial_def, coeff_mk, eulerProdBinomial_def, coeff_mk, ← coeff_map,
    map_prod]
  exact congr_arg (coeff d) <| Finset.prod_congr rfl fun j _ ↦
    map_invOneSubXPowBinomial φ (j + 1) (Nat.succ_ne_zero j) (b (j + 1))

/-- `eulerProdBinomial` depends only on values at indices `j ≥ 1`. -/
theorem eulerProdBinomial_congr {b₁ b₂ : ℕ → R} (h : ∀ j ≥ 1, b₁ j = b₂ j) :
    eulerProdBinomial b₁ = eulerProdBinomial b₂ := by
  ext d
  rw [eulerProdBinomial_def, coeff_mk, eulerProdBinomial_def, coeff_mk]
  exact congr_arg (coeff d) <| Finset.prod_congr rfl fun j _ ↦ by
    rw [h (j + 1) (Nat.succ_le_succ (Nat.zero_le j))]

/-- Finite-prefix product formula when `b j = 0` for all `j > N`. -/
theorem eulerProdBinomial_eq_prod_range {b : ℕ → R} {N : ℕ} (hb : ∀ j, N < j → b j = 0) :
    eulerProdBinomial b = ∏ j ∈ Finset.range N,
      invOneSubXPowBinomial (j + 1) (Nat.succ_ne_zero j) (b (j + 1)) := by
  ext d
  rw [coeff_eulerProdBinomial_eq_coeff_prod b (le_max_left d N)]
  congr 1
  refine (Finset.prod_subset (Finset.range_mono (le_max_right d N)) fun j _ hj ↦ ?_).symm
  rw [Finset.mem_range, not_lt] at hj
  rw [hb (j + 1) (Nat.lt_succ_of_le hj), invOneSubXPowBinomial_zero]

/-- Finite-support product formula over a finset `s : Finset ℕ` with `0 ∉ s`. -/
theorem eulerProdBinomial_eq_prod_of_support {b : ℕ → R} {s : Finset ℕ} (hs0 : 0 ∉ s)
    (hb : ∀ j ≥ 1, j ∉ s → b j = 0) :
    eulerProdBinomial b = ∏ j ∈ s.attach,
      invOneSubXPowBinomial j.val (fun h ↦ hs0 (h ▸ j.property)) (b j.val) := by
  let N := s.sup id
  have hbN : ∀ j, N < j → b j = 0 := fun j hj ↦
    hb j (by omega) fun hjs ↦ Nat.not_lt.mpr (Finset.le_sup (f := id) hjs) hj
  rw [eulerProdBinomial_eq_prod_range hbN]
  have hsub : (Finset.range N).filter (fun j ↦ j + 1 ∈ s) ⊆ Finset.range N :=
    Finset.filter_subset _ _
  rw [← Finset.prod_subset hsub fun j hj hjn ↦ by
    have hnot : j + 1 ∉ s := fun hmem ↦ hjn (Finset.mem_filter.mpr ⟨hj, hmem⟩)
    rw [hb (j + 1) (Nat.succ_le_succ (Nat.zero_le j)) hnot, invOneSubXPowBinomial_zero]]
  refine Finset.prod_bij (fun j hj ↦ ⟨j + 1, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ _ _ h ↦ by simpa using congrArg Subtype.val h)
    (fun ⟨x, hx⟩ _ ↦ ?_) (fun _ _ ↦ rfl)
  have hx0 : 0 < x := Nat.pos_of_ne_zero fun h ↦ hs0 (h ▸ hx)
  have hxle : x ≤ N := Finset.le_sup (f := id) hx
  exact ⟨x - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    by simpa [Nat.sub_add_cancel hx0] using hx⟩, Subtype.ext (Nat.sub_add_cancel hx0)⟩

/-- Finite-support product formula over a finset `s : Finset ℕ+`. -/
theorem eulerProdBinomial_eq_prod_pnat {b : ℕ → R} {s : Finset ℕ+}
    (hb : ∀ j : ℕ+, j ∉ s → b j = 0) :
    eulerProdBinomial b = ∏ j ∈ s, invOneSubXPowBinomial j j.ne_zero (b j) := by
  let s₀ : Finset ℕ := s.map ⟨PNat.val, PNat.coe_injective⟩
  have hs0 : 0 ∉ s₀ := by simp [s₀, PNat.ne_zero]
  have hb0 : ∀ j ≥ 1, j ∉ s₀ → b j = 0 := fun j hj hjn ↦
    hb ⟨j, hj⟩ fun hmem ↦ hjn (Finset.mem_map.mpr ⟨⟨j, hj⟩, hmem, rfl⟩)
  rw [eulerProdBinomial_eq_prod_of_support hs0 hb0]
  refine Finset.prod_bij (fun ⟨x, hx⟩ _ ↦ ⟨x, Nat.pos_of_ne_zero fun h ↦ hs0 (h ▸ hx)⟩)
    (fun ⟨x, hx⟩ _ ↦ by
      obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hx
      convert hy using 1; exact PNat.coe_injective hyx.symm)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg PNat.val h))
    (fun y hy ↦ ⟨⟨y, Finset.mem_map.mpr ⟨y, hy, rfl⟩⟩, Finset.mem_attach _ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Single-factor specialization: `eulerProdBinomial (Function.update 0 j r)` equals
`invOneSubXPowBinomial j hj r`. -/
theorem eulerProdBinomial_update_zero (j : ℕ) (hj : j ≠ 0) (r : R) :
    eulerProdBinomial (Function.update 0 j r) = invOneSubXPowBinomial j hj r := by
  rcases j with _ | j
  · exact absurd rfl hj
  · have hb : ∀ k, j + 1 < k → Function.update (0 : ℕ → R) (j + 1) r k = 0 := fun k hk ↦
      Function.update_of_ne (Nat.ne_of_gt hk) r (0 : ℕ → R)
    rw [eulerProdBinomial_eq_prod_range hb, Finset.prod_eq_single j]
    · rw [Function.update_self]
    · intro k _ hkne
      rw [Function.update_of_ne (by omega), Pi.zero_apply, invOneSubXPowBinomial_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self j)) hnot

end EulerProdBinomial

section PartitionAndUniqueness

variable {R : Type*} [CommRing R] [BinomialRing R]

/-- The partition weight `∏ j ∈ range d, Ring.multichoose (b (j + 1)) (p.parts.count (j + 1))`
associated to an exponent sequence `b : ℕ → R` and a partition `p : Nat.Partition d`. -/
def partitionMultichooseProd (b : ℕ → R) {d : ℕ} (p : Nat.Partition d) : R :=
  ∏ j ∈ Finset.range d, Ring.multichoose (b (j + 1)) (p.parts.count (j + 1))

/-- Definitional expansion of `PowerSeries.partitionMultichooseProd`. -/
theorem partitionMultichooseProd_def (b : ℕ → R) {d : ℕ} (p : Nat.Partition d) :
    partitionMultichooseProd b p =
      ∏ j ∈ Finset.range d, Ring.multichoose (b (j + 1)) (p.parts.count (j + 1)) := rfl

/-- On `Nat.Partition 0`, `partitionMultichooseProd b p = 1`. -/
@[simp, grind =]
theorem partitionMultichooseProd_zero (b : ℕ → R) (p : Nat.Partition 0) :
    partitionMultichooseProd b p = 1 := by
  simp [partitionMultichooseProd_def]

/-- Product form over `Finset.Icc 1 d` for `partitionMultichooseProd`. -/
theorem partitionMultichooseProd_eq_prod_Icc (b : ℕ → R) {d : ℕ} (p : Nat.Partition d) :
    partitionMultichooseProd b p =
      ∏ j ∈ Finset.Icc 1 d, Ring.multichoose (b j) (p.parts.count j) := by
  rw [partitionMultichooseProd_def]
  refine Finset.prod_bij (fun j _ ↦ j + 1)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos j, Finset.mem_range.mp hj⟩)
    (fun _ _ _ _ h ↦ Nat.succ.inj h)
    (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega), by
      have := Finset.mem_Icc.mp hk; omega⟩)
    (fun _ _ ↦ rfl)

/-- Product form over the support `p.parts.toFinset` for `partitionMultichooseProd`. -/
theorem partitionMultichooseProd_eq_prod_toFinset (b : ℕ → R) {d : ℕ} (p : Nat.Partition d) :
    partitionMultichooseProd b p =
      ∏ j ∈ p.parts.toFinset, Ring.multichoose (b j) (p.parts.count j) := by
  rw [partitionMultichooseProd_eq_prod_Icc]
  have hsub : p.parts.toFinset ⊆ Finset.Icc 1 d := fun k hk ↦
    Finset.mem_Icc.mpr ⟨p.parts_pos (Multiset.mem_toFinset.mp hk),
      Nat.Partition.le_of_mem_parts (Multiset.mem_toFinset.mp hk)⟩
  refine (Finset.prod_subset hsub fun k _ hk ↦ ?_).symm
  rw [Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr hk),
    Ring.multichoose_zero_right]

/-- For `d ≥ 1`, `partitionMultichooseProd b (Nat.Partition.indiscrete d) = b d`. -/
@[simp]
theorem partitionMultichooseProd_indiscrete (b : ℕ → R) {d : ℕ} (hd : 1 ≤ d) :
    partitionMultichooseProd b (Nat.Partition.indiscrete d) = b d := by
  rw [partitionMultichooseProd_eq_prod_toFinset, Nat.Partition.indiscrete_parts (by omega)]
  simp

private lemma notMem_parts_of_ne_indiscrete {d : ℕ} (hd : 1 ≤ d) {p : Nat.Partition d}
    (hp : p ≠ Nat.Partition.indiscrete d) : d ∉ p.parts := by
  intro hd_mem
  have hsum : d + (p.parts.erase d).sum = d := by
    simpa [p.parts_sum] using congrArg Multiset.sum (Multiset.cons_erase hd_mem)
  have herase_sum : (p.parts.erase d).sum = 0 := by omega
  have herase : p.parts.erase d = 0 :=
    Multiset.eq_zero_of_forall_notMem fun x hx ↦ by
      have hxpos := p.parts_pos (p.parts.erase_subset d hx)
      have hxle := Multiset.le_sum_of_mem hx
      omega
  have hparts : p.parts = {d} := by
    have hcons := (Multiset.cons_erase hd_mem).symm
    rw [herase] at hcons
    exact hcons
  exact hp (Nat.Partition.ext (hparts.trans (Nat.Partition.indiscrete_parts (by omega)).symm))

/-- For any partition `p ≠ Nat.Partition.indiscrete (d + 1)`, `partitionMultichooseProd b p`
depends only on `b 1, ..., b d`. -/
theorem partitionMultichooseProd_eq_prod_of_ne_indiscrete (b : ℕ → R) {d : ℕ}
    {p : Nat.Partition (d + 1)} (hp : p ≠ Nat.Partition.indiscrete (d + 1)) :
    partitionMultichooseProd b p =
      ∏ j ∈ Finset.range d, Ring.multichoose (b (j + 1)) (p.parts.count (j + 1)) := by
  rw [partitionMultichooseProd_def, Finset.prod_range_succ,
    Multiset.count_eq_zero_of_notMem (notMem_parts_of_ne_indiscrete (Nat.succ_pos d) hp),
    Ring.multichoose_zero_right, mul_one]

private lemma count_sum_replicate (s : Finset ℕ) (l : ℕ →₀ ℕ) (k : ℕ) :
    (∑ j ∈ s, Multiset.replicate (l j) (j + 1)).count k =
      if k - 1 ∈ s ∧ k ≠ 0 then l (k - 1) else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.count_add, ih, Multiset.count_replicate]
    rcases k with _ | m
    · simp
    · simp only [Nat.add_one_sub_one, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        not_false_eq_true, and_true, Nat.add_right_cancel_iff, Finset.mem_insert]
      split_ifs with h1 h2 h3 <;> simp_all

private lemma sum_sum_replicate (s : Finset ℕ) (l : ℕ →₀ ℕ) :
    (∑ j ∈ s, Multiset.replicate (l j) (j + 1)).sum = ∑ j ∈ s, (j + 1) * l j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul,
      mul_comm, ih, Finset.sum_insert ha]

private noncomputable def partitionToWeighted (d : ℕ) (p : Nat.Partition d) : ℕ →₀ ℕ :=
  Finsupp.onFinset (Finset.range d) (fun j ↦ p.parts.count (j + 1)) fun j hj ↦ by
    rw [Finset.mem_range]
    have hmem : j + 1 ∈ p.parts := Multiset.count_pos.mp (Nat.pos_of_ne_zero hj)
    have hle := Nat.Partition.le_of_mem_parts hmem
    omega

private lemma partitionToWeighted_mem {d : ℕ} (p : Nat.Partition d) :
    partitionToWeighted d p ∈
      (Finset.range d).weightedFinsuppAntidiag Nat.succPNat d := by
  rw [Finset.mem_weightedFinsuppAntidiag]
  refine ⟨Finsupp.support_onFinset_subset, ?_⟩
  change ∑ j ∈ Finset.range d, (j + 1) * p.parts.count (j + 1) = d
  have hsub : p.parts.toFinset ⊆ Finset.Icc 1 d := fun k hk ↦
    Finset.mem_Icc.mpr ⟨p.parts_pos (Multiset.mem_toFinset.mp hk),
      Nat.Partition.le_of_mem_parts (Multiset.mem_toFinset.mp hk)⟩
  calc ∑ j ∈ Finset.range d, (j + 1) * p.parts.count (j + 1)
      = ∑ k ∈ Finset.Icc 1 d, p.parts.count k * k := by
        refine Finset.sum_bij (fun j _ ↦ j + 1)
          (fun j hj ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos j, Finset.mem_range.mp hj⟩)
          (fun _ _ _ _ h ↦ Nat.succ.inj h)
          (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega), by
            have := Finset.mem_Icc.mp hk; omega⟩)
          (fun _ _ ↦ mul_comm _ _)
    _ = ∑ k ∈ p.parts.toFinset, p.parts.count k * k := by
        refine (Finset.sum_subset hsub fun k _ hk ↦ ?_).symm
        rw [Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr hk), zero_mul]
    _ = p.parts.sum := by simpa [smul_eq_mul] using (Finset.sum_multiset_count p.parts).symm
    _ = d := p.parts_sum

private def weightedToPartition {d : ℕ} (l : ℕ →₀ ℕ)
    (hl : l ∈ (Finset.range d).weightedFinsuppAntidiag Nat.succPNat d) : Nat.Partition d where
  parts := ∑ j ∈ Finset.range d, Multiset.replicate (l j) (j + 1)
  parts_pos {k} hk := by
    have hcnt : 0 < (∑ j ∈ Finset.range d, Multiset.replicate (l j) (j + 1)).count k :=
      Multiset.count_pos.mpr hk
    rw [count_sum_replicate] at hcnt
    split_ifs at hcnt with h
    · exact Nat.pos_of_ne_zero h.2
    · omega
  parts_sum := by
    rw [sum_sum_replicate]
    exact (Finset.mem_weightedFinsuppAntidiag.mp hl).2

/-- **Partition expansion of the formal Euler product.** The `d`-th coefficient of
`eulerProdBinomial b` is the sum over all partitions `p` of `d` of
`partitionMultichooseProd b p`. -/
theorem coeff_eulerProdBinomial (b : ℕ → R) (d : ℕ) :
    coeff d (eulerProdBinomial b) =
      ∑ p : Nat.Partition d, partitionMultichooseProd b p := by
  classical
  rw [coeff_eulerProdBinomial_eq_coeff_prod b le_rfl]
  have hexp :
      (∏ j ∈ Finset.range d, invOneSubXPowBinomial (j + 1) (Nat.succ_ne_zero j) (b (j + 1))) =
      ∏ j ∈ Finset.range d,
        expand (Nat.succPNat j) (Nat.succPNat j).ne_zero (invOneSubPowBinomial (b (j + 1))) :=
    rfl
  rw [hexp, coeff_prod_expand]
  symm
  refine Finset.sum_bij (fun p _ ↦ partitionToWeighted d p)
    (fun p _ ↦ partitionToWeighted_mem p) ?_ ?_ (fun p _ ↦ ?_)
  · intro p₁ _ p₂ _ h
    refine Nat.Partition.ext (Multiset.ext.mpr fun k ↦ ?_)
    rcases k with _ | j
    · rw [Multiset.count_eq_zero_of_notMem fun hk ↦ (p₁.parts_pos hk).ne' rfl,
        Multiset.count_eq_zero_of_notMem fun hk ↦ (p₂.parts_pos hk).ne' rfl]
    · exact DFunLike.congr_fun h j
  · intro l hl
    refine ⟨weightedToPartition l hl, Finset.mem_univ _, ?_⟩
    ext j
    change (∑ i ∈ Finset.range d, Multiset.replicate (l i) (i + 1)).count (j + 1) = l j
    rw [count_sum_replicate]
    split_ifs with h
    · rfl
    · rw [Finset.mem_weightedFinsuppAntidiag] at hl
      refine (Finsupp.notMem_support_iff.mp fun hsup ↦ h ⟨?_, Nat.succ_ne_zero j⟩).symm
      simpa using hl.1 hsup
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [partitionToWeighted]

/-- Coefficientwise characterization of `mk a = eulerProdBinomial b` when `a 0 = 1`. -/
theorem eulerProdBinomial_eq_iff (a b : ℕ → R) (ha0 : a 0 = 1) :
    mk a = eulerProdBinomial b ↔
      ∀ d ≥ 1, a d = ∑ p : Nat.Partition d, partitionMultichooseProd b p := by
  rw [PowerSeries.ext_iff]
  refine ⟨fun h d _ ↦ by simpa [coeff_eulerProdBinomial] using h d, fun h d ↦ ?_⟩
  rcases d with _ | d
  · simp [ha0]
  · rw [coeff_mk, coeff_eulerProdBinomial]
    exact h (d + 1) (Nat.succ_pos d)

/-- Isolating the indiscrete partition in degree `d + 1`. -/
theorem coeff_eulerProdBinomial_succ (b : ℕ → R) (d : ℕ) :
    coeff (d + 1) (eulerProdBinomial b) = b (d + 1) +
      ∑ p ∈ Finset.univ.erase (Nat.Partition.indiscrete (d + 1)),
        ∏ j ∈ Finset.range d, Ring.multichoose (b (j + 1)) (p.parts.count (j + 1)) := by
  classical
  rw [coeff_eulerProdBinomial, ← Finset.add_sum_erase Finset.univ _
    (Finset.mem_univ (Nat.Partition.indiscrete (d + 1))),
    partitionMultichooseProd_indiscrete b (Nat.succ_pos d)]
  exact congr_arg (b (d + 1) + ·) <| Finset.sum_congr rfl fun p hp ↦
    partitionMultichooseProd_eq_prod_of_ne_indiscrete b (Finset.ne_of_mem_erase hp)

/-- **Uniqueness of formal Euler-product exponents.** Over any commutative binomial ring `R`,
equal formal Euler products `eulerProdBinomial b₁ = eulerProdBinomial b₂` have equal exponents
`b₁ j = b₂ j` for every `j ≥ 1`. -/
theorem eq_of_eulerProdBinomial_eq {b₁ b₂ : ℕ → R}
    (h : eulerProdBinomial b₁ = eulerProdBinomial b₂) {j : ℕ} (hj : 1 ≤ j) :
    b₁ j = b₂ j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases j with _ | d
    · omega
    · have hcoeff := congrArg (coeff (d + 1)) h
      rw [coeff_eulerProdBinomial_succ, coeff_eulerProdBinomial_succ] at hcoeff
      have hsum :
          (∑ p ∈ Finset.univ.erase (Nat.Partition.indiscrete (d + 1)),
            ∏ k ∈ Finset.range d, Ring.multichoose (b₁ (k + 1)) (p.parts.count (k + 1))) =
          (∑ p ∈ Finset.univ.erase (Nat.Partition.indiscrete (d + 1)),
            ∏ k ∈ Finset.range d, Ring.multichoose (b₂ (k + 1)) (p.parts.count (k + 1))) :=
        Finset.sum_congr rfl fun p _ ↦ Finset.prod_congr rfl fun k hk ↦ by
          rw [ih (k + 1) (Nat.succ_lt_succ (Finset.mem_range.mp hk)) (Nat.succ_pos k)]
      rw [hsum] at hcoeff
      exact add_right_cancel hcoeff

/-- Recursive exponent sequence recovering `b` with `b 0 = 0` from a coefficient sequence
`a : ℕ → R` via strong recursion on `d + 1`. -/
noncomputable def eulerProdExponent (a : ℕ → R) : ℕ → R
  | 0 => 0
  | d + 1 => a (d + 1) -
      ∑ p ∈ (Finset.univ : Finset (Nat.Partition (d + 1))).erase
          (Nat.Partition.indiscrete (d + 1)),
        ∏ j ∈ (Finset.range d).attach,
          Ring.multichoose (eulerProdExponent a (j.val + 1)) (p.parts.count (j.val + 1))
termination_by d => d
decreasing_by
  exact Nat.succ_lt_succ (Finset.mem_range.mp j.property)

/-- The degree-`0` value of `eulerProdExponent a` is `0`. -/
@[simp, grind =]
theorem eulerProdExponent_zero (a : ℕ → R) : eulerProdExponent a 0 = 0 := by
  rw [eulerProdExponent]

/-- Strong recursion formula for `eulerProdExponent a (d + 1)`. -/
theorem eulerProdExponent_succ (a : ℕ → R) (d : ℕ) :
    eulerProdExponent a (d + 1) = a (d + 1) -
      ∑ p ∈ (Finset.univ : Finset (Nat.Partition (d + 1))).erase
          (Nat.Partition.indiscrete (d + 1)),
        ∏ j ∈ Finset.range d,
          Ring.multichoose (eulerProdExponent a (j + 1)) (p.parts.count (j + 1)) := by
  rw [eulerProdExponent]
  refine congr_arg (a (d + 1) - ·) (Finset.sum_congr rfl fun p _ ↦ ?_)
  exact Finset.prod_attach (Finset.range d)
    fun j ↦ Ring.multichoose (eulerProdExponent a (j + 1)) (p.parts.count (j + 1))

/-- Every power series `mk a` with `a 0 = 1` equals `eulerProdBinomial (eulerProdExponent a)`. -/
theorem mk_eq_eulerProdBinomial_eulerProdExponent (a : ℕ → R) (ha0 : a 0 = 1) :
    mk a = eulerProdBinomial (eulerProdExponent a) := by
  rw [eulerProdBinomial_eq_iff a (eulerProdExponent a) ha0]
  intro d hd
  rcases d with _ | k
  · omega
  · have hc := coeff_eulerProdBinomial_succ (eulerProdExponent a) k
    rw [coeff_eulerProdBinomial] at hc
    rw [hc, eulerProdExponent_succ]
    abel

/-- Any solution `b` with `b 0 = 0` and `mk a = eulerProdBinomial b` agrees with
`eulerProdExponent a`. -/
theorem eq_eulerProdExponent_of_eq {a b : ℕ → R} (hb0 : b 0 = 0)
    (hab : mk a = eulerProdBinomial b) : b = eulerProdExponent a := by
  have ha0 : a 0 = 1 := by
    have h0 := congrArg constantCoeff hab
    simpa [hb0] using h0
  have heq : eulerProdBinomial b = eulerProdBinomial (eulerProdExponent a) :=
    hab.symm.trans (mk_eq_eulerProdBinomial_eulerProdExponent a ha0)
  ext (_ | j)
  · simp [hb0]
  · exact eq_of_eulerProdBinomial_eq heq (Nat.succ_pos j)

/-- **Unique Euler-product factorization for coefficient sequences.** For any `a : ℕ → R` with
`a 0 = 1`, there exists a unique exponent sequence `b : ℕ → R` with `b 0 = 0` such that
`mk a = eulerProdBinomial b`. -/
theorem existsUnique_eulerProdBinomial (a : ℕ → R) (ha0 : a 0 = 1) :
    ∃! b : ℕ → R, b 0 = 0 ∧ mk a = eulerProdBinomial b :=
  ⟨eulerProdExponent a, ⟨eulerProdExponent_zero a, mk_eq_eulerProdBinomial_eulerProdExponent a ha0⟩,
    fun _ hb ↦ eq_eulerProdExponent_of_eq hb.1 hb.2⟩

/-- **Unique Euler-product factorization for formal power series.** Every `f : R⟦X⟧` over a
commutative binomial ring `R` with `constantCoeff f = 1` admits a unique exponent sequence
`b : ℕ → R` with `b 0 = 0` and `f = eulerProdBinomial b`. -/
theorem existsUnique_eulerProdBinomial_of_constantCoeff_eq_one {f : R⟦X⟧}
    (hf : constantCoeff f = 1) :
    ∃! b : ℕ → R, b 0 = 0 ∧ f = eulerProdBinomial b := by
  have hmk : mk (fun n ↦ coeff n f) = f := by ext n; simp
  have h0 : coeff 0 f = 1 := by simpa [coeff_zero_eq_constantCoeff_apply] using hf
  simpa [hmk] using existsUnique_eulerProdBinomial (fun n ↦ coeff n f) h0

end PartitionAndUniqueness

section Witnesses

/-- Over any commutative binomial ring `R`, the `d`-th coefficient of
`∏_{j ≥ 1} (1 - X ^ j) ^ (-1)` counts the partitions of `d`. -/
theorem coeff_eulerProdBinomial_one {R : Type*} [CommRing R] [BinomialRing R] (d : ℕ) :
    coeff d (eulerProdBinomial (fun _ ↦ (1 : R))) = (Fintype.card (Nat.Partition d) : R) := by
  rw [coeff_eulerProdBinomial]
  have hterm : ∀ p : Nat.Partition d, partitionMultichooseProd (fun _ ↦ (1 : R)) p = 1 := fun p ↦ by
    rw [partitionMultichooseProd_def]
    exact Finset.prod_eq_one fun j _ ↦ Ring.multichoose_one _
  simp [hterm]

/-- Concrete witness over `ℤ`: `eulerProdBinomial (Function.update 0 1 1) * (1 - X) = 1`. -/
theorem eulerProdBinomial_update_one_int_mul :
    eulerProdBinomial (Function.update 0 1 (1 : ℤ)) * (1 - X) = 1 := by
  rw [eulerProdBinomial_update_zero 1 one_ne_zero (1 : ℤ),
    ← pow_one (X : ℤ⟦X⟧), invOneSubXPowBinomial_one]

/-- Concrete witness over `ℤ`: `eulerProdBinomial (Function.update 0 1 (-1)) = 1 - X`. -/
theorem eulerProdBinomial_update_neg_one_int :
    eulerProdBinomial (Function.update 0 1 (-1 : ℤ)) = 1 - X := by
  rw [eulerProdBinomial_update_zero 1 one_ne_zero (-1 : ℤ),
    invOneSubXPowBinomial_neg_one, pow_one]

/-- Concrete witness over `ℤ`: the coefficient of `X ^ 2` in `∏_{j ≥ 1} (1 - X ^ j) ^ (-1)`
equals `2` (the number of partitions of `2`). -/
theorem coeff_two_eulerProdBinomial_one_int :
    coeff 2 (eulerProdBinomial (fun _ ↦ (1 : ℤ))) = 2 := by
  rw [coeff_eulerProdBinomial_eq_coeff_prod _ le_rfl, Finset.prod_range_succ,
    Finset.prod_range_one, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    coeff_invOneSubXPowBinomial]
  norm_num

end Witnesses

end PowerSeries

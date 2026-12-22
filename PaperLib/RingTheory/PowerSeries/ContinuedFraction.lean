module

public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Formal Generalized Continued Fractions in Power Series Rings

This module develops formal generalized continued fractions
$$a_0 + \frac{b_0}{a_1 + \frac{b_1}{a_2 + \cdots}}$$
in commutative rings and univariate formal power series rings `A⟦X⟧`.

Over any commutative semiring `R`, we define the finite continued-fraction tail operator
`PowerSeries.cfTail`, the `m`-th convergent `PowerSeries.cfConv a b m := cfTail a b m (a m)`, the
natural-indexed continuants `PowerSeries.cfNum` and `PowerSeries.cfDen`, and their classical
integer-indexed extensions `PowerSeries.cfNumInt` (`N_{-2} = 0, N_{-1} = 1`) and
`PowerSeries.cfDenInt` (`D_{-2} = 1, D_{-1} = 0, D_0 = 1`). Over any commutative ring `R`, we
establish the Euler--Wallis determinant identity
`cfNum a b (m + 1) * cfDen a b m - cfNum a b m * cfDen a b (m + 1) = (-1) ^ m * ∏ k < m + 1, b k`
and its integer-indexed form.

Specializing to `A⟦X⟧` over a commutative ring `A`, whenever every partial denominator `a k` has a
unit constant coefficient and every partial numerator `b k` has zero constant coefficient (more
generally, vanishes below degree `r`), all finite tails and continuant denominators are units,
every convergent satisfies `cfConv a b m = cfNum a b m * Ring.inverse (cfDen a b m)`, and finite
tails with arbitrary unit-constant-term remainders agree below degree `r * m` (with convergents
stabilizing below degree `r * (m + 1)`). Consequently, the formal limit
`PowerSeries.cfLimit a b := PowerSeries.mk fun n ↦ coeff n (cfConv a b (n + 1))` exists, agrees
with `cfConv a b m` below degree `r * (m + 1)` and with `cfTail a b m t` below degree `r * m`,
satisfies the shift equation
`cfLimit a b = a 0 + b 0 * Ring.inverse (cfLimit (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)))`, is the
unique solution of the tail-sequence recurrence, and is functorial under `PowerSeries.map f`.

## Main declarations

* `PowerSeries.cfTail`, `PowerSeries.cfConv`: finite generalized continued-fraction tail and
  convergent over any commutative semiring `R`.
* `PowerSeries.cfNum`, `PowerSeries.cfDen`, `PowerSeries.cfNumInt`, `PowerSeries.cfDenInt`:
  natural- and integer-indexed continuants and their shift recurrences.
* `PowerSeries.cfNum_succ_mul_cfDen_sub`, `PowerSeries.cfNumInt_mul_cfDenInt_sub`,
  `PowerSeries.cfConv_succ_sub_cfConv`: Euler--Wallis determinant and convergent-difference
  identities.
* `PowerSeries.isUnit_cfTail`, `PowerSeries.isUnit_cfDen`, `PowerSeries.cfTail_succ_eq_div`,
  `PowerSeries.cfConv_eq_cfNum_mul_inv_cfDen`: unit preservation and continuant quotient formulas
  in `A⟦X⟧`.
* `PowerSeries.le_order_cfTail_sub_of_le_order`, `PowerSeries.coeff_cfTail_eq_of_lt`,
  `PowerSeries.le_order_cfConv_sub`, `PowerSeries.coeff_cfConv_eq_of_lt`: order-`r` stabilization
  for tails and convergents in `A⟦X⟧`.
* `PowerSeries.cfLimit`, `PowerSeries.coeff_cfLimit_eq_coeff_cfConv`,
  `PowerSeries.coeff_cfLimit_eq_coeff_cfTail`, `PowerSeries.constantCoeff_cfLimit`,
  `PowerSeries.isUnit_cfLimit`, `PowerSeries.cfLimit_eq_add_mul_inv`,
  `PowerSeries.eq_cfLimit_of_shift`, `PowerSeries.eq_cfLimit_shift_of_shift`,
  `PowerSeries.map_cfLimit`: formal continued-fraction limit, shift equation, tail-sequence
  uniqueness, and functoriality under `PowerSeries.map`.

## References

* Paul Barry, *On the inversion of Riordan arrays*, arXiv:2101.06713 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace PowerSeries

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Finite generalized continued-fraction tail operator over a commutative semiring `R`:
`cfTail a b 0 t = t` and
`cfTail a b (m + 1) t = a 0 + b 0 * Ring.inverse (cfTail (a ∘ succ) (b ∘ succ) m t)`. -/
noncomputable def cfTail (a b : ℕ → R) : ℕ → R → R
  | 0, t => t
  | m + 1, t =>
    a 0 + b 0 * Ring.inverse (cfTail (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) m t)

/-- Base case of `PowerSeries.cfTail`: depth `0` evaluates to the tail `t`. -/
@[simp, grind =]
theorem cfTail_zero (a b : ℕ → R) (t : R) : cfTail a b 0 t = t := rfl

/-- Recursive step of `PowerSeries.cfTail`. -/
@[simp, grind =]
theorem cfTail_succ (a b : ℕ → R) (m : ℕ) (t : R) :
    cfTail a b (m + 1) t =
      a 0 + b 0 * Ring.inverse (cfTail (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) m t) := rfl

/-- Right-nested composition of `PowerSeries.cfTail`: evaluating at depth `m + n` splits into
outer depth `m` applied to the shifted depth-`n` tail. -/
theorem cfTail_add (a b : ℕ → R) (m n : ℕ) (t : R) :
    cfTail a b (m + n) t =
      cfTail a b m (cfTail (fun k ↦ a (m + k)) (fun k ↦ b (m + k)) n t) := by
  induction m generalizing a b with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, cfTail_succ, cfTail_succ, ih]
    have ha' : (fun k ↦ a (m + k + 1)) = (fun k ↦ a (m + 1 + k)) :=
      funext fun k ↦ congrArg a (by omega)
    have hb' : (fun k ↦ b (m + k + 1)) = (fun k ↦ b (m + 1 + k)) :=
      funext fun k ↦ congrArg b (by omega)
    rw [ha', hb']

/-- Right-step unwinding of `PowerSeries.cfTail`:
`cfTail a b (m + 1) t = cfTail a b m (a m + b m * Ring.inverse t)`. -/
theorem cfTail_succ_right (a b : ℕ → R) (m : ℕ) (t : R) :
    cfTail a b (m + 1) t = cfTail a b m (a m + b m * Ring.inverse t) := by
  simpa using cfTail_add a b m 1 t

/-- The `m`-th convergent `a 0 + b 0 / (a 1 + ... + b (m - 1) / a m)` of a generalized continued
fraction, defined as `cfTail a b m (a m)`. -/
noncomputable def cfConv (a b : ℕ → R) (m : ℕ) : R :=
  cfTail a b m (a m)

/-- Definitional expansion of `PowerSeries.cfConv`. -/
theorem cfConv_def (a b : ℕ → R) (m : ℕ) : cfConv a b m = cfTail a b m (a m) := rfl

/-- The `0`-th convergent equals `a 0`. -/
@[simp, grind =]
theorem cfConv_zero (a b : ℕ → R) : cfConv a b 0 = a 0 := rfl

/-- Recursive shift equation for finite convergents. -/
theorem cfConv_succ (a b : ℕ → R) (m : ℕ) :
    cfConv a b (m + 1) =
      a 0 + b 0 * Ring.inverse (cfConv (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) m) := rfl

/-- Splitting `cfConv a b (m + n)` into an outer depth-`m` tail and an inner shifted convergent. -/
theorem cfConv_add (a b : ℕ → R) (m n : ℕ) :
    cfConv a b (m + n) =
      cfTail a b m (cfConv (fun k ↦ a (m + k)) (fun k ↦ b (m + k)) n) :=
  cfTail_add a b m n (a (m + n))

/-- Numerator continuant sequence `N_m` for partial denominators `a` and partial numerators `b`:
`N_0 = a_0`, `N_1 = a_0 a_1 + b_0`, and `N_{m+2} = a_{m+2} N_{m+1} + b_{m+1} N_m`. -/
def cfNum (a b : ℕ → R) : ℕ → R
  | 0 => a 0
  | 1 => a 0 * a 1 + b 0
  | m + 2 => a (m + 2) * cfNum a b (m + 1) + b (m + 1) * cfNum a b m

/-- Denominator continuant sequence `D_m` for partial denominators `a` and partial numerators `b`:
`D_0 = 1`, `D_1 = a_1`, and `D_{m+2} = a_{m+2} D_{m+1} + b_{m+1} D_m`. -/
def cfDen (a b : ℕ → R) : ℕ → R
  | 0 => 1
  | 1 => a 1
  | m + 2 => a (m + 2) * cfDen a b (m + 1) + b (m + 1) * cfDen a b m

@[simp, grind =]
theorem cfNum_zero (a b : ℕ → R) : cfNum a b 0 = a 0 := rfl

@[simp, grind =]
theorem cfNum_one (a b : ℕ → R) : cfNum a b 1 = a 0 * a 1 + b 0 := rfl

theorem cfNum_succ_succ (a b : ℕ → R) (m : ℕ) :
    cfNum a b (m + 2) = a (m + 2) * cfNum a b (m + 1) + b (m + 1) * cfNum a b m := rfl

@[simp, grind =]
theorem cfDen_zero (a b : ℕ → R) : cfDen a b 0 = 1 := rfl

@[simp, grind =]
theorem cfDen_one (a b : ℕ → R) : cfDen a b 1 = a 1 := rfl

theorem cfDen_succ_succ (a b : ℕ → R) (m : ℕ) :
    cfDen a b (m + 2) = a (m + 2) * cfDen a b (m + 1) + b (m + 1) * cfDen a b m := rfl

/-- Integer-indexed numerator continuant extending `PowerSeries.cfNum` by `N_{-1} = 1` and
`N_{-2} = 0` (and `0` for `n < -2`). -/
def cfNumInt (a b : ℕ → R) : ℤ → R
  | Int.ofNat n => cfNum a b n
  | Int.negSucc 0 => 1
  | Int.negSucc (_ + 1) => 0

/-- Integer-indexed denominator continuant extending `PowerSeries.cfDen` by `D_{-1} = 0` and
`D_{-2} = 1` (and `0` for `n < -2`). -/
def cfDenInt (a b : ℕ → R) : ℤ → R
  | Int.ofNat n => cfDen a b n
  | Int.negSucc 1 => 1
  | Int.negSucc _ => 0

@[simp, grind =]
theorem cfNumInt_natCast (a b : ℕ → R) (n : ℕ) : cfNumInt a b (n : ℤ) = cfNum a b n := rfl

@[simp, grind =]
theorem cfNumInt_zero (a b : ℕ → R) : cfNumInt a b 0 = a 0 := rfl

@[simp, grind =]
theorem cfNumInt_one (a b : ℕ → R) : cfNumInt a b 1 = a 0 * a 1 + b 0 := rfl

@[simp, grind =]
theorem cfNumInt_neg_one (a b : ℕ → R) : cfNumInt a b (-1) = 1 := rfl

@[simp, grind =]
theorem cfNumInt_neg_two (a b : ℕ → R) : cfNumInt a b (-2) = 0 := rfl

@[simp, grind =]
theorem cfDenInt_natCast (a b : ℕ → R) (n : ℕ) : cfDenInt a b (n : ℤ) = cfDen a b n := rfl

@[simp, grind =]
theorem cfDenInt_zero (a b : ℕ → R) : cfDenInt a b 0 = 1 := rfl

@[simp, grind =]
theorem cfDenInt_one (a b : ℕ → R) : cfDenInt a b 1 = a 1 := rfl

@[simp, grind =]
theorem cfDenInt_neg_one (a b : ℕ → R) : cfDenInt a b (-1) = 0 := rfl

@[simp, grind =]
theorem cfDenInt_neg_two (a b : ℕ → R) : cfDenInt a b (-2) = 1 := rfl

/-- Unified recurrence for `cfNumInt` valid for all `m : ℕ` (including `m = 0` via `N_{-1} = 1`).
-/
theorem cfNumInt_succ (a b : ℕ → R) (m : ℕ) :
    cfNumInt a b ((m + 1 : ℕ) : ℤ) =
      a (m + 1) * cfNumInt a b (m : ℤ) + b m * cfNumInt a b ((m : ℤ) - 1) := by
  cases m with
  | zero => simp [mul_comm]
  | succ m =>
    have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
    rw [hsub]
    rfl

/-- Unified recurrence for `cfDenInt` valid for all `m : ℕ` (including `m = 0` via `D_{-1} = 0`).
-/
theorem cfDenInt_succ (a b : ℕ → R) (m : ℕ) :
    cfDenInt a b ((m + 1 : ℕ) : ℤ) =
      a (m + 1) * cfDenInt a b (m : ℤ) + b m * cfDenInt a b ((m : ℤ) - 1) := by
  cases m with
  | zero => simp
  | succ m =>
    have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
    rw [hsub]
    rfl

/-- Shift identity: `cfDen a b (m + 1)` equals the `m`-th numerator continuant of the shifted
sequences `(a ∘ succ, b ∘ succ)`. -/
theorem cfDen_succ_eq_cfNum_shift (a b : ℕ → R) (m : ℕ) :
    cfDen a b (m + 1) = cfNum (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) m := by
  induction m using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [cfDen_succ_succ, cfNum_one, mul_comm]
  | more m ih0 ih1 =>
    rw [cfDen_succ_succ, cfNum_succ_succ, ih0, ih1]

/-- Shift identity for numerator continuants:
`cfNum a b (m + 1) = a 0 * cfNum a' b' m + b 0 * cfDen a' b' m`. -/
theorem cfNum_succ_eq_shift (a b : ℕ → R) (m : ℕ) :
    cfNum a b (m + 1) =
      a 0 * cfNum (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) m +
        b 0 * cfDen (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [cfNum_succ_succ, cfNum_one, cfNum_zero, cfNum_one, cfDen_one]
    ring
  | more m ih0 ih1 =>
    rw [cfNum_succ_succ, ih1, ih0, cfNum_succ_succ, cfDen_succ_succ]
    ring

/-- Integer-indexed shift identity for `cfDenInt` at index `m : ℕ`. -/
theorem cfDenInt_eq_cfNumInt_shift_sub_one (a b : ℕ → R) (m : ℕ) :
    cfDenInt a b (m : ℤ) =
      cfNumInt (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) ((m : ℤ) - 1) := by
  cases m with
  | zero => simp
  | succ m =>
    have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
    rw [hsub, cfDenInt_natCast, cfNumInt_natCast, cfDen_succ_eq_cfNum_shift]

/-- Integer-indexed shift identity for `cfNumInt` at index `m : ℕ`. -/
theorem cfNumInt_eq_shift_sub_one (a b : ℕ → R) (m : ℕ) :
    cfNumInt a b (m : ℤ) =
      a 0 * cfNumInt (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) ((m : ℤ) - 1) +
        b 0 * cfDenInt (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) ((m : ℤ) - 1) := by
  cases m with
  | zero => simp
  | succ m =>
    have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
    rw [hsub, cfNumInt_natCast, cfNumInt_natCast, cfDenInt_natCast, cfNum_succ_eq_shift]

/-- Any sequence `g : ℕ → R` satisfying `g k = a k + b k * Ring.inverse (g (k + 1))` for all `k`
equals `cfTail a b m (g m)` at every depth `m`. -/
theorem eq_cfTail_of_shift (a b g : ℕ → R)
    (hg : ∀ k, g k = a k + b k * Ring.inverse (g (k + 1))) (m : ℕ) :
    g 0 = cfTail a b m (g m) := by
  induction m generalizing a b g with
  | zero => rfl
  | succ m ih =>
    rw [cfTail_succ, ← ih (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) (fun k ↦ g (k + 1))
      (fun k ↦ hg (k + 1))]
    exact hg 0

/-- Ring homomorphisms commute with numerator continuants. -/
theorem map_cfNum {S : Type*} [CommSemiring S] (φ : R →+* S) (a b : ℕ → R) (m : ℕ) :
    φ (cfNum a b m) = cfNum (fun k ↦ φ (a k)) (fun k ↦ φ (b k)) m := by
  induction m using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [cfNum_one]
  | more m ih0 ih1 => simp [cfNum_succ_succ, ih0, ih1]

/-- Ring homomorphisms commute with denominator continuants. -/
theorem map_cfDen {S : Type*} [CommSemiring S] (φ : R →+* S) (a b : ℕ → R) (m : ℕ) :
    φ (cfDen a b m) = cfDen (fun k ↦ φ (a k)) (fun k ↦ φ (b k)) m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => rfl
  | more m ih0 ih1 => simp [cfDen_succ_succ, ih0, ih1]

/-- Ring homomorphisms commute with integer-indexed numerator continuants. -/
theorem map_cfNumInt {S : Type*} [CommSemiring S] (φ : R →+* S) (a b : ℕ → R) (n : ℤ) :
    φ (cfNumInt a b n) = cfNumInt (fun k ↦ φ (a k)) (fun k ↦ φ (b k)) n := by
  cases n with
  | ofNat m => exact map_cfNum φ a b m
  | negSucc k =>
    cases k with
    | zero => exact map_one φ
    | succ _ => exact map_zero φ

/-- Ring homomorphisms commute with integer-indexed denominator continuants. -/
theorem map_cfDenInt {S : Type*} [CommSemiring S] (φ : R →+* S) (a b : ℕ → R) (n : ℤ) :
    φ (cfDenInt a b n) = cfDenInt (fun k ↦ φ (a k)) (fun k ↦ φ (b k)) n := by
  cases n with
  | ofNat m => exact map_cfDen φ a b m
  | negSucc k =>
    match k with
    | 0 => exact map_zero φ
    | 1 => exact map_one φ
    | _ + 2 => exact map_zero φ

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- **Euler--Wallis determinant identity** over any commutative ring `R`:
`N_{m+1} D_m - N_m D_{m+1} = (-1)^m ∏_{k=0}^m b_k`. -/
theorem cfNum_succ_mul_cfDen_sub (a b : ℕ → R) (m : ℕ) :
    cfNum a b (m + 1) * cfDen a b m - cfNum a b m * cfDen a b (m + 1) =
      (-1) ^ m * ∏ k ∈ Finset.range (m + 1), b k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [cfNum_succ_succ, cfDen_succ_succ, Finset.prod_range_succ, pow_succ]
    linear_combination -b (m + 1) * ih

/-- Integer-indexed Euler--Wallis determinant identity for all `m : ℕ`:
`N_m D_{m-1} - N_{m-1} D_m = (-1)^{m+1} ∏_{k < m} b_k`. -/
theorem cfNumInt_mul_cfDenInt_sub (a b : ℕ → R) (m : ℕ) :
    cfNumInt a b (m : ℤ) * cfDenInt a b ((m : ℤ) - 1) -
        cfNumInt a b ((m : ℤ) - 1) * cfDenInt a b (m : ℤ) =
      (-1) ^ (m + 1) * ∏ k ∈ Finset.range m, b k := by
  cases m with
  | zero => simp
  | succ m =>
    have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
    rw [hsub, cfNumInt_natCast, cfDenInt_natCast, cfNumInt_natCast, cfDenInt_natCast,
      cfNum_succ_mul_cfDen_sub]
    have hpow : (-1 : R) ^ (m + 2) = (-1 : R) ^ m := by
      rw [pow_add]
      norm_num
    rw [hpow]

end CommRing

section PowerSeriesRing

variable {A : Type*} [CommRing A]

/-- Constant coefficient of `cfTail a b 0 t` is `constantCoeff t`. -/
@[simp, grind =]
theorem constantCoeff_cfTail_zero (a b : ℕ → A⟦X⟧) (t : A⟦X⟧) :
    constantCoeff (cfTail a b 0 t) = constantCoeff t := rfl

/-- When `constantCoeff (b 0) = 0`, the constant coefficient of `cfTail a b (m + 1) t` equals
`constantCoeff (a 0)` regardless of the tail `t`. -/
theorem constantCoeff_cfTail_succ {a b : ℕ → A⟦X⟧} (hb0 : constantCoeff (b 0) = 0)
    (m : ℕ) (t : A⟦X⟧) :
    constantCoeff (cfTail a b (m + 1) t) = constantCoeff (a 0) := by
  simp [cfTail_succ, hb0]

/-- When `constantCoeff (b 0) = 0`, every convergent `cfConv a b m` has constant coefficient
`constantCoeff (a 0)`. -/
theorem constantCoeff_cfConv {a b : ℕ → A⟦X⟧} (hb0 : constantCoeff (b 0) = 0) (m : ℕ) :
    constantCoeff (cfConv a b m) = constantCoeff (a 0) := by
  cases m with
  | zero => rfl
  | succ m => exact constantCoeff_cfTail_succ hb0 m (a (m + 1))

/-- Unit preservation for finite tails: if `a 0` and `t` have unit constant coefficients and
`constantCoeff (b 0) = 0`, then `cfTail a b m t` is a unit in `A⟦X⟧`. -/
theorem isUnit_cfTail {a b : ℕ → A⟦X⟧} (ha0 : IsUnit (constantCoeff (a 0)))
    (hb0 : constantCoeff (b 0) = 0) {t : A⟦X⟧} (ht : IsUnit (constantCoeff t)) (m : ℕ) :
    IsUnit (cfTail a b m t) := by
  rw [isUnit_iff_constantCoeff]
  cases m with
  | zero => exact ht
  | succ m => rwa [constantCoeff_cfTail_succ hb0]

/-- Unit preservation for finite convergents in `A⟦X⟧`. -/
theorem isUnit_cfConv {a b : ℕ → A⟦X⟧} (ha0 : IsUnit (constantCoeff (a 0)))
    (hb0 : constantCoeff (b 0) = 0) (m : ℕ) :
    IsUnit (cfConv a b m) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_cfConv hb0]
  exact ha0

/-- When every `b k` has zero constant coefficient, the constant coefficient of `cfNum a b m` is
the product `∏ k ∈ Finset.range (m + 1), constantCoeff (a k)`. -/
theorem constantCoeff_cfNum {a b : ℕ → A⟦X⟧} (hb : ∀ k, constantCoeff (b k) = 0) (m : ℕ) :
    constantCoeff (cfNum a b m) = ∏ k ∈ Finset.range (m + 1), constantCoeff (a k) := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp [Finset.prod_range_succ, hb 0]
  | more m _ ih1 =>
    rw [cfNum_succ_succ, map_add, map_mul, map_mul, hb (m + 1), zero_mul, add_zero, ih1,
      mul_comm, ← Finset.prod_range_succ]

/-- When every `b k` has zero constant coefficient, the constant coefficient of `cfDen a b m` is
the product `∏ k ∈ Finset.range m, constantCoeff (a (k + 1))`. -/
theorem constantCoeff_cfDen {a b : ℕ → A⟦X⟧} (hb : ∀ k, constantCoeff (b k) = 0) (m : ℕ) :
    constantCoeff (cfDen a b m) = ∏ k ∈ Finset.range m, constantCoeff (a (k + 1)) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [cfDen_succ_eq_cfNum_shift, constantCoeff_cfNum (fun k ↦ hb (k + 1))]

/-- Numerator continuants are units in `A⟦X⟧` when every `a k` has a unit constant coefficient
and every `b k` has zero constant coefficient. -/
theorem isUnit_cfNum {a b : ℕ → A⟦X⟧} (ha : ∀ k, IsUnit (constantCoeff (a k)))
    (hb : ∀ k, constantCoeff (b k) = 0) (m : ℕ) :
    IsUnit (cfNum a b m) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_cfNum hb]
  exact Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one fun k _ ↦ ha k

/-- Denominator continuants are units in `A⟦X⟧` when every `a k` has a unit constant coefficient
and every `b k` has zero constant coefficient. -/
theorem isUnit_cfDen {a b : ℕ → A⟦X⟧} (ha : ∀ k, IsUnit (constantCoeff (a k)))
    (hb : ∀ k, constantCoeff (b k) = 0) (m : ℕ) :
    IsUnit (cfDen a b m) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_cfDen hb]
  exact Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one fun k _ ↦ ha (k + 1)

/-- The continuant tail numerator `t * N_m + b_m * N_{m-1}` is a unit in `A⟦X⟧`. -/
theorem isUnit_tail_mul_cfNumInt_add {a b : ℕ → A⟦X⟧}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0)
    {t : A⟦X⟧} (ht : IsUnit (constantCoeff t)) (m : ℕ) :
    IsUnit (t * cfNumInt a b (m : ℤ) + b m * cfNumInt a b ((m : ℤ) - 1)) := by
  rw [isUnit_iff_constantCoeff, map_add, map_mul, map_mul, hb m, zero_mul, add_zero,
    cfNumInt_natCast]
  exact ht.mul (isUnit_iff_constantCoeff.mp (isUnit_cfNum ha hb m))

/-- The continuant tail denominator `t * D_m + b_m * D_{m-1}` is a unit in `A⟦X⟧`. -/
theorem isUnit_tail_mul_cfDenInt_add {a b : ℕ → A⟦X⟧}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0)
    {t : A⟦X⟧} (ht : IsUnit (constantCoeff t)) (m : ℕ) :
    IsUnit (t * cfDenInt a b (m : ℤ) + b m * cfDenInt a b ((m : ℤ) - 1)) := by
  rw [isUnit_iff_constantCoeff, map_add, map_mul, map_mul, hb m, zero_mul, add_zero,
    cfDenInt_natCast]
  exact ht.mul (isUnit_iff_constantCoeff.mp (isUnit_cfDen ha hb m))

/-- Continuant quotient formula for `cfTail a b (m + 1) t` in `A⟦X⟧` using integer-indexed
continuants (valid for all `m : ℕ`). -/
theorem cfTail_succ_eq_div {a b : ℕ → A⟦X⟧}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0)
    {t : A⟦X⟧} (ht : IsUnit (constantCoeff t)) (m : ℕ) :
    cfTail a b (m + 1) t =
      (t * cfNumInt a b (m : ℤ) + b m * cfNumInt a b ((m : ℤ) - 1)) *
        Ring.inverse (t * cfDenInt a b (m : ℤ) + b m * cfDenInt a b ((m : ℤ) - 1)) := by
  induction m generalizing a b with
  | zero =>
    have htu : IsUnit t := isUnit_iff_constantCoeff.mpr ht
    simp only [cfTail_succ, cfTail_zero, Nat.cast_zero, cfNumInt_zero, zero_sub,
      cfNumInt_neg_one, mul_one, cfDenInt_zero, cfDenInt_neg_one, mul_zero, add_zero]
    rw [add_mul, mul_assoc t (a 0) (Ring.inverse t), mul_comm (a 0) (Ring.inverse t),
      ← mul_assoc t (Ring.inverse t) (a 0), Ring.mul_inverse_cancel t htu, one_mul]
  | succ m ih =>
    let a' : ℕ → A⟦X⟧ := fun k ↦ a (k + 1)
    let b' : ℕ → A⟦X⟧ := fun k ↦ b (k + 1)
    have ha' : ∀ k, IsUnit (constantCoeff (a' k)) := fun k ↦ ha (k + 1)
    have hb' : ∀ k, constantCoeff (b' k) = 0 := fun k ↦ hb (k + 1)
    let N' := t * cfNumInt a' b' (m : ℤ) + b' m * cfNumInt a' b' ((m : ℤ) - 1)
    let D' := t * cfDenInt a' b' (m : ℤ) + b' m * cfDenInt a' b' ((m : ℤ) - 1)
    have hN' : IsUnit N' := isUnit_tail_mul_cfNumInt_add ha' hb' ht m
    have hD' : IsUnit D' := isUnit_tail_mul_cfDenInt_add ha' hb' ht m
    have hden_eq : t * cfDenInt a b ((m + 1 : ℕ) : ℤ) +
        b (m + 1) * cfDenInt a b (((m + 1 : ℕ) : ℤ) - 1) = N' := by
      have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      rw [hsub, cfDenInt_natCast, cfDenInt_natCast, cfDen_succ_eq_cfNum_shift]
      rw [← cfDenInt_natCast a b m, cfDenInt_eq_cfNumInt_shift_sub_one a b m]
      simp only [N', a', b', cfNumInt_natCast]
    have hnum_eq : t * cfNumInt a b ((m + 1 : ℕ) : ℤ) +
        b (m + 1) * cfNumInt a b (((m + 1 : ℕ) : ℤ) - 1) = a 0 * N' + b 0 * D' := by
      have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      rw [hsub, cfNumInt_natCast, cfNumInt_natCast, cfNum_succ_eq_shift]
      rw [← cfNumInt_natCast a b m, cfNumInt_eq_shift_sub_one a b m]
      simp only [N', D', a', b', cfNumInt_natCast, cfDenInt_natCast]
      ring
    have htail : cfTail a' b' (m + 1) t = N' * Ring.inverse D' := ih ha' hb'
    rw [cfTail_succ, hden_eq, hnum_eq]
    change a 0 + b 0 * Ring.inverse (cfTail a' b' (m + 1) t) =
      (a 0 * N' + b 0 * D') * Ring.inverse N'
    rw [htail, Ring.inverse_mul (Or.inl hN'), Ring.inverse_inverse hD']
    calc
      a 0 + b 0 * (D' * Ring.inverse N')
        = a 0 * (N' * Ring.inverse N') + b 0 * (D' * Ring.inverse N') := by
          rw [Ring.mul_inverse_cancel N' hN', mul_one]
      _ = (a 0 * N' + b 0 * D') * Ring.inverse N' := by ring

/-- Natural-indexed continuant quotient formula for `cfTail a b (m + 2) t` in `A⟦X⟧`. -/
theorem cfTail_succ_succ_eq_div {a b : ℕ → A⟦X⟧}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0)
    {t : A⟦X⟧} (ht : IsUnit (constantCoeff t)) (m : ℕ) :
    cfTail a b (m + 2) t =
      (t * cfNum a b (m + 1) + b (m + 1) * cfNum a b m) *
        Ring.inverse (t * cfDen a b (m + 1) + b (m + 1) * cfDen a b m) := by
  have h := cfTail_succ_eq_div ha hb ht (m + 1)
  have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
  simpa only [hsub, cfNumInt_natCast, cfDenInt_natCast] using h

/-- Every convergent `cfConv a b m` equals the continuant quotient `N_m * D_m⁻¹` in `A⟦X⟧`. -/
theorem cfConv_eq_cfNum_mul_inv_cfDen {a b : ℕ → A⟦X⟧}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0) (m : ℕ) :
    cfConv a b m = cfNum a b m * Ring.inverse (cfDen a b m) := by
  cases m with
  | zero => simp [cfConv_zero]
  | succ m =>
    rw [cfConv_def, cfTail_succ_eq_div ha hb (ha (m + 1)) m, ← cfNumInt_succ, ← cfDenInt_succ,
      cfNumInt_natCast, cfDenInt_natCast]

/-- Exact Euler--Wallis difference formula between consecutive convergents in `A⟦X⟧`. -/
theorem cfConv_succ_sub_cfConv {a b : ℕ → A⟦X⟧}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0) (m : ℕ) :
    cfConv a b (m + 1) - cfConv a b m =
      (-1) ^ m * (∏ k ∈ Finset.range (m + 1), b k) *
        Ring.inverse (cfDen a b m) * Ring.inverse (cfDen a b (m + 1)) := by
  have hDm : IsUnit (cfDen a b m) := isUnit_cfDen ha hb m
  have hDm1 : IsUnit (cfDen a b (m + 1)) := isUnit_cfDen ha hb (m + 1)
  rw [cfConv_eq_cfNum_mul_inv_cfDen ha hb (m + 1), cfConv_eq_cfNum_mul_inv_cfDen ha hb m,
    ← cfNum_succ_mul_cfDen_sub]
  calc
    cfNum a b (m + 1) * Ring.inverse (cfDen a b (m + 1)) -
        cfNum a b m * Ring.inverse (cfDen a b m)
      = cfNum a b (m + 1) * (cfDen a b m * Ring.inverse (cfDen a b m)) *
            Ring.inverse (cfDen a b (m + 1)) -
          cfNum a b m * (cfDen a b (m + 1) * Ring.inverse (cfDen a b (m + 1))) *
            Ring.inverse (cfDen a b m) := by
          rw [Ring.mul_inverse_cancel _ hDm, Ring.mul_inverse_cancel _ hDm1, mul_one, mul_one]
    _ = (cfNum a b (m + 1) * cfDen a b m - cfNum a b m * cfDen a b (m + 1)) *
          Ring.inverse (cfDen a b m) * Ring.inverse (cfDen a b (m + 1)) := by ring

private lemma add_mul_inv_sub_add_mul_inv {u v x y : A⟦X⟧} (hx : IsUnit x) (hy : IsUnit y) :
    (u + v * Ring.inverse x) - (u + v * Ring.inverse y) =
      v * (y - x) * Ring.inverse x * Ring.inverse y := by
  calc
    (u + v * Ring.inverse x) - (u + v * Ring.inverse y)
      = v * (y * Ring.inverse y) * Ring.inverse x -
          v * (x * Ring.inverse x) * Ring.inverse y := by
          rw [Ring.mul_inverse_cancel x hx, Ring.mul_inverse_cancel y hy]
          ring
    _ = v * (y - x) * Ring.inverse x * Ring.inverse y := by ring

/-- Order-`r` contraction for `PowerSeries.cfTail`: if every `b k` has order at least `r` and
`t₁ - t₂` has order at least `s`, then `cfTail a b m t₁ - cfTail a b m t₂` has order at least
`s + r * m`. -/
theorem le_order_cfTail_sub_of_le_order {a b : ℕ → A⟦X⟧} {r s : ℕ}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb0 : ∀ k, constantCoeff (b k) = 0)
    (hb : ∀ k, ∀ i < r, coeff i (b k) = 0)
    {t₁ t₂ : A⟦X⟧} (ht₁ : IsUnit (constantCoeff t₁)) (ht₂ : IsUnit (constantCoeff t₂))
    (hs : (s : ℕ∞) ≤ (t₁ - t₂).order) (m : ℕ) :
    ((s + r * m : ℕ) : ℕ∞) ≤ (cfTail a b m t₁ - cfTail a b m t₂).order := by
  induction m generalizing a b with
  | zero => simpa using hs
  | succ m ih =>
    let a' : ℕ → A⟦X⟧ := fun k ↦ a (k + 1)
    let b' : ℕ → A⟦X⟧ := fun k ↦ b (k + 1)
    have h1 : IsUnit (cfTail a' b' m t₁) := isUnit_cfTail (ha 1) (hb0 1) ht₁ m
    have h2 : IsUnit (cfTail a' b' m t₂) := isUnit_cfTail (ha 1) (hb0 1) ht₂ m
    have hih : ((s + r * m : ℕ) : ℕ∞) ≤ (cfTail a' b' m t₂ - cfTail a' b' m t₁).order := by
      rw [← order_neg, neg_sub]
      exact ih (fun k ↦ ha (k + 1)) (fun k ↦ hb0 (k + 1)) (fun k ↦ hb (k + 1))
    have hb_ord : (r : ℕ∞) ≤ (b 0).order := nat_le_order (b 0) r (hb 0)
    rw [cfTail_succ, cfTail_succ, add_mul_inv_sub_add_mul_inv h1 h2]
    have hstep : ((s + r * (m + 1) : ℕ) : ℕ∞) ≤
        (b 0 * (cfTail a' b' m t₂ - cfTail a' b' m t₁)).order := by
      rw [show s + r * (m + 1) = r + (s + r * m) by ring, Nat.cast_add]
      exact (add_le_add hb_ord hih).trans (le_order_mul _ _)
    exact hstep.trans ((le_self_add.trans (le_order_mul _ _)).trans
      (le_self_add.trans (le_order_mul _ _)))

/-- Order-`r` stabilization for finite tails: any two unit-constant-term tails `t₁, t₂` produce
depth-`m` tails agreeing modulo `X ^ (r * m)`. -/
theorem le_order_cfTail_sub {a b : ℕ → A⟦X⟧} {r : ℕ}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, ∀ i < r, coeff i (b k) = 0)
    {t₁ t₂ : A⟦X⟧} (ht₁ : IsUnit (constantCoeff t₁)) (ht₂ : IsUnit (constantCoeff t₂)) (m : ℕ) :
    ((r * m : ℕ) : ℕ∞) ≤ (cfTail a b m t₁ - cfTail a b m t₂).order := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · have hb0 : ∀ k, constantCoeff (b k) = 0 := fun k ↦ by
      rw [← coeff_zero_eq_constantCoeff_apply]
      exact hb k 0 hr
    have h := le_order_cfTail_sub_of_le_order (s := 0) ha hb0 hb ht₁ ht₂ (by simp) m
    rwa [zero_add] at h

/-- Coefficientwise order-`r` stabilization for finite tails: for any two unit-constant-term tails
`t₁, t₂`, `cfTail a b m t₁` and `cfTail a b m t₂` agree in all degrees `j < r * m`. -/
theorem coeff_cfTail_eq_of_lt {a b : ℕ → A⟦X⟧} {r : ℕ}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, ∀ i < r, coeff i (b k) = 0)
    {t₁ t₂ : A⟦X⟧} (ht₁ : IsUnit (constantCoeff t₁)) (ht₂ : IsUnit (constantCoeff t₂)) (m : ℕ) :
    ∀ j < r * m, coeff j (cfTail a b m t₁) = coeff j (cfTail a b m t₂) := fun j hj ↦ by
  have hsub := nat_le_order_iff.mp (le_order_cfTail_sub ha hb ht₁ ht₂ m) j hj
  rwa [map_sub, sub_eq_zero] at hsub

/-- Order-`r` stabilization for convergents: whenever `m ≤ n`, the difference
`cfConv a b n - cfConv a b m` has order at least `r * (m + 1)`. -/
theorem le_order_cfConv_sub {a b : ℕ → A⟦X⟧} {r : ℕ}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, ∀ i < r, coeff i (b k) = 0)
    {m n : ℕ} (hmn : m ≤ n) :
    ((r * (m + 1) : ℕ) : ℕ∞) ≤ (cfConv a b n - cfConv a b m).order := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    cases k with
    | zero => simp
    | succ k =>
      have hb0 : ∀ j, constantCoeff (b j) = 0 := fun j ↦ by
        rw [← coeff_zero_eq_constantCoeff_apply]
        exact hb j 0 hr
      let a' : ℕ → A⟦X⟧ := fun j ↦ a (m + j)
      let b' : ℕ → A⟦X⟧ := fun j ↦ b (m + j)
      rw [cfConv_add, cfConv_def]
      have ht₁ : IsUnit (constantCoeff (cfConv a' b' (k + 1))) := by
        rw [constantCoeff_cfConv (hb0 m)]
        exact ha m
      have hdiff : (r : ℕ∞) ≤ (cfConv a' b' (k + 1) - a m).order := by
        rw [cfConv_succ]
        have hsub : a' 0 + b' 0 * Ring.inverse (cfConv (fun j ↦ a' (j + 1)) (fun j ↦ b' (j + 1)) k)
            - a m = b m * Ring.inverse (cfConv (fun j ↦ a' (j + 1)) (fun j ↦ b' (j + 1)) k) := by
          simp [a', b']
        rw [hsub]
        exact (nat_le_order (b m) r (hb m)).trans (le_self_add.trans (le_order_mul _ _))
      have hord := le_order_cfTail_sub_of_le_order ha hb0 hb ht₁ (ha m) hdiff m
      rwa [show r + r * m = r * (m + 1) by ring] at hord

/-- Coefficientwise order-`r` stabilization for convergents: if `m ≤ n`, then `cfConv a b n`
and `cfConv a b m` agree in all degrees `j < r * (m + 1)`. -/
theorem coeff_cfConv_eq_of_lt {a b : ℕ → A⟦X⟧} {r : ℕ}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, ∀ i < r, coeff i (b k) = 0)
    {m n : ℕ} (hmn : m ≤ n) :
    ∀ j < r * (m + 1), coeff j (cfConv a b n) = coeff j (cfConv a b m) := fun j hj ↦ by
  have hsub := nat_le_order_iff.mp (le_order_cfConv_sub ha hb hmn) j hj
  rwa [map_sub, sub_eq_zero] at hsub

/-- Consecutive convergents `cfConv a b (m + 1)` and `cfConv a b m` agree below degree
`r * (m + 1)`. -/
theorem coeff_cfConv_succ_eq_of_lt {a b : ℕ → A⟦X⟧} {r : ℕ}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, ∀ i < r, coeff i (b k) = 0) (m : ℕ) :
    ∀ j < r * (m + 1), coeff j (cfConv a b (m + 1)) = coeff j (cfConv a b m) :=
  coeff_cfConv_eq_of_lt ha hb (Nat.le_succ m)

/-- The formal limit of the generalized continued fraction `a_0 + b_0 / (a_1 + b_1 / ...)` in
`A⟦X⟧`, defined coefficientwise by `coeff n (cfLimit a b) = coeff n (cfConv a b (n + 1))`. -/
noncomputable def cfLimit (a b : ℕ → A⟦X⟧) : A⟦X⟧ :=
  PowerSeries.mk fun n ↦ coeff n (cfConv a b (n + 1))

/-- Definitional expansion of `PowerSeries.cfLimit`. -/
theorem cfLimit_def (a b : ℕ → A⟦X⟧) :
    cfLimit a b = PowerSeries.mk fun n ↦ coeff n (cfConv a b (n + 1)) := rfl

/-- Coefficient extraction for `PowerSeries.cfLimit`. -/
@[simp, grind =]
theorem coeff_cfLimit (a b : ℕ → A⟦X⟧) (n : ℕ) :
    coeff n (cfLimit a b) = coeff n (cfConv a b (n + 1)) :=
  coeff_mk n _

/-- When `constantCoeff (b 0) = 0`, the constant coefficient of `cfLimit a b` equals
`constantCoeff (a 0)`. -/
theorem constantCoeff_cfLimit {a b : ℕ → A⟦X⟧} (hb0 : constantCoeff (b 0) = 0) :
    constantCoeff (cfLimit a b) = constantCoeff (a 0) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_cfLimit, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_cfConv hb0]

/-- When `a 0` has a unit constant coefficient and `constantCoeff (b 0) = 0`, `cfLimit a b` is a
unit in `A⟦X⟧`. -/
theorem isUnit_cfLimit {a b : ℕ → A⟦X⟧} (ha0 : IsUnit (constantCoeff (a 0)))
    (hb0 : constantCoeff (b 0) = 0) :
    IsUnit (cfLimit a b) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_cfLimit hb0]
  exact ha0

/-- Coefficient stabilization of `cfLimit` against finite convergents: for every `n < r * (m + 1)`,
`coeff n (cfLimit a b) = coeff n (cfConv a b m)`. -/
theorem coeff_cfLimit_eq_coeff_cfConv {a b : ℕ → A⟦X⟧} {r : ℕ}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, ∀ i < r, coeff i (b k) = 0)
    {m n : ℕ} (hn : n < r * (m + 1)) :
    coeff n (cfLimit a b) = coeff n (cfConv a b m) := by
  have hr : 1 ≤ r := by
    by_contra h
    have hr0 : r = 0 := by omega
    subst hr0
    omega
  rw [coeff_cfLimit]
  rcases le_total m (n + 1) with hle | hle
  · exact coeff_cfConv_eq_of_lt ha hb hle n hn
  · have hn2 : n < r * (n + 2) := lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left (n + 2) hr)
    exact (coeff_cfConv_eq_of_lt ha hb hle n hn2).symm

/-- Order-`r` approximation of `cfLimit a b` by its `m`-th convergent:
`cfLimit a b - cfConv a b m` has order at least `r * (m + 1)`. -/
theorem le_order_cfLimit_sub_cfConv {a b : ℕ → A⟦X⟧} {r : ℕ}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, ∀ i < r, coeff i (b k) = 0) (m : ℕ) :
    ((r * (m + 1) : ℕ) : ℕ∞) ≤ (cfLimit a b - cfConv a b m).order :=
  nat_le_order _ _ fun n hn ↦ by
    rw [map_sub, coeff_cfLimit_eq_coeff_cfConv ha hb hn, sub_self]

/-- Coefficient stabilization of `cfLimit` against any unit-constant-term tail: for every
`n < r * m`, `coeff n (cfLimit a b) = coeff n (cfTail a b m t)`. -/
theorem coeff_cfLimit_eq_coeff_cfTail {a b : ℕ → A⟦X⟧} {r : ℕ}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, ∀ i < r, coeff i (b k) = 0)
    {t : A⟦X⟧} (ht : IsUnit (constantCoeff t)) {m n : ℕ} (hn : n < r * m) :
    coeff n (cfLimit a b) = coeff n (cfTail a b m t) := by
  have hn' : n < r * (m + 1) := hn.trans_le (Nat.mul_le_mul_left r (Nat.le_succ m))
  rw [coeff_cfLimit_eq_coeff_cfConv ha hb hn', cfConv_def]
  exact coeff_cfTail_eq_of_lt ha hb (ha m) ht m n hn

/-- Order-`r` approximation of `cfLimit a b` by any unit-constant-term depth-`m` tail. -/
theorem le_order_cfLimit_sub_cfTail {a b : ℕ → A⟦X⟧} {r : ℕ}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, ∀ i < r, coeff i (b k) = 0)
    {t : A⟦X⟧} (ht : IsUnit (constantCoeff t)) (m : ℕ) :
    ((r * m : ℕ) : ℕ∞) ≤ (cfLimit a b - cfTail a b m t).order :=
  nat_le_order _ _ fun n hn ↦ by
    rw [map_sub, coeff_cfLimit_eq_coeff_cfTail ha hb ht hn, sub_self]

/-- **Shift equation** for the formal continued-fraction limit in `A⟦X⟧`:
`cfLimit a b = a 0 + b 0 * Ring.inverse (cfLimit (a ∘ succ) (b ∘ succ))`. -/
theorem cfLimit_eq_add_mul_inv {a b : ℕ → A⟦X⟧}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0) :
    cfLimit a b =
      a 0 + b 0 * Ring.inverse (cfLimit (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1))) := by
  have hb1 : ∀ k, ∀ i < 1, coeff i (b k) = 0 := fun k i hi ↦ by
    rw [Nat.lt_one_iff.mp hi, coeff_zero_eq_constantCoeff_apply, hb k]
  let a' : ℕ → A⟦X⟧ := fun k ↦ a (k + 1)
  let b' : ℕ → A⟦X⟧ := fun k ↦ b (k + 1)
  have ha' : ∀ k, IsUnit (constantCoeff (a' k)) := fun k ↦ ha (k + 1)
  have hb'1 : ∀ k, ∀ i < 1, coeff i (b' k) = 0 := fun k ↦ hb1 (k + 1)
  ext n
  have h1 : coeff n (cfLimit a b) = coeff n (cfConv a b (n + 2)) :=
    coeff_cfLimit_eq_coeff_cfConv ha hb1 (by omega)
  rw [h1, cfConv_succ]
  have huL : IsUnit (cfLimit a' b') := isUnit_cfLimit (ha 1) (hb 1)
  have huC : IsUnit (cfConv a' b' (n + 1)) := isUnit_cfConv (ha 1) (hb 1) (n + 1)
  have hdiff : ((n + 2 : ℕ) : ℕ∞) ≤ (cfLimit a' b' - cfConv a' b' (n + 1)).order := by
    have h := le_order_cfLimit_sub_cfConv ha' hb'1 (n + 1)
    rwa [one_mul] at h
  have hsub_ord : ((n + 3 : ℕ) : ℕ∞) ≤
      ((a 0 + b 0 * Ring.inverse (cfConv a' b' (n + 1))) -
        (a 0 + b 0 * Ring.inverse (cfLimit a' b'))).order := by
    rw [add_mul_inv_sub_add_mul_inv huC huL]
    have hb0_ord : (1 : ℕ∞) ≤ (b 0).order := one_le_order_iff_constCoeff_eq_zero.mpr (hb 0)
    have hmul : ((n + 3 : ℕ) : ℕ∞) ≤ (b 0 * (cfLimit a' b' - cfConv a' b' (n + 1))).order := by
      rw [show n + 3 = 1 + (n + 2) by omega, Nat.cast_add, Nat.cast_one]
      exact (add_le_add hb0_ord hdiff).trans (le_order_mul _ _)
    exact hmul.trans ((le_self_add.trans (le_order_mul _ _)).trans
      (le_self_add.trans (le_order_mul _ _)))
  have hzero := nat_le_order_iff.mp hsub_ord n (by omega)
  rwa [map_sub, sub_eq_zero] at hzero

/-- **Tail-sequence uniqueness**: if `g : ℕ → A⟦X⟧` satisfies
`g k = a k + b k * Ring.inverse (g (k + 1))` for all `k`, then `g 0 = cfLimit a b`. -/
theorem eq_cfLimit_of_shift {a b g : ℕ → A⟦X⟧}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0)
    (hg : ∀ k, g k = a k + b k * Ring.inverse (g (k + 1))) :
    g 0 = cfLimit a b := by
  have hb1 : ∀ k, ∀ i < 1, coeff i (b k) = 0 := fun k i hi ↦ by
    rw [Nat.lt_one_iff.mp hi, coeff_zero_eq_constantCoeff_apply, hb k]
  have hgu : ∀ k, IsUnit (constantCoeff (g k)) := fun k ↦ by
    rw [hg k, map_add, map_mul, hb k, zero_mul, add_zero]
    exact ha k
  ext n
  rw [eq_cfTail_of_shift a b g hg (n + 1)]
  exact (coeff_cfLimit_eq_coeff_cfTail ha hb1 (hgu (n + 1)) (by omega)).symm

/-- Tail-sequence uniqueness at every index `k`: if `g j = a j + b j * Ring.inverse (g (j + 1))`
for all `j`, then `g k = cfLimit (fun j ↦ a (k + j)) (fun j ↦ b (k + j))`. -/
theorem eq_cfLimit_shift_of_shift {a b g : ℕ → A⟦X⟧}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0)
    (hg : ∀ k, g k = a k + b k * Ring.inverse (g (k + 1))) (k : ℕ) :
    g k = cfLimit (fun j ↦ a (k + j)) (fun j ↦ b (k + j)) := by
  have h := eq_cfLimit_of_shift (a := fun j ↦ a (k + j)) (b := fun j ↦ b (k + j))
    (g := fun j ↦ g (k + j)) (fun j ↦ ha (k + j)) (fun j ↦ hb (k + j))
    (fun j ↦ by simpa only [Nat.add_assoc] using hg (k + j))
  simpa using h

/-- Iterated shift identity: `cfLimit a b = cfTail a b m (cfLimit (a ∘ (m + ·)) (b ∘ (m + ·)))`.
-/
theorem cfLimit_eq_cfTail_cfLimit_shift {a b : ℕ → A⟦X⟧}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0) (m : ℕ) :
    cfLimit a b = cfTail a b m (cfLimit (fun j ↦ a (m + j)) (fun j ↦ b (m + j))) := by
  let g : ℕ → A⟦X⟧ := fun k ↦ cfLimit (fun j ↦ a (k + j)) (fun j ↦ b (k + j))
  have hg : ∀ k, g k = a k + b k * Ring.inverse (g (k + 1)) := fun k ↦ by
    have hshift := cfLimit_eq_add_mul_inv (a := fun j ↦ a (k + j)) (b := fun j ↦ b (k + j))
      (fun j ↦ ha (k + j)) (fun j ↦ hb (k + j))
    simpa only [g, Nat.add_zero, Nat.add_assoc, Nat.add_comm 1] using hshift
  simpa [g] using eq_cfTail_of_shift a b g hg m

/-- Fixed-point characterization for constant partial sequences: if `α` has unit constant
coefficient and `constantCoeff β = 0`, then any `h : A⟦X⟧` satisfying
`h = α + β * Ring.inverse h` equals `cfLimit (fun _ ↦ α) (fun _ ↦ β)`. -/
theorem eq_cfLimit_const_of_eq_add_mul_inv {α β h : A⟦X⟧}
    (hα : IsUnit (constantCoeff α)) (hβ : constantCoeff β = 0)
    (hh : h = α + β * Ring.inverse h) :
    h = cfLimit (fun _ ↦ α) (fun _ ↦ β) :=
  eq_cfLimit_of_shift (g := fun _ ↦ h) (fun _ ↦ hα) (fun _ ↦ hβ) (fun _ ↦ hh)

/-- Functoriality of `PowerSeries.cfTail` under `PowerSeries.map f` for a ring homomorphism
`f : A →+* B`. -/
theorem map_cfTail {B : Type*} [CommRing B] (f : A →+* B) {a b : ℕ → A⟦X⟧}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0)
    {t : A⟦X⟧} (ht : IsUnit (constantCoeff t)) (m : ℕ) :
    PowerSeries.map f (cfTail a b m t) =
      cfTail (fun k ↦ PowerSeries.map f (a k)) (fun k ↦ PowerSeries.map f (b k)) m
        (PowerSeries.map f t) := by
  induction m generalizing a b with
  | zero => rfl
  | succ m ih =>
    have hu : IsUnit (cfTail (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) m t) :=
      isUnit_cfTail (ha 1) (hb 1) ht m
    rw [cfTail_succ, cfTail_succ, map_add, map_mul, hu.map_ringInverse (PowerSeries.map f),
      ih (fun k ↦ ha (k + 1)) (fun k ↦ hb (k + 1))]

/-- Functoriality of `PowerSeries.cfConv` under `PowerSeries.map f` for a ring homomorphism
`f : A →+* B`. -/
theorem map_cfConv {B : Type*} [CommRing B] (f : A →+* B) {a b : ℕ → A⟦X⟧}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0) (m : ℕ) :
    PowerSeries.map f (cfConv a b m) =
      cfConv (fun k ↦ PowerSeries.map f (a k)) (fun k ↦ PowerSeries.map f (b k)) m :=
  map_cfTail f ha hb (ha m) m

/-- Functoriality of `PowerSeries.cfLimit` under `PowerSeries.map f` for a ring homomorphism
`f : A →+* B`. -/
theorem map_cfLimit {B : Type*} [CommRing B] (f : A →+* B) {a b : ℕ → A⟦X⟧}
    (ha : ∀ k, IsUnit (constantCoeff (a k))) (hb : ∀ k, constantCoeff (b k) = 0) :
    PowerSeries.map f (cfLimit a b) =
      cfLimit (fun k ↦ PowerSeries.map f (a k)) (fun k ↦ PowerSeries.map f (b k)) := by
  ext n
  rw [coeff_map, coeff_cfLimit, coeff_cfLimit, ← coeff_map, map_cfConv f ha hb]

end PowerSeriesRing

section Witnesses

/-- Concrete `[Nontrivial]` positive witness over `ℤ⟦X⟧`: the constant-coefficient continued
fraction `g = 1 - X / (1 - X / (1 - ...))` satisfies the quadratic equation `(1 - g) * g = X`
and has initial coefficients `coeff 0 g = 1`, `coeff 1 g = -1`, `coeff 2 g = -1`. -/
theorem cfLimit_one_neg_X_int :
    let g : ℤ⟦X⟧ := cfLimit (fun _ ↦ 1) (fun _ ↦ -X)
    (1 - g) * g = X ∧ coeff 0 g = 1 ∧ coeff 1 g = -1 ∧ coeff 2 g = -1 := by
  intro g
  have ha : ∀ _ : ℕ, IsUnit (constantCoeff (1 : ℤ⟦X⟧)) := fun _ ↦ by
    rw [constantCoeff_one]; exact isUnit_one
  have hb : ∀ _ : ℕ, constantCoeff (-X : ℤ⟦X⟧) = 0 := fun _ ↦ by
    rw [map_neg, constantCoeff_X, neg_zero]
  have hshift : g = 1 + (-X) * Ring.inverse g := cfLimit_eq_add_mul_inv ha hb
  have hgu : IsUnit g := isUnit_cfLimit (ha 0) (hb 0)
  have hquad : (1 - g) * g = X := by
    have hmul : g * g = g - X := by
      calc
        g * g = (1 + (-X) * Ring.inverse g) * g := congrArg (· * g) hshift
        _ = g + (-X) * (Ring.inverse g * g) := by ring
        _ = g - X := by rw [Ring.inverse_mul_cancel g hgu, mul_one]; ring
    linear_combination -hmul
  have hc0 : coeff 0 g = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_cfLimit (hb 0), constantCoeff_one]
  have hc1 : coeff 1 g = -1 := by
    have h1 := congrArg (coeff 1) hquad
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_one_X] at h1
    simp [Finset.sum_range_succ, hc0] at h1
    omega
  have hc2 : coeff 2 g = -1 := by
    have h2 := congrArg (coeff 2) hquad
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_X] at h2
    simp [Finset.sum_range_succ, hc0, hc1] at h2
    omega
  exact ⟨hquad, hc0, hc1, hc2⟩

/-- Concrete order-`2` stabilization witness over `ℤ⟦X⟧`: for `a _ = 1` and `b _ = X ^ 2`,
`cfLimit a b` agrees with `cfConv a b 1 = 1 + X ^ 2` through degree `3` (below `2 * 2 = 4`). -/
theorem cfLimit_one_X_sq_int :
    ∀ j < 4, coeff j (cfLimit (fun _ : ℕ ↦ (1 : ℤ⟦X⟧)) (fun _ : ℕ ↦ (X : ℤ⟦X⟧) ^ 2)) =
      coeff j (1 + (X : ℤ⟦X⟧) ^ 2) := by
  have ha : ∀ _ : ℕ, IsUnit (constantCoeff (1 : ℤ⟦X⟧)) := fun _ ↦ by
    rw [constantCoeff_one]; exact isUnit_one
  have hb : ∀ _ : ℕ, ∀ i < 2, coeff i ((X : ℤ⟦X⟧) ^ 2) = 0 := fun _ i hi ↦ by
    rw [coeff_X_pow, ite_eq_right]
    omega
  intro j hj
  rw [coeff_cfLimit_eq_coeff_cfConv (r := 2) (m := 1) ha hb hj]
  simp [cfConv_succ]

/-- Sharpness witness for the unit-constant-term hypothesis: in `ℤ⟦X⟧`, when `a 0 = 1`,
`a (k + 1) = X` (a non-unit), and `b _ = X`, the convergent `cfConv a b 1` hits
`Ring.inverse X = 0` and disagrees with `cfNum a b 1 * Ring.inverse (cfDen a b 1)`. -/
theorem cfConv_one_ne_cfNum_mul_inv_cfDen_nonunit_int :
    let a : ℕ → ℤ⟦X⟧ := fun k ↦ if k = 0 then 1 else X
    let b : ℕ → ℤ⟦X⟧ := fun _ ↦ X
    ¬ IsUnit (cfDen a b 1) ∧ cfConv a b 1 ≠ cfNum a b 1 * Ring.inverse (cfDen a b 1) := by
  intro a b
  have hX : ¬ IsUnit (X : ℤ⟦X⟧) := by
    rw [isUnit_iff_constantCoeff, constantCoeff_X]
    exact not_isUnit_zero
  have hinvX : Ring.inverse (X : ℤ⟦X⟧) = 0 := Ring.inverse_non_unit X hX
  refine ⟨by simpa [a] using hX, ?_⟩
  have hconv : cfConv a b 1 = 1 := by
    simp [cfConv_succ, a, b, hinvX]
  have hquot : cfNum a b 1 * Ring.inverse (cfDen a b 1) = 0 := by
    simp [cfDen_one, a, hinvX]
  rw [hconv, hquot]
  exact one_ne_zero

/-- Sharpness witness for `constantCoeff (b k) = 0`: in `ℤ⟦X⟧`, when `a _ = 1` and `b _ = -1`,
the convergents oscillate (`cfConv a b 0 = 1`, `cfConv a b 1 = 0`, `cfConv a b 2 = 1`), failing
even degree-`0` stabilization. -/
theorem cfConv_oscillates_of_unit_partial_num_int :
    let a : ℕ → ℤ⟦X⟧ := fun _ ↦ 1
    let b : ℕ → ℤ⟦X⟧ := fun _ ↦ -1
    cfConv a b 0 = 1 ∧ cfConv a b 1 = 0 ∧ cfConv a b 2 = 1 ∧
      coeff 0 (cfConv a b 1) ≠ coeff 0 (cfConv a b 0) := by
  intro a b
  have h0 : cfConv a b 0 = 1 := rfl
  have h1 : cfConv a b 1 = 0 := by
    simp [cfConv_succ, a, b]
  have h2 : cfConv a b 2 = 1 := by
    rw [cfConv_succ]
    change (1 : ℤ⟦X⟧) + (-1) * Ring.inverse (cfConv a b 1) = 1
    rw [h1, Ring.inverse_zero, mul_zero, add_zero]
  refine ⟨h0, h1, h2, ?_⟩
  rw [h0, h1]
  simp

end Witnesses

end PowerSeries

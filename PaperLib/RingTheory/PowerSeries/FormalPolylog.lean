/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.PowerSeries.Polylog

/-!
# Formal Integer-Weight Polylogarithms and the Euler Derivative

Compatibility module factoring `PowerSeries.formalPolylog` onto the canonical formal
polylogarithm power series `PowerSeries.polylog` in `PaperLib.RingTheory.PowerSeries.Polylog`.
All results follow directly from the canonical `PowerSeries.polylog` development under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PowerSeries.formalPolylog`: alias for `PowerSeries.polylog`, the formal integer-weight
  polylogarithm `∑_{n ≥ 1} n^(-s) X^n ∈ A⟦X⟧`.

## Main results

* `PowerSeries.formalPolylog_eq_polylog`, `PowerSeries.coeff_formalPolylog`,
  `PowerSeries.constantCoeff_formalPolylog`, `PowerSeries.map_formalPolylog`: coefficient
  formulas and base change along `ℚ`-algebra homomorphisms.
* `PowerSeries.eulerTheta_formalPolylog`, `PowerSeries.pow_eulerTheta_formalPolylog`,
  `PowerSeries.pow_two_eulerTheta_formalPolylog_three`,
  `PowerSeries.pow_eulerTheta_formalPolylog_one`: Euler derivative recursion
  `θ(Li_s(X)) = Li_{s - 1}(X)` and iterated weight shifts.
* `PowerSeries.formalPolylog_one_eq_neg_rescale_log`,
  `PowerSeries.formalPolylog_one_eq_neg_subst_log`,
  `PowerSeries.derivative_formalPolylog_one`,
  `PowerSeries.one_sub_X_mul_derivative_formalPolylog_one`,
  `PowerSeries.formalPolylog_zero_eq_X_mul_mk_one`,
  `PowerSeries.one_sub_X_mul_formalPolylog_zero`,
  `PowerSeries.one_sub_X_sq_mul_formalPolylog_neg_one`: logarithmic and rational closed-form
  identities.
* `PowerSeries.hasSum_coeff_formalPolylog_mul_pow`,
  `PowerSeries.tsum_coeff_formalPolylog_mul_pow`,
  `PowerSeries.tsum_coeff_formalPolylog_mul_pow_neg_nat`: open unit-disk convergence to
  `Complex.polylog` and agreement with `TauCeti.Polylog.polylog` at nonpositive weights.
* `PowerSeries.formalPolylog_one_ne_zero`,
  `PowerSeries.formalPolylog_three_ne_formalPolylog_one`,
  `PowerSeries.tsum_coeff_formalPolylog_neg_one_half`: nontriviality, separation, and analytic
  evaluation benchmarks.

## References

* L. Lewin, *Polylogarithms and Associated Functions*, North-Holland Publishing Co., New York,
  1981.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 1997,
  `doi:10.1017/cbo9780511805967`.
* M. Kaneko, *Poly-Bernoulli numbers*, J. Théor. Nombres Bordeaux **9** (1997), no. 1, 221–228,
  `doi:10.5802/jtnb.197`.
* Murad Alim, *Difference equation for the Gromov-Witten potential of the resolved conifold*,
  arXiv:2011.12759 (2020) (source licensed under CC BY 4.0).

## Tags

formal power series, polylogarithm, Euler derivative, logarithmic series
-/

public section

open scoped PowerSeries

namespace PowerSeries

section FormalPolylog

variable (A : Type*) [CommRing A] [Algebra ℚ A]

/-- The formal polylogarithm of integer weight `s : ℤ` over a commutative `ℚ`-algebra `A`,
`Li_s(X) = ∑_{n ≥ 1} n^(-s) X^n ∈ A⟦X⟧`, defined via the canonical `PowerSeries.polylog`. -/
@[expose] def formalPolylog (s : ℤ) : A⟦X⟧ :=
  polylog A s

variable {A}

/-- `PowerSeries.formalPolylog` agrees definitionally with `PowerSeries.polylog`. -/
theorem formalPolylog_eq_polylog (s : ℤ) :
    formalPolylog A s = polylog A s :=
  rfl

/-- Definitional expansion of `PowerSeries.formalPolylog`. -/
theorem formalPolylog_def (s : ℤ) :
    formalPolylog A s = mk fun n ↦ if n = 0 then 0 else algebraMap ℚ A ((n : ℚ) ^ (-s)) :=
  rfl

/-- Coefficient formula for `PowerSeries.formalPolylog`: `0` at degree `0` and `(n : ℚ) ^ (-s)`
in `A` for `n ≠ 0`. -/
@[simp, grind =]
theorem coeff_formalPolylog (s : ℤ) (n : ℕ) :
    coeff n (formalPolylog A s) = if n = 0 then 0 else algebraMap ℚ A ((n : ℚ) ^ (-s)) :=
  coeff_polylog s n

/-- The constant coefficient of `formalPolylog A s` vanishes. -/
@[simp, grind =]
theorem constantCoeff_formalPolylog (s : ℤ) :
    constantCoeff (formalPolylog A s) = 0 :=
  constantCoeff_polylog s

/-- The degree-`0` coefficient of `formalPolylog A s` vanishes. -/
@[grind =]
theorem coeff_zero_formalPolylog (s : ℤ) :
    coeff 0 (formalPolylog A s) = 0 :=
  coeff_zero_polylog s

/-- The degree-`1` coefficient of `formalPolylog A s` equals `1`. -/
@[grind =]
theorem coeff_one_formalPolylog (s : ℤ) :
    coeff 1 (formalPolylog A s) = 1 :=
  coeff_one_polylog s

/-- Base change of formal polylogarithms along a ring homomorphism between `ℚ`-algebras. -/
@[simp]
theorem map_formalPolylog {B : Type*} [CommRing B] [Algebra ℚ B] (f : A →+* B) (s : ℤ) :
    map f (formalPolylog A s) = formalPolylog B s :=
  map_polylog f s

/-- **Euler derivative recursion**: applying `PowerSeries.eulerTheta A` lowers the integer weight
of `formalPolylog A s` by `1`. -/
@[simp, grind =]
theorem eulerTheta_formalPolylog (s : ℤ) :
    eulerTheta A (formalPolylog A s) = formalPolylog A (s - 1) :=
  eulerTheta_polylog s

/-- Iterated Euler derivative recursion: `θ^k(Li_s(X)) = Li_{s - k}(X)` for all `s : ℤ` and
`k : ℕ`. -/
@[simp, grind =]
theorem pow_eulerTheta_formalPolylog (k : ℕ) (s : ℤ) :
    (eulerTheta A ^ k) (formalPolylog A s) = formalPolylog A (s - k) :=
  pow_eulerTheta_polylog k s

/-- Twice applying the Euler derivative to `Li_3(X)` yields `Li_1(X)`. -/
theorem pow_two_eulerTheta_formalPolylog_three :
    (eulerTheta A ^ 2) (formalPolylog A 3) = formalPolylog A 1 := by
  rw [pow_eulerTheta_formalPolylog]
  norm_num

/-- Applying `θ^(2g - 2)` to `Li_1(X)` yields `Li_{3 - 2g}(X)` for `g ≥ 1`. -/
theorem pow_eulerTheta_formalPolylog_one {g : ℕ} (hg : 1 ≤ g) :
    (eulerTheta A ^ (2 * g - 2)) (formalPolylog A 1) = formalPolylog A (3 - 2 * (g : ℤ)) := by
  rw [pow_eulerTheta_formalPolylog]
  congr 1
  omega

/-- Closed form for weight `1` via `PowerSeries.rescale (-1)`: `Li_1(X) = -log(1 - X)`. -/
theorem formalPolylog_one_eq_neg_rescale_log :
    formalPolylog A 1 = -rescale (-1 : A) (log A) :=
  polylog_one

/-- Closed form for weight `1` as `-log(1 - X)`, realized via substitution of `-X` into
`PowerSeries.log A`. -/
theorem formalPolylog_one_eq_neg_subst_log :
    formalPolylog A 1 = -((log A).subst (-X)) := by
  simpa [rescale_eq_subst] using formalPolylog_one_eq_neg_rescale_log (A := A)

/-- The formal derivative of `Li_1(X)` is the geometric series `∑_{n ≥ 0} X^n`. -/
theorem derivative_formalPolylog_one :
    d⁄dX (formalPolylog A 1) = mk 1 := by
  rw [formalPolylog_eq_polylog, derivative_polylog]
  norm_num [polylogDivX_zero]

/-- Product identity `(1 - X) d/dX Li_1(X) = 1` in `A⟦X⟧`. -/
theorem one_sub_X_mul_derivative_formalPolylog_one :
    (1 - X) * d⁄dX (formalPolylog A 1) = 1 := by
  rw [derivative_formalPolylog_one, ← polylogDivX_zero (R := A), one_sub_X_mul_polylogDivX_zero]

/-- Closed form `Li_0(X) = X · (1 + X + X^2 + ⋯)` in `A⟦X⟧`. -/
theorem formalPolylog_zero_eq_X_mul_mk_one :
    formalPolylog A 0 = X * mk 1 := by
  rw [formalPolylog_eq_polylog, ← polylogDivX_zero, X_mul_polylogDivX]

/-- Rational closed form `(1 - X) Li_0(X) = X` in `A⟦X⟧`. -/
theorem one_sub_X_mul_formalPolylog_zero :
    (1 - X) * formalPolylog A 0 = X := by
  rw [formalPolylog_eq_polylog, mul_comm, polylog_zero_mul_one_sub_X]

/-- Rational closed form `(1 - X)^2 Li_{-1}(X) = X` in `A⟦X⟧`. -/
theorem one_sub_X_sq_mul_formalPolylog_neg_one :
    (1 - X) ^ 2 * formalPolylog A (-1) = X :=
  one_sub_X_sq_mul_polylog_neg_one

end FormalPolylog

section ComplexUnitDisk

/-- On the open unit disk `‖w‖ < 1`, the power series `∑_{n ≥ 0} [X^n](Li_s(X)) w^n` sums to
`Complex.polylog s w` for every integer weight `s : ℤ`. -/
theorem hasSum_coeff_formalPolylog_mul_pow (s : ℤ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦ coeff n (formalPolylog ℂ s) * w ^ n) (Complex.polylog s w) :=
  hasSum_coeff_polylog_mul_pow s hw

/-- On the open unit disk `‖w‖ < 1`, the `tsum` of `formalPolylog ℂ s` evaluated at `w` equals
`Complex.polylog s w`. -/
theorem tsum_coeff_formalPolylog_mul_pow (s : ℤ) {w : ℂ} (hw : ‖w‖ < 1) :
    ∑' n : ℕ, coeff n (formalPolylog ℂ s) * w ^ n = Complex.polylog s w :=
  tsum_coeff_polylog_mul_pow s hw

/-- On the open unit disk `‖w‖ < 1`, evaluating `formalPolylog ℂ (-r)` (`r : ℕ`) recovers the
principal integer-weight polylogarithm `TauCeti.Polylog.polylog (-r) w`. -/
theorem tsum_coeff_formalPolylog_mul_pow_neg_nat (r : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    ∑' n : ℕ, coeff n (formalPolylog ℂ (-(r : ℤ))) * w ^ n =
      TauCeti.Polylog.polylog (-(r : ℤ)) w :=
  tsum_coeff_polylog_mul_pow_neg_nat r hw

end ComplexUnitDisk

section Witnesses

/-- Non-vacuity witness: over any nontrivial `ℚ`-algebra `A`, `Li_1(X) ≠ 0`. -/
theorem formalPolylog_one_ne_zero (A : Type*) [CommRing A] [Algebra ℚ A] [Nontrivial A] :
    formalPolylog A 1 ≠ 0 :=
  polylog_one_ne_zero A

/-- Separation witness: over any nontrivial `ℚ`-algebra `A`, `Li_3(X) ≠ Li_1(X)` (distinguished at
degree `2`). -/
theorem formalPolylog_three_ne_formalPolylog_one (A : Type*) [CommRing A] [Algebra ℚ A]
    [Nontrivial A] :
    formalPolylog A 3 ≠ formalPolylog A 1 :=
  polylog_three_ne_polylog_one A

/-- Analytic benchmark witness: evaluating `formalPolylog ℂ (-1)` at `w = 1 / 2` yields `2`. -/
theorem tsum_coeff_formalPolylog_neg_one_half :
    ∑' n : ℕ, coeff n (formalPolylog ℂ (-1)) * (1 / 2 : ℂ) ^ n = 2 :=
  tsum_coeff_polylog_neg_one_half

end Witnesses

end PowerSeries

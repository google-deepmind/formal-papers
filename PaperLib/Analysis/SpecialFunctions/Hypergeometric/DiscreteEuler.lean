module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.Polynomial.Pochhammer

import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Discrete Euler Operators, Coordinatewise Euler Operators, and Gamma Moment Integrals

This module develops three foundational algebraic and analytic tools for univariate and
multivariate hypergeometric series and difference equations:

1. **Backward shifts and discrete Euler operators (`DiscreteDiff`)**:
   - backward shift `DiscreteDiff.backShift` (`f (t - h)`) with linearity API;
   - discrete Euler operator `DiscreteDiff.discreteTheta` (`t * Δ_[1] f (t - 1) =
     t * (f t - f (t - 1))`), linearity over rings, infinite-sum interchange on `ℂ`, and the
     bundled linear endomorphism `DiscreteDiff.discreteThetaLinearMap`;
   - eigenfunction identities for falling factorials `(descPochhammer R n).eval t` and
     alternating rising Pochhammer symbols `(-1)^n * (ascPochhammer R n).eval (-t)`, iterated
     forward differences of `(-1)^n * (ascPochhammer R n).eval (-t)`, and bivariate commutativity.
2. **Coordinatewise Euler operators on `MvPowerSeries` (`MvPowerSeries`)**:
   - coordinatewise Euler operator `MvPowerSeries.coordEulerOp i` (`X i * pderiv i f`) with
     coefficient extraction `MvPowerSeries.coeff_coordEulerOp`, action on constants and
     indeterminates, pairwise commutativity `MvPowerSeries.coordEulerOp_comm`, iterated derivative
     coefficient formula `MvPowerSeries.coeff_X_pow_mul_pderiv_iter`, and falling-factorial operator
     factorization `MvPowerSeries.X_pow_mul_pderiv_iter_eq_prod`;
   - bivariate commuting-operator elimination `MvPowerSeries.commuting_operator_pair_elim`.
3. **Pochhammer step-splitting and Euler--Gamma moment integrals (`Hypergeometric`, `Complex`)**:
   - step-splitting identity `Hypergeometric.ascPochhammer_eval_mul_nat` over characteristic-zero
     fields: `(u)_{m * k} = k ^ (m * k) * ∏ i : Fin k, ((u + i) / k)_m`;
   - shifted Gamma identity `Complex.Gamma_add_nat_eq_Gamma_mul_ascPochhammer`, moment integrals
     `Complex.integral_exp_neg_mul_cpow_mul_pow_eq`, and finite bivariate polynomial integration
     `Complex.integral_exp_neg_mul_cpow_mul_finset_sum` on `(0, ∞)`.

## Main declarations

* `DiscreteDiff.backShift`, `DiscreteDiff.backShift_def`, `DiscreteDiff.backShift_apply`,
  `DiscreteDiff.backShift_zero`, `DiscreteDiff.backShift_add`, `DiscreteDiff.backShift_sub`,
  `DiscreteDiff.backShift_neg`, `DiscreteDiff.backShift_const_mul`, `DiscreteDiff.backShift_smul`.
* `DiscreteDiff.discreteTheta`, `DiscreteDiff.discreteTheta_def`,
  `DiscreteDiff.discreteTheta_apply`, `DiscreteDiff.discreteTheta_zero`,
  `DiscreteDiff.discreteTheta_const`, `DiscreteDiff.discreteTheta_add`,
  `DiscreteDiff.discreteTheta_sub`, `DiscreteDiff.discreteTheta_neg`,
  `DiscreteDiff.discreteTheta_const_mul`, `DiscreteDiff.discreteTheta_finset_sum`,
  `DiscreteDiff.discreteTheta_tsum`, `DiscreteDiff.discreteThetaLinearMap`,
  `DiscreteDiff.discreteThetaLinearMap_def`, `DiscreteDiff.discreteThetaLinearMap_apply`.
* `DiscreteDiff.discreteTheta_descPochhammer_eval`,
  `DiscreteDiff.discreteTheta_neg_one_pow_ascPochhammer`,
  `DiscreteDiff.fwdDiff_neg_one_pow_ascPochhammer`,
  `DiscreteDiff.fwdDiff_iter_neg_one_pow_ascPochhammer`,
  `DiscreteDiff.discreteTheta_comm_bivariate`, `DiscreteDiff.discreteTheta_falling_two_at_five`.
* `MvPowerSeries.coordEulerOp`, `MvPowerSeries.coordEulerOp_def`,
  `MvPowerSeries.coordEulerOp_apply`, `MvPowerSeries.coeff_coordEulerOp`,
  `MvPowerSeries.coordEulerOp_C`, `MvPowerSeries.coordEulerOp_X_self`,
  `MvPowerSeries.coordEulerOp_X_of_ne`, `MvPowerSeries.coordEulerOp_X`,
  `MvPowerSeries.coordEulerOp_comm`, `MvPowerSeries.coeff_X_pow_mul_pderiv_iter`,
  `MvPowerSeries.X_pow_mul_pderiv_iter_eq_prod`, `MvPowerSeries.commuting_operator_pair_elim`,
  `MvPowerSeries.coordEulerOp_X_zero_sq_mul_X_one`.
* `Hypergeometric.ascPochhammer_eval_mul_nat`,
  `Hypergeometric.ascPochhammer_eval_mul_nat_two_two`.
* `Complex.Gamma_add_nat_eq_Gamma_mul_ascPochhammer`,
  `Complex.integrableOn_exp_neg_mul_cpow_mul_pow`,
  `Complex.integral_exp_neg_mul_cpow_mul_pow_eq`,
  `Complex.integrableOn_exp_neg_mul_cpow_mul_finset_sum`,
  `Complex.integral_exp_neg_mul_cpow_mul_finset_sum`,
  `Complex.integral_exp_neg_mul_cpow_mul_pow_one_three`.

## References

* Ravi Dwivedi, Vivek Sahai, *On the discrete analogues of Appell function $F_4$*,
  arXiv:2402.18931 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function Polynomial
open scoped fwdDiff

/-! ### 1. Backward Shifts and Discrete Euler Operators -/

namespace DiscreteDiff

section BackShift

/-- The backward shift operator of step `h`, mapping `f` to `t ↦ f (t - h)`. -/
def backShift {R G : Type*} [Sub R] (h : R) (f : R → G) (t : R) : G :=
  f (t - h)

/-- Definitional expansion of `DiscreteDiff.backShift`. -/
theorem backShift_def {R G : Type*} [Sub R] (h : R) (f : R → G) :
    backShift h f = fun t ↦ f (t - h) :=
  rfl

/-- Pointwise evaluation of `DiscreteDiff.backShift`. -/
@[simp, grind =]
theorem backShift_apply {R G : Type*} [Sub R] (h : R) (f : R → G) (t : R) :
    backShift h f t = f (t - h) :=
  rfl

/-- `DiscreteDiff.backShift` preserves the zero function. -/
@[simp, grind =]
theorem backShift_zero {R G : Type*} [Sub R] [Zero G] (h : R) :
    backShift h (0 : R → G) = 0 :=
  rfl

/-- Additivity of `DiscreteDiff.backShift`. -/
@[simp, grind =]
theorem backShift_add {R G : Type*} [Sub R] [Add G] (h : R) (f g : R → G) :
    backShift h (f + g) = backShift h f + backShift h g :=
  rfl

/-- Subtraction compatibility of `DiscreteDiff.backShift`. -/
@[simp, grind =]
theorem backShift_sub {R G : Type*} [Sub R] [Sub G] (h : R) (f g : R → G) :
    backShift h (f - g) = backShift h f - backShift h g :=
  rfl

/-- Negation compatibility of `DiscreteDiff.backShift`. -/
@[simp, grind =]
theorem backShift_neg {R G : Type*} [Sub R] [Neg G] (h : R) (f : R → G) :
    backShift h (-f) = -backShift h f :=
  rfl

/-- Left constant multiplication compatibility of `DiscreteDiff.backShift`. -/
@[simp]
theorem backShift_const_mul {R G : Type*} [Sub R] [Mul G] (h : R) (c : G) (f : R → G) :
    backShift h (fun t ↦ c * f t) = fun t ↦ c * backShift h f t :=
  rfl

/-- Scalar multiplication compatibility of `DiscreteDiff.backShift`. -/
@[simp, grind =]
theorem backShift_smul {R M G : Type*} [Sub R] [SMul M G] (h : R) (c : M) (f : R → G) :
    backShift h (c • f) = c • backShift h f :=
  rfl

end BackShift

section DiscreteTheta

/-- The discrete Euler operator `(θ_Δ f)(t) = t * Δ_[1] f (t - 1) = t * (f t - f (t - 1))`. -/
def discreteTheta {R : Type*} [Ring R] (f : R → R) (t : R) : R :=
  t * Δ_[1] f (t - 1)

/-- Definitional expansion of `DiscreteDiff.discreteTheta`. -/
theorem discreteTheta_def {R : Type*} [Ring R] (f : R → R) :
    discreteTheta f = fun t ↦ t * Δ_[1] f (t - 1) :=
  rfl

/-- Pointwise evaluation of `DiscreteDiff.discreteTheta` as `t * (f t - f (t - 1))`. -/
theorem discreteTheta_apply {R : Type*} [Ring R] (f : R → R) (t : R) :
    discreteTheta f t = t * (f t - f (t - 1)) := by
  simp [discreteTheta, fwdDiff]

/-- `DiscreteDiff.discreteTheta` annihilates the zero function. -/
@[simp, grind =]
theorem discreteTheta_zero {R : Type*} [Ring R] :
    discreteTheta (0 : R → R) = 0 := by
  ext t
  simp [discreteTheta_apply]

/-- `DiscreteDiff.discreteTheta` annihilates every constant function. -/
@[simp]
theorem discreteTheta_const {R : Type*} [Ring R] (c : R) :
    discreteTheta (fun _ : R ↦ c) = 0 := by
  ext t
  simp [discreteTheta_apply]

/-- Additivity of `DiscreteDiff.discreteTheta`. -/
@[simp, grind =]
theorem discreteTheta_add {R : Type*} [Ring R] (f g : R → R) :
    discreteTheta (f + g) = discreteTheta f + discreteTheta g := by
  ext t
  simp only [discreteTheta_apply, Pi.add_apply]
  rw [show f t + g t - (f (t - 1) + g (t - 1)) = (f t - f (t - 1)) + (g t - g (t - 1)) by abel,
    mul_add]

/-- Subtraction compatibility of `DiscreteDiff.discreteTheta`. -/
@[simp, grind =]
theorem discreteTheta_sub {R : Type*} [Ring R] (f g : R → R) :
    discreteTheta (f - g) = discreteTheta f - discreteTheta g := by
  ext t
  simp only [discreteTheta_apply, Pi.sub_apply]
  rw [show (f t - g t) - (f (t - 1) - g (t - 1)) = (f t - f (t - 1)) - (g t - g (t - 1)) by abel,
    mul_sub]

/-- Negation compatibility of `DiscreteDiff.discreteTheta`. -/
@[simp, grind =]
theorem discreteTheta_neg {R : Type*} [Ring R] (f : R → R) :
    discreteTheta (-f) = -discreteTheta f := by
  ext t
  simp only [discreteTheta_apply, Pi.neg_apply]
  rw [show -f t - -f (t - 1) = -(f t - f (t - 1)) by abel, mul_neg]

/-- Left scalar-multiplication compatibility of `DiscreteDiff.discreteTheta` over a commutative
ring. -/
@[simp]
theorem discreteTheta_const_mul {R : Type*} [CommRing R] (c : R) (f : R → R) :
    discreteTheta (fun t ↦ c * f t) = fun t ↦ c * discreteTheta f t := by
  ext t
  simp only [discreteTheta_apply]
  ring

/-- Finite-sum compatibility of `DiscreteDiff.discreteTheta`. -/
@[simp, grind =]
theorem discreteTheta_finset_sum {ι R : Type*} [Ring R] (s : Finset ι) (f : ι → R → R) :
    discreteTheta (∑ i ∈ s, f i) = ∑ i ∈ s, discreteTheta (f i) := by
  ext t
  simp only [discreteTheta_apply, Finset.sum_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]

/-- Infinite-sum interchange for `DiscreteDiff.discreteTheta` on `ℂ` when both `f t` and
`f (t - 1)` are summable. -/
theorem discreteTheta_tsum {ι : Type*} (f : ℂ → ι → ℂ) (t : ℂ)
    (ht : Summable (f t)) (ht1 : Summable (f (t - 1))) :
    discreteTheta (fun z ↦ ∑' i, f z i) t = ∑' i, discreteTheta (fun z ↦ f z i) t := by
  simp only [discreteTheta_apply, ← ht.tsum_sub ht1, ← tsum_mul_left]

/-- The discrete Euler operator packaged as an `R`-linear endomorphism of `R → R` over a
commutative ring `R`. -/
def discreteThetaLinearMap {R : Type*} [CommRing R] : (R → R) →ₗ[R] (R → R) where
  toFun := discreteTheta
  map_add' := discreteTheta_add
  map_smul' c f := by
    ext t
    simp only [smul_eq_mul, RingHom.id_apply, Pi.smul_apply]
    exact congrFun (discreteTheta_const_mul c f) t

/-- Definitional expansion of `DiscreteDiff.discreteThetaLinearMap`. -/
theorem discreteThetaLinearMap_def {R : Type*} [CommRing R] :
    (discreteThetaLinearMap : (R → R) → (R → R)) = discreteTheta :=
  rfl

/-- Application of `DiscreteDiff.discreteThetaLinearMap` agrees with
`DiscreteDiff.discreteTheta`. -/
@[simp, grind =]
theorem discreteThetaLinearMap_apply {R : Type*} [CommRing R] (f : R → R) :
    (discreteThetaLinearMap : (R → R) →ₗ[R] (R → R)) f = discreteTheta f :=
  rfl

end DiscreteTheta

section EigenIdentities

private lemma neg_one_pow_mul_ascPochhammer_neg {R : Type*} [Ring R] (n : ℕ) (t : R) :
    (-1 : R) ^ n * (ascPochhammer R n).eval (-t) = (descPochhammer R n).eval t := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, ← mul_assoc, ← (Commute.refl (-1 : R)).mul_pow]
  simp

/-- Eigen-identity for falling factorials under `DiscreteDiff.discreteTheta` over any ring `R`:
`θ_Δ (fun t ↦ (descPochhammer R n).eval t) t = n * (descPochhammer R n).eval t`. -/
theorem discreteTheta_descPochhammer_eval {R : Type*} [Ring R] (n : ℕ) (t : R) :
    discreteTheta (fun x ↦ (descPochhammer R n).eval x) t =
      (n : R) * (descPochhammer R n).eval t := by
  cases n with
  | zero => simp
  | succ k =>
    rw [discreteTheta_def, TauCeti.fwdDiff_descPochhammer_succ_eval]
    dsimp only
    have hsub := TauCeti.descPochhammer_succ_eval_add_one k (t - 1)
    rw [sub_add_cancel] at hsub
    rw [← mul_assoc, (Nat.cast_commute (k + 1) t).symm.eq, mul_assoc, ← hsub]

/-- Eigen-identity for alternating rising Pochhammer symbols under `DiscreteDiff.discreteTheta`:
`(-1)^n (ascPochhammer R n).eval (-t)` is an eigenfunction of eigenvalue `n`. -/
theorem discreteTheta_neg_one_pow_ascPochhammer {R : Type*} [Ring R] (n : ℕ) (t : R) :
    discreteTheta (fun x ↦ (-1 : R) ^ n * (ascPochhammer R n).eval (-x)) t =
      (n : R) * ((-1 : R) ^ n * (ascPochhammer R n).eval (-t)) := by
  have hfun : (fun x : R ↦ (-1 : R) ^ n * (ascPochhammer R n).eval (-x)) =
      fun x ↦ (descPochhammer R n).eval x :=
    funext (neg_one_pow_mul_ascPochhammer_neg n)
  rw [hfun, discreteTheta_descPochhammer_eval, neg_one_pow_mul_ascPochhammer_neg]

/-- Single forward difference of `fun t ↦ (-1)^(n + 1) * (ascPochhammer R (n + 1)).eval (-t)`. -/
theorem fwdDiff_neg_one_pow_ascPochhammer {R : Type*} [Ring R] (n : ℕ) (t : R) :
    Δ_[1] (fun x : R ↦ (-1 : R) ^ (n + 1) * (ascPochhammer R (n + 1)).eval (-x)) t =
      ((n + 1 : ℕ) : R) * ((-1 : R) ^ n * (ascPochhammer R n).eval (-t)) := by
  have h1 : (fun x : R ↦ (-1 : R) ^ (n + 1) * (ascPochhammer R (n + 1)).eval (-x)) =
      fun x ↦ (descPochhammer R (n + 1)).eval x :=
    funext (neg_one_pow_mul_ascPochhammer_neg (n + 1))
  rw [h1, TauCeti.fwdDiff_descPochhammer_succ_eval]
  dsimp only
  rw [neg_one_pow_mul_ascPochhammer_neg]

/-- Iterated `r`-th forward difference of `fun t ↦ (-1)^n * (ascPochhammer R n).eval (-t)`. -/
theorem fwdDiff_iter_neg_one_pow_ascPochhammer {R : Type*} [Ring R] (n r : ℕ) (t : R) :
    Δ_[1]^[r] (fun x : R ↦ (-1 : R) ^ n * (ascPochhammer R n).eval (-x)) t =
      (Nat.descFactorial n r : R) *
        ((-1 : R) ^ (n - r) * (ascPochhammer R (n - r)).eval (-t)) := by
  have h1 : (fun x : R ↦ (-1 : R) ^ n * (ascPochhammer R n).eval (-x)) =
      fun x ↦ (descPochhammer R n).eval x :=
    funext (neg_one_pow_mul_ascPochhammer_neg n)
  rw [h1, TauCeti.fwdDiff_iter_descPochhammer_eval]
  dsimp only
  rw [neg_one_pow_mul_ascPochhammer_neg]

/-- Over any commutative ring `R`, applying `DiscreteDiff.discreteTheta` in the first variable
commutes with applying `DiscreteDiff.discreteTheta` in the second variable. -/
theorem discreteTheta_comm_bivariate {R : Type*} [CommRing R] (f : R → R → R) (s t : R) :
    discreteTheta (fun u ↦ discreteTheta (fun v ↦ f u v) t) s =
      discreteTheta (fun v ↦ discreteTheta (fun u ↦ f u v) s) t := by
  simp only [discreteTheta_apply]
  ring

/-- Concrete non-vacuity witness for `DiscreteDiff.discreteTheta_descPochhammer_eval`: on
`t ↦ t * (t - 1)` at `t = 5`, `discreteTheta` yields `2 * (5 * 4) = 40`. -/
theorem discreteTheta_falling_two_at_five :
    discreteTheta (fun t : ℤ ↦ t * (t - 1)) 5 = 40 := by
  have hfn : (fun t : ℤ ↦ t * (t - 1)) = fun t ↦ (descPochhammer ℤ 2).eval t := by
    ext t
    simp [descPochhammer_succ_right]
  rw [hfn, discreteTheta_descPochhammer_eval]
  norm_num [descPochhammer_succ_right]

end EigenIdentities

end DiscreteDiff

/-! ### 2. Coordinatewise Euler Operator on `MvPowerSeries` -/

namespace MvPowerSeries

open Finsupp

section CoordEuler

/-- The coordinatewise Euler operator `f ↦ X i * pderiv i f` on `MvPowerSeries σ R`, bundled as
an `R`-linear endomorphism over a commutative ring `R`. -/
noncomputable def coordEulerOp {σ R : Type*} [CommRing R] (i : σ) :
    MvPowerSeries σ R →ₗ[R] MvPowerSeries σ R where
  toFun f := X i * pderiv i f
  map_add' f g := by rw [map_add, mul_add]
  map_smul' r f := by rw [Derivation.map_smul, RingHom.id_apply, mul_smul_comm]

/-- Definitional expansion of `MvPowerSeries.coordEulerOp`. -/
theorem coordEulerOp_def {σ R : Type*} [CommRing R] (i : σ) :
    (coordEulerOp (σ := σ) (R := R) i : MvPowerSeries σ R → MvPowerSeries σ R) =
      fun f ↦ X i * pderiv i f :=
  rfl

/-- Application formula for `MvPowerSeries.coordEulerOp`. -/
theorem coordEulerOp_apply {σ R : Type*} [CommRing R] (i : σ) (f : MvPowerSeries σ R) :
    coordEulerOp i f = X i * pderiv i f :=
  rfl

private lemma eq_zero_of_not_single_le {σ : Type*} {d : σ →₀ ℕ} {i : σ}
    (hle : ¬ single i 1 ≤ d) : d i = 0 := by
  by_contra hne
  apply hle
  intro j
  by_cases hji : j = i
  · subst hji; rw [Finsupp.single_eq_same]; omega
  · rw [Finsupp.single_eq_of_ne hji]; exact Nat.zero_le _

/-- Coefficient extraction for `MvPowerSeries.coordEulerOp`: the `d`-th coefficient of
`coordEulerOp i f` is `(d i : R) * coeff d f`. -/
@[simp, grind =]
theorem coeff_coordEulerOp {σ R : Type*} [CommRing R] (i : σ) (f : MvPowerSeries σ R)
    (d : σ →₀ ℕ) : coeff d (coordEulerOp i f) = (d i : R) * coeff d f := by
  classical
  rw [coordEulerOp_apply, X_def, coeff_monomial_mul]
  split_ifs with hle
  · rw [one_mul, coeff_pderiv, tsub_add_cancel_of_le hle, Finsupp.coe_tsub, Pi.sub_apply,
      Finsupp.single_eq_same]
    have hpos : 1 ≤ d i := by simpa only [Finsupp.single_eq_same] using hle i
    rw [Nat.cast_sub hpos, Nat.cast_one, sub_add_cancel, mul_comm]
  · rw [eq_zero_of_not_single_le hle, Nat.cast_zero, zero_mul]

/-- `MvPowerSeries.coordEulerOp` annihilates constant power series. -/
@[simp, grind =]
theorem coordEulerOp_C {σ R : Type*} [CommRing R] (i : σ) (r : R) :
    coordEulerOp i (C r : MvPowerSeries σ R) = 0 := by
  rw [coordEulerOp_apply, pderiv_C, mul_zero]

/-- `MvPowerSeries.coordEulerOp i` fixes the `i`-th indeterminate `X i`. -/
@[simp, grind =]
theorem coordEulerOp_X_self {σ R : Type*} [CommRing R] (i : σ) :
    coordEulerOp (R := R) i (X i) = X i := by
  rw [coordEulerOp_apply, pderiv_X_self, mul_one]

/-- `MvPowerSeries.coordEulerOp i` annihilates every indeterminate `X j` with `j ≠ i`. -/
@[simp, grind =]
theorem coordEulerOp_X_of_ne {σ R : Type*} [CommRing R] {i j : σ} (h : j ≠ i) :
    coordEulerOp (R := R) i (X j) = 0 := by
  rw [coordEulerOp_apply, pderiv_X_of_ne h, mul_zero]

/-- Action of `MvPowerSeries.coordEulerOp i` on an indeterminate `X j`. -/
theorem coordEulerOp_X {σ R : Type*} [CommRing R] [DecidableEq σ] (i j : σ) :
    coordEulerOp (R := R) i (X j) = if j = i then X i else 0 := by
  split_ifs with h
  · subst h; exact coordEulerOp_X_self _
  · exact coordEulerOp_X_of_ne h

/-- Coordinatewise Euler operators on `MvPowerSeries σ R` commute pairwise. -/
theorem coordEulerOp_comm {σ R : Type*} [CommRing R] (i j : σ) (f : MvPowerSeries σ R) :
    coordEulerOp i (coordEulerOp j f) = coordEulerOp j (coordEulerOp i f) := by
  ext d
  simp only [coeff_coordEulerOp]
  ring

/-- Coefficient formula for `X i ^ r * (pderiv i)^[r] f`: its `d`-th coefficient is
`(Nat.descFactorial (d i) r : R) * coeff d f`. -/
@[simp, grind =]
theorem coeff_X_pow_mul_pderiv_iter {σ R : Type*} [CommRing R] (i : σ) (r : ℕ)
    (f : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    coeff d (X i ^ r * (pderiv i)^[r] f) = (Nat.descFactorial (d i) r : R) * coeff d f := by
  classical
  induction r generalizing f d with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_assoc, Function.iterate_succ_apply]
    nth_rw 1 [X_def]
    rw [coeff_monomial_mul]
    split_ifs with hle
    · rw [one_mul, ih (pderiv i f) (d - single i 1), coeff_pderiv, tsub_add_cancel_of_le hle,
        Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
      have hpos : 1 ≤ d i := by simpa only [Finsupp.single_eq_same] using hle i
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hpos
      rw [hk, Nat.add_sub_cancel, Nat.succ_descFactorial_succ]
      push_cast
      ring
    · rw [eq_zero_of_not_single_le hle, Nat.zero_descFactorial_succ, Nat.cast_zero, zero_mul]

private lemma coeff_listProd_coordEulerOp_sub {σ R : Type*} [CommRing R] (i : σ) (r : ℕ)
    (f : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    coeff d (((List.range r).map fun j : ℕ ↦
        (coordEulerOp (R := R) i - j • LinearMap.id :
          Module.End R (MvPowerSeries σ R))).prod f) =
      (descPochhammer R r).eval (d i : R) * coeff d f := by
  induction r generalizing f with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, mul_apply_eq_comp, ih, LinearMap.sub_apply, map_sub,
      coeff_coordEulerOp, LinearMap.smul_apply, LinearMap.id_apply, map_nsmul, nsmul_eq_mul,
      descPochhammer_succ_eval]
    ring

/-- Operator factorization relating `X i ^ r * (pderiv i)^[r] f` to the falling-factorial product
of `coordEulerOp i - j • LinearMap.id` for `j = 0, ..., r - 1`. -/
theorem X_pow_mul_pderiv_iter_eq_prod {σ R : Type*} [CommRing R] (i : σ) (r : ℕ)
    (f : MvPowerSeries σ R) :
    X i ^ r * (pderiv i)^[r] f =
      ((List.range r).map fun j : ℕ ↦
        (coordEulerOp (R := R) i - j • LinearMap.id :
          Module.End R (MvPowerSeries σ R))).prod f := by
  ext d
  rw [coeff_X_pow_mul_pderiv_iter, coeff_listProd_coordEulerOp_sub,
    descPochhammer_eval_eq_descFactorial]

/-- Bivariate commuting-operator elimination: if `opB₂ (opB₁ f) = opB₁ (opB₂ f)`,
`opA₁ f₁ = opB₁ f`, and `opA₂ f₂ = opB₂ f`, then `opB₂ (opA₁ f₁) - opB₁ (opA₂ f₂) = 0`. -/
theorem commuting_operator_pair_elim {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (opA₁ opB₁ opA₂ opB₂ : M →ₗ[R] M) {f f₁ f₂ : M}
    (hcomm : opB₂ (opB₁ f) = opB₁ (opB₂ f))
    (h₁ : opA₁ f₁ = opB₁ f) (h₂ : opA₂ f₂ = opB₂ f) :
    opB₂ (opA₁ f₁) - opB₁ (opA₂ f₂) = 0 := by
  rw [h₁, h₂, hcomm, sub_self]

/-- Concrete witness for `MvPowerSeries.coordEulerOp` on `X 0 ^ 2 * X 1` in `Fin 2`. -/
theorem coordEulerOp_X_zero_sq_mul_X_one :
    coordEulerOp (0 : Fin 2) (X 0 ^ 2 * X 1 : MvPowerSeries (Fin 2) ℤ) =
      2 * (X 0 ^ 2 * X 1) := by
  rw [coordEulerOp_apply, Derivation.leibniz, pderiv_pow, pderiv_X_self,
    pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  simp only [smul_eq_mul, mul_zero, mul_one]
  ring

end CoordEuler

end MvPowerSeries

/-! ### 3. Pochhammer Step-Splitting and Euler--Gamma Moment Integrals -/

namespace Hypergeometric

private lemma ascPochhammer_eval_add {K : Type*} [CommSemiring K] (a b : ℕ) (u : K) :
    (ascPochhammer K (a + b)).eval u =
      (ascPochhammer K a).eval u * (ascPochhammer K b).eval (u + a) := by
  have hcomp : (ascPochhammer K b).comp (X + (a : K[X])) =
      (ascPochhammer K b).comp ((X + (a : ℕ[X])).map (algebraMap ℕ K)) := by
    simp
  rw [← ascPochhammer_mul, eval_mul, hcomp, ascPochhammer_eval_comp]
  simp

private lemma ascPochhammer_eval_eq_prod_fin {K : Type*} [CommSemiring K] (k : ℕ) (u : K) :
    (ascPochhammer K k).eval u = ∏ i : Fin k, (u + i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Fin.prod_univ_castSucc]
    simp

/-- Step-splitting identity for ascending Pochhammer symbols over a field `K` of characteristic
zero: for `k ≠ 0` and `m : ℕ`,
`(ascPochhammer K (m * k)).eval u` equals
`k ^ (m * k) * ∏ i : Fin k, (ascPochhammer K m).eval ((u + i) / k)`. -/
theorem ascPochhammer_eval_mul_nat {K : Type*} [Field K] [CharZero K] {k : ℕ} (hk : k ≠ 0)
    (m : ℕ) (u : K) :
    (ascPochhammer K (m * k)).eval u =
      (k : K) ^ (m * k) * ∏ i : Fin k, (ascPochhammer K m).eval ((u + i) / k) := by
  have hk0 : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr hk
  induction m with
  | zero => simp
  | succ m ih =>
    have htail : (k : K) ^ k * ∏ i : Fin k, ((u + i) / k + m) =
        (ascPochhammer K k).eval (u + (m * k : ℕ)) := by
      rw [ascPochhammer_eval_eq_prod_fin,
        show (k : K) ^ k = ∏ _ : Fin k, (k : K) by simp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      field_simp [hk0]
      push_cast
      ring
    calc (ascPochhammer K ((m + 1) * k)).eval u
        = (ascPochhammer K (m * k)).eval u * (ascPochhammer K k).eval (u + (m * k : ℕ)) := by
          rw [Nat.succ_mul, ascPochhammer_eval_add]
      _ = ((k : K) ^ (m * k) * ∏ i : Fin k, (ascPochhammer K m).eval ((u + i) / k)) *
            ((k : K) ^ k * ∏ i : Fin k, ((u + i) / k + m)) := by rw [ih, htail]
      _ = (k : K) ^ ((m + 1) * k) *
            ∏ i : Fin k, (ascPochhammer K (m + 1)).eval ((u + i) / k) := by
          simp_rw [ascPochhammer_succ_eval, Finset.prod_mul_distrib, Nat.succ_mul, pow_add]
          ring

/-- Concrete witness for `Hypergeometric.ascPochhammer_eval_mul_nat` at `k = 2`, `m = 2`, and
`u = 1`. -/
theorem ascPochhammer_eval_mul_nat_two_two :
    (2 : ℚ) ^ (2 * 2) * ∏ i : Fin 2, (ascPochhammer ℚ 2).eval (((1 : ℚ) + i) / 2) = 24 := by
  have h := ascPochhammer_eval_mul_nat (K := ℚ) (by decide : (2 : ℕ) ≠ 0) 2 1
  norm_num [ascPochhammer_succ_right] at h ⊢

end Hypergeometric

namespace Complex

/-- Shifted complex Gamma identity: for `a : ℂ` avoiding nonpositive integers
(`∀ n : ℕ, a + n ≠ 0`), `Gamma (a + N) = Gamma a * (ascPochhammer ℂ N).eval a`. -/
theorem Gamma_add_nat_eq_Gamma_mul_ascPochhammer {a : ℂ} (ha : ∀ n : ℕ, a + n ≠ 0) (N : ℕ) :
    Gamma (a + N) = Gamma a * (ascPochhammer ℂ N).eval a := by
  induction N with
  | zero => simp
  | succ N ih =>
    have haN : a + N ≠ 0 := ha N
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Gamma_add_one _ haN, ih, ascPochhammer_succ_eval]
    ring

private lemma ofReal_cpow_mul_pow_eq {a : ℂ} {u : ℝ} (hu : 0 < u) (N : ℕ) :
    ((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ (a - 1) * (u : ℂ) ^ N =
      ((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ (a + N - 1) := by
  have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
  rw [mul_assoc, ← cpow_natCast (u : ℂ) N, ← cpow_add _ _ hu0]
  congr 2
  ring

private lemma re_add_nat_pos {a : ℂ} (ha : 0 < a.re) (N : ℕ) : 0 < (a + N).re := by
  rw [add_re, natCast_re]
  linarith [Nat.cast_nonneg (α := ℝ) N]

/-- Integrability of the `N`-th Euler--Gamma moment integrand
`u ↦ exp (-u) * u ^ (a - 1) * u ^ N` on `(0, ∞)` for `0 < a.re`. -/
theorem integrableOn_exp_neg_mul_cpow_mul_pow {a : ℂ} (ha : 0 < a.re) (N : ℕ) :
    MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ ((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ (a - 1) * (u : ℂ) ^ N)
      (Set.Ioi 0) :=
  (GammaIntegral_convergent (re_add_nat_pos ha N)).congr_fun
    (fun _ hu ↦ (ofReal_cpow_mul_pow_eq hu N).symm) measurableSet_Ioi

/-- Evaluation of the `N`-th Euler--Gamma moment integral on `(0, ∞)` for `0 < a.re`:
`∫ u in Ioi 0, exp (-u) * u ^ (a - 1) * u ^ N = Gamma a * (ascPochhammer ℂ N).eval a`. -/
theorem integral_exp_neg_mul_cpow_mul_pow_eq {a : ℂ} (ha : 0 < a.re) (N : ℕ) :
    ∫ u in Set.Ioi (0 : ℝ),
      ((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ (a - 1) * (u : ℂ) ^ N =
      Gamma a * (ascPochhammer ℂ N).eval a := by
  have hcongr : ∫ u in Set.Ioi (0 : ℝ),
      ((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ (a - 1) * (u : ℂ) ^ N =
      GammaIntegral (a + N) :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun _ hu ↦
      ofReal_cpow_mul_pow_eq hu N
  rw [hcongr, ← Gamma_eq_integral (re_add_nat_pos ha N)]
  exact Gamma_add_nat_eq_Gamma_mul_ascPochhammer
    (fun n hn ↦ by simpa [hn] using re_add_nat_pos ha n) N

private lemma exp_neg_mul_cpow_mul_finset_sum_eq (a : ℂ) (M N : ℕ) (c : ℕ → ℕ → ℂ)
    (x y : ℂ) (u : ℝ) :
    ((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ (a - 1) *
        ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range N,
          c p q * ((u : ℂ) * x) ^ p * ((u : ℂ) * y) ^ q =
      ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range N,
        (c p q * x ^ p * y ^ q) *
          (((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ (a - 1) * (u : ℂ) ^ (p + q)) := by
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [mul_pow, mul_pow, pow_add]
  ring

/-- Integrability of a finite bivariate polynomial in `(u * x, u * y)` against the Euler--Gamma
kernel `exp (-u) * u ^ (a - 1)` on `(0, ∞)` for `0 < a.re`. -/
theorem integrableOn_exp_neg_mul_cpow_mul_finset_sum {a : ℂ} (ha : 0 < a.re) (M N : ℕ)
    (c : ℕ → ℕ → ℂ) (x y : ℂ) :
    MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ ((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ (a - 1) *
        ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range N,
          c p q * ((u : ℂ) * x) ^ p * ((u : ℂ) * y) ^ q)
      (Set.Ioi 0) := by
  simp_rw [exp_neg_mul_cpow_mul_finset_sum_eq]
  refine MeasureTheory.integrable_finsetSum _ fun p _ ↦ ?_
  refine MeasureTheory.integrable_finsetSum _ fun q _ ↦ ?_
  exact (integrableOn_exp_neg_mul_cpow_mul_pow ha (p + q)).const_mul _

/-- Termwise Euler--Gamma integration of a finite bivariate polynomial in `(u * x, u * y)` on
`(0, ∞)` for `0 < a.re`. -/
theorem integral_exp_neg_mul_cpow_mul_finset_sum {a : ℂ} (ha : 0 < a.re) (M N : ℕ)
    (c : ℕ → ℕ → ℂ) (x y : ℂ) :
    ∫ u in Set.Ioi (0 : ℝ), ((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ (a - 1) *
        ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range N,
          c p q * ((u : ℂ) * x) ^ p * ((u : ℂ) * y) ^ q =
      Gamma a * ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range N,
        c p q * (ascPochhammer ℂ (p + q)).eval a * x ^ p * y ^ q := by
  simp_rw [exp_neg_mul_cpow_mul_finset_sum_eq]
  rw [MeasureTheory.integral_finsetSum _ fun p _ ↦
      MeasureTheory.integrable_finsetSum _ fun q _ ↦
        (integrableOn_exp_neg_mul_cpow_mul_pow ha (p + q)).const_mul _]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun q _ ↦
      (integrableOn_exp_neg_mul_cpow_mul_pow ha (p + q)).const_mul _]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [MeasureTheory.integral_const_mul, integral_exp_neg_mul_cpow_mul_pow_eq ha (p + q)]
  ring

/-- Concrete witness for `Complex.integral_exp_neg_mul_cpow_mul_pow_eq` at `a = 1`, `N = 3`. -/
theorem integral_exp_neg_mul_cpow_mul_pow_one_three :
    ∫ u in Set.Ioi (0 : ℝ), ((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ ((1 : ℂ) - 1) * (u : ℂ) ^ 3 =
      6 := by
  rw [integral_exp_neg_mul_cpow_mul_pow_eq (by simp : 0 < (1 : ℂ).re) 3, Gamma_one, one_mul]
  norm_num [ascPochhammer_succ_right]

end Complex

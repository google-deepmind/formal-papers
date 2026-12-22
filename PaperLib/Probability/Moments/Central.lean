module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Basic

import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Raw, Central, and Factorial Moment Duality

This module develops the algebraic and measure-theoretic duality among raw moments
`ProbabilityTheory.moment`, central moments `ProbabilityTheory.centralMoment`, and falling-factorial
moments `ProbabilityTheory.factorialMoment` of real-valued random variables across general measure
spaces, finite measure spaces, and probability spaces:

- `ProbabilityTheory.factorialMoment`: the `k`-th falling-factorial moment
  `∫ ω, (descPochhammer ℝ k).eval (X ω) ∂μ`, equipped with its complete evaluation API, almost-sure
  and law-invariance congruence lemmas, second-order raw-moment identity, and `ℕ`-valued
  `Nat.descFactorial` specialization.
- Unconditional scalar homogeneity and sign-parity laws for `ProbabilityTheory.moment` and
  `ProbabilityTheory.centralMoment` on arbitrary measure spaces, deterministic translation and
  affine equivariance of central moments on probability spaces, standardized skewness and Pearson
  kurtosis affine invariants
  (`ProbabilityTheory.centralMoment_three_div_sqrt_pow_const_mul_add_const`,
  `ProbabilityTheory.centralMoment_four_div_sq_const_mul_add_const`), and odd-moment vanishing for
  symmetric laws `IdentDistrib X (-X) μ μ`.
- Binomial raw-to-central and central-to-raw moment conversion formulas on probability spaces
  (`ProbabilityTheory.centralMoment_eq_sum_moment`,
  `ProbabilityTheory.moment_eq_sum_centralMoment`), `MemLp` integrability bridges, and explicit
  expanded formulas for orders `n = 2, 3, 4`.
- Falling-factorial polynomial recurrences and Stirling basis expansions over arbitrary commutative
  rings (`TauCeti.pow_eq_sum_stirlingSecond_mul_descPochhammer_eval`,
  `Polynomial.descPochhammer_eval_eq_sum_stirlingFirst_pow`), expectation-level Stirling conversion
  between raw and factorial moments
  (`ProbabilityTheory.moment_eq_sum_stirlingSecond_factorialMoment`,
  `ProbabilityTheory.factorialMoment_eq_sum_stirlingFirst_moment`), factorial-moment variance
  expansion, exact Poisson specializations `factorialMoment id n Po(ℝ, r) = r ^ n` and Touchard
  polynomial raw moments on `Po(ℝ, r)`, and concrete non-vacuity separation witnesses.

## Main declarations

- `ProbabilityTheory.factorialMoment`, `ProbabilityTheory.factorialMoment_def`,
  `ProbabilityTheory.factorialMoment_zero_measure`, `ProbabilityTheory.factorialMoment_zero_right`,
  `ProbabilityTheory.factorialMoment_zero_right_prob`, `ProbabilityTheory.factorialMoment_one`,
  `ProbabilityTheory.factorialMoment_two`, `ProbabilityTheory.factorialMoment_congr_ae`,
  `ProbabilityTheory.factorialMoment_identDistrib`, `ProbabilityTheory.factorialMoment_natCast`.
- `ProbabilityTheory.moment_zero_right`, `ProbabilityTheory.centralMoment_zero_right`,
  `ProbabilityTheory.moment_const_mul`, `ProbabilityTheory.moment_smul`,
  `ProbabilityTheory.moment_neg`, `ProbabilityTheory.centralMoment_const_mul`,
  `ProbabilityTheory.centralMoment_smul`, `ProbabilityTheory.centralMoment_neg`,
  `ProbabilityTheory.centralMoment_add_const`, `ProbabilityTheory.centralMoment_const_add`,
  `ProbabilityTheory.centralMoment_sub_const`,
  `ProbabilityTheory.centralMoment_const_mul_add_const`.
- `ProbabilityTheory.centralMoment_three_div_sqrt_pow_const_mul_add_const`,
  `ProbabilityTheory.centralMoment_three_div_sqrt_pow_neg_add_const`,
  `ProbabilityTheory.centralMoment_four_div_sq_const_mul_add_const`,
  `ProbabilityTheory.centralMoment_four_div_sq_neg_add_const`.
- `ProbabilityTheory.moment_two_mul_add_one_eq_zero_of_symm`,
  `ProbabilityTheory.centralMoment_two_mul_add_one_eq_zero_of_symm`.
- `ProbabilityTheory.integrable_sub_integral_pow`,
  `ProbabilityTheory.centralMoment_eq_sum_moment`,
  `ProbabilityTheory.moment_eq_sum_centralMoment`,
  `ProbabilityTheory.centralMoment_two_eq`, `ProbabilityTheory.centralMoment_three_eq`,
  `ProbabilityTheory.centralMoment_four_eq`.
- `Polynomial.descPochhammer_succ_eval_eq_sub_mul`,
  `Polynomial.mul_descPochhammer_eval_eq_succ_add`,
  `TauCeti.pow_eq_sum_stirlingSecond_mul_descPochhammer_eval`,
  `Polynomial.descPochhammer_eval_eq_sum_stirlingFirst_pow`.
- `ProbabilityTheory.integrable_descPochhammer_eval`,
  `ProbabilityTheory.moment_eq_sum_stirlingSecond_factorialMoment`,
  `ProbabilityTheory.factorialMoment_eq_sum_stirlingFirst_moment`,
  `ProbabilityTheory.variance_eq_factorialMoment_two_add_sub_sq`,
  `ProbabilityTheory.factorialMoment_id_map_cast_poissonMeasure`,
  `ProbabilityTheory.moment_id_map_cast_poissonMeasure`.

## References

* Emad-Eldin AA Aly, Nadjib Bouzar, *Stationary underdispersed INAR(1) models based on the
  backward approach*, arXiv:2103.10471 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory

/-! ### Falling-factorial polynomials and Stirling basis identities -/

namespace Polynomial

section CommRing

variable {R : Type*} [CommRing R]

/-- In any commutative ring `R`, the `(k + 1)`-th falling-factorial polynomial evaluates as
`(x)_{(k + 1)} = (x - k) (x)_{(k)}`. -/
theorem descPochhammer_succ_eval_eq_sub_mul (x : R) (k : ℕ) :
    (descPochhammer R (k + 1)).eval x = (x - k) * (descPochhammer R k).eval x := by
  rw [descPochhammer_succ_eval, mul_comm]

/-- In any commutative ring `R`, multiplying the `k`-th falling-factorial polynomial by `x` yields
`x (x)_{(k)} = (x)_{(k + 1)} + k (x)_{(k)}`. -/
theorem mul_descPochhammer_eval_eq_succ_add (x : R) (k : ℕ) :
    x * (descPochhammer R k).eval x =
      (descPochhammer R (k + 1)).eval x + (k : R) * (descPochhammer R k).eval x := by
  rw [descPochhammer_succ_eval_eq_sub_mul]
  ring

/-- Expansion of the falling-factorial polynomial `(x)_{(n)}` in the monomial basis over any
commutative ring `R`, with signed Stirling numbers of the first kind `(-1) ^ (n - k) [n; k]` as
coefficients. -/
theorem descPochhammer_eval_eq_sum_stirlingFirst_pow (x : R) (n : ℕ) :
    (descPochhammer R n).eval x =
      ∑ k ∈ range (n + 1), (-1 : R) ^ (n - k) * (Nat.stirlingFirst n k : R) * x ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hshift :
        ∑ k ∈ range (n + 1),
            (n : R) * ((-1 : R) ^ (n - k) * (Nat.stirlingFirst n k : R) * x ^ k) =
          ∑ k ∈ range (n + 1),
            (n : R) * ((-1 : R) ^ (n - (k + 1)) *
              (Nat.stirlingFirst n (k + 1) : R) * x ^ (k + 1)) := by
      have htop :
          (n : R) * ((-1 : R) ^ (n - (n + 1)) *
            (Nat.stirlingFirst n (n + 1) : R) * x ^ (n + 1)) = 0 := by
        simp [Nat.stirlingFirst_eq_zero_of_lt n.lt_succ_self]
      have hbot : (n : R) * ((-1 : R) ^ (n - 0) * (Nat.stirlingFirst n 0 : R) * x ^ 0) = 0 := by
        cases n <;> simp
      rw [sum_range_succ' _ n, hbot, add_zero, sum_range_succ _ n, htop, add_zero]
    rw [descPochhammer_succ_eval_eq_sub_mul, ih, sub_mul, mul_sum, mul_sum, hshift,
      ← sum_sub_distrib,
      sum_range_succ' (fun k ↦ (-1 : R) ^ (n + 1 - k) *
        (Nat.stirlingFirst (n + 1) k : R) * x ^ k) (n + 1)]
    simp only [Nat.stirlingFirst_succ_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [Nat.succ_sub_succ_eq_sub, Nat.stirlingFirst_succ_succ]
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · simp only [Nat.sub_self, pow_zero, one_mul,
        Nat.stirlingFirst_eq_zero_of_lt k.lt_succ_self, Nat.cast_zero, mul_zero, zero_mul,
        sub_zero, zero_add, pow_succ]
      ring
    · have hsub : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub, pow_succ]
      push_cast
      ring

end CommRing

end Polynomial

/-! ### Factorial moments, affine equivariance, and moment conversions -/

namespace ProbabilityTheory

section FactorialMomentAPI

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}

/-- Zeroth raw moment of any real random variable `X` with respect to `μ`:
`m_0(X; μ) = μ.real univ`. -/
@[simp, grind =]
theorem moment_zero_right (X : Ω → ℝ) (μ : Measure Ω) :
    moment X 0 μ = μ.real Set.univ := by
  simp [moment_def]

/-- Zeroth central moment of any real random variable `X` with respect to `μ`:
`μ_0(X; μ) = μ.real univ`. -/
@[simp, grind =]
theorem centralMoment_zero_right (X : Ω → ℝ) (μ : Measure Ω) :
    centralMoment X 0 μ = μ.real Set.univ := by
  simp [centralMoment]

/-- The `k`-th falling-factorial moment of a real random variable `X : Ω → ℝ` with respect to a
measure `μ`, defined as `∫ ω, (descPochhammer ℝ k).eval (X ω) ∂μ`. -/
noncomputable def factorialMoment (X : Ω → ℝ) (k : ℕ) (μ : Measure Ω) : ℝ :=
  ∫ ω, (descPochhammer ℝ k).eval (X ω) ∂μ

/-- Unfolding formula for `ProbabilityTheory.factorialMoment`. -/
theorem factorialMoment_def (X : Ω → ℝ) (k : ℕ) (μ : Measure Ω) :
    factorialMoment X k μ = ∫ ω, (descPochhammer ℝ k).eval (X ω) ∂μ :=
  rfl

/-- With respect to the zero measure, every falling-factorial moment of `X` vanishes. -/
@[simp, grind =]
theorem factorialMoment_zero_measure (X : Ω → ℝ) (k : ℕ) :
    factorialMoment X k (0 : Measure Ω) = 0 := by
  simp [factorialMoment_def]

/-- Zeroth falling-factorial moment of any real random variable `X` with respect to `μ`:
`factorialMoment X 0 μ = μ.real univ`. -/
@[simp, grind =]
theorem factorialMoment_zero_right (X : Ω → ℝ) (μ : Measure Ω) :
    factorialMoment X 0 μ = μ.real Set.univ := by
  simp [factorialMoment_def]

/-- On a probability space, the zeroth factorial moment equals `1`. -/
theorem factorialMoment_zero_right_prob (X : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    factorialMoment X 0 μ = 1 := by
  simp

/-- First falling-factorial moment of any real random variable `X` with respect to `μ` coincides
with its first raw moment `moment X 1 μ`. -/
@[simp, grind =]
theorem factorialMoment_one (X : Ω → ℝ) (μ : Measure Ω) :
    factorialMoment X 1 μ = moment X 1 μ := by
  simp [factorialMoment_def, moment_def]

/-- Almost-everywhere equal random variables have equal falling-factorial moments of every order. -/
theorem factorialMoment_congr_ae {X Y : Ω → ℝ} {k : ℕ} {μ : Measure Ω} (hXY : X =ᵐ[μ] Y) :
    factorialMoment X k μ = factorialMoment Y k μ :=
  integral_congr_ae (hXY.fun_comp fun x ↦ (descPochhammer ℝ k).eval x)

/-- Identically distributed real random variables have equal falling-factorial moments of every
order. -/
theorem factorialMoment_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ} {μ : Measure Ω} {ν : Measure Ω'}
    (hXY : IdentDistrib X Y μ ν) (k : ℕ) :
    factorialMoment X k μ = factorialMoment Y k ν := by
  have hm : Measurable fun x : ℝ ↦ (descPochhammer ℝ k).eval x :=
    (descPochhammer ℝ k).continuous.measurable
  exact (hXY.comp hm).integral_eq

/-- For a natural-number-valued random variable `N : Ω → ℕ`, the `k`-th factorial moment of its
real cast `ω ↦ (N ω : ℝ)` agrees with `∫ ω, ((N ω).descFactorial k : ℝ) ∂μ`. -/
theorem factorialMoment_natCast (N : Ω → ℕ) (k : ℕ) (μ : Measure Ω) :
    factorialMoment (fun ω ↦ (N ω : ℝ)) k μ = ∫ ω, ((N ω).descFactorial k : ℝ) ∂μ := by
  simp_rw [factorialMoment_def, descPochhammer_eval_eq_descFactorial]

/-- When `X` and `X ^ 2` are integrable under `μ`, the second falling-factorial moment equals
`moment X 2 μ - moment X 1 μ`. -/
theorem factorialMoment_two {X : Ω → ℝ} {μ : Measure Ω} (hX1 : Integrable X μ)
    (hX2 : Integrable (fun ω ↦ X ω ^ 2) μ) :
    factorialMoment X 2 μ = moment X 2 μ - moment X 1 μ := by
  have heval : ∀ ω, (descPochhammer ℝ 2).eval (X ω) = X ω ^ 2 - X ω := by
    intro ω
    rw [show (2 : ℕ) = 1 + 1 from rfl, descPochhammer_succ_eval, descPochhammer_one,
      Polynomial.eval_X]
    ring
  simp_rw [factorialMoment_def, heval, moment_def, Pi.pow_apply, pow_one]
  exact integral_sub hX2 hX1

/-- On a finite measure space, `X ∈ L²(μ)` implies
`factorialMoment X 2 μ = moment X 2 μ - moment X 1 μ`. -/
theorem factorialMoment_two_of_memLp {X : Ω → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hX : MemLp X 2 μ) :
    factorialMoment X 2 μ = moment X 2 μ - moment X 1 μ :=
  factorialMoment_two (hX.integrable one_le_two) hX.integrable_sq

end FactorialMomentAPI

/-! ### Affine equivariance, translation invariance, and symmetric odd vanishing -/

section AffineAndSymmetry

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Scalar homogeneity of raw moments on an arbitrary measure space:
`m_p(a X; μ) = a ^ p * m_p(X; μ)` for all `a : ℝ` and `p : ℕ`. -/
theorem moment_const_mul (a : ℝ) (X : Ω → ℝ) (p : ℕ) (μ : Measure Ω) :
    moment (fun ω ↦ a * X ω) p μ = a ^ p * moment X p μ := by
  simp only [moment_def, Pi.pow_apply, mul_pow]
  exact integral_const_mul (a ^ p) (fun ω ↦ X ω ^ p)

/-- Scalar-multiplication homogeneity of raw moments on an arbitrary measure space. -/
theorem moment_smul (a : ℝ) (X : Ω → ℝ) (p : ℕ) (μ : Measure Ω) :
    moment (a • X) p μ = a ^ p * moment X p μ :=
  moment_const_mul a X p μ

/-- Sign-parity of raw moments under negation: `m_p(-X; μ) = (-1) ^ p * m_p(X; μ)`. -/
theorem moment_neg (X : Ω → ℝ) (p : ℕ) (μ : Measure Ω) :
    moment (-X) p μ = (-1) ^ p * moment X p μ := by
  have hneg : (-X) = fun ω ↦ (-1 : ℝ) * X ω := by
    ext ω
    simp
  rw [hneg, moment_const_mul]

/-- Scalar homogeneity of central moments on an arbitrary measure space:
`μ_p(a X; μ) = a ^ p * μ_p(X; μ)` for all `a : ℝ` and `p : ℕ` without integrability assumptions. -/
theorem centralMoment_const_mul (a : ℝ) (X : Ω → ℝ) (p : ℕ) (μ : Measure Ω) :
    centralMoment (fun ω ↦ a * X ω) p μ = a ^ p * centralMoment X p μ := by
  simp only [centralMoment, Pi.pow_apply, Pi.sub_apply, integral_const_mul]
  have hfactor : ∀ ω, (a * X ω - a * ∫ x, X x ∂μ) ^ p = a ^ p * (X ω - ∫ x, X x ∂μ) ^ p := by
    intro ω
    rw [← mul_sub, mul_pow]
  simp_rw [hfactor]
  exact integral_const_mul (a ^ p) _

/-- Scalar-multiplication homogeneity of central moments on an arbitrary measure space. -/
theorem centralMoment_smul (a : ℝ) (X : Ω → ℝ) (p : ℕ) (μ : Measure Ω) :
    centralMoment (a • X) p μ = a ^ p * centralMoment X p μ :=
  centralMoment_const_mul a X p μ

/-- Sign-parity of central moments under negation: `μ_p(-X; μ) = (-1) ^ p * μ_p(X; μ)`. -/
theorem centralMoment_neg (X : Ω → ℝ) (p : ℕ) (μ : Measure Ω) :
    centralMoment (-X) p μ = (-1) ^ p * centralMoment X p μ := by
  have hneg : (-X) = fun ω ↦ (-1 : ℝ) * X ω := by
    ext ω
    simp
  rw [hneg, centralMoment_const_mul]

/-- Translation invariance of central moments on a probability space: for `X ∈ L¹(μ)` and `c : ℝ`,
`μ_p(X + c; μ) = μ_p(X; μ)`. -/
theorem centralMoment_add_const {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : Integrable X μ) (c : ℝ) (p : ℕ) :
    centralMoment (fun ω ↦ X ω + c) p μ = centralMoment X p μ := by
  have hint : ∫ ω, (X ω + c) ∂μ = (∫ ω, X ω ∂μ) + c := by
    rw [integral_add hX (integrable_const c), integral_const]
    simp
  simp only [centralMoment, Pi.pow_apply, Pi.sub_apply, hint]
  congr with ω
  ring

/-- Left-translation invariance of central moments on a probability space for `X ∈ L¹(μ)`. -/
theorem centralMoment_const_add {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : Integrable X μ) (c : ℝ) (p : ℕ) :
    centralMoment (fun ω ↦ c + X ω) p μ = centralMoment X p μ := by
  simp_rw [add_comm c]
  exact centralMoment_add_const hX c p

/-- Subtraction-by-constant invariance of central moments on a probability space for `X ∈ L¹(μ)`. -/
theorem centralMoment_sub_const {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : Integrable X μ) (c : ℝ) (p : ℕ) :
    centralMoment (fun ω ↦ X ω - c) p μ = centralMoment X p μ := by
  simp_rw [sub_eq_add_neg]
  exact centralMoment_add_const hX (-c) p

/-- Full affine equivariance of central moments on a probability space: for `X ∈ L¹(μ)` and
`a, c : ℝ`, `μ_p(a X + c; μ) = a ^ p * μ_p(X; μ)`. -/
theorem centralMoment_const_mul_add_const {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : Integrable X μ) (a c : ℝ) (p : ℕ) :
    centralMoment (fun ω ↦ a * X ω + c) p μ = a ^ p * centralMoment X p μ := by
  rw [centralMoment_add_const (hX.const_mul a) c p, centralMoment_const_mul]

/-- Standardized skewness `μ_3(X; μ) / (√(μ_2(X; μ))) ^ 3` is invariant under orientation-preserving
affine transformations `X ↦ a X + c` (`a > 0`) on a probability space whenever `X ∈ L¹(μ)`. -/
theorem centralMoment_three_div_sqrt_pow_const_mul_add_const {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : Integrable X μ) {a : ℝ} (ha : 0 < a) (c : ℝ) :
    centralMoment (fun ω ↦ a * X ω + c) 3 μ /
        (Real.sqrt (centralMoment (fun ω ↦ a * X ω + c) 2 μ)) ^ 3 =
      centralMoment X 3 μ / (Real.sqrt (centralMoment X 2 μ)) ^ 3 := by
  rw [centralMoment_const_mul_add_const hX a c 3, centralMoment_const_mul_add_const hX a c 2,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le, mul_pow]
  have ha3 : a ^ 3 ≠ 0 := pow_ne_zero 3 ha.ne'
  exact mul_div_mul_left _ _ ha3

/-- Under reflection plus translation `X ↦ -X + c` on a probability space with `X ∈ L¹(μ)`,
standardized skewness is negated. -/
theorem centralMoment_three_div_sqrt_pow_neg_add_const {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : Integrable X μ) (c : ℝ) :
    centralMoment (fun ω ↦ -X ω + c) 3 μ /
        (Real.sqrt (centralMoment (fun ω ↦ -X ω + c) 2 μ)) ^ 3 =
      -(centralMoment X 3 μ / (Real.sqrt (centralMoment X 2 μ)) ^ 3) := by
  have h := centralMoment_const_mul_add_const hX (-1) c
  simp only [neg_one_mul] at h
  rw [h 3, h 2]
  norm_num [neg_div]

/-- Pearson kurtosis `μ_4(X; μ) / μ_2(X; μ) ^ 2` is invariant under any nonzero affine rescaling
`X ↦ a X + c` (`a ≠ 0`, in particular every `a > 0`) on a probability space whenever `X ∈ L¹(μ)`. -/
theorem centralMoment_four_div_sq_const_mul_add_const {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : Integrable X μ) {a : ℝ} (ha : a ≠ 0) (c : ℝ) :
    centralMoment (fun ω ↦ a * X ω + c) 4 μ / (centralMoment (fun ω ↦ a * X ω + c) 2 μ) ^ 2 =
      centralMoment X 4 μ / (centralMoment X 2 μ) ^ 2 := by
  rw [centralMoment_const_mul_add_const hX a c 4, centralMoment_const_mul_add_const hX a c 2]
  have ha4 : a ^ 4 ≠ 0 := pow_ne_zero 4 ha
  rw [show (a ^ 2 * centralMoment X 2 μ) ^ 2 = a ^ 4 * (centralMoment X 2 μ) ^ 2 by ring]
  exact mul_div_mul_left _ _ ha4

/-- Under reflection plus translation `X ↦ -X + c` on a probability space with `X ∈ L¹(μ)`,
Pearson kurtosis is preserved. -/
theorem centralMoment_four_div_sq_neg_add_const {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : Integrable X μ) (c : ℝ) :
    centralMoment (fun ω ↦ -X ω + c) 4 μ / (centralMoment (fun ω ↦ -X ω + c) 2 μ) ^ 2 =
      centralMoment X 4 μ / (centralMoment X 2 μ) ^ 2 := by
  simpa only [neg_one_mul] using
    centralMoment_four_div_sq_const_mul_add_const hX (a := -1) (by norm_num) c

/-- If `X` and `-X` are identically distributed under an arbitrary measure `μ`, then every odd raw
moment `m_{2k+1}(X; μ)` vanishes. -/
theorem moment_two_mul_add_one_eq_zero_of_symm {X : Ω → ℝ} {μ : Measure Ω}
    (hsymm : IdentDistrib X (-X) μ μ) (k : ℕ) :
    moment X (2 * k + 1) μ = 0 := by
  have hm : Measurable fun x : ℝ ↦ x ^ (2 * k + 1) := measurable_id.pow_const (2 * k + 1)
  have heq : moment X (2 * k + 1) μ = moment (-X) (2 * k + 1) μ := by
    simpa only [moment_def, Pi.pow_apply, Function.comp_def] using (hsymm.comp hm).integral_eq
  rw [moment_neg, pow_add, pow_mul] at heq
  norm_num at heq
  linarith

/-- If `X` and `-X` are identically distributed under an arbitrary measure `μ`, then every odd
central moment `μ_{2k+1}(X; μ)` vanishes. -/
theorem centralMoment_two_mul_add_one_eq_zero_of_symm {X : Ω → ℝ} {μ : Measure Ω}
    (hsymm : IdentDistrib X (-X) μ μ) (k : ℕ) :
    centralMoment X (2 * k + 1) μ = 0 := by
  have hm1 : ∫ ω, X ω ∂μ = 0 := by
    have h0 := moment_two_mul_add_one_eq_zero_of_symm hsymm 0
    simpa only [mul_zero, zero_add, moment_one] using h0
  have hc : centralMoment X (2 * k + 1) μ = moment X (2 * k + 1) μ := by
    simp [centralMoment, moment_def, hm1]
  rw [hc]
  exact moment_two_mul_add_one_eq_zero_of_symm hsymm k

end AffineAndSymmetry

/-! ### Binomial raw–central moment conversion -/

section BinomialDuality

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- On a finite measure space, `MemLp X (max n 1) μ` supplies both `Integrable X μ` and
`Integrable (fun ω ↦ X ω ^ k) μ` for all `k ≤ n`. -/
theorem integrable_pow_of_memLp_max {X : Ω → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ] {n : ℕ}
    (hX : MemLp X (max n 1 : ℕ) μ) :
    Integrable X μ ∧ ∀ k ≤ n, Integrable (fun ω ↦ X ω ^ k) μ := by
  have h1 : (1 : ℝ≥0∞) ≤ ((max n 1 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast le_max_right n 1
  refine ⟨hX.integrable h1, fun k hk ↦ ?_⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · simpa only [pow_zero] using integrable_const (1 : ℝ)
  · have hkn : (k : ℝ≥0∞) ≤ ((max n 1 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast hk.trans (le_max_left n 1)
    have hXk : MemLp X k μ := hX.mono_exponent hkn
    exact (hXk.integrable_norm_pow hk0).mono' (hXk.aestronglyMeasurable.pow k)
      (Filter.Eventually.of_forall fun ω ↦ by simp)

/-- If `X ^ j` is integrable for all `0 ≤ j ≤ n`, then every centered power `(X - μ[X]) ^ k`
(`0 ≤ k ≤ n`) is integrable. -/
theorem integrable_sub_integral_pow {X : Ω → ℝ} {μ : Measure Ω} {n : ℕ}
    (hpow : ∀ j ≤ n, Integrable (fun ω ↦ X ω ^ j) μ) :
    ∀ k ≤ n, Integrable (fun ω ↦ (X ω - μ[X]) ^ k) μ := by
  intro k hk
  have hexp : (fun ω ↦ (X ω - μ[X]) ^ k) =
      fun ω ↦ ∑ j ∈ range (k + 1), (k.choose j : ℝ) * (-μ[X]) ^ (k - j) * X ω ^ j := by
    ext ω
    rw [sub_eq_add_neg, add_pow]
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hexp]
  refine integrable_finsetSum (range (k + 1)) fun j hj ↦ ?_
  have hjn : j ≤ n := (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans hk
  exact (hpow j hjn).const_mul ((k.choose j : ℝ) * (-μ[X]) ^ (k - j))

/-- On a finite measure space, `MemLp X (max n 1) μ` ensures `(X - μ[X]) ^ k ∈ L¹(μ)` for all
`k ≤ n`. -/
theorem integrable_sub_integral_pow_of_memLp {X : Ω → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {n : ℕ} (hX : MemLp X (max n 1 : ℕ) μ) :
    ∀ k ≤ n, Integrable (fun ω ↦ (X ω - μ[X]) ^ k) μ :=
  integrable_sub_integral_pow (integrable_pow_of_memLp_max hX).2

/-- **Binomial raw-to-central moment conversion**: when `X ^ k ∈ L¹(μ)` for all `k ≤ n`,
`μ_n(X; μ) = ∑_{k=0}^n C(n, k) (-m_1(X; μ))^{n - k} m_k(X; μ)`. -/
theorem centralMoment_eq_sum_moment {X : Ω → ℝ} {μ : Measure Ω} {n : ℕ}
    (hpow : ∀ k ≤ n, Integrable (fun ω ↦ X ω ^ k) μ) :
    centralMoment X n μ =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (-moment X 1 μ) ^ (n - k) * moment X k μ := by
  have hexp : ∀ ω, (X ω - μ[X]) ^ n =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (-moment X 1 μ) ^ (n - k) * X ω ^ k := by
    intro ω
    rw [moment_one, sub_eq_add_neg, add_pow]
    refine sum_congr rfl fun k _ ↦ ?_
    ring
  rw [centralMoment]
  simp only [Pi.pow_apply, Pi.sub_apply]
  simp_rw [hexp]
  rw [integral_finsetSum (range (n + 1)) fun k hk ↦
    (hpow k (Nat.lt_succ_iff.mp (mem_range.mp hk))).const_mul _]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, moment_def]
  rfl

/-- Binomial raw-to-central moment conversion on a finite measure space under
`MemLp X (max n 1) μ`. -/
theorem centralMoment_eq_sum_moment_of_memLp {X : Ω → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {n : ℕ} (hX : MemLp X (max n 1 : ℕ) μ) :
    centralMoment X n μ =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (-moment X 1 μ) ^ (n - k) * moment X k μ :=
  centralMoment_eq_sum_moment (integrable_pow_of_memLp_max hX).2

/-- **Binomial central-to-raw moment conversion**: when `X ^ k ∈ L¹(μ)` for all `k ≤ n`,
`m_n(X; μ) = ∑_{k=0}^n C(n, k) m_1(X; μ)^{n - k} μ_k(X; μ)`. -/
theorem moment_eq_sum_centralMoment {X : Ω → ℝ} {μ : Measure Ω} {n : ℕ}
    (hpow : ∀ k ≤ n, Integrable (fun ω ↦ X ω ^ k) μ) :
    moment X n μ =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (moment X 1 μ) ^ (n - k) * centralMoment X k μ := by
  have hcent := integrable_sub_integral_pow hpow
  have hexp : ∀ ω, X ω ^ n =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (moment X 1 μ) ^ (n - k) * (X ω - μ[X]) ^ k := by
    intro ω
    have hsplit : X ω = (X ω - μ[X]) + moment X 1 μ := by
      rw [moment_one]
      ring
    conv_lhs => rw [hsplit]
    rw [add_pow]
    refine sum_congr rfl fun k _ ↦ ?_
    ring
  rw [moment_def]
  simp only [Pi.pow_apply]
  simp_rw [hexp]
  rw [integral_finsetSum (range (n + 1)) fun k hk ↦
    (hcent k (Nat.lt_succ_iff.mp (mem_range.mp hk))).const_mul _]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, centralMoment]
  rfl

/-- Binomial central-to-raw moment conversion on a finite measure space under
`MemLp X (max n 1) μ`. -/
theorem moment_eq_sum_centralMoment_of_memLp {X : Ω → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {n : ℕ} (hX : MemLp X (max n 1 : ℕ) μ) :
    moment X n μ =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (moment X 1 μ) ^ (n - k) * centralMoment X k μ :=
  moment_eq_sum_centralMoment (integrable_pow_of_memLp_max hX).2

/-- Explicit second central moment expansion on a probability space: for `X ∈ L²(μ)`,
`μ_2(X; μ) = m_2(X; μ) - m_1(X; μ) ^ 2`. -/
theorem centralMoment_two_eq {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : MemLp X 2 μ) :
    centralMoment X 2 μ = moment X 2 μ - moment X 1 μ ^ 2 := by
  have h := centralMoment_eq_sum_moment_of_memLp (n := 2) (by simpa using hX)
  rw [h]
  simp only [sum_range_succ, sum_range_zero, zero_add, moment_zero_right, probReal_univ]
  norm_num [Nat.choose]
  ring

/-- Explicit third central moment expansion on a probability space: for `X ∈ L³(μ)`,
`μ_3(X; μ) = m_3(X; μ) - 3 m_1(X; μ) m_2(X; μ) + 2 m_1(X; μ) ^ 3`. -/
theorem centralMoment_three_eq {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : MemLp X 3 μ) :
    centralMoment X 3 μ =
      moment X 3 μ - 3 * moment X 1 μ * moment X 2 μ + 2 * moment X 1 μ ^ 3 := by
  have h := centralMoment_eq_sum_moment_of_memLp (n := 3) (by simpa using hX)
  rw [h]
  simp only [sum_range_succ, sum_range_zero, zero_add, moment_zero_right, probReal_univ]
  norm_num [Nat.choose]
  ring

/-- Explicit fourth central moment expansion on a probability space: for `X ∈ L⁴(μ)`,
`μ_4(X; μ) = m_4(X; μ) - 4 m_1(X; μ) m_3(X; μ) + 6 m_1(X; μ) ^ 2 m_2(X; μ) - 3 m_1(X; μ) ^ 4`. -/
theorem centralMoment_four_eq {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : MemLp X 4 μ) :
    centralMoment X 4 μ =
      moment X 4 μ - 4 * moment X 1 μ * moment X 3 μ +
        6 * moment X 1 μ ^ 2 * moment X 2 μ - 3 * moment X 1 μ ^ 4 := by
  have h := centralMoment_eq_sum_moment_of_memLp (n := 4) (by simpa using hX)
  rw [h]
  simp only [sum_range_succ, sum_range_zero, zero_add, moment_zero_right, probReal_univ]
  norm_num [Nat.choose]
  ring

end BinomialDuality

/-! ### Stirling factorial–raw moment conversion and Poisson specialization -/

section StirlingFactorialMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- If `X ^ j` is integrable under `μ` for all `0 ≤ j ≤ n`, then `(descPochhammer ℝ k).eval (X ω)`
is integrable under `μ` for all `0 ≤ k ≤ n`. -/
theorem integrable_descPochhammer_eval {X : Ω → ℝ} {μ : Measure Ω} {n : ℕ}
    (hpow : ∀ j ≤ n, Integrable (fun ω ↦ X ω ^ j) μ) :
    ∀ k ≤ n, Integrable (fun ω ↦ (descPochhammer ℝ k).eval (X ω)) μ := by
  intro k hk
  have hexp : (fun ω ↦ (descPochhammer ℝ k).eval (X ω)) =
      fun ω ↦ ∑ j ∈ range (k + 1), (-1 : ℝ) ^ (k - j) * (Nat.stirlingFirst k j : ℝ) * X ω ^ j := by
    ext ω
    exact Polynomial.descPochhammer_eval_eq_sum_stirlingFirst_pow (X ω) k
  rw [hexp]
  refine integrable_finsetSum (range (k + 1)) fun j hj ↦ ?_
  have hjn : j ≤ n := (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans hk
  exact (hpow j hjn).const_mul ((-1 : ℝ) ^ (k - j) * (Nat.stirlingFirst k j : ℝ))

/-- On a finite measure space, `MemLp X (max n 1) μ` ensures `(descPochhammer ℝ k).eval ∘ X ∈ L¹(μ)`
for all `k ≤ n`. -/
theorem integrable_descPochhammer_eval_of_memLp {X : Ω → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {n : ℕ} (hX : MemLp X (max n 1 : ℕ) μ) :
    ∀ k ≤ n, Integrable (fun ω ↦ (descPochhammer ℝ k).eval (X ω)) μ :=
  integrable_descPochhammer_eval (integrable_pow_of_memLp_max hX).2

/-- **Stirling factorial-to-raw moment conversion**: when `X ^ k ∈ L¹(μ)` for all `0 ≤ k ≤ n`,
`m_n(X; μ) = ∑_{k=0}^n S(n, k) μ_{(k)}(X; μ)`. -/
theorem moment_eq_sum_stirlingSecond_factorialMoment {X : Ω → ℝ} {μ : Measure Ω} {n : ℕ}
    (hpow : ∀ k ≤ n, Integrable (fun ω ↦ X ω ^ k) μ) :
    moment X n μ = ∑ k ∈ range (n + 1), (Nat.stirlingSecond n k : ℝ) * factorialMoment X k μ := by
  have hdesc := integrable_descPochhammer_eval hpow
  simp only [moment_def, Pi.pow_apply]
  simp_rw [TauCeti.pow_eq_sum_stirlingSecond_mul_descPochhammer_eval n _]
  rw [integral_finsetSum (range (n + 1)) fun k hk ↦
    (hdesc k (Nat.lt_succ_iff.mp (mem_range.mp hk))).const_mul _]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, factorialMoment_def]

/-- Stirling factorial-to-raw moment conversion on a finite measure space assuming `X ^ k ∈ L¹(μ)`
only for positive exponents `1 ≤ k ≤ n` (since `X ^ 0 = 1 ∈ L¹(μ)` is automatic). -/
theorem moment_eq_sum_stirlingSecond_factorialMoment_of_isFiniteMeasure {X : Ω → ℝ} {μ : Measure Ω}
    [IsFiniteMeasure μ] {n : ℕ} (hpow : ∀ k, 1 ≤ k → k ≤ n → Integrable (fun ω ↦ X ω ^ k) μ) :
    moment X n μ = ∑ k ∈ range (n + 1), (Nat.stirlingSecond n k : ℝ) * factorialMoment X k μ := by
  refine moment_eq_sum_stirlingSecond_factorialMoment fun k hk ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · simpa only [pow_zero] using integrable_const (1 : ℝ)
  · exact hpow k (Nat.one_le_iff_ne_zero.mpr hk0) hk

/-- **Stirling raw-to-factorial moment conversion**: when `X ^ k ∈ L¹(μ)` for all `0 ≤ k ≤ n`,
`μ_{(n)}(X; μ) = ∑_{k=0}^n (-1)^{n - k} [n; k] m_k(X; μ)`. -/
theorem factorialMoment_eq_sum_stirlingFirst_moment {X : Ω → ℝ} {μ : Measure Ω} {n : ℕ}
    (hpow : ∀ k ≤ n, Integrable (fun ω ↦ X ω ^ k) μ) :
    factorialMoment X n μ =
      ∑ k ∈ range (n + 1), (-1 : ℝ) ^ (n - k) * (Nat.stirlingFirst n k : ℝ) * moment X k μ := by
  rw [factorialMoment_def]
  simp_rw [Polynomial.descPochhammer_eval_eq_sum_stirlingFirst_pow _ n]
  rw [integral_finsetSum (range (n + 1)) fun k hk ↦
    (hpow k (Nat.lt_succ_iff.mp (mem_range.mp hk))).const_mul _]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, moment_def]
  rfl

/-- Stirling raw-to-factorial moment conversion on a finite measure space assuming `X ^ k ∈ L¹(μ)`
for `1 ≤ k ≤ n`. -/
theorem factorialMoment_eq_sum_stirlingFirst_moment_of_isFiniteMeasure {X : Ω → ℝ} {μ : Measure Ω}
    [IsFiniteMeasure μ] {n : ℕ} (hpow : ∀ k, 1 ≤ k → k ≤ n → Integrable (fun ω ↦ X ω ^ k) μ) :
    factorialMoment X n μ =
      ∑ k ∈ range (n + 1), (-1 : ℝ) ^ (n - k) * (Nat.stirlingFirst n k : ℝ) * moment X k μ := by
  refine factorialMoment_eq_sum_stirlingFirst_moment fun k hk ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · simpa only [pow_zero] using integrable_const (1 : ℝ)
  · exact hpow k (Nat.one_le_iff_ne_zero.mpr hk0) hk

/-- Variance expressed in terms of the second falling-factorial moment and the first raw moment:
for `X ∈ L²(μ)` on a probability space, `Var_μ(X) = μ_{(2)}(X; μ) + m_1(X; μ) - m_1(X; μ) ^ 2`. -/
theorem variance_eq_factorialMoment_two_add_sub_sq {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : MemLp X 2 μ) :
    variance X μ = factorialMoment X 2 μ + moment X 1 μ - moment X 1 μ ^ 2 := by
  rw [← centralMoment_two_eq_variance hX.aemeasurable, centralMoment_two_eq hX,
    factorialMoment_two_of_memLp hX]
  ring

/-- The `n`-th falling-factorial moment of the real-valued Poisson distribution `Po(ℝ, r)` of rate
`r : ℝ≥0` equals `(r : ℝ) ^ n`. -/
@[simp, grind =]
theorem factorialMoment_id_map_cast_poissonMeasure (r : ℝ≥0) (n : ℕ) :
    factorialMoment id n Po(ℝ, r) = (r : ℝ) ^ n := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ (descPochhammer ℝ n).eval x) Po(ℝ, r) :=
    (descPochhammer ℝ n).continuous.aestronglyMeasurable
  rw [factorialMoment_def]
  simp only [id_eq]
  rw [integral_map Measurable.of_discrete.aemeasurable hm]
  simp_rw [descPochhammer_eval_eq_descFactorial]
  rw [integral_poissonMeasure]
  simp_rw [smul_eq_mul]
  exact (TauCeti.Probability.hasSum_descFactorial_poissonMeasure r n).tsum_eq

/-- Touchard polynomial expansion for the `n`-th raw moment of the real-valued Poisson distribution
`Po(ℝ, r)` of rate `r : ℝ≥0`: `m_n(id; Po(ℝ, r)) = ∑_{k=0}^n S(n, k) r ^ k`. -/
theorem moment_id_map_cast_poissonMeasure (r : ℝ≥0) (n : ℕ) :
    moment id n Po(ℝ, r) = ∑ k ∈ range (n + 1), (Nat.stirlingSecond n k : ℝ) * (r : ℝ) ^ k := by
  have hLp : MemLp (id : ℝ → ℝ) (max n 1 : ℕ) Po(ℝ, r) := by
    simpa only [ENNReal.coe_natCast] using
      TauCeti.Probability.memLp_id_map_cast_poissonMeasure r (max n 1 : ℕ)
  rw [moment_eq_sum_stirlingSecond_factorialMoment (integrable_pow_of_memLp_max hLp).2]
  simp_rw [factorialMoment_id_map_cast_poissonMeasure]

/-! ### Non-vacuity and concrete separation witnesses -/

/-- Non-vacuity witness on the nontrivial carrier `ℝ` equipped with `Po(ℝ, 2)`: at order `2`, the
raw moment (`6`), central moment (`2`), and falling-factorial moment (`4`) are all strictly positive
and pairwise distinct. -/
theorem exists_poisson_moments_pairwise_distinct :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      moment id 2 μ = 6 ∧ centralMoment id 2 μ = 2 ∧ factorialMoment id 2 μ = 4 ∧
        moment id 2 μ ≠ centralMoment id 2 μ ∧
        centralMoment id 2 μ ≠ factorialMoment id 2 μ ∧
        moment id 2 μ ≠ factorialMoment id 2 μ := by
  have hm : moment id 2 Po(ℝ, 2) = 6 := by
    rw [moment_id_map_cast_poissonMeasure]
    simp [sum_range_succ, Nat.stirlingSecond]
    norm_num
  have hc : centralMoment id 2 Po(ℝ, 2) = 2 := by
    have hLp : MemLp (id : ℝ → ℝ) 2 Po(ℝ, 2) := by
      simpa using TauCeti.Probability.memLp_id_map_cast_poissonMeasure 2 2
    rw [centralMoment_two_eq_variance hLp.aemeasurable,
      TauCeti.Probability.variance_id_map_cast_poissonMeasure]
    norm_num
  have hf : factorialMoment id 2 Po(ℝ, 2) = 4 := by
    rw [factorialMoment_id_map_cast_poissonMeasure]
    norm_num
  refine ⟨Po(ℝ, 2), inferInstance, hm, hc, hf, ?_, ?_, ?_⟩ <;> linarith

/-- Non-vacuity witness on `ℝ` for symmetric odd-moment vanishing and positive-variance affine
invariants: under the Rademacher probability measure `(1 / 2) • δ_{-1} + (1 / 2) • δ_1`, `id` and
`-id` are identically distributed, all odd raw and central moments vanish, while `μ_2 = 1 > 0` and
`μ_{(2)} = 1`. -/
theorem exists_symm_rademacher_moment_witness :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      IdentDistrib (id : ℝ → ℝ) (-id) μ μ ∧
        (∀ k, moment id (2 * k + 1) μ = 0) ∧
        (∀ k, centralMoment id (2 * k + 1) μ = 0) ∧
        centralMoment id 2 μ = 1 ∧
        factorialMoment id 2 μ = 1 := by
  let μ : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [← ENNReal.add_div, one_add_one_eq_two, ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top]
  have hsymm : IdentDistrib (id : ℝ → ℝ) (-id) μ μ := by
    refine ⟨measurable_id.aemeasurable, measurable_id.neg.aemeasurable, ?_⟩
    rw [Measure.map_id]
    have hneg : (-id : ℝ → ℝ) = Neg.neg := rfl
    rw [hneg, Measure.map_add _ _ measurable_neg,
      Measure.map_smul, Measure.map_smul,
      Measure.map_dirac (-1 : ℝ), Measure.map_dirac (1 : ℝ), neg_neg, add_comm]
    exacts [measurable_neg.aemeasurable, measurable_neg.aemeasurable]
  have hm1 : moment id 1 μ = 0 := by
    simpa only [mul_zero, zero_add] using moment_two_mul_add_one_eq_zero_of_symm hsymm 0
  have hint_id : Integrable (id : ℝ → ℝ) μ :=
    ((integrable_dirac (by simp)).smul_measure hhalf).add_measure
      ((integrable_dirac (by simp)).smul_measure hhalf)
  have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2) μ :=
    ((integrable_dirac (by simp)).smul_measure hhalf).add_measure
      ((integrable_dirac (by simp)).smul_measure hhalf)
  have hm2 : moment id 2 μ = 1 := by
    have hs1 : Integrable (fun x : ℝ ↦ x ^ 2) ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure hhalf
    have hs2 : Integrable (fun x : ℝ ↦ x ^ 2) ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure hhalf
    rw [moment_def]
    simp only [Pi.pow_apply, id_eq]
    rw [integral_add_measure hs1 hs2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    norm_num [ENNReal.toReal_div]
  refine ⟨μ, hprob, hsymm, moment_two_mul_add_one_eq_zero_of_symm hsymm,
    centralMoment_two_mul_add_one_eq_zero_of_symm hsymm, ?_, ?_⟩
  · have h1 : ∫ x : ℝ, x ∂μ = 0 := by
      simpa only [moment_one, id_eq] using hm1
    rw [centralMoment]
    simp only [Pi.pow_apply, Pi.sub_apply, id_eq, h1, sub_zero]
    simpa only [moment_def, Pi.pow_apply, id_eq] using hm2
  · rw [factorialMoment_two hint_id hint_sq, hm2, hm1, sub_zero]

end StirlingFactorialMoments

end ProbabilityTheory

module

public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Function.Floor

/-!
# Minimum Variance of Integer-Valued Random Variables and Shifted-Bernoulli Laws

This module develops the sharp variance minimization theory for integer-valued random variables
with prescribed expectation $\rho \in \mathbb{R}$, together with the canonical two-point
shifted-Bernoulli distributions and Markov kernels on `ℤ` and `ℕ`:

- **Fractional-part variance profile & deterministic integer inequalities**: nonnegativity
  `0 ≤ Int.fract ρ * (1 - Int.fract ρ)`, global upper bound `Int.fract ρ * (1 - Int.fract ρ) ≤ 1/4`
  (with vanishing iff `Int.fract ρ = 0` and attainment of `1/4` iff `Int.fract ρ = 1/2`), and the
  pointwise quadratic–piecewise-linear inequality
  `(1 - Int.fract ρ) * max ((k : ℝ) - ρ) 0 + Int.fract ρ * max (ρ - (k : ℝ)) 0 ≤ ((k : ℝ) - ρ) ^ 2`
  for every `k : ℤ` and `ρ : ℝ`, with equality iff `k = ⌊ρ⌋ ∨ k = ⌊ρ⌋ + 1`.
- **Unconditional `evariance` & $L^2$-guarded `variance` lower bounds**: for any `P`-integrable
  random variable `X : Ω → ℝ` on a probability space `(Ω, P)` that is `P`-almost everywhere
  integer-valued, `ENNReal.ofReal (Int.fract (∫ X ∂P) * (1 - Int.fract (∫ X ∂P))) ≤ evariance X P`
  holds unconditionally without requiring `MemLp X 2 P` (guarding against Mathlib's totalized
  `variance = 0` when `evariance = ∞`), and under `MemLp X 2 P` one obtains
  `Int.fract (∫ X ∂P) * (1 - Int.fract (∫ X ∂P)) ≤ variance X P`, with equality iff `X` is
  `P`-almost everywhere supported on `{⌊ρ⌋, ⌊ρ⌋ + 1}`.
- **Canonical shifted-Bernoulli measures, law uniqueness, and Markov kernels**:
  `ProbabilityTheory.shiftedBernoulliIntMeasure` on `ℤ` and
  `ProbabilityTheory.shiftedBernoulliNatMeasure` on `ℕ`, their `IsProbabilityMeasure` instances,
  singleton/set/lintegral/integral/moment/PGF evaluations, unique characterization of the
  minimum-variance pushforward law `P.map N`, and the Markov kernels
  `ProbabilityTheory.shiftedBernoulliIntKernel` and `ProbabilityTheory.shiftedBernoulliNatKernel`.
- **Nontrivial attainment, strict-inequality, and $L^1 \setminus L^2$ sharpness witnesses**:
  attainment of `variance = 1 / 4` at `ρ = 3 / 2` on `ℕ`, strict inequality `0 < 1` for the
  symmetric `{0, 2}` law of mean `1`, and a dyadic-geometric `ℕ`-valued random variable in
  $L^1 \setminus L^2$ with mean `3 / 2`, `evariance = ∞`, and totalized `variance = 0 < 1 / 4`.

## Main declarations

- `ProbabilityTheory.fract_mul_one_sub_fract_nonneg`,
  `ProbabilityTheory.fract_mul_one_sub_fract_le_one_fourth`,
  `ProbabilityTheory.fract_mul_one_sub_fract_eq_zero_iff`,
  `ProbabilityTheory.fract_mul_one_sub_fract_eq_one_fourth_iff`,
  `ProbabilityTheory.affine_le_one_sub_fract_mul_max_add_fract_mul_max`,
  `ProbabilityTheory.one_sub_fract_mul_max_add_fract_mul_max_le_sq`,
  `ProbabilityTheory.sq_eq_one_sub_fract_mul_max_add_fract_mul_max_iff`,
  `ProbabilityTheory.sq_sub_affine_fract_eq`,
  `ProbabilityTheory.affine_fract_le_sq`,
  `ProbabilityTheory.sq_eq_affine_fract_iff`: fractional-part profile bounds and deterministic
  integer quadratic inequalities.
- `ProbabilityTheory.ofReal_fract_mul_one_sub_le_evariance`,
  `ProbabilityTheory.ofReal_fract_mul_one_sub_le_evariance_of_integral_eq`,
  `ProbabilityTheory.ofReal_fract_mul_one_sub_le_evariance_intCast`,
  `ProbabilityTheory.ofReal_fract_mul_one_sub_le_evariance_intCast_of_integral_eq`,
  `ProbabilityTheory.ofReal_fract_mul_one_sub_le_evariance_natCast`,
  `ProbabilityTheory.ofReal_fract_mul_one_sub_le_evariance_natCast_of_integral_eq`,
  `ProbabilityTheory.fract_mul_one_sub_le_variance`,
  `ProbabilityTheory.fract_mul_one_sub_le_variance_of_integral_eq`,
  `ProbabilityTheory.fract_mul_one_sub_le_variance_intCast`,
  `ProbabilityTheory.fract_mul_one_sub_le_variance_intCast_of_integral_eq`,
  `ProbabilityTheory.fract_mul_one_sub_le_variance_natCast`,
  `ProbabilityTheory.fract_mul_one_sub_le_variance_natCast_of_integral_eq`: unconditional
  `evariance` and $L^2$-guarded `variance` lower bounds with `ℤ` and `ℕ` specializations.
- `ProbabilityTheory.variance_eq_fract_mul_one_sub_iff_of_integral_eq`,
  `ProbabilityTheory.variance_eq_fract_mul_one_sub_iff`,
  `ProbabilityTheory.variance_intCast_eq_fract_mul_one_sub_iff`,
  `ProbabilityTheory.variance_natCast_eq_fract_mul_one_sub_iff`: almost-everywhere two-point
  support characterizations of minimum integer variance.
- `ProbabilityTheory.shiftedBernoulliIntMeasure`,
  `ProbabilityTheory.shiftedBernoulliIntKernel`,
  `ProbabilityTheory.shiftedBernoulliNatMeasure`,
  `ProbabilityTheory.shiftedBernoulliNatKernel`,
  `ProbabilityTheory.variance_intCast_eq_fract_mul_one_sub_iff_map_eq`,
  `ProbabilityTheory.variance_natCast_eq_fract_mul_one_sub_iff_map_eq`: canonical shifted-Bernoulli
  laws, moments, law-uniqueness theorems, and Markov kernels on `ℤ` and `ℕ`.
- `ProbabilityTheory.symmetricZeroTwoNatMeasure`,
  `ProbabilityTheory.integral_natCast_shiftedBernoulliNatMeasure_three_halves`,
  `ProbabilityTheory.variance_natCast_shiftedBernoulliNatMeasure_three_halves`,
  `ProbabilityTheory.exists_nat_measure_mean_three_halves_variance_one_fourth`,
  `ProbabilityTheory.fract_mul_one_sub_lt_variance_symmetricZeroTwoNatMeasure`,
  `ProbabilityTheory.exists_nat_integrable_not_memLp_two_variance_lt_fract`: nontrivial attainment,
  strict-inequality, and $L^1 \setminus L^2$ hypothesis-sharpness witnesses on `ℕ`.

## References

* Charly Andral, Randal Douc, Hugo Marival, Christian P. Robert, *The Importance Markov Chain*,
  arXiv:2207.08271 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Fractional-part variance profile and deterministic integer inequalities -/

section Deterministic

/-- For every real `ρ`, the fractional-part variance profile `Int.fract ρ * (1 - Int.fract ρ)` is
nonnegative. -/
theorem fract_mul_one_sub_fract_nonneg (ρ : ℝ) :
    0 ≤ Int.fract ρ * (1 - Int.fract ρ) :=
  mul_nonneg (Int.fract_nonneg ρ) (sub_nonneg.mpr (Int.fract_lt_one ρ).le)

/-- For every real `ρ`, `Int.fract ρ * (1 - Int.fract ρ) ≤ 1 / 4`. -/
theorem fract_mul_one_sub_fract_le_one_fourth (ρ : ℝ) :
    Int.fract ρ * (1 - Int.fract ρ) ≤ 1 / 4 := by
  have hsq : 0 ≤ (Int.fract ρ - 1 / 2) ^ 2 := sq_nonneg _
  linarith

/-- The fractional-part variance profile `Int.fract ρ * (1 - Int.fract ρ)` vanishes if and only if
`Int.fract ρ = 0` (equivalently `ρ` is an integer). -/
theorem fract_mul_one_sub_fract_eq_zero_iff (ρ : ℝ) :
    Int.fract ρ * (1 - Int.fract ρ) = 0 ↔ Int.fract ρ = 0 := by
  have hlt : Int.fract ρ < 1 := Int.fract_lt_one ρ
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h0 | h1
    · exact h0
    · linarith
  · intro h
    simp [h]

/-- The fractional-part variance profile `Int.fract ρ * (1 - Int.fract ρ)` equals `1 / 4` if and
only if `Int.fract ρ = 1 / 2`. -/
theorem fract_mul_one_sub_fract_eq_one_fourth_iff (ρ : ℝ) :
    Int.fract ρ * (1 - Int.fract ρ) = 1 / 4 ↔ Int.fract ρ = 1 / 2 := by
  constructor
  · intro h
    have hsq : (Int.fract ρ - 1 / 2) ^ 2 = 0 := by nlinarith
    linarith [sq_eq_zero_iff.mp hsq]
  · intro h
    rw [h]
    norm_num

/-- Pointwise affine lower bound for the piecewise-linear excursion profile at integer points: for
every `k : ℤ` and `ρ : ℝ`,
`(1 - 2 * Int.fract ρ) * ((k : ℝ) - ρ) + Int.fract ρ * (1 - Int.fract ρ) ≤
  (1 - Int.fract ρ) * max ((k : ℝ) - ρ) 0 + Int.fract ρ * max (ρ - (k : ℝ)) 0`. -/
theorem affine_le_one_sub_fract_mul_max_add_fract_mul_max (k : ℤ) (ρ : ℝ) :
    (1 - 2 * Int.fract ρ) * ((k : ℝ) - ρ) + Int.fract ρ * (1 - Int.fract ρ) ≤
      (1 - Int.fract ρ) * max ((k : ℝ) - ρ) 0 + Int.fract ρ * max (ρ - (k : ℝ)) 0 := by
  have hr₀ : 0 ≤ Int.fract ρ := Int.fract_nonneg ρ
  have hr₁ : Int.fract ρ < 1 := Int.fract_lt_one ρ
  have hdecomp : (k : ℝ) - ρ = ((k - ⌊ρ⌋ : ℤ) : ℝ) - Int.fract ρ := by
    rw [Int.cast_sub, Int.fract]
    ring
  rcases le_or_gt k ⌊ρ⌋ with hk | hk
  · have hm : ((k - ⌊ρ⌋ : ℤ) : ℝ) ≤ 0 := by exact_mod_cast sub_nonpos.mpr hk
    rw [max_eq_right (by linarith), max_eq_left (by linarith : 0 ≤ ρ - (k : ℝ))]
    have hprod : 0 ≤ (-((k - ⌊ρ⌋ : ℤ) : ℝ)) * (1 - Int.fract ρ) :=
      mul_nonneg (neg_nonneg.mpr hm) (by linarith)
    nlinarith
  · have hm : (1 : ℝ) ≤ ((k - ⌊ρ⌋ : ℤ) : ℝ) := by
      have : (1 : ℤ) ≤ k - ⌊ρ⌋ := by omega
      exact_mod_cast this
    rw [max_eq_left (by linarith : 0 ≤ (k : ℝ) - ρ), max_eq_right (by linarith)]
    have hprod : 0 ≤ Int.fract ρ * (((k - ⌊ρ⌋ : ℤ) : ℝ) - 1) := mul_nonneg hr₀ (by linarith)
    nlinarith

/-- **Deterministic quadratic–fractional inequality**: for every integer `k : ℤ` and real `ρ : ℝ`,
`(1 - Int.fract ρ) * max ((k : ℝ) - ρ) 0 + Int.fract ρ * max (ρ - (k : ℝ)) 0 ≤ ((k : ℝ) - ρ) ^ 2`,
since `(k : ℝ) - ρ = (k - ⌊ρ⌋) - Int.fract ρ` avoids the open interval
`(-Int.fract ρ, 1 - Int.fract ρ)`. -/
theorem one_sub_fract_mul_max_add_fract_mul_max_le_sq (k : ℤ) (ρ : ℝ) :
    (1 - Int.fract ρ) * max ((k : ℝ) - ρ) 0 + Int.fract ρ * max (ρ - (k : ℝ)) 0 ≤
      ((k : ℝ) - ρ) ^ 2 := by
  have hr₀ : 0 ≤ Int.fract ρ := Int.fract_nonneg ρ
  have hr₁ : Int.fract ρ < 1 := Int.fract_lt_one ρ
  have hdecomp : (k : ℝ) - ρ = ((k - ⌊ρ⌋ : ℤ) : ℝ) - Int.fract ρ := by
    rw [Int.cast_sub, Int.fract]
    ring
  rcases le_or_gt k ⌊ρ⌋ with hk | hk
  · have hm : ((k - ⌊ρ⌋ : ℤ) : ℝ) ≤ 0 := by exact_mod_cast sub_nonpos.mpr hk
    have hrk : 0 ≤ ρ - (k : ℝ) := by linarith
    rw [max_eq_right (by linarith), max_eq_left hrk]
    have hprod : 0 ≤ (-((k - ⌊ρ⌋ : ℤ) : ℝ)) * (ρ - (k : ℝ)) :=
      mul_nonneg (neg_nonneg.mpr hm) hrk
    nlinarith
  · have hm : (1 : ℝ) ≤ ((k - ⌊ρ⌋ : ℤ) : ℝ) := by
      have : (1 : ℤ) ≤ k - ⌊ρ⌋ := by omega
      exact_mod_cast this
    have hkr : 0 ≤ (k : ℝ) - ρ := by linarith
    rw [max_eq_left hkr, max_eq_right (by linarith)]
    have hprod : 0 ≤ (((k - ⌊ρ⌋ : ℤ) : ℝ) - 1) * ((k : ℝ) - ρ) :=
      mul_nonneg (by linarith) hkr
    nlinarith

/-- Exact quadratic–affine defect identity at integers:
`((k : ℝ) - ρ) ^ 2 - ((1 - 2 * Int.fract ρ) * ((k : ℝ) - ρ) + Int.fract ρ * (1 - Int.fract ρ)) =
  ((k : ℝ) - ⌊ρ⌋) * ((k : ℝ) - (⌊ρ⌋ + 1))`. -/
theorem sq_sub_affine_fract_eq (k : ℤ) (ρ : ℝ) :
    ((k : ℝ) - ρ) ^ 2 -
        ((1 - 2 * Int.fract ρ) * ((k : ℝ) - ρ) + Int.fract ρ * (1 - Int.fract ρ)) =
      ((k : ℝ) - ⌊ρ⌋) * ((k : ℝ) - (⌊ρ⌋ + 1)) := by
  rw [Int.fract]
  ring

/-- For every integer `k : ℤ` and real `ρ : ℝ`,
`(1 - 2 * Int.fract ρ) * ((k : ℝ) - ρ) + Int.fract ρ * (1 - Int.fract ρ) ≤ ((k : ℝ) - ρ) ^ 2`. -/
theorem affine_fract_le_sq (k : ℤ) (ρ : ℝ) :
    (1 - 2 * Int.fract ρ) * ((k : ℝ) - ρ) + Int.fract ρ * (1 - Int.fract ρ) ≤
      ((k : ℝ) - ρ) ^ 2 :=
  (affine_le_one_sub_fract_mul_max_add_fract_mul_max k ρ).trans
    (one_sub_fract_mul_max_add_fract_mul_max_le_sq k ρ)

/-- Equality in `affine_fract_le_sq` holds if and only if `k = ⌊ρ⌋` or `k = ⌊ρ⌋ + 1`. -/
theorem sq_eq_affine_fract_iff (k : ℤ) (ρ : ℝ) :
    ((k : ℝ) - ρ) ^ 2 =
      (1 - 2 * Int.fract ρ) * ((k : ℝ) - ρ) + Int.fract ρ * (1 - Int.fract ρ) ↔
      k = ⌊ρ⌋ ∨ k = ⌊ρ⌋ + 1 := by
  rw [← sub_eq_zero, sq_sub_affine_fract_eq, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  exact_mod_cast Iff.rfl

/-- Equality in `one_sub_fract_mul_max_add_fract_mul_max_le_sq` holds if and only if `k = ⌊ρ⌋` or
`k = ⌊ρ⌋ + 1`. -/
theorem sq_eq_one_sub_fract_mul_max_add_fract_mul_max_iff (k : ℤ) (ρ : ℝ) :
    ((k : ℝ) - ρ) ^ 2 =
      (1 - Int.fract ρ) * max ((k : ℝ) - ρ) 0 + Int.fract ρ * max (ρ - (k : ℝ)) 0 ↔
      k = ⌊ρ⌋ ∨ k = ⌊ρ⌋ + 1 := by
  have hr₀ : 0 ≤ Int.fract ρ := Int.fract_nonneg ρ
  have hr₁ : Int.fract ρ < 1 := Int.fract_lt_one ρ
  constructor
  · intro heq
    by_contra hne
    have hnot : ¬ (k = ⌊ρ⌋ ∨ k = ⌊ρ⌋ + 1) := hne
    push Not at hnot
    rcases hnot with ⟨hne₀, hne₁⟩
    rcases lt_or_gt_of_ne hne₀ with hlt | hgt
    · have hm : (k : ℝ) ≤ (⌊ρ⌋ : ℝ) - 1 := by
        have : k ≤ ⌊ρ⌋ - 1 := by omega
        exact_mod_cast this
      have hkr : (k : ℝ) - ρ ≤ -1 := by
        rw [← Int.floor_add_fract ρ]
        linarith
      rw [max_eq_right (by linarith), max_eq_left (by linarith : 0 ≤ ρ - (k : ℝ))] at heq
      have hdiff : ((k : ℝ) - ρ) ^ 2 - Int.fract ρ * (ρ - (k : ℝ)) =
          (ρ - (k : ℝ)) * ((⌊ρ⌋ : ℝ) - k) := by
        rw [Int.fract]
        ring
      have hpos : 0 < (ρ - (k : ℝ)) * ((⌊ρ⌋ : ℝ) - k) :=
        mul_pos (by linarith) (by linarith)
      linarith
    · have hm : (⌊ρ⌋ : ℝ) + 2 ≤ (k : ℝ) := by
        have : ⌊ρ⌋ + 2 ≤ k := by omega
        exact_mod_cast this
      have hkr : 1 < (k : ℝ) - ρ := by
        rw [← Int.floor_add_fract ρ]
        linarith
      rw [max_eq_left (by linarith), max_eq_right (by linarith : ρ - (k : ℝ) ≤ 0)] at heq
      have hdiff : ((k : ℝ) - ρ) ^ 2 - (1 - Int.fract ρ) * ((k : ℝ) - ρ) =
          ((k : ℝ) - ρ) * ((k : ℝ) - ⌊ρ⌋ - 1) := by
        rw [Int.fract]
        ring
      have hpos : 0 < ((k : ℝ) - ρ) * ((k : ℝ) - ⌊ρ⌋ - 1) :=
        mul_pos (by linarith) (by linarith)
      linarith
  · rintro (rfl | rfl)
    · have hkr : (⌊ρ⌋ : ℝ) - ρ = -Int.fract ρ := by rw [Int.fract]; ring
      have hrk : ρ - (⌊ρ⌋ : ℝ) = Int.fract ρ := rfl
      rw [hkr, hrk, max_eq_right (by linarith), max_eq_left hr₀]
      ring
    · push_cast
      have hkr : (⌊ρ⌋ : ℝ) + 1 - ρ = 1 - Int.fract ρ := by rw [Int.fract]; ring
      have hrk : ρ - ((⌊ρ⌋ : ℝ) + 1) = -(1 - Int.fract ρ) := by rw [Int.fract]; ring
      rw [hkr, hrk, max_eq_left (by linarith), max_eq_right (by linarith)]
      ring

end Deterministic

/-! ### Expectation and variance lower bounds on probability spaces -/

section VarianceLowerBounds

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Unconditional `evariance` lower bound for integer-valued random variables**: for any
`P`-integrable random variable `X : Ω → ℝ` on a probability space `(Ω, P)` that takes integer
values `P`-almost everywhere, `evariance X P` is at least
`ENNReal.ofReal (Int.fract (∫ ω, X ω ∂P) * (1 - Int.fract (∫ ω, X ω ∂P)))`, without requiring
`MemLp X 2 P`. -/
theorem ofReal_fract_mul_one_sub_le_evariance {X : Ω → ℝ} (hX : Integrable X P)
    (hint : ∀ᵐ ω ∂P, ∃ k : ℤ, X ω = k) :
    ENNReal.ofReal (Int.fract (∫ ω, X ω ∂P) * (1 - Int.fract (∫ ω, X ω ∂P))) ≤
      evariance X P := by
  set ρ : ℝ := ∫ ω, X ω ∂P
  set r : ℝ := Int.fract ρ
  have hr₀ : 0 ≤ r := Int.fract_nonneg ρ
  have hr₁ : r < 1 := Int.fract_lt_one ρ
  let g : Ω → ℝ := fun ω ↦ (1 - r) * max (X ω - ρ) 0 + r * max (ρ - X ω) 0
  let l : Ω → ℝ := fun ω ↦ (1 - 2 * r) * (X ω - ρ) + r * (1 - r)
  have hsub_int : Integrable (fun ω ↦ X ω - ρ) P := Integrable.sub hX (integrable_const ρ)
  have hrsub_int : Integrable (fun ω ↦ ρ - X ω) P := Integrable.sub (integrable_const ρ) hX
  have hg_int : Integrable g P :=
    ((hsub_int.sup (integrable_const 0)).const_mul (1 - r)).add
      ((hrsub_int.sup (integrable_const 0)).const_mul r)
  have hl_int : Integrable l P :=
    (hsub_int.const_mul (1 - 2 * r)).add (integrable_const (r * (1 - r)))
  have hg_nonneg : ∀ ω, 0 ≤ g ω := fun ω ↦
    add_nonneg (mul_nonneg (by linarith) (le_max_right _ _))
      (mul_nonneg hr₀ (le_max_right _ _))
  have hlg_ae : l ≤ᵐ[P] g := by
    filter_upwards [hint] with ω ⟨k, hk⟩
    simpa [l, g, r, hk] using affine_le_one_sub_fract_mul_max_add_fract_mul_max k ρ
  have hg_sq_ae : ∀ᵐ ω ∂P, ENNReal.ofReal (g ω) ≤ ENNReal.ofReal ((X ω - ρ) ^ 2) := by
    filter_upwards [hint] with ω ⟨k, hk⟩
    exact ENNReal.ofReal_le_ofReal (by
      simpa [g, r, hk] using one_sub_fract_mul_max_add_fract_mul_max_le_sq k ρ)
  have hl_mean : ∫ ω, l ω ∂P = r * (1 - r) := by
    change ∫ ω, (1 - 2 * r) * (X ω - ρ) + r * (1 - r) ∂P = r * (1 - r)
    rw [integral_add (hsub_int.const_mul (1 - 2 * r)) (integrable_const _),
      integral_const_mul, integral_sub hX (integrable_const ρ), integral_const]
    simp [ρ]
  have h_le_int : r * (1 - r) ≤ ∫ ω, g ω ∂P :=
    hl_mean ▸ integral_mono_ae hl_int hg_int hlg_ae
  calc
    ENNReal.ofReal (r * (1 - r)) ≤ ENNReal.ofReal (∫ ω, g ω ∂P) :=
      ENNReal.ofReal_le_ofReal h_le_int
    _ = ∫⁻ ω, ENNReal.ofReal (g ω) ∂P :=
      ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nonneg)
    _ ≤ ∫⁻ ω, ENNReal.ofReal ((X ω - ρ) ^ 2) ∂P := lintegral_mono_ae hg_sq_ae
    _ = evariance X P := (evariance_eq_lintegral_ofReal X P).symm

/-- Unconditional `evariance` lower bound for an a.e. integer-valued `P`-integrable random variable
with prescribed expectation `∫ ω, X ω ∂P = ρ`. -/
theorem ofReal_fract_mul_one_sub_le_evariance_of_integral_eq {X : Ω → ℝ} {ρ : ℝ}
    (hX : Integrable X P) (hint : ∀ᵐ ω ∂P, ∃ k : ℤ, X ω = k) (hmean : ∫ ω, X ω ∂P = ρ) :
    ENNReal.ofReal (Int.fract ρ * (1 - Int.fract ρ)) ≤ evariance X P :=
  hmean ▸ ofReal_fract_mul_one_sub_le_evariance hX hint

/-- Unconditional `evariance` lower bound for a `ℤ`-valued `P`-integrable random variable. -/
theorem ofReal_fract_mul_one_sub_le_evariance_intCast {N : Ω → ℤ}
    (hN : Integrable (fun ω ↦ (N ω : ℝ)) P) :
    ENNReal.ofReal
        (Int.fract (∫ ω, (N ω : ℝ) ∂P) * (1 - Int.fract (∫ ω, (N ω : ℝ) ∂P))) ≤
      evariance (fun ω ↦ (N ω : ℝ)) P :=
  ofReal_fract_mul_one_sub_le_evariance hN (Eventually.of_forall fun ω ↦ ⟨N ω, rfl⟩)

/-- Unconditional `evariance` lower bound for a `ℤ`-valued `P`-integrable random variable with
prescribed expectation `ρ`. -/
theorem ofReal_fract_mul_one_sub_le_evariance_intCast_of_integral_eq {N : Ω → ℤ} {ρ : ℝ}
    (hN : Integrable (fun ω ↦ (N ω : ℝ)) P) (hmean : ∫ ω, (N ω : ℝ) ∂P = ρ) :
    ENNReal.ofReal (Int.fract ρ * (1 - Int.fract ρ)) ≤ evariance (fun ω ↦ (N ω : ℝ)) P :=
  hmean ▸ ofReal_fract_mul_one_sub_le_evariance_intCast hN

/-- Unconditional `evariance` lower bound for an `ℕ`-valued `P`-integrable random variable. -/
theorem ofReal_fract_mul_one_sub_le_evariance_natCast {N : Ω → ℕ}
    (hN : Integrable (fun ω ↦ (N ω : ℝ)) P) :
    ENNReal.ofReal
        (Int.fract (∫ ω, (N ω : ℝ) ∂P) * (1 - Int.fract (∫ ω, (N ω : ℝ) ∂P))) ≤
      evariance (fun ω ↦ (N ω : ℝ)) P :=
  ofReal_fract_mul_one_sub_le_evariance hN
    (Eventually.of_forall fun ω ↦ ⟨(N ω : ℤ), by simp⟩)

/-- Unconditional `evariance` lower bound for an `ℕ`-valued `P`-integrable random variable with
prescribed expectation `ρ`. -/
theorem ofReal_fract_mul_one_sub_le_evariance_natCast_of_integral_eq {N : Ω → ℕ} {ρ : ℝ}
    (hN : Integrable (fun ω ↦ (N ω : ℝ)) P) (hmean : ∫ ω, (N ω : ℝ) ∂P = ρ) :
    ENNReal.ofReal (Int.fract ρ * (1 - Int.fract ρ)) ≤ evariance (fun ω ↦ (N ω : ℝ)) P :=
  hmean ▸ ofReal_fract_mul_one_sub_le_evariance_natCast hN

/-- **Minimum variance bound for integer-valued $L^2$ random variables**: for any `X ∈ L^2(P)` on a
probability space `(Ω, P)` taking integer values `P`-almost everywhere,
`Int.fract (∫ ω, X ω ∂P) * (1 - Int.fract (∫ ω, X ω ∂P)) ≤ variance X P`. -/
theorem fract_mul_one_sub_le_variance {X : Ω → ℝ} (hX : MemLp X 2 P)
    (hint : ∀ᵐ ω ∂P, ∃ k : ℤ, X ω = k) :
    Int.fract (∫ ω, X ω ∂P) * (1 - Int.fract (∫ ω, X ω ∂P)) ≤ variance X P := by
  have hev := ofReal_fract_mul_one_sub_le_evariance (hX.integrable one_le_two) hint
  rw [← ofReal_variance hX, ENNReal.ofReal_le_ofReal_iff (variance_nonneg X P)] at hev
  exact hev

/-- Minimum variance bound for an a.e. integer-valued `X ∈ L^2(P)` with prescribed expectation
`∫ ω, X ω ∂P = ρ`. -/
theorem fract_mul_one_sub_le_variance_of_integral_eq {X : Ω → ℝ} {ρ : ℝ} (hX : MemLp X 2 P)
    (hint : ∀ᵐ ω ∂P, ∃ k : ℤ, X ω = k) (hmean : ∫ ω, X ω ∂P = ρ) :
    Int.fract ρ * (1 - Int.fract ρ) ≤ variance X P :=
  hmean ▸ fract_mul_one_sub_le_variance hX hint

/-- Minimum variance bound for a `ℤ`-valued $L^2$ random variable `N : Ω → ℤ`. -/
theorem fract_mul_one_sub_le_variance_intCast {N : Ω → ℤ}
    (hN : MemLp (fun ω ↦ (N ω : ℝ)) 2 P) :
    Int.fract (∫ ω, (N ω : ℝ) ∂P) * (1 - Int.fract (∫ ω, (N ω : ℝ) ∂P)) ≤
      variance (fun ω ↦ (N ω : ℝ)) P :=
  fract_mul_one_sub_le_variance hN (Eventually.of_forall fun ω ↦ ⟨N ω, rfl⟩)

/-- Minimum variance bound for a `ℤ`-valued $L^2$ random variable with prescribed expectation
`ρ`. -/
theorem fract_mul_one_sub_le_variance_intCast_of_integral_eq {N : Ω → ℤ} {ρ : ℝ}
    (hN : MemLp (fun ω ↦ (N ω : ℝ)) 2 P) (hmean : ∫ ω, (N ω : ℝ) ∂P = ρ) :
    Int.fract ρ * (1 - Int.fract ρ) ≤ variance (fun ω ↦ (N ω : ℝ)) P :=
  hmean ▸ fract_mul_one_sub_le_variance_intCast hN

/-- Minimum variance bound for an `ℕ`-valued $L^2$ random variable `N : Ω → ℕ`. -/
theorem fract_mul_one_sub_le_variance_natCast {N : Ω → ℕ}
    (hN : MemLp (fun ω ↦ (N ω : ℝ)) 2 P) :
    Int.fract (∫ ω, (N ω : ℝ) ∂P) * (1 - Int.fract (∫ ω, (N ω : ℝ) ∂P)) ≤
      variance (fun ω ↦ (N ω : ℝ)) P :=
  fract_mul_one_sub_le_variance hN (Eventually.of_forall fun ω ↦ ⟨(N ω : ℤ), by simp⟩)

/-- Minimum variance bound for an `ℕ`-valued $L^2$ random variable with prescribed expectation
`ρ`. -/
theorem fract_mul_one_sub_le_variance_natCast_of_integral_eq {N : Ω → ℕ} {ρ : ℝ}
    (hN : MemLp (fun ω ↦ (N ω : ℝ)) 2 P) (hmean : ∫ ω, (N ω : ℝ) ∂P = ρ) :
    Int.fract ρ * (1 - Int.fract ρ) ≤ variance (fun ω ↦ (N ω : ℝ)) P :=
  hmean ▸ fract_mul_one_sub_le_variance_natCast hN

/-- **Equality characterization for minimum integer variance**: for an a.e. integer-valued
`X ∈ L^2(P)` on a probability space `(Ω, P)` with expectation `∫ ω, X ω ∂P = ρ`,
`variance X P = Int.fract ρ * (1 - Int.fract ρ)` holds if and only if `X` is `P`-almost everywhere
supported on `{⌊ρ⌋, ⌊ρ⌋ + 1}`. -/
theorem variance_eq_fract_mul_one_sub_iff_of_integral_eq {X : Ω → ℝ} {ρ : ℝ}
    (hX : MemLp X 2 P) (hint : ∀ᵐ ω ∂P, ∃ k : ℤ, X ω = k) (hmean : ∫ ω, X ω ∂P = ρ) :
    variance X P = Int.fract ρ * (1 - Int.fract ρ) ↔
      ∀ᵐ ω ∂P, X ω = (⌊ρ⌋ : ℝ) ∨ X ω = (⌊ρ⌋ : ℝ) + 1 := by
  let r : ℝ := Int.fract ρ
  let d : Ω → ℝ := fun ω ↦
    (X ω - ρ) ^ 2 - ((1 - 2 * r) * (X ω - ρ) + r * (1 - r))
  have hX₁ : Integrable X P := hX.integrable one_le_two
  have hsub_int : Integrable (fun ω ↦ X ω - ρ) P := Integrable.sub hX₁ (integrable_const ρ)
  have hsq_int : Integrable (fun ω ↦ (X ω - ρ) ^ 2) P :=
    (hX.sub (memLp_const ρ)).integrable_sq
  have haff_int : Integrable (fun ω ↦ (1 - 2 * r) * (X ω - ρ) + r * (1 - r)) P :=
    (hsub_int.const_mul (1 - 2 * r)).add (integrable_const _)
  have hd_int : Integrable d P := Integrable.sub hsq_int haff_int
  have hd_nonneg : 0 ≤ᵐ[P] d := by
    filter_upwards [hint] with ω ⟨k, hk⟩
    exact sub_nonneg.mpr (by simpa [r, hk] using affine_fract_le_sq k ρ)
  have hd_integral : ∫ ω, d ω ∂P = variance X P - r * (1 - r) := by
    change ∫ ω, (X ω - ρ) ^ 2 - ((1 - 2 * r) * (X ω - ρ) + r * (1 - r)) ∂P =
      variance X P - r * (1 - r)
    rw [integral_sub hsq_int haff_int,
      integral_add (hsub_int.const_mul (1 - 2 * r)) (integrable_const _),
      integral_const_mul, integral_sub hX₁ (integrable_const ρ), integral_const,
      variance_eq_integral hX.aemeasurable, hmean]
    simp
  have hd_zero_iff : (∫ ω, d ω ∂P = 0) ↔ d =ᵐ[P] 0 :=
    integral_eq_zero_iff_of_nonneg_ae hd_nonneg hd_int
  rw [← sub_eq_zero (a := variance X P), ← hd_integral, hd_zero_iff]
  constructor
  · intro hd0
    filter_upwards [hd0, hint] with ω hω ⟨k, hk⟩
    have hk_or : k = ⌊ρ⌋ ∨ k = ⌊ρ⌋ + 1 := by
      apply (sq_eq_affine_fract_iff k ρ).mp
      apply sub_eq_zero.mp
      simpa [d, r, hk] using hω
    rcases hk_or with rfl | rfl
    · exact Or.inl hk
    · exact Or.inr (by simpa using hk)
  · intro hae
    filter_upwards [hae] with ω hω
    change d ω = 0
    rcases hω with h₀ | h₁
    · simp only [d, r, h₀, Int.fract]
      ring
    · simp only [d, r, h₁, Int.fract]
      ring

/-- Equality characterization for minimum integer variance in terms of `∫ ω, X ω ∂P`. -/
theorem variance_eq_fract_mul_one_sub_iff {X : Ω → ℝ} (hX : MemLp X 2 P)
    (hint : ∀ᵐ ω ∂P, ∃ k : ℤ, X ω = k) :
    variance X P = Int.fract (∫ ω, X ω ∂P) * (1 - Int.fract (∫ ω, X ω ∂P)) ↔
      ∀ᵐ ω ∂P, X ω = (⌊∫ ω', X ω' ∂P⌋ : ℝ) ∨ X ω = (⌊∫ ω', X ω' ∂P⌋ : ℝ) + 1 :=
  variance_eq_fract_mul_one_sub_iff_of_integral_eq hX hint rfl

/-- Equality characterization for a `ℤ`-valued $L^2$ random variable `N : Ω → ℤ` with expectation
`ρ`. -/
theorem variance_intCast_eq_fract_mul_one_sub_iff {N : Ω → ℤ} {ρ : ℝ}
    (hN : MemLp (fun ω ↦ (N ω : ℝ)) 2 P) (hmean : ∫ ω, (N ω : ℝ) ∂P = ρ) :
    variance (fun ω ↦ (N ω : ℝ)) P = Int.fract ρ * (1 - Int.fract ρ) ↔
      ∀ᵐ ω ∂P, N ω = ⌊ρ⌋ ∨ N ω = ⌊ρ⌋ + 1 := by
  rw [variance_eq_fract_mul_one_sub_iff_of_integral_eq hN
    (Eventually.of_forall fun ω ↦ ⟨N ω, rfl⟩) hmean]
  refine eventually_congr (Eventually.of_forall fun ω ↦ ?_)
  constructor
  · rintro (h | h)
    · exact Or.inl ((Int.cast_inj (α := ℝ)).mp h)
    · refine Or.inr ((Int.cast_inj (α := ℝ)).mp ?_)
      push_cast
      exact h
  · rintro (h | h)
    · exact Or.inl (by simp [h])
    · exact Or.inr (by simp [h])

/-- Equality characterization for an `ℕ`-valued $L^2$ random variable `N : Ω → ℕ` with expectation
`ρ`. -/
theorem variance_natCast_eq_fract_mul_one_sub_iff {N : Ω → ℕ} {ρ : ℝ}
    (hN : MemLp (fun ω ↦ (N ω : ℝ)) 2 P) (hmean : ∫ ω, (N ω : ℝ) ∂P = ρ) :
    variance (fun ω ↦ (N ω : ℝ)) P = Int.fract ρ * (1 - Int.fract ρ) ↔
      ∀ᵐ ω ∂P, N ω = ⌊ρ⌋₊ ∨ N ω = ⌊ρ⌋₊ + 1 := by
  have hρ : 0 ≤ ρ := hmean ▸ integral_nonneg fun ω ↦ Nat.cast_nonneg (N ω)
  have hfloor : (⌊ρ⌋ : ℝ) = (⌊ρ⌋₊ : ℝ) := by
    exact_mod_cast (Int.natCast_floor_eq_floor hρ).symm
  rw [variance_eq_fract_mul_one_sub_iff_of_integral_eq hN
    (Eventually.of_forall fun ω ↦ ⟨(N ω : ℤ), by simp⟩) hmean]
  refine eventually_congr (Eventually.of_forall fun ω ↦ ?_)
  rw [hfloor]
  constructor
  · rintro (h | h)
    · exact Or.inl ((Nat.cast_inj (R := ℝ)).mp h)
    · refine Or.inr ((Nat.cast_inj (R := ℝ)).mp ?_)
      push_cast
      exact h
  · rintro (h | h)
    · exact Or.inl (by simp [h])
    · exact Or.inr (by simp [h])

end VarianceLowerBounds

/-! ### Internal two-atom discrete mixture helpers -/

section TwoAtomHelpers

private lemma isProbabilityMeasure_twoAtom {α : Type*} [MeasurableSpace α] (x y : α) {r : ℝ}
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    IsProbabilityMeasure (ENNReal.ofReal (1 - r) • Measure.dirac x +
      ENNReal.ofReal r • Measure.dirac y) := by
  refine ⟨?_⟩
  simp only [add_apply, smul_apply,
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hr₁) hr₀, sub_add_cancel, ENNReal.ofReal_one]

private lemma twoAtom_apply {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (x y : α) (r : ℝ) (s : Set α) :
    (ENNReal.ofReal (1 - r) • Measure.dirac x + ENNReal.ofReal r • Measure.dirac y) s =
      s.indicator (fun _ ↦ ENNReal.ofReal (1 - r)) x +
        s.indicator (fun _ ↦ ENNReal.ofReal r) y := by
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [Measure.dirac_apply' x MeasurableSet.of_discrete,
    Measure.dirac_apply' y MeasurableSet.of_discrete]
  congr 1
  · by_cases hx : x ∈ s <;> simp [hx]
  · by_cases hy : y ∈ s <;> simp [hy]

private lemma twoAtom_real_apply {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (x y : α) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (s : Set α) :
    (ENNReal.ofReal (1 - r) • Measure.dirac x + ENNReal.ofReal r • Measure.dirac y).real s =
      s.indicator (fun _ ↦ 1 - r) x + s.indicator (fun _ ↦ r) y := by
  rw [measureReal_def, twoAtom_apply, ENNReal.toReal_add]
  · congr 1
    · by_cases hx : x ∈ s <;> simp [hx, ENNReal.toReal_ofReal (sub_nonneg.mpr hr₁)]
    · by_cases hy : y ∈ s <;> simp [hy, ENNReal.toReal_ofReal hr₀]
  · by_cases hx : x ∈ s <;> simp [hx]
  · by_cases hy : y ∈ s <;> simp [hy]

private lemma twoAtom_singleton {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {x y : α} (hxy : x ≠ y) (r : ℝ) (z : α) [Decidable (z = x)] [Decidable (z = y)] :
    (ENNReal.ofReal (1 - r) • Measure.dirac x + ENNReal.ofReal r • Measure.dirac y) {z} =
      if z = x then ENNReal.ofReal (1 - r) else if z = y then ENNReal.ofReal r else 0 := by
  rw [twoAtom_apply]
  by_cases hzx : z = x
  · subst hzx
    simp [hxy.symm]
  · rw [ite_eq_right hzx]
    by_cases hzy : z = y
    · subst hzy
      simp [hxy]
    · simp [Ne.symm hzx, Ne.symm hzy, hzy]

private lemma lintegral_twoAtom {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (x y : α) (r : ℝ) (f : α → ℝ≥0∞) :
    ∫⁻ z, f z ∂(ENNReal.ofReal (1 - r) • Measure.dirac x +
      ENNReal.ofReal r • Measure.dirac y) =
      ENNReal.ofReal (1 - r) * f x + ENNReal.ofReal r * f y := by
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac, smul_eq_mul, smul_eq_mul]

private lemma memLp_twoAtom {α E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [NormedAddCommGroup E] (x y : α) (r : ℝ) (f : α → E) (p : ℝ≥0∞) :
    MemLp f p (ENNReal.ofReal (1 - r) • Measure.dirac x +
      ENNReal.ofReal r • Measure.dirac y) :=
  ((memLp_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((memLp_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

private lemma integral_twoAtom {α E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (x y : α) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (f : α → E) :
    ∫ z, f z ∂(ENNReal.ofReal (1 - r) • Measure.dirac x +
      ENNReal.ofReal r • Measure.dirac y) =
      (1 - r) • f x + r • f y := by
  have hx : Integrable f (ENNReal.ofReal (1 - r) • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hy : Integrable f (ENNReal.ofReal r • Measure.dirac y) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure hx hy, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (sub_nonneg.mpr hr₁),
    ENNReal.toReal_ofReal hr₀]

private lemma eq_twoAtom_of_ae_or {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {x y : α} (hxy : x ≠ y) {r : ℝ}
    (hae : ∀ᵐ z ∂ν, z = x ∨ z = y) {g : α → ℝ} (hgy : g y = g x + 1)
    (hg_mean : ∫ z, g z ∂ν = g x + r) :
    ν = ENNReal.ofReal (1 - r) • Measure.dirac x + ENNReal.ofReal r • Measure.dirac y := by
  have hcompl : ν ({x, y} : Set α)ᶜ = 0 := by
    rw [ae_iff] at hae
    convert hae using 2
    ext z
    simp [not_or]
  have hdecomp : ν = ν {x} • Measure.dirac x + ν {y} • Measure.dirac y := by
    ext s
    have hdiff : ν (s \ {x, y}) = 0 :=
      measure_mono_null (fun z hz ↦ hz.2) hcompl
    have hinter_union : s ∩ ({x, y} : Set α) = (s ∩ {x}) ∪ (s ∩ {y}) := by
      ext z
      simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_union]
      tauto
    have hdisj : Disjoint (s ∩ {x}) (s ∩ {y}) := by
      rw [Set.disjoint_iff]
      rintro z ⟨⟨_, rfl⟩, ⟨_, hzy⟩⟩
      exact hxy (by simpa using hzy)
    have hsingleton_inter (a : α) : ν (s ∩ {a}) = ν {a} * Measure.dirac a s := by
      by_cases ha : a ∈ s
      · have hset : s ∩ {a} = {a} := by ext z; simp [ha]
        rw [hset, Measure.dirac_apply_of_mem ha, mul_one]
      · have hset : s ∩ {a} = ∅ := by ext z; simp [ha]
        rw [hset, measure_empty, Measure.dirac_apply' a MeasurableSet.of_discrete,
          Set.indicator_of_notMem ha, mul_zero]
    calc
      ν s = ν (s ∩ {x, y}) + ν (s \ {x, y}) :=
        (measure_inter_add_sdiff s MeasurableSet.of_discrete).symm
      _ = ν ((s ∩ {x}) ∪ (s ∩ {y})) := by rw [hdiff, add_zero, hinter_union]
      _ = ν (s ∩ {x}) + ν (s ∩ {y}) := measure_union hdisj MeasurableSet.of_discrete
      _ = (ν {x} • Measure.dirac x + ν {y} • Measure.dirac y) s := by
        simp [hsingleton_inter]
  have hx_ne_top : ν {x} ≠ ⊤ := measure_ne_top ν {x}
  have hy_ne_top : ν {y} ≠ ⊤ := measure_ne_top ν {y}
  have hsum_one : ν.real {x} + ν.real {y} = 1 := by
    have huniv : ν univ = 1 := measure_univ
    rw [hdecomp] at huniv
    simp only [add_apply, smul_apply,
      Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one] at huniv
    have hreal := congrArg ENNReal.toReal huniv
    rwa [ENNReal.toReal_add hx_ne_top hy_ne_top, ENNReal.toReal_one] at hreal
  have hmean_eval : ∫ z, g z ∂ν = ν.real {x} * g x + ν.real {y} * g y := by
    have hx_int : Integrable g (ν {x} • Measure.dirac x) :=
      (integrable_dirac (by simp)).smul_measure hx_ne_top
    have hy_int : Integrable g (ν {y} • Measure.dirac y) :=
      (integrable_dirac (by simp)).smul_measure hy_ne_top
    conv_lhs => rw [hdecomp]
    rw [integral_add_measure hx_int hy_int, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    rfl
  have hy_eq : ν.real {y} = r := by
    rw [hmean_eval, hgy] at hg_mean
    have hlin : (ν.real {x} + ν.real {y}) * g x + ν.real {y} = g x + r := by
      linarith [hg_mean]
    rw [hsum_one, one_mul] at hlin
    linarith
  have hx_eq : ν.real {x} = 1 - r := by linarith
  have hx_enn : ν {x} = ENNReal.ofReal (1 - r) := by
    rw [← hx_eq, measureReal_def, ENNReal.ofReal_toReal hx_ne_top]
  have hy_enn : ν {y} = ENNReal.ofReal r := by
    rw [← hy_eq, measureReal_def, ENNReal.ofReal_toReal hy_ne_top]
  rw [hdecomp, hx_enn, hy_enn]

private lemma measurable_twoAtom_comp {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {q : ℝ → α} (hq : Measurable q) (addOne : α → α) :
    Measurable fun ρ : ℝ ↦
      ENNReal.ofReal (1 - Int.fract ρ) • Measure.dirac (q ρ) +
        ENNReal.ofReal (Int.fract ρ) • Measure.dirac (addOne (q ρ)) := by
  refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hdirac₁ : Measurable fun ρ : ℝ ↦ Measure.dirac (q ρ) s :=
    (Measurable.of_discrete (f := fun a : α ↦ Measure.dirac a s)).comp hq
  have hdirac₂ : Measurable fun ρ : ℝ ↦ Measure.dirac (addOne (q ρ)) s :=
    (Measurable.of_discrete (f := fun a : α ↦ Measure.dirac (addOne a) s)).comp hq
  exact ((ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_fract)).mul hdirac₁).add
    ((ENNReal.measurable_ofReal.comp measurable_fract).mul hdirac₂)

end TwoAtomHelpers

/-! ### Canonical shifted-Bernoulli probability measures and kernels on `ℤ` -/

section ShiftedBernoulliInt

/-- The canonical **shifted-Bernoulli probability measure on `ℤ`** with real expectation `ρ : ℝ`,
placing mass `1 - Int.fract ρ` at `⌊ρ⌋` and mass `Int.fract ρ` at `⌊ρ⌋ + 1`. -/
noncomputable def shiftedBernoulliIntMeasure (ρ : ℝ) : Measure ℤ :=
  ENNReal.ofReal (1 - Int.fract ρ) • Measure.dirac ⌊ρ⌋ +
    ENNReal.ofReal (Int.fract ρ) • Measure.dirac (⌊ρ⌋ + 1)

lemma shiftedBernoulliIntMeasure_def (ρ : ℝ) :
    shiftedBernoulliIntMeasure ρ =
      ENNReal.ofReal (1 - Int.fract ρ) • Measure.dirac ⌊ρ⌋ +
        ENNReal.ofReal (Int.fract ρ) • Measure.dirac (⌊ρ⌋ + 1) := rfl

@[simp, grind =]
lemma shiftedBernoulliIntMeasure_intCast (k : ℤ) :
    shiftedBernoulliIntMeasure (k : ℝ) = Measure.dirac k := by
  simp [shiftedBernoulliIntMeasure]

/-- For every `ρ : ℝ`, `shiftedBernoulliIntMeasure ρ` is a probability measure on `ℤ`. -/
instance instIsProbabilityMeasureShiftedBernoulliIntMeasure (ρ : ℝ) :
    IsProbabilityMeasure (shiftedBernoulliIntMeasure ρ) :=
  isProbabilityMeasure_twoAtom ⌊ρ⌋ (⌊ρ⌋ + 1) (Int.fract_nonneg ρ) (Int.fract_lt_one ρ).le

lemma shiftedBernoulliIntMeasure_apply (ρ : ℝ) (s : Set ℤ) :
    shiftedBernoulliIntMeasure ρ s =
      s.indicator (fun _ ↦ ENNReal.ofReal (1 - Int.fract ρ)) ⌊ρ⌋ +
        s.indicator (fun _ ↦ ENNReal.ofReal (Int.fract ρ)) (⌊ρ⌋ + 1) :=
  twoAtom_apply ⌊ρ⌋ (⌊ρ⌋ + 1) (Int.fract ρ) s

lemma shiftedBernoulliIntMeasure_real_apply (ρ : ℝ) (s : Set ℤ) :
    (shiftedBernoulliIntMeasure ρ).real s =
      s.indicator (fun _ ↦ 1 - Int.fract ρ) ⌊ρ⌋ +
        s.indicator (fun _ ↦ Int.fract ρ) (⌊ρ⌋ + 1) :=
  twoAtom_real_apply ⌊ρ⌋ (⌊ρ⌋ + 1) (Int.fract_nonneg ρ) (Int.fract_lt_one ρ).le s

lemma shiftedBernoulliIntMeasure_singleton (ρ : ℝ) (k : ℤ) :
    shiftedBernoulliIntMeasure ρ {k} =
      if k = ⌊ρ⌋ then ENNReal.ofReal (1 - Int.fract ρ)
      else if k = ⌊ρ⌋ + 1 then ENNReal.ofReal (Int.fract ρ) else 0 :=
  twoAtom_singleton (by omega) (Int.fract ρ) k

@[simp, grind =]
lemma shiftedBernoulliIntMeasure_singleton_floor (ρ : ℝ) :
    shiftedBernoulliIntMeasure ρ {⌊ρ⌋} = ENNReal.ofReal (1 - Int.fract ρ) := by
  simp [shiftedBernoulliIntMeasure_singleton]

@[simp, grind =]
lemma shiftedBernoulliIntMeasure_singleton_floor_add_one (ρ : ℝ) :
    shiftedBernoulliIntMeasure ρ {⌊ρ⌋ + 1} = ENNReal.ofReal (Int.fract ρ) := by
  rw [shiftedBernoulliIntMeasure_singleton]
  have hne : ⌊ρ⌋ + 1 ≠ ⌊ρ⌋ := by omega
  simp [hne]

lemma shiftedBernoulliIntMeasure_singleton_of_ne (ρ : ℝ) {k : ℤ}
    (h₀ : k ≠ ⌊ρ⌋) (h₁ : k ≠ ⌊ρ⌋ + 1) :
    shiftedBernoulliIntMeasure ρ {k} = 0 := by
  simp [shiftedBernoulliIntMeasure_singleton, h₀, h₁]

lemma shiftedBernoulliIntMeasure_real_singleton (ρ : ℝ) (k : ℤ) :
    (shiftedBernoulliIntMeasure ρ).real {k} =
      if k = ⌊ρ⌋ then 1 - Int.fract ρ
      else if k = ⌊ρ⌋ + 1 then Int.fract ρ else 0 := by
  rw [measureReal_def, shiftedBernoulliIntMeasure_singleton]
  split_ifs
  · exact ENNReal.toReal_ofReal (sub_nonneg.mpr (Int.fract_lt_one ρ).le)
  · exact ENNReal.toReal_ofReal (Int.fract_nonneg ρ)
  · exact ENNReal.toReal_zero

@[simp, grind =]
lemma shiftedBernoulliIntMeasure_real_singleton_floor (ρ : ℝ) :
    (shiftedBernoulliIntMeasure ρ).real {⌊ρ⌋} = 1 - Int.fract ρ := by
  simp [shiftedBernoulliIntMeasure_real_singleton]

@[simp, grind =]
lemma shiftedBernoulliIntMeasure_real_singleton_floor_add_one (ρ : ℝ) :
    (shiftedBernoulliIntMeasure ρ).real {⌊ρ⌋ + 1} = Int.fract ρ := by
  rw [shiftedBernoulliIntMeasure_real_singleton]
  have hne : ⌊ρ⌋ + 1 ≠ ⌊ρ⌋ := by omega
  simp [hne]

@[simp, grind =]
lemma lintegral_shiftedBernoulliIntMeasure (ρ : ℝ) (f : ℤ → ℝ≥0∞) :
    ∫⁻ k, f k ∂shiftedBernoulliIntMeasure ρ =
      ENNReal.ofReal (1 - Int.fract ρ) * f ⌊ρ⌋ +
        ENNReal.ofReal (Int.fract ρ) * f (⌊ρ⌋ + 1) :=
  lintegral_twoAtom ⌊ρ⌋ (⌊ρ⌋ + 1) (Int.fract ρ) f

/-- Every function `f : ℤ → E` into a normed group belongs to `L^p(shiftedBernoulliIntMeasure ρ)`
for all `p : ℝ≥0∞`. -/
theorem memLp_shiftedBernoulliIntMeasure {E : Type*} [NormedAddCommGroup E]
    (ρ : ℝ) (f : ℤ → E) (p : ℝ≥0∞) :
    MemLp f p (shiftedBernoulliIntMeasure ρ) :=
  memLp_twoAtom ⌊ρ⌋ (⌊ρ⌋ + 1) (Int.fract ρ) f p

/-- The canonical real cast `k ↦ (k : ℝ)` belongs to `L^p(shiftedBernoulliIntMeasure ρ)` for all
`p : ℝ≥0∞`. -/
theorem memLp_intCast_shiftedBernoulliIntMeasure (ρ : ℝ) (p : ℝ≥0∞) :
    MemLp (fun k : ℤ ↦ (k : ℝ)) p (shiftedBernoulliIntMeasure ρ) :=
  memLp_shiftedBernoulliIntMeasure ρ _ p

theorem integrable_shiftedBernoulliIntMeasure {E : Type*} [NormedAddCommGroup E]
    (ρ : ℝ) (f : ℤ → E) :
    Integrable f (shiftedBernoulliIntMeasure ρ) :=
  (memLp_shiftedBernoulliIntMeasure ρ f 1).integrable le_rfl

@[simp, grind =]
lemma integral_shiftedBernoulliIntMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (ρ : ℝ) (f : ℤ → E) :
    ∫ k, f k ∂shiftedBernoulliIntMeasure ρ =
      (1 - Int.fract ρ) • f ⌊ρ⌋ + Int.fract ρ • f (⌊ρ⌋ + 1) :=
  integral_twoAtom ⌊ρ⌋ (⌊ρ⌋ + 1) (Int.fract_nonneg ρ) (Int.fract_lt_one ρ).le f

/-- The expectation of `shiftedBernoulliIntMeasure ρ` is `ρ` for every `ρ : ℝ`. -/
theorem integral_intCast_shiftedBernoulliIntMeasure (ρ : ℝ) :
    ∫ k : ℤ, (k : ℝ) ∂shiftedBernoulliIntMeasure ρ = ρ := by
  rw [integral_shiftedBernoulliIntMeasure]
  simp only [smul_eq_mul, Int.cast_add, Int.cast_one, Int.fract]
  ring

/-- Summability of the singleton-weighted expectation series for `shiftedBernoulliIntMeasure ρ`. -/
theorem summable_real_singleton_mul_shiftedBernoulliIntMeasure (ρ : ℝ) :
    Summable fun k : ℤ ↦ (shiftedBernoulliIntMeasure ρ).real {k} * (k : ℝ) := by
  refine summable_of_ne_finset_zero (s := {⌊ρ⌋, ⌊ρ⌋ + 1}) fun k hk ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  rw [measureReal_def, shiftedBernoulliIntMeasure_singleton_of_ne ρ hk.1 hk.2,
    ENNReal.toReal_zero, zero_mul]

/-- The singleton-weighted `tsum` first moment of `shiftedBernoulliIntMeasure ρ` equals `ρ`. -/
theorem tsum_real_singleton_mul_shiftedBernoulliIntMeasure (ρ : ℝ) :
    (∑' k : ℤ, (shiftedBernoulliIntMeasure ρ).real {k} * (k : ℝ)) = ρ := by
  rw [tsum_eq_sum (s := {⌊ρ⌋, ⌊ρ⌋ + 1}) fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [measureReal_def, shiftedBernoulliIntMeasure_singleton_of_ne ρ hk.1 hk.2,
      ENNReal.toReal_zero, zero_mul]]
  have hne : ⌊ρ⌋ ≠ ⌊ρ⌋ + 1 := by omega
  rw [Finset.sum_pair hne, shiftedBernoulliIntMeasure_real_singleton_floor,
    shiftedBernoulliIntMeasure_real_singleton_floor_add_one]
  simp only [Int.cast_add, Int.cast_one, Int.fract]
  ring

/-- Exact second raw moment of `shiftedBernoulliIntMeasure ρ`. -/
theorem integral_sq_intCast_shiftedBernoulliIntMeasure (ρ : ℝ) :
    ∫ k : ℤ, (k : ℝ) ^ 2 ∂shiftedBernoulliIntMeasure ρ =
      ρ ^ 2 + Int.fract ρ * (1 - Int.fract ρ) := by
  rw [integral_shiftedBernoulliIntMeasure]
  simp only [smul_eq_mul, Int.cast_add, Int.cast_one, Int.fract]
  ring

/-- The variance of `shiftedBernoulliIntMeasure ρ` attains the minimum integer variance
`Int.fract ρ * (1 - Int.fract ρ)` for every `ρ : ℝ`. -/
@[simp, grind =]
theorem variance_intCast_shiftedBernoulliIntMeasure (ρ : ℝ) :
    variance (fun k : ℤ ↦ (k : ℝ)) (shiftedBernoulliIntMeasure ρ) =
      Int.fract ρ * (1 - Int.fract ρ) := by
  rw [variance_eq_sub (memLp_intCast_shiftedBernoulliIntMeasure ρ 2)]
  change (∫ k : ℤ, (k : ℝ) ^ 2 ∂shiftedBernoulliIntMeasure ρ) -
      (∫ k : ℤ, (k : ℝ) ∂shiftedBernoulliIntMeasure ρ) ^ 2 =
    Int.fract ρ * (1 - Int.fract ρ)
  rw [integral_sq_intCast_shiftedBernoulliIntMeasure, integral_intCast_shiftedBernoulliIntMeasure]
  ring

@[simp, grind =]
theorem evariance_intCast_shiftedBernoulliIntMeasure (ρ : ℝ) :
    evariance (fun k : ℤ ↦ (k : ℝ)) (shiftedBernoulliIntMeasure ρ) =
      ENNReal.ofReal (Int.fract ρ * (1 - Int.fract ρ)) := by
  rw [← ofReal_variance (memLp_intCast_shiftedBernoulliIntMeasure ρ 2),
    variance_intCast_shiftedBernoulliIntMeasure]

/-- **Law uniqueness of minimum-variance `ℤ`-valued random variables**: a `ℤ`-valued $L^2$ random
variable `N : Ω → ℤ` with expectation `ρ` achieves minimum variance
`Int.fract ρ * (1 - Int.fract ρ)` if and only if its pushforward law `P.map N` equals
`shiftedBernoulliIntMeasure ρ`. -/
theorem variance_intCast_eq_fract_mul_one_sub_iff_map_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → ℤ} {ρ : ℝ}
    (hN : MemLp (fun ω ↦ (N ω : ℝ)) 2 P) (hmean : ∫ ω, (N ω : ℝ) ∂P = ρ) :
    variance (fun ω ↦ (N ω : ℝ)) P = Int.fract ρ * (1 - Int.fract ρ) ↔
      P.map N = shiftedBernoulliIntMeasure ρ := by
  have hN_meas : AEMeasurable N P := by
    simpa [Function.comp_def] using Int.measurable_floor.comp_aemeasurable hN.aemeasurable
  constructor
  · intro hvar
    have hae : ∀ᵐ ω ∂P, N ω = ⌊ρ⌋ ∨ N ω = ⌊ρ⌋ + 1 :=
      (variance_intCast_eq_fract_mul_one_sub_iff hN hmean).mp hvar
    let ν : Measure ℤ := P.map N
    have : IsProbabilityMeasure ν :=
      ⟨by rw [Measure.map_apply_of_aemeasurable hN_meas MeasurableSet.univ]; simp⟩
    have hae_ν : ∀ᵐ k ∂ν, k = ⌊ρ⌋ ∨ k = ⌊ρ⌋ + 1 :=
      (ae_map_iff hN_meas MeasurableSet.of_discrete).mpr hae
    have hg_mean : ∫ k : ℤ, (k : ℝ) ∂ν = (⌊ρ⌋ : ℝ) + Int.fract ρ := by
      rw [integral_map hN_meas Measurable.of_discrete.aestronglyMeasurable, hmean,
        Int.floor_add_fract]
    exact eq_twoAtom_of_ae_or (by omega) hae_ν (by push_cast; ring) hg_mean
  · intro hmap
    have hev : evariance (fun ω ↦ (N ω : ℝ)) P =
        evariance (fun k : ℤ ↦ (k : ℝ)) (P.map N) := by
      rw [evariance, evariance,
        integral_map hN_meas Measurable.of_discrete.aestronglyMeasurable,
        lintegral_map' Measurable.of_discrete.aemeasurable hN_meas]
    rw [variance, hev, hmap, evariance_intCast_shiftedBernoulliIntMeasure,
      ENNReal.toReal_ofReal (fract_mul_one_sub_fract_nonneg ρ)]

/-- The map `ρ ↦ shiftedBernoulliIntMeasure ρ` is Borel measurable from `ℝ` to `Measure ℤ`. -/
theorem measurable_shiftedBernoulliIntMeasure : Measurable shiftedBernoulliIntMeasure :=
  measurable_twoAtom_comp Int.measurable_floor (· + 1)

/-- The **shifted-Bernoulli Markov kernel on `ℤ`** associated with a measurable real expectation
function `f : α → ℝ`. -/
noncomputable def shiftedBernoulliIntKernel {α : Type*} [MeasurableSpace α]
    (f : α → ℝ) (hf : Measurable f) : Kernel α ℤ where
  toFun a := shiftedBernoulliIntMeasure (f a)
  measurable' := measurable_shiftedBernoulliIntMeasure.comp hf

lemma shiftedBernoulliIntKernel_def {α : Type*} [MeasurableSpace α]
    (f : α → ℝ) (hf : Measurable f) :
    (shiftedBernoulliIntKernel f hf : α → Measure ℤ) =
      fun a ↦ shiftedBernoulliIntMeasure (f a) := rfl

@[simp, grind =]
lemma shiftedBernoulliIntKernel_apply {α : Type*} [MeasurableSpace α]
    (f : α → ℝ) (hf : Measurable f) (a : α) :
    shiftedBernoulliIntKernel f hf a = shiftedBernoulliIntMeasure (f a) := rfl

/-- `shiftedBernoulliIntKernel f hf` is a Markov kernel. -/
instance instIsMarkovKernelShiftedBernoulliIntKernel {α : Type*} [MeasurableSpace α]
    (f : α → ℝ) (hf : Measurable f) :
    IsMarkovKernel (shiftedBernoulliIntKernel f hf) :=
  ⟨fun a ↦ by rw [shiftedBernoulliIntKernel_apply]; infer_instance⟩

end ShiftedBernoulliInt

/-! ### Canonical shifted-Bernoulli probability measures and kernels on `ℕ` -/

section ShiftedBernoulliNat

/-- The canonical **shifted-Bernoulli probability measure on `ℕ`**, placing mass
`1 - Int.fract ρ` at `⌊ρ⌋₊` and mass `Int.fract ρ` at `⌊ρ⌋₊ + 1`. For `0 ≤ ρ`, its expectation is
`ρ` and its variance is `Int.fract ρ * (1 - Int.fract ρ)`. -/
noncomputable def shiftedBernoulliNatMeasure (ρ : ℝ) : Measure ℕ :=
  ENNReal.ofReal (1 - Int.fract ρ) • Measure.dirac ⌊ρ⌋₊ +
    ENNReal.ofReal (Int.fract ρ) • Measure.dirac (⌊ρ⌋₊ + 1)

lemma shiftedBernoulliNatMeasure_def (ρ : ℝ) :
    shiftedBernoulliNatMeasure ρ =
      ENNReal.ofReal (1 - Int.fract ρ) • Measure.dirac ⌊ρ⌋₊ +
        ENNReal.ofReal (Int.fract ρ) • Measure.dirac (⌊ρ⌋₊ + 1) := rfl

@[simp, grind =]
lemma shiftedBernoulliNatMeasure_natCast (n : ℕ) :
    shiftedBernoulliNatMeasure (n : ℝ) = Measure.dirac n := by
  have hfract : Int.fract (n : ℝ) = 0 := by simp
  simp [shiftedBernoulliNatMeasure, hfract]

@[simp]
lemma shiftedBernoulliNatMeasure_zero :
    shiftedBernoulliNatMeasure 0 = Measure.dirac 0 := by
  simpa using shiftedBernoulliNatMeasure_natCast 0

/-- For `0 ≤ ρ`, pushing `shiftedBernoulliNatMeasure ρ` forward along `Nat.cast : ℕ → ℤ` yields
`shiftedBernoulliIntMeasure ρ`. -/
theorem map_intCast_shiftedBernoulliNatMeasure {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (shiftedBernoulliNatMeasure ρ).map (Nat.cast : ℕ → ℤ) = shiftedBernoulliIntMeasure ρ := by
  have hfloor : (⌊ρ⌋₊ : ℤ) = ⌊ρ⌋ := Int.natCast_floor_eq_floor hρ
  rw [shiftedBernoulliNatMeasure_def, Measure.map_add _ _ Measurable.of_discrete,
    Measure.map_smul, Measure.map_smul, Measure.map_dirac' Measurable.of_discrete,
    Measure.map_dirac' Measurable.of_discrete, Nat.cast_add, Nat.cast_one, hfloor,
    shiftedBernoulliIntMeasure_def]
  all_goals exact Measurable.of_discrete.aemeasurable

/-- For every `ρ : ℝ`, `shiftedBernoulliNatMeasure ρ` is a probability measure on `ℕ`. -/
instance instIsProbabilityMeasureShiftedBernoulliNatMeasure (ρ : ℝ) :
    IsProbabilityMeasure (shiftedBernoulliNatMeasure ρ) :=
  isProbabilityMeasure_twoAtom ⌊ρ⌋₊ (⌊ρ⌋₊ + 1) (Int.fract_nonneg ρ) (Int.fract_lt_one ρ).le

lemma shiftedBernoulliNatMeasure_apply (ρ : ℝ) (s : Set ℕ) :
    shiftedBernoulliNatMeasure ρ s =
      s.indicator (fun _ ↦ ENNReal.ofReal (1 - Int.fract ρ)) ⌊ρ⌋₊ +
        s.indicator (fun _ ↦ ENNReal.ofReal (Int.fract ρ)) (⌊ρ⌋₊ + 1) :=
  twoAtom_apply ⌊ρ⌋₊ (⌊ρ⌋₊ + 1) (Int.fract ρ) s

lemma shiftedBernoulliNatMeasure_real_apply (ρ : ℝ) (s : Set ℕ) :
    (shiftedBernoulliNatMeasure ρ).real s =
      s.indicator (fun _ ↦ 1 - Int.fract ρ) ⌊ρ⌋₊ +
        s.indicator (fun _ ↦ Int.fract ρ) (⌊ρ⌋₊ + 1) :=
  twoAtom_real_apply ⌊ρ⌋₊ (⌊ρ⌋₊ + 1) (Int.fract_nonneg ρ) (Int.fract_lt_one ρ).le s

lemma shiftedBernoulliNatMeasure_singleton (ρ : ℝ) (n : ℕ) :
    shiftedBernoulliNatMeasure ρ {n} =
      if n = ⌊ρ⌋₊ then ENNReal.ofReal (1 - Int.fract ρ)
      else if n = ⌊ρ⌋₊ + 1 then ENNReal.ofReal (Int.fract ρ) else 0 :=
  twoAtom_singleton (by omega) (Int.fract ρ) n

@[simp, grind =]
lemma shiftedBernoulliNatMeasure_singleton_floor (ρ : ℝ) :
    shiftedBernoulliNatMeasure ρ {⌊ρ⌋₊} = ENNReal.ofReal (1 - Int.fract ρ) := by
  simp [shiftedBernoulliNatMeasure_singleton]

@[simp, grind =]
lemma shiftedBernoulliNatMeasure_singleton_floor_add_one (ρ : ℝ) :
    shiftedBernoulliNatMeasure ρ {⌊ρ⌋₊ + 1} = ENNReal.ofReal (Int.fract ρ) := by
  rw [shiftedBernoulliNatMeasure_singleton]
  simp

lemma shiftedBernoulliNatMeasure_singleton_of_ne (ρ : ℝ) {n : ℕ}
    (h₀ : n ≠ ⌊ρ⌋₊) (h₁ : n ≠ ⌊ρ⌋₊ + 1) :
    shiftedBernoulliNatMeasure ρ {n} = 0 := by
  simp [shiftedBernoulliNatMeasure_singleton, h₀, h₁]

lemma shiftedBernoulliNatMeasure_real_singleton (ρ : ℝ) (n : ℕ) :
    (shiftedBernoulliNatMeasure ρ).real {n} =
      if n = ⌊ρ⌋₊ then 1 - Int.fract ρ
      else if n = ⌊ρ⌋₊ + 1 then Int.fract ρ else 0 := by
  rw [measureReal_def, shiftedBernoulliNatMeasure_singleton]
  split_ifs
  · exact ENNReal.toReal_ofReal (sub_nonneg.mpr (Int.fract_lt_one ρ).le)
  · exact ENNReal.toReal_ofReal (Int.fract_nonneg ρ)
  · exact ENNReal.toReal_zero

@[simp, grind =]
lemma shiftedBernoulliNatMeasure_real_singleton_floor (ρ : ℝ) :
    (shiftedBernoulliNatMeasure ρ).real {⌊ρ⌋₊} = 1 - Int.fract ρ := by
  simp [shiftedBernoulliNatMeasure_real_singleton]

@[simp, grind =]
lemma shiftedBernoulliNatMeasure_real_singleton_floor_add_one (ρ : ℝ) :
    (shiftedBernoulliNatMeasure ρ).real {⌊ρ⌋₊ + 1} = Int.fract ρ := by
  rw [shiftedBernoulliNatMeasure_real_singleton]
  simp

@[simp, grind =]
lemma lintegral_shiftedBernoulliNatMeasure (ρ : ℝ) (f : ℕ → ℝ≥0∞) :
    ∫⁻ n, f n ∂shiftedBernoulliNatMeasure ρ =
      ENNReal.ofReal (1 - Int.fract ρ) * f ⌊ρ⌋₊ +
        ENNReal.ofReal (Int.fract ρ) * f (⌊ρ⌋₊ + 1) :=
  lintegral_twoAtom ⌊ρ⌋₊ (⌊ρ⌋₊ + 1) (Int.fract ρ) f

/-- Exponential / probability-generating moment formula for `shiftedBernoulliNatMeasure ρ` in
`ℝ≥0∞`. -/
theorem lintegral_pow_shiftedBernoulliNatMeasure (ρ : ℝ) (b : ℝ≥0∞) :
    ∫⁻ n : ℕ, b ^ n ∂shiftedBernoulliNatMeasure ρ =
      ENNReal.ofReal (1 - Int.fract ρ) * b ^ ⌊ρ⌋₊ +
        ENNReal.ofReal (Int.fract ρ) * b ^ (⌊ρ⌋₊ + 1) :=
  lintegral_shiftedBernoulliNatMeasure ρ (fun n ↦ b ^ n)

/-- Every function `f : ℕ → E` into a normed group belongs to `L^p(shiftedBernoulliNatMeasure ρ)`
for all `p : ℝ≥0∞` (in particular for all `p ≠ ⊤`). -/
theorem memLp_shiftedBernoulliNatMeasure {E : Type*} [NormedAddCommGroup E]
    (ρ : ℝ) (f : ℕ → E) (p : ℝ≥0∞) :
    MemLp f p (shiftedBernoulliNatMeasure ρ) :=
  memLp_twoAtom ⌊ρ⌋₊ (⌊ρ⌋₊ + 1) (Int.fract ρ) f p

/-- The canonical real cast `n ↦ (n : ℝ)` belongs to `L^p(shiftedBernoulliNatMeasure ρ)` for all
`p : ℝ≥0∞` (including all `p ≠ ⊤`). -/
theorem memLp_natCast_shiftedBernoulliNatMeasure (ρ : ℝ) (p : ℝ≥0∞) :
    MemLp (fun n : ℕ ↦ (n : ℝ)) p (shiftedBernoulliNatMeasure ρ) :=
  memLp_shiftedBernoulliNatMeasure ρ _ p

theorem integrable_shiftedBernoulliNatMeasure {E : Type*} [NormedAddCommGroup E]
    (ρ : ℝ) (f : ℕ → E) :
    Integrable f (shiftedBernoulliNatMeasure ρ) :=
  (memLp_shiftedBernoulliNatMeasure ρ f 1).integrable le_rfl

@[simp, grind =]
lemma integral_shiftedBernoulliNatMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (ρ : ℝ) (f : ℕ → E) :
    ∫ n, f n ∂shiftedBernoulliNatMeasure ρ =
      (1 - Int.fract ρ) • f ⌊ρ⌋₊ + Int.fract ρ • f (⌊ρ⌋₊ + 1) :=
  integral_twoAtom ⌊ρ⌋₊ (⌊ρ⌋₊ + 1) (Int.fract_nonneg ρ) (Int.fract_lt_one ρ).le f

/-- Real power / probability-generating moment formula for `shiftedBernoulliNatMeasure ρ`. -/
theorem integral_pow_shiftedBernoulliNatMeasure (ρ : ℝ) (b : ℝ) :
    ∫ n : ℕ, b ^ n ∂shiftedBernoulliNatMeasure ρ =
      (1 - Int.fract ρ) * b ^ ⌊ρ⌋₊ + Int.fract ρ * b ^ (⌊ρ⌋₊ + 1) := by
  simp [integral_shiftedBernoulliNatMeasure]

private lemma natFloor_add_fract_of_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (⌊ρ⌋₊ : ℝ) + Int.fract ρ = ρ := by
  have hfloor : (⌊ρ⌋₊ : ℝ) = (⌊ρ⌋ : ℝ) := by
    exact_mod_cast Int.natCast_floor_eq_floor hρ
  rw [hfloor, Int.floor_add_fract]

/-- For `0 ≤ ρ`, the Bochner expectation of `shiftedBernoulliNatMeasure ρ` equals `ρ`. -/
theorem integral_natCast_shiftedBernoulliNatMeasure {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫ n : ℕ, (n : ℝ) ∂shiftedBernoulliNatMeasure ρ = ρ := by
  rw [integral_shiftedBernoulliNatMeasure]
  simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one]
  linarith [natFloor_add_fract_of_nonneg hρ]

/-- For `0 ≤ ρ`, the Lebesgue first moment of `shiftedBernoulliNatMeasure ρ` equals
`ENNReal.ofReal ρ`. -/
theorem lintegral_natCast_shiftedBernoulliNatMeasure {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂shiftedBernoulliNatMeasure ρ = ENNReal.ofReal ρ := by
  rw [lintegral_shiftedBernoulliNatMeasure]
  have h0 : 0 ≤ 1 - Int.fract ρ := sub_nonneg.mpr (Int.fract_lt_one ρ).le
  have h1 : 0 ≤ Int.fract ρ := Int.fract_nonneg ρ
  have hn0 : (⌊ρ⌋₊ : ℝ≥0∞) = ENNReal.ofReal (⌊ρ⌋₊ : ℝ) :=
    (ENNReal.ofReal_natCast ⌊ρ⌋₊).symm
  have hn1 : ((⌊ρ⌋₊ + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((⌊ρ⌋₊ + 1 : ℕ) : ℝ) :=
    (ENNReal.ofReal_natCast (⌊ρ⌋₊ + 1)).symm
  rw [hn0, hn1, ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul h1,
    ← ENNReal.ofReal_add (mul_nonneg h0 (Nat.cast_nonneg _)) (mul_nonneg h1 (Nat.cast_nonneg _))]
  congr 1
  push_cast
  linarith [natFloor_add_fract_of_nonneg hρ]

/-- Summability of the singleton-weighted expectation series for `shiftedBernoulliNatMeasure ρ`. -/
theorem summable_real_singleton_mul_shiftedBernoulliNatMeasure (ρ : ℝ) :
    Summable fun n : ℕ ↦ (shiftedBernoulliNatMeasure ρ).real {n} * (n : ℝ) := by
  refine summable_of_ne_finset_zero (s := {⌊ρ⌋₊, ⌊ρ⌋₊ + 1}) fun n hn ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  rw [measureReal_def, shiftedBernoulliNatMeasure_singleton_of_ne ρ hn.1 hn.2,
    ENNReal.toReal_zero, zero_mul]

/-- For `0 ≤ ρ`, the singleton-weighted `tsum` expectation of `shiftedBernoulliNatMeasure ρ` equals
`ρ`. -/
theorem tsum_real_singleton_mul_shiftedBernoulliNatMeasure {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∑' n : ℕ, (shiftedBernoulliNatMeasure ρ).real {n} * (n : ℝ)) = ρ := by
  rw [tsum_eq_sum (s := {⌊ρ⌋₊, ⌊ρ⌋₊ + 1}) fun n hn ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [measureReal_def, shiftedBernoulliNatMeasure_singleton_of_ne ρ hn.1 hn.2,
      ENNReal.toReal_zero, zero_mul]]
  have hne : ⌊ρ⌋₊ ≠ ⌊ρ⌋₊ + 1 := by omega
  rw [Finset.sum_pair hne, shiftedBernoulliNatMeasure_real_singleton_floor,
    shiftedBernoulliNatMeasure_real_singleton_floor_add_one]
  push_cast
  linarith [natFloor_add_fract_of_nonneg hρ]

/-- For `0 ≤ ρ`, the second raw moment of `shiftedBernoulliNatMeasure ρ` equals
`ρ ^ 2 + Int.fract ρ * (1 - Int.fract ρ)`. -/
theorem integral_sq_natCast_shiftedBernoulliNatMeasure {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫ n : ℕ, (n : ℝ) ^ 2 ∂shiftedBernoulliNatMeasure ρ =
      ρ ^ 2 + Int.fract ρ * (1 - Int.fract ρ) := by
  rw [integral_shiftedBernoulliNatMeasure]
  simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one]
  have h := natFloor_add_fract_of_nonneg hρ
  nlinarith

/-- For every `ρ : ℝ`, the variance of `shiftedBernoulliNatMeasure ρ` equals
`Int.fract ρ * (1 - Int.fract ρ)`. -/
@[simp, grind =]
theorem variance_natCast_shiftedBernoulliNatMeasure (ρ : ℝ) :
    variance (fun n : ℕ ↦ (n : ℝ)) (shiftedBernoulliNatMeasure ρ) =
      Int.fract ρ * (1 - Int.fract ρ) := by
  rw [variance_eq_sub (memLp_natCast_shiftedBernoulliNatMeasure ρ 2)]
  change (∫ n : ℕ, (n : ℝ) ^ 2 ∂shiftedBernoulliNatMeasure ρ) -
      (∫ n : ℕ, (n : ℝ) ∂shiftedBernoulliNatMeasure ρ) ^ 2 =
    Int.fract ρ * (1 - Int.fract ρ)
  rw [integral_shiftedBernoulliNatMeasure, integral_shiftedBernoulliNatMeasure]
  simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

@[simp, grind =]
theorem evariance_natCast_shiftedBernoulliNatMeasure (ρ : ℝ) :
    evariance (fun n : ℕ ↦ (n : ℝ)) (shiftedBernoulliNatMeasure ρ) =
      ENNReal.ofReal (Int.fract ρ * (1 - Int.fract ρ)) := by
  rw [← ofReal_variance (memLp_natCast_shiftedBernoulliNatMeasure ρ 2),
    variance_natCast_shiftedBernoulliNatMeasure]

/-- **Law uniqueness of minimum-variance `ℕ`-valued random variables**: an `ℕ`-valued $L^2$ random
variable `N : Ω → ℕ` with expectation `ρ` achieves minimum variance
`Int.fract ρ * (1 - Int.fract ρ)` if and only if its pushforward law `P.map N` equals
`shiftedBernoulliNatMeasure ρ`. -/
theorem variance_natCast_eq_fract_mul_one_sub_iff_map_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → ℕ} {ρ : ℝ}
    (hN : MemLp (fun ω ↦ (N ω : ℝ)) 2 P) (hmean : ∫ ω, (N ω : ℝ) ∂P = ρ) :
    variance (fun ω ↦ (N ω : ℝ)) P = Int.fract ρ * (1 - Int.fract ρ) ↔
      P.map N = shiftedBernoulliNatMeasure ρ := by
  have hρ : 0 ≤ ρ := hmean ▸ integral_nonneg fun ω ↦ Nat.cast_nonneg (N ω)
  have hN_meas : AEMeasurable N P := by
    simpa [Function.comp_def] using Nat.measurable_floor.comp_aemeasurable hN.aemeasurable
  constructor
  · intro hvar
    have hae : ∀ᵐ ω ∂P, N ω = ⌊ρ⌋₊ ∨ N ω = ⌊ρ⌋₊ + 1 :=
      (variance_natCast_eq_fract_mul_one_sub_iff hN hmean).mp hvar
    let ν : Measure ℕ := P.map N
    have : IsProbabilityMeasure ν :=
      ⟨by rw [Measure.map_apply_of_aemeasurable hN_meas MeasurableSet.univ]; simp⟩
    have hae_ν : ∀ᵐ n ∂ν, n = ⌊ρ⌋₊ ∨ n = ⌊ρ⌋₊ + 1 :=
      (ae_map_iff hN_meas MeasurableSet.of_discrete).mpr hae
    have hg_mean : ∫ n : ℕ, (n : ℝ) ∂ν = (⌊ρ⌋₊ : ℝ) + Int.fract ρ := by
      rw [integral_map hN_meas Measurable.of_discrete.aestronglyMeasurable, hmean,
        natFloor_add_fract_of_nonneg hρ]
    exact eq_twoAtom_of_ae_or (by omega) hae_ν (by push_cast; ring) hg_mean
  · intro hmap
    have hev : evariance (fun ω ↦ (N ω : ℝ)) P =
        evariance (fun n : ℕ ↦ (n : ℝ)) (P.map N) := by
      rw [evariance, evariance,
        integral_map hN_meas Measurable.of_discrete.aestronglyMeasurable,
        lintegral_map' Measurable.of_discrete.aemeasurable hN_meas]
    rw [variance, hev, hmap, evariance_natCast_shiftedBernoulliNatMeasure,
      ENNReal.toReal_ofReal (fract_mul_one_sub_fract_nonneg ρ)]

/-- The map `ρ ↦ shiftedBernoulliNatMeasure ρ` is Borel measurable from `ℝ` to `Measure ℕ`. -/
theorem measurable_shiftedBernoulliNatMeasure : Measurable shiftedBernoulliNatMeasure :=
  measurable_twoAtom_comp Nat.measurable_floor (· + 1)

/-- The **shifted-Bernoulli Markov kernel on `ℕ`** associated with a measurable real parameter
function `f : α → ℝ`. Whenever `0 ≤ f a`, the fiber measure `shiftedBernoulliNatKernel f hf a` has
exact expectation `f a` and minimum integer variance `Int.fract (f a) * (1 - Int.fract (f a))`. -/
noncomputable def shiftedBernoulliNatKernel {α : Type*} [MeasurableSpace α]
    (f : α → ℝ) (hf : Measurable f) : Kernel α ℕ where
  toFun a := shiftedBernoulliNatMeasure (f a)
  measurable' := measurable_shiftedBernoulliNatMeasure.comp hf

lemma shiftedBernoulliNatKernel_def {α : Type*} [MeasurableSpace α]
    (f : α → ℝ) (hf : Measurable f) :
    (shiftedBernoulliNatKernel f hf : α → Measure ℕ) =
      fun a ↦ shiftedBernoulliNatMeasure (f a) := rfl

@[simp, grind =]
lemma shiftedBernoulliNatKernel_apply {α : Type*} [MeasurableSpace α]
    (f : α → ℝ) (hf : Measurable f) (a : α) :
    shiftedBernoulliNatKernel f hf a = shiftedBernoulliNatMeasure (f a) := rfl

/-- `shiftedBernoulliNatKernel f hf` is a Markov kernel. -/
instance instIsMarkovKernelShiftedBernoulliNatKernel {α : Type*} [MeasurableSpace α]
    (f : α → ℝ) (hf : Measurable f) :
    IsMarkovKernel (shiftedBernoulliNatKernel f hf) :=
  ⟨fun a ↦ by rw [shiftedBernoulliNatKernel_apply]; infer_instance⟩

end ShiftedBernoulliNat

/-! ### Nontrivial attainment, strict-inequality, and $L^1 \setminus L^2$ sharpness witnesses -/

section Witnesses

/-- At `ρ = 3 / 2`, `shiftedBernoulliNatMeasure (3 / 2)` has expectation `3 / 2` on `ℕ`. -/
theorem integral_natCast_shiftedBernoulliNatMeasure_three_halves :
    ∫ n : ℕ, (n : ℝ) ∂shiftedBernoulliNatMeasure (3 / 2) = 3 / 2 :=
  integral_natCast_shiftedBernoulliNatMeasure (by norm_num)

/-- At `ρ = 3 / 2`, `shiftedBernoulliNatMeasure (3 / 2)` attains both the fractional lower bound
and the global maximum minimum-integer-variance value `1 / 4`. -/
theorem variance_natCast_shiftedBernoulliNatMeasure_three_halves :
    variance (fun n : ℕ ↦ (n : ℝ)) (shiftedBernoulliNatMeasure (3 / 2)) = 1 / 4 := by
  rw [variance_natCast_shiftedBernoulliNatMeasure]
  have hfloor : ⌊(3 / 2 : ℝ)⌋ = 1 := by
    rw [Int.floor_eq_iff]
    norm_num
  have hfract : Int.fract (3 / 2 : ℝ) = 1 / 2 := by
    rw [Int.fract, hfloor]
    norm_num
  rw [hfract]
  norm_num

/-- Non-vacuity attainment witness on `ℕ`: there exists a probability measure on `ℕ` under which
the canonical coordinate belongs to $L^2$, has expectation `3 / 2`, and attains the maximal
fractional variance bound `1 / 4`. -/
theorem exists_nat_measure_mean_three_halves_variance_one_fourth :
    ∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧
      MemLp (fun n : ℕ ↦ (n : ℝ)) 2 μ ∧
      (∫ n : ℕ, (n : ℝ) ∂μ = 3 / 2) ∧
      variance (fun n : ℕ ↦ (n : ℝ)) μ = 1 / 4 :=
  ⟨shiftedBernoulliNatMeasure (3 / 2), inferInstance,
    memLp_natCast_shiftedBernoulliNatMeasure (3 / 2) 2,
    integral_natCast_shiftedBernoulliNatMeasure_three_halves,
    variance_natCast_shiftedBernoulliNatMeasure_three_halves⟩

/-- The symmetric two-point measure `(1 / 2) • dirac 0 + (1 / 2) • dirac 2` on `ℕ`, which has
integer expectation `1` and variance `1 > 0 = Int.fract 1 * (1 - Int.fract 1)`. -/
noncomputable def symmetricZeroTwoNatMeasure : Measure ℕ :=
  ENNReal.ofReal (1 - (1 / 2 : ℝ)) • Measure.dirac 0 +
    ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 2

lemma symmetricZeroTwoNatMeasure_def :
    symmetricZeroTwoNatMeasure =
      ENNReal.ofReal (1 - (1 / 2 : ℝ)) • Measure.dirac 0 +
        ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 2 := rfl

/-- `symmetricZeroTwoNatMeasure` is a probability measure on `ℕ`. -/
instance instIsProbabilityMeasureSymmetricZeroTwoNatMeasure :
    IsProbabilityMeasure symmetricZeroTwoNatMeasure :=
  isProbabilityMeasure_twoAtom 0 2 (by norm_num) (by norm_num)

@[simp, grind =]
lemma lintegral_symmetricZeroTwoNatMeasure (f : ℕ → ℝ≥0∞) :
    ∫⁻ n, f n ∂symmetricZeroTwoNatMeasure =
      ENNReal.ofReal (1 / 2) * f 0 + ENNReal.ofReal (1 / 2) * f 2 := by
  rw [symmetricZeroTwoNatMeasure_def, lintegral_twoAtom]
  norm_num

@[simp, grind =]
lemma integral_symmetricZeroTwoNatMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℕ → E) :
    ∫ n, f n ∂symmetricZeroTwoNatMeasure = (1 / 2 : ℝ) • f 0 + (1 / 2 : ℝ) • f 2 := by
  rw [symmetricZeroTwoNatMeasure_def, integral_twoAtom 0 2 (by norm_num) (by norm_num) f]
  norm_num

lemma memLp_symmetricZeroTwoNatMeasure (p : ℝ≥0∞) :
    MemLp (fun n : ℕ ↦ (n : ℝ)) p symmetricZeroTwoNatMeasure :=
  memLp_twoAtom 0 2 (1 / 2) _ p

lemma integral_natCast_symmetricZeroTwoNatMeasure :
    ∫ n : ℕ, (n : ℝ) ∂symmetricZeroTwoNatMeasure = 1 := by
  rw [integral_symmetricZeroTwoNatMeasure]
  norm_num

lemma variance_natCast_symmetricZeroTwoNatMeasure :
    variance (fun n : ℕ ↦ (n : ℝ)) symmetricZeroTwoNatMeasure = 1 := by
  rw [variance_eq_sub (memLp_symmetricZeroTwoNatMeasure 2)]
  change (∫ n : ℕ, (n : ℝ) ^ 2 ∂symmetricZeroTwoNatMeasure) -
      (∫ n : ℕ, (n : ℝ) ∂symmetricZeroTwoNatMeasure) ^ 2 = 1
  rw [integral_symmetricZeroTwoNatMeasure, integral_natCast_symmetricZeroTwoNatMeasure]
  norm_num

/-- Strict-inequality witness on `ℕ`: under `symmetricZeroTwoNatMeasure`, the identity coordinate
has mean `1` and variance `1`, strictly exceeding `Int.fract 1 * (1 - Int.fract 1) = 0`. -/
theorem fract_mul_one_sub_lt_variance_symmetricZeroTwoNatMeasure :
    Int.fract (∫ n : ℕ, (n : ℝ) ∂symmetricZeroTwoNatMeasure) *
        (1 - Int.fract (∫ n : ℕ, (n : ℝ) ∂symmetricZeroTwoNatMeasure)) <
      variance (fun n : ℕ ↦ (n : ℝ)) symmetricZeroTwoNatMeasure := by
  rw [integral_natCast_symmetricZeroTwoNatMeasure, variance_natCast_symmetricZeroTwoNatMeasure]
  have hfract : Int.fract (1 : ℝ) = 0 := by simp
  rw [hfract]
  norm_num

/-- Hypothesis-sharpness witness on `ℕ` for the `MemLp X 2 P` guard in
`fract_mul_one_sub_le_variance`: under the geometric law `μ {k} = (3 / 4) * (1 / 4) ^ k` on `ℕ`,
the dyadic `ℕ`-valued variable `N k = 2 ^ k` belongs to $L^1(\mu) \setminus L^2(\mu)$ with
expectation `3 / 2`, satisfies `evariance (fun k ↦ (N k : ℝ)) μ = ∞` (matching
`ofReal_fract_mul_one_sub_le_evariance`), and has totalized real `variance = 0 < 1 / 4`. -/
theorem exists_nat_integrable_not_memLp_two_variance_lt_fract :
    ∃ (μ : Measure ℕ) (N : ℕ → ℕ),
      IsProbabilityMeasure μ ∧
      Integrable (fun k ↦ (N k : ℝ)) μ ∧
      ¬ MemLp (fun k ↦ (N k : ℝ)) 2 μ ∧
      (∫ k, (N k : ℝ) ∂μ = 3 / 2) ∧
      evariance (fun k ↦ (N k : ℝ)) μ = ∞ ∧
      variance (fun k ↦ (N k : ℝ)) μ <
        Int.fract (∫ k, (N k : ℝ) ∂μ) * (1 - Int.fract (∫ k, (N k : ℝ) ∂μ)) := by
  let w : ℕ → ℝ := fun k ↦ (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ k
  let μ : Measure ℕ := Measure.sum fun k : ℕ ↦ ENNReal.ofReal (w k) • Measure.dirac k
  let N : ℕ → ℕ := fun k ↦ 2 ^ k
  have hw_nonneg (k : ℕ) : 0 ≤ w k := mul_nonneg (by norm_num) (pow_nonneg (by norm_num) k)
  have hgeom4 : HasSum (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k) (1 - 1 / 4)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hw_hasSum : HasSum w 1 := by
    have h := hgeom4.mul_left (3 / 4 : ℝ)
    convert h using 1
    norm_num
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have huniv (k : ℕ) :
        (ENNReal.ofReal (w k) • Measure.dirac k) univ = ENNReal.ofReal (w k) := by
      simp [smul_apply, Measure.dirac_apply_of_mem (mem_univ _)]
    simp_rw [huniv]
    rw [← ENNReal.ofReal_tsum_of_nonneg hw_nonneg hw_hasSum.summable, hw_hasSum.tsum_eq,
      ENNReal.ofReal_one]
  have hgeom2 : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) (1 - 1 / 2)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hmean_series : HasSum (fun k : ℕ ↦ w k * (N k : ℝ)) (3 / 2) := by
    have h_eq : (fun k : ℕ ↦ w k * (N k : ℝ)) = fun k : ℕ ↦ (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
      ext k
      simp only [w, N, Nat.cast_pow, Nat.cast_ofNat]
      rw [mul_assoc, ← mul_pow]
      norm_num
    rw [h_eq]
    convert hgeom2.mul_left (3 / 4 : ℝ) using 1
    norm_num
  have hlint_N : ∫⁻ k, ‖(N k : ℝ)‖ₑ ∂μ = ENNReal.ofReal (3 / 2) := by
    rw [lintegral_sum_measure]
    have hterm (k : ℕ) :
        ∫⁻ n, ‖(N n : ℝ)‖ₑ ∂(ENNReal.ofReal (w k) • Measure.dirac k) =
          ENNReal.ofReal (w k * (N k : ℝ)) := by
      rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
        Real.eNorm_of_nonneg (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (hw_nonneg k)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (hw_nonneg k) (Nat.cast_nonneg _)) hmean_series.summable,
      hmean_series.tsum_eq]
  have hint_N : Integrable (fun k ↦ (N k : ℝ)) μ :=
    ⟨Measurable.of_discrete.aestronglyMeasurable, by
      rw [hasFiniteIntegral_def, hlint_N]
      exact ENNReal.ofReal_lt_top⟩
  have hmean_N : ∫ k, (N k : ℝ) ∂μ = 3 / 2 := by
    have hnonneg : 0 ≤ᵐ[μ] fun k ↦ (N k : ℝ) := Eventually.of_forall fun k ↦ Nat.cast_nonneg _
    have hofReal := ofReal_integral_eq_lintegral_ofReal hint_N hnonneg
    have hlint_eq : ∫⁻ k, ENNReal.ofReal (N k : ℝ) ∂μ = ENNReal.ofReal (3 / 2) := by
      rw [← hlint_N]
      congr 1 with k
      exact (Real.eNorm_of_nonneg (Nat.cast_nonneg _)).symm
    rw [hlint_eq] at hofReal
    have hint_nonneg : 0 ≤ ∫ k, (N k : ℝ) ∂μ := integral_nonneg fun k ↦ Nat.cast_nonneg _
    have htoReal := congrArg ENNReal.toReal hofReal
    rwa [ENNReal.toReal_ofReal hint_nonneg, ENNReal.toReal_ofReal (by norm_num)] at htoReal
  have hnot_Lp2 : ¬ MemLp (fun k ↦ (N k : ℝ)) 2 μ := by
    intro hLp
    have hsq : Integrable (fun k ↦ (N k : ℝ) ^ 2) μ := hLp.integrable_sq
    have hlt : ∫⁻ k, ‖(N k : ℝ) ^ 2‖ₑ ∂μ < ∞ := hsq.2
    have htop : ∫⁻ k, ‖(N k : ℝ) ^ 2‖ₑ ∂μ = ∞ := by
      rw [lintegral_sum_measure]
      have hconst (k : ℕ) :
          ∫⁻ n, ‖(N n : ℝ) ^ 2‖ₑ ∂(ENNReal.ofReal (w k) • Measure.dirac k) =
            ENNReal.ofReal (3 / 4) := by
        rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
          Real.eNorm_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul (hw_nonneg k)]
        congr 1
        simp only [w, N, Nat.cast_pow, Nat.cast_ofNat]
        rw [← pow_mul, mul_comm k 2, pow_mul, mul_assoc, ← mul_pow]
        norm_num
      simp_rw [hconst]
      exact ENNReal.tsum_const_eq_top_of_ne_zero (by simp)
    exact hlt.ne htop
  have hev_top : evariance (fun k ↦ (N k : ℝ)) μ = ∞ :=
    evariance_eq_top Measurable.of_discrete.aestronglyMeasurable hnot_Lp2
  have hvar_zero : variance (fun k ↦ (N k : ℝ)) μ = 0 :=
    variance_of_not_memLp Measurable.of_discrete.aestronglyMeasurable hnot_Lp2
  refine ⟨μ, N, hprob, hint_N, hnot_Lp2, hmean_N, hev_top, ?_⟩
  rw [hvar_zero, hmean_N]
  have hfloor : ⌊(3 / 2 : ℝ)⌋ = 1 := by
    rw [Int.floor_eq_iff]
    norm_num
  have hfract : Int.fract (3 / 2 : ℝ) = 1 / 2 := by
    rw [Int.fract, hfloor]
    norm_num
  rw [hfract]
  norm_num

end Witnesses

end ProbabilityTheory

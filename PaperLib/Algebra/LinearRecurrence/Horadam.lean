module

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Horadam Sequences and Qualitative Classification of Real Second-Order Recurrences

This file develops the algebraic and analytic theory of Horadam sequences
`W (n + 2) = s * W (n + 1) + t * W n` with arbitrary initial conditions `W 0 = a`, `W 1 = b`,
building on `PaperLib.Algebra.LinearRecurrence.Lucas` via the identification with
`LinearRecurrence.orderTwo s (-t)`.

We establish:
* the basic recursion, solution-space uniqueness, Lucas-basis expansion, and ring-homomorphism
  functoriality for `LinearRecurrence.horadam`;
* division-free and field-valued distinct-root Binet formulas, together with the confluent
  repeated-root (parabolic) formulas and zero-index characterizations;
* the trichotomy for real Horadam sequences according to the discriminant `Δ = s ^ 2 + 4 * t`:
  hyperbolic (`Δ > 0`), parabolic (`Δ = 0`, including contractive convergence to `0`), and
  elliptic (`Δ < 0`, with exact trigonometric formulas, zero characterizations via `Real.tan` and
  `Real.arctan`, modulus/angle extraction, and the rational-angle singularity criterion for
  elliptic Lucas sequences).

## Main declarations

* `LinearRecurrence.horadam`, `LinearRecurrence.isSolution_orderTwo_horadam`,
  `LinearRecurrence.horadam_eq_of_isSolution`, `LinearRecurrence.horadam_zero_one_eq_lucasU`,
  `LinearRecurrence.horadam_two_eq_lucasV`, `LinearRecurrence.horadam_succ_eq_lucasU`,
  `LinearRecurrence.horadam_map`: Horadam sequences and their relation to `orderTwo`, `lucasU`,
  and `lucasV`.
* `LinearRecurrence.sub_mul_horadam_eq`, `LinearRecurrence.sub_mul_horadam_eq'`,
  `LinearRecurrence.horadam_eq_div_of_ne`, `LinearRecurrence.horadam_eq_div_of_ne'`,
  `LinearRecurrence.horadam_zero_one_eq_pow_mul_geom_div`: distinct-root algebraic Binet formulas.
* `LinearRecurrence.horadam_parabolic_succ`, `LinearRecurrence.horadam_parabolic_zero_one_succ`,
  `LinearRecurrence.horadam_parabolic_zero_one_one`, `LinearRecurrence.horadam_parabolic_of_mul_eq`,
  `LinearRecurrence.horadam_parabolic_eq`, `LinearRecurrence.horadam_parabolic_eq_zero_iff`,
  `LinearRecurrence.horadam_parabolic_eq_zero_iff_eq_div`: repeated-root (parabolic) formulas and
  zero characterizations.
* `LinearRecurrence.horadamRootPlus`, `LinearRecurrence.horadamRootMinus`,
  `LinearRecurrence.horadam_real_hyperbolic`, `LinearRecurrence.horadam_real_hyperbolic_zero_one`:
  real hyperbolic regime (`0 < s ^ 2 + 4 * t`).
* `LinearRecurrence.horadam_real_parabolic_succ`,
  `LinearRecurrence.horadam_real_parabolic_zero_one_succ`,
  `LinearRecurrence.horadam_real_parabolic_eq`,
  `LinearRecurrence.tendsto_horadam_parabolic_zero_one_of_abs_lt_one`: real parabolic regime
  (`s ^ 2 + 4 * t = 0`).
* `LinearRecurrence.sin_mul_horadam_trig_zero_one_succ`,
  `LinearRecurrence.horadam_trig_zero_one_succ`, `LinearRecurrence.sin_mul_horadam_trig_succ`,
  `LinearRecurrence.horadam_trig_succ`, `LinearRecurrence.horadam_trig_eq_zero_iff`,
  `LinearRecurrence.horadam_trig_eq_zero_iff_expanded`,
  `LinearRecurrence.horadam_trig_eq_zero_iff_tan`,
  `LinearRecurrence.horadam_trig_eq_zero_iff_exists_arctan`: exact trigonometric formulas and zero
  criteria.
* `LinearRecurrence.horadamEllipticModulus`, `LinearRecurrence.horadamEllipticAngle`,
  `LinearRecurrence.horadam_real_elliptic_succ`,
  `LinearRecurrence.horadam_real_elliptic_zero_one_succ`,
  `LinearRecurrence.exists_pos_horadam_trig_zero_one_eq_zero_iff_exists_rat`,
  `LinearRecurrence.exists_pos_horadam_zero_one_eq_zero_iff_exists_rat`: elliptic parameter
  extraction and rational-angle singularity characterization.

## References

* Cristina Flaut, Diana Savin, *Some remarks regarding l elements defined in algebras obtained
  by the Cayley-Dickson process*, arXiv:1807.05601 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LinearRecurrence

/-! ### Horadam sequences over semirings and commutative rings -/

section Semiring

variable {R : Type*} [Semiring R]

/-- The Horadam sequence `W_n(a, b; s, t)` over a semiring `R`, defined recursively by
`W_0 = a`, `W_1 = b`, and `W_{n + 2} = s * W_{n + 1} + t * W_n`. -/
def horadam (a b s t : R) : ℕ → R
  | 0 => a
  | 1 => b
  | n + 2 => s * horadam a b s t (n + 1) + t * horadam a b s t n

/-- Recursive unfolding equation for `LinearRecurrence.horadam`. -/
theorem horadam_def (a b s t : R) (n : ℕ) :
    horadam a b s t n = match n with
      | 0 => a
      | 1 => b
      | n + 2 => s * horadam a b s t (n + 1) + t * horadam a b s t n := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

@[simp, grind =]
theorem horadam_zero (a b s t : R) : horadam a b s t 0 = a :=
  rfl

@[simp, grind =]
theorem horadam_one (a b s t : R) : horadam a b s t 1 = b :=
  rfl

@[simp, grind =]
theorem horadam_add_two (a b s t : R) (n : ℕ) :
    horadam a b s t (n + 2) = s * horadam a b s t (n + 1) + t * horadam a b s t n :=
  rfl

/-- Functoriality of `LinearRecurrence.horadam` under semiring homomorphisms. -/
theorem horadam_map {S : Type*} [Semiring S] (f : R →+* S) (a b s t : R) (n : ℕ) :
    f (horadam a b s t n) = horadam (f a) (f b) (f s) (f t) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    simp only [horadam_add_two, map_add, map_mul, ih0, ih1]

end Semiring

section CommRing

variable {R : Type*} [CommRing R]

/-- Every Horadam sequence `horadam a b s t` solves the second-order linear recurrence
`orderTwo s (-t)`. -/
theorem isSolution_orderTwo_horadam (a b s t : R) :
    (orderTwo s (-t)).IsSolution (horadam a b s t) := by
  rw [isSolution_orderTwo_iff]
  intro n
  rw [horadam_add_two]
  ring

/-- Uniqueness characterization: every solution `u` of `orderTwo s (-t)` agrees with the Horadam
sequence `horadam (u 0) (u 1) s t`. -/
theorem horadam_eq_of_isSolution {s t : R} {u : ℕ → R} (hu : (orderTwo s (-t)).IsSolution u)
    (n : ℕ) : horadam (u 0) (u 1) s t n = u n := by
  rw [isSolution_orderTwo_iff] at hu
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih0 ih1 =>
    rw [horadam_add_two, ih0, ih1, hu n]
    ring

/-- The Horadam sequence with initial values `(0, 1)` coincides with `lucasU s (-t)`. -/
theorem horadam_zero_one_eq_lucasU (s t : R) (n : ℕ) :
    horadam 0 1 s t n = lucasU s (-t) n := by
  simpa using horadam_eq_of_isSolution (isSolution_orderTwo_lucasU s (-t)) n

/-- The Horadam sequence with initial values `(2, s)` coincides with `lucasV s (-t)`. -/
theorem horadam_two_eq_lucasV (s t : R) (n : ℕ) :
    horadam 2 s s t n = lucasV s (-t) n := by
  simpa using horadam_eq_of_isSolution (isSolution_orderTwo_lucasV s (-t)) n

/-- Basis expansion of a shifted Horadam sequence in terms of `lucasU s (-t)`. -/
theorem horadam_succ_eq_lucasU (a b s t : R) (n : ℕ) :
    horadam a b s t (n + 1) = b * lucasU s (-t) (n + 1) + t * a * lucasU s (-t) n := by
  have h := succ_eq_lucasU_of_isSolution_orderTwo (isSolution_orderTwo_horadam a b s t) n
  rw [horadam_zero, horadam_one] at h
  rw [h]
  ring

/-! ### Algebraic Binet and repeated-root formulas -/

/-- **Division-free Binet formula for `horadam`.** Over any commutative ring `R`,
`(φ - ψ) * horadam a b (φ + ψ) (-(φ * ψ)) n = (b - a * ψ) * φ ^ n - (b - a * φ) * ψ ^ n`. -/
theorem sub_mul_horadam_eq (a b φ ψ : R) (n : ℕ) :
    (φ - ψ) * horadam a b (φ + ψ) (-(φ * ψ)) n =
      (b - a * ψ) * φ ^ n - (b - a * φ) * ψ ^ n := by
  have hsol : (orderTwo (φ + ψ) (φ * ψ)).IsSolution (horadam a b (φ + ψ) (-(φ * ψ))) := by
    simpa only [neg_neg] using isSolution_orderTwo_horadam a b (φ + ψ) (-(φ * ψ))
  have h := sub_mul_eq_of_isSolution_orderTwo hsol n
  rw [horadam_zero, horadam_one] at h
  rw [h]
  ring

/-- **Division-free Binet formula for `horadam` (swapped-root sign convention).** Over any
commutative ring `R`,
`(ψ - φ) * horadam a b (φ + ψ) (-(φ * ψ)) n = (b - a * φ) * ψ ^ n - (b - a * ψ) * φ ^ n`. -/
theorem sub_mul_horadam_eq' (a b φ ψ : R) (n : ℕ) :
    (ψ - φ) * horadam a b (φ + ψ) (-(φ * ψ)) n =
      (b - a * φ) * ψ ^ n - (b - a * ψ) * φ ^ n := by
  have h := sub_mul_horadam_eq a b ψ φ n
  rwa [add_comm ψ φ, mul_comm ψ φ] at h

/-- **Repeated-root (parabolic) shifted formula for `horadam`.** Over any commutative ring `R`,
`horadam a b (2 * ρ) (-(ρ ^ 2)) (n + 1) = ρ ^ (n + 1) * a + (n + 1 : R) * (b - ρ * a) * ρ ^ n`. -/
theorem horadam_parabolic_succ (a b ρ : R) (n : ℕ) :
    horadam a b (2 * ρ) (-(ρ ^ 2)) (n + 1) =
      ρ ^ (n + 1) * a + (n + 1 : R) * (b - ρ * a) * ρ ^ n := by
  have hsol : (orderTwo (2 * ρ) (ρ ^ 2)).IsSolution (horadam a b (2 * ρ) (-(ρ ^ 2))) := by
    simpa only [neg_neg] using isSolution_orderTwo_horadam a b (2 * ρ) (-(ρ ^ 2))
  simpa only [horadam_zero, horadam_one] using succ_eq_of_isSolution_orderTwo_sq hsol n

/-- In the parabolic Ward case `(a, b) = (0, 1)`, `horadam 0 1 (2 * ρ) (-(ρ ^ 2)) (n + 1)` equals
`(n + 1 : R) * ρ ^ n`. -/
theorem horadam_parabolic_zero_one_succ (ρ : R) (n : ℕ) :
    horadam 0 1 (2 * ρ) (-(ρ ^ 2)) (n + 1) = (n + 1 : R) * ρ ^ n := by
  simpa using horadam_parabolic_succ 0 1 ρ n

/-- In the classic parabolic regime `(s, t) = (2, -1)`, `horadam 0 1 2 (-1) n = (n : R)`. -/
theorem horadam_parabolic_zero_one_one (n : ℕ) :
    horadam (0 : R) 1 2 (-1) n = (n : R) := by
  cases n with
  | zero => simp
  | succ m =>
    have h := horadam_parabolic_zero_one_succ (1 : R) m
    simpa [Nat.cast_add, Nat.cast_one] using h

/-- When `a * ρ = b`, the parabolic Horadam sequence collapses to the pure geometric progression
`a * ρ ^ n`. -/
theorem horadam_parabolic_of_mul_eq {a b ρ : R} (h : a * ρ = b) (n : ℕ) :
    horadam a b (2 * ρ) (-(ρ ^ 2)) n = a * ρ ^ n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [horadam_parabolic_succ, ← h]
    ring

end CommRing

section Field

variable {K : Type*} [Field K]

/-- **Distinct-root Binet formula for `horadam` over a field `K`.** When `φ ≠ ψ`,
`horadam a b (φ + ψ) (-(φ * ψ)) n = ((b - a * ψ) * φ ^ n - (b - a * φ) * ψ ^ n) / (φ - ψ)`. -/
theorem horadam_eq_div_of_ne (a b : K) {φ ψ : K} (hne : φ ≠ ψ) (n : ℕ) :
    horadam a b (φ + ψ) (-(φ * ψ)) n =
      ((b - a * ψ) * φ ^ n - (b - a * φ) * ψ ^ n) / (φ - ψ) := by
  rw [eq_div_iff (sub_ne_zero.mpr hne), mul_comm, sub_mul_horadam_eq]

/-- **Distinct-root Binet formula for `horadam` over a field `K` (swapped sign convention).**
When `ψ ≠ φ`,
`horadam a b (φ + ψ) (-(φ * ψ)) n = ((b - a * φ) * ψ ^ n - (b - a * ψ) * φ ^ n) / (ψ - φ)`. -/
theorem horadam_eq_div_of_ne' (a b : K) {φ ψ : K} (hne : ψ ≠ φ) (n : ℕ) :
    horadam a b (φ + ψ) (-(φ * ψ)) n =
      ((b - a * φ) * ψ ^ n - (b - a * ψ) * φ ^ n) / (ψ - φ) := by
  rw [eq_div_iff (sub_ne_zero.mpr hne), mul_comm, sub_mul_horadam_eq']

/-- Expression of the distinct-root Lucas sequence `horadam 0 1 (φ + ψ) (-(φ * ψ))` as a
`φ`-deformed `q`-integer with ratio `q = ψ / φ`. -/
theorem horadam_zero_one_eq_pow_mul_geom_div {φ ψ : K} (hφ : φ ≠ 0) (hne : φ ≠ ψ) (n : ℕ) :
    horadam 0 1 (φ + ψ) (-(φ * ψ)) (n + 1) =
      φ ^ n * ((1 - (ψ / φ) ^ (n + 1)) / (1 - ψ / φ)) := by
  rw [horadam_eq_div_of_ne 0 1 hne (n + 1)]
  have hsub : φ - ψ ≠ 0 := sub_ne_zero.mpr hne
  have hq : 1 - ψ / φ ≠ 0 := by
    intro h0
    apply hne
    have h1 : ψ / φ = 1 := sub_eq_zero.mp h0 |>.symm
    exact ((div_eq_one_iff_eq hφ).mp h1).symm
  rw [div_pow]
  field_simp [hφ, hsub, hq]
  ring

/-- **Confluent parabolic formula over a field `K`.** When `ρ ≠ 0`,
`horadam a b (2 * ρ) (-(ρ ^ 2)) n = ρ ^ n * (a + (n : K) * (b / ρ - a))`. -/
theorem horadam_parabolic_eq (a b : K) {ρ : K} (hρ : ρ ≠ 0) (n : ℕ) :
    horadam a b (2 * ρ) (-(ρ ^ 2)) n = ρ ^ n * (a + (n : K) * (b / ρ - a)) := by
  have hsol : (orderTwo (2 * ρ) (ρ ^ 2)).IsSolution (horadam a b (2 * ρ) (-(ρ ^ 2))) := by
    simpa only [neg_neg] using isSolution_orderTwo_horadam a b (2 * ρ) (-(ρ ^ 2))
  have h := mul_eq_of_isSolution_orderTwo_sq hsol n
  rw [horadam_zero, horadam_one] at h
  apply mul_left_cancel₀ hρ
  rw [h]
  field_simp [hρ]
  ring

/-- Zero-index characterization for a parabolic Horadam sequence over a field `K` with `ρ ≠ 0`. -/
theorem horadam_parabolic_eq_zero_iff (a b : K) {ρ : K} (hρ : ρ ≠ 0) (n : ℕ) :
    horadam a b (2 * ρ) (-(ρ ^ 2)) n = 0 ↔ (n : K) * (a * ρ - b) = a * ρ := by
  rw [horadam_parabolic_eq a b hρ n, mul_eq_zero, or_iff_right (pow_ne_zero n hρ)]
  constructor
  · intro h
    have hmul : (a + (n : K) * (b / ρ - a)) * ρ = 0 := by rw [h, zero_mul]
    have hsimp : a * ρ + (n : K) * (b - a * ρ) = 0 := by
      have : (a + (n : K) * (b / ρ - a)) * ρ = a * ρ + (n : K) * (b - a * ρ) := by
        field_simp [hρ]
      rwa [this] at hmul
    linear_combination -hsimp
  · intro h
    apply mul_right_cancel₀ hρ
    rw [zero_mul]
    have : (a + (n : K) * (b / ρ - a)) * ρ = a * ρ - (n : K) * (a * ρ - b) := by
      field_simp [hρ]
      ring
    rw [this, h, sub_self]

/-- Explicit rational-index zero characterization for a non-geometric parabolic Horadam sequence
(`a * ρ ≠ b`) over a field `K` with `ρ ≠ 0`. -/
theorem horadam_parabolic_eq_zero_iff_eq_div (a b : K) {ρ : K} (hρ : ρ ≠ 0)
    (hab : a * ρ ≠ b) (n : ℕ) :
    horadam a b (2 * ρ) (-(ρ ^ 2)) n = 0 ↔ (n : K) = (a * ρ) / (a * ρ - b) := by
  rw [horadam_parabolic_eq_zero_iff a b hρ n, eq_div_iff (sub_ne_zero.mpr hab)]

end Field

/-! ### Real Horadam sequences: hyperbolic, parabolic, and elliptic regimes -/

section RealHyperbolic

/-- The larger characteristic root `(s + √(s ^ 2 + 4 * t)) / 2` of the real Horadam recurrence
`W_{n + 2} = s * W_{n + 1} + t * W_n`. -/
noncomputable def horadamRootPlus (s t : ℝ) : ℝ :=
  (s + Real.sqrt (s ^ 2 + 4 * t)) / 2

/-- The smaller characteristic root `(s - √(s ^ 2 + 4 * t)) / 2` of the real Horadam recurrence
`W_{n + 2} = s * W_{n + 1} + t * W_n`. -/
noncomputable def horadamRootMinus (s t : ℝ) : ℝ :=
  (s - Real.sqrt (s ^ 2 + 4 * t)) / 2

/-- Definitional formula for `LinearRecurrence.horadamRootPlus`. -/
theorem horadamRootPlus_def (s t : ℝ) :
    horadamRootPlus s t = (s + Real.sqrt (s ^ 2 + 4 * t)) / 2 :=
  rfl

/-- Definitional formula for `LinearRecurrence.horadamRootMinus`. -/
theorem horadamRootMinus_def (s t : ℝ) :
    horadamRootMinus s t = (s - Real.sqrt (s ^ 2 + 4 * t)) / 2 :=
  rfl

/-- The sum of the two real characteristic roots equals `s`. -/
theorem horadamRootPlus_add_horadamRootMinus (s t : ℝ) :
    horadamRootPlus s t + horadamRootMinus s t = s := by
  rw [horadamRootPlus_def, horadamRootMinus_def]
  ring

/-- The difference of the two real characteristic roots equals `√(s ^ 2 + 4 * t)`. -/
theorem horadamRootPlus_sub_horadamRootMinus (s t : ℝ) :
    horadamRootPlus s t - horadamRootMinus s t = Real.sqrt (s ^ 2 + 4 * t) := by
  rw [horadamRootPlus_def, horadamRootMinus_def]
  ring

/-- When the discriminant `s ^ 2 + 4 * t` is nonnegative, the product of the two characteristic
roots equals `-t`. -/
theorem horadamRootPlus_mul_horadamRootMinus {s t : ℝ} (hΔ : 0 ≤ s ^ 2 + 4 * t) :
    horadamRootPlus s t * horadamRootMinus s t = -t := by
  rw [horadamRootPlus_def, horadamRootMinus_def]
  have hsq : Real.sqrt (s ^ 2 + 4 * t) ^ 2 = s ^ 2 + 4 * t := Real.sq_sqrt hΔ
  nlinarith

/-- When `0 < s ^ 2 + 4 * t`, the two characteristic roots are distinct. -/
theorem horadamRootPlus_ne_horadamRootMinus {s t : ℝ} (hΔ : 0 < s ^ 2 + 4 * t) :
    horadamRootPlus s t ≠ horadamRootMinus s t := by
  rw [ne_eq, ← sub_eq_zero, horadamRootPlus_sub_horadamRootMinus]
  exact (Real.sqrt_pos.mpr hΔ).ne'

/-- **Hyperbolic real Binet formula.** When `0 < s ^ 2 + 4 * t`, `horadam a b s t n` is expressed
in terms of `horadamRootPlus s t` and `horadamRootMinus s t`. -/
theorem horadam_real_hyperbolic (a b : ℝ) {s t : ℝ} (hΔ : 0 < s ^ 2 + 4 * t) (n : ℕ) :
    horadam a b s t n =
      ((b - a * horadamRootMinus s t) * horadamRootPlus s t ^ n -
        (b - a * horadamRootPlus s t) * horadamRootMinus s t ^ n) /
      (horadamRootPlus s t - horadamRootMinus s t) := by
  have h := horadam_eq_div_of_ne a b (horadamRootPlus_ne_horadamRootMinus hΔ) n
  rwa [horadamRootPlus_add_horadamRootMinus, horadamRootPlus_mul_horadamRootMinus hΔ.le,
    neg_neg] at h

/-- **Hyperbolic real Lucas formula.** When `0 < s ^ 2 + 4 * t`,
`horadam 0 1 s t n = (φ ^ n - ψ ^ n) / (φ - ψ)` for the two characteristic roots `φ, ψ`. -/
theorem horadam_real_hyperbolic_zero_one {s t : ℝ} (hΔ : 0 < s ^ 2 + 4 * t) (n : ℕ) :
    horadam 0 1 s t n =
      (horadamRootPlus s t ^ n - horadamRootMinus s t ^ n) /
      (horadamRootPlus s t - horadamRootMinus s t) := by
  simpa using horadam_real_hyperbolic 0 1 hΔ n

end RealHyperbolic

section RealParabolic

/-- **Real parabolic shifted formula.** When `s ^ 2 + 4 * t = 0`, the repeated characteristic root
is `s / 2` and `horadam a b s t (n + 1)` takes the confluent form. -/
theorem horadam_real_parabolic_succ (a b : ℝ) {s t : ℝ} (hΔ : s ^ 2 + 4 * t = 0) (n : ℕ) :
    horadam a b s t (n + 1) =
      (s / 2) ^ (n + 1) * a + (n + 1 : ℝ) * (b - (s / 2) * a) * (s / 2) ^ n := by
  have hs : 2 * (s / 2) = s := by ring
  have ht : -((s / 2) ^ 2) = t := by linarith
  have h := horadam_parabolic_succ a b (s / 2) n
  rwa [hs, ht] at h

/-- **Real parabolic Ward formula.** When `s ^ 2 + 4 * t = 0`,
`horadam 0 1 s t (n + 1) = (n + 1 : ℝ) * (s / 2) ^ n`. -/
theorem horadam_real_parabolic_zero_one_succ {s t : ℝ} (hΔ : s ^ 2 + 4 * t = 0) (n : ℕ) :
    horadam 0 1 s t (n + 1) = (n + 1 : ℝ) * (s / 2) ^ n := by
  simpa using horadam_real_parabolic_succ 0 1 hΔ n

/-- **Real parabolic closed form.** When `s ^ 2 + 4 * t = 0` and `s ≠ 0`,
`horadam a b s t n = (s / 2) ^ n * (a + (n : ℝ) * (b / (s / 2) - a))`. -/
theorem horadam_real_parabolic_eq (a b : ℝ) {s t : ℝ} (hΔ : s ^ 2 + 4 * t = 0) (hs0 : s ≠ 0)
    (n : ℕ) :
    horadam a b s t n = (s / 2) ^ n * (a + (n : ℝ) * (b / (s / 2) - a)) := by
  have hs : 2 * (s / 2) = s := by ring
  have ht : -((s / 2) ^ 2) = t := by linarith
  have hρ : s / 2 ≠ 0 := div_ne_zero hs0 two_ne_zero
  have h := horadam_parabolic_eq a b hρ n
  rwa [hs, ht] at h

/-- **Contractive parabolic collapse.** Whenever `|ρ| < 1`, the parabolic Lucas sequence
`horadam 0 1 (2 * ρ) (-(ρ ^ 2))` converges to `0`. -/
theorem tendsto_horadam_parabolic_zero_one_of_abs_lt_one {ρ : ℝ} (hρ : |ρ| < 1) :
    Filter.Tendsto (fun n ↦ horadam 0 1 (2 * ρ) (-(ρ ^ 2)) n) Filter.atTop (nhds 0) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have h1 := tendsto_self_mul_const_pow_of_abs_lt_one hρ
  have h2 := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hρ
  have hsum : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ρ ^ n + ρ ^ n) Filter.atTop (nhds 0) := by
    simpa using h1.add h2
  refine hsum.congr fun n ↦ ?_
  rw [horadam_parabolic_zero_one_succ]
  ring

end RealParabolic

section RealElliptic

/-- **Division-free trigonometric formula for elliptic Lucas sequences.** For all `r, θ : ℝ` and
`n : ℕ`,
`Real.sin θ * horadam 0 1 (2 * r * Real.cos θ) (-(r ^ 2)) (n + 1) = r ^ n * Real.sin ((n + 1) * θ)`.
-/
theorem sin_mul_horadam_trig_zero_one_succ (r θ : ℝ) (n : ℕ) :
    Real.sin θ * horadam 0 1 (2 * r * Real.cos θ) (-(r ^ 2)) (n + 1) =
      r ^ n * Real.sin ((n + 1 : ℕ) * θ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h2 : ((1 + 1 : ℕ) : ℝ) * θ = 2 * θ := by norm_num
    rw [horadam_add_two, horadam_one, horadam_zero, h2, Real.sin_two_mul]
    ring
  | more n ih0 ih1 =>
    have hstep :
        Real.sin θ * horadam 0 1 (2 * r * Real.cos θ) (-(r ^ 2)) (n + 3) =
          2 * r * Real.cos θ *
            (Real.sin θ * horadam 0 1 (2 * r * Real.cos θ) (-(r ^ 2)) (n + 2)) -
          r ^ 2 *
            (Real.sin θ * horadam 0 1 (2 * r * Real.cos θ) (-(r ^ 2)) (n + 1)) := by
      rw [horadam_add_two]
      ring
    rw [hstep, ih1, ih0]
    have htrig :
        Real.sin (((n + 3 : ℕ) : ℝ) * θ) + Real.sin (((n + 1 : ℕ) : ℝ) * θ) =
          2 * Real.sin (((n + 2 : ℕ) : ℝ) * θ) * Real.cos θ := by
      have h1 : ((n + 3 : ℕ) : ℝ) * θ = ((n + 2 : ℕ) : ℝ) * θ + θ := by
        push_cast
        ring
      have h2 : ((n + 1 : ℕ) : ℝ) * θ = ((n + 2 : ℕ) : ℝ) * θ - θ := by
        push_cast
        ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
    calc
      2 * r * Real.cos θ * (r ^ (n + 1) * Real.sin (((n + 2 : ℕ) : ℝ) * θ)) -
          r ^ 2 * (r ^ n * Real.sin (((n + 1 : ℕ) : ℝ) * θ))
        = r ^ (n + 2) *
            (2 * Real.sin (((n + 2 : ℕ) : ℝ) * θ) * Real.cos θ -
              Real.sin (((n + 1 : ℕ) : ℝ) * θ)) := by ring
      _ = r ^ (n + 2) * Real.sin (((n + 3 : ℕ) : ℝ) * θ) := by rw [← htrig]; ring

/-- **Trigonometric formula for elliptic Lucas sequences.** When `Real.sin θ ≠ 0`,
`horadam 0 1 (2 * r * Real.cos θ) (-(r ^ 2)) (n + 1)` equals
`r ^ n * (Real.sin ((n + 1) * θ) / Real.sin θ)`. -/
theorem horadam_trig_zero_one_succ (r θ : ℝ) (hsin : Real.sin θ ≠ 0) (n : ℕ) :
    horadam 0 1 (2 * r * Real.cos θ) (-(r ^ 2)) (n + 1) =
      r ^ n * (Real.sin ((n + 1 : ℕ) * θ) / Real.sin θ) := by
  apply mul_left_cancel₀ hsin
  rw [sin_mul_horadam_trig_zero_one_succ]
  field_simp [hsin]

/-- **Division-free trigonometric formula for general elliptic Horadam sequences.** For all
`a, b, r, θ : ℝ` and `n : ℕ`, `Real.sin θ * horadam a b (2 * r * Real.cos θ) (-(r ^ 2)) (n + 1)`
equals `r ^ n * (b * Real.sin ((n + 1) * θ) - a * r * Real.sin (n * θ))`. -/
theorem sin_mul_horadam_trig_succ (a b r θ : ℝ) (n : ℕ) :
    Real.sin θ * horadam a b (2 * r * Real.cos θ) (-(r ^ 2)) (n + 1) =
      r ^ n * (b * Real.sin ((n + 1 : ℕ) * θ) - a * r * Real.sin (n * θ)) := by
  cases n with
  | zero =>
    simp [mul_comm]
  | succ m =>
    have hexp := horadam_succ_eq_lucasU a b (2 * r * Real.cos θ) (-(r ^ 2)) (m + 1)
    rw [← horadam_zero_one_eq_lucasU, ← horadam_zero_one_eq_lucasU] at hexp
    have hmul :
        Real.sin θ * horadam a b (2 * r * Real.cos θ) (-(r ^ 2)) (m + 2) =
          b * (Real.sin θ * horadam 0 1 (2 * r * Real.cos θ) (-(r ^ 2)) (m + 2)) -
          r ^ 2 * a * (Real.sin θ * horadam 0 1 (2 * r * Real.cos θ) (-(r ^ 2)) (m + 1)) := by
      rw [hexp]
      ring
    rw [hmul, sin_mul_horadam_trig_zero_one_succ r θ (m + 1),
      sin_mul_horadam_trig_zero_one_succ r θ m]
    ring

/-- **Trigonometric formula for general elliptic Horadam sequences.** When `Real.sin θ ≠ 0`,
`horadam a b (2 * r * Real.cos θ) (-(r ^ 2)) (n + 1)` equals
`r ^ n * (b * (Real.sin ((n + 1) * θ) / Real.sin θ) - a * r * (Real.sin (n * θ) / Real.sin θ))`. -/
theorem horadam_trig_succ (a b r θ : ℝ) (hsin : Real.sin θ ≠ 0) (n : ℕ) :
    horadam a b (2 * r * Real.cos θ) (-(r ^ 2)) (n + 1) =
      r ^ n *
        (b * (Real.sin ((n + 1 : ℕ) * θ) / Real.sin θ) -
          a * r * (Real.sin (n * θ) / Real.sin θ)) := by
  apply mul_left_cancel₀ hsin
  rw [sin_mul_horadam_trig_succ]
  field_simp [hsin]

/-- Zero-index characterization for an elliptic Horadam sequence in trigonometric form. -/
theorem horadam_trig_eq_zero_iff (a b : ℝ) {r θ : ℝ} (hr : r ≠ 0) (hsin : Real.sin θ ≠ 0)
    (n : ℕ) :
    horadam a b (2 * r * Real.cos θ) (-(r ^ 2)) (n + 1) = 0 ↔
      b * Real.sin ((n + 1 : ℕ) * θ) = a * r * Real.sin (n * θ) := by
  have hmul :
      horadam a b (2 * r * Real.cos θ) (-(r ^ 2)) (n + 1) = 0 ↔
        Real.sin θ * horadam a b (2 * r * Real.cos θ) (-(r ^ 2)) (n + 1) = 0 := by
    rw [mul_eq_zero, or_iff_right hsin]
  rw [hmul, sin_mul_horadam_trig_succ, mul_eq_zero, or_iff_right (pow_ne_zero n hr), sub_eq_zero]

/-- Expanded sine--cosine zero characterization for an elliptic Horadam sequence. -/
theorem horadam_trig_eq_zero_iff_expanded (a b : ℝ) {r θ : ℝ} (hr : r ≠ 0)
    (hsin : Real.sin θ ≠ 0) (n : ℕ) :
    horadam a b (2 * r * Real.cos θ) (-(r ^ 2)) (n + 1) = 0 ↔
      (b * Real.cos θ - a * r) * Real.sin (n * θ) + b * Real.sin θ * Real.cos (n * θ) = 0 := by
  rw [horadam_trig_eq_zero_iff a b hr hsin n]
  have hadd : ((n + 1 : ℕ) : ℝ) * θ = (n : ℝ) * θ + θ := by
    push_cast
    ring
  rw [hadd, Real.sin_add]
  constructor <;> intro h <;> linarith

/-- Tangent zero characterization for an elliptic Horadam sequence when `b * cos θ - a * r ≠ 0` and
`cos (n * θ) ≠ 0`. -/
theorem horadam_trig_eq_zero_iff_tan (a b : ℝ) {r θ : ℝ} (hr : r ≠ 0) (hsin : Real.sin θ ≠ 0)
    (hden : b * Real.cos θ - a * r ≠ 0) {n : ℕ} (hcos : Real.cos (n * θ) ≠ 0) :
    horadam a b (2 * r * Real.cos θ) (-(r ^ 2)) (n + 1) = 0 ↔
      Real.tan (n * θ) = -(b * Real.sin θ) / (b * Real.cos θ - a * r) := by
  rw [horadam_trig_eq_zero_iff_expanded a b hr hsin n, Real.tan_eq_sin_div_cos,
    div_eq_div_iff hcos hden]
  constructor <;> intro h <;> linarith

/-- **Arctangent arithmetic-progression zero characterization.** Under `r ≠ 0`, `Real.sin θ ≠ 0`,
and `b * Real.cos θ - a * r ≠ 0`, vanishing of `horadam a b (2 * r * Real.cos θ) (-(r ^ 2)) (n + 1)`
automatically excludes `Real.cos (n * θ) = 0` and is equivalent to
`∃ k : ℤ, (n : ℝ) * θ = Real.arctan (-(b * Real.sin θ) / (b * Real.cos θ - a * r)) + k * Real.pi`.
-/
theorem horadam_trig_eq_zero_iff_exists_arctan (a b : ℝ) {r θ : ℝ} (hr : r ≠ 0)
    (hsin : Real.sin θ ≠ 0) (hden : b * Real.cos θ - a * r ≠ 0) (n : ℕ) :
    horadam a b (2 * r * Real.cos θ) (-(r ^ 2)) (n + 1) = 0 ↔
      ∃ k : ℤ,
        (n : ℝ) * θ =
          Real.arctan (-(b * Real.sin θ) / (b * Real.cos θ - a * r)) + k * Real.pi := by
  set y : ℝ := -(b * Real.sin θ) / (b * Real.cos θ - a * r)
  constructor
  · intro h0
    have hexp := (horadam_trig_eq_zero_iff_expanded a b hr hsin n).mp h0
    have hcos : Real.cos ((n : ℝ) * θ) ≠ 0 := by
      intro hc
      rw [hc, mul_zero, add_zero, mul_eq_zero] at hexp
      have hs : Real.sin ((n : ℝ) * θ) = 0 := hexp.resolve_left hden
      have h1 := Real.sin_sq_add_cos_sq ((n : ℝ) * θ)
      rw [hs, hc] at h1
      norm_num at h1
    have htan : Real.tan ((n : ℝ) * θ) = Real.tan (Real.arctan y) := by
      rw [Real.tan_arctan]
      exact (horadam_trig_eq_zero_iff_tan a b hr hsin hden hcos).mp h0
    have hcos_art : Real.cos (Real.arctan y) ≠ 0 := (Real.cos_arctan_pos y).ne'
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_eq_div_iff hcos hcos_art] at htan
    have hsin_sub : Real.sin ((n : ℝ) * θ - Real.arctan y) = 0 := by
      rw [Real.sin_sub]
      linarith
    rcases Real.sin_eq_zero_iff.mp hsin_sub with ⟨k, hk⟩
    exact ⟨k, by linarith⟩
  · rintro ⟨k, hk⟩
    have hcos : Real.cos ((n : ℝ) * θ) ≠ 0 := by
      rw [hk, Real.cos_add_int_mul_pi]
      exact mul_ne_zero (zpow_ne_zero k (by norm_num)) (Real.cos_arctan_pos y).ne'
    refine (horadam_trig_eq_zero_iff_tan a b hr hsin hden hcos).mpr ?_
    rw [hk, Real.tan_add_int_mul_pi, Real.tan_arctan]

/-- The elliptic modulus `r = √(-t)` associated with a real second-order recurrence
`W_{n + 2} = s * W_{n + 1} + t * W_n` with `t < 0`. -/
noncomputable def horadamEllipticModulus (t : ℝ) : ℝ :=
  Real.sqrt (-t)

/-- The elliptic spectral angle `θ = arccos (s / (2 * √(-t)))` associated with a real second-order
recurrence `W_{n + 2} = s * W_{n + 1} + t * W_n` with `s ^ 2 + 4 * t < 0`. -/
noncomputable def horadamEllipticAngle (s t : ℝ) : ℝ :=
  Real.arccos (s / (2 * horadamEllipticModulus t))

/-- Definitional formula for `LinearRecurrence.horadamEllipticModulus`. -/
theorem horadamEllipticModulus_def (t : ℝ) :
    horadamEllipticModulus t = Real.sqrt (-t) :=
  rfl

/-- Definitional formula for `LinearRecurrence.horadamEllipticAngle`. -/
theorem horadamEllipticAngle_def (s t : ℝ) :
    horadamEllipticAngle s t = Real.arccos (s / (2 * Real.sqrt (-t))) :=
  rfl

/-- Positivity of `horadamEllipticModulus t` whenever `t < 0`. -/
theorem horadamEllipticModulus_pos {t : ℝ} (ht : t < 0) :
    0 < horadamEllipticModulus t :=
  Real.sqrt_pos.mpr (neg_pos.mpr ht)

/-- Squaring identity `horadamEllipticModulus t ^ 2 = -t` whenever `t ≤ 0`. -/
theorem horadamEllipticModulus_sq {t : ℝ} (ht : t ≤ 0) :
    horadamEllipticModulus t ^ 2 = -t :=
  Real.sq_sqrt (neg_nonneg.mpr ht)

private lemma neg_one_lt_and_lt_one_of_disc_neg {s t : ℝ} (hΔ : s ^ 2 + 4 * t < 0) :
    -1 < s / (2 * horadamEllipticModulus t) ∧ s / (2 * horadamEllipticModulus t) < 1 := by
  have ht : t < 0 := by nlinarith [sq_nonneg s]
  have hr : 0 < horadamEllipticModulus t := horadamEllipticModulus_pos ht
  have h2r : 0 < 2 * horadamEllipticModulus t := by positivity
  have hsq : s ^ 2 < (2 * horadamEllipticModulus t) ^ 2 := by
    rw [mul_pow, horadamEllipticModulus_sq ht.le]
    linarith
  have habs : |s| < 2 * horadamEllipticModulus t := by
    have h := sq_lt_sq.mp hsq
    rwa [abs_of_pos h2r] at h
  rcases abs_lt.mp habs with ⟨h1, h2⟩
  exact ⟨(lt_div_iff₀ h2r).mpr (by linarith), (div_lt_iff₀ h2r).mpr (by linarith)⟩

/-- Cosine reconstruction `2 * r * cos θ = s` in the elliptic regime `s ^ 2 + 4 * t < 0`. -/
theorem two_mul_horadamEllipticModulus_mul_cos {s t : ℝ} (hΔ : s ^ 2 + 4 * t < 0) :
    2 * horadamEllipticModulus t * Real.cos (horadamEllipticAngle s t) = s := by
  have ht : t < 0 := by nlinarith [sq_nonneg s]
  have hr : 0 < horadamEllipticModulus t := horadamEllipticModulus_pos ht
  rcases neg_one_lt_and_lt_one_of_disc_neg hΔ with ⟨h1, h2⟩
  rw [horadamEllipticAngle, Real.cos_arccos h1.le h2.le]
  exact mul_div_cancel₀ s (by positivity)

/-- Positivity of `Real.sin (horadamEllipticAngle s t)` in the elliptic regime
`s ^ 2 + 4 * t < 0`. -/
theorem sin_horadamEllipticAngle_pos {s t : ℝ} (hΔ : s ^ 2 + 4 * t < 0) :
    0 < Real.sin (horadamEllipticAngle s t) := by
  rcases neg_one_lt_and_lt_one_of_disc_neg hΔ with ⟨h1, h2⟩
  rw [horadamEllipticAngle, Real.sin_arccos]
  exact Real.sqrt_pos.mpr (by nlinarith)

/-- **Elliptic real Horadam formula.** Whenever `s ^ 2 + 4 * t < 0`, `horadam a b s t (n + 1)`
admits the exact trigonometric representation with modulus `horadamEllipticModulus t` and angle
`horadamEllipticAngle s t`. -/
theorem horadam_real_elliptic_succ (a b : ℝ) {s t : ℝ} (hΔ : s ^ 2 + 4 * t < 0) (n : ℕ) :
    horadam a b s t (n + 1) =
      horadamEllipticModulus t ^ n *
        (b * (Real.sin ((n + 1 : ℕ) * horadamEllipticAngle s t) /
            Real.sin (horadamEllipticAngle s t)) -
          a * horadamEllipticModulus t *
            (Real.sin (n * horadamEllipticAngle s t) /
              Real.sin (horadamEllipticAngle s t))) := by
  have ht : t < 0 := by nlinarith [sq_nonneg s]
  have hcos := two_mul_horadamEllipticModulus_mul_cos hΔ
  have htsq : -(horadamEllipticModulus t ^ 2) = t := by
    rw [horadamEllipticModulus_sq ht.le, neg_neg]
  have h := horadam_trig_succ a b (horadamEllipticModulus t) (horadamEllipticAngle s t)
    (sin_horadamEllipticAngle_pos hΔ).ne' n
  rwa [hcos, htsq] at h

/-- **Elliptic real Lucas formula.** Whenever `s ^ 2 + 4 * t < 0`,
`horadam 0 1 s t (n + 1) = r ^ n * (Real.sin ((n + 1) * θ) / Real.sin θ)`. -/
theorem horadam_real_elliptic_zero_one_succ {s t : ℝ} (hΔ : s ^ 2 + 4 * t < 0) (n : ℕ) :
    horadam 0 1 s t (n + 1) =
      horadamEllipticModulus t ^ n *
        (Real.sin ((n + 1 : ℕ) * horadamEllipticAngle s t) /
          Real.sin (horadamEllipticAngle s t)) := by
  simpa using horadam_real_elliptic_succ 0 1 hΔ n

/-- **Rational-angle singularity criterion for elliptic Lucas sequences (trigonometric form).**
When `r ≠ 0` and `Real.sin θ ≠ 0`, `horadam 0 1 (2 * r * Real.cos θ) (-(r ^ 2))` has a positive
zero index if and only if `θ / Real.pi` is rational. -/
theorem exists_pos_horadam_trig_zero_one_eq_zero_iff_exists_rat {r θ : ℝ} (hr : r ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    (∃ m : ℕ, 0 < m ∧ horadam 0 1 (2 * r * Real.cos θ) (-(r ^ 2)) m = 0) ↔
      ∃ q : ℚ, θ / Real.pi = q := by
  constructor
  · rintro ⟨m, hm, h0⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm.ne'
    have hsinm : Real.sin (((n + 1 : ℕ) : ℝ) * θ) = 0 := by
      simpa using (horadam_trig_eq_zero_iff 0 1 hr hsin n).mp h0
    rcases Real.sin_eq_zero_iff.mp hsinm with ⟨k, hk⟩
    refine ⟨(k : ℚ) / ((n + 1 : ℕ) : ℚ), ?_⟩
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    rw [div_eq_div_iff Real.pi_ne_zero hn]
    push_cast at hk
    linarith
  · rintro ⟨q, hq⟩
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero q.pos.ne'
    refine ⟨q.den, q.pos, ?_⟩
    rw [hn, horadam_trig_eq_zero_iff 0 1 hr hsin n]
    simp only [one_mul, zero_mul]
    rw [← hn]
    have hmul : (q.den : ℝ) * θ = (q.num : ℝ) * Real.pi := by
      have hθ : θ = (q : ℝ) * Real.pi := (div_eq_iff Real.pi_ne_zero).mp hq
      have hqnum : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by
        exact_mod_cast Rat.mul_den_eq_num q
      rw [hθ]
      calc
        (q.den : ℝ) * ((q : ℝ) * Real.pi) = ((q : ℝ) * (q.den : ℝ)) * Real.pi := by ring
        _ = (q.num : ℝ) * Real.pi := by rw [hqnum]
    rw [hmul, Real.sin_int_mul_pi]

/-- **Rational-angle singularity criterion for real elliptic Lucas sequences.** Whenever
`s ^ 2 + 4 * t < 0`, `horadam 0 1 s t` vanishes at some positive index `m > 0` if and only if
`horadamEllipticAngle s t / Real.pi` is rational. -/
theorem exists_pos_horadam_zero_one_eq_zero_iff_exists_rat {s t : ℝ} (hΔ : s ^ 2 + 4 * t < 0) :
    (∃ m : ℕ, 0 < m ∧ horadam 0 1 s t m = 0) ↔
      ∃ q : ℚ, horadamEllipticAngle s t / Real.pi = q := by
  have ht : t < 0 := by nlinarith [sq_nonneg s]
  have hr : horadamEllipticModulus t ≠ 0 := (horadamEllipticModulus_pos ht).ne'
  have hsin : Real.sin (horadamEllipticAngle s t) ≠ 0 := (sin_horadamEllipticAngle_pos hΔ).ne'
  have hcos := two_mul_horadamEllipticModulus_mul_cos hΔ
  have htsq : -(horadamEllipticModulus t ^ 2) = t := by
    rw [horadamEllipticModulus_sq ht.le, neg_neg]
  have h := exists_pos_horadam_trig_zero_one_eq_zero_iff_exists_rat hr hsin
  rwa [hcos, htsq] at h

end RealElliptic

/-! ### Non-vacuity and non-tautology witnesses on `ℤ` and `ℝ` -/

/-- Hyperbolic witness on `ℤ`: `horadam 0 1 1 1` is the Fibonacci sequence. -/
example (n : ℕ) : horadam (0 : ℤ) 1 1 1 n = Nat.fib n := by
  rw [horadam_zero_one_eq_lucasU, lucasU_one_neg_one_eq_fib]

/-- Active hyperbolic witness on `ℝ`: `(s, t) = (1, 1)` has `Δ = 5 > 0` and distinct real roots. -/
example : 0 < (1 : ℝ) ^ 2 + 4 * 1 ∧ horadamRootPlus 1 1 ≠ horadamRootMinus 1 1 :=
  ⟨by norm_num, horadamRootPlus_ne_horadamRootMinus (by norm_num)⟩

/-- Contractive parabolic witness on `ℝ`: `horadam 0 1 1 (-(1 / 4))` converges to `0`. -/
example : Filter.Tendsto (fun n ↦ horadam (0 : ℝ) 1 1 (-(1 / 4 : ℝ)) n) Filter.atTop (nhds 0) := by
  have h := tendsto_horadam_parabolic_zero_one_of_abs_lt_one (ρ := (1 / 2 : ℝ)) (by norm_num)
  have hpar : (fun n ↦ horadam (0 : ℝ) 1 (2 * (1 / 2 : ℝ)) (-((1 / 2 : ℝ) ^ 2)) n) =
      (fun n ↦ horadam (0 : ℝ) 1 1 (-(1 / 4 : ℝ)) n) := by
    funext n
    norm_num
  rwa [hpar] at h

/-- Singular parabolic non-Ward witness on `ℝ`: `horadam 2 1 2 (-1)` vanishes precisely at
`n = 2`. -/
example (n : ℕ) : horadam (2 : ℝ) 1 2 (-1) n = 0 ↔ n = 2 := by
  have h := horadam_parabolic_eq_zero_iff_eq_div (2 : ℝ) 1 (ρ := 1) (by norm_num) (by norm_num) n
  norm_num at h
  exact h.trans (by exact_mod_cast Iff.rfl)

/-- Regular parabolic non-Ward witness on `ℝ`: `horadam 1 2 2 (-1)` has no zero indices. -/
example (n : ℕ) : horadam (1 : ℝ) 2 2 (-1) n ≠ 0 := by
  intro h0
  have h0' : horadam (1 : ℝ) 2 (2 * 1) (-(1 ^ 2)) n = 0 := by
    simpa [show (2 : ℝ) * 1 = 2 by norm_num, show -((1 : ℝ) ^ 2) = -1 by norm_num] using h0
  have h := (horadam_parabolic_eq_zero_iff (1 : ℝ) 2 (ρ := 1) (by norm_num) n).mp h0'
  have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

/-- Singular elliptic Ward witness on `ℝ`: `(s, t) = (0, -1)` has `θ = π / 2` and vanishes at
`m = 2`. -/
example : (∃ m : ℕ, 0 < m ∧ horadam (0 : ℝ) 1 0 (-1) m = 0) ∧
    (∃ q : ℚ, horadamEllipticAngle 0 (-1) / Real.pi = q) := by
  have h1 : ∃ m : ℕ, 0 < m ∧ horadam (0 : ℝ) 1 0 (-1) m = 0 := by
    refine ⟨2, by norm_num, ?_⟩
    simp
  exact ⟨h1, (exists_pos_horadam_zero_one_eq_zero_iff_exists_rat (by norm_num)).mp h1⟩

/-- Singular elliptic Ward witness on `ℝ`: `(s, t) = (1, -1)` has `θ = π / 3` and vanishes at
`m = 3`. -/
example : ∃ m : ℕ, 0 < m ∧ horadam (0 : ℝ) 1 1 (-1) m = 0 := by
  refine ⟨3, by norm_num, ?_⟩
  simp [horadam_add_two]

/-- Regular elliptic non-Ward witness on `ℝ`: for the same elliptic parameters `(s, t) = (0, -1)`
whose Ward sequence vanishes at `m = 2`, `horadam 1 1 0 (-1)` never vanishes. -/
example (n : ℕ) : horadam (1 : ℝ) 1 0 (-1) n ≠ 0 := by
  have hsq : horadam (1 : ℝ) 1 0 (-1) n ^ 2 = 1 := by
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more n ih0 _ =>
      rw [horadam_add_two]
      simpa using ih0
  intro h0
  rw [h0] at hsq
  norm_num at hsq

end LinearRecurrence

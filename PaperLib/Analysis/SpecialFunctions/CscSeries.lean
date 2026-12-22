module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

import PaperLib.Analysis.SpecialFunctions.HyperbolicSecant
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-!
# Cosecant Partial-Fraction Series, Differential Recurrence, and Bivariate Polynomials

This module develops the family of alternating cosecant partial-fraction series
`Complex.cscSeries k ω`, defined for `k ≥ 1` by
`2 ^ (k - 1) * ∑' n : ℤ, (-1) ^ n * ω ^ k / (ω ^ 2 - (π * n) ^ 2) ^ k` and `0` for `k = 0`.
On the pole-free open domain `{ω : ℂ | ω / π ∈ Complex.integerComplement}`, we prove absolute
summability, identify the base case `k = 1` with `csc ω = (Complex.sin ω)⁻¹` via
`cot (ω / 2) - cot ω` and Mathlib's `cot_series_rep`, establish termwise complex differentiation
and the differential recurrence `cscSeries (k + 1) ω = ω⁻¹ * cscSeries k ω - k⁻¹ * deriv ...`,
and prove by induction that `cscSeries (k + 1) ω` admits a closed-form bivariate integer polynomial
expansion in `cot ω` and `csc ω` divided by `ω ^ r`, verified explicitly through `k = 6`.

## Main declarations

* `Complex.cscSeries`, `Complex.cscSeries_def`, `Complex.cscSeries_zero`, `Complex.cscSeries_succ`,
  `Complex.cscSeries_of_one_le`: definition and basic recursion properties.
* `Complex.div_pi_mem_integerComplement_iff_sq_ne`, `Complex.sq_sub_pi_mul_sq_ne_zero`,
  `Complex.sub_pi_mul_ne_zero`, `Complex.ne_zero_of_div_pi_mem_integerComplement`,
  `Complex.div_pi_mem_integerComplement_iff_sin_ne_zero`,
  `Complex.sin_ne_zero_of_div_pi_mem_integerComplement`,
  `Complex.half_div_pi_mem_integerComplement`,
  `Complex.sin_half_ne_zero_of_div_pi_mem_integerComplement`,
  `Complex.isOpen_div_pi_mem_integerComplement`, `Complex.summable_norm_cscSeries_term`,
  `Complex.summable_cscSeries_term`: pole-free domain characterizations and absolute summability.
* `Complex.sin_inv_eq_cot_half_sub_cot`, `Complex.cscSeries_one`: cosecant half-angle cotangent
  identity and base evaluation `cscSeries 1 ω = (Complex.sin ω)⁻¹`.
* `Complex.differentiableOn_cscSeries`, `Complex.hasDerivAt_cscSeries`,
  `Complex.cscSeries_add_one_eq`: holomorphy and the differential recurrence on the pole-free set.
* `Complex.bivariateDerivS`, `Complex.cscSeriesTrigStep`, `Complex.cscSeriesCoeffPoly`,
  `Complex.evalBivariateIntPoly`: formal `∂_S` derivation, trigonometric differential step
  operator, bivariate integer coefficient polynomials `b_{r, k}`, and evaluation homomorphism.
* `Complex.hasDerivAt_sin_inv`, `Complex.hasDerivAt_evalBivariateIntPoly`,
  `Complex.hasDerivAt_evalBivariateIntPoly_cot_csc`,
  `Complex.hasDerivAt_sin_inv_mul_evalBivariateIntPoly`, `Complex.cscSeries_succ_eq_sum`:
  chain rule for `cot ω` and `(sin ω)⁻¹` and the general bivariate polynomial expansion.
* `Complex.cscSeriesCoeffPoly_zero_zero` through `Complex.cscSeriesCoeffPoly_six_six`,
  `Complex.cscSeries_two` through `Complex.cscSeries_seven`, `Complex.cscSeries_one_pi_div_two`,
  `Complex.cscSeries_two_pi_div_four`, `Complex.sin_intCast_mul_pi`,
  `Complex.not_intCast_mul_pi_div_pi_mem_integerComplement`: explicit polynomial table for
  `0 ≤ r ≤ k ≤ 6`, explicit trigonometric formulas, and concrete non-tautology/pole witnesses.

## References

* R B Paris, *An asymptotic approximation for the Riemann zeta function revisited*,
  arXiv:2203.07863 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Nat Real Topology

namespace Complex

/-! ### Definition, pole-free domain, and absolute summability -/

/-- The `k`-th alternating cosecant partial-fraction series, defined as `0` for `k = 0` and as
`2 ^ (k - 1) * ∑' n : ℤ, (-1) ^ n * ω ^ k / (ω ^ 2 - (π * n) ^ 2) ^ k` for `k ≥ 1`. -/
def cscSeries (k : ℕ) (ω : ℂ) : ℂ :=
  if k = 0 then 0
  else (2 : ℂ) ^ (k - 1) *
    ∑' n : ℤ, (-1 : ℂ) ^ n * ω ^ k / (ω ^ 2 - ((Real.pi : ℂ) * n) ^ 2) ^ k

/-- Definitional unfolding lemma for `Complex.cscSeries`. -/
theorem cscSeries_def (k : ℕ) (ω : ℂ) :
    cscSeries k ω =
      if k = 0 then 0
      else (2 : ℂ) ^ (k - 1) *
        ∑' n : ℤ, (-1 : ℂ) ^ n * ω ^ k / (ω ^ 2 - ((Real.pi : ℂ) * n) ^ 2) ^ k :=
  rfl

/-- At order `k = 0`, `Complex.cscSeries 0 ω = 0`. -/
@[simp, grind =]
theorem cscSeries_zero (ω : ℂ) : cscSeries 0 ω = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Unfolding `Complex.cscSeries` at successor order `k + 1`. -/
theorem cscSeries_succ (k : ℕ) (ω : ℂ) :
    cscSeries (k + 1) ω =
      (2 : ℂ) ^ k *
        ∑' n : ℤ, (-1 : ℂ) ^ n * ω ^ (k + 1) / (ω ^ 2 - ((Real.pi : ℂ) * n) ^ 2) ^ (k + 1) := by
  simp [cscSeries_def]

/-- Unfolding `Complex.cscSeries` for `1 ≤ k`. -/
theorem cscSeries_of_one_le {k : ℕ} (hk : 1 ≤ k) (ω : ℂ) :
    cscSeries k ω =
      (2 : ℂ) ^ (k - 1) *
        ∑' n : ℤ, (-1 : ℂ) ^ n * ω ^ k / (ω ^ 2 - ((Real.pi : ℂ) * n) ^ 2) ^ k :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

private lemma pi_ofReal_ne_zero : (Real.pi : ℂ) ≠ 0 :=
  ofReal_ne_zero.mpr Real.pi_ne_zero

/-- `ω / π ∈ integerComplement` holds if and only if `ω ^ 2 ≠ (π * n) ^ 2` for every `n : ℤ`. -/
theorem div_pi_mem_integerComplement_iff_sq_ne {ω : ℂ} :
    ω / (Real.pi : ℂ) ∈ integerComplement ↔ ∀ n : ℤ, ω ^ 2 ≠ ((Real.pi : ℂ) * n) ^ 2 := by
  rw [mem_integerComplement_iff]
  push Not
  constructor
  · intro h n hsq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · exact h n (by rw [hpos, mul_div_cancel_left₀ _ pi_ofReal_ne_zero])
    · exact h (-n) (by rw [hneg, Int.cast_neg, neg_eq_iff_eq_neg]; field_simp [pi_ofReal_ne_zero])
  · intro h n hn
    apply h n
    have hω : ω = (Real.pi : ℂ) * n := by
      rw [← mul_div_cancel₀ ω pi_ofReal_ne_zero, ← hn, mul_comm]
    rw [hω]

/-- On the pole-free domain `ω / π ∈ integerComplement`, `ω ^ 2 - (π * n) ^ 2 ≠ 0` for all
`n : ℤ`. -/
theorem sq_sub_pi_mul_sq_ne_zero {ω : ℂ} (hω : ω / (Real.pi : ℂ) ∈ integerComplement) (n : ℤ) :
    ω ^ 2 - ((Real.pi : ℂ) * n) ^ 2 ≠ 0 :=
  sub_ne_zero.mpr (div_pi_mem_integerComplement_iff_sq_ne.mp hω n)

/-- On the pole-free domain `ω / π ∈ integerComplement`, `ω - π * n ≠ 0` for all `n : ℤ`. -/
theorem sub_pi_mul_ne_zero {ω : ℂ} (hω : ω / (Real.pi : ℂ) ∈ integerComplement) (n : ℤ) :
    ω - (Real.pi : ℂ) * n ≠ 0 := by
  intro h
  apply div_pi_mem_integerComplement_iff_sq_ne.mp hω n
  rw [sub_eq_zero.mp h]

/-- Every point `ω` with `ω / π ∈ integerComplement` is nonzero. -/
theorem ne_zero_of_div_pi_mem_integerComplement {ω : ℂ}
    (hω : ω / (Real.pi : ℂ) ∈ integerComplement) : ω ≠ 0 := by
  simpa using sub_pi_mul_ne_zero hω 0

/-- `ω / π ∈ integerComplement` is equivalent to `Complex.sin ω ≠ 0`. -/
theorem div_pi_mem_integerComplement_iff_sin_ne_zero {ω : ℂ} :
    ω / (Real.pi : ℂ) ∈ integerComplement ↔ Complex.sin ω ≠ 0 := by
  rw [mem_integerComplement_iff, Complex.sin_ne_zero_iff]
  push Not
  constructor
  · intro h k hk
    exact h k (by rw [hk, mul_div_cancel_right₀ _ pi_ofReal_ne_zero])
  · intro h k hk
    exact h k (by rw [← div_mul_cancel₀ ω pi_ofReal_ne_zero, ← hk])

/-- On `ω / π ∈ integerComplement`, `Complex.sin ω ≠ 0`. -/
theorem sin_ne_zero_of_div_pi_mem_integerComplement {ω : ℂ}
    (hω : ω / (Real.pi : ℂ) ∈ integerComplement) : Complex.sin ω ≠ 0 :=
  div_pi_mem_integerComplement_iff_sin_ne_zero.mp hω

/-- Halving preserves the pole-free domain: if `ω / π ∈ integerComplement`, then
`(ω / 2) / π ∈ integerComplement`. -/
theorem half_div_pi_mem_integerComplement {ω : ℂ}
    (hω : ω / (Real.pi : ℂ) ∈ integerComplement) :
    (ω / 2) / (Real.pi : ℂ) ∈ integerComplement := by
  rintro ⟨n, hn⟩
  apply hω
  refine ⟨2 * n, ?_⟩
  push_cast
  linear_combination 2 * hn

/-- On `ω / π ∈ integerComplement`, `Complex.sin (ω / 2) ≠ 0`. -/
theorem sin_half_ne_zero_of_div_pi_mem_integerComplement {ω : ℂ}
    (hω : ω / (Real.pi : ℂ) ∈ integerComplement) : Complex.sin (ω / 2) ≠ 0 :=
  sin_ne_zero_of_div_pi_mem_integerComplement (half_div_pi_mem_integerComplement hω)

/-- The pole-free domain `{ω : ℂ | ω / π ∈ integerComplement}` is open in `ℂ`. -/
theorem isOpen_div_pi_mem_integerComplement :
    IsOpen {ω : ℂ | ω / (Real.pi : ℂ) ∈ integerComplement} :=
  isOpen_compl_range_intCast.preimage (continuous_id.div_const (Real.pi : ℂ))

private noncomputable def cscTermCore (k : ℕ) (ω : ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ n * ω ^ k / (ω ^ 2 - ((Real.pi : ℂ) * n) ^ 2) ^ k

private noncomputable def cscTermDerivCore (k : ℕ) (ω : ℂ) (n : ℤ) : ℂ :=
  -((-1 : ℂ) ^ n * (k : ℂ) * ω ^ (k - 1) * (ω ^ 2 + ((Real.pi : ℂ) * n) ^ 2) /
    (ω ^ 2 - ((Real.pi : ℂ) * n) ^ 2) ^ (k + 1))

private lemma eventually_cofinite_natAbs_gt (N : ℕ) :
    ∀ᶠ n : ℤ in Filter.cofinite, N < n.natAbs := by
  rw [Filter.eventually_cofinite]
  refine (Set.finite_Icc (-(N : ℤ)) (N : ℤ)).subset fun n hn ↦ ?_
  have hle : n.natAbs ≤ N := Nat.le_of_not_lt hn
  exact ⟨by omega, by omega⟩

private lemma cscTerm_uniform_tail_bound {k : ℕ} (hk : 1 ≤ k) {R : ℝ} (hR : 0 ≤ R) :
    ∃ N : ℕ, ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ n : ℤ, N < n.natAbs → ∀ ω : ℂ, ‖ω‖ ≤ R →
        ‖cscTermCore k ω n‖ ≤ C₁ * (1 / (n : ℝ) ^ (2 * k)) ∧
          ‖cscTermDerivCore k ω n‖ ≤ C₂ * (1 / (n : ℝ) ^ (2 * k)) := by
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * R / Real.pi)
  let N : ℕ := max 1 N0
  let c0 : ℝ := ((1 / 2 : ℝ) * Real.pi ^ 2) ^ k
  let c1 : ℝ := ((1 / 2 : ℝ) * Real.pi ^ 2) ^ (k + 1)
  refine ⟨N, R ^ k / c0, (k : ℝ) * R ^ (k - 1) * (R ^ 2 + Real.pi ^ 2) / c1,
    by positivity, by positivity, fun n hn ω hω ↦ ?_⟩
  have hN1 : 1 ≤ n.natAbs := (lt_of_le_of_lt (le_max_left 1 N0) hn).le
  have hNpi : 2 * R / Real.pi < (n.natAbs : ℝ) :=
    hN0.trans (Nat.cast_lt.mpr ((le_max_right 1 N0).trans_lt hn))
  have h2R : 2 * R ≤ Real.pi * (n.natAbs : ℝ) :=
    (div_lt_iff₀' Real.pi_pos).mp hNpi |>.le
  have hω_half : ‖ω‖ ≤ Real.pi * (n.natAbs : ℝ) / 2 := by linarith
  have hna_sq : (n.natAbs : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
    rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
  have hn_sq_ge_one : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [← hna_sq]
    exact_mod_cast Nat.one_le_pow 2 n.natAbs hN1
  have hpin_norm : ‖((Real.pi : ℂ) * n) ^ 2‖ = Real.pi ^ 2 * (n : ℝ) ^ 2 := by
    rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      Complex.norm_intCast, mul_pow, sq_abs]
  have hω_sq : ‖ω ^ 2‖ ≤ (1 / 4 : ℝ) * (Real.pi ^ 2 * (n : ℝ) ^ 2) := by
    rw [norm_pow]
    calc ‖ω‖ ^ 2 ≤ (Real.pi * (n.natAbs : ℝ) / 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hω_half 2
      _ = (1 / 4 : ℝ) * (Real.pi ^ 2 * (n.natAbs : ℝ) ^ 2) := by ring
      _ = (1 / 4 : ℝ) * (Real.pi ^ 2 * (n : ℝ) ^ 2) := by rw [hna_sq]
  have hden_base : (1 / 2 : ℝ) * Real.pi ^ 2 * (n : ℝ) ^ 2 ≤
      ‖ω ^ 2 - ((Real.pi : ℂ) * n) ^ 2‖ := by
    have hsub := norm_sub_norm_le (((Real.pi : ℂ) * n) ^ 2) (ω ^ 2)
    rw [norm_sub_rev, hpin_norm] at hsub
    calc (1 / 2 : ℝ) * Real.pi ^ 2 * (n : ℝ) ^ 2
        = Real.pi ^ 2 * (n : ℝ) ^ 2 - (1 / 4 : ℝ) * (Real.pi ^ 2 * (n : ℝ) ^ 2) -
            (1 / 4 : ℝ) * (Real.pi ^ 2 * (n : ℝ) ^ 2) := by ring
      _ ≤ Real.pi ^ 2 * (n : ℝ) ^ 2 - ‖ω ^ 2‖ := by
          have hnn : 0 ≤ (1 / 4 : ℝ) * (Real.pi ^ 2 * (n : ℝ) ^ 2) := by positivity
          linarith
      _ ≤ ‖ω ^ 2 - ((Real.pi : ℂ) * n) ^ 2‖ := hsub
  have hden_pos : 0 < (1 / 2 : ℝ) * Real.pi ^ 2 * (n : ℝ) ^ 2 := by
    have : 0 < (n : ℝ) ^ 2 := by linarith
    positivity
  have hden_k : c0 * (n : ℝ) ^ (2 * k) ≤ ‖(ω ^ 2 - ((Real.pi : ℂ) * n) ^ 2) ^ k‖ := by
    rw [norm_pow]
    calc c0 * (n : ℝ) ^ (2 * k)
        = ((1 / 2 : ℝ) * Real.pi ^ 2 * (n : ℝ) ^ 2) ^ k := by
          simp only [c0, mul_pow, ← pow_mul]
      _ ≤ ‖ω ^ 2 - ((Real.pi : ℂ) * n) ^ 2‖ ^ k :=
          pow_le_pow_left₀ hden_pos.le hden_base k
  have hden_k1 : c1 * (n : ℝ) ^ (2 * k + 2) ≤
      ‖(ω ^ 2 - ((Real.pi : ℂ) * n) ^ 2) ^ (k + 1)‖ := by
    rw [norm_pow]
    calc c1 * (n : ℝ) ^ (2 * k + 2)
        = ((1 / 2 : ℝ) * Real.pi ^ 2 * (n : ℝ) ^ 2) ^ (k + 1) := by
          simp only [c1, mul_pow, ← pow_mul, mul_add, mul_one]
      _ ≤ ‖ω ^ 2 - ((Real.pi : ℂ) * n) ^ 2‖ ^ (k + 1) :=
          pow_le_pow_left₀ hden_pos.le hden_base (k + 1)
  have hneg1 : ‖(-1 : ℂ) ^ n‖ = 1 := by
    rw [norm_zpow, norm_neg, norm_one, one_zpow]
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by linarith
  have hn_ne : (n : ℝ) ≠ 0 := by
    intro h
    rw [h] at hn_sq_ge_one
    norm_num at hn_sq_ge_one
  have hc0_pos : 0 < c0 := by positivity
  have hc1_pos : 0 < c1 := by positivity
  have hnk_pos : 0 < c0 * (n : ℝ) ^ (2 * k) := by
    rw [pow_mul]
    exact mul_pos hc0_pos (pow_pos hn2_pos k)
  have hnk1_pos : 0 < c1 * (n : ℝ) ^ (2 * k + 2) := by
    rw [pow_add, pow_mul]
    exact mul_pos hc1_pos (mul_pos (pow_pos hn2_pos k) hn2_pos)
  constructor
  · rw [cscTermCore, norm_div, norm_mul, hneg1, one_mul, norm_pow]
    calc ‖ω‖ ^ k / ‖(ω ^ 2 - ((Real.pi : ℂ) * n) ^ 2) ^ k‖
        ≤ R ^ k / (c0 * (n : ℝ) ^ (2 * k)) :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hω k) hnk_pos hden_k
      _ = (R ^ k / c0) * (1 / (n : ℝ) ^ (2 * k)) := by ring
  · rw [cscTermDerivCore, norm_neg, norm_div, norm_mul, norm_mul, norm_mul, hneg1, one_mul,
      Complex.norm_natCast, norm_pow]
    have hnum_sq : ‖ω ^ 2 + ((Real.pi : ℂ) * n) ^ 2‖ ≤
        (R ^ 2 + Real.pi ^ 2) * (n : ℝ) ^ 2 := by
      calc ‖ω ^ 2 + ((Real.pi : ℂ) * n) ^ 2‖
          ≤ ‖ω ^ 2‖ + ‖((Real.pi : ℂ) * n) ^ 2‖ := norm_add_le _ _
        _ = ‖ω‖ ^ 2 + Real.pi ^ 2 * (n : ℝ) ^ 2 := by rw [norm_pow, hpin_norm]
        _ ≤ R ^ 2 * (n : ℝ) ^ 2 + Real.pi ^ 2 * (n : ℝ) ^ 2 := by
            have hR2 : R ^ 2 ≤ R ^ 2 * (n : ℝ) ^ 2 :=
              le_mul_of_one_le_right (sq_nonneg R) hn_sq_ge_one
            have hω2 : ‖ω‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hω 2
            linarith
        _ = (R ^ 2 + Real.pi ^ 2) * (n : ℝ) ^ 2 := by ring
    have hnum : (k : ℝ) * ‖ω‖ ^ (k - 1) * ‖ω ^ 2 + ((Real.pi : ℂ) * n) ^ 2‖ ≤
        (k : ℝ) * R ^ (k - 1) * ((R ^ 2 + Real.pi ^ 2) * (n : ℝ) ^ 2) := by
      gcongr
    calc (k : ℝ) * ‖ω‖ ^ (k - 1) * ‖ω ^ 2 + ((Real.pi : ℂ) * n) ^ 2‖ /
          ‖(ω ^ 2 - ((Real.pi : ℂ) * n) ^ 2) ^ (k + 1)‖
        ≤ (k : ℝ) * R ^ (k - 1) * ((R ^ 2 + Real.pi ^ 2) * (n : ℝ) ^ 2) /
            (c1 * (n : ℝ) ^ (2 * k + 2)) :=
          div_le_div₀ (by positivity) hnum hnk1_pos hden_k1
      _ = ((k : ℝ) * R ^ (k - 1) * (R ^ 2 + Real.pi ^ 2) / c1) * (1 / (n : ℝ) ^ (2 * k)) := by
          rw [pow_add, pow_two]
          field_simp [hc1_pos.ne', hn_ne]

/-- For `1 ≤ k`, the norms of the terms of `Complex.cscSeries` are summable over `ℤ` for every
`ω : ℂ` (at poles `ω ∈ π * ℤ`, only finitely many summands involve totalized division). -/
theorem summable_norm_cscSeries_term {k : ℕ} (hk : 1 ≤ k) (ω : ℂ) :
    Summable fun n : ℤ ↦
      ‖(-1 : ℂ) ^ n * ω ^ k / (ω ^ 2 - ((Real.pi : ℂ) * n) ^ 2) ^ k‖ := by
  obtain ⟨N, C₁, _, _, _, hbound⟩ := cscTerm_uniform_tail_bound hk (norm_nonneg ω)
  have hsum : Summable fun n : ℤ ↦ C₁ * (1 / (n : ℝ) ^ (2 * k)) :=
    (Real.summable_one_div_int_pow.mpr (by omega : 1 < 2 * k)).mul_left C₁
  refine hsum.of_norm_bounded_eventually ?_
  filter_upwards [eventually_cofinite_natAbs_gt N] with n hn
  simpa [cscTermCore] using (hbound n hn ω le_rfl).1

/-- For `1 ≤ k`, the series defining `Complex.cscSeries k ω` is summable over `ℤ` for every
`ω : ℂ`. -/
theorem summable_cscSeries_term {k : ℕ} (hk : 1 ≤ k) (ω : ℂ) :
    Summable fun n : ℤ ↦
      (-1 : ℂ) ^ n * ω ^ k / (ω ^ 2 - ((Real.pi : ℂ) * n) ^ 2) ^ k :=
  (summable_norm_cscSeries_term hk ω).of_norm

/-! ### Base case `k = 1`: cosecant cotangent-difference and partial-fraction identity -/

/-- Half-angle trigonometric identity `csc ω = cot (ω / 2) - cot ω` on the pole-free domain. -/
theorem sin_inv_eq_cot_half_sub_cot {ω : ℂ} (hω : ω / (Real.pi : ℂ) ∈ integerComplement) :
    (Complex.sin ω)⁻¹ = Complex.cot (ω / 2) - Complex.cot ω := by
  have hsin : Complex.sin ω ≠ 0 := sin_ne_zero_of_div_pi_mem_integerComplement hω
  have hsin2 : Complex.sin (ω / 2) ≠ 0 := sin_half_ne_zero_of_div_pi_mem_integerComplement hω
  rw [Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin, inv_eq_one_div]
  field_simp [hsin, hsin2]
  have hsub := Complex.sin_sub ω (ω / 2)
  rw [show ω - ω / 2 = ω / 2 by ring] at hsub
  linear_combination hsub

private lemma cotTerm_div_pi_eq {ω : ℂ} (hω : ω / (Real.pi : ℂ) ∈ integerComplement) (m : ℕ) :
    cotTerm (ω / (Real.pi : ℂ)) m / (Real.pi : ℂ) =
      2 * (ω / (ω ^ 2 - ((Real.pi : ℂ) * ((m : ℂ) + 1)) ^ 2)) := by
  have h1 : ω - (Real.pi : ℂ) * ((m : ℂ) + 1) ≠ 0 := by
    rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring]
    exact sub_pi_mul_ne_zero hω (m + 1 : ℕ)
  have h2 : ω + (Real.pi : ℂ) * ((m : ℂ) + 1) ≠ 0 := by
    rw [show ω + (Real.pi : ℂ) * ((m : ℂ) + 1) =
        ω - (Real.pi : ℂ) * (-((m + 1 : ℕ) : ℤ) : ℤ) by push_cast; ring]
    exact sub_pi_mul_ne_zero hω (-((m + 1 : ℕ) : ℤ))
  have hx1 : ω / (Real.pi : ℂ) - ((m : ℂ) + 1) =
      (ω - (Real.pi : ℂ) * ((m : ℂ) + 1)) / (Real.pi : ℂ) := by
    field_simp [pi_ofReal_ne_zero]
  have hx2 : ω / (Real.pi : ℂ) + ((m : ℂ) + 1) =
      (ω + (Real.pi : ℂ) * ((m : ℂ) + 1)) / (Real.pi : ℂ) := by
    field_simp [pi_ofReal_ne_zero]
  have hmul : (ω - (Real.pi : ℂ) * ((m : ℂ) + 1)) * (ω + (Real.pi : ℂ) * ((m : ℂ) + 1)) =
      ω ^ 2 - ((Real.pi : ℂ) * ((m : ℂ) + 1)) ^ 2 := by
    ring
  rw [cotTerm, hx1, hx2, one_div_div, one_div_div, div_add_div _ _ h1 h2, hmul]
  field_simp [pi_ofReal_ne_zero]
  ring

private lemma cotTerm_half_div_two_eq (x : ℂ) (m : ℕ) :
    cotTerm (x / 2) m = 2 * cotTerm x (2 * m + 1) := by
  have h1 : x / 2 - ((m : ℂ) + 1) = (x - ((2 * m + 1 : ℕ) + 1 : ℂ)) / 2 := by
    push_cast; ring
  have h2 : x / 2 + ((m : ℂ) + 1) = (x + ((2 * m + 1 : ℕ) + 1 : ℂ)) / 2 := by
    push_cast; ring
  rw [cotTerm, cotTerm, h1, h2, one_div_div, one_div_div]
  ring

/-- Base case `k = 1`: `Complex.cscSeries 1 ω = (Complex.sin ω)⁻¹` for every `ω` with
`ω / π ∈ integerComplement`. -/
theorem cscSeries_one {ω : ℂ} (hω : ω / (Real.pi : ℂ) ∈ integerComplement) :
    cscSeries 1 ω = (Complex.sin ω)⁻¹ := by
  have hx2 : (ω / 2) / (Real.pi : ℂ) ∈ integerComplement :=
    half_div_pi_mem_integerComplement hω
  have hall : HasSum (fun m : ℕ ↦ cotTerm (ω / (Real.pi : ℂ)) m / (Real.pi : ℂ))
      (Complex.cot ω - 1 / ω) := by
    have hcot := (summable_cotTerm hω).hasSum.div_const (Real.pi : ℂ)
    rw [← cot_series_rep' hω] at hcot
    have hlim :
        ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (ω / (Real.pi : ℂ))) -
          1 / (ω / (Real.pi : ℂ))) / (Real.pi : ℂ) = Complex.cot ω - 1 / ω := by
      field_simp [pi_ofReal_ne_zero]
    rwa [hlim] at hcot
  have hodd : HasSum (fun m : ℕ ↦ cotTerm (ω / (Real.pi : ℂ)) (2 * m + 1) / (Real.pi : ℂ))
      ((Complex.cot (ω / 2) - 2 / ω) / 2) := by
    have hcot2 := ((summable_cotTerm hx2).hasSum.div_const (Real.pi : ℂ)).div_const 2
    rw [← cot_series_rep' hx2] at hcot2
    have hfn :
        (fun m : ℕ ↦ cotTerm ((ω / 2) / (Real.pi : ℂ)) m / (Real.pi : ℂ) / 2) =
          fun m : ℕ ↦ cotTerm (ω / (Real.pi : ℂ)) (2 * m + 1) / (Real.pi : ℂ) := by
      ext m
      rw [show (ω / 2) / (Real.pi : ℂ) = (ω / (Real.pi : ℂ)) / 2 by ring,
        cotTerm_half_div_two_eq]
      ring
    have hlim :
        ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((ω / 2) / (Real.pi : ℂ))) -
          1 / ((ω / 2) / (Real.pi : ℂ))) / (Real.pi : ℂ) / 2 =
            (Complex.cot (ω / 2) - 2 / ω) / 2 := by
      field_simp [pi_ofReal_ne_zero]
    rwa [hfn, hlim] at hcot2
  have heven : HasSum (fun m : ℕ ↦ cotTerm (ω / (Real.pi : ℂ)) (2 * m) / (Real.pi : ℂ))
      (∑' m : ℕ, cotTerm (ω / (Real.pi : ℂ)) (2 * m) / (Real.pi : ℂ)) :=
    (hall.summable.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))).hasSum
  have heven_eq : ∑' m : ℕ, cotTerm (ω / (Real.pi : ℂ)) (2 * m) / (Real.pi : ℂ) =
      (Complex.cot ω - 1 / ω) - (Complex.cot (ω / 2) - 2 / ω) / 2 := by
    have hu := hall.unique (heven.even_add_odd hodd)
    linear_combination -hu
  let fAlt : ℕ → ℂ := fun m ↦
    2 * (-1 : ℂ) ^ (m + 1) * (ω / (ω ^ 2 - ((Real.pi : ℂ) * ((m : ℂ) + 1)) ^ 2))
  have hfEven :
      (fun r : ℕ ↦ fAlt (2 * r)) =
        fun r : ℕ ↦ -(cotTerm (ω / (Real.pi : ℂ)) (2 * r) / (Real.pi : ℂ)) := by
    ext r
    simp only [fAlt, cotTerm_div_pi_eq hω]
    push_cast
    rw [pow_succ, pow_mul]
    norm_num
  have hfOdd :
      (fun r : ℕ ↦ fAlt (2 * r + 1)) =
        fun r : ℕ ↦ cotTerm (ω / (Real.pi : ℂ)) (2 * r + 1) / (Real.pi : ℂ) := by
    ext r
    simp only [fAlt, cotTerm_div_pi_eq hω]
    push_cast
    rw [show (2 * (r : ℕ) + 1 + 1 : ℕ) = 2 * (r + 1) by omega, pow_mul]
    norm_num
  have halt : HasSum fAlt (Complex.cot (ω / 2) - Complex.cot ω - 1 / ω) := by
    have hev' : HasSum (fun r : ℕ ↦ fAlt (2 * r))
        (-(∑' m : ℕ, cotTerm (ω / (Real.pi : ℂ)) (2 * m) / (Real.pi : ℂ))) := by
      rw [hfEven]
      exact heven.neg
    have hodd' : HasSum (fun r : ℕ ↦ fAlt (2 * r + 1)) ((Complex.cot (ω / 2) - 2 / ω) / 2) := by
      rw [hfOdd]
      exact hodd
    have hcomb := hev'.even_add_odd hodd'
    rw [heven_eq] at hcomb
    convert hcomb using 1
    ring
  let fZ : ℤ → ℂ := fun n ↦ (-1 : ℂ) ^ n * ω / (ω ^ 2 - ((Real.pi : ℂ) * n) ^ 2)
  have hfZ_even : fZ.Even := by
    intro n
    simp only [fZ, Int.cast_neg, mul_neg, neg_sq]
    have hmul : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]
      norm_num
    have hsign : (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := by
      rw [zpow_neg]
      exact inv_eq_of_mul_eq_one_right hmul
    rw [hsign]
  have hfZ_sum : Summable fZ := by
    simpa [fZ] using summable_cscSeries_term le_rfl ω
  have htsum := tsum_int_eq_zero_add_two_mul_tsum_pnat hfZ_even hfZ_sum
  rw [nsmul_eq_mul, Nat.cast_ofNat] at htsum
  have hpnat : (2 : ℂ) * ∑' n : ℕ+, fZ n = Complex.cot (ω / 2) - Complex.cot ω - 1 / ω := by
    rw [tsum_pnat_eq_tsum_succ (f := fun m : ℕ ↦ fZ m), ← tsum_mul_left, ← halt.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    simp only [fZ, fAlt, zpow_natCast]
    push_cast
    ring
  have hzero : fZ 0 = 1 / ω := by
    have hω0 := ne_zero_of_div_pi_mem_integerComplement hω
    simp only [fZ, zpow_zero, one_mul, Int.cast_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero]
    field_simp [hω0]
  rw [cscSeries_succ, pow_zero, one_mul]
  simp only [zero_add, pow_one]
  change ∑' n : ℤ, fZ n = (Complex.sin ω)⁻¹
  rw [htsum, hzero, hpnat, sin_inv_eq_cot_half_sub_cot hω]
  ring

/-! ### Holomorphy and differential recurrence -/

private lemma hasDerivAt_cscTermCore {k : ℕ} (hk : 1 ≤ k) (n : ℤ) {ω : ℂ}
    (hω : ω / (Real.pi : ℂ) ∈ integerComplement) :
    HasDerivAt (fun z ↦ cscTermCore k z n) (cscTermDerivCore k ω n) ω := by
  have hbase_ne : ω ^ 2 - ((Real.pi : ℂ) * n) ^ 2 ≠ 0 := sq_sub_pi_mul_sq_ne_zero hω n
  have hden_ne : (ω ^ 2 - ((Real.pi : ℂ) * n) ^ 2) ^ k ≠ 0 := pow_ne_zero k hbase_ne
  have hnum : HasDerivAt (fun z : ℂ ↦ (-1 : ℂ) ^ n * z ^ k)
      ((-1 : ℂ) ^ n * ((k : ℂ) * ω ^ (k - 1))) ω := by
    simpa [mul_assoc] using (hasDerivAt_pow k ω).const_mul ((-1 : ℂ) ^ n)
  have hbase : HasDerivAt (fun z : ℂ ↦ z ^ 2 - ((Real.pi : ℂ) * n) ^ 2) (2 * ω) ω := by
    simpa using ((hasDerivAt_pow 2 ω).sub_const (((Real.pi : ℂ) * n) ^ 2))
  have hden : HasDerivAt (fun z : ℂ ↦ (z ^ 2 - ((Real.pi : ℂ) * n) ^ 2) ^ k)
      ((k : ℂ) * (ω ^ 2 - ((Real.pi : ℂ) * n) ^ 2) ^ (k - 1) * (2 * ω)) ω :=
    hbase.pow k
  refine (hnum.div hden hden_ne).congr_deriv ?_
  have hω_pow : ω ^ k = ω ^ (k - 1) * ω := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  have hden_pow : (ω ^ 2 - ((Real.pi : ℂ) * n) ^ 2) ^ k =
      (ω ^ 2 - ((Real.pi : ℂ) * n) ^ 2) ^ (k - 1) * (ω ^ 2 - ((Real.pi : ℂ) * n) ^ 2) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  have hden_pow1 : (ω ^ 2 - ((Real.pi : ℂ) * n) ^ 2) ^ (k + 1) =
      (ω ^ 2 - ((Real.pi : ℂ) * n) ^ 2) ^ k * (ω ^ 2 - ((Real.pi : ℂ) * n) ^ 2) :=
    pow_succ _ _
  dsimp only [cscTermDerivCore]
  rw [hden_pow1, hden_pow, hω_pow]
  field_simp [hbase_ne, pow_ne_zero (k - 1) hbase_ne]
  ring

private lemma summableLocallyUniformlyOn_cscTermDerivCore {k : ℕ} (hk : 1 ≤ k) :
    SummableLocallyUniformlyOn (fun n : ℤ ↦ fun ω : ℂ ↦ cscTermDerivCore k ω n)
      {ω : ℂ | ω / (Real.pi : ℂ) ∈ integerComplement} := by
  refine SummableLocallyUniformlyOn.of_locally_bounded_eventually
    isOpen_div_pi_mem_integerComplement fun K _ hKc ↦ ?_
  obtain ⟨R0, hKR⟩ := hKc.isBounded.subset_closedBall 0
  let R : ℝ := max R0 0
  obtain ⟨N, _, C₂, _, _, hbound⟩ := cscTerm_uniform_tail_bound hk (le_max_right R0 0)
  refine ⟨fun n : ℤ ↦ C₂ * (1 / (n : ℝ) ^ (2 * k)),
    (Real.summable_one_div_int_pow.mpr (by omega : 1 < 2 * k)).mul_left C₂, ?_⟩
  filter_upwards [eventually_cofinite_natAbs_gt N] with n hn ω hωK
  have hωR : ‖ω‖ ≤ R := by
    have hmem : ω ∈ Metric.closedBall (0 : ℂ) R0 := hKR hωK
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left R0 0)
  exact (hbound n hn ω hωR).2

/-- Termwise differentiation of `Complex.cscSeries`: for `1 ≤ k` and `ω / π ∈ integerComplement`,
`HasDerivAt (cscSeries k) (k * (ω⁻¹ * cscSeries k ω - cscSeries (k + 1) ω)) ω`. -/
theorem hasDerivAt_cscSeries {k : ℕ} (hk : 1 ≤ k) {ω : ℂ}
    (hω : ω / (Real.pi : ℂ) ∈ integerComplement) :
    HasDerivAt (cscSeries k) ((k : ℂ) * (ω⁻¹ * cscSeries k ω - cscSeries (k + 1) ω)) ω := by
  let U : Set ℂ := {z : ℂ | z / (Real.pi : ℂ) ∈ integerComplement}
  have hU : IsOpen U := isOpen_div_pi_mem_integerComplement
  have hSLU := summableLocallyUniformlyOn_cscTermDerivCore hk
  have htend : HasDerivAt (fun z : ℂ ↦ ∑' n : ℤ, cscTermCore k z n)
      (∑' n : ℤ, cscTermDerivCore k ω n) ω := by
    refine hasDerivAt_of_tendstoLocallyUniformlyOn
      (f := fun (s : Finset ℤ) z ↦ ∑ n ∈ s, cscTermCore k z n)
      hU hSLU.hasSumLocallyUniformlyOn ?_ ?_ hω
    · exact Eventually.of_forall fun s z hz ↦
        HasDerivAt.fun_sum fun n _ ↦ hasDerivAt_cscTermCore hk n hz
    · intro z _
      exact (summable_cscSeries_term hk z).hasSum
  have hmul : HasDerivAt (cscSeries k)
      ((2 : ℂ) ^ (k - 1) * ∑' n : ℤ, cscTermDerivCore k ω n) ω := by
    have hfun : cscSeries k = fun z : ℂ ↦ (2 : ℂ) ^ (k - 1) * ∑' n : ℤ, cscTermCore k z n :=
      funext fun z ↦ cscSeries_of_one_le hk z
    rw [hfun]
    exact htend.const_mul ((2 : ℂ) ^ (k - 1))
  refine hmul.congr_deriv ?_
  have hω0 : ω ≠ 0 := ne_zero_of_div_pi_mem_integerComplement hω
  have hterm (n : ℤ) :
      cscTermDerivCore k ω n =
        (k : ℂ) * (ω⁻¹ * cscTermCore k ω n - 2 * cscTermCore (k + 1) ω n) := by
    let c : ℂ := ((Real.pi : ℂ) * n) ^ 2
    have hbase_ne : ω ^ 2 - c ≠ 0 := sq_sub_pi_mul_sq_ne_zero hω n
    have hω_pow : ω ^ k = ω ^ (k - 1) * ω := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
    have hω_pow1 : ω ^ (k + 1) = ω ^ (k - 1) * ω * ω := by
      rw [pow_succ, hω_pow]
    have hden_pow : (ω ^ 2 - c) ^ (k + 1) = (ω ^ 2 - c) ^ k * (ω ^ 2 - c) := pow_succ _ _
    change -((-1 : ℂ) ^ n * (k : ℂ) * ω ^ (k - 1) * (ω ^ 2 + c) / (ω ^ 2 - c) ^ (k + 1)) =
      (k : ℂ) * (ω⁻¹ * ((-1 : ℂ) ^ n * ω ^ k / (ω ^ 2 - c) ^ k) -
        2 * ((-1 : ℂ) ^ n * ω ^ (k + 1) / (ω ^ 2 - c) ^ (k + 1)))
    rw [hω_pow, hω_pow1, hden_pow]
    field_simp [hω0, hbase_ne, pow_ne_zero k hbase_ne]
    ring
  have hs1 : Summable fun n : ℤ ↦ ω⁻¹ * cscTermCore k ω n :=
    (summable_cscSeries_term hk ω).mul_left ω⁻¹
  have hs2 : Summable fun n : ℤ ↦ 2 * cscTermCore (k + 1) ω n :=
    (summable_cscSeries_term (by omega : 1 ≤ k + 1) ω).mul_left 2
  simp_rw [hterm, tsum_mul_left, hs1.tsum_sub hs2, tsum_mul_left]
  rw [cscSeries_of_one_le hk ω, cscSeries_succ k ω]
  have h2pow : (2 : ℂ) ^ (k - 1) * 2 = (2 : ℂ) ^ k := by
    conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  calc (2 : ℂ) ^ (k - 1) *
        ((k : ℂ) * (ω⁻¹ * ∑' n : ℤ, cscTermCore k ω n - 2 * ∑' n : ℤ, cscTermCore (k + 1) ω n))
      = (k : ℂ) * (ω⁻¹ * ((2 : ℂ) ^ (k - 1) * ∑' n : ℤ, cscTermCore k ω n) -
          ((2 : ℂ) ^ (k - 1) * 2) * ∑' n : ℤ, cscTermCore (k + 1) ω n) := by ring
    _ = (k : ℂ) * (ω⁻¹ * ((2 : ℂ) ^ (k - 1) * ∑' n : ℤ, cscTermCore k ω n) -
          (2 : ℂ) ^ k * ∑' n : ℤ, cscTermCore (k + 1) ω n) := by rw [h2pow]

/-- Every `Complex.cscSeries k` is complex differentiable on the pole-free open domain
`{ω : ℂ | ω / π ∈ integerComplement}`. -/
theorem differentiableOn_cscSeries (k : ℕ) :
    DifferentiableOn ℂ (cscSeries k) {ω : ℂ | ω / (Real.pi : ℂ) ∈ integerComplement} := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [funext cscSeries_zero]
  · exact fun _ hω ↦ (hasDerivAt_cscSeries hk hω).differentiableAt.differentiableWithinAt

/-- Differential recurrence expressing `Complex.cscSeries (k + 1)` from `Complex.cscSeries k` and
its derivative on the pole-free domain. -/
theorem cscSeries_add_one_eq {k : ℕ} (hk : 1 ≤ k) {ω : ℂ}
    (hω : ω / (Real.pi : ℂ) ∈ integerComplement) :
    cscSeries (k + 1) ω = ω⁻¹ * cscSeries k ω - (k : ℂ)⁻¹ * deriv (cscSeries k) ω := by
  have hderiv := (hasDerivAt_cscSeries hk hω).deriv
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hderiv]
  field_simp [hk0]
  ring

/-! ### Bivariate polynomial expansion in `cot ω` and `csc ω` -/

/-- Formal partial derivative of a bivariate integer polynomial `P : ℤ[X][Y]` with respect to
the inner variable `Polynomial.C Polynomial.X` (representing `csc ω`). -/
def bivariateDerivS (P : Polynomial (Polynomial ℤ)) : Polynomial (Polynomial ℤ) :=
  P.sum fun n q ↦ Polynomial.monomial n q.derivative

/-- Definitional unfolding lemma for `Complex.bivariateDerivS`. -/
theorem bivariateDerivS_def (P : Polynomial (Polynomial ℤ)) :
    bivariateDerivS P = P.sum fun n q ↦ Polynomial.monomial n q.derivative :=
  rfl

@[simp]
theorem bivariateDerivS_zero : bivariateDerivS 0 = 0 := by
  simp [bivariateDerivS_def]

@[simp]
theorem bivariateDerivS_monomial (n : ℕ) (q : Polynomial ℤ) :
    bivariateDerivS (Polynomial.monomial n q) = Polynomial.monomial n q.derivative := by
  simp [bivariateDerivS_def, Polynomial.sum_monomial_index]

@[simp]
theorem bivariateDerivS_C (q : Polynomial ℤ) :
    bivariateDerivS (Polynomial.C q) = Polynomial.C q.derivative := by
  rw [← Polynomial.monomial_zero_left, bivariateDerivS_monomial, Polynomial.monomial_zero_left]

@[simp]
theorem bivariateDerivS_one : bivariateDerivS 1 = 0 := by
  rw [← Polynomial.C_1, bivariateDerivS_C, Polynomial.derivative_one, Polynomial.C_0]

@[simp]
theorem bivariateDerivS_X : bivariateDerivS Polynomial.X = 0 := by
  rw [bivariateDerivS_def, Polynomial.sum_X_index (by simp)]
  simp

@[simp]
theorem bivariateDerivS_add (P Q : Polynomial (Polynomial ℤ)) :
    bivariateDerivS (P + Q) = bivariateDerivS P + bivariateDerivS Q := by
  simp only [bivariateDerivS_def]
  rw [Polynomial.sum_add_index] <;> simp [map_add]

@[simp]
theorem bivariateDerivS_neg (P : Polynomial (Polynomial ℤ)) :
    bivariateDerivS (-P) = -bivariateDerivS P := by
  have h := bivariateDerivS_add (-P) P
  rw [neg_add_cancel, bivariateDerivS_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

@[simp]
theorem bivariateDerivS_sub (P Q : Polynomial (Polynomial ℤ)) :
    bivariateDerivS (P - Q) = bivariateDerivS P - bivariateDerivS Q := by
  rw [sub_eq_add_neg, bivariateDerivS_add, bivariateDerivS_neg, ← sub_eq_add_neg]

theorem bivariateDerivS_nsmul (n : ℕ) (P : Polynomial (Polynomial ℤ)) :
    bivariateDerivS (n • P) = n • bivariateDerivS P := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, bivariateDerivS_add, ih, succ_nsmul]

theorem bivariateDerivS_zsmul (a : ℤ) (P : Polynomial (Polynomial ℤ)) :
    bivariateDerivS (a • P) = a • bivariateDerivS P := by
  cases a with
  | ofNat n => simpa using bivariateDerivS_nsmul n P
  | negSucc n =>
    rw [negSucc_zsmul, bivariateDerivS_neg, bivariateDerivS_nsmul, negSucc_zsmul]

@[simp]
theorem bivariateDerivS_natCast (n : ℕ) : bivariateDerivS (n : Polynomial (Polynomial ℤ)) = 0 := by
  rw [← nsmul_one, bivariateDerivS_nsmul, bivariateDerivS_one, nsmul_zero]

@[simp]
theorem bivariateDerivS_intCast (a : ℤ) : bivariateDerivS (a : Polynomial (Polynomial ℤ)) = 0 := by
  rw [← zsmul_one, bivariateDerivS_zsmul, bivariateDerivS_one, zsmul_zero]

@[simp]
theorem bivariateDerivS_ofNat (n : ℕ) [n.AtLeastTwo] :
    bivariateDerivS (ofNat(n) : Polynomial (Polynomial ℤ)) = 0 :=
  bivariateDerivS_natCast n

@[simp]
theorem bivariateDerivS_mul (P Q : Polynomial (Polynomial ℤ)) :
    bivariateDerivS (P * Q) = bivariateDerivS P * Q + P * bivariateDerivS Q := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ => simp [add_mul, h₁, h₂]; ring
  | monomial m a =>
    induction Q using Polynomial.induction_on' with
    | add Q₁ Q₂ h₁ h₂ => simp [mul_add, h₁, h₂]; ring
    | monomial n b =>
      simp only [Polynomial.monomial_mul_monomial, bivariateDerivS_monomial,
        Polynomial.derivative_mul, map_add]

@[simp]
theorem bivariateDerivS_pow (P : Polynomial (Polynomial ℤ)) (n : ℕ) :
    bivariateDerivS (P ^ n) =
      (n : Polynomial (Polynomial ℤ)) * P ^ (n - 1) * bivariateDerivS P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | n
    · simp
    · rw [pow_succ, bivariateDerivS_mul, ih, Nat.add_sub_cancel]
      push_cast
      ring

/-- Trigonometric differential step operator on bivariate integer polynomials `P(C, S)`,
representing `C * P + S ^ 2 * ∂_C P + C * S * ∂_S P`. -/
def cscSeriesTrigStep (P : Polynomial (Polynomial ℤ)) : Polynomial (Polynomial ℤ) :=
  Polynomial.X * P + Polynomial.C (Polynomial.X ^ 2) * P.derivative +
    Polynomial.X * P.sum fun n q ↦ Polynomial.monomial n (Polynomial.X * q.derivative)

/-- Expression of `Complex.cscSeriesTrigStep` in terms of `Complex.bivariateDerivS`. -/
theorem cscSeriesTrigStep_eq (P : Polynomial (Polynomial ℤ)) :
    cscSeriesTrigStep P =
      Polynomial.X * P + Polynomial.C (Polynomial.X ^ 2) * P.derivative +
        Polynomial.X * (Polynomial.C Polynomial.X * bivariateDerivS P) := by
  have hsum :
      P.sum (fun n q ↦ Polynomial.monomial n (Polynomial.X * q.derivative)) =
        Polynomial.C Polynomial.X * bivariateDerivS P := by
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ h₁ h₂ =>
      have hL :
          (P₁ + P₂).sum (fun n q ↦ Polynomial.monomial n (Polynomial.X * q.derivative)) =
            P₁.sum (fun n q ↦ Polynomial.monomial n (Polynomial.X * q.derivative)) +
              P₂.sum (fun n q ↦ Polynomial.monomial n (Polynomial.X * q.derivative)) := by
        rw [Polynomial.sum_add_index] <;> simp [mul_add]
      rw [hL, h₁, h₂, bivariateDerivS_add, mul_add]
    | monomial n q =>
      rw [Polynomial.sum_monomial_index _ _ (by simp), bivariateDerivS_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.C_mul]
      ring
  rw [cscSeriesTrigStep, hsum]

/-- Bivariate integer polynomial `b_{r, k}` in `cot ω` (outer `X`) and `csc ω` (inner `C X`)
appearing in the closed form of `Complex.cscSeries (k + 1) ω`. -/
def cscSeriesCoeffPoly (r : ℕ) : ℕ → Polynomial (Polynomial ℤ)
  | 0 => if r = 0 then 1 else 0
  | k + 1 =>
      (if r ≤ k then cscSeriesTrigStep (cscSeriesCoeffPoly r k) else 0) +
        (if 1 ≤ r then ((k + r : ℕ) : ℤ) • cscSeriesCoeffPoly (r - 1) k else 0)

/-- Base value `b_{0, 0} = 1`. -/
@[simp]
theorem cscSeriesCoeffPoly_zero_zero : cscSeriesCoeffPoly 0 0 = 1 :=
  rfl

/-- Base values `b_{r, 0} = 0` for `r ≠ 0`. -/
@[simp]
theorem cscSeriesCoeffPoly_zero_of_ne {r : ℕ} (hr : r ≠ 0) : cscSeriesCoeffPoly r 0 = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hr

/-- Vanishing of `b_{r, k}` whenever `k < r`. -/
@[simp]
theorem cscSeriesCoeffPoly_of_lt {r k : ℕ} (hr : k < r) : cscSeriesCoeffPoly r k = 0 := by
  induction k generalizing r with
  | zero => exact cscSeriesCoeffPoly_zero_of_ne (Nat.ne_of_gt hr)
  | succ k ih =>
    have h1 : ¬ (r ≤ k) := by omega
    have h2 : 1 ≤ r := by omega
    have h3 : k < r - 1 := by omega
    simp [cscSeriesCoeffPoly, h1, h2, ih h3]

/-- Recurrence relation for `Complex.cscSeriesCoeffPoly r (k + 1)`. -/
theorem cscSeriesCoeffPoly_succ (r k : ℕ) :
    cscSeriesCoeffPoly r (k + 1) =
      (if r ≤ k then cscSeriesTrigStep (cscSeriesCoeffPoly r k) else 0) +
        (if 1 ≤ r then ((k + r : ℕ) : ℤ) • cscSeriesCoeffPoly (r - 1) k else 0) :=
  rfl

/-- Leading-order recurrence `b_{0, k + 1} = cscSeriesTrigStep b_{0, k}`. -/
theorem cscSeriesCoeffPoly_zero_succ (k : ℕ) :
    cscSeriesCoeffPoly 0 (k + 1) = cscSeriesTrigStep (cscSeriesCoeffPoly 0 k) := by
  simp [cscSeriesCoeffPoly_succ]

/-- Interior recurrence `b_{r + 1, k + 1}` for `1 ≤ r + 1 ≤ k`. -/
theorem cscSeriesCoeffPoly_succ_succ (r k : ℕ) :
    cscSeriesCoeffPoly (r + 1) (k + 1) =
      (if r + 1 ≤ k then cscSeriesTrigStep (cscSeriesCoeffPoly (r + 1) k) else 0) +
        ((k + (r + 1) : ℕ) : ℤ) • cscSeriesCoeffPoly r k := by
  simp [cscSeriesCoeffPoly_succ]

/-- Diagonal recurrence `b_{k + 1, k + 1} = (2k + 1) • b_{k, k}`. -/
theorem cscSeriesCoeffPoly_diag_succ (k : ℕ) :
    cscSeriesCoeffPoly (k + 1) (k + 1) = ((2 * k + 1 : ℕ) : ℤ) • cscSeriesCoeffPoly k k := by
  rw [cscSeriesCoeffPoly_succ_succ, ite_eq_right_iff.mpr fun h ↦ by omega, zero_add,
    show k + (k + 1) = 2 * k + 1 by omega]

/-- Ring homomorphism evaluating a bivariate integer polynomial `P : ℤ[X][Y]` at `(c, s) : ℂ × ℂ`,
sending the outer variable `X` to `c` and the inner variable `C X` to `s`. -/
def evalBivariateIntPolyRingHom (c s : ℂ) : Polynomial (Polynomial ℤ) →+* ℂ :=
  (Polynomial.evalRingHom c).comp
    (Polynomial.mapRingHom (Polynomial.eval₂RingHom (Int.castRingHom ℂ) s))

/-- Evaluation of a bivariate integer polynomial `P : ℤ[X][Y]` at `(c, s) : ℂ × ℂ`, sending
`X ↦ c` (`cot ω`) and `C X ↦ s` (`csc ω`). -/
def evalBivariateIntPoly (P : Polynomial (Polynomial ℤ)) (c s : ℂ) : ℂ :=
  (P.map (Polynomial.eval₂RingHom (Int.castRingHom ℂ) s)).eval c

theorem evalBivariateIntPoly_eq_ringHom (P : Polynomial (Polynomial ℤ)) (c s : ℂ) :
    evalBivariateIntPoly P c s = evalBivariateIntPolyRingHom c s P :=
  rfl

@[simp]
theorem evalBivariateIntPoly_zero (c s : ℂ) : evalBivariateIntPoly 0 c s = 0 :=
  (evalBivariateIntPolyRingHom c s).map_zero

@[simp]
theorem evalBivariateIntPoly_one (c s : ℂ) : evalBivariateIntPoly 1 c s = 1 :=
  (evalBivariateIntPolyRingHom c s).map_one

@[simp]
theorem evalBivariateIntPoly_add (P Q : Polynomial (Polynomial ℤ)) (c s : ℂ) :
    evalBivariateIntPoly (P + Q) c s = evalBivariateIntPoly P c s + evalBivariateIntPoly Q c s :=
  (evalBivariateIntPolyRingHom c s).map_add P Q

@[simp]
theorem evalBivariateIntPoly_sub (P Q : Polynomial (Polynomial ℤ)) (c s : ℂ) :
    evalBivariateIntPoly (P - Q) c s = evalBivariateIntPoly P c s - evalBivariateIntPoly Q c s :=
  (evalBivariateIntPolyRingHom c s).map_sub P Q

@[simp]
theorem evalBivariateIntPoly_neg (P : Polynomial (Polynomial ℤ)) (c s : ℂ) :
    evalBivariateIntPoly (-P) c s = -evalBivariateIntPoly P c s :=
  (evalBivariateIntPolyRingHom c s).map_neg P

@[simp]
theorem evalBivariateIntPoly_mul (P Q : Polynomial (Polynomial ℤ)) (c s : ℂ) :
    evalBivariateIntPoly (P * Q) c s = evalBivariateIntPoly P c s * evalBivariateIntPoly Q c s :=
  (evalBivariateIntPolyRingHom c s).map_mul P Q

@[simp]
theorem evalBivariateIntPoly_pow (P : Polynomial (Polynomial ℤ)) (n : ℕ) (c s : ℂ) :
    evalBivariateIntPoly (P ^ n) c s = evalBivariateIntPoly P c s ^ n :=
  (evalBivariateIntPolyRingHom c s).map_pow P n

@[simp]
theorem evalBivariateIntPoly_natCast (n : ℕ) (c s : ℂ) :
    evalBivariateIntPoly (n : Polynomial (Polynomial ℤ)) c s = (n : ℂ) :=
  map_natCast (evalBivariateIntPolyRingHom c s) n

@[simp]
theorem evalBivariateIntPoly_intCast (a : ℤ) (c s : ℂ) :
    evalBivariateIntPoly (a : Polynomial (Polynomial ℤ)) c s = (a : ℂ) :=
  map_intCast (evalBivariateIntPolyRingHom c s) a

@[simp]
theorem evalBivariateIntPoly_ofNat (n : ℕ) [n.AtLeastTwo] (c s : ℂ) :
    evalBivariateIntPoly (ofNat(n) : Polynomial (Polynomial ℤ)) c s = (ofNat(n) : ℂ) :=
  evalBivariateIntPoly_natCast n c s

@[simp]
theorem evalBivariateIntPoly_C (q : Polynomial ℤ) (c s : ℂ) :
    evalBivariateIntPoly (Polynomial.C q) c s = q.eval₂ (Int.castRingHom ℂ) s := by
  rw [evalBivariateIntPoly, Polynomial.map_C, Polynomial.coe_eval₂RingHom, Polynomial.eval_C]

@[simp]
theorem evalBivariateIntPoly_X (c s : ℂ) :
    evalBivariateIntPoly Polynomial.X c s = c := by
  simp [evalBivariateIntPoly]

theorem evalBivariateIntPoly_smul (a : ℤ) (P : Polynomial (Polynomial ℤ)) (c s : ℂ) :
    evalBivariateIntPoly (a • P) c s = (a : ℂ) * evalBivariateIntPoly P c s := by
  rw [zsmul_eq_mul, evalBivariateIntPoly_mul, evalBivariateIntPoly_intCast]

theorem evalBivariateIntPoly_derivative (P : Polynomial (Polynomial ℤ)) (c s : ℂ) :
    evalBivariateIntPoly P.derivative c s =
      (P.map (Polynomial.eval₂RingHom (Int.castRingHom ℂ) s)).derivative.eval c := by
  rw [evalBivariateIntPoly, Polynomial.derivative_map]

/-- Complex derivative of `ω ↦ (Complex.sin ω)⁻¹` away from integer multiples of `π`. -/
theorem hasDerivAt_sin_inv {ω : ℂ} (hω : Complex.sin ω ≠ 0) :
    HasDerivAt (fun z : ℂ ↦ (Complex.sin z)⁻¹) (-Complex.cot ω * (Complex.sin ω)⁻¹) ω := by
  refine ((hasDerivAt_sin ω).inv hω).congr_deriv ?_
  rw [Complex.cot_eq_cos_div_sin]
  field_simp [hω]

/-- General chain rule for `z ↦ evalBivariateIntPoly P (c z) (s z)`. -/
theorem hasDerivAt_evalBivariateIntPoly (P : Polynomial (Polynomial ℤ))
    {c s : ℂ → ℂ} {c' s' ω : ℂ} (hc : HasDerivAt c c' ω) (hs : HasDerivAt s s' ω) :
    HasDerivAt (fun z : ℂ ↦ evalBivariateIntPoly P (c z) (s z))
      (c' * evalBivariateIntPoly P.derivative (c ω) (s ω) +
        s' * evalBivariateIntPoly (bivariateDerivS P) (c ω) (s ω)) ω := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    have hadd := hP.add hQ
    refine hadd.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by simp) |>.congr_deriv ?_
    simp only [Polynomial.derivative_add, bivariateDerivS_add, evalBivariateIntPoly_add]
    ring
  | monomial n q =>
    have hq : HasDerivAt (fun z : ℂ ↦ q.eval₂ (Int.castRingHom ℂ) (s z))
        (q.derivative.eval₂ (Int.castRingHom ℂ) (s ω) * s') ω := by
      have hq0 := ((q.map (Int.castRingHom ℂ)).hasDerivAt (s ω)).comp ω hs
      refine hq0.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_) |>.congr_deriv ?_
      · simp [Polynomial.eval₂_eq_eval_map]
      · simp [Polynomial.derivative_map, Polynomial.eval₂_eq_eval_map]
    have hcn : HasDerivAt (fun z : ℂ ↦ (c z) ^ n) ((n : ℂ) * (c ω) ^ (n - 1) * c') ω :=
      hc.pow n
    have hmul := hq.mul hcn
    have hfn : (fun z : ℂ ↦ evalBivariateIntPoly (Polynomial.monomial n q) (c z) (s z)) =
        fun z : ℂ ↦ q.eval₂ (Int.castRingHom ℂ) (s z) * (c z) ^ n := by
      ext z
      rw [← Polynomial.C_mul_X_pow_eq_monomial, evalBivariateIntPoly_mul, evalBivariateIntPoly_C,
        evalBivariateIntPoly_pow, evalBivariateIntPoly_X]
    rw [hfn]
    refine hmul.congr_deriv ?_
    rw [Polynomial.derivative_monomial, bivariateDerivS_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      evalBivariateIntPoly_mul, evalBivariateIntPoly_mul, evalBivariateIntPoly_C,
      evalBivariateIntPoly_C, evalBivariateIntPoly_pow, evalBivariateIntPoly_pow,
      evalBivariateIntPoly_X, Polynomial.eval₂_mul, Polynomial.eval₂_natCast]
    ring

/-- Chain rule for `ω ↦ evalBivariateIntPoly P (Complex.cot ω) (Complex.sin ω)⁻¹`. -/
theorem hasDerivAt_evalBivariateIntPoly_cot_csc (P : Polynomial (Polynomial ℤ)) {ω : ℂ}
    (hω : Complex.sin ω ≠ 0) :
    HasDerivAt (fun z : ℂ ↦ evalBivariateIntPoly P (Complex.cot z) (Complex.sin z)⁻¹)
      (-(evalBivariateIntPoly
        (Polynomial.C (Polynomial.X ^ 2) * P.derivative +
          Polynomial.X * (Polynomial.C Polynomial.X * bivariateDerivS P))
        (Complex.cot ω) (Complex.sin ω)⁻¹)) ω := by
  refine (hasDerivAt_evalBivariateIntPoly P (hasDerivAt_cot hω) (hasDerivAt_sin_inv hω)).congr_deriv
    ?_
  simp only [evalBivariateIntPoly_add, evalBivariateIntPoly_mul, evalBivariateIntPoly_C,
    evalBivariateIntPoly_X, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  ring

/-- Product-rule step differentiating `(Complex.sin ω)⁻¹ * evalBivariateIntPoly P (cot ω) (csc ω)`
into `-(Complex.sin ω)⁻¹ * evalBivariateIntPoly (cscSeriesTrigStep P) (cot ω) (csc ω)`. -/
theorem hasDerivAt_sin_inv_mul_evalBivariateIntPoly (P : Polynomial (Polynomial ℤ)) {ω : ℂ}
    (hω : Complex.sin ω ≠ 0) :
    HasDerivAt (fun z : ℂ ↦
        (Complex.sin z)⁻¹ * evalBivariateIntPoly P (Complex.cot z) (Complex.sin z)⁻¹)
      (-((Complex.sin ω)⁻¹ *
        evalBivariateIntPoly (cscSeriesTrigStep P) (Complex.cot ω) (Complex.sin ω)⁻¹)) ω := by
  refine ((hasDerivAt_sin_inv hω).mul (hasDerivAt_evalBivariateIntPoly_cot_csc P hω)).congr_deriv ?_
  rw [cscSeriesTrigStep_eq]
  simp only [evalBivariateIntPoly_add, evalBivariateIntPoly_mul, evalBivariateIntPoly_C,
    evalBivariateIntPoly_X, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  ring

/-- Closed-form bivariate cotangent--cosecant polynomial expansion of `Complex.cscSeries (k + 1) ω`
for all `k : ℕ` and `ω / π ∈ integerComplement`. -/
theorem cscSeries_succ_eq_sum (k : ℕ) {ω : ℂ} (hω : ω / (Real.pi : ℂ) ∈ integerComplement) :
    cscSeries (k + 1) ω = ((Complex.sin ω)⁻¹ / (k ! : ℂ)) *
      ∑ r ∈ Finset.range (k + 1),
        evalBivariateIntPoly (cscSeriesCoeffPoly r k) (Complex.cot ω) (Complex.sin ω)⁻¹ /
          ω ^ r := by
  induction k generalizing ω with
  | zero =>
    simp [cscSeries_one hω]
  | succ k ih =>
    let F : ℂ → ℂ := fun z ↦
      ((Complex.sin z)⁻¹ / (k ! : ℂ)) *
        ∑ r ∈ Finset.range (k + 1),
          evalBivariateIntPoly (cscSeriesCoeffPoly r k) (Complex.cot z) (Complex.sin z)⁻¹ / z ^ r
    have hev : cscSeries (k + 1) =ᶠ[𝓝 ω] F := by
      filter_upwards [isOpen_div_pi_mem_integerComplement.mem_nhds hω] with z hz
      exact ih hz
    have hsin : Complex.sin ω ≠ 0 := sin_ne_zero_of_div_pi_mem_integerComplement hω
    have hω0 : ω ≠ 0 := ne_zero_of_div_pi_mem_integerComplement hω
    have hterm_deriv (r : ℕ) :
        HasDerivAt (fun z : ℂ ↦
            (Complex.sin z)⁻¹ *
              evalBivariateIntPoly (cscSeriesCoeffPoly r k) (Complex.cot z) (Complex.sin z)⁻¹ /
              z ^ r)
          (-((Complex.sin ω)⁻¹ *
            (evalBivariateIntPoly (cscSeriesTrigStep (cscSeriesCoeffPoly r k))
              (Complex.cot ω) (Complex.sin ω)⁻¹ / ω ^ r +
            (r : ℂ) * evalBivariateIntPoly (cscSeriesCoeffPoly r k)
              (Complex.cot ω) (Complex.sin ω)⁻¹ / ω ^ (r + 1)))) ω := by
      have hnum := hasDerivAt_sin_inv_mul_evalBivariateIntPoly (cscSeriesCoeffPoly r k) hsin
      have hden : HasDerivAt (fun z : ℂ ↦ z ^ r) ((r : ℂ) * ω ^ (r - 1)) ω :=
        hasDerivAt_pow r ω
      refine (hnum.div hden (pow_ne_zero r hω0)).congr_deriv ?_
      rw [pow_succ ω r]
      rcases r with _ | r
      · simp
      · have hr_pow : ω ^ (r + 1) = ω ^ r * ω := pow_succ ω r
        simp only [Nat.add_sub_cancel]
        field_simp [hω0, pow_ne_zero r hω0]
        ring
    have hF_eq : F = fun z : ℂ ↦ (k ! : ℂ)⁻¹ *
        ∑ r ∈ Finset.range (k + 1),
          (Complex.sin z)⁻¹ *
            evalBivariateIntPoly (cscSeriesCoeffPoly r k) (Complex.cot z) (Complex.sin z)⁻¹ /
            z ^ r := by
      ext z
      simp only [F, Finset.mul_sum, div_eq_mul_inv]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hF_deriv : HasDerivAt F
        (-((Complex.sin ω)⁻¹ / (k ! : ℂ)) *
          (∑ r ∈ Finset.range (k + 1),
              evalBivariateIntPoly (cscSeriesTrigStep (cscSeriesCoeffPoly r k))
                (Complex.cot ω) (Complex.sin ω)⁻¹ / ω ^ r +
            ∑ r ∈ Finset.range (k + 1),
              (r : ℂ) * evalBivariateIntPoly (cscSeriesCoeffPoly r k)
                (Complex.cot ω) (Complex.sin ω)⁻¹ / ω ^ (r + 1))) ω := by
      rw [hF_eq]
      refine ((HasDerivAt.fun_sum fun r _ ↦ hterm_deriv r).const_mul (k ! : ℂ)⁻¹).congr_deriv ?_
      simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, mul_neg, neg_mul, Finset.sum_add_distrib]
      ring
    have hrec := cscSeries_add_one_eq (Nat.succ_pos k) hω
    rw [ih hω, hev.deriv_eq, hF_deriv.deriv] at hrec
    have hfac_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    let S0 : ℂ := ∑ r ∈ Finset.range (k + 1),
      evalBivariateIntPoly (cscSeriesCoeffPoly r k) (Complex.cot ω) (Complex.sin ω)⁻¹ / ω ^ r
    let S1 : ℂ := ∑ r ∈ Finset.range (k + 1),
      evalBivariateIntPoly (cscSeriesTrigStep (cscSeriesCoeffPoly r k))
        (Complex.cot ω) (Complex.sin ω)⁻¹ / ω ^ r
    let S2 : ℂ := ∑ r ∈ Finset.range (k + 1),
      (r : ℂ) * evalBivariateIntPoly (cscSeriesCoeffPoly r k)
        (Complex.cot ω) (Complex.sin ω)⁻¹ / ω ^ (r + 1)
    let S0' : ℂ := ∑ r ∈ Finset.range (k + 1),
      evalBivariateIntPoly (cscSeriesCoeffPoly r k) (Complex.cot ω) (Complex.sin ω)⁻¹ / ω ^ (r + 1)
    have hsplit :
        ∑ r ∈ Finset.range (k + 2),
            evalBivariateIntPoly (cscSeriesCoeffPoly r (k + 1))
              (Complex.cot ω) (Complex.sin ω)⁻¹ / ω ^ r =
          S1 +
            ∑ r ∈ Finset.range (k + 1),
              ((k + 1 + r : ℕ) : ℂ) * evalBivariateIntPoly (cscSeriesCoeffPoly r k)
                (Complex.cot ω) (Complex.sin ω)⁻¹ / ω ^ (r + 1) := by
      simp_rw [cscSeriesCoeffPoly_succ, evalBivariateIntPoly_add, add_div, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_range_succ, ite_eq_right_iff.mpr fun h ↦ by omega]
        simp only [evalBivariateIntPoly_zero, zero_div, add_zero]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        rw [ite_eq_left_iff.mpr fun h ↦ by omega]
      · rw [Finset.sum_range_succ', ite_eq_right_iff.mpr fun h ↦ by omega]
        simp only [evalBivariateIntPoly_zero, zero_div, add_zero]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [ite_eq_left_iff.mpr fun h ↦ by omega, Nat.add_sub_cancel, evalBivariateIntPoly_smul]
        push_cast; ring
    have hω_inv : ω⁻¹ * S0 = S0' := by
      dsimp only [S0, S0']
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_comm ω⁻¹, ← div_eq_mul_inv, div_div, ← pow_succ]
    have hscal :
        ω⁻¹ * (((Complex.sin ω)⁻¹ / (k ! : ℂ)) * S0) -
            ((k : ℂ) + 1)⁻¹ * (-((Complex.sin ω)⁻¹ / (k ! : ℂ)) * (S1 + S2)) =
          ((Complex.sin ω)⁻¹ / (((k : ℂ) + 1) * (k ! : ℂ))) *
            (S1 + (((k : ℂ) + 1) * S0' + S2)) := by
      rw [← hω_inv]
      field_simp [hfac_ne, hk1_ne]
      ring
    have hcomb :
        ((k : ℂ) + 1) * S0' + S2 =
          ∑ r ∈ Finset.range (k + 1),
            ((k : ℂ) + 1 + (r : ℂ)) * evalBivariateIntPoly (cscSeriesCoeffPoly r k)
              (Complex.cot ω) (Complex.sin ω)⁻¹ / ω ^ (r + 1) := by
      dsimp only [S0', S2]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    rw [hrec, hsplit, Nat.factorial_succ]
    push_cast
    change ω⁻¹ * (((Complex.sin ω)⁻¹ / (k ! : ℂ)) * S0) -
        ((k : ℂ) + 1)⁻¹ * (-((Complex.sin ω)⁻¹ / (k ! : ℂ)) * (S1 + S2)) =
      ((Complex.sin ω)⁻¹ / (((k : ℂ) + 1) * (k ! : ℂ))) *
        (S1 + ∑ r ∈ Finset.range (k + 1),
          ((k : ℂ) + 1 + (r : ℂ)) * evalBivariateIntPoly (cscSeriesCoeffPoly r k)
            (Complex.cot ω) (Complex.sin ω)⁻¹ / ω ^ (r + 1))
    rw [hscal, hcomb]

/-! ### Explicit bivariate polynomial table (`0 ≤ r ≤ k ≤ 6`) and concrete witnesses -/

private lemma cscSeriesCoeffPoly_step_simplify {P Q : Polynomial (Polynomial ℤ)} (h : P = Q) :
    cscSeriesTrigStep P =
      Polynomial.X * Q + Polynomial.C (Polynomial.X ^ 2) * Q.derivative +
        Polynomial.X * (Polynomial.C Polynomial.X * bivariateDerivS Q) := by
  rw [h, cscSeriesTrigStep_eq]

private lemma cscSeriesCoeffPoly_succ_of_le {r k : ℕ} (h : r + 1 ≤ k) :
    cscSeriesCoeffPoly (r + 1) (k + 1) =
      cscSeriesTrigStep (cscSeriesCoeffPoly (r + 1) k) +
        ((k + (r + 1) : ℕ) : ℤ) • cscSeriesCoeffPoly r k := by
  rw [cscSeriesCoeffPoly_succ_succ, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

/-- `b_{0, 1} = C`. -/
theorem cscSeriesCoeffPoly_zero_one :
    cscSeriesCoeffPoly 0 1 = Polynomial.X := by
  rw [cscSeriesCoeffPoly_zero_succ, cscSeriesCoeffPoly_step_simplify cscSeriesCoeffPoly_zero_zero]
  simp

/-- `b_{1, 1} = 1`. -/
theorem cscSeriesCoeffPoly_one_one :
    cscSeriesCoeffPoly 1 1 = 1 := by
  rw [cscSeriesCoeffPoly_diag_succ, cscSeriesCoeffPoly_zero_zero]; simp

/-- `b_{0, 2} = C ^ 2 + S ^ 2`. -/
theorem cscSeriesCoeffPoly_zero_two :
    cscSeriesCoeffPoly 0 2 = Polynomial.X ^ 2 + Polynomial.C (Polynomial.X ^ 2) := by
  rw [cscSeriesCoeffPoly_zero_succ, cscSeriesCoeffPoly_step_simplify cscSeriesCoeffPoly_zero_one]
  simp [map_pow]; ring

/-- `b_{1, 2} = 3 C`. -/
theorem cscSeriesCoeffPoly_one_two :
    cscSeriesCoeffPoly 1 2 = 3 * Polynomial.X := by
  rw [cscSeriesCoeffPoly_succ_of_le (by omega),
    cscSeriesCoeffPoly_step_simplify cscSeriesCoeffPoly_one_one, cscSeriesCoeffPoly_zero_one]
  simp; ring

/-- `b_{2, 2} = 3`. -/
theorem cscSeriesCoeffPoly_two_two :
    cscSeriesCoeffPoly 2 2 = 3 := by
  rw [cscSeriesCoeffPoly_diag_succ, cscSeriesCoeffPoly_one_one]; simp

/-- `b_{0, 3} = C ^ 3 + 5 C S ^ 2`. -/
theorem cscSeriesCoeffPoly_zero_three :
    cscSeriesCoeffPoly 0 3 =
      Polynomial.X ^ 3 + 5 * Polynomial.C (Polynomial.X ^ 2) * Polynomial.X := by
  rw [cscSeriesCoeffPoly_zero_succ, cscSeriesCoeffPoly_step_simplify cscSeriesCoeffPoly_zero_two]
  simp [Polynomial.derivative_pow, map_pow, map_ofNat]; ring

/-- `b_{1, 3} = 6 C ^ 2 + 6 S ^ 2`. -/
theorem cscSeriesCoeffPoly_one_three :
    cscSeriesCoeffPoly 1 3 = 6 * Polynomial.X ^ 2 + 6 * Polynomial.C (Polynomial.X ^ 2) := by
  rw [cscSeriesCoeffPoly_succ_of_le (by omega),
    cscSeriesCoeffPoly_step_simplify cscSeriesCoeffPoly_one_two, cscSeriesCoeffPoly_zero_two]
  simp [map_pow]; ring

/-- `b_{2, 3} = 15 C`. -/
theorem cscSeriesCoeffPoly_two_three :
    cscSeriesCoeffPoly 2 3 = 15 * Polynomial.X := by
  rw [cscSeriesCoeffPoly_succ_of_le (by omega),
    cscSeriesCoeffPoly_step_simplify cscSeriesCoeffPoly_two_two, cscSeriesCoeffPoly_one_two]
  simp; ring

/-- `b_{3, 3} = 15`. -/
theorem cscSeriesCoeffPoly_three_three :
    cscSeriesCoeffPoly 3 3 = 15 := by
  rw [cscSeriesCoeffPoly_diag_succ, cscSeriesCoeffPoly_two_two]; simp; norm_num

/-- `b_{0, 4} = C ^ 4 + 18 C ^ 2 S ^ 2 + 5 S ^ 4`. -/
theorem cscSeriesCoeffPoly_zero_four :
    cscSeriesCoeffPoly 0 4 =
      Polynomial.X ^ 4 + 18 * Polynomial.C (Polynomial.X ^ 2) * Polynomial.X ^ 2 +
        5 * Polynomial.C (Polynomial.X ^ 4) := by
  rw [cscSeriesCoeffPoly_zero_succ, cscSeriesCoeffPoly_step_simplify cscSeriesCoeffPoly_zero_three]
  simp [Polynomial.derivative_pow, map_pow, map_ofNat]; ring

/-- `b_{1, 4} = 10 C ^ 3 + 50 C S ^ 2`. -/
theorem cscSeriesCoeffPoly_one_four :
    cscSeriesCoeffPoly 1 4 =
      10 * Polynomial.X ^ 3 + 50 * Polynomial.C (Polynomial.X ^ 2) * Polynomial.X := by
  rw [cscSeriesCoeffPoly_succ_of_le (by omega),
    cscSeriesCoeffPoly_step_simplify cscSeriesCoeffPoly_one_three, cscSeriesCoeffPoly_zero_three]
  simp [Polynomial.derivative_pow, map_pow, map_ofNat]; ring

/-- `b_{2, 4} = 45 C ^ 2 + 45 S ^ 2`. -/
theorem cscSeriesCoeffPoly_two_four :
    cscSeriesCoeffPoly 2 4 = 45 * Polynomial.X ^ 2 + 45 * Polynomial.C (Polynomial.X ^ 2) := by
  rw [cscSeriesCoeffPoly_succ_of_le (by omega),
    cscSeriesCoeffPoly_step_simplify cscSeriesCoeffPoly_two_three, cscSeriesCoeffPoly_one_three]
  simp [map_pow]; ring

/-- `b_{3, 4} = 105 C`. -/
theorem cscSeriesCoeffPoly_three_four :
    cscSeriesCoeffPoly 3 4 = 105 * Polynomial.X := by
  rw [cscSeriesCoeffPoly_succ_of_le (by omega),
    cscSeriesCoeffPoly_step_simplify cscSeriesCoeffPoly_three_three, cscSeriesCoeffPoly_two_three]
  simp; ring

/-- `b_{4, 4} = 105`. -/
theorem cscSeriesCoeffPoly_four_four :
    cscSeriesCoeffPoly 4 4 = 105 := by
  rw [cscSeriesCoeffPoly_diag_succ, cscSeriesCoeffPoly_three_three]; simp; norm_num

/-- `b_{0, 5} = C ^ 5 + 58 C ^ 3 S ^ 2 + 61 C S ^ 4`. -/
theorem cscSeriesCoeffPoly_zero_five :
    cscSeriesCoeffPoly 0 5 =
      Polynomial.X ^ 5 + 58 * Polynomial.C (Polynomial.X ^ 2) * Polynomial.X ^ 3 +
        61 * Polynomial.C (Polynomial.X ^ 4) * Polynomial.X := by
  rw [cscSeriesCoeffPoly_zero_succ, cscSeriesCoeffPoly_step_simplify cscSeriesCoeffPoly_zero_four]
  simp [Polynomial.derivative_pow, map_pow, map_ofNat]; ring

/-- `b_{1, 5} = 15 C ^ 4 + 270 C ^ 2 S ^ 2 + 75 S ^ 4`. -/
theorem cscSeriesCoeffPoly_one_five :
    cscSeriesCoeffPoly 1 5 =
      15 * Polynomial.X ^ 4 + 270 * Polynomial.C (Polynomial.X ^ 2) * Polynomial.X ^ 2 +
        75 * Polynomial.C (Polynomial.X ^ 4) := by
  rw [cscSeriesCoeffPoly_succ_of_le (by omega),
    cscSeriesCoeffPoly_step_simplify cscSeriesCoeffPoly_one_four, cscSeriesCoeffPoly_zero_four]
  simp [Polynomial.derivative_pow, map_pow, map_ofNat]; ring

/-- `b_{2, 5} = 105 C ^ 3 + 525 C S ^ 2`. -/
theorem cscSeriesCoeffPoly_two_five :
    cscSeriesCoeffPoly 2 5 =
      105 * Polynomial.X ^ 3 + 525 * Polynomial.C (Polynomial.X ^ 2) * Polynomial.X := by
  rw [cscSeriesCoeffPoly_succ_of_le (by omega),
    cscSeriesCoeffPoly_step_simplify cscSeriesCoeffPoly_two_four, cscSeriesCoeffPoly_one_four]
  simp [Polynomial.derivative_pow, map_pow, map_ofNat]; ring

/-- `b_{3, 5} = 420 C ^ 2 + 420 S ^ 2`. -/
theorem cscSeriesCoeffPoly_three_five :
    cscSeriesCoeffPoly 3 5 = 420 * Polynomial.X ^ 2 + 420 * Polynomial.C (Polynomial.X ^ 2) := by
  rw [cscSeriesCoeffPoly_succ_of_le (by omega),
    cscSeriesCoeffPoly_step_simplify cscSeriesCoeffPoly_three_four, cscSeriesCoeffPoly_two_four]
  simp [map_pow]; ring

/-- `b_{4, 5} = 945 C`. -/
theorem cscSeriesCoeffPoly_four_five :
    cscSeriesCoeffPoly 4 5 = 945 * Polynomial.X := by
  rw [cscSeriesCoeffPoly_succ_of_le (by omega),
    cscSeriesCoeffPoly_step_simplify cscSeriesCoeffPoly_four_four, cscSeriesCoeffPoly_three_four]
  simp; ring

/-- `b_{5, 5} = 945`. -/
theorem cscSeriesCoeffPoly_five_five :
    cscSeriesCoeffPoly 5 5 = 945 := by
  rw [cscSeriesCoeffPoly_diag_succ, cscSeriesCoeffPoly_four_four]; simp; norm_num

/-- `b_{0, 6} = C ^ 6 + 179 C ^ 4 S ^ 2 + 479 C ^ 2 S ^ 4 + 61 S ^ 6`. -/
theorem cscSeriesCoeffPoly_zero_six :
    cscSeriesCoeffPoly 0 6 =
      Polynomial.X ^ 6 + 179 * Polynomial.C (Polynomial.X ^ 2) * Polynomial.X ^ 4 +
        479 * Polynomial.C (Polynomial.X ^ 4) * Polynomial.X ^ 2 +
        61 * Polynomial.C (Polynomial.X ^ 6) := by
  rw [cscSeriesCoeffPoly_zero_succ, cscSeriesCoeffPoly_step_simplify cscSeriesCoeffPoly_zero_five]
  simp [Polynomial.derivative_pow, map_pow, map_ofNat]; ring

/-- `b_{1, 6} = 21 C ^ 5 + 1218 C ^ 3 S ^ 2 + 1281 C S ^ 4`. -/
theorem cscSeriesCoeffPoly_one_six :
    cscSeriesCoeffPoly 1 6 =
      21 * Polynomial.X ^ 5 + 1218 * Polynomial.C (Polynomial.X ^ 2) * Polynomial.X ^ 3 +
        1281 * Polynomial.C (Polynomial.X ^ 4) * Polynomial.X := by
  rw [cscSeriesCoeffPoly_succ_of_le (by omega),
    cscSeriesCoeffPoly_step_simplify cscSeriesCoeffPoly_one_five, cscSeriesCoeffPoly_zero_five]
  simp [Polynomial.derivative_pow, map_pow, map_ofNat]; ring

/-- `b_{2, 6} = 210 C ^ 4 + 3780 C ^ 2 S ^ 2 + 1050 S ^ 4`. -/
theorem cscSeriesCoeffPoly_two_six :
    cscSeriesCoeffPoly 2 6 =
      210 * Polynomial.X ^ 4 + 3780 * Polynomial.C (Polynomial.X ^ 2) * Polynomial.X ^ 2 +
        1050 * Polynomial.C (Polynomial.X ^ 4) := by
  rw [cscSeriesCoeffPoly_succ_of_le (by omega),
    cscSeriesCoeffPoly_step_simplify cscSeriesCoeffPoly_two_five, cscSeriesCoeffPoly_one_five]
  simp [Polynomial.derivative_pow, map_pow, map_ofNat]; ring

/-- `b_{3, 6} = 1260 C ^ 3 + 6300 C S ^ 2`. -/
theorem cscSeriesCoeffPoly_three_six :
    cscSeriesCoeffPoly 3 6 =
      1260 * Polynomial.X ^ 3 + 6300 * Polynomial.C (Polynomial.X ^ 2) * Polynomial.X := by
  rw [cscSeriesCoeffPoly_succ_of_le (by omega),
    cscSeriesCoeffPoly_step_simplify cscSeriesCoeffPoly_three_five, cscSeriesCoeffPoly_two_five]
  simp [Polynomial.derivative_pow, map_pow, map_ofNat]; ring

/-- `b_{4, 6} = 4725 C ^ 2 + 4725 S ^ 2`. -/
theorem cscSeriesCoeffPoly_four_six :
    cscSeriesCoeffPoly 4 6 = 4725 * Polynomial.X ^ 2 + 4725 * Polynomial.C (Polynomial.X ^ 2) := by
  rw [cscSeriesCoeffPoly_succ_of_le (by omega),
    cscSeriesCoeffPoly_step_simplify cscSeriesCoeffPoly_four_five, cscSeriesCoeffPoly_three_five]
  simp [map_pow]; ring

/-- `b_{5, 6} = 10395 C`. -/
theorem cscSeriesCoeffPoly_five_six :
    cscSeriesCoeffPoly 5 6 = 10395 * Polynomial.X := by
  rw [cscSeriesCoeffPoly_succ_of_le (by omega),
    cscSeriesCoeffPoly_step_simplify cscSeriesCoeffPoly_five_five, cscSeriesCoeffPoly_four_five]
  simp; ring

/-- `b_{6, 6} = 10395`. -/
theorem cscSeriesCoeffPoly_six_six :
    cscSeriesCoeffPoly 6 6 = 10395 := by
  rw [cscSeriesCoeffPoly_diag_succ, cscSeriesCoeffPoly_five_five]; simp; norm_num

/-- Explicit trigonometric evaluation of `Complex.cscSeries 2 ω`. -/
theorem cscSeries_two {ω : ℂ} (hω : ω / (Real.pi : ℂ) ∈ integerComplement) :
    cscSeries 2 ω = (Complex.sin ω)⁻¹ * (Complex.cot ω + 1 / ω) := by
  rw [cscSeries_succ_eq_sum 1 hω, Finset.sum_range_succ, Finset.sum_range_one]
  simp [cscSeriesCoeffPoly_zero_one, cscSeriesCoeffPoly_one_one]

/-- Explicit trigonometric evaluation of `Complex.cscSeries 3 ω`. -/
theorem cscSeries_three {ω : ℂ} (hω : ω / (Real.pi : ℂ) ∈ integerComplement) :
    cscSeries 3 ω = ((Complex.sin ω)⁻¹ / 2) *
      ((Complex.cot ω ^ 2 + (Complex.sin ω)⁻¹ ^ 2) + 3 * Complex.cot ω / ω + 3 / ω ^ 2) := by
  rw [cscSeries_succ_eq_sum 2 hω, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [cscSeriesCoeffPoly_zero_two, cscSeriesCoeffPoly_one_two, cscSeriesCoeffPoly_two_two,
    evalBivariateIntPoly_add, evalBivariateIntPoly_mul, evalBivariateIntPoly_pow,
    evalBivariateIntPoly_C, evalBivariateIntPoly_X, evalBivariateIntPoly_ofNat,
    Polynomial.eval₂_pow, Polynomial.eval₂_X]
  norm_num

/-- Explicit trigonometric evaluation of `Complex.cscSeries 4 ω`. -/
theorem cscSeries_four {ω : ℂ} (hω : ω / (Real.pi : ℂ) ∈ integerComplement) :
    cscSeries 4 ω = ((Complex.sin ω)⁻¹ / 6) *
      ((Complex.cot ω ^ 3 + 5 * (Complex.sin ω)⁻¹ ^ 2 * Complex.cot ω) +
        (6 * Complex.cot ω ^ 2 + 6 * (Complex.sin ω)⁻¹ ^ 2) / ω +
        15 * Complex.cot ω / ω ^ 2 + 15 / ω ^ 3) := by
  rw [cscSeries_succ_eq_sum 3 hω, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [cscSeriesCoeffPoly_zero_three, cscSeriesCoeffPoly_one_three,
    cscSeriesCoeffPoly_two_three, cscSeriesCoeffPoly_three_three,
    evalBivariateIntPoly_add, evalBivariateIntPoly_mul, evalBivariateIntPoly_pow,
    evalBivariateIntPoly_C, evalBivariateIntPoly_X, evalBivariateIntPoly_ofNat,
    Polynomial.eval₂_pow, Polynomial.eval₂_X]
  norm_num

/-- Explicit trigonometric evaluation of `Complex.cscSeries 5 ω`. -/
theorem cscSeries_five {ω : ℂ} (hω : ω / (Real.pi : ℂ) ∈ integerComplement) :
    cscSeries 5 ω = ((Complex.sin ω)⁻¹ / 24) *
      ((Complex.cot ω ^ 4 + 18 * (Complex.sin ω)⁻¹ ^ 2 * Complex.cot ω ^ 2 +
          5 * (Complex.sin ω)⁻¹ ^ 4) +
        (10 * Complex.cot ω ^ 3 + 50 * (Complex.sin ω)⁻¹ ^ 2 * Complex.cot ω) / ω +
        (45 * Complex.cot ω ^ 2 + 45 * (Complex.sin ω)⁻¹ ^ 2) / ω ^ 2 +
        105 * Complex.cot ω / ω ^ 3 + 105 / ω ^ 4) := by
  rw [cscSeries_succ_eq_sum 4 hω, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [cscSeriesCoeffPoly_zero_four, cscSeriesCoeffPoly_one_four,
    cscSeriesCoeffPoly_two_four, cscSeriesCoeffPoly_three_four, cscSeriesCoeffPoly_four_four,
    evalBivariateIntPoly_add, evalBivariateIntPoly_mul, evalBivariateIntPoly_pow,
    evalBivariateIntPoly_C, evalBivariateIntPoly_X, evalBivariateIntPoly_ofNat,
    Polynomial.eval₂_pow, Polynomial.eval₂_X]
  norm_num

/-- Explicit trigonometric evaluation of `Complex.cscSeries 6 ω`. -/
theorem cscSeries_six {ω : ℂ} (hω : ω / (Real.pi : ℂ) ∈ integerComplement) :
    cscSeries 6 ω = ((Complex.sin ω)⁻¹ / 120) *
      ((Complex.cot ω ^ 5 + 58 * (Complex.sin ω)⁻¹ ^ 2 * Complex.cot ω ^ 3 +
          61 * (Complex.sin ω)⁻¹ ^ 4 * Complex.cot ω) +
        (15 * Complex.cot ω ^ 4 + 270 * (Complex.sin ω)⁻¹ ^ 2 * Complex.cot ω ^ 2 +
          75 * (Complex.sin ω)⁻¹ ^ 4) / ω +
        (105 * Complex.cot ω ^ 3 + 525 * (Complex.sin ω)⁻¹ ^ 2 * Complex.cot ω) / ω ^ 2 +
        (420 * Complex.cot ω ^ 2 + 420 * (Complex.sin ω)⁻¹ ^ 2) / ω ^ 3 +
        945 * Complex.cot ω / ω ^ 4 + 945 / ω ^ 5) := by
  rw [cscSeries_succ_eq_sum 5 hω, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [cscSeriesCoeffPoly_zero_five, cscSeriesCoeffPoly_one_five,
    cscSeriesCoeffPoly_two_five, cscSeriesCoeffPoly_three_five,
    cscSeriesCoeffPoly_four_five, cscSeriesCoeffPoly_five_five,
    evalBivariateIntPoly_add, evalBivariateIntPoly_mul, evalBivariateIntPoly_pow,
    evalBivariateIntPoly_C, evalBivariateIntPoly_X, evalBivariateIntPoly_ofNat,
    Polynomial.eval₂_pow, Polynomial.eval₂_X]
  norm_num

/-- Explicit trigonometric evaluation of `Complex.cscSeries 7 ω`. -/
theorem cscSeries_seven {ω : ℂ} (hω : ω / (Real.pi : ℂ) ∈ integerComplement) :
    cscSeries 7 ω = ((Complex.sin ω)⁻¹ / 720) *
      ((Complex.cot ω ^ 6 + 179 * (Complex.sin ω)⁻¹ ^ 2 * Complex.cot ω ^ 4 +
          479 * (Complex.sin ω)⁻¹ ^ 4 * Complex.cot ω ^ 2 + 61 * (Complex.sin ω)⁻¹ ^ 6) +
        (21 * Complex.cot ω ^ 5 + 1218 * (Complex.sin ω)⁻¹ ^ 2 * Complex.cot ω ^ 3 +
          1281 * (Complex.sin ω)⁻¹ ^ 4 * Complex.cot ω) / ω +
        (210 * Complex.cot ω ^ 4 + 3780 * (Complex.sin ω)⁻¹ ^ 2 * Complex.cot ω ^ 2 +
          1050 * (Complex.sin ω)⁻¹ ^ 4) / ω ^ 2 +
        (1260 * Complex.cot ω ^ 3 + 6300 * (Complex.sin ω)⁻¹ ^ 2 * Complex.cot ω) / ω ^ 3 +
        (4725 * Complex.cot ω ^ 2 + 4725 * (Complex.sin ω)⁻¹ ^ 2) / ω ^ 4 +
        10395 * Complex.cot ω / ω ^ 5 + 10395 / ω ^ 6) := by
  rw [cscSeries_succ_eq_sum 6 hω, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [cscSeriesCoeffPoly_zero_six, cscSeriesCoeffPoly_one_six,
    cscSeriesCoeffPoly_two_six, cscSeriesCoeffPoly_three_six,
    cscSeriesCoeffPoly_four_six, cscSeriesCoeffPoly_five_six, cscSeriesCoeffPoly_six_six,
    evalBivariateIntPoly_add, evalBivariateIntPoly_mul, evalBivariateIntPoly_pow,
    evalBivariateIntPoly_C, evalBivariateIntPoly_X, evalBivariateIntPoly_ofNat,
    Polynomial.eval₂_pow, Polynomial.eval₂_X]
  norm_num

private lemma pi_div_nat_mem_integerComplement {m : ℕ} (hm : 2 ≤ m) :
    ((Real.pi : ℂ) / m) / (Real.pi : ℂ) ∈ integerComplement := by
  rintro ⟨n, hn⟩
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (n : ℂ) * m = 1 := by
    calc (n : ℂ) * m = (((Real.pi : ℂ) / m) / (Real.pi : ℂ)) * m := by rw [hn]
      _ = 1 := by field_simp [pi_ofReal_ne_zero, hm0]
  have hre := congrArg Complex.re h1
  simp only [Complex.mul_re, Complex.intCast_re, Complex.natCast_re, Complex.intCast_im,
    Complex.natCast_im, mul_zero, sub_zero, Complex.one_re] at hre
  have hZ : n * (m : ℤ) = 1 := by exact_mod_cast hre
  have hdvd : (m : ℤ) ∣ 1 := ⟨n, by linarith⟩
  have hle : (m : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd
  omega

/-- Concrete evaluation at `π / 2`: `Complex.cscSeries 1 (π / 2) = 1`. -/
theorem cscSeries_one_pi_div_two : cscSeries 1 ((Real.pi : ℂ) / 2) = 1 := by
  have hω : ((Real.pi : ℂ) / 2) / (Real.pi : ℂ) ∈ integerComplement := by
    simpa using pi_div_nat_mem_integerComplement (m := 2) (by decide)
  rw [cscSeries_one hω, Complex.sin_pi_div_two, inv_one]

/-- Concrete evaluation at `π / 4`: `Complex.cscSeries 2 (π / 4) = √2 * (1 + 4 / π)`. -/
theorem cscSeries_two_pi_div_four :
    cscSeries 2 ((Real.pi : ℂ) / 4) =
      ((Real.sqrt 2 : ℝ) : ℂ) * (1 + 4 / (Real.pi : ℂ)) := by
  have hω : ((Real.pi : ℂ) / 4) / (Real.pi : ℂ) ∈ integerComplement := by
    simpa using pi_div_nat_mem_integerComplement (m := 4) (by decide)
  have hsin : Complex.sin ((Real.pi : ℂ) / 4) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [show (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_sin, Real.sin_pi_div_four]
  have hcos : Complex.cos ((Real.pi : ℂ) / 4) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [show (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cos, Real.cos_pi_div_four]
  have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hsqrt_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hcot : Complex.cot ((Real.pi : ℂ) / 4) = 1 := by
    rw [Complex.cot_eq_cos_div_sin, hcos, hsin, div_self]
    push_cast
    exact div_ne_zero hsqrt2 two_ne_zero
  have hsin_inv : (Complex.sin ((Real.pi : ℂ) / 4))⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [hsin]
    push_cast
    field_simp [hsqrt2]
    exact hsqrt_sq.symm
  rw [cscSeries_two hω, hsin_inv, hcot]
  field_simp [pi_ofReal_ne_zero]

/-- Pole-exclusion witness: `Complex.sin (n * π) = 0` for every integer `n : ℤ`. -/
theorem sin_intCast_mul_pi (n : ℤ) : Complex.sin ((n : ℂ) * (Real.pi : ℂ)) = 0 :=
  Complex.sin_int_mul_pi n

/-- Pole-exclusion domain witness: integer multiples `n * π` lie outside the pole-free domain
`ω / π ∈ integerComplement`. -/
theorem not_intCast_mul_pi_div_pi_mem_integerComplement (n : ℤ) :
    ¬ ((n : ℂ) * (Real.pi : ℂ) / (Real.pi : ℂ) ∈ integerComplement) := by
  intro h
  exact h ⟨n, by rw [mul_div_cancel_right₀ _ pi_ofReal_ne_zero]⟩

end Complex

end

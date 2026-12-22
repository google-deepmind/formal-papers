module

public import PaperLib.Probability.Moments.StudentStatistic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CESTAC Significant-Digit Analysis and Sample Standard Deviation Perturbations

This module develops foundational stochastic-arithmetic and perturbation estimates for CESTAC
(Contrôle et Estimation Stochastique des Arrondis de Calculs) significant-digit monitoring over
arbitrary finite sample index sets `S : Finset ι` under standard Lean axioms, building on
`ProbabilityTheory.finsetSampleMean`, `ProbabilityTheory.besselSampleVariance`, and
`ProbabilityTheory.studentTStatistic` from `PaperLib.Probability.Moments.StudentStatistic`:

1. **Sample standard deviation (`sampleStdDev`)**: unfolding formula, `@[simp, grind =]` normal
   forms at `∅`, singletons, constants, zero, and negation, congruence, nonnegativity, affine
   translation and scalar homogeneity, positivity and vanishing characterizations for
   `2 ≤ S.card`, root-mean-square bounds (`sampleStdDev_le_rms`, `sampleStdDev_le_rms_of_abs_le`,
   `sampleStdDev_le_rms_all`, `sampleStdDev_le_rms_of_abs_le_all`), Minkowski triangle inequality
   `sampleStdDev_add_le`, and Lipschitz perturbation inequality `abs_sampleStdDev_sub_le`.
2. **CESTAC significant digits (`cestacDigits`)**: unfolding formula, `@[simp, grind =]` degenerate
   normal forms, congruence, sign and nonzero scale invariance (`cestacDigits_neg`,
   `cestacDigits_const_mul`, `cestacDigits_smul`), exact connection to
   `ProbabilityTheory.studentTStatistic`, exact logarithmic perturbation bound
   `abs_cestacDigits_sub_le`, and majorized perturbation bound `abs_cestacDigits_sub_le_of_le`.
3. **Non-vacuity and hypothesis-sharpness witnesses**: an active perturbation witness on
   `Fin 3 → ℝ` (`cestacDigits_perturbation_witness_fin_three`) where `cestacDigits` changes
   strictly inside the logarithmic bound, paired with sharpness witnesses refuting the bound when
   the unperturbed spread vanishes (`not_abs_cestacDigits_sub_le_of_sampleStdDev_eq_zero`) or when
   the unperturbed sample mean vanishes (`not_abs_cestacDigits_sub_le_of_finsetSampleMean_eq_zero`).

## Main declarations

- `NumericalAnalysis.abs_finsetSampleMean_le_of_abs_le`, `NumericalAnalysis.sampleStdDev`,
  `NumericalAnalysis.sampleStdDev_def`, `NumericalAnalysis.sampleStdDev_nonneg`,
  `NumericalAnalysis.sampleStdDev_eq_zero_of_card_le_one`,
  `NumericalAnalysis.sampleStdDev_add_const`, `NumericalAnalysis.sampleStdDev_const_mul`,
  `NumericalAnalysis.sampleStdDev_smul`, `NumericalAnalysis.sq_sampleStdDev`,
  `NumericalAnalysis.sampleStdDev_eq_zero_iff`, `NumericalAnalysis.sampleStdDev_pos_iff`.
- `NumericalAnalysis.sampleStdDev_le_rms`, `NumericalAnalysis.sampleStdDev_le_rms_of_abs_le`,
  `NumericalAnalysis.sampleStdDev_le_rms_all`,
  `NumericalAnalysis.sampleStdDev_le_rms_of_abs_le_all`,
  `NumericalAnalysis.sampleStdDev_add_le`, `NumericalAnalysis.abs_sampleStdDev_sub_le`.
- `NumericalAnalysis.cestacDigits`, `NumericalAnalysis.cestacDigits_def`,
  `NumericalAnalysis.cestacDigits_neg`, `NumericalAnalysis.cestacDigits_congr`,
  `NumericalAnalysis.cestacDigits_eq_zero_of_card_le_one`,
  `NumericalAnalysis.cestacDigits_const_mul`, `NumericalAnalysis.cestacDigits_smul`,
  `NumericalAnalysis.cestacDigits_eq_logb_abs_studentTStatistic`,
  `NumericalAnalysis.abs_cestacDigits_sub_le`, `NumericalAnalysis.abs_cestacDigits_sub_le_of_le`.
- `NumericalAnalysis.cestacDigits_perturbation_witness_fin_three`,
  `NumericalAnalysis.not_abs_cestacDigits_sub_le_of_sampleStdDev_eq_zero`,
  `NumericalAnalysis.not_abs_cestacDigits_sub_le_of_finsetSampleMean_eq_zero`.

## References

* Xinye Chen, *Automated Numerical Stability Analysis of Deep Learning Operators*,
  arXiv:2607.25494 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace NumericalAnalysis

/-! ### Sample standard deviation and Minkowski perturbation bounds -/

section SampleStdDev

variable {ι : Type*}

private lemma finsetSampleMean_add (S : Finset ι) (z e : ι → ℝ) :
    ProbabilityTheory.finsetSampleMean S (z + e) =
      ProbabilityTheory.finsetSampleMean S z + ProbabilityTheory.finsetSampleMean S e := by
  simp only [ProbabilityTheory.finsetSampleMean_apply, Pi.add_apply, Finset.sum_add_distrib,
    add_div]

/-- Absolute sample mean bound from pointwise majorization: if `|e i| ≤ b i` for all `i ∈ S`,
then `|finsetSampleMean S e| ≤ finsetSampleMean S b`. -/
theorem abs_finsetSampleMean_le_of_abs_le {S : Finset ι} {e b : ι → ℝ}
    (h : ∀ i ∈ S, |e i| ≤ b i) :
    |ProbabilityTheory.finsetSampleMean S e| ≤ ProbabilityTheory.finsetSampleMean S b := by
  rw [ProbabilityTheory.finsetSampleMean_apply, ProbabilityTheory.finsetSampleMean_apply,
    abs_div, show |(S.card : ℝ)| = (S.card : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs e S).trans (Finset.sum_le_sum h))
    (Nat.cast_nonneg _)

/-- Bessel-corrected sample standard deviation of `y : ι → ℝ` over a finite sample index set `S`:
`√(ProbabilityTheory.besselSampleVariance S y)`. -/
noncomputable def sampleStdDev (S : Finset ι) (y : ι → ℝ) : ℝ :=
  Real.sqrt (ProbabilityTheory.besselSampleVariance S y)

/-- Unfolding formula for `NumericalAnalysis.sampleStdDev`. -/
theorem sampleStdDev_def (S : Finset ι) (y : ι → ℝ) :
    sampleStdDev S y = Real.sqrt (ProbabilityTheory.besselSampleVariance S y) := by rfl

/-- The sample standard deviation over the empty index set is `0`. -/
@[simp, grind =]
theorem sampleStdDev_empty (y : ι → ℝ) : sampleStdDev (∅ : Finset ι) y = 0 := by
  simp [sampleStdDev_def]

/-- The sample standard deviation over a singleton index set is `0`. -/
@[simp, grind =]
theorem sampleStdDev_singleton (i : ι) (y : ι → ℝ) : sampleStdDev {i} y = 0 := by
  simp [sampleStdDev_def]

/-- The sample standard deviation of a constant function is `0`. -/
@[simp]
theorem sampleStdDev_const (S : Finset ι) (c : ℝ) : sampleStdDev S (fun _ ↦ c) = 0 := by
  simp [sampleStdDev_def]

/-- The sample standard deviation of the zero sample is `0`. -/
@[grind =]
theorem sampleStdDev_zero (S : Finset ι) : sampleStdDev S 0 = 0 :=
  sampleStdDev_const S 0

/-- Negation invariance of `NumericalAnalysis.sampleStdDev`. -/
@[simp, grind =]
theorem sampleStdDev_neg (S : Finset ι) (y : ι → ℝ) : sampleStdDev S (-y) = sampleStdDev S y := by
  rw [sampleStdDev_def, show (-y : ι → ℝ) = fun i ↦ -y i from rfl,
    ProbabilityTheory.besselSampleVariance_neg, sampleStdDev_def]

/-- Congruence of `NumericalAnalysis.sampleStdDev` for samples agreeing on `S`. -/
theorem sampleStdDev_congr {S : Finset ι} {y₁ y₂ : ι → ℝ} (h : ∀ i ∈ S, y₁ i = y₂ i) :
    sampleStdDev S y₁ = sampleStdDev S y₂ := by
  rw [sampleStdDev_def, ProbabilityTheory.besselSampleVariance_congr h, sampleStdDev_def]

/-- Nonnegativity of `NumericalAnalysis.sampleStdDev`. -/
theorem sampleStdDev_nonneg (S : Finset ι) (y : ι → ℝ) : 0 ≤ sampleStdDev S y :=
  Real.sqrt_nonneg _

/-- Whenever `S.card ≤ 1`, the sample standard deviation vanishes. -/
theorem sampleStdDev_eq_zero_of_card_le_one {S : Finset ι} (hs : S.card ≤ 1) (y : ι → ℝ) :
    sampleStdDev S y = 0 := by
  rw [sampleStdDev_def, ProbabilityTheory.besselSampleVariance_eq_zero_of_card_le_one hs,
    Real.sqrt_zero]

/-- Translation invariance of `NumericalAnalysis.sampleStdDev` on any nonempty finite set. -/
theorem sampleStdDev_add_const {S : Finset ι} (hs : S.Nonempty) (y : ι → ℝ) (c : ℝ) :
    sampleStdDev S (fun i ↦ y i + c) = sampleStdDev S y := by
  rw [sampleStdDev_def, ProbabilityTheory.besselSampleVariance_add_const hs, sampleStdDev_def]

/-- Absolute homogeneity of `NumericalAnalysis.sampleStdDev` under scalar multiplication. -/
theorem sampleStdDev_const_mul (S : Finset ι) (c : ℝ) (y : ι → ℝ) :
    sampleStdDev S (fun i ↦ c * y i) = |c| * sampleStdDev S y := by
  rw [sampleStdDev_def, ProbabilityTheory.besselSampleVariance_const_mul,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, sampleStdDev_def]

/-- Absolute homogeneity of `NumericalAnalysis.sampleStdDev` under pointwise scalar action `c • y`.
-/
theorem sampleStdDev_smul (S : Finset ι) (c : ℝ) (y : ι → ℝ) :
    sampleStdDev S (c • y) = |c| * sampleStdDev S y :=
  sampleStdDev_const_mul S c y

/-- For `2 ≤ S.card`, the square of `sampleStdDev S y` equals `besselSampleVariance S y`. -/
theorem sq_sampleStdDev {S : Finset ι} (hs : 2 ≤ S.card) (y : ι → ℝ) :
    sampleStdDev S y ^ 2 = ProbabilityTheory.besselSampleVariance S y := by
  rw [sampleStdDev_def, Real.sq_sqrt (ProbabilityTheory.besselSampleVariance_nonneg hs y)]

/-- For `2 ≤ S.card`, `sampleStdDev S y = 0 ↔ ∀ i ∈ S, y i = finsetSampleMean S y`. -/
theorem sampleStdDev_eq_zero_iff {S : Finset ι} (hs : 2 ≤ S.card) (y : ι → ℝ) :
    sampleStdDev S y = 0 ↔ ∀ i ∈ S, y i = ProbabilityTheory.finsetSampleMean S y := by
  rw [sampleStdDev_def, Real.sqrt_eq_zero (ProbabilityTheory.besselSampleVariance_nonneg hs y),
    ProbabilityTheory.besselSampleVariance_eq_zero_iff hs y]

/-- For `2 ≤ S.card`, `0 < sampleStdDev S y ↔ ∃ i ∈ S, y i ≠ finsetSampleMean S y`. -/
theorem sampleStdDev_pos_iff {S : Finset ι} (hs : 2 ≤ S.card) (y : ι → ℝ) :
    0 < sampleStdDev S y ↔ ∃ i ∈ S, y i ≠ ProbabilityTheory.finsetSampleMean S y := by
  rw [lt_iff_le_and_ne, and_iff_right (sampleStdDev_nonneg S y), ne_comm, ne_eq,
    sampleStdDev_eq_zero_iff hs y]
  push Not
  rfl

/-- Root-mean-square upper bound: for `2 ≤ S.card`, the Bessel sample standard deviation is at most
`√((∑ i ∈ S, y i ^ 2) / (S.card - 1))`. -/
theorem sampleStdDev_le_rms {S : Finset ι} (hs : 2 ≤ S.card) (y : ι → ℝ) :
    sampleStdDev S y ≤ Real.sqrt ((∑ i ∈ S, y i ^ 2) / ((S.card : ℝ) - 1)) := by
  have hden : 0 < (S.card : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ S.card from Nat.cast_le.mpr hs]
  have hsum : ∑ i ∈ S, (y i - ProbabilityTheory.finsetSampleMean S y) ^ 2 ≤ ∑ i ∈ S, y i ^ 2 := by
    rw [ProbabilityTheory.sum_sq_sub_finsetSampleMean]
    linarith [show 0 ≤ (∑ i ∈ S, y i) ^ 2 / (S.card : ℝ) by positivity]
  rw [sampleStdDev_def, ProbabilityTheory.besselSampleVariance_def]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hsum hden.le)

/-- Majorized root-mean-square bound: for `2 ≤ S.card`, if `|y i| ≤ b i` for all `i ∈ S`, then
`sampleStdDev S y ≤ √((∑ i ∈ S, b i ^ 2) / (S.card - 1))`. -/
theorem sampleStdDev_le_rms_of_abs_le {S : Finset ι} (hs : 2 ≤ S.card) {y b : ι → ℝ}
    (h : ∀ i ∈ S, |y i| ≤ b i) :
    sampleStdDev S y ≤ Real.sqrt ((∑ i ∈ S, b i ^ 2) / ((S.card : ℝ) - 1)) := by
  have hden : 0 < (S.card : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ S.card from Nat.cast_le.mpr hs]
  have hsum : ∑ i ∈ S, y i ^ 2 ≤ ∑ i ∈ S, b i ^ 2 :=
    Finset.sum_le_sum fun i hi ↦ sq_abs (y i) ▸ pow_le_pow_left₀ (abs_nonneg _) (h i hi) 2
  exact (sampleStdDev_le_rms hs y).trans
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hsum hden.le))

/-- Unconditional root-mean-square upper bound valid for every finite index set `S : Finset ι`
(when `S.card ≤ 1`, both `sampleStdDev S y` and the square-root expression evaluate to `0`). -/
theorem sampleStdDev_le_rms_all (S : Finset ι) (y : ι → ℝ) :
    sampleStdDev S y ≤ Real.sqrt ((∑ i ∈ S, y i ^ 2) / ((S.card : ℝ) - 1)) := by
  by_cases hs : 2 ≤ S.card
  · exact sampleStdDev_le_rms hs y
  · rw [sampleStdDev_eq_zero_of_card_le_one (by omega)]
    exact Real.sqrt_nonneg _

/-- Unconditional majorized root-mean-square bound valid for every finite index set `S : Finset ι`:
if `|y i| ≤ b i` for all `i ∈ S`, then `sampleStdDev S y ≤ √((∑ i ∈ S, b i ^ 2) / (S.card - 1))`.
-/
theorem sampleStdDev_le_rms_of_abs_le_all {S : Finset ι} {y b : ι → ℝ}
    (h : ∀ i ∈ S, |y i| ≤ b i) :
    sampleStdDev S y ≤ Real.sqrt ((∑ i ∈ S, b i ^ 2) / ((S.card : ℝ) - 1)) := by
  by_cases hs : 2 ≤ S.card
  · exact sampleStdDev_le_rms_of_abs_le hs h
  · rw [sampleStdDev_eq_zero_of_card_le_one (by omega)]
    exact Real.sqrt_nonneg _

private lemma sampleStdDev_eq_norm_div (S : Finset ι) (y : ι → ℝ) :
    sampleStdDev S y =
      ‖(WithLp.toLp 2 (fun i : {i // i ∈ S} ↦ y i.val - ProbabilityTheory.finsetSampleMean S y) :
        EuclideanSpace ℝ {i // i ∈ S})‖ / Real.sqrt ((S.card : ℝ) - 1) := by
  have hnorm :
      ‖(WithLp.toLp 2 (fun i : {i // i ∈ S} ↦ y i.val - ProbabilityTheory.finsetSampleMean S y) :
        EuclideanSpace ℝ {i // i ∈ S})‖ =
      Real.sqrt (∑ i ∈ S, (y i - ProbabilityTheory.finsetSampleMean S y) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simpa [Real.norm_eq_abs, sq_abs] using
      (Finset.sum_coe_sort S (fun i ↦ (y i - ProbabilityTheory.finsetSampleMean S y) ^ 2))
  rw [sampleStdDev_def, ProbabilityTheory.besselSampleVariance_def,
    Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), hnorm]

/-- Minkowski triangle inequality for the Bessel sample standard deviation:
`sampleStdDev S (z + e) ≤ sampleStdDev S z + sampleStdDev S e`. -/
theorem sampleStdDev_add_le (S : Finset ι) (z e : ι → ℝ) :
    sampleStdDev S (z + e) ≤ sampleStdDev S z + sampleStdDev S e := by
  let u : EuclideanSpace ℝ {i // i ∈ S} :=
    WithLp.toLp 2 (fun i ↦ z i.val - ProbabilityTheory.finsetSampleMean S z)
  let v : EuclideanSpace ℝ {i // i ∈ S} :=
    WithLp.toLp 2 (fun i ↦ e i.val - ProbabilityTheory.finsetSampleMean S e)
  let w : EuclideanSpace ℝ {i // i ∈ S} :=
    WithLp.toLp 2 (fun i ↦ (z + e) i.val - ProbabilityTheory.finsetSampleMean S (z + e))
  have hw : w = u + v := by
    apply WithLp.ofLp_injective 2
    ext i
    simp only [w, u, v, WithLp.ofLp_add, Pi.add_apply, finsetSampleMean_add]
    ring
  rw [sampleStdDev_eq_norm_div S (z + e), sampleStdDev_eq_norm_div S z,
    sampleStdDev_eq_norm_div S e, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  change ‖w‖ ≤ ‖u‖ + ‖v‖
  exact hw ▸ norm_add_le u v

/-- Lipschitz perturbation inequality for the Bessel sample standard deviation:
`|sampleStdDev S (z + e) - sampleStdDev S z| ≤ sampleStdDev S e`. -/
theorem abs_sampleStdDev_sub_le (S : Finset ι) (z e : ι → ℝ) :
    |sampleStdDev S (z + e) - sampleStdDev S z| ≤ sampleStdDev S e := by
  have h1 := sampleStdDev_add_le S z e
  have h2 : sampleStdDev S z ≤ sampleStdDev S (z + e) + sampleStdDev S e := by
    simpa [add_assoc, sampleStdDev_neg] using sampleStdDev_add_le S (z + e) (-e)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end SampleStdDev

/-! ### CESTAC significant-digit estimator and perturbation bounds -/

section CestacDigits

variable {ι : Type*}

/-- CESTAC significant-digit estimator of a stochastic sample `y : ι → ℝ` over `S : Finset ι`
with Student $t$ critical parameter `τ`:
`log₁₀(√|S| * |finsetSampleMean S y| / (τ * sampleStdDev S y))`. -/
noncomputable def cestacDigits (S : Finset ι) (τ : ℝ) (y : ι → ℝ) : ℝ :=
  Real.logb 10
    (Real.sqrt (S.card : ℝ) * |ProbabilityTheory.finsetSampleMean S y| / (τ * sampleStdDev S y))

/-- Unfolding formula for `NumericalAnalysis.cestacDigits`. -/
theorem cestacDigits_def (S : Finset ι) (τ : ℝ) (y : ι → ℝ) :
    cestacDigits S τ y =
      Real.logb 10
        (Real.sqrt (S.card : ℝ) * |ProbabilityTheory.finsetSampleMean S y| /
          (τ * sampleStdDev S y)) := by rfl

/-- Over the empty index set, `cestacDigits` evaluates to `0`. -/
@[simp, grind =]
theorem cestacDigits_empty (τ : ℝ) (y : ι → ℝ) : cestacDigits (∅ : Finset ι) τ y = 0 := by
  simp [cestacDigits_def]

/-- Over a singleton index set, `cestacDigits` evaluates to `0`. -/
@[simp, grind =]
theorem cestacDigits_singleton (i : ι) (τ : ℝ) (y : ι → ℝ) : cestacDigits {i} τ y = 0 := by
  simp [cestacDigits_def]

/-- On any constant sample, `cestacDigits` evaluates to `0`. -/
@[simp]
theorem cestacDigits_const (S : Finset ι) (τ c : ℝ) : cestacDigits S τ (fun _ ↦ c) = 0 := by
  simp [cestacDigits_def]

/-- On the zero sample, `cestacDigits` evaluates to `0`. -/
@[grind =]
theorem cestacDigits_zero_right (S : Finset ι) (τ : ℝ) : cestacDigits S τ 0 = 0 :=
  cestacDigits_const S τ 0

/-- At critical parameter `τ = 0`, `cestacDigits` evaluates to `0`. -/
@[simp, grind =]
theorem cestacDigits_zero_tau (S : Finset ι) (y : ι → ℝ) : cestacDigits S 0 y = 0 := by
  simp [cestacDigits_def]

/-- Sign invariance of `NumericalAnalysis.cestacDigits` under sample negation. -/
@[simp, grind =]
theorem cestacDigits_neg (S : Finset ι) (τ : ℝ) (y : ι → ℝ) :
    cestacDigits S τ (-y) = cestacDigits S τ y := by
  rw [cestacDigits_def, show (-y : ι → ℝ) = fun i ↦ -y i from rfl,
    ProbabilityTheory.finsetSampleMean_neg, abs_neg,
    show (fun i ↦ -y i) = -y from rfl, sampleStdDev_neg, cestacDigits_def]

/-- Congruence of `NumericalAnalysis.cestacDigits` for samples agreeing on `S`. -/
theorem cestacDigits_congr {S : Finset ι} {τ : ℝ} {y₁ y₂ : ι → ℝ}
    (h : ∀ i ∈ S, y₁ i = y₂ i) :
    cestacDigits S τ y₁ = cestacDigits S τ y₂ := by
  rw [cestacDigits_def, ProbabilityTheory.finsetSampleMean_congr h, sampleStdDev_congr h,
    cestacDigits_def]

/-- Whenever `S.card ≤ 1`, `cestacDigits S τ y` vanishes. -/
theorem cestacDigits_eq_zero_of_card_le_one {S : Finset ι} (hs : S.card ≤ 1) (τ : ℝ)
    (y : ι → ℝ) : cestacDigits S τ y = 0 := by
  rw [cestacDigits_def, sampleStdDev_eq_zero_of_card_le_one hs, mul_zero, div_zero, Real.logb_zero]

/-- Scale invariance of `NumericalAnalysis.cestacDigits` under any nonzero scalar factor `c ≠ 0`.
-/
theorem cestacDigits_const_mul (S : Finset ι) (τ : ℝ) {c : ℝ} (hc : c ≠ 0) (y : ι → ℝ) :
    cestacDigits S τ (fun i ↦ c * y i) = cestacDigits S τ y := by
  have hc_abs : |c| ≠ 0 := abs_ne_zero.mpr hc
  rw [cestacDigits_def, ProbabilityTheory.finsetSampleMean_const_mul, sampleStdDev_const_mul,
    abs_mul,
    show Real.sqrt (S.card : ℝ) * (|c| * |ProbabilityTheory.finsetSampleMean S y|) =
      |c| * (Real.sqrt (S.card : ℝ) * |ProbabilityTheory.finsetSampleMean S y|) by ring,
    show τ * (|c| * sampleStdDev S y) = |c| * (τ * sampleStdDev S y) by ring,
    mul_div_mul_left _ _ hc_abs, cestacDigits_def]

/-- Scale invariance of `NumericalAnalysis.cestacDigits` under `c • y` (`c ≠ 0`). -/
theorem cestacDigits_smul (S : Finset ι) (τ : ℝ) {c : ℝ} (hc : c ≠ 0) (y : ι → ℝ) :
    cestacDigits S τ (c • y) = cestacDigits S τ y :=
  cestacDigits_const_mul S τ hc y

/-- Expresses `cestacDigits` directly via `ProbabilityTheory.studentTStatistic`. -/
theorem cestacDigits_eq_logb_abs_studentTStatistic (S : Finset ι) (τ : ℝ) (y : ι → ℝ) :
    cestacDigits S τ y = Real.logb 10 (|ProbabilityTheory.studentTStatistic S y| / τ) := by
  rw [cestacDigits_def, ProbabilityTheory.studentTStatistic_def, abs_div, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
    ← sampleStdDev_def, div_div, mul_comm (sampleStdDev S y) τ]

private lemma ratio_sandwich_left {M m x : ℝ} (hm : 0 ≤ m) (hlt : m < M)
    (hlo : M - m ≤ x) (hhi : x ≤ M + m) :
    ((M + m) / (M - m))⁻¹ ≤ x / M ∧ x / M ≤ (M + m) / (M - m) := by
  have hM : 0 < M := lt_of_le_of_lt hm hlt
  have hsub : 0 < M - m := sub_pos.mpr hlt
  rw [inv_div]
  exact ⟨(div_le_div_iff₀ (by linarith) hM).mpr (by nlinarith),
    (div_le_div_iff₀ hM hsub).mpr (by nlinarith)⟩

private lemma ratio_sandwich_right {S_z S_e S_ze : ℝ} (hSe : 0 ≤ S_e) (hlt : S_e < S_z)
    (hlo : S_z - S_e ≤ S_ze) (hhi : S_ze ≤ S_z + S_e) :
    ((S_z + S_e) / (S_z - S_e))⁻¹ ≤ S_z / S_ze ∧ S_z / S_ze ≤ (S_z + S_e) / (S_z - S_e) := by
  have hSz : 0 < S_z := lt_of_le_of_lt hSe hlt
  have hsub : 0 < S_z - S_e := sub_pos.mpr hlt
  have hSze : 0 < S_ze := lt_of_lt_of_le hsub hlo
  rw [inv_div]
  exact ⟨(div_le_div_iff₀ (by linarith) hSze).mpr (by nlinarith),
    (div_le_div_iff₀ hSze hsub).mpr (by nlinarith)⟩

private lemma logb_ratio_mono {M a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (h₁₂ : a₁ ≤ a₂) (h₂ : a₂ < M) :
    Real.logb 10 ((M + a₁) / (M - a₁)) ≤ Real.logb 10 ((M + a₂) / (M - a₂)) := by
  have hsub₁ : 0 < M - a₁ := by linarith
  have hsub₂ : 0 < M - a₂ := sub_pos.mpr h₂
  refine Real.logb_le_logb_of_le (by norm_num) (div_pos (by linarith) hsub₁) ?_
  rw [div_le_div_iff₀ hsub₁ hsub₂]
  nlinarith

/-- **CESTAC significant-digit perturbation bound**: whenever `0 < τ`,
`|finsetSampleMean S e| < |finsetSampleMean S z|`, and `sampleStdDev S e < sampleStdDev S z`,
the absolute change `|cestacDigits S τ (z + e) - cestacDigits S τ z|` is bounded by
`log₁₀((|z̄| + |ē|) / (|z̄| - |ē|)) + log₁₀((σ_Z + σ_E) / (σ_Z - σ_E))`. -/
theorem abs_cestacDigits_sub_le (S : Finset ι) {τ : ℝ} (hτ : 0 < τ) (z e : ι → ℝ)
    (hmean : |ProbabilityTheory.finsetSampleMean S e| < |ProbabilityTheory.finsetSampleMean S z|)
    (hstd : sampleStdDev S e < sampleStdDev S z) :
    |cestacDigits S τ (z + e) - cestacDigits S τ z| ≤
      Real.logb 10
        ((|ProbabilityTheory.finsetSampleMean S z| + |ProbabilityTheory.finsetSampleMean S e|) /
          (|ProbabilityTheory.finsetSampleMean S z| - |ProbabilityTheory.finsetSampleMean S e|)) +
      Real.logb 10
        ((sampleStdDev S z + sampleStdDev S e) / (sampleStdDev S z - sampleStdDev S e)) := by
  have hMz_pos : 0 < |ProbabilityTheory.finsetSampleMean S z| :=
    lt_of_le_of_lt (abs_nonneg _) hmean
  have hSz_pos : 0 < sampleStdDev S z := lt_of_le_of_lt (sampleStdDev_nonneg _ _) hstd
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    simp [hempty] at hMz_pos
  have hsqrt_pos : 0 < Real.sqrt (S.card : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr hS_ne.card_pos)
  have hM_lo : |ProbabilityTheory.finsetSampleMean S z| - |ProbabilityTheory.finsetSampleMean S e| ≤
      |ProbabilityTheory.finsetSampleMean S (z + e)| := by
    rw [finsetSampleMean_add]
    have htri := abs_add_le (ProbabilityTheory.finsetSampleMean S z +
      ProbabilityTheory.finsetSampleMean S e) (-ProbabilityTheory.finsetSampleMean S e)
    simp only [add_neg_cancel_right, abs_neg] at htri
    linarith
  have hM_hi : |ProbabilityTheory.finsetSampleMean S (z + e)| ≤
      |ProbabilityTheory.finsetSampleMean S z| + |ProbabilityTheory.finsetSampleMean S e| :=
    finsetSampleMean_add S z e ▸ abs_add_le _ _
  have hMze_pos : 0 < |ProbabilityTheory.finsetSampleMean S (z + e)| :=
    lt_of_lt_of_le (sub_pos.mpr hmean) hM_lo
  have hS_bounds := abs_le.mp (abs_sampleStdDev_sub_le S z e)
  have hS_lo : sampleStdDev S z - sampleStdDev S e ≤ sampleStdDev S (z + e) := by linarith
  have hS_hi : sampleStdDev S (z + e) ≤ sampleStdDev S z + sampleStdDev S e := by linarith
  have hSze_pos : 0 < sampleStdDev S (z + e) := lt_of_lt_of_le (sub_pos.mpr hstd) hS_lo
  set qz : ℝ := Real.sqrt (S.card : ℝ) * |ProbabilityTheory.finsetSampleMean S z| /
    (τ * sampleStdDev S z)
  set qze : ℝ := Real.sqrt (S.card : ℝ) * |ProbabilityTheory.finsetSampleMean S (z + e)| /
    (τ * sampleStdDev S (z + e))
  have hqz_pos : 0 < qz := by positivity
  have hqze_pos : 0 < qze := by positivity
  have hdiff_eq : cestacDigits S τ (z + e) - cestacDigits S τ z = Real.logb 10 (qze / qz) := by
    rw [cestacDigits_def, cestacDigits_def, ← Real.logb_div hqze_pos.ne' hqz_pos.ne']
  have hquot_eq : qze / qz =
      (|ProbabilityTheory.finsetSampleMean S (z + e)| / |ProbabilityTheory.finsetSampleMean S z|) *
        (sampleStdDev S z / sampleStdDev S (z + e)) := by
    simp only [qze, qz]
    field_simp [hsqrt_pos.ne', hτ.ne', hMz_pos.ne', hSz_pos.ne', hSze_pos.ne']
  set Aμ : ℝ := (|ProbabilityTheory.finsetSampleMean S z| +
      |ProbabilityTheory.finsetSampleMean S e|) /
    (|ProbabilityTheory.finsetSampleMean S z| - |ProbabilityTheory.finsetSampleMean S e|)
  set Aσ : ℝ := (sampleStdDev S z + sampleStdDev S e) / (sampleStdDev S z - sampleStdDev S e)
  have hAμ_pos : 0 < Aμ := div_pos (by positivity) (sub_pos.mpr hmean)
  have hAσ_pos : 0 < Aσ := div_pos (by linarith [sampleStdDev_nonneg S e]) (sub_pos.mpr hstd)
  obtain ⟨hμ_lo, hμ_hi⟩ := ratio_sandwich_left (abs_nonneg _) hmean hM_lo hM_hi
  obtain ⟨hσ_lo, hσ_hi⟩ := ratio_sandwich_right (sampleStdDev_nonneg S e) hstd hS_lo hS_hi
  have hprod_hi : qze / qz ≤ Aμ * Aσ :=
    hquot_eq ▸ mul_le_mul hμ_hi hσ_hi (div_nonneg hSz_pos.le hSze_pos.le) hAμ_pos.le
  have hprod_lo : (Aμ * Aσ)⁻¹ ≤ qze / qz := by
    rw [hquot_eq, mul_inv]
    exact mul_le_mul hμ_lo hσ_lo (inv_nonneg.mpr hAσ_pos.le) (div_nonneg hMze_pos.le hMz_pos.le)
  have hlog_hi : Real.logb 10 (qze / qz) ≤ Real.logb 10 Aμ + Real.logb 10 Aσ := by
    rw [← Real.logb_mul hAμ_pos.ne' hAσ_pos.ne']
    exact Real.logb_le_logb_of_le (by norm_num) (div_pos hqze_pos hqz_pos) hprod_hi
  have hlog_lo : -(Real.logb 10 Aμ + Real.logb 10 Aσ) ≤ Real.logb 10 (qze / qz) := by
    rw [← Real.logb_mul hAμ_pos.ne' hAσ_pos.ne', ← Real.logb_inv]
    exact Real.logb_le_logb_of_le (by norm_num) (inv_pos.mpr (mul_pos hAμ_pos hAσ_pos)) hprod_lo
  exact hdiff_eq ▸ abs_le.mpr ⟨hlog_lo, hlog_hi⟩

/-- **Majorized CESTAC significant-digit perturbation bound**: if `0 < τ`,
`|finsetSampleMean S e| ≤ α < |finsetSampleMean S z|`, and
`sampleStdDev S e ≤ γ < sampleStdDev S z`, then `|cestacDigits S τ (z + e) - cestacDigits S τ z|`
is bounded by `log₁₀((|z̄| + α) / (|z̄| - α)) + log₁₀((σ_Z + γ) / (σ_Z - γ))`. -/
theorem abs_cestacDigits_sub_le_of_le (S : Finset ι) {τ : ℝ} (hτ : 0 < τ) (z e : ι → ℝ)
    {α γ : ℝ} (hmean_le : |ProbabilityTheory.finsetSampleMean S e| ≤ α)
    (hmean_lt : α < |ProbabilityTheory.finsetSampleMean S z|)
    (hstd_le : sampleStdDev S e ≤ γ) (hstd_lt : γ < sampleStdDev S z) :
    |cestacDigits S τ (z + e) - cestacDigits S τ z| ≤
      Real.logb 10
        ((|ProbabilityTheory.finsetSampleMean S z| + α) /
          (|ProbabilityTheory.finsetSampleMean S z| - α)) +
      Real.logb 10 ((sampleStdDev S z + γ) / (sampleStdDev S z - γ)) := by
  have hbound := abs_cestacDigits_sub_le S hτ z e (lt_of_le_of_lt hmean_le hmean_lt)
    (lt_of_le_of_lt hstd_le hstd_lt)
  have hlogμ := logb_ratio_mono (abs_nonneg _) hmean_le hmean_lt
  have hlogσ := logb_ratio_mono (sampleStdDev_nonneg S e) hstd_le hstd_lt
  linarith

end CestacDigits

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma sqrt_hundred : Real.sqrt 100 = 10 := by
  rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma one_lt_sqrt_three : 1 < Real.sqrt 3 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)

private lemma fin3_sampleMean (a b c : ℝ) :
    ProbabilityTheory.finsetSampleMean (Finset.univ : Finset (Fin 3)) ![a, b, c] =
      (a + b + c) / 3 := by
  simp only [ProbabilityTheory.finsetSampleMean_apply, Fin.sum_univ_three, Finset.card_univ,
    Fintype.card_fin, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_ofNat]

private lemma fin3_sampleStdDev (a b c : ℝ) :
    sampleStdDev (Finset.univ : Finset (Fin 3)) ![a, b, c] =
      Real.sqrt (((a - (a + b + c) / 3) ^ 2 + (b - (a + b + c) / 3) ^ 2 +
        (c - (a + b + c) / 3) ^ 2) / 2) := by
  rw [sampleStdDev_def, ProbabilityTheory.besselSampleVariance_def, fin3_sampleMean]
  simp only [Fin.sum_univ_three, Finset.card_univ, Fintype.card_fin, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  norm_num

private lemma witness_e_mean :
    ProbabilityTheory.finsetSampleMean (Finset.univ : Finset (Fin 3)) ![0, 1 / 10, -1 / 10] =
      0 := by
  rw [fin3_sampleMean]; norm_num

private lemma witness_e_std :
    sampleStdDev (Finset.univ : Finset (Fin 3)) ![0, 1 / 10, -1 / 10] = 1 / 10 := by
  rw [fin3_sampleStdDev]; norm_num [sqrt_hundred]

/-- Active non-vacuity witness on `Fin 3 → ℝ` for `abs_cestacDigits_sub_le`: with
`z = ![9, 10, 11]` and `e = ![0, 1 / 10, -1 / 10]`, both strict perturbation hypotheses hold,
`cestacDigits` changes strictly (`log₁₀(10 / √91) > 0`), and the logarithmic perturbation bound
evaluates cleanly to `log₁₀(11 / 9)`. -/
theorem cestacDigits_perturbation_witness_fin_three :
    let S : Finset (Fin 3) := Finset.univ
    let z : Fin 3 → ℝ := ![9, 10, 11]
    let e : Fin 3 → ℝ := ![0, 1 / 10, -1 / 10]
    ProbabilityTheory.finsetSampleMean S z = 10 ∧
      sampleStdDev S z = 1 ∧
      ProbabilityTheory.finsetSampleMean S e = 0 ∧
      sampleStdDev S e = 1 / 10 ∧
      |ProbabilityTheory.finsetSampleMean S e| < |ProbabilityTheory.finsetSampleMean S z| ∧
      sampleStdDev S e < sampleStdDev S z ∧
      0 < cestacDigits S 1 z ∧
      0 < cestacDigits S 1 (z + e) ∧
      0 < |cestacDigits S 1 (z + e) - cestacDigits S 1 z| ∧
      |cestacDigits S 1 (z + e) - cestacDigits S 1 z| = Real.logb 10 (10 / Real.sqrt 91) ∧
      |cestacDigits S 1 (z + e) - cestacDigits S 1 z| ≤ Real.logb 10 (11 / 9) := by
  intro S z e
  have hMz : ProbabilityTheory.finsetSampleMean S z = 10 := by rw [fin3_sampleMean]; norm_num
  have hSz : sampleStdDev S z = 1 := by rw [fin3_sampleStdDev]; norm_num
  have hMe : ProbabilityTheory.finsetSampleMean S e = 0 := witness_e_mean
  have hSe : sampleStdDev S e = 1 / 10 := witness_e_std
  have hmean :
      |ProbabilityTheory.finsetSampleMean S e| < |ProbabilityTheory.finsetSampleMean S z| := by
    rw [hMe, hMz]; norm_num
  have hstd : sampleStdDev S e < sampleStdDev S z := by rw [hSe, hSz]; norm_num
  have hMze : ProbabilityTheory.finsetSampleMean S (z + e) = 10 := by
    rw [finsetSampleMean_add, hMz, hMe, add_zero]
  have hSze : sampleStdDev S (z + e) = Real.sqrt 91 / 10 := by
    rw [sampleStdDev_def, ProbabilityTheory.besselSampleVariance_def, hMze]
    have hvar : (∑ i ∈ S, ((z + e) i - 10) ^ 2) / ((S.card : ℝ) - 1) = 91 / 100 := by
      simp only [S, z, e, Fin.sum_univ_three, Finset.card_univ, Fintype.card_fin, Pi.add_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    rw [hvar, Real.sqrt_div (by norm_num), sqrt_hundred]
  have hsqrt91_pos : 0 < Real.sqrt 91 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt91_lt : Real.sqrt 91 < 10 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hDz_pos : 0 < cestacDigits S 1 z := by
    rw [cestacDigits_def, hMz, hSz]
    simp only [S, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, one_mul, div_one]
    refine Real.logb_pos (by norm_num) ?_
    have hgt := one_lt_sqrt_three; norm_num; linarith
  have hDze_pos : 0 < cestacDigits S 1 (z + e) := by
    rw [cestacDigits_def, hMze, hSze]
    simp only [S, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, one_mul]
    refine Real.logb_pos (by norm_num) ?_
    rw [lt_div_iff₀ (div_pos hsqrt91_pos (by norm_num)), one_mul]
    have hlt1 : Real.sqrt 91 / 10 < 1 := (div_lt_one (by norm_num)).mpr hsqrt91_lt
    have hgt := one_lt_sqrt_three; norm_num; linarith
  have hdiff_eq : cestacDigits S 1 (z + e) - cestacDigits S 1 z =
      Real.logb 10 (10 / Real.sqrt 91) := by
    rw [cestacDigits_def, cestacDigits_def, hMze, hSze, hMz, hSz]
    simp only [S, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, one_mul, div_one]
    have hnum1 : Real.sqrt 3 * |(10 : ℝ)| / (Real.sqrt 91 / 10) ≠ 0 := by positivity
    have hnum2 : Real.sqrt 3 * |(10 : ℝ)| ≠ 0 := by positivity
    rw [← Real.logb_div hnum1 hnum2]
    congr 1; field_simp [hsqrt91_pos.ne']
  have hlog_pos : 0 < Real.logb 10 (10 / Real.sqrt 91) :=
    Real.logb_pos (by norm_num) ((one_lt_div hsqrt91_pos).mpr hsqrt91_lt)
  have habs_eq : |cestacDigits S 1 (z + e) - cestacDigits S 1 z| =
      Real.logb 10 (10 / Real.sqrt 91) := by rw [hdiff_eq, abs_of_pos hlog_pos]
  have hbound : |cestacDigits S 1 (z + e) - cestacDigits S 1 z| ≤ Real.logb 10 (11 / 9) := by
    have h := abs_cestacDigits_sub_le S zero_lt_one z e hmean hstd
    rw [hMz, hMe, hSz, hSe] at h
    simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_zero, add_zero, sub_zero,
      div_self (by norm_num : (10 : ℝ) ≠ 0), Real.logb_one, zero_add,
      show ((1 : ℝ) + 1 / 10) / (1 - 1 / 10) = 11 / 9 by norm_num] using h
  exact ⟨hMz, hSz, hMe, hSe, hmean, hstd, hDz_pos, hDze_pos,
    habs_eq ▸ hlog_pos, habs_eq, hbound⟩

/-- Sharpness witness for `sampleStdDev S e < sampleStdDev S z` in `abs_cestacDigits_sub_le`:
when `z` is the constant sample `fun _ ↦ 10` on `Fin 3` (`sampleStdDev S z = 0`) and
`e = ![0, 1 / 10, -1 / 10]`, the mean condition holds (`0 < 10`) while the standard-deviation
bound fails (`|cestacDigits S 1 (z + e) - cestacDigits S 1 z| > 2 > 0`). -/
theorem not_abs_cestacDigits_sub_le_of_sampleStdDev_eq_zero :
    let S : Finset (Fin 3) := Finset.univ
    let z : Fin 3 → ℝ := fun _ ↦ 10
    let e : Fin 3 → ℝ := ![0, 1 / 10, -1 / 10]
    sampleStdDev S z = 0 ∧
      sampleStdDev S e = 1 / 10 ∧
      |ProbabilityTheory.finsetSampleMean S e| < |ProbabilityTheory.finsetSampleMean S z| ∧
      ¬ sampleStdDev S e < sampleStdDev S z ∧
      ¬ (|cestacDigits S 1 (z + e) - cestacDigits S 1 z| ≤
        Real.logb 10
          ((|ProbabilityTheory.finsetSampleMean S z| + |ProbabilityTheory.finsetSampleMean S e|) /
            (|ProbabilityTheory.finsetSampleMean S z| -
              |ProbabilityTheory.finsetSampleMean S e|)) +
        Real.logb 10
          ((sampleStdDev S z + sampleStdDev S e) / (sampleStdDev S z - sampleStdDev S e))) := by
  intro S z e
  have hMz : ProbabilityTheory.finsetSampleMean S z = 10 :=
    ProbabilityTheory.finsetSampleMean_const Finset.univ_nonempty 10
  have hSz : sampleStdDev S z = 0 := sampleStdDev_const S 10
  have hMe : ProbabilityTheory.finsetSampleMean S e = 0 := witness_e_mean
  have hSe : sampleStdDev S e = 1 / 10 := witness_e_std
  have hmean :
      |ProbabilityTheory.finsetSampleMean S e| < |ProbabilityTheory.finsetSampleMean S z| := by
    rw [hMe, hMz]; norm_num
  have hnot_std : ¬ sampleStdDev S e < sampleStdDev S z := by rw [hSe, hSz]; norm_num
  have hDz : cestacDigits S 1 z = 0 := cestacDigits_const S 1 10
  have hMze : ProbabilityTheory.finsetSampleMean S (z + e) = 10 := by
    rw [finsetSampleMean_add, hMz, hMe, add_zero]
  have hSze : sampleStdDev S (z + e) = 1 / 10 := by
    have hze : z + e = fun i ↦ e i + 10 := by ext i; simp [z, add_comm]
    rw [hze, sampleStdDev_add_const Finset.univ_nonempty e 10, hSe]
  have hDze_pos : 0 < cestacDigits S 1 (z + e) := by
    rw [cestacDigits_def, hMze, hSze]
    simp only [S, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, one_mul]
    refine Real.logb_pos (by norm_num) ?_
    rw [lt_div_iff₀ (by norm_num), one_mul]
    have hgt := one_lt_sqrt_three; norm_num; linarith
  have hrhs0 :
      Real.logb 10
        ((|ProbabilityTheory.finsetSampleMean S z| + |ProbabilityTheory.finsetSampleMean S e|) /
          (|ProbabilityTheory.finsetSampleMean S z| - |ProbabilityTheory.finsetSampleMean S e|)) +
      Real.logb 10
        ((sampleStdDev S z + sampleStdDev S e) / (sampleStdDev S z - sampleStdDev S e)) = 0 := by
    rw [hMz, hMe, hSz, hSe]; norm_num
  refine ⟨hSz, hSe, hmean, hnot_std, fun hle ↦ ?_⟩
  rw [hDz, sub_zero, abs_of_pos hDze_pos, hrhs0] at hle; linarith

/-- Sharpness witness for `|finsetSampleMean S e| < |finsetSampleMean S z|` in
`abs_cestacDigits_sub_le`: when `z = ![-1, 0, 1]` on `Fin 3` (`finsetSampleMean S z = 0`,
`sampleStdDev S z = 1`) and `e = fun _ ↦ 1 / 10` (`sampleStdDev S e = 0`), the standard-deviation
condition holds (`0 < 1`) while the mean condition and conclusion both fail. -/
theorem not_abs_cestacDigits_sub_le_of_finsetSampleMean_eq_zero :
    let S : Finset (Fin 3) := Finset.univ
    let z : Fin 3 → ℝ := ![-1, 0, 1]
    let e : Fin 3 → ℝ := fun _ ↦ 1 / 10
    ProbabilityTheory.finsetSampleMean S z = 0 ∧
      sampleStdDev S z = 1 ∧
      sampleStdDev S e = 0 ∧
      sampleStdDev S e < sampleStdDev S z ∧
      ¬ |ProbabilityTheory.finsetSampleMean S e| < |ProbabilityTheory.finsetSampleMean S z| ∧
      ¬ (|cestacDigits S 1 (z + e) - cestacDigits S 1 z| ≤
        Real.logb 10
          ((|ProbabilityTheory.finsetSampleMean S z| + |ProbabilityTheory.finsetSampleMean S e|) /
            (|ProbabilityTheory.finsetSampleMean S z| -
              |ProbabilityTheory.finsetSampleMean S e|)) +
        Real.logb 10
          ((sampleStdDev S z + sampleStdDev S e) / (sampleStdDev S z - sampleStdDev S e))) := by
  intro S z e
  have hMz : ProbabilityTheory.finsetSampleMean S z = 0 := by rw [fin3_sampleMean]; norm_num
  have hSz : sampleStdDev S z = 1 := by rw [fin3_sampleStdDev]; norm_num
  have hMe : ProbabilityTheory.finsetSampleMean S e = 1 / 10 :=
    ProbabilityTheory.finsetSampleMean_const Finset.univ_nonempty (1 / 10)
  have hSe : sampleStdDev S e = 0 := sampleStdDev_const S (1 / 10)
  have hstd : sampleStdDev S e < sampleStdDev S z := by rw [hSe, hSz]; norm_num
  have hnot_mean :
      ¬ |ProbabilityTheory.finsetSampleMean S e| < |ProbabilityTheory.finsetSampleMean S z| := by
    rw [hMe, hMz]; norm_num
  have hDz : cestacDigits S 1 z = 0 := by rw [cestacDigits_def, hMz]; simp
  have hMze : ProbabilityTheory.finsetSampleMean S (z + e) = 1 / 10 := by
    rw [finsetSampleMean_add, hMz, hMe, zero_add]
  have hSze : sampleStdDev S (z + e) = 1 := by
    have hze : z + e = fun i ↦ z i + 1 / 10 := rfl
    rw [hze, sampleStdDev_add_const Finset.univ_nonempty z (1 / 10), hSz]
  have hDze_neg : cestacDigits S 1 (z + e) < 0 := by
    rw [cestacDigits_def, hMze, hSze]
    simp only [S, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, one_mul, div_one]
    have hsqrt3_lt : Real.sqrt 3 < 10 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    refine Real.logb_neg (by norm_num) (by positivity) ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]; linarith
  have hrhs0 :
      Real.logb 10
        ((|ProbabilityTheory.finsetSampleMean S z| + |ProbabilityTheory.finsetSampleMean S e|) /
          (|ProbabilityTheory.finsetSampleMean S z| - |ProbabilityTheory.finsetSampleMean S e|)) +
      Real.logb 10
        ((sampleStdDev S z + sampleStdDev S e) / (sampleStdDev S z - sampleStdDev S e)) = 0 := by
    rw [hMz, hMe, hSz, hSe]; norm_num
  refine ⟨hMz, hSz, hSe, hstd, hnot_mean, fun hle ↦ ?_⟩
  rw [hDz, sub_zero, abs_of_neg hDze_neg, hrhs0] at hle; linarith

end Witnesses

end NumericalAnalysis

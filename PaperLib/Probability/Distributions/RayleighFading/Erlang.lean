module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Gamma.Basic

import PaperLib.Probability.Distributions.GeneralizedInverseGaussian
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.Sum

/-!
# Erlang Distributions, Threshold Probabilities, and Shifted-Reciprocal Bessel Integrals

Reusable probability theory and improper integral identities for Erlang laws, exponential–Erlang
threshold events, and shifted-reciprocal Bessel outage integrals:

1. **Erlang measure and finite-sum closure**: `PaperLib.ProbabilityTheory.erlangMeasure` (defined
   as `Measure.dirac 0` at shape `0` and `gammaMeasure n r` at positive integer shapes), finiteness
   and probability instances, nonnegativity almost everywhere, convolution closure, and finite-sum
   closure `PaperLib.ProbabilityTheory.iIndepFun.hasLaw_sum_erlangMeasure` for independent Erlang
   random variables.
2. **Erlang CDF and survival functions**: `PaperLib.ProbabilityTheory.erlangCDF` and
   `PaperLib.ProbabilityTheory.erlangTail`, unit-interval bounds, strict monotonicity of `erlangCDF`
   on `[0, ∞)` for positive shapes, and closed-form `Iic`, `Iio`, `Ioi`, and `Ici` real measures of
   `gammaMeasure (n + 1) ψ` and `erlangMeasure n ψ`.
3. **Exponential–Erlang threshold probability**:
   `PaperLib.ProbabilityTheory.integral_exp_tail_mul_exp_Ioi` and
   `PaperLib.ProbabilityTheory.prob_exp_lt_and_add_erlang_ge`, evaluating
   `P.real {ω | Y ω < τ₁ ∧ τ₂ ≤ Y ω + R ω}` for independent `Y ~ Exp(ψ)` and `R ~ Erlang(n, ψ)`.
4. **Shifted-reciprocal Bessel integrals and finite-interval bounds**:
   `PaperLib.ProbabilityTheory.integral_rpow_neg_mul_exp_neg_div_Ioi`,
   `PaperLib.ProbabilityTheory.integral_exp_neg_mul_sub_div_Ioi`, two-sided bounds and the
   corrected truncation error bound
   `PaperLib.ProbabilityTheory.abs_integral_exp_neg_mul_sub_div_Ioc_sub_le` on `(0, x₁]`,
   `PaperLib.ProbabilityTheory.integral_erlangCDF_shifted_ratio_Ioi`,
   `PaperLib.ProbabilityTheory.integral_pow_mul_exp_neg_mul_Ioi`, and
   `PaperLib.ProbabilityTheory.integral_erlangCDF_linear_exp_Ioi`.

## Main declarations

* `PaperLib.ProbabilityTheory.erlangMeasure`, `PaperLib.ProbabilityTheory.erlangMeasure_def`,
  `PaperLib.ProbabilityTheory.erlangMeasure_zero`, `PaperLib.ProbabilityTheory.erlangMeasure_succ`,
  `PaperLib.ProbabilityTheory.erlangMeasure_one`,
  `PaperLib.ProbabilityTheory.instSigmaFiniteErlangMeasure`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_erlangMeasure`,
  `PaperLib.ProbabilityTheory.isFiniteMeasure_erlangMeasure`,
  `PaperLib.ProbabilityTheory.instIsFiniteMeasureErlangMeasure`,
  `PaperLib.ProbabilityTheory.ae_nonneg_erlangMeasure`,
  `PaperLib.ProbabilityTheory.erlangMeasure_conv_erlangMeasure`,
  `PaperLib.ProbabilityTheory.iIndepFun.hasLaw_sum_erlangMeasure`: Erlang measure, basic instances,
  convolution, and independent finite sums.
* `PaperLib.ProbabilityTheory.erlangCDF`, `PaperLib.ProbabilityTheory.erlangCDF_def`,
  `PaperLib.ProbabilityTheory.erlangCDF_of_nonneg`, `PaperLib.ProbabilityTheory.erlangCDF_of_neg`,
  `PaperLib.ProbabilityTheory.erlangTail`, `PaperLib.ProbabilityTheory.erlangTail_def`,
  `PaperLib.ProbabilityTheory.erlangTail_of_nonneg`,
  `PaperLib.ProbabilityTheory.erlangTail_of_neg`,
  `PaperLib.ProbabilityTheory.erlangCDF_add_erlangTail`,
  `PaperLib.ProbabilityTheory.erlangTail_eq_one_sub_erlangCDF`,
  `PaperLib.ProbabilityTheory.erlangCDF_eq_one_sub_erlangTail`,
  `PaperLib.ProbabilityTheory.erlangTail_nonneg`, `PaperLib.ProbabilityTheory.erlangTail_le_one`,
  `PaperLib.ProbabilityTheory.erlangCDF_nonneg`, `PaperLib.ProbabilityTheory.erlangCDF_le_one`,
  `PaperLib.ProbabilityTheory.strictMonoOn_erlangCDF_Ici`,
  `PaperLib.ProbabilityTheory.strictAntiOn_erlangTail_Ici`,
  `PaperLib.ProbabilityTheory.cdf_gammaMeasure_nat_succ`,
  `PaperLib.ProbabilityTheory.measureReal_Iic_gammaMeasure_nat_succ`,
  `PaperLib.ProbabilityTheory.measureReal_Iio_gammaMeasure_nat_succ`,
  `PaperLib.ProbabilityTheory.measureReal_Ioi_gammaMeasure_nat_succ`,
  `PaperLib.ProbabilityTheory.measureReal_Ici_gammaMeasure_nat_succ`,
  `PaperLib.ProbabilityTheory.cdf_erlangMeasure`,
  `PaperLib.ProbabilityTheory.measureReal_Iic_erlangMeasure`,
  `PaperLib.ProbabilityTheory.measureReal_Ioi_erlangMeasure`,
  `PaperLib.ProbabilityTheory.measureReal_Iio_erlangMeasure_succ`,
  `PaperLib.ProbabilityTheory.measureReal_Ici_erlangMeasure_succ`: Erlang CDF, survival tail,
  bounds, strict monotonicity, and Gamma/Erlang interval probabilities.
* `PaperLib.ProbabilityTheory.integral_exp_tail_mul_exp_Ioi`,
  `PaperLib.ProbabilityTheory.prob_exp_lt_and_add_erlang_ge`: exponential–exponential tail integral
  and correlated exponential–Erlang threshold probability.
* `PaperLib.ProbabilityTheory.integral_rpow_neg_mul_exp_neg_div_Ioi`,
  `PaperLib.ProbabilityTheory.integral_exp_neg_mul_sub_div_Ioi`,
  `PaperLib.ProbabilityTheory.le_integral_exp_neg_mul_sub_div_Ioc`,
  `PaperLib.ProbabilityTheory.integral_exp_neg_mul_sub_div_Ioc_le`,
  `PaperLib.ProbabilityTheory.integral_exp_neg_mul_sub_div_Ioc_le_exp_mul`,
  `PaperLib.ProbabilityTheory.abs_integral_exp_neg_mul_sub_div_Ioc_sub_le`,
  `PaperLib.ProbabilityTheory.not_abs_integral_exp_neg_mul_sub_div_Ioc_sub_le_besselK`,
  `PaperLib.ProbabilityTheory.integral_erlangCDF_shifted_ratio_Ioi`,
  `PaperLib.ProbabilityTheory.integral_pow_mul_exp_neg_mul_Ioi`,
  `PaperLib.ProbabilityTheory.integral_erlangCDF_linear_exp_Ioi_eq_one_sub_sum`,
  `PaperLib.ProbabilityTheory.integral_erlangCDF_linear_exp_Ioi`: Bessel-$K$ reciprocal-exponential
  integrals, finite-interval truncation bounds, and shifted-ratio / linear Erlang outage
  integrals.

## References

* Hongjiang Lei, Mingxu Yang, Ki-Hong Park, Nasir Saeed, Xusheng She, et al., *Dynamic Resource
  Management in CDRT Systems through Adaptive NOMA*, arXiv:2310.14200 (2023) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### Erlang measure, probability instances, and independent sums -/

/-- Erlang distribution `Erlang(n, r)` on `ℝ`: `Measure.dirac 0` when `n = 0`, and
`gammaMeasure n r` when `n ≥ 1`. -/
@[expose] def erlangMeasure (n : ℕ) (r : ℝ) : Measure ℝ :=
  if n = 0 then Measure.dirac 0 else gammaMeasure (n : ℝ) r

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.erlangMeasure`. -/
theorem erlangMeasure_def (n : ℕ) (r : ℝ) :
    erlangMeasure n r = if n = 0 then Measure.dirac 0 else gammaMeasure (n : ℝ) r := rfl

@[simp]
theorem erlangMeasure_zero (r : ℝ) : erlangMeasure 0 r = Measure.dirac 0 :=
  ite_eq_left rfl

@[simp]
theorem erlangMeasure_succ (n : ℕ) (r : ℝ) :
    erlangMeasure (n + 1) r = gammaMeasure ((n : ℝ) + 1) r := by
  rw [erlangMeasure_def, ite_eq_right (Nat.succ_ne_zero n), Nat.cast_succ]

/-- Shape-one Erlang measure coincides with `ProbabilityTheory.expMeasure`. -/
theorem erlangMeasure_one (r : ℝ) : erlangMeasure 1 r = expMeasure r := by
  change (if (1 : ℕ) = 0 then Measure.dirac 0 else gammaMeasure ((1 : ℕ) : ℝ) r) =
    gammaMeasure 1 r
  simp

/-- Every Erlang measure is `SigmaFinite`. -/
instance instSigmaFiniteErlangMeasure (n : ℕ) (r : ℝ) : SigmaFinite (erlangMeasure n r) := by
  cases n with
  | zero => rw [erlangMeasure_zero]; infer_instance
  | succ k => rw [erlangMeasure_succ]; infer_instance

/-- For positive rate `r > 0`, `erlangMeasure n r` is a probability measure for every `n : ℕ`. -/
theorem isProbabilityMeasure_erlangMeasure (n : ℕ) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (erlangMeasure n r) := by
  cases n with
  | zero => rw [erlangMeasure_zero]; infer_instance
  | succ k =>
    rw [erlangMeasure_succ]
    exact isProbabilityMeasure_gammaMeasure (by positivity) hr

/-- For positive rate `r > 0`, `erlangMeasure n r` is a finite measure for every `n : ℕ`. -/
theorem isFiniteMeasure_erlangMeasure (n : ℕ) {r : ℝ} (hr : 0 < r) :
    IsFiniteMeasure (erlangMeasure n r) := by
  have _ : IsProbabilityMeasure (erlangMeasure n r) := isProbabilityMeasure_erlangMeasure n hr
  infer_instance

/-- Typeclass `IsFiniteMeasure` instance for `erlangMeasure n r` under `[Fact (0 < r)]`. -/
instance instIsFiniteMeasureErlangMeasure (n : ℕ) (r : ℝ) [Fact (0 < r)] :
    IsFiniteMeasure (erlangMeasure n r) :=
  isFiniteMeasure_erlangMeasure n Fact.out

/-- Samples from `erlangMeasure n r` are almost everywhere nonnegative. -/
theorem ae_nonneg_erlangMeasure (n : ℕ) (r : ℝ) : ∀ᵐ x ∂erlangMeasure n r, 0 ≤ x := by
  cases n with
  | zero => simp
  | succ k =>
    rw [erlangMeasure_succ]
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure ((k : ℝ) + 1) r] with x hx
    exact hx.le

/-- Convolution of two Erlang laws with a common positive rate adds their integer shapes. -/
theorem erlangMeasure_conv_erlangMeasure (m n : ℕ) {r : ℝ} (hr : 0 < r) :
    erlangMeasure m r ∗ erlangMeasure n r = erlangMeasure (m + n) r := by
  cases m with
  | zero => simp [Measure.dirac_conv]
  | succ j =>
    cases n with
    | zero => simp [Measure.conv_dirac]
    | succ k =>
      rw [erlangMeasure_succ, erlangMeasure_succ,
        TauCeti.Probability.gammaMeasure_conv_gammaMeasure (by positivity) (by positivity) hr]
      have hne : j + 1 + (k + 1) ≠ 0 := by omega
      rw [erlangMeasure_def, ite_eq_right hne]
      congr 1
      push_cast
      ring

/-- A finite sum of independent Erlang random variables with a common positive rate `r` has the
Erlang law with summed integer shape. -/
theorem iIndepFun.hasLaw_sum_erlangMeasure {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} {k : ι → ℕ} {r : ℝ} {s : Finset ι} (hindep : iIndepFun X P) (hr : 0 < r)
    (hlaw : ∀ i ∈ s, HasLaw (X i) (erlangMeasure (k i) r) P) :
    HasLaw (fun ω ↦ ∑ i ∈ s, X i ω) (erlangMeasure (∑ i ∈ s, k i) r) P := by
  classical
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let sPos : Finset ι := s.filter (fun i ↦ k i ≠ 0)
  have hzero_ae : ∀ i ∈ s \ sPos, ∀ᵐ ω ∂P, X i ω = 0 := by
    intro i hi
    rw [Finset.mem_sdiff, Finset.mem_filter, not_and, not_not] at hi
    have hki : k i = 0 := hi.2 hi.1
    have hiLaw := hlaw i hi.1
    rw [hki, erlangMeasure_zero] at hiLaw
    exact (hiLaw.ae_iff (measurableSet_singleton (0 : ℝ)).mem).2 (by simp)
  have hae_eq : (fun ω ↦ ∑ i ∈ s, X i ω) =ᵐ[P] fun ω ↦ ∑ i ∈ sPos, X i ω := by
    have hball : ∀ᵐ ω ∂P, ∀ i ∈ s \ sPos, X i ω = 0 :=
      (ae_ball_iff (s \ sPos).countable_toSet).2 hzero_ae
    filter_upwards [hball] with ω hω
    have hsplit : sPos ∪ (s \ sPos) = s := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have hdisj : Disjoint sPos (s \ sPos) := Finset.disjoint_sdiff
    conv_lhs => rw [← hsplit, Finset.sum_union hdisj]
    rw [Finset.sum_eq_zero hω, add_zero]
  have hsum_k : ∑ i ∈ s, k i = ∑ i ∈ sPos, k i := by
    symm
    exact Finset.sum_filter_of_ne fun i _ hi ↦ hi
  rcases sPos.eq_empty_or_nonempty with hsEmpty | hsPos
  · have hsum0 : ∑ i ∈ s, k i = 0 := by rw [hsum_k, hsEmpty, Finset.sum_empty]
    have hae0 : (fun ω ↦ ∑ i ∈ s, X i ω) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hae_eq] with ω hω
      rw [hω, hsEmpty, Finset.sum_empty]
    have hconst : HasLaw (fun _ : Ω ↦ (0 : ℝ)) (erlangMeasure 0 r) P := by
      refine ⟨measurable_const.aemeasurable, ?_⟩
      rw [Measure.map_const, measure_univ, one_smul, erlangMeasure_zero]
    rw [hsum0]
    exact hconst.congr hae0
  · have ha_pos : ∀ i ∈ sPos, (0 : ℝ) < (k i : ℝ) := fun i hi ↦ by
      rw [Finset.mem_filter] at hi
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi.2)
    have hgamma_law : ∀ i ∈ sPos, HasLaw (X i) (gammaMeasure (k i : ℝ) r) P := by
      intro i hi
      rw [Finset.mem_filter] at hi
      have hiLaw := hlaw i hi.1
      rwa [erlangMeasure_def, ite_eq_right hi.2] at hiLaw
    have hsum_law := hindep.hasLaw_sum_gammaMeasure hr hsPos ha_pos hgamma_law
    have hsum_ne : ∑ i ∈ s, k i ≠ 0 := by
      rw [hsum_k]
      obtain ⟨i₀, hi₀⟩ := hsPos
      have hpos0 : 0 < k i₀ := Nat.pos_of_ne_zero (Finset.mem_filter.mp hi₀).2
      exact Nat.ne_of_gt (lt_of_lt_of_le hpos0 (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi₀))
    have hlaw_target : HasLaw (fun ω ↦ ∑ i ∈ sPos, X i ω) (erlangMeasure (∑ i ∈ s, k i) r) P := by
      rw [erlangMeasure_def, ite_eq_right hsum_ne, hsum_k, Nat.cast_sum]
      exact hsum_law
    exact hlaw_target.congr hae_eq

/-! ### Erlang cumulative distribution and survival functions -/

/-- Cumulative distribution function of `Erlang(n, ψ)`:
`1 - exp (-ψ * y) * ∑ m < n, (ψ * y) ^ m / m !` for `0 ≤ y` and `0` for `y < 0`. -/
@[expose] def erlangCDF (n : ℕ) (ψ y : ℝ) : ℝ :=
  if 0 ≤ y then
    1 - Real.exp (-ψ * y) * ∑ m ∈ Finset.range n, (ψ * y) ^ m / (m.factorial : ℝ)
  else 0

/-- Survival (complementary cumulative distribution) function of `Erlang(n, ψ)`:
`exp (-ψ * y) * ∑ m < n, (ψ * y) ^ m / m !` for `0 ≤ y` and `1` for `y < 0`. -/
@[expose] def erlangTail (n : ℕ) (ψ y : ℝ) : ℝ :=
  if 0 ≤ y then
    Real.exp (-ψ * y) * ∑ m ∈ Finset.range n, (ψ * y) ^ m / (m.factorial : ℝ)
  else 1

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.erlangCDF`. -/
theorem erlangCDF_def (n : ℕ) (ψ y : ℝ) :
    erlangCDF n ψ y =
      if 0 ≤ y then
        1 - Real.exp (-ψ * y) * ∑ m ∈ Finset.range n, (ψ * y) ^ m / (m.factorial : ℝ)
      else 0 := rfl

@[simp]
theorem erlangCDF_of_nonneg (n : ℕ) (ψ : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    erlangCDF n ψ y =
      1 - Real.exp (-ψ * y) * ∑ m ∈ Finset.range n, (ψ * y) ^ m / (m.factorial : ℝ) :=
  ite_eq_left hy

@[simp]
theorem erlangCDF_of_neg (n : ℕ) (ψ : ℝ) {y : ℝ} (hy : y < 0) :
    erlangCDF n ψ y = 0 :=
  ite_eq_right (not_le.mpr hy)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.erlangTail`. -/
theorem erlangTail_def (n : ℕ) (ψ y : ℝ) :
    erlangTail n ψ y =
      if 0 ≤ y then
        Real.exp (-ψ * y) * ∑ m ∈ Finset.range n, (ψ * y) ^ m / (m.factorial : ℝ)
      else 1 := rfl

@[simp]
theorem erlangTail_of_nonneg (n : ℕ) (ψ : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    erlangTail n ψ y =
      Real.exp (-ψ * y) * ∑ m ∈ Finset.range n, (ψ * y) ^ m / (m.factorial : ℝ) :=
  ite_eq_left hy

@[simp]
theorem erlangTail_of_neg (n : ℕ) (ψ : ℝ) {y : ℝ} (hy : y < 0) :
    erlangTail n ψ y = 1 :=
  ite_eq_right (not_le.mpr hy)

/-- `erlangCDF` and `erlangTail` sum identically to `1`. -/
theorem erlangCDF_add_erlangTail (n : ℕ) (ψ y : ℝ) :
    erlangCDF n ψ y + erlangTail n ψ y = 1 := by
  rcases le_or_gt 0 y with hy | hy
  · simp [hy]
  · simp [hy]

/-- Expresses `erlangTail` as `1 - erlangCDF`. -/
theorem erlangTail_eq_one_sub_erlangCDF (n : ℕ) (ψ y : ℝ) :
    erlangTail n ψ y = 1 - erlangCDF n ψ y := by
  linarith [erlangCDF_add_erlangTail n ψ y]

/-- Expresses `erlangCDF` as `1 - erlangTail`. -/
theorem erlangCDF_eq_one_sub_erlangTail (n : ℕ) (ψ y : ℝ) :
    erlangCDF n ψ y = 1 - erlangTail n ψ y := by
  linarith [erlangCDF_add_erlangTail n ψ y]

/-- `erlangTail n ψ y` is nonnegative for `0 ≤ ψ`. -/
theorem erlangTail_nonneg (n : ℕ) {ψ : ℝ} (hψ : 0 ≤ ψ) (y : ℝ) : 0 ≤ erlangTail n ψ y := by
  rcases le_or_gt 0 y with hy | hy
  · rw [erlangTail_of_nonneg n ψ hy]
    exact mul_nonneg (Real.exp_pos _).le
      (Finset.sum_nonneg fun m _ ↦ div_nonneg (pow_nonneg (mul_nonneg hψ hy) m) (by positivity))
  · rw [erlangTail_of_neg n ψ hy]
    exact zero_le_one

/-- `erlangTail n ψ y` is at most `1` for `0 ≤ ψ`. -/
theorem erlangTail_le_one (n : ℕ) {ψ : ℝ} (hψ : 0 ≤ ψ) (y : ℝ) : erlangTail n ψ y ≤ 1 := by
  rcases le_or_gt 0 y with hy | hy
  · rw [erlangTail_of_nonneg n ψ hy]
    have hsum : ∑ m ∈ Finset.range n, (ψ * y) ^ m / (m.factorial : ℝ) ≤ Real.exp (ψ * y) :=
      Real.sum_le_exp_of_nonneg (mul_nonneg hψ hy) n
    calc
      Real.exp (-ψ * y) * ∑ m ∈ Finset.range n, (ψ * y) ^ m / (m.factorial : ℝ)
        ≤ Real.exp (-ψ * y) * Real.exp (ψ * y) :=
          mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  · rw [erlangTail_of_neg n ψ hy]

/-- `erlangCDF n ψ y` is nonnegative for `0 ≤ ψ`. -/
theorem erlangCDF_nonneg (n : ℕ) {ψ : ℝ} (hψ : 0 ≤ ψ) (y : ℝ) : 0 ≤ erlangCDF n ψ y := by
  rw [erlangCDF_eq_one_sub_erlangTail]
  exact sub_nonneg.mpr (erlangTail_le_one n hψ y)

/-- `erlangCDF n ψ y` is at most `1` for `0 ≤ ψ`. -/
theorem erlangCDF_le_one (n : ℕ) {ψ : ℝ} (hψ : 0 ≤ ψ) (y : ℝ) : erlangCDF n ψ y ≤ 1 := by
  rw [erlangCDF_eq_one_sub_erlangTail]
  exact sub_le_self 1 (erlangTail_nonneg n hψ y)

private lemma erlangCDF_succ_eq_regularizedGamma (n : ℕ) {ψ : ℝ} (hψ : 0 < ψ) (y : ℝ) :
    erlangCDF (n + 1) ψ y = TauCeti.regularizedGamma ((n : ℝ) + 1) (ψ * y) := by
  rcases le_or_gt 0 y with hy | hy
  · rw [erlangCDF_of_nonneg (n + 1) ψ hy, ← Nat.cast_succ,
      TauCeti.regularizedGamma_natCast (Nat.succ_ne_zero n) (mul_nonneg hψ.le hy), neg_mul]
  · rw [erlangCDF_of_neg (n + 1) ψ hy, TauCeti.regularizedGamma_eq_zero_of_nonpos_right _
      (mul_nonpos_of_nonneg_of_nonpos hψ.le hy.le)]

/-- For positive shape `n + 1` and rate `ψ > 0`, `erlangCDF (n + 1) ψ` is strictly increasing on
`[0, ∞)`. -/
theorem strictMonoOn_erlangCDF_Ici (n : ℕ) {ψ : ℝ} (hψ : 0 < ψ) :
    StrictMonoOn (erlangCDF (n + 1) ψ) (Set.Ici 0) := by
  intro u hu v hv huv
  rw [erlangCDF_succ_eq_regularizedGamma n hψ u, erlangCDF_succ_eq_regularizedGamma n hψ v]
  exact TauCeti.strictMonoOn_regularizedGamma (by positivity)
    (mul_nonneg hψ.le hu) (mul_nonneg hψ.le hv) (mul_lt_mul_of_pos_left huv hψ)

/-- For positive shape `n + 1` and rate `ψ > 0`, `erlangTail (n + 1) ψ` is strictly decreasing on
`[0, ∞)`. -/
theorem strictAntiOn_erlangTail_Ici (n : ℕ) {ψ : ℝ} (hψ : 0 < ψ) :
    StrictAntiOn (erlangTail (n + 1) ψ) (Set.Ici 0) := by
  intro u hu v hv huv
  rw [erlangTail_eq_one_sub_erlangCDF, erlangTail_eq_one_sub_erlangCDF]
  exact sub_lt_sub_left (strictMonoOn_erlangCDF_Ici n hψ hu hv huv) 1

/-- Closed-form CDF of `gammaMeasure (n + 1) ψ` in terms of `erlangCDF (n + 1) ψ`. -/
theorem cdf_gammaMeasure_nat_succ (n : ℕ) {ψ : ℝ} (hψ : 0 < ψ) (y : ℝ) :
    cdf (gammaMeasure ((n : ℝ) + 1) ψ) y = erlangCDF (n + 1) ψ y := by
  rw [TauCeti.Probability.cdf_gammaMeasure_eq (by positivity) hψ y,
    erlangCDF_succ_eq_regularizedGamma n hψ y]

/-- Closed-form `Set.Iic` real measure of `gammaMeasure (n + 1) ψ`. -/
theorem measureReal_Iic_gammaMeasure_nat_succ (n : ℕ) {ψ : ℝ} (hψ : 0 < ψ) (y : ℝ) :
    (gammaMeasure ((n : ℝ) + 1) ψ).real (Set.Iic y) = erlangCDF (n + 1) ψ y := by
  rw [TauCeti.Probability.measureReal_Iic_gammaMeasure (by positivity) hψ y,
    erlangCDF_succ_eq_regularizedGamma n hψ y]

/-- Closed-form `Set.Iio` real measure of `gammaMeasure (n + 1) ψ`. -/
theorem measureReal_Iio_gammaMeasure_nat_succ (n : ℕ) {ψ : ℝ} (hψ : 0 < ψ) (y : ℝ) :
    (gammaMeasure ((n : ℝ) + 1) ψ).real (Set.Iio y) = erlangCDF (n + 1) ψ y := by
  rw [measureReal_congr (Iio_ae_eq_Iic' (measure_singleton y)),
    measureReal_Iic_gammaMeasure_nat_succ n hψ y]

/-- Closed-form `Set.Ioi` real measure of `gammaMeasure (n + 1) ψ`. -/
theorem measureReal_Ioi_gammaMeasure_nat_succ (n : ℕ) {ψ : ℝ} (hψ : 0 < ψ) (y : ℝ) :
    (gammaMeasure ((n : ℝ) + 1) ψ).real (Set.Ioi y) = erlangTail (n + 1) ψ y := by
  rw [TauCeti.Probability.measureReal_Ioi_gammaMeasure (by positivity) hψ y,
    ← erlangCDF_succ_eq_regularizedGamma n hψ y, ← erlangTail_eq_one_sub_erlangCDF]

/-- Closed-form `Set.Ici` real measure of `gammaMeasure (n + 1) ψ`. -/
theorem measureReal_Ici_gammaMeasure_nat_succ (n : ℕ) {ψ : ℝ} (hψ : 0 < ψ) (y : ℝ) :
    (gammaMeasure ((n : ℝ) + 1) ψ).real (Set.Ici y) = erlangTail (n + 1) ψ y := by
  rw [← measureReal_congr (Ioi_ae_eq_Ici' (measure_singleton y)),
    measureReal_Ioi_gammaMeasure_nat_succ n hψ y]

/-- Closed-form `Set.Iic` real measure of `erlangMeasure n ψ` for all `n : ℕ`. -/
theorem measureReal_Iic_erlangMeasure (n : ℕ) {ψ : ℝ} (hψ : 0 < ψ) (y : ℝ) :
    (erlangMeasure n ψ).real (Set.Iic y) = erlangCDF n ψ y := by
  cases n with
  | zero =>
    rw [erlangMeasure_zero, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
    rcases le_or_gt 0 y with hy | hy <;> simp [hy]
  | succ k =>
    rw [erlangMeasure_succ]
    exact measureReal_Iic_gammaMeasure_nat_succ k hψ y

/-- Closed-form CDF of `erlangMeasure n ψ` for all `n : ℕ`. -/
theorem cdf_erlangMeasure (n : ℕ) {ψ : ℝ} (hψ : 0 < ψ) (y : ℝ) :
    cdf (erlangMeasure n ψ) y = erlangCDF n ψ y := by
  have _ : IsProbabilityMeasure (erlangMeasure n ψ) := isProbabilityMeasure_erlangMeasure n hψ
  rw [cdf_eq_real]
  exact measureReal_Iic_erlangMeasure n hψ y

/-- Closed-form `Set.Ioi` real measure of `erlangMeasure n ψ` for all `n : ℕ`. -/
theorem measureReal_Ioi_erlangMeasure (n : ℕ) {ψ : ℝ} (hψ : 0 < ψ) (y : ℝ) :
    (erlangMeasure n ψ).real (Set.Ioi y) = erlangTail n ψ y := by
  cases n with
  | zero =>
    rw [erlangMeasure_zero, measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi]
    rcases le_or_gt 0 y with hy | hy <;> simp [hy, not_lt.mpr]
  | succ k =>
    rw [erlangMeasure_succ]
    exact measureReal_Ioi_gammaMeasure_nat_succ k hψ y

/-- Closed-form `Set.Iio` real measure of `erlangMeasure (n + 1) ψ`. -/
theorem measureReal_Iio_erlangMeasure_succ (n : ℕ) {ψ : ℝ} (hψ : 0 < ψ) (y : ℝ) :
    (erlangMeasure (n + 1) ψ).real (Set.Iio y) = erlangCDF (n + 1) ψ y := by
  rw [erlangMeasure_succ]
  exact measureReal_Iio_gammaMeasure_nat_succ n hψ y

/-- Closed-form `Set.Ici` real measure of `erlangMeasure (n + 1) ψ`. -/
theorem measureReal_Ici_erlangMeasure_succ (n : ℕ) {ψ : ℝ} (hψ : 0 < ψ) (y : ℝ) :
    (erlangMeasure (n + 1) ψ).real (Set.Ici y) = erlangTail (n + 1) ψ y := by
  rw [erlangMeasure_succ]
  exact measureReal_Ici_gammaMeasure_nat_succ n hψ y

/-! ### Exponential–Erlang threshold integrals and probabilities -/

/-- Tail integral of an exponential survival factor against an exponential density:
`∫ y in Ioi τ, exp (-ψ₁ * y) * (ψ₂ * exp (-ψ₂ * y)) = (ψ₂ / (ψ₁ + ψ₂)) * exp (-(ψ₁ + ψ₂) * τ)`. -/
theorem integral_exp_tail_mul_exp_Ioi {ψ₁ ψ₂ : ℝ} (hψ₁ : 0 < ψ₁) (hψ₂ : 0 < ψ₂) (τ : ℝ) :
    ∫ y in Set.Ioi τ, Real.exp (-ψ₁ * y) * (ψ₂ * Real.exp (-ψ₂ * y)) =
      (ψ₂ / (ψ₁ + ψ₂)) * Real.exp (-(ψ₁ + ψ₂) * τ) := by
  have heq : (fun y : ℝ ↦ Real.exp (-ψ₁ * y) * (ψ₂ * Real.exp (-ψ₂ * y))) =
      fun y : ℝ ↦ ψ₂ * Real.exp (-(ψ₁ + ψ₂) * y) := by
    ext y
    rw [← mul_assoc, mul_comm (Real.exp (-ψ₁ * y)) ψ₂, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [heq, integral_const_mul, integral_exp_mul_Ioi (by linarith : -(ψ₁ + ψ₂) < 0) τ]
  have hsum : ψ₁ + ψ₂ ≠ 0 := (add_pos hψ₁ hψ₂).ne'
  field_simp

private lemma integral_sub_pow_zero_to_threshold (m : ℕ) (τ₁ τ₂ : ℝ) :
    ∫ y in (0 : ℝ)..τ₁, (τ₂ - y) ^ m =
      (τ₂ ^ (m + 1) - (τ₂ - τ₁) ^ (m + 1)) / ((m : ℝ) + 1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ m) τ₂, sub_zero, integral_pow]

/-- Joint threshold probability `P.real {ω | Y ω < τ₁ ∧ τ₂ ≤ Y ω + R ω}` for independent
`Y ~ Exp(ψ)` and `R ~ Erlang(n, ψ)` with `0 ≤ τ₁ ≤ τ₂`. -/
theorem prob_exp_lt_and_add_erlang_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y R : Ω → ℝ} {n : ℕ} {ψ τ₁ τ₂ : ℝ} (hψ : 0 < ψ) (hτ₁ : 0 ≤ τ₁) (hτ₁₂ : τ₁ ≤ τ₂)
    (hindep : IndepFun Y R P) (hY : HasLaw Y (expMeasure ψ) P)
    (hR : HasLaw R (erlangMeasure n ψ) P) :
    P.real {ω | Y ω < τ₁ ∧ τ₂ ≤ Y ω + R ω} =
      Real.exp (-ψ * τ₂) * ∑ m ∈ Finset.range (n + 1),
        (ψ ^ m / (m.factorial : ℝ)) * (τ₂ ^ m - (τ₂ - τ₁) ^ m) := by
  have _ : IsProbabilityMeasure (expMeasure ψ) := isProbabilityMeasure_expMeasure hψ
  have _ : IsProbabilityMeasure P := hY.isProbabilityMeasure
  cases n with
  | zero =>
    rw [erlangMeasure_zero] at hR
    have hR0 : ∀ᵐ ω ∂P, R ω = 0 := (hR.ae_iff (measurableSet_singleton (0 : ℝ)).mem).2 (by simp)
    have hempty : {ω | Y ω < τ₁ ∧ τ₂ ≤ Y ω + R ω} =ᵐ[P] (∅ : Set Ω) := by
      filter_upwards [hR0] with ω hω
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hYlt, hle⟩
      linarith
    rw [measureReal_congr hempty, measureReal_empty]
    simp
  | succ k =>
    let μ : Measure ℝ := erlangMeasure (k + 1) ψ
    have _ : IsProbabilityMeasure μ := isProbabilityMeasure_erlangMeasure (k + 1) hψ
    let S : Set (ℝ × ℝ) := {z | z.1 < τ₁ ∧ τ₂ ≤ z.1 + z.2}
    have hS : MeasurableSet S := (measurableSet_lt measurable_fst measurable_const).inter
      (measurableSet_le measurable_const (measurable_fst.add measurable_snd))
    have hprod : P.real {ω | Y ω < τ₁ ∧ τ₂ ≤ Y ω + R ω} = ((expMeasure ψ).prod μ).real S := by
      have hset : {ω | Y ω < τ₁ ∧ τ₂ ≤ Y ω + R ω} =
          {ω | (fun ω ↦ (Y ω, R ω)) ω ∈ S} := rfl
      rw [hset]
      exact (hindep.hasLaw_prod hY hR).measureReal_eq hS
    let g : ℝ → ℝ := fun y ↦ if y < τ₁ then
      Real.exp (-ψ * (τ₂ - y)) *
        ∑ m ∈ Finset.range (k + 1), (ψ * (τ₂ - y)) ^ m / (m.factorial : ℝ)
      else 0
    have hg_meas : Measurable g :=
      Measurable.ite (measurableSet_lt measurable_id measurable_const)
        (by fun_prop) measurable_const
    have hg_nonneg : ∀ y, 0 ≤ g y := fun y ↦ by
      dsimp only [g]
      split_ifs with hy
      · exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun m _ ↦
          div_nonneg (pow_nonneg (mul_nonneg hψ.le (by linarith)) m) (by positivity))
      · exact le_rfl
    have hg_fiber : ∀ y, μ (Prod.mk y ⁻¹' S) = ENNReal.ofReal (g y) := fun y ↦ by
      dsimp only [g]
      split_ifs with hy
      · have hpre : Prod.mk y ⁻¹' S = Set.Ici (τ₂ - y) := by
          ext r
          simp [S, hy, add_comm y r]
        have htail : μ.real (Set.Ici (τ₂ - y)) =
            Real.exp (-ψ * (τ₂ - y)) *
              ∑ m ∈ Finset.range (k + 1), (ψ * (τ₂ - y)) ^ m / (m.factorial : ℝ) := by
          rw [measureReal_Ici_erlangMeasure_succ k hψ (τ₂ - y),
            erlangTail_of_nonneg (k + 1) ψ (by linarith)]
        rw [hpre, ← htail, ofReal_measureReal]
      · have hpre : Prod.mk y ⁻¹' S = ∅ := by
          ext r
          simp [S, hy]
        simp [hpre]
    have hg_bound : ∀ y, ‖g y‖ ≤ 1 := fun y ↦ by
      rw [Real.norm_of_nonneg (hg_nonneg y)]
      dsimp only [g]
      split_ifs with hy
      · have hle := erlangTail_le_one (k + 1) hψ.le (τ₂ - y)
        rwa [erlangTail_of_nonneg (k + 1) ψ (by linarith)] at hle
      · exact zero_le_one
    have hg_int : Integrable g (expMeasure ψ) :=
      Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ hg_bound)
    have htonelli : ((expMeasure ψ).prod μ).real S = ∫ y, g y ∂expMeasure ψ := by
      have hlint : ((expMeasure ψ).prod μ) S = ENNReal.ofReal (∫ y, g y ∂expMeasure ψ) := by
        rw [Measure.prod_apply hS]
        simp_rw [hg_fiber]
        exact (ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nonneg)).symm
      rw [measureReal_def, hlint, ENNReal.toReal_ofReal (integral_nonneg hg_nonneg)]
    let F : ℝ → ℝ := fun y ↦ Real.exp (-ψ * τ₂) *
      ∑ m ∈ Finset.range (k + 1), (ψ ^ (m + 1) / (m.factorial : ℝ)) * (τ₂ - y) ^ m
    have hcongr : Set.EqOn (fun y ↦ (ψ * Real.exp (-(ψ * y))) • g y)
        ((Set.Ioo 0 τ₁).indicator F) (Set.Ioi 0) := by
      intro y (hy0 : 0 < y)
      by_cases hy1 : y < τ₁
      · have hyoo : y ∈ Set.Ioo 0 τ₁ := ⟨hy0, hy1⟩
        simp only [smul_eq_mul, g, ite_eq_left hy1, Set.indicator_of_mem hyoo, F]
        have hexp : ψ * Real.exp (-(ψ * y)) * Real.exp (-ψ * (τ₂ - y)) =
            ψ * Real.exp (-ψ * τ₂) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
        rw [← mul_assoc, hexp, mul_comm ψ (Real.exp (-ψ * τ₂)), mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [mul_pow, pow_succ']
        ring
      · have hyoo : y ∉ Set.Ioo 0 τ₁ := fun h ↦ hy1 h.2
        simp [g, hy1, hyoo]
    have hIoi : (∫ y in Set.Ioi (0 : ℝ), (ψ * Real.exp (-(ψ * y))) • g y) =
        ∫ y in (0 : ℝ)..τ₁, F y := by
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
        setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_self_of_subset_right Set.Ioo_subset_Ioi_self,
        setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hτ₁]
    have hint_F : ∀ m ∈ Finset.range (k + 1), IntervalIntegrable
        (fun y : ℝ ↦ (Real.exp (-ψ * τ₂) * (ψ ^ (m + 1) / (m.factorial : ℝ))) * (τ₂ - y) ^ m)
        volume 0 τ₁ := fun m _ ↦
      ((continuous_const.sub continuous_id).pow m).const_mul _ |>.intervalIntegrable 0 τ₁
    have hF_eq : F = fun y ↦ ∑ m ∈ Finset.range (k + 1),
        (Real.exp (-ψ * τ₂) * (ψ ^ (m + 1) / (m.factorial : ℝ))) * (τ₂ - y) ^ m := by
      ext y
      simp only [F, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    rw [hprod, htonelli, TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hψ g, hIoi, hF_eq,
      intervalIntegral.integral_finsetSum hint_F]
    have hterm : ∀ m ∈ Finset.range (k + 1),
        (∫ y in (0 : ℝ)..τ₁,
          (Real.exp (-ψ * τ₂) * (ψ ^ (m + 1) / (m.factorial : ℝ))) * (τ₂ - y) ^ m) =
        Real.exp (-ψ * τ₂) * ((ψ ^ (m + 1) / ((m + 1).factorial : ℝ)) *
          (τ₂ ^ (m + 1) - (τ₂ - τ₁) ^ (m + 1))) := by
      intro m _
      rw [intervalIntegral.integral_const_mul, integral_sub_pow_zero_to_threshold m τ₁ τ₂,
        Nat.factorial_succ, Nat.cast_mul]
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_range_succ' (fun m ↦ (ψ ^ m / (m.factorial : ℝ)) * (τ₂ ^ m - (τ₂ - τ₁) ^ m))]
    simp

/-! ### Shifted-reciprocal Bessel integrals and finite-interval bounds -/

private lemma gigKernel_eq_rpow_neg_mul_exp_neg_div (n : ℕ) {a b t : ℝ} (ht : 0 < t) :
    gigKernel (1 - (n : ℝ)) (2 * a) (2 * b) t =
      t ^ (-(n : ℝ)) * Real.exp (-(a * t + b / t)) := by
  rw [gigKernel_of_pos _ _ _ ht]
  have hexp : -(2 * a * t + 2 * b / t) / 2 = -(a * t + b / t) := by ring
  rw [sub_sub_cancel_left, hexp]

private lemma integrableOn_rpow_neg_mul_exp_neg_div_Ioi (n : ℕ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(n : ℝ)) * Real.exp (-(a * t + b / t))) (Set.Ioi 0) := by
  refine (integrableOn_gigKernel_Ioi (1 - (n : ℝ)) (by positivity : 0 < 2 * a)
    (by positivity : 0 < 2 * b)).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  exact gigKernel_eq_rpow_neg_mul_exp_neg_div n ht

/-- Basset–Macdonald reciprocal-exponential integral for non-positive integer powers:
`∫ t in Ioi 0, t ^ (-n) * exp (-(a * t + b / t)) =
  2 * (b / a) ^ ((1 - n) / 2) * besselK (n - 1) (2 * √(a * b))`. -/
theorem integral_rpow_neg_mul_exp_neg_div_Ioi (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (-(n : ℝ)) * Real.exp (-(a * t + b / t)) =
      2 * (b / a) ^ ((1 - (n : ℝ)) / 2) * Real.besselK ((n : ℝ) - 1) (2 * Real.sqrt (a * b)) := by
  have hcongr : Set.EqOn (fun t : ℝ ↦ t ^ (-(n : ℝ)) * Real.exp (-(a * t + b / t)))
      (gigKernel (1 - (n : ℝ)) (2 * a) (2 * b)) (Set.Ioi 0) :=
    fun t ht ↦ (gigKernel_eq_rpow_neg_mul_exp_neg_div n ht).symm
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_gigKernel_Ioi (1 - (n : ℝ)) (by positivity) (by positivity), gigNormConst_def]
  have hdiv : (2 * b) / (2 * a) = b / a := mul_div_mul_left b a two_ne_zero
  have hsqrt : Real.sqrt ((2 * a) * (2 * b)) = 2 * Real.sqrt (a * b) := by
    rw [show (2 * a) * (2 * b) = 2 ^ 2 * (a * b) by ring,
      Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]
  have hsymm : Real.besselK (1 - (n : ℝ)) (2 * Real.sqrt (a * b)) =
      Real.besselK ((n : ℝ) - 1) (2 * Real.sqrt (a * b)) := by
    rw [show (1 : ℝ) - (n : ℝ) = -((n : ℝ) - 1) by ring, Real.besselK_neg_left]
  rw [hdiv, hsqrt, hsymm]

/-- Full-line exponential–reciprocal integral (`n = 0` specialization):
`∫ t in Ioi 0, exp (-a * t - b / t) = √(4 * b / a) * besselK 1 (√(4 * a * b))`. -/
theorem integral_exp_neg_mul_sub_div_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t - b / t) =
      Real.sqrt (4 * b / a) * Real.besselK 1 (Real.sqrt (4 * a * b)) := by
  have h0 := integral_rpow_neg_mul_exp_neg_div_Ioi 0 ha hb
  have hcongr : Set.EqOn (fun t : ℝ ↦ t ^ (-(0 : ℕ) : ℝ) * Real.exp (-(a * t + b / t)))
      (fun t : ℝ ↦ Real.exp (-a * t - b / t)) (Set.Ioi 0) := by
    intro t _
    simp only [CharP.cast_eq_zero, neg_zero, Real.rpow_zero, one_mul]
    ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr] at h0
  rw [h0]
  have hcoeff : 2 * (b / a) ^ ((1 - ((0 : ℕ) : ℝ)) / 2) = Real.sqrt (4 * b / a) := by
    rw [Nat.cast_zero, sub_zero, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_sq zero_le_two, ← Real.sqrt_mul (sq_nonneg 2)]
    congr 1
    ring
  have harg : 2 * Real.sqrt (a * b) = Real.sqrt (4 * a * b) := by
    rw [← Real.sqrt_sq zero_le_two, ← Real.sqrt_mul (sq_nonneg 2)]
    congr 1
    ring
  have hord : Real.besselK (((0 : ℕ) : ℝ) - 1) (Real.sqrt (4 * a * b)) =
      Real.besselK 1 (Real.sqrt (4 * a * b)) := by
    rw [Nat.cast_zero, zero_sub, Real.besselK_neg_left]
  rw [hcoeff, harg, hord]

private lemma integrableOn_exp_neg_mul_sub_div_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t - b / t)) (Set.Ioi 0) := by
  refine (integrableOn_rpow_neg_mul_exp_neg_div_Ioi 0 ha hb).congr_fun
    (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [CharP.cast_eq_zero, neg_zero, Real.rpow_zero, one_mul]
  ring_nf

private lemma integral_exp_neg_mul_Ioc {a x₁ : ℝ} (ha : 0 < a) (hx₁ : 0 < x₁) :
    ∫ t in Set.Ioc (0 : ℝ) x₁, Real.exp (-a * t) = (1 - Real.exp (-a * x₁)) / a := by
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
  have hsplit := setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hx₁.le))
  rw [Set.Ioc_union_Ioi_eq_Ioi hx₁.le, integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 0,
    integral_exp_mul_Ioi (neg_lt_zero.mpr ha) x₁] at hsplit
  have ha0 : a ≠ 0 := ha.ne'
  rw [mul_zero, Real.exp_zero] at hsplit
  linear_combination -hsplit

private lemma integral_exp_neg_mul_sub_div_Ioi_tail_le {a b x₁ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx₁ : 0 < x₁) :
    ∫ t in Set.Ioi x₁, Real.exp (-a * t - b / t) ≤ Real.exp (-a * x₁) / a := by
  have hint1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t - b / t)) (Set.Ioi x₁) :=
    (integrableOn_exp_neg_mul_sub_div_Ioi ha hb).mono_set (Set.Ioi_subset_Ioi hx₁.le)
  have hint2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t)) (Set.Ioi x₁) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) x₁
  have hmono : ∫ t in Set.Ioi x₁, Real.exp (-a * t - b / t) ≤
      ∫ t in Set.Ioi x₁, Real.exp (-a * t) := by
    refine setIntegral_mono_on hint1 hint2 measurableSet_Ioi fun t (ht : x₁ < t) ↦ ?_
    exact Real.exp_le_exp.mpr (sub_le_self _ (div_pos hb (hx₁.trans ht)).le)
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr ha) x₁] at hmono
  have ha0 : a ≠ 0 := ha.ne'
  have heq : -Real.exp (-a * x₁) / -a = Real.exp (-a * x₁) / a := by field_simp
  rwa [heq] at hmono

private lemma exp_neg_div_le {b u v : ℝ} (hb : 0 < b) (hu : 0 < u) (huv : u ≤ v) :
    Real.exp (-b / u) ≤ Real.exp (-b / v) := by
  refine Real.exp_le_exp.mpr ?_
  rw [neg_div, neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_left hb.le hu huv)

private lemma le_integral_exp_neg_mul_sub_div_Ioi_tail {a b x₁ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx₁ : 0 < x₁) :
    Real.exp (-a * x₁ - b / x₁) / a ≤ ∫ t in Set.Ioi x₁, Real.exp (-a * t - b / t) := by
  have hint1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-b / x₁) * Real.exp (-a * t)) (Set.Ioi x₁) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) x₁).const_mul _
  have hint2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t - b / t)) (Set.Ioi x₁) :=
    (integrableOn_exp_neg_mul_sub_div_Ioi ha hb).mono_set (Set.Ioi_subset_Ioi hx₁.le)
  have hmono : ∫ t in Set.Ioi x₁, Real.exp (-b / x₁) * Real.exp (-a * t) ≤
      ∫ t in Set.Ioi x₁, Real.exp (-a * t - b / t) := by
    refine setIntegral_mono_on hint1 hint2 measurableSet_Ioi fun t (ht : x₁ < t) ↦ ?_
    rw [sub_eq_add_neg, add_comm (-a * t), ← neg_div, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (exp_neg_div_le hb hx₁ ht.le) (Real.exp_pos _).le
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr ha) x₁] at hmono
  have ha0 : a ≠ 0 := ha.ne'
  have heq : Real.exp (-b / x₁) * (-Real.exp (-a * x₁) / -a) =
      Real.exp (-a * x₁ - b / x₁) / a := by
    rw [neg_div_neg_eq, mul_div_assoc', ← Real.exp_add]
    congr 2
    ring
  rwa [heq] at hmono

/-- Lower bound for the finite-interval exponential–reciprocal integral on `(0, x₁]`. -/
theorem le_integral_exp_neg_mul_sub_div_Ioc {a b x₁ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx₁ : 0 < x₁) :
    Real.sqrt (4 * b / a) * Real.besselK 1 (Real.sqrt (4 * a * b)) - Real.exp (-a * x₁) / a ≤
      ∫ t in Set.Ioc (0 : ℝ) x₁, Real.exp (-a * t - b / t) := by
  have hint := integrableOn_exp_neg_mul_sub_div_Ioi ha hb
  have hsplit := setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hx₁.le))
  rw [Set.Ioc_union_Ioi_eq_Ioi hx₁.le, integral_exp_neg_mul_sub_div_Ioi ha hb] at hsplit
  linarith [integral_exp_neg_mul_sub_div_Ioi_tail_le ha hb hx₁]

/-- Upper bound for the finite-interval exponential–reciprocal integral on `(0, x₁]` via tail
subtraction. -/
theorem integral_exp_neg_mul_sub_div_Ioc_le {a b x₁ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx₁ : 0 < x₁) :
    ∫ t in Set.Ioc (0 : ℝ) x₁, Real.exp (-a * t - b / t) ≤
      Real.sqrt (4 * b / a) * Real.besselK 1 (Real.sqrt (4 * a * b)) -
        Real.exp (-a * x₁ - b / x₁) / a := by
  have hint := integrableOn_exp_neg_mul_sub_div_Ioi ha hb
  have hsplit := setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hx₁.le))
  rw [Set.Ioc_union_Ioi_eq_Ioi hx₁.le, integral_exp_neg_mul_sub_div_Ioi ha hb] at hsplit
  linarith [le_integral_exp_neg_mul_sub_div_Ioi_tail ha hb hx₁]

/-- Direct upper bound `exp (-b / x₁) * (1 - exp (-a * x₁)) / a` for the finite-interval
exponential–reciprocal integral on `(0, x₁]`. -/
theorem integral_exp_neg_mul_sub_div_Ioc_le_exp_mul {a b x₁ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx₁ : 0 < x₁) :
    ∫ t in Set.Ioc (0 : ℝ) x₁, Real.exp (-a * t - b / t) ≤
      Real.exp (-b / x₁) * (1 - Real.exp (-a * x₁)) / a := by
  have hint1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t - b / t)) (Set.Ioc 0 x₁) :=
    (integrableOn_exp_neg_mul_sub_div_Ioi ha hb).mono_set Set.Ioc_subset_Ioi_self
  have hint2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-b / x₁) * Real.exp (-a * t))
      (Set.Ioc 0 x₁) :=
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).mono_set Set.Ioc_subset_Ioi_self).const_mul _
  have hmono : ∫ t in Set.Ioc (0 : ℝ) x₁, Real.exp (-a * t - b / t) ≤
      ∫ t in Set.Ioc (0 : ℝ) x₁, Real.exp (-b / x₁) * Real.exp (-a * t) := by
    refine setIntegral_mono_on hint1 hint2 measurableSet_Ioc fun t ht ↦ ?_
    rw [sub_eq_add_neg, add_comm (-a * t), ← neg_div, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (exp_neg_div_le hb ht.1 ht.2) (Real.exp_pos _).le
  rw [integral_const_mul, integral_exp_neg_mul_Ioc ha hx₁, mul_div_assoc'] at hmono
  exact hmono

/-- Truncation approximation error bound on `(0, x₁]` for the exponential–reciprocal Bessel
integral. -/
theorem abs_integral_exp_neg_mul_sub_div_Ioc_sub_le {a b x₁ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx₁ : 0 < x₁) :
    |(∫ t in Set.Ioc (0 : ℝ) x₁, Real.exp (-a * t - b / t)) -
      (1 - Real.exp (-a * x₁)) *
        (Real.sqrt (4 * b / a) * Real.besselK 1 (Real.sqrt (4 * a * b)))| ≤
      Real.exp (-a * x₁) / a := by
  have hint := integrableOn_exp_neg_mul_sub_div_Ioi ha hb
  have hsplit := setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hx₁.le))
  rw [Set.Ioc_union_Ioi_eq_Ioi hx₁.le, integral_exp_neg_mul_sub_div_Ioi ha hb] at hsplit
  let Iinf : ℝ := Real.sqrt (4 * b / a) * Real.besselK 1 (Real.sqrt (4 * a * b))
  let Ix : ℝ := ∫ t in Set.Ioc (0 : ℝ) x₁, Real.exp (-a * t - b / t)
  let T : ℝ := ∫ t in Set.Ioi x₁, Real.exp (-a * t - b / t)
  have hIinf_eq : Iinf = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t - b / t) :=
    (integral_exp_neg_mul_sub_div_Ioi ha hb).symm
  have hIinf_nonneg : 0 ≤ Iinf := by
    rw [hIinf_eq]
    exact setIntegral_nonneg measurableSet_Ioi fun t _ ↦ (Real.exp_pos _).le
  have hIinf_le : Iinf ≤ 1 / a := by
    rw [hIinf_eq]
    have hmono := setIntegral_mono_on hint (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0)
      measurableSet_Ioi fun t (ht : 0 < t) ↦
        Real.exp_le_exp.mpr (sub_le_self _ (div_pos hb ht).le)
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 0, mul_zero, Real.exp_zero] at hmono
    have ha0 : a ≠ 0 := ha.ne'
    have heq : (-1 : ℝ) / -a = 1 / a := by field_simp
    rwa [heq] at hmono
  have hT_nonneg : 0 ≤ T :=
    setIntegral_nonneg measurableSet_Ioi fun t _ ↦ (Real.exp_pos _).le
  have hT_le : T ≤ Real.exp (-a * x₁) / a :=
    integral_exp_neg_mul_sub_div_Ioi_tail_le ha hb hx₁
  have hexpIinf_le : Real.exp (-a * x₁) * Iinf ≤ Real.exp (-a * x₁) / a := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hIinf_le (Real.exp_pos _).le
  have hdiff : Ix - (1 - Real.exp (-a * x₁)) * Iinf = Real.exp (-a * x₁) * Iinf - T := by
    have hs : Iinf = Ix + T := hsplit
    linarith
  rw [hdiff, abs_le]
  constructor <;> linarith [mul_nonneg (Real.exp_pos (-a * x₁)).le hIinf_nonneg]

/-- Counterexample witnessing that replacing `1 / a` by `√(4 * b / a) * K₁(√(4 * a * b))` in the
truncation error bound fails at `(a, b, x₁) = (1, 36, 2)`. -/
theorem not_abs_integral_exp_neg_mul_sub_div_Ioc_sub_le_besselK :
    ¬ (∀ a b x₁ : ℝ, 0 < a → 0 < b → 0 < x₁ →
      |(∫ t in Set.Ioc (0 : ℝ) x₁, Real.exp (-a * t - b / t)) -
        (1 - Real.exp (-a * x₁)) *
          (Real.sqrt (4 * b / a) * Real.besselK 1 (Real.sqrt (4 * a * b)))| ≤
        Real.exp (-a * x₁) *
          (Real.sqrt (4 * b / a) * Real.besselK 1 (Real.sqrt (4 * a * b)))) := by
  intro h
  have hspec := h 1 36 2 one_pos (by norm_num) two_pos
  let Iinf : ℝ := Real.sqrt (4 * (36 : ℝ) / 1) * Real.besselK 1 (Real.sqrt (4 * 1 * 36))
  let I2 : ℝ := ∫ t in Set.Ioc (0 : ℝ) 2, Real.exp (-(1 : ℝ) * t - 36 / t)
  have hI2_le : I2 ≤ 2 * Real.exp (-18) := by
    have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-(1 : ℝ) * t - 36 / t)) (Set.Ioc 0 2) :=
      (integrableOn_exp_neg_mul_sub_div_Ioi one_pos (by norm_num : (0 : ℝ) < 36)).mono_set
        Set.Ioc_subset_Ioi_self
    have hmono : I2 ≤ ∫ _ in Set.Ioc (0 : ℝ) 2, Real.exp (-18) := by
      refine setIntegral_mono_on hint (integrableOn_const (hs := by simp)) measurableSet_Ioc
        fun t ht ↦ Real.exp_le_exp.mpr ?_
      have hdiv : (18 : ℝ) ≤ 36 / t := by
        rw [le_div_iff₀ ht.1]
        linarith [ht.2]
      linarith [ht.1]
    simp only [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le zero_le_two,
      sub_zero] at hmono
    exact hmono
  have hIinf_ge : Real.exp (-13) ≤ Iinf := by
    have hIinf_eq : Iinf = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 : ℝ) * t - 36 / t) :=
      (integral_exp_neg_mul_sub_div_Ioi one_pos (by norm_num : (0 : ℝ) < 36)).symm
    rw [hIinf_eq]
    have hsub : Set.Icc (6 : ℝ) 7 ⊆ Set.Ioi 0 := fun t ht ↦ lt_of_lt_of_le (by norm_num) ht.1
    have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-(1 : ℝ) * t - 36 / t)) (Set.Icc 6 7) :=
      (integrableOn_exp_neg_mul_sub_div_Ioi one_pos (by norm_num : (0 : ℝ) < 36)).mono_set hsub
    have hmono : ∫ _ in Set.Icc (6 : ℝ) 7, Real.exp (-13) ≤
        ∫ t in Set.Icc (6 : ℝ) 7, Real.exp (-(1 : ℝ) * t - 36 / t) := by
      refine setIntegral_mono_on (integrableOn_const (hs := by simp)) hint measurableSet_Icc
        fun t ht ↦ Real.exp_le_exp.mpr ?_
      have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
      have hdiv : 36 / t ≤ (6 : ℝ) := by
        rw [div_le_iff₀ ht0]
        linarith [ht.1]
      linarith [ht.2]
    have hle_full : ∫ t in Set.Icc (6 : ℝ) 7, Real.exp (-(1 : ℝ) * t - 36 / t) ≤
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 : ℝ) * t - 36 / t) :=
      setIntegral_mono_set
        (integrableOn_exp_neg_mul_sub_div_Ioi one_pos (by norm_num : (0 : ℝ) < 36))
        (ae_of_all _ fun t ↦ (Real.exp_pos _).le) hsub.eventuallySubset
    have hvol : (volume.real (Set.Icc (6 : ℝ) 7)) = 1 := by
      rw [Real.volume_real_Icc_of_le (by norm_num)]
      norm_num
    rw [setIntegral_const, smul_eq_mul, hvol, one_mul] at hmono
    exact hmono.trans hle_full
  have h2lt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hexp2 : Real.exp (-2) < 1 / 4 := by
    rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 2)]
    have hsq : (4 : ℝ) < Real.exp 1 ^ 2 := by nlinarith
    rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_one] at hsq
    linarith
  have hexp5 : (2 : ℝ) * Real.exp (-5) < 1 / 16 := by
    rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos 5)]
    have hpow : (32 : ℝ) < Real.exp 1 ^ 5 := by
      have h2 : (4 : ℝ) < Real.exp 1 ^ 2 := by nlinarith
      have h4 : (16 : ℝ) < Real.exp 1 ^ 4 := by nlinarith
      nlinarith
    rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_one] at hpow
    linarith
  have hI2_lt : I2 < (1 / 16 : ℝ) * Iinf := by
    calc
      I2 ≤ 2 * Real.exp (-18) := hI2_le
      _ = (2 * Real.exp (-5)) * Real.exp (-13) := by
        rw [mul_assoc, ← Real.exp_add]
        norm_num
      _ ≤ (2 * Real.exp (-5)) * Iinf := mul_le_mul_of_nonneg_left hIinf_ge (by positivity)
      _ < (1 / 16 : ℝ) * Iinf :=
        mul_lt_mul_of_pos_right hexp5 (lt_of_lt_of_le (Real.exp_pos _) hIinf_ge)
  have hIinf_pos : 0 < Iinf := lt_of_lt_of_le (Real.exp_pos _) hIinf_ge
  have habs_ge : (1 - Real.exp (-2)) * Iinf - I2 ≤ |I2 - (1 - Real.exp (-2)) * Iinf| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  have hbound : (1 - Real.exp (-2)) * Iinf - I2 ≤ Real.exp (-2) * Iinf := by
    have hs : |I2 - (1 - Real.exp (-2)) * Iinf| ≤ Real.exp (-2) * Iinf := by
      simpa only [I2, Iinf, neg_one_mul] using hspec
    exact habs_ge.trans hs
  have hcontra : (7 / 16 : ℝ) * Iinf < (1 - Real.exp (-2)) * Iinf - I2 := by
    have h1 : (3 / 4 : ℝ) * Iinf < (1 - Real.exp (-2)) * Iinf :=
      mul_lt_mul_of_pos_right (by linarith) hIinf_pos
    linarith
  have hcontra2 : Real.exp (-2) * Iinf < (1 / 4 : ℝ) * Iinf :=
    mul_lt_mul_of_pos_right hexp2 hIinf_pos
  linarith

private lemma setIntegral_Ioi_eq_Ioi_add_right (f : ℝ → ℝ) (τ : ℝ) :
    ∫ y in Set.Ioi τ, f y = ∫ t in Set.Ioi (0 : ℝ), f (t + τ) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_add_right_eq_self _ τ,
    ← integral_indicator measurableSet_Ioi]
  congr 1
  ext t
  simp [Set.indicator_apply]

private lemma shifted_ratio_pow_expand (m : ℕ) {c τ t : ℝ} (ht : 0 < t) :
    (c * (t + τ) / t) ^ m =
      c ^ m * ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * τ ^ k * t ^ (-(k : ℝ)) := by
  have hratio : c * (t + τ) / t = c * (τ * t⁻¹ + 1) := by
    have ht0 : t ≠ 0 := ht.ne'
    field_simp
    ring
  rw [hratio, mul_pow, add_pow]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, mul_one, mul_pow, Real.rpow_neg ht.le, Real.rpow_natCast, inv_pow]
  ring

private lemma shifted_ratio_term_algebra (k : ℕ) {ψ₁ ψ₂ c τ : ℝ}
    (hψ₁ : 0 < ψ₁) (hψ₂ : 0 < ψ₂) (hc : 0 < c) (hτ : 0 < τ) :
    τ ^ k * ψ₂ * (2 * (ψ₁ * c * τ / ψ₂) ^ ((1 - (k : ℝ)) / 2)) =
      (ψ₂ * τ / (ψ₁ * c)) ^ ((k : ℝ) / 2) * Real.sqrt (4 * ψ₁ * ψ₂ * c * τ) := by
  set u : ℝ := ψ₁ * c * τ / ψ₂
  have hu : 0 < u := by positivity
  have hexp : (1 - (k : ℝ)) / 2 = (1 / 2 : ℝ) + -((k : ℝ) / 2) := by ring
  rw [hexp, Real.rpow_add hu]
  have hsqrt : 2 * ψ₂ * u ^ (1 / 2 : ℝ) = Real.sqrt (4 * ψ₁ * ψ₂ * c * τ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (by positivity : 0 ≤ 2 * ψ₂),
      ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    dsimp only [u]
    have hψ₂0 : ψ₂ ≠ 0 := hψ₂.ne'
    field_simp
    ring
  have hpow : τ ^ k * u ^ (-((k : ℝ) / 2)) = (ψ₂ * τ / (ψ₁ * c)) ^ ((k : ℝ) / 2) := by
    rw [← Real.rpow_natCast τ k, Real.rpow_neg hu.le, ← Real.inv_rpow hu.le]
    have hτhalf : τ ^ (k : ℝ) = τ ^ ((k : ℝ) / 2) * τ ^ ((k : ℝ) / 2) := by
      rw [← Real.rpow_add hτ]
      congr 1
      ring
    have huinv : u⁻¹ = (ψ₂ / (ψ₁ * c)) * τ⁻¹ := by
      dsimp only [u]
      field_simp
    rw [hτhalf, huinv, Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow hτ.le]
    have hcancel : τ ^ ((k : ℝ) / 2) * (τ ^ ((k : ℝ) / 2))⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hτ _).ne'
    calc
      τ ^ ((k : ℝ) / 2) * τ ^ ((k : ℝ) / 2) *
          ((ψ₂ / (ψ₁ * c)) ^ ((k : ℝ) / 2) * (τ ^ ((k : ℝ) / 2))⁻¹)
        = (τ ^ ((k : ℝ) / 2) * (τ ^ ((k : ℝ) / 2))⁻¹) *
            (τ ^ ((k : ℝ) / 2) * (ψ₂ / (ψ₁ * c)) ^ ((k : ℝ) / 2)) := by ring
      _ = (τ * (ψ₂ / (ψ₁ * c))) ^ ((k : ℝ) / 2) := by
        rw [hcancel, one_mul, ← Real.mul_rpow hτ.le (by positivity)]
      _ = (ψ₂ * τ / (ψ₁ * c)) ^ ((k : ℝ) / 2) := by
        congr 1
        ring
  calc
    τ ^ k * ψ₂ * (2 * (u ^ (1 / 2 : ℝ) * u ^ (-((k : ℝ) / 2))))
      = (τ ^ k * u ^ (-((k : ℝ) / 2))) * (2 * ψ₂ * u ^ (1 / 2 : ℝ)) := by ring
    _ = (ψ₂ * τ / (ψ₁ * c)) ^ ((k : ℝ) / 2) * Real.sqrt (4 * ψ₁ * ψ₂ * c * τ) := by
      rw [hpow, hsqrt]

/-- Shifted-reciprocal Erlang–exponential Bessel integral:
`∫ y in Ioi τ, erlangCDF (n + 1) ψ₁ (c * y / (y - τ)) * (ψ₂ * exp (-ψ₂ * y))`. -/
theorem integral_erlangCDF_shifted_ratio_Ioi (n : ℕ) {ψ₁ ψ₂ c τ : ℝ}
    (hψ₁ : 0 < ψ₁) (hψ₂ : 0 < ψ₂) (hc : 0 < c) (hτ : 0 < τ) :
    ∫ y in Set.Ioi τ, erlangCDF (n + 1) ψ₁ (c * y / (y - τ)) * (ψ₂ * Real.exp (-ψ₂ * y)) =
      Real.exp (-ψ₂ * τ) - ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
        (ψ₁ ^ m * c ^ m / (m.factorial : ℝ)) * (Nat.choose m k : ℝ) *
          (ψ₂ * τ / (ψ₁ * c)) ^ ((k : ℝ) / 2) * Real.exp (-ψ₂ * τ - ψ₁ * c) *
          (Real.sqrt (4 * ψ₁ * ψ₂ * c * τ) *
            Real.besselK ((k : ℝ) - 1) (Real.sqrt (4 * ψ₁ * ψ₂ * c * τ))) := by
  rw [setIntegral_Ioi_eq_Ioi_add_right]
  let C : ℕ → ℕ → ℝ := fun m k ↦
    (ψ₁ ^ m * c ^ m / (m.factorial : ℝ)) * (Nat.choose m k : ℝ) *
      τ ^ k * ψ₂ * Real.exp (-ψ₂ * τ - ψ₁ * c)
  let G : ℕ → ℕ → ℝ → ℝ := fun m k t ↦
    C m k * (t ^ (-(k : ℝ)) * Real.exp (-(ψ₂ * t + (ψ₁ * c * τ) / t)))
  have hcongr : Set.EqOn
      (fun t : ℝ ↦ erlangCDF (n + 1) ψ₁ (c * (t + τ) / (t + τ - τ)) *
        (ψ₂ * Real.exp (-ψ₂ * (t + τ))))
      (fun t : ℝ ↦ ψ₂ * Real.exp (-ψ₂ * (t + τ)) -
        ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1), G m k t)
      (Set.Ioi 0) := by
    intro t (ht : 0 < t)
    have ht0 : t ≠ 0 := ht.ne'
    have harg_nn : 0 ≤ c * (t + τ) / t := by positivity
    dsimp only
    rw [add_sub_cancel_right, erlangCDF_of_nonneg (n + 1) ψ₁ harg_nn]
    have hexp : Real.exp (-ψ₁ * (c * (t + τ) / t)) * (ψ₂ * Real.exp (-ψ₂ * (t + τ))) =
        ψ₂ * Real.exp (-ψ₂ * τ - ψ₁ * c) * Real.exp (-(ψ₂ * t + (ψ₁ * c * τ) / t)) := by
      rw [← mul_assoc, mul_comm (Real.exp (-ψ₁ * (c * (t + τ) / t))) ψ₂, mul_assoc,
        ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2
      field_simp
      ring
    rw [sub_mul, one_mul, mul_comm (Real.exp (-ψ₁ * (c * (t + τ) / t)))
      (∑ m ∈ Finset.range (n + 1), (ψ₁ * (c * (t + τ) / t)) ^ m / (m.factorial : ℝ)),
      mul_assoc, hexp, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_pow, shifted_ratio_pow_expand m ht, Finset.mul_sum, Finset.mul_sum,
      Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [G, C]
    ring
  have hint_lead : IntegrableOn (fun t : ℝ ↦ ψ₂ * Real.exp (-ψ₂ * (t + τ))) (Set.Ioi 0) := by
    have heq : (fun t : ℝ ↦ ψ₂ * Real.exp (-ψ₂ * (t + τ))) =
        fun t : ℝ ↦ (ψ₂ * Real.exp (-ψ₂ * τ)) * Real.exp (-ψ₂ * t) := by
      ext t
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [heq]
    exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hψ₂) 0).const_mul _
  have hint_G : ∀ m ∈ Finset.range (n + 1), ∀ k ∈ Finset.range (m + 1),
      IntegrableOn (G m k) (Set.Ioi 0) := fun m _ k _ ↦
    (integrableOn_rpow_neg_mul_exp_neg_div_Ioi k hψ₂ (by positivity)).const_mul (C m k)
  have hint_sum : IntegrableOn
      (fun t : ℝ ↦ ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1), G m k t)
      (Set.Ioi 0) :=
    integrable_finsetSum _ fun m hm ↦ integrable_finsetSum _ fun k hk ↦ hint_G m hm k hk
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub hint_lead hint_sum]
  have hlead_val : ∫ t in Set.Ioi (0 : ℝ), ψ₂ * Real.exp (-ψ₂ * (t + τ)) = Real.exp (-ψ₂ * τ) := by
    have heq : (fun t : ℝ ↦ ψ₂ * Real.exp (-ψ₂ * (t + τ))) =
        fun t : ℝ ↦ (ψ₂ * Real.exp (-ψ₂ * τ)) * Real.exp (-ψ₂ * t) := by
      ext t
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [heq, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hψ₂) 0, mul_zero,
      Real.exp_zero]
    have hψ₂0 : ψ₂ ≠ 0 := hψ₂.ne'
    field_simp
  rw [hlead_val, integral_finsetSum _ fun m hm ↦
    integrable_finsetSum _ fun k hk ↦ hint_G m hm k hk]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [integral_finsetSum _ fun k hk ↦ hint_G m hm k hk]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [G]
  rw [integral_const_mul, integral_rpow_neg_mul_exp_neg_div_Ioi k hψ₂ (by positivity)]
  have hsqrt_arg : 2 * Real.sqrt (ψ₂ * (ψ₁ * c * τ)) = Real.sqrt (4 * ψ₁ * ψ₂ * c * τ) := by
    rw [← Real.sqrt_sq zero_le_two, ← Real.sqrt_mul (sq_nonneg 2)]
    congr 1
    ring
  rw [hsqrt_arg]
  have halg := shifted_ratio_term_algebra k hψ₁ hψ₂ hc hτ
  dsimp only [C]
  calc
    (ψ₁ ^ m * c ^ m / (m.factorial : ℝ)) * (Nat.choose m k : ℝ) *
        τ ^ k * ψ₂ * Real.exp (-ψ₂ * τ - ψ₁ * c) *
        (2 * (ψ₁ * c * τ / ψ₂) ^ ((1 - (k : ℝ)) / 2) *
          Real.besselK ((k : ℝ) - 1) (Real.sqrt (4 * ψ₁ * ψ₂ * c * τ)))
      = (ψ₁ ^ m * c ^ m / (m.factorial : ℝ)) * (Nat.choose m k : ℝ) *
          (τ ^ k * ψ₂ * (2 * (ψ₁ * c * τ / ψ₂) ^ ((1 - (k : ℝ)) / 2))) *
          Real.exp (-ψ₂ * τ - ψ₁ * c) *
          Real.besselK ((k : ℝ) - 1) (Real.sqrt (4 * ψ₁ * ψ₂ * c * τ)) := by ring
    _ = (ψ₁ ^ m * c ^ m / (m.factorial : ℝ)) * (Nat.choose m k : ℝ) *
          (ψ₂ * τ / (ψ₁ * c)) ^ ((k : ℝ) / 2) * Real.exp (-ψ₂ * τ - ψ₁ * c) *
          (Real.sqrt (4 * ψ₁ * ψ₂ * c * τ) *
            Real.besselK ((k : ℝ) - 1) (Real.sqrt (4 * ψ₁ * ψ₂ * c * τ))) := by
      rw [halg]
      ring

/-! ### Power-exponential moments and linear-argument Erlang integrals -/

/-- Power-exponential improper integral `∫ x in Ioi 0, x ^ m * exp (-ψ * x) = m ! / ψ ^ (m + 1)`
for `ψ > 0`, derived from `TauCeti.Probability.integral_pow_expMeasure`. -/
theorem integral_pow_mul_exp_neg_mul_Ioi (m : ℕ) {ψ : ℝ} (hψ : 0 < ψ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ m * Real.exp (-ψ * x) = (m.factorial : ℝ) / ψ ^ (m + 1) := by
  have hexp := TauCeti.Probability.integral_pow_expMeasure hψ m
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hψ] at hexp
  have hmul : (∫ x in Set.Ioi (0 : ℝ), (ψ * Real.exp (-(ψ * x))) • x ^ m) =
      ψ * ∫ x in Set.Ioi (0 : ℝ), x ^ m * Real.exp (-ψ * x) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp only [smul_eq_mul, neg_mul]
    ring
  rw [hmul, eq_div_iff (pow_ne_zero m hψ.ne')] at hexp
  have hψ0 : ψ ≠ 0 := hψ.ne'
  rw [pow_succ']
  field_simp
  simpa only [neg_mul] using hexp

private lemma integrableOn_pow_mul_exp_neg_Ioi (m : ℕ) {ψ : ℝ} (hψ : 0 < ψ) :
    IntegrableOn (fun x : ℝ ↦ x ^ m * Real.exp (-ψ * x)) (Set.Ioi 0) := by
  have hint := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hψ
    (fun x : ℝ ↦ x ^ m)).1 (TauCeti.Probability.integrable_pow_expMeasure hψ m)
  refine IntegrableOn.congr_fun (hint.const_mul ψ⁻¹) (fun x _ ↦ ?_) measurableSet_Ioi
  have hψ0 : ψ ≠ 0 := hψ.ne'
  simp only [smul_eq_mul, neg_mul]
  field_simp

/-- Sum form of the linear-argument Erlang–exponential integral on `(0, ∞)`. -/
theorem integral_erlangCDF_linear_exp_Ioi_eq_one_sub_sum (n : ℕ) {ψ₁ ψ₂ c : ℝ}
    (hψ₁ : 0 < ψ₁) (hψ₂ : 0 < ψ₂) (hc : 0 < c) :
    ∫ y in Set.Ioi (0 : ℝ), erlangCDF (n + 1) ψ₁ (c * y) * (ψ₂ * Real.exp (-ψ₂ * y)) =
      1 - ∑ m ∈ Finset.range (n + 1),
        (ψ₂ / (ψ₁ * c + ψ₂)) * (ψ₁ * c / (ψ₁ * c + ψ₂)) ^ m := by
  let a : ℝ := ψ₁ * c + ψ₂
  have ha : 0 < a := by positivity
  let H : ℕ → ℝ → ℝ := fun m y ↦
    (ψ₂ * (ψ₁ * c) ^ m / (m.factorial : ℝ)) * (y ^ m * Real.exp (-a * y))
  have hcongr : Set.EqOn
      (fun y : ℝ ↦ erlangCDF (n + 1) ψ₁ (c * y) * (ψ₂ * Real.exp (-ψ₂ * y)))
      (fun y : ℝ ↦ ψ₂ * Real.exp (-ψ₂ * y) - ∑ m ∈ Finset.range (n + 1), H m y)
      (Set.Ioi 0) := by
    intro y (hy : 0 < y)
    dsimp only
    rw [erlangCDF_of_nonneg (n + 1) ψ₁ (mul_nonneg hc.le hy.le), sub_mul, one_mul]
    congr 1
    rw [mul_comm (Real.exp (-ψ₁ * (c * y))), mul_assoc,
      show Real.exp (-ψ₁ * (c * y)) * (ψ₂ * Real.exp (-ψ₂ * y)) = ψ₂ * Real.exp (-a * y) by
        rw [← mul_assoc, mul_comm (Real.exp (-ψ₁ * (c * y))) ψ₂, mul_assoc, ← Real.exp_add]
        congr 2
        dsimp only [a]
        ring,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [H]
    rw [show ψ₁ * (c * y) = (ψ₁ * c) * y by ring, mul_pow]
    ring
  have hint_lead : IntegrableOn (fun y : ℝ ↦ ψ₂ * Real.exp (-ψ₂ * y)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hψ₂) 0).const_mul ψ₂
  have hint_H : ∀ m ∈ Finset.range (n + 1), IntegrableOn (H m) (Set.Ioi 0) := fun m _ ↦
    (integrableOn_pow_mul_exp_neg_Ioi m ha).const_mul _
  have hint_sum : IntegrableOn (fun y : ℝ ↦ ∑ m ∈ Finset.range (n + 1), H m y) (Set.Ioi 0) :=
    integrable_finsetSum _ hint_H
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub hint_lead hint_sum]
  have hlead_val : ∫ y in Set.Ioi (0 : ℝ), ψ₂ * Real.exp (-ψ₂ * y) = 1 := by
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hψ₂) 0, mul_zero, Real.exp_zero]
    have hψ₂0 : ψ₂ ≠ 0 := hψ₂.ne'
    field_simp
  rw [hlead_val, integral_finsetSum _ hint_H]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [H]
  rw [integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi m ha, div_pow, pow_succ']
  dsimp only [a]
  have ha0 : ψ₁ * c + ψ₂ ≠ 0 := ha.ne'
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp

/-- Closed-form power evaluation of the linear-argument Erlang–exponential integral on `(0, ∞)`:
`∫ y in Ioi 0, erlangCDF (n + 1) ψ₁ (c * y) * (ψ₂ * exp (-ψ₂ * y)) =
  (ψ₁ * c / (ψ₁ * c + ψ₂)) ^ (n + 1)`. -/
theorem integral_erlangCDF_linear_exp_Ioi (n : ℕ) {ψ₁ ψ₂ c : ℝ}
    (hψ₁ : 0 < ψ₁) (hψ₂ : 0 < ψ₂) (hc : 0 < c) :
    ∫ y in Set.Ioi (0 : ℝ), erlangCDF (n + 1) ψ₁ (c * y) * (ψ₂ * Real.exp (-ψ₂ * y)) =
      (ψ₁ * c / (ψ₁ * c + ψ₂)) ^ (n + 1) := by
  rw [integral_erlangCDF_linear_exp_Ioi_eq_one_sub_sum n hψ₁ hψ₂ hc, ← Finset.mul_sum]
  set r : ℝ := ψ₁ * c / (ψ₁ * c + ψ₂)
  have hsum_pos : 0 < ψ₁ * c + ψ₂ := by positivity
  have hr_ne : r ≠ 1 := by
    dsimp only [r]
    rw [ne_eq, div_eq_one_iff_eq hsum_pos.ne']
    linarith
  have h1r : 1 - r = ψ₂ / (ψ₁ * c + ψ₂) := by
    dsimp only [r]
    field_simp
    ring
  rw [← h1r, geom_sum_eq hr_ne (n + 1)]
  have h1r0 : 1 - r ≠ 0 := sub_ne_zero.mpr hr_ne.symm
  field_simp
  ring

end PaperLib.ProbabilityTheory

end

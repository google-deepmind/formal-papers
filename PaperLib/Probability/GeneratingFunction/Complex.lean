module

public import PaperLib.Combinatorics.Analytic.QuasiPower
public import PaperLib.Probability.Moments.ExponentialTail
public import Mathlib.Probability.Distributions.Geometric

import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Complex Probability Generating Functions, Convergence Disks, and Exponential-Tail Bounds

This module extends `Combinatorics.Analytic.complexPgf` (from
`PaperLib.Combinatorics.Analytic.QuasiPower`) and `ProbabilityTheory.HasExpTail` (from
`PaperLib.Probability.Moments.ExponentialTail`) across five areas:

1. **Random-variable bridge and unit-disk contraction**: integral representations of
   `complexPgf (μ.map X) z`, the unit-disk bound `‖complexPgf μ z‖ ≤ 1`, and strict contraction
   `‖complexPgf μ z‖ < 1` (with contrapositive `‖complexPgf μ z‖ = 1 → 1 ≤ ‖z‖`) whenever
   `0 < μ.real (Set.Ici 1)`.
2. **Convergence disk, convolution, and independence**: `HasSum` expansion from summability of
   `μ.real {k} * ‖z‖ ^ k`, multiplicativity under measure convolution `μ ∗ ν`, and multiplicativity
   along finite sums of mutually independent `ℕ`-valued random variables (`iIndepFun`).
3. **Exponential-tail convergence disks, derivatives at `1`, and Chernoff sum tails**: summability
   on `[0, Real.exp β⁻¹)`, analyticity of `complexPgf μ` on `Metric.ball 0 (Real.exp β⁻¹)` and
   at `1`, positivity of the first moment and nonvanishing of `deriv (complexPgf μ) 1` when
   `0 < μ.real (Set.Ici 1)`, exponential moment integrability, and uniform Chernoff upper-tail
   decay `2 * Real.exp (-c₆ * (c₄ * n + j))` for independent identically distributed `ℕ`-valued
   sums.
4. **One-dimensional complex inverse function theorem**:
   `Complex.exists_localInverse_analyticOnNhd`, deduced from
   `AnalyticAt.exists_openPartialHomeomorph`.
5. **Non-vacuity and sharpness witnesses**: positive witness on the fair geometric law
   `geometricMeasure ⟨1 / 2, _⟩` (analytic on `Metric.ball 0 2` with strict contraction at `1 / 2`
   and nonzero derivative at `1`), and sharpness counterexample on `Measure.dirac 0` showing that
   `0 < μ.real (Set.Ici 1)` cannot be dropped.

## Main declarations

- `Combinatorics.Analytic.complexPgf_zero`, `Combinatorics.Analytic.complexPgf_dirac`,
  `Combinatorics.Analytic.complexPgf_eq_integral`,
  `Combinatorics.Analytic.complexPgf_map_eq_integral`,
  `Combinatorics.Analytic.complexPgf_map_eq_integral_of_norm_le_one`,
  `Combinatorics.Analytic.norm_complexPgf_le_measureReal_univ`,
  `Combinatorics.Analytic.norm_complexPgf_le_one`,
  `Combinatorics.Analytic.norm_complexPgf_lt_one_of_norm_lt_one`,
  `Combinatorics.Analytic.one_le_norm_of_norm_complexPgf_eq_one`.
- `Combinatorics.Analytic.hasSum_complexPgf_of_summable_norm`,
  `Combinatorics.Analytic.complexPgf_eq_tsum_of_summable_norm`,
  `Combinatorics.Analytic.summable_norm_pow_of_norm_le_one`,
  `Combinatorics.Analytic.summable_conv_norm_pow`,
  `Combinatorics.Analytic.complexPgf_conv`,
  `Combinatorics.Analytic.complexPgf_conv_of_norm_le_one`,
  `ProbabilityTheory.iIndepFun.complexPgf_sum`,
  `ProbabilityTheory.iIndepFun.complexPgf_sum_of_norm_le_one`,
  `ProbabilityTheory.iIndepFun.complexPgf_sum_const`,
  `ProbabilityTheory.iIndepFun.complexPgf_sum_const_of_norm_le_one`.
- `ProbabilityTheory.summable_mul_pow_of_hasExpTail`,
  `Combinatorics.Analytic.summable_norm_pow_of_hasExpTail`,
  `Combinatorics.Analytic.hasFPowerSeriesOnBall_complexPgf_of_hasExpTail`,
  `Combinatorics.Analytic.analyticOnNhd_complexPgf_of_hasExpTail`,
  `Combinatorics.Analytic.analyticAt_complexPgf_one_of_hasExpTail`,
  `Combinatorics.Analytic.deriv_complexPgf_one_eq_integral`,
  `Combinatorics.Analytic.integral_natCast_pos`,
  `Combinatorics.Analytic.deriv_complexPgf_one_ne_zero`,
  `ProbabilityTheory.integrable_exp_mul_of_hasExpTail`,
  `ProbabilityTheory.exists_exp_sum_ge_le_of_hasExpTail`.
- `Complex.exists_localInverse_analyticOnNhd`.
- `Combinatorics.Analytic.hasExpTail_geometricMeasure_half`,
  `Combinatorics.Analytic.geometricMeasure_half_complexPgf_witness`,
  `Combinatorics.Analytic.dirac_zero_complexPgf_sharpness`.

## References

* Mahdi Cheraghchi, Joseph Downs, João Ribeiro, Alexandra Veliche, *Mean-Based Trace
  Reconstruction over Oblivious Synchronization Channels*, arXiv:2102.09490 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Combinatorics.Analytic

/-! ### Random-variable bridge, unit-disk norm, and strict contraction -/

/-- Evaluating `complexPgf μ` at `0` recovers the singleton mass `μ.real {0}`. -/
@[simp]
theorem complexPgf_zero (μ : Measure ℕ) : complexPgf μ 0 = (μ.real {0} : ℂ) := by
  rw [complexPgf_def, tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]

/-- The complex PGF of a Dirac mass `Measure.dirac n` on `ℕ` is the monomial `z ↦ z ^ n`. -/
@[simp]
theorem complexPgf_dirac (n : ℕ) (z : ℂ) : complexPgf (Measure.dirac n) z = z ^ n := by
  classical
  rw [complexPgf_def, tsum_eq_single n]
  · simp
  · intro k hk
    simp [hk]

/-- Integral representation of `complexPgf μ z` whenever `k ↦ z ^ k` is `μ`-integrable. -/
theorem complexPgf_eq_integral (μ : Measure ℕ) {z : ℂ}
    (hint : Integrable (fun k : ℕ ↦ z ^ k) μ) :
    complexPgf μ z = ∫ k : ℕ, z ^ k ∂μ := by
  rw [integral_countable hint, complexPgf_def]
  rfl

/-- Integral representation of `complexPgf (μ.map X) z` for an `AEMeasurable` random variable
`X : Ω → ℕ` whenever `ω ↦ z ^ X ω` is `μ`-integrable. -/
theorem complexPgf_map_eq_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ} (hX : AEMeasurable X μ) {z : ℂ}
    (hint : Integrable (fun ω ↦ z ^ X ω) μ) :
    complexPgf (μ.map X) z = ∫ ω, z ^ X ω ∂μ := by
  have hint_map : Integrable (fun k : ℕ ↦ z ^ k) (μ.map X) :=
    (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hX).2 hint
  rw [complexPgf_eq_integral (μ.map X) hint_map,
    integral_map hX Measurable.of_discrete.aestronglyMeasurable]

private lemma integrable_pow_of_norm_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℕ} (hX : AEMeasurable X μ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Integrable (fun ω ↦ z ^ X ω) μ := by
  refine (integrable_const (1 : ℝ)).mono'
    (Measurable.of_discrete.comp_aemeasurable hX).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg z) hz

/-- On the closed unit disk `‖z‖ ≤ 1`, `complexPgf (μ.map X) z` equals `∫ ω, z ^ X ω ∂μ` for any
`AEMeasurable` random variable `X : Ω → ℕ` on a finite measure space. -/
theorem complexPgf_map_eq_integral_of_norm_le_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℕ} (hX : AEMeasurable X μ)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    complexPgf (μ.map X) z = ∫ ω, z ^ X ω ∂μ :=
  complexPgf_map_eq_integral hX (integrable_pow_of_norm_le_one hX hz)

/-- On the closed unit disk `‖z‖ ≤ 1`, the complex PGF of a finite measure `μ` on `ℕ` is bounded
in norm by the total mass `μ.real Set.univ`. -/
theorem norm_complexPgf_le_measureReal_univ (μ : Measure ℕ) [IsFiniteMeasure μ] {z : ℂ}
    (hz : ‖z‖ ≤ 1) :
    ‖complexPgf μ z‖ ≤ μ.real Set.univ := by
  have hint : Integrable (fun k : ℕ ↦ z ^ k) μ :=
    integrable_pow_of_norm_le_one aemeasurable_id hz
  rw [complexPgf_eq_integral μ hint]
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (C := (1 : ℝ))
    (ae_of_all _ fun k ↦ by simpa [norm_pow] using pow_le_one₀ (norm_nonneg z) hz)

/-- On the closed unit disk `‖z‖ ≤ 1`, the complex PGF of a probability measure on `ℕ` has norm
at most `1`. -/
theorem norm_complexPgf_le_one (μ : Measure ℕ) [IsProbabilityMeasure μ] {z : ℂ}
    (hz : ‖z‖ ≤ 1) :
    ‖complexPgf μ z‖ ≤ 1 := by
  simpa using norm_complexPgf_le_measureReal_univ μ hz

/-- Strict contraction on the open unit disk: for a probability measure `μ` on `ℕ` assigning
positive mass to `Set.Ici 1`, every `z` with `‖z‖ < 1` satisfies `‖complexPgf μ z‖ < 1`. -/
theorem norm_complexPgf_lt_one_of_norm_lt_one {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : 0 < μ.real (Set.Ici 1)) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖complexPgf μ z‖ < 1 := by
  have hsum_one : Summable (fun k : ℕ ↦ μ.real {k}) := by
    simpa only [one_pow, mul_one] using
      (TauCeti.Probability.hasSum_pgf μ (t := 1) (by simp)).summable
  have htsum_one : (∑' k : ℕ, μ.real {k}) = 1 := by
    have hsum := TauCeti.Probability.hasSum_pgf μ (t := 1) (by simp)
    rw [TauCeti.Probability.pgf_one, probReal_univ] at hsum
    simpa only [one_pow, mul_one] using hsum.tsum_eq
  have hle_one : ∀ k : ℕ, μ.real {k} * ‖z‖ ^ k ≤ μ.real {k} := fun k ↦
    mul_le_of_le_one_right measureReal_nonneg (pow_le_one₀ (norm_nonneg z) hz.le)
  have hsum_pow : Summable (fun k : ℕ ↦ μ.real {k} * ‖z‖ ^ k) :=
    .of_nonneg_of_le (fun _ ↦ by positivity) hle_one hsum_one
  have hnorm_eq : ∀ k : ℕ, ‖((μ.real {k} : ℝ) : ℂ) * z ^ k‖ = μ.real {k} * ‖z‖ ^ k := fun k ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, norm_pow]
  have hsum_norm : Summable (fun k : ℕ ↦ ‖((μ.real {k} : ℝ) : ℂ) * z ^ k‖) :=
    hsum_pow.congr fun k ↦ (hnorm_eq k).symm
  have hle_tsum : ‖complexPgf μ z‖ ≤ ∑' k : ℕ, μ.real {k} * ‖z‖ ^ k := by
    rw [complexPgf_def]
    exact (norm_tsum_le_tsum_norm hsum_norm).trans_eq (by congr 1 with k; exact hnorm_eq k)
  have hex : ∃ k₀ : ℕ, 1 ≤ k₀ ∧ 0 < μ.real {k₀} := by
    by_contra! hzero
    have hnull : ∀ k ∈ Set.Ici (1 : ℕ), μ {k} = 0 := fun k hk ↦ by
      have hk0 : μ.real {k} = 0 := le_antisymm (hzero k hk) measureReal_nonneg
      exact (measureReal_eq_zero_iff (measure_ne_top μ {k})).mp hk0
    have hIci_null : μ (Set.Ici 1) = 0 := by
      have hbi : (⋃ k ∈ Set.Ici (1 : ℕ), ({k} : Set ℕ)) = Set.Ici 1 := by
        ext k; simp
      rw [← hbi]
      exact (measure_biUnion_null_iff (Set.to_countable _)).mpr hnull
    rw [measureReal_def, hIci_null, ENNReal.toReal_zero] at hμ
    exact lt_irrefl 0 hμ
  obtain ⟨k₀, hk₀1, hk₀_pos⟩ := hex
  have hlt_k₀ : μ.real {k₀} * ‖z‖ ^ k₀ < μ.real {k₀} :=
    mul_lt_of_lt_one_right hk₀_pos (pow_lt_one₀ (norm_nonneg z) hz (by omega))
  calc
    ‖complexPgf μ z‖ ≤ ∑' k : ℕ, μ.real {k} * ‖z‖ ^ k := hle_tsum
    _ < ∑' k : ℕ, μ.real {k} := hsum_pow.tsum_lt_tsum hle_one hlt_k₀ hsum_one
    _ = 1 := htsum_one

/-- Contrapositive of strict contraction: if a probability measure `μ` on `ℕ` satisfies
`0 < μ.real (Set.Ici 1)` and `‖complexPgf μ z‖ = 1`, then `1 ≤ ‖z‖`. -/
theorem one_le_norm_of_norm_complexPgf_eq_one {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : 0 < μ.real (Set.Ici 1)) {z : ℂ} (h_eq : ‖complexPgf μ z‖ = 1) :
    1 ≤ ‖z‖ := by
  by_contra! hz
  exact (norm_complexPgf_lt_one_of_norm_lt_one hμ hz).ne h_eq

/-! ### Convergence disk, `HasSum`, and convolution multiplicativity -/

/-- Absolute summability of `μ.real {k} * ‖z‖ ^ k` gives the `HasSum` expansion of
`complexPgf μ z`. -/
theorem hasSum_complexPgf_of_summable_norm {μ : Measure ℕ} {z : ℂ}
    (hsum : Summable (fun k : ℕ ↦ μ.real {k} * ‖z‖ ^ k)) :
    HasSum (fun k : ℕ ↦ ((μ.real {k} : ℝ) : ℂ) * z ^ k) (complexPgf μ z) := by
  have hsum_norm : Summable (fun k : ℕ ↦ ‖((μ.real {k} : ℝ) : ℂ) * z ^ k‖) :=
    hsum.congr fun k ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, norm_pow]
  rw [complexPgf_def]
  exact hsum_norm.of_norm.hasSum

/-- Under absolute summability of `μ.real {k} * ‖z‖ ^ k`, `complexPgf μ z` equals the convergent
series `∑' k : ℕ, ((μ.real {k} : ℝ) : ℂ) * z ^ k`. -/
theorem complexPgf_eq_tsum_of_summable_norm {μ : Measure ℕ} {z : ℂ}
    (hsum : Summable (fun k : ℕ ↦ μ.real {k} * ‖z‖ ^ k)) :
    complexPgf μ z = ∑' k : ℕ, ((μ.real {k} : ℝ) : ℂ) * z ^ k :=
  (hasSum_complexPgf_of_summable_norm hsum).tsum_eq.symm

private lemma integrable_pow_iff_summable_norm (μ : Measure ℕ) [IsFiniteMeasure μ] (z : ℂ) :
    Integrable (fun k : ℕ ↦ z ^ k) μ ↔ Summable (fun k : ℕ ↦ μ.real {k} * ‖z‖ ^ k) := by
  constructor
  · intro hint
    simpa [norm_pow] using summable_measureReal_mul_norm_of_integrable hint
  · intro hsum
    rw [← Measure.sum_smul_dirac μ]
    refine integrable_sum_dirac (fun k ↦ measure_ne_top μ {k}) ?_
    simpa only [measureReal_def, norm_pow] using hsum

/-- On the closed unit disk `‖z‖ ≤ 1`, `μ.real {k} * ‖z‖ ^ k` is summable for any finite measure
`μ` on `ℕ`. -/
theorem summable_norm_pow_of_norm_le_one (μ : Measure ℕ) [IsFiniteMeasure μ] {z : ℂ}
    (hz : ‖z‖ ≤ 1) :
    Summable (fun k : ℕ ↦ μ.real {k} * ‖z‖ ^ k) :=
  (integrable_pow_iff_summable_norm μ z).mp (integrable_pow_of_norm_le_one aemeasurable_id hz)

private lemma integrable_pow_conv {μ ν : Measure ℕ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {z : ℂ} (hμ : Summable (fun k : ℕ ↦ μ.real {k} * ‖z‖ ^ k))
    (hν : Summable (fun k : ℕ ↦ ν.real {k} * ‖z‖ ^ k)) :
    Integrable (fun k : ℕ ↦ z ^ k) (μ ∗ ν) := by
  have hμ_int : Integrable (fun k : ℕ ↦ z ^ k) μ :=
    (integrable_pow_iff_summable_norm μ z).mpr hμ
  have hν_int : Integrable (fun k : ℕ ↦ z ^ k) ν :=
    (integrable_pow_iff_summable_norm ν z).mpr hν
  rw [Measure.conv, integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
    Measurable.of_discrete.aemeasurable]
  have hmul : (fun k : ℕ ↦ z ^ k) ∘ (fun p : ℕ × ℕ ↦ p.1 + p.2) =
      fun p : ℕ × ℕ ↦ z ^ p.1 * z ^ p.2 := by
    ext p; simp [pow_add]
  rw [hmul]
  exact hμ_int.mul_prod hν_int

/-- Absolute convergence of `complexPgf` is preserved under additive convolution of finite measures
on `ℕ`. -/
theorem summable_conv_norm_pow {μ ν : Measure ℕ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {z : ℂ} (hμ : Summable (fun k : ℕ ↦ μ.real {k} * ‖z‖ ^ k))
    (hν : Summable (fun k : ℕ ↦ ν.real {k} * ‖z‖ ^ k)) :
    Summable (fun k : ℕ ↦ (μ ∗ ν).real {k} * ‖z‖ ^ k) :=
  (integrable_pow_iff_summable_norm (μ ∗ ν) z).mp (integrable_pow_conv hμ hν)

/-- Complex PGF sends additive convolution of finite measures on `ℕ` to multiplication within their
common disk of absolute convergence. -/
theorem complexPgf_conv {μ ν : Measure ℕ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {z : ℂ}
    (hμ : Summable (fun k : ℕ ↦ μ.real {k} * ‖z‖ ^ k))
    (hν : Summable (fun k : ℕ ↦ ν.real {k} * ‖z‖ ^ k)) :
    complexPgf (μ ∗ ν) z = complexPgf μ z * complexPgf ν z := by
  have hμ_int : Integrable (fun k : ℕ ↦ z ^ k) μ :=
    (integrable_pow_iff_summable_norm μ z).mpr hμ
  have hν_int : Integrable (fun k : ℕ ↦ z ^ k) ν :=
    (integrable_pow_iff_summable_norm ν z).mpr hν
  have hconv_int : Integrable (fun k : ℕ ↦ z ^ k) (μ ∗ ν) := integrable_pow_conv hμ hν
  rw [complexPgf_eq_integral (μ ∗ ν) hconv_int, integral_conv hconv_int]
  simp_rw [pow_add, integral_const_mul]
  rw [integral_mul_const, complexPgf_eq_integral μ hμ_int, complexPgf_eq_integral ν hν_int]

/-- On the closed unit disk `‖z‖ ≤ 1`, `complexPgf` sends additive convolution of finite measures
on `ℕ` to multiplication. -/
theorem complexPgf_conv_of_norm_le_one (μ ν : Measure ℕ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    complexPgf (μ ∗ ν) z = complexPgf μ z * complexPgf ν z :=
  complexPgf_conv (summable_norm_pow_of_norm_le_one μ hz) (summable_norm_pow_of_norm_le_one ν hz)

end Combinatorics.Analytic

namespace ProbabilityTheory

open Combinatorics.Analytic

/-! ### Multiplicativity over finite independent sums -/

/-- For a mutually independent family `X : ι → Ω → ℕ` and a finite index set `s : Finset ι`,
summability of the norm-weighted PGF series of each `X i` (`i ∈ s`) implies summability for the
sum `∑ i ∈ s, X i` and factorizes `complexPgf (P.map (∑ i ∈ s, X i)) z` as a finite product. -/
theorem iIndepFun.complexPgf_sum {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℕ} (h_indep : iIndepFun X P) (s : Finset ι) {z : ℂ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (hsum : ∀ i ∈ s, Summable (fun k : ℕ ↦ (P.map (X i)).real {k} * ‖z‖ ^ k)) :
    Summable (fun k : ℕ ↦ (P.map (∑ i ∈ s, X i)).real {k} * ‖z‖ ^ k) ∧
      complexPgf (P.map (∑ i ∈ s, X i)) z = ∏ i ∈ s, complexPgf (P.map (X i)) z := by
  classical
  have := h_indep.isProbabilityMeasure
  induction s using Finset.induction with
  | empty =>
    have hmap0 : P.map (∑ i ∈ (∅ : Finset ι), X i) = Measure.dirac 0 := by
      rw [Finset.sum_empty]
      change P.map (fun _ : Ω ↦ (0 : ℕ)) = Measure.dirac 0
      rw [Measure.map_const, measure_univ, one_smul]
    rw [hmap0, Finset.prod_empty, complexPgf_dirac, pow_zero]
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_, rfl⟩
    simp [Finset.mem_singleton.not.mp hk]
  | @insert i s hi ih =>
    have hXi : AEMeasurable (X i) P := hX i (Finset.mem_insert_self i s)
    have hXs : ∀ j ∈ s, AEMeasurable (X j) P := fun j hj ↦ hX j (Finset.mem_insert_of_mem hj)
    have hsum_i : Summable (fun k : ℕ ↦ (P.map (X i)).real {k} * ‖z‖ ^ k) :=
      hsum i (Finset.mem_insert_self i s)
    have hsum_s : ∀ j ∈ s, Summable (fun k : ℕ ↦ (P.map (X j)).real {k} * ‖z‖ ^ k) :=
      fun j hj ↦ hsum j (Finset.mem_insert_of_mem hj)
    obtain ⟨hsum_rest, hpgf_rest⟩ := ih hXs hsum_s
    have hindep : IndepFun (X i) (∑ j ∈ s, X j) P := by
      have hY : iIndepFun (fun x : ↥(insert i s) ↦ X x.val) P :=
        h_indep.precomp Subtype.val_injective
      let sSub : Finset ↥(insert i s) := Finset.univ.filter fun x : ↥(insert i s) ↦ x.val ∈ s
      have hi_not : (⟨i, Finset.mem_insert_self i s⟩ : ↥(insert i s)) ∉ sSub := by
        simp [sSub, hi]
      have h_ind := hY.indepFun_finsetSum_of_notMem₀ (fun x ↦ hX x.val x.property) hi_not
      have hsum_sub : (∑ x ∈ sSub, fun ω ↦ X x.val ω) = ∑ j ∈ s, X j := by
        ext ω
        simp only [Finset.sum_apply]
        exact Finset.sum_bij (fun x _ ↦ x.val) (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun j hj ↦ ⟨⟨j, Finset.mem_insert_of_mem hj⟩, by simp [sSub, hj], rfl⟩)
          (fun _ _ ↦ rfl)
      exact (hsum_sub ▸ h_ind).symm
    have hsum_meas : AEMeasurable (∑ j ∈ s, X j) P := Finset.aemeasurable_sum s hXs
    have hmap : P.map (∑ j ∈ insert i s, X j) = (P.map (X i)) ∗ (P.map (∑ j ∈ s, X j)) := by
      rw [Finset.sum_insert hi]
      exact hindep.map_add_eq_map_conv_map₀ hXi hsum_meas
    rw [hmap, Finset.prod_insert hi]
    exact ⟨summable_conv_norm_pow hsum_i hsum_rest,
      (complexPgf_conv hsum_i hsum_rest).trans (by rw [hpgf_rest])⟩

/-- On the closed unit disk `‖z‖ ≤ 1`, `complexPgf` factorizes over finite sums of mutually
independent `AEMeasurable` random variables valued in `ℕ`. -/
theorem iIndepFun.complexPgf_sum_of_norm_le_one {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℕ} (h_indep : iIndepFun X P) (s : Finset ι) {z : ℂ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) P) (hz : ‖z‖ ≤ 1) :
    complexPgf (P.map (∑ i ∈ s, X i)) z = ∏ i ∈ s, complexPgf (P.map (X i)) z := by
  have := h_indep.isProbabilityMeasure
  exact (h_indep.complexPgf_sum s hX
    fun i _ ↦ summable_norm_pow_of_norm_le_one (P.map (X i)) hz).2

/-- For mutually independent `ℕ`-valued random variables `(X i)` identically distributed with law
`ν` on `s : Finset ι`, `complexPgf (P.map (∑ i ∈ s, X i)) z = (complexPgf ν z) ^ s.card`
whenever `∑ k, ν.real {k} * ‖z‖ ^ k` converges. -/
theorem iIndepFun.complexPgf_sum_const {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℕ} (h_indep : iIndepFun X P) (s : Finset ι) {ν : Measure ℕ} {z : ℂ}
    (hident : ∀ i ∈ s, IdentDistrib (X i) id P ν)
    (hsum : Summable (fun k : ℕ ↦ ν.real {k} * ‖z‖ ^ k)) :
    complexPgf (P.map (∑ i ∈ s, X i)) z = (complexPgf ν z) ^ s.card := by
  have hX : ∀ i ∈ s, AEMeasurable (X i) P := fun i hi ↦ (hident i hi).aemeasurable_fst
  have hmap : ∀ i ∈ s, P.map (X i) = ν := fun i hi ↦ by simpa using (hident i hi).map_eq
  have hsum_i : ∀ i ∈ s, Summable (fun k : ℕ ↦ (P.map (X i)).real {k} * ‖z‖ ^ k) := fun i hi ↦ by
    simpa only [hmap i hi] using hsum
  rw [(h_indep.complexPgf_sum s hX hsum_i).2]
  calc
    ∏ i ∈ s, complexPgf (P.map (X i)) z = ∏ _i ∈ s, complexPgf ν z :=
      Finset.prod_congr rfl fun i hi ↦ by rw [hmap i hi]
    _ = (complexPgf ν z) ^ s.card := Finset.prod_const _

/-- On the closed unit disk `‖z‖ ≤ 1`, for mutually independent `ℕ`-valued random variables `(X i)`
identically distributed with law `ν` on `s : Finset ι`,
`complexPgf (P.map (∑ i ∈ s, X i)) z = (complexPgf ν z) ^ s.card`. -/
theorem iIndepFun.complexPgf_sum_const_of_norm_le_one {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℕ} (h_indep : iIndepFun X P) (s : Finset ι) {ν : Measure ℕ}
    {z : ℂ} (hident : ∀ i ∈ s, IdentDistrib (X i) id P ν) (hz : ‖z‖ ≤ 1) :
    complexPgf (P.map (∑ i ∈ s, X i)) z = (complexPgf ν z) ^ s.card := by
  have hX : ∀ i ∈ s, AEMeasurable (X i) P := fun i hi ↦ (hident i hi).aemeasurable_fst
  have hmap : ∀ i ∈ s, P.map (X i) = ν := fun i hi ↦ by simpa using (hident i hi).map_eq
  rw [h_indep.complexPgf_sum_of_norm_le_one s hX hz]
  calc
    ∏ i ∈ s, complexPgf (P.map (X i)) z = ∏ _i ∈ s, complexPgf ν z :=
      Finset.prod_congr rfl fun i hi ↦ by rw [hmap i hi]
    _ = (complexPgf ν z) ^ s.card := Finset.prod_const _

/-! ### Exponential-tail convergence disk and Chernoff bounds -/

/-- If a finite measure `μ` on `ℕ` satisfies `HasExpTail (Nat.cast : ℕ → ℝ) K β μ`, then
`k ↦ μ.real {k} * R ^ k` is summable for every `R` with `0 ≤ R < Real.exp β⁻¹`. -/
theorem summable_mul_pow_of_hasExpTail {μ : Measure ℕ} [IsFiniteMeasure μ] {K β : ℝ}
    (hμ : HasExpTail (Nat.cast : ℕ → ℝ) K β μ) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < Real.exp β⁻¹) :
    Summable (fun k : ℕ ↦ μ.real {k} * R ^ k) := by
  have h_shift : Summable (fun k : ℕ ↦ μ.real {k + 1} * R ^ (k + 1)) := by
    let r : ℝ := R * Real.exp (-β⁻¹)
    have hr0 : 0 ≤ r := mul_nonneg hR0 (Real.exp_nonneg _)
    have hr1 : r < 1 := by
      dsimp [r]
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
      exact hR
    have hgeom : Summable (fun k : ℕ ↦ K * r ^ (k + 1)) :=
      ((summable_geometric_of_lt_one hr0 hr1).mul_left (K * r)).congr fun k ↦ by
        rw [pow_succ]; ring
    refine .of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hgeom
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hsing : μ.real {k + 1} ≤ μ.real {n : ℕ | ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ)} :=
      measureReal_mono fun n hn ↦ by
        rw [Set.mem_singleton_iff] at hn
        rw [Set.mem_ofPred_eq, hn]
    have htail := hsing.trans (hμ.measureReal_ge_le hk_pos)
    have hexp_eq : Real.exp (-((k + 1 : ℕ) : ℝ) / β) = (Real.exp (-β⁻¹)) ^ (k + 1) := by
      rw [← Real.exp_natCast_mul]
      congr 1; ring
    calc
      μ.real {k + 1} * R ^ (k + 1)
          ≤ K * Real.exp (-((k + 1 : ℕ) : ℝ) / β) * R ^ (k + 1) :=
        mul_le_mul_of_nonneg_right htail (pow_nonneg hR0 _)
      _ = K * (R * Real.exp (-β⁻¹)) ^ (k + 1) := by
        rw [hexp_eq, mul_pow]; ring
  exact (summable_nat_add_iff 1).mp h_shift

/-- If `μ : Measure ℕ` (`[IsFiniteMeasure μ]`) has `HasExpTail (Nat.cast : ℕ → ℝ) K β μ`, then
`k ↦ Real.exp (t * (k : ℝ))` is `μ`-integrable for every `t < β⁻¹`. -/
theorem integrable_exp_mul_of_hasExpTail {μ : Measure ℕ} [IsFiniteMeasure μ] {K β : ℝ}
    (hμ : HasExpTail (Nat.cast : ℕ → ℝ) K β μ) {t : ℝ} (ht : t < β⁻¹) :
    Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ))) μ := by
  have hsum : Summable (fun k : ℕ ↦ μ.real {k} * (Real.exp t) ^ k) :=
    summable_mul_pow_of_hasExpTail hμ (Real.exp_nonneg t) (Real.exp_lt_exp.mpr ht)
  rw [← Measure.sum_smul_dirac μ]
  refine integrable_sum_dirac (fun k ↦ measure_ne_top μ {k}) ?_
  refine hsum.congr fun k ↦ ?_
  rw [measureReal_def, Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_natCast_mul, mul_comm t]

private lemma iIndepFun.integrable_exp_mul_sum_natCast {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {M : Fin n → Ω → ℕ} (hM : iIndepFun M P)
    {μ : Measure ℕ} (hlaw : ∀ i : Fin n, HasLaw (M i) μ P)
    {t : ℝ} (hint : Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ))) μ) :
    Integrable (fun ω ↦ Real.exp (t * ∑ i : Fin n, (M i ω : ℝ))) P := by
  have := hM.isProbabilityMeasure
  let X : Fin n → Ω → ℝ := fun i ω ↦ (M i ω : ℝ)
  have hX_indep : iIndepFun X P := hM.comp (fun _ ↦ Nat.cast) (fun _ ↦ .of_discrete)
  have hX_meas : ∀ i : Fin n, AEMeasurable (X i) P := fun i ↦
    Measurable.of_discrete.comp_aemeasurable (hlaw i).aemeasurable
  have hX_int : ∀ i : Fin n, Integrable (fun ω ↦ Real.exp (t * X i ω)) P := fun i ↦
    (hlaw i).integrable_fun_comp hint
  suffices h : ∀ s : Finset (Fin n),
      Integrable (fun ω ↦ Real.exp (t * (∑ i ∈ s, X i) ω)) P by
    simpa only [Finset.sum_apply] using h Finset.univ
  intro s
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, Pi.zero_apply, mul_zero, Real.exp_zero]
    exact integrable_const 1
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((hX_indep.indepFun_finsetSum_of_notMem₀ hX_meas hi).symm).integrable_exp_mul_add
      (hX_int i) ih

/-- Uniform Chernoff upper-tail bound for sums of independent identically distributed `ℕ`-valued
random variables whose common law `μ` satisfies `HasExpTail (Nat.cast : ℕ → ℝ) K β μ`: there
exist constants `c₄ : ℕ` (`1 ≤ c₄`) and `c₆ : ℝ` (`0 < c₆`) depending only on `μ`, `K`, `β` such
that for every probability space `(Ω, P)`, every `n j : ℕ`, and any mutually independent family
`M : Fin n → Ω → ℕ` with common law `μ`,
`P.real {ω | ((c₄ * n + j : ℕ) : ℝ) ≤ ((∑ i : Fin n, M i ω : ℕ) : ℝ)} ≤
  2 * Real.exp (-c₆ * ((c₄ * n + j : ℕ) : ℝ))`. -/
theorem exists_exp_sum_ge_le_of_hasExpTail {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {K β : ℝ} (hμ : HasExpTail (Nat.cast : ℕ → ℝ) K β μ) :
    ∃ c₄ : ℕ, 1 ≤ c₄ ∧ ∃ c₆ : ℝ, 0 < c₆ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {M : Fin n → Ω → ℕ},
        iIndepFun M P → (∀ i : Fin n, HasLaw (M i) μ P) → ∀ j : ℕ,
          P.real {ω | ((c₄ * n + j : ℕ) : ℝ) ≤ ((∑ i : Fin n, M i ω : ℕ) : ℝ)} ≤
            2 * Real.exp (-c₆ * ((c₄ * n + j : ℕ) : ℝ)) := by
  have hβ : 0 < β := hμ.pos_scale
  let t : ℝ := (2 * β)⁻¹
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have ht_lt : t < β⁻¹ := by
    dsimp [t]
    exact inv_strictAnti₀ hβ (by linarith)
  have hint : Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ))) μ :=
    integrable_exp_mul_of_hasExpTail hμ ht_lt
  let E : ℝ := mgf (Nat.cast : ℕ → ℝ) μ t
  have hE_pos : 0 < E := mgf_pos hint
  let c₆ : ℝ := t / 2
  have hc₆ : 0 < c₆ := half_pos ht_pos
  let c₄ : ℕ := max 1 (Nat.ceil (Real.log E / c₆))
  refine ⟨c₄, le_max_left 1 _, c₆, hc₆, fun {Ω} _ {P} {n} {M} hM hlaw j ↦ ?_⟩
  have := hM.isProbabilityMeasure
  let X : Fin n → Ω → ℝ := fun i ω ↦ (M i ω : ℝ)
  have hX_indep : iIndepFun X P := hM.comp (fun _ ↦ Nat.cast) (fun _ ↦ .of_discrete)
  have hX_meas : ∀ i : Fin n, AEMeasurable (X i) P := fun i ↦
    Measurable.of_discrete.comp_aemeasurable (hlaw i).aemeasurable
  have hsum_int : Integrable (fun ω ↦ Real.exp (t * (∑ i : Fin n, X i) ω)) P := by
    simpa only [Finset.sum_apply] using hM.integrable_exp_mul_sum_natCast hlaw hint
  let S : ℝ := ((c₄ * n + j : ℕ) : ℝ)
  have hset : {ω | S ≤ ((∑ i : Fin n, M i ω : ℕ) : ℝ)} =
      {ω | S ≤ (∑ i : Fin n, X i) ω} := by
    ext ω; simp [X, S, Nat.cast_sum]
  rw [hset]
  have hchernoff := measure_ge_le_exp_mul_mgf (X := ∑ i : Fin n, X i) S ht_pos.le hsum_int
  have hmgf_sum : mgf (∑ i : Fin n, X i) P t = E ^ n := by
    rw [hX_indep.mgf_sum₀ hX_meas Finset.univ]
    have hterm : ∀ i : Fin n, mgf (X i) P t = E := fun i ↦ by
      dsimp [E]
      rw [← (hlaw i).map_eq, mgf_map (hlaw i).aemeasurable (by fun_prop)]
      rfl
    simp_rw [hterm, Finset.prod_const, Finset.card_fin]
  have hE_le : E ≤ Real.exp (c₆ * (c₄ : ℝ)) := by
    have hceil : Real.log E / c₆ ≤ (c₄ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (Real.log E / c₆)))
    have hlog_le : Real.log E ≤ c₆ * (c₄ : ℝ) := by
      simpa only [mul_comm (c₄ : ℝ) c₆] using (div_le_iff₀ hc₆).mp hceil
    calc
      E = Real.exp (Real.log E) := (Real.exp_log hE_pos).symm
      _ ≤ Real.exp (c₆ * (c₄ : ℝ)) := Real.exp_le_exp.mpr hlog_le
  have hEn_le : E ^ n ≤ Real.exp (c₆ * (c₄ : ℝ) * (n : ℝ)) := by
    calc
      E ^ n ≤ (Real.exp (c₆ * (c₄ : ℝ))) ^ n := pow_le_pow_left₀ hE_pos.le hE_le n
      _ = Real.exp (c₆ * (c₄ : ℝ) * (n : ℝ)) := by
        rw [← Real.exp_natCast_mul]; congr 1; ring
  have hexp_le : Real.exp (-t * S) * Real.exp (c₆ * (c₄ : ℝ) * (n : ℝ)) ≤
      Real.exp (-c₆ * S) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hS_eq : S = (c₄ : ℝ) * (n : ℝ) + (j : ℝ) := by dsimp [S]; push_cast; ring
    have ht_eq : t = 2 * c₆ := by dsimp [c₆]; ring
    rw [hS_eq, ht_eq]
    have hj_nn : 0 ≤ c₆ * (j : ℝ) := mul_nonneg hc₆.le (Nat.cast_nonneg j)
    linarith
  calc
    P.real {ω | S ≤ (∑ i : Fin n, X i) ω}
        ≤ Real.exp (-t * S) * mgf (∑ i : Fin n, X i) P t := hchernoff
    _ = Real.exp (-t * S) * E ^ n := by rw [hmgf_sum]
    _ ≤ Real.exp (-t * S) * Real.exp (c₆ * (c₄ : ℝ) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hEn_le (Real.exp_nonneg _)
    _ ≤ Real.exp (-c₆ * S) := hexp_le
    _ ≤ 2 * Real.exp (-c₆ * S) := le_mul_of_one_le_left (Real.exp_nonneg _) (by norm_num)

end ProbabilityTheory

namespace Combinatorics.Analytic

/-! ### Exponential-tail convergence disk and derivative at `1` -/

/-- Under `HasExpTail (Nat.cast : ℕ → ℝ) K β μ`, `μ.real {k} * ‖z‖ ^ k` is summable on the
open disk `Metric.ball 0 (Real.exp β⁻¹)`. -/
theorem summable_norm_pow_of_hasExpTail {μ : Measure ℕ} [IsFiniteMeasure μ] {K β : ℝ}
    (hμ : HasExpTail (Nat.cast : ℕ → ℝ) K β μ) {z : ℂ}
    (hz : z ∈ Metric.ball 0 (Real.exp β⁻¹)) :
    Summable (fun k : ℕ ↦ μ.real {k} * ‖z‖ ^ k) :=
  summable_mul_pow_of_hasExpTail hμ (norm_nonneg z)
    (by simpa [Metric.mem_ball, dist_zero_right] using hz)

/-- Under `HasExpTail (Nat.cast : ℕ → ℝ) K β μ`, `complexPgf μ` has its defining formal power
series on the open ball of radius `ENNReal.ofReal (Real.exp β⁻¹)` around `0`. -/
theorem hasFPowerSeriesOnBall_complexPgf_of_hasExpTail {μ : Measure ℕ} [IsFiniteMeasure μ]
    {K β : ℝ} (hμ : HasExpTail (Nat.cast : ℕ → ℝ) K β μ) :
    HasFPowerSeriesOnBall (complexPgf μ)
      (.ofScalars ℂ fun k ↦ ((μ.real {k} : ℝ) : ℂ)) 0 (ENNReal.ofReal (Real.exp β⁻¹)) := by
  let p := FormalMultilinearSeries.ofScalars ℂ fun k ↦ ((μ.real {k} : ℝ) : ℂ)
  have hp_rad : ENNReal.ofReal (Real.exp β⁻¹) ≤ p.radius := by
    refine le_of_forall_lt fun c hc ↦ ?_
    lift c to ℝ≥0 using hc.ne_top
    have hc_lt : (c : ℝ) < Real.exp β⁻¹ :=
      (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mp
        (by simpa only [ENNReal.ofReal_coe_nnreal] using hc)
    let r' : ℝ≥0 := ⟨((c : ℝ) + Real.exp β⁻¹) / 2, by positivity⟩
    have hcr' : (c : ℝ) < (r' : ℝ) := by
      change (c : ℝ) < ((c : ℝ) + Real.exp β⁻¹) / 2
      linarith
    have hr'_lt : (r' : ℝ) < Real.exp β⁻¹ := by
      change ((c : ℝ) + Real.exp β⁻¹) / 2 < Real.exp β⁻¹
      linarith
    have hsum_r := summable_mul_pow_of_hasExpTail hμ r'.coe_nonneg hr'_lt
    have hr_rad : (r' : ℝ≥0∞) ≤ p.radius :=
      p.le_radius_of_summable_norm (r := r') <| hsum_r.congr fun k ↦ by
        simp [p, Real.norm_of_nonneg measureReal_nonneg]
    exact (ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp hcr')).trans_le hr_rad
  refine ⟨hp_rad, ENNReal.ofReal_pos.mpr (Real.exp_pos _), fun {z} hz ↦ ?_⟩
  have hz_lt : ‖z‖ < Real.exp β⁻¹ := by
    rwa [mem_eball_zero_iff, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)] at hz
  have hz_sum := summable_norm_pow_of_hasExpTail hμ
    (Metric.mem_ball.mpr (by rwa [dist_zero_right]))
  simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using
    hasSum_complexPgf_of_summable_norm hz_sum

/-- Under `HasExpTail (Nat.cast : ℕ → ℝ) K β μ`, `complexPgf μ` is analytic on the open disk
`Metric.ball 0 (Real.exp β⁻¹)`. -/
theorem analyticOnNhd_complexPgf_of_hasExpTail {μ : Measure ℕ} [IsFiniteMeasure μ] {K β : ℝ}
    (hμ : HasExpTail (Nat.cast : ℕ → ℝ) K β μ) :
    AnalyticOnNhd ℂ (complexPgf μ) (Metric.ball 0 (Real.exp β⁻¹)) := by
  refine (hasFPowerSeriesOnBall_complexPgf_of_hasExpTail hμ).analyticOnNhd.mono fun z hz ↦ ?_
  rw [Metric.mem_ball, dist_zero_right] at hz
  rwa [mem_eball_zero_iff, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)]

/-- Under `HasExpTail (Nat.cast : ℕ → ℝ) K β μ`, `complexPgf μ` is analytic at `1`. -/
theorem analyticAt_complexPgf_one_of_hasExpTail {μ : Measure ℕ} [IsFiniteMeasure μ] {K β : ℝ}
    (hμ : HasExpTail (Nat.cast : ℕ → ℝ) K β μ) :
    AnalyticAt ℂ (complexPgf μ) 1 := by
  refine analyticOnNhd_complexPgf_of_hasExpTail hμ 1 ?_
  rw [Metric.mem_ball, dist_zero_right, norm_one, Real.one_lt_exp_iff]
  exact inv_pos.mpr hμ.pos_scale

/-- When `complexPgf μ` is analytic at `1`, its complex derivative at `1` equals the coerced
real expectation `((∫ k : ℕ, (k : ℝ) ∂μ : ℝ) : ℂ)`. -/
theorem deriv_complexPgf_one_eq_integral {μ : Measure ℕ} [IsFiniteMeasure μ]
    (hμ : AnalyticAt ℂ (complexPgf μ) 1) :
    deriv (complexPgf μ) 1 = ((∫ k : ℕ, (k : ℝ) ∂μ : ℝ) : ℂ) := by
  obtain ⟨_, hre, him⟩ := deriv_complexPgf_one hμ
  exact Complex.ext (by simp [hre]) (by simp [him])

/-- Positivity of the first moment `∫ k : ℕ, (k : ℝ) ∂μ` for an integrable finite measure on `ℕ`
satisfying `0 < μ.real (Set.Ici 1)`. -/
theorem integral_natCast_pos {μ : Measure ℕ} [IsFiniteMeasure μ]
    (hint : Integrable (Nat.cast : ℕ → ℝ) μ) (hμ : 0 < μ.real (Set.Ici 1)) :
    0 < ∫ k : ℕ, (k : ℝ) ∂μ := by
  have h1 : μ.real (Set.Ici 1) ≤ ∫ k in Set.Ici 1, (k : ℝ) ∂μ := by
    have hconst : IntegrableOn (fun _ : ℕ ↦ (1 : ℝ)) (Set.Ici 1) μ :=
      integrableOn_const (measure_ne_top μ _)
    have hle := setIntegral_mono_on hconst hint.integrableOn measurableSet_Ici fun k hk ↦ by
      exact_mod_cast (show 1 ≤ k from hk)
    simpa [setIntegral_const] using hle
  have h2 : ∫ k in Set.Ici 1, (k : ℝ) ∂μ ≤ ∫ k : ℕ, (k : ℝ) ∂μ :=
    setIntegral_le_integral hint (ae_of_all _ fun k ↦ Nat.cast_nonneg k)
  linarith

/-- If `complexPgf μ` is analytic at `1` and `0 < μ.real (Set.Ici 1)`, then
`deriv (complexPgf μ) 1 ≠ 0`. -/
theorem deriv_complexPgf_one_ne_zero {μ : Measure ℕ} [IsFiniteMeasure μ]
    (han : AnalyticAt ℂ (complexPgf μ) 1) (hμ : 0 < μ.real (Set.Ici 1)) :
    deriv (complexPgf μ) 1 ≠ 0 := by
  rw [deriv_complexPgf_one_eq_integral han]
  exact Complex.ofReal_ne_zero.mpr (integral_natCast_pos (deriv_complexPgf_one han).1 hμ).ne'

end Combinatorics.Analytic

namespace Complex

/-! ### One-dimensional complex inverse function theorem -/

/-- **One-dimensional complex inverse function theorem**: if `g : ℂ → ℂ` is analytic on an open
set `Ω`, `z ∈ Ω`, and `deriv g z ≠ 0`, then there exist `ρ > 0` (`Metric.ball z ρ ⊆ Ω`), `δ > 0`,
and `f : ℂ → ℂ` analytic on `Metric.ball (g z) δ` providing a local inverse to `g` between
`Metric.ball (g z) δ` and `Metric.ball z ρ`. -/
theorem exists_localInverse_analyticOnNhd {Ω : Set ℂ} {g : ℂ → ℂ} {z : ℂ}
    (hΩ : IsOpen Ω) (hz : z ∈ Ω) (hg : AnalyticOnNhd ℂ g Ω) (hg' : deriv g z ≠ 0) :
    ∃ ρ > 0, ∃ δ > 0, ∃ f : ℂ → ℂ,
      Metric.ball z ρ ⊆ Ω ∧
      AnalyticOnNhd ℂ f (Metric.ball (g z) δ) ∧
      ∀ w ∈ Metric.ball (g z) δ,
        f w ∈ Metric.ball z ρ ∧ g (f w) = w ∧
          ∀ z' ∈ Metric.ball z ρ, g z' = w → z' = f w := by
  let L : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (deriv g z) hg')
  have hL : fderiv ℂ g z = L := by
    ext
    simp [L]
  obtain ⟨Θ, hΘ_coe, hz_src, hsrc_sub, _, hsym_tgt⟩ :=
    (hg z hz).exists_openPartialHomeomorph hL (hΩ.mem_nhds hz)
  obtain ⟨ρ, hρ, hball_src⟩ := Metric.isOpen_iff.mp Θ.open_source z hz_src
  have hopen_pre : IsOpen (Θ.target ∩ Θ.symm ⁻¹' Metric.ball z ρ) :=
    Θ.continuousOn_symm.isOpen_inter_preimage Θ.open_target Metric.isOpen_ball
  have hgz_mem : g z ∈ Θ.target ∩ Θ.symm ⁻¹' Metric.ball z ρ := by
    refine ⟨?_, ?_⟩
    · simpa [hΘ_coe] using Θ.map_source hz_src
    · have hsym : Θ.symm (g z) = z := by rw [← hΘ_coe, Θ.left_inv hz_src]
      rw [Set.mem_preimage, hsym]
      exact Metric.mem_ball_self hρ
  obtain ⟨δ, hδ, hball_tgt⟩ := Metric.isOpen_iff.mp hopen_pre (g z) hgz_mem
  refine ⟨ρ, hρ, δ, hδ, Θ.symm, hball_src.trans hsrc_sub, ?_, ?_⟩
  · exact hsym_tgt.mono (hball_tgt.trans Set.inter_subset_left)
  · intro w hw
    obtain ⟨hw_tgt, hw_ball⟩ := hball_tgt hw
    refine ⟨hw_ball, ?_, fun z' hz' hgz' ↦ ?_⟩
    · simpa [hΘ_coe] using Θ.right_inv hw_tgt
    · have hz'_src : z' ∈ Θ.source := hball_src hz'
      simpa [hΘ_coe, hgz'] using (Θ.left_inv hz'_src).symm

end Complex

namespace Combinatorics.Analytic

/-! ### Non-vacuity and sharpness witnesses -/

/-- The fair geometric probability measure `geometricMeasure ⟨1 / 2, _⟩` on `ℕ` satisfies
`HasExpTail (Nat.cast : ℕ → ℝ) 1 (Real.log 2)⁻¹`. -/
theorem hasExpTail_geometricMeasure_half :
    HasExpTail (Nat.cast : ℕ → ℝ) 1 (Real.log 2)⁻¹
      (ProbabilityTheory.geometricMeasure ⟨1 / 2, by norm_num⟩) := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  let μ : Measure ℕ := ProbabilityTheory.geometricMeasure p
  have hp0 : p ≠ 0 := by intro h; have := congrArg Subtype.val h; norm_num at this
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hgeom_sum : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) =
      1 - (1 / 2 : ℝ) ^ N := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  have hIci_real : ∀ N : ℕ, μ.real (Set.Ici N) = (1 / 2 : ℝ) ^ N := fun N ↦ by
    have hcompl : (Set.Ici N)ᶜ = (Finset.range N : Set ℕ) := by
      ext k; simp
    have hfin_sum : μ.real (Finset.range N : Set ℕ) =
        ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) := by
      have hset : (Finset.range N : Set ℕ) = ⋃ k ∈ Finset.range N, ({k} : Set ℕ) := by
        ext k; simp
      rw [hset]
      have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ) (fun k : ℕ ↦ ({k} : Set ℕ)) :=
        fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
      rw [measureReal_biUnion_finset hdisj (fun k _ ↦ measurableSet_singleton k)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ProbabilityTheory.geometricMeasure_real_singleton hp0 k]
      norm_num [p]
    have hadd := measureReal_add_measureReal_compl (μ := μ) (s := Set.Ici N) measurableSet_Ici
    rw [probReal_univ, hcompl, hfin_sum, hgeom_sum N] at hadd
    linarith
  refine ⟨zero_lt_one, inv_pos.mpr hlog2, fun t ht ↦ ?_⟩
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def]
  refine ENNReal.ofReal_le_ofReal ?_
  have hset : {k : ℕ | t < (k : ℝ)} = Set.Ici (Nat.floor t + 1) := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    exact ⟨fun h ↦ Nat.succ_le_of_lt ((Nat.floor_lt ht.le).mpr h), fun h ↦ by
      have h1 : (Nat.floor t : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h
      linarith [Nat.lt_floor_add_one t]⟩
  rw [hset, hIci_real (Nat.floor t + 1), one_mul]
  have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log two_pos, one_div]
  rw [hhalf, ← Real.exp_natCast_mul]
  refine Real.exp_le_exp.mpr ?_
  have ht_lt : t < ((Nat.floor t + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one t
  rw [mul_neg, div_inv_eq_mul]
  nlinarith [hlog2]

/-- Positive non-vacuity witness on the fair geometric probability measure
`μ = geometricMeasure ⟨1 / 2, _⟩`: `complexPgf μ` is analytic on `Metric.ball 0 2`, strictly
contracts at `1 / 2` (`‖complexPgf μ (1 / 2)‖ < 1`), and has nonzero derivative at `1`. -/
theorem geometricMeasure_half_complexPgf_witness :
    let μ := ProbabilityTheory.geometricMeasure ⟨1 / 2, by norm_num⟩
    0 < μ.real (Set.Ici 1) ∧
      AnalyticOnNhd ℂ (complexPgf μ) (Metric.ball 0 2) ∧
      ‖complexPgf μ (1 / 2)‖ < 1 ∧
      deriv (complexPgf μ) 1 ≠ 0 := by
  intro μ
  have htail := hasExpTail_geometricMeasure_half
  have hIci : 0 < μ.real (Set.Ici 1) := by
    have h0 : μ.real {0} = 1 / 2 := by
      rw [ProbabilityTheory.geometricMeasure_real_singleton (by
        intro h; have := congrArg Subtype.val h; norm_num at this) 0]
      norm_num
    have hcompl : (Set.Ici (1 : ℕ))ᶜ = ({0} : Set ℕ) := by
      ext k; simp
    have hadd := measureReal_add_measureReal_compl (μ := μ) (s := Set.Ici (1 : ℕ))
      measurableSet_Ici
    rw [probReal_univ, hcompl, h0] at hadd
    linarith
  have han : AnalyticOnNhd ℂ (complexPgf μ) (Metric.ball 0 2) := by
    simpa only [inv_inv, Real.exp_log two_pos] using analyticOnNhd_complexPgf_of_hasExpTail htail
  have hlt : ‖complexPgf μ (1 / 2)‖ < 1 :=
    norm_complexPgf_lt_one_of_norm_lt_one hIci (by norm_num)
  have hderiv : deriv (complexPgf μ) 1 ≠ 0 :=
    deriv_complexPgf_one_ne_zero (han 1 (by norm_num [Metric.mem_ball, dist_zero_right])) hIci
  exact ⟨hIci, han, hlt, hderiv⟩

/-- Sharpness counterexample on `Measure.dirac 0`: `complexPgf (Measure.dirac 0) z = 1`
everywhere, showing that `0 < μ.real (Set.Ici 1)` cannot be dropped from either strict contraction
`‖complexPgf μ z‖ < 1` or `deriv (complexPgf μ) 1 ≠ 0`. -/
theorem dirac_zero_complexPgf_sharpness :
    let μ : Measure ℕ := Measure.dirac 0
    μ.real (Set.Ici 1) = 0 ∧
      (∀ z : ℂ, complexPgf μ z = 1) ∧
      ¬ ‖complexPgf μ (1 / 2)‖ < 1 ∧
      deriv (complexPgf μ) 1 = 0 := by
  intro μ
  have hIci : μ.real (Set.Ici 1) = 0 := by
    simp [μ, measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]
  have hconst : ∀ z : ℂ, complexPgf μ z = 1 := fun z ↦ by
    simp [μ]
  have hnot : ¬ ‖complexPgf μ (1 / 2)‖ < 1 := by
    simp [hconst]
  have hderiv : deriv (complexPgf μ) 1 = 0 := by
    rw [show complexPgf μ = fun _ : ℂ ↦ (1 : ℂ) from funext hconst]
    simp
  exact ⟨hIci, hconst, hnot, hderiv⟩

end Combinatorics.Analytic

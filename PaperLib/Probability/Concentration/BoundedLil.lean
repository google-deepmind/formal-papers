module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.Concentration.Bennett
import PaperLib.Probability.Independence.KolmogorovMaximal.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.Sample.Mean

/-!
# Upper Law of the Iterated Logarithm for Bounded Independent Sequences (under standard Lean axioms)

This module develops the (under standard Lean axioms) upper law of the iterated logarithm (LIL) for
uniformly bounded,
centered, mutually independent real random variables and finite-dimensional inner-product random
vectors, using dyadic blocks, Ottaviani's maximal inequality
(`PaperLib.Probability.Independence.KolmogorovMaximal.Basic`), Bennett's exponential
concentration inequality (`PaperLib.Probability.Concentration.Bennett`), and the first
Borel–Cantelli lemma:

1. **Iterated-logarithm rate bounds**: explicit threshold positivity `1 < log (log n)` for
   `n ≥ 16`, eventual `1 ≤ log (log n)`, comparison inequalities between
   `√(n * log (log n)) / n`, `log (log n) / n`, and `(log (log n)) ^ α / n`, and asymptotic
   vanishing rates at `atTop`.
2. **Scalar bounded upper LIL**: sharp `(1 + ε) * √2 * σ * √(n * log (log n))` almost-sure
   eventual bounds (covering `σ = 0` and `b = 0` without positivity restrictions), existential
   `∃ C > 0` upper bounds, variance-free `b`-only specializations, and almost-sure `S_n / n → 0`
   convergence.
3. **Finite-dimensional inner-product uniform linear-form and norm upper LIL**: using
   `stdOrthonormalBasis ℝ E` and coordinatewise scalar LIL bounds over `Fin (Module.finrank ℝ E)`,
   derives almost-sure `∃ C > 0, ∃ N, ∀ n ≥ N, ∀ v : E, |⟪v, S_n⟫| ≤ C * ‖v‖ * √(n * log (log n))`
   and norm bounds `‖S_n‖ ≤ C * √(n * log (log n))`, handling `Module.finrank ℝ E = 0` cleanly.
4. **Nontrivial positive and sharpness witnesses**: an independent Rademacher product witness on
   `ℕ → ℝ` and `EuclideanSpace ℝ (Fin 2)`, together with a non-independent constant-copy
   Rademacher sequence violating `|S_n| ≤ c * √(n * log (log n))` eventually for every `c : ℝ`.

## Main declarations

- `ProbabilityTheory.one_lt_log_log_of_sixteen_le`,
  `ProbabilityTheory.eventually_one_le_log_log`,
  `ProbabilityTheory.log_log_le_rpow_of_one_le`,
  `ProbabilityTheory.sqrt_mul_log_log_div_eq`,
  `ProbabilityTheory.sqrt_mul_log_log_div_le_rpow_div_sqrt`,
  `ProbabilityTheory.sq_sqrt_mul_log_log_div_le_rpow_div`,
  `ProbabilityTheory.tendsto_rpow_log_log_div_rpow_atTop`,
  `ProbabilityTheory.tendsto_sqrt_mul_log_log_div_atTop`,
  `ProbabilityTheory.tendsto_sqrt_mul_log_log_div_sqrt_mul_rpow_atTop`,
  `ProbabilityTheory.eventually_log_log_div_le_mul_rpow_div`: iterated-logarithm rate bounds.
- `ProbabilityTheory.iIndepFun.ae_eventually_abs_sum_range_le_of_abs_le`,
  `ProbabilityTheory.iIndepFun.exists_ae_eventually_abs_sum_range_le_of_abs_le`,
  `ProbabilityTheory.iIndepFun.ae_eventually_abs_sum_range_le_of_abs_le_const`,
  `ProbabilityTheory.iIndepFun.exists_ae_eventually_abs_sum_range_le_of_abs_le_const`,
  `ProbabilityTheory.iIndepFun.ae_tendsto_sum_range_div_atTop_of_abs_le`: scalar bounded upper
  LIL and SLLN corollary.
- `ProbabilityTheory.iIndepFun.ae_eventually_norm_sum_range_le_of_norm_le`,
  `ProbabilityTheory.iIndepFun.exists_ae_eventually_norm_sum_range_le`,
  `ProbabilityTheory.iIndepFun.exists_ae_eventually_abs_inner_sum_range_le`,
  `ProbabilityTheory.iIndepFun.ae_exists_abs_inner_sum_range_le`: finite-dimensional inner-product
  norm and uniform linear-form upper LIL.
- `ProbabilityTheory.exists_nontrivial_bounded_lil_witness`,
  `ProbabilityTheory.not_ae_eventually_abs_sum_range_le_of_const_rademacher`,
  `ProbabilityTheory.exists_nontrivial_bounded_lil_sharpness_witness`: `[Nontrivial]` positive
  and non-independent sharpness witnesses.
-/

public section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace ENNReal

namespace ProbabilityTheory

/-! ### 1. Iterated-logarithm rate bounds and asymptotic comparisons -/

section LilRateComparisons

private lemma three_gt_exp_one : Real.exp 1 < (3 : ℝ) :=
  lt_trans Real.exp_one_lt_d9 (by norm_num)

private lemma one_lt_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 < Real.log x :=
  (Real.lt_log_iff_exp_lt (by linarith)).mpr (three_gt_exp_one.trans_le hx)

private lemma log_log_pos_of_three_le {x : ℝ} (hx : 3 ≤ x) : 0 < Real.log (Real.log x) :=
  Real.log_pos (one_lt_log_of_three_le hx)

private lemma log_log_mono_of_three_le {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    Real.log (Real.log x) ≤ Real.log (Real.log y) :=
  Real.log_le_log (by linarith [one_lt_log_of_three_le hx]) (Real.log_le_log (by linarith) hxy)

private lemma exp_exp_one_lt_sixteen : Real.exp (Real.exp 1) < (16 : ℝ) := by
  have hexp_lt : Real.exp 1 < (49 / 18 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow : (Real.exp (Real.exp 1)) ^ 18 < (16 : ℝ) ^ 18 := by
    calc
      (Real.exp (Real.exp 1)) ^ 18 < (Real.exp (49 / 18 : ℝ)) ^ 18 :=
        pow_lt_pow_left₀ (Real.exp_lt_exp.mpr hexp_lt) (Real.exp_pos _).le (by norm_num)
      _ = Real.exp 49 := by rw [← Real.exp_natCast_mul]; norm_num
      _ = (Real.exp 1) ^ 49 := by rw [← Real.exp_natCast_mul]; norm_num
      _ < (27183 / 10000 : ℝ) ^ 49 :=
        pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num)) (Real.exp_pos _).le
          (by norm_num)
      _ < (16 : ℝ) ^ 18 := by norm_num
  exact (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num)).mp hpow

/-- For every natural number `n ≥ 16`, `1 < Real.log (Real.log (n : ℝ))`. -/
theorem one_lt_log_log_of_sixteen_le {n : ℕ} (hn : 16 ≤ n) :
    1 < Real.log (Real.log (n : ℝ)) := by
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp : Real.exp 1 < Real.log (n : ℝ) :=
    (Real.lt_log_iff_exp_lt (by linarith)).mpr (exp_exp_one_lt_sixteen.trans_le hn16)
  exact (Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos (1 : ℝ)])).mpr hexp

/-- Eventually along `Filter.atTop`, `1 ≤ Real.log (Real.log (n : ℝ))`. -/
theorem eventually_one_le_log_log : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) :=
  (eventually_ge_atTop 16).mono fun _ hn ↦ (one_lt_log_log_of_sixteen_le hn).le

/-- Whenever `1 ≤ Real.log (Real.log x)` and `1 ≤ α`,
`Real.log (Real.log x) ≤ Real.log (Real.log x) ^ α`. -/
theorem log_log_le_rpow_of_one_le {x α : ℝ} (hx : 1 ≤ Real.log (Real.log x)) (hα : 1 ≤ α) :
    Real.log (Real.log x) ≤ Real.log (Real.log x) ^ α := by
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx hα

/-- For `n ≥ 3`, `Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ)` equals
`Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ))`. -/
theorem sqrt_mul_log_log_div_eq {n : ℕ} (hn : 3 ≤ n) :
    Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ) =
      Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hll_nn : 0 ≤ Real.log (Real.log (n : ℝ)) :=
    (log_log_pos_of_three_le (by exact_mod_cast hn)).le
  rw [Real.sqrt_mul hn_pos.le, Real.sqrt_div hll_nn, div_eq_div_iff hn_pos.ne'
    (Real.sqrt_pos.mpr hn_pos).ne', mul_right_comm, Real.mul_self_sqrt hn_pos.le, mul_comm]

/-- For `n ≥ 16` and `1 / 2 ≤ α`,
`Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ) ≤
  Real.log (Real.log (n : ℝ)) ^ α / Real.sqrt (n : ℝ)`. -/
theorem sqrt_mul_log_log_div_le_rpow_div_sqrt {n : ℕ} {α : ℝ} (hn : 16 ≤ n) (hα : 1 / 2 ≤ α) :
    Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ) ≤
      Real.log (Real.log (n : ℝ)) ^ α / Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hll_ge : (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := (one_lt_log_log_of_sixteen_le hn).le
  rw [sqrt_mul_log_log_div_eq (by omega), Real.sqrt_div (by linarith), Real.sqrt_eq_rpow]
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hll_ge hα)
    (Real.sqrt_nonneg _)

/-- For `n ≥ 16` and `1 ≤ α`,
`(Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ)) ^ 2 ≤
  Real.log (Real.log (n : ℝ)) ^ α / (n : ℝ)`. -/
theorem sq_sqrt_mul_log_log_div_le_rpow_div {n : ℕ} {α : ℝ} (hn : 16 ≤ n) (hα : 1 ≤ α) :
    (Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ)) ^ 2 ≤
      Real.log (Real.log (n : ℝ)) ^ α / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hll_ge : (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := (one_lt_log_log_of_sixteen_le hn).le
  rw [sqrt_mul_log_log_div_eq (by omega), Real.sq_sqrt (div_nonneg (by linarith) hn_pos.le)]
  exact div_le_div_of_nonneg_right (log_log_le_rpow_of_one_le hll_ge hα) hn_pos.le

/-- For every exponent `α : ℝ` and every `s > 0`,
`Real.log (Real.log (n : ℝ)) ^ α / (n : ℝ) ^ s → 0` as `n → ∞`. -/
theorem tendsto_rpow_log_log_div_rpow_atTop (α : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) ^ α / (n : ℝ) ^ s) atTop (𝓝 0) := by
  set α' : ℝ := max α 0
  have h_log : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) ^ α' / (n : ℝ) ^ s) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop α' hs).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' ?_ ?_ h_log
  · filter_upwards [eventually_one_le_log_log] with n hn
    exact div_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  · filter_upwards [eventually_ge_atTop 16] with n hn
    have hll : (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := (one_lt_log_log_of_sixteen_le hn).le
    have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one
      (one_lt_log_of_three_le (by exact_mod_cast (by omega : 3 ≤ n))).le
    have hll_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
      (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)
    have hrpow : Real.log (Real.log (n : ℝ)) ^ α ≤ Real.log (n : ℝ) ^ α' :=
      (Real.rpow_le_rpow_of_exponent_le hll (le_max_left α 0)).trans
        (Real.rpow_le_rpow (by linarith) hll_le (le_max_right α 0))
    exact div_le_div_of_nonneg_right hrpow (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- `Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ) → 0` as `n → ∞`. -/
theorem tendsto_sqrt_mul_log_log_div_atTop :
    Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)))
      atTop (𝓝 (Real.sqrt 0)) := by
    refine Real.continuous_sqrt.continuousAt.tendsto.comp ?_
    simpa using tendsto_rpow_log_log_div_rpow_atTop 1 zero_lt_one
  rw [Real.sqrt_zero] at hlim
  exact hlim.congr' ((eventually_ge_atTop 3).mono fun _ hn ↦ (sqrt_mul_log_log_div_eq hn).symm)

/-- For every `α > 1 / 2`,
`Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) /
  (Real.sqrt (n : ℝ) * Real.log (Real.log (n : ℝ)) ^ α) → 0` as `n → ∞`. -/
theorem tendsto_sqrt_mul_log_log_div_sqrt_mul_rpow_atTop {α : ℝ} (hα : 1 / 2 < α) :
    Tendsto (fun n : ℕ ↦
      Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) /
        (Real.sqrt (n : ℝ) * Real.log (Real.log (n : ℝ)) ^ α)) atTop (𝓝 0) := by
  have hll_top : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) ^ (1 / 2 - α)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by linarith : 0 < α - 1 / 2)).comp hll_top).congr fun n ↦ by
      simp only [Function.comp_apply, neg_sub]
  refine hlim.congr' ((eventually_ge_atTop 16).mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := lt_trans zero_lt_one
    (one_lt_log_log_of_sixteen_le hn)
  dsimp only
  rw [Real.sqrt_mul hn_pos.le, mul_div_mul_left _ _ (Real.sqrt_pos.mpr hn_pos).ne',
    Real.sqrt_eq_rpow, ← Real.rpow_sub hll_pos]

/-- For every `α > 1` and `c > 0`, eventually along `Filter.atTop`,
`Real.log (Real.log (n : ℝ)) / (n : ℝ) ≤ c * (Real.log (Real.log (n : ℝ)) ^ α / (n : ℝ))`. -/
theorem eventually_log_log_div_le_mul_rpow_div {α c : ℝ} (hα : 1 < α) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      Real.log (Real.log (n : ℝ)) / (n : ℝ) ≤
        c * (Real.log (Real.log (n : ℝ)) ^ α / (n : ℝ)) := by
  have hll_top : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hrpow : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) ^ (α - 1)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < α - 1)).comp hll_top
  filter_upwards [eventually_ge_atTop 16, hrpow.eventually_ge_atTop (1 / c)] with n hn hge
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := lt_trans zero_lt_one
    (one_lt_log_log_of_sixteen_le hn)
  have h_mul : Real.log (Real.log (n : ℝ)) ≤ c * Real.log (Real.log (n : ℝ)) ^ α := by
    have hc1 : 1 ≤ c * Real.log (Real.log (n : ℝ)) ^ (α - 1) := by
      calc
        (1 : ℝ) = c * (1 / c) := by field_simp
        _ ≤ c * Real.log (Real.log (n : ℝ)) ^ (α - 1) := mul_le_mul_of_nonneg_left hge hc.le
    calc
      Real.log (Real.log (n : ℝ))
        = Real.log (Real.log (n : ℝ)) * 1 := (mul_one _).symm
      _ ≤ Real.log (Real.log (n : ℝ)) * (c * Real.log (Real.log (n : ℝ)) ^ (α - 1)) :=
          mul_le_mul_of_nonneg_left hc1 hll_pos.le
      _ = c * (Real.log (Real.log (n : ℝ)) ^ (1 : ℝ) *
            Real.log (Real.log (n : ℝ)) ^ (α - 1)) := by
          rw [Real.rpow_one]; ring
      _ = c * Real.log (Real.log (n : ℝ)) ^ α := by
          rw [← Real.rpow_add hll_pos]; ring_nf
  calc
    Real.log (Real.log (n : ℝ)) / (n : ℝ)
      ≤ (c * Real.log (Real.log (n : ℝ)) ^ α) / (n : ℝ) :=
        div_le_div_of_nonneg_right h_mul hn_pos.le
    _ = c * (Real.log (Real.log (n : ℝ)) ^ α / (n : ℝ)) := by ring

end LilRateComparisons

/-! ### 2. Scalar bounded upper law of the iterated logarithm -/

section ScalarBoundedUpperLil

private lemma ae_nonneg_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {b : ℝ} (hb : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ b) :
    0 ≤ b := by
  obtain ⟨ω₀, hω₀⟩ := (hb 0).exists
  exact (abs_nonneg _).trans hω₀

private lemma memLp_of_aemeasurable_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ) {b : ℝ} (hb : ∀ᵐ ω ∂μ, |X ω| ≤ b) :
    MemLp X 2 μ :=
  MemLp.of_bound (hX.measurable_mk.aestronglyMeasurable.congr hX.ae_eq_mk.symm) b
    (by simpa [Real.norm_eq_abs] using hb)

private lemma ae_sum_range_eq_zero_of_ae_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (h0 : ∀ i, ∀ᵐ ω ∂μ, X i ω = 0) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, ∑ i ∈ Finset.range n, X i ω = 0 := by
  filter_upwards [ae_all_iff.mpr h0] with ω hω n
  exact Finset.sum_eq_zero fun i _ ↦ hω i

private lemma measureReal_abs_sum_Ico_ge_le_quarter {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) {b σ : ℝ} (hb : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ b)
    (hvar : ∀ i, ∫ ω, X i ω ^ 2 ∂μ ≤ σ ^ 2) (hσ : 0 < σ) {j N : ℕ} (hN : 1 ≤ N)
    (hj : j ≤ N) :
    μ.real {ω | 2 * σ * Real.sqrt (N : ℝ) ≤ ‖∑ i ∈ Finset.Ico j N, X i ω‖} ≤ 1 / 4 := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let s : Finset ℕ := Finset.Ico j N
  let Y : Ω → ℝ := fun ω ↦ ∑ i ∈ s, X i ω
  have hmem : ∀ i, MemLp (X i) 2 μ := fun i ↦ memLp_of_aemeasurable_abs_le (hX i) (hb i)
  have hY_sq : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_finsetSum s fun i _ ↦ hmem i).integrable_sq
  have h_ortho : ∫ ω, ‖Y ω‖ ^ 2 ∂μ = ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂μ :=
    TauCeti.integral_norm_sum_sq_of_pairwise_indepFun (fun i _ ↦ hmem i)
      (fun i _ ↦ hmean i) (fun i _ k _ hik ↦ hind.indepFun hik)
  have h_sum_le : ∫ ω, ‖Y ω‖ ^ 2 ∂μ ≤ (N : ℝ) * σ ^ 2 := by
    rw [h_ortho]
    calc
      ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂μ = ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ := by
        simp only [Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ _i ∈ s, σ ^ 2 := Finset.sum_le_sum fun i _ ↦ hvar i
      _ = (s.card : ℝ) * σ ^ 2 := by simp
      _ ≤ (N : ℝ) * σ ^ 2 := by
        gcongr
        exact_mod_cast (show s.card ≤ N by rw [Nat.card_Ico]; omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let α : ℝ := 2 * σ * Real.sqrt (N : ℝ)
  have hα : 0 < α := by positivity
  have hα_sq : α ^ 2 = 4 * (N : ℝ) * σ ^ 2 := by
    dsimp only [α]
    rw [mul_pow, mul_pow, Real.sq_sqrt hN_pos.le]
    ring
  have h_meas := TauCeti.meas_ge_le_integral_sq_div_sq (Y := fun ω ↦ ‖Y ω‖) hY_sq hα
  have h_real : μ.real {ω | α ≤ ‖Y ω‖} ≤ (∫ ω, ‖Y ω‖ ^ 2 ∂μ) / α ^ 2 := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal (div_nonneg (integral_nonneg fun _ ↦
      sq_nonneg _) (sq_pos_of_pos hα).le)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h_meas
  calc
    μ.real {ω | α ≤ ‖Y ω‖} ≤ (∫ ω, ‖Y ω‖ ^ 2 ∂μ) / α ^ 2 := h_real
    _ ≤ ((N : ℝ) * σ ^ 2) / (4 * (N : ℝ) * σ ^ 2) := by
      rw [hα_sq]
      exact div_le_div_of_nonneg_right h_sum_le (by positivity)
    _ = 1 / 4 := by
      field_simp [hN_pos.ne', hσ.ne']

private lemma measureReal_abs_sum_range_ge_le_bernstein {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) {b σ : ℝ} (hb : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ b)
    (hb_pos : 0 < b) (hvar : ∀ i, ∫ ω, X i ω ^ 2 ∂μ ≤ σ ^ 2) (N : ℕ) {β : ℝ} (hβ : 0 < β) :
    μ.real {ω | β ≤ |∑ i ∈ Finset.range N, X i ω|} ≤
      2 * Real.exp (-β ^ 2 / (2 * ((N : ℝ) * σ ^ 2 + b * β / 3))) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let s : Finset ℕ := Finset.range N
  let v : ℝ := ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ
  have hv_nn : 0 ≤ v := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  rcases hv_nn.eq_or_lt with hv0 | hv_pos
  · have hzero : ∀ᵐ ω ∂μ, ∑ i ∈ s, X i ω = 0 :=
      ((TauCeti.sum_integral_sq_eq_zero_iff
        (fun i _ ↦ (memLp_of_aemeasurable_abs_le (hX i) (hb i)).integrable_sq)).mp
          hv0.symm).mono fun _ hω ↦ Finset.sum_eq_zero hω
    have hnull : μ.real {ω | β ≤ |∑ i ∈ s, X i ω|} = 0 := by
      rw [measureReal_eq_zero_iff]
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hzero)
      intro h_eq
      rw [Set.mem_ofPred_eq] at hω
      rw [h_eq, abs_zero] at hω
      linarith
    rw [hnull]
    positivity
  · have hv_le : v ≤ (N : ℝ) * σ ^ 2 := by
      calc
        v ≤ ∑ _i ∈ s, σ ^ 2 := Finset.sum_le_sum fun i _ ↦ hvar i
        _ = (N : ℝ) * σ ^ 2 := by simp [s]
    have h_bennett := (hind.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate (s := s)
      (fun i _ ↦ hX i) (fun i _ ↦ hmean i) (fun i _ ↦ hb i) hb_pos hv_pos hβ.le).trans
      (mul_le_mul_of_nonneg_left
        (exp_neg_bennettRate_le_exp_neg_bernstein hb_pos hv_pos hβ.le) (by norm_num))
    refine h_bennett.trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hden1 : 0 < 2 * (v + b * β / 3) := by positivity
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg β) hden1 (by linarith)

namespace iIndepFun

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Scalar upper law of the iterated logarithm for bounded independent sequences**: if
`(X i)` are mutually independent, almost-everywhere measurable, centered real random variables
satisfying `|X i| ≤ b` a.e. and `∫ (X i)^2 ≤ σ^2` (`0 ≤ σ`), then for every `ε > 0`, almost
surely eventually `|∑ i ∈ Finset.range n, X i ω| ≤ √2 * σ * (1 + ε) * √(n * log (log n))`. -/
theorem ae_eventually_abs_sum_range_le_of_abs_le {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) {b σ ε : ℝ} (hb : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ b)
    (hvar : ∀ i, ∫ ω, X i ω ^ 2 ∂μ ≤ σ ^ 2) (hσ : 0 ≤ σ) (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      |∑ i ∈ Finset.range n, X i ω| ≤
        Real.sqrt 2 * σ * (1 + ε) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have hb_nn : 0 ≤ b := ae_nonneg_of_abs_le hb
  by_cases hσ0 : σ = 0
  · subst hσ0
    have h0 : ∀ i, ∀ᵐ ω ∂μ, X i ω = 0 := fun i ↦ by
      have hsq : ∫ ω, X i ω ^ 2 ∂μ = 0 :=
        le_antisymm (by simpa using hvar i) (integral_nonneg fun _ ↦ sq_nonneg _)
      have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
        (memLp_of_aemeasurable_abs_le (hX i) (hb i)).integrable_sq).1 hsq
      filter_upwards [hae] with ω hω
      simpa using hω
    filter_upwards [ae_sum_range_eq_zero_of_ae_eq_zero h0] with ω hω
    exact Eventually.of_forall fun n ↦ by simp [hω n]
  by_cases hb0 : b = 0
  · subst hb0
    have h0 : ∀ i, ∀ᵐ ω ∂μ, X i ω = 0 := fun i ↦ by
      filter_upwards [hb i] with ω hω
      exact abs_nonpos_iff.mp hω
    filter_upwards [ae_sum_range_eq_zero_of_ae_eq_zero h0] with ω hω
    refine Eventually.of_forall fun n ↦ ?_
    rw [hω n, abs_zero]
    positivity
  have hσ_pos : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hσ0)
  have hb_pos : 0 < b := lt_of_le_of_ne hb_nn (Ne.symm hb0)
  let δ : ℝ := min (ε / 10) (1 / 10)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_tenth : δ ≤ 1 / 10 := min_le_right _ _
  have hδ_le_eps : δ ≤ ε / 10 := min_le_left _ _
  let r : ℝ := 1 + δ
  have hr : 1 < r := by linarith
  have hlog_r_pos : 0 < Real.log r := Real.log_pos hr
  let nSeq : ℕ → ℕ := fun k ↦ Nat.ceil (r ^ k)
  have hn_mono : Monotone nSeq := fun _ _ hkl ↦
    Nat.ceil_mono (pow_le_pow_right₀ hr.le hkl)
  have hn_pos : ∀ k, 1 ≤ nSeq k := fun k ↦
    Nat.ceil_pos.mpr (pow_pos (by linarith) k)
  have hn_cast_top : Tendsto (fun k ↦ (nSeq k : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_ceil (r ^ k)) (tendsto_pow_atTop_atTop_of_one_lt hr)
  have hn_top : Tendsto nSeq atTop atTop := tendsto_natCast_atTop_iff.mp hn_cast_top
  let α : ℕ → ℝ := fun k ↦ 2 * σ * Real.sqrt (nSeq k : ℝ)
  let β : ℕ → ℝ := fun k ↦
    (1 + δ) * Real.sqrt 2 * σ * Real.sqrt ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ)))
  let E : ℕ → Set Ω := fun k ↦
    {ω : Ω | ∃ j ≤ nSeq k, α k + β k ≤ |∑ i ∈ Finset.range j, X i ω|}
  have h_pow_top : Tendsto (fun k : ℕ ↦ r ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hr
  have h_ll_top : Tendsto (fun k : ℕ ↦ Real.log (Real.log (nSeq k : ℝ))) atTop atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp hn_cast_top
  have h_ll_prev_top : Tendsto (fun k : ℕ ↦ Real.log (Real.log (nSeq (k - 1) : ℝ)))
      atTop atTop :=
    h_ll_top.comp (tendsto_sub_atTop_nat 1)
  have h_ll_div : Tendsto (fun k : ℕ ↦
      Real.log (Real.log (nSeq k : ℝ)) / (nSeq k : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_log_log_div_rpow_atTop 1 zero_lt_one).comp hn_top |>.congr fun k ↦ by
      simp
  let thresh : ℝ := (9 * δ ^ 2 * σ ^ 2) / (2 * b ^ 2 * (1 + δ) ^ 2 + 1)
  have hthresh_pos : 0 < thresh := by positivity
  have h_ev : ∀ᶠ k : ℕ in atTop,
      3 ≤ k ∧ 16 ≤ nSeq (k - 1) ∧ 16 ≤ nSeq k ∧
      1 ≤ δ * r ^ k ∧
      Real.log 2 / δ ≤ Real.log (Real.log (nSeq (k - 1) : ℝ)) ∧
      2 / δ ^ 2 ≤ Real.log (Real.log (nSeq k : ℝ)) ∧
      Real.log (Real.log (nSeq k : ℝ)) / (nSeq k : ℝ) ≤ thresh := by
    refine (eventually_ge_atTop 3).and <|
      ((hn_top.comp (tendsto_sub_atTop_nat 1)).eventually_ge_atTop 16).and <|
      (hn_top.eventually_ge_atTop 16).and <|
      ((h_pow_top.const_mul_atTop hδ_pos).eventually_ge_atTop 1).and <|
      (h_ll_prev_top.eventually_ge_atTop (Real.log 2 / δ)).and <|
      (h_ll_top.eventually_ge_atTop (2 / δ ^ 2)).and
      (h_ll_div.eventually (Iic_mem_nhds hthresh_pos))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp h_ev
  have h_E_le : ∀ k ≥ K₀,
      μ.real (E k) ≤ (8 / 3 : ℝ) * (Real.log r) ^ (-(1 + δ)) * (k : ℝ) ^ (-(1 + δ)) := by
    intro k hk
    obtain ⟨hk3, _, hnk16, _, _, h_ll_α, h_ll_thresh⟩ := hK₀ k hk
    have hnk_pos : (0 : ℝ) < (nSeq k : ℝ) := Nat.cast_pos.mpr (hn_pos k)
    have hll_pos : 0 < Real.log (Real.log (nSeq k : ℝ)) :=
      lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hnk16)
    have hβ_pos : 0 < β k := by dsimp only [β]; positivity
    have h_ott : (1 - (1 / 4 : ℝ)) * μ.real (E k) ≤
        μ.real {ω | β k ≤ |∑ i ∈ Finset.range (nSeq k), X i ω|} := by
      simpa only [E, Real.norm_eq_abs] using
        measureReal_exists_add_le_norm_sum_range_le_of_tail_le hX hind (nSeq k)
          (α := α k) (β := β k) (c := 1 / 4) fun j hj ↦
            measureReal_abs_sum_Ico_ge_le_quarter hX hind hmean hb hvar hσ_pos (hn_pos k) hj
    have h_ott' : μ.real (E k) ≤
        (4 / 3 : ℝ) * μ.real {ω | β k ≤ |∑ i ∈ Finset.range (nSeq k), X i ω|} := by
      linarith
    have h_bern := measureReal_abs_sum_range_ge_le_bernstein hX hind hmean hb hb_pos hvar
      (nSeq k) hβ_pos
    have h_bβ : b * β k / 3 ≤ δ * ((nSeq k : ℝ) * σ ^ 2) := by
      have h_sq_le : (b * β k) ^ 2 ≤ (3 * δ * (nSeq k : ℝ) * σ ^ 2) ^ 2 := by
        have h_eq : (b * β k) ^ 2 =
            2 * b ^ 2 * (1 + δ) ^ 2 * σ ^ 2 * (nSeq k : ℝ) *
              Real.log (Real.log (nSeq k : ℝ)) := by
          dsimp only [β]
          rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
            Real.sq_sqrt (mul_nonneg hnk_pos.le hll_pos.le)]
          ring
        have h_mul_thresh :
            (2 * b ^ 2 * (1 + δ) ^ 2 + 1) * (Real.log (Real.log (nSeq k : ℝ)) / (nSeq k : ℝ)) ≤
              9 * δ ^ 2 * σ ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left h_ll_thresh
            (by positivity : 0 ≤ 2 * b ^ 2 * (1 + δ) ^ 2 + 1)
          have hden : (2 * b ^ 2 * (1 + δ) ^ 2 + 1) * thresh = 9 * δ ^ 2 * σ ^ 2 := by
            dsimp only [thresh]
            field_simp
          linarith
        have h_le2 : 2 * b ^ 2 * (1 + δ) ^ 2 * (Real.log (Real.log (nSeq k : ℝ)) / (nSeq k : ℝ)) ≤
            9 * δ ^ 2 * σ ^ 2 := by
          have h_nn : 0 ≤ Real.log (Real.log (nSeq k : ℝ)) / (nSeq k : ℝ) :=
            div_nonneg hll_pos.le hnk_pos.le
          nlinarith
        calc
          (b * β k) ^ 2
            = (nSeq k : ℝ) ^ 2 * σ ^ 2 *
                (2 * b ^ 2 * (1 + δ) ^ 2 * (Real.log (Real.log (nSeq k : ℝ)) / (nSeq k : ℝ))) := by
                rw [h_eq]; field_simp [hnk_pos.ne']
          _ ≤ (nSeq k : ℝ) ^ 2 * σ ^ 2 * (9 * δ ^ 2 * σ ^ 2) :=
              mul_le_mul_of_nonneg_left h_le2 (by positivity)
          _ = (3 * δ * (nSeq k : ℝ) * σ ^ 2) ^ 2 := by ring
      have h_abs := le_of_sq_le_sq h_sq_le (by positivity)
      linarith
    have h_exp_arg : (1 + δ) * Real.log (Real.log (nSeq k : ℝ)) ≤
        β k ^ 2 / (2 * ((nSeq k : ℝ) * σ ^ 2 + b * β k / 3)) := by
      have h_β_sq : β k ^ 2 =
          (1 + δ) ^ 2 * 2 * σ ^ 2 * (nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ)) := by
        dsimp only [β]
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
          Real.sq_sqrt (mul_nonneg hnk_pos.le hll_pos.le)]
        ring
      have h_den_le : 2 * ((nSeq k : ℝ) * σ ^ 2 + b * β k / 3) ≤
          2 * (1 + δ) * (nSeq k : ℝ) * σ ^ 2 := by linarith
      have h_den_pos : 0 < 2 * ((nSeq k : ℝ) * σ ^ 2 + b * β k / 3) := by positivity
      calc
        (1 + δ) * Real.log (Real.log (nSeq k : ℝ))
          = β k ^ 2 / (2 * (1 + δ) * (nSeq k : ℝ) * σ ^ 2) := by
              rw [h_β_sq]; field_simp [hnk_pos.ne', hσ_pos.ne']
        _ ≤ β k ^ 2 / (2 * ((nSeq k : ℝ) * σ ^ 2 + b * β k / 3)) :=
            div_le_div_of_nonneg_left (sq_nonneg _) h_den_pos h_den_le
    have h_exp_le :
        Real.exp (-β k ^ 2 / (2 * ((nSeq k : ℝ) * σ ^ 2 + b * β k / 3))) ≤
          (Real.log r) ^ (-(1 + δ)) * (k : ℝ) ^ (-(1 + δ)) := by
      have h_neg : -β k ^ 2 / (2 * ((nSeq k : ℝ) * σ ^ 2 + b * β k / 3)) ≤
          -(1 + δ) * Real.log (Real.log (nSeq k : ℝ)) := by
        rw [neg_div, neg_mul, neg_le_neg_iff]
        exact h_exp_arg
      have h_log_nk : (k : ℝ) * Real.log r ≤ Real.log (nSeq k : ℝ) := by
        calc
          (k : ℝ) * Real.log r = Real.log (r ^ k) := (Real.log_pow r k).symm
          _ ≤ Real.log (nSeq k : ℝ) :=
            Real.log_le_log (pow_pos (by linarith) k) (Nat.le_ceil _)
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      calc
        Real.exp (-β k ^ 2 / (2 * ((nSeq k : ℝ) * σ ^ 2 + b * β k / 3)))
          ≤ Real.exp (-(1 + δ) * Real.log (Real.log (nSeq k : ℝ))) := Real.exp_le_exp.mpr h_neg
        _ = (Real.log (nSeq k : ℝ)) ^ (-(1 + δ)) := by
            rw [Real.rpow_def_of_pos (lt_trans zero_lt_one
              (one_lt_log_of_three_le (by exact_mod_cast (by omega : 3 ≤ nSeq k))))]
            congr 1; ring
        _ ≤ ((k : ℝ) * Real.log r) ^ (-(1 + δ)) :=
            Real.rpow_le_rpow_of_nonpos (mul_pos hk_pos hlog_r_pos) h_log_nk (by linarith)
        _ = (Real.log r) ^ (-(1 + δ)) * (k : ℝ) ^ (-(1 + δ)) := by
            rw [Real.mul_rpow hk_pos.le hlog_r_pos.le, mul_comm]
    calc
      μ.real (E k) ≤ (4 / 3 : ℝ) * μ.real {ω | β k ≤ |∑ i ∈ Finset.range (nSeq k), X i ω|} :=
          h_ott'
      _ ≤ (4 / 3 : ℝ) * (2 * Real.exp (-β k ^ 2 / (2 * ((nSeq k : ℝ) * σ ^ 2 + b * β k / 3)))) :=
          mul_le_mul_of_nonneg_left h_bern (by norm_num)
      _ ≤ (4 / 3 : ℝ) * (2 * ((Real.log r) ^ (-(1 + δ)) * (k : ℝ) ^ (-(1 + δ)))) := by
          gcongr
      _ = (8 / 3 : ℝ) * (Real.log r) ^ (-(1 + δ)) * (k : ℝ) ^ (-(1 + δ)) := by ring
  have h_sum_E : Summable (fun k ↦ μ.real (E k)) := by
    have h_p : Summable (fun k : ℕ ↦
        (8 / 3 : ℝ) * (Real.log r) ^ (-(1 + δ)) * ((k + K₀ : ℕ) : ℝ) ^ (-(1 + δ))) := by
      have hp := ((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + δ)).comp_injective
        (add_left_injective K₀)).mul_left ((8 / 3 : ℝ) * (Real.log r) ^ (-(1 + δ)))
      refine hp.congr fun k ↦ ?_
      simp only [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg (k + K₀))]
    refine (summable_nat_add_iff K₀).mp (Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun k ↦ h_E_le (k + K₀) (Nat.le_add_left K₀ k)) h_p)
  have h_ae_notMem : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ω ∉ E k := by
    have h_eq : (fun k ↦ ENNReal.ofReal (μ.real (E k))) = fun k ↦ μ (E k) :=
      funext fun k ↦ ofReal_measureReal
    have h_ne_top : (∑' k, μ (E k)) ≠ ∞ := by
      simpa only [h_eq] using h_sum_E.tsum_ofReal_ne_top
    exact ae_eventually_notMem h_ne_top
  filter_upwards [h_ae_notMem] with ω hω
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hω
  let K : ℕ := max K₀ K₁
  rw [eventually_atTop]
  refine ⟨nSeq K + 1, fun n hn ↦ ?_⟩
  have hex : ∃ k : ℕ, n ≤ nSeq k := by
    obtain ⟨k, hk⟩ := eventually_atTop.mp (hn_top.eventually_ge_atTop n)
    exact ⟨k, hk k le_rfl⟩
  classical
  let k : ℕ := Nat.find hex
  have hk_spec : n ≤ nSeq k := Nat.find_spec hex
  have hk_gt : K < k := by
    by_contra hle
    have h_le : k ≤ K := not_lt.mp hle
    have := hk_spec.trans (hn_mono h_le)
    omega
  have hk_ge_K₀ : K₀ ≤ k := (le_max_left K₀ K₁).trans hk_gt.le
  have hk_ge_K₁ : K₁ ≤ k := (le_max_right K₀ K₁).trans hk_gt.le
  have hk_pred_ge : nSeq (k - 1) < n := by
    have hmin := Nat.find_min hex (show k - 1 < k by omega)
    exact lt_of_not_ge hmin
  have h_not_in := hK₁ k hk_ge_K₁
  simp only [E, Set.mem_ofPred_eq, not_exists, not_and, not_le] at h_not_in
  have h_lt : |∑ i ∈ Finset.range n, X i ω| < α k + β k := h_not_in n hk_spec
  obtain ⟨hk3, hnprev16, hnk16, h_dr, h_ll_log2, h_ll_α, _⟩ := hK₀ k hk_ge_K₀
  have hnk_pos : (0 : ℝ) < (nSeq k : ℝ) := Nat.cast_pos.mpr (hn_pos k)
  have hnprev_pos : (0 : ℝ) < (nSeq (k - 1) : ℝ) := Nat.cast_pos.mpr (hn_pos (k - 1))
  have hll_k_pos : 0 < Real.log (Real.log (nSeq k : ℝ)) :=
    lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hnk16)
  have hll_prev_pos : 0 < Real.log (Real.log (nSeq (k - 1) : ℝ)) :=
    lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hnprev16)
  have h_α_le : α k ≤
      δ * Real.sqrt 2 * σ * Real.sqrt ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ))) := by
    have hsq : α k ^ 2 ≤
        (δ * Real.sqrt 2 * σ *
          Real.sqrt ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ)))) ^ 2 := by
      have h2_le : 2 ≤ δ ^ 2 * Real.log (Real.log (nSeq k : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left h_ll_α (sq_nonneg δ)
        rwa [mul_div_cancel₀ _ (sq_pos_of_pos hδ_pos).ne'] at h1
      calc
        α k ^ 2 = 4 * σ ^ 2 * (nSeq k : ℝ) := by
          dsimp only [α]; rw [mul_pow, mul_pow, Real.sq_sqrt hnk_pos.le]; ring
        _ = 2 * σ ^ 2 * (nSeq k : ℝ) * 2 := by ring
        _ ≤ 2 * σ ^ 2 * (nSeq k : ℝ) * (δ ^ 2 * Real.log (Real.log (nSeq k : ℝ))) :=
            mul_le_mul_of_nonneg_left h2_le (by positivity)
        _ = (δ * Real.sqrt 2 * σ *
              Real.sqrt ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ)))) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
              Real.sq_sqrt (mul_nonneg hnk_pos.le hll_k_pos.le)]
            ring
    exact le_of_sq_le_sq hsq (by positivity)
  have hnk_le_r2 : (nSeq k : ℝ) ≤ r ^ 2 * (nSeq (k - 1) : ℝ) := by
    have hnk_lt : (nSeq k : ℝ) < r ^ k + 1 := Nat.ceil_lt_add_one (by positivity)
    have hnk_le_rk1 : (nSeq k : ℝ) ≤ r ^ (k + 1) := by
      have hdiff : r ^ (k + 1) = r ^ k + δ * r ^ k := by rw [pow_succ]; dsimp only [r]; ring
      linarith
    have hprev_ge : r ^ (k - 1) ≤ (nSeq (k - 1) : ℝ) := Nat.le_ceil _
    calc
      (nSeq k : ℝ) ≤ r ^ (k + 1) := hnk_le_rk1
      _ = r ^ 2 * r ^ (k - 1) := by
        rw [← pow_add, show 2 + (k - 1) = k + 1 by omega]
      _ ≤ r ^ 2 * (nSeq (k - 1) : ℝ) := mul_le_mul_of_nonneg_left hprev_ge (by positivity)
  have hll_le : Real.log (Real.log (nSeq k : ℝ)) ≤ r * Real.log (Real.log (nSeq (k - 1) : ℝ)) := by
    have hnk_le_rk1 : (nSeq k : ℝ) ≤ r ^ (k + 1) := by
      have hnk_lt : (nSeq k : ℝ) < r ^ k + 1 := Nat.ceil_lt_add_one (by positivity)
      have hdiff : r ^ (k + 1) = r ^ k + δ * r ^ k := by rw [pow_succ]; dsimp only [r]; ring
      linarith
    have h_log_le : Real.log (nSeq k : ℝ) ≤ 2 * Real.log (nSeq (k - 1) : ℝ) := by
      have hk_nat : (k + 1 : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by
        have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hk_cast]
        have hk3r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
        linarith
      calc
        Real.log (nSeq k : ℝ) ≤ Real.log (r ^ (k + 1)) :=
          Real.log_le_log hnk_pos hnk_le_rk1
        _ = (k + 1 : ℝ) * Real.log r := by rw [Real.log_pow]; push_cast; ring
        _ ≤ 2 * ((k - 1 : ℕ) : ℝ) * Real.log r :=
          mul_le_mul_of_nonneg_right hk_nat hlog_r_pos.le
        _ = 2 * Real.log (r ^ (k - 1)) := by rw [Real.log_pow]; ring
        _ ≤ 2 * Real.log (nSeq (k - 1) : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (Nat.le_ceil _))
            (by norm_num)
    have h_log_prev_pos : 0 < Real.log (nSeq (k - 1) : ℝ) :=
      lt_trans zero_lt_one
        (one_lt_log_of_three_le (by exact_mod_cast (by omega : 3 ≤ nSeq (k - 1))))
    have h_log2_le : Real.log 2 ≤ δ * Real.log (Real.log (nSeq (k - 1) : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left h_ll_log2 hδ_pos.le
      rwa [mul_div_cancel₀ _ hδ_pos.ne'] at h1
    calc
      Real.log (Real.log (nSeq k : ℝ))
        ≤ Real.log (2 * Real.log (nSeq (k - 1) : ℝ)) :=
          Real.log_le_log (lt_trans zero_lt_one (one_lt_log_of_three_le
            (by exact_mod_cast (by omega : 3 ≤ nSeq k)))) h_log_le
      _ = Real.log 2 + Real.log (Real.log (nSeq (k - 1) : ℝ)) :=
          Real.log_mul (by norm_num) h_log_prev_pos.ne'
      _ ≤ (1 + δ) * Real.log (Real.log (nSeq (k - 1) : ℝ)) := by linarith
  have h_sqrt_nk_le :
      Real.sqrt ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ))) ≤
        r ^ 2 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    have hr3_le : r ^ 3 ≤ r ^ 4 := pow_le_pow_right₀ hr.le (by norm_num)
    have h_prod_le :
        (nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ)) ≤
          r ^ 4 * ((nSeq (k - 1) : ℝ) * Real.log (Real.log (nSeq (k - 1) : ℝ))) := by
      calc
        (nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ))
          ≤ (r ^ 2 * (nSeq (k - 1) : ℝ)) * (r * Real.log (Real.log (nSeq (k - 1) : ℝ))) :=
            mul_le_mul hnk_le_r2 hll_le hll_k_pos.le (by positivity)
        _ = r ^ 3 * ((nSeq (k - 1) : ℝ) * Real.log (Real.log (nSeq (k - 1) : ℝ))) := by ring
        _ ≤ r ^ 4 * ((nSeq (k - 1) : ℝ) * Real.log (Real.log (nSeq (k - 1) : ℝ))) :=
            mul_le_mul_of_nonneg_right hr3_le (by positivity)
    have h_mono_n :
        (nSeq (k - 1) : ℝ) * Real.log (Real.log (nSeq (k - 1) : ℝ)) ≤
          (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
      have hn_ge : (nSeq (k - 1) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_pred_ge.le
      exact mul_le_mul hn_ge
        (log_log_mono_of_three_le (by exact_mod_cast (by omega : 3 ≤ nSeq (k - 1))) hn_ge)
        hll_prev_pos.le (Nat.cast_nonneg n)
    calc
      Real.sqrt ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ)))
        ≤ Real.sqrt (r ^ 4 * ((n : ℝ) * Real.log (Real.log (n : ℝ)))) :=
          Real.sqrt_le_sqrt (h_prod_le.trans (mul_le_mul_of_nonneg_left h_mono_n (by positivity)))
      _ = Real.sqrt ((r ^ 2) ^ 2 * ((n : ℝ) * Real.log (Real.log (n : ℝ)))) := by ring_nf
      _ = r ^ 2 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have h_factor_le : (1 + 2 * δ) * r ^ 2 ≤ 1 + ε := by
    dsimp only [r]
    nlinarith
  calc
    |∑ i ∈ Finset.range n, X i ω|
      ≤ α k + β k := h_lt.le
    _ ≤ (1 + 2 * δ) * Real.sqrt 2 * σ *
          Real.sqrt ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ))) := by
        dsimp only [β] at *
        linarith
    _ ≤ (1 + 2 * δ) * Real.sqrt 2 * σ *
          (r ^ 2 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left h_sqrt_nk_le (by positivity)
    _ = ((1 + 2 * δ) * r ^ 2) *
          (Real.sqrt 2 * σ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) := by ring
    _ ≤ (1 + ε) * (Real.sqrt 2 * σ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) :=
        mul_le_mul_of_nonneg_right h_factor_le (by positivity)
    _ = Real.sqrt 2 * σ * (1 + ε) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by ring

/-- Existential form of the scalar bounded upper LIL: there exists a deterministic constant `C > 0`
such that almost surely eventually `|∑ i ∈ Finset.range n, X i ω| ≤ C * √(n * log (log n))`. -/
theorem exists_ae_eventually_abs_sum_range_le_of_abs_le {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) {b σ : ℝ} (hb : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ b)
    (hvar : ∀ i, ∫ ω, X i ω ^ 2 ∂μ ≤ σ ^ 2) (hσ : 0 ≤ σ) :
    ∃ C > 0, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      |∑ i ∈ Finset.range n, X i ω| ≤ C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  refine ⟨2 * Real.sqrt 2 * (σ + 1), by positivity, ?_⟩
  filter_upwards [hind.ae_eventually_abs_sum_range_le_of_abs_le hX hmean hb hvar hσ
    zero_lt_one] with ω hω
  refine hω.mono fun n hn ↦ hn.trans ?_
  calc
    Real.sqrt 2 * σ * (1 + 1) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))
      = 2 * Real.sqrt 2 * σ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by ring
    _ ≤ 2 * Real.sqrt 2 * (σ + 1) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
        gcongr
        linarith

/-- Variance-free `b`-only specialization of the scalar bounded upper LIL: under `|X i| ≤ b` a.e.,
for every `ε > 0`, almost surely eventually
`|∑ i ∈ Finset.range n, X i ω| ≤ √2 * b * (1 + ε) * √(n * log (log n))`. -/
theorem ae_eventually_abs_sum_range_le_of_abs_le_const {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) {b ε : ℝ} (hb : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ b)
    (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      |∑ i ∈ Finset.range n, X i ω| ≤
        Real.sqrt 2 * b * (1 + ε) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have hb_nn : 0 ≤ b := ae_nonneg_of_abs_le hb
  have hvar : ∀ i, ∫ ω, X i ω ^ 2 ∂μ ≤ b ^ 2 := fun i ↦ by
    have hsq_int : Integrable (fun ω ↦ X i ω ^ 2) μ :=
      (memLp_of_aemeasurable_abs_le (hX i) (hb i)).integrable_sq
    have hae : ∀ᵐ ω ∂μ, X i ω ^ 2 ≤ b ^ 2 := by
      filter_upwards [hb i] with ω hω
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hω 2
    calc
      ∫ ω, X i ω ^ 2 ∂μ ≤ ∫ _ω, b ^ 2 ∂μ := integral_mono_ae hsq_int (integrable_const _) hae
      _ = b ^ 2 := by simp
  exact hind.ae_eventually_abs_sum_range_le_of_abs_le hX hmean hb hvar hb_nn hε

/-- Existential variance-free `b`-only scalar bounded upper LIL: there exists `C > 0` such that
almost surely eventually `|∑ i ∈ Finset.range n, X i ω| ≤ C * √(n * log (log n))`. -/
theorem exists_ae_eventually_abs_sum_range_le_of_abs_le_const {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) {b : ℝ} (hb : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ b) :
    ∃ C > 0, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      |∑ i ∈ Finset.range n, X i ω| ≤ C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  refine ⟨2 * Real.sqrt 2 * (max b 0 + 1), by positivity, ?_⟩
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  filter_upwards [hind.ae_eventually_abs_sum_range_le_of_abs_le_const hX hmean hb
    zero_lt_one] with ω hω
  refine hω.mono fun n hn ↦ hn.trans ?_
  calc
    Real.sqrt 2 * b * (1 + 1) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))
      = 2 * Real.sqrt 2 * b * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by ring
    _ ≤ 2 * Real.sqrt 2 * (max b 0 + 1) *
          Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
        gcongr
        linarith [le_max_left b 0]

/-- Bounded strong law of large numbers deduced from the scalar upper LIL:
`(∑ i ∈ Finset.range n, X i ω) / (n : ℝ) → 0` almost surely. -/
theorem ae_tendsto_sum_range_div_atTop_of_abs_le {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) {b : ℝ} (hb : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ b) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hae⟩ := hind.exists_ae_eventually_abs_sum_range_le_of_abs_le_const hX hmean hb
  have hlim : Tendsto (fun n : ℕ ↦
      C * (Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_sqrt_mul_log_log_div_atTop.const_mul C
  filter_upwards [hae] with ω hω
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' ?_ ?_ hlim)
  · exact Eventually.of_forall fun _ ↦ norm_nonneg _
  · filter_upwards [hω, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hn_pos, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hn hn_pos.le

end iIndepFun

end ScalarBoundedUpperLil

/-! ### 3. Finite-dimensional inner-product uniform linear-form and norm upper LIL -/

section VectorBoundedUpperLil

namespace iIndepFun

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

/-- **Finite-dimensional inner-product norm upper LIL**: for mutually independent, centered,
a.e. measurable random vectors `X i : Ω → E` with `‖X i ω‖ ≤ b` a.e. and
`∫ ω, ‖X i ω‖ ^ 2 ∂μ ≤ σ ^ 2` (`0 ≤ σ`), for every `ε > 0`, almost surely eventually
`‖∑ i ∈ Finset.range n, X i ω‖ ≤ √(Module.finrank ℝ E) * √2 * σ * (1 + ε) * √(n * log (log n))`.
Works uniformly even when `Module.finrank ℝ E = 0`. -/
theorem ae_eventually_norm_sum_range_le_of_norm_le {X : ℕ → Ω → E}
    (hind : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) {b σ ε : ℝ} (hb : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b)
    (hvar : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂μ ≤ σ ^ 2) (hσ : 0 ≤ σ) (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      ‖∑ i ∈ Finset.range n, X i ω‖ ≤
        Real.sqrt (Module.finrank ℝ E) * Real.sqrt 2 * σ * (1 + ε) *
          Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let e : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
  have h_int : ∀ i, Integrable (X i) μ := fun i ↦
    Integrable.of_bound ((hX i).measurable_mk.aestronglyMeasurable.congr (hX i).ae_eq_mk.symm)
      b (hb i)
  have h_coord : ∀ j : Fin (Module.finrank ℝ E),
      ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
        |∑ i ∈ Finset.range n, ⟪e j, X i ω⟫| ≤
          Real.sqrt 2 * σ * (1 + ε) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    intro j
    have hind_j : iIndepFun (fun i ω ↦ ⟪e j, X i ω⟫) μ :=
      hind.comp (fun _ x ↦ ⟪e j, x⟫) fun _ ↦ (continuous_const.inner continuous_id).measurable
    have hX_j : ∀ i, AEMeasurable (fun ω ↦ ⟪e j, X i ω⟫) μ := fun i ↦
      (continuous_const.inner continuous_id).measurable.comp_aemeasurable (hX i)
    have hmean_j : ∀ i, ∫ ω, ⟪e j, X i ω⟫ ∂μ = 0 := fun i ↦ by
      rw [integral_inner (h_int i) (e j), hmean i, inner_zero_right]
    have hb_j : ∀ i, ∀ᵐ ω ∂μ, |⟪e j, X i ω⟫| ≤ b := fun i ↦ by
      filter_upwards [hb i] with ω hω
      calc
        |⟪e j, X i ω⟫| ≤ ‖e j‖ * ‖X i ω‖ := abs_real_inner_le_norm _ _
        _ = ‖X i ω‖ := by rw [e.norm_eq_one, one_mul]
        _ ≤ b := hω
    have hvar_j : ∀ i, ∫ ω, ⟪e j, X i ω⟫ ^ 2 ∂μ ≤ σ ^ 2 := fun i ↦ by
      have hsq_j : Integrable (fun ω ↦ ⟪e j, X i ω⟫ ^ 2) μ :=
        (memLp_of_aemeasurable_abs_le (hX_j i) (hb_j i)).integrable_sq
      have hsq_X : Integrable (fun ω ↦ ‖X i ω‖ ^ 2) μ :=
        (MemLp.of_bound (h_int i).aestronglyMeasurable.norm b (by simpa using hb i)).integrable_sq
      have hpt : ∀ ω, ⟪e j, X i ω⟫ ^ 2 ≤ ‖X i ω‖ ^ 2 := fun ω ↦ by
        calc
          ⟪e j, X i ω⟫ ^ 2 = |⟪e j, X i ω⟫| ^ 2 := (sq_abs _).symm
          _ ≤ (‖e j‖ * ‖X i ω‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
          _ = ‖X i ω‖ ^ 2 := by rw [e.norm_eq_one, one_mul]
      exact (integral_mono hsq_j hsq_X hpt).trans (hvar i)
    exact hind_j.ae_eventually_abs_sum_range_le_of_abs_le hX_j hmean_j hb_j hvar_j hσ hε
  filter_upwards [ae_all_iff.mpr h_coord] with ω hω
  rw [← eventually_all] at hω
  refine hω.mono fun n hn ↦ ?_
  let M : ℝ := Real.sqrt 2 * σ * (1 + ε) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  have h_sum_sq : ‖∑ i ∈ Finset.range n, X i ω‖ ^ 2 ≤ (Module.finrank ℝ E : ℝ) * M ^ 2 := by
    rw [← e.sum_sq_inner_right]
    calc
      ∑ j : Fin (Module.finrank ℝ E), ⟪e j, ∑ i ∈ Finset.range n, X i ω⟫ ^ 2
        = ∑ j : Fin (Module.finrank ℝ E), (∑ i ∈ Finset.range n, ⟪e j, X i ω⟫) ^ 2 := by
          simp_rw [inner_sum]
      _ ≤ ∑ _j : Fin (Module.finrank ℝ E), M ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hn j) 2
      _ = (Module.finrank ℝ E : ℝ) * M ^ 2 := by simp
  calc
    ‖∑ i ∈ Finset.range n, X i ω‖
      ≤ Real.sqrt ((Module.finrank ℝ E : ℝ) * M ^ 2) := Real.le_sqrt_of_sq_le h_sum_sq
    _ = Real.sqrt (Module.finrank ℝ E) * M := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hM_nn]
    _ = Real.sqrt (Module.finrank ℝ E) * Real.sqrt 2 * σ * (1 + ε) *
          Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
        dsimp only [M]; ring

/-- Existential variance-free finite-dimensional norm upper LIL: if `‖X i ω‖ ≤ b` a.e., there
exists `C > 0` such that almost surely eventually
`‖∑ i ∈ Finset.range n, X i ω‖ ≤ C * √(n * log (log n))`. -/
theorem exists_ae_eventually_norm_sum_range_le {X : ℕ → Ω → E}
    (hind : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) {b : ℝ} (hb : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b) :
    ∃ C > 0, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      ‖∑ i ∈ Finset.range n, X i ω‖ ≤
        C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  obtain ⟨ω₀, hω₀⟩ := (hb 0).exists
  have hb_nn : 0 ≤ b := (norm_nonneg _).trans hω₀
  have hvar : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂μ ≤ b ^ 2 := fun i ↦ by
    have hX' : AEStronglyMeasurable (X i) μ :=
      (hX i).measurable_mk.aestronglyMeasurable.congr (hX i).ae_eq_mk.symm
    have hsq_int : Integrable (fun ω ↦ ‖X i ω‖ ^ 2) μ :=
      (MemLp.of_bound hX'.norm b (by simpa using hb i)).integrable_sq
    have hae : ∀ᵐ ω ∂μ, ‖X i ω‖ ^ 2 ≤ b ^ 2 := by
      filter_upwards [hb i] with ω hω
      exact pow_le_pow_left₀ (norm_nonneg _) hω 2
    calc
      ∫ ω, ‖X i ω‖ ^ 2 ∂μ ≤ ∫ _ω, b ^ 2 ∂μ := integral_mono_ae hsq_int (integrable_const _) hae
      _ = b ^ 2 := by simp
  let C : ℝ := (Real.sqrt (Module.finrank ℝ E) + 1) * (2 * Real.sqrt 2 * (b + 1))
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [hind.ae_eventually_norm_sum_range_le_of_norm_le hX hmean hb hvar hb_nn
    zero_lt_one] with ω hω
  refine hω.mono fun n hn ↦ hn.trans ?_
  have hle : Real.sqrt (Module.finrank ℝ E) * Real.sqrt 2 * b * (1 + 1) ≤ C := by
    dsimp only [C]
    have h1 : Real.sqrt (Module.finrank ℝ E) ≤ Real.sqrt (Module.finrank ℝ E) + 1 := by linarith
    have h2 : Real.sqrt 2 * b * (1 + 1) ≤ 2 * Real.sqrt 2 * (b + 1) := by
      calc
        Real.sqrt 2 * b * (1 + 1) = 2 * Real.sqrt 2 * b := by ring
        _ ≤ 2 * Real.sqrt 2 * (b + 1) := by gcongr; linarith
    calc
      Real.sqrt (Module.finrank ℝ E) * Real.sqrt 2 * b * (1 + 1)
        = Real.sqrt (Module.finrank ℝ E) * (Real.sqrt 2 * b * (1 + 1)) := by ring
      _ ≤ (Real.sqrt (Module.finrank ℝ E) + 1) * (2 * Real.sqrt 2 * (b + 1)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)

/-- **Finite-dimensional uniform linear-form upper LIL** (deterministic constant): there exists
`C > 0` such that almost surely there exists `N : ℕ` with
`∀ n ≥ N, ∀ v : E, |⟪v, ∑ i ∈ Finset.range n, X i ω⟫| ≤ C * ‖v‖ * √(n * log (log n))`. -/
theorem exists_ae_eventually_abs_inner_sum_range_le {X : ℕ → Ω → E}
    (hind : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) {b : ℝ} (hb : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b) :
    ∃ C > 0, ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N, ∀ v : E,
      |⟪v, ∑ i ∈ Finset.range n, X i ω⟫| ≤
        C * ‖v‖ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  obtain ⟨C, hC, hae⟩ := hind.exists_ae_eventually_norm_sum_range_le hX hmean hb
  refine ⟨C, hC, ?_⟩
  filter_upwards [hae] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.mp hω
  refine ⟨N, fun n hn v ↦ ?_⟩
  calc
    |⟪v, ∑ i ∈ Finset.range n, X i ω⟫|
      ≤ ‖v‖ * ‖∑ i ∈ Finset.range n, X i ω‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖v‖ * (C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left (hN n hn) (norm_nonneg v)
    _ = C * ‖v‖ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by ring

/-- Almost-sure existential uniform linear-form upper LIL in finite-dimensional real inner-product
spaces: almost surely `∃ C > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ v : E, ...`. -/
theorem ae_exists_abs_inner_sum_range_le {X : ℕ → Ω → E}
    (hind : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) {b : ℝ} (hb : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b) :
    ∀ᵐ ω ∂μ, ∃ C > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ v : E,
      |⟪v, ∑ i ∈ Finset.range n, X i ω⟫| ≤
        C * ‖v‖ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  obtain ⟨C, hC, hae⟩ := hind.exists_ae_eventually_abs_inner_sum_range_le hX hmean hb
  exact hae.mono fun _ ⟨N, hN⟩ ↦ ⟨C, hC, N, hN⟩

end iIndepFun

end VectorBoundedUpperLil

/-! ### 4. Nontrivial positive and sharpness witnesses -/

section Witnesses

private lemma ae_abs_eval_eq_one_rademacher (k : ℕ) :
    ∀ᵐ ω : ℕ → ℝ ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure),
      |ω k| = 1 := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  have hev : MeasurePreserving (fun ω : ℕ → ℝ ↦ ω k) P TauCeti.Probability.rademacherMeasure :=
    measurePreserving_eval_infinitePi _ k
  filter_upwards [hev.quasiMeasurePreserving.ae
    (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (μ := TauCeti.Probability.rademacherMeasure) (ε := id) Measure.map_id)] with ω hω
  rcases hω with h | h <;> simp [show ω k = _ from h]

private lemma integral_eval_rademacher (k : ℕ) :
    ∫ ω : ℕ → ℝ, ω k ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) =
      0 := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  have hev : MeasurePreserving (fun ω : ℕ → ℝ ↦ ω k) P TauCeti.Probability.rademacherMeasure :=
    measurePreserving_eval_infinitePi _ k
  have hint : ∫ ω : ℕ → ℝ, ω k ∂P = ∫ x : ℝ, x ∂P.map (fun ω : ℕ → ℝ ↦ ω k) :=
    (integral_map hev.measurable.aemeasurable continuous_id.aestronglyMeasurable).symm
  rw [hint, hev.map_eq, TauCeti.Probability.integral_id_rademacherMeasure]

private lemma integral_sq_eval_rademacher (k : ℕ) :
    ∫ ω : ℕ → ℝ, (ω k) ^ 2
      ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) ≤ (1 : ℝ) ^ 2 := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  have hae : (fun ω : ℕ → ℝ ↦ (ω k) ^ 2) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_abs_eval_eq_one_rademacher k] with ω hω
    have hsq : |ω k| ^ 2 = (1 : ℝ) ^ 2 := by rw [hω]
    simpa [sq_abs] using hsq
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, probReal_univ, one_mul]
  norm_num

/-- **Positive `[Nontrivial]` LIL witness**: on the infinite Rademacher product space
`(ℕ → ℝ, (rademacherMeasure)^ℕ)`, both the scalar coordinate sequence `X i ω = ω i` and the
`EuclideanSpace ℝ (Fin 2)` alternating basis sequence `Y i ω = ω i • e_{i mod 2}` satisfy all
bounded-LIL hypotheses and conclusions. -/
theorem exists_nontrivial_bounded_lil_witness :
    ∃ (P : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ)
      (Y : ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 2)),
      Nontrivial (ℕ → ℝ) ∧ Nontrivial ℝ ∧ Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
        IsProbabilityMeasure P ∧ iIndepFun X P ∧ (∀ i, Measurable (X i)) ∧
        (∀ i, ∫ ω, X i ω ∂P = 0) ∧ (∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ 1) ∧
        (∀ i, ∫ ω, X i ω ^ 2 ∂P ≤ (1 : ℝ) ^ 2) ∧
        (∀ ε > 0, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
          |∑ i ∈ Finset.range n, X i ω| ≤
            Real.sqrt 2 * 1 * (1 + ε) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) ∧
        iIndepFun Y P ∧ (∀ i, Measurable (Y i)) ∧ (∀ i, ∫ ω, Y i ω ∂P = 0) ∧
        (∀ i, ∀ᵐ ω ∂P, ‖Y i ω‖ ≤ 1) ∧
        (∀ᵐ ω ∂P, ∃ C > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ v : EuclideanSpace ℝ (Fin 2),
          |⟪v, ∑ i ∈ Finset.range n, Y i ω⟫| ≤
            C * ‖v‖ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  let e : ℕ → EuclideanSpace ℝ (Fin 2) := fun i ↦
    EuclideanSpace.single ⟨i % 2, Nat.mod_lt i two_pos⟩ (1 : ℝ)
  let Y : ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ ω i • e i
  have he_norm (i : ℕ) : ‖e i‖ = 1 := by simp [e]
  have hindX : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
      (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hmX : ∀ i, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hev (i : ℕ) :
      MeasurePreserving (fun ω : ℕ → ℝ ↦ ω i) P TauCeti.Probability.rademacherMeasure :=
    measurePreserving_eval_infinitePi _ i
  have hmeanX (i : ℕ) : ∫ ω, X i ω ∂P = 0 := integral_eval_rademacher i
  have hbX (i : ℕ) : ∀ᵐ ω ∂P, |X i ω| ≤ 1 := by
    filter_upwards [ae_abs_eval_eq_one_rademacher i] with ω hω
    simpa [X] using hω.le
  have hvarX (i : ℕ) : ∫ ω, X i ω ^ 2 ∂P ≤ (1 : ℝ) ^ 2 := integral_sq_eval_rademacher i
  have hlilX : ∀ ε > 0, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      |∑ i ∈ Finset.range n, X i ω| ≤
        Real.sqrt 2 * 1 * (1 + ε) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) :=
    fun _ hε ↦ hindX.ae_eventually_abs_sum_range_le_of_abs_le (fun i ↦ (hmX i).aemeasurable)
      hmeanX hbX hvarX zero_le_one hε
  have hcontY (i : ℕ) : Continuous (fun r : ℝ ↦ r • e i) := continuous_id.smul continuous_const
  have hindY : iIndepFun Y P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
      (X := fun i r ↦ r • e i) fun i ↦ (hcontY i).measurable
  have hmY : ∀ i, Measurable (Y i) := fun i ↦ (hcontY i).measurable.comp (measurable_pi_apply i)
  have hmeanY (i : ℕ) : ∫ ω, Y i ω ∂P = 0 := by
    have hint : ∫ ω, ω i • e i ∂P = ∫ r : ℝ, r • e i ∂P.map (fun ω : ℕ → ℝ ↦ ω i) :=
      (integral_map (hev i).measurable.aemeasurable (hcontY i).aestronglyMeasurable).symm
    rw [show ∫ ω, Y i ω ∂P = ∫ ω, ω i • e i ∂P from rfl, hint, (hev i).map_eq,
      TauCeti.Probability.integral_rademacherMeasure]
    simp
  have hbY (i : ℕ) : ∀ᵐ ω ∂P, ‖Y i ω‖ ≤ 1 := by
    filter_upwards [ae_abs_eval_eq_one_rademacher i] with ω hω
    simp [Y, norm_smul, hω, he_norm i]
  have hlilY := hindY.ae_exists_abs_inner_sum_range_le (fun i ↦ (hmY i).aemeasurable) hmeanY hbY
  exact ⟨P, X, Y, inferInstance, inferInstance, inferInstance, inferInstance,
    hindX, hmX, hmeanX, hbX, hvarX, hlilX, hindY, hmY, hmeanY, hbY, hlilY⟩

/-- **Negative sharpness witness for independence**: for the constant-copy Rademacher sequence
`X n ω = ω 0` on `(ℕ → ℝ, (rademacherMeasure)^ℕ)`, every `X n` is measurable, mean zero,
bounded by `1`, and has variance `1`, yet for every `c : ℝ` the LIL bound
`|∑ i ∈ Finset.range n, X i ω| ≤ c * √(n * log (log n))` fails almost surely eventually. -/
theorem not_ae_eventually_abs_sum_range_le_of_const_rademacher (c : ℝ) :
    ¬ ∀ᵐ ω : ℕ → ℝ ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure),
      ∀ᶠ n in atTop,
        |∑ _i ∈ Finset.range n, ω 0| ≤
          c * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  have h_lim : Tendsto
      (fun n : ℕ ↦ c * (Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_sqrt_mul_log_log_div_atTop.const_mul c
  have h_ev : ∀ᶠ n : ℕ in atTop,
      c * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) < (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1, h_lim.eventually (Iio_mem_nhds zero_lt_one)] with
      n hn1 hlt
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have h1 : c * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ) < 1 := by
      simpa only [mul_div_assoc] using hlt
    simpa only [one_mul] using (div_lt_iff₀ hn_pos).mp h1
  intro h_bound
  have h_absurd : ∀ᵐ ω : ℕ → ℝ ∂P, False := by
    filter_upwards [ae_abs_eval_eq_one_rademacher 0, h_bound] with ω hω0 hω_ev
    obtain ⟨n, hn_lt, hn_le⟩ := (h_ev.and hω_ev).exists
    have hsum_eq : |∑ _i ∈ Finset.range n, ω 0| = (n : ℝ) := by
      simp [abs_mul, hω0]
    linarith
  exact absurd (ae_iff.mp h_absurd) (by simp)

/-- Combined `[Nontrivial]` sharpness witness showing that dropping independence from the scalar
bounded upper LIL breaks the conclusion for every asymptotic constant `c : ℝ`. -/
theorem exists_nontrivial_bounded_lil_sharpness_witness :
    ∃ (P : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ),
      Nontrivial (ℕ → ℝ) ∧ Nontrivial ℝ ∧ IsProbabilityMeasure P ∧
        (∀ i, Measurable (X i)) ∧ (∀ i, ∫ ω, X i ω ∂P = 0) ∧ (∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ 1) ∧
        (∀ i, ∫ ω, X i ω ^ 2 ∂P ≤ (1 : ℝ) ^ 2) ∧ ¬ iIndepFun X P ∧
        ∀ c : ℝ, ¬ ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
          |∑ i ∈ Finset.range n, X i ω| ≤
            c * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  let X : ℕ → (ℕ → ℝ) → ℝ := fun _ ω ↦ ω 0
  have hmX : ∀ i, Measurable (X i) := fun _ ↦ measurable_pi_apply 0
  have hmeanX : ∀ i, ∫ ω, X i ω ∂P = 0 := fun _ ↦ integral_eval_rademacher 0
  have hbX : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ 1 := fun _ ↦ by
    filter_upwards [ae_abs_eval_eq_one_rademacher 0] with ω hω
    simpa [X] using hω.le
  have hvarX : ∀ i, ∫ ω, X i ω ^ 2 ∂P ≤ (1 : ℝ) ^ 2 := fun _ ↦ integral_sq_eval_rademacher 0
  have h_not_bound : ∀ c : ℝ, ¬ ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      |∑ i ∈ Finset.range n, X i ω| ≤ c * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) :=
    not_ae_eventually_abs_sum_range_le_of_const_rademacher
  have h_not_indep : ¬ iIndepFun X P := fun hind ↦
    h_not_bound (Real.sqrt 2 * 1 * (1 + 1))
      (hind.ae_eventually_abs_sum_range_le_of_abs_le (fun i ↦ (hmX i).aemeasurable) hmeanX hbX
        hvarX zero_le_one zero_lt_one)
  exact ⟨P, X, inferInstance, inferInstance, inferInstance, hmX, hmeanX, hbX, hvarX, h_not_indep,
    h_not_bound⟩

end Witnesses

end ProbabilityTheory

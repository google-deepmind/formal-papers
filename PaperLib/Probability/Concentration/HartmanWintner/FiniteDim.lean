module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Concentration.HartmanWintner.Basic
import PaperLib.Probability.Concentration.HartmanWintner.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Finite-Dimensional Hartman–Wintner Upper Bounds

This module extends the scalar Hartman–Wintner law of the iterated logarithm upper envelope from
`PaperLib.Probability.Concentration.HartmanWintner.Bounds` to finite-dimensional real inner
product spaces via Parseval's identity in an orthonormal basis, proved under standard Lean axioms.

Given a sequence `X : ℕ → Ω → E` of mutually independent, identically distributed,
square-integrable random variables valued in a finite-dimensional real inner product space `E`:

1. **Eventual norm upper envelopes**: projecting `X` onto `stdOrthonormalBasis ℝ E`, applying
   the one-dimensional `(1 + ε)` eventual bound to each coordinate, and summing squares via
   Parseval's identity yields almost surely eventually
   `‖∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ)‖ ≤
     (1 + ε) * √(2 * (∫ ω', ‖X 0 ω' - ∫ ω'', X 0 ω'' ∂μ‖ ^ 2 ∂μ) * n * log (log n))`,
   together with centered, uncentered second-moment, and `1`-indexed `Finset.Icc 1 n` variants.
2. **Almost-sure boundedness and `limsup` upper bounds**: intersecting the eventual upper bounds
   over `ε = 1 / (k + 1)` (`k : ℕ`) yields almost-sure `ℝ`-boundedness and
   `limsup_{n → ∞} ‖∑ i < n, (X i ω - ∫ X 0 ∂μ)‖ / √(2 * n * log (log n)) ≤
     √(∫ ‖X 0 - ∫ X 0‖² ∂μ) ≤ √(∫ ‖X 0‖² ∂μ)`.
3. **Nontrivial positive and sharpness witnesses**: in `EuclideanSpace ℝ (Fin 2)`, independent
   Rademacher steps along the first basis vector attain exact `limsup = 1 = √(∫ ‖X 0‖² ∂μ)`
   via `PaperLib.Probability.Concentration.HartmanWintner.Basic`, and independent
   two-coordinate Rademacher steps provide a full-rank zero-mean witness with
   `∫ ‖X 0‖² ∂μ = 2` and `1 ≤ limsup ≤ √2` almost surely.

## Main declarations

- `ProbabilityTheory.iIndepFun.ae_eventually_norm_sum_range_sub_le`,
  `ProbabilityTheory.iIndepFun.ae_eventually_norm_sum_range_le`,
  `ProbabilityTheory.iIndepFun.ae_eventually_norm_sum_range_sub_le_second_moment`:
  eventual `(1 + ε)` norm upper envelopes for `Finset.range n` partial sums.
- `ProbabilityTheory.iIndepFun.ae_eventually_norm_sum_Icc_sub_le`,
  `ProbabilityTheory.iIndepFun.ae_eventually_norm_sum_Icc_le`,
  `ProbabilityTheory.iIndepFun.ae_eventually_norm_sum_Icc_sub_le_second_moment`:
  `1`-indexed `Finset.Icc 1 n` counterparts via index shifting.
- `ProbabilityTheory.iIndepFun.ae_isBoundedUnder_norm_sum_range_sub_div`,
  `ProbabilityTheory.iIndepFun.ae_isBoundedUnder_norm_sum_range_div`,
  `ProbabilityTheory.iIndepFun.ae_limsup_norm_sum_range_sub_div_le`,
  `ProbabilityTheory.iIndepFun.ae_limsup_norm_sum_range_sub_div_le_second_moment`,
  `ProbabilityTheory.iIndepFun.ae_limsup_norm_sum_range_div_le`:
  almost-sure boundedness and `ℝ`-valued `limsup` upper bounds.

## References

* Harsh Choudhary, Jalal Fadili, Vyacheslav Kungurtsev, *Inexact and Stochastic Gradient
  Optimization Algorithms with Inertia and Hessian Driven Damping*, arXiv:2509.19561 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal ProbabilityTheory RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Finite-dimensional eventual norm envelopes and `limsup` bounds -/

section FiniteDimBounds

private lemma integral_norm_sub_integral_sq_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {Z : Ω → E} (hLp : MemLp Z 2 μ) :
    ∫ ω, ‖Z ω - ∫ ω', Z ω' ∂μ‖ ^ 2 ∂μ ≤ ∫ ω, ‖Z ω‖ ^ 2 ∂μ := by
  let m : E := ∫ ω', Z ω' ∂μ
  have hZ_int : Integrable Z μ := hLp.integrable one_le_two
  have hZ_sq : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp
  have hinner_int : Integrable (fun ω ↦ 2 * ⟪Z ω, m⟫) μ := by
    have h1 : Integrable (fun ω ↦ ⟪m, Z ω⟫) μ := (innerSL ℝ m).integrable_comp hZ_int
    simpa only [real_inner_comm] using h1.const_mul 2
  have hinner_val : ∫ ω, 2 * ⟪Z ω, m⟫ ∂μ = 2 * ‖m‖ ^ 2 := by
    rw [integral_const_mul]
    have h1 : ∫ ω, ⟪Z ω, m⟫ ∂μ = ‖m‖ ^ 2 := by
      calc ∫ ω, ⟪Z ω, m⟫ ∂μ = ∫ ω, ⟪m, Z ω⟫ ∂μ := by simp only [real_inner_comm]
        _ = ⟪m, ∫ ω, Z ω ∂μ⟫ := integral_inner hZ_int m
        _ = ‖m‖ ^ 2 := real_inner_self_eq_norm_sq m
    rw [h1]
  have h_eq : ∫ ω, ‖Z ω - m‖ ^ 2 ∂μ = (∫ ω, ‖Z ω‖ ^ 2 ∂μ) - ‖m‖ ^ 2 := by
    calc ∫ ω, ‖Z ω - m‖ ^ 2 ∂μ
        = ∫ ω, (‖Z ω‖ ^ 2 - 2 * ⟪Z ω, m⟫ + ‖m‖ ^ 2) ∂μ := by
            simp only [norm_sub_sq_real]
      _ = (∫ ω, (‖Z ω‖ ^ 2 - 2 * ⟪Z ω, m⟫) ∂μ) + ∫ _ω, ‖m‖ ^ 2 ∂μ :=
            integral_add (hZ_sq.sub hinner_int) (integrable_const _)
      _ = ((∫ ω, ‖Z ω‖ ^ 2 ∂μ) - ∫ ω, 2 * ⟪Z ω, m⟫ ∂μ) + ‖m‖ ^ 2 := by
            rw [integral_sub hZ_sq hinner_int, integral_const, probReal_univ, one_smul]
      _ = (∫ ω, ‖Z ω‖ ^ 2 ∂μ) - ‖m‖ ^ 2 := by rw [hinner_val]; ring
  linarith [sq_nonneg ‖m‖]

private lemma sum_Icc_one_eq_sum_range_succ {E : Type*} [AddCommMonoid E] (f : ℕ → E) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, f i = ∑ i ∈ Finset.range n, f (i + 1) := by
  refine Finset.sum_nbij' (fun i ↦ i - 1) (fun i ↦ i + 1) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_range]
    omega
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc]
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    omega
  · intro i _
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    congr 1
    omega

private lemma one_lt_log_log_of_twenty_one_le {n : ℕ} (hn : 21 ≤ n) :
    1 < Real.log (Real.log (n : ℝ)) := by
  have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1 : Real.exp (Real.exp 1) < Real.exp 3 := Real.exp_lt_exp.mpr (by linarith)
  have h2 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
  have h3 : (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
  have hee : Real.exp (Real.exp 1) < (n : ℝ) := by
    have hnR : (21 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [show (2.72 : ℝ) ^ 3 < 21 by norm_num]
  have hlog : Real.exp 1 < Real.log (n : ℝ) := by
    rw [← Real.log_exp (Real.exp 1)]
    exact Real.log_lt_log (Real.exp_pos _) hee
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) hlog

private lemma eventually_two_mul_log_log_pos :
    ∀ᶠ n : ℕ in atTop, 0 < Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  filter_upwards [eventually_ge_atTop 21] with n hn21
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) :=
    lt_trans zero_lt_one (one_lt_log_log_of_twenty_one_le hn21)
  exact Real.sqrt_pos.mpr (by positivity)

namespace iIndepFun

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [OpensMeasurableSpace E]

/-- **Finite-dimensional Hartman–Wintner eventual norm upper envelope (general form)**: for
mutually independent, identically distributed, square-integrable random variables
`X : ℕ → Ω → E` in a finite-dimensional real inner product space `E`, for every `ε > 0`, almost
surely for all sufficiently large `n : ℕ`,
`‖∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ)‖ ≤
  (1 + ε) * √(2 * (∫ ω', ‖X 0 ω' - ∫ ω'', X 0 ω'' ∂μ‖ ^ 2 ∂μ) * n * log (log n))`. -/
theorem ae_eventually_norm_sum_range_sub_le {X : ℕ → Ω → E}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLp0 : MemLp (X 0) 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      ‖∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ)‖ ≤
        (1 + ε) * Real.sqrt (2 * (∫ ω', ‖X 0 ω' - ∫ ω'', X 0 ω'' ∂μ‖ ^ 2 ∂μ) *
          (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  let _ : MeasurableSpace Ω := mΩ
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let b := stdOrthonormalBasis ℝ E
  let m : E := ∫ ω', X 0 ω' ∂μ
  let Y : Fin (Module.finrank ℝ E) → ℕ → Ω → ℝ := fun j i ω ↦ ⟪b j, X i ω⟫
  have hX0_int : Integrable (X 0) μ := hLp0.integrable one_le_two
  have hproj_meas : ∀ j, Measurable (fun x : E ↦ ⟪b j, x⟫) := fun j ↦
    (innerSL ℝ (b j)).continuous.measurable
  have hindY : ∀ j, iIndepFun (Y j) μ := fun j ↦
    hind.comp (fun _ x ↦ ⟪b j, x⟫) (fun _ ↦ hproj_meas j)
  have hidentY : ∀ j i, IdentDistrib (Y j i) (Y j 0) μ μ := fun j i ↦
    (hident i).comp (hproj_meas j)
  have hLpY : ∀ j, MemLp (Y j 0) 2 μ := fun j ↦
    hLp0.continuousLinearMap_comp (innerSL ℝ (b j))
  have hmeanY : ∀ j, ∫ ω', Y j 0 ω' ∂μ = ⟪b j, m⟫ := fun j ↦
    integral_inner hX0_int (b j)
  have hvarY : ∀ j, Var[Y j 0; μ] = ∫ ω', ‖⟪b j, X 0 ω' - m⟫‖ ^ 2 ∂μ := fun j ↦ by
    rw [variance_eq_integral (hidentY j 0).aemeasurable_fst]
    refine integral_congr_ae (Eventually.of_forall fun ω' ↦ ?_)
    dsimp only
    rw [hmeanY j, show Y j 0 ω' - ⟪b j, m⟫ = ⟪b j, X 0 ω' - m⟫ from
      (inner_sub_right (b j) (X 0 ω') m).symm, Real.norm_eq_abs, sq_abs]
  have hsum_var : ∑ j : Fin (Module.finrank ℝ E), Var[Y j 0; μ] =
      ∫ ω', ‖X 0 ω' - m‖ ^ 2 ∂μ := by
    have hint_j : ∀ j, Integrable (fun ω' ↦ ‖⟪b j, X 0 ω' - m⟫‖ ^ 2) μ := fun j ↦ by
      have hLp_sub : MemLp (fun ω' ↦ ⟪b j, X 0 ω' - m⟫) 2 μ := by
        have hEq : (fun ω' ↦ ⟪b j, X 0 ω' - m⟫) = fun ω' ↦ Y j 0 ω' - ⟪b j, m⟫ :=
          funext fun ω' ↦ inner_sub_right (b j) (X 0 ω') m
        rw [hEq]
        exact (hLpY j).sub (memLp_const _)
      exact (memLp_two_iff_integrable_sq_norm hLp_sub.aestronglyMeasurable).mp hLp_sub
    calc ∑ j, Var[Y j 0; μ]
        = ∑ j, ∫ ω', ‖⟪b j, X 0 ω' - m⟫‖ ^ 2 ∂μ :=
            Finset.sum_congr rfl fun j _ ↦ hvarY j
      _ = ∫ ω', ∑ j, ‖⟪b j, X 0 ω' - m⟫‖ ^ 2 ∂μ :=
            (integral_finsetSum _ fun j _ ↦ hint_j j).symm
      _ = ∫ ω', ‖X 0 ω' - m‖ ^ 2 ∂μ := by
            simp only [b.sum_sq_norm_inner_right]
  have hcoord_ae : ∀ j : Fin (Module.finrank ℝ E),
      ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
        |∑ i ∈ Finset.range n, (Y j i ω - ∫ ω', Y j 0 ω' ∂μ)| ≤
          (1 + ε) * Real.sqrt (2 * Var[Y j 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
    fun j ↦ (hindY j).ae_eventually_abs_sum_range_sub_le (hidentY j) (hLpY j) hε
  filter_upwards [ae_all_iff.mpr hcoord_ae] with ω hω
  have h_all : ∀ᶠ n : ℕ in atTop, ∀ j : Fin (Module.finrank ℝ E),
      |∑ i ∈ Finset.range n, (Y j i ω - ∫ ω', Y j 0 ω' ∂μ)| ≤
        (1 + ε) * Real.sqrt (2 * Var[Y j 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
    eventually_all.mpr hω
  filter_upwards [h_all, eventually_ge_atTop 21] with n hn hn21
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) :=
    lt_trans zero_lt_one (one_lt_log_log_of_twenty_one_le hn21)
  have hV_nn : 0 ≤ ∫ ω', ‖X 0 ω' - m‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hsq_le : ‖∑ i ∈ Finset.range n, (X i ω - m)‖ ^ 2 ≤
      ((1 + ε) * Real.sqrt (2 * (∫ ω', ‖X 0 ω' - m‖ ^ 2 ∂μ) *
        (n : ℝ) * Real.log (Real.log (n : ℝ)))) ^ 2 := by
    have hcoord_sq : ∀ j : Fin (Module.finrank ℝ E),
        ‖⟪b j, ∑ i ∈ Finset.range n, (X i ω - m)⟫‖ ^ 2 ≤
          (1 + ε) ^ 2 * (2 * Var[Y j 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
      intro j
      have hinner_sum : ⟪b j, ∑ i ∈ Finset.range n, (X i ω - m)⟫ =
          ∑ i ∈ Finset.range n, (Y j i ω - ∫ ω', Y j 0 ω' ∂μ) := by
        rw [inner_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sub_right, hmeanY j]
      rw [hinner_sum, Real.norm_eq_abs]
      have hrad_nn : 0 ≤ 2 * Var[Y j 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ)) :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (variance_nonneg _ _)) hn_pos.le)
          hll_pos.le
      calc |∑ i ∈ Finset.range n, (Y j i ω - ∫ ω', Y j 0 ω' ∂μ)| ^ 2
          ≤ ((1 + ε) * Real.sqrt (2 * Var[Y j 0; μ] * (n : ℝ) *
              Real.log (Real.log (n : ℝ)))) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hn j) 2
        _ = (1 + ε) ^ 2 * (2 * Var[Y j 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
            rw [mul_pow, Real.sq_sqrt hrad_nn]
    calc ‖∑ i ∈ Finset.range n, (X i ω - m)‖ ^ 2
        = ∑ j, ‖⟪b j, ∑ i ∈ Finset.range n, (X i ω - m)⟫‖ ^ 2 :=
            (b.sum_sq_norm_inner_right _).symm
      _ ≤ ∑ j, (1 + ε) ^ 2 * (2 * Var[Y j 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
            Finset.sum_le_sum fun j _ ↦ hcoord_sq j
      _ = (1 + ε) ^ 2 * (2 * (∑ j, Var[Y j 0; μ]) * (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
            rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = (1 + ε) ^ 2 * (2 * (∫ ω', ‖X 0 ω' - m‖ ^ 2 ∂μ) *
            (n : ℝ) * Real.log (Real.log (n : ℝ))) := by rw [hsum_var]
      _ = ((1 + ε) * Real.sqrt (2 * (∫ ω', ‖X 0 ω' - m‖ ^ 2 ∂μ) *
            (n : ℝ) * Real.log (Real.log (n : ℝ)))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc ‖∑ i ∈ Finset.range n, (X i ω - m)‖
      = Real.sqrt (‖∑ i ∈ Finset.range n, (X i ω - m)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (((1 + ε) * Real.sqrt (2 * (∫ ω', ‖X 0 ω' - m‖ ^ 2 ∂μ) *
          (n : ℝ) * Real.log (Real.log (n : ℝ)))) ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = (1 + ε) * Real.sqrt (2 * (∫ ω', ‖X 0 ω' - m‖ ^ 2 ∂μ) *
          (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
          Real.sqrt_sq (mul_nonneg (by linarith) (Real.sqrt_nonneg _))

/-- **Finite-dimensional Hartman–Wintner eventual norm upper envelope (centered form)**:
specialization of `ae_eventually_norm_sum_range_sub_le` when `∫ ω, X 0 ω ∂μ = 0`. -/
theorem ae_eventually_norm_sum_range_le {X : ℕ → Ω → E}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLp0 : MemLp (X 0) 2 μ) (hmean0 : ∫ ω, X 0 ω ∂μ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      ‖∑ i ∈ Finset.range n, X i ω‖ ≤
        (1 + ε) * Real.sqrt (2 * (∫ ω', ‖X 0 ω'‖ ^ 2 ∂μ) *
          (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  simpa only [hmean0, sub_zero] using
    hind.ae_eventually_norm_sum_range_sub_le hident hLp0 hε

/-- **Finite-dimensional Hartman–Wintner eventual norm upper envelope (second-moment bound)**:
replaces the centered second moment `∫ ‖X 0 - ∫ X 0‖² ∂μ` by the uncentered second moment
`∫ ‖X 0‖² ∂μ`. -/
theorem ae_eventually_norm_sum_range_sub_le_second_moment {X : ℕ → Ω → E}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLp0 : MemLp (X 0) 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      ‖∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ)‖ ≤
        (1 + ε) * Real.sqrt (2 * (∫ ω', ‖X 0 ω'‖ ^ 2 ∂μ) *
          (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have hvar_le : ∫ ω', ‖X 0 ω' - ∫ ω'', X 0 ω'' ∂μ‖ ^ 2 ∂μ ≤ ∫ ω', ‖X 0 ω'‖ ^ 2 ∂μ :=
    integral_norm_sub_integral_sq_le hLp0
  filter_upwards [hind.ae_eventually_norm_sum_range_sub_le hident hLp0 hε] with ω hω
  filter_upwards [hω, eventually_ge_atTop 21] with n hn hn21
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) :=
    lt_trans zero_lt_one (one_lt_log_log_of_twenty_one_le hn21)
  refine hn.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by linarith))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvar_le zero_le_two) hn_pos.le)
    hll_pos.le

/-- **Finite-dimensional Hartman–Wintner eventual norm upper envelope (`1`-indexed `Icc 1 n`
form)**: shifts the sequence by one index to bound `∑ i ∈ Finset.Icc 1 n, (X i ω - ∫ X 0 ∂μ)`. -/
theorem ae_eventually_norm_sum_Icc_sub_le {X : ℕ → Ω → E}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLp0 : MemLp (X 0) 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      ‖∑ i ∈ Finset.Icc 1 n, (X i ω - ∫ ω', X 0 ω' ∂μ)‖ ≤
        (1 + ε) * Real.sqrt (2 * (∫ ω', ‖X 0 ω' - ∫ ω'', X 0 ω'' ∂μ‖ ^ 2 ∂μ) *
          (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let Y : ℕ → Ω → E := fun i ↦ X (i + 1)
  have hindY : iIndepFun Y μ := hind.precomp Nat.succ_injective
  have hidentY : ∀ i, IdentDistrib (Y i) (Y 0) μ μ := fun i ↦
    (hident (i + 1)).trans (hident 1).symm
  have hLpY : MemLp (Y 0) 2 μ := by
    have hX0_sq : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm hLp0.aestronglyMeasurable).mp hLp0
    have hY0_sq : Integrable (fun ω ↦ ‖Y 0 ω‖ ^ 2) μ :=
      ((hident 1).comp (continuous_norm.pow 2).measurable).integrable_iff.mpr hX0_sq
    exact (memLp_two_iff_integrable_sq_norm (hident 1).aemeasurable_fst.aestronglyMeasurable).mpr
      hY0_sq
  have hmean_eq : ∫ ω', Y 0 ω' ∂μ = ∫ ω', X 0 ω' ∂μ := by
    let b := stdOrthonormalBasis ℝ E
    apply b.repr.injective
    ext j
    simp only [OrthonormalBasis.repr_apply_apply]
    rw [← integral_inner (hLpY.integrable one_le_two) (b j),
      ← integral_inner (hLp0.integrable one_le_two) (b j)]
    exact ((hident 1).comp (innerSL ℝ (b j)).continuous.measurable).integral_eq
  have hvar_eq : ∫ ω', ‖Y 0 ω' - ∫ ω'', Y 0 ω'' ∂μ‖ ^ 2 ∂μ =
      ∫ ω', ‖X 0 ω' - ∫ ω'', X 0 ω'' ∂μ‖ ^ 2 ∂μ := by
    rw [hmean_eq]
    exact ((hident 1).comp
      ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).measurable).integral_eq
  filter_upwards [hindY.ae_eventually_norm_sum_range_sub_le hidentY hLpY hε] with ω hω
  filter_upwards [hω] with n hn
  rw [hvar_eq, hmean_eq] at hn
  simpa only [Y, sum_Icc_one_eq_sum_range_succ] using hn

/-- **Finite-dimensional Hartman–Wintner eventual norm upper envelope (centered `Icc 1 n` form)**:
specialization of `ae_eventually_norm_sum_Icc_sub_le` when `∫ ω, X 0 ω ∂μ = 0`. -/
theorem ae_eventually_norm_sum_Icc_le {X : ℕ → Ω → E}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLp0 : MemLp (X 0) 2 μ) (hmean0 : ∫ ω, X 0 ω ∂μ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      ‖∑ i ∈ Finset.Icc 1 n, X i ω‖ ≤
        (1 + ε) * Real.sqrt (2 * (∫ ω', ‖X 0 ω'‖ ^ 2 ∂μ) *
          (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  simpa only [hmean0, sub_zero] using
    hind.ae_eventually_norm_sum_Icc_sub_le hident hLp0 hε

/-- **Finite-dimensional Hartman–Wintner eventual norm upper envelope (`Icc 1 n` second-moment
form)**: bounds the `1`-indexed centered partial sums using `∫ ‖X 0‖² ∂μ`. -/
theorem ae_eventually_norm_sum_Icc_sub_le_second_moment {X : ℕ → Ω → E}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLp0 : MemLp (X 0) 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      ‖∑ i ∈ Finset.Icc 1 n, (X i ω - ∫ ω', X 0 ω' ∂μ)‖ ≤
        (1 + ε) * Real.sqrt (2 * (∫ ω', ‖X 0 ω'‖ ^ 2 ∂μ) *
          (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have hvar_le : ∫ ω', ‖X 0 ω' - ∫ ω'', X 0 ω'' ∂μ‖ ^ 2 ∂μ ≤ ∫ ω', ‖X 0 ω'‖ ^ 2 ∂μ :=
    integral_norm_sub_integral_sq_le hLp0
  filter_upwards [hind.ae_eventually_norm_sum_Icc_sub_le hident hLp0 hε] with ω hω
  filter_upwards [hω, eventually_ge_atTop 21] with n hn hn21
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) :=
    lt_trans zero_lt_one (one_lt_log_log_of_twenty_one_le hn21)
  refine hn.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by linarith))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvar_le zero_le_two) hn_pos.le)
    hll_pos.le

/-- **Almost-sure `ℝ`-boundedness of LIL-normalized finite-dimensional partial-sum norms (general
form)**: both `IsBoundedUnder (· ≤ ·)` and `IsBoundedUnder (· ≥ ·)` hold almost surely along
`atTop`. -/
theorem ae_isBoundedUnder_norm_sum_range_sub_div {X : ℕ → Ω → E}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLp0 : MemLp (X 0) 2 μ) :
    ∀ᵐ ω ∂μ,
      atTop.IsBoundedUnder (· ≤ ·) (fun n : ℕ ↦
        ‖∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ)‖ /
          Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ)))) ∧
      atTop.IsBoundedUnder (· ≥ ·) (fun n : ℕ ↦
        ‖∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ)‖ /
          Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
  let V : ℝ := ∫ ω', ‖X 0 ω' - ∫ ω'', X 0 ω'' ∂μ‖ ^ 2 ∂μ
  have hV_nn : 0 ≤ V := integral_nonneg fun _ ↦ sq_nonneg _
  filter_upwards [hind.ae_eventually_norm_sum_range_sub_le hident hLp0 zero_lt_one] with ω hω
  refine ⟨⟨2 * Real.sqrt V, Filter.eventually_map.mpr ?_⟩,
    ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun _ ↦
      div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))⟩⟩
  filter_upwards [hω, eventually_two_mul_log_log_pos, eventually_ge_atTop 21] with n hn hden hn21
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) :=
    lt_trans zero_lt_one (one_lt_log_log_of_twenty_one_le hn21)
  have hsplit : Real.sqrt (2 * V * (n : ℝ) * Real.log (Real.log (n : ℝ))) =
      Real.sqrt V * Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    rw [show 2 * V * (n : ℝ) * Real.log (Real.log (n : ℝ)) =
        V * (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) by ring,
      Real.sqrt_mul hV_nn]
  rw [hsplit] at hn
  exact (div_le_iff₀ hden).mpr (by linarith)

/-- **Almost-sure `ℝ`-boundedness of LIL-normalized finite-dimensional partial-sum norms (centered
form)**. -/
theorem ae_isBoundedUnder_norm_sum_range_div {X : ℕ → Ω → E}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLp0 : MemLp (X 0) 2 μ) (hmean0 : ∫ ω, X 0 ω ∂μ = 0) :
    ∀ᵐ ω ∂μ,
      atTop.IsBoundedUnder (· ≤ ·) (fun n : ℕ ↦
        ‖∑ i ∈ Finset.range n, X i ω‖ /
          Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ)))) ∧
      atTop.IsBoundedUnder (· ≥ ·) (fun n : ℕ ↦
        ‖∑ i ∈ Finset.range n, X i ω‖ /
          Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
  simpa only [hmean0, sub_zero] using
    hind.ae_isBoundedUnder_norm_sum_range_sub_div hident hLp0

/-- **Finite-dimensional Hartman–Wintner `ℝ` `limsup` upper bound (general form)**: almost surely,
`limsup_{n → ∞} ‖∑ i < n, (X i ω - ∫ X 0 ∂μ)‖ / √(2 * n * log (log n)) ≤
  √(∫ ‖X 0 - ∫ X 0‖² ∂μ)`. -/
theorem ae_limsup_norm_sum_range_sub_div_le {X : ℕ → Ω → E}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLp0 : MemLp (X 0) 2 μ) :
    ∀ᵐ ω ∂μ,
      limsup (fun n : ℕ ↦
        ‖∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ)‖ /
          Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop ≤
        Real.sqrt (∫ ω', ‖X 0 ω' - ∫ ω'', X 0 ω'' ∂μ‖ ^ 2 ∂μ) := by
  let V : ℝ := ∫ ω', ‖X 0 ω' - ∫ ω'', X 0 ω'' ∂μ‖ ^ 2 ∂μ
  have hV_nn : 0 ≤ V := integral_nonneg fun _ ↦ sq_nonneg _
  let seq : Ω → ℕ → ℝ := fun ω n ↦
    ‖∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ)‖ /
      Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ)))
  have h_upper_q : ∀ k : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      seq ω n ≤ (1 + 1 / ((k : ℝ) + 1)) * Real.sqrt V := fun k ↦ by
    have hε : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
    filter_upwards [hind.ae_eventually_norm_sum_range_sub_le hident hLp0 hε] with ω hω
    filter_upwards [hω, eventually_two_mul_log_log_pos, eventually_ge_atTop 21] with n hn hden hn21
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hll_pos : 0 < Real.log (Real.log (n : ℝ)) :=
      lt_trans zero_lt_one (one_lt_log_log_of_twenty_one_le hn21)
    have hsplit : Real.sqrt (2 * V * (n : ℝ) * Real.log (Real.log (n : ℝ))) =
        Real.sqrt V * Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
      rw [show 2 * V * (n : ℝ) * Real.log (Real.log (n : ℝ)) =
          V * (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) by ring,
        Real.sqrt_mul hV_nn]
    rw [hsplit] at hn
    exact (div_le_iff₀ hden).mpr (by linarith)
  filter_upwards [ae_all_iff.mpr h_upper_q] with ω h_uq
  have hb_ge : atTop.IsBoundedUnder (· ≥ ·) (seq ω) :=
    ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun _ ↦
      div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))⟩
  have hle_k : ∀ k : ℕ, limsup (seq ω) atTop ≤ (1 + 1 / ((k : ℝ) + 1)) * Real.sqrt V :=
    fun k ↦ limsup_le_of_le hb_ge.isCoboundedUnder_le (h_uq k)
  have htend : Tendsto (fun k : ℕ ↦ (1 + 1 / ((k : ℝ) + 1)) * Real.sqrt V) atTop
      (𝓝 (Real.sqrt V)) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [add_zero, one_mul] using (h1.const_add 1).mul_const (Real.sqrt V)
  exact ge_of_tendsto htend (Eventually.of_forall hle_k)

/-- **Finite-dimensional Hartman–Wintner `ℝ` `limsup` upper bound (second-moment form)**:
almost surely, `limsup_{n → ∞} ‖∑ i < n, (X i ω - ∫ X 0 ∂μ)‖ / √(2 * n * log (log n)) ≤
  √(∫ ‖X 0‖² ∂μ)`. -/
theorem ae_limsup_norm_sum_range_sub_div_le_second_moment {X : ℕ → Ω → E}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLp0 : MemLp (X 0) 2 μ) :
    ∀ᵐ ω ∂μ,
      limsup (fun n : ℕ ↦
        ‖∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ)‖ /
          Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop ≤
        Real.sqrt (∫ ω', ‖X 0 ω'‖ ^ 2 ∂μ) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have hsq_le : Real.sqrt (∫ ω', ‖X 0 ω' - ∫ ω'', X 0 ω'' ∂μ‖ ^ 2 ∂μ) ≤
      Real.sqrt (∫ ω', ‖X 0 ω'‖ ^ 2 ∂μ) :=
    Real.sqrt_le_sqrt (integral_norm_sub_integral_sq_le hLp0)
  filter_upwards [hind.ae_limsup_norm_sum_range_sub_div_le hident hLp0] with ω hω
  exact hω.trans hsq_le

/-- **Finite-dimensional Hartman–Wintner `ℝ` `limsup` upper bound (centered form)**:
specialization of `ae_limsup_norm_sum_range_sub_div_le` when `∫ ω, X 0 ω ∂μ = 0`. -/
theorem ae_limsup_norm_sum_range_div_le {X : ℕ → Ω → E}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLp0 : MemLp (X 0) 2 μ) (hmean0 : ∫ ω, X 0 ω ∂μ = 0) :
    ∀ᵐ ω ∂μ,
      limsup (fun n : ℕ ↦
        ‖∑ i ∈ Finset.range n, X i ω‖ /
          Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop ≤
        Real.sqrt (∫ ω', ‖X 0 ω'‖ ^ 2 ∂μ) := by
  simpa only [hmean0, sub_zero] using
    hind.ae_limsup_norm_sum_range_sub_div_le hident hLp0

end iIndepFun

end FiniteDimBounds

/-! ### 2. Nontrivial positive and sharpness witnesses in `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- **Finite-dimensional Hartman–Wintner sharpness witness**: on a `[Nontrivial]` probability space
carrying mutually independent, identically distributed `EuclideanSpace ℝ (Fin 2)`-valued
Rademacher steps along the first standard basis vector, `∫ X 0 ∂μ = 0`, `∫ ‖X 0‖² ∂μ = 1`, and the
`limsup` upper bound `√(∫ ‖X 0‖² ∂μ) = 1` is attained with exact equality almost surely. -/
private theorem exists_nontrivial_finiteDim_hartman_wintner_sharpness_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (_ : Nontrivial Ω),
      iIndepFun X μ ∧ (∀ i, IdentDistrib (X i) (X 0) μ μ) ∧ MemLp (X 0) 2 μ ∧
        (∫ ω, X 0 ω ∂μ = 0) ∧ (∫ ω, ‖X 0 ω‖ ^ 2 ∂μ = 1) ∧
        (∀ᵐ ω ∂μ,
          limsup (fun n : ℕ ↦
            ‖∑ i ∈ Finset.range n, X i ω‖ /
              Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop = 1) := by
  let ρ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by
    simpa only [e0] using (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ x • e0
  have hφ_cont : Continuous φ := continuous_id.smul continuous_const
  let X : ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ φ (ω i)
  have hindR : iIndepFun (fun i (ω : ℕ → ℝ) ↦ ω i) μ :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hind : iIndepFun X μ :=
    hindR.comp (fun _ ↦ φ) (fun _ ↦ hφ_cont.measurable)
  have hidentR : ∀ i, IdentDistrib (fun ω : ℕ → ℝ ↦ ω i) (fun ω : ℕ → ℝ ↦ ω 0) μ μ := fun i ↦
    Measure.identDistrib_eval_infinitePi ρ i 0
  have hident : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i ↦
    (hidentR i).comp hφ_cont.measurable
  have hmap0 : Measure.map (fun ω : ℕ → ℝ ↦ ω 0) μ = ρ :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ ρ) 0
  have hX0_meas : Measurable (X 0) := hφ_cont.measurable.comp (measurable_pi_apply 0)
  have hsq_eq : ∀ ω : ℕ → ℝ, ‖X 0 ω‖ ^ 2 = (ω 0) ^ 2 := fun ω ↦ by
    simp only [X, φ, norm_smul, he0_norm, mul_one, Real.norm_eq_abs, sq_abs]
  have hsq_int : Integrable (fun ω : ℕ → ℝ ↦ ‖X 0 ω‖ ^ 2) μ := by
    simp only [hsq_eq]
    have hcomp : Integrable (fun x : ℝ ↦ x ^ 2) (Measure.map (fun ω : ℕ → ℝ ↦ ω 0) μ) := by
      rw [hmap0]
      exact TauCeti.Probability.integrable_pow_rademacherMeasure 2
    exact (integrable_map_measure hcomp.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mp hcomp
  have hLp0 : MemLp (X 0) 2 μ :=
    (memLp_two_iff_integrable_sq_norm hX0_meas.aestronglyMeasurable).mpr hsq_int
  have hmeanR : ∫ ω : ℕ → ℝ, ω 0 ∂μ = 0 := by
    have h1 := integral_map (μ := μ) (φ := fun ω : ℕ → ℝ ↦ ω 0)
      (measurable_pi_apply 0).aemeasurable measurable_id.aestronglyMeasurable
    rw [hmap0] at h1
    exact h1.symm.trans TauCeti.Probability.integral_id_rademacherMeasure
  have hmean0 : ∫ ω, X 0 ω ∂μ = 0 := by
    simp only [X, φ, integral_smul_const, hmeanR, zero_smul]
  have hsqR : ∫ ω : ℕ → ℝ, (ω 0) ^ 2 ∂μ = 1 := by
    have h1 := integral_map (μ := μ) (φ := fun ω : ℕ → ℝ ↦ ω 0) (f := fun x : ℝ ↦ x ^ 2)
      (measurable_pi_apply 0).aemeasurable (continuous_pow 2).measurable.aestronglyMeasurable
    rw [hmap0] at h1
    exact h1.symm.trans ((TauCeti.Probability.integral_pow_rademacherMeasure 2).trans (by norm_num))
  have hvarR : Var[fun ω : ℕ → ℝ ↦ ω 0; μ] = 1 := by
    rw [variance_eq_integral (measurable_pi_apply 0).aemeasurable]
    simpa only [hmeanR, sub_zero] using hsqR
  have hvarR_ne : Var[fun ω : ℕ → ℝ ↦ ω 0; μ] ≠ 0 := by rw [hvarR]; exact one_ne_zero
  have hvar0 : ∫ ω, ‖X 0 ω‖ ^ 2 ∂μ = 1 := by
    simp only [hsq_eq]
    exact hsqR
  have h_ae_eq : ∀ᵐ ω ∂μ,
      limsup (fun n : ℕ ↦
        ‖∑ i ∈ Finset.range n, X i ω‖ /
          Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop = 1 := by
    filter_upwards [hind.ae_limsup_norm_sum_range_div_le hident hLp0 hmean0,
      hind.ae_isBoundedUnder_norm_sum_range_div hident hLp0 hmean0,
      ae_hartman_wintner_rademacher_infinitePi,
      hindR.ae_isBoundedUnder_sum_range_div hidentR hmeanR hvarR_ne]
      with ω h_ub h_bdd h_rad h_rad_bdd
    rw [hvarR, mul_one] at h_rad_bdd
    refine le_antisymm ?_ ?_
    · simpa only [hvar0, Real.sqrt_one] using h_ub
    · have hnorm_ge : ∀ n : ℕ,
          (∑ i ∈ Finset.range n, ω i) /
              Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) ≤
            ‖∑ i ∈ Finset.range n, X i ω‖ /
              Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) := fun n ↦ by
        refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        have hsum_eq : ∑ i ∈ Finset.range n, X i ω = (∑ i ∈ Finset.range n, ω i) • e0 := by
          simp only [X, φ, Finset.sum_smul]
        rw [hsum_eq, norm_smul, he0_norm, mul_one, Real.norm_eq_abs]
        exact le_abs_self _
      exact h_rad.1.ge.trans
        (limsup_le_limsup (Eventually.of_forall hnorm_ge) h_rad_bdd.2.isCoboundedUnder_le h_bdd.1)
  exact ⟨ℕ → ℝ, inferInstance, μ, inferInstance, X, inferInstance,
    hind, hident, hLp0, hmean0, hvar0, h_ae_eq⟩

/-- **Finite-dimensional Hartman–Wintner full-rank zero-mean witness**: on a `[Nontrivial]`
probability space carrying mutually independent, identically distributed
`EuclideanSpace ℝ (Fin 2)`-valued vectors with two independent Rademacher coordinates,
`∫ X 0 ∂μ = 0`, `∫ ‖X 0‖² ∂μ = 2`, and almost surely
`1 ≤ limsup_{n → ∞} ‖∑ i < n, X i ω‖ / √(2 * n * log (log n)) ≤ √2`. -/
private theorem exists_nontrivial_finiteDim_hartman_wintner_zero_mean_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (_ : Nontrivial Ω),
      iIndepFun X μ ∧ (∀ i, IdentDistrib (X i) (X 0) μ μ) ∧ MemLp (X 0) 2 μ ∧
        (∫ ω, X 0 ω ∂μ = 0) ∧ (∫ ω, ‖X 0 ω‖ ^ 2 ∂μ = 2) ∧
        (∀ᵐ ω ∂μ,
          1 ≤ limsup (fun n : ℕ ↦
            ‖∑ i ∈ Finset.range n, X i ω‖ /
              Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop ∧
          limsup (fun n : ℕ ↦
            ‖∑ i ∈ Finset.range n, X i ω‖ /
              Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop ≤ Real.sqrt 2) := by
  let ρ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let ρ₂ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ ρ
  let μ : Measure (ℕ → Fin 2 → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ₂
  let ψ : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have hψ_cont : Continuous ψ := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous
  let X : ℕ → (ℕ → Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ ψ (ω i)
  have hind : iIndepFun X μ :=
    (iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id).comp
      (fun _ ↦ ψ) (fun _ ↦ hψ_cont.measurable)
  have hident : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i ↦
    (Measure.identDistrib_eval_infinitePi ρ₂ i 0).comp hψ_cont.measurable
  have hmap_i : ∀ i, Measure.map (fun ω : ℕ → Fin 2 → ℝ ↦ ω i) μ = ρ₂ := fun i ↦
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ ρ₂) i
  have hcoord_map_i : ∀ i (j : Fin 2),
      Measure.map (fun ω : ℕ → Fin 2 → ℝ ↦ ω i j) μ = ρ := fun i j ↦ by
    have h1 : (fun ω : ℕ → Fin 2 → ℝ ↦ ω i j) = (fun x : Fin 2 → ℝ ↦ x j) ∘
        (fun ω : ℕ → Fin 2 → ℝ ↦ ω i) := rfl
    rw [h1, ← Measure.map_map (measurable_pi_apply j) (measurable_pi_apply i), hmap_i i]
    simpa only [measure_univ, Finset.prod_const_one, one_smul] using
      Measure.pi_map_eval (fun _ : Fin 2 ↦ ρ) j
  have hcoord_sq_int : ∀ j : Fin 2, Integrable (fun ω : ℕ → Fin 2 → ℝ ↦ (ω 0 j) ^ 2) μ := fun j ↦ by
    have hcomp : Integrable (fun x : ℝ ↦ x ^ 2)
        (Measure.map (fun ω : ℕ → Fin 2 → ℝ ↦ ω 0 j) μ) := by
      rw [hcoord_map_i 0 j]
      exact TauCeti.Probability.integrable_pow_rademacherMeasure 2
    exact (integrable_map_measure hcomp.aestronglyMeasurable
      ((measurable_pi_apply j).comp (measurable_pi_apply 0)).aemeasurable).mp hcomp
  have hnorm_sq_eq : ∀ ω : ℕ → Fin 2 → ℝ, ‖X 0 ω‖ ^ 2 = (ω 0 0) ^ 2 + (ω 0 1) ^ 2 := fun ω ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, X, ψ, Real.norm_eq_abs, sq_abs]
    rfl
  have hX0_meas : Measurable (X 0) := hψ_cont.measurable.comp (measurable_pi_apply 0)
  have hLp0 : MemLp (X 0) 2 μ := by
    refine (memLp_two_iff_integrable_sq_norm hX0_meas.aestronglyMeasurable).mpr ?_
    simp only [hnorm_sq_eq]
    exact (hcoord_sq_int 0).add (hcoord_sq_int 1)
  have hmean0 : ∫ ω, X 0 ω ∂μ = 0 := by
    have hcoord_zero : ∀ j : Fin 2, ∫ ω : ℕ → Fin 2 → ℝ, ω 0 j ∂μ = 0 := fun j ↦ by
      have h1 := integral_map (μ := μ) (φ := fun ω : ℕ → Fin 2 → ℝ ↦ ω 0 j) (f := id)
        ((measurable_pi_apply j).comp (measurable_pi_apply 0)).aemeasurable
        measurable_id.aestronglyMeasurable
      rw [hcoord_map_i 0 j] at h1
      exact h1.symm.trans TauCeti.Probability.integral_id_rademacherMeasure
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    apply b.repr.injective
    ext j
    simp only [OrthonormalBasis.repr_apply_apply, map_zero, PiLp.zero_apply]
    rw [← integral_inner (hLp0.integrable one_le_two) (b j)]
    have hinner_eq : ∀ ω : ℕ → Fin 2 → ℝ, ⟪b j, X 0 ω⟫ = ω 0 j := fun ω ↦ by
      simp only [b, EuclideanSpace.basisFun_apply, X, ψ]
      rw [EuclideanSpace.inner_single_left]
      simp only [one_mul, starRingEnd_apply, star_one]
      rfl
    simp_rw [hinner_eq]
    exact hcoord_zero j
  have hvar0 : ∫ ω, ‖X 0 ω‖ ^ 2 ∂μ = 2 := by
    have hcoord_sq_val : ∀ j : Fin 2, ∫ ω : ℕ → Fin 2 → ℝ, (ω 0 j) ^ 2 ∂μ = 1 := fun j ↦ by
      have h1 := integral_map (μ := μ) (φ := fun ω : ℕ → Fin 2 → ℝ ↦ ω 0 j)
        (f := fun x : ℝ ↦ x ^ 2)
        ((measurable_pi_apply j).comp (measurable_pi_apply 0)).aemeasurable
        (continuous_pow 2).measurable.aestronglyMeasurable
      rw [hcoord_map_i 0 j] at h1
      exact h1.symm.trans
        ((TauCeti.Probability.integral_pow_rademacherMeasure 2).trans (by norm_num))
    simp only [hnorm_sq_eq]
    rw [integral_add (hcoord_sq_int 0) (hcoord_sq_int 1), hcoord_sq_val 0, hcoord_sq_val 1]
    norm_num
  let Y0 : ℕ → (ℕ → Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i 0
  have hindY0 : iIndepFun Y0 μ :=
    (iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id).comp
      (fun _ (x : Fin 2 → ℝ) ↦ x 0) (fun _ ↦ measurable_pi_apply 0)
  have hY0_meas : ∀ i, Measurable (Y0 i) := fun i ↦
    (measurable_pi_apply 0).comp (measurable_pi_apply i)
  have hidentY0 : ∀ i, IdentDistrib (Y0 i) (Y0 0) μ μ := fun i ↦
    (Measure.identDistrib_eval_infinitePi ρ₂ i 0).comp (measurable_pi_apply 0)
  have hmeanY0 : ∫ ω, Y0 0 ω ∂μ = 0 := by
    have h1 := integral_map (μ := μ) (φ := fun ω : ℕ → Fin 2 → ℝ ↦ ω 0 0) (f := id)
      (hY0_meas 0).aemeasurable measurable_id.aestronglyMeasurable
    rw [hcoord_map_i 0 0] at h1
    exact h1.symm.trans TauCeti.Probability.integral_id_rademacherMeasure
  have hsqY0 : ∫ ω, Y0 0 ω ^ 2 ∂μ = 1 := by
    have h1 := integral_map (μ := μ) (φ := fun ω : ℕ → Fin 2 → ℝ ↦ ω 0 0) (f := fun x : ℝ ↦ x ^ 2)
      (hY0_meas 0).aemeasurable (continuous_pow 2).measurable.aestronglyMeasurable
    rw [hcoord_map_i 0 0] at h1
    exact h1.symm.trans
      ((TauCeti.Probability.integral_pow_rademacherMeasure 2).trans (by norm_num))
  have hvarY0 : Var[Y0 0; μ] = 1 := by
    rw [variance_eq_integral (hY0_meas 0).aemeasurable]
    simpa only [hmeanY0, sub_zero] using hsqY0
  have hvarY0_ne : Var[Y0 0; μ] ≠ 0 := by rw [hvarY0]; exact one_ne_zero
  have h_ae : ∀ᵐ ω ∂μ,
      1 ≤ limsup (fun n : ℕ ↦
        ‖∑ i ∈ Finset.range n, X i ω‖ /
          Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop ∧
      limsup (fun n : ℕ ↦
        ‖∑ i ∈ Finset.range n, X i ω‖ /
          Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop ≤ Real.sqrt 2 := by
    filter_upwards [hind.ae_limsup_norm_sum_range_div_le hident hLp0 hmean0,
      hind.ae_isBoundedUnder_norm_sum_range_div hident hLp0 hmean0,
      hindY0.ae_limsup_sum_range_div_eq_one hidentY0 hmeanY0 hvarY0_ne,
      hindY0.ae_isBoundedUnder_sum_range_div hidentY0 hmeanY0 hvarY0_ne]
      with ω h_ub h_bdd h_y1 h_y1_bdd
    rw [hvar0] at h_ub
    rw [hvarY0, mul_one] at h_y1 h_y1_bdd
    refine ⟨?_, h_ub⟩
    have hle : ∀ n : ℕ,
        (∑ i ∈ Finset.range n, Y0 i ω) / Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) ≤
          ‖∑ i ∈ Finset.range n, X i ω‖ /
            Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) := fun n ↦ by
      refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      have hcoord0 : (∑ i ∈ Finset.range n, X i ω) 0 = ∑ i ∈ Finset.range n, Y0 i ω := by
        simp only [WithLp.ofLp_sum, Finset.sum_apply, X, ψ, Y0]
        rfl
      calc ∑ i ∈ Finset.range n, Y0 i ω
          ≤ |∑ i ∈ Finset.range n, Y0 i ω| := le_abs_self _
        _ = ‖(∑ i ∈ Finset.range n, X i ω) 0‖ := by rw [hcoord0, Real.norm_eq_abs]
        _ ≤ ‖∑ i ∈ Finset.range n, X i ω‖ := PiLp.norm_apply_le _ 0
    exact h_y1.ge.trans
      (limsup_le_limsup (Eventually.of_forall hle) h_y1_bdd.2.isCoboundedUnder_le h_bdd.1)
  exact ⟨ℕ → Fin 2 → ℝ, inferInstance, μ, inferInstance, X, inferInstance,
    hind, hident, hLp0, hmean0, hvar0, h_ae⟩

end Witnesses

end ProbabilityTheory

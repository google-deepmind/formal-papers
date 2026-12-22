module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Scalar Rootfinding Steps and Order $1 + \sqrt{3}$ Two-Step Error Recurrences

Field-generic scalar Newton and secant operators together with linear and super-quadratic two-step
error recurrence analysis of order $1 + \sqrt{3}$:

1. **Scalar Newton and secant steps**: `newtonScalarStep` and `secantScalarStep` over an
   arbitrary field `K`, with symmetry `secantScalarStep_symm` when `f x₀ ≠ f x₁`.
2. **Linear two-step recurrence**: the characteristic root `twoStepOrder = 1 + √3` and conjugate
   `twoStepConjugate = 1 - √3` of `p ^ 2 = 2 * p + 2`, closed-form Binet representation
   `linearRecurrenceTwo_eq_binet`, and ratio limits `tendsto_linearRecurrenceTwo_div_succ` for
   `a (n + 2) = 2 * (a (n + 1) + a n)`.
3. **Super-quadratic recurrence convergence and exact order limits**: decay bounds
   `exists_decay_of_mul_sq_recurrence` under `|e (n + 2)| ≤ C * (|e n| * |e (n + 1)|) ^ 2` when
   `max |e 0| |e 1| < C ^ (-1 / 3)`, asymptotic Q-order and R-order `1 + √3` limits with
   asymptotic factor `L ^ (1 / √3)`, and the boundary counterexample
   `not_tendsto_zero_of_mul_sq_boundary` at `C = 1`.

## Main declarations

- `NumericalAnalysis.NonlinearEquations.newtonScalarStep`
- `NumericalAnalysis.NonlinearEquations.secantScalarStep`
- `NumericalAnalysis.NonlinearEquations.secantScalarStep_symm`
- `NumericalAnalysis.NonlinearEquations.twoStepOrder`
- `NumericalAnalysis.NonlinearEquations.twoStepConjugate`
- `NumericalAnalysis.NonlinearEquations.twoStepOrder_sq`
- `NumericalAnalysis.NonlinearEquations.twoStepConjugate_sq`
- `NumericalAnalysis.NonlinearEquations.linearRecurrenceTwo`
- `NumericalAnalysis.NonlinearEquations.linearRecurrenceTwo_eq_binet`
- `NumericalAnalysis.NonlinearEquations.tendsto_linearRecurrenceTwo_div_pow`
- `NumericalAnalysis.NonlinearEquations.tendsto_linearRecurrenceTwo_div_succ`
- `NumericalAnalysis.NonlinearEquations.abs_le_of_mul_sq_recurrence`
- `NumericalAnalysis.NonlinearEquations.exists_decay_of_mul_sq_recurrence`
- `NumericalAnalysis.NonlinearEquations.tendsto_abs_div_rpow_twoStepOrder_of_mul_sq_asymptotic`
- `NumericalAnalysis.NonlinearEquations.tendsto_log_div_of_mul_sq_asymptotic`
- `NumericalAnalysis.NonlinearEquations.tendsto_rpow_neg_log_of_mul_sq_asymptotic`
- `NumericalAnalysis.NonlinearEquations.not_tendsto_zero_of_mul_sq_boundary`

## References

* Robert M. Corless, *Inverse Cubic Iteration*, arXiv:2007.06571 (2020) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped Topology

namespace NumericalAnalysis.NonlinearEquations

/-! ### 1. Field-Generic Scalar Newton and Secant Steps -/

section ScalarSteps

variable {K : Type*} [Field K]

/-- Scalar Newton step `x - f x / f' x`. -/
def newtonScalarStep (f f' : K → K) (x : K) : K :=
  x - f x / f' x

/-- Definitional unfolding of `newtonScalarStep`. -/
theorem newtonScalarStep_def (f f' : K → K) :
    newtonScalarStep f f' = fun x ↦ x - f x / f' x :=
  rfl

/-- Evaluation of `newtonScalarStep` at `x`. -/
@[simp, grind =]
theorem newtonScalarStep_apply (f f' : K → K) (x : K) :
    newtonScalarStep f f' x = x - f x / f' x :=
  rfl

/-- Scalar secant step `x₁ - f x₁ * (x₁ - x₀) / (f x₁ - f x₀)`. -/
def secantScalarStep (f : K → K) (x₀ x₁ : K) : K :=
  x₁ - f x₁ * (x₁ - x₀) / (f x₁ - f x₀)

/-- Definitional unfolding of `secantScalarStep`. -/
theorem secantScalarStep_def (f : K → K) :
    secantScalarStep f = fun x₀ x₁ ↦ x₁ - f x₁ * (x₁ - x₀) / (f x₁ - f x₀) :=
  rfl

/-- Evaluation of `secantScalarStep` at `x₀, x₁`. -/
@[simp, grind =]
theorem secantScalarStep_apply (f : K → K) (x₀ x₁ : K) :
    secantScalarStep f x₀ x₁ = x₁ - f x₁ * (x₁ - x₀) / (f x₁ - f x₀) :=
  rfl

/-- Symmetry of the scalar secant step when `f x₀ ≠ f x₁`. -/
theorem secantScalarStep_symm (f : K → K) {x₀ x₁ : K} (hy : f x₀ ≠ f x₁) :
    secantScalarStep f x₀ x₁ = secantScalarStep f x₁ x₀ := by
  have h01 : f x₀ - f x₁ ≠ 0 := sub_ne_zero.mpr hy
  have h10 : f x₁ - f x₀ ≠ 0 := sub_ne_zero.mpr hy.symm
  simp only [secantScalarStep_apply]
  field_simp [h01, h10]
  ring

end ScalarSteps

/-! ### 2. Order $1 + \sqrt{3}$ Two-Step Linear and Super-Quadratic Recurrences -/

section OrderAnalysis

/-- Asymptotic convergence order `1 + √3`, the positive root of `p ^ 2 = 2 * p + 2`. -/
noncomputable def twoStepOrder : ℝ :=
  1 + √3

/-- Definitional unfolding of `twoStepOrder`. -/
theorem twoStepOrder_def : twoStepOrder = 1 + √3 :=
  rfl

/-- Algebraic conjugate root `1 - √3` of `q ^ 2 = 2 * q + 2`. -/
noncomputable def twoStepConjugate : ℝ :=
  1 - √3

/-- Definitional unfolding of `twoStepConjugate`. -/
theorem twoStepConjugate_def : twoStepConjugate = 1 - √3 :=
  rfl

/-- Characteristic quadratic identity `twoStepOrder ^ 2 = 2 * twoStepOrder + 2`. -/
theorem twoStepOrder_sq : twoStepOrder ^ 2 = 2 * twoStepOrder + 2 := by
  rw [twoStepOrder_def]
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]
  ring

/-- Characteristic quadratic identity `twoStepConjugate ^ 2 = 2 * twoStepConjugate + 2`. -/
theorem twoStepConjugate_sq : twoStepConjugate ^ 2 = 2 * twoStepConjugate + 2 := by
  rw [twoStepConjugate_def]
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]
  ring

/-- Sum of the characteristic roots `twoStepOrder + twoStepConjugate = 2`. -/
theorem twoStepOrder_add_twoStepConjugate : twoStepOrder + twoStepConjugate = 2 := by
  rw [twoStepOrder_def, twoStepConjugate_def]
  ring

/-- Product of the characteristic roots `twoStepOrder * twoStepConjugate = -2`. -/
theorem twoStepOrder_mul_twoStepConjugate : twoStepOrder * twoStepConjugate = -2 := by
  rw [twoStepOrder_def, twoStepConjugate_def]
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]
  ring

/-- Difference of the characteristic roots `twoStepOrder - twoStepConjugate = 2 * √3`. -/
theorem twoStepOrder_sub_twoStepConjugate : twoStepOrder - twoStepConjugate = 2 * √3 := by
  rw [twoStepOrder_def, twoStepConjugate_def]
  ring

/-- Strict positivity `0 < twoStepOrder`. -/
theorem twoStepOrder_pos : 0 < twoStepOrder := by
  rw [twoStepOrder_def]
  positivity

/-- Lower bound `2 < twoStepOrder`, showing super-quadratic convergence order. -/
theorem two_lt_twoStepOrder : 2 < twoStepOrder := by
  have h1 : (1 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [twoStepOrder_def]
  linarith

/-- Upper bound `twoStepOrder < 3`. -/
theorem twoStepOrder_lt_three : twoStepOrder < 3 := by
  have h2 : √3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [twoStepOrder_def]
  linarith

/-- Contraction bound `|twoStepConjugate| < 1` for the conjugate characteristic root. -/
theorem abs_twoStepConjugate_lt_one : |twoStepConjugate| < 1 := by
  have h1 : (1 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [twoStepConjugate_def, abs_sub_lt_iff]
  constructor <;> linarith

/-- Decimal lower bound `2.732 < twoStepOrder`. -/
theorem twoStepOrder_gt_decimal : (2732 : ℝ) / 1000 < twoStepOrder := by
  have h : (1732 : ℝ) / 1000 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [twoStepOrder_def]
  linarith

/-- Decimal upper bound `twoStepOrder < 2.733`. -/
theorem twoStepOrder_lt_decimal : twoStepOrder < (2733 : ℝ) / 1000 := by
  have h : √3 < (1733 : ℝ) / 1000 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [twoStepOrder_def]
  linarith

/-- Homogeneous second-order linear recurrence `a (n + 2) = 2 * (a (n + 1) + a n)` governing
exponent growth under `|e (n + 2)| ≈ C * (|e n| * |e (n + 1)|) ^ 2`. -/
def linearRecurrenceTwo (a₀ a₁ : ℝ) : ℕ → ℝ
  | 0 => a₀
  | 1 => a₁
  | n + 2 => 2 * (linearRecurrenceTwo a₀ a₁ (n + 1) + linearRecurrenceTwo a₀ a₁ n)

/-- Initial term `linearRecurrenceTwo a₀ a₁ 0 = a₀`. -/
@[simp]
theorem linearRecurrenceTwo_zero (a₀ a₁ : ℝ) :
    linearRecurrenceTwo a₀ a₁ 0 = a₀ :=
  rfl

/-- Second term `linearRecurrenceTwo a₀ a₁ 1 = a₁`. -/
@[simp]
theorem linearRecurrenceTwo_one (a₀ a₁ : ℝ) :
    linearRecurrenceTwo a₀ a₁ 1 = a₁ :=
  rfl

/-- Two-step recurrence relation for `linearRecurrenceTwo`. -/
@[simp]
theorem linearRecurrenceTwo_succ_succ (a₀ a₁ : ℝ) (n : ℕ) :
    linearRecurrenceTwo a₀ a₁ (n + 2) =
      2 * (linearRecurrenceTwo a₀ a₁ (n + 1) + linearRecurrenceTwo a₀ a₁ n) :=
  rfl

/-- Binet closed-form representation of `linearRecurrenceTwo a₀ a₁ n` in terms of `twoStepOrder`
and `twoStepConjugate`. -/
theorem linearRecurrenceTwo_eq_binet (a₀ a₁ : ℝ) (n : ℕ) :
    linearRecurrenceTwo a₀ a₁ n =
      ((a₁ - twoStepConjugate * a₀) * twoStepOrder ^ n +
        (twoStepOrder * a₀ - a₁) * twoStepConjugate ^ n) / (2 * √3) := by
  have hsq : √3 ≠ 0 := by positivity
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [linearRecurrenceTwo_zero, pow_zero, mul_one]
    have hsub : (a₁ - twoStepConjugate * a₀) + (twoStepOrder * a₀ - a₁) =
        (twoStepOrder - twoStepConjugate) * a₀ := by ring
    rw [hsub, twoStepOrder_sub_twoStepConjugate]
    field_simp [hsq]
  | one =>
    simp only [linearRecurrenceTwo_one, pow_one]
    have hsub : (a₁ - twoStepConjugate * a₀) * twoStepOrder +
        (twoStepOrder * a₀ - a₁) * twoStepConjugate =
        (twoStepOrder - twoStepConjugate) * a₁ := by ring
    rw [hsub, twoStepOrder_sub_twoStepConjugate]
    field_simp [hsq]
  | more n ih0 ih1 =>
    rw [linearRecurrenceTwo_succ_succ, ih0, ih1]
    have hp : twoStepOrder ^ (n + 2) = 2 * (twoStepOrder ^ (n + 1) + twoStepOrder ^ n) := by
      rw [pow_add, twoStepOrder_sq]
      ring
    have hq : twoStepConjugate ^ (n + 2) =
        2 * (twoStepConjugate ^ (n + 1) + twoStepConjugate ^ n) := by
      rw [pow_add, twoStepConjugate_sq]
      ring
    rw [hp, hq]
    ring

/-- Asymptotic normalization: `linearRecurrenceTwo a₀ a₁ n / twoStepOrder ^ n` converges to
`(a₁ - twoStepConjugate * a₀) / (2 * √3)`. -/
theorem tendsto_linearRecurrenceTwo_div_pow (a₀ a₁ : ℝ) :
    Tendsto (fun n ↦ linearRecurrenceTwo a₀ a₁ n / twoStepOrder ^ n) atTop
      (𝓝 ((a₁ - twoStepConjugate * a₀) / (2 * √3))) := by
  have hp_ne : twoStepOrder ≠ 0 := twoStepOrder_pos.ne'
  have hrew : (fun n ↦ linearRecurrenceTwo a₀ a₁ n / twoStepOrder ^ n) =
      fun n ↦ ((a₁ - twoStepConjugate * a₀) +
        (twoStepOrder * a₀ - a₁) * (twoStepConjugate / twoStepOrder) ^ n) / (2 * √3) := by
    ext n
    rw [linearRecurrenceTwo_eq_binet, div_pow]
    field_simp [hp_ne]
  rw [hrew]
  have hratio_lt : |twoStepConjugate / twoStepOrder| < 1 := by
    rw [abs_div, abs_of_pos twoStepOrder_pos, div_lt_one twoStepOrder_pos]
    linarith [abs_twoStepConjugate_lt_one, two_lt_twoStepOrder]
  have hpow : Tendsto (fun n ↦ (twoStepConjugate / twoStepOrder) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_iff.mpr hratio_lt
  have hnum : Tendsto (fun n ↦ (a₁ - twoStepConjugate * a₀) +
      (twoStepOrder * a₀ - a₁) * (twoStepConjugate / twoStepOrder) ^ n) atTop
      (𝓝 (a₁ - twoStepConjugate * a₀)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hpow)
  exact hnum.div_const (2 * √3)

/-- Ratio limit `linearRecurrenceTwo a₀ a₁ (n + 1) / linearRecurrenceTwo a₀ a₁ n → twoStepOrder`
whenever `a₁ ≠ twoStepConjugate * a₀`. -/
theorem tendsto_linearRecurrenceTwo_div_succ {a₀ a₁ : ℝ} (h : a₁ ≠ twoStepConjugate * a₀) :
    Tendsto (fun n ↦ linearRecurrenceTwo a₀ a₁ (n + 1) / linearRecurrenceTwo a₀ a₁ n)
      atTop (𝓝 twoStepOrder) := by
  have hp_ne : twoStepOrder ≠ 0 := twoStepOrder_pos.ne'
  have hsqrt : (2 : ℝ) * √3 ≠ 0 := by positivity
  set L : ℝ := (a₁ - twoStepConjugate * a₀) / (2 * √3)
  have hL : L ≠ 0 := div_ne_zero (sub_ne_zero.mpr h) hsqrt
  have hrew : (fun n ↦ linearRecurrenceTwo a₀ a₁ (n + 1) / linearRecurrenceTwo a₀ a₁ n) =
      fun n ↦ (twoStepOrder * (linearRecurrenceTwo a₀ a₁ (n + 1) / twoStepOrder ^ (n + 1))) /
        (linearRecurrenceTwo a₀ a₁ n / twoStepOrder ^ n) := by
    ext n
    rw [pow_succ']
    by_cases hn : linearRecurrenceTwo a₀ a₁ n = 0
    · simp [hn]
    · field_simp [hp_ne, hn]
  rw [hrew]
  have h1 : Tendsto (fun n ↦ linearRecurrenceTwo a₀ a₁ (n + 1) / twoStepOrder ^ (n + 1))
      atTop (𝓝 L) :=
    (tendsto_linearRecurrenceTwo_div_pow a₀ a₁).comp (tendsto_add_atTop_nat 1)
  have hnum : Tendsto (fun n ↦ twoStepOrder *
      (linearRecurrenceTwo a₀ a₁ (n + 1) / twoStepOrder ^ (n + 1))) atTop
      (𝓝 (twoStepOrder * L)) :=
    tendsto_const_nhds.mul h1
  have hdiv : Tendsto (fun n ↦
      twoStepOrder * (linearRecurrenceTwo a₀ a₁ (n + 1) / twoStepOrder ^ (n + 1)) /
        (linearRecurrenceTwo a₀ a₁ n / twoStepOrder ^ n)) atTop (𝓝 (twoStepOrder * L / L)) :=
    hnum.div (tendsto_linearRecurrenceTwo_div_pow a₀ a₁) hL
  simpa [mul_div_cancel_right₀ twoStepOrder hL] using hdiv

/-- Explicit order-`1 + √3` error bound under the two-step super-quadratic recurrence
`|e (n + 2)| ≤ C * (|e n| * |e (n + 1)|) ^ 2`. -/
theorem abs_le_of_mul_sq_recurrence {e : ℕ → ℝ} {C δ : ℝ} (hC : 0 < C) (hδ : 0 ≤ δ)
    (h0 : C ^ ((1 : ℝ) / 3) * |e 0| ≤ δ)
    (h1 : C ^ ((1 : ℝ) / 3) * |e 1| ≤ δ ^ twoStepOrder)
    (hrec : ∀ n, |e (n + 2)| ≤ C * (|e n| * |e (n + 1)|) ^ 2) :
    ∀ n, C ^ ((1 : ℝ) / 3) * |e n| ≤ δ ^ (twoStepOrder ^ n) := by
  let u : ℕ → ℝ := fun n ↦ C ^ ((1 : ℝ) / 3) * |e n|
  have h3 : (C ^ ((1 : ℝ) / 3)) ^ 3 = C := by
    rw [← Real.rpow_natCast (C ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hC.le]
    norm_num
  have hstep : ∀ n, u (n + 2) ≤ (u n * u (n + 1)) ^ 2 := by
    intro n
    calc
      u (n + 2) = C ^ ((1 : ℝ) / 3) * |e (n + 2)| := rfl
      _ ≤ C ^ ((1 : ℝ) / 3) * (C * (|e n| * |e (n + 1)|) ^ 2) :=
        mul_le_mul_of_nonneg_left (hrec n) (Real.rpow_nonneg hC.le _)
      _ = C ^ ((1 : ℝ) / 3) * ((C ^ ((1 : ℝ) / 3)) ^ 3 * (|e n| * |e (n + 1)|) ^ 2) := by
        rw [h3]
      _ = (u n * u (n + 1)) ^ 2 := by
        simp only [u]
        ring
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simpa [u] using h0
    · simpa [u] using h1
    · have ih0 : u n ≤ δ ^ (twoStepOrder ^ n) := ih n (by omega)
      have ih1 : u (n + 1) ≤ δ ^ (twoStepOrder ^ (n + 1)) := ih (n + 1) (by omega)
      have hun : 0 ≤ u n := mul_nonneg (Real.rpow_nonneg hC.le _) (abs_nonneg _)
      have hun1 : 0 ≤ u (n + 1) := mul_nonneg (Real.rpow_nonneg hC.le _) (abs_nonneg _)
      calc
        u (n + 2) ≤ (u n * u (n + 1)) ^ 2 := hstep n
        _ ≤ (δ ^ (twoStepOrder ^ n) * δ ^ (twoStepOrder ^ (n + 1))) ^ 2 := by gcongr
        _ = δ ^ (twoStepOrder ^ (n + 2)) := by
          have hsum : twoStepOrder ^ n + twoStepOrder ^ (n + 1) ≠ 0 := by
            positivity [twoStepOrder_pos]
          have hexp : (twoStepOrder ^ n + twoStepOrder ^ (n + 1)) * 2 = twoStepOrder ^ (n + 2) := by
            rw [pow_succ twoStepOrder n, pow_add twoStepOrder n 2, twoStepOrder_sq]
            ring
          rw [← Real.rpow_add' hδ hsum, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hδ,
            Nat.cast_ofNat, hexp]

private lemma nat_le_twoStepOrder_pow (n : ℕ) : (n : ℝ) ≤ twoStepOrder ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (1 : ℝ) ≤ twoStepOrder ^ n := one_le_pow₀ (by linarith [two_lt_twoStepOrder])
    have h2 : (2 : ℝ) ≤ twoStepOrder := two_lt_twoStepOrder.le
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    nlinarith

/-- Super-quadratic decay and convergence to `0` under
`|e (n + 2)| ≤ C * (|e n| * |e (n + 1)|) ^ 2` whenever `max |e 0| |e 1| < C ^ (-1 / 3)`. -/
theorem exists_decay_of_mul_sq_recurrence {e : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (hrec : ∀ n, |e (n + 2)| ≤ C * (|e n| * |e (n + 1)|) ^ 2)
    (hinit : max |e 0| |e 1| < C ^ (-(1 : ℝ) / 3)) :
    ∃ δ ∈ Set.Ico (0 : ℝ) 1,
      (∀ n, |e n| ≤ C ^ (-(1 : ℝ) / 3) * δ ^ (twoStepOrder ^ n)) ∧ Tendsto e atTop (𝓝 0) := by
  have hC13 : 0 < C ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hC _
  have hCm13 : 0 < C ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos hC _
  have hprod1 : C ^ ((1 : ℝ) / 3) * C ^ (-(1 : ℝ) / 3) = 1 := by
    rw [← Real.rpow_add hC]
    norm_num
  have hprod2 : C ^ (-(1 : ℝ) / 3) * C ^ ((1 : ℝ) / 3) = 1 := by
    rw [mul_comm, hprod1]
  set m₀ : ℝ := C ^ ((1 : ℝ) / 3) * |e 0|
  set m₁ : ℝ := C ^ ((1 : ℝ) / 3) * |e 1|
  have hm₀_nn : 0 ≤ m₀ := mul_nonneg hC13.le (abs_nonneg _)
  have hm₁_nn : 0 ≤ m₁ := mul_nonneg hC13.le (abs_nonneg _)
  have hm₀_lt : m₀ < 1 := by
    calc
      m₀ = C ^ ((1 : ℝ) / 3) * |e 0| := rfl
      _ ≤ C ^ ((1 : ℝ) / 3) * max |e 0| |e 1| :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) hC13.le
      _ < C ^ ((1 : ℝ) / 3) * C ^ (-(1 : ℝ) / 3) := mul_lt_mul_of_pos_left hinit hC13
      _ = 1 := hprod1
  have hm₁_lt : m₁ < 1 := by
    calc
      m₁ = C ^ ((1 : ℝ) / 3) * |e 1| := rfl
      _ ≤ C ^ ((1 : ℝ) / 3) * max |e 0| |e 1| :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hC13.le
      _ < C ^ ((1 : ℝ) / 3) * C ^ (-(1 : ℝ) / 3) := mul_lt_mul_of_pos_left hinit hC13
      _ = 1 := hprod1
  set δ : ℝ := max m₀ (m₁ ^ (1 / twoStepOrder))
  have hδ_nn : 0 ≤ δ := le_max_of_le_left hm₀_nn
  have hδ_lt : δ < 1 :=
    max_lt hm₀_lt (Real.rpow_lt_one hm₁_nn hm₁_lt (one_div_pos.mpr twoStepOrder_pos))
  have h0_le : C ^ ((1 : ℝ) / 3) * |e 0| ≤ δ := le_max_left _ _
  have h1_le : C ^ ((1 : ℝ) / 3) * |e 1| ≤ δ ^ twoStepOrder := by
    have hm₁_eq : m₁ = (m₁ ^ (1 / twoStepOrder)) ^ twoStepOrder := by
      rw [← Real.rpow_mul hm₁_nn, one_div_mul_cancel twoStepOrder_pos.ne', Real.rpow_one]
    change m₁ ≤ δ ^ twoStepOrder
    rw [hm₁_eq]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hm₁_nn _) (le_max_right _ _) twoStepOrder_pos.le
  have hbound := abs_le_of_mul_sq_recurrence hC hδ_nn h0_le h1_le hrec
  have he_le : ∀ n, |e n| ≤ C ^ (-(1 : ℝ) / 3) * δ ^ (twoStepOrder ^ n) := by
    intro n
    calc
      |e n| = C ^ (-(1 : ℝ) / 3) * (C ^ ((1 : ℝ) / 3) * |e n|) := by
        rw [← mul_assoc, hprod2, one_mul]
      _ ≤ C ^ (-(1 : ℝ) / 3) * δ ^ (twoStepOrder ^ n) :=
        mul_le_mul_of_nonneg_left (hbound n) hCm13.le
  have hpow_le : ∀ n ≥ 1, δ ^ (twoStepOrder ^ n) ≤ δ ^ n := by
    intro n hn
    rcases eq_or_lt_of_le hδ_nn with hδ0 | hδ_pos
    · have hp1 : twoStepOrder ^ n ≠ 0 := (pow_pos twoStepOrder_pos n).ne'
      have hp2 : n ≠ 0 := by omega
      rw [← hδ0]
      simp [hp1, hp2]
    · rw [← Real.rpow_natCast δ n]
      exact Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_lt.le (nat_le_twoStepOrder_pow n)
  have hdom : Tendsto (fun n ↦ C ^ (-(1 : ℝ) / 3) * δ ^ n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hδ_nn hδ_lt)
  have habs_tend : Tendsto (fun n ↦ |e n|) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    rw [eventually_atTop]
    exact ⟨1, fun n hn ↦ (he_le n).trans (mul_le_mul_of_nonneg_left (hpow_le n hn) hCm13.le)⟩
  have hnorm_tend : Tendsto (fun n ↦ ‖e n‖) atTop (𝓝 0) := by
    simpa [Real.norm_eq_abs] using habs_tend
  exact ⟨δ, ⟨hδ_nn, hδ_lt⟩, he_le, tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tend⟩

private lemma tendsto_of_succ_eq_mul_sub {z c : ℕ → ℝ} {q cLim : ℝ} {N : ℕ}
    (hq : |q| < 1) (hrec : ∀ n ≥ N, z (n + 1) = q * z n - c n)
    (hc : Tendsto c atTop (𝓝 cLim)) :
    Tendsto z atTop (𝓝 (-cLim / (1 - q))) := by
  set zLim : ℝ := -cLim / (1 - q)
  have h1q : 0 < 1 - q := by linarith [(abs_lt.mp hq).2]
  have hzLim : q * zLim - cLim = zLim := by
    simp only [zLim]
    field_simp [h1q.ne']
    ring
  have hstep : ∀ n ≥ N, |z (n + 1) - zLim| ≤ |q| * |z n - zLim| + |c n - cLim| := by
    intro n hn
    have heq : z (n + 1) - zLim = q * (z n - zLim) - (c n - cLim) := by
      rw [hrec n hn]
      linarith [hzLim]
    rw [heq]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
  have h1abs : 0 < 1 - |q| := sub_pos.mpr hq
  have hw : Tendsto (fun n ↦ |z n - zLim|) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hc_ev := (Metric.tendsto_atTop.mp hc) ((1 - |q|) * ε / 2) (by positivity)
    obtain ⟨M₀, hM₀⟩ := hc_ev
    set M : ℕ := max N M₀
    have hind : ∀ k : ℕ, |z (M + k) - zLim| ≤ |q| ^ k * |z M - zLim| + ε / 2 := by
      intro k
      induction k with
      | zero =>
        simp only [add_zero, pow_zero, one_mul]
        linarith
      | succ k ih =>
        have hMk : M + k ≥ N := le_trans (le_max_left N M₀) (Nat.le_add_right M k)
        have hMk' : M + k ≥ M₀ := le_trans (le_max_right N M₀) (Nat.le_add_right M k)
        have hc_lt : |c (M + k) - cLim| < (1 - |q|) * ε / 2 := by
          simpa [Real.dist_eq] using hM₀ (M + k) hMk'
        calc
          |z (M + (k + 1)) - zLim| = |z (M + k + 1) - zLim| := by rw [Nat.add_assoc]
          _ ≤ |q| * |z (M + k) - zLim| + |c (M + k) - cLim| := hstep (M + k) hMk
          _ ≤ |q| * (|q| ^ k * |z M - zLim| + ε / 2) + (1 - |q|) * ε / 2 := by
            gcongr
          _ = |q| ^ (k + 1) * |z M - zLim| + ε / 2 := by
            rw [pow_succ']
            ring
    have hpow : Tendsto (fun k ↦ |q| ^ k * |z M - zLim|) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg q) hq).mul_const
        |z M - zLim|
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hpow) (ε / 2) (half_pos hε)
    refine ⟨M + K, fun n hn ↦ ?_⟩
    have hnM : M ≤ n := le_trans (Nat.le_add_right M K) hn
    have hk : n - M ≥ K := Nat.le_sub_of_add_le' hn
    have hpow_lt : |q| ^ (n - M) * |z M - zLim| < ε / 2 := by
      simpa [Real.dist_eq,
          abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg q) _) (abs_nonneg _))]
        using hK (n - M) hk
    have hle := hind (n - M)
    rw [Nat.add_sub_cancel' hnM] at hle
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)]
    linarith
  have hnorm : Tendsto (fun n ↦ ‖z n - zLim‖) atTop (𝓝 0) := by
    simpa [Real.norm_eq_abs] using hw
  exact tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm)

private lemma tendsto_rpow_one_div {A : ℝ} (hA : 0 < A) :
    Tendsto (fun n : ℕ ↦ A ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
  have hexp : (fun n : ℕ ↦ A ^ (1 / (n : ℝ))) =
      fun n : ℕ ↦ Real.exp (Real.log A * (1 / (n : ℝ))) := by
    ext n
    exact Real.rpow_def_of_pos hA _
  rw [hexp]
  have harg : Tendsto (fun n : ℕ ↦ Real.log A * (1 / (n : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h0 : Tendsto (fun n : ℕ ↦ Real.exp (Real.log A * (1 / (n : ℝ)))) atTop
      (𝓝 (Real.exp 0)) :=
    Real.continuous_exp.continuousAt.tendsto.comp harg
  rwa [Real.exp_zero] at h0

private lemma tendsto_rpow_inv_of_tendsto_div_succ {x : ℕ → ℝ} {p : ℝ}
    (hp : 0 < p) (hx_pos : ∀ᶠ n in atTop, 0 < x n)
    (hdiv : Tendsto (fun n ↦ x (n + 1) / x n) atTop (𝓝 p)) :
    Tendsto (fun n ↦ x n ^ (1 / (n : ℝ))) atTop (𝓝 p) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := min (ε / 2) (p / 2)
  have hη_pos : 0 < η := lt_min (half_pos hε) (half_pos hp)
  have hη_le1 : η ≤ ε / 2 := min_le_left _ _
  have hη_le2 : η ≤ p / 2 := min_le_right _ _
  have hpn_pos : 0 < p - η := by linarith
  have hpp_pos : 0 < p + η := by linarith
  rw [eventually_atTop] at hx_pos
  obtain ⟨N₀, hN₀⟩ := hx_pos
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hdiv) η hη_pos
  set M : ℕ := max 1 (max N₀ N₁)
  have hM1 : 1 ≤ M := le_max_left 1 _
  have hM_pos : 0 < x M := hN₀ M (le_trans (le_max_left N₀ N₁) (le_max_right 1 _))
  have hstep : ∀ k ≥ M, (p - η) * x k ≤ x (k + 1) ∧ x (k + 1) ≤ (p + η) * x k := by
    intro k hk
    have hkx : 0 < x k := hN₀ k (le_trans (le_max_left N₀ N₁) (le_trans (le_max_right 1 _) hk))
    have hk_dist : |x (k + 1) / x k - p| < η := by
      simpa [Real.dist_eq] using
        hN₁ k (le_trans (le_max_right N₀ N₁) (le_trans (le_max_right 1 _) hk))
    obtain ⟨hl, hr⟩ := abs_sub_lt_iff.mp hk_dist
    constructor
    · exact (le_div_iff₀ hkx).mp (by linarith)
    · exact (div_le_iff₀ hkx).mp (by linarith)
  have hpow_bounds : ∀ m : ℕ,
      (p - η) ^ m * x M ≤ x (M + m) ∧ x (M + m) ≤ (p + η) ^ m * x M := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨hl, hr⟩ := hstep (M + m) (Nat.le_add_right M m)
      constructor
      · rw [← Nat.add_assoc]
        calc
          (p - η) ^ (m + 1) * x M = (p - η) * ((p - η) ^ m * x M) := by rw [pow_succ']; ring
          _ ≤ (p - η) * x (M + m) := mul_le_mul_of_nonneg_left ih.1 hpn_pos.le
          _ ≤ x (M + m + 1) := hl
      · rw [← Nat.add_assoc]
        calc
          x (M + m + 1) ≤ (p + η) * x (M + m) := hr
          _ ≤ (p + η) * ((p + η) ^ m * x M) := mul_le_mul_of_nonneg_left ih.2 hpp_pos.le
          _ = (p + η) ^ (m + 1) * x M := by rw [pow_succ']; ring
  set A : ℝ := x M / (p - η) ^ M
  set B : ℝ := x M / (p + η) ^ M
  have hA_pos : 0 < A := div_pos hM_pos (pow_pos hpn_pos M)
  have hB_pos : 0 < B := div_pos hM_pos (pow_pos hpp_pos M)
  have hn_bounds : ∀ n ≥ M,
      A ^ (1 / (n : ℝ)) * (p - η) ≤ x n ^ (1 / (n : ℝ)) ∧
        x n ^ (1 / (n : ℝ)) ≤ B ^ (1 / (n : ℝ)) * (p + η) := by
    intro n hn
    have hn1 : 1 ≤ n := le_trans hM1 hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hexp_nn : 0 ≤ 1 / (n : ℝ) := one_div_nonneg.mpr hn_pos.le
    obtain ⟨hl, hr⟩ := hpow_bounds (n - M)
    rw [Nat.add_sub_cancel' hn] at hl hr
    have hAl : A * (p - η) ^ n ≤ x n := by
      have hpow_split : (p - η) ^ n = (p - η) ^ M * (p - η) ^ (n - M) := by
        rw [← pow_add, Nat.add_sub_cancel' hn]
      rw [hpow_split]
      calc
        A * ((p - η) ^ M * (p - η) ^ (n - M)) = (p - η) ^ (n - M) * x M := by
          simp only [A]
          field_simp [(pow_pos hpn_pos M).ne']
        _ ≤ x n := hl
    have hBr : x n ≤ B * (p + η) ^ n := by
      have hpow_split : (p + η) ^ n = (p + η) ^ M * (p + η) ^ (n - M) := by
        rw [← pow_add, Nat.add_sub_cancel' hn]
      rw [hpow_split]
      calc
        x n ≤ (p + η) ^ (n - M) * x M := hr
        _ = B * ((p + η) ^ M * (p + η) ^ (n - M)) := by
          simp only [B]
          field_simp [(pow_pos hpp_pos M).ne']
    have hA_rpow : (A * (p - η) ^ n) ^ (1 / (n : ℝ)) = A ^ (1 / (n : ℝ)) * (p - η) := by
      rw [Real.mul_rpow hA_pos.le (pow_nonneg hpn_pos.le n), ← Real.rpow_natCast (p - η) n,
        ← Real.rpow_mul hpn_pos.le, mul_one_div_cancel hn_pos.ne', Real.rpow_one]
    have hB_rpow : (B * (p + η) ^ n) ^ (1 / (n : ℝ)) = B ^ (1 / (n : ℝ)) * (p + η) := by
      rw [Real.mul_rpow hB_pos.le (pow_nonneg hpp_pos.le n), ← Real.rpow_natCast (p + η) n,
        ← Real.rpow_mul hpp_pos.le, mul_one_div_cancel hn_pos.ne', Real.rpow_one]
    constructor
    · rw [← hA_rpow]
      exact Real.rpow_le_rpow (mul_nonneg hA_pos.le (pow_nonneg hpn_pos.le n)) hAl hexp_nn
    · rw [← hB_rpow]
      have hx_nn : 0 ≤ x n := (mul_pos hA_pos (pow_pos hpn_pos n)).le.trans hAl
      exact Real.rpow_le_rpow hx_nn hBr hexp_nn
  have hA_tend : Tendsto (fun n : ℕ ↦ A ^ (1 / (n : ℝ)) * (p - η)) atTop (𝓝 (p - η)) := by
    simpa using (tendsto_rpow_one_div hA_pos).mul_const (p - η)
  have hB_tend : Tendsto (fun n : ℕ ↦ B ^ (1 / (n : ℝ)) * (p + η)) atTop (𝓝 (p + η)) := by
    simpa using (tendsto_rpow_one_div hB_pos).mul_const (p + η)
  obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp hA_tend) (ε / 2) (half_pos hε)
  obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp hB_tend) (ε / 2) (half_pos hε)
  refine ⟨max M (max K₁ K₂), fun n hn ↦ ?_⟩
  have hnM : M ≤ n := le_trans (le_max_left M _) hn
  have hnK₁ : K₁ ≤ n := le_trans (le_max_left K₁ K₂) (le_trans (le_max_right M _) hn)
  have hnK₂ : K₂ ≤ n := le_trans (le_max_right K₁ K₂) (le_trans (le_max_right M _) hn)
  obtain ⟨hl, hr⟩ := hn_bounds n hnM
  have hAl_dist : |A ^ (1 / (n : ℝ)) * (p - η) - (p - η)| < ε / 2 := hK₁ n hnK₁
  have hBr_dist : |B ^ (1 / (n : ℝ)) * (p + η) - (p + η)| < ε / 2 := hK₂ n hnK₂
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor
  · linarith [(abs_sub_lt_iff.mp hBr_dist).1, hη_le1]
  · linarith [(abs_sub_lt_iff.mp hAl_dist).2, hη_le1]

private lemma neg_log_recurrence_facts {e : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (hne : ∀ᶠ n in atTop, e n ≠ 0) (htend : Tendsto e atTop (𝓝 0))
    (hasymp : Tendsto (fun n ↦ |e (n + 2)| / (|e n| * |e (n + 1)|) ^ 2) atTop (𝓝 L)) :
    let x : ℕ → ℝ := fun n ↦ -Real.log |e n|
    Tendsto (fun n ↦ x (n + 1) - twoStepOrder * x n) atTop (𝓝 (-Real.log L / √3)) ∧
      (∀ᶠ n in atTop, 0 < x n) ∧
      Tendsto x atTop atTop := by
  intro x
  rw [eventually_atTop] at hne
  obtain ⟨N, hN⟩ := hne
  have hrec : ∀ n ≥ N, (fun k ↦ x (k + 1) - twoStepOrder * x k) (n + 1) =
      twoStepConjugate * (fun k ↦ x (k + 1) - twoStepOrder * x k) n -
        Real.log (|e (n + 2)| / (|e n| * |e (n + 1)|) ^ 2) := by
    intro n hn
    have hm0 : |e n| ≠ 0 := abs_ne_zero.mpr (hN n (by omega))
    have hm1 : |e (n + 1)| ≠ 0 := abs_ne_zero.mpr (hN (n + 1) (by omega))
    have hm2 : |e (n + 2)| ≠ 0 := abs_ne_zero.mpr (hN (n + 2) (by omega))
    have hprod_ne : (|e n| * |e (n + 1)|) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero hm0 hm1)
    have hlog : Real.log (|e (n + 2)| / (|e n| * |e (n + 1)|) ^ 2) =
        -x (n + 2) + 2 * x n + 2 * x (n + 1) := by
      rw [Real.log_div hm2 hprod_ne, Real.log_pow, Real.log_mul hm0 hm1]
      simp only [x, Nat.cast_ofNat]
      ring
    rw [hlog]
    have hsum : twoStepOrder + twoStepConjugate = 2 := twoStepOrder_add_twoStepConjugate
    have hmul : twoStepOrder * twoStepConjugate = -2 := twoStepOrder_mul_twoStepConjugate
    dsimp only
    linear_combination -(x (n + 1)) * hsum + (x n) * hmul
  have hlog_tend :
      Tendsto (fun n ↦ Real.log (|e (n + 2)| / (|e n| * |e (n + 1)|) ^ 2))
        atTop (𝓝 (Real.log L)) :=
    (Real.continuousAt_log hL.ne').tendsto.comp hasymp
  have hz_tend : Tendsto (fun n ↦ x (n + 1) - twoStepOrder * x n) atTop
      (𝓝 (-Real.log L / √3)) := by
    have h1q : 1 - twoStepConjugate = √3 := by
      rw [twoStepConjugate_def]
      ring
    simpa [h1q] using tendsto_of_succ_eq_mul_sub abs_twoStepConjugate_lt_one hrec hlog_tend
  have habs_tend : Tendsto (fun n ↦ |e n|) atTop (𝓝 0) := by
    simpa using htend.abs
  have hx_pos : ∀ᶠ n in atTop, 0 < x n := by
    have hlt1 : ∀ᶠ n in atTop, |e n| < 1 := habs_tend (Iio_mem_nhds zero_lt_one)
    rw [eventually_atTop] at hlt1 ⊢
    obtain ⟨M, hM⟩ := hlt1
    refine ⟨max N M, fun n hn ↦ ?_⟩
    have hpos : 0 < |e n| := abs_pos.mpr (hN n (le_trans (le_max_left N M) hn))
    have hlt : |e n| < 1 := hM n (le_trans (le_max_right N M) hn)
    have hlog_neg : Real.log |e n| < 0 := Real.log_neg hpos hlt
    change 0 < -Real.log |e n|
    linarith
  have hx_atTop : Tendsto x atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    have hexp_pos : 0 < Real.exp (-b) := Real.exp_pos (-b)
    have hlt_exp : ∀ᶠ n in atTop, |e n| < Real.exp (-b) :=
      habs_tend (Iio_mem_nhds hexp_pos)
    obtain ⟨M, hM⟩ := eventually_atTop.mp hlt_exp
    refine ⟨max N M, fun n hn ↦ ?_⟩
    have hpos : 0 < |e n| := abs_pos.mpr (hN n (le_trans (le_max_left N M) hn))
    have hlt : |e n| < Real.exp (-b) := hM n (le_trans (le_max_right N M) hn)
    have hlog_lt : Real.log |e n| < -b := by
      simpa [Real.log_exp] using Real.log_lt_log hpos hlt
    change b ≤ -Real.log |e n|
    linarith
  exact ⟨hz_tend, hx_pos, hx_atTop⟩

/-- Asymptotic error constant theorem: if `|e (n + 2)| / (|e n| * |e (n + 1)|) ^ 2 → L > 0`
and `e n → 0` (`e n ≠ 0` eventually), then `|e (n + 1)| / |e n| ^ twoStepOrder → L ^ (1 / √3)`. -/
theorem tendsto_abs_div_rpow_twoStepOrder_of_mul_sq_asymptotic {e : ℕ → ℝ} {L : ℝ}
    (hL : 0 < L) (hne : ∀ᶠ n in atTop, e n ≠ 0) (htend : Tendsto e atTop (𝓝 0))
    (hasymp : Tendsto (fun n ↦ |e (n + 2)| / (|e n| * |e (n + 1)|) ^ 2) atTop (𝓝 L)) :
    Tendsto (fun n ↦ |e (n + 1)| / |e n| ^ twoStepOrder) atTop (𝓝 (L ^ (1 / √3))) := by
  obtain ⟨hz_tend, -, -⟩ := neg_log_recurrence_facts hL hne htend hasymp
  have hexp_tend :
      Tendsto (fun n ↦ Real.exp (-(-Real.log |e (n + 1)| - twoStepOrder * -Real.log |e n|)))
        atTop (𝓝 (Real.exp (-(-Real.log L / √3)))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hz_tend.neg
  have hlim : Real.exp (-(-Real.log L / √3)) = L ^ (1 / √3) := by
    rw [Real.rpow_def_of_pos hL]
    ring_nf
  rw [hlim] at hexp_tend
  refine hexp_tend.congr' ?_
  filter_upwards [hne, (tendsto_add_atTop_nat 1).eventually hne] with n hn₀ hn₁
  have hpos₀ : 0 < |e n| := abs_pos.mpr hn₀
  have hpos₁ : 0 < |e (n + 1)| := abs_pos.mpr hn₁
  have hexp_eq : -(-Real.log |e (n + 1)| - twoStepOrder * -Real.log |e n|) =
      Real.log |e (n + 1)| - twoStepOrder * Real.log |e n| := by ring
  rw [hexp_eq, Real.exp_sub, Real.exp_log hpos₁, Real.rpow_def_of_pos hpos₀, mul_comm]

/-- Q-order `1 + √3` theorem: under `|e (n + 2)| / (|e n| * |e (n + 1)|) ^ 2 → L > 0` with
`e n → 0` (`e n ≠ 0` eventually), `Real.log |e (n + 1)| / Real.log |e n| → twoStepOrder`. -/
theorem tendsto_log_div_of_mul_sq_asymptotic {e : ℕ → ℝ} {L : ℝ}
    (hL : 0 < L) (hne : ∀ᶠ n in atTop, e n ≠ 0) (htend : Tendsto e atTop (𝓝 0))
    (hasymp : Tendsto (fun n ↦ |e (n + 2)| / (|e n| * |e (n + 1)|) ^ 2) atTop (𝓝 L)) :
    Tendsto (fun n ↦ Real.log |e (n + 1)| / Real.log |e n|) atTop (𝓝 twoStepOrder) := by
  obtain ⟨hz_tend, hx_pos, hx_atTop⟩ := neg_log_recurrence_facts hL hne htend hasymp
  have hdiv_zero :
      Tendsto (fun n ↦ (-Real.log |e (n + 1)| - twoStepOrder * -Real.log |e n|) /
        -Real.log |e n|) atTop (𝓝 0) :=
    hz_tend.div_atTop hx_atTop
  have hadd :
      Tendsto (fun n ↦ twoStepOrder +
          (-Real.log |e (n + 1)| - twoStepOrder * -Real.log |e n|) / -Real.log |e n|)
        atTop (𝓝 (twoStepOrder + 0)) :=
    tendsto_const_nhds.add hdiv_zero
  rw [add_zero] at hadd
  refine hadd.congr' ?_
  filter_upwards [hx_pos] with n hn
  have hlog_ne : Real.log |e n| ≠ 0 := by linarith
  field_simp [hlog_ne]
  ring

/-- R-order `1 + √3` theorem: under `|e (n + 2)| / (|e n| * |e (n + 1)|) ^ 2 → L > 0` with
`e n → 0` (`e n ≠ 0` eventually), `(-Real.log |e n|) ^ (1 / (n : ℝ)) → twoStepOrder`. -/
theorem tendsto_rpow_neg_log_of_mul_sq_asymptotic {e : ℕ → ℝ} {L : ℝ}
    (hL : 0 < L) (hne : ∀ᶠ n in atTop, e n ≠ 0) (htend : Tendsto e atTop (𝓝 0))
    (hasymp : Tendsto (fun n ↦ |e (n + 2)| / (|e n| * |e (n + 1)|) ^ 2) atTop (𝓝 L)) :
    Tendsto (fun n ↦ (-Real.log |e n|) ^ (1 / (n : ℝ))) atTop (𝓝 twoStepOrder) := by
  obtain ⟨-, hx_pos, -⟩ := neg_log_recurrence_facts hL hne htend hasymp
  have hq := tendsto_log_div_of_mul_sq_asymptotic hL hne htend hasymp
  have hq_neg :
      Tendsto (fun n ↦ (-Real.log |e (n + 1)|) / (-Real.log |e n|)) atTop (𝓝 twoStepOrder) := by
    refine hq.congr fun n ↦ ?_
    rw [neg_div_neg_eq]
  exact tendsto_rpow_inv_of_tendsto_div_succ twoStepOrder_pos hx_pos hq_neg

/-- Sharpness boundary counterexample for `exists_decay_of_mul_sq_recurrence`: the constant
sequence `e n = 1` satisfies `|e (n + 2)| = 1 * (|e n| * |e (n + 1)|) ^ 2` with `C = 1` and
`max |e 0| |e 1| = 1 ^ (-1 / 3)`, yet fails to converge to `0`. -/
theorem not_tendsto_zero_of_mul_sq_boundary :
    let e : ℕ → ℝ := fun _ ↦ 1
    (∀ n, |e (n + 2)| = 1 * (|e n| * |e (n + 1)|) ^ 2) ∧
      max |e 0| |e 1| = (1 : ℝ) ^ (-(1 : ℝ) / 3) ∧
      ¬ Tendsto e atTop (𝓝 0) := by
  intro e
  refine ⟨fun _ ↦ by norm_num, by norm_num, fun ht ↦ ?_⟩
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique ht tendsto_const_nhds
  norm_num at h01

end OrderAnalysis

end NumericalAnalysis.NonlinearEquations

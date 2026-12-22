/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The Sigmoid Linear Unit (SiLU) Activation Function

Develops the scalar Sigmoid Linear Unit (SiLU, also known as Swish with unit scale)
activation function `Real.silu x = x * Real.sigmoid x` on `ℝ`, extending `Real.sigmoid` from
`Mathlib.Analysis.SpecialFunctions.Sigmoid`.

## Main declarations

* Definition and algebraic identities: `Real.silu`, `Real.silu_def`, `Real.silu_eq_div`,
  `Real.silu_zero`, `Real.silu_sub_silu_neg`, `Real.abs_silu_le`, `Real.silu_pos_of_pos`,
  `Real.silu_neg_of_neg`.
* Derivatives and values at the origin: `Real.hasDerivAt_silu`, `Real.deriv_silu`,
  `Real.deriv_silu_zero`, `Real.hasDerivAt_deriv_silu`, `Real.iteratedDeriv_two_silu`,
  `Real.iteratedDeriv_two_silu_zero`, `Real.iteratedDeriv_three_silu_zero`.
* Regularity: `Real.contDiff_silu`, `Real.analyticAt_silu`, `Real.analyticOn_silu`,
  `Real.differentiable_silu`, `Real.continuous_silu`, `Real.measurable_silu`.
* Global derivative and Lipschitz bounds: `Real.abs_mul_sigmoid_mul_one_sub_sigmoid_le`,
  `Real.abs_deriv_silu_le`, `Real.lipschitzWith_silu`, `Real.abs_iteratedDeriv_two_silu_le`.

## Axioms

All proofs use only standard Lean axioms.

## References

* Yameng Zhu, Weibing Deng, Ran Bi, *A Two-stage Adaptive Lifting PINN Framework for Solving
  Viscous Approximations to Hyperbolic Conservation Laws*, arXiv:2511.04490 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open scoped ContDiff NNReal

namespace Real

/-! ### 1. Definition and Algebraic Identities -/

/-- The Sigmoid Linear Unit (SiLU) activation function `x ↦ x * sigmoid x` on `ℝ`. -/
noncomputable def silu (x : ℝ) : ℝ :=
  x * sigmoid x

/-- Definitional unfolding of `Real.silu`. -/
theorem silu_def (x : ℝ) : silu x = x * sigmoid x := by
  rfl

/-- Quotient representation `silu x = x / (1 + exp (-x))`. -/
theorem silu_eq_div (x : ℝ) : silu x = x / (1 + exp (-x)) := by
  rw [silu_def, sigmoid_def, div_eq_mul_inv]

/-- `Real.silu` vanishes at the origin. -/
@[simp]
theorem silu_zero : silu 0 = 0 := by
  simp [silu_def]

/-- Antisymmetric identity `silu x - silu (-x) = x` for all `x : ℝ`. -/
theorem silu_sub_silu_neg (x : ℝ) : silu x - silu (-x) = x := by
  rw [silu_def, silu_def, sigmoid_neg]
  ring

/-- Pointwise magnitude bound `|silu x| ≤ |x|` for all `x : ℝ`. -/
theorem abs_silu_le (x : ℝ) : |silu x| ≤ |x| := by
  rw [silu_def, abs_mul, abs_of_nonneg (sigmoid_nonneg x)]
  exact mul_le_of_le_one_right (abs_nonneg x) (sigmoid_le_one x)

/-- `Real.silu` is strictly positive on positive inputs. -/
theorem silu_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < silu x := by
  rw [silu_def]
  exact mul_pos hx (sigmoid_pos x)

/-- `Real.silu` is strictly negative on negative inputs. -/
theorem silu_neg_of_neg {x : ℝ} (hx : x < 0) : silu x < 0 := by
  rw [silu_def]
  exact mul_neg_of_neg_of_pos hx (sigmoid_pos x)

/-! ### 2. Derivatives and Higher-Order Values at the Origin -/

/-- First derivative of `Real.silu`: `silu'(x) = σ(x) + x σ(x) (1 - σ(x))`. -/
theorem hasDerivAt_silu (x : ℝ) :
    HasDerivAt silu (sigmoid x + x * (sigmoid x * (1 - sigmoid x))) x := by
  have heq : silu = fun y ↦ y * sigmoid y := funext silu_def
  rw [heq]
  simpa [one_mul] using (hasDerivAt_id' x).fun_mul (hasDerivAt_sigmoid x)

/-- Explicit formula for `deriv Real.silu`. -/
theorem deriv_silu (x : ℝ) :
    deriv silu x = sigmoid x + x * (sigmoid x * (1 - sigmoid x)) :=
  (hasDerivAt_silu x).deriv

/-- The first derivative of `Real.silu` at `0` equals `1 / 2`. -/
@[simp]
theorem deriv_silu_zero : deriv silu 0 = 1 / 2 := by
  rw [deriv_silu, sigmoid_zero]
  norm_num

/-- Second derivative of `Real.silu`:
`silu''(x) = σ(x) (1 - σ(x)) (2 + x (1 - 2 σ(x)))`. -/
theorem hasDerivAt_deriv_silu (x : ℝ) :
    HasDerivAt (deriv silu)
      (sigmoid x * (1 - sigmoid x) * (2 + x * (1 - 2 * sigmoid x))) x := by
  have heq : deriv silu = fun y ↦ sigmoid y + y * (sigmoid y * (1 - sigmoid y)) :=
    funext deriv_silu
  rw [heq]
  have hs := hasDerivAt_sigmoid x
  have h1ms : HasDerivAt (fun y ↦ 1 - sigmoid y) (-(sigmoid x * (1 - sigmoid x))) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub hs
  have hs1ms := hs.fun_mul h1ms
  have hprod := (hasDerivAt_id' x).fun_mul hs1ms
  have hsum := hs.fun_add hprod
  convert hsum using 1
  ring

/-- Explicit formula for `iteratedDeriv 2 Real.silu`. -/
theorem iteratedDeriv_two_silu (x : ℝ) :
    iteratedDeriv 2 silu x =
      sigmoid x * (1 - sigmoid x) * (2 + x * (1 - 2 * sigmoid x)) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_silu x).deriv

/-- The second derivative of `Real.silu` at `0` equals `1 / 2`. -/
@[simp]
theorem iteratedDeriv_two_silu_zero : iteratedDeriv 2 silu 0 = 1 / 2 := by
  rw [iteratedDeriv_two_silu, sigmoid_zero]
  norm_num

/-- The third derivative of `Real.silu` vanishes at `0`. -/
theorem iteratedDeriv_three_silu_zero : iteratedDeriv 3 silu 0 = 0 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
  have heq : iteratedDeriv 2 silu =
      fun y ↦ (sigmoid y * (1 - sigmoid y)) * (2 + y * (1 - 2 * sigmoid y)) :=
    funext iteratedDeriv_two_silu
  rw [heq]
  have hs := hasDerivAt_sigmoid 0
  have h1ms : HasDerivAt (fun y ↦ 1 - sigmoid y) (-(sigmoid 0 * (1 - sigmoid 0))) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hs
  have hf : HasDerivAt (fun y ↦ sigmoid y * (1 - sigmoid y)) 0 0 := by
    convert hs.fun_mul h1ms using 1
    rw [sigmoid_zero]
    norm_num
  have h2s : HasDerivAt (fun y ↦ 1 - 2 * sigmoid y)
      (-(2 * (sigmoid 0 * (1 - sigmoid 0)))) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hs.const_mul 2)
  have hg : HasDerivAt (fun y ↦ 2 + y * (1 - 2 * sigmoid y)) 0 0 := by
    convert (hasDerivAt_const (0 : ℝ) (2 : ℝ)).fun_add ((hasDerivAt_id' (0 : ℝ)).fun_mul h2s)
      using 1
    rw [sigmoid_zero]
    norm_num
  have hfg : HasDerivAt
      (fun y ↦ (sigmoid y * (1 - sigmoid y)) * (2 + y * (1 - 2 * sigmoid y))) 0 0 := by
    convert hf.fun_mul hg using 1
    ring
  exact hfg.deriv

/-! ### 3. Regularity -/

/-- `Real.silu` is real analytic (`C^ω`) on `ℝ`. -/
theorem contDiff_silu : ContDiff ℝ ω silu := by
  have heq : silu = fun y ↦ y * sigmoid y := funext silu_def
  rw [heq]
  exact contDiff_id.mul contDiff_sigmoid

/-- `Real.silu` is real analytic at every point `x : ℝ`. -/
theorem analyticAt_silu (x : ℝ) : AnalyticAt ℝ silu x := by
  have heq : silu = fun y ↦ y * sigmoid y := funext silu_def
  rw [heq]
  exact analyticAt_id.mul analyticAt_sigmoid

/-- `Real.silu` is real analytic on `Set.univ`. -/
theorem analyticOn_silu : AnalyticOn ℝ silu Set.univ :=
  fun x _ ↦ (analyticAt_silu x).analyticWithinAt

/-- `Real.silu` is differentiable everywhere on `ℝ`. -/
theorem differentiable_silu : Differentiable ℝ silu :=
  fun x ↦ (hasDerivAt_silu x).differentiableAt

/-- `Real.silu` is continuous on `ℝ`. -/
theorem continuous_silu : Continuous silu :=
  differentiable_silu.continuous

/-- `Real.silu` is Borel measurable on `ℝ`. -/
theorem measurable_silu : Measurable silu :=
  continuous_silu.measurable

/-! ### 4. Global Derivative and Lipschitz Bounds -/

private lemma sigmoid_mul_one_sub_sigmoid_even (x : ℝ) :
    sigmoid (-x) * (1 - sigmoid (-x)) = sigmoid x * (1 - sigmoid x) := by
  rw [sigmoid_neg]
  ring

private lemma sigmoid_mul_one_sub_sigmoid_eq_inv (x : ℝ) :
    sigmoid x * (1 - sigmoid x) = (2 + exp x + exp (-x))⁻¹ := by
  rw [← sigmoid_neg, sigmoid_def, sigmoid_def, ← mul_inv, neg_neg]
  congr 1
  have hmul : exp (-x) * exp x = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  nlinarith

/-- Global bound `|x * sigmoid x * (1 - sigmoid x)| ≤ 1 / 2` for all `x : ℝ`. -/
theorem abs_mul_sigmoid_mul_one_sub_sigmoid_le (x : ℝ) :
    |x * (sigmoid x * (1 - sigmoid x))| ≤ 1 / 2 := by
  have hnonneg : 0 ≤ sigmoid x * (1 - sigmoid x) :=
    mul_nonneg (sigmoid_nonneg x) (sub_nonneg.mpr (sigmoid_le_one x))
  rw [abs_mul, abs_of_nonneg hnonneg]
  have heven : sigmoid |x| * (1 - sigmoid |x|) = sigmoid x * (1 - sigmoid x) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, sigmoid_mul_one_sub_sigmoid_even]
  rw [← heven, sigmoid_mul_one_sub_sigmoid_eq_inv, ← div_eq_mul_inv]
  set t : ℝ := |x|
  have ht : 0 ≤ t := abs_nonneg x
  have hsum : ∑ k ∈ Finset.range 3, t ^ k / (k.factorial : ℝ) ≤ exp t :=
    sum_le_exp_of_nonneg ht 3
  have hexp_t : 1 + t + t ^ 2 / 2 ≤ exp t := by
    simpa [Finset.sum_range_succ, Nat.factorial] using hsum
  have hexp_neg : 0 < exp (-t) := exp_pos (-t)
  have hdenom_pos : 0 < 2 + exp t + exp (-t) := by positivity
  rw [div_le_iff₀ hdenom_pos]
  nlinarith [sq_nonneg (t - 1)]

/-- Global first-derivative bound `|deriv silu x| ≤ 3 / 2` for all `x : ℝ`. -/
theorem abs_deriv_silu_le (x : ℝ) : |deriv silu x| ≤ 3 / 2 := by
  rw [deriv_silu]
  calc
    |sigmoid x + x * (sigmoid x * (1 - sigmoid x))|
        ≤ |sigmoid x| + |x * (sigmoid x * (1 - sigmoid x))| := abs_add_le _ _
    _ = sigmoid x + |x * (sigmoid x * (1 - sigmoid x))| := by
        rw [abs_of_nonneg (sigmoid_nonneg x)]
    _ ≤ 1 + 1 / 2 := add_le_add (sigmoid_le_one x) (abs_mul_sigmoid_mul_one_sub_sigmoid_le x)
    _ = 3 / 2 := by norm_num

/-- `Real.silu` is globally `(3 / 2)`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_silu : LipschitzWith (3 / 2 : ℝ≥0) silu := by
  refine lipschitzWith_of_nnNorm_deriv_le differentiable_silu fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  simpa using abs_deriv_silu_le x

/-- Global second-derivative bound `|iteratedDeriv 2 silu x| ≤ 1` for all `x : ℝ`. -/
theorem abs_iteratedDeriv_two_silu_le (x : ℝ) : |iteratedDeriv 2 silu x| ≤ 1 := by
  rw [iteratedDeriv_two_silu]
  have hrewrite :
      sigmoid x * (1 - sigmoid x) * (2 + x * (1 - 2 * sigmoid x)) =
        2 * (sigmoid x * (1 - sigmoid x)) +
          (x * (sigmoid x * (1 - sigmoid x))) * (1 - 2 * sigmoid x) := by
    ring
  rw [hrewrite]
  have hs0 : 0 ≤ sigmoid x := sigmoid_nonneg x
  have hs1 : sigmoid x ≤ 1 := sigmoid_le_one x
  have hprod_nonneg : 0 ≤ sigmoid x * (1 - sigmoid x) :=
    mul_nonneg hs0 (sub_nonneg.mpr hs1)
  have hprod_le : sigmoid x * (1 - sigmoid x) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (sigmoid x - 1 / 2)]
  have h12s : |1 - 2 * sigmoid x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hterm1 : |2 * (sigmoid x * (1 - sigmoid x))| ≤ 1 / 2 := by
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hterm2 : |(x * (sigmoid x * (1 - sigmoid x))) * (1 - 2 * sigmoid x)| ≤ 1 / 2 := by
    rw [abs_mul]
    calc
      |x * (sigmoid x * (1 - sigmoid x))| * |1 - 2 * sigmoid x|
          ≤ (1 / 2) * 1 :=
        mul_le_mul (abs_mul_sigmoid_mul_one_sub_sigmoid_le x) h12s (abs_nonneg _) (by norm_num)
      _ = 1 / 2 := by norm_num
  calc
    |2 * (sigmoid x * (1 - sigmoid x)) +
        (x * (sigmoid x * (1 - sigmoid x))) * (1 - 2 * sigmoid x)|
        ≤ |2 * (sigmoid x * (1 - sigmoid x))| +
          |(x * (sigmoid x * (1 - sigmoid x))) * (1 - 2 * sigmoid x)| := abs_add_le _ _
    _ ≤ 1 / 2 + 1 / 2 := add_le_add hterm1 hterm2
    _ = 1 := by norm_num

end Real

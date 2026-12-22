module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentAsymptotics

/-!
# Real Tricomi Confluent Hypergeometric Function

This module develops the real-variable specialization `Real.kummerU` of Tricomi's confluent
hypergeometric function `Complex.kummerU`, establishing real-axis reality, exact closed-form
evaluation along `b = a + 1`, strict positivity on `(0, ∞)`, real differentiation rules,
Kummer's confluent differential equation on `(0, ∞)`, and large-argument power-law asymptotics.

## Main declarations

* `Real.kummerU`, `Real.kummerU_def`, `Real.complex_kummerU_ofReal`.
* `Real.kummerU_add_one_middle`, `Real.kummerU_pos`, `Real.kummerU_witness_half`.
* `Real.hasDerivAt_kummerU`, `Real.deriv_kummerU`, `Real.differentiableOn_kummerU`,
  `Real.kummerU_ode`.
* `Real.tendsto_rpow_mul_kummerU_atTop`.

## References

* Imre Ferenc Barna, László Mátyás, *Advanced self-similar solutions of regular and irregular
  diffusion equations*, arXiv:2204.04895 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Set Topology

namespace Real

/-- Real Tricomi confluent hypergeometric function
`U(a, b, x) = Re(Complex.kummerU a b x)`. -/
def kummerU (a b x : ℝ) : ℝ :=
  (Complex.kummerU (a : ℂ) (b : ℂ) (x : ℂ)).re

/-- Defining formula for `Real.kummerU`. -/
theorem kummerU_def (a b x : ℝ) :
    kummerU a b x = (Complex.kummerU (a : ℂ) (b : ℂ) (x : ℂ)).re := by
  rfl

/-- Every real-parameter, real-argument value of `Complex.kummerU` is real and coincides with
`(Real.kummerU a b x : ℂ)`. -/
theorem complex_kummerU_ofReal (a b x : ℝ) :
    Complex.kummerU (a : ℂ) (b : ℂ) (x : ℂ) = (kummerU a b x : ℂ) := by
  apply Complex.ext
  · rfl
  · simpa using Complex.kummerU_ofReal_im a b x

/-- Closed-form specialization: for `0 < a` and `0 < x`, `Real.kummerU a (a + 1) x = x ^ (-a)`. -/
theorem kummerU_add_one_middle {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    kummerU a (a + 1) x = x ^ (-a) := by
  have haC : 0 < (a : ℂ).re := by simpa using ha
  have hxC : 0 < (x : ℂ).re := by simpa using hx
  have h := Complex.kummerU_add_one_middle haC hxC
  have hcast : ((a : ℂ) + 1) = (((a + 1 : ℝ)) : ℂ) := by push_cast; rfl
  have hpow : (x : ℂ) ^ (-(a : ℂ)) = ((x ^ (-a) : ℝ) : ℂ) := by
    rw [ofReal_cpow hx.le]; push_cast; rfl
  rw [kummerU_def, ← hcast, h, hpow, ofReal_re]

/-- Strict positivity on `(0, ∞)`: for `0 < a`, any `b : ℝ`, and `0 < x`,
`0 < Real.kummerU a b x`. -/
theorem kummerU_pos {a : ℝ} (ha : 0 < a) (b : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < kummerU a b x :=
  Complex.kummerU_ofReal_re_pos ha b hx

/-- Concrete evaluation witness: `Real.kummerU (1 / 2) (3 / 2) 1 = 1`. -/
theorem kummerU_witness_half : kummerU (1 / 2) (3 / 2) 1 = 1 := by
  have h32 : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
  rw [h32, kummerU_add_one_middle (by norm_num) (by norm_num), one_rpow]

/-- Real derivative of Tricomi's function `Real.kummerU a b` for `0 < a` and `0 < x`:
`HasDerivAt (Real.kummerU a b) (-a * Real.kummerU (a + 1) (b + 1) x) x`. -/
theorem hasDerivAt_kummerU {a : ℝ} (ha : 0 < a) (b : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (kummerU a b) (-a * kummerU (a + 1) (b + 1) x) x := by
  have haC : 0 < (a : ℂ).re := by simpa using ha
  have hxC : 0 < (x : ℂ).re := by simpa using hx
  have hc := (Complex.hasDerivAt_kummerU haC (b : ℂ) hxC).comp_ofReal
  have hre : HasDerivAt (kummerU a b)
      (Complex.reCLM
        (-(a : ℂ) * Complex.kummerU ((a : ℂ) + 1) ((b : ℂ) + 1) (x : ℂ))) x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc
  refine hre.congr_deriv ?_
  have ha1 : ((a : ℂ) + 1) = (((a + 1 : ℝ)) : ℂ) := by push_cast; rfl
  have hb1 : ((b : ℂ) + 1) = (((b + 1 : ℝ)) : ℂ) := by push_cast; rfl
  rw [ha1, hb1, complex_kummerU_ofReal]
  simp [Complex.reCLM_apply]

/-- Derivative formula `deriv (Real.kummerU a b) x = -a * Real.kummerU (a + 1) (b + 1) x`
for `0 < a` and `0 < x`. -/
theorem deriv_kummerU {a : ℝ} (ha : 0 < a) (b : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (kummerU a b) x = -a * kummerU (a + 1) (b + 1) x :=
  (hasDerivAt_kummerU ha b hx).deriv

/-- Differentiability of `Real.kummerU a b` on `(0, ∞)` when `0 < a`. -/
theorem differentiableOn_kummerU {a : ℝ} (ha : 0 < a) (b : ℝ) :
    DifferentiableOn ℝ (kummerU a b) (Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_kummerU ha b hx).differentiableAt.differentiableWithinAt

/-- Kummer's confluent hypergeometric differential equation for `Real.kummerU a b` on `(0, ∞)`
when `0 < a`:
`x * deriv (deriv (Real.kummerU a b)) x + (b - x) * deriv (kummerU a b) x - a * kummerU a b x = 0`.
-/
theorem kummerU_ode {a : ℝ} (ha : 0 < a) (b : ℝ) {x : ℝ} (hx : 0 < x) :
    x * deriv (deriv (kummerU a b)) x + (b - x) * deriv (kummerU a b) x -
      a * kummerU a b x = 0 := by
  have ha1 : 0 < a + 1 := by linarith
  have hd2_eq : ∀ᶠ y in 𝓝 x, deriv (kummerU a b) y = -a * kummerU (a + 1) (b + 1) y := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact deriv_kummerU ha b hy
  have hd2 : deriv (deriv (kummerU a b)) x =
      -a * (-(a + 1) * kummerU (a + 1 + 1) (b + 1 + 1) x) := by
    rw [Filter.EventuallyEq.deriv_eq hd2_eq, deriv_const_mul _
      (hasDerivAt_kummerU ha1 (b + 1) hx).differentiableAt, deriv_kummerU ha1 (b + 1) hx]
  have hd1 : deriv (kummerU a b) x = -a * kummerU (a + 1) (b + 1) x :=
    deriv_kummerU ha b hx
  have haC : 0 < (a : ℂ).re := by simpa using ha
  have hxC : 0 < (x : ℂ).re := by simpa using hx
  have hcode := congrArg Complex.re (Complex.kummerU_ode haC (b : ℂ) hxC)
  have hcd1 : deriv (Complex.kummerU (a : ℂ) (b : ℂ)) (x : ℂ) =
      ((-a * kummerU (a + 1) (b + 1) x : ℝ) : ℂ) := by
    rw [Complex.deriv_kummerU haC (b : ℂ) hxC]
    have ha1C : ((a : ℂ) + 1) = (((a + 1 : ℝ)) : ℂ) := by push_cast; rfl
    have hb1C : ((b : ℂ) + 1) = (((b + 1 : ℝ)) : ℂ) := by push_cast; rfl
    rw [ha1C, hb1C, complex_kummerU_ofReal]
    norm_cast
  have hcd2 : deriv (deriv (Complex.kummerU (a : ℂ) (b : ℂ))) (x : ℂ) =
      ((-a * (-(a + 1) * kummerU (a + 1 + 1) (b + 1 + 1) x) : ℝ) : ℂ) := by
    have ha1C : 0 < ((a : ℂ) + 1).re := by simp; linarith
    have hev : ∀ᶠ w in 𝓝 (x : ℂ),
        deriv (Complex.kummerU (a : ℂ) (b : ℂ)) w =
          -(a : ℂ) * Complex.kummerU ((a : ℂ) + 1) ((b : ℂ) + 1) w := by
      have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [hopen.mem_nhds hxC] with w hw
      exact Complex.deriv_kummerU haC (b : ℂ) hw
    rw [Filter.EventuallyEq.deriv_eq hev,
      deriv_const_mul _ (Complex.hasDerivAt_kummerU ha1C ((b : ℂ) + 1) hxC).differentiableAt,
      Complex.deriv_kummerU ha1C ((b : ℂ) + 1) hxC]
    have ha2C : ((a : ℂ) + 1 + 1) = (((a + 1 + 1 : ℝ)) : ℂ) := by push_cast; rfl
    have hb2C : ((b : ℂ) + 1 + 1) = (((b + 1 + 1 : ℝ)) : ℂ) := by push_cast; rfl
    rw [ha2C, hb2C, complex_kummerU_ofReal]
    norm_cast
  rw [hd2, hd1]
  have hsubC : ((b : ℂ) - (x : ℂ)) = (((b - x : ℝ)) : ℂ) := by push_cast; rfl
  rw [hcd2, hcd1, hsubC, complex_kummerU_ofReal] at hcode
  norm_cast at hcode

/-- Leading large-argument power-law asymptotic: for `0 < a` and any `b : ℝ`,
`x ^ a * Real.kummerU a b x → 1` as `x → ∞`. -/
theorem tendsto_rpow_mul_kummerU_atTop {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ a * kummerU a b x) atTop (𝓝 1) := by
  have haC : 0 < (a : ℂ).re := by simpa using ha
  have hc := Complex.reCLM.continuous.tendsto (1 : ℂ) |>.comp
    (Complex.tendsto_cpow_mul_kummerU_ofReal_atTop haC (b : ℂ))
  have h1 : (Complex.reCLM (1 : ℂ)) = (1 : ℝ) := by simp
  rw [h1] at hc
  refine hc.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Function.comp_apply, Complex.reCLM_apply]
  have hpow : (x : ℂ) ^ (a : ℂ) = ((x ^ a : ℝ) : ℂ) := by
    rw [ofReal_cpow hx.le]
  rw [hpow, complex_kummerU_ofReal, ← ofReal_mul]
  simp only [ofReal_re]

end Real

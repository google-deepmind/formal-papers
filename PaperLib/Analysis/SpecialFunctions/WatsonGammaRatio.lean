module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation
import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Watson's Gamma Ratio Function, Two-Sided Bounds, and Sine-Power Integrals

This module develops Watson's Gamma-ratio function $\chi(p) = \sqrt{\pi}\,\Gamma(p/2 + 1) /
\Gamma((p + 1)/2)$ on $\mathbb{C}$ and $\mathbb{R}$, establishes Watson's hypergeometric series
identity and sharp two-sided inequality (Watson, *A note on gamma functions*, Edinburgh Math. Notes
42 (1959), pp. 7–9), and derives the regularized Gaussian hypergeometric representation and sharp
$\chi(q)$ upper bound for the normalized sine-power integral
$\frac{q}{\sin^q\theta}\int_0^\theta \sin^{q-1}\alpha\,\mathrm{d}\alpha$ on $(0, \pi/2]$.

## Main declarations

* `Complex.watsonChi`, `Real.watsonChi`, `Complex.watsonChi_def`, `Real.watsonChi_def`,
  `Complex.watsonChi_ofReal`, `Real.watsonChi_zero`, `Real.watsonChi_one`, `Real.watsonChi_two`,
  `Complex.watsonChi_zero`, `Complex.watsonChi_one`, `Real.watsonChi_pos`,
  `Real.watsonChi_pos_of_neg_one_lt`, `Real.watsonChi_ne_zero`,
  `Real.watsonChi_mul_watsonChi_add_one`, `Complex.watsonChi_mul_watsonChi_add_one`,
  `Real.watsonChi_add_two`, `Real.continuousOn_watsonChi_Ici`, `Real.continuousOn_watsonChi_Ioi`,
  `Real.differentiableOn_watsonChi_Ioi`, `Complex.differentiableAt_watsonChi`,
  `Complex.differentiableOn_watsonChi`, `Real.strictMonoOn_watsonChi_Ioi`:
  definitions, functional equations, regularity, and strict monotonicity of $\chi$.
* `Real.hasSum_watson_hypergeometric`, `Real.two_div_pi_mul_watsonChi_sq_sub_eq`:
  Watson's ${}_2F_1(-1/2, -1/2; x; 1)$ hypergeometric identity and tail expansion of
  $\frac{2}{\pi}\chi(p)^2 - p$.
* `Real.strictAntiOn_two_div_pi_mul_watsonChi_sq_sub`,
  `Real.half_lt_two_div_pi_mul_watsonChi_sq_sub`, `Real.two_div_pi_mul_watsonChi_sq_sub_lt`,
  `Real.sqrt_pi_div_two_mul_lt_watsonChi`, `Real.watsonChi_lt_sqrt_pi_div_two_mul`,
  `Real.sqrt_two_mul_pi_div_two_lt_watsonChi`, `Real.watsonChi_two_bounds_witness`:
  strict anti-monotonicity of $\frac{2}{\pi}\chi(p)^2 - p$ on $[0, \infty)$, Watson's two-sided
  bounds $\sqrt{\frac{\pi}{2}(p + \frac{1}{2})} < \chi(p) < \sqrt{\frac{\pi}{2}(p +
  \frac{2}{\pi})}$, the $\sqrt{2\pi p}/2 < \chi(p)$ corollary, and a concrete check at $p = 2$.
* `Real.intervalIntegrable_sin_rpow_of_pos`,
  `Real.integral_sin_pow_div_sin_rpow_eq_regularizedGaussHGFun`,
  `Real.gamma_mul_re_regularizedGaussHGFun_le_watsonChi`,
  `Real.integral_sin_pow_div_sin_rpow_le_watsonChi`,
  `Real.integral_sin_pow_div_sin_rpow_eq_watsonChi`:
  sine-power integrability, regularized hypergeometric formula, and sharp $\chi(q)$ bound on
  $(0, \pi/2]$.

## References

* Gergő Nemes, *Asymptotic expansions for the generalised trigonometric integral and its zeros*,
  arXiv:2412.19174 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Polynomial Set Topology
open scoped Nat

/-! ### 1. Complex and Real Watson Gamma-Ratio Functions -/

namespace Complex

/-- Watson's complex Gamma-ratio function
`χ(p) = √π * Γ(p / 2 + 1) / Γ((p + 1) / 2)`. -/
noncomputable def watsonChi (p : ℂ) : ℂ :=
  (Real.sqrt Real.pi : ℂ) * Gamma (p / 2 + 1) / Gamma ((p + 1) / 2)

/-- Definitional unfolding of `Complex.watsonChi`. -/
theorem watsonChi_def (p : ℂ) :
    watsonChi p = (Real.sqrt Real.pi : ℂ) * Gamma (p / 2 + 1) / Gamma ((p + 1) / 2) := by
  unfold watsonChi; rfl

/-- Complex differentiability of `Complex.watsonChi` at any point `p` with `p / 2 + 1 ∉ -ℕ`. -/
theorem differentiableAt_watsonChi {p : ℂ} (hp : ∀ k : ℕ, p / 2 + 1 ≠ -(k : ℂ)) :
    DifferentiableAt ℂ watsonChi p := by
  have hfun : watsonChi = fun z : ℂ ↦
      (Real.sqrt Real.pi : ℂ) * Gamma (z / 2 + 1) * (Gamma ((z + 1) / 2))⁻¹ := by
    ext z
    rw [watsonChi_def, div_eq_mul_inv]
  rw [hfun]
  have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ Gamma (z / 2 + 1)) p :=
    (differentiableAt_Gamma _ hp).comp p
      (((differentiableAt_id (𝕜 := ℂ)).div_const (2 : ℂ)).add_const (1 : ℂ))
  have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ (Gamma ((z + 1) / 2))⁻¹) p :=
    (differentiable_one_div_Gamma.comp
      (((differentiable_id (𝕜 := ℂ)).add_const (1 : ℂ)).div_const (2 : ℂ))) p
  exact ((differentiableAt_const _).mul h1).mul h2

/-- Holomorphicity of `Complex.watsonChi` on the open right half-plane `{p : ℂ | 0 < p.re}`. -/
theorem differentiableOn_watsonChi :
    DifferentiableOn ℂ watsonChi {p : ℂ | 0 < p.re} := by
  intro p hp
  refine (differentiableAt_watsonChi fun k hk ↦ ?_).differentiableWithinAt
  have hre : 0 < (p / 2 + 1).re := by
    rw [add_re, div_ofNat_re, one_re]
    linarith [Set.mem_ofPred_eq.mp hp]
  have hneg : (-(k : ℂ)).re ≤ 0 := by
    rw [neg_re, natCast_re]
    exact neg_nonpos.mpr (Nat.cast_nonneg k)
  linarith [congrArg Complex.re hk]

/-- Duplication product identity for `Complex.watsonChi`:
`χ(p) * χ(p + 1) = (π / 2) * (p + 1)` whenever `p / 2 + 1 ∉ -ℕ` and `(p + 1) / 2 ∉ -ℕ`. -/
theorem watsonChi_mul_watsonChi_add_one {p : ℂ}
    (hp1 : ∀ k : ℕ, p / 2 + 1 ≠ -(k : ℂ)) (hp2 : ∀ k : ℕ, (p + 1) / 2 ≠ -(k : ℂ)) :
    watsonChi p * watsonChi (p + 1) = (Real.pi : ℂ) / 2 * (p + 1) := by
  have hp2_0 : (p + 1) / 2 ≠ 0 := by simpa using hp2 0
  have hG1 : Gamma (p / 2 + 1) ≠ 0 := Gamma_ne_zero hp1
  have hG2 : Gamma ((p + 1) / 2) ≠ 0 := Gamma_ne_zero hp2
  have hshift1 : (p + 1) / 2 + 1 = (p + 3) / 2 := by ring
  have hshift2 : (p + 1 + 1) / 2 = p / 2 + 1 := by ring
  have hpi : (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  rw [watsonChi_def, watsonChi_def, hshift2, hshift1, ← hshift1, Gamma_add_one _ hp2_0]
  calc
    (Real.sqrt Real.pi : ℂ) * Gamma (p / 2 + 1) / Gamma ((p + 1) / 2) *
        ((Real.sqrt Real.pi : ℂ) * ((p + 1) / 2 * Gamma ((p + 1) / 2)) / Gamma (p / 2 + 1))
        = (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) * ((p + 1) / 2) *
            (Gamma (p / 2 + 1) / Gamma (p / 2 + 1)) *
            (Gamma ((p + 1) / 2) / Gamma ((p + 1) / 2)) := by ring
    _ = (Real.pi : ℂ) / 2 * (p + 1) := by
          rw [hpi, div_self hG1, div_self hG2, mul_one, mul_one]; ring

end Complex

namespace Real

/-- Watson's real Gamma-ratio function
`χ(p) = √π * Γ(p / 2 + 1) / Γ((p + 1) / 2)`. -/
noncomputable def watsonChi (p : ℝ) : ℝ :=
  Real.sqrt Real.pi * Gamma (p / 2 + 1) / Gamma ((p + 1) / 2)

/-- Definitional unfolding of `Real.watsonChi`. -/
theorem watsonChi_def (p : ℝ) :
    watsonChi p = Real.sqrt Real.pi * Gamma (p / 2 + 1) / Gamma ((p + 1) / 2) := by
  unfold watsonChi; rfl

end Real

namespace Complex

/-- Compatibility of `Complex.watsonChi` with real coercion `ℝ → ℂ`. -/
@[simp, norm_cast]
theorem watsonChi_ofReal (p : ℝ) : watsonChi (p : ℂ) = (Real.watsonChi p : ℂ) := by
  rw [watsonChi_def, Real.watsonChi_def,
    show (p : ℂ) / 2 + 1 = ((p / 2 + 1 : ℝ) : ℂ) by push_cast; ring,
    show ((p : ℂ) + 1) / 2 = (((p + 1) / 2 : ℝ) : ℂ) by push_cast; ring,
    Gamma_ofReal, Gamma_ofReal]
  push_cast
  rfl

end Complex

namespace Real

/-- Evaluation at `0`: `Real.watsonChi 0 = 1`. -/
@[simp]
theorem watsonChi_zero : watsonChi 0 = 1 := by
  rw [watsonChi_def, zero_div, zero_add, Gamma_one, mul_one, one_div,
    ← one_div, Gamma_one_half_eq, div_self (Real.sqrt_ne_zero'.mpr Real.pi_pos)]

/-- Evaluation at `1`: `Real.watsonChi 1 = π / 2`. -/
@[simp]
theorem watsonChi_one : watsonChi 1 = Real.pi / 2 := by
  have h1 : (1 : ℝ) / 2 + 1 = 1 / 2 + 1 := rfl
  have h2 : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
  rw [watsonChi_def, h2, Gamma_one, div_one, Gamma_add_one (by norm_num),
    Gamma_one_half_eq]
  calc
    Real.sqrt Real.pi * (1 / 2 * Real.sqrt Real.pi) =
        (Real.sqrt Real.pi * Real.sqrt Real.pi) / 2 := by ring
    _ = Real.pi / 2 := by rw [Real.mul_self_sqrt Real.pi_pos.le]

/-- Evaluation at `2`: `Real.watsonChi 2 = 2`. -/
@[simp]
theorem watsonChi_two : watsonChi 2 = 2 := by
  have h1 : (2 : ℝ) / 2 + 1 = 2 := by norm_num
  have h2 : ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 := by norm_num
  rw [watsonChi_def, h1, h2, Gamma_two, Gamma_add_one (by norm_num), Gamma_one_half_eq, mul_one]
  have hsq : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp [hsq]

/-- Strict positivity of `Real.watsonChi` on `(-1, ∞)`. -/
theorem watsonChi_pos_of_neg_one_lt {p : ℝ} (hp : -1 < p) : 0 < watsonChi p := by
  rw [watsonChi_def]
  exact div_pos (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Gamma_pos_of_pos (by linarith)))
    (Gamma_pos_of_pos (by linarith))

/-- Strict positivity of `Real.watsonChi` on `(0, ∞)`. -/
theorem watsonChi_pos {p : ℝ} (hp : 0 < p) : 0 < watsonChi p :=
  watsonChi_pos_of_neg_one_lt (by linarith)

/-- Nonvanishing of `Real.watsonChi` on `(0, ∞)`. -/
theorem watsonChi_ne_zero {p : ℝ} (hp : 0 < p) : watsonChi p ≠ 0 :=
  (watsonChi_pos hp).ne'

/-- Duplication product identity: `Real.watsonChi p * Real.watsonChi (p + 1) = (π / 2) * (p + 1)`
for `0 < p`. -/
theorem watsonChi_mul_watsonChi_add_one {p : ℝ} (hp : 0 < p) :
    watsonChi p * watsonChi (p + 1) = Real.pi / 2 * (p + 1) := by
  have hc := Complex.watsonChi_mul_watsonChi_add_one (p := (p : ℂ))
    (fun k hk ↦ by
      have hre : 0 < ((p : ℂ) / 2 + 1).re := by
        rw [Complex.add_re, Complex.div_ofNat_re, Complex.ofReal_re, Complex.one_re]; linarith
      have hneg : (-(k : ℂ)).re ≤ 0 := by
        rw [Complex.neg_re, Complex.natCast_re]; exact neg_nonpos.mpr (Nat.cast_nonneg k)
      linarith [congrArg Complex.re hk])
    (fun k hk ↦ by
      have hre : 0 < (((p : ℂ) + 1) / 2).re := by
        rw [Complex.div_ofNat_re, Complex.add_re, Complex.ofReal_re, Complex.one_re]; linarith
      have hneg : (-(k : ℂ)).re ≤ 0 := by
        rw [Complex.neg_re, Complex.natCast_re]; exact neg_nonpos.mpr (Nat.cast_nonneg k)
      linarith [congrArg Complex.re hk])
  rw [show (p : ℂ) + 1 = ((p + 1 : ℝ) : ℂ) by push_cast; ring,
    Complex.watsonChi_ofReal, Complex.watsonChi_ofReal,
    ← Complex.ofReal_mul] at hc
  rw [← Complex.ofReal_inj]
  simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_add, Complex.ofReal_one] using hc

/-- Step-two recurrence: `Real.watsonChi (p + 2) = ((p + 2) / (p + 1)) * Real.watsonChi p` for
`0 < p`. -/
theorem watsonChi_add_two {p : ℝ} (hp : 0 < p) :
    watsonChi (p + 2) = (p + 2) / (p + 1) * watsonChi p := by
  have h1 := watsonChi_mul_watsonChi_add_one hp
  have h2 := watsonChi_mul_watsonChi_add_one (by linarith : 0 < p + 1)
  rw [show p + 1 + 1 = p + 2 by ring] at h2
  have hne : watsonChi (p + 1) ≠ 0 := watsonChi_ne_zero (by linarith)
  have hp1 : p + 1 ≠ 0 := by linarith
  calc
    watsonChi (p + 2) = (watsonChi (p + 1) * watsonChi (p + 2)) / watsonChi (p + 1) := by
      field_simp [hne]
    _ = (Real.pi / 2 * (p + 2)) / (Real.pi / 2 * (p + 1) / watsonChi p) := by
      rw [h2, ← h1]; field_simp [hne, watsonChi_ne_zero hp]
    _ = (p + 2) / (p + 1) * watsonChi p := by
      field_simp [Real.pi_ne_zero, hp1]

private lemma differentiableAt_watsonChi_of_neg_one_lt {p : ℝ} (hp : -1 < p) :
    DifferentiableAt ℝ watsonChi p := by
  have hC := Complex.differentiableAt_watsonChi (p := (p : ℂ)) fun k hk ↦ by
    have hre : 0 < ((p : ℂ) / 2 + 1).re := by
      rw [Complex.add_re, Complex.div_ofNat_re, Complex.ofReal_re, Complex.one_re]; linarith
    have hneg : (-(k : ℂ)).re ≤ 0 := by
      rw [Complex.neg_re, Complex.natCast_re]; exact neg_nonpos.mpr (Nat.cast_nonneg k)
    linarith [congrArg Complex.re hk]
  have hR := hC.hasDerivAt.real_of_complex.differentiableAt
  refine hR.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  simp [Complex.watsonChi_ofReal]

/-- Continuity of `Real.watsonChi` on `[0, ∞)`. -/
theorem continuousOn_watsonChi_Ici : ContinuousOn watsonChi (Set.Ici 0) :=
  fun p hp ↦ (differentiableAt_watsonChi_of_neg_one_lt
    (by linarith [Set.mem_Ici.mp hp])).continuousAt.continuousWithinAt

/-- Continuity of `Real.watsonChi` on `(0, ∞)`. -/
theorem continuousOn_watsonChi_Ioi : ContinuousOn watsonChi (Set.Ioi 0) :=
  continuousOn_watsonChi_Ici.mono Set.Ioi_subset_Ici_self

/-- Differentiability of `Real.watsonChi` on `(0, ∞)`. -/
theorem differentiableOn_watsonChi_Ioi : DifferentiableOn ℝ watsonChi (Set.Ioi 0) :=
  fun p hp ↦ (differentiableAt_watsonChi_of_neg_one_lt
    (by linarith [Set.mem_Ioi.mp hp])).differentiableWithinAt

private lemma hasDerivAt_Gamma_mul_digamma {y : ℝ} (hy : 0 < y) :
    HasDerivAt Gamma (Gamma y * digamma y) y := by
  have hreg : ∀ m : ℕ, y ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd : HasDerivAt Gamma (deriv Gamma y) y := (differentiableAt_Gamma hreg).hasDerivAt
  refine hd.congr_deriv ?_
  rw [digamma_def, logDeriv_apply, mul_div_cancel₀ _ (Gamma_pos_of_pos hy).ne']

/-- Strict monotonicity of `Real.watsonChi` on `(-1, ∞)`. -/
theorem strictMonoOn_watsonChi_Ioi : StrictMonoOn watsonChi (Set.Ioi (-1 : ℝ)) := by
  have hcont : ContinuousOn watsonChi (Set.Ioi (-1 : ℝ)) := fun p hp ↦
    (differentiableAt_watsonChi_of_neg_one_lt (Set.mem_Ioi.mp hp)).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioi (-1 : ℝ)) hcont fun p hp ↦ ?_
  rw [interior_Ioi, Set.mem_Ioi] at hp
  have hp1 : 0 < p / 2 + 1 := by linarith
  have hp2 : 0 < (p + 1) / 2 := by linarith
  have hnum : HasDerivAt (fun t : ℝ ↦ Real.sqrt Real.pi * Gamma (t / 2 + 1))
      (Real.sqrt Real.pi * (Gamma (p / 2 + 1) * digamma (p / 2 + 1) * (1 / 2))) p := by
    have hinner : HasDerivAt (fun t : ℝ ↦ t / 2 + 1) (1 / 2) p := by
      simpa using ((hasDerivAt_id p).div_const 2).add_const 1
    exact ((hasDerivAt_Gamma_mul_digamma hp1).comp p hinner).const_mul (Real.sqrt Real.pi)
  have hden : HasDerivAt (fun t : ℝ ↦ Gamma ((t + 1) / 2))
      (Gamma ((p + 1) / 2) * digamma ((p + 1) / 2) * (1 / 2)) p := by
    have hinner : HasDerivAt (fun t : ℝ ↦ (t + 1) / 2) (1 / 2) p := by
      simpa using ((hasDerivAt_id p).add_const 1).div_const 2
    exact (hasDerivAt_Gamma_mul_digamma hp2).comp p hinner
  have hquot : HasDerivAt watsonChi
      (watsonChi p / 2 * (digamma (p / 2 + 1) - digamma ((p + 1) / 2))) p := by
    refine (hnum.div hden (Gamma_pos_of_pos hp2).ne').congr_deriv ?_
    have hG2 : Gamma ((p + 1) / 2) ≠ 0 := (Gamma_pos_of_pos hp2).ne'
    rw [watsonChi_def]
    field_simp [hG2]
  rw [hquot.deriv]
  have hdig : digamma ((p + 1) / 2) < digamma (p / 2 + 1) :=
    strictMonoOn_digamma_Ioi (Set.mem_Ioi.mpr hp2) (Set.mem_Ioi.mpr hp1) (by linarith)
  exact mul_pos (half_pos (watsonChi_pos_of_neg_one_lt hp)) (sub_pos.mpr hdig)

end Real

namespace Complex

/-- Value of `Complex.watsonChi` at `0`: `Complex.watsonChi 0 = 1`. -/
@[simp]
theorem watsonChi_zero : watsonChi 0 = 1 := by
  rw [← ofReal_zero, watsonChi_ofReal, Real.watsonChi_zero, ofReal_one]

/-- Value of `Complex.watsonChi` at `1`: `Complex.watsonChi 1 = π / 2`. -/
@[simp]
theorem watsonChi_one : watsonChi 1 = (Real.pi : ℂ) / 2 := by
  rw [← ofReal_one, watsonChi_ofReal, Real.watsonChi_one, ofReal_div, ofReal_ofNat]

end Complex

/-! ### 2. Watson's Hypergeometric Identity -/

namespace Real

/-- **Watson's hypergeometric identity**: for every `x > 0`,
`∑' n, ((-1 / 2)_n)^2 / (n! * (x)_n) = Γ(x) * Γ(x + 1) / Γ(x + 1 / 2)^2`. -/
theorem hasSum_watson_hypergeometric {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ ((ascPochhammer ℝ n).eval (-1 / 2 : ℝ)) ^ 2 /
        ((n.factorial : ℝ) * (ascPochhammer ℝ n).eval x))
      (Gamma x * Gamma (x + 1) / (Gamma (x + 1 / 2)) ^ 2) := by
  have hc : ∀ n : ℕ, x + (n : ℝ) ≠ 0 := fun n ↦ by positivity
  have hcab : 0 < x - (-1 / 2 : ℝ) - (-1 / 2 : ℝ) := by linarith
  have hgauss := hasSum_ordinaryHypergeometricCoefficient (a := (-1 / 2 : ℝ))
    (b := (-1 / 2 : ℝ)) (c := x) hc hcab
  have hsum_eq : Gamma x * Gamma (x - (-1 / 2 : ℝ) - (-1 / 2 : ℝ)) /
      (Gamma (x - (-1 / 2 : ℝ)) * Gamma (x - (-1 / 2 : ℝ))) =
      Gamma x * Gamma (x + 1) / (Gamma (x + 1 / 2)) ^ 2 := by
    have h1 : x - (-1 / 2 : ℝ) - (-1 / 2 : ℝ) = x + 1 := by ring
    have h2 : x - (-1 / 2 : ℝ) = x + 1 / 2 := by ring
    rw [h1, h2, sq]
  rw [hsum_eq] at hgauss
  refine hgauss.congr_fun fun n ↦ ?_
  simp only [ordinaryHypergeometricCoefficient]
  ring

private lemma ascPochhammer_eval_add_two (x : ℝ) (n : ℕ) :
    (ascPochhammer ℝ (n + 2)).eval x = x * ∏ j ∈ Finset.Icc 1 (n + 1), (x + (j : ℝ)) := by
  induction n with
  | zero =>
    rw [zero_add, ascPochhammer_succ_right, eval_mul, ascPochhammer_one, eval_X,
      eval_add, eval_X, eval_natCast, Finset.Icc_self, Finset.prod_singleton]
  | succ n ih =>
    rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast, ih,
      Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 2)]
    push_cast
    ring

/-- **Watson's series for `2 / π * χ(p)^2 - p`**: for every `p > 0`,
`2 / π * χ(p)^2 - p =`
`1 / 2 + 2 * ∑' n, ((-1 / 2)_{n+2})^2 / ((n + 2)! * ∏_{j=1}^{n+1} (p / 2 + j))`. -/
theorem two_div_pi_mul_watsonChi_sq_sub_eq {p : ℝ} (hp : 0 < p) :
    2 / Real.pi * (watsonChi p) ^ 2 - p =
      1 / 2 + 2 * ∑' n : ℕ, ((ascPochhammer ℝ (n + 2)).eval (-1 / 2 : ℝ)) ^ 2 /
        (((n + 2).factorial : ℝ) * ∏ j ∈ Finset.Icc 1 (n + 1), (p / 2 + (j : ℝ))) := by
  set x : ℝ := p / 2
  have hx : 0 < x := by positivity
  let f : ℕ → ℝ := fun n ↦ ((ascPochhammer ℝ n).eval (-1 / 2 : ℝ)) ^ 2 /
    ((n.factorial : ℝ) * (ascPochhammer ℝ n).eval x)
  have hf_hasSum : HasSum f (Gamma x * Gamma (x + 1) / (Gamma (x + 1 / 2)) ^ 2) :=
    hasSum_watson_hypergeometric hx
  have hf_sum := hf_hasSum.summable
  have hsplit := hf_sum.sum_add_tsum_nat_add 2
  rw [hf_hasSum.tsum_eq, Finset.sum_range_succ, Finset.sum_range_one] at hsplit
  have hf0 : f 0 = 1 := by simp [f]
  have hf1 : f 1 = 1 / (4 * x) := by
    simp only [f, ascPochhammer_one, eval_X, Nat.factorial_one, Nat.cast_one, one_mul]
    ring
  have hchi_sq : 2 / Real.pi * (watsonChi p) ^ 2 =
      2 * x * (Gamma x * Gamma (x + 1) / (Gamma (x + 1 / 2)) ^ 2) := by
    have hpx : p / 2 = x := rfl
    have hpx1 : (p + 1) / 2 = x + 1 / 2 := by dsimp [x]; ring
    rw [watsonChi_def, hpx, hpx1, div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le,
      Gamma_add_one hx.ne']
    field_simp [Real.pi_ne_zero]
  have hmul_tail : 2 * x * (∑' n : ℕ, f (n + 2)) =
      2 * ∑' n : ℕ, ((ascPochhammer ℝ (n + 2)).eval (-1 / 2 : ℝ)) ^ 2 /
        (((n + 2).factorial : ℝ) * ∏ j ∈ Finset.Icc 1 (n + 1), (x + (j : ℝ))) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp only [f]
    rw [ascPochhammer_eval_add_two x n]
    have hprod_ne : ∏ j ∈ Finset.Icc 1 (n + 1), (x + (j : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity
    have hfac_ne : ((n + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n + 2).factorial_ne_zero
    field_simp [hx.ne', hprod_ne, hfac_ne]
  have h2x_eq : 2 * x = p := by dsimp [x]; ring
  calc
    2 / Real.pi * (watsonChi p) ^ 2 - p
        = 2 * x * (f 0 + f 1 + ∑' n : ℕ, f (n + 2)) - p := by
          rw [hchi_sq, hsplit]
    _ = (2 * x * 1 + 2 * x * (1 / (4 * x)) + 2 * x * ∑' n : ℕ, f (n + 2)) - p := by
          rw [hf0, hf1]; ring
    _ = 1 / 2 + 2 * ∑' n : ℕ, ((ascPochhammer ℝ (n + 2)).eval (-1 / 2 : ℝ)) ^ 2 /
          (((n + 2).factorial : ℝ) * ∏ j ∈ Finset.Icc 1 (n + 1), (p / 2 + (j : ℝ))) := by
          rw [hmul_tail, show 2 * x * (1 / (4 * x)) = 1 / 2 by field_simp [hx.ne']; ring,
            mul_one, h2x_eq]
          ring

/-! ### 3. Monotonicity and Watson's Two-Sided Inequality -/

private lemma ascPochhammer_neg_half_ne_zero (n : ℕ) :
    (ascPochhammer ℝ n).eval (-1 / 2 : ℝ) ≠ 0 := by
  intro h
  obtain ⟨k, _, hk⟩ := (ascPochhammer_eval_eq_zero_iff n (-1 / 2 : ℝ)).mp h
  have hcast : ((2 * k : ℕ) : ℝ) = (1 : ℕ) := by
    push_cast
    linarith
  have hnat : 2 * k = 1 := Nat.cast_injective hcast
  omega

private noncomputable def watsonTailTerm (p : ℝ) (n : ℕ) : ℝ :=
  ((ascPochhammer ℝ (n + 2)).eval (-1 / 2 : ℝ)) ^ 2 /
    (((n + 2).factorial : ℝ) * ∏ j ∈ Finset.Icc 1 (n + 1), (p / 2 + (j : ℝ)))

private lemma summable_watsonTailTerm {p : ℝ} (hp : 0 < p) : Summable (watsonTailTerm p) := by
  have hx : 0 < p / 2 := half_pos hp
  let f : ℕ → ℝ := fun n ↦ ((ascPochhammer ℝ n).eval (-1 / 2 : ℝ)) ^ 2 /
    ((n.factorial : ℝ) * (ascPochhammer ℝ n).eval (p / 2))
  have hf_sum : Summable (fun n : ℕ ↦ f (n + 2)) :=
    (hasSum_watson_hypergeometric hx).summable.comp_injective (add_left_injective 2)
  have hmul : Summable (fun n : ℕ ↦ (p / 2) * f (n + 2)) := hf_sum.mul_left (p / 2)
  refine hmul.congr fun n ↦ ?_
  dsimp only [f, watsonTailTerm]
  rw [ascPochhammer_eval_add_two (p / 2) n]
  have hprod_ne : ∏ j ∈ Finset.Icc 1 (n + 1), (p / 2 + (j : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity
  have hfac_ne : ((n + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n + 2).factorial_ne_zero
  field_simp [hx.ne', hprod_ne, hfac_ne]

private lemma watsonTailTerm_pos {p : ℝ} (hp : 0 < p) (n : ℕ) : 0 < watsonTailTerm p n := by
  dsimp only [watsonTailTerm]
  have hnum : 0 < ((ascPochhammer ℝ (n + 2)).eval (-1 / 2 : ℝ)) ^ 2 :=
    sq_pos_of_ne_zero (ascPochhammer_neg_half_ne_zero (n + 2))
  have hprod : 0 < ∏ j ∈ Finset.Icc 1 (n + 1), (p / 2 + (j : ℝ)) :=
    Finset.prod_pos fun j _ ↦ by positivity
  exact div_pos hnum (mul_pos (Nat.cast_pos.mpr (n + 2).factorial_pos) hprod)

private lemma prod_Icc_lt_prod_Icc {p q : ℝ} (hp : 0 < p) (hpq : p < q) (n : ℕ) :
    ∏ j ∈ Finset.Icc 1 (n + 1), (p / 2 + (j : ℝ)) <
      ∏ j ∈ Finset.Icc 1 (n + 1), (q / 2 + (j : ℝ)) := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.Icc_self, Finset.prod_singleton]
    linarith
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 2),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 2)]
    have hq : 0 < q := hp.trans hpq
    have hpos_q : 0 < ∏ j ∈ Finset.Icc 1 (n + 1), (q / 2 + (j : ℝ)) :=
      Finset.prod_pos fun j _ ↦ by positivity
    have hpos2 : 0 < p / 2 + ((n + 2 : ℕ) : ℝ) := by positivity
    exact mul_lt_mul' ih.le (by linarith) hpos2.le hpos_q

private lemma watsonTailTerm_lt {p q : ℝ} (hp : 0 < p) (hpq : p < q) (n : ℕ) :
    watsonTailTerm q n < watsonTailTerm p n := by
  dsimp only [watsonTailTerm]
  have hnum : 0 < ((ascPochhammer ℝ (n + 2)).eval (-1 / 2 : ℝ)) ^ 2 :=
    sq_pos_of_ne_zero (ascPochhammer_neg_half_ne_zero (n + 2))
  have hprod_pos : 0 < ∏ j ∈ Finset.Icc 1 (n + 1), (p / 2 + (j : ℝ)) :=
    Finset.prod_pos fun j _ ↦ by positivity
  have hprod_lt : ∏ j ∈ Finset.Icc 1 (n + 1), (p / 2 + (j : ℝ)) <
      ∏ j ∈ Finset.Icc 1 (n + 1), (q / 2 + (j : ℝ)) :=
    prod_Icc_lt_prod_Icc hp hpq n
  have hfac_pos : (0 : ℝ) < ((n + 2).factorial : ℝ) :=
    Nat.cast_pos.mpr (n + 2).factorial_pos
  exact div_lt_div_of_pos_left hnum (mul_pos hfac_pos hprod_pos)
    (mul_lt_mul_of_pos_left hprod_lt hfac_pos)

/-- Strict anti-monotonicity of `p ↦ 2 / π * (Real.watsonChi p) ^ 2 - p` on `[0, ∞)`. -/
theorem strictAntiOn_two_div_pi_mul_watsonChi_sq_sub :
    StrictAntiOn (fun p : ℝ ↦ 2 / Real.pi * (watsonChi p) ^ 2 - p) (Set.Ici 0) := by
  let F : ℝ → ℝ := fun p ↦ 2 / Real.pi * (watsonChi p) ^ 2 - p
  have hIoi : StrictAntiOn F (Set.Ioi 0) := by
    intro p hp q hq hpq
    have hp0 : 0 < p := Set.mem_Ioi.mp hp
    have hq0 : 0 < q := Set.mem_Ioi.mp hq
    dsimp only [F]
    rw [two_div_pi_mul_watsonChi_sq_sub_eq hp0, two_div_pi_mul_watsonChi_sq_sub_eq hq0]
    have hlt := (summable_watsonTailTerm hq0).tsum_lt_tsum
      (fun n ↦ (watsonTailTerm_lt hp0 hpq n).le) (watsonTailTerm_lt hp0 hpq 0)
      (summable_watsonTailTerm hp0)
    change 1 / 2 + 2 * ∑' n : ℕ, watsonTailTerm q n <
      1 / 2 + 2 * ∑' n : ℕ, watsonTailTerm p n
    linarith
  have hcont : ContinuousOn F (Set.Ici 0) :=
    ((continuousOn_const.mul (continuousOn_watsonChi_Ici.pow 2)).sub continuousOn_id)
  intro a ha b hb hab
  rcases (Set.mem_Ici.mp ha).eq_or_lt with rfl | ha_pos
  · let r : ℝ := b / 2
    have hr_pos : 0 < r := half_pos hab
    have hrb : r < b := half_lt_self hab
    have hFrb : F b < F r := hIoi hr_pos (Set.mem_Ioi.mpr hab) hrb
    have hle : F r ≤ F 0 := by
      have htend : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) :=
        (hcont 0 Set.self_mem_Ici).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
      refine ge_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT hr_pos] with x hx
      exact (hIoi hx.1 hr_pos hx.2).le
    exact hFrb.trans_le hle
  · exact hIoi ha_pos (Set.mem_Ioi.mpr (ha_pos.trans hab)) hab

/-- Strict lower bound `1 / 2 < 2 / π * χ(p)^2 - p` for `0 < p`. -/
theorem half_lt_two_div_pi_mul_watsonChi_sq_sub {p : ℝ} (hp : 0 < p) :
    1 / 2 < 2 / Real.pi * (watsonChi p) ^ 2 - p := by
  rw [two_div_pi_mul_watsonChi_sq_sub_eq hp]
  have htsum : 0 < ∑' n : ℕ, watsonTailTerm p n :=
    (watsonTailTerm_pos hp 0).trans_le
      ((summable_watsonTailTerm hp).le_tsum 0 fun n _ ↦ (watsonTailTerm_pos hp n).le)
  change 1 / 2 < 1 / 2 + 2 * ∑' n : ℕ, watsonTailTerm p n
  linarith

/-- Strict upper bound `2 / π * χ(p)^2 - p < 2 / π` for `0 < p`. -/
theorem two_div_pi_mul_watsonChi_sq_sub_lt {p : ℝ} (hp : 0 < p) :
    2 / Real.pi * (watsonChi p) ^ 2 - p < 2 / Real.pi := by
  have hanti := strictAntiOn_two_div_pi_mul_watsonChi_sq_sub
    Set.self_mem_Ici (Set.mem_Ici.mpr hp.le) hp
  simpa [watsonChi_zero] using hanti

/-- **Watson's lower bound**: `√(π / 2 * (p + 1 / 2)) < Real.watsonChi p` for `0 < p`. -/
theorem sqrt_pi_div_two_mul_lt_watsonChi {p : ℝ} (hp : 0 < p) :
    Real.sqrt (Real.pi / 2 * (p + 1 / 2)) < watsonChi p := by
  have hlt := half_lt_two_div_pi_mul_watsonChi_sq_sub hp
  have hsq : Real.pi / 2 * (p + 1 / 2) < (watsonChi p) ^ 2 := by
    have hmul := mul_lt_mul_of_pos_left (by linarith : p + 1 / 2 < 2 / Real.pi * (watsonChi p) ^ 2)
      (half_pos Real.pi_pos)
    rwa [show Real.pi / 2 * (2 / Real.pi * (watsonChi p) ^ 2) = (watsonChi p) ^ 2 by
      field_simp [Real.pi_ne_zero]] at hmul
  rw [← Real.sqrt_sq (watsonChi_pos hp).le]
  exact Real.sqrt_lt_sqrt (by positivity) hsq

/-- **Watson's upper bound**: `Real.watsonChi p < √(π / 2 * (p + 2 / π))` for `0 < p`. -/
theorem watsonChi_lt_sqrt_pi_div_two_mul {p : ℝ} (hp : 0 < p) :
    watsonChi p < Real.sqrt (Real.pi / 2 * (p + 2 / Real.pi)) := by
  have hlt := two_div_pi_mul_watsonChi_sq_sub_lt hp
  have hsq : (watsonChi p) ^ 2 < Real.pi / 2 * (p + 2 / Real.pi) := by
    have hmul := mul_lt_mul_of_pos_left
      (by linarith : 2 / Real.pi * (watsonChi p) ^ 2 < p + 2 / Real.pi) (half_pos Real.pi_pos)
    rwa [show Real.pi / 2 * (2 / Real.pi * (watsonChi p) ^ 2) = (watsonChi p) ^ 2 by
      field_simp [Real.pi_ne_zero]] at hmul
  exact Real.lt_sqrt_of_sq_lt hsq

/-- Immediate lower bound `√(2 * π * p) / 2 < Real.watsonChi p` for `0 < p`. -/
theorem sqrt_two_mul_pi_div_two_lt_watsonChi {p : ℝ} (hp : 0 < p) :
    Real.sqrt (2 * Real.pi * p) / 2 < watsonChi p := by
  have h1 : Real.sqrt (2 * Real.pi * p) / 2 = Real.sqrt (Real.pi / 2 * p) := by
    rw [show 2 * Real.pi * p = (2 : ℝ) ^ 2 * (Real.pi / 2 * p) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    ring
  have h2 : Real.sqrt (Real.pi / 2 * p) < Real.sqrt (Real.pi / 2 * (p + 1 / 2)) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith [Real.pi_pos])
  exact h1.symm ▸ h2.trans (sqrt_pi_div_two_mul_lt_watsonChi hp)

/-- Concrete non-vacuity check at `p = 2` (`watsonChi 2 = 2`):
`√(π / 2 * (2 + 1 / 2)) < 2 < √(π / 2 * (2 + 2 / π))`. -/
theorem watsonChi_two_bounds_witness :
    Real.sqrt (Real.pi / 2 * (2 + 1 / 2)) < watsonChi 2 ∧
      watsonChi 2 < Real.sqrt (Real.pi / 2 * (2 + 2 / Real.pi)) :=
  ⟨sqrt_pi_div_two_mul_lt_watsonChi zero_lt_two,
    watsonChi_lt_sqrt_pi_div_two_mul zero_lt_two⟩

/-! ### 4. Euler Beta and Regularized Hypergeometric Sine-Power Integrals -/

private lemma hasDerivWithinAt_sin_div_sin_sq {θ α : ℝ} :
    HasDerivWithinAt (fun t : ℝ ↦ (Real.sin t / Real.sin θ) ^ 2)
      (2 * Real.sin α * Real.cos α / (Real.sin θ) ^ 2) (Set.Ioo 0 θ) α := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin t / Real.sin θ) (Real.cos α / Real.sin θ) α :=
    (Real.hasDerivAt_sin α).div_const (Real.sin θ)
  have h2 := (h1.pow 2).hasDerivWithinAt (s := Set.Ioo 0 θ)
  refine h2.congr_deriv ?_
  ring

private lemma injOn_sin_div_sin_sq {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2) :
    Set.InjOn (fun t : ℝ ↦ (Real.sin t / Real.sin θ) ^ 2) (Set.Ioo 0 θ) := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  intro a ha b hb hab
  have ha_mem : a ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [ha.1, Real.pi_pos], ha.2.le.trans hθpi⟩
  have hb_mem : b ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hb.1, Real.pi_pos], hb.2.le.trans hθpi⟩
  have ha_sin : 0 ≤ Real.sin a / Real.sin θ :=
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ha.1.le (by linarith [ha.2, Real.pi_pos]))
      hsin_pos.le
  have hb_sin : 0 ≤ Real.sin b / Real.sin θ :=
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hb.1.le (by linarith [hb.2, Real.pi_pos]))
      hsin_pos.le
  have hsq : Real.sin a / Real.sin θ = Real.sin b / Real.sin θ := by
    have := congrArg Real.sqrt hab
    simpa [Real.sqrt_sq ha_sin, Real.sqrt_sq hb_sin] using this
  exact Real.strictMonoOn_sin.injOn ha_mem hb_mem ((div_left_inj₀ hsin_pos.ne').mp hsq)

private lemma image_sin_div_sin_sq_Ioo {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2) :
    (fun t : ℝ ↦ (Real.sin t / Real.sin θ) ^ 2) '' Set.Ioo 0 θ = Set.Ioo 0 1 := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  ext u
  constructor
  · rintro ⟨α, hα, rfl⟩
    have hα_pos : 0 < Real.sin α :=
      Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, Real.pi_pos])
    have hα_lt : Real.sin α < Real.sin θ := Real.strictMonoOn_sin
      ⟨by linarith [hα.1, Real.pi_pos], hα.2.le.trans hθpi⟩
      ⟨by linarith [Real.pi_pos], hθpi⟩ hα.2
    have hdiv_pos : 0 < Real.sin α / Real.sin θ := div_pos hα_pos hsin_pos
    have hdiv_lt : Real.sin α / Real.sin θ < 1 := (div_lt_one hsin_pos).mpr hα_lt
    exact ⟨sq_pos_of_pos hdiv_pos, by nlinarith⟩
  · intro hu
    have hcont : ContinuousOn (fun t : ℝ ↦ (Real.sin t / Real.sin θ) ^ 2) (Set.Icc 0 θ) := by
      fun_prop
    have h0 : (Real.sin 0 / Real.sin θ) ^ 2 = 0 := by simp
    have h1 : (Real.sin θ / Real.sin θ) ^ 2 = 1 := by rw [div_self hsin_pos.ne', one_pow]
    have him := intermediate_value_Ioo hθ0.le hcont
    rw [h0, h1] at him
    exact him hu

private lemma abs_deriv_sin_sq_smul {q θ α : ℝ} (hθpi : θ ≤ Real.pi / 2)
    (hα : α ∈ Set.Ioo 0 θ) :
    |2 * Real.sin α * Real.cos α / (Real.sin θ) ^ 2| •
        ((1 / 2 : ℝ) * (Real.sin θ) ^ q *
          (((Real.sin α / Real.sin θ) ^ 2) ^ (q / 2 - 1) *
            (1 - (Real.sin θ) ^ 2 * (Real.sin α / Real.sin θ) ^ 2) ^ (-1 / 2 : ℝ))) =
      (Real.sin α) ^ (q - 1) := by
  have hθ0 : 0 < θ := hα.1.trans hα.2
  have hsin_θ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hsin_α : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, Real.pi_pos])
  have hcos_α : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hα.1, Real.pi_pos], hα.2.trans_le hθpi⟩
  rw [smul_eq_mul, abs_of_pos (by positivity)]
  have hsub : 1 - (Real.sin θ) ^ 2 * (Real.sin α / Real.sin θ) ^ 2 = (Real.cos α) ^ 2 := by
    have h1 : (Real.sin θ) ^ 2 * (Real.sin α / Real.sin θ) ^ 2 = (Real.sin α) ^ 2 := by
      field_simp [hsin_θ.ne']
    rw [h1]
    linarith [Real.sin_sq_add_cos_sq α]
  have hcos_pow : ((Real.cos α) ^ 2) ^ (-1 / 2 : ℝ) = (Real.cos α)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hcos_α.le]
    norm_num [Real.rpow_neg_one]
  have hsin_div_pos : 0 < Real.sin α / Real.sin θ := div_pos hsin_α hsin_θ
  have hpow_two : ((Real.sin α / Real.sin θ) ^ 2) ^ (q / 2 - 1) =
      (Real.sin α / Real.sin θ) ^ (q - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hsin_div_pos.le]
    congr 1
    push_cast
    ring
  have hsin_div_mul : (Real.sin α / Real.sin θ) * (Real.sin α / Real.sin θ) ^ (q - 2) =
      (Real.sin α / Real.sin θ) ^ (q - 1) := by
    conv_lhs =>
      lhs
      rw [← Real.rpow_one (Real.sin α / Real.sin θ)]
    rw [← Real.rpow_add hsin_div_pos]
    congr 1
    ring
  have hsin_θ_mul : (Real.sin θ) ^ q / Real.sin θ = (Real.sin θ) ^ (q - 1) := by
    conv_rhs => rw [show q - 1 = q + (-1) by ring]
    rw [Real.rpow_add hsin_θ, Real.rpow_neg_one, div_eq_mul_inv]
  rw [hsub, hcos_pow, hpow_two]
  calc
    (2 * Real.sin α * Real.cos α / (Real.sin θ) ^ 2) *
        ((1 / 2 : ℝ) * (Real.sin θ) ^ q *
          ((Real.sin α / Real.sin θ) ^ (q - 2) * (Real.cos α)⁻¹))
        = (Real.cos α * (Real.cos α)⁻¹) * (2 * (1 / 2 : ℝ)) *
            ((Real.sin α / Real.sin θ) * (Real.sin α / Real.sin θ) ^ (q - 2)) *
            ((Real.sin θ) ^ q / Real.sin θ) := by ring
    _ = 1 * 1 * (Real.sin α / Real.sin θ) ^ (q - 1) * (Real.sin θ) ^ (q - 1) := by
          rw [mul_inv_cancel₀ hcos_α.ne', hsin_div_mul, hsin_θ_mul]; norm_num
    _ = (Real.sin α / Real.sin θ * Real.sin θ) ^ (q - 1) := by
          rw [one_mul, one_mul, ← Real.mul_rpow hsin_div_pos.le hsin_θ.le]
    _ = (Real.sin α) ^ (q - 1) := by rw [div_mul_cancel₀ _ hsin_θ.ne']

private lemma integrableOn_sin_beta_kernel {q : ℝ} (hq : 0 < q) {x : ℝ} (hx1 : x ≤ 1) :
    IntegrableOn (fun t : ℝ ↦ t ^ (q / 2 - 1) * (1 - x * t) ^ (-1 / 2 : ℝ)) (Set.Ioo 0 1) := by
  have hbeta : IntegrableOn (fun t : ℝ ↦ t ^ (q / 2 - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1))
      (Set.Ioo 0 1) :=
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := q / 2) (b := 1 / 2)).mpr
      ⟨half_pos hq, by norm_num⟩
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (q / 2 - 1) * (1 - x * t) ^ (-1 / 2 : ℝ))
      (Set.Ioo 0 1) := by
    refine ContinuousOn.mul (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl ht.1.ne')
      (ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl ?_)
    have hxt : x * t < 1 := by nlinarith [ht.1, ht.2]
    linarith
  refine hbeta.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hle : 1 - t ≤ 1 - x * t := by nlinarith [ht.1, ht.2]
  have hrpow : (1 - x * t) ^ (-1 / 2 : ℝ) ≤ (1 - t) ^ (-1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos h1t hle (by norm_num)
  have hnonneg : 0 ≤ t ^ (q / 2 - 1) * (1 - x * t) ^ (-1 / 2 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (h1t.le.trans hle) _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]
  exact mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg ht.1.le _)

/-- Interval integrability of `α ↦ (Real.sin α) ^ (q - 1)` on `[0, θ]` for `0 < q` and
`0 ≤ θ ≤ π / 2`. -/
theorem intervalIntegrable_sin_rpow_of_pos {q θ : ℝ} (hq : 0 < q)
    (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi / 2) :
    IntervalIntegrable (fun α : ℝ ↦ (Real.sin α) ^ (q - 1)) MeasureTheory.volume 0 θ := by
  rcases hθ0.eq_or_lt with rfl | hθ_pos
  · exact IntervalIntegrable.refl
  have hkern := (integrableOn_sin_beta_kernel hq (x := (Real.sin θ) ^ 2)
    (Real.sin_sq_le_one θ)).const_mul ((1 / 2 : ℝ) * (Real.sin θ) ^ q)
  have him := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun _ _ ↦ hasDerivWithinAt_sin_div_sin_sq) (injOn_sin_div_sin_sq hθ_pos hθpi)
    (fun t : ℝ ↦ (1 / 2 : ℝ) * (Real.sin θ) ^ q *
      (t ^ (q / 2 - 1) * (1 - (Real.sin θ) ^ 2 * t) ^ (-1 / 2 : ℝ)))).mp
    (by rwa [image_sin_div_sin_sq_Ioo hθ_pos hθpi])
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hθ0).mpr
    (him.congr_fun (fun α hα ↦ abs_deriv_sin_sq_smul hθpi hα) measurableSet_Ioo)

private lemma integral_sin_rpow_eq_beta_kernel {q θ : ℝ} (hq : 0 < q)
    (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2) :
    (q / (Real.sin θ) ^ q) * ∫ α in (0 : ℝ)..θ, (Real.sin α) ^ (q - 1) =
      (q / 2) * ∫ t in (0 : ℝ)..1,
        t ^ (q / 2 - 1) * (1 - (Real.sin θ) ^ 2 * t) ^ (-1 / 2 : ℝ) := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun _ _ ↦ hasDerivWithinAt_sin_div_sin_sq) (injOn_sin_div_sin_sq hθ0 hθpi)
    (fun t : ℝ ↦ (1 / 2 : ℝ) * (Real.sin θ) ^ q *
      (t ^ (q / 2 - 1) * (1 - (Real.sin θ) ^ 2 * t) ^ (-1 / 2 : ℝ)))
  rw [image_sin_div_sin_sq_Ioo hθ0 hθpi,
    setIntegral_congr_fun measurableSet_Ioo (fun α hα ↦ abs_deriv_sin_sq_smul hθpi hα),
    integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le hθ0.le] at hsub
  rw [← hsub]
  have hsin_pow_ne : (Real.sin θ) ^ q ≠ 0 := (Real.rpow_pos_of_pos hsin_pos q).ne'
  field_simp [hsin_pow_ne]

private lemma ofReal_ascPochhammer_eval (a : ℝ) (n : ℕ) :
    (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (a : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    push_cast
    rw [ih]

private lemma ofReal_ordinaryHypergeometric (a b c x : ℝ) :
    ((ordinaryHypergeometric a b c x : ℝ) : ℂ) =
      ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) := by
  rw [ordinaryHypergeometric_eq_tsum, ordinaryHypergeometric_eq_tsum]
  dsimp only
  let g : ℕ → ℝ := fun n ↦ ordinaryHypergeometricCoefficient a b c n • x ^ n
  have hterm : ∀ n : ℕ, ((g n : ℝ) : ℂ) =
      ordinaryHypergeometricCoefficient (a : ℂ) (b : ℂ) (c : ℂ) n • (x : ℂ) ^ n := by
    intro n
    dsimp only [g, ordinaryHypergeometricCoefficient]
    simp only [smul_eq_mul]
    push_cast
    rw [ofReal_ascPochhammer_eval, ofReal_ascPochhammer_eval, ofReal_ascPochhammer_eval]
  have hcongr : (fun n : ℕ ↦ ((g n : ℝ) : ℂ)) =
      fun n : ℕ ↦ ordinaryHypergeometricCoefficient (a : ℂ) (b : ℂ) (c : ℂ) n • (x : ℂ) ^ n :=
    funext hterm
  rw [← hcongr]
  change ((∑' n : ℕ, g n : ℝ) : ℂ) = ∑' n : ℕ, ((g n : ℝ) : ℂ)
  by_cases hs : Summable g
  · exact Complex.ofRealCLM.map_tsum hs
  · have hnc : ¬ Summable (fun n : ℕ ↦ ((g n : ℝ) : ℂ)) := fun hc ↦ by
      have hre : Summable (fun n : ℕ ↦ Complex.reCLM ((g n : ℝ) : ℂ)) :=
        Complex.reCLM.summable hc
      exact hs (hre.congr fun n ↦ by simp)
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hnc, Complex.ofReal_zero]

private lemma gamma_mul_re_regularizedGaussHGFun_eq {q x : ℝ} (hq : 0 < q) :
    Gamma (q / 2 + 1) *
        (Complex.regularizedGaussHGFun (1 / 2) (q / 2 : ℂ) (q / 2 + 1 : ℂ) (x : ℂ)).re =
      ordinaryHypergeometric (1 / 2) (q / 2) (q / 2 + 1) x := by
  have hc : ∀ k : ℕ, ((q / 2 + 1 : ℝ) : ℂ) ≠ -(k : ℂ) := fun k hk ↦ by
    have hre : 0 < (((q / 2 + 1 : ℝ) : ℂ)).re := by rw [Complex.ofReal_re]; positivity
    have hneg : (-(k : ℂ)).re ≤ 0 := by
      rw [Complex.neg_re, Complex.natCast_re]; exact neg_nonpos.mpr (Nat.cast_nonneg k)
    linarith [congrArg Complex.re hk]
  have hdiv := Complex.ordinaryHypergeometric_div_Gamma_eq (a := ((1 / 2 : ℝ) : ℂ))
    (b := ((q / 2 : ℝ) : ℂ)) (c := ((q / 2 + 1 : ℝ) : ℂ)) (z := (x : ℂ)) hc
  have hcast1 : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; ring
  have hcast2 : ((q / 2 : ℝ) : ℂ) = (q / 2 : ℂ) := by push_cast; ring
  have hcast3 : ((q / 2 + 1 : ℝ) : ℂ) = (q / 2 : ℂ) + 1 := by push_cast; ring
  rw [← ofReal_ordinaryHypergeometric, Complex.Gamma_ofReal, ← Complex.ofReal_div] at hdiv
  rw [hcast1, hcast2, hcast3] at hdiv
  rw [← hdiv, Complex.ofReal_re]
  have hGne : Gamma (q / 2 + 1) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hGne]

private lemma ordinaryHypergeometric_half_at_one {q : ℝ} (hq : 0 < q) :
    ordinaryHypergeometric (1 / 2) (q / 2) (q / 2 + 1) (1 : ℝ) = watsonChi q := by
  rw [ordinaryHypergeometric_eq_tsum]
  dsimp only
  have hc : ∀ n : ℕ, (q / 2 + 1) + (n : ℝ) ≠ 0 := fun n ↦ by positivity
  have hcab : 0 < (q / 2 + 1) - (1 / 2 : ℝ) - q / 2 := by linarith
  have hgauss := hasSum_ordinaryHypergeometricCoefficient (a := (1 / 2 : ℝ)) (b := q / 2)
    (c := q / 2 + 1) hc hcab
  have hsum : (∑' n : ℕ, ordinaryHypergeometricCoefficient (1 / 2) (q / 2) (q / 2 + 1) n •
      (1 : ℝ) ^ n) =
      Gamma (q / 2 + 1) * Gamma ((q / 2 + 1) - 1 / 2 - q / 2) /
        (Gamma ((q / 2 + 1) - 1 / 2) * Gamma ((q / 2 + 1) - q / 2)) := by
    simpa [smul_eq_mul] using hgauss.tsum_eq
  rw [hsum, show (q / 2 + 1) - (1 / 2 : ℝ) - q / 2 = 1 / 2 by ring,
    show (q / 2 + 1) - (1 / 2 : ℝ) = (q + 1) / 2 by ring,
    show (q / 2 + 1) - q / 2 = 1 by ring, Gamma_one, mul_one, Gamma_one_half_eq, watsonChi_def]
  ring

/-- **Regularized hypergeometric identity for the sine-power integral**: for `0 < q` and
`0 < θ ≤ π / 2`,
`(q / (Real.sin θ) ^ q) * ∫ α in 0..θ, (Real.sin α) ^ (q - 1) =`
`Real.Gamma (q / 2 + 1) *`
`(Complex.regularizedGaussHGFun (1 / 2) (q / 2 : ℂ) (q / 2 + 1 : ℂ) ((Real.sin θ ^ 2 : ℝ) : ℂ)).re`.
-/
theorem integral_sin_pow_div_sin_rpow_eq_regularizedGaussHGFun {q θ : ℝ} (hq : 0 < q)
    (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2) :
    (q / (Real.sin θ) ^ q) * ∫ α in (0 : ℝ)..θ, (Real.sin α) ^ (q - 1) =
      Gamma (q / 2 + 1) *
        (Complex.regularizedGaussHGFun (1 / 2) (q / 2 : ℂ) (q / 2 + 1 : ℂ)
          ((Real.sin θ ^ 2 : ℝ) : ℂ)).re := by
  rw [integral_sin_rpow_eq_beta_kernel hq hθ0 hθpi,
    gamma_mul_re_regularizedGaussHGFun_eq hq]
  rcases hθpi.eq_or_lt with rfl | hθ_lt
  · rw [Real.sin_pi_div_two, one_pow]
    simp_rw [one_mul]
    rw [ordinaryHypergeometric_half_at_one hq]
    have hbeta_eq : ∫ t in (0 : ℝ)..1, t ^ (q / 2 - 1) * (1 - t) ^ (-1 / 2 : ℝ) =
        ProbabilityTheory.beta (q / 2) (1 / 2) := by
      convert TauCeti.integral_rpow_mul_one_sub_rpow (half_pos hq)
        (by norm_num : (0 : ℝ) < 1 / 2) using 3
      norm_num
    have hbeta_val : ProbabilityTheory.beta (q / 2) (1 / 2) =
        Gamma (q / 2) * Gamma (1 / 2) / Gamma (q / 2 + 1 / 2) := by
      have hre1 : (0 : ℝ) < ((q / 2 : ℝ) : ℂ).re := by
        rw [Complex.ofReal_re]; exact half_pos hq
      have hre2 : (0 : ℝ) < ((1 / 2 : ℝ) : ℂ).re := by
        rw [Complex.ofReal_re]; norm_num
      rw [ProbabilityTheory.beta_eq_betaIntegralReal (q / 2) (1 / 2) (half_pos hq) (by norm_num),
        Complex.betaIntegral_eq_Gamma_mul_div ((q / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ) hre1 hre2,
        ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
        ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [hbeta_eq, hbeta_val, Gamma_one_half_eq, watsonChi_def,
      show q / 2 + 1 / 2 = (q + 1) / 2 by ring, Gamma_add_one (half_pos hq).ne']
    ring
  · have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
    have hsin_lt : Real.sin θ < 1 := by
      simpa [Real.sin_pi_div_two] using Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos], hθ_lt.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hθ_lt
    have hx_abs : |(Real.sin θ) ^ 2| < 1 := by
      rw [abs_of_pos (sq_pos_of_pos hsin_pos)]
      nlinarith
    have heuler := ordinaryHypergeometric_eq_euler_integral (1 / 2 : ℝ) (a := q / 2)
      (c := q / 2 + 1) (half_pos hq) (by linarith) hx_abs
    rw [ordinaryHypergeometric_symm (1 / 2) (q / 2), heuler]
    have hG_pref : Gamma (q / 2 + 1) / (Gamma (q / 2) * Gamma (q / 2 + 1 - q / 2)) = q / 2 := by
      rw [show q / 2 + 1 - q / 2 = 1 by ring, Gamma_one, mul_one,
        Gamma_add_one (half_pos hq).ne']
      have hGq : Gamma (q / 2) ≠ 0 := (Gamma_pos_of_pos (half_pos hq)).ne'
      field_simp [hGq]
    have hint_eq : ∫ t in (0 : ℝ)..1,
        t ^ (q / 2 - 1) * (1 - t) ^ (q / 2 + 1 - q / 2 - 1) *
          (1 - (Real.sin θ) ^ 2 * t) ^ (-(1 / 2 : ℝ)) =
        ∫ t in (0 : ℝ)..1, t ^ (q / 2 - 1) * (1 - (Real.sin θ) ^ 2 * t) ^ (-1 / 2 : ℝ) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [show q / 2 + 1 - q / 2 - 1 = 0 by ring, Real.rpow_zero, mul_one,
        show -(1 / 2 : ℝ) = -1 / 2 by ring]
    rw [hG_pref, hint_eq]

/-- Monotonicity bound on `[0, 1]`: for `0 < q` and `0 ≤ x ≤ 1`,
`Real.Gamma (q / 2 + 1) * (Complex.regularizedGaussHGFun (1 / 2) (q / 2) (q / 2 + 1) x).re ≤`
`Real.watsonChi q`. -/
theorem gamma_mul_re_regularizedGaussHGFun_le_watsonChi {q x : ℝ} (hq : 0 < q)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Gamma (q / 2 + 1) *
        (Complex.regularizedGaussHGFun (1 / 2) (q / 2 : ℂ) (q / 2 + 1 : ℂ) (x : ℂ)).re ≤
      watsonChi q := by
  rw [gamma_mul_re_regularizedGaussHGFun_eq hq, ← ordinaryHypergeometric_half_at_one hq,
    ordinaryHypergeometric_eq_tsum]
  dsimp only
  have hc : ∀ n : ℕ, (q / 2 + 1) + (n : ℝ) ≠ 0 := fun n ↦ by positivity
  have hs1 : Summable (fun n : ℕ ↦
      ordinaryHypergeometricCoefficient (1 / 2) (q / 2) (q / 2 + 1) n • (1 : ℝ) ^ n) := by
    simpa [smul_eq_mul] using
      (hasSum_ordinaryHypergeometricCoefficient (a := (1 / 2 : ℝ)) (b := q / 2)
        (c := q / 2 + 1) hc (by linarith)).summable
  have hnonneg : ∀ n : ℕ, 0 ≤ ordinaryHypergeometricCoefficient (1 / 2) (q / 2) (q / 2 + 1) n :=
    fun n ↦ by
      simp only [ordinaryHypergeometricCoefficient]
      have h1 : 0 < (ascPochhammer ℝ n).eval (1 / 2 : ℝ) :=
        ascPochhammer_pos n (1 / 2 : ℝ) (by norm_num)
      have h2 : 0 < (ascPochhammer ℝ n).eval (q / 2) := ascPochhammer_pos n (q / 2) (half_pos hq)
      have h3 : 0 < (ascPochhammer ℝ n).eval (q / 2 + 1) :=
        ascPochhammer_pos n (q / 2 + 1) (by positivity)
      positivity
  have hle : ∀ n : ℕ,
      ordinaryHypergeometricCoefficient (1 / 2) (q / 2) (q / 2 + 1) n • x ^ n ≤
        ordinaryHypergeometricCoefficient (1 / 2) (q / 2) (q / 2 + 1) n • (1 : ℝ) ^ n := by
    intro n
    simp only [smul_eq_mul, one_pow, mul_one]
    exact mul_le_of_le_one_right (hnonneg n) (pow_le_one₀ hx0 hx1)
  have hsx : Summable (fun n : ℕ ↦
      ordinaryHypergeometricCoefficient (1 / 2) (q / 2) (q / 2 + 1) n • x ^ n) :=
    hs1.of_nonneg_of_le (fun n ↦ by
      simpa only [smul_eq_mul] using mul_nonneg (hnonneg n) (pow_nonneg hx0 n)) hle
  exact hsx.tsum_le_tsum hle hs1

/-- **Watson upper bound for the normalized sine-power integral**: for `0 < q` and
`0 < θ ≤ π / 2`,
`(q / (Real.sin θ) ^ q) * ∫ α in 0..θ, (Real.sin α) ^ (q - 1) ≤ Real.watsonChi q`. -/
theorem integral_sin_pow_div_sin_rpow_le_watsonChi {q θ : ℝ} (hq : 0 < q)
    (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2) :
    (q / (Real.sin θ) ^ q) * ∫ α in (0 : ℝ)..θ, (Real.sin α) ^ (q - 1) ≤ watsonChi q := by
  rw [integral_sin_pow_div_sin_rpow_eq_regularizedGaussHGFun hq hθ0 hθpi]
  exact gamma_mul_re_regularizedGaussHGFun_le_watsonChi hq (sq_nonneg _)
    (by nlinarith [Real.sin_sq_le_one θ])

/-- **Endpoint evaluation at `θ = π / 2`**: for every `q > 0`,
`q * ∫ α in 0..(π / 2), (Real.sin α) ^ (q - 1) = Real.watsonChi q`. -/
theorem integral_sin_pow_div_sin_rpow_eq_watsonChi {q : ℝ} (hq : 0 < q) :
    q * ∫ α in (0 : ℝ)..(Real.pi / 2), (Real.sin α) ^ (q - 1) = watsonChi q := by
  have h := integral_sin_pow_div_sin_rpow_eq_regularizedGaussHGFun hq
    (half_pos Real.pi_pos) le_rfl
  rw [gamma_mul_re_regularizedGaussHGFun_eq hq, Real.sin_pi_div_two, Real.one_rpow, div_one,
    one_pow, ordinaryHypergeometric_half_at_one hq] at h
  exact h

end Real

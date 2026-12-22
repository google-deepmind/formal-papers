module

public import PaperLib.Analysis.SpecialFunctions.CatalanConstant
public import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic

import Mathlib.Analysis.Calculus.MeanValue

/-!
# The Arctangent Integral Function $\mathrm{Ti}_2$

This module develops the complex and real theory of Lewin's arctangent (inverse tangent) integral
$\mathrm{Ti}_2(z)$ defined via Euler's principal complex dilogarithm
`TauCeti.Polylog.polylog 2`:
$$\mathrm{Ti}_2(z) = \frac{\mathrm{Li}_2(iz) - \mathrm{Li}_2(-iz)}{2i}.$$
On the real line, Schwarz reflection for $\mathrm{Li}_2$ reduces $\mathrm{Ti}_2$ to
$\mathrm{Ti}_2(x) = \mathrm{Im}\,\mathrm{Li}_2(ix)$, from which we establish special values at $0$
and $1$ (Catalan's constant $G$), odd symmetry, global differentiability and continuity, the
exponential chain rule $\frac{d}{du}\mathrm{Ti}_2(e^u r) = \arctan(e^u r)$, the definite integral
representation $\mathrm{Ti}_2(x) = \int_0^x \frac{\arctan t}{t}\,dt$, Euler's inversion functional
equation $\mathrm{Ti}_2(r) - \mathrm{Ti}_2(r^{-1}) = \frac{\pi}{2}\ln r$ for $r > 0$, and strict
monotonicity and positivity on $(0, \infty)$. All results are proved under standard Lean axioms.

## Main declarations

* `Complex.arctangentIntegral`, `Complex.arctangentIntegral_def`,
  `Complex.arctangentIntegral_ofReal`, `Complex.ofReal_arctangentIntegral`.
* `Real.arctangentIntegral`, `Real.arctangentIntegral_def`,
  `Real.arctangentIntegral_eq_im_polylog_two`, `Real.arctangentIntegral_zero`,
  `Real.arctangentIntegral_neg`, `Real.arctangentIntegral_one`.
* `Real.hasDerivAt_arctangentIntegral`, `Real.hasDerivAt_arctangentIntegral_zero`,
  `Real.differentiable_arctangentIntegral`, `Real.continuous_arctangentIntegral`,
  `Real.hasDerivAt_arctangentIntegral_mul_exp`, `Real.arctangentIntegral_eq_integral`.
* `Real.arctangentIntegral_sub_inv`, `Real.strictMono_arctangentIntegral`,
  `Real.arctangentIntegral_pos`.

## References

* Dimitrios Tyrovolas, Sotiris A. Tegos, Yue Xiao, Panagiotis D. Diamantoulakis, Sotiris
  Ioannidis, et al., *Ergodic Rate Analysis of Two-State Pinching-Antenna Systems*,
  arXiv:2511.01798 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology

/-! ### Part 1: Complex and Real Definitions and Schwarz Reflection -/

private lemma one_sub_I_mul_mem_slitPlane (z : ℝ) :
    1 - Complex.I * (z : ℂ) ∈ Complex.slitPlane := Or.inl (by simp)

namespace Complex

/-- Lewin's complex arctangent integral function
$\mathrm{Ti}_2(z) = \frac{\mathrm{Li}_2(iz) - \mathrm{Li}_2(-iz)}{2i}$, defined via the
principal complex dilogarithm `TauCeti.Polylog.polylog 2`. -/
noncomputable def arctangentIntegral (z : ℂ) : ℂ :=
  (TauCeti.Polylog.polylog 2 (Complex.I * z) -
    TauCeti.Polylog.polylog 2 (-Complex.I * z)) / (2 * Complex.I)

/-- Definitional unfolding of `Complex.arctangentIntegral`. -/
theorem arctangentIntegral_def (z : ℂ) :
    arctangentIntegral z =
      (TauCeti.Polylog.polylog 2 (Complex.I * z) -
        TauCeti.Polylog.polylog 2 (-Complex.I * z)) / (2 * Complex.I) := by rfl

private lemma sub_conj_div_two_I (w : ℂ) :
    (w - starRingEnd ℂ w) / (2 * Complex.I) = (w.im : ℂ) := by
  have h : w - starRingEnd ℂ w = (2 * Complex.I) * (w.im : ℂ) :=
    Complex.ext (by simp) (by simp; ring)
  rw [h, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]

/-- On the real axis, `Complex.arctangentIntegral (z : ℂ)` is purely real and equals
$\mathrm{Im}\,\mathrm{Li}_2(iz)$ coerced to $\mathbb{C}$. -/
theorem arctangentIntegral_ofReal (z : ℝ) :
    arctangentIntegral (z : ℂ) =
      ((TauCeti.Polylog.polylog 2 (Complex.I * (z : ℂ))).im : ℂ) := by
  rw [arctangentIntegral_def,
    show -Complex.I * (z : ℂ) = starRingEnd ℂ (Complex.I * (z : ℂ)) by simp,
    TauCeti.Polylog.polylog_two_conj (Or.inl (one_sub_I_mul_mem_slitPlane z))]
  exact sub_conj_div_two_I _

end Complex

namespace Real

/-- The real arctangent integral function $\mathrm{Ti}_2 : \mathbb{R} \to \mathbb{R}$, defined
as the real part of `Complex.arctangentIntegral (z : ℂ)`. -/
noncomputable def arctangentIntegral (z : ℝ) : ℝ := (Complex.arctangentIntegral (z : ℂ)).re

/-- Definitional unfolding of `Real.arctangentIntegral`. -/
theorem arctangentIntegral_def (z : ℝ) :
    arctangentIntegral z = (Complex.arctangentIntegral (z : ℂ)).re := by rfl

/-- For every $z \in \mathbb{R}$, $\mathrm{Ti}_2(z) = \mathrm{Im}\,\mathrm{Li}_2(iz)$. -/
theorem arctangentIntegral_eq_im_polylog_two (z : ℝ) :
    arctangentIntegral z = (TauCeti.Polylog.polylog 2 (Complex.I * (z : ℂ))).im := by
  rw [arctangentIntegral_def, Complex.arctangentIntegral_ofReal, Complex.ofReal_re]

end Real

namespace Complex

/-- Complex coercion of `Real.arctangentIntegral` recovers the dilogarithm quotient
$\frac{\mathrm{Li}_2(iz) - \mathrm{Li}_2(-iz)}{2i}$. -/
theorem ofReal_arctangentIntegral (z : ℝ) :
    ((Real.arctangentIntegral z : ℝ) : ℂ) =
      (TauCeti.Polylog.polylog 2 (Complex.I * (z : ℂ)) -
        TauCeti.Polylog.polylog 2 (-Complex.I * (z : ℂ))) / (2 * Complex.I) := by
  rw [Real.arctangentIntegral_eq_im_polylog_two, ← arctangentIntegral_ofReal,
    arctangentIntegral_def]

end Complex

/-! ### Part 2: Symmetry, Special Values, Derivatives, and Integral Representation -/

namespace Real

private lemma arg_eq_arctan_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    Complex.arg w = Real.arctan (w.im / w.re) := by
  have habs : |Complex.arg w| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  rw [← Complex.tan_arg, Real.arctan_tan (abs_lt.mp habs).1 (abs_lt.mp habs).2]

/-- $\mathrm{Ti}_2(0) = 0$. -/
@[simp] theorem arctangentIntegral_zero : arctangentIntegral 0 = 0 := by
  simp [arctangentIntegral_eq_im_polylog_two]

/-- Odd symmetry of the arctangent integral: $\mathrm{Ti}_2(-z) = -\mathrm{Ti}_2(z)$. -/
@[simp] theorem arctangentIntegral_neg (z : ℝ) :
    arctangentIntegral (-z) = -arctangentIntegral z := by
  rw [arctangentIntegral_eq_im_polylog_two, arctangentIntegral_eq_im_polylog_two,
    Complex.ofReal_neg,
    show Complex.I * -(z : ℂ) = starRingEnd ℂ (Complex.I * (z : ℂ)) by simp,
    TauCeti.Polylog.polylog_two_conj (Or.inl (one_sub_I_mul_mem_slitPlane z)),
    Complex.conj_im]

/-- At $z = 1$, $\mathrm{Ti}_2(1) = G$ equals Catalan's constant. -/
theorem arctangentIntegral_one : arctangentIntegral 1 = Real.catalanConstant := by
  rw [arctangentIntegral_eq_im_polylog_two]
  simpa using Real.im_polylog_two_I

/-- For every $z \ne 0$, $\mathrm{Ti}_2'(z) = \frac{\arctan z}{z}$. -/
theorem hasDerivAt_arctangentIntegral {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt arctangentIntegral (Real.arctan z / z) z := by
  have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  have hIz : Complex.I * (z : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hzC
  have hdC : HasDerivAt (fun w : ℂ ↦ TauCeti.Polylog.polylog 2 (Complex.I * w))
      ((-Complex.log (1 - Complex.I * (z : ℂ)) / (Complex.I * (z : ℂ))) * Complex.I)
      (z : ℂ) := by
    have hlin : HasDerivAt (fun w : ℂ ↦ Complex.I * w) Complex.I (z : ℂ) := by
      simpa using (hasDerivAt_id (z : ℂ)).const_mul Complex.I
    exact (TauCeti.Polylog.hasDerivAt_polylog_two
      (one_sub_I_mul_mem_slitPlane z) hIz).comp (z : ℂ) hlin
  have hdR : HasDerivAt (fun t : ℝ ↦ TauCeti.Polylog.polylog 2 (Complex.I * (t : ℂ)))
      (-Complex.log (1 - Complex.I * (z : ℂ)) / (z : ℂ)) z := by
    refine hdC.comp_ofReal.congr_deriv ?_
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI, hzC]
  have hdim : HasDerivAt (fun t : ℝ ↦ (TauCeti.Polylog.polylog 2 (Complex.I * (t : ℂ))).im)
      ((-Complex.log (1 - Complex.I * (z : ℂ)) / (z : ℂ)).im) z := by
    simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt z hdR
  rw [show arctangentIntegral =
      fun t : ℝ ↦ (TauCeti.Polylog.polylog 2 (Complex.I * (t : ℂ))).im from
    funext arctangentIntegral_eq_im_polylog_two]
  refine hdim.congr_deriv ?_
  have him : (Complex.log (1 - Complex.I * (z : ℂ))).im = -Real.arctan z := by
    rw [Complex.log_im, arg_eq_arctan_of_re_pos (by simp)]
    simp [Real.arctan_neg]
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.neg_im, him,
    Complex.ofReal_re, Complex.ofReal_im, neg_neg, mul_zero, zero_add, ← div_eq_mul_inv]

/-- At the origin, $\mathrm{Ti}_2'(0) = 1$. -/
theorem hasDerivAt_arctangentIntegral_zero : HasDerivAt arctangentIntegral 1 0 := by
  have hdC : HasDerivAt (fun w : ℂ ↦ TauCeti.Polylog.polylog 2 (Complex.I * w))
      ((1 : ℂ) * Complex.I) ((0 : ℝ) : ℂ) := by
    have hlin : HasDerivAt (fun w : ℂ ↦ Complex.I * w) Complex.I ((0 : ℝ) : ℂ) := by
      simpa using (hasDerivAt_id ((0 : ℝ) : ℂ)).const_mul Complex.I
    have h0 : HasDerivAt (TauCeti.Polylog.polylog 2) 1 (Complex.I * ((0 : ℝ) : ℂ)) := by
      simpa using TauCeti.Polylog.hasDerivAt_polylog_two_zero
    exact h0.comp ((0 : ℝ) : ℂ) hlin
  have hdim : HasDerivAt (fun t : ℝ ↦ (TauCeti.Polylog.polylog 2 (Complex.I * (t : ℂ))).im)
      (((1 : ℂ) * Complex.I).im) 0 := by
    simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hdC.comp_ofReal
  rw [show arctangentIntegral =
      fun t : ℝ ↦ (TauCeti.Polylog.polylog 2 (Complex.I * (t : ℂ))).im from
    funext arctangentIntegral_eq_im_polylog_two]
  simpa using hdim

/-- The real arctangent integral $\mathrm{Ti}_2$ is everywhere differentiable on $\mathbb{R}$. -/
theorem differentiable_arctangentIntegral : Differentiable ℝ arctangentIntegral := by
  intro z
  by_cases hz : z = 0
  · subst hz
    exact hasDerivAt_arctangentIntegral_zero.differentiableAt
  · exact (hasDerivAt_arctangentIntegral hz).differentiableAt

/-- The real arctangent integral $\mathrm{Ti}_2$ is continuous on $\mathbb{R}$. -/
theorem continuous_arctangentIntegral : Continuous arctangentIntegral :=
  differentiable_arctangentIntegral.continuous

/-- Exponential chain rule: for $r \ne 0$, $\frac{d}{du}\mathrm{Ti}_2(e^u r) = \arctan(e^u r)$. -/
theorem hasDerivAt_arctangentIntegral_mul_exp (r u : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ arctangentIntegral (Real.exp t * r))
      (Real.arctan (Real.exp u * r)) u := by
  have hne : Real.exp u * r ≠ 0 := mul_ne_zero (Real.exp_ne_zero u) hr
  have hd := (hasDerivAt_arctangentIntegral hne).comp u ((Real.hasDerivAt_exp u).mul_const r)
  exact hd.congr_deriv (div_mul_cancel₀ _ hne)

private noncomputable def arctanDivExt (t : ℝ) : ℝ :=
  if t = 0 then 1 else Real.arctan t / t

private lemma continuous_arctanDivExt : Continuous arctanDivExt := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    rw [continuousAt_iff_punctured_nhds]
    have hderiv : HasDerivAt Real.arctan 1 0 := by
      simpa using Real.hasDerivAt_arctan 0
    have hlim0 : Tendsto (fun x : ℝ ↦ Real.arctan x / x) (𝓝[≠] 0) (𝓝 1) := by
      refine (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).congr fun x ↦ ?_
      simp [Real.arctan_zero, div_eq_inv_mul]
    have hlim : Tendsto arctanDivExt (𝓝[≠] 0) (𝓝 1) := by
      refine hlim0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp [arctanDivExt, Set.mem_compl_singleton_iff.mp hx]
    simpa [arctanDivExt] using hlim
  · have hcont : ContinuousAt (fun x : ℝ ↦ Real.arctan x / x) t :=
      Real.continuous_arctan.continuousAt.div continuousAt_id ht
    refine hcont.congr ?_
    filter_upwards [isOpen_ne.mem_nhds ht] with x hx
    simp [arctanDivExt, hx]

private lemma hasDerivAt_arctangentIntegral_ext (t : ℝ) :
    HasDerivAt arctangentIntegral (arctanDivExt t) t := by
  by_cases ht : t = 0
  · subst ht
    simpa [arctanDivExt] using hasDerivAt_arctangentIntegral_zero
  · simpa [arctanDivExt, ht] using hasDerivAt_arctangentIntegral ht

/-- Definite integral representation of $\mathrm{Ti}_2$:
$\mathrm{Ti}_2(x) = \int_0^x \frac{\arctan t}{t}\,dt$ for all $x \in \mathbb{R}$. -/
theorem arctangentIntegral_eq_integral (x : ℝ) :
    arctangentIntegral x = ∫ t in (0 : ℝ)..x, Real.arctan t / t := by
  have hftc :
      ∫ t in (0 : ℝ)..x, arctanDivExt t = arctangentIntegral x - arctangentIntegral 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_arctangentIntegral_ext t)
      (continuous_arctanDivExt.intervalIntegrable 0 x)
  rw [arctangentIntegral_zero, sub_zero] at hftc
  rw [← hftc]
  have hne : ∀ᵐ t : ℝ ∂(volume : Measure ℝ), t ≠ 0 := by
    rw [ae_iff]
    simp
  exact intervalIntegral.integral_congr_ae (hne.mono fun t ht _ ↦ by simp [arctanDivExt, ht])

/-! ### Part 3: Inversion Functional Equation, Monotonicity, and Positivity -/

/-- Euler's inversion functional equation for $\mathrm{Ti}_2$ on $(0, \infty)$:
$\mathrm{Ti}_2(r) - \mathrm{Ti}_2(r^{-1}) = \frac{\pi}{2}\ln r$. -/
theorem arctangentIntegral_sub_inv {r : ℝ} (hr : 0 < r) :
    arctangentIntegral r - arctangentIntegral r⁻¹ = (Real.pi / 2) * Real.log r := by
  have hneg : -(Complex.I * (r : ℂ)) ∈ Complex.slitPlane := Or.inr (by simp [hr.ne'])
  have heuler := congrArg Complex.im (TauCeti.Polylog.polylog_two_add_polylog_two_inv hneg)
  have hinv : (Complex.I * (r : ℂ))⁻¹ = Complex.I * ((-r⁻¹ : ℝ) : ℂ) := by
    rw [mul_inv_rev, Complex.inv_I, Complex.ofReal_neg, Complex.ofReal_inv]
    ring
  have harg : Complex.arg (-(Complex.I * (r : ℂ))) = -(Real.pi / 2) := by
    rw [show -(Complex.I * (r : ℂ)) = (r : ℂ) * (-Complex.I) by ring,
      Complex.arg_ofReal_mul hr _, Complex.arg_neg_I]
  have hlog_im :
      (((Complex.log (-(Complex.I * (r : ℂ)))) ^ 2).im) = -(Real.pi * Real.log r) := by
    rw [sq, Complex.mul_im, Complex.log_re, Complex.log_im, harg, norm_neg, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_of_nonneg hr.le]
    ring
  have hpi : ((Real.pi ^ 2 / 6 : ℂ)).im = 0 := by
    have : (Real.pi ^ 2 / 6 : ℂ) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_im]
  simp only [Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.mul_im] at heuler
  rw [hinv, ← arctangentIntegral_eq_im_polylog_two r,
    ← arctangentIntegral_eq_im_polylog_two (-r⁻¹), arctangentIntegral_neg,
    hlog_im, hpi, show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num,
    show ((1 / 2 : ℂ)).im = 0 by norm_num] at heuler
  linarith

/-- The real arctangent integral $\mathrm{Ti}_2$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_arctangentIntegral : StrictMono arctangentIntegral := by
  refine strictMono_of_deriv_pos fun y ↦ ?_
  rw [(hasDerivAt_arctangentIntegral_ext y).deriv]
  simp only [arctanDivExt]
  split_ifs with hy
  · norm_num
  · rcases lt_or_gt_of_ne hy with hneg | hpos
    · have harc : Real.arctan y < 0 := by
        simpa [Real.arctan_zero] using Real.arctan_strictMono hneg
      exact div_pos_of_neg_of_neg harc hneg
    · have harc : 0 < Real.arctan y := by
        simpa [Real.arctan_zero] using Real.arctan_strictMono hpos
      exact div_pos harc hpos

/-- For every $x > 0$, $\mathrm{Ti}_2(x) > 0$. -/
theorem arctangentIntegral_pos {x : ℝ} (hx : 0 < x) : 0 < arctangentIntegral x := by
  simpa only [arctangentIntegral_zero] using strictMono_arctangentIntegral hx

end Real

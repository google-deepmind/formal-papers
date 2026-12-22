module

public import PaperLib.Analysis.DifferenceEquation.LatticeDifferential.BesselKernel
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Arcosh

import PaperLib.Analysis.Matrix.HolomorphicMatrix.PrincipalSqrt
import PaperLib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Laplace Transforms of Integer-Order Modified Bessel Functions and Lattice Heat Kernels

Exact complex and real Laplace transforms on `(0, ∞)` of integer-order modified Bessel functions
`besselI ℓ (a * t)` and the real and complex lattice heat kernels `PaperLib.Lattice.heatKernel`
and `PaperLib.Lattice.complexHeatKernel`, proved under standard Lean axioms via Fubini's theorem,
the Poisson kernel Fourier cosine integral, complex square-root branch-cut estimates on the right
half-plane, and analytic continuation by the identity theorem.

## Main results

* `PaperLib.Complex.sq_add_two_mul_mem_slitPlane`, `PaperLib.Complex.sub_sq_mem_slitPlane`,
  `PaperLib.Complex.sqrt_sub_sq_re_pos`, `PaperLib.Complex.sqrt_sq_add_two_mul_re_pos`,
  `PaperLib.Complex.sub_sqrt_mul_add_sqrt`,
  `PaperLib.Complex.add_one_sub_sqrt_mul_add_one_add_sqrt`,
  `PaperLib.Complex.norm_sub_sqrt_div_lt_one`, `PaperLib.Complex.norm_add_one_sub_sqrt_lt_one`,
  `PaperLib.Complex.sqrt_ofReal_mul_sq`, `PaperLib.Complex.exp_log_add_one_add_sqrt`,
  `PaperLib.Complex.exp_neg_log_add_one_add_sqrt`, `PaperLib.Complex.cosh_log_add_one_add_sqrt`,
  `PaperLib.Complex.sinh_log_add_one_add_sqrt`, `PaperLib.Complex.analyticOnNhd_sqrt_sub_sq`,
  `PaperLib.Complex.analyticOnNhd_sqrt_sq_add_two_mul`:
  slit-plane membership, positive real parts, conjugate factorizations, unit-disk contraction,
  scaling, complex inverse hyperbolic identities, and holomorphy of square-root branches on
  right half-planes.
* `PaperLib.Real.exp_neg_arcosh_add_one`:
  shifted real `arcosh` exponential radical formula.
* `PaperLib.Complex.integrableOn_cexp_neg_mul_besselI_int`,
  `PaperLib.Real.integrableOn_exp_neg_mul_besselI_int`,
  `PaperLib.Lattice.integrableOn_cexp_neg_mul_heatKernel`,
  `PaperLib.Lattice.integrableOn_exp_neg_mul_heatKernel`:
  integrability on `(0, ∞)` for Laplace transforms of `besselI` and lattice heat kernels.
* `PaperLib.Real.integral_poisson_mul_cos`:
  Poisson kernel Fourier cosine integral `(1 / π) ∫_0^π ((1 - r^2) / (1 - 2 r cos θ + r^2))
  cos (n θ) dθ = r^n` for `|r| < 1`.
* `PaperLib.Complex.analyticOnNhd_laplaceBesselI`,
  `PaperLib.Complex.integral_Ioi_cexp_neg_mul_besselI_int`,
  `PaperLib.Real.integral_Ioi_exp_neg_mul_besselI_int`,
  `PaperLib.Real.integral_Ioi_exp_neg_mul_besselI_int_arcosh`,
  `PaperLib.Real.not_integrableOn_exp_neg_mul_besselI_zero`:
  holomorphy, exact complex and real Laplace transforms of `besselI ℓ (a * t)`, `arcosh` form,
  and boundary non-integrability witness.
* `PaperLib.Lattice.analyticOnNhd_laplaceHeatKernel`,
  `PaperLib.Lattice.integral_Ioi_cexp_neg_mul_heatKernel`,
  `PaperLib.Lattice.integral_Ioi_cexp_neg_mul_heatKernel_half`,
  `PaperLib.Lattice.integral_Ioi_cexp_neg_mul_heatKernel_zero`,
  `PaperLib.Lattice.integral_Ioi_exp_neg_mul_heatKernel`,
  `PaperLib.Lattice.integral_Ioi_exp_neg_mul_heatKernel_arcosh`,
  `PaperLib.Lattice.integral_Ioi_exp_neg_mul_heatKernel_half`,
  `PaperLib.Lattice.integral_Ioi_exp_neg_mul_heatKernel_half_arcosh`,
  `PaperLib.Lattice.integral_Ioi_exp_neg_heatKernel_half_zero`,
  `PaperLib.Lattice.integral_Ioi_exp_neg_heatKernel_half_zero_ne_zero`,
  `PaperLib.Lattice.not_integrableOn_heatKernel_zero`,
  `PaperLib.Lattice.not_integrableOn_heatKernel_half_zero`:
  holomorphy and exact complex, real, `a = 1 / 2`, `a = 0`, and `arcosh` Laplace transforms of the
  lattice heat kernel, together with positive evaluation and boundary non-integrability witnesses.

## References

* G. Teschl, *Jacobi Operators and Completely Integrable Nonlinear Lattices*, Mathematical Surveys
  and Monographs, American Mathematical Society, 1999 (`doi:10.1090/surv/072`).
* G. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*, Springer
  Berlin Heidelberg, 1974 (`doi:10.1007/978-3-642-65690-3`).
* F. Oberhettinger and L. Badii, *Tables of Laplace Transforms*, Springer Berlin Heidelberg, 1973
  (`doi:10.1007/978-3-642-65645-3`).
* Á. Baricz, *Generalized Bessel Functions of the First Kind*, Lecture Notes in Mathematics,
  Springer Berlin Heidelberg, 2010 (`doi:10.1007/978-3-642-12230-9`).
* T.-H. Zhao, L. Shi, and Y.-M. Chu, *Convexity and concavity of the modified Bessel functions of
  the first kind with respect to Hölder means*, Revista de la Real Academia de Ciencias Exactas,
  Físicas y Naturales. Serie A. Matemáticas, 2020 (`doi:10.1007/s13398-020-00825-3`).
* Jay Jorgenson, Anders Karlsson, Lejla Smajlović, *The resolvent kernel on the discrete circle
  and twisted cosecant sums*, arXiv:2305.00202 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

/-! ### Complex square-root branch cuts, half-plane bounds, and inverse hyperbolic identities -/

namespace PaperLib.Complex

open _root_.Complex

/-- For `a > 0` and `s` with `a < s.re`, the radicand `s ^ 2 - (a : ℂ) ^ 2` lies in
`Complex.slitPlane`. -/
theorem sub_sq_mem_slitPlane {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : a < s.re) :
    s ^ 2 - (a : ℂ) ^ 2 ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  have hs_pos : 0 < s.re := ha.trans hs
  by_cases him : s.im = 0
  · left
    rw [sub_re, sq, mul_re, him, mul_zero, sub_zero, ← ofReal_pow, ofReal_re]
    nlinarith
  · right
    rw [sub_im, sq, mul_im, ← ofReal_pow, ofReal_im, sub_zero,
      show s.re * s.im + s.im * s.re = 2 * s.re * s.im by ring]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hs_pos.ne') him

/-- For `s` with `0 < s.re`, the radicand `s ^ 2 + 2 * s` lies in `Complex.slitPlane`. -/
theorem sq_add_two_mul_mem_slitPlane {s : ℂ} (hs : 0 < s.re) :
    s ^ 2 + 2 * s ∈ slitPlane := by
  rw [show s ^ 2 + 2 * s = (s + 1) ^ 2 - ((1 : ℝ) : ℂ) ^ 2 by push_cast; ring]
  exact sub_sq_mem_slitPlane one_pos (by simpa using hs : (1 : ℝ) < (s + 1).re)

/-- For `a > 0` and `a < s.re`, `sqrt (s ^ 2 - (a : ℂ) ^ 2)` has strictly positive real part. -/
theorem sqrt_sub_sq_re_pos {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : a < s.re) :
    0 < (sqrt (s ^ 2 - (a : ℂ) ^ 2)).re :=
  sqrt_re_pos_of_mem_slitPlane (sub_sq_mem_slitPlane ha hs)

/-- For `0 < s.re`, `sqrt (s ^ 2 + 2 * s)` has strictly positive real part. -/
theorem sqrt_sq_add_two_mul_re_pos {s : ℂ} (hs : 0 < s.re) :
    0 < (sqrt (s ^ 2 + 2 * s)).re :=
  sqrt_re_pos_of_mem_slitPlane (sq_add_two_mul_mem_slitPlane hs)

/-- Conjugate square-root factorization `(s - sqrt (s ^ 2 - a ^ 2)) * (s + sqrt (s ^ 2 - a ^ 2)) =
a ^ 2`. -/
theorem sub_sqrt_mul_add_sqrt (s a : ℂ) :
    (s - sqrt (s ^ 2 - a ^ 2)) * (s + sqrt (s ^ 2 - a ^ 2)) = a ^ 2 := by
  have hsq : sqrt (s ^ 2 - a ^ 2) ^ 2 = s ^ 2 - a ^ 2 := by
    rw [sqrt]
    exact cpow_nat_inv_pow (s ^ 2 - a ^ 2) two_ne_zero
  linear_combination -hsq

/-- Normalized conjugate square-root factorization
`(s + 1 - sqrt (s ^ 2 + 2 * s)) * (s + 1 + sqrt (s ^ 2 + 2 * s)) = 1`. -/
theorem add_one_sub_sqrt_mul_add_one_add_sqrt (s : ℂ) :
    (s + 1 - sqrt (s ^ 2 + 2 * s)) * (s + 1 + sqrt (s ^ 2 + 2 * s)) = 1 := by
  have h := sub_sqrt_mul_add_sqrt (s + 1) 1
  rwa [show (s + 1) ^ 2 - (1 : ℂ) ^ 2 = s ^ 2 + 2 * s by ring, one_pow] at h

/-- Unit-disk contraction bound `‖(s - sqrt (s ^ 2 - (a : ℂ) ^ 2)) / a‖ < 1` for `0 < a < s.re`. -/
theorem norm_sub_sqrt_div_lt_one {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : a < s.re) :
    ‖(s - sqrt (s ^ 2 - (a : ℂ) ^ 2)) / a‖ < 1 := by
  set w : ℂ := sqrt (s ^ 2 - (a : ℂ) ^ 2)
  have hw_re : 0 < w.re := sqrt_sub_sq_re_pos ha hs
  have ha_ne : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hprod : ((s - w) / a) * ((s + w) / a) = 1 := by
    rw [div_mul_div_comm, ← sq, sub_sqrt_mul_add_sqrt, div_self (pow_ne_zero 2 ha_ne)]
  have hgt : 1 < ‖(s + w) / a‖ := by
    have hre : 1 < ((s + w) / a).re := by
      rw [div_ofReal_re, add_re, lt_div_iff₀ ha, one_mul]
      linarith
    exact hre.trans_le (re_le_norm _)
  have hnorm : ‖(s - w) / a‖ * ‖(s + w) / a‖ = 1 := by
    rw [← norm_mul, hprod, norm_one]
  rw [eq_inv_of_mul_eq_one_left hnorm]
  exact inv_lt_one_of_one_lt₀ hgt

/-- Unit-disk contraction bound `‖s + 1 - sqrt (s ^ 2 + 2 * s)‖ < 1` for `0 < s.re`. -/
theorem norm_add_one_sub_sqrt_lt_one {s : ℂ} (hs : 0 < s.re) :
    ‖s + 1 - sqrt (s ^ 2 + 2 * s)‖ < 1 := by
  have h := norm_sub_sqrt_div_lt_one one_pos (by simpa using hs : (1 : ℝ) < (s + 1).re)
  rw [show ((1 : ℝ) : ℂ) ^ 2 = 1 by norm_num,
    show (s + 1) ^ 2 - (1 : ℂ) = s ^ 2 + 2 * s by ring, ofReal_one, div_one] at h
  exact h

/-- Positive real scaling for `Complex.sqrt`: for `0 ≤ c` and `w : ℂ`,
`sqrt ((c : ℂ) ^ 2 * w) = c * sqrt w`. -/
theorem sqrt_ofReal_mul_sq {c : ℝ} (hc : 0 ≤ c) (w : ℂ) :
    sqrt ((c : ℂ) ^ 2 * w) = c * sqrt w := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hsq_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
  have hcw_ne : (c : ℂ) ^ 2 * w ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (ofReal_ne_zero.mpr hc_pos.ne')) hw
  rw [sqrt, sqrt, cpow_def_of_ne_zero hcw_ne, cpow_def_of_ne_zero hw, ← ofReal_pow,
    log_ofReal_mul hsq_pos hw, _root_.Real.log_pow, Nat.cast_two, ofReal_mul, ofReal_ofNat,
    add_mul, show (2 : ℂ) * (_root_.Real.log c : ℂ) * 2⁻¹ = (_root_.Real.log c : ℂ) by ring,
    exp_add, ← ofReal_exp, _root_.Real.exp_log hc_pos]

private lemma add_one_add_sqrt_ne_zero {s : ℂ} (hs : 0 < s.re) :
    s + 1 + sqrt (s ^ 2 + 2 * s) ≠ 0 := by
  intro hzero
  have hre := congrArg re hzero
  have hw := sqrt_sq_add_two_mul_re_pos hs
  rw [add_re, add_re, one_re, zero_re] at hre
  linarith

/-- Exponential of `log (s + 1 + sqrt (s ^ 2 + 2 * s))` for `0 < s.re`. -/
theorem exp_log_add_one_add_sqrt {s : ℂ} (hs : 0 < s.re) :
    exp (log (s + 1 + sqrt (s ^ 2 + 2 * s))) = s + 1 + sqrt (s ^ 2 + 2 * s) :=
  exp_log (add_one_add_sqrt_ne_zero hs)

/-- Exponential of `-log (s + 1 + sqrt (s ^ 2 + 2 * s))` for `0 < s.re`. -/
theorem exp_neg_log_add_one_add_sqrt {s : ℂ} (hs : 0 < s.re) :
    exp (-log (s + 1 + sqrt (s ^ 2 + 2 * s))) = s + 1 - sqrt (s ^ 2 + 2 * s) := by
  rw [exp_neg, exp_log_add_one_add_sqrt hs]
  exact inv_eq_of_mul_eq_one_left (add_one_sub_sqrt_mul_add_one_add_sqrt s)

/-- Hyperbolic cosine identity `cosh (log (s + 1 + sqrt (s ^ 2 + 2 * s))) = s + 1` for
`0 < s.re`. -/
theorem cosh_log_add_one_add_sqrt {s : ℂ} (hs : 0 < s.re) :
    cosh (log (s + 1 + sqrt (s ^ 2 + 2 * s))) = s + 1 := by
  rw [cosh, exp_log_add_one_add_sqrt hs, exp_neg_log_add_one_add_sqrt hs]
  ring

/-- Hyperbolic sine identity `sinh (log (s + 1 + sqrt (s ^ 2 + 2 * s))) = sqrt (s ^ 2 + 2 * s)`
for `0 < s.re`. -/
theorem sinh_log_add_one_add_sqrt {s : ℂ} (hs : 0 < s.re) :
    sinh (log (s + 1 + sqrt (s ^ 2 + 2 * s))) = sqrt (s ^ 2 + 2 * s) := by
  rw [sinh, exp_log_add_one_add_sqrt hs, exp_neg_log_add_one_add_sqrt hs]
  ring

/-- Holomorphy of `s ↦ sqrt (s ^ 2 - (a : ℂ) ^ 2)` on `{s : ℂ | a < s.re}` for `a > 0`. -/
theorem analyticOnNhd_sqrt_sub_sq {a : ℝ} (ha : 0 < a) :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ sqrt (s ^ 2 - (a : ℂ) ^ 2)) {s : ℂ | a < s.re} := by
  have hopen : IsOpen {s : ℂ | a < s.re} := isOpen_lt continuous_const continuous_re
  have hdiff : DifferentiableOn ℂ (fun s : ℂ ↦ sqrt (s ^ 2 - (a : ℂ) ^ 2)) {s : ℂ | a < s.re} :=
    differentiableOn_sqrt.comp
      (by fun_prop : Differentiable ℂ (fun s : ℂ ↦ s ^ 2 - (a : ℂ) ^ 2)).differentiableOn
      fun _ hs ↦ sub_sq_mem_slitPlane ha hs
  exact hdiff.analyticOnNhd hopen

/-- Holomorphy of `s ↦ sqrt (s ^ 2 + 2 * s)` on `{s : ℂ | 0 < s.re}`. -/
theorem analyticOnNhd_sqrt_sq_add_two_mul :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ sqrt (s ^ 2 + 2 * s)) {s : ℂ | 0 < s.re} := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  have hdiff : DifferentiableOn ℂ (fun s : ℂ ↦ sqrt (s ^ 2 + 2 * s)) {s : ℂ | 0 < s.re} :=
    differentiableOn_sqrt.comp
      (by fun_prop : Differentiable ℂ (fun s : ℂ ↦ s ^ 2 + 2 * s)).differentiableOn
      fun _ hs ↦ sq_add_two_mul_mem_slitPlane hs
  exact hdiff.analyticOnNhd hopen

end PaperLib.Complex

/-! ### Real `arcosh` radical formulas -/

namespace PaperLib.Real

open _root_.Real

/-- Shifted `arcosh` exponential identity `exp (-arcosh (σ + 1)) = σ + 1 - √(σ ^ 2 + 2 * σ)`
for `0 ≤ σ`. -/
theorem exp_neg_arcosh_add_one {σ : ℝ} (hσ : 0 ≤ σ) :
    exp (-arcosh (σ + 1)) = σ + 1 - √(σ ^ 2 + 2 * σ) := by
  rw [exp_neg_arcosh (by linarith), show (σ + 1) ^ 2 - 1 = σ ^ 2 + 2 * σ by ring]

end PaperLib.Real

/-! ### Integrability on `(0, ∞)` and Poisson kernel Fourier cosine integral -/

namespace PaperLib.Complex

open _root_.Complex

/-- Integrability on `(0, ∞)` of `t ↦ exp (-s * t) * besselI ℓ (a * t)` for `0 ≤ a < s.re`. -/
theorem integrableOn_cexp_neg_mul_besselI_int {a : ℝ} (ha : 0 ≤ a) {s : ℂ} (hs : a < s.re)
    (ℓ : ℤ) :
    IntegrableOn (fun t : ℝ ↦ exp (-s * t) * besselI (ℓ : ℂ) (a * t)) (Ioi 0) := by
  have hdom : IntegrableOn (fun t : ℝ ↦ _root_.Real.exp (-(s.re - a) * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hcont : Continuous fun t : ℝ ↦ exp (-s * t) * besselI (ℓ : ℂ) (a * t) :=
    (by fun_prop : Continuous fun t : ℝ ↦ exp (-s * t)).mul
      ((differentiable_besselI_int ℓ).continuous.comp (by fun_prop))
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t := ht
  have hb : ‖besselI (ℓ : ℂ) ((a : ℂ) * (t : ℂ))‖ ≤ _root_.Real.exp (a * t) := by
    have hre : |((a : ℂ) * (t : ℂ)).re| = a * t := by
      rw [← ofReal_mul, ofReal_re, abs_of_nonneg (mul_nonneg ha ht_pos.le)]
    simpa only [hre] using norm_besselI_int_le_exp_abs_re ℓ ((a : ℂ) * (t : ℂ))
  have hexp : ‖exp (-s * (t : ℂ))‖ = _root_.Real.exp (-s.re * t) := by
    rw [norm_exp, neg_mul, neg_re, mul_comm s (t : ℂ), re_ofReal_mul, neg_mul, mul_comm t s.re]
  rw [norm_mul, hexp]
  calc _root_.Real.exp (-s.re * t) * ‖besselI (ℓ : ℂ) ((a : ℂ) * (t : ℂ))‖
      ≤ _root_.Real.exp (-s.re * t) * _root_.Real.exp (a * t) :=
        mul_le_mul_of_nonneg_left hb (_root_.Real.exp_pos _).le
    _ = _root_.Real.exp (-(s.re - a) * t) := by rw [← _root_.Real.exp_add]; congr 1; ring

end PaperLib.Complex

namespace PaperLib.Real

open _root_.Real

/-- Integrability on `(0, ∞)` of `t ↦ exp (-σ * t) * besselI ℓ (a * t)` for `0 ≤ a < σ`. -/
theorem integrableOn_exp_neg_mul_besselI_int {a σ : ℝ} (ha : 0 ≤ a) (hσ : a < σ) (ℓ : ℤ) :
    IntegrableOn (fun t : ℝ ↦ exp (-σ * t) * besselI (ℓ : ℝ) (a * t)) (Ioi 0) := by
  have hdom : IntegrableOn (fun t : ℝ ↦ exp (-(σ - a) * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hcont : Continuous fun t : ℝ ↦ exp (-σ * t) * besselI (ℓ : ℝ) (a * t) :=
    (by fun_prop : Continuous fun t : ℝ ↦ exp (-σ * t)).mul
      ((contDiff_besselI_int ℓ).continuous.comp (by fun_prop))
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t := ht
  have hb : |besselI (ℓ : ℝ) (a * t)| ≤ exp (a * t) := by
    simpa [abs_of_nonneg (mul_nonneg ha ht_pos.le)] using abs_besselI_int_le_exp_abs ℓ (a * t)
  rw [_root_.Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  calc exp (-σ * t) * |besselI (ℓ : ℝ) (a * t)|
      ≤ exp (-σ * t) * exp (a * t) := mul_le_mul_of_nonneg_left hb (exp_pos _).le
    _ = exp (-(σ - a) * t) := by rw [← exp_add]; congr 1; ring

end PaperLib.Real

namespace PaperLib.Lattice

/-- Integrability on `(0, ∞)` of `t ↦ Complex.exp (-s * t) * complexHeatKernel a ℓ t` for
`0 ≤ a` and `0 < s.re`. -/
theorem integrableOn_cexp_neg_mul_heatKernel {a : ℝ} (ha : 0 ≤ a) {s : ℂ} (hs : 0 < s.re)
    (ℓ : ℤ) :
    IntegrableOn (fun t : ℝ ↦ _root_.Complex.exp (-s * t) * complexHeatKernel a ℓ t) (Ioi 0) := by
  have hc := Complex.integrableOn_cexp_neg_mul_besselI_int (a := 2 * a) (by positivity)
    (s := s + (2 * a : ℝ)) (by simpa using hs) ℓ
  refine hc.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [complexHeatKernel_def, ← mul_assoc, ← _root_.Complex.exp_add]
  push_cast
  congr 2
  ring

/-- Integrability on `(0, ∞)` of `t ↦ Real.exp (-σ * t) * heatKernel a ℓ t` for `0 ≤ a` and
`0 < σ`. -/
theorem integrableOn_exp_neg_mul_heatKernel {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) (ℓ : ℤ) :
    IntegrableOn (fun t : ℝ ↦ _root_.Real.exp (-σ * t) * heatKernel a ℓ t) (Ioi 0) := by
  have hr := Real.integrableOn_exp_neg_mul_besselI_int (a := 2 * a) (σ := σ + 2 * a)
    (by positivity) (by linarith) ℓ
  refine hr.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [heatKernel_def, ← mul_assoc, ← _root_.Real.exp_add]
  congr 2
  ring

end PaperLib.Lattice

namespace PaperLib.Real

open _root_.Real

private lemma integral_cos_int_mul (k : ℤ) :
    ∫ θ in (0 : ℝ).._root_.Real.pi, cos ((k : ℝ) * θ) = if k = 0 then _root_.Real.pi else 0 := by
  split_ifs with hk
  · simp [hk]
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hd (θ : ℝ) : HasDerivAt (fun x : ℝ ↦ sin ((k : ℝ) * x) / k) (cos ((k : ℝ) * θ)) θ := by
    have h1 := ((hasDerivAt_id θ).const_mul (k : ℝ)).sin.div_const (k : ℝ)
    refine h1.congr_deriv ?_
    simp [hkR]
  have hi : IntervalIntegrable (fun θ : ℝ ↦ cos ((k : ℝ) * θ)) volume 0 _root_.Real.pi :=
    (by fun_prop : Continuous fun θ : ℝ ↦ cos ((k : ℝ) * θ)).intervalIntegrable 0 _root_.Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hd θ) hi]
  simp [sin_int_mul_pi]

private lemma integral_cos_nat_mul_cos (m n : ℕ) (hm : 1 ≤ m) :
    ∫ θ in (0 : ℝ).._root_.Real.pi, cos (m * θ) * cos (n * θ) =
      if m = n then _root_.Real.pi / 2 else 0 := by
  let d1 : ℤ := (m : ℤ) - n
  let d2 : ℤ := (m + n : ℕ)
  have hrew : (fun θ : ℝ ↦ cos (m * θ) * cos (n * θ)) =
      fun θ : ℝ ↦ (cos ((d1 : ℝ) * θ) + cos ((d2 : ℝ) * θ)) / 2 := by
    ext θ
    have h2 := two_mul_cos_mul_cos (m * θ) (n * θ)
    have hsub : (m : ℝ) * θ - (n : ℝ) * θ = (d1 : ℝ) * θ := by
      dsimp [d1]; push_cast; ring
    have hadd : (m : ℝ) * θ + (n : ℝ) * θ = (d2 : ℝ) * θ := by
      dsimp [d2]; push_cast; ring
    rw [hsub, hadd] at h2
    linarith
  have hi1 : IntervalIntegrable (fun θ : ℝ ↦ cos ((d1 : ℝ) * θ)) volume 0 _root_.Real.pi :=
    (by fun_prop : Continuous fun θ : ℝ ↦ cos ((d1 : ℝ) * θ)).intervalIntegrable 0 _root_.Real.pi
  have hi2 : IntervalIntegrable (fun θ : ℝ ↦ cos ((d2 : ℝ) * θ)) volume 0 _root_.Real.pi :=
    (by fun_prop : Continuous fun θ : ℝ ↦ cos ((d2 : ℝ) * θ)).intervalIntegrable 0 _root_.Real.pi
  rw [hrew, intervalIntegral.integral_div, intervalIntegral.integral_add hi1 hi2,
    integral_cos_int_mul d1, integral_cos_int_mul d2]
  by_cases hmn : m = n
  · have hd1 : d1 = 0 := by dsimp [d1]; omega
    have hd2 : d2 ≠ 0 := by dsimp [d2]; omega
    simp [hmn, hd1, hd2]
  · have hd1 : d1 ≠ 0 := by dsimp [d1]; omega
    have hd2 : d2 ≠ 0 := by dsimp [d2]; omega
    simp [hmn, hd1, hd2]

private lemma poisson_series_hasSum {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    HasSum (fun k : ℕ ↦ 2 * r ^ (k + 1) * cos ((k + 1 : ℕ) * θ))
      ((1 - r ^ 2) / (1 - 2 * r * cos θ + r ^ 2) - 1) := by
  let z : ℂ := (r : ℂ) * _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I)
  have hz_norm : ‖z‖ < 1 := by
    simpa [z, _root_.Complex.norm_exp_ofReal_mul_I] using hr
  have hz_ne : 1 - z ≠ 0 := by
    intro hzero
    have hz1 : z = 1 := (sub_eq_zero.mp hzero).symm
    have hnorm1 : ‖z‖ = 1 := by rw [hz1, norm_one]
    linarith
  have hgeom := (hasSum_geometric_of_norm_lt_one hz_norm).mul_left (2 * z)
  rw [← (hasSum_geometric_of_norm_lt_one hz_norm).tsum_eq] at hgeom
  have hre : (2 * z * (1 - z)⁻¹).re =
      (1 - r ^ 2) / (1 - 2 * r * cos θ + r ^ 2) - 1 := by
    have halg : 2 * z * (1 - z)⁻¹ = (1 + z) / (1 - z) - 1 := by
      field_simp [hz_ne]
      ring
    rw [halg, _root_.Complex.sub_re, _root_.Complex.one_re, _root_.Complex.div_re,
      _root_.Complex.normSq_apply, ← add_div]
    have hzre : z.re = r * cos θ := by
      dsimp [z]
      rw [_root_.Complex.exp_ofReal_mul_I, _root_.Complex.re_ofReal_mul, _root_.Complex.add_re,
        _root_.Complex.ofReal_re, _root_.Complex.mul_re, _root_.Complex.ofReal_re,
        _root_.Complex.ofReal_im, _root_.Complex.I_re, _root_.Complex.I_im]
      ring
    have hzim : z.im = r * sin θ := by
      dsimp [z]
      rw [_root_.Complex.exp_ofReal_mul_I, _root_.Complex.im_ofReal_mul, _root_.Complex.add_im,
        _root_.Complex.ofReal_im, _root_.Complex.mul_im, _root_.Complex.ofReal_re,
        _root_.Complex.ofReal_im, _root_.Complex.I_re, _root_.Complex.I_im]
      ring
    have hnum : (1 + z).re * (1 - z).re + (1 + z).im * (1 - z).im = 1 - r ^ 2 := by
      simp only [_root_.Complex.add_re, _root_.Complex.sub_re, _root_.Complex.one_re,
        _root_.Complex.add_im, _root_.Complex.sub_im, _root_.Complex.one_im, hzre, hzim, zero_add,
        zero_sub]
      calc (1 + r * cos θ) * (1 - r * cos θ) + r * sin θ * -(r * sin θ)
          = 1 - r ^ 2 * (cos θ ^ 2 + sin θ ^ 2) := by ring
        _ = 1 - r ^ 2 := by rw [cos_sq_add_sin_sq, mul_one]
    have hden : (1 - z).re * (1 - z).re + (1 - z).im * (1 - z).im =
        1 - 2 * r * cos θ + r ^ 2 := by
      simp only [_root_.Complex.sub_re, _root_.Complex.one_re, _root_.Complex.sub_im,
        _root_.Complex.one_im, hzre, hzim, zero_sub]
      calc (1 - r * cos θ) * (1 - r * cos θ) + -(r * sin θ) * -(r * sin θ)
          = 1 - 2 * r * cos θ + r ^ 2 * (cos θ ^ 2 + sin θ ^ 2) := by ring
        _ = 1 - 2 * r * cos θ + r ^ 2 := by rw [cos_sq_add_sin_sq, mul_one]
    rw [hnum, hden]
  rw [← (hasSum_geometric_of_norm_lt_one hz_norm).tsum_eq] at hre
  rw [← hre]
  have hcomp := _root_.Complex.reCLM.hasSum hgeom
  refine hcomp.congr_fun fun k ↦ ?_
  dsimp only [Function.comp_apply, _root_.Complex.reCLM_apply]
  have hpow : 2 * z * z ^ k =
      ((2 * r ^ (k + 1) : ℝ) : ℂ) *
        _root_.Complex.exp ((((k + 1 : ℕ) * θ : ℝ) : ℂ) * _root_.Complex.I) := by
    rw [show 2 * z * z ^ k = 2 * z ^ (k + 1) by ring,
      show z = (r : ℂ) * _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I) from rfl,
      mul_pow, ← Complex.exp_natCast_mul]
    push_cast
    ring_nf
  rw [hpow, _root_.Complex.exp_ofReal_mul_I, _root_.Complex.re_ofReal_mul, _root_.Complex.add_re,
    _root_.Complex.ofReal_re, _root_.Complex.mul_re, _root_.Complex.ofReal_re,
    _root_.Complex.ofReal_im, _root_.Complex.I_re, _root_.Complex.I_im]
  ring

/-- **Poisson kernel Fourier cosine integral**: for `|r| < 1` and `n : ℕ`,
`(1 / π) * ∫ θ in 0..π, ((1 - r ^ 2) / (1 - 2 * r * cos θ + r ^ 2)) * cos (n * θ) = r ^ n`. -/
theorem integral_poisson_mul_cos {r : ℝ} (hr : |r| < 1) (n : ℕ) :
    (1 / _root_.Real.pi) *
      ∫ θ in (0 : ℝ).._root_.Real.pi,
        ((1 - r ^ 2) / (1 - 2 * r * cos θ + r ^ 2)) * cos (n * θ) =
      r ^ n := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) _root_.Real.pi)
  let F : ℕ → ℝ → ℝ := fun k θ ↦ 2 * r ^ (k + 1) * cos ((k + 1 : ℕ) * θ) * cos (n * θ)
  have hF_int (k : ℕ) : Integrable (F k) μ :=
    ((by fun_prop : Continuous (F k)).intervalIntegrable 0 _root_.Real.pi).1
  have hF_norm_sum : Summable fun k : ℕ ↦ ∫ θ, ‖F k θ‖ ∂μ := by
    have hgeom : Summable fun k : ℕ ↦ (2 * _root_.Real.pi) * |r| ^ (k + 1) :=
      (((summable_geometric_of_lt_one (abs_nonneg r) hr).mul_left |r|).congr
        fun k ↦ by ring).mul_left (2 * _root_.Real.pi)
    refine hgeom.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hle : ∫ θ, ‖F k θ‖ ∂μ ≤ ∫ _ : ℝ, 2 * |r| ^ (k + 1) ∂μ := by
      refine integral_mono (hF_int k).norm (integrableOn_const measure_Ioc_lt_top.ne) fun θ ↦ ?_
      rw [_root_.Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_pow]
      calc 2 * |r| ^ (k + 1) * |cos ((k + 1 : ℕ) * θ)| * |cos (n * θ)|
          ≤ 2 * |r| ^ (k + 1) * 1 * 1 := by gcongr <;> exact abs_cos_le_one _
        _ = 2 * |r| ^ (k + 1) := by ring
    refine hle.trans_eq ?_
    simp [μ, measureReal_def, _root_.Real.pi_pos.le]
    ring
  have hsum_int : ∫ θ in (0 : ℝ).._root_.Real.pi, (∑' k : ℕ, F k θ) =
      ∑' k : ℕ, ∫ θ in (0 : ℝ).._root_.Real.pi, F k θ := by
    simp_rw [intervalIntegral.integral_of_le _root_.Real.pi_pos.le]
    exact (integral_tsum_of_summable_integral_norm hF_int hF_norm_sum).symm
  have hpoint (θ : ℝ) :
      ((1 - r ^ 2) / (1 - 2 * r * cos θ + r ^ 2)) * cos (n * θ) =
        cos (n * θ) + ∑' k : ℕ, F k θ := by
    have hts := ((poisson_series_hasSum hr θ).mul_right (cos (n * θ))).tsum_eq
    linarith [hts]
  have hi_cos : IntervalIntegrable (fun θ : ℝ ↦ cos (n * θ)) volume 0 _root_.Real.pi :=
    (by fun_prop : Continuous fun θ : ℝ ↦ cos (n * θ)).intervalIntegrable 0 _root_.Real.pi
  have hden_pos (θ : ℝ) : 0 < 1 - 2 * r * cos θ + r ^ 2 := by
    have hle : 2 * r * cos θ ≤ 2 * |r| := by
      have h1 : r * cos θ ≤ |r * cos θ| := le_abs_self _
      have h2 : |r * cos θ| ≤ |r| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg r) (abs_cos_le_one θ)
      linarith
    have hsq : 0 < (1 - |r|) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr)
    linarith [show 1 - 2 * |r| + r ^ 2 = (1 - |r|) ^ 2 by rw [← sq_abs r]; ring]
  have hi_lhs : IntervalIntegrable
      (fun θ : ℝ ↦ ((1 - r ^ 2) / (1 - 2 * r * cos θ + r ^ 2)) * cos (n * θ))
      volume 0 _root_.Real.pi :=
    (Continuous.mul (continuous_const.div (by fun_prop) fun θ ↦ (hden_pos θ).ne')
      (by fun_prop)).intervalIntegrable 0 _root_.Real.pi
  have hi_tsum : IntervalIntegrable (fun θ : ℝ ↦ ∑' k : ℕ, F k θ) volume 0 _root_.Real.pi :=
    (hi_lhs.sub hi_cos).congr fun θ _ ↦ by linarith [hpoint θ]
  have hterm (k : ℕ) :
      ∫ θ in (0 : ℝ).._root_.Real.pi, F k θ =
        if k + 1 = n then _root_.Real.pi * r ^ n else 0 := by
    have hrew : (fun θ : ℝ ↦ F k θ) =
        fun θ : ℝ ↦ (2 * r ^ (k + 1)) * (cos ((k + 1 : ℕ) * θ) * cos (n * θ)) := by
      ext θ; dsimp [F]; ring
    rw [hrew, intervalIntegral.integral_const_mul,
      integral_cos_nat_mul_cos (k + 1) n (Nat.le_add_left 1 k)]
    split_ifs with hk
    · rw [hk]; ring
    · ring
  calc (1 / _root_.Real.pi) *
        ∫ θ in (0 : ℝ).._root_.Real.pi, ((1 - r ^ 2) / (1 - 2 * r * cos θ + r ^ 2)) * cos (n * θ)
      = (1 / _root_.Real.pi) *
          ((∫ θ in (0 : ℝ).._root_.Real.pi, cos (n * θ)) +
            ∫ θ in (0 : ℝ).._root_.Real.pi, ∑' k : ℕ, F k θ) := by
          rw [intervalIntegral.integral_congr fun θ _ ↦ hpoint θ,
            intervalIntegral.integral_add hi_cos hi_tsum]
    _ = (1 / _root_.Real.pi) * ((if (n : ℤ) = 0 then _root_.Real.pi else 0) +
          ∑' k : ℕ, (if k + 1 = n then _root_.Real.pi * r ^ n else 0)) := by
          have hc0 := integral_cos_int_mul (n : ℤ)
          rw [Int.cast_natCast] at hc0
          rw [hc0, hsum_int]
          congr 2
          exact tsum_congr hterm
    _ = r ^ n := by
          rcases n with _ | m
          · simp [_root_.Real.pi_ne_zero]
          · have hne : ((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
            have heq (k : ℕ) : (k + 1 = m + 1) ↔ (k = m) := by omega
            simp only [hne, ↓reduceIte, zero_add]
            rw [tsum_congr fun k ↦ if_congr (heq k) rfl rfl,
              tsum_eq_single m (fun b hb ↦ by simp [hb])]
            simp [_root_.Real.pi_ne_zero]

end PaperLib.Real

/-! ### Exact Laplace transforms of `besselI` and analytic continuation -/

namespace PaperLib.Real

open _root_.Real

private lemma besselI_int_eq_natAbs (ℓ : ℤ) (x : ℝ) :
    besselI (ℓ : ℝ) x = besselI ((ℓ.natAbs : ℤ) : ℝ) x := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg ℓ
  · simp
  · rw [Int.cast_neg, besselI_neg_int, Int.natAbs_neg, Int.natAbs_natCast, Int.cast_natCast]

/-- **Real Laplace transform of `Real.besselI`**: for `0 < a < σ` and `ℓ : ℤ`,
`∫ t in Ioi 0, exp (-σ * t) * besselI ℓ (a * t) =
(1 / √(σ^2 - a^2)) * ((σ - √(σ^2 - a^2)) / a) ^ |ℓ|`. -/
theorem integral_Ioi_exp_neg_mul_besselI_int {a σ : ℝ} (ha : 0 < a) (hσ : a < σ) (ℓ : ℤ) :
    ∫ t in Ioi (0 : ℝ), exp (-σ * t) * besselI (ℓ : ℝ) (a * t) =
      (1 / √(σ ^ 2 - a ^ 2)) * ((σ - √(σ ^ 2 - a ^ 2)) / a) ^ ℓ.natAbs := by
  set n : ℕ := ℓ.natAbs
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) _root_.Real.pi)
  let F : ℝ → ℝ → ℝ := fun t θ ↦ exp (-(σ - a * cos θ) * t) * cos (n * θ)
  have hpt (t : ℝ) :
      exp (-σ * t) * besselI (ℓ : ℝ) (a * t) =
        (1 / _root_.Real.pi) * ∫ θ in Ioc (0 : ℝ) _root_.Real.pi, F t θ := by
    rw [besselI_int_eq_natAbs, besselI_int_eq_integral (n : ℤ) (a * t), Int.cast_natCast,
      ← mul_assoc, mul_comm (exp (-σ * t)), mul_assoc, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le _root_.Real.pi_pos.le]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    dsimp only [F]
    rw [← mul_assoc, ← exp_add]
    congr 2
    ring
  have hprod_dom :
      IntegrableOn (fun z : ℝ × ℝ ↦ exp (-(σ - a) * z.1) * (1 : ℝ))
        (Ioi 0 ×ˢ Ioc 0 _root_.Real.pi) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact (integrableOn_exp_mul_Ioi (by linarith) 0).mul_prod
      (integrableOn_const measure_Ioc_lt_top.ne)
  have hF_int : Integrable (Function.uncurry F) (μ.prod ν) := by
    dsimp only [μ, ν]
    rw [Measure.prod_restrict]
    refine hprod_dom.mono' (by fun_prop : Continuous (Function.uncurry F)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with z hz
    have hz1 : 0 < z.1 := hz.1
    have hcos_le : a * cos z.2 ≤ a := mul_le_of_le_one_right ha.le (cos_le_one z.2)
    have hle_exp : -(σ - a * cos z.2) * z.1 ≤ -(σ - a) * z.1 :=
      mul_le_mul_of_nonneg_right (by linarith) hz1.le
    rw [Function.uncurry_apply_pair, _root_.Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    calc exp (-(σ - a * cos z.2) * z.1) * |cos (n * z.2)|
        ≤ exp (-(σ - a) * z.1) * 1 :=
          mul_le_mul (exp_le_exp.mpr hle_exp) (abs_cos_le_one _) (abs_nonneg _) (exp_pos _).le
      _ = exp (-(σ - a) * z.1) * 1 := rfl
  have hswap : ∫ t in Ioi (0 : ℝ), ∫ θ in Ioc (0 : ℝ) _root_.Real.pi, F t θ =
      ∫ θ in Ioc (0 : ℝ) _root_.Real.pi, ∫ t in Ioi (0 : ℝ), F t θ :=
    integral_integral_swap hF_int
  have hinner (θ : ℝ) :
      ∫ t in Ioi (0 : ℝ), F t θ = (1 / (σ - a * cos θ)) * cos (n * θ) := by
    have hcos_le : a * cos θ ≤ a := mul_le_of_le_one_right ha.le (cos_le_one θ)
    have hcoeff : -(σ - a * cos θ) < 0 := by linarith
    have hnz : σ - a * cos θ ≠ 0 := by linarith
    have hrew : (fun t : ℝ ↦ F t θ) = fun t : ℝ ↦ exp (-(σ - a * cos θ) * t) * cos (n * θ) := rfl
    rw [hrew, integral_mul_const, integral_exp_mul_Ioi hcoeff 0, mul_zero, exp_zero]
    field_simp [hnz]
  set w : ℝ := √(σ ^ 2 - a ^ 2)
  set r : ℝ := (σ - w) / a
  have hsq_pos : 0 < σ ^ 2 - a ^ 2 := by nlinarith
  have hw_pos : 0 < w := sqrt_pos.mpr hsq_pos
  have hw2 : w ^ 2 = σ ^ 2 - a ^ 2 := sq_sqrt hsq_pos.le
  have hw_lt : w < σ := by
    have : w ^ 2 < σ ^ 2 := by nlinarith
    nlinarith
  have hr_pos : 0 < r := div_pos (sub_pos.mpr hw_lt) ha
  have hr_lt : r < 1 := by
    rw [div_lt_one ha]
    have hprod : (σ - w) * (σ + w) = a ^ 2 := by linear_combination -hw2
    nlinarith [hprod]
  have hr_abs : |r| < 1 := by rwa [abs_of_pos hr_pos]
  have hpoisson_alg (θ : ℝ) :
      (1 / (σ - a * cos θ)) * cos (n * θ) =
        (1 / w) * (((1 - r ^ 2) / (1 - 2 * r * cos θ + r ^ 2)) * cos (n * θ)) := by
    have hcos_le : a * cos θ ≤ a := mul_le_of_le_one_right ha.le (cos_le_one θ)
    have hden1 : σ - a * cos θ ≠ 0 := by linarith
    have hden2 : 1 - 2 * r * cos θ + r ^ 2 ≠ 0 := by
      have h1 : 2 * r * cos θ ≤ 2 * r := mul_le_of_le_one_right (by positivity) (cos_le_one θ)
      have hsq : 0 < (1 - r) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr_lt)
      linarith [show 1 - 2 * r + r ^ 2 = (1 - r) ^ 2 by ring]
    have h1 : a ^ 2 * (1 - 2 * r * cos θ + r ^ 2) = 2 * (σ - w) * (σ - a * cos θ) := by
      dsimp [r]
      field_simp [ha.ne']
      linear_combination hw2
    have h2 : a ^ 2 * (1 - r ^ 2) = 2 * w * (σ - w) := by
      dsimp [r]
      field_simp [ha.ne']
      linear_combination hw2
    have hfrac : w * (1 - 2 * r * cos θ + r ^ 2) = (1 - r ^ 2) * (σ - a * cos θ) := by
      apply mul_left_cancel₀ (pow_ne_zero 2 ha.ne')
      calc a ^ 2 * (w * (1 - 2 * r * cos θ + r ^ 2))
          = w * (a ^ 2 * (1 - 2 * r * cos θ + r ^ 2)) := by ring
        _ = w * (2 * (σ - w) * (σ - a * cos θ)) := by rw [h1]
        _ = (2 * w * (σ - w)) * (σ - a * cos θ) := by ring
        _ = (a ^ 2 * (1 - r ^ 2)) * (σ - a * cos θ) := by rw [h2]
        _ = a ^ 2 * ((1 - r ^ 2) * (σ - a * cos θ)) := by ring
    have halg :
        (1 / w) * ((1 - r ^ 2) / (1 - 2 * r * cos θ + r ^ 2)) = 1 / (σ - a * cos θ) := by
      conv_lhs => rw [one_div, inv_mul_eq_div, div_div, mul_comm _ w]
      rw [div_eq_div_iff (mul_ne_zero hw_pos.ne' hden2) hden1, one_mul, hfrac.symm]
    rw [← halg, mul_assoc]
  calc ∫ t in Ioi (0 : ℝ), exp (-σ * t) * besselI (ℓ : ℝ) (a * t)
      = (1 / _root_.Real.pi) *
          ∫ t in Ioi (0 : ℝ), ∫ θ in Ioc (0 : ℝ) _root_.Real.pi, F t θ := by
          simp_rw [hpt, integral_const_mul]
    _ = (1 / _root_.Real.pi) *
          ∫ θ in Ioc (0 : ℝ) _root_.Real.pi, ∫ t in Ioi (0 : ℝ), F t θ := by
          rw [hswap]
    _ = (1 / _root_.Real.pi) *
          ∫ θ in (0 : ℝ).._root_.Real.pi, (1 / (σ - a * cos θ)) * cos (n * θ) := by
          rw [intervalIntegral.integral_of_le _root_.Real.pi_pos.le]
          congr 1
          exact setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ hinner θ
    _ = (1 / w) * ((1 / _root_.Real.pi) *
          ∫ θ in (0 : ℝ).._root_.Real.pi,
            ((1 - r ^ 2) / (1 - 2 * r * cos θ + r ^ 2)) * cos (n * θ)) := by
          simp_rw [hpoisson_alg, intervalIntegral.integral_const_mul]
          ring
    _ = (1 / w) * r ^ n := by rw [integral_poisson_mul_cos hr_abs n]

/-- **Real Laplace transform of `Real.besselI` in `arcosh` form**: for `0 < a < σ` and `ℓ : ℤ`,
`∫ t in Ioi 0, exp (-σ * t) * besselI ℓ (a * t) =
(1 / √(σ^2 - a^2)) * exp (-|ℓ| * arcosh (σ / a))`. -/
theorem integral_Ioi_exp_neg_mul_besselI_int_arcosh {a σ : ℝ} (ha : 0 < a) (hσ : a < σ)
    (ℓ : ℤ) :
    ∫ t in Ioi (0 : ℝ), exp (-σ * t) * besselI (ℓ : ℝ) (a * t) =
      (1 / √(σ ^ 2 - a ^ 2)) * exp (-(ℓ.natAbs : ℝ) * arcosh (σ / a)) := by
  rw [integral_Ioi_exp_neg_mul_besselI_int ha hσ ℓ]
  have hge : 1 ≤ σ / a := (one_le_div ha).mpr hσ.le
  have hsqrt : √((σ / a) ^ 2 - 1) = √(σ ^ 2 - a ^ 2) / a := by
    rw [show (σ / a) ^ 2 - 1 = (σ ^ 2 - a ^ 2) / a ^ 2 by field_simp [ha.ne'],
      sqrt_div (by nlinarith), sqrt_sq ha.le]
  have hexp : exp (-arcosh (σ / a)) = (σ - √(σ ^ 2 - a ^ 2)) / a := by
    rw [exp_neg_arcosh hge, hsqrt]
    ring
  rw [← hexp, ← exp_natCast_mul]
  congr 2
  ring

end PaperLib.Real

namespace PaperLib.Complex

open _root_.Complex

/-- Holomorphy of the complex Laplace transform `s ↦ ∫ t in Ioi 0, exp (-s * t) * besselI ℓ (a * t)`
on `{s : ℂ | a < s.re}` for `0 ≤ a`. -/
theorem analyticOnNhd_laplaceBesselI {a : ℝ} (ha : 0 ≤ a) (ℓ : ℤ) :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ ∫ t in Ioi (0 : ℝ), exp (-s * t) * besselI (ℓ : ℂ) (a * t))
      {s : ℂ | a < s.re} := by
  have hopen : IsOpen {s : ℂ | a < s.re} := isOpen_lt continuous_const continuous_re
  refine DifferentiableOn.analyticOnNhd (fun s₀ hs₀ ↦ ?_) hopen
  set δ : ℝ := (s₀.re - a) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hs₀)
  let F : ℂ → ℝ → ℂ := fun s t ↦ exp (-s * t) * besselI (ℓ : ℂ) (a * t)
  let F' : ℂ → ℝ → ℂ := fun s t ↦ -(t : ℂ) * exp (-s * t) * besselI (ℓ : ℂ) (a * t)
  let bound : ℝ → ℝ := fun t ↦ t * _root_.Real.exp (-δ * t)
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) μ :=
    Eventually.of_forall fun s ↦
      ((by fun_prop : Continuous fun t : ℝ ↦ exp (-s * t)).mul
        ((differentiable_besselI_int ℓ).continuous.comp (by fun_prop))).aestronglyMeasurable
  have hF_int : Integrable (F s₀) μ := integrableOn_cexp_neg_mul_besselI_int ha hs₀ ℓ
  have hF'_meas : AEStronglyMeasurable (F' s₀) μ :=
    ((by fun_prop : Continuous fun t : ℝ ↦ -(t : ℂ) * exp (-s₀ * t)).mul
      ((differentiable_besselI_int ℓ).continuous.comp (by fun_prop))).aestronglyMeasurable
  have hbound_int : Integrable bound μ := by
    have hdom : IntegrableOn (fun t : ℝ ↦ (2 / δ) * _root_.Real.exp (-(δ / 2) * t)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul (2 / δ)
    refine hdom.mono' (by fun_prop : Continuous bound).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := ht
    have hlin : (δ / 2) * t ≤ _root_.Real.exp ((δ / 2) * t) := by
      linarith [_root_.Real.add_one_le_exp ((δ / 2) * t)]
    have hmul_t : t ≤ (2 / δ) * _root_.Real.exp ((δ / 2) * t) := by
      have := mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ 2 / δ)
      refine le_trans (le_of_eq ?_) this
      field_simp [hδ.ne']
    rw [_root_.Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht_pos.le (_root_.Real.exp_pos _).le)]
    calc t * _root_.Real.exp (-δ * t)
        ≤ (2 / δ) * _root_.Real.exp ((δ / 2) * t) * _root_.Real.exp (-δ * t) :=
          mul_le_mul_of_nonneg_right hmul_t (_root_.Real.exp_pos _).le
      _ = (2 / δ) * _root_.Real.exp (-(δ / 2) * t) := by
          rw [mul_assoc, ← _root_.Real.exp_add]; congr 2; ring
  have hbound : ∀ᵐ t ∂μ, ∀ s ∈ Metric.ball s₀ δ, ‖F' s t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
    have ht_pos : 0 < t := ht
    have hs_re : δ ≤ s.re - a := by
      have hdist : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
        simpa [sub_re] using abs_re_le_norm (s - s₀)
      have hlt : ‖s - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      have hsub := (abs_le.mp (hdist.trans hlt.le)).1
      dsimp only [δ] at hsub ⊢
      linarith
    have hb : ‖besselI (ℓ : ℂ) ((a : ℂ) * (t : ℂ))‖ ≤ _root_.Real.exp (a * t) := by
      have hre : |((a : ℂ) * (t : ℂ)).re| = a * t := by
        rw [← ofReal_mul, ofReal_re, abs_of_nonneg (mul_nonneg ha ht_pos.le)]
      simpa only [hre] using norm_besselI_int_le_exp_abs_re ℓ ((a : ℂ) * (t : ℂ))
    have hexp : ‖exp (-s * (t : ℂ))‖ = _root_.Real.exp (-s.re * t) := by
      rw [norm_exp, neg_mul, neg_re, mul_comm s (t : ℂ), re_ofReal_mul, neg_mul, mul_comm t s.re]
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, norm_neg, norm_real, _root_.Real.norm_eq_abs, abs_of_pos ht_pos, hexp]
    calc t * _root_.Real.exp (-s.re * t) * ‖besselI (ℓ : ℂ) ((a : ℂ) * (t : ℂ))‖
        ≤ t * _root_.Real.exp (-s.re * t) * _root_.Real.exp (a * t) := by gcongr
      _ = t * _root_.Real.exp (-(s.re - a) * t) := by
          rw [mul_assoc, ← _root_.Real.exp_add]; congr 2; ring
      _ ≤ t * _root_.Real.exp (-δ * t) := by gcongr
  have hdiff : ∀ᵐ t ∂μ, ∀ s ∈ Metric.ball s₀ δ, HasDerivAt (F · t) (F' s t) s := by
    refine ae_of_all _ fun t s _ ↦ ?_
    have h1 := ((hasDerivAt_neg s).mul_const (t : ℂ)).cexp.mul_const
      (besselI (ℓ : ℂ) ((a : ℂ) * (t : ℂ)))
    refine h1.congr_deriv ?_
    dsimp only [F']
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hδ)
    hF_meas hF_int hF'_meas hbound hbound_int hdiff).2.differentiableAt.differentiableWithinAt

/-- **Complex Laplace transform of `Complex.besselI`**: for `0 < a < s.re` and `ℓ : ℤ`,
`∫ t in Ioi 0, exp (-s * t) * besselI ℓ (a * t) =
(1 / sqrt (s^2 - a^2)) * ((s - sqrt (s^2 - a^2)) / a) ^ |ℓ|`. -/
theorem integral_Ioi_cexp_neg_mul_besselI_int {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : a < s.re)
    (ℓ : ℤ) :
    ∫ t in Ioi (0 : ℝ), exp (-s * t) * besselI (ℓ : ℂ) (a * t) =
      (1 / sqrt (s ^ 2 - (a : ℂ) ^ 2)) * ((s - sqrt (s ^ 2 - (a : ℂ) ^ 2)) / a) ^ ℓ.natAbs := by
  let U : Set ℂ := {w : ℂ | a < w.re}
  let L : ℂ → ℂ := fun w ↦ ∫ t in Ioi (0 : ℝ), exp (-w * t) * besselI (ℓ : ℂ) (a * t)
  let R : ℂ → ℂ := fun w ↦
    (1 / sqrt (w ^ 2 - (a : ℂ) ^ 2)) * ((w - sqrt (w ^ 2 - (a : ℂ) ^ 2)) / a) ^ ℓ.natAbs
  have hL_ana : AnalyticOnNhd ℂ L U := analyticOnNhd_laplaceBesselI ha.le ℓ
  have hR_ana : AnalyticOnNhd ℂ R U := by
    intro w hw
    have hw_sq := analyticOnNhd_sqrt_sub_sq ha w hw
    have hw_ne : sqrt (w ^ 2 - (a : ℂ) ^ 2) ≠ 0 := by
      intro h0
      have hre := sqrt_sub_sq_re_pos ha hw
      rw [h0, zero_re] at hre
      exact lt_irrefl 0 hre
    exact (analyticAt_const.div hw_sq hw_ne).mul
      ((((analyticAt_id : AnalyticAt ℂ id w).sub hw_sq).div analyticAt_const
        (ofReal_ne_zero.mpr ha.ne')).pow ℓ.natAbs)
  have hpre : IsPreconnected U := (convex_halfSpace_re_gt a).isPreconnected
  let s₀ : ℂ := ((a + 1 : ℝ) : ℂ)
  have hs₀ : s₀ ∈ U := by dsimp [U, s₀]; simp
  have hreal {σ : ℝ} (hσ : a < σ) : L (σ : ℂ) = R (σ : ℂ) := by
    have hL : L (σ : ℂ) =
        ((∫ t in Ioi (0 : ℝ), _root_.Real.exp (-σ * t) * _root_.Real.besselI (ℓ : ℝ) (a * t) : ℝ) :
          ℂ) := by
      dsimp only [L]
      rw [← integral_complex_ofReal]
      congr 1
      ext t
      rw [← ofReal_neg, ← ofReal_mul, ← ofReal_exp, ← ofReal_mul,
        ← _root_.Real.ofReal_besselI_intCast, ← ofReal_mul]
    have hsqrt_real : sqrt ((σ : ℂ) ^ 2 - (a : ℂ) ^ 2) = (√(σ ^ 2 - a ^ 2) : ℂ) := by
      have hnn : 0 ≤ σ ^ 2 - a ^ 2 := by nlinarith
      rw [← ofReal_pow, ← ofReal_pow, ← ofReal_sub]
      exact sqrt_of_nonneg (RCLike.ofReal_nonneg.mpr hnn)
    have hR : R (σ : ℂ) =
        (((1 / √(σ ^ 2 - a ^ 2)) * ((σ - √(σ ^ 2 - a ^ 2)) / a) ^ ℓ.natAbs : ℝ) : ℂ) := by
      dsimp only [R]
      rw [hsqrt_real]
      push_cast
      rfl
    rw [hL, hR, Real.integral_Ioi_exp_neg_mul_besselI_int ha hσ ℓ]
  let seq : ℕ → ℂ := fun k ↦ ((a + 1 + 1 / ((k : ℝ) + 1) : ℝ) : ℂ)
  have htend : Tendsto seq atTop (𝓝[≠] s₀) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun k ↦ ?_)
    · have h0 : Tendsto (fun k : ℕ ↦ a + 1 + 1 / ((k : ℝ) + 1)) atTop (𝓝 (a + 1 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at h0
      exact _root_.Complex.continuous_ofReal.continuousAt.tendsto.comp h0
    · intro h0
      have h1 := congrArg re h0
      simp only [seq, s₀, ofReal_re] at h1
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
  have hfreq : ∃ᶠ w in 𝓝[≠] s₀, L w = R w :=
    htend.frequently (Filter.Eventually.frequently (Eventually.of_forall fun k ↦ hreal (by
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith)))
  exact hL_ana.eqOn_of_preconnected_of_frequently_eq hR_ana hpre hs₀ hfreq hs

end PaperLib.Complex

/-! ### Exact Laplace transforms of the lattice heat kernel -/

namespace PaperLib.Lattice

/-- **Complex Laplace transform of `PaperLib.Lattice.complexHeatKernel`**: for `0 < a` and
`0 < s.re`,
`∫ t in Ioi 0, Complex.exp (-s * t) * complexHeatKernel a ℓ t =
(1 / Complex.sqrt (s^2 + 4 * a * s)) *
((s + 2 * a - Complex.sqrt (s^2 + 4 * a * s)) / (2 * a)) ^ |ℓ|`. -/
theorem integral_Ioi_cexp_neg_mul_heatKernel {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re)
    (ℓ : ℤ) :
    ∫ t in Ioi (0 : ℝ), _root_.Complex.exp (-s * t) * complexHeatKernel a ℓ t =
      (1 / _root_.Complex.sqrt (s ^ 2 + 4 * a * s)) *
        ((s + 2 * a - _root_.Complex.sqrt (s ^ 2 + 4 * a * s)) / (2 * a)) ^ ℓ.natAbs := by
  have hc := Complex.integral_Ioi_cexp_neg_mul_besselI_int (a := 2 * a) (by positivity)
    (s := s + (2 * a : ℝ)) (by simpa using hs) ℓ
  have hlhs : (fun t : ℝ ↦ _root_.Complex.exp (-s * t) * complexHeatKernel a ℓ t) =
      fun t : ℝ ↦ _root_.Complex.exp (-(s + (2 * a : ℝ)) * t) *
        _root_.Complex.besselI (ℓ : ℂ) (((2 * a : ℝ) : ℂ) * t) := by
    ext t
    rw [complexHeatKernel_def, ← mul_assoc, ← _root_.Complex.exp_add]
    push_cast
    congr 2
    ring
  have hrad : (s + ((2 * a : ℝ) : ℂ)) ^ 2 - ((2 * a : ℝ) : ℂ) ^ 2 = s ^ 2 + 4 * a * s := by
    push_cast; ring
  rw [hlhs, hc, hrad]
  push_cast
  rfl

/-- **Normalized complex Laplace transform of `PaperLib.Lattice.complexHeatKernel` at
`a = 1 / 2`**: for `0 < s.re` and `ℓ : ℤ`,
`∫ t in Ioi 0, Complex.exp (-s * t) * complexHeatKernel (1 / 2) ℓ t =
(1 / Complex.sqrt (s^2 + 2 * s)) * (s + 1 - Complex.sqrt (s^2 + 2 * s)) ^ |ℓ|`. -/
theorem integral_Ioi_cexp_neg_mul_heatKernel_half {s : ℂ} (hs : 0 < s.re) (ℓ : ℤ) :
    ∫ t in Ioi (0 : ℝ), _root_.Complex.exp (-s * t) * complexHeatKernel (1 / 2) ℓ t =
      (1 / _root_.Complex.sqrt (s ^ 2 + 2 * s)) *
        (s + 1 - _root_.Complex.sqrt (s ^ 2 + 2 * s)) ^ ℓ.natAbs := by
  have h := integral_Ioi_cexp_neg_mul_heatKernel (a := 1 / 2) (by norm_num) hs ℓ
  have hhalf : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by norm_num
  rw [hhalf] at h
  rw [h, show (4 : ℂ) * (1 / 2 : ℂ) * s = 2 * s by ring,
    show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, add_sub_assoc, div_one]

/-- **Zero-parameter complex Laplace transform of `PaperLib.Lattice.complexHeatKernel`**: for
`0 < s.re`,
`∫ t in Ioi 0, Complex.exp (-s * t) * complexHeatKernel 0 ℓ t = if ℓ = 0 then 1 / s else 0`. -/
theorem integral_Ioi_cexp_neg_mul_heatKernel_zero {s : ℂ} (hs : 0 < s.re) (ℓ : ℤ) :
    ∫ t in Ioi (0 : ℝ), _root_.Complex.exp (-s * t) * complexHeatKernel 0 ℓ t =
      if ℓ = 0 then 1 / s else 0 := by
  by_cases hℓ : ℓ = 0
  · subst hℓ
    simp only [↓reduceIte]
    rw [show (fun t : ℝ ↦ _root_.Complex.exp (-s * t) * complexHeatKernel 0 0 t) =
        fun t : ℝ ↦ _root_.Complex.exp ((-s) * t) by
      ext t; simp [complexHeatKernel_zero_param],
      integral_exp_mul_complex_Ioi (by simpa using hs) 0]
    simp [neg_div_neg_eq, one_div]
  · simp only [hℓ, ↓reduceIte]
    rw [show (fun t : ℝ ↦ _root_.Complex.exp (-s * t) * complexHeatKernel 0 ℓ t) =
        fun _ : ℝ ↦ (0 : ℂ) by
      ext t; simp [complexHeatKernel_zero_param, hℓ], integral_zero]

/-- **Real Laplace transform of `PaperLib.Lattice.heatKernel`**: for `0 < a` and `0 < σ`,
`∫ t in Ioi 0, Real.exp (-σ * t) * heatKernel a ℓ t =
(1 / √(σ^2 + 4 * a * σ)) * ((σ + 2 * a - √(σ^2 + 4 * a * σ)) / (2 * a)) ^ |ℓ|`. -/
theorem integral_Ioi_exp_neg_mul_heatKernel {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) (ℓ : ℤ) :
    ∫ t in Ioi (0 : ℝ), _root_.Real.exp (-σ * t) * heatKernel a ℓ t =
      (1 / √(σ ^ 2 + 4 * a * σ)) *
        ((σ + 2 * a - √(σ ^ 2 + 4 * a * σ)) / (2 * a)) ^ ℓ.natAbs := by
  have hr := Real.integral_Ioi_exp_neg_mul_besselI_int (a := 2 * a) (σ := σ + 2 * a)
    (by positivity) (by linarith) ℓ
  have hlhs : (fun t : ℝ ↦ _root_.Real.exp (-σ * t) * heatKernel a ℓ t) =
      fun t : ℝ ↦ _root_.Real.exp (-(σ + 2 * a) * t) * _root_.Real.besselI (ℓ : ℝ) ((2 * a) * t) :=
    by
    ext t
    rw [heatKernel_def, ← mul_assoc, ← _root_.Real.exp_add]
    congr 2
    ring
  rw [hlhs, hr, show (σ + 2 * a) ^ 2 - (2 * a) ^ 2 = σ ^ 2 + 4 * a * σ by ring]

/-- **Real Laplace transform of `PaperLib.Lattice.heatKernel` in `arcosh` form**: for `0 < a` and
`0 < σ`,
`∫ t in Ioi 0, Real.exp (-σ * t) * heatKernel a ℓ t =
(1 / √(σ^2 + 4 * a * σ)) * exp (-|ℓ| * arcosh (1 + σ / (2 * a)))`. -/
theorem integral_Ioi_exp_neg_mul_heatKernel_arcosh {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (ℓ : ℤ) :
    ∫ t in Ioi (0 : ℝ), _root_.Real.exp (-σ * t) * heatKernel a ℓ t =
      (1 / √(σ ^ 2 + 4 * a * σ)) *
        _root_.Real.exp (-(ℓ.natAbs : ℝ) * _root_.Real.arcosh (1 + σ / (2 * a))) := by
  have hr := Real.integral_Ioi_exp_neg_mul_besselI_int_arcosh (a := 2 * a) (σ := σ + 2 * a)
    (by positivity) (by linarith) ℓ
  have hlhs : (fun t : ℝ ↦ _root_.Real.exp (-σ * t) * heatKernel a ℓ t) =
      fun t : ℝ ↦ _root_.Real.exp (-(σ + 2 * a) * t) * _root_.Real.besselI (ℓ : ℝ) ((2 * a) * t) :=
    by
    ext t
    rw [heatKernel_def, ← mul_assoc, ← _root_.Real.exp_add]
    congr 2
    ring
  rw [hlhs, hr, show (σ + 2 * a) ^ 2 - (2 * a) ^ 2 = σ ^ 2 + 4 * a * σ by ring,
    show (σ + 2 * a) / (2 * a) = 1 + σ / (2 * a) by field_simp [ha.ne']; ring]

/-- **Normalized real Laplace transform of `PaperLib.Lattice.heatKernel` at `a = 1 / 2`**: for
`0 < σ`,
`∫ t in Ioi 0, Real.exp (-σ * t) * heatKernel (1 / 2) ℓ t =
(1 / √(σ^2 + 2 * σ)) * (σ + 1 - √(σ^2 + 2 * σ)) ^ |ℓ|`. -/
theorem integral_Ioi_exp_neg_mul_heatKernel_half {σ : ℝ} (hσ : 0 < σ) (ℓ : ℤ) :
    ∫ t in Ioi (0 : ℝ), _root_.Real.exp (-σ * t) * heatKernel (1 / 2) ℓ t =
      (1 / √(σ ^ 2 + 2 * σ)) * (σ + 1 - √(σ ^ 2 + 2 * σ)) ^ ℓ.natAbs := by
  have h := integral_Ioi_exp_neg_mul_heatKernel (a := 1 / 2) (by norm_num) hσ ℓ
  rw [h, show (4 : ℝ) * (1 / 2 : ℝ) * σ = 2 * σ by ring,
    show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, div_one]

/-- **Normalized real Laplace transform of `PaperLib.Lattice.heatKernel` at `a = 1 / 2` in `arcosh`
form**: for `0 < σ`,
`∫ t in Ioi 0, Real.exp (-σ * t) * heatKernel (1 / 2) ℓ t =
(1 / √(σ^2 + 2 * σ)) * exp (-|ℓ| * arcosh (σ + 1))`. -/
theorem integral_Ioi_exp_neg_mul_heatKernel_half_arcosh {σ : ℝ} (hσ : 0 < σ) (ℓ : ℤ) :
    ∫ t in Ioi (0 : ℝ), _root_.Real.exp (-σ * t) * heatKernel (1 / 2) ℓ t =
      (1 / √(σ ^ 2 + 2 * σ)) *
        _root_.Real.exp (-(ℓ.natAbs : ℝ) * _root_.Real.arcosh (σ + 1)) := by
  have h := integral_Ioi_exp_neg_mul_heatKernel_arcosh (a := 1 / 2) (by norm_num) hσ ℓ
  rw [h, show (4 : ℝ) * (1 / 2 : ℝ) * σ = 2 * σ by ring,
    show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, div_one, add_comm (1 : ℝ) σ]

/-- Holomorphy of the complex Laplace transform of `PaperLib.Lattice.complexHeatKernel` on
`{s : ℂ | 0 < s.re}` for every `0 ≤ a`. -/
theorem analyticOnNhd_laplaceHeatKernel {a : ℝ} (ha : 0 ≤ a) (ℓ : ℤ) :
    AnalyticOnNhd ℂ
      (fun s : ℂ ↦ ∫ t in Ioi (0 : ℝ), _root_.Complex.exp (-s * t) * complexHeatKernel a ℓ t)
      {s : ℂ | 0 < s.re} := by
  have hcomp :
      (fun s : ℂ ↦ ∫ t in Ioi (0 : ℝ), _root_.Complex.exp (-s * t) * complexHeatKernel a ℓ t) =
        (fun w : ℂ ↦ ∫ t in Ioi (0 : ℝ),
            _root_.Complex.exp (-w * t) * _root_.Complex.besselI (ℓ : ℂ) (((2 * a : ℝ) : ℂ) * t)) ∘
          (fun s : ℂ ↦ s + (2 * a : ℝ)) := by
    ext s
    dsimp only [Function.comp_apply]
    congr 1
    ext t
    rw [complexHeatKernel_def, ← mul_assoc, ← _root_.Complex.exp_add]
    push_cast
    congr 2
    ring
  rw [hcomp]
  refine (Complex.analyticOnNhd_laplaceBesselI (a := 2 * a) (by positivity) ℓ).comp
    (fun s _ ↦ (analyticAt_id : AnalyticAt ℂ id s).add analyticAt_const) fun s hs ↦ ?_
  simpa using hs

/-! ### Positive evaluation and boundary non-integrability sharpness witnesses -/

/-- Concrete positive evaluation at `a = 1 / 2`, `σ = 1`, `ℓ = 0`:
`∫ t in Ioi 0, Real.exp (-t) * heatKernel (1 / 2) 0 t = 1 / √3`. -/
theorem integral_Ioi_exp_neg_heatKernel_half_zero :
    (∫ t in Ioi (0 : ℝ), _root_.Real.exp (-t) * heatKernel (1 / 2) 0 t) = 1 / √3 := by
  have h := integral_Ioi_exp_neg_mul_heatKernel_half (σ := 1) zero_lt_one 0
  simp only [neg_mul, one_mul, Int.natAbs_zero, pow_zero, mul_one] at h
  rw [h]
  norm_num

/-- Non-vanishing witness for the Laplace transform of `heatKernel (1 / 2) 0` at `σ = 1`. -/
theorem integral_Ioi_exp_neg_heatKernel_half_zero_ne_zero :
    (∫ t in Ioi (0 : ℝ), _root_.Real.exp (-t) * heatKernel (1 / 2) 0 t) ≠ 0 := by
  rw [integral_Ioi_exp_neg_heatKernel_half_zero]
  positivity

end PaperLib.Lattice

namespace PaperLib.Real

open _root_.Real

/-- Boundary non-integrability sharpness witness for
`PaperLib.Real.integrableOn_exp_neg_mul_besselI_int`:
for `0 ≤ a`, `t ↦ exp (-a * t) * besselI 0 (a * t)` is not integrable on `(0, ∞)`. -/
theorem not_integrableOn_exp_neg_mul_besselI_zero {a : ℝ} (ha : 0 ≤ a) :
    ¬ IntegrableOn (fun t : ℝ ↦ exp (-a * t) * besselI (0 : ℝ) (a * t)) (Ioi 0) := by
  intro hint
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp at hint
  set M : ℝ := ∫ t in Ioi (0 : ℝ), exp (-a * t) * besselI (0 : ℝ) (a * t)
  set K : ℝ := max M 1
  have hK : 1 ≤ K := le_max_right _ _
  have hMK : M ≤ K := le_max_left _ _
  set δ : ℝ := 1 / (4 * (2 * a + 1) * (2 * K) ^ 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 := by
    dsimp [δ]
    rw [div_le_one (by positivity)]
    nlinarith
  have hmono :
      ∫ t in Ioi (0 : ℝ), exp (-(a + δ) * t) * besselI (0 : ℝ) (a * t) ≤ M := by
    refine setIntegral_mono_on
      (by simpa using
        integrableOn_exp_neg_mul_besselI_int ha_pos.le (lt_add_of_pos_right a hδ_pos) 0)
      hint measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hexp_le : exp (-(a + δ) * t) ≤ exp (-a * t) :=
      exp_le_exp.mpr (by nlinarith)
    have hb_nn : 0 ≤ besselI (0 : ℝ) (a * t) := by
      simpa using besselI_nat_nonneg 0 (mul_nonneg ha_pos.le ht.le)
    exact mul_le_mul_of_nonneg_right hexp_le hb_nn
  have heval :
      ∫ t in Ioi (0 : ℝ), exp (-(a + δ) * t) * besselI (0 : ℝ) (a * t) =
        1 / √((a + δ) ^ 2 - a ^ 2) := by
    simpa using integral_Ioi_exp_neg_mul_besselI_int ha_pos (lt_add_of_pos_right a hδ_pos) 0
  have hrad_le : (a + δ) ^ 2 - a ^ 2 ≤ 1 / (2 * K) ^ 2 := by
    have h1 : (a + δ) ^ 2 - a ^ 2 = δ * (2 * a + δ) := by ring
    have h2 : δ * (2 * a + δ) ≤ δ * (2 * a + 1) := by
      gcongr
    have h3 : δ * (2 * a + 1) ≤ 1 / (2 * K) ^ 2 := by
      dsimp [δ]
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos (by positivity : 0 < 2 * K)]
    linarith [h1]
  have hsqrt_le : √((a + δ) ^ 2 - a ^ 2) ≤ 1 / (2 * K) := by
    calc √((a + δ) ^ 2 - a ^ 2) ≤ √(1 / (2 * K) ^ 2) := sqrt_le_sqrt hrad_le
      _ = 1 / (2 * K) := by rw [sqrt_div zero_le_one, sqrt_one, sqrt_sq (by positivity)]
  have hsqrt_pos : 0 < √((a + δ) ^ 2 - a ^ 2) :=
    sqrt_pos.mpr (by nlinarith)
  have hlower : 2 * K ≤ 1 / √((a + δ) ^ 2 - a ^ 2) := by
    rw [le_div_iff₀ hsqrt_pos]
    calc 2 * K * √((a + δ) ^ 2 - a ^ 2) ≤ 2 * K * (1 / (2 * K)) := by gcongr
      _ = 1 := by field_simp [(by positivity : 0 < 2 * K).ne']
  linarith

end PaperLib.Real

namespace PaperLib.Lattice

/-- Boundary non-integrability sharpness witness for
`PaperLib.Lattice.integrableOn_exp_neg_mul_heatKernel`:
for `0 ≤ a`, `t ↦ heatKernel a 0 t` is not integrable on `(0, ∞)`. -/
theorem not_integrableOn_heatKernel_zero {a : ℝ} (ha : 0 ≤ a) :
    ¬ IntegrableOn (fun t : ℝ ↦ heatKernel a 0 t) (Ioi 0) := by
  have h := Real.not_integrableOn_exp_neg_mul_besselI_zero (a := 2 * a) (by positivity)
  intro hint
  apply h
  refine hint.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [heatKernel_def, Int.cast_zero]
  congr 2
  ring

/-- Normalized boundary non-integrability sharpness witness at `a = 1 / 2`:
`t ↦ heatKernel (1 / 2) 0 t` is not integrable on `(0, ∞)`. -/
theorem not_integrableOn_heatKernel_half_zero :
    ¬ IntegrableOn (fun t : ℝ ↦ heatKernel (1 / 2) 0 t) (Ioi 0) :=
  not_integrableOn_heatKernel_zero (by norm_num)

end PaperLib.Lattice

end

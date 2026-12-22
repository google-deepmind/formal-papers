module

public import PaperLib.Probability.RandomMatrixUniversality.DysonAiryEdge
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Shifted-Contour Airy Integrals, Right-Tail Bounds, and Airy Fredholm Convergence

This module establishes the (under standard Lean axioms) analytic machinery for `Real.airyAi`,
`airyKernel`, and
the Airy Fredholm determinant expansion `airyFredholmSeries`:

1. **Shifted-contour integral representations**: for every `c > 0` and `u : ℝ`,
   `Real.airyAi u = (2π)⁻¹ Re ∫ exp(i((w + i c)³/3 + u(w + i c))) dw` and the differentiated
   identity for `deriv Real.airyAi u`, proved via differentiation under the integral sign,
   contour shift independence, ray rotation on `[0, π/6]`, Gamma reflection, and Airy ODE
   uniqueness.
2. **Exponential right-tail bounds and Airy kernel integral formulas**: explicit Gaussian-integral
   right-tail bounds for `Real.airyAi`, `deriv Real.airyAi`, and `(airyKernel x y).re`, the
   improper integral identity `K_{Ai}(x, y) = ∫_{t > 0} Ai(x + t) Ai(y + t) dt`, and the double
   contour integral representation of `K_{Ai}`.
3. **Hadamard inequality and Fredholm determinant theory**: row `ℓ²` and factored Hadamard
   determinant inequalities for real matrices, absolute summability and continuity of
   `airyFredholmSeries`, and the general kernel-to-Fredholm convergence transfer theorem
   `tendsto_fredholm_of_tendsto_kernel`.

## Main declarations

- `ProbabilityTheory.gueAiryContourInt`, `ProbabilityTheory.integrable_gueAiryContourInt`,
  `ProbabilityTheory.airyAi_eq_contourIntegral`,
  `ProbabilityTheory.ofReal_airyAi_eq_contourIntegral`,
  `ProbabilityTheory.deriv_airyAi_eq_contourIntegral`.
- `ProbabilityTheory.abs_airyAi_le_exp`, `ProbabilityTheory.abs_deriv_airyAi_le_exp`,
  `ProbabilityTheory.re_gueAiryKern_eq_int_Ioi`, `ProbabilityTheory.abs_re_airyKernel_le_exp`,
  `ProbabilityTheory.re_airyKernel_eq_doubleContourIntegral`.
- `ProbabilityTheory.abs_det_le_prod_row_l2`, `ProbabilityTheory.abs_det_le_of_entry_le_mul`,
  `ProbabilityTheory.abs_det_kernel_le_exp`, `ProbabilityTheory.airyFredholmSeries`,
  `ProbabilityTheory.summable_airyFredholmSeries`,
  `ProbabilityTheory.continuous_airyFredholmSeries`,
  `ProbabilityTheory.tendsto_fredholm_of_tendsto_kernel`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Matrix Nat Topology

namespace ProbabilityTheory

/-! ### Elementary Gaussian, exponential, and real-calculus helpers -/

private lemma hasDerivAt_re_of_complex {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ ↦ (f t).re) f'.re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h

private lemma eq_on_Icc_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b)) (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f 0 x) :
    f a = f b := by
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc a b)) := fun x hx ↦ by
    rw [interior_Icc] at hx; exact (hderiv x hx).differentiableAt.differentiableWithinAt
  have hzero (x : ℝ) (hx : x ∈ interior (Set.Icc a b)) : deriv f x = 0 := by
    rw [interior_Icc] at hx; exact (hderiv x hx).deriv
  exact le_antisymm
    ((monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff fun x hx ↦ by rw [hzero x hx])
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
    ((antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont hdiff fun x hx ↦ by rw [hzero x hx])
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)

private lemma add_pow_le_two_pow_mul_add {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (k : ℕ) :
    (u + v) ^ k ≤ (2 : ℝ) ^ k * (u ^ k + v ^ k) := by
  have h1 : u + v ≤ 2 * max u v := by linarith [le_max_left u v, le_max_right u v]
  have h2 : (max u v) ^ k ≤ u ^ k + v ^ k := by
    rcases le_total u v with huv | hvu
    · rw [max_eq_right huv]; linarith [pow_nonneg hu k]
    · rw [max_eq_left hvu]; linarith [pow_nonneg hv k]
  calc
    (u + v) ^ k ≤ (2 * max u v) ^ k := pow_le_pow_left₀ (by linarith) h1 k
    _ = 2 ^ k * (max u v) ^ k := mul_pow 2 (max u v) k
    _ ≤ 2 ^ k * (u ^ k + v ^ k) := mul_le_mul_of_nonneg_left h2 (by positivity)

private lemma integrable_pow_abs_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ k * Real.exp (-b * x ^ 2)) volume := by
  refine (integrable_rpow_mul_exp_neg_mul_sq hb
    (by linarith [Nat.cast_nonneg (α := ℝ) k] : (-1 : ℝ) < k)).norm.mono' ?_
    (Eventually.of_forall fun x ↦ by
      simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.rpow_natCast])
  exact ((continuous_abs.pow k).mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable

private lemma integrable_add_abs_pow_mul_exp_neg_mul_sq {b a : ℝ} (hb : 0 < b) (ha : 0 ≤ a)
    (k : ℕ) : Integrable (fun x : ℝ ↦ (|x| + a) ^ k * Real.exp (-b * x ^ 2)) volume := by
  refine (((integrable_pow_abs_mul_exp_neg_mul_sq hb k).add
    ((integrable_exp_neg_mul_sq hb).const_mul (a ^ k))).const_mul ((2 : ℝ) ^ k)).mono' ?_
    (Eventually.of_forall fun x ↦ ?_)
  · exact (((continuous_abs.add continuous_const).pow k).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right
      (add_pow_le_two_pow_mul_add (abs_nonneg x) ha k) (Real.exp_pos (-b * x ^ 2)).le
    simpa [Pi.add_def, mul_add, add_mul, mul_assoc] using hmul

private lemma integral_abs_mul_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    ∫ w : ℝ, |w| * Real.exp (-c * w ^ 2) = c⁻¹ := by
  have heq : (fun w : ℝ ↦ |w| * Real.exp (-c * w ^ 2)) =
      fun w : ℝ ↦ |w| * Real.exp (-c * |w| ^ 2) := funext fun w ↦ by rw [sq_abs]
  rw [heq, integral_comp_abs (f := fun r : ℝ ↦ r * Real.exp (-c * r ^ 2))]
  have hderiv (w : ℝ) : HasDerivAt (fun x : ℝ ↦ -(2 * c)⁻¹ * Real.exp (-c * x ^ 2))
      (w * Real.exp (-c * w ^ 2)) w := by
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-c * x ^ 2))
        (Real.exp (-c * w ^ 2) * (-c * (2 * w))) w := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_exp (-c * w ^ 2)).comp w ((hasDerivAt_pow 2 w).const_mul (-c))
    exact (hexp.const_mul (-(2 * c)⁻¹)).congr_deriv (by field_simp [hc.ne'])
  have hint_pos : IntegrableOn (fun w : ℝ ↦ w * Real.exp (-c * w ^ 2)) (Set.Ioi 0) volume := by
    have hint := integrable_pow_abs_mul_exp_neg_mul_sq hc 1
    simp only [pow_one] at hint
    exact hint.integrableOn.congr_fun
      (fun w hw ↦ by dsimp only; rw [abs_of_pos (mem_Ioi.mp hw)]) measurableSet_Ioi
  have htend : Tendsto (fun x : ℝ ↦ -(2 * c)⁻¹ * Real.exp (-c * x ^ 2)) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0) (fun w _ ↦ hderiv w) hint_pos
      ((integrable_exp_neg_mul_sq hc).const_mul (-(2 * c)⁻¹)).integrableOn
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun w _ ↦ hderiv w) hint_pos htend
  simp only [zero_pow two_ne_zero, mul_zero, Real.exp_zero, mul_one, zero_sub, neg_neg] at hftc
  rw [hftc]; field_simp [hc.ne']

/-! ### Shifted-contour Airy integral and identification with `Real.airyAi` -/

/-- Shifted-contour integrand for the Airy function along the horizontal line `z = w + i c`:
`exp(i ((w + i c)³ / 3 + u (w + i c)))`. -/
def gueAiryContourInt (c u w : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((w : ℂ) + (c : ℂ) * Complex.I) ^ 3 / 3 +
    (u : ℂ) * ((w : ℂ) + (c : ℂ) * Complex.I)))

/-- Definitional unfolding of `gueAiryContourInt`. -/
theorem gueAiryContourInt_def (c u w : ℝ) :
    gueAiryContourInt c u w =
      Complex.exp (Complex.I * (((w : ℂ) + (c : ℂ) * Complex.I) ^ 3 / 3 +
        (u : ℂ) * ((w : ℂ) + (c : ℂ) * Complex.I))) := (rfl)

private lemma airyContourExponent_eq (c u w : ℝ) :
    Complex.I * (((w : ℂ) + (c : ℂ) * Complex.I) ^ 3 / 3 +
        (u : ℂ) * ((w : ℂ) + (c : ℂ) * Complex.I)) =
      ((-c * w ^ 2 + c ^ 3 / 3 - c * u : ℝ) : ℂ) +
        ((w ^ 3 / 3 + (u - c ^ 2) * w : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [pow_three, sq] <;> ring

private lemma norm_airyContourIntegrand (c u w : ℝ) :
    ‖gueAiryContourInt c u w‖ = Real.exp (c ^ 3 / 3 - c * u) * Real.exp (-c * w ^ 2) := by
  rw [gueAiryContourInt_def, Complex.norm_exp, airyContourExponent_eq]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, ← Real.exp_add]
  congr 1; ring

private lemma airyContourIntegrand_neg (c u w : ℝ) :
    gueAiryContourInt c u (-w) = starRingEnd ℂ (gueAiryContourInt c u w) := by
  rw [gueAiryContourInt_def, gueAiryContourInt_def, ← Complex.exp_conj,
    airyContourExponent_eq, airyContourExponent_eq]
  congr 1; simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  apply Complex.ext
  · simp [pow_three, sq]
  · simp [pow_three, sq]; ring

private def airyContourDerivIntegrand (k : ℕ) (c u w : ℝ) : ℂ :=
  (Complex.I * ((w : ℂ) + (c : ℂ) * Complex.I)) ^ k * gueAiryContourInt c u w

private lemma norm_airyContourDerivIntegrand_le (k : ℕ) {c : ℝ} (hc : 0 ≤ c) (u w : ℝ) :
    ‖airyContourDerivIntegrand k c u w‖ ≤
      Real.exp (c ^ 3 / 3 - c * u) * ((|w| + c) ^ k * Real.exp (-c * w ^ 2)) := by
  rw [airyContourDerivIntegrand, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul,
    norm_airyContourIntegrand]
  have hz : ‖(w : ℂ) + (c : ℂ) * Complex.I‖ ≤ |w| + c :=
    (norm_add_le _ _).trans_eq (by simp [Complex.norm_real, abs_of_nonneg hc])
  have hmul := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz k)
    (by positivity : 0 ≤ Real.exp (c ^ 3 / 3 - c * u) * Real.exp (-c * w ^ 2))
  linarith

private lemma integrable_airyContourDerivIntegrand (k : ℕ) {c : ℝ} (hc : 0 < c) (u : ℝ) :
    Integrable (airyContourDerivIntegrand k c u) volume := by
  refine ((integrable_add_abs_pow_mul_exp_neg_mul_sq hc hc.le k).const_mul
    (Real.exp (c ^ 3 / 3 - c * u))).mono' ?_
    (Eventually.of_forall fun w ↦ norm_airyContourDerivIntegrand_le k hc.le u w)
  refine Continuous.aestronglyMeasurable ?_
  unfold airyContourDerivIntegrand gueAiryContourInt; fun_prop

/-- For every `c > 0` and `u : ℝ`, the shifted-contour Airy integrand is Lebesgue integrable. -/
theorem integrable_gueAiryContourInt {c : ℝ} (hc : 0 < c) (u : ℝ) :
    Integrable (gueAiryContourInt c u) volume := by
  convert integrable_airyContourDerivIntegrand 0 hc u using 1
  ext w; simp [airyContourDerivIntegrand]

private lemma airyContourDerivIntegrand_neg (k : ℕ) (c u w : ℝ) :
    airyContourDerivIntegrand k c u (-w) = starRingEnd ℂ (airyContourDerivIntegrand k c u w) := by
  rw [airyContourDerivIntegrand, airyContourDerivIntegrand, airyContourIntegrand_neg,
    map_mul, map_pow]
  congr 2; apply Complex.ext <;> simp

private lemma integral_airyContourDerivIntegrand_im (k : ℕ) (c u : ℝ) :
    (∫ w : ℝ, airyContourDerivIntegrand k c u w).im = 0 := by
  have hconj : starRingEnd ℂ (∫ w : ℝ, airyContourDerivIntegrand k c u w) =
      ∫ w : ℝ, airyContourDerivIntegrand k c u w := by
    calc
      starRingEnd ℂ (∫ w : ℝ, airyContourDerivIntegrand k c u w)
        = ∫ w : ℝ, starRingEnd ℂ (airyContourDerivIntegrand k c u w) := integral_conj.symm
      _ = ∫ w : ℝ, airyContourDerivIntegrand k c u (-w) := by
          simp_rw [← airyContourDerivIntegrand_neg]
      _ = ∫ w : ℝ, airyContourDerivIntegrand k c u w := integral_neg_eq_self _ _
  exact Complex.conj_eq_iff_im.mp hconj

private lemma hasDerivAt_integral_airyContourDerivIntegrand (k : ℕ) {c : ℝ} (hc : 0 < c) (u : ℝ) :
    HasDerivAt (fun u' : ℝ ↦ ∫ w : ℝ, airyContourDerivIntegrand k c u' w)
      (∫ w : ℝ, airyContourDerivIntegrand (k + 1) c u w) u := by
  have hmeas (m : ℕ) (u' : ℝ) : AEStronglyMeasurable (airyContourDerivIntegrand m c u') volume := by
    refine Continuous.aestronglyMeasurable ?_
    unfold airyContourDerivIntegrand gueAiryContourInt; fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds u zero_lt_one)
    (Eventually.of_forall (hmeas k)) (integrable_airyContourDerivIntegrand k hc u)
    (hmeas (k + 1) u) (Eventually.of_forall fun w u' hu' ↦ ?_)
    ((integrable_add_abs_pow_mul_exp_neg_mul_sq hc hc.le (k + 1)).const_mul
      (Real.exp (c ^ 3 / 3 + c * (|u| + 1))))
    (Eventually.of_forall fun w u' _ ↦ ?_)).2
  · have h1 := (abs_lt.mp (by simpa [Real.dist_eq] using Metric.mem_ball.mp hu')).1
    have hu'_le : c ^ 3 / 3 - c * u' ≤ c ^ 3 / 3 + c * (|u| + 1) := by nlinarith [neg_abs_le u]
    exact (norm_airyContourDerivIntegrand_le (k + 1) hc.le u' w).trans (by gcongr)
  · set z : ℂ := (w : ℂ) + (c : ℂ) * Complex.I
    have hlin : HasDerivAt (fun x : ℝ ↦ Complex.I * (z ^ 3 / 3 + (x : ℂ) * z)) (Complex.I * z) u' :=
      by simpa using (((hasDerivAt_id u').ofReal_comp.mul_const z).const_add _).const_mul Complex.I
    have hexp : HasDerivAt (fun x : ℝ ↦ gueAiryContourInt c x w)
        (Complex.I * z * gueAiryContourInt c u' w) u' := by
      simpa [gueAiryContourInt, z, Function.comp_def, mul_comm] using
        (Complex.hasDerivAt_exp _).comp u' hlin
    exact (hexp.const_mul ((Complex.I * z) ^ k)).congr_deriv (by
      simp [airyContourDerivIntegrand, z, pow_succ]; ring)

private lemma integral_airyContourDerivIntegrand_two_eq {c : ℝ} (hc : 0 < c) (u : ℝ) :
    ∫ w : ℝ, airyContourDerivIntegrand 2 c u w = (u : ℂ) * ∫ w : ℝ, gueAiryContourInt c u w := by
  have hderiv (w : ℝ) :
      HasDerivAt (fun w' : ℝ ↦ Complex.I * gueAiryContourInt c u w')
        (airyContourDerivIntegrand 2 c u w - (u : ℂ) * gueAiryContourInt c u w) w := by
    have hz : HasDerivAt (fun w' : ℝ ↦ (w' : ℂ) + (c : ℂ) * Complex.I) 1 w := by
      simpa using (hasDerivAt_id w).ofReal_comp.add_const ((c : ℂ) * Complex.I)
    have h3 : HasDerivAt (fun w' : ℝ ↦ ((w' : ℂ) + (c : ℂ) * Complex.I) ^ 3 / 3)
        (((w : ℂ) + (c : ℂ) * Complex.I) ^ 2) w := by
      simpa [Function.comp_def] using
        (((hasDerivAt_pow 3 _).comp w hz).div_const (3 : ℂ)).congr_deriv (by ring)
    have hpoly := (h3.add (by simpa using hz.const_mul (u : ℂ))).const_mul Complex.I
    have hexp : HasDerivAt (fun w' : ℝ ↦ gueAiryContourInt c u w')
        (gueAiryContourInt c u w *
          (Complex.I * (((w : ℂ) + (c : ℂ) * Complex.I) ^ 2 + u))) w := by
      simpa [gueAiryContourInt, Function.comp_def] using (Complex.hasDerivAt_exp _).comp w hpoly
    refine (hexp.const_mul Complex.I).congr_deriv ?_
    unfold airyContourDerivIntegrand
    linear_combination ((u : ℂ) * gueAiryContourInt c u w) * Complex.I_sq
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv
    ((integrable_airyContourDerivIntegrand 2 hc u).sub
      ((integrable_gueAiryContourInt hc u).const_mul (u : ℂ)))
    ((integrable_gueAiryContourInt hc u).const_mul Complex.I)
  rw [integral_sub (integrable_airyContourDerivIntegrand 2 hc u)
    ((integrable_gueAiryContourInt hc u).const_mul (u : ℂ)), integral_const_mul] at hzero
  exact sub_eq_zero.mp hzero

private lemma airyContour_real_ode {c : ℝ} (hc : 0 < c) :
    let F : ℝ → ℝ := fun u ↦ (2 * Real.pi)⁻¹ * (∫ w : ℝ, gueAiryContourInt c u w).re
    let F' : ℝ → ℝ := fun u ↦ (2 * Real.pi)⁻¹ * (∫ w : ℝ, airyContourDerivIntegrand 1 c u w).re
    (∀ u : ℝ, HasDerivAt F (F' u) u) ∧ (∀ u : ℝ, HasDerivAt F' (u * F u) u) := by
  intro F F'
  refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
  · simpa [F, F', airyContourDerivIntegrand] using
      (hasDerivAt_re_of_complex (hasDerivAt_integral_airyContourDerivIntegrand 0 hc u)).const_mul
        (2 * Real.pi)⁻¹
  · refine ((hasDerivAt_re_of_complex
      (hasDerivAt_integral_airyContourDerivIntegrand 1 hc u)).const_mul (2 * Real.pi)⁻¹).congr_deriv
      ?_
    rw [integral_airyContourDerivIntegrand_two_eq hc u, Complex.re_ofReal_mul]
    dsimp only [F]; ring

/-! ### Core holomorphic derivative, `c`-independence, and ray rotation at `u = 0` -/

private def airyCore (k : ℕ) (z : ℂ) : ℂ :=
  (Complex.I * z) ^ k * Complex.exp (Complex.I * (z ^ 3 / 3))

private def airyCoreDeriv (k : ℕ) (z : ℂ) : ℂ :=
  (k : ℂ) * Complex.I * (Complex.I * z) ^ (k - 1) * Complex.exp (Complex.I * (z ^ 3 / 3)) +
    (Complex.I * z) ^ k * (Complex.I * z ^ 2 * Complex.exp (Complex.I * (z ^ 3 / 3)))

private lemma hasDerivAt_airyCore (k : ℕ) (z : ℂ) :
    HasDerivAt (airyCore k) (airyCoreDeriv k z) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ (Complex.I * w) ^ k)
      ((k : ℂ) * (Complex.I * z) ^ (k - 1) * Complex.I) z := by
    simpa [Function.comp_def] using
      (hasDerivAt_pow k (Complex.I * z)).comp z ((hasDerivAt_id z).const_mul Complex.I)
  have h3 : HasDerivAt (fun w : ℂ ↦ Complex.I * (w ^ 3 / 3)) (Complex.I * z ^ 2) z :=
    (((hasDerivAt_pow 3 z).div_const 3).const_mul Complex.I).congr_deriv (by ring)
  have h2 : HasDerivAt (fun w : ℂ ↦ Complex.exp (Complex.I * (w ^ 3 / 3)))
      (Complex.I * z ^ 2 * Complex.exp (Complex.I * (z ^ 3 / 3))) z := by
    simpa [Function.comp_def, mul_comm] using (Complex.hasDerivAt_exp _).comp z h3
  exact (h1.mul h2).congr_deriv (by dsimp only [airyCoreDeriv]; ring)

private lemma norm_airyCoreDeriv_le (k : ℕ) {z : ℂ} {R E : ℝ} (hz : ‖z‖ ≤ R)
    (hE : ‖Complex.exp (Complex.I * (z ^ 3 / 3))‖ ≤ E) :
    ‖airyCoreDeriv k z‖ ≤ ((k : ℝ) * R ^ (k - 1) + R ^ (k + 2)) * E := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hz
  have hE0 : 0 ≤ E := (norm_nonneg _).trans hE
  have h1 : ‖(k : ℂ) * Complex.I * (Complex.I * z) ^ (k - 1) *
      Complex.exp (Complex.I * (z ^ 3 / 3))‖ ≤ (k : ℝ) * R ^ (k - 1) * E := by
    simp only [norm_mul, norm_pow, Complex.norm_I, Complex.norm_natCast, mul_one, one_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _)
      (Nat.cast_nonneg k)) hE (norm_nonneg _) (by positivity)
  have h2 : ‖(Complex.I * z) ^ k * (Complex.I * z ^ 2 * Complex.exp (Complex.I * (z ^ 3 / 3)))‖ ≤
      R ^ (k + 2) * E := by
    simp only [norm_mul, norm_pow, Complex.norm_I, one_mul]
    rw [← mul_assoc, ← pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _) hE (norm_nonneg _) (by positivity)
  have htri := (norm_add_le _ _).trans (add_le_add h1 h2)
  dsimp only [airyCoreDeriv]; linarith

private lemma integral_airyContour_zero_c_eq (k : ℕ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∫ w : ℝ, airyContourDerivIntegrand k c₁ 0 w = ∫ w : ℝ, airyContourDerivIntegrand k c₂ 0 w := by
  let I : ℝ → ℂ := fun c ↦ ∫ w : ℝ, airyContourDerivIntegrand k c 0 w
  have hcore (c w : ℝ) : airyContourDerivIntegrand k c 0 w = airyCore k ((w : ℂ) + c * Complex.I) :=
    by simp [airyContourDerivIntegrand, gueAiryContourInt, airyCore]
  have hderiv_zero (c : ℝ) (hc : 0 < c) : HasDerivAt I 0 c := by
    let F' : ℝ → ℝ → ℂ := fun c' w ↦ Complex.I * airyCoreDeriv k ((w : ℂ) + c' * Complex.I)
    let bnd : ℝ → ℝ := fun w ↦ Real.exp ((2 * c) ^ 3 / 3) *
      (((k : ℝ) * (|w| + 2 * c) ^ (k - 1) + (|w| + 2 * c) ^ (k + 2)) *
        Real.exp (-(c / 2) * w ^ 2))
    have hbnd_int : Integrable bnd volume := by
      have h1 := (integrable_add_abs_pow_mul_exp_neg_mul_sq (by linarith : 0 < c / 2)
        (by linarith : 0 ≤ 2 * c) (k - 1)).const_mul (k : ℝ)
      have h2 := integrable_add_abs_pow_mul_exp_neg_mul_sq (by linarith : 0 < c / 2)
        (by linarith : 0 ≤ 2 * c) (k + 2)
      exact (show Integrable (fun w : ℝ ↦ ((k : ℝ) * (|w| + 2 * c) ^ (k - 1) +
        (|w| + 2 * c) ^ (k + 2)) * Real.exp (-(c / 2) * w ^ 2)) volume by
          simpa [Pi.add_def, add_mul, mul_assoc] using h1.add h2).const_mul _
    have h_bound : ∀ᵐ w ∂volume, ∀ c' ∈ Set.Ioo (c / 2) (2 * c), ‖F' c' w‖ ≤ bnd w := by
      refine Eventually.of_forall fun w c' hc' ↦ ?_
      have hc'0 : 0 ≤ c' := by linarith [hc'.1]
      have hz : ‖(w : ℂ) + (c' : ℂ) * Complex.I‖ ≤ |w| + 2 * c :=
        (norm_add_le _ _).trans (by simp [Complex.norm_real, abs_of_nonneg hc'0]; linarith [hc'.2])
      have hexp : ‖Complex.exp (Complex.I * (((w : ℂ) + (c' : ℂ) * Complex.I) ^ 3 / 3))‖ ≤
          Real.exp ((2 * c) ^ 3 / 3) * Real.exp (-(c / 2) * w ^ 2) := by
        have hn : ‖Complex.exp (Complex.I * (((w : ℂ) + (c' : ℂ) * Complex.I) ^ 3 / 3))‖ =
            Real.exp (c' ^ 3 / 3) * Real.exp (-c' * w ^ 2) := by
          simpa [gueAiryContourInt] using norm_airyContourIntegrand c' 0 w
        rw [hn]
        exact mul_le_mul (Real.exp_le_exp.mpr (by
          have := pow_le_pow_left₀ hc'0 hc'.2.le 3; linarith))
          (Real.exp_le_exp.mpr (by nlinarith [hc'.1, sq_nonneg w])) (by positivity) (by positivity)
      have hd := norm_airyCoreDeriv_le k hz hexp
      dsimp only [F', bnd]; rw [norm_mul, Complex.norm_I, one_mul]; linarith
    have hdiff (w c' : ℝ) : HasDerivAt (fun x : ℝ ↦ airyContourDerivIntegrand k x 0 w)
        (F' c' w) c' := by
      have hz : HasDerivAt (fun x : ℝ ↦ (w : ℂ) + (x : ℂ) * Complex.I) Complex.I c' := by
        simpa using ((hasDerivAt_id c').ofReal_comp.mul_const Complex.I).const_add (w : ℂ)
      simpa [hcore, Function.comp_def, F', mul_comm] using
        (hasDerivAt_airyCore k ((w : ℂ) + (c' : ℂ) * Complex.I)).comp c' hz
    obtain ⟨hF'_int, hI_d⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun c' w ↦ airyContourDerivIntegrand k c' 0 w) (x₀ := c)
      (Ioo_mem_nhds (by linarith : c / 2 < c) (by linarith : c < 2 * c))
      (Eventually.of_forall fun c' ↦ by
        refine Continuous.aestronglyMeasurable ?_
        unfold airyContourDerivIntegrand gueAiryContourInt; fun_prop)
      (integrable_airyContourDerivIntegrand k hc 0)
      (by refine Continuous.aestronglyMeasurable ?_
          dsimp only [F']; unfold airyCoreDeriv; fun_prop)
      h_bound hbnd_int (Eventually.of_forall fun w c' _ ↦ hdiff w c')
    have hw_deriv (w : ℝ) : HasDerivAt (fun w' : ℝ ↦ Complex.I * airyContourDerivIntegrand k c 0 w')
        (F' c w) w := by
      have hz : HasDerivAt (fun w' : ℝ ↦ (w' : ℂ) + (c : ℂ) * Complex.I) 1 w := by
        simpa using (hasDerivAt_id w).ofReal_comp.add_const ((c : ℂ) * Complex.I)
      simpa [hcore, Function.comp_def, F'] using
        ((hasDerivAt_airyCore k ((w : ℂ) + (c : ℂ) * Complex.I)).comp w hz).const_mul Complex.I
    exact hI_d.congr_deriv (integral_eq_zero_of_hasDerivAt_of_integrable hw_deriv hF'_int
      ((integrable_airyContourDerivIntegrand k hc 0).const_mul Complex.I))
  have hseg {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : (I a).re = (I b).re :=
    eq_on_Icc_of_hasDerivAt_zero hab
      (fun c hc' ↦ (hasDerivAt_re_of_complex
        (hderiv_zero c (lt_of_lt_of_le ha hc'.1))).continuousAt.continuousWithinAt)
      (fun c hc' ↦ by simpa using hasDerivAt_re_of_complex (hderiv_zero c (lt_trans ha hc'.1)))
  have hre : (I c₁).re = (I c₂).re := by
    rcases le_total c₁ c₂ with hle | hle
    · exact hseg hc₁ hle
    · exact (hseg hc₂ hle).symm
  exact Complex.ext hre (by simp [integral_airyContourDerivIntegrand_im])

private def airyRayIntegrand (k : ℕ) (c θ r : ℝ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I) * airyCore k ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) +
    (c : ℂ) * Complex.I)

private lemma airyRayExponent_re (c θ r : ℝ) :
    (Complex.I * (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) +
        (c : ℂ) * Complex.I) ^ 3 / 3)).re =
      -r ^ 3 * Real.sin (3 * θ) / 3 - c * r ^ 2 * Real.cos (2 * θ) +
        c ^ 2 * r * Real.sin θ + c ^ 3 / 3 := by
  have hpow (n : ℕ) : Complex.exp ((θ : ℂ) * Complex.I) ^ n =
      (Real.cos (n * θ) : ℂ) + (Real.sin (n * θ) : ℂ) * Complex.I := by
    rw [← Complex.exp_natCast_mul, show (n : ℂ) * ((θ : ℂ) * Complex.I) =
      ((n * θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I]
  set e := Complex.exp ((θ : ℂ) * Complex.I)
  have hsplit : Complex.I * (((r : ℂ) * e + (c : ℂ) * Complex.I) ^ 3 / 3) =
      Complex.I * (((r ^ 3 / 3 : ℝ) : ℂ) * e ^ 3) - ((c * r ^ 2 : ℝ) : ℂ) * e ^ 2 -
        Complex.I * ((c ^ 2 * r : ℝ) : ℂ) * e + ((c ^ 3 / 3 : ℝ) : ℂ) := by
    push_cast
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
    have hI4 : Complex.I ^ 4 = 1 := by rw [pow_succ, hI3]; linear_combination -hI2
    linear_combination ((r : ℂ) ^ 2 * e ^ 2 * (c : ℂ)) * hI2 +
      ((r : ℂ) * e * (c : ℂ) ^ 2) * hI3 + ((c : ℂ) ^ 3 / 3) * hI4
  rw [hsplit]
  have h1 := hpow 1; simp only [Nat.cast_one, one_mul, pow_one] at h1
  have h2 := hpow 2; simp only [Nat.cast_ofNat] at h2
  have h3 := hpow 3; simp only [Nat.cast_ofNat] at h3
  rw [h3, h2, h1]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.add_im, Complex.mul_im]
  ring

private lemma airyRayExponent_re_le {c θ r : ℝ} (hc : 0 < c) (hθ : θ ∈ Set.Icc 0 (Real.pi / 6))
    (hr : 0 ≤ r) :
    (Complex.I * (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) +
        (c : ℂ) * Complex.I) ^ 3 / 3)).re ≤ -(c / 4) * r ^ 2 + 4 * c ^ 3 / 3 := by
  rw [airyRayExponent_re]
  have hsin3 : 0 ≤ Real.sin (3 * θ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  have hcos2 : (1 / 2 : ℝ) ≤ Real.cos (2 * θ) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hθ.1])
      (by linarith [Real.pi_pos]) (by linarith [hθ.2])
  have h1 : -r ^ 3 * Real.sin (3 * θ) / 3 ≤ 0 := by nlinarith [pow_nonneg hr 3]
  have h2 : -c * r ^ 2 * Real.cos (2 * θ) ≤ -(c / 2) * r ^ 2 := by
    nlinarith [mul_nonneg hc.le (sq_nonneg r)]
  have h3 : c ^ 2 * r * Real.sin θ ≤ c ^ 2 * r := by
    nlinarith [Real.sin_le_one θ, mul_nonneg (sq_nonneg c) hr]
  nlinarith [show 0 ≤ (c / 4) * (r - 2 * c) ^ 2 by positivity]

private lemma norm_airyRayIntegrand_le (k : ℕ) {c θ r : ℝ} (hc : 0 < c)
    (hθ : θ ∈ Set.Icc 0 (Real.pi / 6)) (hr : 0 ≤ r) :
    ‖airyRayIntegrand k c θ r‖ ≤
      Real.exp (4 * c ^ 3 / 3) * ((|r| + c) ^ k * Real.exp (-(c / 4) * r ^ 2)) := by
  rw [airyRayIntegrand, airyCore, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
  have hz : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + (c : ℂ) * Complex.I‖ ≤ |r| + c :=
    (norm_add_le _ _).trans_eq (by
      simp [Complex.norm_exp_ofReal_mul_I, Complex.norm_real, abs_of_nonneg hc.le])
  have hexp : Real.exp (Complex.I * (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) +
        (c : ℂ) * Complex.I) ^ 3 / 3)).re ≤
      Real.exp (4 * c ^ 3 / 3) * Real.exp (-(c / 4) * r ^ 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [airyRayExponent_re_le hc hθ hr])
  have hmul := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz k) hexp
    (by positivity) (by positivity)
  linarith

private lemma airyRayIntegrand_deriv_θ_and_r (k : ℕ) (c θ r : ℝ) :
    let e := Complex.exp ((θ : ℂ) * Complex.I)
    let z := (r : ℂ) * e + (c : ℂ) * Complex.I
    let D := Complex.I * e * airyCore k z + Complex.I * (r : ℂ) * e ^ 2 * airyCoreDeriv k z
    HasDerivAt (fun θ' : ℝ ↦ airyRayIntegrand k c θ' r) D θ ∧
      HasDerivAt (fun r' : ℝ ↦ Complex.I * (r' : ℂ) * airyRayIntegrand k c θ r') D r := by
  intro e z D
  constructor
  · have he : HasDerivAt (fun θ' : ℝ ↦ Complex.exp ((θ' : ℂ) * Complex.I)) (e * Complex.I) θ := by
      simpa [e, Function.comp_def] using
        (Complex.hasDerivAt_exp ((θ : ℂ) * Complex.I)).comp θ
          ((hasDerivAt_id θ).ofReal_comp.mul_const Complex.I)
    have hz := (he.const_mul (r : ℂ)).add_const ((c : ℂ) * Complex.I)
    refine ((he.mul ((hasDerivAt_airyCore k z).comp θ hz)).congr_of_eventuallyEq
      (Eventually.of_forall fun θ' ↦ by simp [airyRayIntegrand])).congr_deriv ?_
    dsimp only [D, Function.comp_apply]; ring
  · have hz : HasDerivAt (fun r' : ℝ ↦ (r' : ℂ) * e + (c : ℂ) * Complex.I) e r := by
      simpa using ((hasDerivAt_id r).ofReal_comp.mul_const e).add_const ((c : ℂ) * Complex.I)
    have hlin : HasDerivAt (fun r' : ℝ ↦ Complex.I * (r' : ℂ) * e) (Complex.I * e) r := by
      simpa using (((hasDerivAt_id r).ofReal_comp.const_mul Complex.I).mul_const e)
    refine ((hlin.mul ((hasDerivAt_airyCore k z).comp r hz)).congr_of_eventuallyEq
      (Eventually.of_forall fun r' ↦ by simp [airyRayIntegrand]; ring)).congr_deriv ?_
    dsimp only [D, Function.comp_apply]; ring

private lemma integral_airyRayIntegrand_re_eq_pi_div_six (k : ℕ) {c : ℝ} (hc : 0 < c) :
    (∫ r in Set.Ioi (0 : ℝ), airyRayIntegrand k c 0 r).re =
      (∫ r in Set.Ioi (0 : ℝ), airyRayIntegrand k c (Real.pi / 6) r).re := by
  let J : ℝ → ℂ := fun θ ↦ ∫ r in Set.Ioi (0 : ℝ), airyRayIntegrand k c θ r
  have hc4 : 0 < c / 4 := by linarith
  have hdom_k : IntegrableOn (fun r : ℝ ↦ Real.exp (4 * c ^ 3 / 3) *
      ((|r| + c) ^ k * Real.exp (-(c / 4) * r ^ 2))) (Set.Ioi 0) volume :=
    ((integrable_add_abs_pow_mul_exp_neg_mul_sq hc4 hc.le k).const_mul _).integrableOn
  have hJ_cont : ContinuousOn (fun θ ↦ (J θ).re) (Set.Icc 0 (Real.pi / 6)) :=
    Complex.continuous_re.comp_continuousOn <| continuousOn_of_dominated
      (fun θ _ ↦ by
        refine Continuous.aestronglyMeasurable ?_; unfold airyRayIntegrand airyCore; fun_prop)
      (fun θ hθ ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        exact norm_airyRayIntegrand_le k hc hθ (le_of_lt hr))
      hdom_k
      (Eventually.of_forall fun r ↦ Continuous.continuousOn (by
        unfold airyRayIntegrand airyCore; fun_prop))
  have hJ_deriv : ∀ θ ∈ Set.Ioo 0 (Real.pi / 6), HasDerivAt (fun θ' ↦ (J θ').re) 0 θ := by
    intro θ hθ
    let F' : ℝ → ℝ → ℂ := fun θ' r ↦
      let e := Complex.exp ((θ' : ℂ) * Complex.I)
      let z := (r : ℂ) * e + (c : ℂ) * Complex.I
      Complex.I * e * airyCore k z + Complex.I * (r : ℂ) * e ^ 2 * airyCoreDeriv k z
    let bnd : ℝ → ℝ := fun r ↦ Real.exp (4 * c ^ 3 / 3) *
      ((((k : ℝ) + 1) * (|r| + c) ^ k + (|r| + c) ^ (k + 3)) * Real.exp (-(c / 4) * r ^ 2))
    have hbnd_int : IntegrableOn bnd (Set.Ioi 0) volume := by
      have h1 := (integrable_add_abs_pow_mul_exp_neg_mul_sq hc4 hc.le k).const_mul ((k : ℝ) + 1)
      have h3 := integrable_add_abs_pow_mul_exp_neg_mul_sq hc4 hc.le (k + 3)
      exact ((show Integrable (fun r : ℝ ↦ (((k : ℝ) + 1) * (|r| + c) ^ k + (|r| + c) ^ (k + 3)) *
        Real.exp (-(c / 4) * r ^ 2)) volume by
          simpa [Pi.add_def, add_mul, mul_assoc] using h1.add h3).const_mul _).integrableOn
    have hF_int : IntegrableOn (airyRayIntegrand k c θ) (Set.Ioi 0) volume :=
      hdom_k.mono'
        (by refine Continuous.aestronglyMeasurable ?_; unfold airyRayIntegrand airyCore; fun_prop)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
            exact norm_airyRayIntegrand_le k hc (Ioo_subset_Icc_self hθ) (le_of_lt hr))
    have h_bound : ∀ᵐ r ∂(volume.restrict (Set.Ioi 0)),
        ∀ θ' ∈ Set.Ioo 0 (Real.pi / 6), ‖F' θ' r‖ ≤ bnd r := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr θ' hθ'
      set e := Complex.exp ((θ' : ℂ) * Complex.I)
      set z := (r : ℂ) * e + (c : ℂ) * Complex.I
      have he : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I θ'
      have hz : ‖z‖ ≤ |r| + c :=
        (norm_add_le _ _).trans_eq (by simp [he, Complex.norm_real, abs_of_nonneg hc.le])
      have hexp : ‖Complex.exp (Complex.I * (z ^ 3 / 3))‖ ≤
          Real.exp (4 * c ^ 3 / 3) * Real.exp (-(c / 4) * r ^ 2) := by
        rw [Complex.norm_exp, ← Real.exp_add]
        exact Real.exp_le_exp.mpr
          (by linarith [airyRayExponent_re_le hc (Ioo_subset_Icc_self hθ') (le_of_lt hr)])
      have h1 : ‖Complex.I * e * airyCore k z‖ ≤
          (|r| + c) ^ k * (Real.exp (4 * c ^ 3 / 3) * Real.exp (-(c / 4) * r ^ 2)) := by
        simp only [airyCore, norm_mul, norm_pow, Complex.norm_I, he, one_mul]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz k) hexp
          (norm_nonneg _) (by positivity)
      have h2 : ‖Complex.I * (r : ℂ) * e ^ 2 * airyCoreDeriv k z‖ ≤
          ((k : ℝ) * (|r| + c) ^ k + (|r| + c) ^ (k + 3)) *
            (Real.exp (4 * c ^ 3 / 3) * Real.exp (-(c / 4) * r ^ 2)) := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, norm_pow, he, one_pow, mul_one]
        have hmul := mul_le_mul (by linarith : |r| ≤ |r| + c) (norm_airyCoreDeriv_le k hz hexp)
          (norm_nonneg _) (by positivity)
        have hpk : (|r| + c) * ((k : ℝ) * (|r| + c) ^ (k - 1)) ≤ (k : ℝ) * (|r| + c) ^ k := by
          cases k with
          | zero => simp
          | succ m => simp only [Nat.add_sub_cancel, pow_succ]; linarith
        have hfac : (|r| + c) * ((k : ℝ) * (|r| + c) ^ (k - 1) + (|r| + c) ^ (k + 2)) ≤
            (k : ℝ) * (|r| + c) ^ k + (|r| + c) ^ (k + 3) := by rw [mul_add, ← pow_succ']; linarith
        have hmul2 := mul_le_mul_of_nonneg_right hfac
          (by positivity : 0 ≤ Real.exp (4 * c ^ 3 / 3) * Real.exp (-(c / 4) * r ^ 2))
        linarith
      have htot := (norm_add_le _ _).trans (add_le_add h1 h2)
      dsimp only [F', bnd]; linarith
    obtain ⟨hF'_int, hJ_d⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Ioo_mem_nhds hθ.1 hθ.2)
      (Eventually.of_forall fun θ' ↦ by
        refine Continuous.aestronglyMeasurable ?_; unfold airyRayIntegrand airyCore; fun_prop)
      hF_int
      (by refine Continuous.aestronglyMeasurable ?_
          dsimp only [F']; unfold airyCore airyCoreDeriv; fun_prop)
      h_bound hbnd_int
      (Eventually.of_forall fun r θ' _ ↦ (airyRayIntegrand_deriv_θ_and_r k c θ' r).1)
    have hr_int : IntegrableOn (fun r : ℝ ↦ Complex.I * (r : ℂ) * airyRayIntegrand k c θ r)
        (Set.Ioi 0) volume := by
      refine (((integrable_add_abs_pow_mul_exp_neg_mul_sq hc4 hc.le (k + 1)).const_mul
        (Real.exp (4 * c ^ 3 / 3))).integrableOn).mono'
        (by refine Continuous.aestronglyMeasurable ?_
            unfold airyRayIntegrand airyCore; fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := mul_le_mul (by linarith : |r| ≤ |r| + c)
        (norm_airyRayIntegrand_le k hc (Ioo_subset_Icc_self hθ) (le_of_lt hr))
        (norm_nonneg _) (by positivity)
      calc
        |r| * ‖airyRayIntegrand k c θ r‖
          ≤ (|r| + c) * (Real.exp (4 * c ^ 3 / 3) *
              ((|r| + c) ^ k * Real.exp (-(c / 4) * r ^ 2))) := h1
        _ = Real.exp (4 * c ^ 3 / 3) * ((|r| + c) ^ (k + 1) * Real.exp (-(c / 4) * r ^ 2)) := by
            rw [pow_succ']; ring
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
      (fun r _ ↦ (airyRayIntegrand_deriv_θ_and_r k c θ r).2) hF'_int
      (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
        (fun r _ ↦ (airyRayIntegrand_deriv_θ_and_r k c θ r).2) hF'_int hr_int)
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero] at hftc
    simpa using hasDerivAt_re_of_complex (hJ_d.congr_deriv hftc)
  exact eq_on_Icc_of_hasDerivAt_zero (by positivity) hJ_cont hJ_deriv

private lemma integral_airyContourDerivIntegrand_zero_re_eq_ray (k : ℕ) {c : ℝ} (hc : 0 < c) :
    (∫ w : ℝ, airyContourDerivIntegrand k c 0 w).re =
      2 * (∫ r in Set.Ioi (0 : ℝ), airyRayIntegrand k c (Real.pi / 6) r).re := by
  have hint := integrable_airyContourDerivIntegrand k hc 0
  have hsplit : ∫ w : ℝ, airyContourDerivIntegrand k c 0 w =
      (∫ w in Set.Iic (0 : ℝ), airyContourDerivIntegrand k c 0 w) +
        ∫ w in Set.Ioi (0 : ℝ), airyContourDerivIntegrand k c 0 w := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint.integrableOn hint.integrableOn]
  have hIic : ∫ w in Set.Iic (0 : ℝ), airyContourDerivIntegrand k c 0 w =
      starRingEnd ℂ (∫ r in Set.Ioi (0 : ℝ), airyContourDerivIntegrand k c 0 r) := by
    rw [show Set.Iic (0 : ℝ) = Set.Iic (-(0 : ℝ)) by simp, ← integral_comp_neg_Ioi]
    simp_rw [airyContourDerivIntegrand_neg]; exact integral_conj
  have hray0 : ∫ r in Set.Ioi (0 : ℝ), airyContourDerivIntegrand k c 0 r =
      ∫ r in Set.Ioi (0 : ℝ), airyRayIntegrand k c 0 r := by
    congr 1; ext r
    simp [airyContourDerivIntegrand, gueAiryContourInt, airyRayIntegrand, airyCore]
  rw [hsplit, hIic, Complex.add_re, Complex.conj_re, hray0,
    integral_airyRayIntegrand_re_eq_pi_div_six k hc]
  ring

private lemma tendsto_airyRayIntegrand_pi_div_six (k : ℕ) :
    Tendsto (fun n : ℕ ↦
      ∫ r in Set.Ioi (0 : ℝ), airyRayIntegrand k ((n + 1 : ℝ)⁻¹) (Real.pi / 6) r)
      atTop (𝓝 (Complex.exp ((Real.pi / 6 : ℝ) * Complex.I) *
        (Complex.I * Complex.exp ((Real.pi / 6 : ℝ) * Complex.I)) ^ k *
        ((∫ r in Set.Ioi (0 : ℝ), r ^ k * Real.exp (-r ^ 3 / 3) : ℝ) : ℂ))) := by
  let e : ℂ := Complex.exp ((Real.pi / 6 : ℝ) * Complex.I)
  have he3 : Complex.I * (e ^ 3 / 3) = (-1 / 3 : ℂ) := by
    have hpow : e ^ 3 = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
      dsimp only [e]; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
    rw [hpow, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_add, one_mul]
    linear_combination Complex.I_sq / 3
  have hlim_eq : e * (Complex.I * e) ^ k *
      ((∫ r in Set.Ioi (0 : ℝ), r ^ k * Real.exp (-r ^ 3 / 3) : ℝ) : ℂ) =
      ∫ r in Set.Ioi (0 : ℝ), e * airyCore k ((r : ℂ) * e) := by
    have hcongr (r : ℝ) : e * airyCore k ((r : ℂ) * e) =
        (e * (Complex.I * e) ^ k) * ((r ^ k * Real.exp (-r ^ 3 / 3) : ℝ) : ℂ) := by
      have hexp_arg : Complex.I * (((r : ℂ) * e) ^ 3 / 3) = ((-r ^ 3 / 3 : ℝ) : ℂ) := by
        rw [show Complex.I * (((r : ℂ) * e) ^ 3 / 3) = (r : ℂ) ^ 3 * (Complex.I * (e ^ 3 / 3))
          by ring, he3]; push_cast; ring
      rw [airyCore, hexp_arg, ← Complex.ofReal_exp]; push_cast
      rw [show Complex.I * ((r : ℂ) * e) = (r : ℂ) * (Complex.I * e) by ring, mul_pow]; ring
    simp_rw [hcongr]; rw [integral_const_mul, integral_complex_ofReal]
  rw [hlim_eq]
  have hpow_int : IntegrableOn (fun r : ℝ ↦ r ^ k * Real.exp (-r)) (Set.Ioi 0) volume :=
    (integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := (k : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) k]) one_pos).congr_fun
      (fun r _ ↦ by simp [Real.rpow_natCast, Real.rpow_one]) measurableSet_Ioi
  let bnd : ℝ → ℝ := fun r ↦ Real.exp 6 * ((2 : ℝ) ^ k * (r ^ k * Real.exp (-r) + Real.exp (-r)))
  refine tendsto_integral_of_dominated_convergence bnd
    (fun n ↦ by
      refine Continuous.aestronglyMeasurable ?_; unfold airyRayIntegrand airyCore; fun_prop)
    (((hpow_int.add (by simpa using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0)
      ).const_mul ((2 : ℝ) ^ k)).const_mul (Real.exp 6))
    (fun n ↦ ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 ≤ r := le_of_lt hr
    set c : ℝ := (n + 1 : ℝ)⁻¹
    have hc0 : 0 < c := by positivity
    have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have he1 : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I (Real.pi / 6)
    have hz : ‖(r : ℂ) * e + (c : ℂ) * Complex.I‖ ≤ r + 1 :=
      (norm_add_le _ _).trans (by
        simp [he1, Complex.norm_real, abs_of_nonneg hr0, abs_of_nonneg hc0.le]; linarith)
    have hexp_re : (Complex.I * (((r : ℂ) * e + (c : ℂ) * Complex.I) ^ 3 / 3)).re ≤ -r + 6 := by
      rw [airyRayExponent_re, show 3 * (Real.pi / 6) = Real.pi / 2 by ring,
        show 2 * (Real.pi / 6) = Real.pi / 3 by ring, Real.sin_pi_div_two, Real.cos_pi_div_three,
        Real.sin_pi_div_six]
      have hcub : 0 ≤ (r - 2) ^ 2 * (r + 4) := by positivity
      have hc2 : c ^ 2 ≤ 1 := by nlinarith
      nlinarith [mul_nonneg hc0.le (sq_nonneg r), show c ^ 3 ≤ 1 by nlinarith]
    rw [airyRayIntegrand, airyCore, norm_mul, norm_mul, he1, one_mul, norm_pow, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_exp]
    have hpow : ‖(r : ℂ) * e + (c : ℂ) * Complex.I‖ ^ k ≤ (2 : ℝ) ^ k * (r ^ k + 1) :=
      (pow_le_pow_left₀ (norm_nonneg _) hz k).trans
        (by simpa [one_pow] using add_pow_le_two_pow_mul_add hr0 zero_le_one k)
    have hexp_bnd : Real.exp (Complex.I * (((r : ℂ) * e + (c : ℂ) * Complex.I) ^ 3 / 3)).re ≤
        Real.exp 6 * Real.exp (-r) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have hmul := mul_le_mul hpow hexp_bnd (by positivity) (by positivity)
    dsimp only [bnd]; linarith
  · refine Eventually.of_forall fun r ↦ ?_
    have hc_tend : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ : ℝ)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hcont : Continuous (fun c : ℝ ↦ airyRayIntegrand k c (Real.pi / 6) r) := by
      unfold airyRayIntegrand airyCore; fun_prop
    simpa [Function.comp_def, airyRayIntegrand, e] using (hcont.tendsto 0).comp hc_tend

private lemma gamma_third_mul_two_thirds :
    Real.Gamma (1 / 3) * (Real.sqrt 3 * Real.Gamma (2 / 3)) = 2 * Real.pi := by
  have h := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
    show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three] at h
  have hmul := congrArg (· * Real.sqrt 3) h
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)] at hmul; linarith

private lemma integral_airyContour_zero_eval_re (k : ℕ) {c : ℝ} (hc : 0 < c) :
    (∫ w : ℝ, airyContourDerivIntegrand k c 0 w).re =
      2 * (Complex.exp ((Real.pi / 6 : ℝ) * Complex.I) *
        (Complex.I * Complex.exp ((Real.pi / 6 : ℝ) * Complex.I)) ^ k).re *
        ((3 : ℝ) ^ (((k : ℝ) - 2) / 3) * Real.Gamma (((k : ℝ) + 1) / 3)) := by
  have hconst (n : ℕ) : (∫ w : ℝ, airyContourDerivIntegrand k c 0 w).re =
      2 * (∫ r in Set.Ioi (0 : ℝ), airyRayIntegrand k ((n + 1 : ℝ)⁻¹) (Real.pi / 6) r).re := by
    rw [integral_airyContour_zero_c_eq k hc (by positivity : (0 : ℝ) < (n + 1 : ℝ)⁻¹),
      integral_airyContourDerivIntegrand_zero_re_eq_ray k (by positivity)]
  have htend := ((Complex.continuous_re.tendsto _).comp
    (tendsto_airyRayIntegrand_pi_div_six k)).const_mul 2
  have hlim := tendsto_nhds_unique (tendsto_const_nhds.congr hconst) htend
  have hgam : ∫ r in Set.Ioi (0 : ℝ), r ^ k * Real.exp (-r ^ 3 / 3) =
      (3 : ℝ) ^ (((k : ℝ) - 2) / 3) * Real.Gamma (((k : ℝ) + 1) / 3) := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 3) (q := (k : ℝ)) (b := 1 / 3)
      (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num)
    have hcongr : ∫ r in Set.Ioi (0 : ℝ), r ^ k * Real.exp (-r ^ 3 / 3) =
        ∫ r in Set.Ioi (0 : ℝ), r ^ (k : ℝ) * Real.exp (-(1 / 3 : ℝ) * r ^ (3 : ℝ)) :=
      setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
        rw [Real.rpow_natCast, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        congr 2; ring
    rw [hcongr, h]; congr 1
    rw [show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_neg_one (3 : ℝ),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    congr 1; ring
  rw [hlim, hgam, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    mul_assoc]

/-- **Shifted-contour integral representation of `Real.airyAi`**: for every shift `c > 0` and
every `u : ℝ`, `Ai(u) = (2π)⁻¹ Re ∫ exp(i ((w + i c)³/3 + u (w + i c))) dw`. -/
theorem airyAi_eq_contourIntegral {c : ℝ} (hc : 0 < c) (u : ℝ) :
    Real.airyAi u = (2 * Real.pi)⁻¹ * (∫ w : ℝ, gueAiryContourInt c u w).re := by
  let F : ℝ → ℝ := fun x ↦ (2 * Real.pi)⁻¹ * (∫ w : ℝ, gueAiryContourInt c x w).re
  let F' : ℝ → ℝ := fun x ↦ (2 * Real.pi)⁻¹ * (∫ w : ℝ, airyContourDerivIntegrand 1 c x w).re
  obtain ⟨hF, hF'⟩ := airyContour_real_ode hc
  have hderivF : deriv F = F' := funext fun x ↦ (hF x).deriv
  have hrep : F u = Real.pi * (F 0 * deriv Real.airyBi 0 - deriv F 0 * Real.airyBi 0) *
      Real.airyAi u + Real.pi * (Real.airyAi 0 * deriv F 0 - deriv Real.airyAi 0 * F 0) *
      Real.airyBi u :=
    Real.eq_mul_airyAi_add_mul_airyBi_of_deriv_deriv_eq
      (fun x ↦ (hF x).differentiableAt) (by rw [hderivF]; exact fun x ↦ (hF' x).differentiableAt)
      (fun x ↦ by rw [hderivF]; exact (hF' x).deriv) u
  have hF0 : F 0 = Real.airyAi 0 := by
    have h0 : gueAiryContourInt c 0 = airyContourDerivIntegrand 0 c 0 := by
      ext w; simp [airyContourDerivIntegrand]
    dsimp only [F]
    rw [h0, integral_airyContour_zero_eval_re 0 hc, pow_zero, mul_one,
      Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_six, Real.airyAi_zero]
    norm_num only
    have hG2 : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    field_simp [Real.pi_ne_zero, hG2]
    linear_combination gamma_third_mul_two_thirds
  have hdF0 : deriv F 0 = deriv Real.airyAi 0 := by
    rw [hderivF]; dsimp only [F']
    rw [integral_airyContour_zero_eval_re 1 hc, pow_one, Real.deriv_airyAi_zero]
    have hpref : (Complex.exp ((Real.pi / 6 : ℝ) * Complex.I) *
        (Complex.I * Complex.exp ((Real.pi / 6 : ℝ) * Complex.I))).re = -(Real.sqrt 3 / 2) := by
      have hsq : Complex.exp ((Real.pi / 6 : ℝ) * Complex.I) *
          Complex.exp ((Real.pi / 6 : ℝ) * Complex.I) =
          Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [mul_left_comm, hsq, Complex.I_mul_re, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]
    rw [hpref]; norm_num only
    have hG1 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    field_simp [Real.pi_ne_zero, hG1]
    linear_combination -gamma_third_mul_two_thirds
  rw [hF0, hdF0, Real.wronskian_airyAi_airyBi 0, mul_inv_cancel₀ Real.pi_ne_zero] at hrep
  have hzero : Real.airyAi 0 * deriv Real.airyAi 0 - deriv Real.airyAi 0 * Real.airyAi 0 = 0 := by
    ring
  rw [hzero, mul_zero, zero_mul, add_zero, one_mul] at hrep
  exact hrep.symm

/-- Complex form of the shifted-contour Airy representation (with vanishing imaginary part):
`(Real.airyAi u : ℂ) = (2π)⁻¹ ∫ gueAiryContourInt c u w dw`. -/
theorem ofReal_airyAi_eq_contourIntegral {c : ℝ} (hc : 0 < c) (u : ℝ) :
    (Real.airyAi u : ℂ) = (2 * (Real.pi : ℂ))⁻¹ * ∫ w : ℝ, gueAiryContourInt c u w := by
  have him : (∫ w : ℝ, gueAiryContourInt c u w).im = 0 := by
    simpa [airyContourDerivIntegrand] using integral_airyContourDerivIntegrand_im 0 c u
  have hcoeff : ((2 * (Real.pi : ℂ))⁻¹) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  apply Complex.ext
  · rw [Complex.ofReal_re, airyAi_eq_contourIntegral hc u, hcoeff, Complex.re_ofReal_mul]
  · rw [Complex.ofReal_im, hcoeff, Complex.im_ofReal_mul, him, mul_zero]

/-- **Shifted-contour integral representation of `deriv Real.airyAi`**: for every shift `c > 0`
and every `u : ℝ`, `Ai'(u) = (2π)⁻¹ Re ∫ i (w + i c) gueAiryContourInt c u w dw`. -/
theorem deriv_airyAi_eq_contourIntegral {c : ℝ} (hc : 0 < c) (u : ℝ) :
    deriv Real.airyAi u =
      (2 * Real.pi)⁻¹ *
        (∫ w : ℝ, Complex.I * ((w : ℂ) + (c : ℂ) * Complex.I) *
          gueAiryContourInt c u w).re := by
  have hfun : Real.airyAi =
      fun x : ℝ ↦ (2 * Real.pi)⁻¹ * (∫ w : ℝ, gueAiryContourInt c x w).re :=
    funext (airyAi_eq_contourIntegral hc)
  rw [hfun, ((airyContour_real_ode hc).1 u).deriv]
  simp [airyContourDerivIntegrand]

/-! ### Exponential right-tail bounds and Airy kernel integral representations -/

/-- **Exponential right-tail bound for `Real.airyAi`**: for every `c > 0` and `u : ℝ`,
`|Ai(u)| ≤ (2 √(π c))⁻¹ exp(c³/3 - c u)`. -/
theorem abs_airyAi_le_exp {c : ℝ} (hc : 0 < c) (u : ℝ) :
    |Real.airyAi u| ≤ (2 * Real.sqrt (Real.pi * c))⁻¹ * Real.exp (c ^ 3 / 3 - c * u) := by
  rw [airyAi_eq_contourIntegral hc u, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹)]
  have hre_le : |(∫ w : ℝ, gueAiryContourInt c u w).re| ≤
      Real.exp (c ^ 3 / 3 - c * u) * Real.sqrt (Real.pi / c) := by
    refine ((Complex.abs_re_le_norm _).trans (norm_integral_le_integral_norm _)).trans_eq ?_
    simp_rw [norm_airyContourIntegrand, integral_const_mul, integral_gaussian]
  have hconst : (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / c) = (2 * Real.sqrt (Real.pi * c))⁻¹ := by
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le]
    field_simp [Real.pi_ne_zero, Real.sqrt_ne_zero'.mpr Real.pi_pos, Real.sqrt_ne_zero'.mpr hc]
    nlinarith [Real.sq_sqrt Real.pi_pos.le]
  calc
    (2 * Real.pi)⁻¹ * |(∫ w : ℝ, gueAiryContourInt c u w).re|
      ≤ (2 * Real.pi)⁻¹ * (Real.exp (c ^ 3 / 3 - c * u) * Real.sqrt (Real.pi / c)) :=
        mul_le_mul_of_nonneg_left hre_le (by positivity)
    _ = ((2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / c)) * Real.exp (c ^ 3 / 3 - c * u) := by ring
    _ = (2 * Real.sqrt (Real.pi * c))⁻¹ * Real.exp (c ^ 3 / 3 - c * u) := by rw [hconst]

/-- **Exponential right-tail bound for `deriv Real.airyAi`**: for every `c > 0` and `u : ℝ`,
`|Ai'(u)| ≤ (2π)⁻¹ (c⁻¹ + √(π c)) exp(c³/3 - c u)`. -/
theorem abs_deriv_airyAi_le_exp {c : ℝ} (hc : 0 < c) (u : ℝ) :
    |deriv Real.airyAi u| ≤
      (2 * Real.pi)⁻¹ * (c⁻¹ + Real.sqrt (Real.pi * c)) * Real.exp (c ^ 3 / 3 - c * u) := by
  rw [deriv_airyAi_eq_contourIntegral hc u, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹)]
  have hre_le : |(∫ w : ℝ, Complex.I * ((w : ℂ) + (c : ℂ) * Complex.I) *
      gueAiryContourInt c u w).re| ≤ ∫ w : ℝ, ‖airyContourDerivIntegrand 1 c u w‖ := by
    have h := (Complex.abs_re_le_norm (∫ w : ℝ, airyContourDerivIntegrand 1 c u w)).trans
      (norm_integral_le_integral_norm (airyContourDerivIntegrand 1 c u))
    simpa only [airyContourDerivIntegrand, pow_one] using h
  have hdom_int : Integrable (fun w : ℝ ↦ Real.exp (c ^ 3 / 3 - c * u) *
      ((|w| + c) * Real.exp (-c * w ^ 2))) volume := by
    simpa [pow_one] using
      (integrable_add_abs_pow_mul_exp_neg_mul_sq hc hc.le 1).const_mul
        (Real.exp (c ^ 3 / 3 - c * u))
  have hint_le : ∫ w : ℝ, ‖airyContourDerivIntegrand 1 c u w‖ ≤
      Real.exp (c ^ 3 / 3 - c * u) * (c⁻¹ + Real.sqrt (Real.pi * c)) := by
    have hmono := integral_mono (integrable_airyContourDerivIntegrand 1 hc u).norm hdom_int
      (fun w ↦ by simpa [pow_one] using norm_airyContourDerivIntegrand_le 1 hc.le u w)
    have heval : ∫ w : ℝ, (|w| + c) * Real.exp (-c * w ^ 2) = c⁻¹ + Real.sqrt (Real.pi * c) := by
      have h1 : Integrable (fun w : ℝ ↦ |w| * Real.exp (-c * w ^ 2)) volume := by
        simpa [pow_one] using integrable_pow_abs_mul_exp_neg_mul_sq hc 1
      simp_rw [add_mul]
      rw [integral_add h1 ((integrable_exp_neg_mul_sq hc).const_mul c),
        integral_abs_mul_exp_neg_mul_sq hc, integral_const_mul, integral_gaussian,
        Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le]
      congr 1; field_simp [Real.sqrt_ne_zero'.mpr hc]; nlinarith [Real.sq_sqrt hc.le]
    rwa [integral_const_mul, heval] at hmono
  have htot := mul_le_mul_of_nonneg_left (hre_le.trans hint_le)
    (by positivity : 0 ≤ (2 * Real.pi)⁻¹)
  linarith

/-- **Improper-integral representation of the real Airy kernel**: for all `x, y : ℝ`,
`(airyKernel x y).re = ∫ t in Set.Ioi 0, Real.airyAi (x + t) * Real.airyAi (y + t)`. -/
theorem re_gueAiryKern_eq_int_Ioi (x y : ℝ) :
    (airyKernel (x : ℂ) (y : ℂ)).re =
      ∫ t in Set.Ioi (0 : ℝ), Real.airyAi (x + t) * Real.airyAi (y + t) := by
  let C : ℝ := max (2 * Real.sqrt (Real.pi * 1))⁻¹
    ((2 * Real.pi)⁻¹ * ((1 : ℝ)⁻¹ + Real.sqrt (Real.pi * 1))) * Real.exp (1 / 3)
  have hC : 0 ≤ C := by positivity
  have hAi (u : ℝ) : |Real.airyAi u| ≤ C * Real.exp (-u) := by
    refine (abs_airyAi_le_exp one_pos u).trans ?_
    have hexp : Real.exp (1 ^ 3 / 3 - 1 * u) = Real.exp (1 / 3) * Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp, ← mul_assoc]; exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) (Real.exp_pos _).le
  have hdAi (u : ℝ) : |deriv Real.airyAi u| ≤ C * Real.exp (-u) := by
    refine (abs_deriv_airyAi_le_exp one_pos u).trans ?_
    have hexp : Real.exp (1 ^ 3 / 3 - 1 * u) = Real.exp (1 / 3) * Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp, ← mul_assoc]; exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le) (Real.exp_pos _).le
  have hexp_mul (a b t : ℝ) : C * Real.exp (-(a + t)) * (C * Real.exp (-(b + t))) =
      C ^ 2 * Real.exp (-(a + b)) * Real.exp (-2 * t) := by
    rw [show C * Real.exp (-(a + t)) * (C * Real.exp (-(b + t))) =
      C ^ 2 * (Real.exp (-(a + t)) * Real.exp (-(b + t))) by ring,
      mul_assoc (C ^ 2), ← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have hint_prod : IntegrableOn (fun t : ℝ ↦ Real.airyAi (x + t) * Real.airyAi (y + t))
      (Set.Ioi 0) volume :=
    ((integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).const_mul
      (C ^ 2 * Real.exp (-(x + y)))).mono'
      (((Real.continuous_airyAi.comp (continuous_const.add continuous_id)).mul
        (Real.continuous_airyAi.comp (continuous_const.add continuous_id))).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hAi (x + t)) (hAi (y + t)) (abs_nonneg _) (by positivity)).trans_eq
          (hexp_mul x y t))
  have hexp2 : Tendsto (fun L : ℝ ↦ Real.exp (-2 * L)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (by norm_num) tendsto_id)
  have hshift_zero : Tendsto
      (fun L : ℝ ↦ (airyKernel ((x + L : ℝ) : ℂ) ((y + L : ℝ) : ℂ)).re) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    by_cases hxy : x = y
    · subst hxy
      have hL1 : Tendsto (fun L : ℝ ↦ L * Real.exp (-L)) atTop (𝓝 0) := by
        simpa [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have hdom : Tendsto (fun L : ℝ ↦
          C ^ 2 * Real.exp (-(x + x)) * ((1 + |x|) * Real.exp (-2 * L) + L * Real.exp (-L)))
          atTop (𝓝 0) := by
        simpa using ((hexp2.const_mul (1 + |x|)).add hL1).const_mul (C ^ 2 * Real.exp (-(x + x)))
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
      rw [airyKernel_ofReal_diag, Complex.ofReal_re, Real.norm_eq_abs]
      have hd2 : |deriv Real.airyAi (x + L)| ^ 2 ≤
          C ^ 2 * Real.exp (-(x + x)) * Real.exp (-2 * L) := by
        rw [sq]; exact (mul_le_mul (hdAi _) (hdAi _) (abs_nonneg _) (by positivity)).trans_eq
          (hexp_mul x x L)
      have ha2 : |Real.airyAi (x + L)| ^ 2 ≤ C ^ 2 * Real.exp (-(x + x)) * Real.exp (-2 * L) := by
        rw [sq]; exact (mul_le_mul (hAi _) (hAi _) (abs_nonneg _) (by positivity)).trans_eq
          (hexp_mul x x L)
      have htri : |x + L| ≤ |x| + L := (abs_add_le x L).trans (by rw [abs_of_nonneg hL])
      have hLle : L * Real.exp (-2 * L) ≤ L * Real.exp (-L) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hL
      have habs := abs_sub (deriv Real.airyAi (x + L) ^ 2) ((x + L) * Real.airyAi (x + L) ^ 2)
      rw [abs_pow, abs_mul, abs_pow] at habs
      have hmul := mul_le_mul htri ha2 (by positivity) (by positivity)
      have hcoeff : 0 ≤ C ^ 2 * Real.exp (-(x + x)) := by positivity
      nlinarith
    · have hdom : Tendsto (fun L : ℝ ↦
          (2 * C ^ 2 * Real.exp (-(x + y)) / |x - y|) * Real.exp (-2 * L)) atTop (𝓝 0) := by
        simpa using hexp2.const_mul (2 * C ^ 2 * Real.exp (-(x + y)) / |x - y|)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun L ↦ ?_) hdom
      have hne : x + L ≠ y + L := fun h ↦ hxy (add_right_cancel h)
      rw [airyKernel_ofReal_of_ne hne, Complex.ofReal_re, Real.norm_eq_abs, abs_div,
        add_sub_add_right_eq_sub, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
      have h1 := (mul_le_mul (hAi (x + L)) (hdAi (y + L)) (abs_nonneg _) (by positivity)).trans_eq
        (hexp_mul x y L)
      have h2 := (mul_le_mul (hdAi (x + L)) (hAi (y + L)) (abs_nonneg _) (by positivity)).trans_eq
        (hexp_mul x y L)
      have htri := abs_sub (Real.airyAi (x + L) * deriv Real.airyAi (y + L))
        (deriv Real.airyAi (x + L) * Real.airyAi (y + L))
      rw [abs_mul, abs_mul] at htri; linarith
  have hlhs : Tendsto (fun L : ℝ ↦ (airyKernel (x : ℂ) (y : ℂ)).re -
      (airyKernel ((x + L : ℝ) : ℂ) ((y + L : ℝ) : ℂ)).re)
      atTop (𝓝 ((airyKernel (x : ℂ) (y : ℂ)).re)) := by
    simpa using tendsto_const_nhds.sub hshift_zero
  exact tendsto_nhds_unique
    (hlhs.congr (fun L ↦ re_airyKernel_ofReal_sub_shift_eq_intervalIntegral x y L))
    (intervalIntegral_tendsto_integral_Ioi 0 hint_prod tendsto_id)

/-- **Exponential right-tail bound for the real Airy kernel**: for every `c > 0` and `x, y : ℝ`,
`|(airyKernel x y).re| ≤ (8 π c²)⁻¹ exp(2 c³/3 - c(x + y))`. -/
theorem abs_re_airyKernel_le_exp {c : ℝ} (hc : 0 < c) (x y : ℝ) :
    |(airyKernel (x : ℂ) (y : ℂ)).re| ≤
      (8 * Real.pi * c ^ 2)⁻¹ * Real.exp (2 * c ^ 3 / 3 - c * (x + y)) := by
  rw [re_gueAiryKern_eq_int_Ioi]
  set C : ℝ := (2 * Real.sqrt (Real.pi * c))⁻¹ ^ 2 * Real.exp (2 * c ^ 3 / 3 - c * (x + y))
  have hdom : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-2 * c * t)) (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (by linarith : -2 * c < 0) 0).const_mul C
  have hpt (t : ℝ) : |Real.airyAi (x + t) * Real.airyAi (y + t)| ≤ C * Real.exp (-2 * c * t) := by
    rw [abs_mul]
    refine (mul_le_mul (abs_airyAi_le_exp hc (x + t)) (abs_airyAi_le_exp hc (y + t))
      (abs_nonneg _) (by positivity)).trans_eq ?_
    dsimp only [C]; rw [sq]
    have hexp : Real.exp (c ^ 3 / 3 - c * (x + t)) * Real.exp (c ^ 3 / 3 - c * (y + t)) =
        Real.exp (2 * c ^ 3 / 3 - c * (x + y)) * Real.exp (-2 * c * t) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linear_combination (2 * Real.sqrt (Real.pi * c))⁻¹ ^ 2 * hexp
  have hint : IntegrableOn (fun t : ℝ ↦ Real.airyAi (x + t) * Real.airyAi (y + t))
      (Set.Ioi 0) volume :=
    hdom.mono'
      (((Real.continuous_airyAi.comp (continuous_const.add continuous_id)).mul
        (Real.continuous_airyAi.comp (continuous_const.add continuous_id))).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using hpt t)
  refine ((norm_integral_le_integral_norm _).trans
    (integral_mono hint.norm hdom fun t ↦ by simpa [Real.norm_eq_abs] using hpt t)).trans_eq ?_
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -2 * c < 0) 0, mul_zero,
    Real.exp_zero]
  dsimp only [C]
  rw [inv_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ Real.pi * c)]
  field_simp [Real.pi_ne_zero, hc.ne']; ring

/-- **Double contour integral representation of the real Airy kernel**: for every `c₁, c₂ > 0`
and `u, v : ℝ`,
`(airyKernel u v).re = ((2π)²)⁻¹ Re ∫∫ exp(W³/3 - v W) exp(-Z³/3 + u Z) / (W - Z) ds₂ ds₁`
where `W = c₁ + i s₁` and `Z = -c₂ + i s₂`. -/
theorem re_airyKernel_eq_doubleContourIntegral {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (u v : ℝ) :
    (airyKernel (u : ℂ) (v : ℂ)).re =
      ((2 * Real.pi) ^ 2)⁻¹ *
        (∫ s₁ : ℝ, ∫ s₂ : ℝ,
          Complex.exp (((c₁ : ℂ) + s₁ * Complex.I) ^ 3 / 3 -
              (v : ℂ) * ((c₁ : ℂ) + s₁ * Complex.I)) *
            Complex.exp (-((-(c₂ : ℂ) + s₂ * Complex.I) ^ 3 / 3) +
              (u : ℂ) * (-(c₂ : ℂ) + s₂ * Complex.I)) /
            (((c₁ : ℂ) + s₁ * Complex.I) - (-(c₂ : ℂ) + s₂ * Complex.I))).re := by
  let F : ℝ → ℝ × ℝ → ℂ := fun t p ↦
    gueAiryContourInt c₁ (v + t) (-p.1) * gueAiryContourInt c₂ (u + t) p.2
  have hF_fac (t s₁ s₂ : ℝ) :
      F t (s₁, s₂) =
        (Complex.exp (((c₁ : ℂ) + s₁ * Complex.I) ^ 3 / 3 -
            (v : ℂ) * ((c₁ : ℂ) + s₁ * Complex.I)) *
          Complex.exp (-((-(c₂ : ℂ) + s₂ * Complex.I) ^ 3 / 3) +
            (u : ℂ) * (-(c₂ : ℂ) + s₂ * Complex.I))) *
        Complex.exp (-(((c₁ : ℂ) + s₁ * Complex.I) - (-(c₂ : ℂ) + s₂ * Complex.I)) * (t : ℂ)) := by
    dsimp only [F]
    rw [gueAiryContourInt_def, gueAiryContourInt_def, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1; apply Complex.ext <;> simp [pow_three] <;> ring
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.prod volume)) := by
    let C : ℝ := Real.exp (c₁ ^ 3 / 3 - c₁ * v) * Real.exp (c₂ ^ 3 / 3 - c₂ * u)
    refine (((integrableOn_exp_mul_Ioi (by linarith : -(c₁ + c₂) < 0) 0).mul_prod
      ((integrable_exp_neg_mul_sq hc₁).mul_prod (integrable_exp_neg_mul_sq hc₂))).const_mul C).mono'
      (by refine Continuous.aestronglyMeasurable ?_
          change Continuous fun q : ℝ × (ℝ × ℝ) ↦
            gueAiryContourInt c₁ (v + q.1) (-q.2.1) * gueAiryContourInt c₂ (u + q.1) q.2.2
          unfold gueAiryContourInt; fun_prop)
      (Eventually.of_forall fun ⟨t, s₁, s₂⟩ ↦ ?_)
    simp only [Function.uncurry, F, norm_mul, norm_airyContourIntegrand, even_two.neg_pow]
    dsimp only [C]
    have hexp : Real.exp (c₁ ^ 3 / 3 - c₁ * (v + t)) * Real.exp (c₂ ^ 3 / 3 - c₂ * (u + t)) =
        Real.exp (c₁ ^ 3 / 3 - c₁ * v) * Real.exp (c₂ ^ 3 / 3 - c₂ * u) *
          Real.exp (-(c₁ + c₂) * t) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    exact le_of_eq (by
      linear_combination (Real.exp (-c₁ * s₁ ^ 2) * Real.exp (-c₂ * s₂ ^ 2)) * hexp)
  have hswap := MeasureTheory.integral_integral_swap hF_int
  have hlhs : ∫ t in Set.Ioi (0 : ℝ), ∫ p : ℝ × ℝ, F t p ∂(volume.prod volume) =
      (((2 * Real.pi) ^ 2 * (airyKernel (u : ℂ) (v : ℂ)).re : ℝ) : ℂ) := by
    have hinner (t : ℝ) : ∫ p : ℝ × ℝ, F t p ∂(volume.prod volume) =
        (((2 * Real.pi) ^ 2 * (Real.airyAi (u + t) * Real.airyAi (v + t)) : ℝ) : ℂ) := by
      have hpm := integral_prod_mul (μ := volume) (ν := volume)
        (fun s₁ : ℝ ↦ gueAiryContourInt c₁ (v + t) (-s₁))
        (fun s₂ : ℝ ↦ gueAiryContourInt c₂ (u + t) s₂)
      change ∫ p : ℝ × ℝ, gueAiryContourInt c₁ (v + t) (-p.1) *
          gueAiryContourInt c₂ (u + t) p.2 ∂(volume.prod volume) = _
      rw [hpm, integral_neg_eq_self _ _]
      have hpi2 : (2 * (Real.pi : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      have h1 : ∫ w : ℝ, gueAiryContourInt c₁ (v + t) w =
          (2 * (Real.pi : ℂ)) * (Real.airyAi (v + t) : ℂ) := by
        rw [ofReal_airyAi_eq_contourIntegral hc₁ (v + t), mul_inv_cancel_left₀ hpi2]
      have h2 : ∫ w : ℝ, gueAiryContourInt c₂ (u + t) w =
          (2 * (Real.pi : ℂ)) * (Real.airyAi (u + t) : ℂ) := by
        rw [ofReal_airyAi_eq_contourIntegral hc₂ (u + t), mul_inv_cancel_left₀ hpi2]
      rw [h1, h2]; push_cast; ring
    simp_rw [hinner]
    rw [integral_complex_ofReal, integral_const_mul, ← re_gueAiryKern_eq_int_Ioi]
  have hrhs_in (s₁ s₂ : ℝ) : ∫ t in Set.Ioi (0 : ℝ), F t (s₁, s₂) =
      Complex.exp (((c₁ : ℂ) + s₁ * Complex.I) ^ 3 / 3 -
          (v : ℂ) * ((c₁ : ℂ) + s₁ * Complex.I)) *
        Complex.exp (-((-(c₂ : ℂ) + s₂ * Complex.I) ^ 3 / 3) +
          (u : ℂ) * (-(c₂ : ℂ) + s₂ * Complex.I)) /
        (((c₁ : ℂ) + s₁ * Complex.I) - (-(c₂ : ℂ) + s₂ * Complex.I)) := by
    simp_rw [hF_fac _ s₁ s₂]
    rw [integral_const_mul]
    set a : ℂ := -(((c₁ : ℂ) + s₁ * Complex.I) - (-(c₂ : ℂ) + s₂ * Complex.I))
    have ha : a.re < 0 := by dsimp only [a]; simp; linarith
    rw [integral_exp_mul_complex_Ioi ha 0, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    dsimp only [a]; rw [neg_div_neg_eq, mul_one_div]
  have hprod : Integrable (fun p : ℝ × ℝ ↦ ∫ t in Set.Ioi (0 : ℝ), F t p)
      (volume.prod volume) := hF_int.integral_prod_right
  rw [hlhs, MeasureTheory.integral_prod _ hprod] at hswap
  simp_rw [hrhs_in] at hswap
  have hre := congrArg Complex.re hswap
  rw [Complex.ofReal_re] at hre
  rw [← hre, inv_mul_cancel_left₀ (pow_ne_zero 2 (mul_ne_zero two_ne_zero Real.pi_ne_zero))]

/-! ### Hadamard's determinant inequality, Fredholm series, continuity, and convergence -/

/-- **Hadamard's determinant inequality** in row `ℓ²` form for real `k × k` matrices. -/
theorem abs_det_le_prod_row_l2 {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    |A.det| ≤ ∏ i : Fin k, Real.sqrt (∑ j : Fin k, A i j ^ 2) := by
  let v : Fin k → EuclideanSpace ℝ (Fin k) := fun i ↦ WithLp.toLp 2 (A i)
  have hdet : (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.det v = Aᵀ.det := by
    rw [Module.Basis.det_apply]; congr 1
  have h := (EuclideanSpace.basisFun (Fin k) ℝ).norm_det_le_prod_norm v
  rw [hdet, Matrix.det_transpose, Real.norm_eq_abs] at h
  exact h.trans_eq (Finset.prod_congr rfl fun i _ ↦ by
    simp [v, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs])

private lemma sqrt_natCast_pow_eq_rpow (k : ℕ) :
    (Real.sqrt (k : ℝ)) ^ k = (k : ℝ) ^ ((k : ℝ) / 2) := by
  cases k with
  | zero => simp
  | succ m =>
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1; ring

/-- **Factored Hadamard bound**: if `|A i j| ≤ M * f i * g j` with `M, f i, g j ≥ 0`, then
`|A.det| ≤ k^(k/2) * M^k * (∏ i, f i) * (∏ j, g j)`. -/
theorem abs_det_le_of_entry_le_mul {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    {M : ℝ} (hM : 0 ≤ M) {f g : Fin k → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j)
    (hA : ∀ i j, |A i j| ≤ M * f i * g j) :
    |A.det| ≤ (k : ℝ) ^ ((k : ℝ) / 2) * M ^ k * (∏ i, f i) * (∏ j, g j) := by
  have hpf : 0 ≤ ∏ i, f i := Finset.prod_nonneg fun i _ ↦ hf i
  have hpg : 0 ≤ ∏ j, g j := Finset.prod_nonneg fun j _ ↦ hg j
  have hrhs_nn : 0 ≤ (k : ℝ) ^ ((k : ℝ) / 2) * M ^ k * (∏ i, f i) * (∏ j, g j) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)
      (pow_nonneg hM k)) hpf) hpg
  by_cases hf0 : ∃ i, f i = 0
  · obtain ⟨i, hi⟩ := hf0
    rw [Matrix.det_eq_zero_of_row_eq_zero i
      (fun j ↦ abs_nonpos_iff.mp (by simpa [hi] using hA i j)), abs_zero]
    exact hrhs_nn
  by_cases hg0 : ∃ j, g j = 0
  · obtain ⟨j, hj⟩ := hg0
    rw [← Matrix.det_transpose, Matrix.det_eq_zero_of_row_eq_zero j
      (fun i ↦ abs_nonpos_iff.mp (by simpa [hj] using hA i j)), abs_zero]
    exact hrhs_nn
  push Not at hf0 hg0
  let B : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ A i j / (f i * g j)
  have hA_eq : A = Matrix.diagonal f * B * Matrix.diagonal g := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, B, Matrix.of_apply]
    field_simp [hf0 i, hg0 j]
  have hB_det : |B.det| ≤ (k : ℝ) ^ ((k : ℝ) / 2) * M ^ k := by
    refine (abs_det_le_prod_row_l2 B).trans ?_
    have hrow (i : Fin k) : Real.sqrt (∑ j : Fin k, B i j ^ 2) ≤ Real.sqrt (k : ℝ) * M := by
      have hsum : ∑ j : Fin k, B i j ^ 2 ≤ (k : ℝ) * M ^ 2 := by
        refine (Finset.sum_le_sum (g := fun _ : Fin k ↦ M ^ 2) fun j _ ↦ ?_).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul])
        have hpos : 0 < f i * g j :=
          mul_pos ((hf i).lt_of_ne' (hf0 i)) ((hg j).lt_of_ne' (hg0 j))
        have habs : |B i j| ≤ M := by
          dsimp only [B]; rw [Matrix.of_apply, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
          linarith [hA i j]
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
      exact (Real.sqrt_le_sqrt hsum).trans_eq
        (by rw [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_sq hM])
    have hprod : ∏ i : Fin k, Real.sqrt (∑ j : Fin k, B i j ^ 2) ≤
        ∏ _i : Fin k, (Real.sqrt (k : ℝ) * M) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg _) (fun i _ ↦ hrow i)
    exact hprod.trans_eq (by simp [mul_pow, sqrt_natCast_pow_eq_rpow])
  rw [hA_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    abs_mul, abs_mul, abs_of_nonneg hpf, abs_of_nonneg hpg]
  have hmul := mul_le_mul_of_nonneg_right hB_det (mul_nonneg hpf hpg)
  linarith

/-- **Exponential kernel Hadamard bound**: if `|K (x i) (x j)| ≤ B * exp (-c * (x i + x j))`
for all `i, j : Fin k` with `B ≥ 0`, then
`|(Matrix.of fun i j ↦ K (x i) (x j)).det| ≤ k^(k/2) * B^k * ∏ i, exp (-2 * c * x i)`. -/
theorem abs_det_kernel_le_exp {k : ℕ} {K : ℝ → ℝ → ℝ} {B c : ℝ} (hB : 0 ≤ B) {x : Fin k → ℝ}
    (hK : ∀ i j, |K (x i) (x j)| ≤ B * Real.exp (-c * (x i + x j))) :
    |(Matrix.of fun i j : Fin k ↦ K (x i) (x j)).det| ≤
      (k : ℝ) ^ ((k : ℝ) / 2) * B ^ k * ∏ i : Fin k, Real.exp (-2 * c * x i) := by
  have h := abs_det_le_of_entry_le_mul (Matrix.of fun i j : Fin k ↦ K (x i) (x j)) hB
    (f := fun i ↦ Real.exp (-c * x i)) (g := fun j ↦ Real.exp (-c * x j))
    (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le) fun i j ↦ by
      simpa [mul_assoc, ← Real.exp_add, mul_add] using hK i j
  refine h.trans_eq ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1; exact Finset.prod_congr rfl fun i _ ↦ by rw [← Real.exp_add]; congr 1; ring

private lemma summable_hadamard_bound {L : ℝ} (hL : 0 ≤ L) :
    Summable fun k : ℕ ↦ (k : ℝ) ^ ((k : ℝ) / 2) * L ^ k / (k.factorial : ℝ) := by
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp [zero_pow (by simpa using hk : k ≠ 0)]
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) ^ ((k : ℝ) / 2) * L ^ k / (k.factorial : ℝ)
  have ha_nn (k : ℕ) : 0 ≤ a k :=
    div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _) (pow_nonneg hL k))
      (Nat.cast_nonneg _)
  have ha_sq (k : ℕ) : a k ^ 2 = (k : ℝ) ^ k * L ^ (2 * k) / (k.factorial : ℝ) ^ 2 := by
    dsimp only [a]
    rw [div_pow, mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ ((k : ℝ) / 2)) 2,
      ← Real.rpow_mul (Nat.cast_nonneg k),
      show ((k : ℝ) / 2) * (2 : ℕ) = (k : ℝ) by push_cast; ring,
      Real.rpow_natCast, ← pow_mul, mul_comm k 2]
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num)
    (eventually_atTop.mpr ⟨Nat.ceil (4 * L ^ 2 * Real.exp 1) + 1, fun k hk ↦ ?_⟩)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ge : 4 * L ^ 2 * Real.exp 1 ≤ k :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hk)
  rw [Real.norm_of_nonneg (ha_nn (k + 1)), Real.norm_of_nonneg (ha_nn k)]
  have hsq : a (k + 1) ^ 2 ≤ ((1 / 2) * a k) ^ 2 := by
    rw [ha_sq (k + 1), mul_pow, ha_sq k]
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h1k : (1 + (k : ℝ)⁻¹) ^ k ≤ Real.exp 1 := by
      calc
        (1 + (k : ℝ)⁻¹) ^ k ≤ (Real.exp (k : ℝ)⁻¹) ^ k :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (k : ℝ)⁻¹]) k
        _ = Real.exp ((k : ℝ) * (k : ℝ)⁻¹) := by rw [← Real.exp_natCast_mul]
        _ = Real.exp 1 := by rw [mul_inv_cancel₀ hk_pos.ne']
    have hpow : ((k + 1 : ℕ) : ℝ) ^ (k + 1) ≤ ((k + 1 : ℕ) : ℝ) * (k : ℝ) ^ k * Real.exp 1 := by
      have hratio : ((k + 1 : ℕ) : ℝ) ^ k = (k : ℝ) ^ k * (1 + (k : ℝ)⁻¹) ^ k := by
        rw [← mul_pow, mul_add, mul_one, mul_inv_cancel₀ hk_pos.ne']; push_cast; rfl
      rw [pow_succ', hratio, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h1k (pow_nonneg hk_pos.le k)) (by positivity)
    have hkf : (0 : ℝ) < (k.factorial : ℝ) ^ 2 := by positivity
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hL2 : 4 * L ^ 2 * Real.exp 1 ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [hfac, mul_pow, div_le_iff₀ (mul_pos (pow_pos hk1_pos 2) hkf)]
    calc
      ((k + 1 : ℕ) : ℝ) ^ (k + 1) * L ^ (2 * (k + 1))
        ≤ (((k + 1 : ℕ) : ℝ) * (k : ℝ) ^ k * Real.exp 1) * (L ^ (2 * k) * L ^ 2) := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add L (2 * k) 2]
          exact mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = ((k + 1 : ℕ) : ℝ) * (k : ℝ) ^ k * L ^ (2 * k) * (L ^ 2 * Real.exp 1) := by ring
      _ ≤ ((k + 1 : ℕ) : ℝ) * (k : ℝ) ^ k * L ^ (2 * k) * (((k + 1 : ℕ) : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (1 / 2) ^ 2 * ((k : ℝ) ^ k * L ^ (2 * k) / (k.factorial : ℝ) ^ 2) *
            (((k + 1 : ℕ) : ℝ) ^ 2 * (k.factorial : ℝ) ^ 2) := by
          field_simp [hkf.ne']; ring
  nlinarith [ha_nn (k + 1), ha_nn k]

private lemma integrable_prod_exp_pi (k : ℕ) {c : ℝ} (hc : 0 < c) (s : ℝ) :
    IntegrableOn (fun x : Fin k → ℝ ↦ ∏ i : Fin k, Real.exp (-2 * c * x i))
      (Set.pi Set.univ fun _ : Fin k ↦ Set.Ioi s) volume := by
  rw [IntegrableOn, volume_pi, Measure.restrict_pi_pi]
  exact Integrable.fintype_prod fun _ ↦ integrableOn_exp_mul_Ioi (by linarith : -2 * c < 0) s

private lemma integral_prod_exp_pi (k : ℕ) {c : ℝ} (hc : 0 < c) (s : ℝ) :
    ∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s), ∏ i : Fin k, Real.exp (-2 * c * x i) =
      (Real.exp (-2 * c * s) / (2 * c)) ^ k := by
  rw [volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_pow (f := fun t : ℝ ↦ Real.exp (-2 * c * t)), Fintype.card_fin,
    integral_exp_mul_Ioi (by linarith : -2 * c < 0) s]
  congr 1; field_simp [hc.ne']

private lemma measurable_det_kernel {k : ℕ} {K : ℝ → ℝ → ℝ}
    (hK : Measurable (Function.uncurry K)) :
    Measurable fun x : Fin k → ℝ ↦ (Matrix.of fun i j : Fin k ↦ K (x i) (x j)).det := by
  simp_rw [Matrix.det_apply]
  refine Finset.measurable_sum Finset.univ fun σ _ ↦ Measurable.const_smul ?_ _
  refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
  change Measurable fun x : Fin k → ℝ ↦ Function.uncurry K (x (σ i), x i)
  exact hK.comp ((measurable_pi_apply (σ i)).prodMk (measurable_pi_apply i))

private lemma abs_fredholmTerm_le {k : ℕ} {K : ℝ → ℝ → ℝ} {s B c : ℝ}
    (hB : 0 ≤ B) (hc : 0 < c) (hK_meas : Measurable (Function.uncurry K))
    (hK_bnd : ∀ u v, s ≤ u → s ≤ v → |K u v| ≤ B * Real.exp (-c * (u + v))) :
    ‖(-1 : ℝ) ^ k / (k.factorial : ℝ) *
        ∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s),
          (Matrix.of fun i j : Fin k ↦ K (x i) (x j)).det‖ ≤
      (k : ℝ) ^ ((k : ℝ) / 2) *
        (B * (Real.exp (-2 * c * s) / (2 * c))) ^ k / (k.factorial : ℝ) := by
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_nonneg (Nat.cast_nonneg _), one_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  let S := Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s)
  let dom : (Fin k → ℝ) → ℝ := fun x ↦
    (k : ℝ) ^ ((k : ℝ) / 2) * B ^ k * ∏ i : Fin k, Real.exp (-2 * c * x i)
  have hdom_int : IntegrableOn dom S volume :=
    (integrable_prod_exp_pi k hc s).const_mul ((k : ℝ) ^ ((k : ℝ) / 2) * B ^ k)
  have hpt : ∀ᵐ x ∂(volume.restrict S),
      ‖(Matrix.of fun i j : Fin k ↦ K (x i) (x j)).det‖ ≤ dom x := by
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)] with x hx
    rw [Real.norm_eq_abs]
    exact abs_det_kernel_le_exp hB fun i j ↦
      hK_bnd (x i) (x j) (le_of_lt (hx i (mem_univ i))) (le_of_lt (hx j (mem_univ j)))
  have hint : IntegrableOn (fun x : Fin k → ℝ ↦ (Matrix.of fun i j : Fin k ↦ K (x i) (x j)).det)
      S volume :=
    hdom_int.mono' (measurable_det_kernel hK_meas).aestronglyMeasurable hpt
  refine ((norm_integral_le_integral_norm _).trans
    (integral_mono_ae hint.norm hdom_int hpt)).trans_eq ?_
  dsimp only [dom, S]; rw [integral_const_mul, integral_prod_exp_pi k hc s, mul_pow, mul_assoc]

/-- The Airy Fredholm determinant series
`∑' k, (-1)^k / k! * ∫_{x ∈ (s, ∞)^k} det (K_{Ai}(x_i, x_j)) dx`, definitionally matching
`tracyWidomGUECdf`. -/
def airyFredholmSeries (s : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k / (k.factorial : ℝ) *
    ∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s),
      (Matrix.of fun i j : Fin k ↦ (airyKernel (x i) (x j)).re).det

/-- Definitional unfolding of `airyFredholmSeries`. -/
theorem airyFredholmSeries_def (s : ℝ) :
    airyFredholmSeries s =
      ∑' k : ℕ, (-1 : ℝ) ^ k / (k.factorial : ℝ) *
        ∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s),
          (Matrix.of fun i j : Fin k ↦ (airyKernel (x i) (x j)).re).det := (rfl)

private lemma continuous_re_airyKernel_uncurry :
    Continuous (Function.uncurry fun u v : ℝ ↦ (airyKernel (u : ℂ) (v : ℂ)).re) :=
  Complex.continuous_re.comp
    (continuous_uncurry_airyKernel.comp
      ((Complex.continuous_ofReal.comp continuous_fst).prodMk
        (Complex.continuous_ofReal.comp continuous_snd)))

private lemma abs_re_airyKernel_le_exp_one (u v : ℝ) :
    |(airyKernel (u : ℂ) (v : ℂ)).re| ≤
      ((8 * Real.pi)⁻¹ * Real.exp (2 / 3)) * Real.exp (-1 * (u + v)) := by
  refine (abs_re_airyKernel_le_exp one_pos u v).trans_eq ?_
  simp only [one_pow, mul_one, one_mul]
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- The Airy Fredholm determinant series is absolutely summable for every `s : ℝ`. -/
theorem summable_airyFredholmSeries (s : ℝ) :
    Summable fun k : ℕ ↦ (-1 : ℝ) ^ k / (k.factorial : ℝ) *
      ∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s),
        (Matrix.of fun i j : Fin k ↦ (airyKernel (x i) (x j)).re).det := by
  let B : ℝ := (8 * Real.pi)⁻¹ * Real.exp (2 / 3)
  refine Summable.of_norm_bounded
    (summable_hadamard_bound (L := B * (Real.exp (-2 * 1 * s) / (2 * 1))) (by positivity)) fun k ↦
      abs_fredholmTerm_le (by positivity) one_pos continuous_re_airyKernel_uncurry.measurable
        fun u v _ _ ↦ abs_re_airyKernel_le_exp_one u v

/-- The Airy Fredholm determinant series `airyFredholmSeries` is continuous on `ℝ`. -/
theorem continuous_airyFredholmSeries : Continuous airyFredholmSeries := by
  rw [continuous_iff_continuousAt]
  intro s₀
  let B : ℝ := (8 * Real.pi)⁻¹ * Real.exp (2 / 3)
  let L : ℝ := B * (Real.exp (-2 * 1 * (s₀ - 1)) / (2 * 1))
  have hcont_on : ContinuousOn airyFredholmSeries (Set.Ici (s₀ - 1)) := by
    rw [funext airyFredholmSeries_def]
    refine continuousOn_tsum (u := fun k : ℕ ↦ (k : ℝ) ^ ((k : ℝ) / 2) * L ^ k / (k.factorial : ℝ))
      (fun k ↦ ?_) (summable_hadamard_bound (by positivity)) fun k s hs ↦ ?_
    · refine continuousOn_const.mul ?_
      have htrans (s : ℝ) :
          ∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s),
              (Matrix.of fun i j : Fin k ↦ (airyKernel (x i) (x j)).re).det =
            ∫ y in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi (0 : ℝ)),
              (Matrix.of fun i j : Fin k ↦ (airyKernel ((y i + s : ℝ) : ℂ)
                ((y j + s : ℝ) : ℂ)).re).det := by
        have hpre : (fun y : Fin k → ℝ ↦ y + fun _ ↦ s) ⁻¹'
            Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s) =
            Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi (0 : ℝ)) := by
          ext y; simp
        have heq := (measurePreserving_add_right (volume : Measure (Fin k → ℝ))
          (fun _ : Fin k ↦ s)).setIntegral_preimage_emb
          (MeasurableEquiv.addRight (fun _ : Fin k ↦ s)).measurableEmbedding
          (fun x : Fin k → ℝ ↦ (Matrix.of fun i j : Fin k ↦ (airyKernel (x i) (x j)).re).det)
          (Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s))
        rw [hpre] at heq; exact heq.symm
      simp_rw [htrans]
      refine continuousOn_of_dominated
        (bound := fun y : Fin k → ℝ ↦
          (k : ℝ) ^ ((k : ℝ) / 2) * (B * Real.exp (-2 * (s₀ - 1))) ^ k *
            ∏ i : Fin k, Real.exp (-2 * 1 * y i))
        (fun s _ ↦ (measurable_det_kernel (K := fun u v ↦ (airyKernel ((u + s : ℝ) : ℂ)
          ((v + s : ℝ) : ℂ)).re) (continuous_re_airyKernel_uncurry.comp
          ((continuous_fst.add continuous_const).prodMk
            (continuous_snd.add continuous_const))).measurable).aestronglyMeasurable)
        (fun s hs ↦ Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs]
          refine abs_det_kernel_le_exp
            (K := fun u v ↦ (airyKernel ((u + s : ℝ) : ℂ) ((v + s : ℝ) : ℂ)).re)
            (B := B * Real.exp (-2 * (s₀ - 1))) (c := 1) (by positivity) fun i j ↦
            (abs_re_airyKernel_le_exp_one (y i + s) (y j + s)).trans ?_
          rw [mul_assoc B, ← Real.exp_add]; gcongr; linarith [mem_Ici.mp hs])
        ((integrable_prod_exp_pi k one_pos 0).const_mul _)
        (Eventually.of_forall fun y ↦ Continuous.continuousOn ?_)
      simp_rw [Matrix.det_apply]
      refine continuous_finsetSum Finset.univ fun σ _ ↦ Continuous.const_smul ?_ _
      refine continuous_finsetProd Finset.univ fun i _ ↦ ?_
      exact continuous_re_airyKernel_uncurry.comp
        ((continuous_const.add continuous_id).prodMk (continuous_const.add continuous_id))
    · refine (abs_fredholmTerm_le (B := B) (c := 1) (by positivity) one_pos
        continuous_re_airyKernel_uncurry.measurable
        fun u v _ _ ↦ abs_re_airyKernel_le_exp_one u v).trans ?_
      dsimp only [L]
      have hexp : Real.exp (-2 * 1 * s) ≤ Real.exp (-2 * 1 * (s₀ - 1)) :=
        Real.exp_le_exp.mpr (by linarith [mem_Ici.mp hs])
      gcongr
  exact hcont_on.continuousAt (Ici_mem_nhds (by linarith))

/-- **Fredholm determinant convergence transfer theorem**: if measurable kernels `K n` satisfy a
uniform exponential right-tail bound `|K n u v| ≤ B exp(-c(u + v))` on `[s, ∞)²` and converge
pointwise on `(s, ∞)²` to `(airyKernel u v).re`, and `N n → ∞`, then the truncated Fredholm
series of `K n` up to order `N n` converges to `airyFredholmSeries s`. -/
theorem tendsto_fredholm_of_tendsto_kernel {K : ℕ → ℝ → ℝ → ℝ} {N : ℕ → ℕ} {s B c : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hN : Tendsto N atTop atTop)
    (hK_meas : ∀ n, Measurable (Function.uncurry (K n)))
    (hK_bound : ∀ n u v, s ≤ u → s ≤ v → |K n u v| ≤ B * Real.exp (-c * (u + v)))
    (hK_lim : ∀ u v, s < u → s < v →
      Tendsto (fun n ↦ K n u v) atTop (𝓝 (airyKernel (u : ℂ) (v : ℂ)).re)) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range (N n + 1), (-1 : ℝ) ^ k / (k.factorial : ℝ) *
        ∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s),
          (Matrix.of fun i j : Fin k ↦ K n (x i) (x j)).det)
      atTop (𝓝 (airyFredholmSeries s)) := by
  let a : ℕ → ℕ → ℝ := fun n k ↦
    if k < N n + 1 then
      (-1 : ℝ) ^ k / (k.factorial : ℝ) *
        ∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s),
          (Matrix.of fun i j : Fin k ↦ K n (x i) (x j)).det
    else 0
  have hsum_eq (n : ℕ) :
      (∑ k ∈ Finset.range (N n + 1), (-1 : ℝ) ^ k / (k.factorial : ℝ) *
          ∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s),
            (Matrix.of fun i j : Fin k ↦ K n (x i) (x j)).det) = ∑' k : ℕ, a n k := by
    rw [tsum_eq_sum (s := Finset.range (N n + 1))]
    · exact Finset.sum_congr rfl fun k hk ↦ by
        dsimp only [a]; rw [ite_eq_left (Finset.mem_range.mp hk)]
    · intro k hk; dsimp only [a]
      rw [ite_eq_right]; intro h; exact absurd h (Finset.mem_range.not.mp hk)
  simp_rw [hsum_eq, airyFredholmSeries_def]
  let L : ℝ := B * (Real.exp (-2 * c * s) / (2 * c))
  refine tendsto_tsum_of_dominated_convergence (summable_hadamard_bound (by positivity : 0 ≤ L))
    (fun k ↦ ?_) (Eventually.of_forall fun n k ↦ ?_)
  · have hev : ∀ᶠ n in atTop, a n k = (-1 : ℝ) ^ k / (k.factorial : ℝ) *
        ∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s),
          (Matrix.of fun i j : Fin k ↦ K n (x i) (x j)).det := by
      filter_upwards [hN.eventually (eventually_ge_atTop k)] with n hn
      dsimp only [a]; rw [ite_eq_left (Nat.lt_succ_of_le hn)]
    refine Filter.Tendsto.congr' (hev.mono fun _ h ↦ h.symm)
      (Filter.Tendsto.const_mul ((-1 : ℝ) ^ k / (k.factorial : ℝ)) ?_)
    refine tendsto_integral_of_dominated_convergence
      (fun x : Fin k → ℝ ↦ (k : ℝ) ^ ((k : ℝ) / 2) * B ^ k * ∏ i : Fin k, Real.exp (-2 * c * x i))
      (fun n ↦ (measurable_det_kernel (hK_meas n)).aestronglyMeasurable)
      ((integrable_prod_exp_pi k hc s).const_mul _)
      (fun n ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)] with x hx
      rw [Real.norm_eq_abs]
      exact abs_det_kernel_le_exp hB.le fun i j ↦
        hK_bound n (x i) (x j) (le_of_lt (hx i (mem_univ i))) (le_of_lt (hx j (mem_univ j)))
    · filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)] with x hx
      simp_rw [Matrix.det_apply]
      refine tendsto_finsetSum Finset.univ fun σ _ ↦ Filter.Tendsto.const_smul ?_ _
      refine tendsto_finsetProd Finset.univ fun i _ ↦ ?_
      exact hK_lim (x (σ i)) (x i) (hx (σ i) (mem_univ _)) (hx i (mem_univ _))
  · dsimp only [a]
    split_ifs with hlt
    · exact abs_fredholmTerm_le hB.le hc (hK_meas n) (hK_bound n)
    · rw [norm_zero]
      exact div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)
        (pow_nonneg (by positivity) k)) (Nat.cast_nonneg _)

end ProbabilityTheory

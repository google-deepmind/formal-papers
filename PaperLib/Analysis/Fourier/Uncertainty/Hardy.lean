module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import TauCeti.Analysis.Complex.GrowthOrder
public import TauCeti.Analysis.Fourier.Inversion

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Hardy's Uncertainty Principle and Pólya's Fourier Positivity Criterion

This module develops the one-dimensional complex Fourier–Laplace transform, shifted-line
Plancherel and Parseval identities, Hardy's sharp three-regime uncertainty principle, and Pólya's
Fourier positivity criterion for even convex decreasing functions on `(0, ∞)`.

## Main declarations

* `MeasureTheory.fourierTransformC`: complex Fourier–Laplace transform
  `z ↦ ∫ x : ℝ, Complex.exp (Complex.I * z * x) * f x`, with basic algebraic, conjugation, and
  `bochnerFourier` bridge lemmas (`fourierTransformC_def`, `fourierTransformC_ofReal`,
  `fourierTransformC_zero`, `fourierTransformC_add`, `fourierTransformC_const_mul`,
  `fourierTransformC_conj_neg_conj`, `fourierTransformC_ofReal_eq_sqrt_two_pi_mul_bochnerFourier`).
* `MeasureTheory.integrable_cexp_I_mul_mul_of_gaussian_decay`,
  `MeasureTheory.norm_fourierTransformC_le_of_gaussian_decay`,
  `MeasureTheory.differentiable_fourierTransformC_of_gaussian_decay`,
  `MeasureTheory.orderLE_fourierTransformC_two_of_gaussian_decay`: entire extension,
  completed-square Gaussian growth bound, and growth order at most `2` under Gaussian decay.
* `MeasureTheory.horizontalLine`, `MeasureTheory.integral_norm_sq_fourierTransformC_horizontalLine`,
  `MeasureTheory.integral_norm_sq_eq_shifted_parseval`,
  `MeasureTheory.integral_norm_sq_le_shifted_fourier`: shifted-line Plancherel and Parseval
  identities along horizontal lines `Im z = a`.
* `MeasureTheory.hardy_uncertainty_eq`, `MeasureTheory.hardy_uncertainty_gt`,
  `MeasureTheory.exists_hardy_uncertainty_lt`, `MeasureTheory.hardy_uncertainty_eq_witness`: sharp
  three-regime Hardy uncertainty principle (`α * β = 1 / 4`, `α * β > 1 / 4`, `α * β < 1 / 4`) and
  Gaussian equality witness.
* `MeasureTheory.fourierTransformC_pos_of_even_convex_decreasing`,
  `MeasureTheory.fourierTransformC_pos_exp_neg_abs_witness`: Pólya's Fourier positivity criterion
  for even functions decreasing and strictly convex on `(0, ∞)`, with an exponential witness.

## References

* Chiara Amorino, Denis Belomestny, Vytautė Pilipauskaitė, Mark Podolskij, Shi-Yuan Zhou,
  *Polynomial rates via deconvolution for nonparametric estimation in McKean-Vlasov SDEs*,
  arXiv:2401.04667 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Complex Real Set Filter Topology
open scoped FourierTransform InnerProductSpace

namespace MeasureTheory

section ComplexFourierLaplace

/-- The complex Fourier–Laplace transform of `f : ℝ → ℂ` at `z : ℂ`:
`fourierTransformC f z = ∫ x : ℝ, Complex.exp (Complex.I * z * x) * f x`. -/
@[expose]
def fourierTransformC (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, Complex.exp (Complex.I * z * (x : ℂ)) * f x

/-- Definitional unfolding of `fourierTransformC`. -/
theorem fourierTransformC_def (f : ℝ → ℂ) (z : ℂ) :
    fourierTransformC f z = ∫ x : ℝ, Complex.exp (Complex.I * z * (x : ℂ)) * f x := rfl

/-- Evaluation of `fourierTransformC` on the real line agrees with Mathlib's `𝓕` at
`-u / (2π)`. -/
theorem fourierTransformC_ofReal (f : ℝ → ℂ) (u : ℝ) :
    fourierTransformC f (u : ℂ) = 𝓕 f (-u / (2 * Real.pi)) := by
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  rw [fourierTransformC_def, Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [RCLike.inner_apply, conj_trivial]; congr 2; push_cast; field_simp [hpi]

/-- `fourierTransformC` sends the zero function to zero. -/
@[simp]
theorem fourierTransformC_zero (z : ℂ) : fourierTransformC (0 : ℝ → ℂ) z = 0 := by
  simp [fourierTransformC_def]

/-- Additivity of `fourierTransformC` when both integrands are integrable. -/
theorem fourierTransformC_add {f g : ℝ → ℂ} {z : ℂ}
    (hf : Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * z * (x : ℂ)) * f x) volume)
    (hg : Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * z * (x : ℂ)) * g x) volume) :
    fourierTransformC (f + g) z = fourierTransformC f z + fourierTransformC g z := by
  simp only [fourierTransformC_def, Pi.add_apply, mul_add]
  exact integral_add hf hg

/-- Complex scalar homogeneity of `fourierTransformC`. -/
theorem fourierTransformC_const_mul (c : ℂ) (f : ℝ → ℂ) (z : ℂ) :
    fourierTransformC (fun x ↦ c * f x) z = c * fourierTransformC f z := by
  simp only [fourierTransformC_def]; rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only; ring

/-- Schwarz reflection symmetry of `fourierTransformC` for real-valued functions:
`fourierTransformC (fun x ↦ (g x : ℂ)) (-starRingEnd ℂ z) =
starRingEnd ℂ (fourierTransformC (fun x ↦ (g x : ℂ)) z)`. -/
theorem fourierTransformC_conj_neg_conj (g : ℝ → ℝ) (z : ℂ) :
    fourierTransformC (fun x ↦ (g x : ℂ)) (-starRingEnd ℂ z) =
      starRingEnd ℂ (fourierTransformC (fun x ↦ (g x : ℂ)) z) := by
  rw [fourierTransformC_def, fourierTransformC_def, ← integral_conj]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [map_mul, ← Complex.exp_conj, Complex.conj_ofReal]
  congr 2; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring

/-- Bridge between `fourierTransformC` on `ℝ` and `MeasureTheory.bochnerFourier`:
`fourierTransformC f (u : ℂ) = (Real.sqrt (2 * Real.pi) : ℂ) * bochnerFourier f (-u)`. -/
theorem fourierTransformC_ofReal_eq_sqrt_two_pi_mul_bochnerFourier (f : ℝ → ℂ) (u : ℝ) :
    fourierTransformC f (u : ℂ) = (Real.sqrt (2 * Real.pi) : ℂ) * bochnerFourier f (-u) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [bochnerFourier_def, Module.finrank_self ℝ, Nat.cast_one, fourierTransformC_def,
    Complex.real_smul, neg_div, Real.rpow_neg hpi.le, ← Real.sqrt_eq_rpow, ← mul_assoc,
    ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hpi), Complex.ofReal_one,
    one_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]; congr 2; push_cast; ring

end ComplexFourierLaplace

section GaussianGrowth

private lemma nonneg_of_gaussian_bound {f : ℝ → ℂ} {α C : ℝ}
    (hf : ∀ x : ℝ, ‖f x‖ ≤ C * Real.exp (-α * x ^ 2)) : 0 ≤ C := by
  have h0 := hf 0
  rw [sq, zero_mul, mul_zero, Real.exp_zero, mul_one] at h0
  exact (norm_nonneg (f 0)).trans h0

private lemma integrable_rexp_neg_mul_sq_add_mul {α : ℝ} (hα : 0 < α) (c : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (-α * x ^ 2 + c * x)) volume := by
  have hq : Integrable (fun x : ℝ ↦ Complex.exp (-(α : ℂ) * (x : ℂ) ^ 2 + (c : ℂ) * x + 0))
      volume := integrable_cexp_quadratic (b := (α : ℂ)) (by simpa using hα) (c : ℂ) 0
  refine hq.norm.congr (.of_forall fun x ↦ ?_)
  dsimp only; rw [Complex.norm_exp]
  have hre : (-(α : ℂ) * (x : ℂ) ^ 2 + (c : ℂ) * (x : ℂ) + 0).re = -α * x ^ 2 + c * x := by
    simp [sq]
  rw [hre]

/-- Under Gaussian decay `‖f x‖ ≤ C * exp (-α * x^2)` with `α > 0`, the Fourier–Laplace
integrand `x ↦ exp (I * z * x) * f x` is integrable for every `z : ℂ`. -/
theorem integrable_cexp_I_mul_mul_of_gaussian_decay {f : ℝ → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) {α C : ℝ} (hα : 0 < α)
    (hf : ∀ x : ℝ, ‖f x‖ ≤ C * Real.exp (-α * x ^ 2)) (z : ℂ) :
    Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * z * (x : ℂ)) * f x) volume := by
  have hcont : Continuous (fun x : ℝ ↦ Complex.exp (Complex.I * z * (x : ℂ))) := by fun_prop
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ Complex.exp (Complex.I * z * (x : ℂ)) * f x) volume :=
    hcont.aestronglyMeasurable.mul hf_meas
  refine ((integrable_rexp_neg_mul_sq_add_mul hα (-z.im)).const_mul C).mono' hmeas
    (.of_forall fun x ↦ ?_)
  rw [norm_mul, Complex.norm_exp, show (Complex.I * z * (x : ℂ)).re = -z.im * x by
    simp [Complex.mul_re]]
  calc Real.exp (-z.im * x) * ‖f x‖
      ≤ Real.exp (-z.im * x) * (C * Real.exp (-α * x ^ 2)) := by gcongr; exact hf x
    _ = C * Real.exp (-α * x ^ 2 + (-z.im) * x) := by rw [Real.exp_add]; ring

/-- Completing-the-square growth bound for the complex Fourier–Laplace transform under Gaussian
decay: `‖fourierTransformC f z‖ ≤ C * sqrt (π / α) * exp (z.im ^ 2 / (4 * α))`. -/
theorem norm_fourierTransformC_le_of_gaussian_decay {f : ℝ → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) {α C : ℝ} (hα : 0 < α)
    (hf : ∀ x : ℝ, ‖f x‖ ≤ C * Real.exp (-α * x ^ 2)) (z : ℂ) :
    ‖fourierTransformC f z‖ ≤ C * Real.sqrt (Real.pi / α) * Real.exp (z.im ^ 2 / (4 * α)) := by
  have hint := integrable_cexp_I_mul_mul_of_gaussian_decay hf_meas hα hf z
  have hdom := (integrable_rexp_neg_mul_sq_add_mul hα (-z.im)).const_mul C
  have hnorm_le : ‖fourierTransformC f z‖ ≤ ∫ x : ℝ, C * Real.exp (-α * x ^ 2 + (-z.im) * x) := by
    rw [fourierTransformC_def]
    refine (norm_integral_le_integral_norm _).trans (integral_mono hint.norm hdom fun x ↦ ?_)
    rw [norm_mul, Complex.norm_exp, show (Complex.I * z * (x : ℂ)).re = -z.im * x by
      simp [Complex.mul_re]]
    calc Real.exp (-z.im * x) * ‖f x‖
        ≤ Real.exp (-z.im * x) * (C * Real.exp (-α * x ^ 2)) := by gcongr; exact hf x
      _ = C * Real.exp (-α * x ^ 2 + (-z.im) * x) := by rw [Real.exp_add]; ring
  have hsq (x : ℝ) : Real.exp (-α * x ^ 2 + (-z.im) * x) =
      Real.exp (z.im ^ 2 / (4 * α)) * Real.exp (-α * (x + z.im / (2 * α)) ^ 2) := by
    rw [← Real.exp_add]; congr 1; field_simp [hα.ne']; ring
  have hshift : ∫ x : ℝ, Real.exp (-α * x ^ 2 + (-z.im) * x) =
      Real.exp (z.im ^ 2 / (4 * α)) * Real.sqrt (Real.pi / α) := by
    simp_rw [hsq, integral_const_mul]
    rw [integral_add_right_eq_self (fun x : ℝ ↦ Real.exp (-α * x ^ 2)), integral_gaussian]
  calc ‖fourierTransformC f z‖
      ≤ ∫ x : ℝ, C * Real.exp (-α * x ^ 2 + (-z.im) * x) := hnorm_le
    _ = C * ∫ x : ℝ, Real.exp (-α * x ^ 2 + (-z.im) * x) := integral_const_mul C _
    _ = C * Real.sqrt (Real.pi / α) * Real.exp (z.im ^ 2 / (4 * α)) := by rw [hshift]; ring

/-- Under Gaussian decay `‖f x‖ ≤ C * exp (-α * x^2)` (`α > 0`), `fourierTransformC f` is an
entire complex-differentiable function on `ℂ`. -/
theorem differentiable_fourierTransformC_of_gaussian_decay {f : ℝ → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) {α C : ℝ} (hα : 0 < α)
    (hf : ∀ x : ℝ, ‖f x‖ ≤ C * Real.exp (-α * x ^ 2)) :
    Differentiable ℂ (fourierTransformC f) := by
  intro z₀
  let F : ℂ → ℝ → ℂ := fun z x ↦ Complex.exp (Complex.I * z * (x : ℂ)) * f x
  let F' : ℂ → ℝ → ℂ := fun z x ↦
    Complex.I * (x : ℂ) * Complex.exp (Complex.I * z * (x : ℂ)) * f x
  let R : ℝ := ‖z₀‖ + 2
  let bound : ℝ → ℝ := fun x ↦
    C * (Real.exp (-α * x ^ 2 + R * x) + Real.exp (-α * x ^ 2 + (-R) * x))
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) volume := .of_forall fun z ↦
    (by fun_prop :
      Continuous (fun x : ℝ ↦ Complex.exp (Complex.I * z * (x : ℂ)))).aestronglyMeasurable.mul
      hf_meas
  have hF'_cont : Continuous (fun x : ℝ ↦
      Complex.I * (x : ℂ) * Complex.exp (Complex.I * z₀ * (x : ℂ))) := by fun_prop
  have hF'_meas : AEStronglyMeasurable (F' z₀) volume :=
    hF'_cont.aestronglyMeasurable.mul hf_meas
  have hbound_int : Integrable bound volume := ((integrable_rexp_neg_mul_sq_add_mul hα R).add
    (integrable_rexp_neg_mul_sq_add_mul hα (-R))).const_mul C
  have hdiff : ∀ᵐ x ∂volume, ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (F · x) (F' z x) z :=
    .of_forall fun x z _ ↦ by
      have hlin : HasDerivAt (fun w : ℂ ↦ Complex.I * w * (x : ℂ)) (Complex.I * (x : ℂ)) z :=
        (((hasDerivAt_id z).const_mul Complex.I).mul_const (x : ℂ)).congr_deriv (by ring)
      exact (hlin.cexp.mul_const (f x)).congr_deriv (by simp only [F']; ring)
  have hdom : ∀ᵐ x ∂volume, ∀ z ∈ Metric.ball z₀ 1, ‖F' z x‖ ≤ bound x := by
    refine .of_forall fun x z hz ↦ ?_
    have hz_le : |z.im| ≤ ‖z₀‖ + 1 := by
      have hdist : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      exact (Complex.abs_im_le_norm z).trans
        (by linarith [sub_add_cancel z z₀ ▸ norm_add_le (z - z₀) z₀])
    have him_x : -z.im * x ≤ (‖z₀‖ + 1) * |x| :=
      (le_abs_self _).trans
        (by rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_right hz_le (abs_nonneg _))
    have hexp_sum : Real.exp (-α * x ^ 2 + R * |x|) ≤
        Real.exp (-α * x ^ 2 + R * x) + Real.exp (-α * x ^ 2 + (-R) * x) := by
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]; exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [abs_of_neg hx, mul_neg, ← neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp, show (Complex.I * z * (x : ℂ)).re = -z.im * x by simp [Complex.mul_re]]
    calc |x| * Real.exp (-z.im * x) * ‖f x‖
        ≤ Real.exp |x| * Real.exp ((‖z₀‖ + 1) * |x|) * (C * Real.exp (-α * x ^ 2)) := by
          gcongr
          · linarith [Real.add_one_le_exp |x|]
          · exact hf x
      _ = C * Real.exp (-α * x ^ 2 + R * |x|) := by
          rw [mul_left_comm _ C, ← Real.exp_add, ← Real.exp_add]; dsimp only [R]; congr 2; ring
      _ ≤ C * (Real.exp (-α * x ^ 2 + R * x) + Real.exp (-α * x ^ 2 + (-R) * x)) :=
          mul_le_mul_of_nonneg_left hexp_sum (nonneg_of_gaussian_bound hf)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
    hF_meas (integrable_cexp_I_mul_mul_of_gaussian_decay hf_meas hα hf z₀) hF'_meas
    hdom hbound_int hdiff).2.differentiableAt

/-- Under Gaussian decay `‖f x‖ ≤ C * exp (-α * x^2)` (`α > 0`), `fourierTransformC f` has growth
order at most `2` (`TauCeti.OrderLE (fourierTransformC f) 2`). -/
theorem orderLE_fourierTransformC_two_of_gaussian_decay {f : ℝ → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) {α C : ℝ} (hα : 0 < α)
    (hf : ∀ x : ℝ, ‖f x‖ ≤ C * Real.exp (-α * x ^ 2)) :
    TauCeti.OrderLE (fourierTransformC f) 2 := by
  rw [TauCeti.orderLE_def]
  intro A' hA'
  have hO1 : fourierTransformC f =O[Bornology.cobounded ℂ]
      fun z : ℂ ↦ Real.exp ((4 * α)⁻¹ * ‖z‖ ^ (2 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound (C * Real.sqrt (Real.pi / α)) (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (norm_fourierTransformC_le_of_gaussian_decay hf_meas hα hf z).trans ?_
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (nonneg_of_gaussian_bound hf) (Real.sqrt_nonneg _))
    rw [Real.exp_le_exp, Real.rpow_ofNat, div_eq_inv_mul]
    have him : z.im ^ 2 ≤ ‖z‖ ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg z.im) (Complex.abs_im_le_norm z) 2
    gcongr
  exact hO1.trans (TauCeti.isBigO_exp_mul_norm_rpow (4 * α)⁻¹ hA')

end GaussianGrowth

section ShiftedParseval

/-- The horizontal line `{z : ℂ | z.im = a}` in the complex plane. -/
@[expose]
def horizontalLine (a : ℝ) : Set ℂ := {z : ℂ | z.im = a}

/-- Definitional unfolding of `horizontalLine`. -/
theorem horizontalLine_def (a : ℝ) : horizontalLine a = {z : ℂ | z.im = a} := rfl

/-- Membership characterization for `horizontalLine`. -/
@[simp, grind =]
theorem mem_horizontalLine_iff (a : ℝ) (z : ℂ) : z ∈ horizontalLine a ↔ z.im = a := Iff.rfl

/-- Positive membership witness for `horizontalLine`. -/
theorem horizontalLine_witness_mem (a : ℝ) : ((a : ℂ) * Complex.I) ∈ horizontalLine a := by simp

/-- Negative membership witness for `horizontalLine`. -/
theorem horizontalLine_witness_notMem (a : ℝ) :
    (((a + 1 : ℝ) : ℂ) * Complex.I) ∉ horizontalLine a := by simp

private lemma fourierTransformC_add_mul_I (f : ℝ → ℂ) (a y : ℝ) :
    fourierTransformC f ((y : ℂ) + (a : ℂ) * Complex.I) =
      (Real.sqrt (2 * Real.pi) : ℂ) *
        bochnerFourier (fun x : ℝ ↦ Real.exp (-a * x) • f x) (-y) := by
  rw [← fourierTransformC_ofReal_eq_sqrt_two_pi_mul_bochnerFourier, fourierTransformC_def,
    fourierTransformC_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [Complex.real_smul, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring_nf; simp only [Complex.I_sq]; ring

private lemma fourierTransformC_sub_mul_I (f : ℝ → ℂ) (a y : ℝ) :
    fourierTransformC f ((y : ℂ) - (a : ℂ) * Complex.I) =
      (Real.sqrt (2 * Real.pi) : ℂ) * bochnerFourier (fun x : ℝ ↦ Real.exp (a * x) • f x) (-y) := by
  simpa [sub_eq_add_neg, neg_mul, neg_neg] using fourierTransformC_add_mul_I f (-a) y

private lemma memLp_fourierTransformC_add_mul_I {f : ℝ → ℂ} {a : ℝ}
    (hf₁ : Integrable (fun x : ℝ ↦ Real.exp (-a * x) • f x) volume)
    (hf₂ : MemLp (fun x : ℝ ↦ Real.exp (-a * x) • f x) 2 volume) :
    MemLp (fun y : ℝ ↦ fourierTransformC f ((y : ℂ) + (a : ℂ) * Complex.I)) 2 volume := by
  have hsmul := ((hf₁.memLp_bochnerFourier_two hf₂).comp_measurePreserving
    (Measure.measurePreserving_neg volume)).const_smul (Real.sqrt (2 * Real.pi) : ℂ)
  exact hsmul.ae_eq (.of_forall fun y ↦ (fourierTransformC_add_mul_I f a y).symm)

/-- **Shifted-line Plancherel identity**: along the horizontal line `Im z = a`,
`∫ y, ‖fourierTransformC f (y + a * I)‖ ^ 2 = (2 * π) * ∫ x, exp (-2 * a * x) * ‖f x‖ ^ 2`. -/
theorem integral_norm_sq_fourierTransformC_horizontalLine {f : ℝ → ℂ} {a : ℝ}
    (hf₁ : Integrable (fun x : ℝ ↦ Real.exp (-a * x) • f x) volume)
    (hf₂ : MemLp (fun x : ℝ ↦ Real.exp (-a * x) • f x) 2 volume) :
    ∫ y : ℝ, ‖fourierTransformC f ((y : ℂ) + (a : ℂ) * Complex.I)‖ ^ 2 =
      (2 * Real.pi) * ∫ x : ℝ, Real.exp (-2 * a * x) * ‖f x‖ ^ 2 := by
  let g : ℝ → ℂ := fun x ↦ Real.exp (-a * x) • f x
  have hpt (y : ℝ) : ‖fourierTransformC f ((y : ℂ) + (a : ℂ) * Complex.I)‖ ^ 2 =
      (2 * Real.pi) * ‖bochnerFourier g (-y)‖ ^ 2 := by
    rw [fourierTransformC_add_mul_I, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  have hlhs : ∫ y : ℝ, ‖fourierTransformC f ((y : ℂ) + (a : ℂ) * Complex.I)‖ ^ 2 =
      (2 * Real.pi) * ∫ ξ : ℝ, ‖bochnerFourier g ξ‖ ^ 2 := by
    simp_rw [hpt, integral_const_mul]
    rw [integral_neg_eq_self (fun ξ : ℝ ↦ ‖bochnerFourier g ξ‖ ^ 2) volume]
  have hrhs : ∫ x : ℝ, ‖g x‖ ^ 2 = ∫ x : ℝ, Real.exp (-2 * a * x) * ‖f x‖ ^ 2 := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [g]; rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← Real.exp_natCast_mul]; congr 2; ring
  rw [hlhs, hf₁.integral_norm_sq_bochnerFourier_eq hf₂, hrhs]

/-- **Shifted-line Parseval identity**: if `x ↦ exp (±a * x) • f x` both belong to `L¹(ℝ) ∩ L²(ℝ)`,
then `∫ x, ‖f x‖ ^ 2 = (2 * π)⁻¹ * (∫ y, star (F (y - a * I)) * F (y + a * I)).re`. -/
theorem integral_norm_sq_eq_shifted_parseval {f : ℝ → ℂ} {a : ℝ}
    (hf_neg₁ : Integrable (fun x : ℝ ↦ Real.exp (-a * x) • f x) volume)
    (hf_pos₁ : Integrable (fun x : ℝ ↦ Real.exp (a * x) • f x) volume)
    (hf_neg₂ : MemLp (fun x : ℝ ↦ Real.exp (-a * x) • f x) 2 volume)
    (hf_pos₂ : MemLp (fun x : ℝ ↦ Real.exp (a * x) • f x) 2 volume) :
    ∫ x : ℝ, ‖f x‖ ^ 2 =
      (2 * Real.pi)⁻¹ *
        (∫ y : ℝ, starRingEnd ℂ (fourierTransformC f ((y : ℂ) - (a : ℂ) * Complex.I)) *
          fourierTransformC f ((y : ℂ) + (a : ℂ) * Complex.I)).re := by
  let g₁ : ℝ → ℂ := fun x ↦ Real.exp (a * x) • f x
  let g₂ : ℝ → ℂ := fun x ↦ Real.exp (-a * x) • f x
  have hsq : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  have hprod (y : ℝ) :
      starRingEnd ℂ (fourierTransformC f ((y : ℂ) - (a : ℂ) * Complex.I)) *
        fourierTransformC f ((y : ℂ) + (a : ℂ) * Complex.I) =
      ((2 * Real.pi : ℝ) : ℂ) * ⟪bochnerFourier g₁ (-y), bochnerFourier g₂ (-y)⟫_ℂ := by
    rw [fourierTransformC_sub_mul_I, fourierTransformC_add_mul_I, map_mul, Complex.conj_ofReal,
      RCLike.inner_apply]
    calc ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * starRingEnd ℂ (bochnerFourier g₁ (-y)) *
          (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * bochnerFourier g₂ (-y))
        = (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) *
            (bochnerFourier g₂ (-y) * starRingEnd ℂ (bochnerFourier g₁ (-y))) := by ring
      _ = ((2 * Real.pi : ℝ) : ℂ) * (bochnerFourier g₂ (-y) * star (bochnerFourier g₁ (-y))) := by
          rw [hsq]; rfl
  have hlhs :
      ∫ y : ℝ, starRingEnd ℂ (fourierTransformC f ((y : ℂ) - (a : ℂ) * Complex.I)) *
        fourierTransformC f ((y : ℂ) + (a : ℂ) * Complex.I) =
      ((2 * Real.pi : ℝ) : ℂ) * ∫ ξ : ℝ, ⟪bochnerFourier g₁ ξ, bochnerFourier g₂ ξ⟫_ℂ := by
    simp_rw [hprod, integral_const_mul]
    exact congrArg _ (integral_neg_eq_self
      (fun ξ : ℝ ↦ ⟪bochnerFourier g₁ ξ, bochnerFourier g₂ ξ⟫_ℂ) volume)
  have hrhs : ∫ x : ℝ, ⟪g₁ x, g₂ x⟫_ℂ = ((∫ x : ℝ, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    have hpt (x : ℝ) : ⟪g₁ x, g₂ x⟫_ℂ = ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [g₁, g₂]
      rw [RCLike.inner_apply, Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]
      have hexp : Real.exp (-a * x) * Real.exp (a * x) = 1 := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
      calc (Complex.ofReal (Real.exp (-a * x)) * f x) *
            (Complex.ofReal (Real.exp (a * x)) * starRingEnd ℂ (f x))
          = ((Real.exp (-a * x) * Real.exp (a * x) : ℝ) : ℂ) * (f x * starRingEnd ℂ (f x)) := by
              push_cast; ring
        _ = ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
              rw [hexp, Complex.ofReal_one, one_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq,
                Complex.ofReal_pow]
    simp_rw [hpt]; exact integral_ofReal
  rw [hlhs, hf_pos₁.integral_inner_bochnerFourier_eq hf_pos₂ hf_neg₁ hf_neg₂, hrhs,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [hpi]

/-- **Shifted-line $L^2$ upper bound**: under the hypotheses of
`integral_norm_sq_eq_shifted_parseval`,
`∫ x, ‖f x‖ ^ 2 ≤ (4 * π)⁻¹ * (∫ y, ‖F (y - a * I)‖ ^ 2 + ∫ y, ‖F (y + a * I)‖ ^ 2)`. -/
theorem integral_norm_sq_le_shifted_fourier {f : ℝ → ℂ} {a : ℝ}
    (hf_neg₁ : Integrable (fun x : ℝ ↦ Real.exp (-a * x) • f x) volume)
    (hf_pos₁ : Integrable (fun x : ℝ ↦ Real.exp (a * x) • f x) volume)
    (hf_neg₂ : MemLp (fun x : ℝ ↦ Real.exp (-a * x) • f x) 2 volume)
    (hf_pos₂ : MemLp (fun x : ℝ ↦ Real.exp (a * x) • f x) 2 volume) :
    ∫ x : ℝ, ‖f x‖ ^ 2 ≤
      (4 * Real.pi)⁻¹ *
        ((∫ y : ℝ, ‖fourierTransformC f ((y : ℂ) - (a : ℂ) * Complex.I)‖ ^ 2) +
          (∫ y : ℝ, ‖fourierTransformC f ((y : ℂ) + (a : ℂ) * Complex.I)‖ ^ 2)) := by
  have hf_pos₁' : Integrable (fun x : ℝ ↦ Real.exp (-(-a) * x) • f x) volume := by
    simpa only [neg_neg] using hf_pos₁
  have hf_pos₂' : MemLp (fun x : ℝ ↦ Real.exp (-(-a) * x) • f x) 2 volume := by
    simpa only [neg_neg] using hf_pos₂
  have hneg_mem :
      MemLp (fun y : ℝ ↦ fourierTransformC f ((y : ℂ) - (a : ℂ) * Complex.I)) 2 volume := by
    simpa only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using
      memLp_fourierTransformC_add_mul_I hf_pos₁' hf_pos₂'
  have hpos_mem :
      MemLp (fun y : ℝ ↦ fourierTransformC f ((y : ℂ) + (a : ℂ) * Complex.I)) 2 volume :=
    memLp_fourierTransformC_add_mul_I hf_neg₁ hf_neg₂
  have hint_prod : Integrable (fun y : ℝ ↦
      starRingEnd ℂ (fourierTransformC f ((y : ℂ) - (a : ℂ) * Complex.I)) *
        fourierTransformC f ((y : ℂ) + (a : ℂ) * Complex.I)) volume := by
    have h1 : MemLp
        (fun y : ℝ ↦ starRingEnd ℂ (fourierTransformC f ((y : ℂ) - (a : ℂ) * Complex.I)))
        2 volume := MemLp.mono hneg_mem
      (Complex.continuous_conj.comp_aestronglyMeasurable hneg_mem.aestronglyMeasurable)
      (.of_forall fun y ↦ by simp)
    exact (hpos_mem.integrable_mul h1).congr (.of_forall fun y ↦ mul_comm _ _)
  have hint_sq1 : Integrable
      (fun y : ℝ ↦ ‖fourierTransformC f ((y : ℂ) - (a : ℂ) * Complex.I)‖ ^ 2) volume := by
    simpa [← Real.norm_eq_abs] using hneg_mem.integrable_norm_pow two_ne_zero
  have hint_sq2 : Integrable
      (fun y : ℝ ↦ ‖fourierTransformC f ((y : ℂ) + (a : ℂ) * Complex.I)‖ ^ 2) volume := by
    simpa [← Real.norm_eq_abs] using hpos_mem.integrable_norm_pow two_ne_zero
  have hle : ∫ y : ℝ, (starRingEnd ℂ (fourierTransformC f ((y : ℂ) - (a : ℂ) * Complex.I)) *
        fourierTransformC f ((y : ℂ) + (a : ℂ) * Complex.I)).re ≤
      ((∫ y : ℝ, ‖fourierTransformC f ((y : ℂ) - (a : ℂ) * Complex.I)‖ ^ 2) +
        (∫ y : ℝ, ‖fourierTransformC f ((y : ℂ) + (a : ℂ) * Complex.I)‖ ^ 2)) / 2 := by
    rw [← integral_add hint_sq1 hint_sq2, ← integral_div]
    refine integral_mono (Complex.reCLM.integrable_comp hint_prod)
      ((hint_sq1.add hint_sq2).div_const 2) fun y ↦ ?_
    calc (starRingEnd ℂ (fourierTransformC f ((y : ℂ) - (a : ℂ) * Complex.I)) *
          fourierTransformC f ((y : ℂ) + (a : ℂ) * Complex.I)).re
        ≤ ‖fourierTransformC f ((y : ℂ) - (a : ℂ) * Complex.I)‖ *
            ‖fourierTransformC f ((y : ℂ) + (a : ℂ) * Complex.I)‖ := by
          refine (Complex.re_le_norm _).trans_eq ?_; rw [norm_mul, Complex.norm_conj]
      _ ≤ (‖fourierTransformC f ((y : ℂ) - (a : ℂ) * Complex.I)‖ ^ 2 +
            ‖fourierTransformC f ((y : ℂ) + (a : ℂ) * Complex.I)‖ ^ 2) / 2 := by
          linarith [sq_nonneg (‖fourierTransformC f ((y : ℂ) - (a : ℂ) * Complex.I)‖ -
            ‖fourierTransformC f ((y : ℂ) + (a : ℂ) * Complex.I)‖)]
  have hre_int :
      (∫ y : ℝ, starRingEnd ℂ (fourierTransformC f ((y : ℂ) - (a : ℂ) * Complex.I)) *
        fourierTransformC f ((y : ℂ) + (a : ℂ) * Complex.I)).re =
      ∫ y : ℝ, (starRingEnd ℂ (fourierTransformC f ((y : ℂ) - (a : ℂ) * Complex.I)) *
        fourierTransformC f ((y : ℂ) + (a : ℂ) * Complex.I)).re :=
    (Complex.reCLM.integral_comp_comm hint_prod).symm
  rw [integral_norm_sq_eq_shifted_parseval hf_neg₁ hf_pos₁ hf_neg₂ hf_pos₂, hre_int]
  calc (2 * Real.pi)⁻¹ *
      ∫ y : ℝ, (starRingEnd ℂ (fourierTransformC f ((y : ℂ) - (a : ℂ) * Complex.I)) *
        fourierTransformC f ((y : ℂ) + (a : ℂ) * Complex.I)).re
      ≤ (2 * Real.pi)⁻¹ * (((∫ y : ℝ, ‖fourierTransformC f ((y : ℂ) - (a : ℂ) * Complex.I)‖ ^ 2) +
          (∫ y : ℝ, ‖fourierTransformC f ((y : ℂ) + (a : ℂ) * Complex.I)‖ ^ 2)) / 2) := by gcongr
    _ = (4 * Real.pi)⁻¹ * ((∫ y : ℝ, ‖fourierTransformC f ((y : ℂ) - (a : ℂ) * Complex.I)‖ ^ 2) +
          (∫ y : ℝ, ‖fourierTransformC f ((y : ℂ) + (a : ℂ) * Complex.I)‖ ^ 2)) := by ring

end ShiftedParseval

section HardyUncertainty

private lemma norm_cexp_mul_fourierTransformC_le_quadrantI {f : ℝ → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) {α β C : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hC : 0 ≤ C) (hαβ : α * β = 1 / 4) (hf : ∀ x : ℝ, ‖f x‖ ≤ C * Real.exp (-α * x ^ 2))
    (hFf : ∀ u : ℝ, ‖fourierTransformC f u‖ ≤ C * Real.exp (-β * u ^ 2)) {z : ℂ}
    (hz_re : 0 ≤ z.re) (hz_im : 0 ≤ z.im) :
    ‖Complex.exp ((β : ℂ) * z ^ 2) * fourierTransformC f z‖ ≤
      max C (C * Real.sqrt (Real.pi / α)) := by
  let F : ℂ → ℂ := fourierTransformC f
  let M : ℝ := C * Real.sqrt (Real.pi / α)
  let K : ℝ := max C M
  have hF_diff := differentiable_fourierTransformC_of_gaussian_decay hf_meas hα hf
  have hM_nn : 0 ≤ M := mul_nonneg hC (Real.sqrt_nonneg _)
  have h4α : (4 * α)⁻¹ = β :=
    inv_eq_iff_eq_inv.mpr (eq_inv_of_mul_eq_one_left (by linarith [hαβ] : (4 * α) * β = 1))
  have h_sector (δ : ℝ) (hδ_pos : 0 < δ) (hδ_lt : δ < Real.pi / 2)
      (w : ℂ) (hw_re : 0 < w.re) (hw_im : 0 ≤ w.im) (hw_arg : w.arg ≤ Real.pi / 2 - δ) :
      ‖Complex.exp ((β : ℂ) * (1 + Complex.I * (Real.tan δ : ℂ)) * w ^ 2) * F w‖ ≤ K := by
    let c₀ : ℂ := 1 + Complex.I * (Real.tan δ : ℂ)
    let G : ℂ → ℂ := fun z ↦ Complex.exp ((β : ℂ) * c₀ * z ^ 2) * F z
    have hG_diff : Differentiable ℂ G := (Differentiable.cexp (by fun_prop)).mul hF_diff
    have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re
    let ζ : ℂ := Complex.log w
    have hζ0 : 0 ≤ ζ.im := by rw [Complex.log_im]; exact Complex.arg_nonneg_iff.mpr hw_im
    have hζ1 : ζ.im ≤ Real.pi / 2 - δ := by simpa [ζ, Complex.log_im] using hw_arg
    have hstrip : ‖(G ∘ Complex.exp) ζ‖ ≤ K := by
      refine PhragmenLindelof.horizontal_strip
        ((hG_diff.comp Complex.differentiable_exp).diffContOnCl) ?_ ?_ ?_ hζ0 hζ1
      · refine ⟨2, ?_, β * ‖c₀‖ + β, Asymptotics.IsBigO.of_bound M (.of_forall fun η ↦ ?_)⟩
        · calc (2 : ℝ) = Real.pi / (Real.pi / 2) := by field_simp [Real.pi_ne_zero]
            _ < Real.pi / (Real.pi / 2 - δ - 0) := by
                rw [sub_zero]
                exact div_lt_div_of_pos_left Real.pi_pos (sub_pos.mpr hδ_lt) (sub_lt_self _ hδ_pos)
        · have hexp_2 : (Real.exp η.re) ^ 2 ≤ Real.exp (2 * |η.re|) := by
            rw [← Real.exp_natCast_mul]; simp only [Nat.cast_ofNat, Real.exp_le_exp]
            exact mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two
          have hexp_im : (Complex.exp η).im ^ 2 ≤ Real.exp (2 * |η.re|) := by
            have h1 : |(Complex.exp η).im| ≤ Real.exp η.re :=
              (Complex.abs_im_le_norm _).trans_eq (Complex.norm_exp η)
            calc (Complex.exp η).im ^ 2 = |(Complex.exp η).im| ^ 2 := (sq_abs _).symm
              _ ≤ (Real.exp η.re) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
              _ ≤ Real.exp (2 * |η.re|) := hexp_2
          have hre_bd : ((β : ℂ) * c₀ * (Complex.exp η) ^ 2).re ≤
              β * ‖c₀‖ * Real.exp (2 * |η.re|) := by
            refine (Complex.re_le_norm _).trans ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le, norm_pow,
              Complex.norm_exp]
            exact mul_le_mul_of_nonneg_left hexp_2 (mul_nonneg hβ.le (norm_nonneg c₀))
          have hF_bd : ‖F (Complex.exp η)‖ ≤ M * Real.exp (β * Real.exp (2 * |η.re|)) := by
            refine (norm_fourierTransformC_le_of_gaussian_decay hf_meas hα hf _).trans ?_
            refine mul_le_mul_of_nonneg_left ?_ hM_nn
            rw [Real.exp_le_exp, div_eq_inv_mul, h4α]
            exact mul_le_mul_of_nonneg_left hexp_im hβ.le
          rw [Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le]
          dsimp only [G]; rw [norm_mul, Complex.norm_exp]
          calc Real.exp ((β : ℂ) * c₀ * (Complex.exp η) ^ 2).re * ‖F (Complex.exp η)‖
              ≤ Real.exp (β * ‖c₀‖ * Real.exp (2 * |η.re|)) *
                  (M * Real.exp (β * Real.exp (2 * |η.re|))) := by gcongr
            _ = M * Real.exp ((β * ‖c₀‖ + β) * Real.exp (2 * |η.re|)) := by
                rw [mul_left_comm _ M, ← Real.exp_add]; congr 2; ring
      · intro η hη
        have hη_eq : Complex.exp η = (Real.exp η.re : ℂ) := by
          rw [← Complex.re_add_im η, hη]; simp [Complex.ofReal_exp]
        rw [Function.comp_apply, hη_eq]; dsimp only [G]; rw [norm_mul, Complex.norm_exp]
        have hre0 : ((β : ℂ) * c₀ * ((Real.exp η.re : ℂ) ^ 2)).re = β * (Real.exp η.re) ^ 2 := by
          rw [mul_right_comm (β : ℂ) c₀, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
            Complex.re_ofReal_mul]
          dsimp only [c₀]; simp
        rw [hre0]
        calc Real.exp (β * (Real.exp η.re) ^ 2) * ‖F (Real.exp η.re : ℂ)‖
            ≤ Real.exp (β * (Real.exp η.re) ^ 2) * (C * Real.exp (-β * (Real.exp η.re) ^ 2)) := by
              gcongr; exact hFf (Real.exp η.re)
          _ = C := by
              rw [mul_left_comm _ C, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero,
                mul_one]
          _ ≤ K := le_max_left _ _
      · intro η hη
        let r : ℝ := Real.exp η.re
        have hcos_pos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hδ_lt⟩
        have hη_exp : Complex.exp η =
            (r : ℂ) * ((Real.sin δ : ℂ) + Complex.I * (Real.cos δ : ℂ)) := by
          rw [← Complex.re_add_im η, hη, Complex.exp_add, Complex.ofReal_exp, Complex.exp_mul_I,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two_sub,
            Real.sin_pi_div_two_sub, mul_comm _ Complex.I]
        have hre_quad : ((β : ℂ) * c₀ * (Complex.exp η) ^ 2).re = -β * r ^ 2 := by
          rw [hη_exp]
          have hc0_re : (c₀ * (((Real.sin δ : ℂ) + Complex.I * (Real.cos δ : ℂ)) ^ 2)).re = -1 := by
            dsimp only [c₀]
            simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
              Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
              Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add]
            rw [Real.tan_eq_sin_div_cos]
            have hsc : Real.sin δ ^ 2 + Real.cos δ ^ 2 = 1 := Real.sin_sq_add_cos_sq δ
            field_simp [hcos_pos.ne']; linarith
          have hpull : (β : ℂ) * c₀ *
              (((r : ℂ) * ((Real.sin δ : ℂ) + Complex.I * (Real.cos δ : ℂ))) ^ 2) =
              ((β * r ^ 2 : ℝ) : ℂ) *
                (c₀ * (((Real.sin δ : ℂ) + Complex.I * (Real.cos δ : ℂ)) ^ 2)) := by
            push_cast; ring
          rw [hpull, Complex.re_ofReal_mul, hc0_re]; ring
        have him_quad : (Complex.exp η).im ^ 2 = r ^ 2 * Real.cos δ ^ 2 := by
          rw [hη_exp]
          simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, zero_add, sq]; ring
        rw [Function.comp_apply]; dsimp only [G]; rw [norm_mul, Complex.norm_exp, hre_quad]
        have hF_bd : ‖F (Complex.exp η)‖ ≤ M * Real.exp (β * r ^ 2 * Real.cos δ ^ 2) := by
          refine (norm_fourierTransformC_le_of_gaussian_decay hf_meas hα hf _).trans ?_
          rw [him_quad, show r ^ 2 * Real.cos δ ^ 2 / (4 * α) = β * r ^ 2 * Real.cos δ ^ 2 by
            rw [div_eq_inv_mul, h4α]; ring]
        have hcos_le : Real.cos δ ^ 2 ≤ 1 := by
          nlinarith [Real.sin_sq_add_cos_sq δ, sq_nonneg (Real.sin δ)]
        calc Real.exp (-β * r ^ 2) * ‖F (Complex.exp η)‖
            ≤ Real.exp (-β * r ^ 2) * (M * Real.exp (β * r ^ 2 * Real.cos δ ^ 2)) := by gcongr
          _ = M * Real.exp (β * r ^ 2 * (Real.cos δ ^ 2 - 1)) := by
              rw [mul_left_comm _ M, ← Real.exp_add]; congr 2; ring
          _ ≤ M * Real.exp 0 := by
              gcongr; exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hβ.le (sq_nonneg r))
                (by linarith)
          _ ≤ K := by rw [Real.exp_zero, mul_one]; exact le_max_right C M
    have hζ_exp : Complex.exp ζ = w := Complex.exp_log hw_ne
    simpa [G, c₀, Function.comp_apply, hζ_exp] using hstrip
  have h_open (w : ℂ) (hw_re : 0 < w.re) (hw_im : 0 < w.im) :
      ‖Complex.exp ((β : ℂ) * w ^ 2) * F w‖ ≤ K := by
    have hw_arg_lt : w.arg < Real.pi / 2 := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hw_re)
    let δ₀ : ℝ := (Real.pi / 2 - w.arg) / 2
    have htan : ContinuousAt Real.tan 0 := Real.continuousAt_tan.mpr (by simp [Real.cos_zero])
    have hcont : ContinuousAt (fun δ : ℝ ↦
        ‖Complex.exp ((β : ℂ) * (1 + Complex.I * (Real.tan δ : ℂ)) * w ^ 2) * F w‖) 0 :=
      (((continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul
        (Complex.continuous_ofReal.continuousAt.comp htan)))).mul continuousAt_const).cexp.mul
        continuousAt_const).norm
    have hlim : Tendsto (fun δ : ℝ ↦
        ‖Complex.exp ((β : ℂ) * (1 + Complex.I * (Real.tan δ : ℂ)) * w ^ 2) * F w‖)
        (𝓝[>] 0) (𝓝 ‖Complex.exp ((β : ℂ) * w ^ 2) * F w‖) := by
      simpa [Real.tan_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (by dsimp only [δ₀]; linarith : 0 < δ₀)] with δ hδ
    have hw_arg_nn : 0 ≤ w.arg := Complex.arg_nonneg_iff.mpr hw_im.le
    exact h_sector δ hδ.1 (by dsimp only [δ₀] at hδ; linarith [hδ.1, hδ.2]) w hw_re hw_im.le
      (by dsimp only [δ₀] at hδ; linarith [hδ.1, hδ.2])
  have hΦ_cont : Continuous (fun w : ℂ ↦ ‖Complex.exp ((β : ℂ) * w ^ 2) * F w‖) :=
    Continuous.norm ((Continuous.cexp (by fun_prop)).mul hF_diff.continuous)
  have hcl : z ∈ closure (Ioi (0 : ℝ) ×ℂ Ioi (0 : ℝ)) := by
    rw [Complex.closure_reProdIm, closure_Ioi]; exact ⟨hz_re, hz_im⟩
  refine closure_minimal ?_ (isClosed_Iic.preimage hΦ_cont) hcl
  intro w hw
  exact h_open w hw.1 hw.2

private lemma fourierTransformC_conj_fun (f : ℝ → ℂ) (w : ℂ) :
    fourierTransformC (fun x : ℝ ↦ starRingEnd ℂ (f x)) w =
      starRingEnd ℂ (fourierTransformC f (-starRingEnd ℂ w)) := by
  rw [fourierTransformC_def, fourierTransformC_def, ← integral_conj]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [map_mul, ← Complex.exp_conj]; congr 2
  simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_conj]; ring

private lemma fourierTransformC_neg_fun (f : ℝ → ℂ) (w : ℂ) :
    fourierTransformC (fun x : ℝ ↦ f (-x)) w = fourierTransformC f (-w) := by
  rw [fourierTransformC_def, fourierTransformC_def, ← integral_neg_eq_self _ volume]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [neg_neg]; congr 2; push_cast; ring

private lemma fourierTransformC_gaussian_of_pos {a : ℝ} (ha : 0 < a) (u : ℝ) :
    fourierTransformC (fun x : ℝ ↦ Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)) (u : ℂ) =
      (Real.sqrt (Real.pi / a) : ℂ) * Complex.exp (-((4 * a)⁻¹ : ℂ) * (u : ℂ) ^ 2) := by
  rw [fourierTransformC_def, fourierIntegral_gaussian (b := (a : ℂ)) (by simpa using ha)]
  have hsqrt : ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (Real.pi / a) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_div,
      ← Complex.ofReal_cpow (div_pos Real.pi_pos ha).le, ← Real.sqrt_eq_rpow]
  rw [hsqrt, show -(u : ℂ) ^ 2 / (4 * (a : ℂ)) = -((4 * a)⁻¹ : ℂ) * (u : ℂ) ^ 2 by ring]

private lemma norm_cexp_mul_fourierTransformC_le_right {f : ℝ → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) {α β C : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hC : 0 ≤ C) (hαβ : α * β = 1 / 4) (hf : ∀ x : ℝ, ‖f x‖ ≤ C * Real.exp (-α * x ^ 2))
    (hFf : ∀ u : ℝ, ‖fourierTransformC f u‖ ≤ C * Real.exp (-β * u ^ 2)) {z : ℂ}
    (hz_re : 0 ≤ z.re) :
    ‖Complex.exp ((β : ℂ) * z ^ 2) * fourierTransformC f z‖ ≤
      max C (C * Real.sqrt (Real.pi / α)) := by
  rcases le_total 0 z.im with hz_im | hz_im
  · exact norm_cexp_mul_fourierTransformC_le_quadrantI hf_meas hα hβ hC hαβ hf hFf hz_re hz_im
  · let g : ℝ → ℂ := fun x ↦ starRingEnd ℂ (f (-x))
    have hg_meas : AEStronglyMeasurable g volume :=
      Complex.continuous_conj.comp_aestronglyMeasurable
        (hf_meas.comp_measurePreserving (Measure.measurePreserving_neg volume))
    have hfg (w : ℂ) : fourierTransformC g w =
        starRingEnd ℂ (fourierTransformC f (starRingEnd ℂ w)) := by
      dsimp only [g]; rw [fourierTransformC_conj_fun, fourierTransformC_neg_fun]; simp
    have hq1 := norm_cexp_mul_fourierTransformC_le_quadrantI hg_meas hα hβ hC hαβ
      (fun x ↦ by dsimp only [g]; simpa [Complex.norm_conj] using hf (-x))
      (fun u ↦ by rw [hfg u]; simpa [Complex.norm_conj] using hFf u)
      (show 0 ≤ (starRingEnd ℂ z).re by simpa using hz_re)
      (show 0 ≤ (starRingEnd ℂ z).im by simpa using hz_im)
    have hconj : ‖Complex.exp ((β : ℂ) * z ^ 2) * fourierTransformC f z‖ =
        ‖Complex.exp ((β : ℂ) * (starRingEnd ℂ z) ^ 2) *
          fourierTransformC g (starRingEnd ℂ z)‖ := by
      rw [hfg, Complex.conj_conj, ← Complex.norm_conj (Complex.exp ((β : ℂ) * z ^ 2) *
        fourierTransformC f z), map_mul, ← Complex.exp_conj, map_mul, map_pow, Complex.conj_ofReal]
    exact hconj ▸ hq1

private lemma norm_cexp_mul_fourierTransformC_le_all {f : ℝ → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) {α β C : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hC : 0 ≤ C) (hαβ : α * β = 1 / 4) (hf : ∀ x : ℝ, ‖f x‖ ≤ C * Real.exp (-α * x ^ 2))
    (hFf : ∀ u : ℝ, ‖fourierTransformC f u‖ ≤ C * Real.exp (-β * u ^ 2)) (z : ℂ) :
    ‖Complex.exp ((β : ℂ) * z ^ 2) * fourierTransformC f z‖ ≤
      max C (C * Real.sqrt (Real.pi / α)) := by
  rcases le_total 0 z.re with hz_re | hz_re
  · exact norm_cexp_mul_fourierTransformC_le_right hf_meas hα hβ hC hαβ hf hFf hz_re
  · let g : ℝ → ℂ := fun x ↦ f (-x)
    have hg_meas : AEStronglyMeasurable g volume :=
      hf_meas.comp_measurePreserving (Measure.measurePreserving_neg volume)
    have hfg (w : ℂ) : fourierTransformC g w = fourierTransformC f (-w) := by
      dsimp only [g]; exact fourierTransformC_neg_fun f w
    have hr := norm_cexp_mul_fourierTransformC_le_right hg_meas hα hβ hC hαβ
      (fun x ↦ by dsimp only [g]; simpa [neg_sq] using hf (-x))
      (fun u ↦ by rw [hfg u]; simpa using hFf (-u))
      (show 0 ≤ (-z).re by simpa using hz_re)
    rwa [hfg (-z), neg_neg, neg_sq] at hr

/-- **Hardy's uncertainty principle (critical equality regime `α * β = 1 / 4`)**:
if `f : ℝ → ℂ` satisfies `‖f x‖ ≤ C * exp (-α * x^2)` and
`‖fourierTransformC f u‖ ≤ C * exp (-β * u^2)` with `α > 0`, `β > 0`, and `α * β = 1 / 4`, then
`f` equals a scalar multiple of `x ↦ exp (-α * x^2)` almost everywhere. -/
theorem hardy_uncertainty_eq {f : ℝ → ℂ} (hf_meas : AEStronglyMeasurable f volume)
    {α β C : ℝ} (hα : 0 < α) (hβ : 0 < β) (hC : 0 ≤ C) (hαβ : α * β = 1 / 4)
    (hf : ∀ x : ℝ, ‖f x‖ ≤ C * Real.exp (-α * x ^ 2))
    (hFf : ∀ u : ℝ, ‖fourierTransformC f u‖ ≤ C * Real.exp (-β * u ^ 2)) :
    ∃ A : ℂ, f =ᵐ[volume] fun x : ℝ ↦ A * Complex.exp (-(α : ℂ) * (x : ℂ) ^ 2) := by
  let F : ℂ → ℂ := fourierTransformC f
  let H : ℂ → ℂ := fun z ↦ Complex.exp ((β : ℂ) * z ^ 2) * F z
  have hH_diff : Differentiable ℂ H := (Differentiable.cexp (by fun_prop)).mul
    (differentiable_fourierTransformC_of_gaussian_decay hf_meas hα hf)
  have hH_bdd : Bornology.IsBounded (Set.range H) := isBounded_iff_forall_norm_le.mpr
    ⟨max C (C * Real.sqrt (Real.pi / α)), by
      rintro _ ⟨z, rfl⟩; exact norm_cexp_mul_fourierTransformC_le_all hf_meas hα hβ hC hαβ hf hFf z⟩
  obtain ⟨c₀, hc₀⟩ := hH_diff.exists_const_forall_eq_of_bounded hH_bdd
  have hc₀_eq (z : ℂ) : F z = c₀ * Complex.exp (-(β : ℂ) * z ^ 2) := by
    have hz : Complex.exp ((β : ℂ) * z ^ 2) * F z = c₀ := hc₀ z
    calc F z = Complex.exp (-(β : ℂ) * z ^ 2) * (Complex.exp ((β : ℂ) * z ^ 2) * F z) := by
          rw [← mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, one_mul]
      _ = c₀ * Complex.exp (-(β : ℂ) * z ^ 2) := by rw [hz, mul_comm]
  let S : ℝ := Real.sqrt (Real.pi / α)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (div_pos Real.pi_pos hα)
  let A : ℂ := c₀ / (S : ℂ)
  refine ⟨A, ?_⟩
  let g : ℝ → ℂ := fun x : ℝ ↦ A * Complex.exp (-(α : ℂ) * (x : ℂ) ^ 2)
  have h4α : (4 * α)⁻¹ = β :=
    inv_eq_iff_eq_inv.mpr (eq_inv_of_mul_eq_one_left (by linarith [hαβ] : (4 * α) * β = 1))
  have hg_fourier (u : ℝ) : fourierTransformC g (u : ℂ) = F (u : ℂ) := by
    dsimp only [g]
    rw [fourierTransformC_const_mul, fourierTransformC_gaussian_of_pos hα u, ← mul_assoc,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hS_pos.ne'),
      show ((4 * α)⁻¹ : ℂ) = (β : ℂ) by exact_mod_cast h4α, hc₀_eq u]
  let h : ℝ → ℂ := fun x ↦ f x - g x
  have hg_cont : Continuous g := by fun_prop
  have hh_meas : AEStronglyMeasurable h volume := hf_meas.sub hg_cont.aestronglyMeasurable
  have hg_bd (x : ℝ) : ‖g x‖ = ‖A‖ * Real.exp (-α * x ^ 2) := by
    dsimp only [g]; rw [norm_mul, Complex.norm_exp]; simp [sq]
  have hh_bd (x : ℝ) : ‖h x‖ ≤ (C + ‖A‖) * Real.exp (-α * x ^ 2) :=
    (norm_sub_le _ _).trans (by linarith [hf x, (hg_bd x).le])
  have hh₁ : Integrable h volume :=
    ((integrable_rexp_neg_mul_sq_add_mul hα 0).const_mul (C + ‖A‖)).mono' hh_meas
      (.of_forall fun x ↦ by simpa using hh_bd x)
  have hh₂ : MemLp h 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hh_meas).mpr
      (((integrable_rexp_neg_mul_sq_add_mul (by positivity : 0 < 2 * α) 0).const_mul
        ((C + ‖A‖) ^ 2)).mono' (hh_meas.norm.pow 2) (.of_forall fun x ↦ ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _), zero_mul, add_zero]
    calc ‖h x‖ ^ 2 ≤ ((C + ‖A‖) * Real.exp (-α * x ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hh_bd x) 2
      _ = (C + ‖A‖) ^ 2 * Real.exp (-(2 * α) * x ^ 2) := by
          rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; ring
  have hboch_zero (ξ : ℝ) : bochnerFourier h ξ = 0 := by
    have hpi_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
    have hbridge := fourierTransformC_ofReal_eq_sqrt_two_pi_mul_bochnerFourier h (-ξ)
    have hf_int := integrable_cexp_I_mul_mul_of_gaussian_decay hf_meas hα hf ((-ξ : ℝ) : ℂ)
    have hg_int := integrable_cexp_I_mul_mul_of_gaussian_decay hg_cont.aestronglyMeasurable
      hα (fun x ↦ (hg_bd x).le) ((-ξ : ℝ) : ℂ)
    have hsub : fourierTransformC h ((-ξ : ℝ) : ℂ) = 0 := by
      rw [show h = f + (-g) by ext x; simp [h, sub_eq_add_neg],
        fourierTransformC_add hf_int (hg_int.neg.congr (.of_forall fun x ↦ by simp)),
        show (-g : ℝ → ℂ) = fun x ↦ (-1 : ℂ) * g x by ext x; simp,
        fourierTransformC_const_mul, hg_fourier (-ξ)]; ring
    rw [neg_neg, hsub] at hbridge
    exact (mul_eq_zero.mp hbridge.symm).resolve_left hpi_ne
  have hint_zero : ∫ x : ℝ, ‖h x‖ ^ 2 = 0 := by
    have hpl := hh₁.integral_norm_sq_bochnerFourier_eq hh₂
    simp_rw [hboch_zero, norm_zero, zero_pow two_ne_zero, integral_zero] at hpl; exact hpl.symm
  have hae_sq := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg ‖h x‖)
    (hh₂.integrable_norm_pow two_ne_zero)).mp hint_zero
  filter_upwards [hae_sq] with x hx
  change ‖h x‖ ^ 2 = 0 at hx; rw [sq_eq_zero_iff, norm_eq_zero] at hx; exact sub_eq_zero.mp hx

/-- **Hardy's uncertainty principle (supercritical decay regime `α * β > 1 / 4`)**:
if `‖f x‖ ≤ C * exp (-α * x^2)` and `‖fourierTransformC f u‖ ≤ C * exp (-β * u^2)` with
`α > 0`, `β > 0`, and `α * β > 1 / 4`, then `f = 0` almost everywhere. -/
theorem hardy_uncertainty_gt {f : ℝ → ℂ} (hf_meas : AEStronglyMeasurable f volume)
    {α β C : ℝ} (hα : 0 < α) (hβ : 0 < β) (hC : 0 ≤ C) (hαβ : 1 / 4 < α * β)
    (hf : ∀ x : ℝ, ‖f x‖ ≤ C * Real.exp (-α * x ^ 2))
    (hFf : ∀ u : ℝ, ‖fourierTransformC f u‖ ≤ C * Real.exp (-β * u ^ 2)) :
    f =ᵐ[volume] 0 := by
  let β₀ : ℝ := (4 * α)⁻¹
  have hβ₀_lt : β₀ < β := by
    dsimp only [β₀]; rw [inv_lt_comm₀ (by positivity) hβ]
    exact (inv_lt_iff_one_lt_mul₀ hβ).mpr (by linarith [hαβ])
  have hFf₀ (u : ℝ) : ‖fourierTransformC f u‖ ≤ C * Real.exp (-β₀ * u ^ 2) :=
    (hFf u).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])) hC)
  obtain ⟨A, hA⟩ := hardy_uncertainty_eq hf_meas hα (by positivity) hC
    (by dsimp only [β₀]; field_simp [hα.ne']) hf hFf₀
  have hFA (u : ℝ) : fourierTransformC f (u : ℂ) =
      A * ((Real.sqrt (Real.pi / α) : ℝ) : ℂ) * Complex.exp (-(β₀ : ℂ) * (u : ℂ) ^ 2) := by
    have heq : fourierTransformC f (u : ℂ) =
        fourierTransformC (fun x : ℝ ↦ A * Complex.exp (-(α : ℂ) * (x : ℂ) ^ 2)) (u : ℂ) := by
      simp only [fourierTransformC_def]
      exact integral_congr_ae (hA.mono fun x hx ↦ by dsimp; rw [hx])
    rw [heq, fourierTransformC_const_mul, fourierTransformC_gaussian_of_pos hα u,
      show ((4 * α)⁻¹ : ℂ) = (β₀ : ℂ) by dsimp only [β₀]; push_cast; rfl, mul_assoc]
  have hA_zero : A = 0 := by
    by_contra hAne
    let S : ℝ := Real.sqrt (Real.pi / α)
    have hS_pos : 0 < S := Real.sqrt_pos.mpr (div_pos Real.pi_pos hα)
    have hbound (u : ℝ) : ‖A‖ * S ≤ C * Real.exp (-(β - β₀) * u ^ 2) := by
      have hFu := hFf u
      rw [hFA u, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hS_pos.le,
        Complex.norm_exp, show (-(β₀ : ℂ) * (u : ℂ) ^ 2).re = -β₀ * u ^ 2 by simp [sq]] at hFu
      calc ‖A‖ * S = (‖A‖ * S * Real.exp (-β₀ * u ^ 2)) * Real.exp (β₀ * u ^ 2) := by
            rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ (C * Real.exp (-β * u ^ 2)) * Real.exp (β₀ * u ^ 2) :=
            mul_le_mul_of_nonneg_right hFu (Real.exp_pos _).le
        _ = C * Real.exp (-(β - β₀) * u ^ 2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hlim : Tendsto (fun u : ℝ ↦ C * Real.exp (-(β - β₀) * u ^ 2)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
        (by linarith [hβ₀_lt]) (tendsto_pow_atTop two_ne_zero))).const_mul C
    linarith [ge_of_tendsto hlim (.of_forall hbound), mul_pos (norm_pos_iff.mpr hAne) hS_pos]
  filter_upwards [hA] with x hx; simp [hx, hA_zero]

/-- **Hardy's uncertainty principle (subcritical existence regime `α * β < 1 / 4`)**:
whenever `α > 0`, `β > 0`, and `α * β < 1 / 4`, there exists a nonzero continuous function `f`
satisfying both Gaussian decay bounds `‖f x‖ ≤ C * exp (-α * x^2)` and
`‖fourierTransformC f u‖ ≤ C * exp (-β * u^2)`. -/
theorem exists_hardy_uncertainty_lt {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1 / 4) :
    ∃ f : ℝ → ℂ, Continuous f ∧ (∃ x : ℝ, f x ≠ 0) ∧
      ∃ C > 0, (∀ x : ℝ, ‖f x‖ ≤ C * Real.exp (-α * x ^ 2)) ∧
        (∀ u : ℝ, ‖fourierTransformC f u‖ ≤ C * Real.exp (-β * u ^ 2)) := by
  let γ : ℝ := (α + (4 * β)⁻¹) / 2
  have h1 : α < (4 * β)⁻¹ := by rw [inv_eq_one_div, lt_div_iff₀ (by positivity)]; linarith [hαβ]
  have hlt : α < γ := by dsimp only [γ]; linarith
  have hγ_pos : 0 < γ := hα.trans hlt
  have hβ_lt : β < (4 * γ)⁻¹ := by
    have h2 : γ < (4 * β)⁻¹ := by dsimp only [γ]; linarith
    rw [inv_eq_one_div, lt_div_iff₀ (by positivity)] at h2 ⊢; linarith
  let f : ℝ → ℂ := fun x ↦ Complex.exp (-(γ : ℂ) * (x : ℂ) ^ 2)
  let C : ℝ := max 1 (Real.sqrt (Real.pi / γ))
  refine ⟨f, by fun_prop, ⟨0, by simp [f]⟩, C, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun x ↦ ?_, fun u ↦ ?_⟩
  · rw [show ‖f x‖ = Real.exp (-γ * x ^ 2) by dsimp only [f]; rw [Complex.norm_exp]; simp [sq]]
    exact (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _))
  · rw [fourierTransformC_gaussian_of_pos hγ_pos u, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp,
      show (-((4 * γ)⁻¹ : ℂ) * (u : ℂ) ^ 2).re = -(4 * γ)⁻¹ * u ^ 2 by simp [sq]]
    exact mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u]))
      (Real.exp_pos _).le (zero_le_one.trans (le_max_left _ _))

/-- Non-vacuity witness for Hardy's uncertainty principle at `α = 1 / 2`, `β = 1 / 2`. -/
theorem hardy_uncertainty_eq_witness :
    let f : ℝ → ℂ := fun x ↦ Complex.exp (-(1 / 2 : ℂ) * (x : ℂ) ^ 2)
    (∀ x : ℝ, ‖f x‖ ≤ Real.sqrt (2 * Real.pi) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) ∧
      (∀ u : ℝ, ‖fourierTransformC f u‖ ≤
        Real.sqrt (2 * Real.pi) * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) := by
  intro f
  have hpi_ge : 1 ≤ Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
  refine ⟨fun x ↦ ?_, fun u ↦ ?_⟩
  · rw [show ‖f x‖ = Real.exp (-(1 / 2 : ℝ) * x ^ 2) by
      dsimp only [f]; rw [Complex.norm_exp]; simp [sq]]
    exact le_mul_of_one_le_left (Real.exp_pos _).le hpi_ge
  · have hg := fourierTransformC_gaussian_of_pos (a := (1 / 2 : ℝ)) (by norm_num) u
    have hf_eq : f = fun x : ℝ ↦ Complex.exp (-((1 / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) := by
      ext x; dsimp only [f]; norm_num
    rw [hf_eq, hg, show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring,
      show ((4 * (1 / 2 : ℝ))⁻¹ : ℂ) = (1 / 2 : ℂ) by norm_num, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp,
      show (-(1 / 2 : ℂ) * (u : ℂ) ^ 2).re = -(1 / 2 : ℝ) * u ^ 2 by simp [sq]]

end HardyUncertainty

section PolyaPositivity

/-- **Pólya's Fourier positivity criterion**: if `f : ℝ → ℝ` is continuous, even, integrable,
twice continuously differentiable on `(0, ∞)` with `f' < 0`, `f'' > 0`, `f'(x) → 0` as
`x → ∞`, and `f' ∈ L¹((0, ∞))`, then `fourierTransformC (fun x ↦ (f x : ℂ)) u` is real and
strictly positive for every `u : ℝ`. -/
theorem fourierTransformC_pos_of_even_convex_decreasing {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_even : ∀ x : ℝ, f (-x) = f x)
    (hf_int : Integrable f volume) (hf_smooth : ContDiffOn ℝ 2 f (Set.Ioi 0))
    (hf_d1 : ∀ x : ℝ, 0 < x → deriv f x < 0)
    (hf_d2 : ∀ x : ℝ, 0 < x → 0 < deriv (deriv f) x)
    (hf_tend : Tendsto (deriv f) atTop (𝓝 0))
    (hf_d1_int : IntegrableOn (deriv f) (Set.Ioi 0) volume) (u : ℝ) :
    0 < (fourierTransformC (fun x : ℝ ↦ (f x : ℂ)) (u : ℂ)).re ∧
      (fourierTransformC (fun x : ℝ ↦ (f x : ℂ)) (u : ℂ)).im = 0 := by
  have him : (fourierTransformC (fun x : ℝ ↦ (f x : ℂ)) (u : ℂ)).im = 0 := by
    refine Complex.conj_eq_iff_im.mp ?_
    rw [← fourierTransformC_conj_neg_conj f (u : ℂ), Complex.conj_ofReal, fourierTransformC_def,
      fourierTransformC_def, ← integral_neg_eq_self _ volume]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [hf_even x]; congr 2; push_cast; ring
  refine ⟨?_, him⟩
  have hf_anti : StrictAntiOn f (Ici 0) :=
    strictAntiOn_of_deriv_neg (convex_Ici 0) hf_cont.continuousOn
      (fun x hx ↦ hf_d1 x (by simpa [interior_Ici] using hx))
  have hf_pos (x : ℝ) (hx : 0 ≤ x) : 0 < f x := by
    by_contra hle; push Not at hle
    have hx1 : x + 1 ∈ Ici (0 : ℝ) := mem_Ici.mpr (by linarith)
    have hneg : 0 < -f (x + 1) := by linarith [hf_anti hx hx1 (by linarith)]
    have hint_c : IntegrableOn (fun _ : ℝ ↦ -f (x + 1)) (Ici (x + 1)) volume := by
      refine hf_int.norm.integrableOn.mono' aestronglyMeasurable_const
        (ae_restrict_of_forall_mem measurableSet_Ici fun y hy ↦ ?_)
      have hfy : f y ≤ f (x + 1) :=
        hf_anti.antitoneOn hx1 (mem_Ici.mpr (by linarith [mem_Ici.mp hy])) (mem_Ici.mp hy)
      rw [Real.norm_of_nonneg hneg.le, Real.norm_of_nonpos (by linarith)]; linarith
    rw [integrableOn_const_iff] at hint_c
    rcases hint_c with h0 | hfin
    · rw [eNorm_eq_zero] at h0; exact hneg.ne' h0
    · exact absurd hfin.ne (by simp)
  have hf_tend0 : Tendsto f atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hex : ∃ x₀ : ℝ, 0 ≤ x₀ ∧ f x₀ < ε := by
      by_contra hall; push Not at hall
      have hint_c : IntegrableOn (fun _ : ℝ ↦ ε) (Ici 0) volume :=
        hf_int.norm.integrableOn.mono' aestronglyMeasurable_const
          (ae_restrict_of_forall_mem measurableSet_Ici fun y hy ↦ by
            rw [Real.norm_of_nonneg hε.le, Real.norm_of_nonneg (hf_pos y hy).le]; exact hall y hy)
      rw [integrableOn_const_iff] at hint_c
      rcases hint_c with h0 | hfin
      · rw [eNorm_eq_zero] at h0; exact hε.ne' h0
      · exact absurd hfin.ne (by simp)
    rcases hex with ⟨x₀, hx₀, hfx₀⟩
    refine ⟨x₀, fun y hy ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (hf_pos y (hx₀.trans hy))]
    exact (hf_anti.antitoneOn hx₀ (hx₀.trans hy) hy).trans_lt hfx₀
  have hint_c : Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) * (f x : ℂ))
      volume := by
    refine hf_int.norm.mono' (by fun_prop : Continuous (fun x : ℝ ↦
      Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) * (f x : ℂ))).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [norm_mul, Complex.norm_exp, show (Complex.I * (u : ℂ) * (x : ℂ)).re = 0 by simp,
      Real.exp_zero, one_mul, Complex.norm_real]
  have hre_eq : (fourierTransformC (fun x : ℝ ↦ (f x : ℂ)) (u : ℂ)).re =
      2 * ∫ x in Ioi 0, f x * Real.cos (u * x) := by
    have hpt (x : ℝ) : Complex.reCLM (Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) * (f x : ℂ)) =
        f x * Real.cos (u * x) := by
      have hexp : Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) =
          (Real.cos (u * x) : ℂ) + (Real.sin (u * x) : ℂ) * Complex.I := by
        rw [show Complex.I * (u : ℂ) * (x : ℂ) = ((u * x : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      rw [Complex.reCLM_apply, hexp]; simp only [Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    have hcomm : (fourierTransformC (fun x : ℝ ↦ (f x : ℂ)) (u : ℂ)).re =
        ∫ x : ℝ, f x * Real.cos (u * x) := by
      calc (fourierTransformC (fun x : ℝ ↦ (f x : ℂ)) (u : ℂ)).re
          = Complex.reCLM (∫ x : ℝ, Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) * (f x : ℂ)) := by
              rw [fourierTransformC_def, Complex.reCLM_apply]
        _ = ∫ x : ℝ, Complex.reCLM (Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) * (f x : ℂ)) :=
              (Complex.reCLM.integral_comp_comm hint_c).symm
        _ = ∫ x : ℝ, f x * Real.cos (u * x) := by simp_rw [hpt]
    have hint_rc : Integrable (fun x : ℝ ↦ f x * Real.cos (u * x)) volume := by
      simpa [hpt] using Complex.reCLM.integrable_comp hint_c
    have hleft : ∫ x in Iic (0 : ℝ), f x * Real.cos (u * x) =
        ∫ x in Ioi (0 : ℝ), f x * Real.cos (u * x) := by
      have h1 : ∫ x in Iic (0 : ℝ), f x * Real.cos (u * x) =
          ∫ x in Ici (0 : ℝ), f (-x) * Real.cos (u * (-x)) := by
        simp_rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici]
        rw [← integral_neg_eq_self _ volume]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        by_cases hx : 0 ≤ x
        · simp [hx, show -x ≤ 0 by linarith]
        · simp [hx, show ¬ (-x ≤ 0) by linarith]
      rw [h1, setIntegral_congr_set Ioi_ae_eq_Ici.symm]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [hf_even x, mul_neg, Real.cos_neg]
    rw [hcomm, ← intervalIntegral.integral_Iic_add_Ioi (b := 0)
      hint_rc.integrableOn hint_rc.integrableOn, hleft, two_mul]
  rw [hre_eq]
  suffices hpos_int : 0 < ∫ x in Ioi (0 : ℝ), f x * Real.cos (u * x) by linarith
  by_cases hu0 : u = 0
  · subst hu0; simp only [zero_mul, Real.cos_zero, mul_one]
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ (hf_pos x hx.le).le)
      hf_int.integrableOn]
    calc (0 : ENNReal) < volume (Ioi (0 : ℝ)) := by simp [Real.volume_Ioi]
      _ ≤ volume (Function.support f ∩ Ioi 0) :=
          measure_mono (fun x hx ↦ ⟨(hf_pos x hx.le).ne', hx⟩)
  let v : ℝ := |u|
  have hv_pos : 0 < v := abs_pos.mpr hu0
  have hcos_v (x : ℝ) : Real.cos (u * x) = Real.cos (v * x) := by
    rcases le_or_gt 0 u with hu | hu
    · simp [v, abs_of_nonneg hu]
    · simp [v, abs_of_neg hu, neg_mul, Real.cos_neg]
  simp_rw [hcos_v]
  have hf_diff1 : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f (deriv f x) x := fun x hx ↦
    ((hf_smooth.differentiableOn (by decide)).differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt
  have hf'_smooth : ContDiffOn ℝ 1 (deriv f) (Ioi 0) :=
    hf_smooth.deriv_of_isOpen isOpen_Ioi (by decide)
  have hf_diff2 : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (deriv f) (deriv (deriv f) x) x := fun x hx ↦
    ((hf'_smooth.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt
  have hf''_cont : ContinuousOn (deriv (deriv f)) (Ioi 0) :=
    (hf'_smooth.deriv_of_isOpen isOpen_Ioi (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)).continuousOn
  have hf'_mono : StrictMonoOn (deriv f) (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0) hf'_smooth.continuousOn
      (fun x hx ↦ hf_d2 x (by simpa [isOpen_Ioi.interior_eq] using hx))
  let c : ℝ := Real.pi / (2 * v)
  let d : ℝ := Real.pi / v
  have hc_pos : 0 < c := by positivity
  have hcd : c < d := by
    have hdc : d = 2 * c := by dsimp only [c, d]; field_simp [hv_pos.ne']
    linarith [hc_pos]
  let I₀ : ℝ := ∫ x in c..d, deriv (deriv f) x * (1 - Real.cos (v * x))
  have hI₀_pos : 0 < I₀ := by
    have hsub_cd : Icc c d ⊆ Ioi 0 := fun x hx ↦ hc_pos.trans_le hx.1
    have hcont : ContinuousOn (fun x : ℝ ↦ deriv (deriv f) x * (1 - Real.cos (v * x))) (Icc c d) :=
      (hf''_cont.mono hsub_cd).mul (by fun_prop)
    have hnn : ∀ x ∈ Ioc c d, 0 ≤ deriv (deriv f) x * (1 - Real.cos (v * x)) := fun x hx ↦
      mul_nonneg (hf_d2 x (hc_pos.trans hx.1)).le (sub_nonneg.mpr (Real.cos_le_one _))
    let m : ℝ := (c + d) / 2
    have hm_pos : 0 < deriv (deriv f) m * (1 - Real.cos (v * m)) := by
      have hm_cos : Real.cos (v * m) < 1 := by
        have hvm : v * m = 3 * Real.pi / 4 := by dsimp only [m, c, d]; field_simp [hv_pos.ne']; ring
        rw [hvm, show (3 * Real.pi / 4 : ℝ) = Real.pi / 2 + Real.pi / 4 by ring, Real.cos_add,
          Real.cos_pi_div_two, zero_mul, Real.sin_pi_div_two, one_mul, zero_sub]
        linarith [Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < Real.pi / 4)
          (by linarith [Real.pi_pos])]
      exact mul_pos (hf_d2 m (hc_pos.trans (by dsimp only [m]; linarith [hcd])))
        (sub_pos.mpr hm_cos)
    exact intervalIntegral.integral_pos hcd hcont hnn
      ⟨m, ⟨by dsimp only [m]; linarith [hcd], by dsimp only [m]; linarith [hcd]⟩, hm_pos⟩
  let a : ℕ → ℝ := fun n ↦ c / (n + 1 : ℝ)
  let b : ℕ → ℝ := fun n ↦ d * (n + 1 : ℝ)
  have ha_pos (n : ℕ) : 0 < a n := by positivity
  have ha_le_c (n : ℕ) : a n ≤ c := div_le_self hc_pos.le (by exact_mod_cast Nat.succ_pos n)
  have hd_le_b (n : ℕ) : d ≤ b n :=
    le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.succ_pos n)
  have hab_lt (n : ℕ) : a n < b n := (ha_le_c n).trans_lt (hcd.trans_le (hd_le_b n))
  have hibp (n : ℕ) :
      I₀ / v ^ 2 + ((f (b n) * (Real.sin (v * b n) / v) - f (a n) * (Real.sin (v * a n) / v)) +
        ((-deriv f (b n)) * ((1 - Real.cos (v * b n)) / v ^ 2) -
          (-deriv f (a n)) * ((1 - Real.cos (v * a n)) / v ^ 2))) ≤
        ∫ x in (a n)..(b n), f x * Real.cos (v * x) := by
    have hsub : Set.uIcc (a n) (b n) ⊆ Ioi (0 : ℝ) := by
      rw [Set.uIcc_of_le (hab_lt n).le]; exact fun x hx ↦ (ha_pos n).trans_le hx.1
    have hd1 (x : ℝ) : HasDerivAt (fun t : ℝ ↦ Real.sin (v * t) / v) (Real.cos (v * x)) x :=
      (((Real.hasDerivAt_sin (v * x)).comp x
        (((hasDerivAt_id x).const_mul v).congr_deriv (by ring))).div_const v).congr_deriv
          (by field_simp [hv_pos.ne'])
    have hd2 (x : ℝ) :
        HasDerivAt (fun t : ℝ ↦ (1 - Real.cos (v * t)) / v) (Real.sin (v * x)) x :=
      (((hasDerivAt_const x (1 : ℝ)).sub ((Real.hasDerivAt_cos (v * x)).comp x
        (((hasDerivAt_id x).const_mul v).congr_deriv (by ring)))).div_const v).congr_deriv
          (by field_simp [hv_pos.ne']; ring)
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x hx ↦ hf_diff1 x (hsub hx)) (fun x _ ↦ hd1 x)
      (hf'_smooth.continuousOn.mono hsub |>.intervalIntegrable)
      ((by fun_prop : Continuous (fun x : ℝ ↦ Real.cos (v * x))).intervalIntegrable _ _)
    have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x hx ↦ hf_diff2 x (hsub hx)) (fun x _ ↦ hd2 x)
      (hf''_cont.mono hsub |>.intervalIntegrable)
      ((by fun_prop : Continuous (fun x : ℝ ↦ Real.sin (v * x))).intervalIntegrable _ _)
    have h3 : I₀ ≤ ∫ x in (a n)..(b n), deriv (deriv f) x * (1 - Real.cos (v * x)) := by
      refine intervalIntegral.integral_mono_interval (ha_le_c n) hcd.le (hd_le_b n) ?_
        ((hf''_cont.mono hsub).mul (by fun_prop)).intervalIntegrable
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact mul_nonneg (hf_d2 x ((ha_pos n).trans hx.1)).le (sub_nonneg.mpr (Real.cos_le_one _))
    have hdiv1 : ∫ x in (a n)..(b n), deriv f x * (Real.sin (v * x) / v) =
        (∫ x in (a n)..(b n), deriv f x * Real.sin (v * x)) / v := by
      simp_rw [← mul_div_assoc, intervalIntegral.integral_div]
    have hdiv2 : ∫ x in (a n)..(b n), deriv (deriv f) x * ((1 - Real.cos (v * x)) / v) =
        (∫ x in (a n)..(b n), deriv (deriv f) x * (1 - Real.cos (v * x))) / v := by
      simp_rw [← mul_div_assoc, intervalIntegral.integral_div]
    have h2_scale : -(∫ x in (a n)..(b n), deriv f x * (Real.sin (v * x) / v)) =
        (-deriv f (b n)) * ((1 - Real.cos (v * b n)) / v ^ 2) -
          (-deriv f (a n)) * ((1 - Real.cos (v * a n)) / v ^ 2) +
          (∫ x in (a n)..(b n), deriv (deriv f) x * (1 - Real.cos (v * x))) / v ^ 2 := by
      rw [hdiv1, h2, hdiv2]; field_simp [hv_pos.ne']; ring
    linarith [h1, h2_scale, div_le_div_of_nonneg_right h3 (sq_nonneg v)]
  have ha_tend : Tendsto a atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hb_tend : Tendsto b atTop atTop :=
    Tendsto.const_mul_atTop (div_pos Real.pi_pos hv_pos)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hint_fc : IntegrableOn (fun x : ℝ ↦ f x * Real.cos (v * x)) (Ioi 0) volume :=
    hf_int.norm.integrableOn.mono'
      (hf_cont.mul (by fun_prop : Continuous (fun x : ℝ ↦ Real.cos (v * x)))).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _)
          (Real.abs_cos_le_one _))
  have hlim_lhs : Tendsto (fun n : ℕ ↦ ∫ x in (a n)..(b n), f x * Real.cos (v * x)) atTop
      (𝓝 (∫ x in Ioi (0 : ℝ), f x * Real.cos (v * x))) := by
    have heq (n : ℕ) : ∫ x in (a n)..(b n), f x * Real.cos (v * x) =
        ∫ x in Ioi (0 : ℝ), (Ioc (a n) (b n)).indicator (fun x ↦ f x * Real.cos (v * x)) x := by
      rw [intervalIntegral.integral_of_le (hab_lt n).le, setIntegral_indicator measurableSet_Ioc,
        inter_eq_self_of_subset_right (show Ioc (a n) (b n) ⊆ Ioi 0 from
          fun x hx ↦ (ha_pos n).trans hx.1)]
    simp_rw [heq]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
      (fun n ↦ hint_fc.aestronglyMeasurable.indicator measurableSet_Ioc)
      hf_int.norm.integrableOn (fun n ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦ ?_)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
    · rw [Real.norm_eq_abs]; by_cases hmem : x ∈ Ioc (a n) (b n)
      · simp only [indicator_of_mem hmem, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      · simp [indicator_of_notMem hmem]
    · have hev : ∀ᶠ n in atTop, x ∈ Ioc (a n) (b n) :=
        ((ha_tend.eventually (eventually_lt_nhds hx)).and
          (hb_tend.eventually (eventually_ge_atTop x))).mono fun n hn ↦ ⟨hn.1, hn.2⟩
      refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_); simp [indicator_of_mem hn]
  have hlim_b1 : Tendsto (fun n : ℕ ↦ f (b n) * (Real.sin (v * b n) / v)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using (hf_tend0.comp hb_tend).norm.div_const v)
    rw [norm_mul, norm_div, Real.norm_of_nonneg hv_pos.le, Real.norm_eq_abs]
    calc ‖f (b n)‖ * (|Real.sin (v * b n)| / v) = (‖f (b n)‖ / v) * |Real.sin (v * b n)| := by ring
      _ ≤ (‖f (b n)‖ / v) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (div_nonneg (norm_nonneg _) hv_pos.le)
      _ = ‖f (b n)‖ / v := mul_one _
  have hlim_a1 : Tendsto (fun n : ℕ ↦ f (a n) * (Real.sin (v * a n) / v)) atTop (𝓝 0) := by
    have hsa : Tendsto (fun n : ℕ ↦ Real.sin (v * a n) / v) atTop (𝓝 0) := by
      rw [← show Real.sin (v * 0) / v = 0 by simp]
      exact (((Real.continuous_sin.comp (continuous_const.mul
        continuous_id)).continuousAt.tendsto.comp ha_tend).div_const v)
    simpa using (hf_cont.continuousAt.tendsto.comp ha_tend).mul hsa
  have hlim_b2 :
      Tendsto (fun n : ℕ ↦ (-deriv f (b n)) * ((1 - Real.cos (v * b n)) / v ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_)
      (by simpa using (hf_tend.comp hb_tend).norm.mul_const (2 / v ^ 2))
    rw [norm_mul, norm_neg, norm_div, Real.norm_of_nonneg (sq_nonneg v)]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (sq_nonneg v)) (norm_nonneg _)
    rw [Real.norm_eq_abs]
    linarith [abs_sub (1 : ℝ) (Real.cos (v * b n)), Real.abs_cos_le_one (v * b n),
      show |(1 : ℝ)| = 1 by norm_num]
  have hlim_a2 :
      Tendsto (fun n : ℕ ↦ (-deriv f (a n)) * ((1 - Real.cos (v * a n)) / v ^ 2)) atTop (𝓝 0) := by
    have hint_loc : Tendsto (fun n : ℕ ↦ ∫ x in Ioi (0 : ℝ),
        (Ioc 0 (a n)).indicator (fun x ↦ -deriv f x) x) atTop (𝓝 0) := by
      have hlim0 : Tendsto (fun n : ℕ ↦ ∫ x in Ioi (0 : ℝ),
          (Ioc 0 (a n)).indicator (fun x ↦ -deriv f x) x) atTop
          (𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ))) := by
        refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖deriv f x‖)
          (fun n ↦ hf_d1_int.aestronglyMeasurable.neg.indicator measurableSet_Ioc)
          hf_d1_int.norm (fun n ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦ ?_)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
        · by_cases hmem : x ∈ Ioc 0 (a n)
          · simp [indicator_of_mem hmem]
          · simp [indicator_of_notMem hmem]
        · refine tendsto_const_nhds.congr' ((ha_tend.eventually (eventually_lt_nhds hx)).mono
            fun n hn ↦ ?_)
          simp [indicator_of_notMem (fun (h : x ∈ Ioc 0 (a n)) ↦ absurd h.2 (not_le_of_gt hn))]
      simpa using hlim0
    refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using hint_loc.const_mul (2 / v))
    have hd1_nn : 0 ≤ -deriv f (a n) := neg_nonneg.mpr (hf_d1 (a n) (ha_pos n)).le
    have hcos_le : 1 - Real.cos (v * a n) ≤ v * a n := by
      have hlip := Real.abs_cos_sub_cos_le 0 (v * a n)
      rwa [Real.cos_zero, zero_sub, abs_neg, abs_of_pos (mul_pos hv_pos (ha_pos n)),
        abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))] at hlip
    have hint_mono : (a n / 2) * (-deriv f (a n)) ≤
        ∫ x in Ioi (0 : ℝ), (Ioc 0 (a n)).indicator (fun x ↦ -deriv f x) x := by
      have hsub_ioc : Ioc (a n / 2) (a n) ⊆ Ioc 0 (a n) :=
        Ioc_subset_Ioc (by linarith [ha_pos n]) le_rfl
      have hstep1 : (a n / 2) * (-deriv f (a n)) =
          ∫ _ in Ioc (a n / 2) (a n), (-deriv f (a n)) := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith [ha_pos n]), smul_eq_mul]
        ring_nf
      have hstep2 : ∫ _ in Ioc (a n / 2) (a n), (-deriv f (a n)) ≤
          ∫ x in Ioc (a n / 2) (a n), (-deriv f x) := by
        refine setIntegral_mono_on (by rw [integrableOn_const_iff]; exact Or.inr measure_Ioc_lt_top)
          (hf_d1_int.neg.mono_set (hsub_ioc.trans Ioc_subset_Ioi_self)) measurableSet_Ioc
          fun x hx ↦ ?_
        linarith [hf'_mono.monotoneOn ((half_pos (ha_pos n)).trans hx.1) (ha_pos n) hx.2]
      have hstep3 : ∫ x in Ioc (a n / 2) (a n), (-deriv f x) ≤
          ∫ x in Ioc 0 (a n), (-deriv f x) :=
        setIntegral_mono_set (hf_d1_int.neg.mono_set Ioc_subset_Ioi_self)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ neg_nonneg.mpr (hf_d1 x hx.1).le)
          hsub_ioc.eventuallySubset
      have hstep4 : ∫ x in Ioc 0 (a n), (-deriv f x) =
          ∫ x in Ioi (0 : ℝ), (Ioc 0 (a n)).indicator (fun x ↦ -deriv f x) x := by
        rw [setIntegral_indicator measurableSet_Ioc,
          inter_eq_self_of_subset_right Ioc_subset_Ioi_self]
      exact hstep1 ▸ (hstep2.trans (hstep3.trans_eq hstep4))
    rw [Real.norm_of_nonneg (mul_nonneg hd1_nn (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _))
      (sq_nonneg v)))]
    calc (-deriv f (a n)) * ((1 - Real.cos (v * a n)) / v ^ 2)
        ≤ (-deriv f (a n)) * ((v * a n) / v ^ 2) := by gcongr
      _ = (2 / v) * ((a n / 2) * (-deriv f (a n))) := by field_simp [hv_pos.ne']
      _ ≤ (2 / v) * ∫ x in Ioi (0 : ℝ), (Ioc 0 (a n)).indicator (fun x ↦ -deriv f x) x := by
          gcongr
  have hlim_rhs : Tendsto (fun n : ℕ ↦ I₀ / v ^ 2 +
      ((f (b n) * (Real.sin (v * b n) / v) - f (a n) * (Real.sin (v * a n) / v)) +
        ((-deriv f (b n)) * ((1 - Real.cos (v * b n)) / v ^ 2) -
          (-deriv f (a n)) * ((1 - Real.cos (v * a n)) / v ^ 2)))) atTop (𝓝 (I₀ / v ^ 2)) := by
    have hbd : Tendsto (fun n : ℕ ↦
        (f (b n) * (Real.sin (v * b n) / v) - f (a n) * (Real.sin (v * a n) / v)) +
          ((-deriv f (b n)) * ((1 - Real.cos (v * b n)) / v ^ 2) -
            (-deriv f (a n)) * ((1 - Real.cos (v * a n)) / v ^ 2))) atTop (𝓝 0) := by
      simpa using (hlim_b1.sub hlim_a1).add (hlim_b2.sub hlim_a2)
    simpa using (tendsto_const_nhds (x := I₀ / v ^ 2)).add hbd
  exact lt_of_lt_of_le (div_pos hI₀_pos (sq_pos_of_pos hv_pos))
    (le_of_tendsto_of_tendsto hlim_rhs hlim_lhs (.of_forall hibp))

/-- Concrete exponential witness `x ↦ exp (-|x|)` for Pólya's Fourier positivity criterion. -/
theorem fourierTransformC_pos_exp_neg_abs_witness (u : ℝ) :
    0 < (fourierTransformC (fun x : ℝ ↦ (Real.exp (-|x|) : ℂ)) (u : ℂ)).re ∧
      (fourierTransformC (fun x : ℝ ↦ (Real.exp (-|x|) : ℂ)) (u : ℂ)).im = 0 := by
  let f : ℝ → ℝ := fun x ↦ Real.exp (-|x|)
  have hIoi_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Ioi 0) volume := by
    refine integrableOn_Ioi_deriv_of_nonneg' (g := fun x ↦ -Real.exp (-x)) (l := (0 : ℝ))
      (fun x _ ↦ ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg).neg.congr_deriv
        (by ring))
      (fun x _ ↦ (Real.exp_pos _).le)
      (by simpa [Function.comp] using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg)
      (a := 0)
  have hf_int : Integrable f volume := by
    let g : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun x ↦ Real.exp (-x))
    have hg : Integrable g volume := (integrable_indicator_iff measurableSet_Ioi).mpr hIoi_int
    refine (hg.add
      ((Measure.measurePreserving_neg volume).integrable_comp_of_integrable hg)).congr ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · simp [g, f, indicator_of_notMem (notMem_Ioi.mpr hlt.le),
        indicator_of_mem (mem_Ioi.mpr (neg_pos.mpr hlt)), abs_of_neg hlt]
    · simp [g, f, indicator_of_mem (mem_Ioi.mpr hgt),
        indicator_of_notMem (notMem_Ioi.mpr (by linarith : -x ≤ 0)), abs_of_pos hgt]
  have hcongr_ioi : Set.EqOn f (fun x : ℝ ↦ Real.exp (-x)) (Ioi 0) :=
    fun x hx ↦ by simp [f, abs_of_pos hx]
  have hf_d1_eq : Set.EqOn (deriv f) (fun x : ℝ ↦ -Real.exp (-x)) (Ioi 0) := fun x hx ↦
    ((((Real.hasDerivAt_exp (-x)).comp x
      (hasDerivAt_id x).neg).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) (fun y hy ↦ hcongr_ioi hy))).deriv
  have hf_d2 : ∀ x : ℝ, 0 < x → 0 < deriv (deriv f) x := fun x hx ↦ by
    have heq : deriv (deriv f) x = Real.exp (-x) :=
      ((((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg).neg.congr_deriv
        (by ring)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (mem_Ioi.mpr hx))
          (fun y hy ↦ hf_d1_eq hy))).deriv
    rw [heq]; exact Real.exp_pos _
  have hf_tend : Tendsto (deriv f) atTop (𝓝 0) :=
    (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg :
      Tendsto (fun x : ℝ ↦ -Real.exp (-x)) atTop (𝓝 0)).congr'
      (eventually_atTop.mpr ⟨1, fun x hx ↦ (hf_d1_eq (mem_Ioi.mpr (by linarith))).symm⟩)
  exact fourierTransformC_pos_of_even_convex_decreasing (by fun_prop)
    (fun x ↦ by simp [f, abs_neg]) hf_int
    ((Real.contDiff_exp.comp contDiff_id.neg).contDiffOn.congr hcongr_ioi)
    (fun x hx ↦ by rw [hf_d1_eq hx]; exact neg_lt_zero.mpr (Real.exp_pos _)) hf_d2 hf_tend
    (hIoi_int.neg.congr_fun (fun x hx ↦ (hf_d1_eq hx).symm) measurableSet_Ioi) u

end PolyaPositivity

end MeasureTheory

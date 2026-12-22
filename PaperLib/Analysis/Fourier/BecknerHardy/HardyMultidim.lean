module

public import Mathlib.Analysis.Fourier.LpSpace

import PaperLib.Analysis.Fourier.Uncertainty.Hardy
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Multidimensional $L^2$ and $L^\infty$ Hardy Uncertainty Principles

On a finite-dimensional real inner product space $E$ of positive dimension equipped with Borel
Lebesgue measure, this module proves under standard Lean axioms both the multidimensional $L^2$
Hardy uncertainty principle of Cowling, Escauriaza, Kenig, Ponce, and Vega (2010) at the critical
and supercritical threshold $a b \ge \pi^2$ and the multidimensional $L^\infty$ Hardy uncertainty
principle (supercritical uniqueness for $a b > \pi^2$ and critical Gaussian characterization for
$a b = \pi^2$) with respect to the standard Fourier transform
$(\mathcal{F}h)(\xi) = \int_E e^{-2\pi i \langle x, \xi\rangle} h(x)\,\mathrm{d}x$.

## Main declarations

* `MeasureTheory.memLp_two_of_memLp_rexp_sq_smul`,
  `MeasureTheory.integrable_of_memLp_rexp_sq_smul`: Gaussian-weighted $L^2$ functions on $E$
  belong to $L^1(E) \cap L^2(E)$.
* `MeasureTheory.hardy_uncertainty_L2_real`: one-dimensional $L^2$ Hardy uncertainty principle on
  $\mathbb{R}$ for $a > 0$, $b > 0$, and $a b \ge \pi^2$.
* `MeasureTheory.hardy_uncertainty_L2`, `MeasureTheory.hardy_uncertainty_L2_lp`,
  `MeasureTheory.exists_hardy_uncertainty_L2_lt`: multidimensional $L^2$ Hardy uncertainty
  principle on any positive-dimensional real inner product space $E$ (both function-level for
  $\mathcal{F}h$ and $L^2$-operator-level for `Lp.fourierTransformₗᵢ`) at $a b \ge \pi^2$, together
  with a subcritical nonzero Gaussian witness whenever $a b < \pi^2$.
* `MeasureTheory.hardy_uncertainty_Linfty_gt`, `MeasureTheory.hardy_uncertainty_Linfty_gt_ae`,
  `MeasureTheory.hardy_uncertainty_Linfty_eq`, `MeasureTheory.hardy_uncertainty_Linfty_eq_ae`,
  `MeasureTheory.hardy_uncertainty_Linfty_eq_gaussian`: multidimensional $L^\infty$ Hardy
  uncertainty principle on $E$ (supercritical uniqueness for $a b > \pi^2$, critical Gaussian
  characterization for $a b = \pi^2$ under pointwise or almost-everywhere Gaussian bounds, and the
  canonical critical Gaussian witness).

## References

* Nicola Garofalo, *Dispersive equations with invariant measures*, arXiv:2509.23466 (2025)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Complex Real Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace

namespace MeasureTheory

section GaussianWeightedL2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_rexp_neg_mul_norm_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : E ↦ Real.exp (-a * ‖x‖ ^ 2)) volume := by
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E)
    (b := (a : ℂ)) (by simpa using ha) 0 0
  refine hc.norm.congr (.of_forall fun x ↦ ?_)
  dsimp only; rw [zero_mul, add_zero, Complex.norm_exp]
  rw [show (-(a : ℂ) * (‖x‖ : ℂ) ^ 2).re = -a * ‖x‖ ^ 2 by simp [sq]]

/-- If `x ↦ exp (a * ‖x‖ ^ 2) • f x` belongs to `L²(E)` for `a ≥ 0`, then `f` belongs to
`L²(E)`. -/
theorem memLp_two_of_memLp_rexp_sq_smul {f : E → ℂ} {a : ℝ} (ha : 0 ≤ a)
    (hf : MemLp (fun x : E ↦ Real.exp (a * ‖x‖ ^ 2) • f x) 2 volume) :
    MemLp f 2 volume := by
  have hf_eq : f = fun x : E ↦ Real.exp (-a * ‖x‖ ^ 2) • (Real.exp (a * ‖x‖ ^ 2) • f x) := by
    ext x; rw [smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_smul]
  have hf_meas : AEStronglyMeasurable f volume := by
    rw [hf_eq]
    exact (by fun_prop : Continuous fun x : E ↦
      Real.exp (-a * ‖x‖ ^ 2)).aestronglyMeasurable.smul hf.aestronglyMeasurable
  refine hf.mono hf_meas (.of_forall fun x ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg ha (sq_nonneg ‖x‖)))

/-- If `x ↦ exp (a * ‖x‖ ^ 2) • f x` belongs to `L²(E)` for `a > 0`, then `f` is Bochner
integrable on `E`. -/
theorem integrable_of_memLp_rexp_sq_smul {f : E → ℂ} {a : ℝ} (ha : 0 < a)
    (hf : MemLp (fun x : E ↦ Real.exp (a * ‖x‖ ^ 2) • f x) 2 volume) :
    Integrable f volume := by
  let w : E → ℂ := fun x ↦ (Real.exp (-a * ‖x‖ ^ 2) : ℂ)
  have hw_cont : Continuous w := by dsimp only [w]; fun_prop
  have hw_mem : MemLp w 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hw_cont.aestronglyMeasurable).mpr ?_
    refine (integrable_rexp_neg_mul_norm_sq (E := E) (by positivity : 0 < 2 * a)).congr
      (.of_forall fun x ↦ ?_)
    dsimp only [w]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_natCast_mul]
    congr 1; ring
  refine (hw_mem.integrable_mul hf).congr (.of_forall fun x ↦ ?_)
  dsimp only [Pi.mul_apply, w]
  rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_mul,
    neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]

end GaussianWeightedL2

section OneDimL2Hardy

private def fourierLaplacePi (g : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z * (x : ℂ)) * g x

private lemma fourierLaplacePi_ofReal (g : ℝ → ℂ) (u : ℝ) :
    fourierLaplacePi g (u : ℂ) = 𝓕 g u := by
  rw [fourierLaplacePi, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only [smul_eq_mul]; congr 2; push_cast; ring

private lemma re_neg_two_pi_I_mul (z : ℂ) (x : ℝ) :
    (-2 * (Real.pi : ℂ) * Complex.I * z * (x : ℂ)).re = 2 * Real.pi * z.im * x := by
  have h : -2 * (Real.pi : ℂ) * Complex.I * z * (x : ℂ) =
      ((2 * Real.pi * x : ℝ) : ℂ) * (-Complex.I * z) := by push_cast; ring
  rw [h, Complex.re_ofReal_mul, show (-Complex.I * z).re = z.im by simp [Complex.mul_re]]; ring

private lemma integrable_fourierLaplacePi_and_norm_le {g : ℝ → ℂ}
    (hg : MemLp (fun x : ℝ ↦ Real.exp (Real.pi * x ^ 2) • g x) 2 volume) :
    (∀ z : ℂ, Integrable
        (fun x : ℝ ↦ Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z * (x : ℂ)) * g x) volume) ∧
      ∃ C₁ ≥ 0, ∀ z : ℂ, ‖fourierLaplacePi g z‖ ≤ C₁ * Real.exp (Real.pi * z.im ^ 2) := by
  have hg_meas : AEStronglyMeasurable g volume :=
    (memLp_two_of_memLp_rexp_sq_smul Real.pi_pos.le
      (by simpa [Real.norm_eq_abs, sq_abs] using hg)).aestronglyMeasurable
  have hu_int : Integrable (fun x : ℝ ↦ (Real.exp (Real.pi * x ^ 2) * ‖g x‖) ^ 2) volume :=
    (hg.integrable_norm_pow two_ne_zero).congr (.of_forall fun x ↦ by
      dsimp only; rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le])
  let Ig : ℝ := ∫ x : ℝ, (Real.exp (Real.pi * x ^ 2) * ‖g x‖) ^ 2
  have hIg_nn : 0 ≤ Ig := integral_nonneg fun _ ↦ sq_nonneg _
  let C₁ : ℝ := (Ig + Real.sqrt (Real.pi / (2 * Real.pi))) / 2
  have hdom_pt (y x : ℝ) : Real.exp (2 * Real.pi * y * x) * ‖g x‖ ≤
      Real.exp (Real.pi * y ^ 2) * (((Real.exp (Real.pi * x ^ 2) * ‖g x‖) ^ 2 +
        Real.exp (-(2 * Real.pi) * (x - y) ^ 2)) / 2) := by
    let u : ℝ := Real.exp (Real.pi * x ^ 2) * ‖g x‖
    let v : ℝ := Real.exp (-Real.pi * (x - y) ^ 2)
    have hid : Real.exp (2 * Real.pi * y * x) * ‖g x‖ = Real.exp (Real.pi * y ^ 2) * (u * v) := by
      have hs : Real.exp (2 * Real.pi * y * x) = Real.exp (Real.pi * y ^ 2) *
          Real.exp (Real.pi * x ^ 2) * Real.exp (-Real.pi * (x - y) ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [hs]; dsimp only [u, v]; ring
    have hv2 : v ^ 2 = Real.exp (-(2 * Real.pi) * (x - y) ^ 2) := by
      dsimp only [v]; rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [hid, ← hv2]
    exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (u - v)]) (Real.exp_pos _).le
  have hshift_int (y : ℝ) :
      Integrable (fun x : ℝ ↦ Real.exp (-(2 * Real.pi) * (x - y) ^ 2)) volume := by
    have h0 : Integrable (fun x : ℝ ↦ Real.exp (-(2 * Real.pi) * x ^ 2)) volume := by
      simpa [Real.norm_eq_abs, sq_abs] using
        integrable_rexp_neg_mul_norm_sq (E := ℝ) (by positivity : 0 < 2 * Real.pi)
    exact h0.comp_sub_right y
  let dom (y x : ℝ) : ℝ := Real.exp (Real.pi * y ^ 2) *
    (((Real.exp (Real.pi * x ^ 2) * ‖g x‖) ^ 2 + Real.exp (-(2 * Real.pi) * (x - y) ^ 2)) / 2)
  have hdom_int (y : ℝ) : Integrable (dom y) volume :=
    ((hu_int.add (hshift_int y)).div_const 2).const_mul (Real.exp (Real.pi * y ^ 2))
  have hint_all (z : ℂ) : Integrable
      (fun x : ℝ ↦ Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z * (x : ℂ)) * g x) volume := by
    refine (hdom_int z.im).mono'
      ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z * (x : ℂ))).aestronglyMeasurable.mul
        hg_meas) (.of_forall fun x ↦ ?_)
    rw [norm_mul, Complex.norm_exp, re_neg_two_pi_I_mul]; exact hdom_pt z.im x
  refine ⟨hint_all, C₁, by dsimp only [C₁]; positivity, fun z ↦ ?_⟩
  rw [fourierLaplacePi]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (hint_all z).norm (hdom_int z.im) fun x ↦ ?_).trans_eq ?_)
  · rw [norm_mul, Complex.norm_exp, re_neg_two_pi_I_mul]; exact hdom_pt z.im x
  · dsimp only [dom]
    rw [integral_const_mul, integral_div, integral_add hu_int (hshift_int z.im),
      integral_sub_right_eq_self (fun x : ℝ ↦ Real.exp (-(2 * Real.pi) * x ^ 2)),
      integral_gaussian]
    dsimp only [C₁, Ig]; ring

private lemma differentiable_fourierLaplacePi {g : ℝ → ℂ}
    (hg : MemLp (fun x : ℝ ↦ Real.exp (Real.pi * x ^ 2) • g x) 2 volume) :
    Differentiable ℂ (fourierLaplacePi g) := by
  have hg_meas : AEStronglyMeasurable g volume :=
    (memLp_two_of_memLp_rexp_sq_smul Real.pi_pos.le
      (by simpa [Real.norm_eq_abs, sq_abs] using hg)).aestronglyMeasurable
  have hint := (integrable_fourierLaplacePi_and_norm_le hg).1
  intro z₀
  let F : ℂ → ℝ → ℂ := fun z x ↦
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z * (x : ℂ)) * g x
  let F' : ℂ → ℝ → ℂ := fun z x ↦
    (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z * (x : ℂ)) * g x
  let R : ℝ := ‖z₀‖ + 2
  let bound : ℝ → ℝ := fun x ↦ 2 * Real.pi *
    (‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((R : ℂ) * Complex.I) * (x : ℂ)) * g x‖ +
     ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((-R : ℝ) : ℂ) * Complex.I) * (x : ℂ)) * g x‖)
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) volume := .of_forall fun z ↦
    (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z * (x : ℂ))).aestronglyMeasurable.mul hg_meas
  have hF'_meas : AEStronglyMeasurable (F' z₀) volume :=
    (by fun_prop : Continuous fun x : ℝ ↦ (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z₀ * (x : ℂ))).aestronglyMeasurable.mul hg_meas
  have hbound_int : Integrable bound volume :=
    ((hint ((R : ℂ) * Complex.I)).norm.add
      (hint (((-R : ℝ) : ℂ) * Complex.I)).norm).const_mul (2 * Real.pi)
  have hdiff : ∀ᵐ x ∂volume, ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (F · x) (F' z x) z :=
    .of_forall fun x z _ ↦ by
      have hlin : HasDerivAt (fun w : ℂ ↦ -2 * (Real.pi : ℂ) * Complex.I * w * (x : ℂ))
          (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) z :=
        (((hasDerivAt_id z).const_mul (-2 * (Real.pi : ℂ) * Complex.I)).mul_const
          (x : ℂ)).congr_deriv (by ring)
      exact (hlin.cexp.mul_const (g x)).congr_deriv (by simp only [F']; ring)
  have hdom : ∀ᵐ x ∂volume, ∀ z ∈ Metric.ball z₀ 1, ‖F' z x‖ ≤ bound x := by
    refine .of_forall fun x z hz ↦ ?_
    have hz_le : |z.im| ≤ ‖z₀‖ + 1 := (Complex.abs_im_le_norm z).trans
      (by
        have hd : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        linarith [sub_add_cancel z z₀ ▸ norm_add_le (z - z₀) z₀])
    have him_x : z.im * x ≤ (‖z₀‖ + 1) * |x| :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hz_le (abs_nonneg _))
    have hx_exp : |x| ≤ Real.exp (2 * Real.pi * |x|) :=
      (by linarith [Real.add_one_le_exp |x|] : |x| ≤ Real.exp |x|).trans
        (Real.exp_le_exp.mpr (le_mul_of_one_le_left (abs_nonneg x) (by linarith [Real.two_le_pi])))
    have hexp_sum : Real.exp (2 * Real.pi * R * |x|) ≤
        Real.exp (2 * Real.pi * R * x) + Real.exp (2 * Real.pi * (-R) * x) := by
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]; exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [abs_of_neg hx, show 2 * Real.pi * R * -x = 2 * Real.pi * (-R) * x by ring]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, Complex.norm_exp, re_neg_two_pi_I_mul]
    have hc_norm : ‖-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)‖ = 2 * Real.pi * |x| := by
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
    have hR1 : ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((R : ℂ) * Complex.I) * (x : ℂ)) *
        g x‖ = Real.exp (2 * Real.pi * R * x) * ‖g x‖ := by
      rw [norm_mul, Complex.norm_exp, re_neg_two_pi_I_mul]; simp
    have hR2 : ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((-R : ℝ) : ℂ) * Complex.I) *
        (x : ℂ)) * g x‖ = Real.exp (2 * Real.pi * (-R) * x) * ‖g x‖ := by
      rw [norm_mul, Complex.norm_exp, re_neg_two_pi_I_mul]; simp
    rw [hc_norm, hR1, hR2]
    have hprod1 : 2 * Real.pi * |x| * Real.exp (2 * Real.pi * z.im * x) ≤
        2 * Real.pi * Real.exp (2 * Real.pi * R * |x|) := by
      calc 2 * Real.pi * |x| * Real.exp (2 * Real.pi * z.im * x)
          ≤ 2 * Real.pi * Real.exp (2 * Real.pi * |x|) *
              Real.exp (2 * Real.pi * ((‖z₀‖ + 1) * |x|)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hx_exp (by positivity))
              (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, him_x]))
              (Real.exp_pos _).le (by positivity)
        _ = 2 * Real.pi * Real.exp (2 * Real.pi * R * |x|) := by
            rw [mul_assoc (2 * Real.pi), ← Real.exp_add]; dsimp only [R]; congr 2; ring
    calc 2 * Real.pi * |x| * Real.exp (2 * Real.pi * z.im * x) * ‖g x‖
        ≤ 2 * Real.pi * Real.exp (2 * Real.pi * R * |x|) * ‖g x‖ :=
          mul_le_mul_of_nonneg_right hprod1 (norm_nonneg _)
      _ ≤ 2 * Real.pi *
            (Real.exp (2 * Real.pi * R * x) + Real.exp (2 * Real.pi * (-R) * x)) * ‖g x‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_sum (by positivity)) (norm_nonneg _)
      _ = 2 * Real.pi * (Real.exp (2 * Real.pi * R * x) * ‖g x‖ +
            Real.exp (2 * Real.pi * (-R) * x) * ‖g x‖) := by ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
    hF_meas (hint z₀) hF'_meas hdom hbound_int hdiff).2.differentiableAt

private def tiltedGaussAvg (g : ℝ → ℂ) (c : ℂ) (δ : ℝ) (z : ℂ) : ℂ :=
  ∫ s in (-δ)..δ, Complex.exp ((Real.pi : ℂ) * c * (z + (s : ℂ)) ^ 2) *
    fourierLaplacePi g (z + (s : ℂ))

private lemma differentiable_tiltedGaussAvg {g : ℝ → ℂ}
    (hg : MemLp (fun x : ℝ ↦ Real.exp (Real.pi * x ^ 2) • g x) 2 volume)
    (c : ℂ) {δ : ℝ} (hδ : 0 ≤ δ) :
    Differentiable ℂ (tiltedGaussAvg g c δ) := by
  have hF_diff := differentiable_fourierLaplacePi hg
  have hdF_cont : Continuous (deriv (fourierLaplacePi g)) :=
    (hF_diff.contDiff (n := 1)).continuous_deriv le_rfl
  let Φ : ℂ → ℝ → ℂ := fun z s ↦
    Complex.exp ((Real.pi : ℂ) * c * (z + (s : ℂ)) ^ 2) * fourierLaplacePi g (z + (s : ℂ))
  let Φ' : ℂ → ℝ → ℂ := fun z s ↦
    ((Real.pi : ℂ) * c * (2 * (z + (s : ℂ)))) *
      Complex.exp ((Real.pi : ℂ) * c * (z + (s : ℂ)) ^ 2) * fourierLaplacePi g (z + (s : ℂ)) +
    Complex.exp ((Real.pi : ℂ) * c * (z + (s : ℂ)) ^ 2) * deriv (fourierLaplacePi g) (z + (s : ℂ))
  have hΦ'_cont : Continuous (Function.uncurry Φ') := by
    dsimp only [Function.uncurry, Φ']
    have hshift : Continuous (fun p : ℂ × ℝ ↦ p.1 + (p.2 : ℂ)) :=
      continuous_fst.add (Complex.continuous_ofReal.comp continuous_snd)
    have hexp : Continuous (fun p : ℂ × ℝ ↦
        Complex.exp ((Real.pi : ℂ) * c * (p.1 + (p.2 : ℂ)) ^ 2)) :=
      Continuous.cexp (continuous_const.mul (hshift.pow 2))
    exact (((continuous_const.mul (continuous_const.mul hshift)).mul hexp).mul
      (hF_diff.continuous.comp hshift)).add (hexp.mul (hdF_cont.comp hshift))
  let μ : Measure ℝ := volume.restrict (Ioc (-δ) δ)
  let G₀ : ℂ → ℂ := fun z ↦ ∫ s, Φ z s ∂μ
  have hΦ_cont (z : ℂ) : Continuous (Φ z) := by
    dsimp only [Φ]
    have hs : Continuous (fun s : ℝ ↦ z + (s : ℂ)) :=
      continuous_const.add Complex.continuous_ofReal
    exact (Continuous.cexp (continuous_const.mul (hs.pow 2))).mul (hF_diff.continuous.comp hs)
  have hG₀_diff : Differentiable ℂ G₀ := by
    intro z₀
    obtain ⟨M, hM⟩ := ((isCompact_closedBall z₀ 1).prod isCompact_Icc).exists_bound_of_continuousOn
      hΦ'_cont.continuousOn
    have hdiff : ∀ᵐ s ∂μ, ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (Φ · s) (Φ' z s) z :=
      .of_forall fun s z _ ↦ by
        have hws : HasDerivAt (fun w : ℂ ↦ w + (s : ℂ)) 1 z :=
          (hasDerivAt_id z).add_const (s : ℂ)
        have hsq0 : HasDerivAt ((fun w : ℂ ↦ w + (s : ℂ)) * (fun w : ℂ ↦ w + (s : ℂ)))
            (1 * (z + (s : ℂ)) + (z + (s : ℂ)) * 1) z := hws.mul hws
        have hsq : HasDerivAt (fun w : ℂ ↦ (w + (s : ℂ)) ^ 2) (2 * (z + (s : ℂ))) z := by
          convert hsq0 using 1; · ext w; exact sq (w + (s : ℂ))
          · ring
        have h2 : HasDerivAt (fun w : ℂ ↦ fourierLaplacePi g (w + (s : ℂ)))
            (deriv (fourierLaplacePi g) (z + (s : ℂ))) z := by
          simpa [Function.comp_def] using
            HasDerivAt.scomp z (hF_diff (z + (s : ℂ))).hasDerivAt hws
        exact ((hsq.const_mul ((Real.pi : ℂ) * c)).cexp.mul h2).congr_deriv
          (by dsimp only [Φ']; ring)
    have hdom : ∀ᵐ s ∂μ, ∀ z ∈ Metric.ball z₀ 1, ‖Φ' z s‖ ≤ M := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs z hz
      exact hM (z, s) ⟨Metric.ball_subset_closedBall hz, Ioc_subset_Icc_self hs⟩
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
      (.of_forall fun z ↦ (hΦ_cont z).aestronglyMeasurable) (hΦ_cont z₀).integrableOn_Ioc
      (hΦ'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable hdom
      (integrableOn_const (by simp)) hdiff).2.differentiableAt
  have heq : tiltedGaussAvg g c δ = G₀ :=
    funext fun z ↦ intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)
  rwa [heq]

private lemma norm_tiltedGaussAvg_sector_le {g : ℝ → ℂ}
    (hg : MemLp (fun x : ℝ ↦ Real.exp (Real.pi * x ^ 2) • g x) 2 volume)
    (hFg : MemLp (fun ξ : ℝ ↦ Real.exp (Real.pi * ξ ^ 2) • 𝓕 g ξ) 2 volume)
    {C₁ : ℝ} (hC₁_nn : 0 ≤ C₁)
    (hF_bd : ∀ z : ℂ, ‖fourierLaplacePi g z‖ ≤ C₁ * Real.exp (Real.pi * z.im ^ 2))
    {δ θ : ℝ} (hδ : 0 < δ) (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi / 2)
    {w : ℂ} (hw_re : 0 < w.re) (hw_im : 0 ≤ w.im) (hw_arg : w.arg ≤ Real.pi / 2 - θ) :
    ‖tiltedGaussAvg g (1 + Complex.I * (Real.tan θ : ℂ)) δ w‖ ≤
      max (((∫ u : ℝ, (Real.exp (Real.pi * u ^ 2) * ‖𝓕 g u‖) ^ 2) + 2 * δ) / 2)
        (2 * δ * C₁ * Real.exp (Real.pi * δ ^ 2)) := by
  have hF_diff := differentiable_fourierLaplacePi hg
  let Hsq : ℝ → ℝ := fun u ↦ (Real.exp (Real.pi * u ^ 2) * ‖𝓕 g u‖) ^ 2
  have hHsq_int : Integrable Hsq volume :=
    (hFg.integrable_norm_pow two_ne_zero).congr (.of_forall fun u ↦ by
      dsimp only [Hsq]; rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le])
  let B₁ : ℝ := ((∫ u : ℝ, Hsq u) + 2 * δ) / 2
  let B₂ : ℝ := 2 * δ * C₁ * Real.exp (Real.pi * δ ^ 2)
  let B : ℝ := max B₁ B₂
  let c₀ : ℂ := 1 + Complex.I * (Real.tan θ : ℂ)
  let G : ℂ → ℂ := tiltedGaussAvg g c₀ δ
  have hG_diff : Differentiable ℂ G := differentiable_tiltedGaussAvg hg c₀ hδ.le
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re
  let ζ : ℂ := Complex.log w
  have hζ0 : 0 ≤ ζ.im := by rw [Complex.log_im]; exact Complex.arg_nonneg_iff.mpr hw_im
  have hζ1 : ζ.im ≤ Real.pi / 2 - θ := by simpa [ζ, Complex.log_im] using hw_arg
  have hlen : |δ - (-δ)| = 2 * δ := by
    rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]; ring
  have hstrip : ‖(G ∘ Complex.exp) ζ‖ ≤ B := by
    refine PhragmenLindelof.horizontal_strip
      ((hG_diff.comp Complex.differentiable_exp).diffContOnCl) ?_ ?_ ?_ hζ0 hζ1
    · refine ⟨2, ?_, Real.pi * (‖c₀‖ + 1) * (1 + δ) ^ 2,
        Asymptotics.IsBigO.of_bound (2 * δ * C₁) (.of_forall fun η ↦ ?_)⟩
      · calc (2 : ℝ) = Real.pi / (Real.pi / 2) := by field_simp [Real.pi_ne_zero]
          _ < Real.pi / (Real.pi / 2 - θ - 0) := by
              rw [sub_zero]
              exact div_lt_div_of_pos_left Real.pi_pos (sub_pos.mpr hθ_lt) (sub_lt_self _ hθ_pos)
      · rw [Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le]
        dsimp only [G, tiltedGaussAvg]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
          C₁ * Real.exp (Real.pi * (‖c₀‖ + 1) * (1 + δ) ^ 2 * Real.exp (2 * |η.re|)))
          fun s hs ↦ ?_).trans_eq (by rw [hlen]; ring)
        have hs_abs : |s| ≤ δ := abs_le.mpr
          (Ioc_subset_Icc_self (by rwa [uIoc_of_le (by linarith : -δ ≤ δ)] at hs))
        have hnorm_ws : ‖Complex.exp η + (s : ℂ)‖ ≤ (1 + δ) * Real.exp |η.re| := by
          calc ‖Complex.exp η + (s : ℂ)‖ ≤ Real.exp η.re + |s| :=
                (norm_add_le _ _).trans_eq
                  (by rw [Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs])
            _ ≤ Real.exp |η.re| + δ * Real.exp |η.re| := add_le_add
                (Real.exp_le_exp.mpr (le_abs_self _))
                (hs_abs.trans (le_mul_of_one_le_right hδ.le (Real.one_le_exp (abs_nonneg _))))
            _ = (1 + δ) * Real.exp |η.re| := by ring
        have hsq_ws : ‖Complex.exp η + (s : ℂ)‖ ^ 2 ≤ (1 + δ) ^ 2 * Real.exp (2 * |η.re|) :=
          (pow_le_pow_left₀ (norm_nonneg _) hnorm_ws 2).trans_eq
            (by rw [mul_pow, ← Real.exp_natCast_mul]; norm_num)
        have him_ws : (Complex.exp η + (s : ℂ)).im ^ 2 ≤ (1 + δ) ^ 2 * Real.exp (2 * |η.re|) :=
          (sq_abs _).symm.trans_le
            ((pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2).trans hsq_ws)
        have hre1 : ((Real.pi : ℂ) * c₀ * (Complex.exp η + (s : ℂ)) ^ 2).re ≤
            Real.pi * ‖c₀‖ * ((1 + δ) ^ 2 * Real.exp (2 * |η.re|)) := by
          refine (Complex.re_le_norm _).trans ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, norm_pow]
          exact mul_le_mul_of_nonneg_left hsq_ws (mul_nonneg Real.pi_pos.le (norm_nonneg c₀))
        rw [norm_mul, Complex.norm_exp]
        calc Real.exp ((Real.pi : ℂ) * c₀ * (Complex.exp η + (s : ℂ)) ^ 2).re *
              ‖fourierLaplacePi g (Complex.exp η + (s : ℂ))‖
            ≤ Real.exp (Real.pi * ‖c₀‖ * ((1 + δ) ^ 2 * Real.exp (2 * |η.re|))) *
                (C₁ * Real.exp (Real.pi * ((1 + δ) ^ 2 * Real.exp (2 * |η.re|)))) := by
              gcongr
              exact (hF_bd _).trans (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left him_ws Real.pi_pos.le)) hC₁_nn)
          _ = C₁ * Real.exp (Real.pi * (‖c₀‖ + 1) * (1 + δ) ^ 2 * Real.exp (2 * |η.re|)) := by
              rw [mul_left_comm _ C₁, ← Real.exp_add]; congr 2; ring
    · intro η hη
      let r : ℝ := Real.exp η.re
      have hη_eq : Complex.exp η = (r : ℂ) := by
        rw [← Complex.re_add_im η, hη]; simp [r, Complex.ofReal_exp]
      rw [Function.comp_apply, hη_eq]; dsimp only [G, tiltedGaussAvg]
      rw [intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)]
      have hint_sub : IntegrableOn (fun s : ℝ ↦ (Hsq (r + s) + 1) / 2) (Ioc (-δ) δ) volume :=
        (((hHsq_int.comp_add_left r).integrableOn).add (integrableOn_const (by simp))).div_const 2
      have hsub_meas : AEStronglyMeasurable
          (fun s : ℝ ↦ Complex.exp ((Real.pi : ℂ) * c₀ * ((r : ℂ) + (s : ℂ)) ^ 2) *
            fourierLaplacePi g ((r : ℂ) + (s : ℂ))) (volume.restrict (Ioc (-δ) δ)) := by
        refine Continuous.aestronglyMeasurable ?_
        have hs : Continuous (fun s : ℝ ↦ (r : ℂ) + (s : ℂ)) :=
          continuous_const.add Complex.continuous_ofReal
        exact (Continuous.cexp (continuous_const.mul (hs.pow 2))).mul (hF_diff.continuous.comp hs)
      have hpt (s : ℝ) :
          ‖Complex.exp ((Real.pi : ℂ) * c₀ * ((r : ℂ) + (s : ℂ)) ^ 2) *
            fourierLaplacePi g ((r : ℂ) + (s : ℂ))‖ ≤ (Hsq (r + s) + 1) / 2 := by
        have hrs : (r : ℂ) + (s : ℂ) = ((r + s : ℝ) : ℂ) := by push_cast; rfl
        rw [hrs, fourierLaplacePi_ofReal, norm_mul, Complex.norm_exp]
        have hre0 : ((Real.pi : ℂ) * c₀ * ((r + s : ℝ) : ℂ) ^ 2).re = Real.pi * (r + s) ^ 2 := by
          have hp : (Real.pi : ℂ) * c₀ * ((r + s : ℝ) : ℂ) ^ 2 =
              ((Real.pi * (r + s) ^ 2 : ℝ) : ℂ) * c₀ := by push_cast; ring
          rw [hp, Complex.re_ofReal_mul]; dsimp only [c₀]; simp
        rw [hre0]; dsimp only [Hsq]
        linarith [sq_nonneg (Real.exp (Real.pi * (r + s) ^ 2) * ‖𝓕 g (r + s)‖ - 1)]
      refine (norm_integral_le_integral_norm _).trans
        ((integral_mono (hint_sub.mono' hsub_meas (.of_forall hpt)).norm hint_sub hpt).trans ?_)
      have hle_full : ∫ s in Ioc (-δ) δ, Hsq (r + s) ≤ ∫ u : ℝ, Hsq u :=
        (setIntegral_le_integral (hHsq_int.comp_add_left r)
          (.of_forall fun _ ↦ sq_nonneg _)).trans_eq (integral_add_left_eq_self Hsq r)
      have hconst_int : ∫ _ in Ioc (-δ) δ, (1 : ℝ) = 2 * δ := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le (by linarith)]; ring
      rw [integral_div, integral_add (hHsq_int.comp_add_left r).integrableOn
        (integrableOn_const (by simp)), hconst_int]
      have hB₁_le : B₁ ≤ B := le_max_left B₁ B₂
      dsimp only [B₁] at hB₁_le; linarith
    · intro η hη
      let r : ℝ := Real.exp η.re
      have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
      have hη_exp : Complex.exp η =
          (r : ℂ) * ((Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ)) := by
        rw [← Complex.re_add_im η, hη, Complex.exp_add, Complex.ofReal_exp, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two_sub,
          Real.sin_pi_div_two_sub, mul_comm _ Complex.I]
      rw [Function.comp_apply]; dsimp only [G, tiltedGaussAvg]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := C₁ * Real.exp (Real.pi * δ ^ 2)) fun s hs ↦ ?_).trans ?_
      · have hs_sq : s ^ 2 ≤ δ ^ 2 := (sq_abs s).symm.trans_le (pow_le_pow_left₀ (abs_nonneg s)
          (abs_le.mpr (Ioc_subset_Icc_self (by rwa [uIoc_of_le (by linarith : -δ ≤ δ)] at hs))) 2)
        have hre_ray : ((Real.pi : ℂ) * c₀ * (Complex.exp η + (s : ℂ)) ^ 2).re =
            -Real.pi * r ^ 2 + Real.pi * s ^ 2 := by
          rw [hη_exp]
          let u₀ : ℂ := (Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ)
          have hc1 : (c₀ * u₀ ^ 2).re = -1 := by
            dsimp only [c₀, u₀]
            simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
              Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add]
            rw [Real.tan_eq_sin_div_cos]; field_simp [hcos_pos.ne']
            linarith [Real.sin_sq_add_cos_sq θ]
          have hc2 : (c₀ * u₀).re = 0 := by
            dsimp only [c₀, u₀]
            simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
              Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add, one_mul]
            rw [Real.tan_eq_sin_div_cos]; field_simp [hcos_pos.ne']; ring
          have hexp : (Real.pi : ℂ) * c₀ * ((r : ℂ) * u₀ + (s : ℂ)) ^ 2 =
              ((Real.pi * r ^ 2 : ℝ) : ℂ) * (c₀ * u₀ ^ 2) +
              ((2 * Real.pi * r * s : ℝ) : ℂ) * (c₀ * u₀) +
              ((Real.pi * s ^ 2 : ℝ) : ℂ) * c₀ := by push_cast; ring
          change ((Real.pi : ℂ) * c₀ * ((r : ℂ) * u₀ + (s : ℂ)) ^ 2).re = _
          rw [hexp, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul,
            Complex.re_ofReal_mul, Complex.re_ofReal_mul, hc1, hc2]
          dsimp only [c₀]; simp
        have him_ray : (Complex.exp η + (s : ℂ)).im ^ 2 = r ^ 2 * Real.cos θ ^ 2 := by
          rw [hη_exp]
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, zero_add, sq]; ring
        have hcos_le : Real.cos θ ^ 2 ≤ 1 := by
          nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ)]
        rw [norm_mul, Complex.norm_exp, hre_ray]
        calc Real.exp (-Real.pi * r ^ 2 + Real.pi * s ^ 2) *
              ‖fourierLaplacePi g (Complex.exp η + (s : ℂ))‖
            ≤ Real.exp (-Real.pi * r ^ 2 + Real.pi * δ ^ 2) *
                (C₁ * Real.exp (Real.pi * (r ^ 2 * Real.cos θ ^ 2))) := by
              gcongr; exact (hF_bd _).trans (by rw [him_ray])
          _ = C₁ * Real.exp (Real.pi * δ ^ 2 + Real.pi * r ^ 2 * (Real.cos θ ^ 2 - 1)) := by
              rw [mul_left_comm _ C₁, ← Real.exp_add]; congr 2; ring
          _ ≤ C₁ * Real.exp (Real.pi * δ ^ 2 + 0) := by
              gcongr
              exact mul_nonpos_of_nonneg_of_nonpos
                (mul_nonneg Real.pi_pos.le (sq_nonneg r)) (by linarith)
          _ = C₁ * Real.exp (Real.pi * δ ^ 2) := by rw [add_zero]
      · rw [hlen, show C₁ * Real.exp (Real.pi * δ ^ 2) * (2 * δ) = B₂ by dsimp only [B₂]; ring]
        exact le_max_right B₁ B₂
  have hζ_exp : Complex.exp ζ = w := Complex.exp_log hw_ne
  dsimp only [Function.comp_apply, G, c₀] at hstrip
  rwa [hζ_exp] at hstrip

private lemma norm_tiltedGaussAvg_one_le_quadrantI {g : ℝ → ℂ}
    (hg : MemLp (fun x : ℝ ↦ Real.exp (Real.pi * x ^ 2) • g x) 2 volume)
    (hFg : MemLp (fun ξ : ℝ ↦ Real.exp (Real.pi * ξ ^ 2) • 𝓕 g ξ) 2 volume)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, ∀ {z : ℂ}, 0 ≤ z.re → 0 ≤ z.im → ‖tiltedGaussAvg g 1 δ z‖ ≤ B := by
  obtain ⟨C₁, hC₁_nn, hF_bd⟩ := (integrable_fourierLaplacePi_and_norm_le hg).2
  have hF_diff := differentiable_fourierLaplacePi hg
  let B : ℝ := max (((∫ u : ℝ, (Real.exp (Real.pi * u ^ 2) * ‖𝓕 g u‖) ^ 2) + 2 * δ) / 2)
    (2 * δ * C₁ * Real.exp (Real.pi * δ ^ 2))
  refine ⟨B, ?_⟩
  have h_open (w : ℂ) (hw_re : 0 < w.re) (hw_im : 0 < w.im) :
      ‖tiltedGaussAvg g 1 δ w‖ ≤ B := by
    have hw_arg_lt : w.arg < Real.pi / 2 := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hw_re)
    let θ₀ : ℝ := (Real.pi / 2 - w.arg) / 2
    have hθ₀_pos : 0 < θ₀ := by dsimp only [θ₀]; linarith
    have hθ₀_lt : θ₀ < Real.pi / 2 := by
      have hw_arg_nn : 0 ≤ w.arg := Complex.arg_nonneg_iff.mpr hw_im.le
      dsimp only [θ₀]; linarith
    let M_w : ℝ := (‖w‖ + δ) ^ 2
    let bound_w : ℝ :=
      Real.exp (Real.pi * (1 + |Real.tan θ₀|) * M_w) * (C₁ * Real.exp (Real.pi * w.im ^ 2))
    have hlim_int : Tendsto
        (fun θ : ℝ ↦ tiltedGaussAvg g (1 + Complex.I * (Real.tan θ : ℂ)) δ w)
        (𝓝[>] 0) (𝓝 (tiltedGaussAvg g 1 δ w)) := by
      dsimp only [tiltedGaussAvg]
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ bound_w) ?_ ?_ intervalIntegrable_const ?_
      · refine .of_forall fun _ ↦ Continuous.aestronglyMeasurable ?_
        have hs : Continuous (fun s : ℝ ↦ w + (s : ℂ)) :=
          continuous_const.add Complex.continuous_ofReal
        exact (Continuous.cexp (continuous_const.mul (hs.pow 2))).mul (hF_diff.continuous.comp hs)
      · filter_upwards [Ioo_mem_nhdsGT hθ₀_pos] with θ hθ
        refine .of_forall fun s hs ↦ ?_
        have hs_abs : |s| ≤ δ := abs_le.mpr
          (Ioc_subset_Icc_self (by rwa [uIoc_of_le (by linarith : -δ ≤ δ)] at hs))
        have hws_sq : ‖w + (s : ℂ)‖ ^ 2 ≤ M_w := pow_le_pow_left₀ (norm_nonneg _)
          ((norm_add_le _ _).trans (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith)) 2
        have htan_le : |Real.tan θ| ≤ |Real.tan θ₀| := by
          rw [abs_of_nonneg (Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 (hθ.2.trans hθ₀_lt)).le,
            abs_of_nonneg (Real.tan_pos_of_pos_of_lt_pi_div_two hθ₀_pos hθ₀_lt).le]
          exact Real.strictMonoOn_tan.monotoneOn
            ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.trans hθ₀_lt⟩
            ⟨by linarith [hθ₀_pos, Real.pi_pos], hθ₀_lt⟩ hθ.2.le
        have hnorm_c : ‖(1 : ℂ) + Complex.I * (Real.tan θ : ℂ)‖ ≤ 1 + |Real.tan θ₀| :=
          (norm_add_le _ _).trans (by
            rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
            linarith)
        have hre_le : ((Real.pi : ℂ) * (1 + Complex.I * (Real.tan θ : ℂ)) *
            (w + (s : ℂ)) ^ 2).re ≤ Real.pi * (1 + |Real.tan θ₀|) * M_w := by
          refine (Complex.re_le_norm _).trans ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, norm_pow]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hnorm_c Real.pi_pos.le) hws_sq
            (sq_nonneg _) (mul_nonneg Real.pi_pos.le (by positivity))
        rw [norm_mul, Complex.norm_exp]
        exact mul_le_mul (Real.exp_le_exp.mpr hre_le)
          (by simpa using hF_bd (w + (s : ℂ))) (norm_nonneg _) (Real.exp_pos _).le
      · refine .of_forall fun s _ ↦ ?_
        have htan : ContinuousAt Real.tan 0 :=
          Real.continuousAt_tan.mpr (by simp [Real.cos_zero])
        have hcont : ContinuousAt (fun θ : ℝ ↦
            Complex.exp ((Real.pi : ℂ) * (1 + Complex.I * (Real.tan θ : ℂ)) * (w + (s : ℂ)) ^ 2) *
              fourierLaplacePi g (w + (s : ℂ))) 0 :=
          (((continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul
            (Complex.continuous_ofReal.continuousAt.comp htan)))).mul
              continuousAt_const).cexp.mul continuousAt_const)
        simpa [Real.tan_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim_int.norm ?_
    filter_upwards [Ioo_mem_nhdsGT hθ₀_pos] with θ hθ
    exact norm_tiltedGaussAvg_sector_le hg hFg hC₁_nn hF_bd hδ hθ.1 (hθ.2.trans hθ₀_lt)
      hw_re hw_im.le (by dsimp only [θ₀] at hθ; linarith [hθ.1, hθ.2])
  intro z hz_re hz_im
  have hΦ_cont : Continuous (fun w : ℂ ↦ ‖tiltedGaussAvg g 1 δ w‖) :=
    (differentiable_tiltedGaussAvg hg 1 hδ.le).continuous.norm
  have hcl : z ∈ closure (Ioi (0 : ℝ) ×ℂ Ioi (0 : ℝ)) := by
    rw [Complex.closure_reProdIm, closure_Ioi]; exact ⟨hz_re, hz_im⟩
  refine closure_minimal ?_ (isClosed_Iic.preimage hΦ_cont) hcl
  intro w hw
  rw [Complex.mem_reProdIm, mem_Ioi, mem_Ioi] at hw
  exact h_open w hw.1 hw.2

private lemma fourierLaplacePi_neg_fun (g : ℝ → ℂ) (w : ℂ) :
    fourierLaplacePi (fun x : ℝ ↦ g (-x)) w = fourierLaplacePi g (-w) := by
  rw [fourierLaplacePi, fourierLaplacePi, ← integral_neg_eq_self _ volume]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [neg_neg]; congr 2; push_cast; ring

private lemma fourierLaplacePi_conj_neg_fun (g : ℝ → ℂ) (w : ℂ) :
    fourierLaplacePi (fun x : ℝ ↦ starRingEnd ℂ (g (-x))) w =
      starRingEnd ℂ (fourierLaplacePi g (starRingEnd ℂ w)) := by
  rw [fourierLaplacePi, fourierLaplacePi, ← integral_neg_eq_self _ volume, ← integral_conj]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [neg_neg, map_mul, ← Complex.exp_conj]; congr 2
  simp only [map_neg, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_conj, Complex.ofReal_neg]; ring

private lemma memLp_rexp_sq_smul_neg {f : ℝ → ℂ}
    (hf : MemLp (fun x : ℝ ↦ Real.exp (Real.pi * x ^ 2) • f x) 2 volume) :
    MemLp (fun x : ℝ ↦ Real.exp (Real.pi * x ^ 2) • f (-x)) 2 volume :=
  (hf.comp_measurePreserving (Measure.measurePreserving_neg volume)).ae_eq
    (.of_forall fun x ↦ by dsimp only [Function.comp_apply]; rw [neg_sq])

private lemma memLp_rexp_sq_smul_conj {f : ℝ → ℂ}
    (hf : MemLp (fun x : ℝ ↦ Real.exp (Real.pi * x ^ 2) • f x) 2 volume) :
    MemLp (fun x : ℝ ↦ Real.exp (Real.pi * x ^ 2) • starRingEnd ℂ (f x)) 2 volume :=
  hf.mono ((by fun_prop : Continuous fun x : ℝ ↦
      Real.exp (Real.pi * x ^ 2)).aestronglyMeasurable.smul
    (Complex.continuous_conj.comp_aestronglyMeasurable
      ((memLp_two_of_memLp_rexp_sq_smul Real.pi_pos.le
        (by simpa [Real.norm_eq_abs, sq_abs] using hf)).aestronglyMeasurable)))
    (.of_forall fun _ ↦ by simp)

private lemma norm_tiltedGaussAvg_one_le_all {g : ℝ → ℂ}
    (hg : MemLp (fun x : ℝ ↦ Real.exp (Real.pi * x ^ 2) • g x) 2 volume)
    (hFg : MemLp (fun ξ : ℝ ↦ Real.exp (Real.pi * ξ ^ 2) • 𝓕 g ξ) 2 volume)
    {δ : ℝ} (hδ : 0 < δ) :
    Bornology.IsBounded (Set.range (tiltedGaussAvg g 1 δ)) := by
  have hg_neg := memLp_rexp_sq_smul_neg hg
  have hFg_neg : MemLp (fun ξ : ℝ ↦ Real.exp (Real.pi * ξ ^ 2) •
      𝓕 (fun x : ℝ ↦ g (-x)) ξ) 2 volume := by
    have hF (ξ : ℝ) : 𝓕 (fun x : ℝ ↦ g (-x)) ξ = 𝓕 g (-ξ) := by
      rw [← fourierLaplacePi_ofReal, fourierLaplacePi_neg_fun, ← Complex.ofReal_neg,
        fourierLaplacePi_ofReal]
    simp_rw [hF]; exact memLp_rexp_sq_smul_neg hFg
  have h_right {f : ℝ → ℂ}
      (hf : MemLp (fun x : ℝ ↦ Real.exp (Real.pi * x ^ 2) • f x) 2 volume)
      (hFf : MemLp (fun ξ : ℝ ↦ Real.exp (Real.pi * ξ ^ 2) • 𝓕 f ξ) 2 volume) :
      ∃ Br : ℝ, ∀ {w : ℂ}, 0 ≤ w.re → ‖tiltedGaussAvg f 1 δ w‖ ≤ Br := by
    obtain ⟨B₁, hB₁⟩ := norm_tiltedGaussAvg_one_le_quadrantI hf hFf hδ
    let f₂ : ℝ → ℂ := fun x ↦ starRingEnd ℂ (f (-x))
    have hf₂ : MemLp (fun x : ℝ ↦ Real.exp (Real.pi * x ^ 2) • f₂ x) 2 volume :=
      memLp_rexp_sq_smul_conj (memLp_rexp_sq_smul_neg hf)
    have hFf₂ : MemLp (fun ξ : ℝ ↦ Real.exp (Real.pi * ξ ^ 2) • 𝓕 f₂ ξ) 2 volume := by
      have hF (ξ : ℝ) : 𝓕 f₂ ξ = starRingEnd ℂ (𝓕 f ξ) := by
        dsimp only [f₂]; rw [← fourierLaplacePi_ofReal, fourierLaplacePi_conj_neg_fun]
        simp [fourierLaplacePi_ofReal]
      simp_rw [hF]; exact memLp_rexp_sq_smul_conj hFf
    obtain ⟨B₂, hB₂⟩ := norm_tiltedGaussAvg_one_le_quadrantI hf₂ hFf₂ hδ
    refine ⟨max B₁ B₂, fun {w} hw_re ↦ ?_⟩
    rcases le_total 0 w.im with hw_im | hw_im
    · exact (hB₁ hw_re hw_im).trans (le_max_left B₁ B₂)
    · have hconj : tiltedGaussAvg f 1 δ w =
          starRingEnd ℂ (tiltedGaussAvg f₂ 1 δ (starRingEnd ℂ w)) := by
        dsimp only [tiltedGaussAvg]
        rw [intervalIntegral.integral_of_le (by linarith : -δ ≤ δ),
          intervalIntegral.integral_of_le (by linarith : -δ ≤ δ), ← integral_conj]
        refine integral_congr_ae (.of_forall fun s ↦ ?_)
        dsimp only [f₂]; rw [fourierLaplacePi_conj_neg_fun]
        simp only [map_mul, map_one, ← Complex.exp_conj, map_add, map_pow,
          Complex.conj_ofReal, Complex.conj_conj]
      rw [hconj, Complex.norm_conj]
      exact (hB₂ (by simpa using hw_re) (by simpa using hw_im)).trans (le_max_right B₁ B₂)
  obtain ⟨Br₁, hBr₁⟩ := h_right hg hFg
  obtain ⟨Br₂, hBr₂⟩ := h_right hg_neg hFg_neg
  refine isBounded_iff_forall_norm_le.mpr ⟨max Br₁ Br₂, ?_⟩
  rintro _ ⟨w, rfl⟩
  rcases le_total 0 w.re with hw_re | hw_re
  · exact (hBr₁ hw_re).trans (le_max_left Br₁ Br₂)
  · have hneg_avg : tiltedGaussAvg g 1 δ w = tiltedGaussAvg (fun x : ℝ ↦ g (-x)) 1 δ (-w) := by
      dsimp only [tiltedGaussAvg]
      have hcomp := intervalIntegral.integral_comp_neg
        (fun s : ℝ ↦ Complex.exp ((Real.pi : ℂ) * 1 * (w + (s : ℂ)) ^ 2) *
          fourierLaplacePi g (w + (s : ℂ))) (a := -δ) (b := δ)
      rw [neg_neg] at hcomp; rw [← hcomp]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [fourierLaplacePi_neg_fun, Complex.ofReal_neg]
      rw [show (w + -(s : ℂ)) ^ 2 = (-w + (s : ℂ)) ^ 2 by ring,
        show -(-w + (s : ℂ)) = w + -(s : ℂ) by ring]
    rw [hneg_avg]
    exact (hBr₂ (by simpa using hw_re)).trans (le_max_right Br₁ Br₂)

private lemma tiltedGaussAvg_one_eq_zero {g : ℝ → ℂ}
    (hg : MemLp (fun x : ℝ ↦ Real.exp (Real.pi * x ^ 2) • g x) 2 volume)
    (hFg : MemLp (fun ξ : ℝ ↦ Real.exp (Real.pi * ξ ^ 2) • 𝓕 g ξ) 2 volume)
    {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    tiltedGaussAvg g 1 δ z = 0 := by
  obtain ⟨c_δ, hc_δ⟩ := (differentiable_tiltedGaussAvg hg 1 hδ.le).exists_const_forall_eq_of_bounded
    (norm_tiltedGaussAvg_one_le_all hg hFg hδ)
  have hc_zero : c_δ = 0 := by
    by_contra hc_ne
    have hc_pos : 0 < ‖c_δ‖ := norm_pos_iff.mpr hc_ne
    let ε : ℝ := ‖c_δ‖ / (2 * δ)
    have hε_pos : 0 < ε := div_pos hc_pos (by positivity)
    let Hsq : ℝ → ℝ := fun u ↦ (Real.exp (Real.pi * u ^ 2) * ‖𝓕 g u‖) ^ 2
    have hHsq_int : Integrable Hsq volume :=
      (hFg.integrable_norm_pow two_ne_zero).congr (.of_forall fun u ↦ by
        dsimp only [Hsq]; rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le])
    have h_tail_lim : Tendsto (fun r : ℝ ↦ ∫ u in (r - δ)..(r + δ), Hsq u) atTop (𝓝 0) := by
      have h0 := intervalIntegral_tendsto_integral_Ioi 0 hHsq_int.integrableOn tendsto_id
      have hsub := (h0.comp (tendsto_atTop_add_const_right atTop δ tendsto_id)).sub
        (h0.comp (tendsto_atTop_add_const_right atTop (-δ) tendsto_id))
      rw [sub_self] at hsub
      exact hsub.congr fun r ↦ by
        dsimp only [Function.comp_apply, id_eq]
        rw [show r + -δ = r - δ by ring]
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (hHsq_int.intervalIntegrable (a := 0) (b := r - δ))
          (hHsq_int.intervalIntegrable (a := r - δ) (b := r + δ))]
    have h_le_all (r : ℝ) :
        ‖c_δ‖ ≤ (2 * ε)⁻¹ * (∫ u in (r - δ)..(r + δ), Hsq u) + ‖c_δ‖ / 2 := by
      have hsub_int : IntervalIntegrable
          (fun s : ℝ ↦ (2 * ε)⁻¹ * Hsq (r + s) + ε / 2) volume (-δ) δ :=
        (((hHsq_int.comp_add_left r).intervalIntegrable).const_mul (2 * ε)⁻¹).add
          intervalIntegrable_const
      have hrhs_eq : ∫ s in (-δ)..δ, ((2 * ε)⁻¹ * Hsq (r + s) + ε / 2) =
          (2 * ε)⁻¹ * (∫ u in (r - δ)..(r + δ), Hsq u) + ‖c_δ‖ / 2 := by
        rw [intervalIntegral.integral_add
            (((hHsq_int.comp_add_left r).intervalIntegrable).const_mul _) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_left,
          intervalIntegral.integral_const, smul_eq_mul,
          show r + -δ = r - δ by ring, show δ - -δ = 2 * δ by ring]
        dsimp only [ε]; field_simp [hδ.ne']
      calc ‖c_δ‖ = ‖tiltedGaussAvg g 1 δ (r : ℂ)‖ := by rw [hc_δ (r : ℂ)]
        _ ≤ ∫ s in (-δ)..δ, ((2 * ε)⁻¹ * Hsq (r + s) + ε / 2) := by
            dsimp only [tiltedGaussAvg]
            refine intervalIntegral.norm_integral_le_of_norm_le (by linarith : -δ ≤ δ) ?_ hsub_int
            refine .of_forall fun s _ ↦ ?_
            have hrs : (r : ℂ) + (s : ℂ) = ((r + s : ℝ) : ℂ) := by push_cast; rfl
            rw [hrs, fourierLaplacePi_ofReal, norm_mul, Complex.norm_exp]
            have hre0 : ((Real.pi : ℂ) * 1 * ((r + s : ℝ) : ℂ) ^ 2).re = Real.pi * (r + s) ^ 2 := by
              simp [sq]
            rw [hre0]; dsimp only [Hsq]
            let u : ℝ := Real.exp (Real.pi * (r + s) ^ 2) * ‖𝓕 g (r + s)‖
            have h2 : 2 * ε * u ≤ u ^ 2 + ε ^ 2 := by linarith [sq_nonneg (u - ε)]
            calc u = 2 * ε * u / (2 * ε) := by field_simp [hε_pos.ne']
              _ ≤ (u ^ 2 + ε ^ 2) / (2 * ε) :=
                  div_le_div_of_nonneg_right h2 (by positivity : 0 ≤ 2 * ε)
              _ = (2 * ε)⁻¹ * u ^ 2 + ε / 2 := by field_simp [hε_pos.ne']
        _ = (2 * ε)⁻¹ * (∫ u in (r - δ)..(r + δ), Hsq u) + ‖c_δ‖ / 2 := hrhs_eq
    have hlim_rhs : Tendsto
        (fun r : ℝ ↦ (2 * ε)⁻¹ * (∫ u in (r - δ)..(r + δ), Hsq u) + ‖c_δ‖ / 2)
        atTop (𝓝 (‖c_δ‖ / 2)) := by
      simpa using (h_tail_lim.const_mul (2 * ε)⁻¹).add_const (‖c_δ‖ / 2)
    linarith [ge_of_tendsto hlim_rhs (.of_forall h_le_all)]
  rw [hc_δ z, hc_zero]

private lemma ae_eq_zero_of_fourier_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℂ} (hf_int : Integrable f volume) (hf_L2 : MemLp f 2 volume) (hFf : 𝓕 f = 0) :
    f =ᵐ[volume] 0 := by
  have hFLp_zero : (𝓕 (hf_L2.toLp f) : Lp ℂ 2 (volume : Measure E)) = 0 :=
    Lp.ext ((hf_int.coeFn_fourier_toLp hf_L2).trans
      (by rw [hFf]; exact (Lp.coeFn_zero ℂ 2 (volume : Measure E)).symm))
  have htoLp_zero : hf_L2.toLp f = 0 := by
    rw [← norm_eq_zero, ← Lp.norm_fourier_eq (hf_L2.toLp f), hFLp_zero, norm_zero]
  exact hf_L2.coeFn_toLp.symm.trans (htoLp_zero ▸ Lp.coeFn_zero ℂ 2 (volume : Measure E))

private lemma hardy_uncertainty_L2_real_pi {g : ℝ → ℂ}
    (hg : MemLp (fun x : ℝ ↦ Real.exp (Real.pi * x ^ 2) • g x) 2 volume)
    (hFg : MemLp (fun ξ : ℝ ↦ Real.exp (Real.pi * ξ ^ 2) • 𝓕 g ξ) 2 volume) :
    g =ᵐ[volume] 0 := by
  have hF_diff := differentiable_fourierLaplacePi hg
  have hFg_zero : 𝓕 g = 0 := by
    ext u
    rw [Pi.zero_apply, ← fourierLaplacePi_ofReal]
    let ϕ : ℝ → ℂ := fun s ↦
      Complex.exp ((Real.pi : ℂ) * ((u : ℂ) + (s : ℂ)) ^ 2) *
        fourierLaplacePi g ((u : ℂ) + (s : ℂ))
    have hϕ_cont : Continuous ϕ := by
      dsimp only [ϕ]
      have hs : Continuous (fun s : ℝ ↦ (u : ℂ) + (s : ℂ)) :=
        continuous_const.add Complex.continuous_ofReal
      exact (Continuous.cexp (continuous_const.mul (hs.pow 2))).mul (hF_diff.continuous.comp hs)
    have hϕ0 : ϕ 0 = 0 := by
      by_contra hne
      have hpos : 0 < ‖ϕ 0‖ := norm_pos_iff.mpr hne
      obtain ⟨δ, hδ_pos, hδ_close⟩ :=
        Metric.continuousAt_iff.mp hϕ_cont.continuousAt (‖ϕ 0‖ / 2) (half_pos hpos)
      let δ₁ : ℝ := δ / 2
      have hδ₁_pos : 0 < δ₁ := half_pos hδ_pos
      have havg0 : ∫ s in (-δ₁)..δ₁, ϕ s = 0 := by
        simpa [tiltedGaussAvg, ϕ] using tiltedGaussAvg_one_eq_zero hg hFg hδ₁_pos (u : ℂ)
      have hdiff_int : ∫ s in (-δ₁)..δ₁, (ϕ s - ϕ 0) = -((2 * δ₁ : ℝ) : ℂ) * ϕ 0 := by
        rw [intervalIntegral.integral_sub (hϕ_cont.intervalIntegrable (-δ₁) δ₁)
          intervalIntegrable_const, havg0, zero_sub, intervalIntegral.integral_const,
          Complex.real_smul]
        push_cast; ring
      have hnorm_eq : ‖∫ s in (-δ₁)..δ₁, (ϕ s - ϕ 0)‖ = 2 * δ₁ * ‖ϕ 0‖ := by
        rw [hdiff_int, norm_mul, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ 2 * δ₁)]
      have hnorm_le : ‖∫ s in (-δ₁)..δ₁, (ϕ s - ϕ 0)‖ ≤ δ₁ * ‖ϕ 0‖ := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖ϕ 0‖ / 2)
          fun s hs ↦ ?_).trans_eq ?_
        · have hs_abs : |s| ≤ δ₁ := abs_le.mpr
            (Ioc_subset_Icc_self (by rwa [uIoc_of_le (by linarith : -δ₁ ≤ δ₁)] at hs))
          have hs_lt : dist s 0 < δ := by
            rw [Real.dist_eq, sub_zero]; exact hs_abs.trans_lt (half_lt_self hδ_pos)
          simpa [dist_eq_norm] using (hδ_close hs_lt).le
        · rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]; ring
      linarith [mul_pos hδ₁_pos hpos]
    dsimp only [ϕ] at hϕ0
    rw [Complex.ofReal_zero, add_zero] at hϕ0
    exact (mul_eq_zero.mp hϕ0).resolve_left (Complex.exp_ne_zero _)
  have hg_mem : MemLp (fun x : ℝ ↦ Real.exp (Real.pi * ‖x‖ ^ 2) • g x) 2 volume := by
    simpa [Real.norm_eq_abs, sq_abs] using hg
  exact ae_eq_zero_of_fourier_eq_zero
    (integrable_of_memLp_rexp_sq_smul Real.pi_pos hg_mem)
    (memLp_two_of_memLp_rexp_sq_smul Real.pi_pos.le hg_mem) hFg_zero

/-- **One-dimensional $L^2$ Hardy uncertainty principle**: if `h : ℝ → ℂ` satisfies
`MemLp (fun x ↦ exp (a * x ^ 2) • h x) 2 volume` and
`MemLp (fun ξ ↦ exp (b * ξ ^ 2) • 𝓕 h ξ) 2 volume` with `a > 0`, `b > 0`, and `π ^ 2 ≤ a * b`,
then `h = 0` almost everywhere. -/
theorem hardy_uncertainty_L2_real {h : ℝ → ℂ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : Real.pi ^ 2 ≤ a * b)
    (hh : MemLp (fun x : ℝ ↦ Real.exp (a * x ^ 2) • h x) 2 volume)
    (hFh : MemLp (fun ξ : ℝ ↦ Real.exp (b * ξ ^ 2) • 𝓕 h ξ) 2 volume) :
    h =ᵐ[volume] 0 := by
  let s : ℝ := Real.sqrt (a * b)
  have hs_ge : Real.pi ≤ s := (Real.sqrt_sq Real.pi_pos.le).symm.trans_le (Real.sqrt_le_sqrt hab)
  have hba_pos : 0 < b / a := div_pos hb ha
  let c : ℝ := Real.sqrt (Real.sqrt (b / a))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hba_pos)
  have hc2 : c ^ 2 = Real.sqrt (b / a) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hac_eq : a * c ^ 2 = s := (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp (by
    rw [mul_pow, hc2, Real.sq_sqrt hba_pos.le, Real.sq_sqrt (mul_pos ha hb).le]
    field_simp [ha.ne'])
  have hbc_eq : b * (c⁻¹) ^ 2 = s := (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp (by
    rw [mul_pow, inv_pow, hc2, inv_pow, Real.sq_sqrt hba_pos.le, Real.sq_sqrt (mul_pos ha hb).le]
    field_simp [ha.ne', hb.ne'])
  have hdil_mem {f : ℝ → ℂ} (hf : MemLp f 2 volume) {r : ℝ} (hr : r ≠ 0) :
      MemLp (fun u : ℝ ↦ f (r • u)) 2 volume :=
    (memLp_two_iff_integrable_sq_norm
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_smul volume hr))).mpr
      (((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).comp_smul hr)
  have hmono_pi {f : ℝ → ℂ} (hf : MemLp (fun u : ℝ ↦ Real.exp (s * u ^ 2) • f u) 2 volume) :
      MemLp (fun u : ℝ ↦ Real.exp (Real.pi * u ^ 2) • f u) 2 volume := by
    have hf_m : AEStronglyMeasurable f volume :=
      (memLp_two_of_memLp_rexp_sq_smul (Real.pi_pos.le.trans hs_ge)
        (by simpa [Real.norm_eq_abs, sq_abs] using hf)).aestronglyMeasurable
    refine hf.mono ((by fun_prop : Continuous fun u : ℝ ↦
      Real.exp (Real.pi * u ^ 2)).aestronglyMeasurable.smul hf_m) (.of_forall fun u ↦ ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le]; gcongr
  let g : ℝ → ℂ := fun u ↦ h (c • u)
  have hg_s : MemLp (fun u : ℝ ↦ Real.exp (s * u ^ 2) • g u) 2 volume := by
    refine (hdil_mem hh hc_pos.ne').ae_eq (.of_forall fun u ↦ ?_)
    dsimp only [g, smul_eq_mul]; congr 2
    rw [show a * (c * u) ^ 2 = (a * c ^ 2) * u ^ 2 by ring, hac_eq]
  have hFg_s : MemLp (fun η : ℝ ↦ Real.exp (s * η ^ 2) • 𝓕 g η) 2 volume := by
    refine ((hdil_mem hFh (inv_ne_zero hc_pos.ne')).const_smul c⁻¹).ae_eq (.of_forall fun η ↦ ?_)
    dsimp only [Pi.smul_apply, g]
    rw [TauCeti.fourier_comp_smul h c η, Module.finrank_self ℝ, pow_one, abs_of_pos hc_pos,
      show b * (c⁻¹ • η) ^ 2 = (b * (c⁻¹) ^ 2) * η ^ 2 by rw [smul_eq_mul]; ring, hbc_eq, smul_comm]
  have hcomp := (Measure.quasiMeasurePreserving_smul (μ := (volume : Measure ℝ))
    (inv_ne_zero hc_pos.ne')).ae_eq_comp
      (hardy_uncertainty_L2_real_pi (hmono_pi hg_s) (hmono_pi hFg_s))
  refine EventuallyEq.trans (.of_forall fun x ↦ ?_) hcomp
  dsimp only [Function.comp_apply, g]; rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]

end OneDimL2Hardy

section MultidimHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def unitVectorSplitMeasEquiv {e : E} (he : ‖e‖ = 1) :
    (ℝ × (Submodule.span ℝ ({e} : Set E))ᗮ) ≃ᵐ E :=
  (MeasurableEquiv.prodCongr
      (LinearIsometryEquiv.toSpanUnitSingleton e he).toHomeomorph.toMeasurableEquiv
      (MeasurableEquiv.refl _)).trans
    ((MeasurableEquiv.toLp 2 _).trans
      ((Submodule.span ℝ ({e} : Set E)).orthogonalDecomposition.symm
        : _ ≃ₗᵢ[ℝ] E).toHomeomorph.toMeasurableEquiv)

private lemma unitVectorSplitMeasEquiv_apply {e : E} (he : ‖e‖ = 1)
    (p : ℝ × (Submodule.span ℝ ({e} : Set E))ᗮ) :
    unitVectorSplitMeasEquiv he p = p.1 • e + (p.2 : E) := by
  change (Submodule.span ℝ ({e} : Set E)).orthogonalDecomposition.symm
      (WithLp.toLp 2 (LinearIsometryEquiv.toSpanUnitSingleton e he p.1, p.2)) = _
  rw [Submodule.orthogonalDecomposition_symm_apply]; rfl

private lemma measurePreserving_unitVectorSplitMeasEquiv {e : E} (he : ‖e‖ = 1) :
    MeasurePreserving (unitVectorSplitMeasEquiv he) (volume.prod volume) volume :=
  (((Submodule.span ℝ ({e} : Set E)).orthogonalDecomposition.symm
      : _ ≃ₗᵢ[ℝ] E).measurePreserving).comp
    ((WithLp.volume_preserving_toLp
        (Submodule.span ℝ ({e} : Set E)) (Submodule.span ℝ ({e} : Set E))ᗮ).comp
      ((LinearIsometryEquiv.toSpanUnitSingleton e he).measurePreserving.prod
        (MeasurePreserving.id volume)))

private lemma norm_sq_unitVectorSplitMeasEquiv {e : E} (he : ‖e‖ = 1)
    (p : ℝ × (Submodule.span ℝ ({e} : Set E))ᗮ) :
    ‖unitVectorSplitMeasEquiv he p‖ ^ 2 = p.1 ^ 2 + ‖p.2‖ ^ 2 := by
  rw [unitVectorSplitMeasEquiv_apply, norm_add_sq_real]
  have horth : ⟪p.1 • e, (p.2 : E)⟫_ℝ = 0 :=
    p.2.property (p.1 • e) (Submodule.smul_mem _ p.1 (Submodule.mem_span_singleton_self e))
  rw [horth, mul_zero, add_zero, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs,
    Submodule.norm_coe]

private lemma inner_unitVectorSplitMeasEquiv {e : E} (he : ‖e‖ = 1)
    (p q : ℝ × (Submodule.span ℝ ({e} : Set E))ᗮ) :
    ⟪unitVectorSplitMeasEquiv he p, unitVectorSplitMeasEquiv he q⟫_ℝ =
      p.1 * q.1 + ⟪p.2, q.2⟫_ℝ := by
  rw [unitVectorSplitMeasEquiv_apply, unitVectorSplitMeasEquiv_apply,
    inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  have h1 : ⟪e, (q.2 : E)⟫_ℝ = 0 := q.2.property e (Submodule.mem_span_singleton_self e)
  have h2 : ⟪(p.2 : E), e⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact p.2.property e (Submodule.mem_span_singleton_self e)
  rw [h1, h2, mul_zero, mul_zero, add_zero, zero_add, Submodule.coe_inner]

private lemma fourier_partial_unitVectorSplit {e : E} (he : ‖e‖ = 1) {h : E → ℂ}
    (hh_int : Integrable h volume) (s : ℝ) (η : (Submodule.span ℝ ({e} : Set E))ᗮ) :
    𝓕 (fun t : ℝ ↦ 𝓕 (fun y : (Submodule.span ℝ ({e} : Set E))ᗮ ↦
      h (unitVectorSplitMeasEquiv he (t, y))) η) s =
      𝓕 h (unitVectorSplitMeasEquiv he (s, η)) := by
  let ψ := unitVectorSplitMeasEquiv he
  have hmp := measurePreserving_unitVectorSplitMeasEquiv he
  have hhψ_int : Integrable (fun p : ℝ × (Submodule.span ℝ ({e} : Set E))ᗮ ↦ h (ψ p))
      (volume.prod volume) := (hmp.integrable_comp_emb ψ.measurableEmbedding).mpr hh_int
  have hψ_cont : Continuous ψ := by
    have hψ_eq : (ψ : ℝ × _ → E) = fun p ↦ p.1 • e + (p.2 : E) :=
      funext (unitVectorSplitMeasEquiv_apply he)
    rw [hψ_eq]
    exact (continuous_fst.smul continuous_const).add (continuous_subtypeVal.comp continuous_snd)
  have hprod_int : Integrable
      (fun p : ℝ × _ ↦ 𝐞 (-⟪ψ p, ψ (s, η)⟫_ℝ) • h (ψ p)) (volume.prod volume) := by
    have hchar_cont : Continuous (fun p : ℝ × _ ↦ (𝐞 (-⟪ψ p, ψ (s, η)⟫_ℝ) : ℂ)) :=
      continuous_subtypeVal.comp
        (Real.continuous_fourierChar.comp (Continuous.neg (hψ_cont.inner continuous_const)))
    refine hhψ_int.norm.mono' (hchar_cont.aestronglyMeasurable.smul hhψ_int.aestronglyMeasurable)
      (.of_forall fun p ↦ by simp [Circle.norm_smul])
  have hcmul (u : Circle) (z : ℂ) : u • z = (u • (1 : ℂ)) * z := by
    calc u • z = u • (z • (1 : ℂ)) := by rw [smul_eq_mul, mul_one]
      _ = z • (u • (1 : ℂ)) := smul_comm u z (1 : ℂ)
      _ = (u • (1 : ℂ)) * z := by rw [smul_eq_mul, mul_comm]
  rw [Real.fourier_eq, Real.fourier_eq, ← hmp.integral_comp ψ.measurableEmbedding,
    integral_prod _ hprod_int]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only; rw [Real.fourier_eq, hcmul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only [ψ]
  rw [inner_unitVectorSplitMeasEquiv he (t, y) (s, η)]
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, mul_comm s t, neg_add, AddChar.map_add_eq_mul,
    mul_smul, ← hcmul]

private lemma integral_norm_sq_fourier_eq {f : E → ℂ}
    (hf_int : Integrable f volume) (hf_L2 : MemLp f 2 volume) :
    ∫ ξ : E, ‖𝓕 f ξ‖ ^ 2 = ∫ x : E, ‖f x‖ ^ 2 := by
  have hnorm_sq_Lp (u : Lp ℂ 2 (volume : Measure E)) : ‖u‖ ^ 2 = ∫ x : E, ‖u x‖ ^ 2 := by
    have hre : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u]; simp [sq]
    rw [← hre, L2.inner_def]
    have hpt (x : E) : ⟪u x, u x⟫_ℂ = ((‖u x‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    simp_rw [hpt]
    have hofR : (∫ x : E, ((‖u x‖ ^ 2 : ℝ) : ℂ)) = ((∫ x : E, ‖u x‖ ^ 2 : ℝ) : ℂ) :=
      integral_ofReal
    rw [hofR, Complex.ofReal_re]
  let u₂ : Lp ℂ 2 (volume : Measure E) := hf_L2.toLp f
  let u₁ : Lp ℂ 2 (volume : Measure E) := 𝓕 u₂
  have hu₁ : ∫ ξ : E, ‖u₁ ξ‖ ^ 2 = ∫ ξ : E, ‖𝓕 f ξ‖ ^ 2 :=
    integral_congr_ae ((hf_int.coeFn_fourier_toLp hf_L2).mono fun ξ hξ ↦ by
      dsimp only [u₁, u₂]; rw [hξ])
  have hu₂ : ∫ x : E, ‖u₂ x‖ ^ 2 = ∫ x : E, ‖f x‖ ^ 2 :=
    integral_congr_ae (hf_L2.coeFn_toLp.mono fun x hx ↦ by dsimp only [u₂]; rw [hx])
  rw [← hu₁, ← hnorm_sq_Lp u₁, ← hu₂, ← hnorm_sq_Lp u₂, Lp.norm_fourier_eq u₂]

private lemma fourier_cexp_neg_mul_norm_sq {γ : ℝ} (hγ : 0 < γ) (ξ : E) :
    𝓕 (fun x : E ↦ Complex.exp (-(γ : ℂ) * (‖x‖ : ℂ) ^ 2)) ξ =
      (((Real.pi / γ) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-((Real.pi ^ 2 / γ : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2) := by
  rw [fourier_gaussian_innerProductSpace (b := (γ : ℂ)) (by simpa using hγ) ξ]
  have h1 : ((Real.pi : ℂ) / (γ : ℂ)) ^ ((Module.finrank ℝ E : ℂ) / 2) =
      (((Real.pi / γ) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) := by
    rw [show ((Module.finrank ℝ E : ℂ) / 2) = (((Module.finrank ℝ E : ℝ) / 2 : ℝ) : ℂ) by
        push_cast; rfl,
      ← Complex.ofReal_div, ← Complex.ofReal_cpow (div_pos Real.pi_pos hγ).le]
  rw [h1, show -(Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (γ : ℂ) =
    -((Real.pi ^ 2 / γ : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2 by push_cast; ring]

private lemma gaussian_not_ae_eq_zero (γ : ℝ) :
    ¬ ((fun x : E ↦ Complex.exp (-(γ : ℂ) * (‖x‖ : ℂ) ^ 2)) =ᵐ[volume] 0) := fun hae ↦ by
  let h : E → ℂ := fun x ↦ Complex.exp (-(γ : ℂ) * (‖x‖ : ℂ) ^ 2)
  have hopen : IsOpen {x : E | h x ≠ 0} :=
    isOpen_ne_fun (by dsimp only [h]; fun_prop) continuous_const
  exact (hopen.measure_pos volume ⟨0, by simp [h]⟩).ne' (ae_iff.mp hae)

end MultidimHelpers

section MultidimL2Hardy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Multidimensional $L^2$ Hardy uncertainty principle** (Cowling, Escauriaza, Kenig, Ponce, and
Vega, 2010): on any finite-dimensional real inner product space `E` of positive dimension, if
`h : E → ℂ` satisfies `MemLp (fun x ↦ exp (a * ‖x‖ ^ 2) • h x) 2 volume` and
`MemLp (fun ξ ↦ exp (b * ‖ξ‖ ^ 2) • 𝓕 h ξ) 2 volume` with `a > 0`, `b > 0`, and `π ^ 2 ≤ a * b`,
then `h = 0` almost everywhere. -/
theorem hardy_uncertainty_L2 {h : E → ℂ} {a b : ℝ}
    (hdim : 0 < Module.finrank ℝ E) (ha : 0 < a) (hb : 0 < b) (hab : Real.pi ^ 2 ≤ a * b)
    (hh : MemLp (fun x : E ↦ Real.exp (a * ‖x‖ ^ 2) • h x) 2 volume)
    (hFh : MemLp (fun ξ : E ↦ Real.exp (b * ‖ξ‖ ^ 2) • 𝓕 h ξ) 2 volume) :
    h =ᵐ[volume] 0 := by
  have hh_int : Integrable h volume := integrable_of_memLp_rexp_sq_smul ha hh
  let e : E := (stdOrthonormalBasis ℝ E) ⟨0, hdim⟩
  have he : ‖e‖ = 1 := (stdOrthonormalBasis ℝ E).orthonormal.1 ⟨0, hdim⟩
  let E' := (Submodule.span ℝ ({e} : Set E))ᗮ
  let ψ : (ℝ × E') ≃ᵐ E := unitVectorSplitMeasEquiv he
  have hmp : MeasurePreserving ψ (volume.prod volume) volume :=
    measurePreserving_unitVectorSplitMeasEquiv he
  let G : ℝ → E' → ℂ := fun t η ↦ 𝓕 (fun y : E' ↦ h (ψ (t, y))) η
  have hhψ_int : Integrable (fun p : ℝ × E' ↦ h (ψ p)) (volume.prod volume) :=
    (hmp.integrable_comp_emb ψ.measurableEmbedding).mpr hh_int
  have hFG_eq (s : ℝ) (η : E') : 𝓕 (fun t : ℝ ↦ G t η) s = 𝓕 h (ψ (s, η)) :=
    fourier_partial_unitVectorSplit he hh_int s η
  have hG_meas : AEStronglyMeasurable (fun p : ℝ × E' ↦ G p.1 p.2) (volume.prod volume) := by
    let f₀ : ℝ × E' → ℂ := hhψ_int.aestronglyMeasurable.mk (fun p ↦ h (ψ p))
    have hK_sm : StronglyMeasurable
        (fun q : (ℝ × E') × E' ↦ 𝐞 (-⟪q.2, q.1.2⟫_ℝ) • f₀ (q.1.1, q.2)) :=
      ((continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
        (Continuous.neg (continuous_snd.inner
          (continuous_snd.comp continuous_fst))))).stronglyMeasurable).smul
        (hhψ_int.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    let G₀ : ℝ × E' → ℂ := fun p ↦ ∫ y : E', 𝐞 (-⟪y, p.2⟫_ℝ) • f₀ (p.1, y)
    refine ⟨G₀, hK_sm.integral_prod_right', ?_⟩
    have hae_t : ∀ᵐ t : ℝ ∂volume, ∀ η : E', G t η = G₀ (t, η) := by
      filter_upwards [Measure.ae_ae_of_ae_prod hhψ_int.aestronglyMeasurable.ae_eq_mk] with t ht η
      dsimp only [G, G₀]; rw [Real.fourier_eq]
      exact integral_congr_ae (Eventually.mono ht fun y hy ↦ by dsimp only [f₀]; rw [hy])
    exact Filter.Eventually.mono (Measure.quasiMeasurePreserving_fst.tendsto_ae hae_t)
      fun p hp ↦ hp p.2
  have hFh_sq : Integrable
      (fun p : ℝ × E' ↦ ‖Real.exp (b * ‖ψ p‖ ^ 2) • 𝓕 h (ψ p)‖ ^ 2) (volume.prod volume) :=
    (hmp.integrable_comp_emb ψ.measurableEmbedding).mpr (hFh.integrable_norm_pow two_ne_zero)
  have hFh_fiber : ∀ᵐ η : E' ∂volume,
      MemLp (fun s : ℝ ↦ Real.exp (b * s ^ 2) • 𝓕 (fun t : ℝ ↦ G t η) s) 2 volume := by
    filter_upwards [hFh_sq.prod_left_ae] with η hη_int
    have hcont_s : Continuous (fun s : ℝ ↦ Real.exp (b * s ^ 2) • 𝓕 (fun t : ℝ ↦ G t η) s) := by
      simp_rw [hFG_eq]
      have hψ_s : Continuous (fun s : ℝ ↦ ψ (s, η)) := by
        rw [show (fun s : ℝ ↦ ψ (s, η)) = fun s : ℝ ↦ s • e + (η : E) from
          funext fun s ↦ unitVectorSplitMeasEquiv_apply he (s, η)]; fun_prop
      exact (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (b * s ^ 2)).smul
        (hh_int.continuous_fourier.comp hψ_s)
    refine (memLp_two_iff_integrable_sq_norm hcont_s.aestronglyMeasurable).mpr ?_
    refine hη_int.mono' (hcont_s.norm.pow 2).aestronglyMeasurable (.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), hFG_eq s η]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le, norm_sq_unitVectorSplitMeasEquiv he (s, η)]
    dsimp only; gcongr; exact le_add_of_nonneg_right (sq_nonneg ‖η‖)
  have hh_sq_dom : Integrable
      (fun p : ℝ × E' ↦ ‖Real.exp (a * ‖ψ p‖ ^ 2) • h (ψ p)‖ ^ 2) (volume.prod volume) :=
    (hmp.integrable_comp_emb ψ.measurableEmbedding).mpr (hh.integrable_norm_pow two_ne_zero)
  have hh_sq_t : Integrable
      (fun p : ℝ × E' ↦ Real.exp (2 * a * p.1 ^ 2) * ‖h (ψ p)‖ ^ 2) (volume.prod volume) := by
    refine hh_sq_dom.mono'
      (((by fun_prop : Continuous fun p : ℝ × E' ↦
        Real.exp (2 * a * p.1 ^ 2)).aestronglyMeasurable).mul
        (hhψ_int.aestronglyMeasurable.norm.pow 2)) (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)),
      norm_smul, mul_pow, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_natCast_mul,
      norm_sq_unitVectorSplitMeasEquiv he p]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by push_cast; nlinarith [ha.le, sq_nonneg ‖p.2‖])) (sq_nonneg _)
  let w : ℝ × E' → ℝ := fun p ↦ ‖Real.exp (a * p.1 ^ 2) • G p.1 p.2‖ ^ 2
  have hw_meas : AEStronglyMeasurable w (volume.prod volume) :=
    (((by fun_prop : Continuous fun p : ℝ × E' ↦ Real.exp (a * p.1 ^ 2)).aestronglyMeasurable).smul
      hG_meas).norm.pow 2
  have hw_planch : ∀ᵐ t : ℝ ∂volume,
      Integrable (fun η : E' ↦ w (t, η)) volume ∧
        ∫ η : E', w (t, η) = ∫ y : E', Real.exp (2 * a * t ^ 2) * ‖h (ψ (t, y))‖ ^ 2 := by
    filter_upwards [hhψ_int.prod_right_ae, hh_sq_t.prod_right_ae] with t ht_int ht_sq
    have ht_L2 : MemLp (fun y : E' ↦ h (ψ (t, y))) 2 volume :=
      (memLp_two_iff_integrable_sq_norm ht_int.aestronglyMeasurable).mpr
        ((ht_sq.const_mul (Real.exp (-(2 * a * t ^ 2)))).congr (.of_forall fun y ↦ by
          dsimp only; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]))
    have hw_eq (η : E') : w (t, η) = Real.exp (2 * a * t ^ 2) * ‖G t η‖ ^ 2 := by
      dsimp only [w]; rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.exp_pos _).le,
        ← Real.exp_natCast_mul]; congr 2; ring
    refine ⟨?_, ?_⟩
    · simp_rw [hw_eq]; exact ((ht_int.memLp_fourier_two ht_L2).integrable_norm_pow
        two_ne_zero).const_mul _
    · simp_rw [hw_eq, integral_const_mul]; rw [integral_norm_sq_fourier_eq ht_int ht_L2]
  have hw_int : Integrable w (volume.prod volume) := by
    rw [integrable_prod_iff hw_meas]
    refine ⟨hw_planch.mono fun _ ht ↦ ht.1, hh_sq_t.integral_norm_prod_left.congr ?_⟩
    filter_upwards [hw_planch] with t ht
    rw [integral_congr_ae (.of_forall fun y ↦
        Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))),
      ← ht.2, integral_congr_ae (.of_forall fun η ↦ Real.norm_of_nonneg (sq_nonneg _))]
  have hG_zero_ae : ∀ᵐ η : E' ∂volume, (fun t : ℝ ↦ G t η) =ᵐ[volume] 0 := by
    filter_upwards [hG_meas.prodMk_right, hw_int.prod_left_ae, hFh_fiber] with η hη_m hη_i hη_F
    exact hardy_uncertainty_L2_real ha hb hab
      ((memLp_two_iff_integrable_sq_norm
        (((by fun_prop : Continuous fun t : ℝ ↦
          Real.exp (a * t ^ 2)).aestronglyMeasurable).smul hη_m)).mpr hη_i) hη_F
  have hw_int_zero : ∫ p : ℝ × E', w p ∂(volume.prod volume) = 0 := by
    rw [integral_prod_symm w hw_int]
    refine integral_eq_zero_of_ae (hG_zero_ae.mono fun η hη_zero ↦
      integral_eq_zero_of_ae (hη_zero.mono fun t ht ↦ ?_))
    change ‖Real.exp (a * t ^ 2) • G t η‖ ^ 2 = 0; simp [ht]
  have hh_sq_int_zero :
      ∫ p : ℝ × E', Real.exp (2 * a * p.1 ^ 2) * ‖h (ψ p)‖ ^ 2 ∂(volume.prod volume) = 0 := by
    rw [integral_prod _ hh_sq_t, ← hw_int_zero, integral_prod w hw_int]
    exact integral_congr_ae (hw_planch.mono fun _ ht ↦ ht.2.symm)
  have hhψ_zero : (fun p : ℝ × E' ↦ h (ψ p)) =ᵐ[volume.prod volume] 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg
      (fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hh_sq_t).mp hh_sq_int_zero] with p hp
    exact norm_eq_zero.mp
      (sq_eq_zero_iff.mp ((mul_eq_zero.mp hp).resolve_left (Real.exp_pos _).ne'))
  refine EventuallyEq.trans (.of_forall fun x ↦ ?_)
    ((hmp.symm ψ).quasiMeasurePreserving.ae_eq_comp hhψ_zero)
  dsimp only [Function.comp_apply]; rw [ψ.apply_symm_apply]

/-- **$L^2$-operator formulation of the multidimensional Hardy uncertainty principle**: on a
finite-dimensional real inner product space `E` of positive dimension, if `h : Lp ℂ 2 volume`
and its unitary $L^2$ Fourier transform `𝓕 h : Lp ℂ 2 volume` satisfy
`MemLp (fun x ↦ exp (a * ‖x‖ ^ 2) • h x) 2 volume` and
`MemLp (fun ξ ↦ exp (b * ‖ξ‖ ^ 2) • (𝓕 h) ξ) 2 volume` with `a > 0`, `b > 0`, and `π ^ 2 ≤ a * b`,
then `h = 0` in `Lp ℂ 2 volume`. -/
theorem hardy_uncertainty_L2_lp {h : Lp ℂ 2 (volume : Measure E)} {a b : ℝ}
    (hdim : 0 < Module.finrank ℝ E) (ha : 0 < a) (hb : 0 < b) (hab : Real.pi ^ 2 ≤ a * b)
    (hh : MemLp (fun x : E ↦ Real.exp (a * ‖x‖ ^ 2) • (h : E → ℂ) x) 2 volume)
    (hFh : MemLp (fun ξ : E ↦ Real.exp (b * ‖ξ‖ ^ 2) •
      ((𝓕 h : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ) 2 volume) :
    h = 0 := by
  have hh_int : Integrable (h : E → ℂ) volume := integrable_of_memLp_rexp_sq_smul ha hh
  have hh_L2 : MemLp (h : E → ℂ) 2 volume := Lp.memLp h
  have hF_eq : (𝓕 h : Lp ℂ 2 (volume : Measure E)) = 𝓕 (hh_L2.toLp (h : E → ℂ)) :=
    congrArg 𝓕 (Lp.ext hh_L2.coeFn_toLp).symm
  have hF_ae : ((𝓕 h : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume] 𝓕 (h : E → ℂ) := by
    rw [hF_eq]; exact hh_int.coeFn_fourier_toLp hh_L2
  have hFh_fn : MemLp (fun ξ : E ↦ Real.exp (b * ‖ξ‖ ^ 2) • 𝓕 (h : E → ℂ) ξ) 2 volume :=
    hFh.ae_eq (hF_ae.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  exact Lp.ext ((hardy_uncertainty_L2 hdim ha hb hab hh hFh_fn).trans
    (Lp.coeFn_zero ℂ 2 (volume : Measure E)).symm)

/-- **Subcritical $L^2$ Hardy witness (`a * b < π ^ 2`)**: on any finite-dimensional real inner
product space `E`, whenever `a > 0`, `b > 0`, and `a * b < π ^ 2`, there exists a continuous
function `h : E → ℂ` that is not almost everywhere zero and satisfies both
`MemLp (fun x ↦ exp (a * ‖x‖ ^ 2) • h x) 2 volume` and
`MemLp (fun ξ ↦ exp (b * ‖ξ‖ ^ 2) • 𝓕 h ξ) 2 volume`. -/
theorem exists_hardy_uncertainty_L2_lt {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a * b < Real.pi ^ 2) :
    ∃ h : E → ℂ, Continuous h ∧ ¬ (h =ᵐ[volume] 0) ∧
      MemLp (fun x : E ↦ Real.exp (a * ‖x‖ ^ 2) • h x) 2 volume ∧
      MemLp (fun ξ : E ↦ Real.exp (b * ‖ξ‖ ^ 2) • 𝓕 h ξ) 2 volume := by
  have ha_lt : a < Real.pi ^ 2 / b := (lt_div_iff₀ hb).mpr hab
  let γ : ℝ := (a + Real.pi ^ 2 / b) / 2
  have ha_γ : a < γ := by dsimp only [γ]; linarith
  have hγ_pos : 0 < γ := ha.trans ha_γ
  have hb_γ : b < Real.pi ^ 2 / γ := by
    have hγ_lt : γ < Real.pi ^ 2 / b := by dsimp only [γ]; linarith
    rw [lt_div_iff₀ hb] at hγ_lt; exact (lt_div_iff₀ hγ_pos).mpr (by linarith)
  let h : E → ℂ := fun x ↦ Complex.exp (-(γ : ℂ) * (‖x‖ : ℂ) ^ 2)
  have hh_cont : Continuous h := by dsimp only [h]; fun_prop
  refine ⟨h, hh_cont, gaussian_not_ae_eq_zero γ, ?_, ?_⟩
  · have hmeas : AEStronglyMeasurable (fun x : E ↦ Real.exp (a * ‖x‖ ^ 2) • h x) volume :=
      (by fun_prop : Continuous fun x : E ↦ Real.exp (a * ‖x‖ ^ 2)).aestronglyMeasurable.smul
        hh_cont.aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
    refine (integrable_rexp_neg_mul_norm_sq (E := E)
      (by linarith : 0 < 2 * (γ - a))).congr (.of_forall fun x ↦ ?_)
    dsimp only [h]
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp,
      show (-(γ : ℂ) * (‖x‖ : ℂ) ^ 2).re = -γ * ‖x‖ ^ 2 by simp [sq],
      ← Real.exp_add, ← Real.exp_natCast_mul]
    congr 1; ring
  · let S : ℝ := (Real.pi / γ) ^ ((Module.finrank ℝ E : ℝ) / 2)
    simp_rw [show ∀ ξ : E, 𝓕 h ξ =
      (S : ℂ) * Complex.exp (-((Real.pi ^ 2 / γ : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2) from
        fourier_cexp_neg_mul_norm_sq hγ_pos]
    have hcontF : Continuous (fun ξ : E ↦ Real.exp (b * ‖ξ‖ ^ 2) •
        ((S : ℂ) * Complex.exp (-((Real.pi ^ 2 / γ : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2))) := by fun_prop
    refine (memLp_two_iff_integrable_sq_norm hcontF.aestronglyMeasurable).mpr ?_
    refine ((integrable_rexp_neg_mul_norm_sq (E := E)
      (by linarith : 0 < 2 * (Real.pi ^ 2 / γ - b))).const_mul (S ^ 2)).congr
        (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.rpow_nonneg (div_pos Real.pi_pos hγ_pos).le _), Complex.norm_exp,
      show (-((Real.pi ^ 2 / γ : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2).re =
        -(Real.pi ^ 2 / γ) * ‖ξ‖ ^ 2 by simp [sq],
      mul_pow, mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, mul_left_comm _ (S ^ 2),
      ← Real.exp_add]
    congr 2; ring

end MultidimL2Hardy

section MultidimLinftyHardy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma nonneg_of_ae_gaussian_bound {h : E → ℂ} {a C : ℝ}
    (hh : ∀ᵐ x ∂volume, ‖h x‖ ≤ C * Real.exp (-a * ‖x‖ ^ 2)) : 0 ≤ C := by
  have hne : (volume : Measure E) ≠ 0 := fun hv ↦ by
    have hpos := isOpen_univ.measure_pos (volume : Measure E) Set.univ_nonempty
    rw [hv] at hpos; simp at hpos
  have : NeZero (volume : Measure E) := ⟨hne⟩
  obtain ⟨x, hx⟩ := hh.exists
  exact nonneg_of_mul_nonneg_left ((norm_nonneg (h x)).trans hx) (Real.exp_pos _)

/-- **Multidimensional $L^\infty$ Hardy uncertainty principle (supercritical almost-everywhere
regime `π ^ 2 < a * b`)**: on any finite-dimensional real inner product space `E` of positive
dimension, if `‖h x‖ ≤ C * exp (-a * ‖x‖ ^ 2)` for almost every `x : E` and
`‖𝓕 h ξ‖ ≤ C * exp (-b * ‖ξ‖ ^ 2)` for almost every `ξ : E` with `a > 0`, `b > 0`, and
`π ^ 2 < a * b`, then `h = 0` almost everywhere. -/
theorem hardy_uncertainty_Linfty_gt_ae {h : E → ℂ}
    (hh_meas : AEStronglyMeasurable h volume) (hdim : 0 < Module.finrank ℝ E)
    {a b C : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : Real.pi ^ 2 < a * b)
    (hh : ∀ᵐ x ∂volume, ‖h x‖ ≤ C * Real.exp (-a * ‖x‖ ^ 2))
    (hFh : ∀ᵐ ξ ∂volume, ‖𝓕 h ξ‖ ≤ C * Real.exp (-b * ‖ξ‖ ^ 2)) :
    h =ᵐ[volume] 0 := by
  have hC : 0 ≤ C := nonneg_of_ae_gaussian_bound hh
  have ha_gt : Real.pi ^ 2 / b < a := (div_lt_iff₀ hb).mpr hab
  let a' : ℝ := (a + Real.pi ^ 2 / b) / 2
  have ha'_pos : 0 < a' := half_pos (add_pos ha (div_pos (sq_pos_of_pos Real.pi_pos) hb))
  have ha'_lt : a' < a := by dsimp only [a']; linarith
  let b' : ℝ := Real.pi ^ 2 / a'
  have hb'_pos : 0 < b' := div_pos (sq_pos_of_pos Real.pi_pos) ha'_pos
  have hb'_lt : b' < b := by
    have ha'_gt : Real.pi ^ 2 / b < a' := by dsimp only [a']; linarith
    rw [div_lt_iff₀ hb] at ha'_gt; exact (div_lt_iff₀ ha'_pos).mpr (by linarith)
  have hab' : Real.pi ^ 2 ≤ a' * b' := by dsimp only [b']; rw [mul_div_cancel₀ _ ha'_pos.ne']
  have hh' : MemLp (fun x : E ↦ Real.exp (a' * ‖x‖ ^ 2) • h x) 2 volume := by
    have hmeas : AEStronglyMeasurable (fun x : E ↦ Real.exp (a' * ‖x‖ ^ 2) • h x) volume :=
      (by fun_prop : Continuous fun x : E ↦ Real.exp (a' * ‖x‖ ^ 2)).aestronglyMeasurable.smul
        hh_meas
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
    refine ((integrable_rexp_neg_mul_norm_sq (E := E)
      (by linarith : 0 < 2 * (a - a'))).const_mul (C ^ 2)).mono'
        (hmeas.norm.pow 2) (hh.mono fun x hx ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc (Real.exp (a' * ‖x‖ ^ 2) * ‖h x‖) ^ 2
        ≤ (Real.exp (a' * ‖x‖ ^ 2) * (C * Real.exp (-a * ‖x‖ ^ 2))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le) 2
      _ = C ^ 2 * Real.exp (-(2 * (a - a')) * ‖x‖ ^ 2) := by
          rw [mul_left_comm _ C, ← Real.exp_add, mul_pow, ← Real.exp_natCast_mul]; congr 2; ring
  have hh_int : Integrable h volume := integrable_of_memLp_rexp_sq_smul ha'_pos hh'
  have hFh' : MemLp (fun ξ : E ↦ Real.exp (b' * ‖ξ‖ ^ 2) • 𝓕 h ξ) 2 volume := by
    have hmeas : AEStronglyMeasurable (fun ξ : E ↦ Real.exp (b' * ‖ξ‖ ^ 2) • 𝓕 h ξ) volume :=
      (by fun_prop : Continuous fun ξ : E ↦ Real.exp (b' * ‖ξ‖ ^ 2)).aestronglyMeasurable.smul
        hh_int.continuous_fourier.aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
    refine ((integrable_rexp_neg_mul_norm_sq (E := E)
      (by linarith : 0 < 2 * (b - b'))).const_mul (C ^ 2)).mono'
        (hmeas.norm.pow 2) (hFh.mono fun ξ hξ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc (Real.exp (b' * ‖ξ‖ ^ 2) * ‖𝓕 h ξ‖) ^ 2
        ≤ (Real.exp (b' * ‖ξ‖ ^ 2) * (C * Real.exp (-b * ‖ξ‖ ^ 2))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hξ (Real.exp_pos _).le) 2
      _ = C ^ 2 * Real.exp (-(2 * (b - b')) * ‖ξ‖ ^ 2) := by
          rw [mul_left_comm _ C, ← Real.exp_add, mul_pow, ← Real.exp_natCast_mul]; congr 2; ring
  exact hardy_uncertainty_L2 hdim ha'_pos hb'_pos hab' hh' hFh'

/-- **Multidimensional $L^\infty$ Hardy uncertainty principle (supercritical pointwise regime
`π ^ 2 < a * b`)**: on any finite-dimensional real inner product space `E` of positive dimension,
if `‖h x‖ ≤ C * exp (-a * ‖x‖ ^ 2)` for all `x : E` and `‖𝓕 h ξ‖ ≤ C * exp (-b * ‖ξ‖ ^ 2)` for all
`ξ : E` with `a > 0`, `b > 0`, and `π ^ 2 < a * b`, then `h = 0` almost everywhere. -/
theorem hardy_uncertainty_Linfty_gt {h : E → ℂ}
    (hh_meas : AEStronglyMeasurable h volume) (hdim : 0 < Module.finrank ℝ E)
    {a b C : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : Real.pi ^ 2 < a * b)
    (hh : ∀ x : E, ‖h x‖ ≤ C * Real.exp (-a * ‖x‖ ^ 2))
    (hFh : ∀ ξ : E, ‖𝓕 h ξ‖ ≤ C * Real.exp (-b * ‖ξ‖ ^ 2)) :
    h =ᵐ[volume] 0 :=
  hardy_uncertainty_Linfty_gt_ae hh_meas hdim ha hb hab (.of_forall hh) (.of_forall hFh)

/-- **Multidimensional $L^\infty$ Hardy uncertainty principle (critical equality regime
`a * b = π ^ 2`)**: on any finite-dimensional real inner product space `E`, if
`‖h x‖ ≤ C * exp (-a * ‖x‖ ^ 2)` for all `x : E` and `‖𝓕 h ξ‖ ≤ C * exp (-b * ‖ξ‖ ^ 2)` for all
`ξ : E` with `a > 0`, `b > 0`, and `a * b = π ^ 2`, then `h` equals a complex scalar multiple of
the Gaussian `x ↦ exp (-a * ‖x‖ ^ 2)` almost everywhere. -/
theorem hardy_uncertainty_Linfty_eq {h : E → ℂ}
    (hh_meas : AEStronglyMeasurable h volume)
    {a b C : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b = Real.pi ^ 2)
    (hh : ∀ x : E, ‖h x‖ ≤ C * Real.exp (-a * ‖x‖ ^ 2))
    (hFh : ∀ ξ : E, ‖𝓕 h ξ‖ ≤ C * Real.exp (-b * ‖ξ‖ ^ 2)) :
    ∃ A : ℂ, h =ᵐ[volume] fun x : E ↦ A * Complex.exp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg (h 0)).trans (hh 0)
  have hh_int : Integrable h volume :=
    ((integrable_rexp_neg_mul_norm_sq (E := E) ha).const_mul C).mono' hh_meas (.of_forall hh)
  have hh_L2 : MemLp h 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hh_meas).mpr ?_
    refine ((integrable_rexp_neg_mul_norm_sq (E := E)
      (by positivity : 0 < 2 * a)).const_mul (C ^ 2)).mono' (hh_meas.norm.pow 2)
        (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hh x) 2).trans_eq
      (by rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; ring)
  have hb_eq : Real.pi ^ 2 / a = b := (div_eq_iff ha.ne').mpr (mul_comm a b ▸ hab.symm)
  have h_radial {e : E} (he : ‖e‖ = 1) (u : ℝ) :
      𝓕 h (u • e) = 𝓕 h 0 * Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2) := by
    let E' := (Submodule.span ℝ ({e} : Set E))ᗮ
    let ψ : (ℝ × E') ≃ᵐ E := unitVectorSplitMeasEquiv he
    have hhψ_int : Integrable (fun p : ℝ × E' ↦ h (ψ p)) (volume.prod volume) :=
      ((measurePreserving_unitVectorSplitMeasEquiv he).integrable_comp_emb
        ψ.measurableEmbedding).mpr hh_int
    let g : ℝ → ℂ := fun t ↦ ∫ y : E', h (ψ (t, y))
    have hg_meas : AEStronglyMeasurable g volume :=
      hhψ_int.aestronglyMeasurable.integral_prod_right'
    have hFg_slice (v : ℝ) : 𝓕 g v = 𝓕 h (v • e) := by
      have hv_eq : ψ (v, 0) = v • e := by
        rw [unitVectorSplitMeasEquiv_apply he (v, 0), Submodule.coe_zero, add_zero]
      have hg_f0 : g = fun t : ℝ ↦ 𝓕 (fun y : E' ↦ h (ψ (t, y))) 0 := by
        ext t; dsimp only [g]; rw [Real.fourier_eq]
        exact integral_congr_ae (.of_forall fun y ↦ by simp)
      rw [← hv_eq, ← fourier_partial_unitVectorSplit he hh_int v 0, hg_f0]
    let I_E' : ℝ := ∫ y : E', Real.exp (-a * ‖y‖ ^ 2)
    let C_max : ℝ := max C (C * I_E')
    have hC_max_nn : 0 ≤ C_max := hC.trans (le_max_left _ _)
    have hg_bd (t : ℝ) : ‖g t‖ ≤ C_max * Real.exp (-a * t ^ 2) := by
      have hdom_t : Integrable
          (fun y : E' ↦ C * Real.exp (-a * t ^ 2) * Real.exp (-a * ‖y‖ ^ 2)) volume :=
        (integrable_rexp_neg_mul_norm_sq (E := E') ha).const_mul (C * Real.exp (-a * t ^ 2))
      have hle1 : ‖g t‖ ≤ ∫ y : E', C * Real.exp (-a * t ^ 2) * Real.exp (-a * ‖y‖ ^ 2) := by
        refine (norm_integral_le_integral_norm _).trans ?_
        by_cases hint : Integrable (fun y : E' ↦ ‖h (ψ (t, y))‖) volume
        · refine integral_mono hint hdom_t fun y ↦ (hh (ψ (t, y))).trans_eq ?_
          rw [norm_sq_unitVectorSplitMeasEquiv he (t, y), mul_add, Real.exp_add]; ring
        · rw [integral_undef hint]; exact integral_nonneg fun _ ↦ by positivity
      exact (hle1.trans_eq (by rw [integral_const_mul]; dsimp only [I_E']; ring)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    let β : ℝ := b / (4 * Real.pi ^ 2)
    have hβ_pos : 0 < β := div_pos hb (by positivity)
    have haβ : a * β = 1 / 4 := by
      dsimp only [β]; rw [← mul_div_assoc, hab]; field_simp [Real.pi_ne_zero]
    have hFg_bd (w : ℝ) : ‖fourierTransformC g w‖ ≤ C_max * Real.exp (-β * w ^ 2) := by
      rw [fourierTransformC_ofReal, hFg_slice]
      refine (hFh _).trans ?_
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs,
        show -b * (-w / (2 * Real.pi)) ^ 2 = -β * w ^ 2 by
          dsimp only [β]; field_simp [Real.pi_ne_zero]; ring]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    obtain ⟨A_e, hA_e⟩ := hardy_uncertainty_eq hg_meas ha hβ_pos hC_max_nn haβ hg_bd hFg_bd
    have hFg_eval (v : ℝ) :
        𝓕 h (v • e) = (A_e * (((Real.pi / a) ^ ((1 : ℝ) / 2) : ℝ) : ℂ)) *
          Complex.exp (-(b : ℂ) * (v : ℂ) ^ 2) := by
      rw [← hFg_slice v]
      have hcongr : 𝓕 g v =
          A_e * 𝓕 (fun t : ℝ ↦ Complex.exp (-(a : ℂ) * (‖t‖ : ℂ) ^ 2)) v := by
        rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
        refine integral_congr_ae (hA_e.mono fun t ht ↦ ?_)
        have htsq : (t : ℂ) ^ 2 = (‖t‖ : ℂ) ^ 2 := by norm_cast; rw [Real.norm_eq_abs, sq_abs]
        dsimp only; rw [ht]; dsimp only
        rw [htsq, ← smul_eq_mul, smul_comm, smul_eq_mul]
      have hgauss_v := fourier_cexp_neg_mul_norm_sq (E := ℝ) ha v
      rw [Module.finrank_self ℝ, Nat.cast_one, hb_eq] at hgauss_v
      rw [hcongr, hgauss_v, show (‖v‖ : ℂ) ^ 2 = (v : ℂ) ^ 2 by
        norm_cast; rw [Real.norm_eq_abs, sq_abs], mul_assoc]
    have h0_eval := hFg_eval 0
    simp only [zero_smul, Complex.ofReal_zero, zero_pow two_ne_zero, mul_zero,
      Complex.exp_zero, mul_one] at h0_eval
    rw [hFg_eval u, ← h0_eval]
  have hFh_all (ξ : E) : 𝓕 h ξ = 𝓕 h 0 * Complex.exp (-(b : ℂ) * (‖ξ‖ : ℂ) ^ 2) := by
    rcases eq_or_ne ξ 0 with rfl | hξ_ne
    · simp
    · have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ_ne
      let e : E := ‖ξ‖⁻¹ • ξ
      have he : ‖e‖ = 1 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']
      simpa [e, smul_smul, mul_inv_cancel₀ hpos.ne'] using h_radial he ‖ξ‖
  let S : ℝ := (Real.pi / a) ^ ((Module.finrank ℝ E : ℝ) / 2)
  have hS_pos : 0 < S := Real.rpow_pos_of_pos (div_pos Real.pi_pos ha) _
  let A : ℂ := 𝓕 h 0 / (S : ℂ)
  refine ⟨A, ?_⟩
  let G_fn : E → ℂ := fun x ↦ A * Complex.exp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2)
  have hG_cont : Continuous G_fn := by dsimp only [G_fn]; fun_prop
  have hG_int : Integrable G_fn volume := by
    refine ((integrable_rexp_neg_mul_norm_sq (E := E) ha).const_mul ‖A‖).mono'
      hG_cont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    dsimp only [G_fn]
    rw [norm_mul, Complex.norm_exp, show (-(a : ℂ) * (‖x‖ : ℂ) ^ 2).re = -a * ‖x‖ ^ 2 by simp [sq]]
  have hG_L2 : MemLp G_fn 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hG_cont.aestronglyMeasurable).mpr ?_
    refine ((integrable_rexp_neg_mul_norm_sq (E := E)
      (by positivity : 0 < 2 * a)).const_mul (‖A‖ ^ 2)).congr (.of_forall fun x ↦ ?_)
    dsimp only [G_fn]
    rw [norm_mul, Complex.norm_exp,
      show (-(a : ℂ) * (‖x‖ : ℂ) ^ 2).re = -a * ‖x‖ ^ 2 by simp [sq],
      mul_pow, ← Real.exp_natCast_mul]
    congr 2; ring
  have hchar_int {f : E → ℂ} (hf : Integrable f volume) (ξ : E) :
      Integrable (fun x : E ↦ 𝐞 (-⟪x, ξ⟫_ℝ) • f x) volume := by
    have hcont : Continuous (fun x : E ↦ (𝐞 (-⟪x, ξ⟫_ℝ) : ℂ)) :=
      continuous_subtypeVal.comp
        (Real.continuous_fourierChar.comp (Continuous.neg (continuous_id.inner continuous_const)))
    exact hf.norm.mono' (hcont.aestronglyMeasurable.smul hf.aestronglyMeasurable)
      (.of_forall fun x ↦ by simp [Circle.norm_smul])
  have hdiff_fourier : 𝓕 (h - G_fn) = 0 := by
    ext ξ
    have hFG_ξ : 𝓕 G_fn ξ = 𝓕 h ξ := by
      have hpull : 𝓕 G_fn ξ =
          A * 𝓕 (fun x : E ↦ Complex.exp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2)) ξ := by
        rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x ↦ by
          dsimp only [G_fn]; rw [← smul_eq_mul, smul_comm, smul_eq_mul])
      rw [hpull, fourier_cexp_neg_mul_norm_sq ha ξ, hb_eq, ← mul_assoc]
      dsimp only [A]
      rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hS_pos.ne'), hFh_all ξ]
    have hsub_int : 𝓕 (h - G_fn) ξ = 𝓕 h ξ - 𝓕 G_fn ξ := by
      rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq,
        ← integral_sub (hchar_int hh_int ξ) (hchar_int hG_int ξ)]
      exact integral_congr_ae (.of_forall fun x ↦ by simp [Pi.sub_apply, smul_sub])
    rw [hsub_int, hFG_ξ, sub_self, Pi.zero_apply]
  filter_upwards [ae_eq_zero_of_fourier_eq_zero (hh_int.sub hG_int) (hh_L2.sub hG_L2)
    hdiff_fourier] with x hx
  exact sub_eq_zero.mp hx

/-- **Multidimensional $L^\infty$ Hardy uncertainty principle (critical almost-everywhere regime
`a * b = π ^ 2`)**: on any finite-dimensional real inner product space `E`, if
`‖h x‖ ≤ C * exp (-a * ‖x‖ ^ 2)` for almost every `x : E` and
`‖𝓕 h ξ‖ ≤ C * exp (-b * ‖ξ‖ ^ 2)` for almost every `ξ : E` with `a > 0`, `b > 0`, and
`a * b = π ^ 2`, then `h` equals a complex scalar multiple of `x ↦ exp (-a * ‖x‖ ^ 2)` almost
everywhere. -/
theorem hardy_uncertainty_Linfty_eq_ae {h : E → ℂ}
    (hh_meas : AEStronglyMeasurable h volume)
    {a b C : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b = Real.pi ^ 2)
    (hh : ∀ᵐ x ∂volume, ‖h x‖ ≤ C * Real.exp (-a * ‖x‖ ^ 2))
    (hFh : ∀ᵐ ξ ∂volume, ‖𝓕 h ξ‖ ≤ C * Real.exp (-b * ‖ξ‖ ^ 2)) :
    ∃ A : ℂ, h =ᵐ[volume] fun x : E ↦ A * Complex.exp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2) := by
  classical
  have hC : 0 ≤ C := nonneg_of_ae_gaussian_bound hh
  let h₁ : E → ℂ := fun x ↦ if ‖h x‖ ≤ C * Real.exp (-a * ‖x‖ ^ 2) then h x else 0
  have hh₁_ae : h =ᵐ[volume] h₁ := hh.mono fun x hx ↦ by dsimp only [h₁]; split_ifs; · rfl
  have hh₁_meas : AEStronglyMeasurable h₁ volume := hh_meas.congr hh₁_ae
  have hh₁_bd (x : E) : ‖h₁ x‖ ≤ C * Real.exp (-a * ‖x‖ ^ 2) := by
    dsimp only [h₁]; split_ifs with hx; · exact hx
    · rw [norm_zero]; positivity
  have hh₁_int : Integrable h₁ volume :=
    ((integrable_rexp_neg_mul_norm_sq (E := E) ha).const_mul C).mono' hh₁_meas (.of_forall hh₁_bd)
  have hFh₁_eq (ξ : E) : 𝓕 h₁ ξ = 𝓕 h ξ := by
    rw [Real.fourier_eq, Real.fourier_eq]
    exact integral_congr_ae (hh₁_ae.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  have hFh₁_ae : ∀ᵐ ξ ∂volume, ‖𝓕 h₁ ξ‖ ≤ C * Real.exp (-b * ‖ξ‖ ^ 2) :=
    hFh.mono fun ξ hξ ↦ by rwa [hFh₁_eq]
  have hFh₁_bd (ξ : E) : ‖𝓕 h₁ ξ‖ ≤ C * Real.exp (-b * ‖ξ‖ ^ 2) := by
    by_contra hlt; push Not at hlt
    let U : Set E := {η : E | C * Real.exp (-b * ‖η‖ ^ 2) < ‖𝓕 h₁ η‖}
    have hU_open : IsOpen U := isOpen_lt (by fun_prop) hh₁_int.continuous_fourier.norm
    exact (hU_open.measure_pos volume ⟨ξ, hlt⟩).ne'
      (measure_mono_null (fun η hη ↦ not_le.mpr hη) (ae_iff.mp hFh₁_ae))
  obtain ⟨A, hA⟩ := hardy_uncertainty_Linfty_eq hh₁_meas ha hb hab hh₁_bd hFh₁_bd
  exact ⟨A, hh₁_ae.trans hA⟩

/-- **Canonical critical Gaussian witness (`a * b = π ^ 2`)**: on any finite-dimensional real inner
product space `E`, for `a > 0` and `a * b = π ^ 2`, the Gaussian
`h x = exp (-a * ‖x‖ ^ 2)` is continuous, not almost everywhere zero, and satisfies
`‖h x‖ = exp (-a * ‖x‖ ^ 2)` and
`‖𝓕 h ξ‖ = (π / a) ^ (finrank ℝ E / 2) * exp (-b * ‖ξ‖ ^ 2)`. -/
theorem hardy_uncertainty_Linfty_eq_gaussian {a b : ℝ}
    (ha : 0 < a) (hab : a * b = Real.pi ^ 2) :
    let h : E → ℂ := fun x ↦ Complex.exp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2)
    Continuous h ∧ ¬ (h =ᵐ[volume] 0) ∧
      (∀ x : E, ‖h x‖ = Real.exp (-a * ‖x‖ ^ 2)) ∧
      (∀ ξ : E, ‖𝓕 h ξ‖ =
        (Real.pi / a) ^ ((Module.finrank ℝ E : ℝ) / 2) * Real.exp (-b * ‖ξ‖ ^ 2)) := by
  intro h
  have hb_eq : Real.pi ^ 2 / a = b := (div_eq_iff ha.ne').mpr (mul_comm a b ▸ hab.symm)
  refine ⟨by dsimp only [h]; fun_prop, gaussian_not_ae_eq_zero a, fun x ↦ ?_, fun ξ ↦ ?_⟩
  · dsimp only [h]
    rw [Complex.norm_exp, show (-(a : ℂ) * (‖x‖ : ℂ) ^ 2).re = -a * ‖x‖ ^ 2 by simp [sq]]
  · dsimp only [h]
    rw [fourier_cexp_neg_mul_norm_sq ha ξ, hb_eq, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (div_pos Real.pi_pos ha).le _), Complex.norm_exp,
      show (-(b : ℂ) * (‖ξ‖ : ℂ) ^ 2).re = -b * ‖ξ‖ ^ 2 by simp [sq]]

end MultidimLinftyHardy

end MeasureTheory

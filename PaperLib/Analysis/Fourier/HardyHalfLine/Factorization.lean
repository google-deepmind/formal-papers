module

public import PaperLib.Analysis.Complex.HalfPlaneHardy.HardySpace
public import PaperLib.Analysis.Fourier.PaleyWienerConvex

import PaperLib.Analysis.Complex.HalfPlaneHardy.SzegoJensen
import PaperLib.Analysis.LaplaceTransform.PaleyWiener.TwoSided
import Mathlib.Analysis.Convex.Integral

/-!
# Half-Plane `H¹ → H² · H²` Factorization and `H² → PW((0, ∞))` Boundary Traces

This module establishes the outer–inner factorization of right-half-plane $H^1$ functions into
products of right-half-plane $H^2$ functions via the Szegő–Jensen inequality, together with the
Paley–Wiener embedding of right-half-plane $H^2$ boundary traces into $\mathrm{PW}((0, \infty))$
and the Fourier convolution formula for products in $\mathrm{PW}((0, \infty))$.

## Main declarations

* `MeasureTheory.exists_halfPlane_factorization_of_isRightHalfPlaneHardy`:
  half-plane $H^1 \to H^2 \cdot H^2$ outer–inner factorization via the Szegő–Jensen inequality.
* `MeasureTheory.Lp.isPaleyWienerOn_Ioi_zero_of_halfPlane_bound`:
  right-half-plane $H^2$ functions with uniform vertical $L^2$ bounds have vertical boundary
  slices lying in $\mathrm{PW}((0, \infty))$.
* `MeasureTheory.Lp.fourier_prod_eq_integral_Ioo_of_pw_Ioi_zero`:
  for $u, v \in \mathrm{PW}((0, \infty))$ and $w = u \cdot v$ a.e.,
  $\mathcal{F}w(\xi) = \int_0^\xi \mathcal{F}u(\eta)\,\mathcal{F}v(\xi - \eta)\,\mathrm{d}\eta$.

## References

* Konstantinos Bampouras, *Nehari's Theorem and Hardy's inequality for Paley--Wiener spaces*,
  arXiv:2504.05986 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Complex Filter MeasureTheory Set
open scoped ENNReal FourierTransform Real SchwartzMap Topology

namespace MeasureTheory

section Factorization

private lemma isOpen_re_gt (σ₀ : ℝ) : IsOpen {s : ℂ | σ₀ < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

private lemma inv_one_add_sq_le_const_mul_poissonKernelRight {D : ℝ} (hD : 0 < D) (y₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, (1 + t ^ 2)⁻¹ ≤ C * Real.poissonKernelRight D (t - y₀) := by
  let M : ℝ := D ^ 2 + 2 * y₀ ^ 2 + 2
  refine ⟨M * Real.pi / D, by positivity, fun t ↦ ?_⟩
  rw [Real.poissonKernelRight_apply]
  have hpoly : D ^ 2 + (t - y₀) ^ 2 ≤ M * (1 + t ^ 2) := by
    have h1 : (t - y₀) ^ 2 ≤ 2 * t ^ 2 + 2 * y₀ ^ 2 := by nlinarith [sq_nonneg (t + y₀)]
    have h2 : 0 ≤ (D ^ 2 + 2 * y₀ ^ 2) * t ^ 2 := by positivity
    dsimp only [M]; nlinarith
  have hinv : (1 + t ^ 2)⁻¹ ≤ M * (D ^ 2 + (t - y₀) ^ 2)⁻¹ := by
    rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact hpoly
  calc (1 + t ^ 2)⁻¹ ≤ M * (D ^ 2 + (t - y₀) ^ 2)⁻¹ := hinv
    _ = (M * Real.pi / D) * (D / (Real.pi * (D ^ 2 + (t - y₀) ^ 2))) := by
        field_simp [Real.pi_ne_zero, hD.ne']

private lemma poissonKernelRight_le_const_div_one_add_sq {D : ℝ} (hD : 0 < D) (y₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, Real.poissonKernelRight D (t - y₀) ≤ C * (1 + t ^ 2)⁻¹ := by
  let M : ℝ := (1 + 2 * y₀ ^ 2) / D ^ 2 + 2
  refine ⟨D * M / Real.pi, by positivity, fun t ↦ ?_⟩
  rw [Real.poissonKernelRight_apply]
  have hpoly : 1 + t ^ 2 ≤ M * (D ^ 2 + (t - y₀) ^ 2) := by
    have h1 : t ^ 2 ≤ 2 * (t - y₀) ^ 2 + 2 * y₀ ^ 2 := by nlinarith [sq_nonneg (t - 2 * y₀)]
    have h2 : 1 + 2 * y₀ ^ 2 ≤ (1 + 2 * y₀ ^ 2) / D ^ 2 * D ^ 2 := by
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hD.ne')]
    have h3 : 0 ≤ (1 + 2 * y₀ ^ 2) / D ^ 2 * (t - y₀) ^ 2 := by positivity
    have h4 : 0 ≤ 2 * D ^ 2 := by positivity
    dsimp only [M]; nlinarith
  have hinv : (D ^ 2 + (t - y₀) ^ 2)⁻¹ ≤ M * (1 + t ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm, ← div_eq_mul_inv,
      div_le_iff₀ (by positivity)]
    linarith
  calc D / (Real.pi * (D ^ 2 + (t - y₀) ^ 2))
      = (D / Real.pi) * (D ^ 2 + (t - y₀) ^ 2)⁻¹ := by field_simp [Real.pi_ne_zero]
    _ ≤ (D / Real.pi) * (M * (1 + t ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = (D * M / Real.pi) * (1 + t ^ 2)⁻¹ := by ring

private lemma outerLog_ker_integrable {w : ℝ → ℝ}
    (hw : Integrable (fun t : ℝ ↦ w t / (1 + t ^ 2)) volume)
    (hmeas_w : AEStronglyMeasurable w volume) {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun t : ℝ ↦
      ((s - (t : ℂ) * I)⁻¹ - ((t : ℂ) * I) / (1 + (t : ℂ) ^ 2)) * (w t : ℂ)) volume := by
  have hsub_ne : ∀ t : ℝ, s - (t : ℂ) * I ≠ 0 := fun t h ↦ by
    have hre := congrArg Complex.re h
    simp only [sub_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      sub_zero, zero_re] at hre
    linarith
  have hden_ne : ∀ t : ℝ, (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := fun t ↦ by
    exact_mod_cast (by positivity : 0 < 1 + t ^ 2).ne'
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦
      ((s - (t : ℂ) * I)⁻¹ - ((t : ℂ) * I) / (1 + (t : ℂ) ^ 2)) * (w t : ℂ)) volume :=
    ((((by fun_prop : Continuous fun t : ℝ ↦ s - (t : ℂ) * I).aemeasurable.inv.sub
      (Continuous.div (by fun_prop) (by fun_prop) hden_ne).aemeasurable).aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hmeas_w))
  let M₀ := max (2 + 2 * ‖s‖) ((1 + 2 * (‖s‖ + 1) * ‖s‖) / s.re)
  refine (hw.norm.const_mul M₀).mono hmeas (.of_forall fun t ↦ ?_)
  have h1t : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hker_eq : ((s - (t : ℂ) * I)⁻¹ - ((t : ℂ) * I) / (1 + (t : ℂ) ^ 2)) =
      (1 - (t : ℂ) * I * s) / ((s - (t : ℂ) * I) * (1 + (t : ℂ) ^ 2)) := by
    field_simp [hsub_ne t, hden_ne t]; ring_nf; simp [Complex.I_sq]
  have hnorm_sub_re : s.re ≤ ‖s - (t : ℂ) * I‖ :=
    (le_abs_self s.re).trans (by simpa using Complex.abs_re_le_norm (s - (t : ℂ) * I))
  have hnorm_sub_im : |s.im - t| ≤ ‖s - (t : ℂ) * I‖ := by
    simpa using Complex.abs_im_le_norm (s - (t : ℂ) * I)
  have hnum : ‖(1 : ℂ) - (t : ℂ) * I * s‖ ≤ 1 + |t| * ‖s‖ :=
    (norm_sub_le _ _).trans_eq (by simp [Complex.norm_real, Real.norm_eq_abs, Complex.norm_I])
  have hquot : ‖(1 : ℂ) - (t : ℂ) * I * s‖ / ‖s - (t : ℂ) * I‖ ≤ M₀ := by
    by_cases ht : 2 * (‖s‖ + 1) ≤ |t|
    · have ht1 : 1 ≤ |t| := by linarith [norm_nonneg s]
      have him : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
      have hsub : |t| / 2 ≤ ‖s - (t : ℂ) * I‖ := by
        have htri : |t| - |s.im| ≤ |s.im - t| := by
          have := abs_sub_abs_le_abs_sub t s.im; rwa [abs_sub_comm] at this
        exact (by linarith : |t| / 2 ≤ |t| - |s.im|).trans (htri.trans hnorm_sub_im)
      refine le_trans (div_le_div₀ (by positivity) hnum (by positivity) hsub) (le_max_of_le_left ?_)
      rw [div_le_iff₀ (by positivity)]; nlinarith [ht1]
    · push Not at ht
      have hnum' : ‖(1 : ℂ) - (t : ℂ) * I * s‖ ≤ 1 + 2 * (‖s‖ + 1) * ‖s‖ := by
        nlinarith [norm_nonneg s]
      exact (div_le_div₀ (by positivity) hnum' hs hnorm_sub_re).trans (le_max_right _ _)
  have hnorm_den : ‖(1 : ℂ) + (t : ℂ) ^ 2‖ = 1 + t ^ 2 := by
    rw [show (1 : ℂ) + (t : ℂ) ^ 2 = ((1 + t ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg h1t.le]
  rw [hker_eq, norm_mul, norm_div, norm_mul, hnorm_den, Complex.norm_real, Real.norm_eq_abs]
  calc (‖(1 : ℂ) - (t : ℂ) * I * s‖ / (‖s - (t : ℂ) * I‖ * (1 + t ^ 2))) * |w t|
      = (‖(1 : ℂ) - (t : ℂ) * I * s‖ / ‖s - (t : ℂ) * I‖) * ‖w t / (1 + t ^ 2)‖ := by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos h1t]
        field_simp [(norm_pos_iff.mpr (hsub_ne t)).ne', h1t.ne']
    _ ≤ M₀ * ‖w t / (1 + t ^ 2)‖ := mul_le_mul_of_nonneg_right hquot (norm_nonneg _)
    _ ≤ ‖M₀ * ‖w t / (1 + t ^ 2)‖‖ := le_abs_self _

private lemma hasDerivAt_outerLog {w : ℝ → ℝ}
    (hw : Integrable (fun t : ℝ ↦ w t / (1 + t ^ 2)) volume)
    (hmeas_w : AEStronglyMeasurable w volume) {s₀ : ℂ} (hs₀ : 0 < s₀.re) :
    HasDerivAt
      (fun s : ℂ ↦ (2 * (Real.pi : ℂ))⁻¹ *
        ∫ t : ℝ, ((s - (t : ℂ) * I)⁻¹ - ((t : ℂ) * I) / (1 + (t : ℂ) ^ 2)) * (w t : ℂ))
      ((2 * (Real.pi : ℂ))⁻¹ *
        ∫ t : ℝ, (-((s₀ - (t : ℂ) * I) ^ 2)⁻¹) * (w t : ℂ)) s₀ := by
  let r : ℝ := s₀.re / 2
  have hr : 0 < r := half_pos hs₀
  let R : ℝ := ‖s₀‖ + r
  let K : ℂ → ℝ → ℂ := fun s t ↦
    ((s - (t : ℂ) * I)⁻¹ - ((t : ℂ) * I) / (1 + (t : ℂ) ^ 2)) * (w t : ℂ)
  let K' : ℂ → ℝ → ℂ := fun s t ↦ (-((s - (t : ℂ) * I) ^ 2)⁻¹) * (w t : ℂ)
  have hs_props : ∀ s ∈ Metric.ball s₀ r, r ≤ s.re ∧ ‖s‖ ≤ R := fun s hs ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hs
    have hnorm_re : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
      simpa only [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
    have h1 : -(s₀.re / 2) ≤ s.re - s₀.re := (abs_le.mp (hnorm_re.trans hs.le)).1
    exact ⟨by dsimp only [r]; linarith, by dsimp only [R]; linarith [norm_sub_norm_le s s₀]⟩
  have hsub_ne : ∀ s ∈ Metric.ball s₀ r, ∀ t : ℝ, s - (t : ℂ) * I ≠ 0 := fun s hs t h ↦ by
    have hre := congrArg Complex.re h
    simp only [sub_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      sub_zero, zero_re] at hre
    linarith [(hs_props s hs).1]
  have hden_ne : ∀ t : ℝ, (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := fun t ↦ by
    exact_mod_cast (by positivity : 0 < 1 + t ^ 2).ne'
  have hdiff_pt : ∀ t : ℝ, ∀ s ∈ Metric.ball s₀ r, HasDerivAt (fun z : ℂ ↦ K z t) (K' s t) s := by
    intro t s hs
    have hd2 : HasDerivAt (fun z : ℂ ↦ (z - (t : ℂ) * I)⁻¹) (-1 / (s - (t : ℂ) * I) ^ 2) s :=
      (((hasDerivAt_id s).sub_const _).inv (hsub_ne s hs t)).congr_deriv (by simp)
    exact ((hd2.sub_const (((t : ℂ) * I) / (1 + (t : ℂ) ^ 2))).mul_const (w t : ℂ)).congr_deriv
      (by simp [K', neg_div])
  have hbd_K' : ∀ s ∈ Metric.ball s₀ r, ∀ t : ℝ,
      ‖K' s t‖ ≤ max 8 ((1 + 4 * (R + 1) ^ 2) / r ^ 2) * |w t / (1 + t ^ 2)| := by
    intro s hs t; obtain ⟨hre, hn⟩ := hs_props s hs
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have h1t : (0 : ℝ) < 1 + t ^ 2 := by positivity
    have hnorm_sub_re : r ≤ ‖s - (t : ℂ) * I‖ :=
      hre.trans ((le_abs_self s.re).trans (by simpa using Complex.abs_re_le_norm (s - (t : ℂ) * I)))
    have hnorm_sub_im : |s.im - t| ≤ ‖s - (t : ℂ) * I‖ := by
      simpa using Complex.abs_im_le_norm (s - (t : ℂ) * I)
    have hquot_le : (1 + t ^ 2) / ‖s - (t : ℂ) * I‖ ^ 2 ≤
        max 8 ((1 + 4 * (R + 1) ^ 2) / r ^ 2) := by
      by_cases ht : 2 * (R + 1) ≤ |t|
      · have him : |s.im| ≤ R := (Complex.abs_im_le_norm s).trans hn
        have hsub : |t| / 2 ≤ ‖s - (t : ℂ) * I‖ := by
          have htri : |t| - |s.im| ≤ |s.im - t| := by
            have := abs_sub_abs_le_abs_sub t s.im; rwa [abs_sub_comm] at this
          exact (by linarith : |t| / 2 ≤ |t| - |s.im|).trans (htri.trans hnorm_sub_im)
        have hsq : t ^ 2 / 4 ≤ ‖s - (t : ℂ) * I‖ ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hsub 2
          rwa [div_pow, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] at h1
        have ht2 : 1 ≤ t ^ 2 := by nlinarith [show 1 ≤ |t| by linarith, sq_abs t]
        refine le_trans (div_le_div₀ (by positivity) (by linarith : 1 + t ^ 2 ≤ 2 * t ^ 2)
          (by positivity) hsq) (le_max_of_le_left ?_)
        rw [div_le_iff₀ (by positivity)]; linarith
      · push Not at ht
        have hnum : 1 + t ^ 2 ≤ 1 + 4 * (R + 1) ^ 2 := by
          have h1 : t ^ 2 ≤ (2 * (R + 1)) ^ 2 := by
            rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg _) ht.le 2
          linarith
        exact (div_le_div₀ (by positivity) hnum (by positivity)
          (pow_le_pow_left₀ hr.le hnorm_sub_re 2)).trans (le_max_right _ _)
    rw [show K' s t = (-((s - (t : ℂ) * I) ^ 2)⁻¹) * (w t : ℂ) from rfl,
      norm_mul, norm_neg, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      show (‖s - (t : ℂ) * I‖ ^ 2)⁻¹ * |w t| =
        ((1 + t ^ 2) / ‖s - (t : ℂ) * I‖ ^ 2) * |w t / (1 + t ^ 2)| by
        rw [abs_div, abs_of_pos h1t]; field_simp [h1t.ne']]
    exact mul_le_mul_of_nonneg_right hquot_le (abs_nonneg _)
  have hmeas_K : ∀ s : ℂ, AEStronglyMeasurable (K s) volume := fun s ↦
    ((((by fun_prop : Continuous fun t : ℝ ↦ s - (t : ℂ) * I).aemeasurable.inv.sub
      (Continuous.div (by fun_prop) (by fun_prop) hden_ne).aemeasurable).aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hmeas_w))
  have hmeas_K' : AEStronglyMeasurable (K' s₀) volume :=
    ((((continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).pow 2).inv₀
      fun t ↦ pow_ne_zero 2 (hsub_ne s₀ (Metric.mem_ball_self hr) t)).neg.aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hmeas_w)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hr)
    (.of_forall hmeas_K) (outerLog_ker_integrable hw hmeas_w hs₀) hmeas_K'
    (.of_forall fun t s hs ↦ hbd_K' s hs t) (hw.norm.const_mul _)
    (.of_forall fun t s hs ↦ hdiff_pt t s hs)).2.const_mul (2 * (Real.pi : ℂ))⁻¹

private lemma integrable_poissonKernelRight_sub {σ : ℝ} (hσ : 0 < σ) (ω : ℝ) :
    Integrable (fun t : ℝ ↦ Real.poissonKernelRight σ (t - ω)) volume ∧
      ∫ t : ℝ, Real.poissonKernelRight σ (t - ω) = 1 :=
  ⟨by simpa only [smul_eq_mul, mul_one] using ((Real.integrable_poissonKernelRight_iff hσ
      (fun _ ↦ (1 : ℝ))).mpr (integrableOn_const (hs := by simp))).comp_sub_right ω,
    by rw [integral_sub_right_eq_self (Real.poissonKernelRight σ) ω,
      Real.integral_poissonKernelRight hσ]⟩

private lemma integrable_poissonKernelRight_sub_left {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    Integrable (fun ω : ℝ ↦ Real.poissonKernelRight σ (t - ω)) volume ∧
      ∫ ω : ℝ, Real.poissonKernelRight σ (t - ω) = 1 :=
  ⟨by simpa only [← Real.poissonKernelRight_neg σ (t - _), neg_sub] using
      (integrable_poissonKernelRight_sub hσ t).1,
    by have hcov := integral_sub_left_eq_self (Real.poissonKernelRight σ) volume t
       rwa [Real.integral_poissonKernelRight hσ] at hcov⟩

/-- **Half-plane `H¹ → H² · H²` outer–inner factorization.**
For any nontrivial right-half-plane Hardy pair `(F, f)` at abscissa `0` with `f ∈ L¹(ℝ)`,
there exist holomorphic functions `G, H` on `{s : ℂ | 0 < s.re}` with `G * H = F` on
`{s : ℂ | 0 < s.re}` and uniform vertical `L²` norm bounds `∫ ‖G(σ + iω)‖² dω ≤ ∫ ‖f‖` and
`∫ ‖H(σ + iω)‖² dω ≤ ∫ ‖f‖` for every `σ > 0`. -/
theorem exists_halfPlane_factorization_of_isRightHalfPlaneHardy
    {F : ℂ → ℂ} {f : ℝ → ℂ} (hF : Complex.IsRightHalfPlaneHardy F f 0)
    (hf1 : Integrable f volume) (hne : ∃ s₀ : ℂ, 0 < s₀.re ∧ F s₀ ≠ 0) :
    ∃ G H : ℂ → ℂ,
      DifferentiableOn ℂ G {s : ℂ | 0 < s.re} ∧
      DifferentiableOn ℂ H {s : ℂ | 0 < s.re} ∧
      (∀ s : ℂ, 0 < s.re → G s * H s = F s) ∧
      (∀ σ : ℝ, 0 < σ →
        Integrable (fun ω : ℝ ↦ ‖G ((σ : ℂ) + (ω : ℂ) * I)‖ ^ 2) volume ∧
        Integrable (fun ω : ℝ ↦ ‖H ((σ : ℂ) + (ω : ℂ) * I)‖ ^ 2) volume ∧
        ∫ ω : ℝ, ‖G ((σ : ℂ) + (ω : ℂ) * I)‖ ^ 2 ≤ ∫ t : ℝ, ‖f t‖ ∧
        ∫ ω : ℝ, ‖H ((σ : ℂ) + (ω : ℂ) * I)‖ ^ 2 ≤ ∫ t : ℝ, ‖f t‖) := by
  obtain ⟨s₀, hs₀, hFs₀⟩ := hne
  have hs₀_eq : ((0 + s₀.re : ℝ) : ℂ) + (s₀.im : ℂ) * I = s₀ := by apply Complex.ext <;> simp
  obtain ⟨hlog₀, _, _, _⟩ := hF.szego_jensen_inequality hs₀ s₀.im (hs₀_eq.symm ▸ hFs₀)
  have hae_ne : ∀ᵐ t : ℝ ∂volume, f t ≠ 0 := hF.ae_ne_zero ⟨s₀, hs₀, hFs₀⟩
  obtain ⟨C₁, _, hle_ker⟩ := inv_one_add_sq_le_const_mul_poissonKernelRight hs₀ s₀.im
  have hmeas_log : AEStronglyMeasurable (fun t : ℝ ↦ Real.log ‖f t‖) volume :=
    (Real.measurable_log.comp_aemeasurable
      hF.aestronglyMeasurable.norm.aemeasurable).aestronglyMeasurable
  have hlog_div : Integrable (fun t : ℝ ↦ Real.log ‖f t‖ / (1 + t ^ 2)) volume := by
    refine (hlog₀.norm.const_mul C₁).mono
      (hmeas_log.aemeasurable.div
        (by fun_prop : Continuous fun t : ℝ ↦ 1 + t ^ 2).aemeasurable).aestronglyMeasurable
      (.of_forall fun t ↦ ?_)
    have h1t : (0 : ℝ) < 1 + t ^ 2 := by positivity
    calc ‖Real.log ‖f t‖ / (1 + t ^ 2)‖
        = |Real.log ‖f t‖| * (1 + t ^ 2)⁻¹ := by
          rw [Real.norm_eq_abs, abs_div, abs_of_pos h1t, div_eq_mul_inv]
      _ ≤ |Real.log ‖f t‖| * (C₁ * Real.poissonKernelRight s₀.re (t - s₀.im)) :=
          mul_le_mul_of_nonneg_left (hle_ker t) (abs_nonneg _)
      _ = C₁ * ‖Real.log ‖f t‖ * Real.poissonKernelRight s₀.re (t - s₀.im)‖ := by
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_pos (Real.poissonKernelRight_pos hs₀ (t - s₀.im))]; ring
      _ ≤ ‖C₁ * ‖Real.log ‖f t‖ * Real.poissonKernelRight s₀.re (t - s₀.im)‖‖ := le_abs_self _
  let L : ℂ → ℂ := fun s ↦ (2 * (Real.pi : ℂ))⁻¹ *
    ∫ t : ℝ, ((s - (t : ℂ) * I)⁻¹ - ((t : ℂ) * I) / (1 + (t : ℂ) ^ 2)) * (Real.log ‖f t‖ : ℂ)
  let H : ℂ → ℂ := fun s ↦ Complex.exp (L s)
  let G : ℂ → ℂ := fun s ↦ F s / H s
  have hL_diff : DifferentiableOn ℂ L {s : ℂ | 0 < s.re} := fun s hs ↦
    (hasDerivAt_outerLog hlog_div hmeas_log hs).differentiableAt.differentiableWithinAt
  have hH_diff : DifferentiableOn ℂ H {s : ℂ | 0 < s.re} := fun s hs ↦ (hL_diff s hs).cexp
  have hG_diff : DifferentiableOn ℂ G {s : ℂ | 0 < s.re} := fun s hs ↦
    (hF.differentiableOn s hs).div (hH_diff s hs) (Complex.exp_ne_zero _)
  refine ⟨G, H, hG_diff, hH_diff, fun s _ ↦ div_mul_cancel₀ _ (Complex.exp_ne_zero _), ?_⟩
  intro σ hσ
  have hL_re : ∀ ω : ℝ, (L ((σ : ℂ) + (ω : ℂ) * I)).re =
      (1 / 2 : ℝ) * ∫ t : ℝ, Real.log ‖f t‖ * Real.poissonKernelRight σ (t - ω) := fun ω ↦ by
    let s : ℂ := (σ : ℂ) + (ω : ℂ) * I
    have hs_int := outerLog_ker_integrable hlog_div hmeas_log (by simp [s, hσ] : 0 < s.re)
    have hre_coe : (L s).re = (2 * Real.pi)⁻¹ *
        ∫ t : ℝ, (((s - (t : ℂ) * I)⁻¹ - ((t : ℂ) * I) / (1 + (t : ℂ) ^ 2)) *
          (Real.log ‖f t‖ : ℂ)).re := by
      dsimp only [L]
      rw [show (2 * (Real.pi : ℂ))⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hs_int]
      simp_rw [Complex.reCLM_apply]
    have hpt_re : ∀ t : ℝ, (((s - (t : ℂ) * I)⁻¹ - ((t : ℂ) * I) / (1 + (t : ℂ) ^ 2)) *
        (Real.log ‖f t‖ : ℂ)).re =
        Real.pi * (Real.log ‖f t‖ * Real.poissonKernelRight σ (t - ω)) := fun t ↦ by
      rw [Complex.re_mul_ofReal, Complex.sub_re]
      have hterm2 : (((t : ℂ) * I) / (1 + (t : ℂ) ^ 2)).re = 0 := by
        rw [show (1 : ℂ) + (t : ℂ) ^ 2 = ((1 + t ^ 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.div_ofReal_re]; simp
      have hterm1 : ((s - (t : ℂ) * I)⁻¹).re = Real.pi * Real.poissonKernelRight σ (t - ω) := by
        rw [Complex.inv_re, Complex.normSq_apply, show (s - (t : ℂ) * I).re = σ by simp [s],
          show (s - (t : ℂ) * I).im = ω - t by simp [s], Real.poissonKernelRight_apply]
        field_simp [Real.pi_ne_zero, (by positivity : σ ^ 2 + (t - ω) ^ 2 ≠ 0)]; ring
      rw [hterm1, hterm2, sub_zero]; ring
    rw [hre_coe]; simp_rw [hpt_re, integral_const_mul]; field_simp [Real.pi_ne_zero]
  have hH_sq_le : ∀ ω : ℝ, ‖H ((σ : ℂ) + (ω : ℂ) * I)‖ ^ 2 ≤
      ∫ t : ℝ, ‖f t‖ * Real.poissonKernelRight σ (t - ω) := fun ω ↦ by
    rw [show ‖H ((σ : ℂ) + (ω : ℂ) * I)‖ ^ 2 = Real.exp (2 * (L ((σ : ℂ) + (ω : ℂ) * I)).re) by
        dsimp only [H]; rw [Complex.norm_exp, ← Real.exp_natCast_mul, Nat.cast_ofNat],
      hL_re ω, ← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul]
    set μω : Measure ℝ :=
      volume.withDensity (fun t : ℝ ↦ ENNReal.ofReal (Real.poissonKernelRight σ (t - ω)))
    have hker_meas : Measurable (fun t : ℝ ↦ ENNReal.ofReal (Real.poissonKernelRight σ (t - ω))) :=
      ENNReal.measurable_ofReal.comp ((Real.continuous_poissonKernelRight hσ.ne').comp
        (continuous_id.sub continuous_const)).measurable
    have hprob : IsProbabilityMeasure μω := by
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_poissonKernelRight_sub hσ ω).1
          (.of_forall fun t ↦ Real.poissonKernelRight_nonneg hσ.le _),
        (integrable_poissonKernelRight_sub hσ ω).2, ENNReal.ofReal_one]
    obtain ⟨Cσ, _, hle_σ⟩ := poissonKernelRight_le_const_div_one_add_sq hσ ω
    have hlog_ω : Integrable (fun t : ℝ ↦ Real.log ‖f t‖ * Real.poissonKernelRight σ (t - ω))
        volume := by
      refine (hlog_div.norm.const_mul Cσ).mono (hmeas_log.mul ((Real.continuous_poissonKernelRight
        hσ.ne').comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
        (.of_forall fun t ↦ ?_)
      have h1t : (0 : ℝ) < 1 + t ^ 2 := by positivity
      calc ‖Real.log ‖f t‖ * Real.poissonKernelRight σ (t - ω)‖
          = |Real.log ‖f t‖| * Real.poissonKernelRight σ (t - ω) := by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.poissonKernelRight_pos hσ (t - ω))]
        _ ≤ |Real.log ‖f t‖| * (Cσ * (1 + t ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left (hle_σ t) (abs_nonneg _)
        _ = Cσ * ‖Real.log ‖f t‖ / (1 + t ^ 2)‖ := by
            rw [Real.norm_eq_abs, abs_div, abs_of_pos h1t]; ring
        _ ≤ ‖Cσ * ‖Real.log ‖f t‖ / (1 + t ^ 2)‖‖ := le_abs_self _
    have hlog_μω : Integrable (fun t : ℝ ↦ Real.log ‖f t‖) μω := by
      rw [integrable_withDensity_iff_integrable_smul₀' hker_meas.aemeasurable
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      simpa only [ENNReal.toReal_ofReal (Real.poissonKernelRight_nonneg hσ.le _), smul_eq_mul,
        mul_comm (Real.poissonKernelRight σ _)] using hlog_ω
    have hf_ω : Integrable (fun t : ℝ ↦ ‖f t‖ * Real.poissonKernelRight σ (t - ω)) volume :=
      (hf1.norm.mul_const (Real.pi * σ)⁻¹).mono
        (hf1.aestronglyMeasurable.norm.mul ((Real.continuous_poissonKernelRight hσ.ne').comp
          (continuous_id.sub continuous_const)).aestronglyMeasurable)
        (.of_forall fun t ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_norm,
            abs_of_pos (Real.poissonKernelRight_pos hσ (t - ω)), Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_left (Real.poissonKernelRight_le_inv_pi_mul hσ _)
            (norm_nonneg _)).trans (le_abs_self _))
    have hexp_μω : Integrable (fun t : ℝ ↦ Real.exp (Real.log ‖f t‖)) μω := by
      rw [integrable_withDensity_iff_integrable_smul₀' hker_meas.aemeasurable
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine hf_ω.congr (hae_ne.mono fun t ht ↦ Eq.symm ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (Real.poissonKernelRight_nonneg hσ.le _), smul_eq_mul,
        Real.exp_log (norm_pos_iff.mpr ht), mul_comm]
    have hjensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (.of_forall fun _ ↦ Set.mem_univ _) hlog_μω hexp_μω
    have hLHS : ∫ t : ℝ, Real.log ‖f t‖ ∂μω =
        ∫ t : ℝ, Real.log ‖f t‖ * Real.poissonKernelRight σ (t - ω) := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ hker_meas.aemeasurable
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (Real.poissonKernelRight_nonneg hσ.le _), smul_eq_mul, mul_comm]
    have hRHS : ∫ t : ℝ, Real.exp (Real.log ‖f t‖) ∂μω =
        ∫ t : ℝ, ‖f t‖ * Real.poissonKernelRight σ (t - ω) := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ hker_meas.aemeasurable
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (hae_ne.mono fun t ht ↦ ?_)
      dsimp only; rw [ENNReal.toReal_ofReal (Real.poissonKernelRight_nonneg hσ.le _), smul_eq_mul,
        Real.exp_log (norm_pos_iff.mpr ht), mul_comm]
    rwa [← hLHS, ← hRHS]
  have hG_le_H : ∀ ω : ℝ, ‖G ((σ : ℂ) + (ω : ℂ) * I)‖ ^ 2 ≤ ‖H ((σ : ℂ) + (ω : ℂ) * I)‖ ^ 2 := by
    intro ω; let s : ℂ := (σ : ℂ) + (ω : ℂ) * I
    by_cases hFs : F s = 0
    · simp [G, s, hFs]
    · have hs_eq : ((0 + σ : ℝ) : ℂ) + (ω : ℂ) * I = s := by simp [s]
      obtain ⟨_, _, _, hsz⟩ := hF.szego_jensen_inequality hσ ω (hs_eq.symm ▸ hFs)
      rw [hs_eq] at hsz
      have hF_le : ‖F s‖ ≤ ‖H s‖ ^ 2 := by
        calc ‖F s‖ = Real.exp (Real.log ‖F s‖) := (Real.exp_log (norm_pos_iff.mpr hFs)).symm
          _ ≤ Real.exp (∫ t : ℝ, Real.log ‖f t‖ * Real.poissonKernelRight σ (t - ω)) :=
              Real.exp_le_exp.mpr hsz
          _ = ‖H s‖ ^ 2 := by
              dsimp only [H]; rw [Complex.norm_exp, ← Real.exp_natCast_mul, Nat.cast_ofNat, hL_re ω,
                ← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul]
      have hG_le : ‖G s‖ ≤ ‖H s‖ := by
        dsimp only [G]; rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (Complex.exp_ne_zero _)), ← sq]
        exact hF_le
      exact pow_le_pow_left₀ (norm_nonneg _) hG_le 2
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ ‖f p.2‖ * Real.poissonKernelRight σ (p.2 - p.1))
      (volume.prod volume) := by
    have haes : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ ‖f p.2‖ * Real.poissonKernelRight σ (p.2 - p.1)) (volume.prod volume) :=
      (hf1.aestronglyMeasurable.norm.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd).mul
        (((Real.continuous_poissonKernelRight hσ.ne').comp
          (continuous_snd.sub continuous_fst)).aestronglyMeasurable)
    refine ⟨haes, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun p ↦
      mul_nonneg (norm_nonneg _) (Real.poissonKernelRight_nonneg hσ.le _)),
      lintegral_prod_symm _ haes.aemeasurable.ennreal_ofReal]
    have hinner : ∀ t : ℝ,
        (∫⁻ ω : ℝ, ENNReal.ofReal (‖f t‖ * Real.poissonKernelRight σ (t - ω))) =
          ENNReal.ofReal ‖f t‖ := fun t ↦ by
      simp_rw [ENNReal.ofReal_mul (norm_nonneg _)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_poissonKernelRight_sub_left hσ t).1
          (.of_forall fun _ ↦ Real.poissonKernelRight_nonneg hσ.le _),
        (integrable_poissonKernelRight_sub_left hσ t).2, ENNReal.ofReal_one, mul_one]
    simp_rw [hinner]
    rw [← ofReal_integral_eq_lintegral_ofReal hf1.norm (.of_forall fun _ ↦ norm_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hRHS_int : Integrable (fun ω : ℝ ↦ ∫ t : ℝ, ‖f t‖ * Real.poissonKernelRight σ (t - ω))
      volume := hprod_int.integral_prod_left
  have hRHS_eq : (∫ ω : ℝ, ∫ t : ℝ, ‖f t‖ * Real.poissonKernelRight σ (t - ω)) =
      ∫ t : ℝ, ‖f t‖ := by
    rw [integral_integral_swap hprod_int]; congr 1 with t
    rw [integral_const_mul, (integrable_poissonKernelRight_sub_left hσ t).2, mul_one]
  have hH_int : Integrable (fun ω : ℝ ↦ ‖H ((σ : ℂ) + (ω : ℂ) * I)‖ ^ 2) volume :=
    hRHS_int.mono' (((hH_diff.continuousOn.comp_continuous (by fun_prop) fun ω ↦ by
      simp [hσ]).norm).pow 2).aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hH_sq_le ω)
  have hG_int : Integrable (fun ω : ℝ ↦ ‖G ((σ : ℂ) + (ω : ℂ) * I)‖ ^ 2) volume :=
    hH_int.mono' (((hG_diff.continuousOn.comp_continuous (by fun_prop) fun ω ↦ by
      simp [hσ]).norm).pow 2).aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hG_le_H ω)
  have hH_le : ∫ ω : ℝ, ‖H ((σ : ℂ) + (ω : ℂ) * I)‖ ^ 2 ≤ ∫ t : ℝ, ‖f t‖ :=
    (integral_mono hH_int hRHS_int hH_sq_le).trans_eq hRHS_eq
  exact ⟨hG_int, hH_int, (integral_mono hG_int hH_int hG_le_H).trans hH_le, hH_le⟩

private lemma isRightHalfPlaneHardy_of_halfPlane_bound
    {K : ℂ → ℂ} (hK_diff : DifferentiableOn ℂ K {s : ℂ | 0 < s.re})
    {B : ℝ} (hK_int : ∀ x : ℝ, 0 < x →
      Integrable (fun ω : ℝ ↦ ‖K ((x : ℂ) + (ω : ℂ) * I)‖ ^ 2) volume ∧
      ∫ ω : ℝ, ‖K ((x : ℂ) + (ω : ℂ) * I)‖ ^ 2 ≤ B)
    {σ : ℝ} (hσ : 0 < σ) :
    Complex.IsRightHalfPlaneHardy K
      (fun ω ↦ K (((σ / 2 : ℝ) : ℂ) + (ω : ℂ) * I)) (σ / 2) := by
  have hB0 : 0 ≤ B := le_trans (integral_nonneg fun _ ↦ sq_nonneg _) (hK_int 1 one_pos).2
  have hcont : Continuous (fun ω : ℝ ↦ K (((σ / 2 : ℝ) : ℂ) + (ω : ℂ) * I)) :=
    hK_diff.continuousOn.comp_continuous (by fun_prop) fun ω ↦ by
      change 0 < (((σ / 2 : ℝ) : ℂ) + (ω : ℂ) * I).re; simp [half_pos hσ]
  rw [Complex.isRightHalfPlaneHardy_iff]
  refine ⟨(hK_diff.mono fun s hs ↦ lt_trans (half_pos hσ) hs).analyticOnNhd
    (isOpen_re_gt (σ / 2)), hcont.aestronglyMeasurable, ?_, B, hB0, ?_, ?_⟩
  · intro a b hab
    have hjoint : ContinuousOn (fun p : ℝ × ℝ ↦
        ‖K (((σ / 2 + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * I) -
          K (((σ / 2 : ℝ) : ℂ) + (p.2 : ℂ) * I)‖ ^ 2)
        (Set.Icc 0 1 ×ˢ Set.Icc a b) := by
      have hc1 : ContinuousOn (fun p : ℝ × ℝ ↦ K (((σ / 2 + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * I))
          (Set.Icc 0 1 ×ˢ Set.Icc a b) :=
        hK_diff.continuousOn.comp (by fun_prop) fun p hp ↦ by
          change 0 < (((σ / 2 + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * I).re
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero]; linarith [hp.1.1, hσ]
      exact (hc1.sub (hcont.comp continuous_snd).continuousOn).norm.pow 2
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hjoint
    have hlim : Tendsto (fun ε : ℝ ↦ ∫ t in a..b,
        ‖K (((σ / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I) -
          K (((σ / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ^ 2) (𝓝[>] 0) (𝓝 (∫ _ in a..b, (0 : ℝ))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ max C 0) ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
        exact (((hK_diff.continuousOn.comp_continuous (by fun_prop) fun t ↦ by
          change 0 < (((σ / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I).re
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero]
          linarith [hε.1, hσ]).sub hcont).norm.pow 2).aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
        filter_upwards with t ht
        rw [Set.uIoc_of_le hab] at ht
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (hC ⟨(ε, t), ⟨⟨hε.1.le, hε.2.le⟩, ⟨ht.1.le, ht.2⟩⟩, rfl⟩).trans (le_max_left C 0)
      · filter_upwards with t _
        have hc1 : ContinuousAt (fun ε : ℝ ↦ K (((σ / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I)) 0 :=
          (hK_diff.continuousOn.continuousAt
            ((isOpen_re_gt 0).mem_nhds (by simp [half_pos hσ]))).comp
            (by fun_prop : Continuous fun ε : ℝ ↦
              ((σ / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I).continuousAt
        have hsub : ContinuousAt
            (fun ε : ℝ ↦ ‖K (((σ / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I) -
              K (((σ / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ^ 2) 0 :=
          (hc1.sub continuousAt_const).norm.pow 2
        simpa only [add_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow] using hsub.tendsto.mono_left nhdsWithin_le_nhds
    simpa using hlim
  · intro a
    refine ⟨(hcont.norm.pow 2).continuousOn.integrableOn_Icc, ?_⟩
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact (setIntegral_le_integral (hK_int (σ / 2) (half_pos hσ)).1
      (.of_forall fun _ ↦ sq_nonneg _)).trans (hK_int (σ / 2) (half_pos hσ)).2
  · intro ε hε a
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact (setIntegral_le_integral (hK_int (σ / 2 + ε) (by linarith)).1
      (.of_forall fun _ ↦ sq_nonneg _)).trans (hK_int (σ / 2 + ε) (by linarith)).2

private lemma halfPlane_damp_norm_ge {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ)
    {ζ : ℂ} (hζ : ζ.im ≤ 0) :
    1 ≤ ‖(1 : ℂ) + (δ : ℂ) * ((σ : ℂ) + ζ * I)‖ := by
  have hre : 1 + δ * σ ≤ ((1 : ℂ) + (δ : ℂ) * ((σ : ℂ) + ζ * I)).re := by
    simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, I_re, mul_zero, I_im, mul_one,
      sub_zero, zero_mul]
    nlinarith [hδ, hζ]
  exact ((by nlinarith [hδ, hσ] : (1 : ℝ) ≤ 1 + δ * σ).trans hre).trans
    ((le_abs_self _).trans (Complex.abs_re_le_norm _))

private lemma isPaleyWienerOne_halfPlane_damp
    {K : ℂ → ℂ} (hK_diff : DifferentiableOn ℂ K {s : ℂ | 0 < s.re})
    {σ M δ : ℝ} (hσ : 0 < σ) (hM : 0 ≤ M) (hδ : 0 < δ)
    (hK_bd : ∀ s : ℂ, σ ≤ s.re → ‖K s‖ ≤ M) :
    IsPaleyWienerOne (Ioi 0)
      (fun t : ℝ ↦ K ((σ : ℂ) - (t : ℂ) * I) / (1 + (δ : ℂ) * ((σ : ℂ) - (t : ℂ) * I)) ^ 2) := by
  let fσ : ℝ → ℂ := fun t ↦ K ((σ : ℂ) - (t : ℂ) * I)
  let u : ℝ → ℂ := fun t ↦ fσ t / (1 + (δ : ℂ) * ((σ : ℂ) - (t : ℂ) * I)) ^ 2
  have hfσ_cont : Continuous fσ :=
    hK_diff.continuousOn.comp_continuous (by fun_prop) fun t ↦ by
      change 0 < ((σ : ℂ) - (t : ℂ) * I).re; simp [hσ]
  have hden_ne : ∀ ζ : ℂ, ζ.im ≤ 0 → (1 : ℂ) + (δ : ℂ) * ((σ : ℂ) + ζ * I) ≠ 0 :=
    fun ζ hζ h0 ↦ by
      have := halfPlane_damp_norm_ge hσ hδ hζ; rw [h0, norm_zero] at this; linarith
  have hden_t : ∀ t : ℝ, (1 : ℂ) + (δ : ℂ) * ((σ : ℂ) - (t : ℂ) * I) ≠ 0 := fun t ↦ by
    simpa [sub_eq_add_neg] using hden_ne (-t) (by simp)
  have hu_int : Integrable u volume := by
    have hint_sq : Integrable (fun t : ℝ ↦
        ‖(1 : ℂ) + (δ : ℂ) * ((σ : ℂ) - (t : ℂ) * I)‖⁻¹ ^ 2) volume := by
      refine (integrable_inv_one_add_sq.comp_mul_left' hδ.ne').mono
        (((continuous_const.add (continuous_const.mul (continuous_const.sub
          (Complex.continuous_ofReal.mul continuous_const)))).norm.inv₀
            (fun t ↦ norm_ne_zero_iff.mpr (hden_t t))).pow 2).aestronglyMeasurable
        (.of_forall fun t ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity), inv_pow,
        inv_le_inv₀ (pow_pos (norm_pos_iff.mpr (hden_t t)) 2) (by positivity)]
      have hre : 1 ≤ ((1 : ℂ) + (δ : ℂ) * ((σ : ℂ) - (t : ℂ) * I)).re := by
        simp; nlinarith [hδ, hσ]
      have him : |((1 : ℂ) + (δ : ℂ) * ((σ : ℂ) - (t : ℂ) * I)).im| = |δ * t| := by
        simp [abs_neg]
      have hnsq := Complex.normSq_eq_norm_sq ((1 : ℂ) + (δ : ℂ) * ((σ : ℂ) - (t : ℂ) * I))
      rw [Complex.normSq_apply] at hnsq
      have hre_sq : 1 ≤ ((1 : ℂ) + (δ : ℂ) * ((σ : ℂ) - (t : ℂ) * I)).re ^ 2 := by nlinarith
      have him_sq : (δ * t) ^ 2 = ((1 : ℂ) + (δ : ℂ) * ((σ : ℂ) - (t : ℂ) * I)).im ^ 2 := by
        rw [← sq_abs (δ * t), ← him, sq_abs]
      nlinarith
    refine (hint_sq.const_mul M).mono (hfσ_cont.div ((continuous_const.add
      (continuous_const.mul (continuous_const.sub (Complex.continuous_ofReal.mul
        continuous_const)))).pow 2) fun t ↦ pow_ne_zero 2 (hden_t t)).aestronglyMeasurable
      (.of_forall fun t ↦ ?_)
    dsimp only [u]
    rw [norm_div, norm_pow, inv_pow, ← div_eq_mul_inv, Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (hK_bd _ (by simp)) (sq_nonneg _)
  have hvan : ∀ ξ : ℝ, ξ < 0 → 𝓕 u ξ = 0 := fun ξ hξ ↦ by
    let g : ℂ → ℂ := fun ζ ↦ Complex.exp (2 * (Real.pi : ℂ) * I * (ξ : ℂ) * ζ) *
      (K ((σ : ℂ) + ζ * I) / (1 + (δ : ℂ) * ((σ : ℂ) + ζ * I)) ^ 2)
    let D : ℝ := 3 * M / min 1 (δ ^ 2)
    have hd : ∀ ζ : ℂ, ζ.im ≤ 0 → DifferentiableAt ℂ g ζ := fun ζ hζ ↦ by
      have hKd : DifferentiableAt ℂ K ((σ : ℂ) + ζ * I) :=
        hK_diff.differentiableAt ((isOpen_re_gt 0).mem_nhds (by
          change 0 < ((σ : ℂ) + ζ * I).re; simp; linarith))
      exact (by fun_prop : DifferentiableAt ℂ (fun z : ℂ ↦
        Complex.exp (2 * (Real.pi : ℂ) * I * (ξ : ℂ) * z)) ζ).mul
        ((hKd.comp ζ (by fun_prop)).div (by fun_prop) (pow_ne_zero 2 (hden_ne ζ hζ)))
    have hint_g : Integrable (fun t : ℝ ↦ g (t : ℂ)) volume := by
      have heq : (fun t : ℝ ↦ g (t : ℂ)) = fun t : ℝ ↦
          Complex.exp (2 * (Real.pi : ℂ) * I * (ξ : ℂ) * (t : ℂ)) * u (-t) := by
        ext t; simp [g, u, fσ, sub_eq_add_neg]
      rw [heq]
      exact (hu_int.comp_neg).bdd_mul (c := 1)
        (by fun_prop : Continuous fun t : ℝ ↦
          Complex.exp (2 * (Real.pi : ℂ) * I * (ξ : ℂ) * (t : ℂ))).aestronglyMeasurable
        (.of_forall fun t ↦ by rw [Complex.norm_exp]; simp)
    have hb : ∀ ζ : ℂ, ζ.im ≤ 0 → ‖g ζ‖ ≤ D * ((1 + ‖ζ‖) ^ 2)⁻¹ := fun ζ hζ ↦ by
      have hexp_le : ‖Complex.exp (2 * (Real.pi : ℂ) * I * (ξ : ℂ) * ζ)‖ ≤ 1 := by
        rw [Complex.norm_exp, Real.exp_le_one_iff,
          show (2 * (Real.pi : ℂ) * I * (ξ : ℂ) * ζ).re = -2 * Real.pi * ξ * ζ.im by simp]
        nlinarith [Real.pi_pos, mul_nonneg (neg_nonneg.mpr hξ.le) (neg_nonneg.mpr hζ)]
      have hden_lb : min 1 (δ ^ 2) / 3 * (1 + ‖ζ‖) ^ 2 ≤
          ‖(1 : ℂ) + (δ : ℂ) * ((σ : ℂ) + ζ * I)‖ ^ 2 := by
        have hnorm_le : ‖ζ‖ ≤ |ζ.re| + |ζ.im| := Complex.norm_le_abs_re_add_abs_im ζ
        have hsq1 : (1 + ‖ζ‖) ^ 2 ≤ 3 * (1 + ζ.re ^ 2 + ζ.im ^ 2) :=
          (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖ζ‖ ≤ 1 + |ζ.re| + |ζ.im|) 2).trans
            (by nlinarith [sq_nonneg (|ζ.re| - 1), sq_nonneg (|ζ.im| - 1),
              sq_nonneg (|ζ.re| - |ζ.im|), sq_abs ζ.re, sq_abs ζ.im])
        have hnsq := Complex.normSq_eq_norm_sq ((1 : ℂ) + (δ : ℂ) * ((σ : ℂ) + ζ * I))
        rw [Complex.normSq_apply] at hnsq
        have hre_sq : 1 + δ ^ 2 * ζ.im ^ 2 ≤
            ((1 : ℂ) + (δ : ℂ) * ((σ : ℂ) + ζ * I)).re ^ 2 := by
          rw [show ((1 : ℂ) + (δ : ℂ) * ((σ : ℂ) + ζ * I)).re = 1 + δ * σ - δ * ζ.im by simp; ring]
          nlinarith [mul_nonneg hδ.le hσ.le, mul_nonneg hδ.le (neg_nonneg.mpr hζ)]
        have him_sq : δ ^ 2 * ζ.re ^ 2 = ((1 : ℂ) + (δ : ℂ) * ((σ : ℂ) + ζ * I)).im ^ 2 := by
          rw [show ((1 : ℂ) + (δ : ℂ) * ((σ : ℂ) + ζ * I)).im = δ * ζ.re by simp]; ring
        have hm1 : min 1 (δ ^ 2) ≤ 1 := min_le_left _ _
        have hm2 : min 1 (δ ^ 2) ≤ δ ^ 2 := min_le_right _ _
        have hcomb : min 1 (δ ^ 2) * (1 + ζ.re ^ 2 + ζ.im ^ 2) ≤
            1 + δ ^ 2 * ζ.im ^ 2 + δ ^ 2 * ζ.re ^ 2 := by
          nlinarith [sq_nonneg ζ.re, sq_nonneg ζ.im]
        nlinarith [sq_nonneg ζ.re, sq_nonneg ζ.im]
      have hpos_m : 0 < min 1 (δ ^ 2) := lt_min zero_lt_one (sq_pos_of_pos hδ)
      calc ‖g ζ‖
          = ‖Complex.exp (2 * (Real.pi : ℂ) * I * (ξ : ℂ) * ζ)‖ *
              (‖K ((σ : ℂ) + ζ * I)‖ / ‖(1 : ℂ) + (δ : ℂ) * ((σ : ℂ) + ζ * I)‖ ^ 2) := by
              simp only [g, norm_mul, norm_div, norm_pow]
        _ ≤ 1 * (M / (min 1 (δ ^ 2) / 3 * (1 + ‖ζ‖) ^ 2)) :=
              mul_le_mul hexp_le (div_le_div₀ hM (hK_bd _ (by simp; linarith))
                (by positivity) hden_lb) (by positivity) zero_le_one
        _ = D * ((1 + ‖ζ‖) ^ 2)⁻¹ := by
              dsimp [D]; field_simp [hpos_m.ne', (by positivity : (1 + ‖ζ‖) ^ 2 ≠ 0)]
    have heq_f : 𝓕 u ξ = ∫ t : ℝ, g (t : ℂ) := by
      rw [Real.fourier_real_eq_integral_exp_smul, ← integral_neg_eq_self]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only [g, u, fσ]; rw [smul_eq_mul, Complex.ofReal_neg, mul_neg, sub_eq_add_neg]
      refine congrArg₂ (· * ·) (congrArg Complex.exp ?_)
        (congrArg₂ (· / ·) (congrArg K ?_) (congrArg (· ^ 2) ?_)) <;>
        · push_cast; ring
    exact heq_f.trans (PaleyWiener.integral_real_eq_zero_of_lowerHalfPlane_bound (by positivity)
      hd hint_g hb)
  rw [isPaleyWienerOne_iff]
  refine ⟨hu_int, ?_⟩
  filter_upwards [ae_iff.mpr (by simp : volume {ξ : ℝ | ¬ξ ≠ 0} = 0)] with ξ hξ0 hnot
  exact hvan ξ (lt_of_le_of_ne (not_lt.mp (by simpa [mem_Ioi] using hnot)) hξ0)

/-- Any holomorphic function `K` on `{s : ℂ | 0 < s.re}` with uniformly `L²`-bounded vertical
lines has vertical boundary trace `t ↦ K (σ - i t)` (`σ > 0`) lying in `PW((0, ∞))`. -/
theorem Lp.isPaleyWienerOn_Ioi_zero_of_halfPlane_bound
    {K : ℂ → ℂ} (hK_diff : DifferentiableOn ℂ K {s : ℂ | 0 < s.re})
    {B : ℝ} (hK_int : ∀ x : ℝ, 0 < x →
      Integrable (fun ω : ℝ ↦ ‖K ((x : ℂ) + (ω : ℂ) * I)‖ ^ 2) volume ∧
      ∫ ω : ℝ, ‖K ((x : ℂ) + (ω : ℂ) * I)‖ ^ 2 ≤ B)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ u : Lp ℂ 2 (volume : Measure ℝ),
      (u : ℝ → ℂ) =ᵐ[volume] (fun t : ℝ ↦ K ((σ : ℂ) - (t : ℂ) * I)) ∧
      Lp.IsPaleyWienerOn (Ioi 0) u := by
  have hHardy := isRightHalfPlaneHardy_of_halfPlane_bound hK_diff hK_int hσ
  obtain ⟨M, hM, hK_bd⟩ := hHardy.exists_norm_le_on_re_ge (half_pos hσ)
  have hK_bd' : ∀ s : ℂ, σ ≤ s.re → ‖K s‖ ≤ M := fun s hs ↦ hK_bd s (by linarith)
  let fσ : ℝ → ℂ := fun t ↦ K ((σ : ℂ) - (t : ℂ) * I)
  have hfσ_cont : Continuous fσ :=
    hK_diff.continuousOn.comp_continuous (by fun_prop) fun t ↦ by
      change 0 < ((σ : ℂ) - (t : ℂ) * I).re; simp [hσ]
  have hfσ_mem : MemLp fσ 2 volume := by
    have hcov : Integrable (fun t : ℝ ↦ ‖fσ t‖ ^ 2) volume := by
      simpa [fσ, sub_eq_add_neg, Complex.ofReal_neg] using (hK_int σ hσ).1.comp_neg
    exact (memLp_two_iff_integrable_sq_norm hfσ_cont.aestronglyMeasurable).mpr hcov
  let u : Lp ℂ 2 (volume : Measure ℝ) := hfσ_mem.toLp fσ
  refine ⟨u, hfσ_mem.coeFn_toLp, ?_⟩
  let uδ : ℝ → ℝ → ℂ := fun δ t ↦ fσ t / (1 + (δ : ℂ) * ((σ : ℂ) - (t : ℂ) * I)) ^ 2
  have huδ_pw : ∀ δ : ℝ, 0 < δ → IsPaleyWienerOne (Ioi 0) (uδ δ) := fun δ hδ ↦
    isPaleyWienerOne_halfPlane_damp hK_diff hσ hM hδ hK_bd'
  have huδ_mem : ∀ δ : ℝ, 0 < δ → MemLp (uδ δ) 2 volume := fun δ hδ ↦ by
    have hm : AEStronglyMeasurable (uδ δ) volume := (huδ_pw δ hδ).integrable.aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hm).mpr
      (((memLp_two_iff_integrable_sq_norm hfσ_cont.aestronglyMeasurable).mp hfσ_mem).mono
        (hm.norm.pow 2) (.of_forall fun t ↦ ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [uδ]; rw [norm_div, norm_pow]
    have h1 : 1 ≤ ‖(1 : ℂ) + (δ : ℂ) * ((σ : ℂ) - (t : ℂ) * I)‖ := by
      simpa [sub_eq_add_neg] using halfPlane_damp_norm_ge hσ hδ (ζ := -t) (by simp)
    exact pow_le_pow_left₀ (by positivity) (div_le_self (norm_nonneg _) (by nlinarith)) 2
  have hu_tendsto : Tendsto (fun n : ℕ ↦ (huδ_mem (1 / (n + 1 : ℝ)) (by positivity)).toLp
      (uδ (1 / (n + 1 : ℝ)))) atTop (𝓝 u) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hlim_sq : Tendsto (fun n : ℕ ↦
        ∫ t : ℝ, ‖uδ (1 / (n + 1 : ℝ)) t - fσ t‖ ^ 2) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) by simp]
      refine tendsto_integral_of_dominated_convergence (fun t ↦ 4 * ‖fσ t‖ ^ 2)
        (fun n ↦ (((huδ_mem _ (by positivity)).aestronglyMeasurable.sub
          hfσ_cont.aestronglyMeasurable).norm.pow 2))
        (((memLp_two_iff_integrable_sq_norm hfσ_cont.aestronglyMeasurable).mp hfσ_mem).const_mul 4)
        (fun n ↦ .of_forall fun t ↦ ?_) (.of_forall fun t ↦ ?_)
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 : 1 ≤ ‖(1 : ℂ) + ((1 / (n + 1 : ℝ) : ℝ) : ℂ) * ((σ : ℂ) - (t : ℂ) * I)‖ := by
          simpa [sub_eq_add_neg] using
            halfPlane_damp_norm_ge hσ (by positivity : 0 < 1 / (n + 1 : ℝ)) (ζ := -t) (by simp)
        have hle : ‖uδ (1 / (n + 1 : ℝ)) t‖ ≤ ‖fσ t‖ := by
          dsimp only [uδ]; rw [norm_div, norm_pow]
          exact div_le_self (norm_nonneg _) (by nlinarith)
        calc ‖uδ (1 / (n + 1 : ℝ)) t - fσ t‖ ^ 2
            ≤ (‖uδ (1 / (n + 1 : ℝ)) t‖ + ‖fσ t‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
          _ ≤ (2 * ‖fσ t‖) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
          _ = 4 * ‖fσ t‖ ^ 2 := by ring
      · have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by simp
        have hδ0 : Tendsto (fun n : ℕ ↦ ((1 / (n + 1 : ℝ) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
          Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.div_atTop hnat)
        have hden : Tendsto (fun n : ℕ ↦
            (1 + ((1 / (n + 1 : ℝ) : ℝ) : ℂ) * ((σ : ℂ) - (t : ℂ) * I)) ^ 2) atTop (𝓝 (1 : ℂ)) := by
          simpa only [zero_mul, add_zero, one_pow] using
            ((tendsto_const_nhds (x := (1 : ℂ))).add (hδ0.mul_const ((σ : ℂ) - (t : ℂ) * I))).pow 2
        have htend : Tendsto (fun n : ℕ ↦ uδ (1 / (n + 1 : ℝ)) t) atTop (𝓝 (fσ t)) := by
          have hdiv : Tendsto (fun n : ℕ ↦ fσ t /
              (1 + ((1 / (n + 1 : ℝ) : ℝ) : ℂ) * ((σ : ℂ) - (t : ℂ) * I)) ^ 2)
              atTop (𝓝 (fσ t / 1)) :=
            (tendsto_const_nhds (x := fσ t)).div hden one_ne_zero
          simpa only [div_one] using hdiv
        have hlim0 : Tendsto (fun n : ℕ ↦
            ‖uδ (1 / (n + 1 : ℝ)) t - fσ t‖ ^ 2) atTop (𝓝 (‖fσ t - fσ t‖ ^ 2)) :=
          (htend.sub (tendsto_const_nhds (x := fσ t))).norm.pow 2
        simpa using hlim0
    have hlim_norm : Tendsto (fun n : ℕ ↦
        ‖(huδ_mem (1 / (n + 1 : ℝ)) (by positivity)).toLp (uδ (1 / (n + 1 : ℝ))) - u‖)
        atTop (𝓝 0) := by
      have hsqrt := hlim_sq.sqrt; rw [Real.sqrt_zero] at hsqrt
      refine hsqrt.congr fun n ↦ ?_
      have hdiff_mem := (huδ_mem (1 / (n + 1 : ℝ)) (by positivity)).sub hfσ_mem
      rw [(MemLp.toLp_sub _ _).symm]
      set d := hdiff_mem.toLp (uδ (1 / (n + 1 : ℝ)) - fσ)
      have hnorm_sq : ∫ t : ℝ, ‖uδ (1 / (n + 1 : ℝ)) t - fσ t‖ ^ 2 = ‖d‖ ^ 2 := by
        have hc : ‖d‖ ^ 2 = ∫ t : ℝ, ‖d t‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]; simp_rw [real_inner_self_eq_norm_sq]
        rw [hc]; exact integral_congr_ae (hdiff_mem.coeFn_toLp.mono fun t ht ↦ by
          dsimp only [d]; rw [ht, Pi.sub_apply])
      exact (Real.sqrt_eq_iff_eq_sq (integral_nonneg fun _ ↦ sq_nonneg _)
        (norm_nonneg d)).mpr hnorm_sq
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim_norm ε hε
    exact ⟨N, fun n hn ↦ by
      rw [dist_eq_norm, neg_add_eq_sub, norm_sub_rev]
      simpa [dist_zero_right] using hN n hn⟩
  exact Lp.mem_paleyWienerSubmodule.mp
    ((Lp.isClosed_paleyWienerSubmodule (Ioi (0 : ℝ))).mem_of_tendsto hu_tendsto
      (.of_forall fun n ↦ Lp.mem_paleyWienerSubmodule.mpr
        ((huδ_pw (1 / (n + 1 : ℝ)) (by positivity)).isPaleyWienerOn_toLp
          (huδ_mem (1 / (n + 1 : ℝ)) (by positivity)))))

/-- **Fourier transform of a product in `PW((0, ∞))`.** If `u, v ∈ PW((0, ∞))` and `w = u * v`
almost everywhere, then `𝓕 w ξ = ∫ η in Ioo 0 ξ, 𝓕 u η * 𝓕 v (ξ - η)` for every `ξ : ℝ`. -/
theorem Lp.fourier_prod_eq_integral_Ioo_of_pw_Ioi_zero
    {u v : Lp ℂ 2 (volume : Measure ℝ)}
    (hu : Lp.IsPaleyWienerOn (Ioi 0) u) (hv : Lp.IsPaleyWienerOn (Ioi 0) v)
    {w : ℝ → ℂ} (hw_eq : w =ᵐ[volume] fun t : ℝ ↦ (u : ℝ → ℂ) t * (v : ℝ → ℂ) t)
    (ξ : ℝ) :
    𝓕 w ξ = ∫ η in Ioo 0 ξ,
      (𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) η * (𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) (ξ - η) := by
  let f₂ : ℝ → ℂ := fun t ↦ 𝐞 (t * ξ) • star ((v : ℝ → ℂ) t)
  have hf₂_meas : AEStronglyMeasurable f₂ volume :=
    ((continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
      (continuous_id.mul continuous_const))).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable v).star
  have hf₂_mem : MemLp f₂ 2 volume :=
    (Lp.memLp v).mono hf₂_meas
      (.of_forall fun t ↦ by dsimp only [f₂]; rw [Circle.norm_smul, norm_star])
  let v₂ : Lp ℂ 2 (volume : Measure ℝ) := hf₂_mem.toLp f₂
  have hw_inner : 𝓕 w ξ = inner ℂ v₂ u := by
    rw [Real.fourier_eq, L2.inner_def]
    refine integral_congr_ae (hw_eq.symm.and hf₂_mem.coeFn_toLp |>.mono fun t ⟨htw, htv⟩ ↦ ?_)
    dsimp only; rw [RCLike.inner_apply (𝕜 := ℂ), starRingEnd_apply, htv]
    dsimp only [f₂]; simp_rw [Circle.smul_def, smul_eq_mul]; rw [star_mul, star_star]
    have hstar : star (𝐞 (t * ξ) : ℂ) = (𝐞 (-inner ℝ t ξ) : ℂ) := by
      rw [Real.fourierChar_apply, Real.fourierChar_apply, ← starRingEnd_apply, ← Complex.exp_conj]
      congr 1; simp [RCLike.inner_apply, conj_trivial, map_ofNat]; ring
    rw [hstar, show (u : ℝ → ℂ) t * ((v : ℝ → ℂ) t * (𝐞 (-inner ℝ t ξ) : ℂ)) =
      (𝐞 (-inner ℝ t ξ) : ℂ) * ((u : ℝ → ℂ) t * (v : ℝ → ℂ) t) by ring, ← htw]
  let rhs_fn : ℝ → ℂ := fun η ↦ star ((𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) (ξ - η))
  have hmp : MeasurePreserving (fun η : ℝ ↦ ξ - η) volume volume :=
    volume.measurePreserving_sub_left ξ
  have hrhs_mem : MemLp rhs_fn 2 volume :=
    ((Lp.memLp (𝓕 v : Lp ℂ 2 (volume : Measure ℝ))).comp_measurePreserving hmp).star
  let hrhs : Lp ℂ 2 (volume : Measure ℝ) := hrhs_mem.toLp rhs_fn
  have hFv₂_eq : (𝓕 v₂ : Lp ℂ 2 (volume : Measure ℝ)) = hrhs := by
    have hdense : DenseRange (SchwartzMap.toLpCLM ℝ (E := ℝ) ℂ 2 volume) :=
      SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
    refine norm_sub_eq_zero_iff.mp (le_antisymm ?_ (norm_nonneg _))
    by_contra! hpos
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hpos)
    have hmem_cl : v ∈ closure (range (SchwartzMap.toLpCLM ℝ (E := ℝ) ℂ 2 volume)) := by
      rw [hdense.closure_range]; exact mem_univ v
    obtain ⟨φ, hdist⟩ := Metric.mem_closure_range_iff.mp hmem_cl (1 / (n + 1 : ℝ)) (by positivity)
    rw [SchwartzMap.toLpCLM_apply] at hdist
    let gφ : ℝ → ℂ := fun t ↦ 𝐞 (t * ξ) • star ((φ : ℝ → ℂ) t)
    have hgφ_meas : AEStronglyMeasurable gφ volume :=
      ((continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
        (continuous_id.mul continuous_const))).aestronglyMeasurable).mul
        (φ.continuous.star).aestronglyMeasurable
    have hgφ_int : Integrable gφ volume := (φ.integrable (μ := volume)).mono hgφ_meas
      (.of_forall fun t ↦ by dsimp only [gφ]; rw [Circle.norm_smul, norm_star])
    have hgφ_mem : MemLp gφ 2 volume := (φ.memLp 2 two_ne_zero (μ := volume)).mono hgφ_meas
      (.of_forall fun t ↦ by dsimp only [gφ]; rw [Circle.norm_smul, norm_star])
    let Tφ : Lp ℂ 2 (volume : Measure ℝ) := hgφ_mem.toLp gφ
    have hnorm_T : ‖Tφ - v₂‖ = ‖φ.toLp 2 volume - v‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
        (Lp.aestronglyMeasurable (Tφ - v₂)) (Lp.aestronglyMeasurable (φ.toLp 2 volume - v)) ?_)
      filter_upwards [Lp.coeFn_sub Tφ v₂, hgφ_mem.coeFn_toLp, hf₂_mem.coeFn_toLp,
        Lp.coeFn_sub (φ.toLp 2 volume) v, φ.coeFn_toLp (p := 2) two_ne_zero volume]
        with t h1 h2 h3 h4 h5
      rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply, h5]
      dsimp only [gφ, f₂]; rw [← smul_sub, Circle.norm_smul, ← star_sub, norm_star]
    let rhs_φ_fn : ℝ → ℂ := fun η ↦ star (𝓕 (φ : ℝ → ℂ) (ξ - η))
    have hrhs_φ_mem : MemLp rhs_φ_fn 2 volume :=
      (((𝓕 φ).memLp 2 two_ne_zero (μ := volume)).comp_measurePreserving hmp).mono
        ((φ.integrable (μ := volume)).continuous_fourier.star.comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable
        (.of_forall fun η ↦ by
          dsimp only [rhs_φ_fn]; rw [norm_star, ← SchwartzMap.fourier_coe]; rfl)
    have hFT_eq : (𝓕 Tφ : Lp ℂ 2 (volume : Measure ℝ)) = hrhs_φ_mem.toLp rhs_φ_fn := by
      refine Lp.ext ?_
      filter_upwards [hgφ_int.coeFn_fourier_toLp hgφ_mem, hrhs_φ_mem.coeFn_toLp] with η h1 h2
      rw [h1, h2]; dsimp only [rhs_φ_fn]
      rw [Real.fourier_eq, Real.fourier_eq, ← starRingEnd_apply, ← integral_conj]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only [gφ]; simp_rw [Circle.smul_def, smul_eq_mul, starRingEnd_apply]
      rw [star_mul, ← mul_assoc, mul_comm (star (φ t))]; congr 1
      rw [Real.fourierChar_apply, Real.fourierChar_apply, Real.fourierChar_apply,
        ← starRingEnd_apply, ← Complex.exp_conj, ← Complex.exp_add]
      congr 1; simp [RCLike.inner_apply, conj_trivial, map_ofNat]; ring
    have hnorm_rhs : ‖(𝓕 Tφ : Lp ℂ 2 (volume : Measure ℝ)) - hrhs‖ = ‖φ.toLp 2 volume - v‖ := by
      rw [hFT_eq, ← Lp.norm_fourier_eq (φ.toLp 2 volume - v),
        show (𝓕 (φ.toLp 2 volume - v) : Lp ℂ 2 (volume : Measure ℝ)) =
          (𝓕 (φ.toLp 2 volume) : Lp ℂ 2 volume) - 𝓕 v from
            map_sub (Lp.fourierTransformₗᵢ ℝ ℂ) _ _, Lp.norm_def, Lp.norm_def,
        ← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable
          ((𝓕 (φ.toLp 2 volume) : Lp ℂ 2 volume) - 𝓕 v)) hmp]
      refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
        (Lp.aestronglyMeasurable (hrhs_φ_mem.toLp rhs_φ_fn - hrhs))
        ((Lp.aestronglyMeasurable
          ((𝓕 (φ.toLp 2 volume) : Lp ℂ 2 volume) - 𝓕 v)).comp_quasiMeasurePreserving
          hmp.quasiMeasurePreserving) ?_)
      filter_upwards [Lp.coeFn_sub (hrhs_φ_mem.toLp rhs_φ_fn) hrhs, hrhs_φ_mem.coeFn_toLp,
        hrhs_mem.coeFn_toLp, hmp.quasiMeasurePreserving.ae (Lp.coeFn_sub
          (𝓕 (φ.toLp 2 volume) : Lp ℂ 2 volume) (𝓕 v : Lp ℂ 2 volume)),
        hmp.quasiMeasurePreserving.ae (SchwartzMap.toLp_fourier_eq φ ▸
          (𝓕 φ).coeFn_toLp (p := 2) two_ne_zero volume)] with η h1 h2 h3 h4 h5
      rw [h1, Pi.sub_apply, h2, h3]
      change ‖rhs_φ_fn η - rhs_fn η‖ =
        ‖((𝓕 (φ.toLp 2 volume) - 𝓕 v : Lp ℂ 2 volume) : ℝ → ℂ) (ξ - η)‖
      rw [h4, Pi.sub_apply, h5, SchwartzMap.fourier_coe]
      dsimp only [rhs_φ_fn, rhs_fn]; rw [← star_sub, norm_star]
    have hdist' : ‖φ.toLp 2 volume - v‖ < 1 / (n + 1 : ℝ) := by
      rw [dist_eq_norm, neg_add_eq_sub] at hdist; exact hdist
    have htri : ‖(𝓕 v₂ : Lp ℂ 2 (volume : Measure ℝ)) - hrhs‖ < 2 / (n + 1 : ℝ) := by
      calc ‖(𝓕 v₂ : Lp ℂ 2 (volume : Measure ℝ)) - hrhs‖
          ≤ ‖(𝓕 v₂ : Lp ℂ 2 (volume : Measure ℝ)) - (𝓕 Tφ : Lp ℂ 2 (volume : Measure ℝ))‖ +
              ‖(𝓕 Tφ : Lp ℂ 2 (volume : Measure ℝ)) - hrhs‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖φ.toLp 2 volume - v‖ + ‖φ.toLp 2 volume - v‖ := by
              rw [show (𝓕 v₂ : Lp ℂ 2 volume) - 𝓕 Tφ = 𝓕 (v₂ - Tφ) from
                (map_sub (Lp.fourierTransformₗᵢ ℝ ℂ) v₂ Tφ).symm, Lp.norm_fourier_eq,
                norm_sub_rev v₂ Tφ, hnorm_T, hnorm_rhs]
        _ < 1 / (n + 1 : ℝ) + 1 / (n + 1 : ℝ) := add_lt_add hdist' hdist'
        _ = 2 / (n + 1 : ℝ) := by ring
    have h2n : 2 / (n + 1 : ℝ) < ‖(𝓕 v₂ : Lp ℂ 2 (volume : Measure ℝ)) - hrhs‖ := by
      rw [div_eq_mul_inv]; linarith [show (1 : ℝ) / (n + 1 : ℝ) = (n + 1 : ℝ)⁻¹ from one_div _]
    linarith
  rw [hw_inner, ← Lp.inner_fourier_eq, hFv₂_eq, L2.inner_def]
  have hae_u : ∀ᵐ η ∂volume, η ∉ Ioi 0 → (𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) η = 0 :=
    Lp.isPaleyWienerOn_iff.mp hu
  have hae_v : ∀ᵐ η ∂volume, ξ - η ∉ Ioi 0 → (𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) (ξ - η) = 0 :=
    hmp.quasiMeasurePreserving.ae (Lp.isPaleyWienerOn_iff.mp hv)
  have hconv : (fun η : ℝ ↦ inner ℂ (hrhs η) ((𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) η)) =ᵐ[volume]
      (Ioo 0 ξ).indicator (fun η ↦ (𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) η *
        (𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) (ξ - η)) := by
    filter_upwards [hrhs_mem.coeFn_toLp, hae_u, hae_v] with η h1 h2 h3
    rw [h1, RCLike.inner_apply (𝕜 := ℂ), starRingEnd_apply]; dsimp only [rhs_fn]; rw [star_star]
    by_cases hη : η ∈ Ioo 0 ξ
    · rw [indicator_of_mem hη]
    · rw [indicator_of_notMem hη]
      rcases le_or_gt η 0 with hle | hpos
      · rw [h2 (fun h ↦ hle.not_gt h.out), zero_mul]
      · have hle2 : ξ ≤ η := not_lt.mp fun hlt ↦ hη ⟨hpos, hlt⟩
        rw [h3 (fun h ↦ hle2.not_gt (sub_pos.mp h.out)), mul_zero]
  rw [integral_congr_ae hconv, integral_indicator measurableSet_Ioo]

end Factorization

end MeasureTheory

module

public import PaperLib.Analysis.ODE.CaputoODE.Basic
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler

import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import PaperLib.Probability.Distributions.MittagLeffler

/-!
# Linear Mittag-Leffler Variation of Constants, Comparison Principles, and Positivity

Develops scalar linear variation of constants, upper and lower Mittag-Leffler comparison
principles, improper kernel integrals and vanishing-forcing asymptotic comparison without anchor
shifting, and multiplicative zero-invariance and strict positivity for regularized Diethelm–Caputo
fractional differential equations of order $m \in (0, 1]$.

## Main declarations

- `PaperLib.Complex.mittagLeffler_zero_right`, `PaperLib.Complex.hasDerivAt_mittagLefflerOne`,
  `PaperLib.Complex.hasDerivAt_mittagLefflerOne_mul_ofReal_rpow`,
  `PaperLib.Real.mittagLeffler_zero_right`, `PaperLib.Real.mittagLeffler_pos_all`,
  `PaperLib.Real.mittagLeffler_self_pos_all`, `PaperLib.Real.mittagLefflerOne_pos_all`,
  `PaperLib.Real.integrableOn_rpow_mul_mittagLeffler_self_Ioi`,
  `PaperLib.Real.integral_rpow_mul_mittagLeffler_self_Ioi_of_nonneg`,
  `PaperLib.Real.integral_rpow_mul_mittagLeffler_self_Ioi`.
- `PaperLib.ODE.caputo_linear_variation_complex`,
  `PaperLib.ODE.caputo_linear_variation_complex_Ici`, `PaperLib.ODE.caputo_linear_variation_real`,
  `PaperLib.ODE.caputo_linear_variation_real_Ici`, `PaperLib.ODE.caputo_affine_sol_eq`,
  `PaperLib.ODE.caputo_affine_sol_eq_Ici`, `PaperLib.ODE.caputo_affine_sol_eq_complex`.
- `PaperLib.ODE.caputo_linear_voc_le_on`, `PaperLib.ODE.caputo_linear_voc_ge_on`,
  `PaperLib.ODE.caputo_linear_le_mittagLeffler_on`,
  `PaperLib.ODE.caputo_linear_le_mittagLeffler_Ici`,
  `PaperLib.ODE.caputo_linear_ge_mittagLeffler_on`,
  `PaperLib.ODE.caputo_linear_ge_mittagLeffler_Ici`, `PaperLib.ODE.caputo_hom_le_mittagLeffler_on`,
  `PaperLib.ODE.caputo_hom_ge_mittagLeffler_on`, `PaperLib.ODE.caputo_logistic_le_mittagLeffler`,
  `PaperLib.ODE.caputo_logistic_le_mittagLeffler_Ici`.
- `PaperLib.ODE.caputo_bddAbove_and_eventually_le_of_vanishing_forcing`,
  `PaperLib.ODE.caputo_bddAbove_and_limsup_le_of_vanishing_forcing`,
  `PaperLib.ODE.caputo_bddAbove_and_limsup_le_of_vanishing_forcing_of_bddBelow`,
  `PaperLib.ODE.caputo_bddAbove_and_eventually_le_of_perturbation`.
- `PaperLib.ODE.caputo_eq_zero_of_mul_form_nhds`, `PaperLib.ODE.caputo_pos_of_mul_form_nhds`,
  `PaperLib.ODE.caputo_ge_mittagLeffler_of_mul_form_nhds`,
  `PaperLib.ODE.caputo_nonneg_of_mul_form_nhds`, `PaperLib.ODE.caputo_eq_zero_of_mul_form_on`,
  `PaperLib.ODE.caputo_pos_of_mul_form_on`, `PaperLib.ODE.caputo_nonneg_of_mul_form_on`,
  `PaperLib.ODE.caputo_pos_of_div_form_on`, `PaperLib.ODE.exists_unbounded_caputo_sol_of_neg_lam`,
  `PaperLib.ODE.exists_neg_caputo_sol_of_mul_form_neg_init`.

## References

* Shuvojit Mondal, Nandadulal Bairagi, *On the stability of fractional order Leslie-Gower type
  model with non-monotone functional response of intermediate predator*, arXiv:2401.06734 (2024)
  (source licensed under CC BY 4.0).
-/

public section
open Filter MeasureTheory Set
open scoped ContDiff ENNReal Real Topology

/-! ### 1. Mittag-Leffler Kernel Calculus, Positivity on All of `ℝ`, and Improper Integrals -/

section ComplexML
open Complex
namespace PaperLib.Complex

/-- Parameter-zero Mittag-Leffler identity $E_{\alpha, 0}(z) = z E_{\alpha, \alpha}(z)$ for
$\mathrm{Re}(\alpha) > 0$. -/
theorem mittagLeffler_zero_right {α : ℂ} (hα : 0 < α.re) (z : ℂ) :
    mittagLeffler α 0 z = z * mittagLeffler α α z := by
  have h := mul_mittagLeffler_add_left hα 0 z
  rw [add_zero, Complex.Gamma_zero, inv_zero, sub_zero] at h
  exact h.symm

private lemma ascPochhammer_eval_two_eq_factorial (n : ℕ) :
    (ascPochhammer ℂ n).eval 2 = ((n + 1).factorial : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (n + 1), Nat.cast_mul]; push_cast; ring

/-- Complex derivative of the one-parameter Mittag-Leffler function: for $\mathrm{Re}(\alpha) > 0$,
$\frac{\mathrm{d}}{\mathrm{d}z} E_\alpha(z) = E_{\alpha, \alpha}(z) / \alpha$. -/
theorem hasDerivAt_mittagLefflerOne {α : ℂ} (hα : 0 < α.re) (z : ℂ) :
    HasDerivAt (mittagLefflerOne α) (mittagLeffler α α z / α) z := by
  have hα_ne : α ≠ 0 := fun h ↦ by simp [h] at hα
  refine (hasDerivAt_mittagLeffler hα 1 z).congr_deriv ?_
  rw [prabhakar_def, mittagLeffler_def, div_eq_inv_mul, ← tsum_mul_left]
  congr 1; ext n
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hG : Complex.Gamma (α * (n : ℂ) + (α + 1)) =
      (α * ((n + 1 : ℕ) : ℂ)) * Complex.Gamma (α * (n : ℂ) + α) := by
    rw [show α * (n : ℂ) + (α + 1) = α * ((n + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
      Complex.Gamma_add_one (α * ((n + 1 : ℕ) : ℂ)) (mul_ne_zero hα_ne hn1),
      show α * ((n + 1 : ℕ) : ℂ) = α * (n : ℂ) + α by push_cast; ring]
  rw [ascPochhammer_eval_two_eq_factorial, Nat.factorial_succ, Nat.cast_mul, hG]
  field_simp [hfac, hn1, hα_ne]

/-- Complex power-kernel derivative on $(0, \infty)$: for $m > 0$, $\lambda \in \mathbb{C}$, and
$t > 0$, the derivative of $r \mapsto E_m(\lambda r^m)$ at $t$ is
$t^{m - 1} \lambda E_{m, m}(\lambda t^m)$. -/
theorem hasDerivAt_mittagLefflerOne_mul_ofReal_rpow {m t : ℝ} (hm : 0 < m) (lam : ℂ) (ht : 0 < t) :
    HasDerivAt (fun r : ℝ ↦ mittagLefflerOne (m : ℂ) (lam * ((r ^ m : ℝ) : ℂ)))
      (((t ^ (m - 1) : ℝ) : ℂ) *
        (lam * mittagLeffler (m : ℂ) (m : ℂ) (lam * ((t ^ m : ℝ) : ℂ)))) t := by
  have hm_re : 0 < (m : ℂ).re := by simpa using hm
  have hm_ne : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hd_outer := (hasDerivAt_mittagLefflerOne hm_re (lam * ((t ^ m : ℝ) : ℂ))).comp
    ((t ^ m : ℝ) : ℂ) ((hasDerivAt_id ((t ^ m : ℝ) : ℂ)).const_mul lam |>.congr_deriv (mul_one _))
  have hd_inner : HasDerivAt (fun r : ℝ ↦ ((r ^ m : ℝ) : ℂ)) (((m * t ^ (m - 1) : ℝ) : ℂ)) t :=
    (Real.hasDerivAt_rpow_const (p := m) (Or.inl ht.ne')).ofReal_comp
  refine (hd_outer.scomp t hd_inner).congr_deriv ?_
  rw [smul_eq_mul, Complex.ofReal_mul]; field_simp [hm_ne]

end PaperLib.Complex
end ComplexML

section RealML
open Real
namespace PaperLib.Real

/-- Real parameter-zero Mittag-Leffler identity $E_{\alpha, 0}(x) = x E_{\alpha, \alpha}(x)$ for
$\alpha > 0$. -/
theorem mittagLeffler_zero_right {α : ℝ} (hα : 0 < α) (x : ℝ) :
    mittagLeffler α 0 x = x * mittagLeffler α α x := by
  have h := mul_mittagLeffler_add_left hα 0 x
  rw [add_zero, Real.Gamma_zero, inv_zero, sub_zero] at h
  exact h.symm

/-- Strict positivity of $E_{m, \beta}(x)$ across the entire real line $x \in \mathbb{R}$ whenever
$0 < m \le 1$ and $m \le \beta$. -/
theorem mittagLeffler_pos_all {m β : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hmβ : m ≤ β) (x : ℝ) :
    0 < mittagLeffler m β x := by
  rcases le_or_gt 0 x with hx | hx
  · exact mittagLeffler_pos hm0 (hm0.trans_le hmβ) hx
  · simpa only [neg_neg] using mittagLeffler_neg_pos hm0 hm1 hmβ (neg_nonneg.mpr hx.le)

/-- Strict positivity of $E_{m, m}(x)$ for all $0 < m \le 1$ and all $x \in \mathbb{R}$. -/
theorem mittagLeffler_self_pos_all {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (x : ℝ) :
    0 < mittagLeffler m m x :=
  mittagLeffler_pos_all hm0 hm1 le_rfl x

/-- Strict positivity of $E_m(x) = E_{m, 1}(x)$ for all $0 < m \le 1$ and all $x \in \mathbb{R}$.
-/
theorem mittagLefflerOne_pos_all {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (x : ℝ) :
    0 < mittagLefflerOne m x :=
  mittagLeffler_pos_all hm0 hm1 hm1 x

/-- Integrability of $w \mapsto w^{m - 1} E_{m, m}(-b w^m)$ on $(R, \infty)$ for $0 < m \le 1$,
$b > 0$, and $R \ge 0$. -/
theorem integrableOn_rpow_mul_mittagLeffler_self_Ioi {m b R : ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hb : 0 < b) (hR : 0 ≤ R) :
    IntegrableOn (fun w : ℝ ↦ w ^ (m - 1) * mittagLeffler m m (-b * w ^ m)) (Ioi R) := by
  have hpdf := (ProbabilityTheory.integrableOn_mittagLefflerPDFReal ⟨hm0, hm1⟩ hb).mono_set
    (Ioi_subset_Ioi hR)
  refine IntegrableOn.congr_fun (hpdf.const_mul b⁻¹) (fun w hw ↦ ?_) measurableSet_Ioi
  rw [ProbabilityTheory.mittagLefflerPDFReal_of_pos m b (lt_of_le_of_lt hR hw)]
  field_simp [hb.ne']

/-- Exact tail integral $\int_R^\infty w^{m - 1} E_{m, m}(-b w^m)\,\mathrm{d}w = E_m(-b R^m) / b$
for $0 < m \le 1$, $b > 0$, and $R \ge 0$. -/
theorem integral_rpow_mul_mittagLeffler_self_Ioi_of_nonneg {m b R : ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hb : 0 < b) (hR : 0 ≤ R) :
    (∫ w in Ioi R, w ^ (m - 1) * mittagLeffler m m (-b * w ^ m)) =
      mittagLefflerOne m (-b * R ^ m) / b := by
  have hint_all := ProbabilityTheory.integrableOn_mittagLefflerPDFReal ⟨hm0, hm1⟩ hb
  have htot := ProbabilityTheory.integral_mittagLefflerPDFReal_Ioi ⟨hm0, hm1⟩ hb
  have hcdf := ProbabilityTheory.integral_mittagLefflerPDFReal_Ioc ⟨hm0, hm1⟩ hb hR
  have hdisj : Disjoint (Ioc (0 : ℝ) R) (Ioi R) :=
    disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.2.not_gt hx2
  have hsplit := setIntegral_union hdisj measurableSet_Ioi
    (hint_all.mono_set Ioc_subset_Ioi_self) (hint_all.mono_set (Ioi_subset_Ioi hR))
  rw [Ioc_union_Ioi_eq_Ioi hR, htot, hcdf] at hsplit
  have htail : (∫ w in Ioi R, ProbabilityTheory.mittagLefflerPDFReal m b w) =
      mittagLefflerOne m (-b * R ^ m) := by linarith
  have hcongr : (∫ w in Ioi R, w ^ (m - 1) * mittagLeffler m m (-b * w ^ m)) =
      b⁻¹ * ∫ w in Ioi R, ProbabilityTheory.mittagLefflerPDFReal m b w := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
    rw [ProbabilityTheory.mittagLefflerPDFReal_of_pos m b (lt_of_le_of_lt hR hw)]
    field_simp [hb.ne']
  rw [hcongr, htail, div_eq_inv_mul]

/-- Improper Mittag-Leffler kernel integral on $(0, \infty)$: for $0 < m \le 1$ and $b > 0$,
$\int_0^\infty w^{m - 1} E_{m, m}(-b w^m)\,\mathrm{d}w = 1 / b$. -/
theorem integral_rpow_mul_mittagLeffler_self_Ioi {m b : ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hb : 0 < b) :
    (∫ w in Ioi (0 : ℝ), w ^ (m - 1) * mittagLeffler m m (-b * w ^ m)) = 1 / b := by
  simpa [Real.zero_rpow hm0.ne'] using
    integral_rpow_mul_mittagLeffler_self_Ioi_of_nonneg hm0 hm1 hb le_rfl

end PaperLib.Real
end RealML

/-! ### 2. Real and Complex Scalar Linear Caputo Variation of Constants -/

namespace PaperLib.ODE
open PaperLib.MeasureTheory

section LinearVariationHelpers

private lemma integrableOn_sub_rpow_Ioo_comp {α a x : ℝ} (hα : 0 < α) (hax : a ≤ x) :
    IntegrableOn (fun s : ℝ ↦ (x - s) ^ (α - 1)) (Ioo a x) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hax).mp (by
    simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow' (by linarith) :
      IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 (x - a)).comp_sub_left x |>.symm)

private lemma integrableOn_sub_rpow_smul_mittagLeffler_mul_complex {m t₀ t : ℝ} (hm0 : 0 < m)
    (lam : ℂ) {h : ℝ → ℂ} (hh : ContinuousOn h (Icc t₀ t)) :
    IntegrableOn (fun s : ℝ ↦ ((t - s) ^ (m - 1) : ℝ) •
      (Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((t - s) ^ m : ℝ)) * h s)) (Ioo t₀ t) := by
  rcases le_or_gt t t₀ with htt₀ | ht₀t
  · rw [Ioo_eq_empty (not_lt.mpr htt₀)]; exact integrableOn_empty
  · have hm_re : 0 < (m : ℂ).re := by simpa using hm0
    have hml_cont : ContinuousOn (fun s : ℝ ↦
        Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((t - s) ^ m : ℝ)) * h s) (Icc t₀ t) :=
      ((Complex.differentiable_mittagLeffler hm_re (m : ℂ)).continuous.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hm0.le)))).mul hh
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hml_cont
    have hker_cont : ContinuousOn (fun s : ℝ ↦ (t - s) ^ (m - 1)) (Ioo t₀ t) :=
      (continuousOn_const.sub continuousOn_id).rpow_const fun _ hs ↦
        Or.inl (sub_ne_zero.mpr hs.2.ne')
    refine ((integrableOn_sub_rpow_Ioo_comp hm0 ht₀t.le).const_mul (max M 0)).mono'
      ((hker_cont.aestronglyMeasurable measurableSet_Ioo).smul
        ((hml_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hts _), mul_comm (max M 0)]
    exact mul_le_mul_of_nonneg_left ((hM s (Ioo_subset_Icc_self hs)).trans (le_max_left M 0))
      (Real.rpow_nonneg hts.le _)

private lemma integral_sub_rpow_smul_mul_mittagLeffler_self_complex {m t₀ t : ℝ}
    (hm0 : 0 < m) (ht₀t : t₀ ≤ t) (lam : ℂ) :
    (∫ s in Ioo t₀ t, ((t - s) ^ (m - 1) : ℝ) •
      (lam * Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((t - s) ^ m : ℝ)))) =
      Complex.mittagLefflerOne (m : ℂ) (lam * ((t - t₀) ^ m : ℝ)) - 1 := by
  rcases ht₀t.eq_or_lt with rfl | hlt
  · simp [Real.zero_rpow hm0.ne']
  · let d : ℝ := t - t₀
    have hd : 0 < d := sub_pos.mpr hlt
    have hm_re : 0 < (m : ℂ).re := by simpa using hm0
    let ψ : ℝ → ℂ := fun r ↦ ((r ^ (m - 1) : ℝ) : ℂ) *
      (lam * Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((r ^ m : ℝ) : ℂ)))
    let Φ : ℝ → ℂ := fun r ↦ Complex.mittagLefflerOne (m : ℂ) (lam * ((r ^ m : ℝ) : ℂ))
    have hΦ_cont : ContinuousOn Φ (Icc 0 d) :=
      (Complex.differentiable_mittagLefflerOne hm_re).continuous.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hm0.le)))
    have hψ_int_Ioo : IntegrableOn (fun s : ℝ ↦ ψ (t - s)) (Ioo t₀ t) :=
      (integrableOn_sub_rpow_smul_mittagLeffler_mul_complex hm0 lam
        (h := fun _ ↦ lam) continuousOn_const).congr_fun
        (fun _ _ ↦ by dsimp only [ψ]; rw [Complex.real_smul]; ring) measurableSet_Ioo
    have hψ_int : IntervalIntegrable ψ volume 0 d := by
      simpa [d, sub_self] using
        (((intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mpr hψ_int_Ioo).comp_sub_left
          t).symm
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hd.le hΦ_cont
      (fun r hr ↦ Complex.hasDerivAt_mittagLefflerOne_mul_ofReal_rpow hm0 lam hr.1) hψ_int
    have hchg := intervalIntegral.integral_comp_sub_left ψ t (a := t₀) (b := t)
    simp only [sub_self] at hchg
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlt.le,
      intervalIntegral.integral_congr (g := fun s ↦ ψ (t - s))
        (fun _ _ ↦ by dsimp only [ψ]; rw [Complex.real_smul]), hchg, hftc]
    simp [Φ, d, Real.zero_rpow hm0.ne']

private lemma rlIntegral_const_mul_complex (α a : ℝ) (c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    riemannLiouvilleIntegral α a (fun s ↦ c * f s) x = c * riemannLiouvilleIntegral α a f x := by
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ ?_
  rw [Complex.real_smul, Complex.real_smul]; ring

private lemma voc_mode_bound_eq {m t₀ T M c : ℝ} (hm0 : 0 < m) (ht₀T : t₀ ≤ T) (hc : 0 ≤ c)
    (hM : 0 ≤ M) (k : ℕ) {t : ℝ} (ht : t ∈ Icc t₀ T) :
    c ^ k * (M * (t - t₀) ^ (m * ((k + 1 : ℕ) : ℝ)) /
        Real.Gamma (m * ((k + 1 : ℕ) : ℝ) + 1)) ≤
      M * (T - t₀) ^ m * ((c * (T - t₀) ^ m) ^ k / Real.Gamma (m * (k : ℝ) + (m + 1))) := by
  have hαk : 0 < m * ((k + 1 : ℕ) : ℝ) := by positivity
  have hGk1 : 0 < Real.Gamma (m * ((k + 1 : ℕ) : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
  have htt₀ : 0 ≤ t - t₀ := sub_nonneg.mpr ht.1
  have hsub_le : t - t₀ ≤ T - t₀ := sub_le_sub_right ht.2 t₀
  have hrpow_eq : (T - t₀) ^ (m * ((k + 1 : ℕ) : ℝ)) = (T - t₀) ^ m * ((T - t₀) ^ m) ^ k := by
    rcases (sub_nonneg.mpr ht₀T).eq_or_lt with heq | hpos
    · rw [← heq, Real.zero_rpow hαk.ne', Real.zero_rpow hm0.ne', zero_mul]
    · rw [show m * ((k + 1 : ℕ) : ℝ) = m + m * (k : ℝ) by push_cast; ring,
        Real.rpow_add hpos, Real.rpow_mul hpos.le, Real.rpow_natCast]
  calc c ^ k * (M * (t - t₀) ^ (m * ((k + 1 : ℕ) : ℝ)) /
        Real.Gamma (m * ((k + 1 : ℕ) : ℝ) + 1))
      ≤ c ^ k * (M * (T - t₀) ^ (m * ((k + 1 : ℕ) : ℝ)) /
          Real.Gamma (m * ((k + 1 : ℕ) : ℝ) + 1)) := by gcongr
    _ = M * (T - t₀) ^ m * ((c * (T - t₀) ^ m) ^ k / Real.Gamma (m * (k : ℝ) + (m + 1))) := by
        rw [hrpow_eq, mul_pow,
          show m * ((k + 1 : ℕ) : ℝ) + 1 = m * (k : ℝ) + (m + 1) by push_cast; ring]
        ring

private lemma tsum_vocTerm_eq_conv {m t₀ T M : ℝ} (hm0 : 0 < m) (lam : ℂ) {h : ℝ → ℂ}
    (hh : ContinuousOn h (Icc t₀ T)) (hM_nn : 0 ≤ M) (hh_le : ∀ s ∈ Icc t₀ T, ‖h s‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc t₀ T) :
    (∑' k : ℕ, lam ^ k * riemannLiouvilleIntegral (m * ((k + 1 : ℕ) : ℝ)) t₀ h t) =
      ∫ s in Ioo t₀ t, ((t - s) ^ (m - 1) : ℝ) •
        (Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((t - s) ^ m : ℝ)) * h s) := by
  rcases ht.1.eq_or_lt with rfl | ht₀t
  · simp
  · let B : ℕ → ℝ := fun k ↦ M * (T - t₀) ^ m *
      ((‖lam‖ * (T - t₀) ^ m) ^ k / Real.Gamma (m * (k : ℝ) + (m + 1)))
    have hB_sum : Summable B :=
      (Real.hasSum_mittagLeffler hm0 (m + 1) (‖lam‖ * (T - t₀) ^ m)).summable.mul_left _
    let Ψ : ℕ → ℝ → ℂ := fun k s ↦ ((t - s) ^ (m - 1) : ℝ) •
      (((lam * ((t - s) ^ m : ℝ)) ^ k / Complex.Gamma ((m : ℂ) * (k : ℂ) + (m : ℂ))) * h s)
    have hΨ_eq : ∀ k : ℕ, ∀ s ∈ Ioo t₀ t, Ψ k s =
        lam ^ k * (((t - s) ^ (m * ((k + 1 : ℕ) : ℝ) - 1) /
          Real.Gamma (m * ((k + 1 : ℕ) : ℝ))) • h s) := fun k s hs ↦ by
      have hts : 0 < t - s := sub_pos.mpr hs.2
      have hrpow : (t - s) ^ (m - 1) * ((t - s) ^ m) ^ k =
          (t - s) ^ (m * ((k + 1 : ℕ) : ℝ) - 1) := by
        rw [← Real.rpow_natCast ((t - s) ^ m), ← Real.rpow_mul hts.le, ← Real.rpow_add hts]
        congr 1; push_cast; ring
      have hG : Complex.Gamma ((m : ℂ) * (k : ℂ) + (m : ℂ)) =
          (Real.Gamma (m * ((k + 1 : ℕ) : ℝ)) : ℂ) := by
        rw [← Complex.Gamma_ofReal]; congr 1; push_cast; ring
      have hG_ne : (Real.Gamma (m * ((k + 1 : ℕ) : ℝ)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hrpowC : (((t - s) ^ (m - 1) : ℝ) : ℂ) * (((t - s) ^ m : ℝ) : ℂ) ^ k =
          (((t - s) ^ (m * ((k + 1 : ℕ) : ℝ) - 1) : ℝ) : ℂ) := by exact_mod_cast hrpow
      dsimp only [Ψ]
      rw [Complex.real_smul, Complex.real_smul, mul_pow, hG, Complex.ofReal_div]
      field_simp [hG_ne]; linear_combination lam ^ k * h s * hrpowC
    have hΨ_int : ∀ k, IntegrableOn (Ψ k) (Ioo t₀ t) := fun k ↦ by
      have hrl_i := ContinuousOn.riemannLiouvilleIntegrable
        (α := m * ((k + 1 : ℕ) : ℝ)) (by positivity) (hh.mono (Icc_subset_Icc_right ht.2))
      exact IntegrableOn.congr_fun ((riemannLiouvilleIntegrable_iff.mp hrl_i).const_mul (lam ^ k))
        (fun s hs ↦ (hΨ_eq k s hs).symm) measurableSet_Ioo
    have hΨ_norm_le : ∀ k : ℕ, (∫ s in Ioo t₀ t, ‖Ψ k s‖) ≤ B k := fun k ↦ by
      have hαk : 0 < m * ((k + 1 : ℕ) : ℝ) := by positivity
      have hGk : 0 < Real.Gamma (m * ((k + 1 : ℕ) : ℝ)) := Real.Gamma_pos_of_pos hαk
      have hdom := (integrableOn_sub_rpow_Ioo_comp hαk ht₀t.le).const_mul
        (‖lam‖ ^ k * (M / Real.Gamma (m * ((k + 1 : ℕ) : ℝ))))
      have hle1 : (∫ s in Ioo t₀ t, ‖Ψ k s‖) ≤ ∫ s in Ioo t₀ t,
          ‖lam‖ ^ k * (M / Real.Gamma (m * ((k + 1 : ℕ) : ℝ))) *
            (t - s) ^ (m * ((k + 1 : ℕ) : ℝ) - 1) := by
        refine setIntegral_mono_on (hΨ_int k).norm hdom measurableSet_Ioo fun s hs ↦ ?_
        have hts : 0 < t - s := sub_pos.mpr hs.2
        rw [hΨ_eq k s hs, norm_mul, norm_pow, norm_smul, Real.norm_eq_abs, abs_div,
          abs_of_pos (Real.rpow_pos_of_pos hts _), abs_of_pos hGk]
        calc ‖lam‖ ^ k * ((t - s) ^ (m * ((k + 1 : ℕ) : ℝ) - 1) /
              Real.Gamma (m * ((k + 1 : ℕ) : ℝ)) * ‖h s‖)
            ≤ ‖lam‖ ^ k * ((t - s) ^ (m * ((k + 1 : ℕ) : ℝ) - 1) /
                Real.Gamma (m * ((k + 1 : ℕ) : ℝ)) * M) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (hh_le s ⟨hs.1.le, hs.2.le.trans ht.2⟩) (by positivity)) (by positivity)
          _ = ‖lam‖ ^ k * (M / Real.Gamma (m * ((k + 1 : ℕ) : ℝ))) *
                (t - s) ^ (m * ((k + 1 : ℕ) : ℝ) - 1) := by ring
      have hrpow_val : (∫ s in Ioo t₀ t, (t - s) ^ (m * ((k + 1 : ℕ) : ℝ) - 1)) =
          (t - t₀) ^ (m * ((k + 1 : ℕ) : ℝ)) / (m * ((k + 1 : ℕ) : ℝ)) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht₀t.le,
          intervalIntegral.integral_comp_sub_left
            (fun u ↦ u ^ (m * ((k + 1 : ℕ) : ℝ) - 1)) t, sub_self,
          integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hαk.ne', sub_zero]
      refine hle1.trans ?_
      rw [integral_const_mul, hrpow_val]
      have hG1 := (Real.Gamma_add_one hαk.ne').symm
      have heq : ‖lam‖ ^ k * (M / Real.Gamma (m * ((k + 1 : ℕ) : ℝ))) *
          ((t - t₀) ^ (m * ((k + 1 : ℕ) : ℝ)) / (m * ((k + 1 : ℕ) : ℝ))) =
          ‖lam‖ ^ k * (M * (t - t₀) ^ (m * ((k + 1 : ℕ) : ℝ)) /
            Real.Gamma (m * ((k + 1 : ℕ) : ℝ) + 1)) := by
        rw [← hG1]; field_simp [hαk.ne', hGk.ne']
      rw [heq]
      exact voc_mode_bound_eq hm0 (ht.1.trans ht.2) (norm_nonneg lam) hM_nn k ht
    have htsum := hasSum_integral_of_summable_integral_norm hΨ_int
      (Summable.of_nonneg_of_le
        (fun _ ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _) hΨ_norm_le hB_sum)
    have hterm_val : ∀ k, (∫ s in Ioo t₀ t, Ψ k s) =
        lam ^ k * riemannLiouvilleIntegral (m * ((k + 1 : ℕ) : ℝ)) t₀ h t := fun k ↦ by
      rw [setIntegral_congr_fun measurableSet_Ioo (hΨ_eq k), integral_const_mul,
        ← riemannLiouvilleIntegral_def]
    rw [funext hterm_val] at htsum
    rw [htsum.tsum_eq]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    dsimp only [Ψ]
    simp_rw [Complex.real_smul, ← mul_assoc, mul_assoc (((t - s) ^ (m - 1) : ℝ) : ℂ)]
    rw [tsum_mul_left, tsum_mul_right, ← Complex.mittagLeffler_def]

private lemma vocInhom_continuousOn_and_volterra {m t₀ T : ℝ} (hm0 : 0 < m) (ht₀T : t₀ ≤ T)
    (lam : ℂ) {h : ℝ → ℂ} (hh : ContinuousOn h (Icc t₀ T)) :
    let z : ℝ → ℂ := fun t ↦ ∫ s in Ioo t₀ t, ((t - s) ^ (m - 1) : ℝ) •
      (Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((t - s) ^ m : ℝ)) * h s)
    ContinuousOn z (Icc t₀ T) ∧
      ∀ t ∈ Icc t₀ T, z t = riemannLiouvilleIntegral m t₀ (fun s ↦ lam * z s + h s) t := by
  intro z
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hh_le : ∀ s ∈ Icc t₀ T, ‖h s‖ ≤ M := fun s hs ↦ (hM₀ s hs).trans (le_max_left M₀ 0)
  let vTerm : ℕ → ℝ → ℂ := fun k t ↦
    lam ^ k * riemannLiouvilleIntegral (m * ((k + 1 : ℕ) : ℝ)) t₀ h t
  let v : ℝ → ℂ := fun t ↦ ∑' k : ℕ, vTerm k t
  let B : ℕ → ℝ := fun k ↦ M * (T - t₀) ^ m *
    ((‖lam‖ * (T - t₀) ^ m) ^ k / Real.Gamma (m * (k : ℝ) + (m + 1)))
  have hB_sum : Summable B :=
    (Real.hasSum_mittagLeffler hm0 (m + 1) (‖lam‖ * (T - t₀) ^ m)).summable.mul_left _
  have hvTerm_cont : ∀ k, ContinuousOn (vTerm k) (Icc t₀ T) := fun k ↦
    continuousOn_const.mul (continuousOn_riemannLiouvilleIntegral (by positivity) ht₀T hh)
  have hvTerm_le : ∀ k : ℕ, ∀ t ∈ Icc t₀ T, ‖vTerm k t‖ ≤ B k := fun k t ht ↦ by
    dsimp only [vTerm]; rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_left (norm_riemannLiouvilleIntegral_le (by positivity) ht.1
      (fun s hs ↦ hh_le s ⟨hs.1.le, hs.2.le.trans ht.2⟩)) (by positivity)).trans
      (voc_mode_bound_eq hm0 ht₀T (norm_nonneg lam) hM_nn k ht)
  have hv_cont : ContinuousOn v (Icc t₀ T) := continuousOn_tsum hvTerm_cont hB_sum hvTerm_le
  have hv_eq_z : ∀ t ∈ Icc t₀ T, v t = z t := fun t ht ↦
    tsum_vocTerm_eq_conv hm0 lam hh hM_nn hh_le ht
  refine ⟨hv_cont.congr fun t ht ↦ (hv_eq_z t ht).symm, fun t ht ↦ ?_⟩
  rw [← hv_eq_z t ht, riemannLiouvilleIntegral_congr (g := fun s ↦ lam * v s + h s)
    fun s hs ↦ by dsimp only; rw [hv_eq_z s ⟨hs.1.le, hs.2.le.trans ht.2⟩]]
  have hlv_int : RiemannLiouvilleIntegrable m t₀ (fun s ↦ lam * v s) t :=
    ContinuousOn.riemannLiouvilleIntegrable hm0
      ((continuousOn_const.mul hv_cont).mono (Icc_subset_Icc_right ht.2))
  have hh_int : RiemannLiouvilleIntegrable m t₀ h t :=
    ContinuousOn.riemannLiouvilleIntegrable hm0 (hh.mono (Icc_subset_Icc_right ht.2))
  change v t = riemannLiouvilleIntegral m t₀ ((fun s ↦ lam * v s) + h) t
  rw [riemannLiouvilleIntegral_add hlv_int hh_int]
  have hrl_lv : riemannLiouvilleIntegral m t₀ (fun s ↦ lam * v s) t =
      ∑' k : ℕ, vTerm (k + 1) t := by
    rcases ht.1.eq_or_lt with rfl | ht₀t
    · dsimp only [vTerm]; simp
    · let G : ℕ → ℝ → ℂ := fun k s ↦
        ((t - s) ^ (m - 1) / Real.Gamma m) • (lam * vTerm k s)
      have hGm : 0 < Real.Gamma m := Real.Gamma_pos_of_pos hm0
      have hG_int : ∀ k, IntegrableOn (G k) (Ioo t₀ t) := fun k ↦
        riemannLiouvilleIntegrable_iff.mp (ContinuousOn.riemannLiouvilleIntegrable hm0
          ((continuousOn_const.mul (hvTerm_cont k)).mono (Icc_subset_Icc_right ht.2)))
      have hG_norm_sum : Summable fun k : ℕ ↦ ∫ s in Ioo t₀ t, ‖G k s‖ := by
        have hker_i := (integrableOn_sub_rpow_Ioo_comp hm0 ht₀t.le).div_const (Real.Gamma m)
        let C₀ : ℝ := ∫ s in Ioo t₀ t, (t - s) ^ (m - 1) / Real.Gamma m
        refine Summable.of_nonneg_of_le
          (fun _ ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _)
          (fun k ↦ ?_) ((hB_sum.mul_left ‖lam‖).mul_left C₀)
        refine (setIntegral_mono_on (hG_int k).norm (hker_i.mul_const _) measurableSet_Ioo
          fun s hs ↦ ?_).trans_eq (integral_mul_const _ _)
        have hts : 0 < t - s := sub_pos.mpr hs.2
        dsimp only [G]
        rw [norm_smul, norm_mul, Real.norm_eq_abs, abs_div,
          abs_of_pos (Real.rpow_pos_of_pos hts _), abs_of_pos hGm]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hvTerm_le k s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
            (norm_nonneg lam)) (by positivity)
      have htsum := hasSum_integral_of_summable_integral_norm hG_int hG_norm_sum
      have hG_val : ∀ k, (∫ s in Ioo t₀ t, G k s) = vTerm (k + 1) t := fun k ↦ by
        change riemannLiouvilleIntegral m t₀ (fun s ↦ lam * (lam ^ k *
          riemannLiouvilleIntegral (m * ((k + 1 : ℕ) : ℝ)) t₀ h s)) t = vTerm (k + 1) t
        have hmul : (fun s ↦ lam * (lam ^ k *
            riemannLiouvilleIntegral (m * ((k + 1 : ℕ) : ℝ)) t₀ h s)) =
            fun s ↦ lam ^ (k + 1) * riemannLiouvilleIntegral (m * ((k + 1 : ℕ) : ℝ)) t₀ h s := by
          ext s; rw [pow_succ']; ring
        rw [hmul, rlIntegral_const_mul_complex,
          riemannLiouvilleIntegral_riemannLiouvilleIntegral hm0 (by positivity) hh ht]
        dsimp only [vTerm]; congr 2; push_cast; ring
      have hv1_sum : HasSum (fun k ↦ vTerm (k + 1) t) (∑' k, vTerm (k + 1) t) :=
        ((Summable.of_norm_bounded hB_sum fun k ↦ hvTerm_le k t ht).comp_injective
          (add_left_injective 1)).hasSum
      rw [funext hG_val] at htsum
      rw [hv1_sum.unique htsum, riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      dsimp only [G, v]; simp_rw [Complex.real_smul, ← mul_assoc]; rw [← tsum_mul_left]
  rw [hrl_lv]
  have hv_sum_t : Summable fun k ↦ vTerm k t :=
    Summable.of_norm_bounded hB_sum fun k ↦ hvTerm_le k t ht
  have hv0 : riemannLiouvilleIntegral m t₀ h t = vTerm 0 t := by simp [vTerm]
  rw [hv0, add_comm]
  exact hv_sum_t.tsum_eq_zero_add

private lemma eq_zero_on_Icc_of_le_riemannLiouvilleIntegral {m t₀ T L : ℝ} {v : ℝ → ℝ}
    (hm0 : 0 < m) (ht₀T : t₀ ≤ T) (hL : 0 ≤ L) (hv_cont : ContinuousOn v (Icc t₀ T))
    (hv_nn : ∀ t ∈ Icc t₀ T, 0 ≤ v t)
    (hv_le : ∀ t ∈ Icc t₀ T, v t ≤ L * riemannLiouvilleIntegral m t₀ v t) :
    ∀ t ∈ Icc t₀ T, v t = 0 := by
  let b : ℝ := T - t₀
  let u_s : ℝ → ℝ := fun r ↦ v (t₀ + r)
  have hu_cont : ContinuousOn u_s (Icc 0 b) :=
    hv_cont.comp (continuous_const.add continuous_id).continuousOn
      fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hGm : 0 < Real.Gamma m := Real.Gamma_pos_of_pos hm0
  have hstep : ∀ r ∈ Ioc 0 b,
      u_s r ≤ 0 + (L / Real.Gamma m) * ∫ s in (0 : ℝ)..r, (r - s) ^ (m - 1) * u_s s := by
    intro r hr
    have htr : t₀ + r ∈ Icc t₀ T := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hrl_eq : riemannLiouvilleIntegral m t₀ v (t₀ + r) =
        (Real.Gamma m)⁻¹ * ∫ s in (0 : ℝ)..r, (r - s) ^ (m - 1) * u_s s := by
      have hchg := intervalIntegral.integral_comp_add_left
        (fun τ ↦ ((t₀ + r - τ) ^ (m - 1)) * v τ) t₀ (a := 0) (b := r)
      simp only [add_zero] at hchg
      rw [riemannLiouvilleIntegral_def]
      have hpull : (∫ τ in Ioo t₀ (t₀ + r),
          (((t₀ + r - τ) ^ (m - 1) / Real.Gamma m) • v τ)) =
          (Real.Gamma m)⁻¹ * ∫ τ in t₀..(t₀ + r), (t₀ + r - τ) ^ (m - 1) * v τ := by
        rw [intervalIntegral.integral_of_le (by linarith [hr.1]), integral_Ioc_eq_integral_Ioo,
          ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [smul_eq_mul]; ring
      rw [hpull, ← hchg]
      congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by
        dsimp only [u_s]; rw [show t₀ + r - (t₀ + s) = r - s by ring]
    calc u_s r ≤ L * riemannLiouvilleIntegral m t₀ v (t₀ + r) := hv_le (t₀ + r) htr
      _ = 0 + (L / Real.Gamma m) * ∫ s in (0 : ℝ)..r, (r - s) ^ (m - 1) * u_s s := by
          rw [hrl_eq]; ring
  intro t ht
  have hgron := fractional_gronwall_Icc_of_intervalIntegrable hm0
    (a := fun _ ↦ 0) (u := u_s) (g := fun _ ↦ L / Real.Gamma m)
    (fun _ _ ↦ le_rfl) (fun s hs ↦ hv_nn (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    intervalIntegrable_const (hu_cont.intervalIntegrable_of_Icc (sub_nonneg.mpr ht₀T))
    (fun _ _ ↦ div_nonneg hL hGm.le) monotoneOn_const
    (by simpa [u_s] using hv_le t₀ ⟨le_rfl, ht₀T⟩) hstep
    ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 t₀⟩ (fun _ _ ↦ by simp)
  simp only [mul_zero, intervalIntegral.integral_zero, add_zero] at hgron
  linarith [hv_nn t ht, show v t ≤ 0 by simpa [u_s] using hgron]

end LinearVariationHelpers

/-- **Complex scalar linear Caputo variation-of-constants formula on $[t_0, T]$**: for
$0 < m \le 1$, $t_0 \le T$, $\lambda, u_0 \in \mathbb{C}$, and $g : \mathbb{R} \to \mathbb{C}$
continuous on $[t_0, T]$, a function $u : \mathbb{R} \to \mathbb{C}$ solves the linear Caputo IVP
`IsCaputoIVPSolOn m (fun s y ↦ lam * y + g s) t₀ T u₀ u` if and only if
$$u(t) = u_0 E_{m, 1}\bigl(\lambda(t - t_0)^m\bigr)
  + \int_{(t_0, t)} (t - s)^{m - 1} \bullet \Bigl(E_{m, m}\bigl(\lambda(t - s)^m\bigr) g(s)\Bigr)
  \,\mathrm{d}s$$
for all $t \in [t_0, T]$. -/
theorem caputo_linear_variation_complex {m t₀ T : ℝ} {lam u₀ : ℂ} {g u : ℝ → ℂ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (ht₀T : t₀ ≤ T) (hg : ContinuousOn g (Icc t₀ T)) :
    IsCaputoIVPSolOn m (fun s y ↦ lam * y + g s) t₀ T u₀ u ↔
      ∀ t ∈ Icc t₀ T,
        u t = u₀ * Complex.mittagLefflerOne (m : ℂ) (lam * ((t - t₀) ^ m : ℝ)) +
          ∫ s in Ioo t₀ t, ((t - s) ^ (m - 1) : ℝ) •
            (Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((t - s) ^ m : ℝ)) * g s) := by
  let h : ℝ → ℂ := fun s ↦ lam * u₀ + g s
  obtain ⟨hz_cont, hz_volt⟩ :=
    vocInhom_continuousOn_and_volterra hm0 ht₀T lam (h := h) (continuousOn_const.add hg)
  let u_voc : ℝ → ℂ := fun t ↦ u₀ + ∫ s in Ioo t₀ t, ((t - s) ^ (m - 1) : ℝ) •
    (Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((t - s) ^ m : ℝ)) * h s)
  have hu_voc_cont : ContinuousOn u_voc (Icc t₀ T) := continuousOn_const.add hz_cont
  have hu_voc_rhs : ∀ t ∈ Icc t₀ T,
      u_voc t = u₀ * Complex.mittagLefflerOne (m : ℂ) (lam * ((t - t₀) ^ m : ℝ)) +
        ∫ s in Ioo t₀ t, ((t - s) ^ (m - 1) : ℝ) •
          (Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((t - s) ^ m : ℝ)) * g s) := by
    intro t ht
    have hi_lu := integrableOn_sub_rpow_smul_mittagLeffler_mul_complex hm0 lam
      (h := fun _ ↦ lam * u₀) continuousOn_const (t₀ := t₀) (t := t)
    have hi_g := integrableOn_sub_rpow_smul_mittagLeffler_mul_complex hm0 lam
      (hg.mono (Icc_subset_Icc_right ht.2))
    have hsplit : (∫ s in Ioo t₀ t, ((t - s) ^ (m - 1) : ℝ) •
          (Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((t - s) ^ m : ℝ)) * h s)) =
        u₀ * (∫ s in Ioo t₀ t, ((t - s) ^ (m - 1) : ℝ) •
          (lam * Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((t - s) ^ m : ℝ)))) +
        ∫ s in Ioo t₀ t, ((t - s) ^ (m - 1) : ℝ) •
          (Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((t - s) ^ m : ℝ)) * g s) := by
      have hadd : ∀ s : ℝ, ((t - s) ^ (m - 1) : ℝ) •
            (Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((t - s) ^ m : ℝ)) * h s) =
          ((t - s) ^ (m - 1) : ℝ) •
            (Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((t - s) ^ m : ℝ)) * (lam * u₀)) +
          ((t - s) ^ (m - 1) : ℝ) •
            (Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((t - s) ^ m : ℝ)) * g s) :=
        fun s ↦ by dsimp only [h]; rw [mul_add, smul_add]
      simp_rw [hadd]; rw [integral_add hi_lu hi_g, ← integral_const_mul]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [Complex.real_smul, Complex.real_smul]; ring
    dsimp only [u_voc]
    rw [hsplit, integral_sub_rpow_smul_mul_mittagLeffler_self_complex hm0 ht.1 lam]; ring
  have hu_voc_sol : IsCaputoIVPSolOn m (fun s y ↦ lam * y + g s) t₀ T u₀ u_voc := by
    refine isCaputoIVPSolOn_of_volterra hm0 hm1 ht₀T
      ((continuousOn_const.mul hu_voc_cont).add hg) fun t ht ↦ ?_
    dsimp only at hz_volt; dsimp only [u_voc]; rw [hz_volt t ht]
    congr 1; exact riemannLiouvilleIntegral_congr fun _ _ ↦ by dsimp only [h]; ring
  refine ⟨fun hsol t ht ↦ ?_, fun heq ↦ ?_⟩
  · rw [← hu_voc_rhs t ht]
    have hu_volt := hsol.eq_add_riemannLiouvilleIntegral hm0 hm1
      ((continuousOn_const.mul hsol.continuousOn).add hg)
    have hvoc_volt := hu_voc_sol.eq_add_riemannLiouvilleIntegral hm0 hm1
      ((continuousOn_const.mul hu_voc_cont).add hg)
    let w : ℝ → ℝ := fun s ↦ ‖u s - u_voc s‖
    have hw_cont : ContinuousOn w (Icc t₀ T) := (hsol.continuousOn.sub hu_voc_cont).norm
    have hw_le : ∀ r ∈ Icc t₀ T, w r ≤ ‖lam‖ * riemannLiouvilleIntegral m t₀ w r := fun r hr ↦ by
      have hdiff : u r - u_voc r =
          riemannLiouvilleIntegral m t₀ (fun s ↦ lam * (u s - u_voc s)) r := by
        have hi1 : RiemannLiouvilleIntegrable m t₀ (fun s ↦ lam * u s + g s) r :=
          ContinuousOn.riemannLiouvilleIntegrable hm0
            (((continuousOn_const.mul hsol.continuousOn).add hg).mono (Icc_subset_Icc_right hr.2))
        have hi2 : RiemannLiouvilleIntegrable m t₀ (fun s ↦ lam * u_voc s + g s) r :=
          ContinuousOn.riemannLiouvilleIntegrable hm0
            (((continuousOn_const.mul hu_voc_cont).add hg).mono (Icc_subset_Icc_right hr.2))
        rw [hu_volt r hr, hvoc_volt r hr, add_sub_add_left_eq_sub,
          ← riemannLiouvilleIntegral_sub hi1 hi2]
        exact riemannLiouvilleIntegral_congr fun _ _ ↦ by dsimp only [Pi.sub_apply]; ring
      dsimp only [w]
      rw [hdiff, rlIntegral_const_mul_complex, norm_mul, riemannLiouvilleIntegral_def,
        riemannLiouvilleIntegral_def]
      refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) (norm_nonneg _)
      refine setIntegral_mono_on
        (riemannLiouvilleIntegrable_iff.mp (ContinuousOn.riemannLiouvilleIntegrable hm0
          ((hsol.continuousOn.sub hu_voc_cont).mono (Icc_subset_Icc_right hr.2)))).norm
        (riemannLiouvilleIntegrable_iff.mp (ContinuousOn.riemannLiouvilleIntegrable hm0
          (hw_cont.mono (Icc_subset_Icc_right hr.2)))) measurableSet_Ioo fun s hs ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _),
        abs_of_pos (Real.Gamma_pos_of_pos hm0), smul_eq_mul]
    exact sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_on_Icc_of_le_riemannLiouvilleIntegral hm0 ht₀T
      (norm_nonneg lam) hw_cont (fun _ _ ↦ norm_nonneg _) hw_le t ht))
  · have heq_voc : EqOn u_voc u (Icc t₀ T) := fun t ht ↦ (hu_voc_rhs t ht).trans (heq t ht).symm
    exact ⟨hu_voc_cont.congr heq_voc.symm, by rw [← heq_voc ⟨le_rfl, ht₀T⟩, hu_voc_sol.init],
      fun t ht ↦ heq_voc (Ioo_subset_Icc_self ht) ▸
        (hu_voc_sol.hasCaputoDerivAt ht).congr_of_eqOn_Icc ht heq_voc⟩

/-- **Complex scalar linear Caputo variation-of-constants formula on $[t_0, \infty)$**: ray version
of `caputo_linear_variation_complex`. -/
theorem caputo_linear_variation_complex_Ici {m t₀ : ℝ} {lam u₀ : ℂ} {g u : ℝ → ℂ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hg : ContinuousOn g (Ici t₀)) :
    IsCaputoIVPSolIci m (fun s y ↦ lam * y + g s) t₀ u₀ u ↔
      ∀ t ∈ Ici t₀,
        u t = u₀ * Complex.mittagLefflerOne (m : ℂ) (lam * ((t - t₀) ^ m : ℝ)) +
          ∫ s in Ioo t₀ t, ((t - s) ^ (m - 1) : ℝ) •
            (Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((t - s) ^ m : ℝ)) * g s) := by
  rw [isCaputoIVPSolIci_iff_forall_isCaputoIVPSolOn]
  refine ⟨fun hall t ht ↦ (caputo_linear_variation_complex hm0 hm1
      (by linarith [mem_Ici.mp ht] : t₀ ≤ t + 1) (hg.mono Icc_subset_Ici_self)).mp
      (hall (t + 1) (by linarith [mem_Ici.mp ht])) t ⟨ht, by linarith⟩,
    fun heq T hT ↦ (caputo_linear_variation_complex hm0 hm1 hT.le
      (hg.mono Icc_subset_Ici_self)).mpr fun t ht ↦ heq t ht.1⟩

private lemma integrableOn_sub_rpow_mul_mittagLeffler_mul_real {m t₀ t lam : ℝ} (hm0 : 0 < m)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc t₀ t)) :
    IntegrableOn (fun s : ℝ ↦
      (t - s) ^ (m - 1) * Real.mittagLeffler m m (lam * (t - s) ^ m) * g s) (Ioo t₀ t) := by
  have hc := integrableOn_sub_rpow_smul_mittagLeffler_mul_complex hm0 (lam : ℂ)
    (h := Complex.ofRealCLM ∘ g) (Complex.ofRealCLM.continuous.comp_continuousOn hg)
  refine IntegrableOn.congr_fun (Complex.reCLM.integrable_comp hc) (fun s _ ↦ ?_) measurableSet_Ioo
  dsimp only [Function.comp_apply, Complex.ofRealCLM_apply]
  rw [Complex.real_smul, ← Complex.ofReal_mul lam ((t - s) ^ m), ← Complex.ofReal_mittagLeffler,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.reCLM_apply, Complex.ofReal_re]
  ring

/-- **Real scalar linear Caputo variation-of-constants formula on $[t_0, T]$**: for $0 < m \le 1$,
$t_0 \le T$, $\lambda, u_0 \in \mathbb{R}$, and $g : \mathbb{R} \to \mathbb{R}$ continuous on
$[t_0, T]$, a function $u : \mathbb{R} \to \mathbb{R}$ solves
`IsCaputoIVPSolOn m (fun s y ↦ lam * y + g s) t₀ T u₀ u` if and only if
$$u(t) = u_0 E_m\bigl(\lambda(t - t_0)^m\bigr)
  + \int_{(t_0, t)} (t - s)^{m - 1} E_{m, m}\bigl(\lambda(t - s)^m\bigr) g(s)\,\mathrm{d}s$$
for all $t \in [t_0, T]$. -/
theorem caputo_linear_variation_real {m t₀ T lam u₀ : ℝ} {g u : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (ht₀T : t₀ ≤ T) (hg : ContinuousOn g (Icc t₀ T)) :
    IsCaputoIVPSolOn m (fun s y ↦ lam * y + g s) t₀ T u₀ u ↔
      ∀ t ∈ Icc t₀ T,
        u t = u₀ * Real.mittagLefflerOne m (lam * (t - t₀) ^ m) +
          ∫ s in Ioo t₀ t,
            (t - s) ^ (m - 1) * Real.mittagLeffler m m (lam * (t - s) ^ m) * g s := by
  let gC : ℝ → ℂ := Complex.ofRealCLM ∘ g
  let uC : ℝ → ℂ := Complex.ofRealCLM ∘ u
  have hgC : ContinuousOn gC (Icc t₀ T) := Complex.ofRealCLM.continuous.comp_continuousOn hg
  have hsol_iff : IsCaputoIVPSolOn m (fun s y ↦ lam * y + g s) t₀ T u₀ u ↔
      IsCaputoIVPSolOn m (fun s y ↦ (lam : ℂ) * y + gC s) t₀ T (u₀ : ℂ) uC := by
    refine ⟨fun h ↦ ⟨Complex.ofRealCLM.continuous.comp_continuousOn h.continuousOn,
        congrArg Complex.ofReal h.init, fun t ht ↦ ?_⟩,
      fun h ↦ ⟨by simpa [Function.comp_def, uC] using
          Complex.reCLM.continuous.comp_continuousOn h.continuousOn,
        Complex.ofReal_injective h.init, fun t ht ↦ ?_⟩⟩
    · simpa [Function.comp_def, gC, uC] using
        PaperLib.ContinuousLinearMap.comp_hasCaputoDerivAt Complex.ofRealCLM hm1 h.continuousOn ht
          (h.hasCaputoDerivAt ht)
    · simpa [Function.comp_def, gC, uC] using
        PaperLib.ContinuousLinearMap.comp_hasCaputoDerivAt Complex.reCLM hm1 h.continuousOn ht
          (h.hasCaputoDerivAt ht)
  rw [hsol_iff, caputo_linear_variation_complex hm0 hm1 ht₀T hgC]
  refine forall₂_congr fun t ht ↦ ?_
  have hint_real := integrableOn_sub_rpow_mul_mittagLeffler_mul_real hm0 (lam := lam)
    (hg.mono (Icc_subset_Icc_right ht.2))
  have hint_eq : (∫ s in Ioo t₀ t, ((t - s) ^ (m - 1) : ℝ) •
      (Complex.mittagLeffler (m : ℂ) (m : ℂ) ((lam : ℂ) * ((t - s) ^ m : ℝ)) * gC s)) =
      ((∫ s in Ioo t₀ t,
        (t - s) ^ (m - 1) * Real.mittagLeffler m m (lam * (t - s) ^ m) * g s : ℝ) : ℂ) := by
    rw [show (((∫ s in Ioo t₀ t,
        (t - s) ^ (m - 1) * Real.mittagLeffler m m (lam * (t - s) ^ m) * g s : ℝ) : ℂ)) =
        Complex.ofRealCLM (∫ s in Ioo t₀ t,
          (t - s) ^ (m - 1) * Real.mittagLeffler m m (lam * (t - s) ^ m) * g s) from rfl,
      ← Complex.ofRealCLM.integral_comp_comm hint_real]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    dsimp only [gC, Function.comp_apply, Complex.ofRealCLM_apply]
    rw [Complex.real_smul, ← Complex.ofReal_mul lam ((t - s) ^ m), ← Complex.ofReal_mittagLeffler]
    push_cast; ring
  have hrhs : (u₀ : ℂ) * Complex.mittagLefflerOne (m : ℂ) ((lam : ℂ) * ((t - t₀) ^ m : ℝ)) +
      (∫ s in Ioo t₀ t, ((t - s) ^ (m - 1) : ℝ) •
        (Complex.mittagLeffler (m : ℂ) (m : ℂ) ((lam : ℂ) * ((t - s) ^ m : ℝ)) * gC s)) =
      ((u₀ * Real.mittagLefflerOne m (lam * (t - t₀) ^ m) +
        ∫ s in Ioo t₀ t,
          (t - s) ^ (m - 1) * Real.mittagLeffler m m (lam * (t - s) ^ m) * g s : ℝ) : ℂ) := by
    rw [hint_eq, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mittagLefflerOne,
      Complex.ofReal_mul]
  rw [hrhs]; exact Complex.ofReal_inj

/-- **Real scalar linear Caputo variation-of-constants formula on $[t_0, \infty)$**: ray version of
`caputo_linear_variation_real`. -/
theorem caputo_linear_variation_real_Ici {m t₀ lam u₀ : ℝ} {g u : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hg : ContinuousOn g (Ici t₀)) :
    IsCaputoIVPSolIci m (fun s y ↦ lam * y + g s) t₀ u₀ u ↔
      ∀ t ∈ Ici t₀,
        u t = u₀ * Real.mittagLefflerOne m (lam * (t - t₀) ^ m) +
          ∫ s in Ioo t₀ t,
            (t - s) ^ (m - 1) * Real.mittagLeffler m m (lam * (t - s) ^ m) * g s := by
  rw [isCaputoIVPSolIci_iff_forall_isCaputoIVPSolOn]
  refine ⟨fun hall t ht ↦ (caputo_linear_variation_real hm0 hm1
      (by linarith [mem_Ici.mp ht] : t₀ ≤ t + 1) (hg.mono Icc_subset_Ici_self)).mp
      (hall (t + 1) (by linarith [mem_Ici.mp ht])) t ⟨ht, by linarith⟩,
    fun heq T hT ↦ (caputo_linear_variation_real hm0 hm1 hT.le
      (hg.mono Icc_subset_Ici_self)).mpr fun t ht ↦ heq t ht.1⟩

private lemma integral_sub_rpow_mul_mittagLeffler_self_const_complex {m t₀ t : ℝ} {lam μ : ℂ}
    (hm0 : 0 < m) (ht₀t : t₀ ≤ t) (hlam : lam ≠ 0) :
    (∫ s in Ioo t₀ t, ((t - s) ^ (m - 1) : ℝ) •
      (Complex.mittagLeffler (m : ℂ) (m : ℂ) (-lam * ((t - s) ^ m : ℝ)) * μ)) =
      (μ / lam) * (1 - Complex.mittagLefflerOne (m : ℂ) (-lam * ((t - t₀) ^ m : ℝ))) := by
  have h1 := integral_sub_rpow_smul_mul_mittagLeffler_self_complex hm0 ht₀t (-lam)
  have hpull : (∫ s in Ioo t₀ t, ((t - s) ^ (m - 1) : ℝ) •
      (Complex.mittagLeffler (m : ℂ) (m : ℂ) (-lam * ((t - s) ^ m : ℝ)) * μ)) =
      (-μ / lam) * ∫ s in Ioo t₀ t, ((t - s) ^ (m - 1) : ℝ) •
        (-lam * Complex.mittagLeffler (m : ℂ) (m : ℂ) (-lam * ((t - s) ^ m : ℝ))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [Complex.real_smul, Complex.real_smul]; field_simp [hlam]
  rw [hpull, h1]; field_simp [hlam]; ring

private lemma integral_sub_rpow_mul_mittagLeffler_self_const_real {m t₀ t lam μ : ℝ}
    (hm0 : 0 < m) (ht₀t : t₀ ≤ t) (hlam : lam ≠ 0) :
    (∫ s in Ioo t₀ t,
      (t - s) ^ (m - 1) * Real.mittagLeffler m m (-lam * (t - s) ^ m) * μ) =
      (μ / lam) * (1 - Real.mittagLefflerOne m (-lam * (t - t₀) ^ m)) := by
  apply Complex.ofReal_injective
  have hc := integral_sub_rpow_mul_mittagLeffler_self_const_complex hm0 ht₀t
    (lam := (lam : ℂ)) (μ := (μ : ℂ)) (Complex.ofReal_ne_zero.mpr hlam)
  have hint_real : IntegrableOn (fun s : ℝ ↦
      (t - s) ^ (m - 1) * Real.mittagLeffler m m (-lam * (t - s) ^ m) * μ) (Ioo t₀ t) :=
    integrableOn_sub_rpow_mul_mittagLeffler_mul_real hm0 continuousOn_const
  have hlhs : (((∫ s in Ioo t₀ t,
      (t - s) ^ (m - 1) * Real.mittagLeffler m m (-lam * (t - s) ^ m) * μ) : ℝ) : ℂ) =
      ∫ s in Ioo t₀ t, ((t - s) ^ (m - 1) : ℝ) •
        (Complex.mittagLeffler (m : ℂ) (m : ℂ) (-(lam : ℂ) * ((t - s) ^ m : ℝ)) * (μ : ℂ)) := by
    rw [show (((∫ s in Ioo t₀ t,
        (t - s) ^ (m - 1) * Real.mittagLeffler m m (-lam * (t - s) ^ m) * μ : ℝ) : ℂ)) =
        Complex.ofRealCLM (∫ s in Ioo t₀ t,
          (t - s) ^ (m - 1) * Real.mittagLeffler m m (-lam * (t - s) ^ m) * μ) from rfl,
      ← Complex.ofRealCLM.integral_comp_comm hint_real]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    dsimp only [Function.comp_apply, Complex.ofRealCLM_apply]
    rw [Complex.real_smul, ← Complex.ofReal_neg, ← Complex.ofReal_mul (-lam) ((t - s) ^ m),
      ← Complex.ofReal_mittagLeffler]
    push_cast; ring
  rw [hlhs, hc]; push_cast; rfl

/-- **Complex affine constant-forcing Caputo IVP closed form on $[t_0, T]$**: for $0 < m \le 1$,
$t_0 \le T$, $\lambda \in \mathbb{C} \setminus \{0\}$, and $\mu, u_0 \in \mathbb{C}$,
`IsCaputoIVPSolOn m (fun _ y ↦ -lam * y + μ) t₀ T u₀ u` holds if and only if
$u(t) = (u_0 - \mu / \lambda) E_m(-\lambda(t - t_0)^m) + \mu / \lambda$ on $[t_0, T]$. -/
theorem caputo_affine_sol_eq_complex {m t₀ T : ℝ} {lam μ u₀ : ℂ} {u : ℝ → ℂ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (ht₀T : t₀ ≤ T) (hlam : lam ≠ 0) :
    IsCaputoIVPSolOn m (fun _ y ↦ -lam * y + μ) t₀ T u₀ u ↔
      ∀ t ∈ Icc t₀ T,
        u t = (u₀ - μ / lam) * Complex.mittagLefflerOne (m : ℂ) (-lam * ((t - t₀) ^ m : ℝ)) +
          μ / lam := by
  rw [caputo_linear_variation_complex hm0 hm1 ht₀T continuousOn_const]
  refine forall₂_congr fun t ht ↦ ?_
  rw [integral_sub_rpow_mul_mittagLeffler_self_const_complex hm0 ht.1 hlam]
  constructor <;> intro h <;> linear_combination h

/-- **Real affine constant-forcing Caputo IVP closed form on $[t_0, T]$**: for $0 < m \le 1$,
$t_0 \le T$, $\lambda \in \mathbb{R} \setminus \{0\}$, and $\mu, u_0 \in \mathbb{R}$,
`IsCaputoIVPSolOn m (fun _ y ↦ -lam * y + μ) t₀ T u₀ u` holds if and only if
$u(t) = (u_0 - \mu / \lambda) E_m(-\lambda(t - t_0)^m) + \mu / \lambda$ on $[t_0, T]$. -/
theorem caputo_affine_sol_eq {m t₀ T lam μ u₀ : ℝ} {u : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (ht₀T : t₀ ≤ T) (hlam : lam ≠ 0) :
    IsCaputoIVPSolOn m (fun _ y ↦ -lam * y + μ) t₀ T u₀ u ↔
      ∀ t ∈ Icc t₀ T,
        u t = (u₀ - μ / lam) * Real.mittagLefflerOne m (-lam * (t - t₀) ^ m) + μ / lam := by
  rw [caputo_linear_variation_real hm0 hm1 ht₀T continuousOn_const]
  refine forall₂_congr fun t ht ↦ ?_
  rw [integral_sub_rpow_mul_mittagLeffler_self_const_real hm0 ht.1 hlam]
  constructor <;> intro h <;> linear_combination h

/-- **Real affine constant-forcing Caputo IVP closed form on $[t_0, \infty)$**: ray version of
`caputo_affine_sol_eq`. -/
theorem caputo_affine_sol_eq_Ici {m t₀ lam μ u₀ : ℝ} {u : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hlam : lam ≠ 0) :
    IsCaputoIVPSolIci m (fun _ y ↦ -lam * y + μ) t₀ u₀ u ↔
      ∀ t ∈ Ici t₀,
        u t = (u₀ - μ / lam) * Real.mittagLefflerOne m (-lam * (t - t₀) ^ m) + μ / lam := by
  rw [isCaputoIVPSolIci_iff_forall_isCaputoIVPSolOn]
  refine ⟨fun hall t ht ↦ (caputo_affine_sol_eq hm0 hm1
      (by linarith [mem_Ici.mp ht] : t₀ ≤ t + 1) hlam).mp
      (hall (t + 1) (by linarith [mem_Ici.mp ht])) t ⟨ht, by linarith⟩,
    fun heq T hT ↦ (caputo_affine_sol_eq hm0 hm1 hT.le hlam).mpr fun t ht ↦ heq t ht.1⟩

/-! ### 3. Upper and Lower Linear Mittag-Leffler Comparison Principles -/

/-- **Upper general-forcing Mittag-Leffler linear Caputo comparison on $[t_0, T]$**: for
$0 < m \le 1$, any $\lambda \in \mathbb{R}$, $u, F, g$ continuous on $[t_0, T]$, $u(t_0) \le v_0$,
`HasCaputoDerivAt m t₀ u (F t) t` on $(t_0, T)$, and $F(t) \le -\lambda u(t) + g(t)$ on $(t_0, T)$,
every $t \in [t_0, T]$ satisfies
$$u(t) \le v_0 E_m\bigl(-\lambda(t - t_0)^m\bigr)
  + \int_{(t_0, t)} (t - s)^{m - 1} E_{m, m}\bigl(-\lambda(t - s)^m\bigr) g(s)\,\mathrm{d}s.$$ -/
theorem caputo_linear_voc_le_on {m t₀ T lam v₀ : ℝ} {u F g : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hu_cont : ContinuousOn u (Icc t₀ T))
    (hF_cont : ContinuousOn F (Icc t₀ T)) (hg_cont : ContinuousOn g (Icc t₀ T))
    (hu0 : u t₀ ≤ v₀) (hcap : ∀ t ∈ Ioo t₀ T, HasCaputoDerivAt m t₀ u (F t) t)
    (hineq : ∀ t ∈ Ioo t₀ T, F t ≤ -lam * u t + g t) :
    ∀ t ∈ Icc t₀ T,
      u t ≤ v₀ * Real.mittagLefflerOne m (-lam * (t - t₀) ^ m) +
        ∫ s in Ioo t₀ t,
          (t - s) ^ (m - 1) * Real.mittagLeffler m m (-lam * (t - s) ^ m) * g s := by
  intro t ht
  let q : ℝ → ℝ := fun s ↦ F s + lam * u s
  have hq_cont : ContinuousOn q (Icc t₀ T) := hF_cont.add (continuousOn_const.mul hu_cont)
  have hsol : IsCaputoIVPSolOn m (fun s y ↦ -lam * y + q s) t₀ T (u t₀) u :=
    ⟨hu_cont, rfl, fun s hs ↦ by simpa [q] using hcap s hs⟩
  rw [(caputo_linear_variation_real hm0 hm1 (ht.1.trans ht.2) hq_cont).mp hsol t ht]
  have h1 := mul_le_mul_of_nonneg_right hu0
    (Real.mittagLefflerOne_pos_all hm0 hm1 (-lam * (t - t₀) ^ m)).le
  have h2 : (∫ s in Ioo t₀ t,
        (t - s) ^ (m - 1) * Real.mittagLeffler m m (-lam * (t - s) ^ m) * q s) ≤
      ∫ s in Ioo t₀ t,
        (t - s) ^ (m - 1) * Real.mittagLeffler m m (-lam * (t - s) ^ m) * g s := by
    refine setIntegral_mono_on
      (integrableOn_sub_rpow_mul_mittagLeffler_mul_real hm0
        (hq_cont.mono (Icc_subset_Icc_right ht.2)))
      (integrableOn_sub_rpow_mul_mittagLeffler_mul_real hm0
        (hg_cont.mono (Icc_subset_Icc_right ht.2)))
      measurableSet_Ioo fun s hs ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (by dsimp only [q]; linarith [hineq s ⟨hs.1, hs.2.trans_le ht.2⟩])
      (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
        (Real.mittagLeffler_self_pos_all hm0 hm1 _).le)
  linarith

/-- **Lower general-forcing Mittag-Leffler linear Caputo comparison on $[t_0, T]$**: reverse
inequality counterpart of `caputo_linear_voc_le_on`. -/
theorem caputo_linear_voc_ge_on {m t₀ T lam v₀ : ℝ} {u F g : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hu_cont : ContinuousOn u (Icc t₀ T))
    (hF_cont : ContinuousOn F (Icc t₀ T)) (hg_cont : ContinuousOn g (Icc t₀ T))
    (hu0 : v₀ ≤ u t₀) (hcap : ∀ t ∈ Ioo t₀ T, HasCaputoDerivAt m t₀ u (F t) t)
    (hineq : ∀ t ∈ Ioo t₀ T, -lam * u t + g t ≤ F t) :
    ∀ t ∈ Icc t₀ T, v₀ * Real.mittagLefflerOne m (-lam * (t - t₀) ^ m) +
      (∫ s in Ioo t₀ t,
        (t - s) ^ (m - 1) * Real.mittagLeffler m m (-lam * (t - s) ^ m) * g s) ≤ u t := by
  intro t ht
  have hneg := caputo_linear_voc_le_on hm0 hm1 (lam := lam) (u := -u) (F := -F) (g := -g)
    (v₀ := -v₀) hu_cont.neg hF_cont.neg hg_cont.neg (neg_le_neg hu0)
    (fun s hs ↦ (hcap s hs).neg)
    (fun s hs ↦ by simp only [Pi.neg_apply]; linarith [hineq s hs]) t ht
  simp only [Pi.neg_apply, mul_neg, integral_neg] at hneg; linarith

/-- **Upper affine Mittag-Leffler Caputo comparison on $[t_0, T]$**: for $0 < m \le 1$,
$\lambda \neq 0$, and $F(t) \le -\lambda u(t) + \mu$ on $(t_0, T)$,
$u(t) \le (u(t_0) - \mu / \lambda) E_m(-\lambda(t - t_0)^m) + \mu / \lambda$ on $[t_0, T]$. -/
theorem caputo_linear_le_mittagLeffler_on {m t₀ T lam μ : ℝ} {u F : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hlam : lam ≠ 0)
    (hu_cont : ContinuousOn u (Icc t₀ T)) (hF_cont : ContinuousOn F (Icc t₀ T))
    (hcap : ∀ t ∈ Ioo t₀ T, HasCaputoDerivAt m t₀ u (F t) t)
    (hineq : ∀ t ∈ Ioo t₀ T, F t ≤ -lam * u t + μ) :
    ∀ t ∈ Icc t₀ T,
      u t ≤ (u t₀ - μ / lam) * Real.mittagLefflerOne m (-lam * (t - t₀) ^ m) + μ / lam := by
  intro t ht
  have h := caputo_linear_voc_le_on hm0 hm1 hu_cont hF_cont continuousOn_const le_rfl hcap hineq
    t ht
  rw [integral_sub_rpow_mul_mittagLeffler_self_const_real hm0 ht.1 hlam] at h; linarith

/-- **Upper affine Mittag-Leffler Caputo comparison on $[t_0, \infty)$**. -/
theorem caputo_linear_le_mittagLeffler_Ici {m t₀ lam μ : ℝ} {u F : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hlam : lam ≠ 0)
    (hu_cont : ContinuousOn u (Ici t₀)) (hF_cont : ContinuousOn F (Ici t₀))
    (hcap : ∀ t ∈ Ioi t₀, HasCaputoDerivAt m t₀ u (F t) t)
    (hineq : ∀ t ∈ Ioi t₀, F t ≤ -lam * u t + μ) :
    ∀ t ∈ Ici t₀,
      u t ≤ (u t₀ - μ / lam) * Real.mittagLefflerOne m (-lam * (t - t₀) ^ m) + μ / lam :=
  fun t ht ↦ caputo_linear_le_mittagLeffler_on (T := t + 1) hm0 hm1 hlam
    (hu_cont.mono Icc_subset_Ici_self) (hF_cont.mono Icc_subset_Ici_self)
    (fun s hs ↦ hcap s hs.1) (fun s hs ↦ hineq s hs.1) t ⟨ht, by linarith⟩

/-- **Lower affine Mittag-Leffler Caputo comparison on $[t_0, T]$**: for $0 < m \le 1$,
$\lambda \neq 0$, and $-\lambda u(t) + \mu \le F(t)$ on $(t_0, T)$,
$(u(t_0) - \mu / \lambda) E_m(-\lambda(t - t_0)^m) + \mu / \lambda \le u(t)$ on $[t_0, T]$. -/
theorem caputo_linear_ge_mittagLeffler_on {m t₀ T lam μ : ℝ} {u F : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hlam : lam ≠ 0)
    (hu_cont : ContinuousOn u (Icc t₀ T)) (hF_cont : ContinuousOn F (Icc t₀ T))
    (hcap : ∀ t ∈ Ioo t₀ T, HasCaputoDerivAt m t₀ u (F t) t)
    (hineq : ∀ t ∈ Ioo t₀ T, -lam * u t + μ ≤ F t) :
    ∀ t ∈ Icc t₀ T,
      (u t₀ - μ / lam) * Real.mittagLefflerOne m (-lam * (t - t₀) ^ m) + μ / lam ≤ u t := by
  intro t ht
  have h := caputo_linear_voc_ge_on hm0 hm1 hu_cont hF_cont continuousOn_const le_rfl hcap hineq
    t ht
  rw [integral_sub_rpow_mul_mittagLeffler_self_const_real hm0 ht.1 hlam] at h; linarith

/-- **Lower affine Mittag-Leffler Caputo comparison on $[t_0, \infty)$**. -/
theorem caputo_linear_ge_mittagLeffler_Ici {m t₀ lam μ : ℝ} {u F : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hlam : lam ≠ 0)
    (hu_cont : ContinuousOn u (Ici t₀)) (hF_cont : ContinuousOn F (Ici t₀))
    (hcap : ∀ t ∈ Ioi t₀, HasCaputoDerivAt m t₀ u (F t) t)
    (hineq : ∀ t ∈ Ioi t₀, -lam * u t + μ ≤ F t) :
    ∀ t ∈ Ici t₀,
      (u t₀ - μ / lam) * Real.mittagLefflerOne m (-lam * (t - t₀) ^ m) + μ / lam ≤ u t :=
  fun t ht ↦ caputo_linear_ge_mittagLeffler_on (T := t + 1) hm0 hm1 hlam
    (hu_cont.mono Icc_subset_Ici_self) (hF_cont.mono Icc_subset_Ici_self)
    (fun s hs ↦ hcap s hs.1) (fun s hs ↦ hineq s hs.1) t ⟨ht, by linarith⟩

/-- **Homogeneous upper Mittag-Leffler Caputo comparison on $[t_0, T]$** for all $K \in \mathbb{R}$
(including $K = 0$). -/
theorem caputo_hom_le_mittagLeffler_on {m t₀ T K : ℝ} {u F : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hu_cont : ContinuousOn u (Icc t₀ T))
    (hF_cont : ContinuousOn F (Icc t₀ T))
    (hcap : ∀ t ∈ Ioo t₀ T, HasCaputoDerivAt m t₀ u (F t) t)
    (hineq : ∀ t ∈ Ioo t₀ T, F t ≤ -K * u t) :
    ∀ t ∈ Icc t₀ T, u t ≤ u t₀ * Real.mittagLefflerOne m (-K * (t - t₀) ^ m) := fun t ht ↦ by
  simpa using caputo_linear_voc_le_on hm0 hm1 hu_cont hF_cont (g := fun _ ↦ 0)
    continuousOn_const le_rfl hcap (fun s hs ↦ by simpa using hineq s hs) t ht

/-- **Homogeneous lower Mittag-Leffler Caputo comparison on $[t_0, T]$** for all $K \in \mathbb{R}$
(including $K = 0$). -/
theorem caputo_hom_ge_mittagLeffler_on {m t₀ T K : ℝ} {u F : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hu_cont : ContinuousOn u (Icc t₀ T))
    (hF_cont : ContinuousOn F (Icc t₀ T))
    (hcap : ∀ t ∈ Ioo t₀ T, HasCaputoDerivAt m t₀ u (F t) t)
    (hineq : ∀ t ∈ Ioo t₀ T, -K * u t ≤ F t) :
    ∀ t ∈ Icc t₀ T, u t₀ * Real.mittagLefflerOne m (-K * (t - t₀) ^ m) ≤ u t := fun t ht ↦ by
  simpa using caputo_linear_voc_ge_on hm0 hm1 hu_cont hF_cont (g := fun _ ↦ 0)
    continuousOn_const le_rfl hcap (fun s hs ↦ by simpa using hineq s hs) t ht

/-- **Logistic Caputo upper comparison on $[t_0, T]$**: if $F(t) \le u(t)(1 - u(t))$ on $(t_0, T)$,
then $u(t) \le (u(t_0) - 1) E_m(-(t - t_0)^m) + 1 \le \max(1, u(t_0))$ on $[t_0, T]$. -/
theorem caputo_logistic_le_mittagLeffler {m t₀ T : ℝ} {u F : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hu_cont : ContinuousOn u (Icc t₀ T))
    (hF_cont : ContinuousOn F (Icc t₀ T))
    (hcap : ∀ t ∈ Ioo t₀ T, HasCaputoDerivAt m t₀ u (F t) t)
    (hineq : ∀ t ∈ Ioo t₀ T, F t ≤ u t * (1 - u t)) :
    (∀ t ∈ Icc t₀ T, u t ≤ (u t₀ - 1) * Real.mittagLefflerOne m (-(t - t₀) ^ m) + 1) ∧
      (∀ t ∈ Icc t₀ T, u t ≤ max 1 (u t₀)) := by
  have hml : ∀ t ∈ Icc t₀ T,
      u t ≤ (u t₀ - 1) * Real.mittagLefflerOne m (-(t - t₀) ^ m) + 1 := fun t ht ↦ by
    simpa using caputo_linear_le_mittagLeffler_on hm0 hm1 (lam := 1) (μ := 1) one_ne_zero
      hu_cont hF_cont hcap
      (fun s hs ↦ (hineq s hs).trans (by nlinarith [sq_nonneg (u s - 1)])) t ht
  refine ⟨hml, fun t ht ↦ (hml t ht).trans ?_⟩
  have hE_pos := Real.mittagLefflerOne_pos_all hm0 hm1 (-(t - t₀) ^ m)
  have hE_le := ProbabilityTheory.mittagLefflerOne_neg_le_one ⟨hm0, hm1⟩
    (Real.rpow_nonneg (sub_nonneg.mpr ht.1) m)
  rcases le_or_gt (u t₀) 1 with hle | hgt
  · linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hE_pos.le, le_max_left 1 (u t₀)]
  · linarith [mul_le_of_le_one_right (sub_pos.mpr hgt).le hE_le, le_max_right 1 (u t₀)]

/-- **Logistic Caputo upper comparison on $[t_0, \infty)$**. -/
theorem caputo_logistic_le_mittagLeffler_Ici {m t₀ : ℝ} {u F : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hu_cont : ContinuousOn u (Ici t₀))
    (hF_cont : ContinuousOn F (Ici t₀))
    (hcap : ∀ t ∈ Ioi t₀, HasCaputoDerivAt m t₀ u (F t) t)
    (hineq : ∀ t ∈ Ioi t₀, F t ≤ u t * (1 - u t)) :
    (∀ t ∈ Ici t₀, u t ≤ (u t₀ - 1) * Real.mittagLefflerOne m (-(t - t₀) ^ m) + 1) ∧
      (∀ t ∈ Ici t₀, u t ≤ max 1 (u t₀)) ∧ (∀ ε > 0, ∀ᶠ t in atTop, u t ≤ 1 + ε) := by
  have hon : ∀ t ∈ Ici t₀,
      u t ≤ (u t₀ - 1) * Real.mittagLefflerOne m (-(t - t₀) ^ m) + 1 ∧ u t ≤ max 1 (u t₀) := by
    intro t ht
    have hp := caputo_logistic_le_mittagLeffler (T := t + 1) hm0 hm1
      (hu_cont.mono Icc_subset_Ici_self) (hF_cont.mono Icc_subset_Ici_self)
      (fun s hs ↦ hcap s hs.1) (fun s hs ↦ hineq s hs.1)
    exact ⟨hp.1 t ⟨ht, by linarith⟩, hp.2 t ⟨ht, by linarith⟩⟩
  refine ⟨fun t ht ↦ (hon t ht).1, fun t ht ↦ (hon t ht).2, fun ε hε ↦ ?_⟩
  have harg := (tendsto_rpow_atTop hm0).comp (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)
  have htend : Tendsto (fun t : ℝ ↦
      (u t₀ - 1) * Real.mittagLefflerOne m (-(t - t₀) ^ m) + 1) atTop (𝓝 1) := by
    simpa [sub_eq_add_neg] using ((ProbabilityTheory.tendsto_mittagLefflerOne_neg_atTop
      ⟨hm0, hm1⟩).comp harg).const_mul (u t₀ - 1) |>.add tendsto_const_nhds
  filter_upwards [eventually_ge_atTop t₀,
    htend.eventually (Iio_mem_nhds (by linarith : (1 : ℝ) < 1 + ε))] with t ht hlt
  exact ((hon t ht).1).trans hlt.le

/-! ### 4. Vanishing-Forcing Asymptotic Comparison Without Anchor Shifting -/

section AsymptoticComparison

private lemma integral_sub_rpow_mul_mittagLeffler_self_Ioo_cutoff_le {m t₀ T₁ t lam : ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hlam : 0 < lam) (ht₀T₁ : t₀ ≤ T₁) (hT₁t : T₁ < t) :
    (∫ s in Ioo t₀ T₁, (t - s) ^ (m - 1) * Real.mittagLeffler m m (-lam * (t - s) ^ m)) ≤
      Real.mittagLefflerOne m (-lam * (t - T₁) ^ m) / lam := by
  let ker : ℝ → ℝ := fun s ↦ (t - s) ^ (m - 1) * Real.mittagLeffler m m (-lam * (t - s) ^ m)
  have hker_all : IntegrableOn ker (Ioo t₀ t) := by
    simpa [ker] using integrableOn_sub_rpow_mul_mittagLeffler_mul_real hm0
      (lam := -lam) (g := fun _ ↦ 1) continuousOn_const
  have hi1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le ht₀T₁).mpr
    (hker_all.mono_set (Ioo_subset_Ioo_right hT₁t.le))
  have hi2 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT₁t.le).mpr
    (hker_all.mono_set (Ioo_subset_Ioo_left ht₀T₁))
  have hadj := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hv_all : (∫ s in t₀..t, ker s) =
      (1 - Real.mittagLefflerOne m (-lam * (t - t₀) ^ m)) / lam := by
    rw [intervalIntegral.integral_of_le (ht₀T₁.trans hT₁t.le), integral_Ioc_eq_integral_Ioo]
    simpa [ker, one_div, div_eq_inv_mul, mul_comm] using
      integral_sub_rpow_mul_mittagLeffler_self_const_real hm0 (ht₀T₁.trans hT₁t.le)
        (μ := 1) hlam.ne'
  have hv_tail : (∫ s in T₁..t, ker s) =
      (1 - Real.mittagLefflerOne m (-lam * (t - T₁) ^ m)) / lam := by
    rw [intervalIntegral.integral_of_le hT₁t.le, integral_Ioc_eq_integral_Ioo]
    simpa [ker, one_div, div_eq_inv_mul, mul_comm] using
      integral_sub_rpow_mul_mittagLeffler_self_const_real hm0 hT₁t.le (μ := 1) hlam.ne'
  have hv_head : (∫ s in Ioo t₀ T₁, ker s) = ∫ s in t₀..T₁, ker s := by
    rw [intervalIntegral.integral_of_le ht₀T₁, integral_Ioc_eq_integral_Ioo]
  rw [hv_all, hv_tail, ← hv_head] at hadj
  have hE0 := div_pos (Real.mittagLefflerOne_pos_all hm0 hm1 (-lam * (t - t₀) ^ m)) hlam
  linarith [show (1 - Real.mittagLefflerOne m (-lam * (t - t₀) ^ m)) / lam -
      (1 - Real.mittagLefflerOne m (-lam * (t - T₁) ^ m)) / lam =
      Real.mittagLefflerOne m (-lam * (t - T₁) ^ m) / lam -
        Real.mittagLefflerOne m (-lam * (t - t₀) ^ m) / lam by ring]

private lemma exists_cutoff_mittagLeffler_bound_of_eps {m t₀ lam μ ε : ℝ} {u F : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hlam : 0 < lam)
    (hu_cont : ContinuousOn u (Ici t₀)) (hF_cont : ContinuousOn F (Ici t₀))
    (hcap : ∀ t ∈ Ioi t₀, HasCaputoDerivAt m t₀ u (F t) t)
    (hF_ev : ∀ᶠ t in atTop, F t ≤ -lam * u t + μ + ε) :
    ∃ T₁ ≥ t₀, ∃ M₁ ≥ 0, ∀ t > T₁,
      u t ≤ (u t₀ - (μ + ε) / lam) * Real.mittagLefflerOne m (-lam * (t - t₀) ^ m) +
        (μ + ε) / lam + (M₁ / lam) * Real.mittagLefflerOne m (-lam * (t - T₁) ^ m) := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hF_ev
  let T₁ : ℝ := max t₀ T₀
  have ht₀T₁ : t₀ ≤ T₁ := le_max_left t₀ T₀
  let r : ℝ → ℝ := fun s ↦ max 0 (F s + lam * u s - (μ + ε))
  have hr_cont : ContinuousOn r (Ici t₀) :=
    continuousOn_const.sup ((hF_cont.add (continuousOn_const.mul hu_cont)).sub continuousOn_const)
  have hr_zero : ∀ s ≥ T₁, r s = 0 := fun s hs ↦
    max_eq_left (by linarith [hT₀ s ((le_max_right t₀ T₀).trans hs)])
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hr_cont.mono (Icc_subset_Ici_self : Icc t₀ T₁ ⊆ Ici t₀))
  let M₁ : ℝ := max M₀ 0
  have hM₁_nn : 0 ≤ M₁ := le_max_right M₀ 0
  refine ⟨T₁, ht₀T₁, M₁, hM₁_nn, fun t hT₁t ↦ ?_⟩
  have ht₀t : t₀ < t := ht₀T₁.trans_lt hT₁t
  have hvoc := caputo_linear_voc_le_on (T := t) (lam := lam) hm0 hm1
    (hu_cont.mono Icc_subset_Ici_self) (hF_cont.mono Icc_subset_Ici_self)
    (g := fun s ↦ (μ + ε) + r s) (continuousOn_const.add (hr_cont.mono Icc_subset_Ici_self))
    le_rfl (fun s hs ↦ hcap s hs.1)
    (fun s _ ↦ by linarith [le_max_right 0 (F s + lam * u s - (μ + ε))]) t ⟨ht₀t.le, le_rfl⟩
  let ker : ℝ → ℝ := fun s ↦ (t - s) ^ (m - 1) * Real.mittagLeffler m m (-lam * (t - s) ^ m)
  have hi_c : IntegrableOn (fun s ↦ ker s * (μ + ε)) (Ioo t₀ t) :=
    integrableOn_sub_rpow_mul_mittagLeffler_mul_real hm0 continuousOn_const
  have hi_r : IntegrableOn (fun s ↦ ker s * r s) (Ioo t₀ t) :=
    integrableOn_sub_rpow_mul_mittagLeffler_mul_real hm0 (hr_cont.mono Icc_subset_Ici_self)
  have hsplit : (∫ s in Ioo t₀ t, ker s * ((μ + ε) + r s)) =
      (∫ s in Ioo t₀ t, ker s * (μ + ε)) + ∫ s in Ioo t₀ t, ker s * r s := by
    simp_rw [show ∀ s, ker s * ((μ + ε) + r s) = ker s * (μ + ε) + ker s * r s from
      fun _ ↦ mul_add _ _ _]
    exact integral_add hi_c hi_r
  have hc_val : (∫ s in Ioo t₀ t, ker s * (μ + ε)) =
      ((μ + ε) / lam) * (1 - Real.mittagLefflerOne m (-lam * (t - t₀) ^ m)) :=
    integral_sub_rpow_mul_mittagLeffler_self_const_real hm0 ht₀t.le hlam.ne'
  have hr_le : (∫ s in Ioo t₀ t, ker s * r s) ≤
      (M₁ / lam) * Real.mittagLefflerOne m (-lam * (t - T₁) ^ m) := by
    have hker_int : IntegrableOn ker (Ioo t₀ t) := by
      simpa [ker] using integrableOn_sub_rpow_mul_mittagLeffler_mul_real hm0
        (lam := -lam) (g := fun _ ↦ 1) continuousOn_const
    have hind_int : IntegrableOn ((Ioo t₀ T₁).indicator fun s ↦ ker s * M₁) (Ioo t₀ t) :=
      (hker_int.mul_const M₁).indicator measurableSet_Ioo
    have h1 : (∫ s in Ioo t₀ t, ker s * r s) ≤
        ∫ s in Ioo t₀ t, (Ioo t₀ T₁).indicator (fun s ↦ ker s * M₁) s := by
      refine setIntegral_mono_on hi_r hind_int measurableSet_Ioo fun s hs ↦ ?_
      have hker_nn := mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le (m - 1))
        (Real.mittagLeffler_self_pos_all hm0 hm1 (-lam * (t - s) ^ m)).le
      by_cases hsT₁ : s < T₁
      · rw [indicator_of_mem (s := Ioo t₀ T₁) ⟨hs.1, hsT₁⟩]
        have hn := hM₀ s ⟨hs.1.le, hsT₁.le⟩
        rw [Real.norm_of_nonneg (le_max_left 0 _)] at hn
        exact mul_le_mul_of_nonneg_left (hn.trans (le_max_left M₀ 0)) hker_nn
      · rw [indicator_of_notMem (s := Ioo t₀ T₁) (fun h ↦ hsT₁ h.2),
          hr_zero s (not_lt.mp hsT₁), mul_zero]
    have h2 : (∫ s in Ioo t₀ t, (Ioo t₀ T₁).indicator (fun s ↦ ker s * M₁) s) =
        M₁ * ∫ s in Ioo t₀ T₁, ker s := by
      rw [integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hT₁t.le),
        integral_mul_const, mul_comm]
    calc (∫ s in Ioo t₀ t, ker s * r s)
        ≤ M₁ * ∫ s in Ioo t₀ T₁, ker s := h1.trans_eq h2
      _ ≤ M₁ * (Real.mittagLefflerOne m (-lam * (t - T₁) ^ m) / lam) :=
          mul_le_mul_of_nonneg_left
            (integral_sub_rpow_mul_mittagLeffler_self_Ioo_cutoff_le hm0 hm1 hlam ht₀T₁ hT₁t) hM₁_nn
      _ = (M₁ / lam) * Real.mittagLefflerOne m (-lam * (t - T₁) ^ m) := by ring
  change u t ≤ u t₀ * Real.mittagLefflerOne m (-lam * (t - t₀) ^ m) +
    ∫ s in Ioo t₀ t, ker s * ((μ + ε) + r s) at hvoc
  rw [hsplit, hc_val] at hvoc
  linarith

end AsymptoticComparison

/-- **Vanishing-forcing Caputo uniform boundedness above and eventual asymptotic comparison**:
for $0 < m \le 1$, $\lambda > 0$, and $F(t) \le -\lambda u(t) + \mu + \varepsilon$ eventually for
every $\varepsilon > 0$, $u$ is bounded above on $[t_0, \infty)$ and eventually below
$\mu / \lambda + \delta$ for every $\delta > 0$. -/
theorem caputo_bddAbove_and_eventually_le_of_vanishing_forcing {m t₀ lam μ : ℝ} {u F : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hlam : 0 < lam)
    (hu_cont : ContinuousOn u (Ici t₀)) (hF_cont : ContinuousOn F (Ici t₀))
    (hcap : ∀ t ∈ Ioi t₀, HasCaputoDerivAt m t₀ u (F t) t)
    (hF_asy : ∀ ε > 0, ∀ᶠ t in atTop, F t ≤ -lam * u t + μ + ε) :
    (∃ B : ℝ, ∀ t ∈ Ici t₀, u t ≤ B) ∧ (∀ δ > 0, ∀ᶠ t in atTop, u t ≤ μ / lam + δ) := by
  refine ⟨?_, fun δ hδ ↦ ?_⟩
  · obtain ⟨T₁, _, M₁, hM₁_nn, hbd⟩ := exists_cutoff_mittagLeffler_bound_of_eps hm0 hm1 hlam
      hu_cont hF_cont hcap (hF_asy 1 zero_lt_one)
    obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hu_cont.mono (Icc_subset_Ici_self : Icc t₀ (T₁ + 1) ⊆ Ici t₀))
    let B₁ : ℝ := |u t₀ - (μ + 1) / lam| + (μ + 1) / lam + M₁ / lam
    refine ⟨max B₀ B₁, fun t ht ↦ ?_⟩
    rcases le_or_gt t (T₁ + 1) with hle | hgt
    · exact (le_abs_self (u t)).trans ((hB₀ t ⟨ht, hle⟩).trans (le_max_left B₀ B₁))
    · have hT₁t : T₁ < t := by linarith
      have hE₀_le : Real.mittagLefflerOne m (-lam * (t - t₀) ^ m) ≤ 1 := by
        simpa [neg_mul] using ProbabilityTheory.mittagLefflerOne_neg_le_one ⟨hm0, hm1⟩
          (mul_nonneg hlam.le (Real.rpow_nonneg (sub_nonneg.mpr ht) m))
      have hE₁_le : Real.mittagLefflerOne m (-lam * (t - T₁) ^ m) ≤ 1 := by
        simpa [neg_mul] using ProbabilityTheory.mittagLefflerOne_neg_le_one ⟨hm0, hm1⟩
          (mul_nonneg hlam.le (Real.rpow_nonneg (sub_pos.mpr hT₁t).le m))
      have hterm0 : (u t₀ - (μ + 1) / lam) * Real.mittagLefflerOne m (-lam * (t - t₀) ^ m) ≤
          |u t₀ - (μ + 1) / lam| :=
        (mul_le_mul_of_nonneg_right (le_abs_self _)
          (Real.mittagLefflerOne_pos_all hm0 hm1 _).le).trans
          (mul_le_of_le_one_right (abs_nonneg _) hE₀_le)
      have hterm1 : (M₁ / lam) * Real.mittagLefflerOne m (-lam * (t - T₁) ^ m) ≤ M₁ / lam :=
        mul_le_of_le_one_right (div_nonneg hM₁_nn hlam.le) hE₁_le
      exact (by dsimp only [B₁]; linarith [hbd t hT₁t] : u t ≤ B₁).trans (le_max_right B₀ B₁)
  · let ε : ℝ := lam * δ / 2
    obtain ⟨T₁, _, M₁, _, hbd⟩ := exists_cutoff_mittagLeffler_bound_of_eps hm0 hm1 hlam
      hu_cont hF_cont hcap (hF_asy ε (by positivity))
    have htend_ml : ∀ a : ℝ, Tendsto
        (fun t : ℝ ↦ Real.mittagLefflerOne m (-lam * (t - a) ^ m)) atTop (𝓝 0) := fun a ↦
      ((ProbabilityTheory.tendsto_mittagLefflerOne_neg_atTop ⟨hm0, hm1⟩).comp
        (Tendsto.const_mul_atTop hlam ((tendsto_rpow_atTop hm0).comp
          (tendsto_atTop_add_const_right atTop (-a) tendsto_id)))).congr
        fun t ↦ by simp [Function.comp_apply, neg_mul, sub_eq_add_neg]
    have htend0 : Tendsto (fun t : ℝ ↦
        (u t₀ - (μ + ε) / lam) * Real.mittagLefflerOne m (-lam * (t - t₀) ^ m) +
          (M₁ / lam) * Real.mittagLefflerOne m (-lam * (t - T₁) ^ m)) atTop (𝓝 0) := by
      simpa using ((htend_ml t₀).const_mul (u t₀ - (μ + ε) / lam)).add
        ((htend_ml T₁).const_mul (M₁ / lam))
    filter_upwards [eventually_gt_atTop T₁,
      htend0.eventually (Iio_mem_nhds (half_pos hδ))] with t hT₁t hdec
    have hε_div : (μ + ε) / lam = μ / lam + δ / 2 := by dsimp only [ε]; field_simp [hlam.ne']
    linarith [hbd t hT₁t, mem_Iio.mp hdec]

/-- **Vanishing-forcing Caputo uniform boundedness above and real `limsup` bound** under
`IsCoboundedUnder (· ≤ ·) atTop u`. -/
theorem caputo_bddAbove_and_limsup_le_of_vanishing_forcing {m t₀ lam μ : ℝ} {u F : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hlam : 0 < lam)
    (hu_cont : ContinuousOn u (Ici t₀)) (hF_cont : ContinuousOn F (Ici t₀))
    (hu_cobdd : IsCoboundedUnder (· ≤ ·) atTop u)
    (hcap : ∀ t ∈ Ioi t₀, HasCaputoDerivAt m t₀ u (F t) t)
    (hF_asy : ∀ ε > 0, ∀ᶠ t in atTop, F t ≤ -lam * u t + μ + ε) :
    (∃ B : ℝ, ∀ t ∈ Ici t₀, u t ≤ B) ∧ Filter.limsup u atTop ≤ μ / lam := by
  obtain ⟨hB, hev⟩ := caputo_bddAbove_and_eventually_le_of_vanishing_forcing hm0 hm1 hlam
    hu_cont hF_cont hcap hF_asy
  exact ⟨hB, le_of_forall_pos_le_add fun δ hδ ↦ limsup_le_of_le hu_cobdd (hev δ hδ)⟩

/-- **Vanishing-forcing Caputo `limsup` comparison for lower-bounded trajectories**. -/
theorem caputo_bddAbove_and_limsup_le_of_vanishing_forcing_of_bddBelow
    {m t₀ lam μ c : ℝ} {u F : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hlam : 0 < lam)
    (hu_cont : ContinuousOn u (Ici t₀)) (hF_cont : ContinuousOn F (Ici t₀))
    (hu_low : ∀ t ∈ Ici t₀, c ≤ u t)
    (hcap : ∀ t ∈ Ioi t₀, HasCaputoDerivAt m t₀ u (F t) t)
    (hF_asy : ∀ ε > 0, ∀ᶠ t in atTop, F t ≤ -lam * u t + μ + ε) :
    (∃ B : ℝ, ∀ t ∈ Ici t₀, u t ≤ B) ∧ Filter.limsup u atTop ≤ μ / lam := by
  have hbu : IsBoundedUnder (· ≥ ·) atTop u := ⟨c, (eventually_ge_atTop t₀).mono hu_low⟩
  exact caputo_bddAbove_and_limsup_le_of_vanishing_forcing hm0 hm1 hlam hu_cont hF_cont
    hbu.isCoboundedUnder_le hcap hF_asy

/-- **Perturbation form of vanishing-forcing Caputo asymptotic comparison**: if
$F(t) \le -\lambda u(t) + \mu + \varphi(t)$ on $(t_0, \infty)$ and for every $\varepsilon > 0$,
$\varphi(t) \le \varepsilon$ eventually as $t \to \infty$, then $u$ is uniformly bounded above on
$[t_0, \infty)$ and eventually enters $(-\infty, \mu / \lambda + \delta]$ for every $\delta > 0$. -/
theorem caputo_bddAbove_and_eventually_le_of_perturbation {m t₀ lam μ : ℝ} {u F φ : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hlam : 0 < lam)
    (hu_cont : ContinuousOn u (Ici t₀)) (hF_cont : ContinuousOn F (Ici t₀))
    (hcap : ∀ t ∈ Ioi t₀, HasCaputoDerivAt m t₀ u (F t) t)
    (hineq : ∀ t ∈ Ioi t₀, F t ≤ -lam * u t + μ + φ t)
    (hφ : ∀ ε > 0, ∀ᶠ t in atTop, φ t ≤ ε) :
    (∃ B : ℝ, ∀ t ∈ Ici t₀, u t ≤ B) ∧
      (∀ δ > 0, ∀ᶠ t in atTop, u t ≤ μ / lam + δ) := by
  refine caputo_bddAbove_and_eventually_le_of_vanishing_forcing hm0 hm1 hlam hu_cont hF_cont hcap
    fun ε hε ↦ ?_
  filter_upwards [eventually_gt_atTop t₀, hφ ε hε] with t ht hφt using by linarith [hineq t ht]

/-! ### 5. Multiplicative Caputo Zero-Invariance, Strict Positivity, and Nonnegativity -/

private lemma exists_first_zero_of_not_forall_pos {t₀ T : ℝ} {x : ℝ → ℝ}
    (hx_cont : ContinuousOn x (Icc t₀ T)) (hx0 : 0 < x t₀)
    (hnot : ¬ ∀ t ∈ Icc t₀ T, 0 < x t) :
    ∃ t₁ ∈ Ioc t₀ T, x t₁ = 0 ∧ ∀ s ∈ Icc t₀ t₁, 0 ≤ x s := by
  push Not at hnot
  obtain ⟨t_bad, ht_bad, hx_bad⟩ := hnot
  let Z : Set ℝ := Icc t₀ T ∩ x ⁻¹' Iic 0
  have hZ_closed : IsClosed Z := hx_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hZ_bdd : BddBelow Z := ⟨t₀, fun _ hs ↦ hs.1.1⟩
  let t₁ : ℝ := sInf Z
  have ht₁_mem : t₁ ∈ Z := hZ_closed.csInf_mem ⟨t_bad, ht_bad, hx_bad⟩ hZ_bdd
  have hxt₁_le : x t₁ ≤ 0 := ht₁_mem.2
  have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun heq ↦ by linarith [heq ▸ hxt₁_le]
  have hnn_Icc : ∀ s ∈ Icc t₀ t₁, 0 ≤ x s := by
    have hIco : Ico t₀ t₁ ⊆ Icc t₀ t₁ ∩ x ⁻¹' Ici 0 := fun s hs ↦ by
      refine ⟨⟨hs.1, hs.2.le⟩, ?_⟩
      by_contra hlt
      exact (notMem_of_lt_csInf hs.2 hZ_bdd)
        ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, (not_le.mp hlt).le⟩
    have hcl : IsClosed (Icc t₀ t₁ ∩ x ⁻¹' Ici 0) :=
      (hx_cont.mono (Icc_subset_Icc_right ht₁_mem.1.2)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici
    have hsub : Icc t₀ t₁ ⊆ Icc t₀ t₁ ∩ x ⁻¹' Ici 0 := by
      conv_lhs => rw [← closure_Ico ht₀_lt.ne]
      exact closure_minimal hIco hcl
    exact fun s hs ↦ (hsub hs).2
  exact ⟨t₁, ⟨ht₀_lt, ht₁_mem.1.2⟩, le_antisymm hxt₁_le (hnn_Icc t₁ ⟨ht₀_lt.le, le_rfl⟩),
    hnn_Icc⟩

/-- **Neighborhood-guarded multiplicative Caputo zero-invariance**: if $0 < m \le 1$, $t_0 \le T$,
$x : \mathbb{R} \to \mathbb{R}$ is continuous on $[t_0, T]$ with $x(t_0) = 0$, $U \subseteq
\mathbb{R}$ is open with $[0, \infty) \subseteq U$, $g$ is continuous on
$\{s \in [t_0, T] : x(s) \in U\}$, and `HasCaputoDerivAt m t₀ x (x t * g t) t` holds whenever
$t \in (t_0, T)$ and $x(t) \in U$, then $x(t) = 0$ for all $t \in [t_0, T]$. -/
theorem caputo_eq_zero_of_mul_form_nhds {m t₀ T : ℝ} {x g : ℝ → ℝ} {U : Set ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (ht₀T : t₀ ≤ T)
    (hx_cont : ContinuousOn x (Icc t₀ T)) (hU_open : IsOpen U) (hU_nn : Ici (0 : ℝ) ⊆ U)
    (hg_cont : ContinuousOn g (Icc t₀ T ∩ x ⁻¹' U))
    (hcap : ∀ t ∈ Ioo t₀ T, x t ∈ U → HasCaputoDerivAt m t₀ x (x t * g t) t)
    (hx0 : x t₀ = 0) :
    ∀ t ∈ Icc t₀ T, x t = 0 := by
  let S : Set ℝ := {τ ∈ Icc t₀ T | ∀ s ∈ Icc t₀ τ, x s = 0}
  have ht₀_mem : t₀ ∈ S := ⟨⟨le_rfl, ht₀T⟩, fun s hs ↦ by rw [le_antisymm hs.2 hs.1, hx0]⟩
  have hS_ne : S.Nonempty := ⟨t₀, ht₀_mem⟩
  have hS_bdd : BddAbove S := ⟨T, fun _ hτ ↦ hτ.1.2⟩
  let t₁ : ℝ := sSup S
  have ht₀_le : t₀ ≤ t₁ := le_csSup hS_bdd ht₀_mem
  have ht₁_le : t₁ ≤ T := csSup_le hS_ne fun _ hτ ↦ hτ.1.2
  have ht₁_zero : ∀ s ∈ Icc t₀ t₁, x s = 0 := by
    rcases ht₀_le.eq_or_lt with h_eq | ht₀_lt
    · intro s hs; rw [le_antisymm (hs.2.trans_eq h_eq.symm) hs.1, hx0]
    · have hIco : Ico t₀ t₁ ⊆ Icc t₀ t₁ ∩ x ⁻¹' {0} := fun s hs ↦ by
        obtain ⟨τ, hτS, hsτ⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hs.2
        exact ⟨⟨hs.1, hs.2.le⟩, hτS.2 s ⟨hs.1, hsτ.le⟩⟩
      have hclosed : IsClosed (Icc t₀ t₁ ∩ x ⁻¹' {0}) :=
        (hx_cont.mono (Icc_subset_Icc_right ht₁_le)).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_singleton
      have hsub : Icc t₀ t₁ ⊆ Icc t₀ t₁ ∩ x ⁻¹' {0} := by
        conv_lhs => rw [← closure_Ico ht₀_lt.ne]
        exact closure_minimal hIco hclosed
      exact fun s hs ↦ (hsub hs).2
  have ht₁_eq_T : t₁ = T := by
    by_contra hne
    have ht₁_lt : t₁ < T := lt_of_le_of_ne ht₁_le hne
    have hx_t₁_U : x t₁ ∈ U := by
      rw [ht₁_zero t₁ ⟨ht₀_le, le_rfl⟩]; exact hU_nn (le_rfl : (0 : ℝ) ≤ 0)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      (hx_cont t₁ ⟨ht₀_le, ht₁_le⟩ (hU_open.mem_nhds hx_t₁_U))
    let t₂ : ℝ := min T (t₁ + δ / 2)
    have ht₁_lt_t₂ : t₁ < t₂ := lt_min ht₁_lt (by linarith)
    have ht₂_le_T : t₂ ≤ T := min_le_left T _
    have hsub : Icc t₀ t₂ ⊆ Icc t₀ T ∩ x ⁻¹' U := fun s hs ↦ by
      refine ⟨⟨hs.1, hs.2.trans ht₂_le_T⟩, ?_⟩
      rcases le_or_gt s t₁ with hs_le | hs_gt
      · rw [mem_preimage, ht₁_zero s ⟨hs.1, hs_le⟩]; exact hU_nn (le_rfl : (0 : ℝ) ≤ 0)
      · refine hball ⟨Metric.mem_ball.mpr ?_, ⟨hs.1, hs.2.trans ht₂_le_T⟩⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
        linarith [hs.2, min_le_right T (t₁ + δ / 2)]
    have hg₂ : ContinuousOn g (Icc t₀ t₂) := hg_cont.mono hsub
    have hx₂ : ContinuousOn x (Icc t₀ t₂) := hx_cont.mono (Icc_subset_Icc_right ht₂_le_T)
    have hvolt := eq_add_riemannLiouvilleIntegral_of_hasCaputoDerivAt hm0 hm1 hx₂
      (g := fun s ↦ x s * g s) (hx₂.mul hg₂)
      (fun s hs ↦ hcap s ⟨hs.1, hs.2.trans_le ht₂_le_T⟩ (hsub (Ioo_subset_Icc_self hs)).2)
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg₂
    let M : ℝ := max M₀ 0
    have habs_le : ∀ r ∈ Icc t₀ t₂,
        |x r| ≤ M * riemannLiouvilleIntegral m t₀ (fun s ↦ |x s|) r := fun r hr ↦ by
      have hv := hvolt r hr
      rw [hx0, zero_add] at hv
      rw [hv, riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_const_mul]
      refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on
        (riemannLiouvilleIntegrable_iff.mp (ContinuousOn.riemannLiouvilleIntegrable hm0
          ((hx₂.mul hg₂).mono (Icc_subset_Icc_right hr.2)))).norm
        ((riemannLiouvilleIntegrable_iff.mp (ContinuousOn.riemannLiouvilleIntegrable hm0
          (hx₂.abs.mono (Icc_subset_Icc_right hr.2)))).const_mul M)
        measurableSet_Ioo fun s hs ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _),
        abs_of_pos (Real.Gamma_pos_of_pos hm0), Real.norm_eq_abs, abs_mul, smul_eq_mul]
      calc (r - s) ^ (m - 1) / Real.Gamma m * (|x s| * |g s|)
          ≤ (r - s) ^ (m - 1) / Real.Gamma m * (|x s| * M) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              ((hM₀ s ⟨hs.1.le, hs.2.le.trans hr.2⟩).trans (le_max_left M₀ 0)) (abs_nonneg _))
              (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
                (Real.Gamma_pos_of_pos hm0).le)
        _ = M * ((r - s) ^ (m - 1) / Real.Gamma m * |x s|) := by ring
    have hz := eq_zero_on_Icc_of_le_riemannLiouvilleIntegral hm0 (ht₀_le.trans ht₁_lt_t₂.le)
      (le_max_right M₀ 0) hx₂.abs (fun _ _ ↦ abs_nonneg _) habs_le
    exact (le_csSup hS_bdd ⟨⟨ht₀_le.trans ht₁_lt_t₂.le, ht₂_le_T⟩,
      fun s hs ↦ abs_eq_zero.mp (hz s hs)⟩).not_gt ht₁_lt_t₂
  rwa [← ht₁_eq_T]

/-- **Neighborhood-guarded multiplicative Caputo strict positivity**: if $0 < m \le 1$,
$x : \mathbb{R} \to \mathbb{R}$ is continuous on $[t_0, T]$ with $x(t_0) > 0$,
$[0, \infty) \subseteq U$, $g$ is continuous on $\{s \in [t_0, T] : x(s) \in U\}$, and
`HasCaputoDerivAt m t₀ x (x t * g t) t` holds whenever $t \in (t_0, T)$ and $x(t) \in U$, then
$x(t) > 0$ for all $t \in [t_0, T]$. -/
theorem caputo_pos_of_mul_form_nhds {m t₀ T : ℝ} {x g : ℝ → ℝ} {U : Set ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hx_cont : ContinuousOn x (Icc t₀ T)) (hU_nn : Ici (0 : ℝ) ⊆ U)
    (hg_cont : ContinuousOn g (Icc t₀ T ∩ x ⁻¹' U))
    (hcap : ∀ t ∈ Ioo t₀ T, x t ∈ U → HasCaputoDerivAt m t₀ x (x t * g t) t)
    (hx0 : 0 < x t₀) :
    ∀ t ∈ Icc t₀ T, 0 < x t := by
  by_contra hnot
  obtain ⟨t₁, ⟨ht₀_lt, ht₁_le⟩, hxt₁_eq, hnn_Icc⟩ :=
    exists_first_zero_of_not_forall_pos hx_cont hx0 hnot
  have hsub : Icc t₀ t₁ ⊆ Icc t₀ T ∩ x ⁻¹' U :=
    fun s hs ↦ ⟨⟨hs.1, hs.2.trans ht₁_le⟩, hU_nn (hnn_Icc s hs)⟩
  have hg₁ : ContinuousOn g (Icc t₀ t₁) := hg_cont.mono hsub
  have hx₁ : ContinuousOn x (Icc t₀ t₁) := hx_cont.mono (Icc_subset_Icc_right ht₁_le)
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg₁
  let K : ℝ := max K₀ 0
  have hlow := caputo_hom_ge_mittagLeffler_on (K := K) (F := fun s ↦ x s * g s) hm0 hm1
    hx₁ (hx₁.mul hg₁)
    (fun s hs ↦ hcap s ⟨hs.1, hs.2.trans_le ht₁_le⟩ (hsub (Ioo_subset_Icc_self hs)).2)
    (fun s hs ↦ by
      have hxs : 0 ≤ x s := hnn_Icc s (Ioo_subset_Icc_self hs)
      have habs : |g s| ≤ K :=
        (Real.norm_eq_abs _ ▸ hK₀ s (Ioo_subset_Icc_self hs)).trans (le_max_left K₀ 0)
      nlinarith [neg_abs_le (g s)]) t₁ ⟨ht₀_lt.le, le_rfl⟩
  linarith [mul_pos hx0 (Real.mittagLefflerOne_pos_all hm0 hm1 (-K * (t₁ - t₀) ^ m))]

/-- **Mittag-Leffler lower barrier under neighborhood-guarded multiplicative Caputo dynamics**:
if $x(t_0) > 0$ and $-K \le g(t)$ on $(t_0, T)$, then
$x(t) \ge x(t_0) E_m(-K(t - t_0)^m) > 0$ for all $t \in [t_0, T]$. -/
theorem caputo_ge_mittagLeffler_of_mul_form_nhds {m t₀ T K : ℝ} {x g : ℝ → ℝ} {U : Set ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hx_cont : ContinuousOn x (Icc t₀ T)) (hU_nn : Ici (0 : ℝ) ⊆ U)
    (hg_cont : ContinuousOn g (Icc t₀ T ∩ x ⁻¹' U))
    (hcap : ∀ t ∈ Ioo t₀ T, x t ∈ U → HasCaputoDerivAt m t₀ x (x t * g t) t)
    (hx0 : 0 < x t₀) (hK : ∀ t ∈ Ioo t₀ T, -K ≤ g t) :
    ∀ t ∈ Icc t₀ T, x t₀ * Real.mittagLefflerOne m (-K * (t - t₀) ^ m) ≤ x t := by
  have hpos := caputo_pos_of_mul_form_nhds hm0 hm1 hx_cont hU_nn hg_cont hcap hx0
  have hsub : Icc t₀ T ⊆ Icc t₀ T ∩ x ⁻¹' U := fun s hs ↦ ⟨hs, hU_nn (hpos s hs).le⟩
  exact caputo_hom_ge_mittagLeffler_on (K := K) (F := fun s ↦ x s * g s) hm0 hm1 hx_cont
    (hx_cont.mul (hg_cont.mono hsub))
    (fun s hs ↦ hcap s hs (hsub (Ioo_subset_Icc_self hs)).2)
    (fun s hs ↦ by nlinarith [(hpos s (Ioo_subset_Icc_self hs)).le, hK s hs])

/-- **Neighborhood-guarded multiplicative Caputo nonnegativity**: if $0 < m \le 1$, $t_0 \le T$,
$x(t_0) \ge 0$, and `HasCaputoDerivAt m t₀ x (x t * g t) t` holds on
$\{t \in (t_0, T) : x(t) \in U\}$, then $x(t) \ge 0$ for all $t \in [t_0, T]$. -/
theorem caputo_nonneg_of_mul_form_nhds {m t₀ T : ℝ} {x g : ℝ → ℝ} {U : Set ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (ht₀T : t₀ ≤ T)
    (hx_cont : ContinuousOn x (Icc t₀ T)) (hU_open : IsOpen U) (hU_nn : Ici (0 : ℝ) ⊆ U)
    (hg_cont : ContinuousOn g (Icc t₀ T ∩ x ⁻¹' U))
    (hcap : ∀ t ∈ Ioo t₀ T, x t ∈ U → HasCaputoDerivAt m t₀ x (x t * g t) t)
    (hx0 : 0 ≤ x t₀) :
    ∀ t ∈ Icc t₀ T, 0 ≤ x t := by
  rcases hx0.eq_or_lt with h0 | hpos
  · exact fun t ht ↦ (caputo_eq_zero_of_mul_form_nhds hm0 hm1 ht₀T hx_cont hU_open hU_nn hg_cont
      hcap h0.symm t ht).ge
  · exact fun t ht ↦ (caputo_pos_of_mul_form_nhds hm0 hm1 hx_cont hU_nn hg_cont hcap
      hpos t ht).le

/-- **Global multiplicative Caputo zero-invariance on $[t_0, T]$** ($U = \mathbb{R}$). -/
theorem caputo_eq_zero_of_mul_form_on {m t₀ T : ℝ} {x g : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (ht₀T : t₀ ≤ T)
    (hx_cont : ContinuousOn x (Icc t₀ T)) (hg_cont : ContinuousOn g (Icc t₀ T))
    (hcap : ∀ t ∈ Ioo t₀ T, HasCaputoDerivAt m t₀ x (x t * g t) t) (hx0 : x t₀ = 0) :
    ∀ t ∈ Icc t₀ T, x t = 0 :=
  caputo_eq_zero_of_mul_form_nhds hm0 hm1 ht₀T hx_cont isOpen_univ (subset_univ _)
    (hg_cont.mono inter_subset_left) (fun t ht _ ↦ hcap t ht) hx0

/-- **Global multiplicative Caputo strict positivity on $[t_0, T]$** ($U = \mathbb{R}$). -/
theorem caputo_pos_of_mul_form_on {m t₀ T : ℝ} {x g : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hx_cont : ContinuousOn x (Icc t₀ T)) (hg_cont : ContinuousOn g (Icc t₀ T))
    (hcap : ∀ t ∈ Ioo t₀ T, HasCaputoDerivAt m t₀ x (x t * g t) t) (hx0 : 0 < x t₀) :
    ∀ t ∈ Icc t₀ T, 0 < x t :=
  caputo_pos_of_mul_form_nhds hm0 hm1 hx_cont (subset_univ _)
    (hg_cont.mono inter_subset_left) (fun t ht _ ↦ hcap t ht) hx0

/-- **Global multiplicative Caputo nonnegativity on $[t_0, T]$** ($U = \mathbb{R}$). -/
theorem caputo_nonneg_of_mul_form_on {m t₀ T : ℝ} {x g : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (ht₀T : t₀ ≤ T)
    (hx_cont : ContinuousOn x (Icc t₀ T)) (hg_cont : ContinuousOn g (Icc t₀ T))
    (hcap : ∀ t ∈ Ioo t₀ T, HasCaputoDerivAt m t₀ x (x t * g t) t) (hx0 : 0 ≤ x t₀) :
    ∀ t ∈ Icc t₀ T, 0 ≤ x t :=
  caputo_nonneg_of_mul_form_nhds hm0 hm1 ht₀T hx_cont isOpen_univ (subset_univ _)
    (hg_cont.mono inter_subset_left) (fun t ht _ ↦ hcap t ht) hx0

/-- **Quotient denominator-guarded multiplicative Caputo strict positivity on $[t_0, T]$**: if
$0 < m \le 1$, $x, N(\cdot, x(\cdot)), D(\cdot, x(\cdot))$ are continuous on $[t_0, T]$,
$D(t, x(t)) \neq 0$ whenever $x(t) \ge 0$,
`HasCaputoDerivAt m t₀ x (x t * (N t (x t) / D t (x t))) t` holds whenever $t \in (t_0, T)$ and
$D(t, x(t)) \neq 0$, and $x(t_0) > 0$, then $x(t) > 0$ and $D(t, x(t)) \neq 0$ on $[t_0, T]$. -/
theorem caputo_pos_of_div_form_on {m t₀ T : ℝ} {x : ℝ → ℝ} {N D : ℝ → ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hx_cont : ContinuousOn x (Icc t₀ T))
    (hN_cont : ContinuousOn (fun t ↦ N t (x t)) (Icc t₀ T))
    (hD_cont : ContinuousOn (fun t ↦ D t (x t)) (Icc t₀ T))
    (hD_ne : ∀ t ∈ Icc t₀ T, 0 ≤ x t → D t (x t) ≠ 0)
    (hcap : ∀ t ∈ Ioo t₀ T, D t (x t) ≠ 0 →
      HasCaputoDerivAt m t₀ x (x t * (N t (x t) / D t (x t))) t)
    (hx0 : 0 < x t₀) :
    ∀ t ∈ Icc t₀ T, 0 < x t ∧ D t (x t) ≠ 0 := by
  suffices hpos : ∀ t ∈ Icc t₀ T, 0 < x t from
    fun t ht ↦ ⟨hpos t ht, hD_ne t ht (hpos t ht).le⟩
  by_contra hnot
  obtain ⟨t₁, ⟨ht₀_lt, ht₁_le⟩, hxt₁_eq, hnn_Icc⟩ :=
    exists_first_zero_of_not_forall_pos hx_cont hx0 hnot
  have hg₁_cont : ContinuousOn (fun s ↦ N s (x s) / D s (x s)) (Icc t₀ t₁) :=
    (hN_cont.mono (Icc_subset_Icc_right ht₁_le)).div
      (hD_cont.mono (Icc_subset_Icc_right ht₁_le))
      fun s hs ↦ hD_ne s ⟨hs.1, hs.2.trans ht₁_le⟩ (hnn_Icc s hs)
  have hpos_t₁ := caputo_pos_of_mul_form_on hm0 hm1
    (hx_cont.mono (Icc_subset_Icc_right ht₁_le)) hg₁_cont
    (fun s hs ↦ hcap s ⟨hs.1, hs.2.trans_le ht₁_le⟩
      (hD_ne s ⟨hs.1.le, hs.2.le.trans ht₁_le⟩ (hnn_Icc s (Ioo_subset_Icc_self hs))))
    hx0 t₁ ⟨ht₀_lt.le, le_rfl⟩
  linarith

/-! ### 6. Concrete Half-Order Witnesses and Sharpness Counterexamples -/

-- Positive half-order affine Caputo IVP witness (m = 1 / 2, λ = 1, μ = 1, u₀ = 2):
-- u(t) = E_{1/2}(-t^{1/2}) + 1 solves IsCaputoIVPSolIci (1 / 2) (fun _ y ↦ -y + 1) 0 2,
-- satisfies 1 < u(t) for all t ≥ 0, and converges to 1 as t → +∞.
example :
    let u : ℝ → ℝ := fun t ↦ Real.mittagLefflerOne (1 / 2) (-(t ^ (1 / 2 : ℝ))) + 1
    IsCaputoIVPSolIci (1 / 2) (fun _ y ↦ -y + 1) 0 2 u ∧
      (∀ t ∈ Ici (0 : ℝ), 1 < u t) ∧
      Tendsto u atTop (𝓝 1) := by
  intro u
  have hsol : IsCaputoIVPSolIci (1 / 2) (fun _ y ↦ -1 * y + 1) 0 2 u :=
    (caputo_affine_sol_eq_Ici (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      one_ne_zero).mpr fun t _ ↦ by dsimp only [u]; norm_num
  refine ⟨by simpa [neg_one_mul] using hsol, fun t _ ↦ ?_, ?_⟩
  · have hpos := Real.mittagLefflerOne_pos_all (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) (-(t ^ (1 / 2 : ℝ)))
    dsimp only [u]; linarith
  · simpa [u] using ((ProbabilityTheory.tendsto_mittagLefflerOne_neg_atTop
      ⟨by norm_num, by norm_num⟩).comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))).add
      tendsto_const_nhds

/-- **Sharpness witness for $\lambda > 0$ in vanishing-forcing asymptotic comparison**: at
$m = 1 / 2$, $\lambda = -1 < 0$, and $\mu = 0$, $u(t) = E_{1/2}(t^{1/2})$ solves
`IsCaputoIVPSolIci (1 / 2) (fun _ y ↦ y) 0 1 u` (so $F(t) = -\lambda u(t) + \mu$ holds with zero
forcing error), yet $u$ is not bounded above on $[0, \infty)$. -/
theorem exists_unbounded_caputo_sol_of_neg_lam :
    ∃ u : ℝ → ℝ, IsCaputoIVPSolIci (1 / 2) (fun _ y ↦ y) 0 1 u ∧
      ¬ ∃ B : ℝ, ∀ t ∈ Ici (0 : ℝ), u t ≤ B := by
  let u : ℝ → ℝ := fun t ↦ Real.mittagLefflerOne (1 / 2) (t ^ (1 / 2 : ℝ))
  have hsol : IsCaputoIVPSolIci (1 / 2) (fun _ y ↦ -(-1) * y + 0) 0 1 u :=
    (caputo_affine_sol_eq_Ici (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (neg_ne_zero.mpr one_ne_zero)).mpr fun t _ ↦ by dsimp only [u]; norm_num
  refine ⟨u, by simpa using hsol, ?_⟩
  rintro ⟨B, hB⟩
  have hG : 0 < Real.Gamma (3 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  let t : ℝ := (max 0 B * Real.Gamma (3 / 2) + 1) ^ 2
  have ht_nn : 0 ≤ t := sq_nonneg _
  have hrt : t ^ (1 / 2 : ℝ) = max 0 B * Real.Gamma (3 / 2) + 1 := by
    have hbase : 0 ≤ max 0 B * Real.Gamma (3 / 2) + 1 := by positivity
    dsimp only [t]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hbase]; norm_num
  have hsum := Real.hasSum_mittagLeffler (by norm_num : (0 : ℝ) < 1 / 2) 1 (t ^ (1 / 2 : ℝ))
  have hterm1 : (t ^ (1 / 2 : ℝ)) / Real.Gamma (3 / 2 : ℝ) ≤ u t := by
    dsimp only [u]
    rw [Real.mittagLefflerOne_def, ← hsum.tsum_eq]
    have hle := hsum.summable.le_tsum 1 fun k _ ↦ by
      have hGk : 0 < Real.Gamma (1 / 2 * (k : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
      have hw : 0 ≤ t ^ (1 / 2 : ℝ) := Real.rpow_nonneg ht_nn _
      positivity
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) * (1 : ℕ) + 1 by norm_num]
    simpa using hle
  have hBt : u t ≤ max 0 B := (hB t ht_nn).trans (le_max_right 0 B)
  have hlt : max 0 B < (t ^ (1 / 2 : ℝ)) / Real.Gamma (3 / 2 : ℝ) := by
    rw [hrt, add_div, mul_div_cancel_right₀ _ hG.ne']; linarith [div_pos zero_lt_one hG]
  linarith

/-- **Sharpness witness for $x(t_0) \ge 0$ in multiplicative Caputo nonnegativity**: at $m = 1 / 2$
and $g \equiv -1$, $x(t) = -E_{1/2}(-t^{1/2})$ solves
`IsCaputoIVPSolIci (1 / 2) (fun _ y ↦ y * (-1)) 0 (-1) x` with $x(0) = -1 < 0$, and $x(t) < 0$ for
all $t \ge 0$. -/
theorem exists_neg_caputo_sol_of_mul_form_neg_init :
    ∃ x : ℝ → ℝ, IsCaputoIVPSolIci (1 / 2) (fun _ y ↦ y * (-1)) 0 (-1) x ∧
      ∀ t ∈ Ici (0 : ℝ), x t < 0 := by
  let x : ℝ → ℝ := fun t ↦ -Real.mittagLefflerOne (1 / 2) (-(t ^ (1 / 2 : ℝ)))
  have hsol : IsCaputoIVPSolIci (1 / 2) (fun _ y ↦ -1 * y + 0) 0 (-1) x :=
    (caputo_affine_sol_eq_Ici (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      one_ne_zero).mpr fun t _ ↦ by dsimp only [x]; norm_num
  refine ⟨x, ⟨hsol.continuousOn, hsol.init, fun t ht ↦ ?_⟩, fun t _ ↦ ?_⟩
  · simpa [mul_comm, neg_one_mul] using hsol.hasCaputoDerivAt ht
  · exact neg_lt_zero.mpr (Real.mittagLefflerOne_pos_all (by norm_num) (by norm_num) _)

end PaperLib.ODE

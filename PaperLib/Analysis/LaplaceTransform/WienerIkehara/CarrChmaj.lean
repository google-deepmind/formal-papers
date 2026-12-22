module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.LaplaceTransform.WienerIkehara.Basic
import PaperLib.Analysis.LaplaceTransform.WienerIkehara.IkeharaDelange

/-!
# Carr–Chmaj Pointwise Exponential-Algebraic Decay Tauberian Theorem

This module establishes the Carr–Chmaj pointwise exponential-algebraic decay Tauberian theorem for
eventually, exponentially damped, and globally non-increasing non-negative densities whose Laplace
transform possesses an algebraic branch point $(\vartheta_0 + \lambda)^{-(l + 1)}$ ($l > -1$),
together with the complex-valued limit specialization and a concrete exponential witness.

## Main declarations

- `LaplaceTransform.integrableOn_ofReal_mul_cexp_neg_iff`: equivalence between complex Bochner
  integrability of $\xi \mapsto \varphi(\xi) \mathrm{e}^{-z \xi}$ on $(0, \infty)$ and real
  integrability of $\xi \mapsto \mathrm{e}^{-(\mathrm{Re}\,z)\xi} \varphi(\xi)$.
- `LaplaceTransform.carr_chmaj_tauberian_eventually_antitone`,
  `LaplaceTransform.carr_chmaj_tauberian_exp_mul_antitoneOn`,
  `LaplaceTransform.carr_chmaj_tauberian`, `LaplaceTransform.carr_chmaj_tauberian_complex`:
  pointwise exponential-algebraic decay asymptotics $\varphi(\xi) \sim
  \frac{\mathcal{H}(-\vartheta_0)}{\Gamma(l + 1)} \xi^l \mathrm{e}^{-\vartheta_0 \xi}$ ($l > -1$).
- `LaplaceTransform.carr_chmaj_tauberian_exp_witness`: concrete non-vacuity witness at $l = 0$.

## References

* Kotaro Sakuraba, Wataru Kurebayashi, Masato Hisakado, Shintaro Mori, *Self-exciting negative
  binomial distribution process and critical properties of intensity distribution*,
  arXiv:2301.06726 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace LaplaceTransform

/-- Complex Bochner integrability of $\xi \mapsto \varphi(\xi) \mathrm{e}^{-z \xi}$ on $(0, \infty)$
is equivalent to real integrability of $\xi \mapsto \mathrm{e}^{-(\mathrm{Re}\,z) \xi}
\varphi(\xi)$. -/
theorem integrableOn_ofReal_mul_cexp_neg_iff {φ : ℝ → ℝ} (z : ℂ) :
    IntegrableOn (fun ξ : ℝ ↦ (φ ξ : ℂ) * Complex.exp (-z * ξ)) (Ioi 0) ↔
      IntegrableOn (fun ξ : ℝ ↦ Real.exp (-z.re * ξ) * φ ξ) (Ioi 0) := by
  have hfactor : ∀ ξ : ℝ, (φ ξ : ℂ) * Complex.exp (-z * ξ) =
      Complex.exp (((-(z.im * ξ) : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-z.re * ξ) * φ ξ : ℝ) : ℂ) := fun ξ ↦ by
    rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_comm (Complex.exp _) (_ * _),
      mul_comm _ (φ ξ : ℂ), mul_assoc, ← Complex.exp_add]
    congr 2
    apply Complex.ext <;> simp
  constructor
  · intro hint
    have hrot : IntegrableOn (fun ξ : ℝ ↦
        Complex.exp (((z.im * ξ : ℝ) : ℂ) * Complex.I) *
          ((φ ξ : ℂ) * Complex.exp (-z * ξ))) (Ioi 0) := by
      refine hint.norm.mono'
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul hint.aestronglyMeasurable)
        (Eventually.of_forall fun ξ ↦ ?_)
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hre_int : IntegrableOn (fun ξ : ℝ ↦
        (Complex.exp (((z.im * ξ : ℝ) : ℂ) * Complex.I) *
          ((φ ξ : ℂ) * Complex.exp (-z * ξ))).re) (Ioi 0) :=
      Complex.reCLM.integrable_comp hrot
    refine hre_int.congr_fun (fun ξ _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [hfactor ξ, ← mul_assoc, ← Complex.exp_add]
    have hcancel : ((z.im * ξ : ℝ) : ℂ) * Complex.I +
        ((-(z.im * ξ) : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
    rw [hcancel, Complex.exp_zero, one_mul, Complex.ofReal_re]
  · intro hint
    have hc : IntegrableOn (fun ξ : ℝ ↦ ((Real.exp (-z.re * ξ) * φ ξ : ℝ) : ℂ)) (Ioi 0) :=
      Complex.ofRealCLM.integrable_comp hint
    refine hc.norm.mono' ?_ (Eventually.of_forall fun ξ ↦ ?_)
    · simp_rw [hfactor]
      exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hc.aestronglyMeasurable
    · rw [hfactor ξ, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma tendsto_sub_div_rpow_mul_exp {S : ℝ → ℝ} {l c : ℝ}
    (hcum : Tendsto (fun ξ : ℝ ↦ S ξ / (ξ ^ l * Real.exp ξ)) atTop (𝓝 c)) (y : ℝ) :
    Tendsto (fun ξ : ℝ ↦ (S (ξ + y) - S ξ) / (ξ ^ l * Real.exp ξ)) atTop
      (𝓝 (c * (Real.exp y - 1))) := by
  have hcum_exp : Tendsto (fun ξ : ℝ ↦ (Real.exp (-ξ) * S ξ) / ξ ^ l) atTop (𝓝 c) := by
    refine hcum.congr fun ξ ↦ ?_
    rw [div_mul_eq_div_div, div_eq_mul_inv _ (Real.exp ξ), ← Real.exp_neg]; ring
  have h2 := ((tendsto_comp_add_div_rpow hcum_exp y).mul_const (Real.exp y)).sub hcum_exp
  have hlim_val : c * Real.exp y - c = c * (Real.exp y - 1) := by ring
  rw [hlim_val] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ
  have h1 : Real.exp (-(ξ + y)) * S (ξ + y) / ξ ^ l * Real.exp y =
      Real.exp (-ξ) * S (ξ + y) / ξ ^ l := by
    rw [neg_add, Real.exp_add, Real.exp_neg y]
    field_simp [(Real.exp_pos y).ne', (Real.rpow_pos_of_pos hξ l).ne']
  rw [h1, div_mul_eq_div_div, div_eq_mul_inv _ (Real.exp ξ), ← Real.exp_neg]; ring

private lemma eventually_gt_carr_chmaj_of_cumulative {φ S : ℝ → ℝ} {l ϑ₀ ξ₀ c B : ℝ}
    (hϑ₀ : 0 < ϑ₀) (hφ_nonneg : ∀ ξ ∈ Ioi (0 : ℝ), 0 ≤ φ ξ)
    (hφ_anti : AntitoneOn φ (Ici ξ₀))
    (hφ_loc : ∀ a b : ℝ, 0 ≤ a →
      IntegrableOn (fun t : ℝ ↦ Real.exp ((1 + ϑ₀) * t) * φ t) (Ioc a b))
    (hS_diff : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      S b - S a = ∫ t in Ioc a b, Real.exp ((1 + ϑ₀) * t) * φ t)
    (hcum : Tendsto (fun ξ : ℝ ↦ S ξ / (ξ ^ l * Real.exp ξ)) atTop (𝓝 c))
    (hB : B < c) :
    ∀ᶠ ξ in atTop, B < φ ξ / (ξ ^ l * Real.exp (-ϑ₀ * ξ)) := by
  by_cases hB0 : B < 0
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ
    exact lt_of_lt_of_le hB0 (div_nonneg (hφ_nonneg ξ hξ)
      (mul_nonneg (Real.rpow_pos_of_pos hξ l).le (Real.exp_pos _).le))
  · have hslope_pos : Tendsto
        (fun h : ℝ ↦ c * ((Real.exp h - 1) / (h * Real.exp ((1 + ϑ₀) * h)))) (𝓝[>] 0) (𝓝 c) := by
      have hd1 : Tendsto (fun h : ℝ ↦ (Real.exp h - 1) / h) (𝓝[>] 0) (𝓝 1) := by
        simpa only [Real.exp_zero, zero_add, smul_eq_mul, inv_mul_eq_div] using
          (Real.hasDerivAt_exp 0).tendsto_slope_zero_right
      have hd2 : Tendsto (fun h : ℝ ↦ (Real.exp ((1 + ϑ₀) * h))⁻¹) (𝓝[>] 0) (𝓝 1) := by
        have hc : Continuous (fun h : ℝ ↦ (Real.exp ((1 + ϑ₀) * h))⁻¹) :=
          Continuous.inv₀ (by fun_prop) fun _ ↦ (Real.exp_pos _).ne'
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      simpa only [mul_one] using ((hd1.mul hd2).const_mul c).congr fun h ↦ by ring
    obtain ⟨h, hh_gt, hh_pos⟩ :=
      ((hslope_pos.eventually (lt_mem_nhds hB)).and self_mem_nhdsWithin).exists
    have hh_pos : 0 < h := hh_pos
    set mid := (B + c * ((Real.exp h - 1) / (h * Real.exp ((1 + ϑ₀) * h)))) / 2
    have hB_mid : B < mid := by dsimp only [mid]; linarith
    have hmid_lt : mid < c * ((Real.exp h - 1) / (h * Real.exp ((1 + ϑ₀) * h))) := by
      dsimp only [mid]; linarith
    have hdiff_lim := tendsto_sub_div_rpow_mul_exp hcum h
    have hden_pos : 0 < h * Real.exp ((1 + ϑ₀) * h) := by positivity
    have hdiv_lim : Tendsto (fun ξ : ℝ ↦
        (S (ξ + h) - S ξ) / (ξ ^ l * Real.exp ξ) / (h * Real.exp ((1 + ϑ₀) * h))) atTop
        (𝓝 (c * ((Real.exp h - 1) / (h * Real.exp ((1 + ϑ₀) * h))))) := by
      simpa only [mul_div_assoc] using hdiff_lim.div_const (h * Real.exp ((1 + ϑ₀) * h))
    filter_upwards [eventually_ge_atTop (max ξ₀ 1),
      hdiv_lim.eventually (lt_mem_nhds hmid_lt)] with ξ hξ_ge hξ_lim
    have hξ_pos : 0 < ξ := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hξ_ge)
    have hξ_ξ₀ : ξ₀ ≤ ξ := (le_max_left _ _).trans hξ_ge
    have hup_S : S (ξ + h) - S ξ ≤ h * Real.exp ((1 + ϑ₀) * (ξ + h)) * φ ξ := by
      rw [hS_diff ξ (ξ + h) hξ_pos.le (by linarith)]
      have hbd : ∀ t ∈ Ioc ξ (ξ + h),
          Real.exp ((1 + ϑ₀) * t) * φ t ≤ Real.exp ((1 + ϑ₀) * (ξ + h)) * φ ξ := fun t ht ↦ by
        have hφt : φ t ≤ φ ξ := hφ_anti (mem_Ici.mpr hξ_ξ₀)
          (mem_Ici.mpr (hξ_ξ₀.trans ht.1.le)) ht.1.le
        have hexpt : Real.exp ((1 + ϑ₀) * t) ≤ Real.exp ((1 + ϑ₀) * (ξ + h)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))
        exact mul_le_mul hexpt hφt (hφ_nonneg t (lt_trans hξ_pos ht.1)) (Real.exp_pos _).le
      have hmono := setIntegral_mono_on (hφ_loc ξ (ξ + h) hξ_pos.le)
        (integrableOn_const (μ := volume) (hs := by simp)) measurableSet_Ioc hbd
      rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), add_sub_cancel_left,
        smul_eq_mul] at hmono
      exact hmono.trans_eq (by ring)
    have hquot_le : (S (ξ + h) - S ξ) / (ξ ^ l * Real.exp ξ) / (h * Real.exp ((1 + ϑ₀) * h)) ≤
        φ ξ / (ξ ^ l * Real.exp (-ϑ₀ * ξ)) := by
      refine (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right hup_S
          (mul_nonneg (Real.rpow_pos_of_pos hξ_pos l).le (Real.exp_pos _).le))
        hden_pos.le).trans_eq ?_
      rw [show (1 + ϑ₀) * (ξ + h) = ξ + ϑ₀ * ξ + (1 + ϑ₀) * h by ring,
        Real.exp_add, Real.exp_add, neg_mul, Real.exp_neg]
      field_simp [hh_pos.ne', (Real.rpow_pos_of_pos hξ_pos l).ne', (Real.exp_pos ξ).ne',
        (Real.exp_pos (ϑ₀ * ξ)).ne', (Real.exp_pos ((1 + ϑ₀) * h)).ne']
    exact lt_trans hB_mid (lt_of_lt_of_le hξ_lim hquot_le)

private lemma eventually_lt_carr_chmaj_of_cumulative {φ S : ℝ → ℝ} {l ϑ₀ ξ₀ c B : ℝ}
    (hϑ₀ : 0 < ϑ₀) (hφ_nonneg : ∀ ξ ∈ Ioi (0 : ℝ), 0 ≤ φ ξ)
    (hφ_anti : AntitoneOn φ (Ici ξ₀))
    (hφ_loc : ∀ a b : ℝ, 0 ≤ a →
      IntegrableOn (fun t : ℝ ↦ Real.exp ((1 + ϑ₀) * t) * φ t) (Ioc a b))
    (hS_diff : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      S b - S a = ∫ t in Ioc a b, Real.exp ((1 + ϑ₀) * t) * φ t)
    (hcum : Tendsto (fun ξ : ℝ ↦ S ξ / (ξ ^ l * Real.exp ξ)) atTop (𝓝 c))
    (hB : c < B) :
    ∀ᶠ ξ in atTop, φ ξ / (ξ ^ l * Real.exp (-ϑ₀ * ξ)) < B := by
  have hslope_neg : Tendsto (fun h : ℝ ↦ c * ((1 - Real.exp (-h)) /
      (h * Real.exp (-(1 + ϑ₀) * h)))) (𝓝[>] 0) (𝓝 c) := by
    have hd1 : Tendsto (fun h : ℝ ↦ (1 - Real.exp (-h)) / h) (𝓝[>] 0) (𝓝 1) := by
      have hderiv : HasDerivAt (-fun x : ℝ ↦ Real.exp (-x)) 1 0 := by
        simpa using ((hasDerivAt_neg (0 : ℝ)).exp).neg
      refine hderiv.tendsto_slope_zero_right.congr fun x ↦ ?_
      dsimp only [smul_eq_mul, Pi.neg_apply]
      rw [neg_zero, Real.exp_zero, zero_add]; ring
    have hd2 : Tendsto (fun h : ℝ ↦ (Real.exp (-(1 + ϑ₀) * h))⁻¹) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun h : ℝ ↦ (Real.exp (-(1 + ϑ₀) * h))⁻¹) :=
        Continuous.inv₀ (by fun_prop) fun _ ↦ (Real.exp_pos _).ne'
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [mul_one] using ((hd1.mul hd2).const_mul c).congr fun h ↦ by ring
  obtain ⟨h, hh_lt, hh_pos⟩ :=
    ((hslope_neg.eventually (gt_mem_nhds hB)).and self_mem_nhdsWithin).exists
  have hh_pos : 0 < h := hh_pos
  set mid := (B + c * ((1 - Real.exp (-h)) / (h * Real.exp (-(1 + ϑ₀) * h)))) / 2
  have hgt_mid : c * ((1 - Real.exp (-h)) / (h * Real.exp (-(1 + ϑ₀) * h))) < mid := by
    dsimp only [mid]; linarith
  have hmid_B : mid < B := by dsimp only [mid]; linarith
  have hdiff_lim : Tendsto (fun ξ : ℝ ↦
      (S ξ - S (ξ - h)) / (ξ ^ l * Real.exp ξ)) atTop (𝓝 (c * (1 - Real.exp (-h)))) := by
    have hneg := (tendsto_sub_div_rpow_mul_exp hcum (-h)).neg
    have hlim_val : -(c * (Real.exp (-h) - 1)) = c * (1 - Real.exp (-h)) := by ring
    rw [hlim_val] at hneg
    exact hneg.congr fun ξ ↦ by rw [← sub_eq_add_neg ξ h]; ring
  have hden_pos : 0 < h * Real.exp (-(1 + ϑ₀) * h) := by positivity
  have hdiv_lim : Tendsto (fun ξ : ℝ ↦
      (S ξ - S (ξ - h)) / (ξ ^ l * Real.exp ξ) / (h * Real.exp (-(1 + ϑ₀) * h))) atTop
      (𝓝 (c * ((1 - Real.exp (-h)) / (h * Real.exp (-(1 + ϑ₀) * h))))) := by
    simpa only [mul_div_assoc] using hdiff_lim.div_const (h * Real.exp (-(1 + ϑ₀) * h))
  filter_upwards [eventually_ge_atTop (max ξ₀ 0 + h + 1),
    hdiv_lim.eventually (gt_mem_nhds hgt_mid)] with ξ hξ_ge hξ_lim
  have hξh_pos : 0 < ξ - h := by linarith [le_max_right ξ₀ 0]
  have hξ_pos : 0 < ξ := by linarith
  have hξh_ξ₀ : ξ₀ ≤ ξ - h := by linarith [le_max_left ξ₀ 0]
  have hlow_S : h * Real.exp ((1 + ϑ₀) * (ξ - h)) * φ ξ ≤ S ξ - S (ξ - h) := by
    rw [hS_diff (ξ - h) ξ hξh_pos.le (by linarith)]
    have hbd : ∀ t ∈ Ioc (ξ - h) ξ,
        Real.exp ((1 + ϑ₀) * (ξ - h)) * φ ξ ≤ Real.exp ((1 + ϑ₀) * t) * φ t := fun t ht ↦ by
      have hφt : φ ξ ≤ φ t := hφ_anti (mem_Ici.mpr (hξh_ξ₀.trans ht.1.le))
        (mem_Ici.mpr (hξh_ξ₀.trans (by linarith))) ht.2
      have hexpt : Real.exp ((1 + ϑ₀) * (ξ - h)) ≤ Real.exp ((1 + ϑ₀) * t) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.1.le (by positivity))
      exact mul_le_mul hexpt hφt (hφ_nonneg ξ hξ_pos) (Real.exp_pos _).le
    have hmono := setIntegral_mono_on (integrableOn_const (μ := volume) (hs := by simp))
      (hφ_loc (ξ - h) ξ hξh_pos.le) measurableSet_Ioc hbd
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), sub_sub_cancel,
      smul_eq_mul] at hmono
    exact (le_of_eq (by ring)).trans hmono
  have hquot_ge : φ ξ / (ξ ^ l * Real.exp (-ϑ₀ * ξ)) ≤
      (S ξ - S (ξ - h)) / (ξ ^ l * Real.exp ξ) / (h * Real.exp (-(1 + ϑ₀) * h)) := by
    have h1 := div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right hlow_S
        (mul_nonneg (Real.rpow_pos_of_pos hξ_pos l).le (Real.exp_pos ξ).le))
      hden_pos.le
    refine (le_of_eq ?_).trans h1
    rw [show (1 + ϑ₀) * (ξ - h) = ξ + ϑ₀ * ξ + -(1 + ϑ₀) * h by ring,
      Real.exp_add, Real.exp_add, neg_mul, Real.exp_neg]
    field_simp [hh_pos.ne', (Real.rpow_pos_of_pos hξ_pos l).ne', (Real.exp_pos ξ).ne',
      (Real.exp_pos (ϑ₀ * ξ)).ne', (Real.exp_pos (-(1 + ϑ₀) * h)).ne']
  exact lt_trans (lt_of_le_of_lt hquot_ge hξ_lim) hmid_B

/-- **Carr–Chmaj Pointwise Laplace Tauberian Theorem** (eventually non-increasing version): let
$\varphi : \mathbb{R} \to \mathbb{R}$ be non-negative on $(0, \infty)$ and non-increasing on
$[\xi_0, \infty)$ for some $\xi_0 \in \mathbb{R}$, and let $l > -1$, $\vartheta_0 > 0$, and
$\delta > 0$. If $\int_0^\infty \varphi(\xi) \mathrm{e}^{-\lambda \xi}\,\mathrm{d}\xi =
\mathcal{H}(\lambda) / (\vartheta_0 + \lambda)^{l + 1}$ on
$-\vartheta_0 < \mathrm{Re}\,\lambda < -\vartheta_0 + \delta$ with $\mathcal{H}$ analytic on a
neighborhood of $\{-\vartheta_0 \le \mathrm{Re}\,\lambda < -\vartheta_0 + \delta\}$, then
$\lim_{\xi \to +\infty} \frac{\varphi(\xi)}{\xi^l \mathrm{e}^{-\vartheta_0 \xi}} =
  \frac{\mathrm{Re}\,\mathcal{H}(-\vartheta_0)}{\Gamma(l + 1)}.$ -/
theorem carr_chmaj_tauberian_eventually_antitone {φ : ℝ → ℝ} {l ϑ₀ δ ξ₀ : ℝ} {ℋ : ℂ → ℂ}
    (hl : -1 < l) (hϑ₀ : 0 < ϑ₀) (hδ : 0 < δ)
    (hφ_nonneg : ∀ ξ ∈ Ioi (0 : ℝ), 0 ≤ φ ξ)
    (hφ_anti : AntitoneOn φ (Ici ξ₀))
    (hφ_int : ∀ σ ∈ Ioo (-ϑ₀) (-ϑ₀ + δ),
      IntegrableOn (fun ξ : ℝ ↦ Real.exp (-σ * ξ) * φ ξ) (Ioi 0))
    (hℋ_anal : AnalyticOnNhd ℂ ℋ {z : ℂ | -ϑ₀ ≤ z.re ∧ z.re < -ϑ₀ + δ})
    (hℋ_eq : ∀ z : ℂ, -ϑ₀ < z.re → z.re < -ϑ₀ + δ →
      (∫ ξ : ℝ in Ioi 0, (φ ξ : ℂ) * Complex.exp (-z * ξ)) =
        ℋ z / ((ϑ₀ : ℂ) + z) ^ ((l + 1 : ℝ) : ℂ)) :
    Tendsto (fun ξ : ℝ ↦ φ ξ / (ξ ^ l * Real.exp (-ϑ₀ * ξ))) atTop
      (𝓝 ((ℋ (-ϑ₀)).re / Real.Gamma (l + 1))) := by
  have hcum := tendsto_weighted_integral_of_laplace_algebraic_singularity
    hl hδ hφ_nonneg hφ_int hℋ_anal hℋ_eq
  let S : ℝ → ℝ := fun x ↦ ∫ t in Ioc 0 x, Real.exp ((1 + ϑ₀) * t) * φ t
  let σ₀ : ℝ := -ϑ₀ + δ / 2
  have hσ₀ : σ₀ ∈ Ioo (-ϑ₀) (-ϑ₀ + δ) := ⟨by dsimp [σ₀]; linarith, by dsimp [σ₀]; linarith⟩
  have hφ_loc : ∀ a b : ℝ, 0 ≤ a →
      IntegrableOn (fun t : ℝ ↦ Real.exp ((1 + ϑ₀) * t) * φ t) (Ioc a b) := fun a b ha ↦
    integrableOn_exp_mul_Ioc_of_integrableOn_Ioi hφ_nonneg (hφ_int σ₀ hσ₀) (1 + ϑ₀) ha
  have hS_diff : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      S b - S a = ∫ t in Ioc a b, Real.exp ((1 + ϑ₀) * t) * φ t := fun a b ha hab ↦ by
    dsimp only [S]
    rw [(Ioc_union_Ioc_eq_Ioc ha hab).symm,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hφ_loc 0 a le_rfl) (hφ_loc a b ha)]
    ring
  exact tendsto_order.mpr
    ⟨fun B hB ↦ eventually_gt_carr_chmaj_of_cumulative hϑ₀ hφ_nonneg hφ_anti hφ_loc hS_diff hcum hB,
      fun B hB ↦
        eventually_lt_carr_chmaj_of_cumulative hϑ₀ hφ_nonneg hφ_anti hφ_loc hS_diff hcum hB⟩

/-- **Carr–Chmaj Pointwise Laplace Tauberian Theorem** (exponentially damped eventually
non-increasing version): if $\varphi \ge 0$ on $(0, \infty)$ and $\xi \mapsto \mathrm{e}^{-p \xi}
\varphi(\xi)$ is non-increasing on $[\xi_0, \infty)$ for some $p \in \mathbb{R}$ with
$\vartheta_0 + p > 0$, then under the strip Laplace representation at $-\vartheta_0$ one has
$\lim_{\xi \to +\infty} \frac{\varphi(\xi)}{\xi^l \mathrm{e}^{-\vartheta_0 \xi}} =
  \frac{\mathrm{Re}\,\mathcal{H}(-\vartheta_0)}{\Gamma(l + 1)}.$ -/
theorem carr_chmaj_tauberian_exp_mul_antitoneOn {φ : ℝ → ℝ} {l ϑ₀ p δ ξ₀ : ℝ} {ℋ : ℂ → ℂ}
    (hl : -1 < l) (hp : 0 < ϑ₀ + p) (hδ : 0 < δ)
    (hφ_nonneg : ∀ ξ ∈ Ioi (0 : ℝ), 0 ≤ φ ξ)
    (hφ_anti : AntitoneOn (fun ξ : ℝ ↦ Real.exp (-p * ξ) * φ ξ) (Ici ξ₀))
    (hφ_int : ∀ σ ∈ Ioo (-ϑ₀) (-ϑ₀ + δ),
      IntegrableOn (fun ξ : ℝ ↦ Real.exp (-σ * ξ) * φ ξ) (Ioi 0))
    (hℋ_anal : AnalyticOnNhd ℂ ℋ {z : ℂ | -ϑ₀ ≤ z.re ∧ z.re < -ϑ₀ + δ})
    (hℋ_eq : ∀ z : ℂ, -ϑ₀ < z.re → z.re < -ϑ₀ + δ →
      (∫ ξ : ℝ in Ioi 0, (φ ξ : ℂ) * Complex.exp (-z * ξ)) =
        ℋ z / ((ϑ₀ : ℂ) + z) ^ ((l + 1 : ℝ) : ℂ)) :
    Tendsto (fun ξ : ℝ ↦ φ ξ / (ξ ^ l * Real.exp (-ϑ₀ * ξ))) atTop
      (𝓝 ((ℋ (-ϑ₀)).re / Real.Gamma (l + 1))) := by
  let ϕ : ℝ → ℝ := fun ξ ↦ Real.exp (-p * ξ) * φ ξ
  let ℋ₁ : ℂ → ℂ := fun z ↦ ℋ (z + p)
  have hϕ_int : ∀ σ ∈ Ioo (-(ϑ₀ + p)) (-(ϑ₀ + p) + δ),
      IntegrableOn (fun ξ : ℝ ↦ Real.exp (-σ * ξ) * ϕ ξ) (Ioi 0) := by
    intro σ hσ
    refine (hφ_int (σ + p) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩).congr_fun
      (fun ξ _ ↦ ?_) measurableSet_Ioi
    dsimp only [ϕ]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hℋ₁_anal : AnalyticOnNhd ℂ ℋ₁ {z : ℂ | -(ϑ₀ + p) ≤ z.re ∧ z.re < -(ϑ₀ + p) + δ} :=
    fun z hz ↦ by
      have hshift : AnalyticAt ℂ (fun w : ℂ ↦ w + p) z := analyticAt_id.add analyticAt_const
      change AnalyticAt ℂ (ℋ ∘ fun w : ℂ ↦ w + p) z
      exact (hℋ_anal _ ⟨by simp; linarith [hz.1], by simp; linarith [hz.2]⟩).comp hshift
  have hℋ₁_eq : ∀ z : ℂ, -(ϑ₀ + p) < z.re → z.re < -(ϑ₀ + p) + δ →
      (∫ ξ : ℝ in Ioi 0, (ϕ ξ : ℂ) * Complex.exp (-z * ξ)) =
        ℋ₁ z / ((ϑ₀ + p : ℝ) + z) ^ ((l + 1 : ℝ) : ℂ) := by
    intro z hz1 hz2
    have hlap : (∫ ξ : ℝ in Ioi 0, (ϕ ξ : ℂ) * Complex.exp (-z * ξ)) =
        ∫ ξ : ℝ in Ioi 0, (φ ξ : ℂ) * Complex.exp (-(z + p) * ξ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ ?_
      dsimp only [ϕ]
      rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_comm _ (φ ξ : ℂ), mul_assoc,
        ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hlap, hℋ_eq (z + p) (by simp; linarith) (by simp; linarith)]
    dsimp only [ℋ₁]; congr 2; push_cast; ring
  have hlim := carr_chmaj_tauberian_eventually_antitone hl hp hδ
    (fun ξ hξ ↦ mul_nonneg (Real.exp_pos _).le (hφ_nonneg ξ hξ))
    hφ_anti hϕ_int hℋ₁_anal hℋ₁_eq
  have hval : ℋ₁ (-(ϑ₀ + p : ℝ)) = ℋ (-ϑ₀) := by dsimp only [ℋ₁]; congr 1; push_cast; ring
  rw [hval] at hlim
  refine hlim.congr fun ξ ↦ ?_
  have hexp : Real.exp (-(ϑ₀ + p) * ξ) = Real.exp (-p * ξ) * Real.exp (-ϑ₀ * ξ) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; field_simp [(Real.exp_pos (-p * ξ)).ne']

/-- **Carr–Chmaj Pointwise Laplace Tauberian Theorem**: let $\varphi : \mathbb{R} \to \mathbb{R}$
be non-negative and non-increasing on $(0, \infty)$, and let $l > -1$ and $\vartheta_0 > 0$. If
$x \mapsto \mathrm{e}^{-\sigma x} \varphi(x)$ is integrable on $(0, \infty)$ for all $\sigma \in
(-\vartheta_0, 0)$ and $\int_0^\infty \varphi(\xi) \mathrm{e}^{-\lambda \xi}\,\mathrm{d}\xi =
\mathcal{H}(\lambda) / (\vartheta_0 + \lambda)^{l + 1}$ on $-\vartheta_0 < \mathrm{Re}\,\lambda < 0$
with $\mathcal{H}$ analytic on a neighborhood of $\{-\vartheta_0 \le \mathrm{Re}\,\lambda < 0\}$,
then $\lim_{\xi \to +\infty} \frac{\varphi(\xi)}{\xi^l \mathrm{e}^{-\vartheta_0 \xi}} =
  \frac{\mathrm{Re}\,\mathcal{H}(-\vartheta_0)}{\Gamma(l + 1)}.$ -/
theorem carr_chmaj_tauberian {φ : ℝ → ℝ} {l ϑ₀ : ℝ} {ℋ : ℂ → ℂ}
    (hl : -1 < l) (hϑ₀ : 0 < ϑ₀)
    (hφ_nonneg : ∀ ξ ∈ Ioi (0 : ℝ), 0 ≤ φ ξ)
    (hφ_anti : AntitoneOn φ (Ioi 0))
    (hφ_int : ∀ σ ∈ Ioo (-ϑ₀) 0,
      IntegrableOn (fun ξ : ℝ ↦ Real.exp (-σ * ξ) * φ ξ) (Ioi 0))
    (hℋ_anal : AnalyticOnNhd ℂ ℋ {z : ℂ | -ϑ₀ ≤ z.re ∧ z.re < 0})
    (hℋ_eq : ∀ z : ℂ, -ϑ₀ < z.re → z.re < 0 →
      (∫ ξ : ℝ in Ioi 0, (φ ξ : ℂ) * Complex.exp (-z * ξ)) =
        ℋ z / ((ϑ₀ : ℂ) + z) ^ ((l + 1 : ℝ) : ℂ)) :
    Tendsto (fun ξ : ℝ ↦ φ ξ / (ξ ^ l * Real.exp (-ϑ₀ * ξ))) atTop
      (𝓝 ((ℋ (-ϑ₀)).re / Real.Gamma (l + 1))) :=
  carr_chmaj_tauberian_eventually_antitone (ξ₀ := 1) (δ := ϑ₀) hl hϑ₀ hϑ₀ hφ_nonneg
    (hφ_anti.mono fun _ hξ ↦ lt_of_lt_of_le zero_lt_one (mem_Ici.mp hξ))
    (by simpa only [neg_add_cancel] using hφ_int)
    (by simpa only [neg_add_cancel] using hℋ_anal)
    (fun z hz1 hz2 ↦ hℋ_eq z hz1 (by linarith))

/-- **Carr–Chmaj Pointwise Laplace Tauberian Theorem** (complex-valued limit): let
$\varphi : \mathbb{R} \to \mathbb{R}$ be non-negative and non-increasing on $(0, \infty)$, and let
$l > -1$ and $\vartheta_0 > 0$. If $x \mapsto \mathrm{e}^{-\sigma x} \varphi(x)$ is integrable on
$(0, \infty)$ for all $\sigma \in (-\vartheta_0, 0)$ and
$\int_0^\infty \varphi(\xi) \mathrm{e}^{-\lambda \xi}\,\mathrm{d}\xi = \mathcal{H}(\lambda) /
(\vartheta_0 + \lambda)^{l + 1}$ on $-\vartheta_0 < \mathrm{Re}\,\lambda < 0$ with $\mathcal{H}$
analytic on a neighborhood of $\{-\vartheta_0 \le \mathrm{Re}\,\lambda < 0\}$, then
$\lim_{\xi \to +\infty} \frac{\varphi(\xi)}{\xi^l \mathrm{e}^{-\vartheta_0 \xi}} =
  \frac{\mathcal{H}(-\vartheta_0)}{\Gamma(l + 1)}$ in $\mathbb{C}$. -/
theorem carr_chmaj_tauberian_complex {φ : ℝ → ℝ} {l ϑ₀ : ℝ} {ℋ : ℂ → ℂ}
    (hl : -1 < l) (hϑ₀ : 0 < ϑ₀)
    (hφ_nonneg : ∀ ξ ∈ Ioi (0 : ℝ), 0 ≤ φ ξ)
    (hφ_anti : AntitoneOn φ (Ioi 0))
    (hφ_int : ∀ σ ∈ Ioo (-ϑ₀) 0,
      IntegrableOn (fun ξ : ℝ ↦ Real.exp (-σ * ξ) * φ ξ) (Ioi 0))
    (hℋ_anal : AnalyticOnNhd ℂ ℋ {z : ℂ | -ϑ₀ ≤ z.re ∧ z.re < 0})
    (hℋ_eq : ∀ z : ℂ, -ϑ₀ < z.re → z.re < 0 →
      (∫ ξ : ℝ in Ioi 0, (φ ξ : ℂ) * Complex.exp (-z * ξ)) =
        ℋ z / ((ϑ₀ : ℂ) + z) ^ ((l + 1 : ℝ) : ℂ)) :
    Tendsto (fun ξ : ℝ ↦ ((φ ξ / (ξ ^ l * Real.exp (-ϑ₀ * ξ)) : ℝ) : ℂ)) atTop
      (𝓝 (ℋ (-ϑ₀) / Complex.Gamma ((l + 1 : ℝ) : ℂ))) := by
  have him0 := im_eq_zero_of_shifted_laplace_algebraic_singularity (δ := ϑ₀) hϑ₀
    (by simpa only [neg_add_cancel] using hφ_int)
    (by simpa only [neg_add_cancel] using hℋ_anal)
    (fun z hz1 hz2 ↦ hℋ_eq z hz1 (by linarith))
  have hlim := carr_chmaj_tauberian hl hϑ₀ hφ_nonneg hφ_anti hφ_int hℋ_anal hℋ_eq
  have hrhs : (((ℋ (-ϑ₀)).re / Real.Gamma (l + 1) : ℝ) : ℂ) =
      ℋ (-ϑ₀) / Complex.Gamma ((l + 1 : ℝ) : ℂ) := by
    have hℋ_real : ((ℋ (-ϑ₀)).re : ℂ) = ℋ (-ϑ₀) := by apply Complex.ext <;> simp [him0]
    rw [Complex.ofReal_div, hℋ_real, Complex.Gamma_ofReal]
  rw [← hrhs]
  exact (Complex.continuous_ofReal.tendsto _).comp hlim

/-- Concrete exponential witness: for $\varphi(\xi) = \mathrm{e}^{-\xi}$ on $(0, \infty)$ with
$l = 0$, $\vartheta_0 = 1$, and $\mathcal{H}(\lambda) = 1$, the normalized ratio
$\frac{\mathrm{e}^{-\xi}}{\xi^0 \mathrm{e}^{-\xi}}$ converges to $\frac{1}{\Gamma(0 + 1)}$ as
$\xi \to +\infty$. -/
theorem carr_chmaj_tauberian_exp_witness :
    Tendsto (fun ξ : ℝ ↦ Real.exp (-ξ) / (ξ ^ (0 : ℝ) * Real.exp (-1 * ξ))) atTop
      (𝓝 (1 / Real.Gamma (0 + 1))) := by
  refine carr_chmaj_tauberian (φ := fun ξ ↦ Real.exp (-ξ)) (l := 0) (ϑ₀ := 1)
    (ℋ := fun _ ↦ 1) (by norm_num) one_pos (fun _ _ ↦ (Real.exp_pos _).le)
    (fun _ _ _ _ hxy ↦ Real.exp_le_exp.mpr (neg_le_neg hxy)) ?_
    (fun _ _ ↦ analyticAt_const) ?_
  · intro σ hσ
    have hpos : 0 < 1 + σ := by linarith [hσ.1]
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hpos) 0).congr_fun
      (fun ξ _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [← Real.exp_add]; congr 1; ring
  · intro z hz1 _
    have hre : (-((1 : ℂ) + z)).re < 0 := by simp; linarith
    have hc := integral_exp_mul_complex_Ioi hre 0
    have hlhs : (∫ ξ : ℝ in Ioi 0, ((Real.exp (-ξ) : ℝ) : ℂ) * Complex.exp (-z * ξ)) =
        ∫ ξ : ℝ in Ioi 0, Complex.exp (-((1 : ℂ) + z) * ξ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ ?_
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    have h1z : (1 : ℂ) + z ≠ 0 := fun h0 ↦ by
      have hre0 := congr_arg Complex.re h0; simp at hre0; linarith
    rw [hlhs, hc]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, zero_add, Complex.ofReal_one,
      Complex.cpow_one]
    field_simp [h1z]

end LaplaceTransform

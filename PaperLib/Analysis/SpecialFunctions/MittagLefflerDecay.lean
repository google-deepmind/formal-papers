module

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Probability.JumpDirichletHeatKernel.StableSubordinator
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.LaplaceTransform.Quadrant.Defs
import PaperLib.Probability.Distributions.MittagLeffler
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Beta-Integral Convolution, Strict Positivity, and Antitonicity for Mittag-Leffler Functions

Develops the Beta-integral parameter-shift identity, the stable-subordinator Laplace-mixture
representation, negative-axis strict positivity, and monotonicity/antitonicity for the real
two-parameter Mittag-Leffler function $E_{\alpha, \beta}$:

1. **Beta-integral convolution identity**: for $0 < \alpha < \beta$ and all $x \in \mathbb{R}$,
   $$E_{\alpha, \beta}(x) = \frac{1}{\Gamma(\beta - \alpha)} \int_0^1 (1 - s)^{\beta - \alpha - 1}
   s^{\alpha - 1} E_{\alpha, \alpha}(x s^\alpha)\,ds.$$
2. **Stable-subordinator Laplace mixture**: for $0 < \alpha < 1$ and $\xi > 0$,
   $$E_{\alpha, \alpha}(-\xi) = \int_0^\infty e^{-\xi u}\,\eta_{2\alpha}(u, 1)\,du,$$
   where $\eta_{2\alpha}$ is the one-sided $\alpha$-stable subordinator density
   `ProbabilityTheory.stableSubDensity`.
3. **Negative-axis strict positivity and antitonicity**: for all $0 < \alpha \le 1$ and
   $\beta \ge \alpha$, $E_{\alpha, \beta}(-\xi) > 0$ and $\xi \mapsto E_{\alpha, \beta}(-\xi)$ is
   antitone on $[0, \infty)$ (equivalently $x \mapsto E_{\alpha, \beta}(x)$ is monotone on
   $(-\infty, 0]$), yielding $E_{\alpha, \beta}(-\xi) \le \Gamma(\beta)^{-1}$ and
   $|E_{\alpha, \alpha}(-\xi)| \le \Gamma(\alpha)^{-1} \le 1$.

## Main declarations

* `Real.mittagLeffler_eq_integral_beta`: Beta-integral convolution formula expressing
  $E_{\alpha, \beta}$ from $E_{\alpha, \alpha}$ for $0 < \alpha < \beta$.
* `Real.mittagLeffler_self_neg_eq_integral_stableSubDensity`: Laplace-mixture representation of
  $E_{\alpha, \alpha}(-\xi)$ against `ProbabilityTheory.stableSubDensity` for $0 < \alpha < 1$
  and $\xi > 0$.
* `Real.mittagLeffler_neg_pos`, `Real.antitoneOn_mittagLeffler_neg`,
  `Real.monotoneOn_mittagLeffler_Iic`, `Real.mittagLeffler_neg_le_inv_Gamma`,
  `Real.abs_mittagLeffler_self_neg_le_inv_Gamma`, `Real.abs_mittagLeffler_self_neg_le_one`:
  strict positivity, monotonicity on $(-\infty, 0]$, and sharp origin upper bounds for
  $0 < \alpha \le 1$ and $\beta \ge \alpha$.
* `Real.mittagLeffler_one_one_neg_pos`, `Real.antitoneOn_mittagLeffler_one_one_neg`,
  `Real.not_antitoneOn_mittagLeffler_one_one_Ici`: concrete positive and sharpness witnesses at
  $\alpha = \beta = 1$.

## References

* Kishor D. Kucche, Sagar T. Sutar, *Analysis of Nonlinear Fractional Differential Equations
  Involving Atangana-Baleanu-Caputo Derivative*, arXiv:2007.09132 (2020) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Interval NNReal Real Topology

namespace Real

/-! ### Shared Elementary Helpers -/

private lemma integrableOn_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(a * u))) (Ioi 0) := by
  rw [← integrable_indicator_iff measurableSet_Ioi]
  refine (((integrable_indicator_iff measurableSet_Ioi).mpr
    (integrableOn_exp_neg_Ioi 0)).comp_mul_left' ha.ne').congr (ae_of_all _ fun u ↦ ?_)
  by_cases hu : 0 < u
  · simp [hu, mul_pos ha hu]
  · have hau : ¬ 0 < a * u := fun h ↦ hu ((mul_pos_iff_of_pos_left ha).mp h)
    simp [hu, hau]

private lemma integral_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-(a * u)) = a⁻¹ := by
  have h := MeasureTheory.integral_comp_mul_left_Ioi (fun x : ℝ ↦ Real.exp (-x)) 0 ha
  simpa only [mul_zero, smul_eq_mul, integral_exp_neg_Ioi_zero, mul_one] using h

private lemma eq_of_continuousOn_Ioi_of_ae_eq {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0))
    (hae : f =ᵐ[volume.restrict (Ioi (0 : ℝ))] g) {t : ℝ} (ht : 0 < t) :
    f t = g t := by
  by_contra hne
  have hopen : IsOpen (Ioi (0 : ℝ) ∩ {x : ℝ | f x ≠ g x}) := by
    have hsub : {x : ℝ | f x ≠ g x} = (fun x ↦ f x - g x) ⁻¹' {0}ᶜ := by ext x; simp [sub_eq_zero]
    rw [hsub]
    exact (hf.sub hg).isOpen_inter_preimage isOpen_Ioi isClosed_singleton.isOpen_compl
  have hpos : 0 < volume (Ioi (0 : ℝ) ∩ {x : ℝ | f x ≠ g x}) :=
    hopen.measure_pos volume ⟨t, ht, hne⟩
  have hnull : volume (Ioi (0 : ℝ) ∩ {x : ℝ | f x ≠ g x}) = 0 := by
    rw [inter_comm, ← Measure.restrict_apply' measurableSet_Ioi]; exact ae_iff.mp hae
  exact hpos.ne' hnull

/-! ### Part 1: Beta-Integral Convolution Identity -/

private lemma betaTerm_eq_on {α β x s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    (1 - s) ^ (β - α - 1) * s ^ (α - 1) * ((x * s ^ α) ^ n / Real.Gamma (α * n + α)) =
      (x ^ n / Real.Gamma (α * n + α)) *
        (s ^ ((α * n + α) - 1) * (1 - s) ^ ((β - α) - 1)) := by
  rw [mul_pow, ← Real.rpow_natCast (s ^ α), ← Real.rpow_mul hs.1.le]
  have hpow : s ^ (α - 1) * s ^ (α * (n : ℝ)) = s ^ ((α * (n : ℝ) + α) - 1) := by
    rw [← Real.rpow_add hs.1]; congr 1; ring
  linear_combination (x ^ n / Real.Gamma (α * n + α)) * (1 - s) ^ (β - α - 1) * hpow

private lemma integrableOn_betaTerm {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (x : ℝ) (n : ℕ) :
    IntegrableOn (fun s : ℝ ↦ (1 - s) ^ (β - α - 1) * s ^ (α - 1) *
      ((x * s ^ α) ^ n / Real.Gamma (α * n + α))) (Ioo 0 1) := by
  have hbase : IntegrableOn (fun s : ℝ ↦ s ^ ((α * n + α) - 1) * (1 - s) ^ ((β - α) - 1))
      (Ioo 0 1) :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by positivity, sub_pos.mpr hαβ⟩
  exact IntegrableOn.congr_fun (hbase.const_mul (x ^ n / Real.Gamma (α * n + α)))
    (fun s hs ↦ (betaTerm_eq_on hs n).symm) measurableSet_Ioo

private lemma integral_betaTerm {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (x : ℝ) (n : ℕ) :
    (∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (β - α - 1) * s ^ (α - 1) *
        ((x * s ^ α) ^ n / Real.Gamma (α * n + α))) =
      Real.Gamma (β - α) * (x ^ n / Real.Gamma (α * n + β)) := by
  have ha : 0 < α * (n : ℝ) + α := by positivity
  have hb : 0 < β - α := sub_pos.mpr hαβ
  rw [setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ betaTerm_eq_on hs n,
    integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    TauCeti.integral_rpow_mul_one_sub_rpow ha hb, ProbabilityTheory.beta,
    show α * (n : ℝ) + α + (β - α) = α * (n : ℝ) + β by ring]
  field_simp [(Real.Gamma_pos_of_pos ha).ne']

private lemma integrableOn_beta_mittagLeffler {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (x : ℝ) :
    IntegrableOn (fun s : ℝ ↦ (1 - s) ^ (β - α - 1) * s ^ (α - 1) *
      mittagLeffler α α (x * s ^ α)) (Ioo 0 1) := by
  have hbase : IntegrableOn (fun s : ℝ ↦ s ^ (α - 1) * (1 - s) ^ ((β - α) - 1)) (Ioo 0 1) :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hα, sub_pos.mpr hαβ⟩
  have hcont : ContinuousOn (fun s : ℝ ↦ mittagLeffler α α (x * s ^ α)) (Icc 0 1) :=
    (contDiff_mittagLeffler hα α).continuous.comp_continuousOn
      (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα.le))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ (1 - s) ^ (β - α - 1) * s ^ (α - 1) *
      mittagLeffler α α (x * s ^ α)) (volume.restrict (Ioo 0 1)) :=
    (((ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun s hs ↦ Or.inl (sub_ne_zero.mpr (mem_Ioo.mp hs).2.ne')).mul
      (ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (mem_Ioo.mp hs).1.ne')).mul
      (hcont.mono Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo
  refine (hbase.const_mul (max M 0)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _),
    Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
  calc (1 - s) ^ (β - α - 1) * s ^ (α - 1) * ‖mittagLeffler α α (x * s ^ α)‖
      ≤ (1 - s) ^ (β - α - 1) * s ^ (α - 1) * max M 0 :=
        mul_le_mul_of_nonneg_left ((hM s (Ioo_subset_Icc_self hs)).trans (le_max_left M 0))
          (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (Real.rpow_nonneg hs.1.le _))
    _ = max M 0 * (s ^ (α - 1) * (1 - s) ^ ((β - α) - 1)) := by ring

/-- Beta-integral convolution identity for the two-parameter Mittag-Leffler function: for
$0 < \alpha < \beta$ and all $x \in \mathbb{R}$,
$$E_{\alpha, \beta}(x) = \frac{1}{\Gamma(\beta - \alpha)} \int_0^1 (1 - s)^{\beta - \alpha - 1}
s^{\alpha - 1} E_{\alpha, \alpha}(x s^\alpha)\,ds.$$ -/
theorem mittagLeffler_eq_integral_beta {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (x : ℝ) :
    mittagLeffler α β x = (Real.Gamma (β - α))⁻¹ *
      ∫ s in (0 : ℝ)..1, (1 - s) ^ (β - α - 1) * s ^ (α - 1) *
        mittagLeffler α α (x * s ^ α) := by
  let F : ℕ → ℝ → ℝ := fun n s ↦
    (1 - s) ^ (β - α - 1) * s ^ (α - 1) * ((x * s ^ α) ^ n / Real.Gamma (α * n + α))
  have hsum_norm : Summable fun n : ℕ ↦ ∫ s in Ioo (0 : ℝ) 1, ‖F n s‖ := by
    refine ((hasSum_mittagLeffler hα β |x|).summable.mul_left (Real.Gamma (β - α))).congr
      fun n ↦ ?_
    rw [← integral_betaTerm hα hαβ |x| n]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _),
      abs_of_nonneg (Real.rpow_nonneg hs.1.le _), abs_of_nonneg (Real.rpow_nonneg hs.1.le _),
      abs_of_pos (Real.Gamma_pos_of_pos (by positivity))]
  have htsum := hasSum_integral_of_summable_integral_norm
    (fun n ↦ integrableOn_betaTerm hα hαβ x n) hsum_norm
  have hint_eq : (∫ s in Ioo (0 : ℝ) 1,
        (1 - s) ^ (β - α - 1) * s ^ (α - 1) * mittagLeffler α α (x * s ^ α)) =
      ∫ s in Ioo (0 : ℝ) 1, ∑' n : ℕ, F n s :=
    setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
      dsimp only [F]; rw [← (hasSum_mittagLeffler hα α (x * s ^ α)).tsum_eq, ← tsum_mul_left]
  have hsum_val : HasSum (fun n : ℕ ↦ ∫ s in Ioo (0 : ℝ) 1, F n s)
      (Real.Gamma (β - α) * mittagLeffler α β x) := by
    rw [funext (integral_betaTerm hα hαβ x)]
    exact (hasSum_mittagLeffler hα β x).mul_left (Real.Gamma (β - α))
  rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    ← setIntegral_congr_set Ioo_ae_eq_Ioc, hint_eq, htsum.unique hsum_val,
    inv_mul_cancel_left₀ (Real.Gamma_pos_of_pos (sub_pos.mpr hαβ)).ne']

/-! ### Part 2: Negative-Axis Strict Positivity and Antitonicity -/

private lemma lintegral_comp_mul_left_set {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    {c : ℝ} (hc : 0 < c) {S : Set ℝ} (hS : MeasurableSet S) :
    (∫⁻ s in (fun s : ℝ ↦ c * s) ⁻¹' S, f (c * s)) = ENNReal.ofReal c⁻¹ * ∫⁻ y in S, f y := by
  have hm : Measurable (fun s : ℝ ↦ c * s) := by fun_prop
  have hvol : Measure.map (fun s : ℝ ↦ c * s) volume = ENNReal.ofReal c⁻¹ • volume := by
    have h := Real.map_volume_mul_left hc.ne'; rwa [abs_of_pos (inv_pos.mpr hc)] at h
  have h1 := lintegral_map (μ := volume) (hf.indicator hS) hm
  rw [hvol, lintegral_smul_measure, smul_eq_mul, lintegral_indicator hS] at h1
  rw [h1, ← lintegral_indicator (hm hS)]
  rfl

private lemma stableSubDensity_scale {α u t : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hu : 0 < u) (ht : 0 < t) :
    ProbabilityTheory.stableSubDensity α u t =
      t⁻¹ * ProbabilityTheory.stableSubDensity α (u / t ^ (α / 2)) 1 := by
  set u' : ℝ := u / t ^ (α / 2)
  have hu' : 0 < u' := div_pos hu (Real.rpow_pos_of_pos ht _)
  have hcomp : (fun s : ℝ ↦ t * s) ∘ (fun s : ℝ ↦ u' ^ (2 / α) * s) =
      fun s : ℝ ↦ u ^ (2 / α) * s := by
    ext s; dsimp only [Function.comp_apply, u']
    rw [Real.div_rpow hu.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le,
      show α / 2 * (2 / α) = 1 by field_simp [hα0.ne'], Real.rpow_one]
    field_simp [ht.ne']
  have hm_t : Measurable (fun s : ℝ ↦ t * s) := by fun_prop
  have hm_u' : Measurable (fun s : ℝ ↦ u' ^ (2 / α) * s) := by fun_prop
  have hmap : (ProbabilityTheory.stableSubMeasure α u').map (fun s : ℝ ↦ t * s) =
      ProbabilityTheory.stableSubMeasure α u := by
    rw [← ProbabilityTheory.stableSubMeasure_map_scale hα0 hα2 hu',
      Measure.map_map hm_t hm_u', hcomp, ProbabilityTheory.stableSubMeasure_map_scale hα0 hα2 hu]
  have hm_div : Measurable (fun y : ℝ ↦
      ENNReal.ofReal (ProbabilityTheory.stableSubDensity α u' (y / t))) :=
    ((ProbabilityTheory.measurable_stableSubDensity α u').comp
      (measurable_id.div_const t)).ennreal_ofReal
  have heq_meas : volume.withDensity (fun y : ℝ ↦
        ENNReal.ofReal (t⁻¹ * ProbabilityTheory.stableSubDensity α u' (y / t))) =
      volume.withDensity (fun y : ℝ ↦
        ENNReal.ofReal (ProbabilityTheory.stableSubDensity α u y)) := by
    rw [← ProbabilityTheory.stableSubMeasure_eq_withDensity hα0 hα2 hu, ← hmap,
      ProbabilityTheory.stableSubMeasure_eq_withDensity hα0 hα2 hu']
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.map_apply hm_t hS, withDensity_apply _ (hm_t hS), withDensity_apply _ hS]
    have hchg := lintegral_comp_mul_left_set hm_div ht hS
    simp only [mul_div_cancel_left₀ _ ht.ne'] at hchg
    rw [hchg, ← lintegral_const_mul (ENNReal.ofReal t⁻¹) hm_div]
    exact (setLIntegral_congr_fun hS
      fun _ _ ↦ (ENNReal.ofReal_mul (inv_nonneg.mpr ht.le)).symm).symm
  have _ : IsProbabilityMeasure (ProbabilityTheory.stableSubMeasure α u) :=
    ProbabilityTheory.isProbabilityMeasure_stableSubMeasure hα0 hα2 u
  have _ : SigmaFinite (volume.withDensity (fun y : ℝ ↦
      ENNReal.ofReal (ProbabilityTheory.stableSubDensity α u y))) := by
    rw [← ProbabilityTheory.stableSubMeasure_eq_withDensity hα0 hα2 hu]; infer_instance
  have _ : SigmaFinite (volume.withDensity (fun y : ℝ ↦
      ENNReal.ofReal (t⁻¹ * ProbabilityTheory.stableSubDensity α u' (y / t)))) := by
    rw [heq_meas]; infer_instance
  have hm_scaled : Measurable (fun y : ℝ ↦
      ENNReal.ofReal (t⁻¹ * ProbabilityTheory.stableSubDensity α u' (y / t))) :=
    (measurable_const.mul ((ProbabilityTheory.measurable_stableSubDensity α u').comp
      (measurable_id.div_const t))).ennreal_ofReal
  have hrn1 := Measure.rnDeriv_withDensity volume hm_scaled
  have hrn2 := Measure.rnDeriv_withDensity volume
    (ProbabilityTheory.measurable_stableSubDensity α u).ennreal_ofReal
  rw [heq_meas] at hrn1
  have hae : (fun y : ℝ ↦ t⁻¹ * ProbabilityTheory.stableSubDensity α u' (y / t)) =ᵐ[volume]
      fun y : ℝ ↦ ProbabilityTheory.stableSubDensity α u y := by
    filter_upwards [hrn1.symm.trans hrn2] with y hy
    have hto := congrArg ENNReal.toReal hy
    rwa [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr ht.le)
        (ProbabilityTheory.stableSubDensity_nonneg _ _ _)),
      ENNReal.toReal_ofReal (ProbabilityTheory.stableSubDensity_nonneg _ _ _)] at hto
  have hpt := eq_of_continuousOn_Ioi_of_ae_eq
    (continuous_const.mul ((ProbabilityTheory.continuous_stableSubDensity α u').comp
      (continuous_id.div_const t))).continuousOn
    (ProbabilityTheory.continuous_stableSubDensity α u).continuousOn
    (ae_restrict_of_ae hae) ht
  simpa [div_self ht.ne'] using hpt.symm

private noncomputable def mlSubMixtureENNReal (α x : ℝ) : ℝ≥0∞ :=
  ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x * v) *
    ProbabilityTheory.stableSubDensity (2 * α) v 1)

private noncomputable def mlSubMixture (α x : ℝ) : ℝ :=
  (mlSubMixtureENNReal α x).toReal

private lemma measurable_stableSubDensity_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Measurable (fun v : ℝ ↦ ProbabilityTheory.stableSubDensity (2 * α) v 1) :=
  (ProbabilityTheory.measurable_uncurry_stableSubDensity (by linarith) (by linarith)).comp
    (measurable_id.prodMk measurable_const)

private lemma lintegral_stableSub_eq_rpow_mul_mlSubMixtureENNReal {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u) *
        ProbabilityTheory.stableSubDensity (2 * α) u t)) =
      ENNReal.ofReal (t ^ (α - 1)) * mlSubMixtureENNReal α (t ^ α) := by
  have hc : 0 < t ^ α := Real.rpow_pos_of_pos ht α
  have hm_F : Measurable (fun u : ℝ ↦ ENNReal.ofReal (Real.exp (-u) *
      ProbabilityTheory.stableSubDensity (2 * α) u t)) :=
    ((Real.measurable_exp.comp measurable_id.neg).mul
      ((ProbabilityTheory.measurable_uncurry_stableSubDensity (by linarith) (by linarith)).comp
        (measurable_id.prodMk measurable_const))).ennreal_ofReal
  have hm_comp : Measurable (fun v : ℝ ↦ ENNReal.ofReal (Real.exp (-(t ^ α * v)) *
      ProbabilityTheory.stableSubDensity (2 * α) (t ^ α * v) t)) :=
    hm_F.comp (by fun_prop : Measurable fun v : ℝ ↦ t ^ α * v)
  have hpre : (fun v : ℝ ↦ t ^ α * v) ⁻¹' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext v; simp [mul_pos_iff_of_pos_left hc]
  have hchg := lintegral_comp_mul_left_set hm_F hc (measurableSet_Ioi (a := (0 : ℝ)))
  rw [hpre] at hchg
  have hmul_cancel : ENNReal.ofReal (t ^ α) * ENNReal.ofReal (t ^ α)⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one]
  have hpull : (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u) *
        ProbabilityTheory.stableSubDensity (2 * α) u t)) =
      ENNReal.ofReal (t ^ α) * ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(t ^ α * v)) *
        ProbabilityTheory.stableSubDensity (2 * α) (t ^ α * v) t) := by
    rw [hchg, ← mul_assoc, hmul_cancel, one_mul]
  have hm_v : Measurable (fun v : ℝ ↦ ENNReal.ofReal (Real.exp (-t ^ α * v) *
      ProbabilityTheory.stableSubDensity (2 * α) v 1)) :=
    ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
      (measurable_stableSubDensity_one hα0 hα1)).ennreal_ofReal
  rw [hpull, mlSubMixtureENNReal, ← lintegral_const_mul _ hm_v, ← lintegral_const_mul _ hm_comp]
  refine setLIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
  have hsc := stableSubDensity_scale (by linarith : 0 < 2 * α) (by linarith : 2 * α < 2)
    (mul_pos hc (mem_Ioi.mp hv)) ht
  rw [show 2 * α / 2 = α by ring, mul_div_cancel_left₀ v hc.ne'] at hsc
  rw [hsc, ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
  congr 1
  have hpow : t ^ α * t⁻¹ = t ^ (α - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht, sub_eq_add_neg]
  rw [neg_mul]
  linear_combination Real.exp (-(t ^ α * v)) *
    ProbabilityTheory.stableSubDensity (2 * α) v 1 * hpow

private lemma lintegral_exp_neg_mul_rpow_mlSubMixtureENNReal {α s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 ≤ s) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s * t)) *
        (ENNReal.ofReal (t ^ (α - 1)) * mlSubMixtureENNReal α (t ^ α))) =
      ENNReal.ofReal (1 / (1 + s ^ α)) := by
  have h2α0 : 0 < 2 * α := by linarith
  have h2α2 : 2 * α < 2 := by linarith
  have hjoint : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (-s * p.1) *
      (Real.exp (-p.2) * ProbabilityTheory.stableSubDensity (2 * α) p.2 p.1))) :=
    ((Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul
      ((Real.measurable_exp.comp measurable_snd.neg).mul
        ((ProbabilityTheory.measurable_uncurry_stableSubDensity h2α0 h2α2).comp
          measurable_swap))).ennreal_ofReal
  have hrewrite : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s * t)) *
        (ENNReal.ofReal (t ^ (α - 1)) * mlSubMixtureENNReal α (t ^ α))) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-s * t) *
          (Real.exp (-u) * ProbabilityTheory.stableSubDensity (2 * α) u t)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [← lintegral_stableSub_eq_rpow_mul_mlSubMixtureENNReal hα0 hα1 (mem_Ioi.mp ht)]
    have hm_u : Measurable (fun u : ℝ ↦ ENNReal.ofReal (Real.exp (-u) *
        ProbabilityTheory.stableSubDensity (2 * α) u t)) :=
      ((Real.measurable_exp.comp measurable_id.neg).mul
        ((ProbabilityTheory.measurable_uncurry_stableSubDensity h2α0 h2α2).comp
          (measurable_id.prodMk measurable_const))).ennreal_ofReal
    rw [← lintegral_const_mul _ hm_u]
    exact setLIntegral_congr_fun measurableSet_Ioi fun _ _ ↦
      (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  rw [hrewrite, lintegral_lintegral_swap hjoint.aemeasurable]
  have hinner : (∫⁻ u in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-s * t) *
          (Real.exp (-u) * ProbabilityTheory.stableSubDensity (2 * α) u t))) =
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-((1 + s ^ α) * u))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hm_t : Measurable (fun t : ℝ ↦ Real.exp (-(s * t)) *
        ProbabilityTheory.stableSubDensity (2 * α) u t) :=
      (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg).mul
        (ProbabilityTheory.measurable_stableSubDensity (2 * α) u)
    have hint_t : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s * t)) *
        ProbabilityTheory.stableSubDensity (2 * α) u t) (Ioi 0) := by
      refine (ProbabilityTheory.integrableOn_stableSubDensity (2 * α) u).mono'
        hm_t.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (ProbabilityTheory.stableSubDensity_nonneg _ _ _))]
      exact mul_le_of_le_one_left (ProbabilityTheory.stableSubDensity_nonneg _ _ _)
        (Real.exp_le_one_iff.mpr (by nlinarith [hs, (mem_Ioi.mp ht).le]))
    have hfactor : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s * t) *
          (Real.exp (-u) * ProbabilityTheory.stableSubDensity (2 * α) u t))) =
        ENNReal.ofReal (Real.exp (-u)) * ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-(s * t)) *
            ProbabilityTheory.stableSubDensity (2 * α) u t) := by
      rw [← lintegral_const_mul _ hm_t.ennreal_ofReal]
      refine setLIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, neg_mul]; congr 1; ring
    rw [hfactor, ← ofReal_integral_eq_lintegral_ofReal hint_t
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦
          mul_nonneg (Real.exp_pos _).le (ProbabilityTheory.stableSubDensity_nonneg _ _ _)),
      ProbabilityTheory.laplace_stableSubDensity h2α0 h2α2 (mem_Ioi.mp hu) hs,
      show 2 * α / 2 = α by ring, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  have hrate : 0 < 1 + s ^ α := add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hs α)
  rw [hinner, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_mul_Ioi hrate)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le),
    integral_exp_neg_mul_Ioi hrate, one_div]

private lemma mlSubMixture_ae_eq_and_lt_top {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), mlSubMixtureENNReal α (t ^ α) < ⊤) ∧
    (fun t : ℝ ↦ mittagLeffler α α (-t ^ α))
      =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t : ℝ ↦ mlSubMixture α (t ^ α) := by
  have hm_mix : Measurable (fun t : ℝ ↦ mlSubMixtureENNReal α (t ^ α)) :=
    (((Real.measurable_exp.comp ((measurable_fst.pow_const α).neg.mul measurable_snd)).mul
      ((measurable_stableSubDensity_one hα0 hα1).comp
        measurable_snd)).ennreal_ofReal).lintegral_prod_right'
      (ν := volume.restrict (Ioi (0 : ℝ)))
  have hlt_top : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), mlSubMixtureENNReal α (t ^ α) < ⊤ := by
    have h0 := lintegral_exp_neg_mul_rpow_mlSubMixtureENNReal hα0 hα1 le_rfl
    simp only [neg_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul,
      Real.zero_rpow hα0.ne', add_zero, div_one] at h0
    have hm_prod : Measurable (fun t : ℝ ↦
        ENNReal.ofReal (t ^ (α - 1)) * mlSubMixtureENNReal α (t ^ α)) :=
      ((measurable_id.pow_const (α - 1)).ennreal_ofReal).mul hm_mix
    have hae_prod := ae_lt_top hm_prod (by rw [h0]; exact ENNReal.one_ne_top)
    filter_upwards [hae_prod, ae_restrict_mem measurableSet_Ioi] with t ht htp
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr
      (Real.rpow_pos_of_pos (mem_Ioi.mp htp) _)).ne'] at ht
    exact lt_irrefl ⊤ ht
  have hint_val : ∀ s : ℝ, 0 ≤ s →
      IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * (t ^ (α - 1) * mlSubMixture α (t ^ α)))
        (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * (t ^ (α - 1) * mlSubMixture α (t ^ α))) =
        1 / (1 + s ^ α) := fun s hs ↦ by
    have hm : Measurable (fun t : ℝ ↦ Real.exp (-s * t) *
        (t ^ (α - 1) * mlSubMixture α (t ^ α))) :=
      (Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
        ((measurable_id.pow_const (α - 1)).mul hm_mix.ennreal_toReal)
    have hae_of : (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-s * t)) *
          (ENNReal.ofReal (t ^ (α - 1)) * mlSubMixtureENNReal α (t ^ α)))
        =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-s * t) *
          (t ^ (α - 1) * mlSubMixture α (t ^ α))) := by
      filter_upwards [hlt_top, ae_restrict_mem measurableSet_Ioi] with t ht htp
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
        ENNReal.ofReal_mul (Real.rpow_nonneg (mem_Ioi.mp htp).le _),
        mlSubMixture, ENNReal.ofReal_toReal ht.ne]
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun t : ℝ ↦ Real.exp (-s * t) * (t ^ (α - 1) * mlSubMixture α (t ^ α)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t htp
      exact mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp htp).le _) ENNReal.toReal_nonneg)
    have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) *
        (t ^ (α - 1) * mlSubMixture α (t ^ α))) (Ioi 0) := by
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hae_e : (fun t : ℝ ↦ ‖Real.exp (-s * t) * (t ^ (α - 1) * mlSubMixture α (t ^ α))‖ₑ)
          =ᵐ[volume.restrict (Ioi (0 : ℝ))]
          fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-s * t)) *
            (ENNReal.ofReal (t ^ (α - 1)) * mlSubMixtureENNReal α (t ^ α)) := by
        filter_upwards [hae_of, hnn] with t ht htn
        rw [Real.eNorm_eq_ofReal htn, ← ht]
      rw [lintegral_congr_ae hae_e, lintegral_exp_neg_mul_rpow_mlSubMixtureENNReal hα0 hα1 hs]
      exact ENNReal.ofReal_lt_top
    refine ⟨hint, ?_⟩
    have hrate : 0 ≤ 1 / (1 + s ^ α) :=
      div_nonneg zero_le_one (add_nonneg zero_le_one (Real.rpow_nonneg hs α))
    rw [← ENNReal.toReal_ofReal hrate,
      ← lintegral_exp_neg_mul_rpow_mlSubMixtureENNReal hα0 hα1 hs,
      lintegral_congr_ae hae_of, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]
  have hdiff_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-((0 : ℝ) * t)) •
      (ProbabilityTheory.mittagLefflerPDFReal α 1 t -
        t ^ (α - 1) * mlSubMixture α (t ^ α))) (Ioi 0) :=
    IntegrableOn.congr_fun
      ((ProbabilityTheory.integrableOn_exp_neg_mul_mittagLefflerPDFReal
        ⟨hα0, hα1.le⟩ zero_lt_one le_rfl).sub (hint_val 0 le_rfl).1)
      (fun _ _ ↦ by
        simp only [Pi.sub_apply, smul_eq_mul, zero_mul, neg_zero, Real.exp_zero, one_mul])
      measurableSet_Ioi
  have hdiff_lap : ∀ n : ℕ, (∫ t in Ioi (0 : ℝ), Real.exp (-(((0 : ℝ) + n) * t)) •
      (ProbabilityTheory.mittagLefflerPDFReal α 1 t -
        t ^ (α - 1) * mlSubMixture α (t ^ α))) = 0 := fun n ↦ by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hcongr : (∫ t in Ioi (0 : ℝ), Real.exp (-(((0 : ℝ) + n) * t)) •
          (ProbabilityTheory.mittagLefflerPDFReal α 1 t -
            t ^ (α - 1) * mlSubMixture α (t ^ α))) =
        ∫ t in Ioi (0 : ℝ), (Real.exp (-(n : ℝ) * t) *
          ProbabilityTheory.mittagLefflerPDFReal α 1 t -
          Real.exp (-(n : ℝ) * t) * (t ^ (α - 1) * mlSubMixture α (t ^ α))) :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
        simp only [zero_add, neg_mul, smul_eq_mul]; ring
    rw [hcongr, integral_sub
        (ProbabilityTheory.integrableOn_exp_neg_mul_mittagLefflerPDFReal
          ⟨hα0, hα1.le⟩ zero_lt_one hn) (hint_val n hn).1,
      ProbabilityTheory.integral_exp_neg_mul_mittagLefflerPDFReal ⟨hα0, hα1.le⟩ zero_lt_one hn,
      (hint_val n hn).2, sub_self]
  refine ⟨hlt_top, ?_⟩
  filter_upwards [ae_eq_zero_of_laplace_eq_zero_nat hdiff_int hdiff_lap,
    ae_restrict_mem measurableSet_Ioi] with t ht htp
  have hsub := sub_eq_zero.mp ht
  rw [ProbabilityTheory.mittagLefflerPDFReal_of_pos α 1 (mem_Ioi.mp htp), one_mul,
    neg_one_mul] at hsub
  exact mul_left_cancel₀ (Real.rpow_pos_of_pos (mem_Ioi.mp htp) _).ne' hsub

private lemma integrableOn_exp_neg_mul_stableSubDensity_one_and_eq {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    (∀ x > 0, IntegrableOn (fun v : ℝ ↦ Real.exp (-x * v) *
        ProbabilityTheory.stableSubDensity (2 * α) v 1) (Ioi 0)) ∧
    (∀ ξ > 0, mittagLeffler α α (-ξ) =
      ∫ v in Ioi (0 : ℝ), Real.exp (-ξ * v) *
        ProbabilityTheory.stableSubDensity (2 * α) v 1) := by
  obtain ⟨hlt_top, hae_eq⟩ := mlSubMixture_ae_eq_and_lt_top hα0 hα1
  have hex_x0 : ∀ x > 0, ∃ x₀ ∈ Ioo (0 : ℝ) x,
      IntegrableOn (fun v : ℝ ↦ Real.exp (-x₀ * v) *
        ProbabilityTheory.stableSubDensity (2 * α) v 1) (Ioi 0) := fun x hx ↦ by
    have hpos : 0 < volume (Ioo (0 : ℝ) (x ^ (1 / α))) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (Real.rpow_pos_of_pos hx _))
    have hsub : Ioo (0 : ℝ) (x ^ (1 / α)) ∩ {t : ℝ | ¬ mlSubMixtureENNReal α (t ^ α) < ⊤} ⊆
        {t : ℝ | ¬ mlSubMixtureENNReal α (t ^ α) < ⊤} ∩ Ioi 0 :=
      fun _ ht ↦ ⟨ht.2, ht.1.1⟩
    have hbad : volume (Ioo (0 : ℝ) (x ^ (1 / α)) ∩
        {t : ℝ | ¬ mlSubMixtureENNReal α (t ^ α) < ⊤}) = 0 :=
      measure_mono_null hsub
        (by rw [← Measure.restrict_apply' measurableSet_Ioi]; exact ae_iff.mp hlt_top)
    have hne : (Ioo (0 : ℝ) (x ^ (1 / α)) \
        {t : ℝ | ¬ mlSubMixtureENNReal α (t ^ α) < ⊤}).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hempty
      have hle := measure_mono (μ := volume) (subset_inter subset_rfl hempty)
      rw [hbad] at hle; exact hpos.not_ge hle
    obtain ⟨t₀, ht₀, hfin⟩ := hne
    simp only [mem_ofPred_eq, not_not] at hfin
    refine ⟨t₀ ^ α, ⟨Real.rpow_pos_of_pos ht₀.1 _, ?_⟩, ?_⟩
    · have hlt := Real.rpow_lt_rpow ht₀.1.le ht₀.2 hα0
      rwa [← Real.rpow_mul hx.le, one_div_mul_cancel hα0.ne', Real.rpow_one] at hlt
    · refine ⟨((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
          (measurable_stableSubDensity_one hα0 hα1)).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have he : (fun v : ℝ ↦ ‖Real.exp (-(t₀ ^ α) * v) *
            ProbabilityTheory.stableSubDensity (2 * α) v 1‖ₑ) =
          fun v : ℝ ↦ ENNReal.ofReal (Real.exp (-(t₀ ^ α) * v) *
            ProbabilityTheory.stableSubDensity (2 * α) v 1) := by
        ext v; exact Real.eNorm_eq_ofReal (mul_nonneg (Real.exp_pos _).le
          (ProbabilityTheory.stableSubDensity_nonneg _ _ _))
      rwa [he]
  have hint_all : ∀ x > 0, IntegrableOn (fun v : ℝ ↦ Real.exp (-x * v) *
      ProbabilityTheory.stableSubDensity (2 * α) v 1) (Ioi 0) := fun x hx ↦ by
    obtain ⟨x₀, hx₀, hint₀⟩ := hex_x0 x hx
    refine hint₀.mono' ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
      (measurable_stableSubDensity_one hα0 hα1)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (ProbabilityTheory.stableSubDensity_nonneg _ _ _))]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith [hx₀.2, (mem_Ioi.mp hv).le]))
      (ProbabilityTheory.stableSubDensity_nonneg _ _ _)
  have hcont_H : ContinuousOn (fun x : ℝ ↦ ∫ v in Ioi (0 : ℝ), Real.exp (-x * v) *
      ProbabilityTheory.stableSubDensity (2 * α) v 1) (Ioi 0) := by
    intro x hx
    obtain ⟨x₀, hx₀, hint₀⟩ := hex_x0 x hx
    have hc_Ici : ContinuousOn (fun y : ℝ ↦ ∫ v in Ioi (0 : ℝ), Real.exp (-y * v) *
        ProbabilityTheory.stableSubDensity (2 * α) v 1) (Ici x₀) :=
      continuousOn_of_dominated
        (fun y _ ↦ ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
          (measurable_stableSubDensity_one hα0 hα1)).aestronglyMeasurable)
        (fun y hy ↦ by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
            (ProbabilityTheory.stableSubDensity_nonneg _ _ _))]
          exact mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (by nlinarith [mem_Ici.mp hy, (mem_Ioi.mp hv).le]))
            (ProbabilityTheory.stableSubDensity_nonneg _ _ _))
        hint₀
        (ae_of_all _ fun _ ↦
          ((Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).mul
            continuous_const).continuousOn)
    exact (hc_Ici.continuousAt (Ici_mem_nhds hx₀.2)).continuousWithinAt
  refine ⟨hint_all, fun ξ hξ ↦ ?_⟩
  have hae_H : (fun t : ℝ ↦ mittagLeffler α α (-t ^ α)) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ ∫ v in Ioi (0 : ℝ), Real.exp (-(t ^ α) * v) *
        ProbabilityTheory.stableSubDensity (2 * α) v 1 := by
    filter_upwards [hae_eq, ae_restrict_mem measurableSet_Ioi] with t ht htp
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun v : ℝ ↦ Real.exp (-(t ^ α) * v) *
        ProbabilityTheory.stableSubDensity (2 * α) v 1 :=
      ae_of_all _ fun _ ↦
        mul_nonneg (Real.exp_pos _).le (ProbabilityTheory.stableSubDensity_nonneg _ _ _)
    rw [ht, mlSubMixture, mlSubMixtureENNReal,
      ← ofReal_integral_eq_lintegral_ofReal
        (hint_all _ (Real.rpow_pos_of_pos (mem_Ioi.mp htp) _)) hnn,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]
  set t : ℝ := ξ ^ (1 / α)
  have ht : 0 < t := Real.rpow_pos_of_pos hξ _
  have htα : t ^ α = ξ := by
    rw [← Real.rpow_mul hξ.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
  have hcont_L : ContinuousOn (fun u : ℝ ↦ mittagLeffler α α (-u ^ α)) (Ioi 0) :=
    (contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
      (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (mem_Ioi.mp hu).ne').neg
  have hcont_R : ContinuousOn (fun u : ℝ ↦ ∫ v in Ioi (0 : ℝ), Real.exp (-(u ^ α) * v) *
      ProbabilityTheory.stableSubDensity (2 * α) v 1) (Ioi 0) :=
    hcont_H.comp (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (mem_Ioi.mp hu).ne')
      fun u hu ↦ Real.rpow_pos_of_pos (mem_Ioi.mp hu) _
  have hpt := eq_of_continuousOn_Ioi_of_ae_eq hcont_L hcont_R hae_H ht
  simpa only [htα] using hpt

/-- Laplace-mixture representation of $E_{\alpha, \alpha}(-\xi)$ against the one-sided
$\alpha$-stable subordinator density `ProbabilityTheory.stableSubDensity` for $0 < \alpha < 1$
and $\xi > 0$:
$$E_{\alpha, \alpha}(-\xi) = \int_0^\infty e^{-\xi u}\,\eta_{2\alpha}(u, 1)\,du.$$ -/
theorem mittagLeffler_self_neg_eq_integral_stableSubDensity {α ξ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hξ : 0 < ξ) :
    mittagLeffler α α (-ξ) = ∫ u in Ioi (0 : ℝ),
      Real.exp (-ξ * u) * ProbabilityTheory.stableSubDensity (2 * α) u 1 :=
  (integrableOn_exp_neg_mul_stableSubDensity_one_and_eq hα0 hα1).2 ξ hξ

private lemma mittagLeffler_self_neg_pos {α ξ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hξ : 0 ≤ ξ) :
    0 < mittagLeffler α α (-ξ) := by
  rcases hξ.eq_or_lt with rfl | hξpos
  · rw [neg_zero, mittagLeffler_zero]; exact inv_pos.mpr (Real.Gamma_pos_of_pos hα0)
  · rcases hα1.eq_or_lt with rfl | hαlt
    · rw [mittagLeffler_one_one]; exact Real.exp_pos _
    · have hpair := integrableOn_exp_neg_mul_stableSubDensity_one_and_eq hα0 hαlt
      rw [hpair.2 ξ hξpos, setIntegral_pos_iff_support_of_nonneg_ae
        (ae_of_all _ fun _ ↦ mul_nonneg (Real.exp_pos _).le
          (ProbabilityTheory.stableSubDensity_nonneg _ _ _)) (hpair.1 ξ hξpos)]
      refine lt_of_lt_of_le (by simp [Real.volume_Ioi] : 0 < volume (Ioi (0 : ℝ)))
        (measure_mono fun u hu ↦ ⟨(mul_pos (Real.exp_pos _)
          ((ProbabilityTheory.stableSubDensity_pos_iff (by linarith) (by linarith)
            (mem_Ioi.mp hu)).mpr zero_lt_one)).ne', hu⟩)

private lemma antitoneOn_mittagLeffler_self_neg {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    AntitoneOn (fun ξ : ℝ ↦ mittagLeffler α α (-ξ)) (Ici 0) := by
  rcases hα1.eq_or_lt with rfl | hαlt
  · intro _ _ _ _ hxy; dsimp only; rw [mittagLeffler_one_one, mittagLeffler_one_one]
    exact Real.exp_le_exp.mpr (neg_le_neg hxy)
  · have hpair := integrableOn_exp_neg_mul_stableSubDensity_one_and_eq hα0 hαlt
    have hIoi : AntitoneOn (fun ξ : ℝ ↦ mittagLeffler α α (-ξ)) (Ioi 0) := by
      intro x hx y hy hxy; dsimp only; rw [hpair.2 x hx, hpair.2 y hy]
      exact setIntegral_mono_on (hpair.1 y hy) (hpair.1 x hx) measurableSet_Ioi fun u hu ↦
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hxy, (mem_Ioi.mp hu).le]))
          (ProbabilityTheory.stableSubDensity_nonneg _ _ _)
    intro x hx y hy hxy
    rcases (mem_Ici.mp hx).eq_or_lt with rfl | hxpos
    · rcases (mem_Ici.mp hy).eq_or_lt with rfl | hypos
      · exact le_rfl
      · have hcont : Continuous (fun t : ℝ ↦ mittagLeffler α α (-t)) :=
          (contDiff_mittagLeffler hα0 α).continuous.comp continuous_neg
        have htend : Tendsto (fun t : ℝ ↦ mittagLeffler α α (-t)) (𝓝[>] 0)
            (𝓝 (mittagLeffler α α (-0))) :=
          hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine ge_of_tendsto htend ?_
        filter_upwards [Ioo_mem_nhdsGT hypos] with t ht
        exact hIoi ht.1 hypos ht.2.le
    · exact hIoi hxpos (lt_of_lt_of_le hxpos hxy) hxy

/-- Strict positivity of $E_{\alpha, \beta}(-\xi)$ for all $0 < \alpha \le 1$, $\beta \ge \alpha$,
and $\xi \ge 0$. -/
theorem mittagLeffler_neg_pos {α β ξ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hαβ : α ≤ β) (hξ : 0 ≤ ξ) :
    0 < mittagLeffler α β (-ξ) := by
  rcases hαβ.eq_or_lt with rfl | hlt
  · exact mittagLeffler_self_neg_pos hα0 hα1 hξ
  · rw [mittagLeffler_eq_integral_beta hα0 hlt (-ξ),
      intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos (sub_pos.mpr hlt))) ?_
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ (integrableOn_beta_mittagLeffler hα0 hlt (-ξ))]
    · refine lt_of_lt_of_le (by rw [Real.volume_Ioo]; norm_num : 0 < volume (Ioo (0 : ℝ) 1))
        (measure_mono fun s hs ↦ ⟨(mul_pos (mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _)
          (Real.rpow_pos_of_pos hs.1 _)) (by
            rw [neg_mul]; exact mittagLeffler_self_neg_pos hα0 hα1
              (mul_nonneg hξ (Real.rpow_nonneg hs.1.le _)))).ne', hs⟩)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
        (Real.rpow_nonneg hs.1.le _)) (by
          rw [neg_mul]; exact (mittagLeffler_self_neg_pos hα0 hα1
            (mul_nonneg hξ (Real.rpow_nonneg hs.1.le _))).le)

/-- Antitonicity of $\xi \mapsto E_{\alpha, \beta}(-\xi)$ on $[0, \infty)$ for all
$0 < \alpha \le 1$ and $\beta \ge \alpha$. -/
theorem antitoneOn_mittagLeffler_neg {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hαβ : α ≤ β) :
    AntitoneOn (fun ξ : ℝ ↦ mittagLeffler α β (-ξ)) (Ici 0) := by
  rcases hαβ.eq_or_lt with rfl | hlt
  · exact antitoneOn_mittagLeffler_self_neg hα0 hα1
  · intro x hx y hy hxy; dsimp only
    rw [mittagLeffler_eq_integral_beta hα0 hlt (-x), mittagLeffler_eq_integral_beta hα0 hlt (-y),
      intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
      (integrableOn_beta_mittagLeffler hα0 hlt (-y))
      (integrableOn_beta_mittagLeffler hα0 hlt (-x)) measurableSet_Ioo fun s hs ↦
        mul_le_mul_of_nonneg_left (by
          rw [neg_mul, neg_mul]
          exact antitoneOn_mittagLeffler_self_neg hα0 hα1
            (mul_nonneg (mem_Ici.mp hx) (Real.rpow_nonneg hs.1.le _))
            (mul_nonneg (mem_Ici.mp hy) (Real.rpow_nonneg hs.1.le _))
            (mul_le_mul_of_nonneg_right hxy (Real.rpow_nonneg hs.1.le _)))
          (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
            (Real.rpow_nonneg hs.1.le _)))
      (inv_nonneg.mpr (Real.Gamma_pos_of_pos (sub_pos.mpr hlt)).le)

/-- Monotonicity of $x \mapsto E_{\alpha, \beta}(x)$ on $(-\infty, 0]$ for all
$0 < \alpha \le 1$ and $\beta \ge \alpha$. -/
theorem monotoneOn_mittagLeffler_Iic {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hαβ : α ≤ β) :
    MonotoneOn (fun x : ℝ ↦ mittagLeffler α β x) (Iic 0) := fun _ hx _ hy hxy ↦ by
  simpa only [neg_neg] using antitoneOn_mittagLeffler_neg hα0 hα1 hαβ
    (neg_nonneg.mpr (mem_Iic.mp hy)) (neg_nonneg.mpr (mem_Iic.mp hx)) (neg_le_neg hxy)

/-- Sharp origin upper bound $E_{\alpha, \beta}(-\xi) \le \Gamma(\beta)^{-1}$ for all
$0 < \alpha \le 1$, $\beta \ge \alpha$, and $\xi \ge 0$. -/
theorem mittagLeffler_neg_le_inv_Gamma {α β ξ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hαβ : α ≤ β) (hξ : 0 ≤ ξ) :
    mittagLeffler α β (-ξ) ≤ (Real.Gamma β)⁻¹ := by
  simpa only [neg_zero, mittagLeffler_zero] using
    antitoneOn_mittagLeffler_neg hα0 hα1 hαβ (mem_Ici.mpr le_rfl) (mem_Ici.mpr hξ) hξ

/-- Absolute value bound $|E_{\alpha, \alpha}(-\xi)| \le \Gamma(\alpha)^{-1}$ for all
$0 < \alpha \le 1$ and $\xi \ge 0$. -/
theorem abs_mittagLeffler_self_neg_le_inv_Gamma {α ξ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hξ : 0 ≤ ξ) :
    |mittagLeffler α α (-ξ)| ≤ (Real.Gamma α)⁻¹ := by
  rw [abs_of_pos (mittagLeffler_neg_pos hα0 hα1 le_rfl hξ)]
  exact mittagLeffler_neg_le_inv_Gamma hα0 hα1 le_rfl hξ

private lemma one_le_Gamma_of_mem_Ioc {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    1 ≤ Real.Gamma α := by
  have h2α : 0 < 2 - α := by linarith
  have hconv := Real.convexOn_Gamma.2 (mem_Ioi.mpr hα0) (mem_Ioi.mpr (by norm_num : (0 : ℝ) < 2))
    (inv_nonneg.mpr h2α.le) (div_nonneg (sub_nonneg.mpr hα1) h2α.le)
    (by field_simp [h2α.ne']; ring)
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
      one_mul]
  have hcomb : (2 - α)⁻¹ * α + (1 - α) / (2 - α) * 2 = 1 := by field_simp [h2α.ne']; ring
  simp only [smul_eq_mul, hcomb, Real.Gamma_one, hG2, mul_one] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv h2α.le
  have hlhs : (2 - α) * ((2 - α)⁻¹ * Real.Gamma α + (1 - α) / (2 - α)) =
      Real.Gamma α + (1 - α) := by field_simp [h2α.ne']
  linarith

/-- Unit bound $|E_{\alpha, \alpha}(-\xi)| \le 1$ for all $0 < \alpha \le 1$ and $\xi \ge 0$. -/
theorem abs_mittagLeffler_self_neg_le_one {α ξ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hξ : 0 ≤ ξ) :
    |mittagLeffler α α (-ξ)| ≤ 1 :=
  (abs_mittagLeffler_self_neg_le_inv_Gamma hα0 hα1 hξ).trans
    (inv_le_one_of_one_le₀ (one_le_Gamma_of_mem_Ioc hα0 hα1))

/-! ### Part 3: Concrete Witnesses and Sharpness -/

/-- Concrete positive witness at $\alpha = \beta = 1$: $E_{1, 1}(-\xi) > 0$ for all
$\xi \ge 0$. -/
theorem mittagLeffler_one_one_neg_pos {ξ : ℝ} (hξ : 0 ≤ ξ) :
    0 < mittagLeffler 1 1 (-ξ) :=
  mittagLeffler_neg_pos one_pos le_rfl le_rfl hξ

/-- Concrete positive antitonicity witness at $\alpha = \beta = 1$: $\xi \mapsto E_{1, 1}(-\xi)$
is antitone on $[0, \infty)$. -/
theorem antitoneOn_mittagLeffler_one_one_neg :
    AntitoneOn (fun ξ : ℝ ↦ mittagLeffler 1 1 (-ξ)) (Ici 0) :=
  antitoneOn_mittagLeffler_neg one_pos le_rfl le_rfl

/-- Concrete negative sharpness witness: $x \mapsto E_{1, 1}(x) = e^x$ is not antitone on
$[0, \infty)$, witnessing that the negation sign in `antitoneOn_mittagLeffler_neg` is essential. -/
theorem not_antitoneOn_mittagLeffler_one_one_Ici :
    ¬ AntitoneOn (mittagLeffler 1 1) (Ici 0) := by
  intro h
  have hle := h (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) zero_le_one
  rw [mittagLeffler_one_one, mittagLeffler_one_one, Real.exp_zero] at hle
  linarith [Real.add_one_lt_exp one_ne_zero]

end Real

module

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Probability.Moments.MarkovKrein.Basic
public import PaperLib.Probability.Moments.MarkovKrein.GeneralizedStieltjes

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# The Markov--Krein Relation, Injectivity, and Slit-Plane Identities

This module establishes injectivity of the generalized Stieltjes transform on finite Borel measures
on `ℝ`, proves the Lijoi--Regazzini Markov--Krein identity and injectivity of the Markov--Krein
transform on `HasFiniteLogMoment`, derives the logarithmic-derivative characterization of
Markov--Krein laws, and deduces the unit-interval slit-plane identity on `Complex.slitPlaneOne`.

## Main definitions

This module proves theorems for `PaperLib.MeasureTheory.genStieltjesTransform`,
`PaperLib.MeasureTheory.logPotential`, and `PaperLib.ProbabilityTheory.markovKreinTransform`
without introducing new public definitions.

## Main results

* `PaperLib.MeasureTheory.Measure.ext_of_genStieltjesTransform`
* `PaperLib.ProbabilityTheory.deriv_genStieltjesTransform_markovKreinTransform`,
  `PaperLib.ProbabilityTheory.genStieltjesTransform_markovKreinTransform`,
  `PaperLib.ProbabilityTheory.genStieltjesTransform_markovKreinTransform_ne_zero`,
  `PaperLib.ProbabilityTheory.logDeriv_genStieltjesTransform_markovKreinTransform`
* `PaperLib.ProbabilityTheory.markovKreinTransform_injective`,
  `PaperLib.ProbabilityTheory.eq_markovKreinTransform_iff_genStieltjesTransform`,
  `PaperLib.ProbabilityTheory.eq_markovKreinTransform_of_logDeriv_genStieltjesTransform`
* `PaperLib.ProbabilityTheory.integral_one_sub_mul_cpow_markovKreinTransform`
* `PaperLib.ProbabilityTheory.markovKreinTransform_one_twoPoint_ne_self`

## Implementation notes

tex` for a companion exposition
with Two-Anchor `\lean{...}` cross-references. All results in this module use standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* M. G. Krein and A. A. Nudelman, *The Markov Moment Problem and Extremal Problems*, Transl. Math.
  Monogr. **50**, Amer. Math. Soc., 1977, doi:10.1090/mmono/050.
* D. M. Cifarelli and E. Regazzini, *Distribution Functions of Means of a Dirichlet Process*,
  Ann. Statist. **18** (1990), 429--442, doi:10.1214/aos/1176347509.
* S. Kerov, *Interlacing measures*, Amer. Math. Soc. Transl. Ser. **2** **181** (1997), 35--83,
  doi:10.1090/trans2/181/02.
* A. Lijoi and E. Regazzini, *Means of a Dirichlet process and multiple hypergeometric functions*,
  Ann. Probab. **32** (2004), 1469--1495, doi:10.1214/009117904000000270.
* S. Ghosal and A. van der Vaart, *Fundamentals of Nonparametric Bayesian Inference*, Cambridge
  Univ. Press, 2017, doi:10.1017/9781139029834.
* Pierre Mergny, *Stability of the Markov-Krein Transform Under Classical Convolutions*,
  arXiv:2610.18436 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Complex Filter Function _root_.MeasureTheory _root_.ProbabilityTheory Set TauCeti
  TauCeti.Probability PaperLib.MeasureTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology

namespace PaperLib.MeasureTheory

/-! ### Injectivity of the generalized Stieltjes transform on finite measures -/

section GenStieltjesInjectivity

private lemma log_mul_pi_div_two_arg {a u : ℂ} {t : ℝ} (ht : 0 < t)
    (ha_smul : a = t • I) (hu_re : 0 < u.re) :
    Complex.log (a * u) = Complex.log a + Complex.log u := by
  have ha : a ≠ 0 := by
    rw [ha_smul, Complex.real_smul]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') Complex.I_ne_zero
  have hu : u ≠ 0 := fun h ↦ hu_re.ne' (by simp [h])
  have harg_a : a.arg = Real.pi / 2 := by
    rw [ha_smul, Complex.real_smul, Complex.arg_ofReal_mul ht I, Complex.arg_I]
  have harg_u : |u.arg| < Real.pi / 2 := by
    refine lt_of_le_of_ne (Complex.abs_arg_le_pi_div_two_iff.mpr hu_re.le) fun heq ↦ ?_
    have hcos : Real.cos u.arg = 0 := by
      rcases (abs_eq (by positivity : (0 : ℝ) ≤ Real.pi / 2)).mp heq with h | h <;>
        simp [h, Real.cos_pi_div_two]
    exact hu_re.ne' (by rw [← Complex.norm_mul_cos_arg u, hcos, mul_zero])
  exact Complex.log_mul ha hu ⟨by linarith [(abs_lt.mp harg_u).1, Real.pi_pos],
    by linarith [(abs_lt.mp harg_u).2, Real.pi_pos]⟩

private lemma log_add_I_mul_ofReal {w : ℂ} (hw : 0 < w.im) {t : ℝ} (ht : 0 < t) :
    Complex.log (w + I * (t : ℂ)) =
      Complex.log (I * (t : ℂ)) + Complex.log (1 + w / (I * (t : ℂ))) := by
  set a : ℂ := I * (t : ℂ)
  set u : ℂ := 1 + w / a
  have ha : a ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne')
  have hu_re : 0 < u.re := by
    have hwa : w / a = -(I * (w / (t : ℂ))) := by
      dsimp [a]; rw [div_mul_eq_div_div_swap, div_I]; ring
    have hdiv : (w / a).re = w.im / t := by
      rw [hwa, neg_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, neg_neg, div_ofReal_im]
    simp only [u, add_re, one_re, hdiv]; linarith [div_pos hw ht]
  have hau : a * u = w + I * (t : ℂ) := by
    dsimp [u]; rw [mul_add, mul_one, mul_div_cancel₀ _ ha, add_comm]
  rw [← hau]
  exact log_mul_pi_div_two_arg ht (by simp [a, Complex.real_smul, mul_comm]) hu_re

private lemma rpow_mul_add_I_cpow_eq {c : ℝ} {w : ℂ} (hw : 0 < w.im) {t : ℝ} (ht : 0 < t) :
    ((t ^ c : ℝ) : ℂ) * (w + I * (t : ℂ)) ^ (-(c : ℂ)) =
      I ^ (-(c : ℂ)) * (1 + w / (I * (t : ℂ))) ^ (-(c : ℂ)) := by
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have ha : I * (t : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero htc
  have hw_im : 0 < (w + I * (t : ℂ)).im := by simp; linarith
  have hwt : w + I * (t : ℂ) ≠ 0 := fun h ↦ hw_im.ne' (by simp [h])
  have hu : 1 + w / (I * (t : ℂ)) ≠ 0 := fun h ↦ hwt <| by
    have hm := congrArg (I * (t : ℂ) * ·) h
    rwa [mul_zero, mul_add, mul_one, mul_div_cancel₀ _ ha, add_comm] at hm
  have hlog_It : Complex.log (I * (t : ℂ)) = Complex.log I + (Real.log t : ℂ) := by
    rw [mul_comm, Complex.log_ofReal_mul ht Complex.I_ne_zero, add_comm]
  rw [Complex.ofReal_cpow ht.le, Complex.cpow_def_of_ne_zero htc,
    Complex.cpow_def_of_ne_zero hwt, Complex.cpow_def_of_ne_zero Complex.I_ne_zero,
    Complex.cpow_def_of_ne_zero hu, ← Complex.exp_add, ← Complex.exp_add,
    log_add_I_mul_ofReal hw ht, hlog_It, ← Complex.ofReal_log ht.le]
  congr 1; ring

private lemma hasDerivAt_rpow_mul_add_I_cpow {c : ℝ} {w : ℂ} (hw : 0 < w.im) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ ((s ^ c : ℝ) : ℂ) * (w + I * (s : ℂ)) ^ (-(c : ℂ)))
      ((c : ℂ) * w * ((t ^ (c - 1) : ℝ) : ℂ) *
        (w + I * (t : ℂ)) ^ (-((c + 1 : ℝ) : ℂ))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ ((s ^ c : ℝ) : ℂ)) ((c * t ^ (c - 1) : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_rpow_const (Or.inl ht.ne'))
  have hline : HasDerivAt (fun s : ℝ ↦ w + I * (s : ℂ)) I t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul I).const_add w
  have hslit : w + I * (t : ℂ) ∈ Complex.slitPlane := Or.inr (by simp; linarith)
  have hwt : w + I * (t : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hslit
  have h2 : HasDerivAt (fun s : ℝ ↦ (w + I * (s : ℂ)) ^ (-(c : ℂ)))
      (-(c : ℂ) * (w + I * (t : ℂ)) ^ (-(c : ℂ) - 1) * I) t := by
    simpa only [Function.comp_def, smul_eq_mul, mul_one, mul_comm I] using
      ((hasDerivAt_id' (w + I * (t : ℂ))).cpow_const (c := -(c : ℂ)) hslit).scomp t hline
  refine (h1.mul h2).congr_deriv ?_
  have hpow_split : (w + I * (t : ℂ)) ^ (-(c : ℂ)) =
      (w + I * (t : ℂ)) * (w + I * (t : ℂ)) ^ (-((c + 1 : ℝ) : ℂ)) := by
    conv_lhs => rw [show -(c : ℂ) = 1 + -((c + 1 : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.cpow_add _ _ hwt, Complex.cpow_one]
  have hrpow_split : (t ^ c : ℝ) = t * t ^ (c - 1) := by
    conv_lhs => rw [show c = 1 + (c - 1) by ring]; rw [Real.rpow_add ht, Real.rpow_one]
  rw [show -(c : ℂ) - 1 = -((c + 1 : ℝ) : ℂ) by push_cast; ring, hpow_split, hrpow_split]
  push_cast; ring

private lemma integrableOn_rpow_mul_im_rpow {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    IntegrableOn (fun t : ℝ ↦ c * t ^ (c - 1) * (y + t) ^ (-(c + 1))) (Ioi 0) := by
  rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm, integrableOn_union]
  have hmeas : Measurable (fun t : ℝ ↦ c * t ^ (c - 1) * (y + t) ^ (-(c + 1))) := by fun_prop
  refine ⟨?_, ?_⟩
  · have hint1 : IntegrableOn (fun t : ℝ ↦ t ^ (c - 1)) (Ioc (0 : ℝ) 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine (hint1.const_mul (c * y ^ (-(c + 1)))).mono' hmeas.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
    have hr1 : 0 ≤ t ^ (c - 1) := Real.rpow_nonneg ht.1.le _
    have hr2 : 0 ≤ (y + t) ^ (-(c + 1)) := Real.rpow_nonneg (by linarith [hy, ht.1]) _
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hc.le hr1) hr2)]
    calc c * t ^ (c - 1) * (y + t) ^ (-(c + 1))
        ≤ c * t ^ (c - 1) * y ^ (-(c + 1)) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hy (by linarith [ht.1]) (by linarith)) (mul_nonneg hc.le hr1)
      _ = c * y ^ (-(c + 1)) * t ^ (c - 1) := by ring
  · refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul c)
      |>.mono' hmeas.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hr1 : 0 ≤ t ^ (c - 1) := Real.rpow_nonneg ht0.le _
    have hr2 : 0 ≤ (y + t) ^ (-(c + 1)) := Real.rpow_nonneg (by linarith [hy, ht0]) _
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hc.le hr1) hr2)]
    calc c * t ^ (c - 1) * (y + t) ^ (-(c + 1))
        ≤ c * t ^ (c - 1) * t ^ (-(c + 1)) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos ht0 (by linarith) (by linarith)) (mul_nonneg hc.le hr1)
      _ = c * t ^ (-2 : ℝ) := by rw [mul_assoc, ← Real.rpow_add ht0]; congr 2; ring

private lemma integral_Ioi_cpow_neg_add_one {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : 0 < w.im) :
    ∫ t : ℝ in Ioi 0,
      (c : ℂ) * ((t ^ (c - 1) : ℝ) : ℂ) * (w + I * (t : ℂ)) ^ (-((c + 1 : ℝ) : ℂ)) =
        I ^ (-(c : ℂ)) * w⁻¹ := by
  let Φ : ℝ → ℂ := fun t ↦
    if 0 < t then ((t ^ c : ℝ) : ℂ) * (w + I * (t : ℂ)) ^ (-(c : ℂ)) else 0
  let ker : ℝ → ℂ := fun t ↦
    (c : ℂ) * ((t ^ (c - 1) : ℝ) : ℂ) * (w + I * (t : ℂ)) ^ (-((c + 1 : ℝ) : ℂ))
  have hw0 : w ≠ 0 := fun h ↦ hw.ne' (by simp [h])
  have hΦ0 : Φ 0 = 0 := by simp [Φ]
  have hΦ_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt Φ (w * ker t) t := fun t ht ↦ by
    refine ((hasDerivAt_rpow_mul_add_I_cpow hw ht).congr_deriv (by dsimp [ker]; ring))
      |>.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs; simp [Φ, hs.out]
  have hΦ_right : ContinuousWithinAt Φ (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, hΦ0]
    have h1 : Tendsto (fun t : ℝ ↦ ((t ^ c : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp <|
          (Real.continuousAt_rpow_const 0 c (Or.inr hc.le)).tendsto.mono_left nhdsWithin_le_nhds
            |>.trans (by simp [Real.zero_rpow hc.ne'])
    have hc_at : ContinuousAt (fun t : ℝ ↦ (w + I * (t : ℂ)) ^ (-(c : ℂ))) 0 :=
      (continuousAt_cpow_const (Or.inr (by simpa using hw.ne'))).comp
        (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
    have hmul := h1.mul (by simpa using hc_at.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun t : ℝ ↦ (w + I * (t : ℂ)) ^ (-(c : ℂ))) (𝓝[>] 0) (𝓝 (w ^ (-(c : ℂ)))))
    rw [zero_mul] at hmul
    exact hmul.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ by simp [Φ, ht.out])
  have hΦ_top : Tendsto Φ atTop (𝓝 (I ^ (-(c : ℂ)))) := by
    have hnorm : Tendsto (fun t : ℝ ↦ ‖w / (I * (t : ℂ))‖) atTop (𝓝 0) := by
      refine ((tendsto_const_nhds (x := ‖w‖)).div_atTop tendsto_id).congr' ?_
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
      simp [Real.norm_of_nonneg ht.out.le]
    have hdiv : Tendsto (fun t : ℝ ↦ 1 + w / (I * (t : ℂ))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm)
    have hcpow : Tendsto (fun t : ℝ ↦ I ^ (-(c : ℂ)) * (1 + w / (I * (t : ℂ))) ^ (-(c : ℂ)))
        atTop (𝓝 (I ^ (-(c : ℂ)))) := by
      simpa using ((continuousAt_cpow_const (b := -(c : ℂ)) (Or.inl zero_lt_one)).tendsto.comp
        hdiv).const_mul (I ^ (-(c : ℂ)))
    refine hcpow.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
    rw [show Φ t = ((t ^ c : ℝ) : ℂ) * (w + I * (t : ℂ)) ^ (-(c : ℂ)) by simp [Φ, ht.out],
      rpow_mul_add_I_cpow_eq hw ht.out]
  have hker_int : IntegrableOn ker (Ioi 0) := by
    refine (integrableOn_rpow_mul_im_rpow hc hw).mono'
      (by dsimp [ker]; fun_prop : Measurable ker).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    have hwim_t : 0 < (w + I * (t : ℂ)).im := by simp; linarith [ht.out]
    have hcpow_le : ‖(w + I * (t : ℂ)) ^ (-((c + 1 : ℝ) : ℂ))‖ ≤ (w.im + t) ^ (-(c + 1)) := by
      simpa using norm_cpow_neg_sub_le (c := c + 1) (by linarith) hwim_t 0
    dsimp only [ker]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hc.le,
      Real.norm_of_nonneg (Real.rpow_nonneg ht.out.le _)]
    exact mul_le_mul_of_nonneg_left hcpow_le (mul_nonneg hc.le (Real.rpow_nonneg ht.out.le _))
  have hftc :=
    integral_Ioi_of_hasDerivAt_of_tendsto hΦ_right hΦ_deriv (hker_int.const_mul w) hΦ_top
  rw [hΦ0, sub_zero, _root_.MeasureTheory.integral_const_mul] at hftc
  exact mul_left_cancel₀ hw0 (by rw [hftc]; field_simp [hw0])

private lemma resolvent_eq_neg_inv_sub (z : ℂ) (x : ℝ) :
    resolvent z x = -(z - (x : ℂ))⁻¹ := by
  rw [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, ← inv_neg, neg_sub]

private lemma integral_Ioi_genStieltjesTransform_add_one {c : ℝ} (hc : 0 < c) {τ : Measure ℝ}
    [IsFiniteMeasure τ] {z : ℂ} (hz : 0 < z.im) :
    ∫ t : ℝ in Ioi 0, (c : ℂ) * ((t ^ (c - 1) : ℝ) : ℂ) *
        genStieltjesTransform (c + 1) τ (z + I * (t : ℂ)) =
      -I ^ (-(c : ℂ)) * resolventTransform τ z := by
  let K : ℝ → ℝ → ℂ := fun t x ↦
    (c : ℂ) * ((t ^ (c - 1) : ℝ) : ℂ) *
      (z + I * (t : ℂ) - (x : ℂ)) ^ (-((c + 1 : ℝ) : ℂ))
  have hK_int : Integrable (Function.uncurry K) ((volume.restrict (Ioi 0)).prod τ) := by
    refine ((integrableOn_rpow_mul_im_rpow hc hz).integrable.comp_fst τ).mono'
      (by dsimp [Function.uncurry, K]; fun_prop : Measurable _).aestronglyMeasurable ?_
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_le (by fun_prop) (by fun_prop))]
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ae_of_all _ fun x ↦ ?_
    have hwim_t : 0 < (z + I * (t : ℂ)).im := by simp; linarith [ht.out]
    dsimp only [Function.uncurry, K]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hc.le,
      Real.norm_of_nonneg (Real.rpow_nonneg ht.out.le _)]
    exact mul_le_mul_of_nonneg_left
      (by simpa using norm_cpow_neg_sub_le (c := c + 1) (by linarith) hwim_t x)
      (mul_nonneg hc.le (Real.rpow_nonneg ht.out.le _))
  have hlhs : ∫ t : ℝ in Ioi 0, (c : ℂ) * ((t ^ (c - 1) : ℝ) : ℂ) *
        genStieltjesTransform (c + 1) τ (z + I * (t : ℂ)) =
      ∫ t : ℝ in Ioi 0, ∫ x : ℝ, K t x ∂τ :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [genStieltjesTransform_def, ← _root_.MeasureTheory.integral_const_mul]
  rw [hlhs, integral_integral_swap hK_int]
  have hrhs : ∫ x : ℝ, (∫ t : ℝ in Ioi 0, K t x) ∂τ =
      ∫ x : ℝ, I ^ (-(c : ℂ)) * (z - (x : ℂ))⁻¹ ∂τ :=
    integral_congr_ae <| ae_of_all _ fun x ↦ by
      dsimp only
      have heq : (fun t : ℝ ↦ K t x) = fun t : ℝ ↦
          (c : ℂ) * ((t ^ (c - 1) : ℝ) : ℂ) *
            (z - (x : ℂ) + I * (t : ℂ)) ^ (-((c + 1 : ℝ) : ℂ)) := by
        ext t; dsimp [K]; congr 2; ring
      rw [heq, integral_Ioi_cpow_neg_add_one hc (by simpa using hz)]
  rw [hrhs, _root_.MeasureTheory.integral_const_mul, resolventTransform_apply, neg_mul,
    ← mul_neg, ← integral_neg]
  congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [resolvent_eq_neg_inv_sub])

/-- A finite Borel measure on `ℝ` is uniquely determined by its generalized Stieltjes transform of
any positive order `0 < c` on the upper half-plane `{z : ℂ | 0 < z.im}`. -/
theorem Measure.ext_of_genStieltjesTransform {c : ℝ} (hc : 0 < c) {τ₁ τ₂ : Measure ℝ}
    [IsFiniteMeasure τ₁] [IsFiniteMeasure τ₂]
    (h : ∀ z : ℂ, 0 < z.im →
      genStieltjesTransform c τ₁ z = genStieltjesTransform c τ₂ z) :
    τ₁ = τ₂ := by
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hI_ne : I ^ (-(c : ℂ)) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero]; exact Complex.exp_ne_zero _
  have hc1 : ∀ z : ℂ, 0 < z.im →
      genStieltjesTransform (c + 1) τ₁ z = genStieltjesTransform (c + 1) τ₂ z := fun z hz ↦ by
    have hev : genStieltjesTransform c τ₁ =ᶠ[𝓝 z] genStieltjesTransform c τ₂ := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz] with w hw
      exact h w hw
    have hd := hev.deriv_eq
    rw [deriv_genStieltjesTransform hc.le hz, deriv_genStieltjesTransform hc.le hz] at hd
    exact mul_left_cancel₀ (neg_ne_zero.mpr hc_ne) hd
  refine _root_.MeasureTheory.Measure.ext_of_resolventTransform fun z hz ↦ ?_
  have hint : ∫ t : ℝ in Ioi 0, (c : ℂ) * ((t ^ (c - 1) : ℝ) : ℂ) *
        genStieltjesTransform (c + 1) τ₁ (z + I * (t : ℂ)) =
      ∫ t : ℝ in Ioi 0, (c : ℂ) * ((t ^ (c - 1) : ℝ) : ℂ) *
        genStieltjesTransform (c + 1) τ₂ (z + I * (t : ℂ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [hc1 (z + I * (t : ℂ)) (by simp; linarith [ht.out])]
  rw [integral_Ioi_genStieltjesTransform_add_one hc hz,
    integral_Ioi_genStieltjesTransform_add_one hc hz] at hint
  exact mul_left_cancel₀ (neg_ne_zero.mpr hI_ne) hint

end GenStieltjesInjectivity

end PaperLib.MeasureTheory

namespace PaperLib.ProbabilityTheory

/-! ### The Markov--Krein relation, injectivity, and logarithmic-derivative recovery -/

section MarkovKreinRelation

private lemma hasDerivAt_beta_step_kernel {c : ℝ} {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im)
    {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun s : ℝ ↦ ((1 - s) ^ c : ℝ) * ((s : ℂ) * a + ((1 - s : ℝ) : ℂ) * b) ^ (-(c : ℂ)))
      (-a * (c : ℂ) * (((1 - v) ^ (c - 1) : ℝ) : ℂ) *
        ((v : ℂ) * a + ((1 - v : ℝ) : ℂ) * b) ^ (-((c + 1 : ℝ) : ℂ))) v := by
  have hv1 : 0 < 1 - v := sub_pos.mpr hv.2
  have h1s : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) v := by
    simpa using (hasDerivAt_id v).const_sub 1
  have hrpow : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ c) (-c * (1 - v) ^ (c - 1)) v := by
    simpa [mul_comm] using h1s.rpow_const (Or.inl hv1.ne')
  have h1 : HasDerivAt (fun s : ℝ ↦ (((1 - s) ^ c : ℝ) : ℂ))
      (((-c * (1 - v) ^ (c - 1) : ℝ) : ℂ)) v :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt v hrpow
  let L : ℝ → ℂ := fun s ↦ (s : ℂ) * a + ((1 - s : ℝ) : ℂ) * b
  have hL : HasDerivAt L (a - b) v := by
    simpa [L, sub_eq_add_neg] using
      ((Complex.ofRealCLM.hasDerivAt (x := v)).mul_const a).fun_add
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt v h1s).mul_const b)
  have hLim : 0 < (L v).im := by
    dsimp [L]; simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    nlinarith [hv.1, hv1, ha, hb]
  have hslit : L v ∈ Complex.slitPlane := Or.inr hLim.ne'
  have hL_ne : L v ≠ 0 := Complex.slitPlane_ne_zero hslit
  have h2 : HasDerivAt (fun s : ℝ ↦ L s ^ (-(c : ℂ)))
      (-(c : ℂ) * L v ^ (-(c : ℂ) - 1) * (a - b)) v := by
    simpa only [Function.comp_def, smul_eq_mul, mul_one, mul_comm (a - b)] using
      ((hasDerivAt_id' (L v)).cpow_const (c := -(c : ℂ)) hslit).scomp v hL
  refine (h1.mul h2).congr_deriv ?_
  have hpow_split : L v ^ (-(c : ℂ)) = L v * L v ^ (-((c + 1 : ℝ) : ℂ)) := by
    conv_lhs => rw [show -(c : ℂ) = 1 + -((c + 1 : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.cpow_add _ _ hL_ne, Complex.cpow_one]
  have hrpow_split : ((1 - v) ^ c : ℝ) = (1 - v) * (1 - v) ^ (c - 1) := by
    conv_lhs => rw [show c = 1 + (c - 1) by ring]; rw [Real.rpow_add hv1, Real.rpow_one]
  rw [show -(c : ℂ) - 1 = -((c + 1 : ℝ) : ℂ) by push_cast; ring, hpow_split, hrpow_split]
  dsimp [L]; push_cast; ring

private lemma integral_betaMeasure_cpow_convex {c : ℝ} (hc : 0 < c) {a b : ℂ}
    (ha : 0 < a.im) (hb : 0 < b.im) :
    ∫ v : ℝ, ((v : ℂ) * a + ((1 - v : ℝ) : ℂ) * b) ^ (-((c + 1 : ℝ) : ℂ))
        ∂betaMeasure 1 c =
      a⁻¹ * b ^ (-(c : ℂ)) := by
  let L : ℝ → ℂ := fun v ↦ (v : ℂ) * a + ((1 - v : ℝ) : ℂ) * b
  let ψ : ℝ → ℂ := fun v ↦ (((1 - v) ^ c : ℝ) : ℂ) * L v ^ (-(c : ℂ))
  let ker : ℝ → ℂ := fun v ↦ (((1 - v) ^ (c - 1) : ℝ) : ℂ) * L v ^ (-((c + 1 : ℝ) : ℂ))
  have ha0 : a ≠ 0 := fun h ↦ ha.ne' (by simp [h])
  have hLim : ∀ v ∈ Icc (0 : ℝ) 1, min a.im b.im ≤ (L v).im := fun v hv ↦ by
    dsimp [L]; simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left a.im b.im) hv.1,
      mul_le_mul_of_nonneg_left (min_le_right a.im b.im) (sub_nonneg.mpr hv.2)]
  have hm_pos : 0 < min a.im b.im := lt_min ha hb
  have hL_cont_Icc : ContinuousOn (fun v : ℝ ↦ L v ^ (-(c : ℂ))) (Icc 0 1) := fun v hv ↦
    ((continuousAt_cpow_const (Or.inr (hm_pos.trans_le (hLim v hv)).ne')).comp
      (by dsimp [L]; fun_prop : Continuous L).continuousAt).continuousWithinAt
  have hψ_cont : ContinuousOn ψ (Icc 0 1) :=
    (Complex.continuous_ofReal.comp_continuousOn <|
      (continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hc.le).mul hL_cont_Icc
  have hψ0 : Tendsto ψ (𝓝[>] 0) (𝓝 (b ^ (-(c : ℂ)))) := by
    have hc0 := ((hψ_cont 0 ⟨le_rfl, zero_le_one⟩).mono Ioo_subset_Icc_self).tendsto.mono_left
      (by rw [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one])
    rwa [show ψ 0 = b ^ (-(c : ℂ)) by simp [ψ, L, Real.one_rpow]] at hc0
  have hψ1 : Tendsto ψ (𝓝[<] 1) (𝓝 0) := by
    have hc1 := ((hψ_cont 1 ⟨zero_le_one, le_rfl⟩).mono Ioo_subset_Icc_self).tendsto.mono_left
      (by rw [nhdsWithin_Ioo_eq_nhdsLT zero_lt_one])
    rwa [show ψ 1 = 0 by simp [ψ, Real.zero_rpow hc.ne']] at hc1
  have hker_int : IntervalIntegrable ker volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hrpow_int : IntegrableOn (fun v : ℝ ↦ (1 - v) ^ (c - 1)) (Ioc (0 : ℝ) 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact (by simpa using (intervalIntegral.intervalIntegrable_rpow' (r := c - 1) (by linarith)
        (a := 0) (b := 1)).comp_sub_left 1 : IntervalIntegrable _ volume 1 0).symm
    refine (hrpow_int.const_mul ((min a.im b.im) ^ (-(c + 1)))).mono'
      (by dsimp [ker, L]; fun_prop : Measurable ker).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ ?_
    have hnorm_L : min a.im b.im ≤ ‖L v‖ :=
      (hLim v ⟨hv.1.le, hv.2⟩).trans ((le_abs_self _).trans (Complex.abs_im_le_norm (L v)))
    have hcpow_le : ‖L v ^ (-((c + 1 : ℝ) : ℂ))‖ ≤ (min a.im b.im) ^ (-(c + 1)) := by
      rw [show (-((c + 1 : ℝ) : ℂ)) = ((-(c + 1) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_real]
      exact Real.rpow_le_rpow_of_nonpos hm_pos hnorm_L (by linarith)
    have hr1 : 0 ≤ (1 - v) ^ (c - 1) := Real.rpow_nonneg (sub_nonneg.mpr hv.2) _
    dsimp only [ker]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr1, mul_comm ((min a.im b.im) ^ _)]
    exact mul_le_mul_of_nonneg_left hcpow_le hr1
  have hftc : ∫ y : ℝ in (0 : ℝ)..1, (-a * (c : ℂ)) * ker y = 0 - b ^ (-(c : ℂ)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
      (fun v hv ↦ (hasDerivAt_beta_step_kernel ha hb hv).congr_deriv (by dsimp [ker]; ring))
      (hker_int.const_mul (-a * (c : ℂ))) hψ0 hψ1
  rw [zero_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le zero_le_one,
    _root_.MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
  have hcongr : ∫ x in Ioo (0 : ℝ) 1, (x ^ ((1 : ℝ) - 1) * (1 - x) ^ (c - 1)) •
        (L x ^ (-((c + 1 : ℝ) : ℂ))) = ∫ x in Ioo (0 : ℝ) 1, ker x :=
    setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by simp [ker, Complex.real_smul]
  rw [integral_betaMeasure_eq_one_div_beta_smul zero_lt_one hc, beta_one_left hc.le,
    one_div_one_div, Complex.real_smul, hcongr]
  exact mul_left_cancel₀ (neg_ne_zero.mpr ha0) <| by
    calc -a * ((c : ℂ) * ∫ x in Ioo (0 : ℝ) 1, ker x)
        = (-a * (c : ℂ)) * ∫ x in Ioo (0 : ℝ) 1, ker x := by ring
      _ = -b ^ (-(c : ℂ)) := hftc
      _ = -a * (a⁻¹ * b ^ (-(c : ℂ))) := by field_simp [ha0]

private lemma infinitePi_split_zero_tail {γ : Type*} [MeasurableSpace γ] (ρ : Measure γ)
    [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun x : ℕ → γ ↦ (x 0, fun m ↦ x (m + 1)))
      (Measure.infinitePi fun _ : ℕ ↦ ρ)
      (ρ.prod (Measure.infinitePi fun _ : ℕ ↦ ρ)) := by
  have hdisj : Disjoint (Set.range fun _ : Unit ↦ (0 : ℕ)) (Set.range Nat.succ) :=
    Set.disjoint_left.mpr fun _ ⟨_, ha⟩ ⟨m, hm⟩ ↦ Nat.succ_ne_zero m (hm.trans ha.symm)
  have hm0 : Measurable fun (x : ℕ → γ) (_ : Unit) ↦ x 0 :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply 0
  have h1 : MeasurePreserving
      (fun x : ℕ → γ ↦ (fun _ : Unit ↦ x 0, fun m : ℕ ↦ x (m + 1)))
      (Measure.infinitePi fun _ : ℕ ↦ ρ)
      (((Measure.infinitePi fun _ : ℕ ↦ ρ).map fun x (_ : Unit) ↦ x 0).prod
        (Measure.infinitePi fun _ : ℕ ↦ ρ)) :=
    ⟨hm0.prodMk (Measurable.of_eval fun m ↦ measurable_pi_apply (m + 1)),
      infinitePi_map_pair_comp (fun _ : ℕ ↦ ρ) (fun _ _ h ↦ Nat.succ.inj h) hdisj⟩
  refine (MeasurePreserving.prod ⟨measurable_pi_apply (), ?_⟩ (MeasurePreserving.id _)).comp h1
  rw [Measure.map_map (measurable_pi_apply ()) hm0]
  exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ ρ) 0

private lemma measurePreserving_four_rearr {α₁ α₂ β₁ β₂ : Type*} [MeasurableSpace α₁]
    [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    (μ₁ : Measure α₁) (μ₂ : Measure α₂) (ν₁ : Measure β₁) (ν₂ : Measure β₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    MeasurePreserving
      (fun q : (α₁ × α₂) × (β₁ × β₂) ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2)))
      ((μ₁.prod μ₂).prod (ν₁.prod ν₂)) ((μ₁.prod ν₁).prod (μ₂.prod ν₂)) :=
  ((measurePreserving_prodAssoc μ₁ ν₁ (μ₂.prod ν₂)).symm
    MeasurableEquiv.prodAssoc).comp <|
    ((MeasurePreserving.id μ₁).prod (measurePreserving_prodAssoc ν₁ μ₂ ν₂)).comp <|
      ((MeasurePreserving.id μ₁).prod
        ((Measure.measurePreserving_swap (μ := μ₂) (ν := ν₁)).prod
          (MeasurePreserving.id ν₂))).comp <|
        ((MeasurePreserving.id μ₁).prod
          ((measurePreserving_prodAssoc μ₂ ν₁ ν₂).symm MeasurableEquiv.prodAssoc)).comp
          (measurePreserving_prodAssoc μ₁ μ₂ (ν₁.prod ν₂))

private lemma markovKreinTransform_step_law {c : ℝ} (hc : 0 < c) {μ : Measure ℝ}
    (hμ : HasFiniteLogMoment μ) :
    ((betaMeasure 1 c).prod (μ.prod (markovKreinTransform c μ))).map
        (fun q : ℝ × ℝ × ℝ ↦ q.1 * q.2.1 + (1 - q.1) * q.2.2) =
      markovKreinTransform c μ := by
  let _ := hμ.isProbabilityMeasure
  let _ := isProbabilityMeasureBeta one_pos hc
  let _ := isProbabilityMeasure_markovKreinTransform hc hμ
  let α : Measure ℝ := ENNReal.ofReal c • μ
  have huniv : α univ = ENNReal.ofReal c := by simp [α]
  have hα0 : α univ ≠ 0 := by simp [huniv, hc]
  have hαfin : α univ < ∞ := by simp [huniv]
  let P := sethuramanSampleLaw α
  let _ := isProbabilityMeasure_sethuramanSampleLaw hα0 hαfin
  have hP_eq : P = (Measure.infinitePi fun _ : ℕ ↦ betaMeasure 1 c).prod
      (Measure.infinitePi fun _ : ℕ ↦ μ) := by
    dsimp [P]
    rw [sethuramanSampleLaw_def, show α.real univ = c by simp [measureReal_def, huniv, hc.le],
      show (α univ)⁻¹ • α = μ by
        rw [huniv, smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne'
          ENNReal.ofReal_ne_top, one_smul]]
  let splitMap (p : (ℕ → ℝ) × (ℕ → ℝ)) : (ℝ × ℝ) × ((ℕ → ℝ) × (ℕ → ℝ)) :=
    ((p.1 0, p.2 0), (fun m ↦ p.1 (m + 1), fun m ↦ p.2 (m + 1)))
  have hsplit_mp : MeasurePreserving splitMap P (((betaMeasure 1 c).prod μ).prod P) := by
    have hmp := (measurePreserving_four_rearr (betaMeasure 1 c)
      (Measure.infinitePi fun _ : ℕ ↦ betaMeasure 1 c) μ
      (Measure.infinitePi fun _ : ℕ ↦ μ)).comp
      ((infinitePi_split_zero_tail (betaMeasure 1 c)).prod (infinitePi_split_zero_tail μ))
    rwa [← hP_eq] at hmp
  let Yfn (p : (ℕ → ℝ) × (ℕ → ℝ)) : ℝ := dirichletMean (sethuramanMeasure p.1 p.2)
  have hYfn_m : Measurable Yfn := measurable_dirichletMean.comp measurable_sethuramanMeasure
  have hYfn_map : P.map Yfn = markovKreinTransform c μ := (markovKreinTransform_of_pos hc hμ).symm
  have hVl : ∀ n, HasLaw (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ p.1 n) (betaMeasure 1 c) P := fun n ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ betaMeasure 1 c) n).comp_hasLaw
      (⟨measurable_fst, by rw [hP_eq, Measure.map_fst_prod, measure_univ, one_smul]⟩ :
        MeasurePreserving Prod.fst P _).hasLaw
  have hp01 : ∀ᵐ p ∂P, ∀ n, p.1 n ∈ Ioo (0 : ℝ) 1 :=
    ae_all_iff.mpr fun n ↦ (ae_map_iff (hVl n).aemeasurable measurableSet_Ioo).mp
      ((hVl n).map_eq ▸ ae_mem_Ioo_betaMeasure 1 c)
  have hint_tail : ∀ᵐ p ∂P,
      Integrable id (sethuramanMeasure (fun m ↦ p.1 (m + 1)) (fun m ↦ p.2 (m + 1))) :=
    ((measurePreserving_snd (μ := (betaMeasure 1 c).prod μ) (ν := P)).comp
      hsplit_mp).quasiMeasurePreserving.ae
      (IsDirichletProcess.ae_integrable_id
        (isDirichletProcess_canonical_sethuramanMeasure hα0 hαfin) hc hμ)
  let stepFn : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.1 * q.2.1 + (1 - q.1) * q.2.2
  have hstep_m : Measurable stepFn := by dsimp [stepFn]; fun_prop
  let midMap : (ℝ × ℝ) × ((ℕ → ℝ) × (ℕ → ℝ)) → ℝ × ℝ × ℝ := fun r ↦ (r.1.1, r.1.2, Yfn r.2)
  have hmid_m : Measurable midMap :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (hYfn_m.comp measurable_snd))
  have hmid_law : (((betaMeasure 1 c).prod μ).prod P).map midMap =
      (betaMeasure 1 c).prod (μ.prod (markovKreinTransform c μ)) := by
    have h1 : (((betaMeasure 1 c).prod μ).prod P).map (Prod.map id Yfn) =
        ((betaMeasure 1 c).prod μ).prod (markovKreinTransform c μ) := by
      rw [← Measure.map_prod_map _ _ measurable_id hYfn_m, Measure.map_id, hYfn_map]
    rw [show midMap = MeasurableEquiv.prodAssoc ∘ Prod.map id Yfn from rfl,
      ← Measure.map_map MeasurableEquiv.prodAssoc.measurable (measurable_id.prodMap hYfn_m), h1,
      Measure.prodAssoc_prod]
  have hae_eq : Yfn =ᵐ[P] ((stepFn ∘ midMap) ∘ splitMap) := by
    filter_upwards [hp01, hint_tail] with p hp htail
    dsimp only [Yfn, stepFn, midMap, splitMap, Function.comp_apply]
    rw [dirichletMean_def, dirichletMean_def]
    change ∫ x, (id : ℝ → ℝ) x ∂sethuramanMeasure p.1 p.2 = _
    rw [sethuramanMeasure_eq_add_shift (fun n ↦ ⟨(hp n).1.le, (hp n).2.le⟩),
      integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        (htail.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (hp 0).1.le, ENNReal.toReal_ofReal (sub_nonneg.mpr (hp 0).2.le)]
    simp [smul_eq_mul]
  rw [← hmid_law, Measure.map_map hstep_m hmid_m, ← hsplit_mp.map_eq,
    Measure.map_map (hstep_m.comp hmid_m) hsplit_mp.measurable, Measure.map_congr hae_eq.symm,
    hYfn_map]

private lemma genStieltjesTransform_add_one_markovKreinTransform {c : ℝ} (hc : 0 < c)
    {μ : Measure ℝ} (hμ : HasFiniteLogMoment μ) {z : ℂ} (hz : 0 < z.im) :
    genStieltjesTransform (c + 1) (markovKreinTransform c μ) z =
      (-resolventTransform μ z) * genStieltjesTransform c (markovKreinTransform c μ) z := by
  let _ := hμ.isProbabilityMeasure
  let _ := isProbabilityMeasureBeta one_pos hc
  let η := markovKreinTransform c μ
  let _ : IsProbabilityMeasure η := isProbabilityMeasure_markovKreinTransform hc hμ
  let stepFn : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.1 * q.2.1 + (1 - q.1) * q.2.2
  have hstep : ((betaMeasure 1 c).prod (μ.prod η)).map stepFn = η :=
    markovKreinTransform_step_law hc hμ
  have hstep_c : Continuous stepFn := by dsimp [stepFn]; fun_prop
  have hcont_g : Continuous (fun y : ℝ ↦ (z - (y : ℂ)) ^ (-((c + 1 : ℝ) : ℂ))) :=
    continuous_iff_continuousAt.mpr fun y ↦
      (continuousAt_cpow_const (Or.inr (by simpa using hz.ne'))).comp
        (continuous_const.sub Complex.continuous_ofReal).continuousAt
  change genStieltjesTransform (c + 1) η z =
    (-resolventTransform μ z) * genStieltjesTransform c η z
  conv_lhs => rw [genStieltjesTransform_def, ← hstep]
  rw [integral_map hstep_c.measurable.aemeasurable hcont_g.aestronglyMeasurable]
  let F : ℝ → ℝ × ℝ → ℂ := fun v p ↦
    (z - ((v * p.1 + (1 - v) * p.2 : ℝ) : ℂ)) ^ (-((c + 1 : ℝ) : ℂ))
  have hF_int : Integrable (Function.uncurry F) ((betaMeasure 1 c).prod (μ.prod η)) :=
    Integrable.of_bound ((hcont_g.comp hstep_c).aestronglyMeasurable) (z.im ^ (-(c + 1))) <|
      ae_of_all _ fun q ↦ norm_cpow_neg_sub_le (by linarith) hz (stepFn q)
  change ∫ q : ℝ × ℝ × ℝ, Function.uncurry F q ∂(betaMeasure 1 c).prod (μ.prod η) = _
  rw [integral_prod (Function.uncurry F) hF_int]
  simp_rw [Function.uncurry_apply_pair]
  rw [integral_integral_swap hF_int]
  have hinner : ∀ᵐ p : ℝ × ℝ ∂μ.prod η,
      ∫ v : ℝ, F v p ∂betaMeasure 1 c =
        (z - (p.1 : ℂ))⁻¹ * (z - (p.2 : ℂ)) ^ (-(c : ℂ)) :=
    ae_of_all _ fun p ↦ by
      have hcongr : ∀ᵐ v : ℝ ∂betaMeasure 1 c,
          F v p = ((v : ℂ) * (z - (p.1 : ℂ)) + ((1 - v : ℝ) : ℂ) * (z - (p.2 : ℂ))) ^
            (-((c + 1 : ℝ) : ℂ)) :=
        (ae_mem_Ioo_betaMeasure 1 c).mono fun v _ ↦ by dsimp only [F]; congr 1; push_cast; ring
      rw [integral_congr_ae hcongr,
        integral_betaMeasure_cpow_convex hc (by simpa using hz) (by simpa using hz)]
  rw [integral_congr_ae hinner,
    integral_prod_mul (μ := μ) (ν := η) (fun x : ℝ ↦ (z - (x : ℂ))⁻¹)
      (fun y : ℝ ↦ (z - (y : ℂ)) ^ (-(c : ℂ))),
    ← genStieltjesTransform_def]
  congr 1; rw [resolventTransform_apply, ← integral_neg]
  exact integral_congr_ae
    (ae_of_all _ fun x ↦ by simp [PaperLib.MeasureTheory.resolvent_eq_neg_inv_sub])

/-- **Differential equation for the generalized Stieltjes transform of `markovKreinTransform`.** -/
theorem deriv_genStieltjesTransform_markovKreinTransform {c : ℝ} (hc : 0 < c) {μ : Measure ℝ}
    (hμ : HasFiniteLogMoment μ) {z : ℂ} (hz : 0 < z.im) :
    deriv (genStieltjesTransform c (markovKreinTransform c μ)) z =
      (c : ℂ) * resolventTransform μ z *
        genStieltjesTransform c (markovKreinTransform c μ) z := by
  let _ := isProbabilityMeasure_markovKreinTransform hc hμ
  rw [deriv_genStieltjesTransform hc.le hz,
    genStieltjesTransform_add_one_markovKreinTransform hc hμ hz]
  ring

/-- **The Markov--Krein Relation (Lijoi--Regazzini).** For every `c > 0`, every probability measure
`μ` on `ℝ` with finite logarithmic moment, and every `z` in the upper half-plane `0 < z.im`,
`genStieltjesTransform c (markovKreinTransform c μ) z = Complex.exp (-c * logPotential μ z)`. -/
theorem genStieltjesTransform_markovKreinTransform {c : ℝ} (hc : 0 < c) {μ : Measure ℝ}
    (hμ : HasFiniteLogMoment μ) {z : ℂ} (hz : 0 < z.im) :
    genStieltjesTransform c (markovKreinTransform c μ) z =
      Complex.exp (-(c : ℂ) * logPotential μ z) := by
  let _ := hμ.isProbabilityMeasure
  let η := markovKreinTransform c μ
  let _ : IsProbabilityMeasure η := isProbabilityMeasure_markovKreinTransform hc hμ
  let U : Set ℂ := {w : ℂ | 0 < w.im}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  let Q : ℂ → ℂ := fun w ↦
    genStieltjesTransform c η w * Complex.exp ((c : ℂ) * logPotential μ w)
  have hQ_deriv : ∀ w ∈ U, HasDerivAt Q 0 w := fun w hw ↦ by
    have hG : HasDerivAt (genStieltjesTransform c η)
        ((c : ℂ) * resolventTransform μ w * genStieltjesTransform c η w) w :=
      deriv_genStieltjesTransform_markovKreinTransform hc hμ hw ▸
        ((differentiableOn_genStieltjesTransform (τ := η) hc.le w hw).differentiableAt
          (hU_open.mem_nhds hw)).hasDerivAt
    have hE : HasDerivAt (fun u ↦ Complex.exp ((c : ℂ) * logPotential μ u))
        (-(c : ℂ) * resolventTransform μ w * Complex.exp ((c : ℂ) * logPotential μ w)) w := by
      convert ((hasDerivAt_logPotential hμ.integrable_log_one_add_abs hw).const_mul (c : ℂ)).cexp
        using 1; ring
    convert hG.mul hE using 1; ring
  have hQ_const : ∀ w ∈ U, Q z = Q w := fun w hw ↦
    hU_open.is_const_of_deriv_eq_zero
      (((convex_Ioi (0 : ℝ)).linear_preimage Complex.imCLM.toLinearMap).isPreconnected)
      (fun u hu ↦ (hQ_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hQ_deriv u hu).deriv) hz hw
  have hQ_lim : Tendsto (fun y : ℝ ↦ Q ((y : ℂ) * I)) atTop (𝓝 1) := by
    have hdiv := (tendsto_cpow_mul_genStieltjesTransform (τ := η) hc.le).div
      (tendsto_cpow_mul_exp_neg_mul_logPotential c hμ.integrable_log_one_add_abs) one_ne_zero
    rw [div_one] at hdiv; refine hdiv.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with y hy
    have hpow : ((y : ℂ) * I) ^ (c : ℂ) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr hy.out.ne') Complex.I_ne_zero)]
      exact Complex.exp_ne_zero _
    dsimp only [Q, Pi.div_def]
    rw [mul_div_mul_left _ _ hpow, div_eq_mul_inv, ← Complex.exp_neg]; congr 2; ring
  have hQz : Q z = 1 := tendsto_nhds_unique tendsto_const_nhds <| hQ_lim.congr' <| by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with y hy
    exact (hQ_const ((y : ℂ) * I) (by simpa [U] using hy.out)).symm
  have hid : genStieltjesTransform c η z = Q z * Complex.exp (-(c : ℂ) * logPotential μ z) := by
    dsimp only [Q]; rw [mul_assoc, ← Complex.exp_add,
      show (c : ℂ) * logPotential μ z + -(c : ℂ) * logPotential μ z = 0 by ring,
      Complex.exp_zero, mul_one]
  rw [hid, hQz, one_mul]

/-- The generalized Stieltjes transform of `markovKreinTransform c μ` never vanishes on the upper
half-plane `{z : ℂ | 0 < z.im}`. -/
theorem genStieltjesTransform_markovKreinTransform_ne_zero {c : ℝ} (hc : 0 < c) {μ : Measure ℝ}
    (hμ : HasFiniteLogMoment μ) {z : ℂ} (hz : 0 < z.im) :
    genStieltjesTransform c (markovKreinTransform c μ) z ≠ 0 := by
  rw [genStieltjesTransform_markovKreinTransform hc hμ hz]; exact Complex.exp_ne_zero _

/-- **Logarithmic derivative of `genStieltjesTransform c (markovKreinTransform c μ)`.** -/
theorem logDeriv_genStieltjesTransform_markovKreinTransform {c : ℝ} (hc : 0 < c)
    {μ : Measure ℝ} (hμ : HasFiniteLogMoment μ) {z : ℂ} (hz : 0 < z.im) :
    deriv (genStieltjesTransform c (markovKreinTransform c μ)) z /
        genStieltjesTransform c (markovKreinTransform c μ) z =
      (c : ℂ) * resolventTransform μ z := by
  rw [deriv_genStieltjesTransform_markovKreinTransform hc hμ hz,
    mul_div_cancel_right₀ _ (genStieltjesTransform_markovKreinTransform_ne_zero hc hμ hz)]

/-- **Injectivity of the Markov--Krein transform on `HasFiniteLogMoment` (Lijoi--Regazzini).** -/
theorem markovKreinTransform_injective {c : ℝ} (hc : 0 < c) {μ ν : Measure ℝ}
    (hμ : HasFiniteLogMoment μ) (hν : HasFiniteLogMoment ν)
    (heq : markovKreinTransform c μ = markovKreinTransform c ν) : μ = ν := by
  let _ := hμ.isProbabilityMeasure
  let _ := hν.isProbabilityMeasure
  refine _root_.MeasureTheory.Measure.ext_of_resolventTransform fun z hz ↦ ?_
  have h1 := logDeriv_genStieltjesTransform_markovKreinTransform hc hμ hz
  have h2 := logDeriv_genStieltjesTransform_markovKreinTransform hc hν hz
  rw [heq] at h1
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne') (h1.symm.trans h2)

/-- Characterization of `markovKreinTransform c μ` among probability measures via its generalized
Stieltjes transform on `{z : ℂ | 0 < z.im}`. -/
theorem eq_markovKreinTransform_iff_genStieltjesTransform {c : ℝ} (hc : 0 < c)
    {μ η : Measure ℝ} (hμ : HasFiniteLogMoment μ) [IsProbabilityMeasure η] :
    η = markovKreinTransform c μ ↔
      ∀ z : ℂ, 0 < z.im →
        genStieltjesTransform c η z = Complex.exp (-(c : ℂ) * logPotential μ z) := by
  let _ := isProbabilityMeasure_markovKreinTransform hc hμ
  refine ⟨fun h z hz ↦ h ▸ genStieltjesTransform_markovKreinTransform hc hμ hz, fun h ↦
    Measure.ext_of_genStieltjesTransform hc fun z hz ↦ by
      rw [h z hz, genStieltjesTransform_markovKreinTransform hc hμ hz]⟩

/-- **Logarithmic-derivative characterization of `markovKreinTransform` (Nakano).** If `η` is a
probability measure on `ℝ` whose generalized Stieltjes transform of order `c > 0` is nonvanishing
on `{z : ℂ | 0 < z.im}` with logarithmic derivative `c * resolventTransform μ`, then
`η = markovKreinTransform c μ`. -/
theorem eq_markovKreinTransform_of_logDeriv_genStieltjesTransform {c : ℝ} (hc : 0 < c)
    {μ η : Measure ℝ} (hμ : HasFiniteLogMoment μ) [IsProbabilityMeasure η]
    (hne : ∀ z : ℂ, 0 < z.im → genStieltjesTransform c η z ≠ 0)
    (hlogderiv : ∀ z : ℂ, 0 < z.im →
      deriv (genStieltjesTransform c η) z / genStieltjesTransform c η z =
        (c : ℂ) * resolventTransform μ z) :
    η = markovKreinTransform c μ := by
  let _ := hμ.isProbabilityMeasure
  exact (eq_markovKreinTransform_iff_genStieltjesTransform hc hμ).mpr <|
    genStieltjesTransform_eq_exp_neg_mul_logPotential hc.le hμ.integrable_log_one_add_abs hne
      hlogderiv

end MarkovKreinRelation

/-! ### Unit-interval slit-plane identity on `Complex.slitPlaneOne` -/

section SlitPlaneRelation

private lemma one_sub_mul_ofReal_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlaneOne) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : 1 - z * (x : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.one_sub_mem_slitPlane_iff_slitPlaneOne]
  simpa [Complex.real_smul, mul_comm] using
    Complex.starConvex_zero_slitPlaneOne hz (sub_nonneg.mpr hx.2) hx.1 (sub_add_cancel 1 x)

private lemma exists_ball_slitPlane_of_mem_slitPlaneOne {z₀ : ℂ}
    (hz₀ : z₀ ∈ Complex.slitPlaneOne) :
    ∃ δ > (0 : ℝ), ∀ p ∈ Metric.closedBall z₀ δ ×ˢ Icc (0 : ℝ) 1,
      1 - p.1 * (p.2 : ℂ) ∈ Complex.slitPlane := by
  have hsub_open : IsOpen {p : ℂ × ℝ | 1 - p.1 * (p.2 : ℂ) ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage
      (continuous_const.sub (continuous_fst.mul (Complex.continuous_ofReal.comp continuous_snd)))
  obtain ⟨u, v, hu_open, _, hz₀u, hIcc_v, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hsub_open
      (fun p hp ↦ one_sub_mul_ofReal_mem_slitPlane ((mem_singleton_iff.mp hp.1) ▸ hz₀) hp.2)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hu_open z₀ (hz₀u (mem_singleton z₀))
  exact ⟨r / 2, half_pos hr_pos, fun p hp ↦
    huv ⟨hr_sub (Metric.closedBall_subset_ball (half_lt_self hr_pos) hp.1), hIcc_v hp.2⟩⟩

private lemma differentiableOn_slitPlaneOne_integral_of_kernel {ν : Measure ℝ}
    [IsFiniteMeasure ν] (hν : ν (Icc (0 : ℝ) 1)ᶜ = 0) {K K' : ℂ → ℂ}
    (hK_meas : Measurable K) (hK'_meas : Measurable K')
    (hK_cont : ∀ u ∈ Complex.slitPlane, ContinuousAt K u)
    (hK'_cont : ∀ u ∈ Complex.slitPlane, ContinuousAt K' u)
    (hK_deriv : ∀ u ∈ Complex.slitPlane, HasDerivAt K (K' u) u) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∫ x : ℝ, K (1 - z * (x : ℂ)) ∂ν)
      Complex.slitPlaneOne := by
  have hae : ∀ᵐ x ∂ν, x ∈ Icc (0 : ℝ) 1 := by rwa [ae_iff]
  have hIcc_ne : (Icc (0 : ℝ) 1).Nonempty := nonempty_Icc.mpr zero_le_one
  intro z₀ hz₀
  obtain ⟨δ, hδ_pos, hK_slit⟩ := exists_ball_slitPlane_of_mem_slitPlaneOne hz₀
  let g : ℂ × ℝ → ℝ := fun p ↦ ‖-(p.2 : ℂ) * K' (1 - p.1 * (p.2 : ℂ))‖
  have hg_cont : ContinuousOn g (Metric.closedBall z₀ δ ×ˢ Icc (0 : ℝ) 1) := fun p hp ↦
    ((Complex.continuous_ofReal.comp continuous_snd).neg.continuousAt.mul
      (ContinuousAt.comp (f := fun q : ℂ × ℝ ↦ 1 - q.1 * (q.2 : ℂ))
        (hK'_cont _ (hK_slit p hp))
        (continuous_const.sub (continuous_fst.mul
          (Complex.continuous_ofReal.comp continuous_snd))).continuousAt)).norm.continuousWithinAt
  obtain ⟨p_max, -, hp_max⟩ := ((isCompact_closedBall z₀ δ).prod isCompact_Icc).exists_isMaxOn
    ((Metric.nonempty_closedBall.mpr hδ_pos.le).prod hIcc_ne) hg_cont
  let F : ℂ → ℝ → ℂ := fun w x ↦ K (1 - w * (x : ℂ))
  let F' : ℂ → ℝ → ℂ := fun w x ↦ -(x : ℂ) * K' (1 - w * (x : ℂ))
  have hF_meas (w : ℂ) : Measurable (F w) :=
    hK_meas.comp (measurable_const.sub (measurable_const.mul Complex.measurable_ofReal))
  have hF'_meas : AEStronglyMeasurable (F' z₀) ν := Measurable.aestronglyMeasurable <|
    Complex.measurable_ofReal.neg.mul
      (hK'_meas.comp (measurable_const.sub (measurable_const.mul Complex.measurable_ofReal)))
  have hF_int : Integrable (F z₀) ν := by
    obtain ⟨x₀, -, hx₀⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne (f := fun x ↦ ‖F z₀ x‖)
      fun x hx ↦ (ContinuousAt.comp (f := fun t : ℝ ↦ 1 - z₀ * (t : ℂ))
        (hK_cont _ (one_sub_mul_ofReal_mem_slitPlane hz₀ hx))
        (continuous_const.sub
          (continuous_const.mul Complex.continuous_ofReal)).continuousAt).norm.continuousWithinAt
    exact (integrable_const ‖F z₀ x₀‖).mono' (hF_meas z₀).aestronglyMeasurable
      (hae.mono fun x hx ↦ isMaxOn_iff.mp hx₀ x hx)
  have hdiff : ∀ᵐ x ∂ν, ∀ w ∈ Metric.ball z₀ δ, HasDerivAt (fun u ↦ F u x) (F' w x) w :=
    hae.mono fun x hx w hw ↦ by
      have hsub : HasDerivAt (fun u : ℂ ↦ 1 - u * (x : ℂ)) (-(x : ℂ)) w := by
        simpa using ((hasDerivAt_id' w).mul_const (x : ℂ)).const_sub (1 : ℂ)
      exact ((hK_deriv _ (hK_slit (w, x) ⟨Metric.ball_subset_closedBall hw, hx⟩)).comp
        w hsub).congr_deriv (by dsimp [F']; ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hδ_pos)
    (Eventually.of_forall fun w ↦ (hF_meas w).aestronglyMeasurable) hF_int hF'_meas
    (hae.mono fun x hx w hw ↦ isMaxOn_iff.mp hp_max (w, x) ⟨Metric.ball_subset_closedBall hw, hx⟩)
    (integrable_const _) hdiff).2.differentiableAt.differentiableWithinAt

private lemma log_one_sub_inv_mul_I_mul_eq {y : ℝ} (hy : 0 < y) (x : ℝ) :
    Complex.log (1 - (((y : ℂ) * I)⁻¹) * (x : ℂ)) =
      Complex.log ((y : ℂ) * I - (x : ℂ)) - Complex.log ((y : ℂ) * I) := by
  set a : ℂ := (y : ℂ) * I
  set u : ℂ := 1 - a⁻¹ * (x : ℂ)
  have ha : a ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne') Complex.I_ne_zero
  have hu_re : 0 < u.re := by
    rw [show u = 1 + ((x / y : ℝ) : ℂ) * I by
      dsimp [u, a]; rw [mul_inv, inv_I, Complex.ofReal_div]; ring]
    simp
  have hau : a * u = a - (x : ℂ) := by
    dsimp [u]; rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  rw [← hau,
    PaperLib.MeasureTheory.log_mul_pi_div_two_arg hy (by simp [a, Complex.real_smul]) hu_re,
    add_sub_cancel_left]

/-- **Unit-interval slit-plane Markov--Krein relation.** For `0 < c`, any probability measure `μ`
concentrated on `[0, 1]`, and any `z ∈ Complex.slitPlaneOne`,
`∫ y, (1 - z * y) ^ (-c) ∂(markovKreinTransform c μ) =`
`exp (-c * ∫ x, log (1 - z * x) ∂μ)`. -/
theorem integral_one_sub_mul_cpow_markovKreinTransform {c : ℝ} (hc : 0 < c) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hsupp : μ (Icc (0 : ℝ) 1)ᶜ = 0) {z : ℂ}
    (hz : z ∈ Complex.slitPlaneOne) :
    ∫ y : ℝ, (1 - z * (y : ℂ)) ^ (-(c : ℂ)) ∂markovKreinTransform c μ =
      Complex.exp (-(c : ℂ) * ∫ x : ℝ, Complex.log (1 - z * (x : ℂ)) ∂μ) := by
  have hμ_log : HasFiniteLogMoment μ := HasFiniteLogMoment.of_ae_mem_Icc (by rwa [ae_iff])
  let η := markovKreinTransform c μ
  let _ : IsProbabilityMeasure η := isProbabilityMeasure_markovKreinTransform hc hμ_log
  have hsupp_η : η (Icc (0 : ℝ) 1)ᶜ = 0 :=
    (markovKreinTransform_compl_Icc_eq_zero_iff hc hμ_log 0 1).mpr hsupp
  let f : ℂ → ℂ := fun w ↦ ∫ y : ℝ, (1 - w * (y : ℂ)) ^ (-(c : ℂ)) ∂η
  let g : ℂ → ℂ := fun w ↦
    Complex.exp (-(c : ℂ) * ∫ x : ℝ, Complex.log (1 - w * (x : ℂ)) ∂μ)
  have hf_an : AnalyticOnNhd ℂ f Complex.slitPlaneOne :=
    (differentiableOn_slitPlaneOne_integral_of_kernel hsupp_η
      (K := fun u ↦ u ^ (-(c : ℂ))) (K' := fun u ↦ -(c : ℂ) * u ^ (-(c : ℂ) - 1))
      (by fun_prop) (by fun_prop) (fun _ hu ↦ continuousAt_cpow_const hu)
      (fun _ hu ↦ continuousAt_const.mul (continuousAt_cpow_const hu))
      (fun u hu ↦ by simpa using (hasDerivAt_id' u).cpow_const (c := -(c : ℂ)) hu)).analyticOnNhd
      Complex.isOpen_slitPlaneOne
  have hg_an : AnalyticOnNhd ℂ g Complex.slitPlaneOne :=
    (((differentiableOn_slitPlaneOne_integral_of_kernel hsupp
      (K := Complex.log) (K' := Inv.inv) Complex.measurable_log measurable_inv
      (fun _ hu ↦ continuousAt_clog hu)
      (fun _ hu ↦ continuousAt_inv₀ (Complex.slitPlane_ne_zero hu))
      (fun u hu ↦ by simpa using (hasDerivAt_id' u).clog hu)).const_mul (-(c : ℂ))).cexp)
      |>.analyticOnNhd Complex.isOpen_slitPlaneOne
  have him_axis : ∀ y : ℝ, 0 < y →
      f (((y : ℂ) * I)⁻¹) = g (((y : ℂ) * I)⁻¹) := fun y hy ↦ by
    set a : ℂ := (y : ℂ) * I
    have ha : a ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne') Complex.I_ne_zero
    have ha_im : 0 < a.im := by simpa [a] using hy
    have hpt_f : ∀ t : ℝ, (1 - a⁻¹ * (t : ℂ)) ^ (-(c : ℂ)) =
        a ^ (c : ℂ) * (a - (t : ℂ)) ^ (-(c : ℂ)) := fun t ↦ by
      have hat_im : 0 < (a - (t : ℂ)).im := by simpa using ha_im
      have hat : a - (t : ℂ) ≠ 0 := fun h ↦ hat_im.ne' (by simp [h])
      have hu : 1 - a⁻¹ * (t : ℂ) ≠ 0 := fun h ↦ hat <| by
        have hm := congrArg (a * ·) h
        rwa [mul_zero, mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ ha, one_mul] at hm
      rw [Complex.cpow_def_of_ne_zero hu, Complex.cpow_def_of_ne_zero ha,
        Complex.cpow_def_of_ne_zero hat, ← Complex.exp_add,
        log_one_sub_inv_mul_I_mul_eq hy t]
      congr 1; ring
    have hf_val : f a⁻¹ = a ^ (c : ℂ) * genStieltjesTransform c η a := by
      dsimp only [f]; simp_rw [hpt_f]
      rw [_root_.MeasureTheory.integral_const_mul, genStieltjesTransform_def]
    have hsub_log : ∫ x : ℝ, Complex.log (1 - a⁻¹ * (x : ℂ)) ∂μ =
        logPotential μ a - Complex.log a := by
      have hpt : (fun x : ℝ ↦ Complex.log (1 - a⁻¹ * (x : ℂ))) =
          fun x : ℝ ↦ Complex.log (a - (x : ℂ)) - Complex.log a :=
        funext (log_one_sub_inv_mul_I_mul_eq hy)
      rw [hpt, integral_sub (integrable_log_sub hμ_log.integrable_log_one_add_abs ha_im)
        (integrable_const _), logPotential_def, integral_const, probReal_univ, one_smul]
    have hg_val : g a⁻¹ = a ^ (c : ℂ) * Complex.exp (-(c : ℂ) * logPotential μ a) := by
      dsimp only [g]; rw [hsub_log, Complex.cpow_def_of_ne_zero ha, ← Complex.exp_add]
      congr 1; ring
    rw [hf_val, hg_val, genStieltjesTransform_markovKreinTransform hc hμ_log ha_im]
  let zseq : ℕ → ℂ := fun n ↦ ((((n : ℝ) + 1 : ℝ) : ℂ) * I)⁻¹
  have hzseq_lim : Tendsto zseq atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr'
        (Eventually.of_forall fun n ↦ ?_)
    dsimp only [zseq, Pi.div_def]
    rw [norm_inv, norm_mul, Complex.norm_real, norm_I, mul_one,
      Real.norm_of_nonneg (by positivity), one_div]
  have hzseq_nhds : Tendsto zseq atTop (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within zseq hzseq_lim
      (Eventually.of_forall fun n ↦
        inv_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero))
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), f w = g w :=
    hzseq_nhds.frequently <| Filter.Frequently.of_forall fun n ↦
      him_axis ((n : ℝ) + 1) (by positivity)
  exact hf_an.eqOn_of_preconnected_of_frequently_eq hg_an
    Complex.isConnected_slitPlaneOne.isPreconnected Complex.zero_mem_slitPlaneOne hfreq hz

end SlitPlaneRelation

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Concrete `[Nontrivial]` non-fixed-point witness.** For the symmetric two-point Bernoulli law
`μ = 2⁻¹ • δ_0 + 2⁻¹ • δ_1`, `markovKreinTransform 1 μ ≠ μ` (verified by explicit evaluation of
`genStieltjesTransform` at `I`). -/
theorem markovKreinTransform_one_twoPoint_ne_self :
    let μ : Measure ℝ :=
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1
    IsProbabilityMeasure μ ∧ HasFiniteLogMoment μ ∧ markovKreinTransform 1 μ ≠ μ := by
  intro μ
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    simpa [one_div] using ENNReal.add_halves (1 : ℝ≥0∞)⟩
  let _ := hprob
  have hsupp : μ (Icc (0 : ℝ) 1)ᶜ = 0 := by
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ measurableSet_Icc.compl,
      smul_eq_mul]
    rw [indicator_of_notMem (by simp : (0 : ℝ) ∉ (Icc (0 : ℝ) 1)ᶜ),
      indicator_of_notMem (by simp : (1 : ℝ) ∉ (Icc (0 : ℝ) 1)ᶜ)]; simp
  have hlog : HasFiniteLogMoment μ := HasFiniteLogMoment.of_ae_mem_Icc (by rwa [ae_iff])
  refine ⟨hprob, hlog, fun heq ↦ ?_⟩
  have hG_mk := genStieltjesTransform_markovKreinTransform one_pos hlog (z := I) (by simp)
  rw [heq] at hG_mk
  have hint_sub : ∀ f : ℝ → ℂ,
      ∫ x, f x ∂μ = (2 : ℂ)⁻¹ * f 0 + (2 : ℂ)⁻¹ * f 1 := fun f ↦ by
    change ∫ x, f x
        ∂((2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1) = _
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
      ((integrable_dirac (by simp)).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    simp [Complex.real_smul]
  have hI1 : I - 1 ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp at this
  have hG_val : genStieltjesTransform 1 μ I = -(1 / 4 : ℂ) - (3 / 4 : ℂ) * I := by
    rw [genStieltjesTransform_def, hint_sub (fun x : ℝ ↦ (I - (x : ℂ)) ^ (-((1 : ℝ) : ℂ)))]
    simp only [Complex.ofReal_zero, sub_zero, Complex.ofReal_one, Complex.cpow_neg_one]
    have hinv1 : (I - 1)⁻¹ = -(1 / 2 : ℂ) - (1 / 2 : ℂ) * I :=
      mul_right_cancel₀ hI1 <| by
        rw [inv_mul_cancel₀ hI1, show (-(1 / 2 : ℂ) - (1 / 2 : ℂ) * I) * (I - 1) =
          (1 / 2 : ℂ) - (1 / 2 : ℂ) * (I * I) by ring, Complex.I_mul_I]; ring
    rw [inv_I, hinv1]; ring
  have hnorm_G : (‖genStieltjesTransform 1 μ I‖ ^ 2) ^ 2 = 25 / 64 := by
    rw [hG_val, Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re, neg_re, div_ofNat_re, one_re, mul_re, I_re, div_ofNat_im, one_im, I_im,
      sub_im, neg_im, mul_im]; norm_num
  have hLP_val : logPotential μ I =
      (2 : ℂ)⁻¹ * Complex.log I + (2 : ℂ)⁻¹ * Complex.log (I - 1) := by
    rw [logPotential_def, hint_sub (fun x : ℝ ↦ Complex.log (I - (x : ℂ)))]; simp
  have hnorm_rhs :
      (‖Complex.exp (-((1 : ℝ) : ℂ) * logPotential μ I)‖ ^ 2) ^ 2 = 1 / 2 := by
    rw [Complex.ofReal_one, hLP_val]
    set E : ℂ := Complex.exp (-(1 : ℂ) *
      ((2 : ℂ)⁻¹ * Complex.log I + (2 : ℂ)⁻¹ * Complex.log (I - 1)))
    have hexp_sq : E * E = (I * (I - 1))⁻¹ := by
      dsimp only [E]
      rw [← Complex.exp_add,
        show -(1 : ℂ) * ((2 : ℂ)⁻¹ * Complex.log I + (2 : ℂ)⁻¹ * Complex.log (I - 1)) +
          -(1 : ℂ) * ((2 : ℂ)⁻¹ * Complex.log I + (2 : ℂ)⁻¹ * Complex.log (I - 1)) =
            -(Complex.log I + Complex.log (I - 1)) by ring,
        Complex.exp_neg, Complex.exp_add, Complex.exp_log Complex.I_ne_zero,
        Complex.exp_log hI1, mul_inv]
    have hnorm_prod : ‖I * (I - 1)‖ = Real.sqrt 2 := by
      rw [norm_mul, norm_I, one_mul, Complex.norm_def, Complex.normSq_apply]; simp; norm_num
    have hsq := congrArg (‖·‖) hexp_sq
    rw [norm_mul, ← sq, norm_inv, hnorm_prod] at hsq
    have h4 : (‖E‖ ^ 2) ^ 2 = ((Real.sqrt 2)⁻¹) ^ 2 := congrArg (fun r : ℝ ↦ r ^ 2) hsq
    rw [inv_pow, Real.sq_sqrt (by norm_num)] at h4
    norm_num at h4 ⊢; exact h4
  have h4_eq : (‖genStieltjesTransform 1 μ I‖ ^ 2) ^ 2 =
      (‖Complex.exp (-((1 : ℝ) : ℂ) * logPotential μ I)‖ ^ 2) ^ 2 := by rw [hG_mk]
  linarith [hnorm_G, hnorm_rhs, h4_eq]

/- Concrete separation witness: injectivity of `markovKreinTransform` separates distinct
finite-log-moment probability laws (`Measure.dirac 0` and `Measure.dirac 1`). -/
example {c : ℝ} (hc : 0 < c) :
    markovKreinTransform c (Measure.dirac 0) ≠ markovKreinTransform c (Measure.dirac 1) := by
  intro heq
  have h01 : (Measure.dirac (0 : ℝ)) = Measure.dirac 1 :=
    markovKreinTransform_injective hc (hasFiniteLogMoment_dirac 0) (hasFiniteLogMoment_dirac 1) heq
  have heval := congrArg (fun ν : Measure ℝ ↦ ν ({0} : Set ℝ)) h01
  simp at heval

end Witnesses

end PaperLib.ProbabilityTheory

module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.CDF
public import TauCeti.Probability.Distributions.Stable.Basic

import PaperLib.Analysis.SpecialFunctions.SineIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Stable.Exponent
import TauCeti.Probability.Distributions.Stable.PDF

/-!
# Spectrally Negative 1-Stable Law, Slow-Variation Step Bridges, and Cauchy Tail Kernel

This module defines the canonical spectrally negative $1$-stable probability measure
`ProbabilityTheory.spectrallyNegOneStableMeasure` on $\mathbb{R}$ with characteristic function
$t \mapsto \exp(i t \log |t| - \frac{\pi}{2} |t|)$, proves the trigonometric Euler–Mascheroni and
Dirichlet improper integral identities, establishes Borel-measurable step-function replacements
for monotone and antitone sequences governed by possibly non-measurable slowly varying functions,
derives Cauchy norming-scale divergence, truncated-mean dominance, and Potter tail bounds without
measurability assumptions on the slowly varying factor, and proves the truncated Fubini tail-layer
representation for bounded smooth oscillators under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.spectrallyNegOneStableMeasure`,
  `ProbabilityTheory.spectrallyNegOneStableMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_spectrallyNegOneStableMeasure`,
  `ProbabilityTheory.instIsProbabilityMeasureSpectrallyNegOneStableMeasure`,
  `ProbabilityTheory.charFun_spectrallyNegOneStableMeasure`,
  `ProbabilityTheory.charFun_spectrallyNegOneStableMeasure_map_neg`,
  `ProbabilityTheory.charFun_spectrallyNegOneStableMeasure_one`,
  `ProbabilityTheory.norm_charFun_spectrallyNegOneStableMeasure`,
  `ProbabilityTheory.norm_charFun_spectrallyNegOneStableMeasure_one_lt_one`,
  `ProbabilityTheory.spectrallyNegOneStableMeasure_map_neg_ne_self`,
  `ProbabilityTheory.continuous_cdf_spectrallyNegOneStableMeasure`: canonical spectrally negative
  $1$-stable law, characteristic function, reflection, norm decay, strict asymmetry, and continuous
  cumulative distribution function.
* `ProbabilityTheory.tendsto_integral_cos_sub_one_add_cos_div`,
  `ProbabilityTheory.tendsto_integral_sin_div_eq_pi_div_two`,
  `ProbabilityTheory.tendsto_integral_cos_sub_one_add_cos_div_of_pos`: trigonometric
  Euler–Mascheroni and Dirichlet improper integral limits.
* `ProbabilityTheory.isRegularlyVarying_floor_of_monotone`,
  `ProbabilityTheory.exists_measurable_isSlowlyVarying_of_monotone_nat_equiv`,
  `ProbabilityTheory.exists_measurable_isSlowlyVarying_of_antitone_nat_div_equiv`,
  `ProbabilityTheory.exists_measurable_isSlowlyVarying_tail_equiv`,
  `ProbabilityTheory.tail_lt_isEquivalent_measurable`,
  `ProbabilityTheory.tail_le_isEquivalent_measurable`,
  `ProbabilityTheory.tendsto_id_mul_tail_div`: monotone and antitone step-function
  regular/slow-variation bridges eliminating measurability hypotheses on $\ell$, together with
  continuous-threshold tail equivalences.
* `ProbabilityTheory.tendsto_cauchyScale_atTop`,
  `ProbabilityTheory.tendsto_cauchyScale_div_phi`,
  `ProbabilityTheory.eventually_potter_tail_bound`: Cauchy norming-scale divergence,
  truncated-mean dominance, and uniform Potter tail bounds.
* `ProbabilityTheory.integral_sub_integral_tail_le`: truncated Fubini tail-layer representation
  for bounded continuously differentiable functions of $\mathbb{N}$-valued random variables.

## References

* Laura Eslava, Sergio I. López, Marco L. Ortiz, *A degree-biased cutting process for random
  recursive trees*, arXiv:2408.05168 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Real
open scoped Asymptotics ENNReal Interval NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Canonical Spectrally Negative 1-Stable Law -/

/-- Canonical spectrally negative $1$-stable probability measure on $\mathbb{R}$, given in Nolan's
$S_0$ parameterization by shape $\alpha = 1$, skewness $\beta = -1$, scale $\pi / 2$, and location
$-\log(\pi / 2)$ (so that its $S_1$ location is $0$). -/
noncomputable def spectrallyNegOneStableMeasure : Measure ℝ :=
  TauCeti.Probability.stableMeasure 1 (-1) ⟨Real.pi / 2, Real.pi_div_two_pos.le⟩
    (-Real.log (Real.pi / 2))

/-- Definitional expansion of `ProbabilityTheory.spectrallyNegOneStableMeasure`. -/
theorem spectrallyNegOneStableMeasure_def :
    spectrallyNegOneStableMeasure =
      TauCeti.Probability.stableMeasure 1 (-1) ⟨Real.pi / 2, Real.pi_div_two_pos.le⟩
        (-Real.log (Real.pi / 2)) := by
  rfl

/-- `ProbabilityTheory.spectrallyNegOneStableMeasure` is a Borel probability measure on
$\mathbb{R}$. -/
theorem isProbabilityMeasure_spectrallyNegOneStableMeasure :
    IsProbabilityMeasure spectrallyNegOneStableMeasure :=
  TauCeti.Probability.isProbabilityMeasure_stableMeasure ⟨one_pos, one_le_two⟩
    (by norm_num : |(-1 : ℝ)| ≤ 1) _ _

/-- Typeclass instance witnessing that `spectrallyNegOneStableMeasure` is a probability measure. -/
noncomputable instance instIsProbabilityMeasureSpectrallyNegOneStableMeasure :
    IsProbabilityMeasure spectrallyNegOneStableMeasure :=
  isProbabilityMeasure_spectrallyNegOneStableMeasure

/-- Characteristic function of `spectrallyNegOneStableMeasure`:
$\varphi(t) = \exp(i t \log |t| - \frac{\pi}{2} |t|)$ for all $t \in \mathbb{R}$. -/
theorem charFun_spectrallyNegOneStableMeasure (t : ℝ) :
    charFun spectrallyNegOneStableMeasure t =
      Complex.exp (Complex.I * t * Real.log |t| - (Real.pi / 2 : ℝ) * |t|) := by
  let s : ℝ≥0 := ⟨Real.pi / 2, Real.pi_div_two_pos.le⟩
  have hs_coe : (s : ℝ) = Real.pi / 2 := rfl
  have hcf := TauCeti.Probability.charFun_stableMeasure (α := 1) (β := -1)
    ⟨one_pos, one_le_two⟩ (by norm_num : |(-1 : ℝ)| ≤ 1) s (-Real.log (Real.pi / 2)) t
  change charFun (TauCeti.Probability.stableMeasure 1 (-1) s (-Real.log (Real.pi / 2))) t = _
  rw [hcf, TauCeti.Probability.stableCharacteristicExponent_add_location_eq_s1_one,
    TauCeti.Probability.stableS1Location_one, hs_coe]
  have hs1 : -Real.log (Real.pi / 2) - 2 / Real.pi * (-1) * (Real.pi / 2) *
      Real.log (Real.pi / 2) = 0 := by field_simp [Real.pi_ne_zero]; ring
  rw [hs1, zero_mul, zero_sub, abs_mul, abs_of_pos Real.pi_div_two_pos]
  congr 1; apply Complex.ext
  · simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  · simp [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]

/-- Characteristic function of the reflected spectrally negative $1$-stable law:
$t \mapsto \exp(-i t \log |t| - \frac{\pi}{2} |t|)$. -/
theorem charFun_spectrallyNegOneStableMeasure_map_neg (t : ℝ) :
    charFun (spectrallyNegOneStableMeasure.map Neg.neg) t =
      Complex.exp (-Complex.I * t * Real.log |t| - (Real.pi / 2 : ℝ) * |t|) := by
  have hneg : (Neg.neg : ℝ → ℝ) = fun x ↦ 0 + (-1 : ℝ) * x := by ext x; ring
  rw [hneg, TauCeti.Probability.charFun_map_affine]
  simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul, neg_one_mul,
    charFun_spectrallyNegOneStableMeasure, abs_neg, Complex.ofReal_neg]
  congr 1; ring

/-- At unit frequency $t = 1$, the characteristic function of `spectrallyNegOneStableMeasure`
evaluates to the real value $\exp(-\pi / 2)$. -/
theorem charFun_spectrallyNegOneStableMeasure_one :
    charFun spectrallyNegOneStableMeasure 1 = Complex.exp (-(Real.pi / 2 : ℝ)) := by
  rw [charFun_spectrallyNegOneStableMeasure]
  simp

/-- Modulus of the characteristic function of `spectrallyNegOneStableMeasure`:
$\|\varphi(t)\| = \exp(-\frac{\pi}{2} |t|)$ for all $t \in \mathbb{R}$. -/
theorem norm_charFun_spectrallyNegOneStableMeasure (t : ℝ) :
    ‖charFun spectrallyNegOneStableMeasure t‖ = Real.exp (-(Real.pi / 2) * |t|) := by
  rw [charFun_spectrallyNegOneStableMeasure, Complex.norm_exp]
  congr 1
  simp [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]

/-- At unit frequency $t = 1$, the characteristic function of `spectrallyNegOneStableMeasure` has
modulus $\exp(-\pi / 2) < 1$. -/
theorem norm_charFun_spectrallyNegOneStableMeasure_one_lt_one :
    ‖charFun spectrallyNegOneStableMeasure 1‖ < 1 := by
  rw [norm_charFun_spectrallyNegOneStableMeasure, abs_one, mul_one, Real.exp_lt_one_iff]
  linarith [Real.pi_pos]

/-- `spectrallyNegOneStableMeasure` is strictly asymmetric: its pushforward under negation does
not equal itself. -/
theorem spectrallyNegOneStableMeasure_map_neg_ne_self :
    spectrallyNegOneStableMeasure.map Neg.neg ≠ spectrallyNegOneStableMeasure := by
  intro heq
  let t : ℝ := Real.exp (-1)
  have ht_pos : 0 < t := Real.exp_pos (-1)
  have hcf := congr_arg (fun μ : Measure ℝ ↦ (charFun μ t).im) heq
  rw [charFun_spectrallyNegOneStableMeasure_map_neg, charFun_spectrallyNegOneStableMeasure,
    abs_of_pos ht_pos, Real.log_exp] at hcf
  have hre1 : (-Complex.I * (t : ℂ) * ((-1 : ℝ) : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * (t : ℂ)).re =
      -(Real.pi / 2) * t := by
    simp [Complex.sub_re, Complex.mul_re]
  have him1 : (-Complex.I * (t : ℂ) * ((-1 : ℝ) : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * (t : ℂ)).im =
      t := by
    simp [Complex.sub_im, Complex.mul_im]
  have hre2 : (Complex.I * (t : ℂ) * ((-1 : ℝ) : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * (t : ℂ)).re =
      -(Real.pi / 2) * t := by
    simp [Complex.sub_re, Complex.mul_re]
  have him2 : (Complex.I * (t : ℂ) * ((-1 : ℝ) : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * (t : ℂ)).im =
      -t := by
    simp [Complex.sub_im, Complex.mul_im]
  rw [Complex.exp_im, Complex.exp_im, hre1, him1, hre2, him2, Real.sin_neg] at hcf
  have ht_lt_pi : t < Real.pi :=
    (Real.exp_lt_one_iff.mpr (by norm_num)).trans (one_lt_two.trans_le Real.two_le_pi)
  have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht_pos ht_lt_pi
  have hexp_pos : 0 < Real.exp (-(Real.pi / 2) * t) := Real.exp_pos _
  nlinarith

/-- The cumulative distribution function of `spectrallyNegOneStableMeasure` is continuous on
$\mathbb{R}$. -/
theorem continuous_cdf_spectrallyNegOneStableMeasure :
    Continuous (cdf spectrallyNegOneStableMeasure) := by
  let s : ℝ≥0 := ⟨Real.pi / 2, Real.pi_div_two_pos.le⟩
  have hs : 0 < s := by rw [← NNReal.coe_pos]; exact Real.pi_div_two_pos
  have _ : IsProbabilityMeasure
      (TauCeti.Probability.stableMeasure 1 (-1) s (-Real.log (Real.pi / 2))) :=
    isProbabilityMeasure_spectrallyNegOneStableMeasure
  have hdens := TauCeti.Probability.stableMeasure_eq_withDensity_ofReal 1 (-1) hs
    (-Real.log (Real.pi / 2))
  exact continuous_iff_continuousAt.mpr fun _ ↦
    (TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hdens
      (TauCeti.Probability.continuous_stablePDFReal 1 (-1) s _).measurable.aemeasurable
      (ae_of_all _ fun y ↦ TauCeti.Probability.stablePDFReal_nonneg 1 (-1) s _ y)
      (TauCeti.Probability.continuous_stablePDFReal 1 (-1) s _).continuousAt).continuousAt

/-! ### 2. Trigonometric Euler–Mascheroni and Dirichlet Improper Integrals -/

/-- Trigonometric Euler–Mascheroni improper integral identity:
$\int_0^1 \frac{\cos u - 1}{u}\,du + \lim_{R \to +\infty} \int_1^R \frac{\cos u}{u}\,du
= -\gamma$. -/
theorem tendsto_integral_cos_sub_one_add_cos_div :
    Tendsto
      (fun R : ℝ ↦
        (∫ u in (0 : ℝ)..1, (Real.cos u - 1) / u) + ∫ u in (1 : ℝ)..R, Real.cos u / u)
      atTop (𝓝 (-Real.eulerMascheroniConstant)) := by
  have h01 : ∫ u in (0 : ℝ)..1, (Real.cos u - 1) / u = -Real.modifiedCosineIntegral 1 := by
    rw [Real.modifiedCosineIntegral_eq_integral, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have htail : Tendsto (fun R : ℝ ↦ ∫ u in (1 : ℝ)..R, Real.cos u / u) atTop
      (𝓝 (-Real.cosineIntegral 1)) := by
    simpa only [neg_neg] using
      (Real.tendsto_neg_integral_cos_div_eq_cosineIntegral zero_lt_one).neg
  have hlim : -Real.modifiedCosineIntegral 1 + (-Real.cosineIntegral 1) =
      -Real.eulerMascheroniConstant := by
    rw [Real.cosineIntegral_of_pos zero_lt_one, Real.log_one, add_zero]; ring
  rw [h01, ← hlim]
  exact tendsto_const_nhds.add htail

/-- Dirichlet sine improper integral identity:
$\lim_{R \to +\infty} \int_0^R \frac{\sin u}{u}\,du = \frac{\pi}{2}$. -/
theorem tendsto_integral_sin_div_eq_pi_div_two :
    Tendsto (fun R : ℝ ↦ ∫ u in (0 : ℝ)..R, Real.sin u / u) atTop (𝓝 (Real.pi / 2)) :=
  Real.tendsto_sineIntegral_atTop.congr fun R ↦ Real.sineIntegral_eq_integral_sin_div R

private lemma intervalIntegrable_cos_sub_one_div (a b : ℝ) :
    IntervalIntegrable (fun w ↦ (Real.cos w - 1) / w) volume a b := by
  rw [show (fun w : ℝ ↦ (Real.cos w - 1) / w) = fun w ↦ -((1 - Real.cos w) / w) by ext; ring]
  exact (Real.intervalIntegrable_one_sub_cos_div a b).neg

private lemma intervalIntegrable_cos_div_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun w ↦ Real.cos w / w) volume a b :=
  (Real.continuous_cos.continuousOn.div continuousOn_id fun _ hw ↦
    ((lt_min ha hb).trans_le (mem_uIcc.mp hw |>.elim
      (fun h ↦ (min_le_left _ _).trans h.1)
      (fun h ↦ (min_le_right _ _).trans h.1))).ne').intervalIntegrable

/-- Shifted trigonometric Euler–Mascheroni improper integral identity at split point $t > 0$:
$\int_0^t \frac{\cos w - 1}{w}\,dw + \lim_{K \to +\infty} \int_t^K \frac{\cos w}{w}\,dw
= -\gamma - \log t$. -/
theorem tendsto_integral_cos_sub_one_add_cos_div_of_pos {t : ℝ} (ht : 0 < t) :
    Tendsto (fun K : ℝ ↦ (∫ w in (0 : ℝ)..t, (Real.cos w - 1) / w) + ∫ w in t..K, Real.cos w / w)
      atTop (𝓝 (-Real.eulerMascheroniConstant - Real.log t)) := by
  have hint_inv : IntervalIntegrable (fun w : ℝ ↦ w⁻¹) volume 1 t :=
    intervalIntegral.intervalIntegrable_inv (fun _ hw ↦
      ((lt_min zero_lt_one ht).trans_le (mem_uIcc.mp hw |>.elim
        (fun h ↦ (min_le_left _ _).trans h.1)
        (fun h ↦ (min_le_right _ _).trans h.1))).ne') continuousOn_id
  have h1t : ∫ w in (1 : ℝ)..t, (Real.cos w - 1) / w =
      (∫ w in (1 : ℝ)..t, Real.cos w / w) - Real.log t := by
    rw [show (fun w : ℝ ↦ (Real.cos w - 1) / w) = fun w ↦ Real.cos w / w - w⁻¹ by ext; ring,
      intervalIntegral.integral_sub (intervalIntegrable_cos_div_of_pos zero_lt_one ht) hint_inv,
      integral_inv_of_pos zero_lt_one ht, div_one]
  refine (tendsto_integral_cos_sub_one_add_cos_div.sub_const (Real.log t)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with K hK
  have hadj1 := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_cos_sub_one_div 0 1) (intervalIntegrable_cos_sub_one_div 1 t)).symm
  have hadj2 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_cos_div_of_pos zero_lt_one ht) (intervalIntegrable_cos_div_of_pos ht hK)
  rw [hadj1, h1t]; linarith

/-! ### 3. Monotone and Antitone Step-Function Slow-Variation Measurability Bridges -/

section StepBridge

private lemma tendsto_div_mul_nat_of_isRegularlyVarying {u : ℕ → ℝ} {f : ℝ → ℝ} {ρ : ℝ}
    (hf : Asymptotics.IsRegularlyVarying f ρ) (hu : u ~[atTop] fun n : ℕ ↦ f (n : ℝ))
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    Tendsto (fun s : ℕ ↦ u (p * s) / u (q * s)) atTop (𝓝 (((p : ℝ) / (q : ℝ)) ^ ρ)) := by
  have hmul_top : ∀ {m : ℕ}, 0 < m → Tendsto (fun s : ℕ ↦ m * s) atTop atTop := fun hm ↦
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun s hs ↦ hs.trans (Nat.le_mul_of_pos_left s hm)⟩
  have h_uf : Tendsto (fun n : ℕ ↦ u n / f (n : ℝ)) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one
      (tendsto_natCast_atTop_atTop.eventually hf.eventually_ne_zero)).mp hu
  have h_up := h_uf.comp (hmul_top hp)
  have h_uq_inv : Tendsto (fun s : ℕ ↦ (u (q * s) / f ((q * s : ℕ) : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa only [Function.comp_apply, inv_one] using (h_uf.comp (hmul_top hq)).inv₀ one_ne_zero
  have hpq_pos : 0 < (p : ℝ) / (q : ℝ) := div_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hq)
  have h_f_rat := (hf.tendsto_div hpq_pos).comp (tendsto_natCast_atTop_atTop.comp (hmul_top hq))
  have hprod := (h_up.mul h_f_rat).mul h_uq_inv
  rw [one_mul, mul_one] at hprod
  have hu_pos : ∀ᶠ n : ℕ in atTop, 0 < u n :=
    hu.eventually_pos (tendsto_natCast_atTop_atTop.eventually hf.eventually_pos)
  refine hprod.congr' ?_
  filter_upwards [(hmul_top hp).eventually
      (tendsto_natCast_atTop_atTop.eventually hf.eventually_ne_zero),
    (hmul_top hq).eventually (tendsto_natCast_atTop_atTop.eventually hf.eventually_ne_zero),
    (hmul_top hq).eventually hu_pos] with s hfp hfq huq
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hpq_eq : ((p : ℝ) / (q : ℝ)) * ((q * s : ℕ) : ℝ) = ((p * s : ℕ) : ℝ) := by
    push_cast; field_simp [hq0]
  dsimp only [Function.comp_apply] at hfp hfq ⊢
  rw [hpq_eq]
  field_simp [hfp, hfq, huq.ne']

/-- If a monotone sequence $u : \mathbb{N} \to \mathbb{R}$ is asymptotically equivalent along
$\mathbb{N}$ to $n \mapsto f(n)$ for a (not necessarily measurable) regularly varying function $f$
of index $\rho$, then the Borel-measurable step function $x \mapsto u(\lfloor x \rfloor_+)$ is
itself regularly varying of index $\rho$ on $\mathbb{R}$. -/
theorem isRegularlyVarying_floor_of_monotone {u : ℕ → ℝ} (hu_mono : Monotone u)
    {f : ℝ → ℝ} {ρ : ℝ} (hf : Asymptotics.IsRegularlyVarying f ρ)
    (hu : u ~[atTop] fun n : ℕ ↦ f (n : ℝ)) :
    Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ u ⌊x⌋₊) ρ := by
  have hu_pos : ∀ᶠ n : ℕ in atTop, 0 < u n :=
    hu.eventually_pos (tendsto_natCast_atTop_atTop.eventually hf.eventually_pos)
  refine ⟨tendsto_nat_floor_atTop.eventually hu_pos, fun c hc ↦ ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  let a₁ : ℕ → ℝ := fun M ↦ (⌊c * (M : ℝ)⌋₊ : ℝ) / ((M + 1 : ℕ) : ℝ)
  let a₂ : ℕ → ℝ := fun M ↦ ((⌊c * ((M + 1 : ℕ) : ℝ)⌋₊ + 1 : ℕ) : ℝ) / (M : ℝ)
  have h_rat1 : Tendsto (fun M : ℕ ↦ ((M + 1 : ℕ) : ℝ) / (M : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun M : ℕ ↦ 1 + (M : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at h0
    refine h0.congr' (eventually_ge_atTop 1 |>.mono fun M hM ↦ ?_)
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hM0]
  have ha₁_lim : Tendsto a₁ atTop (𝓝 c) := by
    have hfl := (tendsto_nat_floor_mul_div_atTop hc.le).comp tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun M : ℕ ↦ (((M + 1 : ℕ) : ℝ) / (M : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa only [Function.comp_apply, inv_one] using h_rat1.inv₀ one_ne_zero
    have hprod := hfl.mul hinv; rw [mul_one] at hprod
    refine hprod.congr' (eventually_ge_atTop 1 |>.mono fun M hM ↦ ?_)
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [a₁, Function.comp_apply]; field_simp [hM0]
  have ha₂_lim : Tendsto a₂ atTop (𝓝 c) := by
    have hfl := (tendsto_nat_floor_mul_div_atTop hc.le).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hprod := (hfl.mul h_rat1).add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_one, add_zero] at hprod
    refine hprod.congr' (eventually_ge_atTop 1 |>.mono fun M hM ↦ ?_)
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hM1 : ((M + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [a₂, Function.comp_apply]; push_cast; field_simp [hM0, hM1]
  have hc_rpow : ContinuousAt (fun z : ℝ ↦ z ^ ρ) c :=
    Real.continuousAt_rpow_const c ρ (Or.inl hc.ne')
  have hp₁_ev : ∀ᶠ M : ℕ in atTop, 0 < ⌊c * (M : ℝ)⌋₊ := by
    filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hc).eventually_ge_atTop
      ((1 : ℕ) : ℝ)] with M hM
    exact Nat.le_floor hM
  obtain ⟨M, hM1, hp₁_pos, ha₁_close, ha₂_close⟩ :=
    ((eventually_ge_atTop 1).and <| hp₁_ev.and <|
      ((hc_rpow.tendsto.comp ha₁_lim).eventually
        (Metric.ball_mem_nhds (c ^ ρ) (half_pos hε))).and
      ((hc_rpow.tendsto.comp ha₂_lim).eventually
        (Metric.ball_mem_nhds (c ^ ρ) (half_pos hε)))).exists
  set p₁ : ℕ := ⌊c * (M : ℝ)⌋₊
  set p₂ : ℕ := ⌊c * ((M + 1 : ℕ) : ℝ)⌋₊ + 1
  have hM_pos : 0 < M := by omega
  have hM1_pos : 0 < M + 1 := by omega
  have hp₂_pos : 0 < p₂ := Nat.succ_pos _
  have h_sub1 : Tendsto (fun s : ℕ ↦ u (p₁ * s) / u ((M + 1) * s)) atTop (𝓝 (a₁ M ^ ρ)) :=
    tendsto_div_mul_nat_of_isRegularlyVarying hf hu hp₁_pos hM1_pos
  have h_sub2 : Tendsto (fun s : ℕ ↦ u (p₂ * s) / u (M * s)) atTop (𝓝 (a₂ M ^ ρ)) :=
    tendsto_div_mul_nat_of_isRegularlyVarying hf hu hp₂_pos hM_pos
  have hp₁_top : Tendsto (fun s : ℕ ↦ p₁ * s) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun s hs ↦ hs.trans (Nat.le_mul_of_pos_left s hp₁_pos)⟩
  have hM_top : Tendsto (fun s : ℕ ↦ M * s) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun s hs ↦ hs.trans (Nat.le_mul_of_pos_left s hM_pos)⟩
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp <|
    (eventually_ge_atTop M).and <| (hp₁_top.eventually hu_pos).and <|
    (hM_top.eventually hu_pos).and <|
    (h_sub1.eventually (Metric.ball_mem_nhds (a₁ M ^ ρ) (half_pos hε))).and
    (h_sub2.eventually (Metric.ball_mem_nhds (a₂ M ^ ρ) (half_pos hε)))
  refine ⟨((M * max S₀ 1 : ℕ) : ℝ), fun x hx ↦ ?_⟩
  have hx_nn : 0 ≤ x := (Nat.cast_nonneg _).trans hx
  have hfl_ge : M * max S₀ 1 ≤ ⌊x⌋₊ := Nat.le_floor hx
  let s : ℕ := ⌊x⌋₊ / M
  have hs_ge_max : max S₀ 1 ≤ s := by
    have := Nat.div_le_div_right (c := M) hfl_ge
    rwa [Nat.mul_div_right _ hM_pos] at this
  have hs_S₀ : S₀ ≤ s := (le_max_left _ _).trans hs_ge_max
  obtain ⟨hM_le_s, hup₁_pos, huM_pos, h_dist1, h_dist2⟩ := hS₀ s hs_S₀
  have hMs_le_fl : M * s ≤ ⌊x⌋₊ := Nat.mul_div_le ⌊x⌋₊ M
  have hfl_lt : ⌊x⌋₊ < M * s + M := by
    have hdiv := Nat.div_add_mod ⌊x⌋₊ M
    have hmod := Nat.mod_lt ⌊x⌋₊ hM_pos
    dsimp only [s]; omega
  have hfl_succ_le : ⌊x⌋₊ + 1 ≤ (M + 1) * s := by
    have : (M + 1) * s = M * s + s := Nat.succ_mul M s
    omega
  have hx_ge_Ms : ((M * s : ℕ) : ℝ) ≤ x :=
    ((Nat.cast_le.mpr hMs_le_fl).trans (Nat.floor_le hx_nn))
  have hx_lt_M1s : x < (((M + 1) * s : ℕ) : ℝ) := by
    refine (Nat.lt_floor_add_one x).trans_le ?_
    exact_mod_cast hfl_succ_le
  have hp₁s_le_flc : p₁ * s ≤ ⌊c * x⌋₊ := by
    refine Nat.le_floor ?_
    have hp₁_le : (p₁ : ℝ) ≤ c * (M : ℝ) := Nat.floor_le (by positivity)
    calc ((p₁ * s : ℕ) : ℝ) = (p₁ : ℝ) * (s : ℝ) := by push_cast; ring
      _ ≤ (c * (M : ℝ)) * (s : ℝ) := mul_le_mul_of_nonneg_right hp₁_le (Nat.cast_nonneg s)
      _ = c * ((M * s : ℕ) : ℝ) := by push_cast; ring
      _ ≤ c * x := mul_le_mul_of_nonneg_left hx_ge_Ms hc.le
  have hflc_le_p₂s : ⌊c * x⌋₊ ≤ p₂ * s := by
    have hp₂_gt : c * ((M + 1 : ℕ) : ℝ) < (p₂ : ℝ) := by
      dsimp only [p₂]; push_cast; exact Nat.lt_floor_add_one _
    have hcx_lt : (⌊c * x⌋₊ : ℝ) < ((p₂ * s : ℕ) : ℝ) :=
      calc (⌊c * x⌋₊ : ℝ) ≤ c * x := Nat.floor_le (mul_nonneg hc.le hx_nn)
        _ < c * (((M + 1) * s : ℕ) : ℝ) := mul_lt_mul_of_pos_left hx_lt_M1s hc
        _ = (c * ((M + 1 : ℕ) : ℝ)) * (s : ℝ) := by push_cast; ring
        _ ≤ (p₂ : ℝ) * (s : ℝ) := mul_le_mul_of_nonneg_right hp₂_gt.le (Nat.cast_nonneg s)
        _ = ((p₂ * s : ℕ) : ℝ) := by push_cast; ring
    exact_mod_cast hcx_lt.le
  have h_u_fl_pos : 0 < u ⌊x⌋₊ := huM_pos.trans_le (hu_mono hMs_le_fl)
  have h_u_flc_nn : 0 ≤ u ⌊c * x⌋₊ := (hup₁_pos.trans_le (hu_mono hp₁s_le_flc)).le
  have h_low : u (p₁ * s) / u ((M + 1) * s) ≤ u ⌊c * x⌋₊ / u ⌊x⌋₊ :=
    calc u (p₁ * s) / u ((M + 1) * s)
        ≤ u (p₁ * s) / u ⌊x⌋₊ :=
          div_le_div_of_nonneg_left hup₁_pos.le h_u_fl_pos (hu_mono (by omega))
      _ ≤ u ⌊c * x⌋₊ / u ⌊x⌋₊ :=
          div_le_div_of_nonneg_right (hu_mono hp₁s_le_flc) h_u_fl_pos.le
  have h_high : u ⌊c * x⌋₊ / u ⌊x⌋₊ ≤ u (p₂ * s) / u (M * s) :=
    calc u ⌊c * x⌋₊ / u ⌊x⌋₊
        ≤ u (p₂ * s) / u ⌊x⌋₊ :=
          div_le_div_of_nonneg_right (hu_mono hflc_le_p₂s) h_u_fl_pos.le
      _ ≤ u (p₂ * s) / u (M * s) :=
          div_le_div_of_nonneg_left (h_u_flc_nn.trans (hu_mono hflc_le_p₂s)) huM_pos
            (hu_mono hMs_le_fl)
  dsimp only [Function.comp_apply] at ha₁_close ha₂_close
  rw [Real.dist_eq] at ha₁_close ha₂_close h_dist1 h_dist2
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith [(abs_lt.mp ha₁_close).1, (abs_lt.mp h_dist1).1, h_low]
  · linarith [(abs_lt.mp ha₂_close).2, (abs_lt.mp h_dist2).2, h_high]

/-- **Monotone step-function slow-variation measurability bridge**: if
$u : \mathbb{N} \to \mathbb{R}$ is monotone and $u(n) \sim \ell(n)$ as $n \to \infty$ for a (not
necessarily Borel-measurable) slowly varying function $\ell : \mathbb{R} \to \mathbb{R}$, then
there exists a Borel-measurable slowly varying function $L : \mathbb{R} \to \mathbb{R}$ (namely
$L(x) = u(\lfloor x \rfloor_+)$) satisfying $L(n) = u(n)$ for all $n \in \mathbb{N}$ and
$u(n) \sim L(n)$. -/
theorem exists_measurable_isSlowlyVarying_of_monotone_nat_equiv {u : ℕ → ℝ} (hu_mono : Monotone u)
    {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (hu : u ~[atTop] fun n : ℕ ↦ ℓ (n : ℝ)) :
    ∃ L : ℝ → ℝ, Measurable L ∧ Asymptotics.IsSlowlyVarying L ∧
      (∀ n : ℕ, L (n : ℝ) = u n) ∧ (u ~[atTop] fun n : ℕ ↦ L (n : ℝ)) := by
  refine ⟨fun x ↦ u ⌊x⌋₊, (hu_mono.comp fun _ _ h ↦ Nat.floor_mono h).measurable,
    Asymptotics.isRegularlyVarying_zero_iff.mp
      (isRegularlyVarying_floor_of_monotone hu_mono hℓ.isRegularlyVarying hu),
    fun n ↦ by dsimp only; rw [Nat.floor_natCast], ?_⟩
  exact Asymptotics.IsEquivalent.refl.congr_right
    (Eventually.of_forall fun n : ℕ ↦ by dsimp only; rw [Nat.floor_natCast])

/-- **Antitone tail slow-variation measurability bridge**: if $g : \mathbb{N} \to \mathbb{R}$ is
antitone and $g(n) \sim \ell(n) / n$ as $n \to \infty$ for a (not necessarily Borel-measurable)
slowly varying function $\ell : \mathbb{R} \to \mathbb{R}$, then there exists a Borel-measurable
slowly varying function $L : \mathbb{R} \to \mathbb{R}$ satisfying $L(n) / n = g(n)$ for all
$n \ge 1$ and $g(n) \sim L(n) / n$. -/
theorem exists_measurable_isSlowlyVarying_of_antitone_nat_div_equiv {g : ℕ → ℝ}
    (hg_anti : Antitone g) {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (hg : g ~[atTop] fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ)) :
    ∃ L : ℝ → ℝ, Measurable L ∧ Asymptotics.IsSlowlyVarying L ∧
      (∀ n : ℕ, 1 ≤ n → L (n : ℝ) / (n : ℝ) = g n) ∧
      (g ~[atTop] fun n : ℕ ↦ L (n : ℝ) / (n : ℝ)) := by
  have h_rhs_pos : ∀ᶠ n : ℕ in atTop, 0 < ℓ (n : ℝ) / (n : ℝ) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hℓ.eventually_pos,
      eventually_gt_atTop 0] with n hnℓ hn0
    exact div_pos hnℓ (Nat.cast_pos.mpr hn0)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hg.eventually_pos h_rhs_pos)
  have hg_pos : ∀ n : ℕ, 0 < g n := fun n ↦ by
    rcases le_or_gt N₀ n with h | h
    · exact hN₀ n h
    · exact (hN₀ N₀ le_rfl).trans_le (hg_anti h.le)
  let u : ℕ → ℝ := fun n ↦ (g n)⁻¹
  have hu_mono : Monotone u := fun a b hab ↦ inv_anti₀ (hg_pos b) (hg_anti hab)
  let f : ℝ → ℝ := fun x ↦ x ^ (1 : ℝ) * (ℓ x)⁻¹
  have hf_rv : Asymptotics.IsRegularlyVarying f 1 := hℓ.inv.rpow_mul 1
  have hu_equiv : u ~[atTop] fun n : ℕ ↦ f (n : ℝ) := by
    refine hg.inv.trans (Asymptotics.IsEquivalent.refl.congr_right ?_)
    filter_upwards [eventually_gt_atTop 0] with n _
    dsimp only [f, Pi.inv_apply]; rw [Real.rpow_one, inv_div, div_eq_mul_inv]
  have h_rv_inv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ (g ⌊x⌋₊)⁻¹) 1 :=
    isRegularlyVarying_floor_of_monotone hu_mono hf_rv hu_equiv
  have h_rv_g : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ g ⌊x⌋₊) (-1) :=
    h_rv_inv.inv.congr (Eventually.of_forall fun x ↦ inv_inv (g ⌊x⌋₊))
  have hL_sv : Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ x * g ⌊x⌋₊) := by
    refine (Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp h_rv_g).congr ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
    rw [neg_neg, Real.rpow_one]
  have hL_meas : Measurable (fun x : ℝ ↦ x * g ⌊x⌋₊) :=
    measurable_id.mul (hg_anti.comp_monotone fun _ _ h ↦ Nat.floor_mono h).measurable
  have hL_eq : ∀ n : ℕ, 1 ≤ n → ((n : ℝ) * g ⌊(n : ℝ)⌋₊) / (n : ℝ) = g n := fun n hn ↦ by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.floor_natCast, mul_div_cancel_left₀ _ hn0]
  refine ⟨fun x ↦ x * g ⌊x⌋₊, hL_meas, hL_sv, hL_eq,
    Asymptotics.IsEquivalent.refl.congr_right
      (eventually_ge_atTop 1 |>.mono fun n hn ↦ (hL_eq n hn).symm)⟩

end StepBridge

/-! ### 4. Tail Equivalences, Cauchy Scale Dominance, and Potter Tail Bounds -/

section TailEquiv

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma tail_nat_comp_isEquivalent {X : Ω → ℕ} {ℓ : ℝ → ℝ}
    (hℓ : Asymptotics.IsSlowlyVarying ℓ) (hℓ_meas : Measurable ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ X ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ)))
    {m : ℝ → ℕ} (hm_top : Tendsto m atTop atTop)
    (hm_ge : ∀ y : ℝ, 1 ≤ y → y ≤ (m y : ℝ) ∧ (m y : ℝ) ≤ y + 1) :
    (fun y : ℝ ↦ P.real {ω | m y ≤ X ω}) ~[atTop] (fun y : ℝ ↦ ℓ y / y) := by
  have h_up : Tendsto (fun y : ℝ ↦ 1 + y⁻¹) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
  have hm_div : Tendsto (fun y : ℝ ↦ (m y : ℝ) / y) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (1 : ℝ))) h_up
      (eventually_ge_atTop (1 : ℝ) |>.mono fun y hy ↦
        (one_le_div (zero_lt_one.trans_le hy)).mpr (hm_ge y hy).1)
      (eventually_ge_atTop (1 : ℝ) |>.mono fun y hy ↦ by
        have hy0 := zero_lt_one.trans_le hy
        rw [div_le_iff₀ hy0, add_mul, one_mul, inv_mul_cancel₀ hy0.ne']; exact (hm_ge y hy).2)
  have hℓ_ratio : Tendsto (fun y : ℝ ↦ ℓ (m y : ℝ) / ℓ y) atTop (𝓝 1) := by
    have hℓ_unif := Metric.tendstoUniformlyOn_iff.mp
      (hℓ.tendstoUniformlyOn_div hℓ_meas (a := 1) (b := 2) zero_lt_one)
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨U, hU⟩ := eventually_atTop.mp (hℓ_unif ε hε)
    refine ⟨max U 1, fun y hy ↦ ?_⟩
    have hy1 := (le_max_right U 1).trans hy
    have hy0 := zero_lt_one.trans_le hy1
    rw [dist_comm]
    simpa only [div_mul_cancel₀ _ hy0.ne'] using hU y ((le_max_left U 1).trans hy) _
      ⟨(one_le_div hy0).mpr (hm_ge y hy1).1,
        (div_le_iff₀ hy0).mpr ((hm_ge y hy1).2.trans (by linarith))⟩
  exact (htail.comp_tendsto hm_top).trans
    ((Asymptotics.isEquivalent_of_tendsto_one hℓ_ratio).div
      (Asymptotics.isEquivalent_of_tendsto_one hm_div))

/-- Continuous strict-tail equivalence $P(X > y) \sim \ell(y) / y$ as $y \to +\infty$ for a
Borel-measurable slowly varying function $\ell$. -/
theorem tail_lt_isEquivalent_measurable {X : Ω → ℕ} {ℓ : ℝ → ℝ}
    (hℓ : Asymptotics.IsSlowlyVarying ℓ) (hℓ_meas : Measurable ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ X ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ))) :
    (fun y : ℝ ↦ P.real {ω | y < (X ω : ℝ)}) ~[atTop] (fun y : ℝ ↦ ℓ y / y) := by
  let m : ℝ → ℕ := fun y ↦ ⌊y⌋₊ + 1
  have hm_top : Tendsto m atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun _ hy ↦ (Nat.le_floor hy).trans (Nat.le_succ _)⟩
  refine (tail_nat_comp_isEquivalent hℓ hℓ_meas htail hm_top fun y hy ↦ by
    dsimp only [m]; push_cast
    exact ⟨(Nat.lt_floor_add_one y).le,
      by linarith [Nat.floor_le (zero_le_one.trans hy)]⟩).congr_left
    (eventually_ge_atTop (0 : ℝ) |>.mono fun y hy ↦ congrArg P.real (Set.ext fun ω ↦ by
      simp only [Set.mem_ofPred_eq, m, Nat.succ_le_iff, Nat.floor_lt hy]))

/-- Continuous weak-tail equivalence $P(X \ge y) \sim \ell(y) / y$ as $y \to +\infty$ for a
Borel-measurable slowly varying function $\ell$. -/
theorem tail_le_isEquivalent_measurable {X : Ω → ℕ} {ℓ : ℝ → ℝ}
    (hℓ : Asymptotics.IsSlowlyVarying ℓ) (hℓ_meas : Measurable ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ X ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ))) :
    (fun y : ℝ ↦ P.real {ω | y ≤ (X ω : ℝ)}) ~[atTop] (fun y : ℝ ↦ ℓ y / y) := by
  let m : ℝ → ℕ := fun y ↦ ⌈y⌉₊
  have hm_top : Tendsto m atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun _ hy ↦ Nat.cast_le.mp (hy.trans (Nat.le_ceil _))⟩
  refine (tail_nat_comp_isEquivalent hℓ hℓ_meas htail hm_top fun y hy ↦
    ⟨Nat.le_ceil y, (Nat.ceil_lt_add_one (zero_le_one.trans hy)).le⟩).congr_left
    (Eventually.of_forall fun _ ↦ congrArg P.real (Set.ext fun _ ↦ by
      simp only [Set.mem_ofPred_eq, m, Nat.ceil_le]))

/-- Given $P(X \ge n) \sim \ell(n) / n$ for any (not necessarily measurable) slowly varying
function $\ell$ on a finite measure space, there exists a Borel-measurable slowly varying function
$L : \mathbb{R} \to \mathbb{R}$ witnessing discrete and continuous tail equivalences
simultaneously. -/
theorem exists_measurable_isSlowlyVarying_tail_equiv [IsFiniteMeasure P] {X : Ω → ℕ} {ℓ : ℝ → ℝ}
    (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ X ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ))) :
    ∃ L : ℝ → ℝ, Measurable L ∧ Asymptotics.IsSlowlyVarying L ∧
      ((fun n : ℕ ↦ P.real {ω | n ≤ X ω}) ~[atTop] (fun n : ℕ ↦ L (n : ℝ) / (n : ℝ))) ∧
      ((fun y : ℝ ↦ P.real {ω | y < (X ω : ℝ)}) ~[atTop] (fun y : ℝ ↦ L y / y)) ∧
      ((fun y : ℝ ↦ P.real {ω | y ≤ (X ω : ℝ)}) ~[atTop] (fun y : ℝ ↦ L y / y)) := by
  have hg_anti : Antitone (fun n : ℕ ↦ P.real {ω | n ≤ X ω}) :=
    fun _ _ hab ↦ measureReal_mono fun _ h ↦ hab.trans h
  obtain ⟨L, hL_meas, hL_sv, _, hL_nat⟩ :=
    exists_measurable_isSlowlyVarying_of_antitone_nat_div_equiv hg_anti hℓ htail
  exact ⟨L, hL_meas, hL_sv, hL_nat,
    tail_lt_isEquivalent_measurable hL_sv hL_meas hL_nat,
    tail_le_isEquivalent_measurable hL_sv hL_meas hL_nat⟩

/-- Ratio limit $y \, G(y) / \ell(y) \to 1$ as $y \to +\infty$ whenever $G(y) \sim \ell(y) / y$
with $\ell$ slowly varying. -/
theorem tendsto_id_mul_tail_div {ℓ G : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (hG : G ~[atTop] fun y : ℝ ↦ ℓ y / y) :
    Tendsto (fun y : ℝ ↦ y * G y / ℓ y) atTop (𝓝 1) := by
  have h0 := (Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [hℓ.eventually_ne_zero, eventually_gt_atTop (0 : ℝ)] with y hy0 hyp
    exact div_ne_zero hy0 hyp.ne')).mp hG
  refine h0.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ ?_)
  change G y / (ℓ y / y) = y * G y / ℓ y; field_simp [hy.ne']

end TailEquiv

section CauchyScale

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma antitone_measureReal_lt (X : Ω → ℕ) :
    Antitone (fun y : ℝ ↦ P.real {ω | y < (X ω : ℝ)}) :=
  fun _ _ hab ↦ measureReal_mono fun _ h ↦ lt_of_le_of_lt hab h

/-- Divergence of the Cauchy norming scale $c(x) \to +\infty$ as $x \to +\infty$. -/
theorem tendsto_cauchyScale_atTop {ξ : ℕ → Ω → ℕ} {ℓ : ℝ → ℝ}
    (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ ξ 0 ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ)))
    {c : ℝ → ℝ}
    (hc_lim : Tendsto (fun x : ℝ ↦ x * P.real {ω | c x ≤ (ξ 0 ω : ℝ)}) atTop (𝓝 1)) :
    Tendsto c atTop atTop := by
  have h0 : Tendsto (fun x : ℝ ↦ x⁻¹ * (x * P.real {ω | c x ≤ (ξ 0 ω : ℝ)})) atTop (𝓝 0) := by
    simpa only [zero_mul] using tendsto_inv_atTop_zero.mul hc_lim
  have hc_zero : Tendsto (fun x : ℝ ↦ P.real {ω | c x ≤ (ξ 0 ω : ℝ)}) atTop (𝓝 0) :=
    h0.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun x hx ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ hx.ne', one_mul])
  have htail_pos : ∀ᶠ n : ℕ in atTop, 0 < P.real {ω | n ≤ ξ 0 ω} :=
    htail.eventually_pos (by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually hℓ.eventually_pos,
        eventually_gt_atTop 0] with n hnℓ hn0
      exact div_pos hnℓ (Nat.cast_pos.mpr hn0))
  rw [tendsto_atTop]; intro M
  obtain ⟨N, hN_le, hN_pos⟩ := ((eventually_ge_atTop ⌈M⌉₊).and htail_pos).exists
  have hMN : M ≤ (N : ℝ) := (Nat.le_ceil M).trans (by exact_mod_cast hN_le)
  filter_upwards [hc_zero.eventually (gt_mem_nhds hN_pos)] with x hx
  by_contra hcx; push Not at hcx
  exact lt_irrefl _ (hx.trans_le (measureReal_mono fun _ hω ↦
    (hcx.trans_le hMN).le.trans (by exact_mod_cast hω)))

private lemma tendsto_mul_tailLe_div_integral_tailLt {X : Ω → ℕ} {ℓ : ℝ → ℝ}
    (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ X ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ))) :
    Tendsto (fun u : ℝ ↦
        u * P.real {ω | u ≤ (X ω : ℝ)} / ∫ y in (0 : ℝ)..u, P.real {ω | y < (X ω : ℝ)})
      atTop (𝓝 0) := by
  obtain ⟨L, hL_meas, hL, _, hL_lt, hL_le⟩ :=
    exists_measurable_isSlowlyVarying_tail_equiv (P := P) hℓ htail
  let G : ℝ → ℝ := fun y ↦ P.real {ω | y < (X ω : ℝ)}
  let G_ge : ℝ → ℝ := fun y ↦ P.real {ω | y ≤ (X ω : ℝ)}
  have hG_anti : Antitone G := antitone_measureReal_lt (P := P) X
  have hG_rat := tendsto_id_mul_tail_div hL hL_lt
  have hGge_rat := tendsto_id_mul_tail_div hL hL_le
  have hIcc : Icc (1 / 2 : ℝ) 2 ∈ 𝓝 (1 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  obtain ⟨U₁, hU₁⟩ := eventually_atTop.mp <| (eventually_ge_atTop (1 : ℝ)).and <|
    hL.eventually_pos.and <| (hG_rat.eventually hIcc).and (hGge_rat.eventually hIcc)
  rw [Metric.tendsto_atTop]; intro ε hε
  let R : ℝ := Real.exp (16 / ε)
  have hR_gt : 1 < R := Real.one_lt_exp_iff.mpr (div_pos (by norm_num) hε)
  have hR_pos : 0 < R := zero_lt_one.trans hR_gt
  obtain ⟨U₂, hU₂⟩ := eventually_atTop.mp <| Metric.tendstoUniformlyOn_iff.mp
    (hL.tendstoUniformlyOn_div hL_meas (a := R⁻¹) (b := 1) (inv_pos.mpr hR_pos))
    (1 / 2) (by norm_num)
  refine ⟨max U₂ (R * U₁), fun u hu ↦ ?_⟩
  have hU₁_pos : 0 < U₁ := zero_lt_one.trans_le (hU₁ U₁ le_rfl).1
  have hRu_ge : U₁ ≤ R⁻¹ * u := by
    rw [inv_mul_eq_div, le_div_iff₀ hR_pos, mul_comm]; exact (le_max_right _ _).trans hu
  have hu_pos : 0 < u :=
    (mul_pos_iff_of_pos_left (inv_pos.mpr hR_pos)).mp (hU₁_pos.trans_le hRu_ge)
  have hRu_le : R⁻¹ * u ≤ u := mul_le_of_le_one_left hu_pos.le (inv_le_one_of_one_le₀ hR_gt.le)
  have hLu_pos : 0 < L u := (hU₁ u (hRu_ge.trans hRu_le)).2.1
  have h_inv_int : IntervalIntegrable (fun y : ℝ ↦ (1 / 4 : ℝ) * L u * y⁻¹) volume (R⁻¹ * u) u :=
    (continuousOn_inv₀.mono fun _ hy ↦ (hU₁_pos.trans_le
      (hRu_ge.trans (uIcc_of_le hRu_le ▸ hy).1)).ne').intervalIntegrable.const_mul _
  have h_low_on : ∫ y in (R⁻¹ * u)..u, (1 / 4 : ℝ) * L u * y⁻¹ ≤ ∫ y in (R⁻¹ * u)..u, G y := by
    refine intervalIntegral.integral_mono_on hRu_le h_inv_int
      (hG_anti.intervalIntegrable (μ := volume)) fun y hy ↦ ?_
    have hy_U₁ := hRu_ge.trans hy.1; have hy_pos := hU₁_pos.trans_le hy_U₁
    have h_u := hU₂ u ((le_max_left _ _).trans hu) (y / u)
      ⟨(le_div_iff₀ hu_pos).mpr hy.1, (div_le_one hu_pos).mpr hy.2⟩
    rw [div_mul_cancel₀ _ hu_pos.ne', Real.dist_eq] at h_u
    have hLy_ge : (1 / 2) * L u ≤ L y := (le_div_iff₀ hLu_pos).mp (by linarith [(abs_lt.mp h_u).2])
    have hyGy := (hU₁ y hy_U₁).2.2.1.1; rw [le_div_iff₀ (hU₁ y hy_U₁).2.1] at hyGy
    have h1 : (1 / 4) * L u ≤ y * G y := by linarith
    rw [mul_comm y (G y), ← div_le_iff₀ hy_pos] at h1
    simpa only [mul_assoc, div_eq_mul_inv] using h1
  have h_eval : ∫ y in (R⁻¹ * u)..u, (1 / 4 : ℝ) * L u * y⁻¹ = 4 * L u / ε := by
    rw [intervalIntegral.integral_const_mul,
      integral_inv_of_pos (mul_pos (inv_pos.mpr hR_pos) hu_pos) hu_pos,
      show u / (R⁻¹ * u) = R by field_simp [hu_pos.ne', hR_pos.ne'], Real.log_exp]; ring
  have h_split := intervalIntegral.integral_add_adjacent_intervals
    (hG_anti.intervalIntegrable (μ := volume) (a := 0) (b := R⁻¹ * u))
    (hG_anti.intervalIntegrable (μ := volume) (a := R⁻¹ * u) (b := u))
  have h_nn : 0 ≤ ∫ y in (0 : ℝ)..(R⁻¹ * u), G y :=
    intervalIntegral.integral_nonneg (mul_nonneg (inv_nonneg.mpr hR_pos.le) hu_pos.le)
      fun _ _ ↦ measureReal_nonneg
  have h_int_low : 4 * L u / ε ≤ ∫ y in (0 : ℝ)..u, G y := by
    linarith [h_low_on, h_eval, h_split, h_nn]
  have h_int_pos : 0 < ∫ y in (0 : ℝ)..u, G y :=
    lt_of_lt_of_le (div_pos (mul_pos (by norm_num) hLu_pos) hε) h_int_low
  have h_num_le : u * G_ge u ≤ 2 * L u := by
    have h2 := (hU₁ u (hRu_ge.trans hRu_le)).2.2.2.2; rwa [div_le_iff₀ hLu_pos] at h2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (mul_nonneg hu_pos.le measureReal_nonneg)
    h_int_pos.le)]
  calc u * G_ge u / ∫ y in (0 : ℝ)..u, G y
      ≤ (2 * L u) / (4 * L u / ε) :=
        div_le_div₀ (by positivity) h_num_le (div_pos (mul_pos (by norm_num) hLu_pos) hε) h_int_low
    _ = ε / 2 := by field_simp [hLu_pos.ne', hε.ne']; norm_num
    _ < ε := half_lt_self hε

/-- Asymptotic dominance of the truncated-mean centering $\varphi(x)$ over the Cauchy scale $c(x)$:
$c(x) / \varphi(x) \to 0$ as $x \to +\infty$, without any measurability hypothesis on $\ell$. -/
theorem tendsto_cauchyScale_div_phi {ξ : ℕ → Ω → ℕ} {ℓ : ℝ → ℝ}
    (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ ξ 0 ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ)))
    {c : ℝ → ℝ}
    (hc_lim : Tendsto (fun x : ℝ ↦ x * P.real {ω | c x ≤ (ξ 0 ω : ℝ)}) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ ↦ c x / (x * ∫ y in (0 : ℝ)..(c x), P.real {ω | y < (ξ 0 ω : ℝ)}))
      atTop (𝓝 0) := by
  have hc_top := tendsto_cauchyScale_atTop hℓ htail hc_lim
  have h_div := ((tendsto_mul_tailLe_div_integral_tailLt (P := P) hℓ htail).comp hc_top).div
    hc_lim one_ne_zero
  rw [zero_div] at h_div
  refine h_div.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hc_lim.eventually_ne one_ne_zero] with x hx hne
  have hGne : P.real {ω | c x ≤ (ξ 0 ω : ℝ)} ≠ 0 := right_ne_zero_of_mul hne
  change (c x * P.real {ω | c x ≤ (ξ 0 ω : ℝ)} /
      ∫ y in (0 : ℝ)..(c x), P.real {ω | y < (ξ 0 ω : ℝ)}) /
    (x * P.real {ω | c x ≤ (ξ 0 ω : ℝ)}) = _
  field_simp [hx.ne', hGne]

/-- Uniform two-sided Potter bound for normalized Cauchy-domain tail probabilities
$k \, P(X > y)$ across $y \ge T_0$ and $k \ge K_1$. -/
theorem eventually_potter_tail_bound {X : Ω → ℕ} {ℓ : ℝ → ℝ}
    (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ X ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ)))
    {c : ℝ → ℝ}
    (hc_lim : Tendsto (fun x : ℝ ↦ x * P.real {ω | c x ≤ (X ω : ℝ)}) atTop (𝓝 1)) :
    ∃ T₀ ≥ (1 : ℝ), ∃ K₁ : ℕ, 1 ≤ K₁ ∧ (∀ k : ℕ, K₁ ≤ k → T₀ ≤ c (k : ℝ)) ∧
      ∀ k : ℕ, K₁ ≤ k → ∀ y : ℝ, T₀ ≤ y →
        (k : ℝ) * P.real {ω | y < (X ω : ℝ)} ≤
          16 * max ((c (k : ℝ) / y) ^ (1 / 2 : ℝ)) ((c (k : ℝ) / y) ^ (3 / 2 : ℝ)) := by
  obtain ⟨L, hL_meas, hL, hL_nat, hL_lt, hL_le⟩ :=
    exists_measurable_isSlowlyVarying_tail_equiv (P := P) hℓ htail
  let G : ℝ → ℝ := fun y ↦ P.real {ω | y < (X ω : ℝ)}
  let G_ge : ℝ → ℝ := fun y ↦ P.real {ω | y ≤ (X ω : ℝ)}
  obtain ⟨T₁, _, hL_pos, hpot⟩ :=
    hL.exists_potter_bound hL_meas one_lt_two (by norm_num : (0 : ℝ) < 1 / 2)
  have hG_rat := tendsto_id_mul_tail_div hL hL_lt
  have hGge_rat := tendsto_id_mul_tail_div hL hL_le
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp <|
    (hG_rat.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))).and
    (hGge_rat.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  let T₀ : ℝ := max 1 (max T₁ T₂)
  have hT₀_1 : 1 ≤ T₀ := le_max_left _ _
  have hT₀_T₁ : T₁ ≤ T₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hT₀_T₂ : T₂ ≤ T₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hc_top := tendsto_cauchyScale_atTop hL (ξ := fun _ ↦ X) hL_nat hc_lim
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp <| (eventually_ge_atTop 1).and <|
    (tendsto_natCast_atTop_atTop.eventually (hc_top.eventually_ge_atTop T₀)).and
    ((hc_lim.comp tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  refine ⟨T₀, hT₀_1, K₁, (hK₁ K₁ le_rfl).1, fun k hk ↦ (hK₁ k hk).2.1, fun k hk y hy ↦ ?_⟩
  have hck_T₀ := (hK₁ k hk).2.1
  have hck_pos : 0 < c (k : ℝ) := (zero_lt_one.trans_le hT₀_1).trans_le hck_T₀
  have hy_pos : 0 < y := (zero_lt_one.trans_le hT₀_1).trans_le hy
  have hLy_pos := hL_pos y (hT₀_T₁.trans hy)
  have hLc_pos := hL_pos (c (k : ℝ)) (hT₀_T₁.trans hck_T₀)
  have hGy_le : G y ≤ 2 * L y / y := by
    have h1 := (hT₂ y (hT₀_T₂.trans hy)).1
    rw [div_lt_iff₀ hLy_pos] at h1; rw [le_div_iff₀ hy_pos, mul_comm (G y) y]; linarith
  have hLc_le : L (c (k : ℝ)) ≤ 2 * c (k : ℝ) * G_ge (c (k : ℝ)) := by
    have h1 := (hT₂ (c (k : ℝ)) (hT₀_T₂.trans hck_T₀)).2
    rw [lt_div_iff₀ hLc_pos] at h1; linarith
  have hkG_le : (k : ℝ) * G_ge (c (k : ℝ)) < 2 := (hK₁ k hk).2.2
  have hpot_k := hpot (c (k : ℝ)) (hT₀_T₁.trans hck_T₀) y (hT₀_T₁.trans hy)
  have h_r_pos : 0 < c (k : ℝ) / y := div_pos hck_pos hy_pos
  have h_max_eq : max ((y / c (k : ℝ)) ^ (1 / 2 : ℝ)) ((y / c (k : ℝ)) ^ (-(1 / 2 : ℝ))) *
      (c (k : ℝ) / y) = max ((c (k : ℝ) / y) ^ (1 / 2 : ℝ)) ((c (k : ℝ) / y) ^ (3 / 2 : ℝ)) := by
    have hinv : y / c (k : ℝ) = (c (k : ℝ) / y)⁻¹ := by field_simp [hck_pos.ne', hy_pos.ne']
    rw [hinv, max_mul_of_nonneg _ _ h_r_pos.le, Real.inv_rpow h_r_pos.le,
      Real.inv_rpow h_r_pos.le, ← Real.rpow_neg h_r_pos.le, ← Real.rpow_neg h_r_pos.le, neg_neg,
      ← Real.rpow_add_one h_r_pos.ne', ← Real.rpow_add_one h_r_pos.ne']; norm_num
  calc (k : ℝ) * G y
      ≤ (k : ℝ) * (2 * L y / y) := mul_le_mul_of_nonneg_left hGy_le (Nat.cast_nonneg k)
    _ = 2 * (k : ℝ) * (L y / L (c (k : ℝ))) * (L (c (k : ℝ)) / y) := by
        field_simp [hLc_pos.ne', hy_pos.ne']
    _ ≤ 2 * (k : ℝ) * (2 * max ((y / c (k : ℝ)) ^ (1 / 2 : ℝ))
          ((y / c (k : ℝ)) ^ (-(1 / 2 : ℝ)))) * (2 * c (k : ℝ) * G_ge (c (k : ℝ)) / y) := by gcongr
    _ = 8 * ((k : ℝ) * G_ge (c (k : ℝ))) *
          (max ((y / c (k : ℝ)) ^ (1 / 2 : ℝ)) ((y / c (k : ℝ)) ^ (-(1 / 2 : ℝ))) *
            (c (k : ℝ) / y)) := by ring
    _ ≤ 16 * max ((c (k : ℝ) / y) ^ (1 / 2 : ℝ)) ((c (k : ℝ) / y) ^ (3 / 2 : ℝ)) := by
        rw [h_max_eq]
        exact mul_le_mul_of_nonneg_right (by linarith)
          (le_max_of_le_left (Real.rpow_nonneg h_r_pos.le _))

end CauchyScale

/-! ### 5. Truncated Fubini Representation for Bounded Smooth Oscillators -/

/-- Truncated Fubini tail-layer representation: for an $\mathbb{N}$-valued random variable $X$ on
a probability space $(\Omega, P)$ and a $C^1$ function $f : \mathbb{R} \to \mathbb{R}$ with
$f(0) = 0$ and $|f(a) - f(b)| \le 2$, the expectation $\int f(X)\,dP$ differs from the truncated
tail integral $\int_0^R f'(y)\,P(X > y)\,dy$ by at most $2 P(X > R)$ for every $R \ge 0$. -/
theorem integral_sub_integral_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hX : Measurable X) {f f' : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf' : Continuous f') (hderiv : ∀ y, HasDerivAt f (f' y) y)
    (hbd : ∀ a b, |f a - f b| ≤ 2) {R : ℝ} (hR : 0 ≤ R) :
    |∫ ω, f (X ω : ℝ) ∂P - ∫ y in (0 : ℝ)..R, f' y * P.real {ω | y < (X ω : ℝ)}| ≤
      2 * P.real {ω | R < (X ω : ℝ)} := by
  have hX_real : Measurable fun ω ↦ (X ω : ℝ) :=
    (measurable_of_countable (f := (Nat.cast : ℕ → ℝ))).comp hX
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun y ↦ (hderiv y).continuousAt
  let g₁ : Ω → ℝ := fun ω ↦ f (min (X ω : ℝ) R)
  let g₂ : Ω → ℝ := fun ω ↦ if R < (X ω : ℝ) then f (X ω : ℝ) - f R else 0
  have hR_set : MeasurableSet {ω | R < (X ω : ℝ)} := measurableSet_lt measurable_const hX_real
  have hg₁_int : Integrable g₁ P := Integrable.of_bound
    (hf_cont.measurable.comp (hX_real.min measurable_const)).aestronglyMeasurable
    2 (ae_of_all _ fun _ ↦ by simpa only [Real.norm_eq_abs, hf0, sub_zero] using hbd _ 0)
  have hg₂_int : Integrable g₂ P := Integrable.of_bound
    (((hf_cont.measurable.comp hX_real).sub measurable_const).ite hR_set
      measurable_const).aestronglyMeasurable
    2 (ae_of_all _ fun ω ↦ by
      dsimp only [g₂, Real.norm_eq_abs]; split_ifs <;> [exact hbd _ _; simp])
  have hf_eq : (fun ω ↦ f (X ω : ℝ)) = fun ω ↦ g₁ ω + g₂ ω := by
    ext ω; dsimp only [g₁, g₂]
    by_cases h : R < (X ω : ℝ)
    · simp only [min_eq_right h.le, h, ↓reduceIte]; ring
    · simp only [min_eq_left (not_lt.mp h), h, ↓reduceIte, add_zero]
  have hg₁_eval : ∫ ω, g₁ ω ∂P = ∫ y in (0 : ℝ)..R, f' y * P.real {ω | y < (X ω : ℝ)} := by
    let ν : Measure ℝ := volume.restrict (Ioo (0 : ℝ) R)
    have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioo]⟩
    let H : Ω → ℝ → ℝ := fun ω y ↦ if y ∈ Ioo (0 : ℝ) R ∧ y < (X ω : ℝ) then f' y else 0
    have hH_meas : Measurable (Function.uncurry H) := Measurable.ite
      ((measurableSet_Ioo.preimage measurable_snd).inter
        (measurableSet_lt measurable_snd (hX_real.comp measurable_fst)))
      (hf'.measurable.comp measurable_snd) measurable_const
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hf'.norm.continuousOn
    have hH_int : Integrable (Function.uncurry H) (P.prod ν) :=
      Integrable.of_bound hH_meas.aestronglyMeasurable (max C 0) (ae_of_all _ fun p ↦ by
        dsimp only [Function.uncurry, H]; split_ifs with hp
        · exact (hC (mem_image_of_mem _ ⟨hp.1.1.le, hp.1.2.le⟩)).trans (le_max_left _ _)
        · simpa only [norm_zero] using le_max_right C 0)
    have h_lhs : ∫ ω, (∫ y, H ω y ∂ν) ∂P = ∫ ω, g₁ ω ∂P := by
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); dsimp only
      have hm_nn : 0 ≤ min (X ω : ℝ) R := le_min (Nat.cast_nonneg _) hR
      have h_ind : ∫ y, H ω y ∂ν =
          ∫ y in Ioo (0 : ℝ) R, (Ioo 0 (min (X ω : ℝ) R)).indicator f' y :=
        setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ by
          by_cases hyX : y < (X ω : ℝ) <;> simp [H, hy.1, hy.2, hyX, Set.indicator, lt_min_iff]
      rw [h_ind, setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr (Ioo_subset_Ioo_right (min_le_right _ _)),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hm_nn]
      have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hderiv y)
        (hf'.intervalIntegrable 0 (min (X ω : ℝ) R))
      rwa [hf0, sub_zero] at h_ftc
    have h_rhs : ∫ y, (∫ ω, H ω y ∂P) ∂ν =
        ∫ y in (0 : ℝ)..R, f' y * P.real {ω | y < (X ω : ℝ)} := by
      have h_congr : ∫ y, (∫ ω, H ω y ∂P) ∂ν =
          ∫ y in Ioo (0 : ℝ) R, f' y * P.real {ω | y < (X ω : ℝ)} :=
        setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ by
          have hrew : (fun ω ↦ H ω y) = {ω | y < (X ω : ℝ)}.indicator (fun _ ↦ f' y) := by
            ext ω; by_cases hyX : y < (X ω : ℝ) <;> simp [H, hy.1, hy.2, hyX, Set.indicator]
          rw [hrew, integral_indicator (measurableSet_lt measurable_const hX_real),
            setIntegral_const, smul_eq_mul, mul_comm]
      rw [h_congr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR]
    rw [← h_lhs, MeasureTheory.integral_integral_swap hH_int, h_rhs]
  have hg₂_le : |∫ ω, g₂ ω ∂P| ≤ 2 * P.real {ω | R < (X ω : ℝ)} := by
    have h_ind : ∫ ω, ‖g₂ ω‖ ∂P ≤ ∫ ω, {ω | R < (X ω : ℝ)}.indicator (fun _ ↦ (2 : ℝ)) ω ∂P :=
      integral_mono hg₂_int.norm ((integrable_const (2 : ℝ)).indicator hR_set) fun ω ↦ by
        dsimp only [g₂, Real.norm_eq_abs]; by_cases h : R < (X ω : ℝ) <;> simp [h, hbd]
    have h_eval : ∫ ω, {ω | R < (X ω : ℝ)}.indicator (fun _ ↦ (2 : ℝ)) ω ∂P =
        2 * P.real {ω | R < (X ω : ℝ)} := by
      rw [integral_indicator hR_set, setIntegral_const, smul_eq_mul, mul_comm]
    rw [← Real.norm_eq_abs]
    exact (MeasureTheory.norm_integral_le_integral_norm _).trans (h_ind.trans_eq h_eval)
  rw [hf_eq, integral_add hg₁_int hg₂_int, hg₁_eval, add_sub_cancel_left]; exact hg₂_le

end ProbabilityTheory

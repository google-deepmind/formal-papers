module

public import PaperLib.Analysis.Gabor.Moyal
public import PaperLib.Analysis.Gabor.ShortTimeFourier
public import PaperLib.MeasureTheory.Integral.SharpYoung.OneDim

import PaperLib.Analysis.Fourier.SharpHausdorffYoung.GaussianHypercontractivity

/-!
# Lieb's Sharp $L^p$ Uncertainty Principle for the Short-Time Fourier Transform

This module proves Lieb's (1978) sharp $L^p(\mathbb{R} \times \mathbb{R})$ uncertainty inequality
for the continuous short-time Fourier transform `Gabor.Euclidean.stft` on `E = ℝ` for all
$2 \le p < \infty$:
$$\iint_{\mathbb{R} \times \mathbb{R}} \|V_g f(x, \omega)\|^p\, \mathrm{d}(x, \omega)
  \le \frac{2}{p} \bigl(\|g\|_{L^2(\mathbb{R})} \|f\|_{L^2(\mathbb{R})}\bigr)^p.$$

For $p = 2$, the bound reduces directly to Moyal's Plancherel identity
`Gabor.Euclidean.integral_norm_stft_sq`. For $2 < p < \infty$ and Schwartz functions
$\varphi, \psi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$, the frequency slice
$\omega \mapsto V_\varphi \psi(x, \omega)$ is the Fourier transform of
$t \mapsto \psi(t) \overline{\varphi(t - x)}$; applying Beckner's sharp one-dimensional
Hausdorff--Young inequality
(`MeasureTheory.Integrable.eLpNorm_fourier_oneDim_le_becknerYoungConst`) at conjugate exponents
$(q, p) = (p/(p-1), p)$ followed by Barthe--Beckner's sharp one-dimensional
Young convolution inequality (`MeasureTheory.lintegral_rpow_conv_le_becknerYoungConst`) at exponents
$(2(p-1)/p, 2(p-1)/p, p-1)$ yields the sharp constant $2 / p$. Approximation in
$L^2(\mathbb{R}, \mathbb{C})$ by Schwartz functions (`SchwartzMap.denseRange_toLpCLM`) and Fatou's
lemma (`MeasureTheory.lintegral_liminf_le`) extend the inequality to arbitrary
$g, f \in L^2(\mathbb{R}, \mathbb{C})$, and the canonical Gaussian window `Gabor.gaussianWindowLp`
witnesses exact sharpness at $p = 2$.

## Main declarations

- Extended-real phase-space $L^p$ bounds (`Gabor.Euclidean`): `lintegral_rpow_stft_le`,
  `eLpNorm_stft_le`.
- Phase-space $L^p(\mathbb{R} \times \mathbb{R})$ membership and integrability (`Gabor.Euclidean`):
  `memLp_stft_of_two_le`, `integrable_rpow_norm_stft`.
- Bochner and iterated integral Lieb bounds (`Gabor.Euclidean`): `integral_rpow_norm_stft_le`,
  `integral_integral_rpow_norm_stft_le`.
- Sharpness witness (`Gabor.Euclidean`): `integral_rpow_norm_stft_gaussian_two_eq`.

## References

* Mohd Younus Bhat, Aamir Hamid Dar, Didar Urynbassarova, Altyn Urynbassarova, *Quadratic phase
  wave packet transform*, arXiv:2202.12942 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate Real SchwartzMap

namespace Gabor.Euclidean

/-! ### Helper lemmas for `eLpNorm`, `p = 2`, and Beckner--Young constants -/

private lemma eLpNorm_ofReal_eq_lintegral_rpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℂ} (hf : AEStronglyMeasurable f μ) {r : ℝ} (hr : 0 < r) :
    eLpNorm f (ENNReal.ofReal r) μ = (∫⁻ a : α, ‖f a‖ₑ ^ r ∂μ) ^ (1 / r) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr).ne'
    ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hr.le]

private lemma lintegral_enorm_rpow_eq_eLpNorm_rpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℂ} (hf : AEStronglyMeasurable f μ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ a : α, ‖f a‖ₑ ^ r ∂μ = eLpNorm f (ENNReal.ofReal r) μ ^ r := by
  rw [eLpNorm_ofReal_eq_lintegral_rpow hf hr, ← ENNReal.rpow_mul,
    one_div_mul_cancel hr.ne', ENNReal.rpow_one]

private lemma lintegral_enorm_sq_schwartz (φ : 𝓢(ℝ, ℂ)) :
    ∫⁻ t : ℝ, ‖(φ : ℝ → ℂ) t‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (‖φ.toLp 2 (volume : Measure ℝ)‖ ^ 2) := by
  rw [lintegral_enorm_rpow_eq_eLpNorm_rpow φ.continuous.aestronglyMeasurable zero_lt_two,
    ENNReal.ofReal_ofNat, ENNReal.rpow_two,
    ← ENNReal.ofReal_toReal (φ.memLp 2 two_ne_zero volume).eLpNorm_lt_top.ne,
    ← φ.norm_toLp, ENNReal.ofReal_pow (norm_nonneg _)]

private lemma lintegral_enorm_sq_schwartz_rpow (φ : 𝓢(ℝ, ℂ)) {p : ℝ} (hp : 0 < p) :
    (∫⁻ t : ℝ, ‖(φ : ℝ → ℂ) t‖ₑ ^ (2 : ℝ)) ^ (p / 2) =
      ENNReal.ofReal (‖φ.toLp 2 (volume : Measure ℝ)‖ ^ p) := by
  rw [lintegral_enorm_sq_schwartz φ,
    ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat,
    mul_div_cancel₀ _ two_ne_zero]

private lemma lintegral_rpow_stft_two (g f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫⁻ q : ℝ × ℝ, ‖stft g f q.1 q.2‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((2 / (2 : ℝ)) * (‖g‖ * ‖f‖) ^ (2 : ℝ)) := by
  have hpt : (fun q : ℝ × ℝ ↦ ‖stft g f q.1 q.2‖ₑ ^ (2 : ℝ)) =
      fun q : ℝ × ℝ ↦ ENNReal.ofReal (‖stft g f q.1 q.2‖ ^ 2) := by
    ext q
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
      Real.rpow_two]
  rw [hpt, ← ofReal_integral_eq_lintegral_ofReal (integrable_norm_stft_sq g f)
    (.of_forall fun _ ↦ sq_nonneg _), integral_norm_stft_sq]
  refine le_of_eq (congrArg ENNReal.ofReal ?_)
  rw [Real.rpow_two]
  ring

private lemma rpow_div_eq_mul_rpow_neg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    (a / b) ^ x = a ^ x * b ^ (-x) := by
  rw [Real.div_rpow ha.le hb.le, div_eq_mul_inv, ← Real.rpow_neg hb.le]

private lemma becknerYoungConst_rpow_eq {a b : ℝ} (hab : a.HolderConjugate b) :
    becknerYoungConst a = a ^ (1 / (2 * a)) * b ^ (-(1 / (2 * b))) := by
  rw [becknerYoungConst_eq_of_holderConjugate hab, Real.sqrt_eq_rpow,
    rpow_div_eq_mul_rpow_neg (Real.rpow_pos_of_pos hab.pos _)
      (Real.rpow_pos_of_pos hab.symm.pos _),
    ← Real.rpow_mul hab.pos.le, ← Real.rpow_mul hab.symm.pos.le]
  congr 1 <;> (congr 1; ring)

private lemma holderConjugate_of_one_lt {a b : ℝ} (ha : 1 < a)
    (hsum : 1 / a + 1 / b = 1) : a.HolderConjugate b := by
  rw [Real.holderConjugate_iff]
  exact ⟨ha, by simpa only [one_div] using hsum⟩

private lemma lieb_becknerYoungConst_eq {p : ℝ} (hp : 2 < p) :
    becknerYoungConst (p / (p - 1)) ^ p *
      (becknerYoungConst (2 * (p - 1) / p) ^ 2 *
        becknerYoungConst ((p - 1) / (p - 2))) ^ (p - 1) = 2 / p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have h2p1_ne : 2 * (p - 1) ≠ 0 := by positivity
  have hq_gt : 1 < p / (p - 1) := by rw [lt_div_iff₀ hp1]; linarith
  have hs_gt : 1 < 2 * (p - 1) / p := by rw [lt_div_iff₀ hp0]; linarith
  have hr'_gt : 1 < (p - 1) / (p - 2) := by rw [lt_div_iff₀ hp2]; linarith
  have hq_conj : (p / (p - 1)).HolderConjugate p :=
    holderConjugate_of_one_lt hq_gt (by
      rw [one_div_div, ← add_div, sub_add_cancel, div_self hp0.ne'])
  have hs_conj : (2 * (p - 1) / p).HolderConjugate (2 * (p - 1) / (p - 2)) :=
    holderConjugate_of_one_lt hs_gt (by
      rw [one_div_div, one_div_div, ← add_div,
        show p + (p - 2) = 2 * (p - 1) by ring, div_self h2p1_ne])
  have hr'_conj : ((p - 1) / (p - 2)).HolderConjugate (p - 1) :=
    holderConjugate_of_one_lt hr'_gt (by
      rw [one_div_div, ← add_div, show p - 2 + 1 = p - 1 by ring, div_self hp1.ne'])
  have hterm1 : becknerYoungConst (p / (p - 1)) ^ p =
      p ^ ((p - 2) / 2) * (p - 1) ^ (-(p - 1) / 2) := by
    have hexp_q : 1 / (2 * (p / (p - 1))) = (p - 1) / (2 * p) := by
      field_simp [hp0.ne', hp1.ne']
    rw [becknerYoungConst_rpow_eq hq_conj, rpow_div_eq_mul_rpow_neg hp0 hp1, hexp_q,
      show p ^ ((p - 1) / (2 * p)) * (p - 1) ^ (-((p - 1) / (2 * p))) * p ^ (-(1 / (2 * p))) =
        (p ^ ((p - 1) / (2 * p)) * p ^ (-(1 / (2 * p)))) * (p - 1) ^ (-((p - 1) / (2 * p))) by
        ring,
      ← Real.rpow_add hp0,
      show (p - 1) / (2 * p) + -(1 / (2 * p)) = (p - 2) / (2 * p) by
        rw [← sub_eq_add_neg, ← sub_div]; ring,
      Real.mul_rpow (Real.rpow_nonneg hp0.le _) (Real.rpow_nonneg hp1.le _),
      ← Real.rpow_mul hp0.le, ← Real.rpow_mul hp1.le,
      show (p - 2) / (2 * p) * p = (p - 2) / 2 by
        rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hp0.ne'],
      show -((p - 1) / (2 * p)) * p = -(p - 1) / 2 by
        rw [neg_mul, div_mul_eq_mul_div, mul_div_mul_right _ _ hp0.ne', neg_div]]
  have hterm2 : becknerYoungConst (2 * (p - 1) / p) ^ 2 =
      2 ^ (1 / (p - 1)) * (p - 1) ^ (1 / (p - 1)) *
        p ^ (-(p / (2 * (p - 1)))) * (p - 2) ^ ((p - 2) / (2 * (p - 1))) := by
    rw [becknerYoungConst_eq_of_holderConjugate hs_conj,
      Real.sq_sqrt (div_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (by positivity) _)),
      one_div_div, one_div_div,
      rpow_div_eq_mul_rpow_neg (by positivity) hp0,
      div_eq_mul_inv,
      rpow_div_eq_mul_rpow_neg (by positivity) hp2,
      mul_inv, ← Real.rpow_neg (by positivity), ← Real.rpow_neg hp2.le, neg_neg,
      show (2 * (p - 1)) ^ (p / (2 * (p - 1))) * p ^ (-(p / (2 * (p - 1)))) *
          ((2 * (p - 1)) ^ (-((p - 2) / (2 * (p - 1)))) * (p - 2) ^ ((p - 2) / (2 * (p - 1)))) =
        ((2 * (p - 1)) ^ (p / (2 * (p - 1))) * (2 * (p - 1)) ^ (-((p - 2) / (2 * (p - 1))))) *
          p ^ (-(p / (2 * (p - 1)))) * (p - 2) ^ ((p - 2) / (2 * (p - 1))) by ring,
      ← Real.rpow_add (by positivity),
      show p / (2 * (p - 1)) + -((p - 2) / (2 * (p - 1))) = 1 / (p - 1) by
        rw [← sub_eq_add_neg, ← sub_div, show p - (p - 2) = 2 * 1 by ring,
          mul_div_mul_left 1 (p - 1) (two_ne_zero : (2 : ℝ) ≠ 0)],
      Real.mul_rpow zero_le_two hp1.le]
  have hterm3 : becknerYoungConst ((p - 1) / (p - 2)) =
      (p - 1) ^ ((p - 3) / (2 * (p - 1))) * (p - 2) ^ (-((p - 2) / (2 * (p - 1)))) := by
    have hexp_r : 1 / (2 * ((p - 1) / (p - 2))) = (p - 2) / (2 * (p - 1)) := by
      field_simp [hp1.ne', hp2.ne']
    rw [becknerYoungConst_rpow_eq hr'_conj, rpow_div_eq_mul_rpow_neg hp1 hp2, hexp_r,
      show (p - 1) ^ ((p - 2) / (2 * (p - 1))) * (p - 2) ^ (-((p - 2) / (2 * (p - 1)))) *
          (p - 1) ^ (-(1 / (2 * (p - 1)))) =
        ((p - 1) ^ ((p - 2) / (2 * (p - 1))) * (p - 1) ^ (-(1 / (2 * (p - 1))))) *
          (p - 2) ^ (-((p - 2) / (2 * (p - 1)))) by ring,
      ← Real.rpow_add hp1,
      show (p - 2) / (2 * (p - 1)) + -(1 / (2 * (p - 1))) = (p - 3) / (2 * (p - 1)) by
        rw [← sub_eq_add_neg, ← sub_div]; ring]
  have hprod23 : becknerYoungConst (2 * (p - 1) / p) ^ 2 *
      becknerYoungConst ((p - 1) / (p - 2)) =
      2 ^ (1 / (p - 1)) * (p - 1) ^ (1 / 2 : ℝ) * p ^ (-(p / (2 * (p - 1)))) := by
    rw [hterm2, hterm3,
      show 2 ^ (1 / (p - 1)) * (p - 1) ^ (1 / (p - 1)) *
          p ^ (-(p / (2 * (p - 1)))) * (p - 2) ^ ((p - 2) / (2 * (p - 1))) *
          ((p - 1) ^ ((p - 3) / (2 * (p - 1))) * (p - 2) ^ (-((p - 2) / (2 * (p - 1))))) =
        2 ^ (1 / (p - 1)) *
          ((p - 1) ^ (1 / (p - 1)) * (p - 1) ^ ((p - 3) / (2 * (p - 1)))) *
          p ^ (-(p / (2 * (p - 1)))) *
          ((p - 2) ^ ((p - 2) / (2 * (p - 1))) * (p - 2) ^ (-((p - 2) / (2 * (p - 1))))) by ring,
      ← Real.rpow_add hp1, ← Real.rpow_add hp2, add_neg_cancel, Real.rpow_zero, mul_one,
      show 1 / (p - 1) + (p - 3) / (2 * (p - 1)) = 1 / 2 by
        rw [show 1 / (p - 1) = (2 * 1) / (2 * (p - 1)) by
          rw [mul_div_mul_left 1 (p - 1) (two_ne_zero : (2 : ℝ) ≠ 0)],
          ← add_div, show 2 * 1 + (p - 3) = 1 * (p - 1) by ring,
          mul_div_mul_right 1 2 hp1.ne']]
  rw [hterm1, hprod23,
    Real.mul_rpow (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hp1.le _))
      (Real.rpow_nonneg hp0.le _),
    Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hp1.le _),
    ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hp1.le, ← Real.rpow_mul hp0.le,
    one_div_mul_cancel hp1.ne', Real.rpow_one,
    show p ^ ((p - 2) / 2) * (p - 1) ^ (-(p - 1) / 2) *
        (2 * (p - 1) ^ ((1 / 2 : ℝ) * (p - 1)) * p ^ (-(p / (2 * (p - 1))) * (p - 1))) =
      2 * (p ^ ((p - 2) / 2) * p ^ (-(p / (2 * (p - 1))) * (p - 1))) *
        ((p - 1) ^ (-(p - 1) / 2) * (p - 1) ^ ((1 / 2 : ℝ) * (p - 1))) by ring,
    ← Real.rpow_add hp0, ← Real.rpow_add hp1,
    show (p - 2) / 2 + -(p / (2 * (p - 1))) * (p - 1) = -1 by field_simp [hp1.ne']; ring,
    show -(p - 1) / 2 + (1 / 2 : ℝ) * (p - 1) = 0 by ring,
    Real.rpow_neg_one, Real.rpow_zero, mul_one, div_eq_mul_inv]

/-! ### Schwartz-space estimate for `2 < p` -/

private lemma lintegral_rpow_stft_slice_schwartz {p : ℝ} (hp : 2 < p)
    (φ ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    ∫⁻ ω : ℝ, ‖stft (φ.toLp 2 volume) (ψ.toLp 2 volume) x ω‖ₑ ^ p ≤
      ENNReal.ofReal (becknerYoungConst (p / (p - 1)) ^ p) *
        (∫⁻ t : ℝ, ‖(ψ : ℝ → ℂ) t‖ₑ ^ (p / (p - 1)) *
          ‖(φ : ℝ → ℂ) (t - x)‖ₑ ^ (p / (p - 1))) ^ (p / (p / (p - 1))) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  set q : ℝ := p / (p - 1)
  have hq0 : 0 < q := div_pos hp0 hp1
  have hq_gt : 1 < q := by simp only [q]; rw [lt_div_iff₀ hp1]; linarith
  have hq_lt : q < 2 := by simp only [q]; rw [div_lt_iff₀ hp1]; linarith
  set qₑ : ℝ≥0∞ := ENNReal.ofReal q
  have hqₑ_gt : 1 < qₑ := ENNReal.one_lt_ofReal.mpr hq_gt
  have hqₑ_le : qₑ ≤ 2 := (ENNReal.ofReal_le_ofReal hq_lt.le).trans (by norm_num)
  have hqₑ_toReal : qₑ.toReal = q := ENNReal.toReal_ofReal hq0.le
  have : Fact (1 ≤ qₑ) := ⟨hqₑ_gt.le⟩
  have hconj_ne_top : qₑ.conjExponent ≠ ∞ :=
    (ENNReal.HolderConjugate.ne_top_iff_ne_one qₑ.conjExponent qₑ).mpr hqₑ_gt.ne'
  have hconj_real : qₑ.toReal.HolderConjugate qₑ.conjExponent.toReal :=
    ENNReal.HolderConjugate.toReal (by rwa [hqₑ_toReal])
  rw [hqₑ_toReal] at hconj_real
  have hconj_eq : qₑ.conjExponent = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_toReal hconj_ne_top, hconj_real.conjugate_eq]
    congr 1
    simp only [q]
    field_simp [hp0.ne', hp1.ne']
    ring
  let h : ℝ → ℂ := fun t ↦ (ψ : ℝ → ℂ) t * star ((φ : ℝ → ℂ) (t - x))
  have hh_int : Integrable h volume := by
    have hφ_sub : MemLp (fun t : ℝ ↦ star ((φ : ℝ → ℂ) (t - x))) 2 volume :=
      ((φ.memLp 2 two_ne_zero volume).comp_measurePreserving
        (measurePreserving_sub_right volume x)).norm.mono'
        (continuous_star.comp
          (φ.continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
        (.of_forall fun t ↦ by simp)
    exact (ψ.memLp 2 two_ne_zero volume).integrable_mul hφ_sub
  have hh_cont : Continuous h :=
    ψ.continuous.mul (continuous_star.comp
      (φ.continuous.comp (continuous_id.sub continuous_const)))
  have hstft_ft : (fun ω : ℝ ↦ stft (φ.toLp 2 volume) (ψ.toLp 2 volume) x ω) = 𝓕 h := by
    ext ω
    rw [φ.toLp_of_ne_zero two_ne_zero, ψ.toLp_of_ne_zero two_ne_zero,
      stft_toLp_eq_stftFun (φ.memLp 2 two_ne_zero volume) (ψ.memLp 2 two_ne_zero volume),
      stftFun_eq_fourier]
  have hhy := hh_int.eLpNorm_fourier_oneDim_le_becknerYoungConst hqₑ_gt.le hqₑ_le
  rw [← hstft_ft, hconj_eq, hqₑ_toReal] at hhy
  have hrpow := ENNReal.rpow_le_rpow hhy hp0.le
  have hlhs_cont : Continuous (fun ω : ℝ ↦ stft (φ.toLp 2 volume) (ψ.toLp 2 volume) x ω) :=
    (continuous_stft _ _).comp (continuous_const.prodMk continuous_id)
  rw [← lintegral_enorm_rpow_eq_eLpNorm_rpow hlhs_cont.aestronglyMeasurable hp0,
    ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    ENNReal.ofReal_rpow_of_nonneg (becknerYoungConst_pos hq_gt).le hp0.le] at hrpow
  refine hrpow.trans_eq ?_
  congr 1
  have hq_norm : eLpNorm h qₑ volume = (∫⁻ t : ℝ, ‖h t‖ₑ ^ q) ^ (1 / q) := by
    dsimp only [qₑ]
    exact eLpNorm_ofReal_eq_lintegral_rpow hh_cont.aestronglyMeasurable hq0
  rw [hq_norm, ← ENNReal.rpow_mul, one_div_mul_eq_div]
  congr 1
  refine lintegral_congr fun t ↦ ?_
  dsimp only [h]
  rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
  simp

private lemma lintegral_rpow_stft_schwartz {p : ℝ} (hp : 2 < p) (φ ψ : 𝓢(ℝ, ℂ)) :
    ∫⁻ pair : ℝ × ℝ, ‖stft (φ.toLp 2 volume) (ψ.toLp 2 volume) pair.1 pair.2‖ₑ ^ p ≤
      ENNReal.ofReal ((2 / p) *
        (‖φ.toLp 2 (volume : Measure ℝ)‖ * ‖ψ.toLp 2 (volume : Measure ℝ)‖) ^ p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  set q : ℝ := p / (p - 1)
  set s : ℝ := 2 * (p - 1) / p
  set r : ℝ := p - 1
  set r' : ℝ := (p - 1) / (p - 2)
  have hq0 : 0 < q := div_pos hp0 hp1
  have hs0 : 0 < s := div_pos (by positivity) hp0
  have hr0 : 0 < r := hp1
  have hq_gt : 1 < q := by simp only [q]; rw [lt_div_iff₀ hp1]; linarith
  have hs_gt : 1 < s := by simp only [s]; rw [lt_div_iff₀ hp0]; linarith
  have hr_gt : 1 < r := by simp only [r]; linarith
  have hr'_gt : 1 < r' := by simp only [r']; rw [lt_div_iff₀ hp2]; linarith
  have hrr' : r.HolderConjugate r' :=
    holderConjugate_of_one_lt hr_gt (by
      simp only [r, r']; rw [one_div_div, ← add_div, show 1 + (p - 2) = p - 1 by ring,
        div_self hp1.ne'])
  have hssr : 1 / s + 1 / s = 1 + 1 / r := by
    simp only [s, r]
    rw [one_div_div, ← two_mul, ← mul_div_assoc,
      mul_div_mul_left p (p - 1) (two_ne_zero : (2 : ℝ) ≠ 0),
      one_add_div hp1.ne', sub_add_cancel]
  have hp_div_q : p / q = r := by
    simp only [q, r]; rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hp0.ne']
  have hqs : q * s = 2 := by
    simp only [q, s]
    rw [div_mul_div_comm, mul_comm p, mul_div_mul_comm, mul_div_cancel_right₀ _ hp1.ne',
      div_self hp0.ne', mul_one]
  have hsr : (1 / s) * r = p / 2 := by
    simp only [s, r]; rw [one_div_div, div_mul_eq_mul_div, mul_div_mul_right _ _ hp1.ne']
  let F : ℝ → ℝ≥0∞ := fun t ↦ ‖(ψ : ℝ → ℂ) t‖ₑ ^ q
  let G : ℝ → ℝ≥0∞ := fun u ↦ ‖(φ : ℝ → ℂ) (-u)‖ₑ ^ q
  have hF_meas : Measurable F := (ψ.continuous.measurable.eNorm).pow_const q
  have hG_meas : Measurable G :=
    ((φ.continuous.comp continuous_neg).measurable.eNorm).pow_const q
  have hconv_meas : Measurable (fun x : ℝ ↦ (∫⁻ t : ℝ, F t * G (x - t)) ^ r) :=
    (((hF_meas.comp measurable_snd).mul
      (hG_meas.comp (measurable_fst.sub measurable_snd))).lintegral_prod_right').pow_const r
  have hmeas_pair : Measurable (fun pair : ℝ × ℝ ↦
      ‖stft (φ.toLp 2 volume) (ψ.toLp 2 volume) pair.1 pair.2‖ₑ ^ p) :=
    ((continuous_stft _ _).measurable.eNorm).pow_const p
  have hyoung := ENNReal.rpow_le_rpow
    (lintegral_rpow_conv_le_becknerYoungConst hs_gt hs_gt hr_gt hrr' hssr hF_meas hG_meas)
    hr0.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ENNReal.mul_rpow_of_nonneg _ _ hr0.le,
    ENNReal.ofReal_rpow_of_nonneg
      (by have := becknerYoungConst_pos hs_gt; have := becknerYoungConst_pos hr'_gt; positivity)
      hr0.le,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hsr] at hyoung
  have hF_int : (∫⁻ t : ℝ, F t ^ s) ^ (p / 2) =
      ENNReal.ofReal (‖ψ.toLp 2 (volume : Measure ℝ)‖ ^ p) := by
    have hpt : (fun t : ℝ ↦ F t ^ s) = fun t : ℝ ↦ ‖(ψ : ℝ → ℂ) t‖ₑ ^ (2 : ℝ) := by
      ext t; dsimp only [F]; rw [← ENNReal.rpow_mul, hqs]
    rw [hpt]
    exact lintegral_enorm_sq_schwartz_rpow ψ hp0
  have hG_int : (∫⁻ u : ℝ, G u ^ s) ^ (p / 2) =
      ENNReal.ofReal (‖φ.toLp 2 (volume : Measure ℝ)‖ ^ p) := by
    have hpt : (fun u : ℝ ↦ G u ^ s) = fun u : ℝ ↦ ‖(φ : ℝ → ℂ) (-u)‖ₑ ^ (2 : ℝ) := by
      ext u; dsimp only [G]; rw [← ENNReal.rpow_mul, hqs]
    rw [hpt, lintegral_neg_eq_self (fun u : ℝ ↦ ‖(φ : ℝ → ℂ) u‖ₑ ^ (2 : ℝ))]
    exact lintegral_enorm_sq_schwartz_rpow φ hp0
  rw [hF_int, hG_int] at hyoung
  rw [Measure.volume_eq_prod, lintegral_prod _ hmeas_pair.aemeasurable]
  calc ∫⁻ x : ℝ, ∫⁻ ω : ℝ, ‖stft (φ.toLp 2 volume) (ψ.toLp 2 volume) x ω‖ₑ ^ p
      ≤ ∫⁻ x : ℝ, ENNReal.ofReal (becknerYoungConst q ^ p) *
          (∫⁻ t : ℝ, F t * G (x - t)) ^ r := lintegral_mono fun x ↦ by
        have hsl := lintegral_rpow_stft_slice_schwartz hp φ ψ x
        dsimp only [q] at hsl ⊢
        rw [hp_div_q] at hsl
        refine hsl.trans_eq ?_
        congr 2
        refine lintegral_congr fun t ↦ ?_
        dsimp only [F, G, q]
        rw [neg_sub]
    _ = ENNReal.ofReal (becknerYoungConst q ^ p) * ∫⁻ x : ℝ, (∫⁻ t : ℝ, F t * G (x - t)) ^ r :=
        lintegral_const_mul _ hconv_meas
    _ ≤ ENNReal.ofReal (becknerYoungConst q ^ p) *
          (ENNReal.ofReal ((becknerYoungConst s * becknerYoungConst s *
            becknerYoungConst r') ^ r) *
            ENNReal.ofReal (‖ψ.toLp 2 (volume : Measure ℝ)‖ ^ p) *
            ENNReal.ofReal (‖φ.toLp 2 (volume : Measure ℝ)‖ ^ p)) :=
        mul_le_mul_right hyoung _
    _ = ENNReal.ofReal ((2 / p) *
          (‖φ.toLp 2 (volume : Measure ℝ)‖ * ‖ψ.toLp 2 (volume : Measure ℝ)‖) ^ p) := by
        have hconst_nn : 0 ≤ (becknerYoungConst s * becknerYoungConst s *
            becknerYoungConst r') ^ r :=
          Real.rpow_nonneg
            (by have := becknerYoungConst_pos hs_gt
                have := becknerYoungConst_pos hr'_gt
                positivity) _
        rw [mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
          ← ENNReal.ofReal_mul hconst_nn,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (becknerYoungConst_pos hq_gt).le _)]
        congr 1
        have hconst := lieb_becknerYoungConst_eq hp
        dsimp only [q, s, r, r']
        rw [show becknerYoungConst (2 * (p - 1) / p) * becknerYoungConst (2 * (p - 1) / p) =
            becknerYoungConst (2 * (p - 1) / p) ^ 2 by ring,
          ← mul_assoc, hconst, mul_comm (‖ψ.toLp 2 (volume : Measure ℝ)‖ ^ p),
          ← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]

/-! ### Density extension to `L²(ℝ, ℂ)` and public bounds -/

private lemma exists_schwartz_tendsto_lp (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ∃ φ : ℕ → 𝓢(ℝ, ℂ),
      Tendsto (fun n ↦ (φ n).toLp 2 (volume : Measure ℝ)) atTop (𝓝 g) := by
  have hdense := SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2)
    (μ := (volume : Measure ℝ)) ENNReal.ofNat_ne_top g
  have hex : ∀ n : ℕ, ∃ φ : 𝓢(ℝ, ℂ),
      dist ((φ.toLp 2 (volume : Measure ℝ))) g < 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨y, ⟨φ, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp hdense
      (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨φ, by rwa [dist_comm]⟩
  choose φ hφ using hex
  exact ⟨φ, tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ (hφ n).le) tendsto_one_div_add_atTop_nhds_zero_nat)⟩

/-- **Lieb's sharp $L^p$ STFT uncertainty inequality** in extended-real Lebesgue integral form:
for every $2 \le p < \infty$ and all $g, f \in L^2(\mathbb{R}, \mathbb{C})$,
$$\int_{\mathbb{R} \times \mathbb{R}} \|V_g f(x, \omega)\|^p\, \mathrm{d}(x, \omega)
  \le \frac{2}{p} \bigl(\|g\|_{L^2(\mathbb{R})} \|f\|_{L^2(\mathbb{R})}\bigr)^p.$$ -/
theorem lintegral_rpow_stft_le {p : ℝ} (hp : 2 ≤ p)
    (g f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫⁻ q : ℝ × ℝ, ‖stft g f q.1 q.2‖ₑ ^ p ≤
      ENNReal.ofReal ((2 / p) * (‖g‖ * ‖f‖) ^ p) := by
  rcases hp.eq_or_lt with rfl | hp_gt
  · exact lintegral_rpow_stft_two g f
  · have hp0 : 0 < p := by linarith
    obtain ⟨φ, hφ⟩ := exists_schwartz_tendsto_lp g
    obtain ⟨ψ, hψ⟩ := exists_schwartz_tendsto_lp f
    let gₙ : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun n ↦ (φ n).toLp 2 (volume : Measure ℝ)
    let fₙ : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun n ↦ (ψ n).toLp 2 (volume : Measure ℝ)
    have hpt_stft : ∀ q : ℝ × ℝ,
        Tendsto (fun n ↦ stft (gₙ n) (fₙ n) q.1 q.2) atTop (𝓝 (stft g f q.1 q.2)) := fun q ↦ by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hzero : Tendsto (fun n ↦ ‖gₙ n - g‖ * ‖fₙ n‖ + ‖g‖ * ‖fₙ n - f‖) atTop
          (𝓝 (0 * ‖f‖ + ‖g‖ * 0)) :=
        ((tendsto_iff_norm_sub_tendsto_zero.mp hφ).mul hψ.norm).add
          (tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp hψ))
      rw [zero_mul, mul_zero, add_zero] at hzero
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hzero
      rw [show stft (gₙ n) (fₙ n) q.1 q.2 - stft g f q.1 q.2 =
          stft (gₙ n - g) (fₙ n) q.1 q.2 + stft g (fₙ n - f) q.1 q.2 by
        rw [stft_sub_left, stft_sub_right]; ring]
      exact (norm_add_le _ _).trans (add_le_add (norm_stft_le _ _ _ _) (norm_stft_le _ _ _ _))
    have hcont_enorm : Continuous (fun z : ℂ ↦ ‖z‖ₑ ^ p) := by
      have heq : (fun z : ℂ ↦ ‖z‖ₑ ^ p) = fun z : ℂ ↦ ENNReal.ofReal (‖z‖ ^ p) := by
        ext z; rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
      rw [heq]
      exact ENNReal.continuous_ofReal.comp
        ((Real.continuous_rpow_const hp0.le).comp continuous_norm)
    have hpt_enorm : ∀ q : ℝ × ℝ,
        Tendsto (fun n ↦ ‖stft (gₙ n) (fₙ n) q.1 q.2‖ₑ ^ p) atTop
          (𝓝 (‖stft g f q.1 q.2‖ₑ ^ p)) := fun q ↦
      (hcont_enorm.tendsto _).comp (hpt_stft q)
    have hrhs_tendsto :
        Tendsto (fun n ↦ ENNReal.ofReal ((2 / p) * (‖gₙ n‖ * ‖fₙ n‖) ^ p)) atTop
          (𝓝 (ENNReal.ofReal ((2 / p) * (‖g‖ * ‖f‖) ^ p))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul
          (((Real.continuous_rpow_const hp0.le).tendsto _).comp (hφ.norm.mul hψ.norm)))
    have hmeas : ∀ n : ℕ, Measurable (fun q : ℝ × ℝ ↦ ‖stft (gₙ n) (fₙ n) q.1 q.2‖ₑ ^ p) :=
      fun n ↦ ((continuous_stft _ _).measurable.eNorm).pow_const p
    calc ∫⁻ q : ℝ × ℝ, ‖stft g f q.1 q.2‖ₑ ^ p
        = ∫⁻ q : ℝ × ℝ, liminf (fun n ↦ ‖stft (gₙ n) (fₙ n) q.1 q.2‖ₑ ^ p) atTop := by
          congr 1; ext q; exact (hpt_enorm q).liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ q : ℝ × ℝ, ‖stft (gₙ n) (fₙ n) q.1 q.2‖ₑ ^ p) atTop :=
          lintegral_liminf_le hmeas
      _ ≤ liminf (fun n ↦ ENNReal.ofReal ((2 / p) * (‖gₙ n‖ * ‖fₙ n‖) ^ p)) atTop :=
          liminf_le_liminf (Eventually.of_forall fun n ↦
            lintegral_rpow_stft_schwartz hp_gt (φ n) (ψ n))
      _ = ENNReal.ofReal ((2 / p) * (‖g‖ * ‖f‖) ^ p) := hrhs_tendsto.liminf_eq

/-- **Lieb's sharp $L^p$ STFT norm inequality**: for every $2 \le p < \infty$ and all
$g, f \in L^2(\mathbb{R}, \mathbb{C})$,
$$\|V_g f\|_{L^p(\mathbb{R} \times \mathbb{R})}
  \le \left(\frac{2}{p}\right)^{1/p} \|g\|_{L^2(\mathbb{R})} \|f\|_{L^2(\mathbb{R})}.$$ -/
theorem eLpNorm_stft_le {p : ℝ} (hp : 2 ≤ p)
    (g f : Lp ℂ 2 (volume : Measure ℝ)) :
    eLpNorm (fun q : ℝ × ℝ ↦ stft g f q.1 q.2) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((2 / p) ^ (1 / p) * (‖g‖ * ‖f‖)) := by
  have hp0 : 0 < p := by linarith
  rw [eLpNorm_ofReal_eq_lintegral_rpow (continuous_stft g f).aestronglyMeasurable hp0]
  refine (ENNReal.rpow_le_rpow (lintegral_rpow_stft_le hp g f) (by positivity)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- For every $2 \le p < \infty$ and all $g, f \in L^2(\mathbb{R}, \mathbb{C})$, the short-time
Fourier transform $(x, \omega) \mapsto V_g f(x, \omega)$ belongs to
$L^p(\mathbb{R} \times \mathbb{R}, \mathbb{C})$. -/
theorem memLp_stft_of_two_le {p : ℝ} (hp : 2 ≤ p)
    (g f : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun q : ℝ × ℝ ↦ stft g f q.1 q.2) (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  rw [memLp_iff_eLpNorm_of_ne_zero hp_ne,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top
      (continuous_stft g f).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
    ((lintegral_rpow_stft_le hp g f).trans_lt ENNReal.ofReal_lt_top).ne

/-- For every $2 \le p < \infty$ and all $g, f \in L^2(\mathbb{R}, \mathbb{C})$, the function
$(x, \omega) \mapsto \|V_g f(x, \omega)\|^p$ is Lebesgue integrable on
$\mathbb{R} \times \mathbb{R}$. -/
theorem integrable_rpow_norm_stft {p : ℝ} (hp : 2 ≤ p)
    (g f : Lp ℂ 2 (volume : Measure ℝ)) :
    Integrable (fun q : ℝ × ℝ ↦ ‖stft g f q.1 q.2‖ ^ p) volume := by
  have hp0 : 0 < p := by linarith
  have hcont : Continuous (fun q : ℝ × ℝ ↦ ‖stft g f q.1 q.2‖ ^ p) :=
    (continuous_stft g f).norm.rpow_const fun _ ↦ Or.inr hp0.le
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  change ∫⁻ q : ℝ × ℝ, ‖‖stft g f q.1 q.2‖ ^ p‖ₑ < ⊤
  have hpt : (fun q : ℝ × ℝ ↦ ‖‖stft g f q.1 q.2‖ ^ p‖ₑ) =
      fun q : ℝ × ℝ ↦ ‖stft g f q.1 q.2‖ₑ ^ p := by
    ext q
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p),
      ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  rw [hpt]
  exact (lintegral_rpow_stft_le hp g f).trans_lt ENNReal.ofReal_lt_top

/-- **Lieb's sharp $L^p$ STFT uncertainty inequality** on $\mathbb{R} \times \mathbb{R}$:
for every $2 \le p < \infty$ and all $g, f \in L^2(\mathbb{R}, \mathbb{C})$,
$$\int_{\mathbb{R} \times \mathbb{R}} \|V_g f(x, \omega)\|^p\, \mathrm{d}(x, \omega)
  \le \frac{2}{p} \bigl(\|g\|_{L^2(\mathbb{R})} \|f\|_{L^2(\mathbb{R})}\bigr)^p.$$ -/
theorem integral_rpow_norm_stft_le {p : ℝ} (hp : 2 ≤ p)
    (g f : Lp ℂ 2 (volume : Measure ℝ)) :
    (∫ q : ℝ × ℝ, ‖stft g f q.1 q.2‖ ^ p) ≤ (2 / p) * (‖g‖ * ‖f‖) ^ p := by
  have hp0 : 0 < p := by linarith
  have hrhs_nn : 0 ≤ (2 / p) * (‖g‖ * ‖f‖) ^ p := by positivity
  refine (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_rpow_norm_stft hp g f)
    (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
  have hpt : (fun q : ℝ × ℝ ↦ ENNReal.ofReal (‖stft g f q.1 q.2‖ ^ p)) =
      fun q : ℝ × ℝ ↦ ‖stft g f q.1 q.2‖ₑ ^ p := by
    ext q
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  rw [hpt]
  exact lintegral_rpow_stft_le hp g f

/-- Iterated-integral form of **Lieb's sharp $L^p$ STFT uncertainty inequality**:
for every $2 \le p < \infty$ and all $g, f \in L^2(\mathbb{R}, \mathbb{C})$,
$$\int_{\mathbb{R}} \int_{\mathbb{R}} \|V_g f(x, \omega)\|^p\, \mathrm{d}\omega\, \mathrm{d}x
  \le \frac{2}{p} \bigl(\|g\|_{L^2(\mathbb{R})} \|f\|_{L^2(\mathbb{R})}\bigr)^p.$$ -/
theorem integral_integral_rpow_norm_stft_le {p : ℝ} (hp : 2 ≤ p)
    (g f : Lp ℂ 2 (volume : Measure ℝ)) :
    (∫ x : ℝ, ∫ ω : ℝ, ‖stft g f x ω‖ ^ p) ≤ (2 / p) * (‖g‖ * ‖f‖) ^ p := by
  have hint : Integrable (fun q : ℝ × ℝ ↦ ‖stft g f q.1 q.2‖ ^ p) (volume.prod volume) := by
    simpa only [Measure.volume_eq_prod] using integrable_rpow_norm_stft hp g f
  rw [← integral_prod _ hint, ← Measure.volume_eq_prod]
  exact integral_rpow_norm_stft_le hp g f

/-- **Gaussian sharpness witness at $p = 2$**: the canonical $L^2$-normalized Gaussian window
`Gabor.gaussianWindowLp` achieves exact equality in Lieb's $L^p$ STFT inequality at $p = 2$ with
strictly nonzero phase-space integral. -/
theorem integral_rpow_norm_stft_gaussian_two_eq :
    (∫ q : ℝ × ℝ, ‖stft Gabor.gaussianWindowLp Gabor.gaussianWindowLp q.1 q.2‖ ^ (2 : ℝ)) =
      (2 / (2 : ℝ)) * (‖Gabor.gaussianWindowLp‖ * ‖Gabor.gaussianWindowLp‖) ^ (2 : ℝ) ∧
    (∫ q : ℝ × ℝ, ‖stft Gabor.gaussianWindowLp Gabor.gaussianWindowLp q.1 q.2‖ ^ (2 : ℝ)) ≠ 0 := by
  have heq :
      (∫ q : ℝ × ℝ, ‖stft Gabor.gaussianWindowLp Gabor.gaussianWindowLp q.1 q.2‖ ^ (2 : ℝ)) =
        1 := by
    simp_rw [Real.rpow_two]
    rw [integral_norm_stft_sq, Gabor.norm_gaussianWindowLp]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [heq, Gabor.norm_gaussianWindowLp]
    norm_num
  · rw [heq]
    exact one_ne_zero

end Gabor.Euclidean

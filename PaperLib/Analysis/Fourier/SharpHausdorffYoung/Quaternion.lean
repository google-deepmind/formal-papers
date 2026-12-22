/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.QuaternionFourier
public import PaperLib.Analysis.Fourier.SharpHausdorffYoung.Multidim

import PaperLib.MeasureTheory.Integral.SharpYoung.Tensor

/-!
# Sharp Hausdorff–Young Inequality for the Two-Sided Quaternionic Fourier Transform

This module establishes Lian's sharp Hausdorff–Young inequality for the two-sided Quaternionic
Fourier Transform (QFT) on `EuclideanSpace ℝ (Fin 2)` with values in Hamilton's quaternions
`ℍ := Quaternion ℝ`:

$$\|\mathcal{F}_{\mathbb{H}} f\|_{L^{p'}(\mathbb{R}^2, \mathbb{H})}
  \le C_p^2 \|f\|_{L^p(\mathbb{R}^2, \mathbb{H})},$$

for every exponent $1 \le p \le 2$ with Hölder conjugate $p' = p / (p - 1) \in [2, \infty]$,
where $C_p = \mathrm{becknerYoungConst}(p) = \bigl(p^{1/p} / (p')^{1/p'}\bigr)^{1/2} \le 1$
(with $C_p^2 < 1$ for $1 < p < 2$), and equality holds on the quaternionic Gaussian
$x \mapsto e^{-\pi \|x\|^2} q_0$.

Using the orthogonal complex splitting `Quaternion.splitEquiv : ℍ ≃ₗᵢ[ℝ] WithLp 2 (ℂ × ℂ)` of
the involution $q \mapsto i q j$, we construct the continuous $\mathbb{R}$-linear operator
`Quaternion.twoSidedQFTLp p hp₂ : Lp ℍ p volume →L[ℝ] Lp ℍ p.conjExponent volume`, show it
agrees almost everywhere with `Quaternion.twoSidedQFT` on $L^1 \cap L^p$ and with
`Quaternion.twoSidedQFTL2` at $p = 2$, and bound its norm by $C_p^2$ via the two-dimensional
complex Babenko–Beckner inequality
(`MeasureTheory.norm_fourierTransformLp_euclidean_le_becknerYoungConst`)
and Minkowski's integral inequality (`MeasureTheory.lintegral_rpow_lintegral_le`).

## Main declarations

* `Quaternion.twoSidedQFTLp`: continuous `ℝ`-linear Hausdorff–Young operator
  `Lp ℍ p volume →L[ℝ] Lp ℍ p.conjExponent volume` for `1 ≤ p ≤ 2`.
* `Quaternion.coeFn_twoSidedQFTLp_toLp`: almost-everywhere agreement with `Quaternion.twoSidedQFT`
  on `L¹(ℝ², ℍ) ∩ L^p(ℝ², ℍ)`.
* `Quaternion.norm_twoSidedQFTLp_le_becknerYoungConst`,
  `Quaternion.eLpNorm_twoSidedQFTLp_le_becknerYoungConst`: Lian's sharp Hausdorff–Young inequality
  `‖twoSidedQFTLp p hp₂ f‖ ≤ becknerYoungConst p.toReal ^ 2 * ‖f‖`.
* `Quaternion.Integrable.eLpNorm_twoSidedQFT_le_becknerYoungConst`,
  `Quaternion.Integrable.memLp_twoSidedQFT`: sharp Hausdorff–Young inequality for the QFT
  integral on `L¹(ℝ², ℍ) ∩ L^p(ℝ², ℍ)`.
* `Quaternion.eLpNorm_twoSidedQFT_gaussian_eq`: exact quaternionic Gaussian extremizer
  `x ↦ exp (-π ‖x‖²) * q₀` attaining equality for all `1 ≤ p ≤ 2`.

## References

* Bivek Gupta, Amit K. Verma, *Short time quaternion quadratic phase Fourier transform and its
  uncertainty principles*, arXiv:2204.09017 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Quaternion

open Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace Quaternion

/-! ### Section 1: The `L^p` Two-Sided Quaternionic Fourier Transform Operator -/

private noncomputable def reflectSndLpAux (p : ℝ≥0∞)
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  ((Lp.memLp f).comp_measurePreserving measurePreserving_reflectSnd).toLp (f ∘ reflectSnd)

private lemma reflectSndLpAux_coeFn {p : ℝ≥0∞}
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ⇑(reflectSndLpAux p f) =ᵐ[volume] f ∘ reflectSnd :=
  ((Lp.memLp f).comp_measurePreserving measurePreserving_reflectSnd).coeFn_toLp

private lemma norm_reflectSndLpAux {p : ℝ≥0∞}
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ‖reflectSndLpAux p f‖ = ‖f‖ := by
  have hemb : MeasurableEmbedding reflectSnd :=
    reflectSnd.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [reflectSndLpAux, Lp.norm_toLp, ← hemb.eLpNorm_map_measure,
    measurePreserving_reflectSnd.map_eq, ← Lp.norm_def]

private lemma reflectSndLpAux_add {p : ℝ≥0∞}
    (f g : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    reflectSndLpAux p (f + g) = reflectSndLpAux p f + reflectSndLpAux p g := by
  ext1
  filter_upwards [reflectSndLpAux_coeFn (f + g), reflectSndLpAux_coeFn f,
    reflectSndLpAux_coeFn g,
    measurePreserving_reflectSnd.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add f g),
    Lp.coeFn_add (reflectSndLpAux p f) (reflectSndLpAux p g)] with x h1 h2 h3 h4 h5
  rw [h1, h5, Pi.add_apply, h2, h3, h4, Function.comp_apply, Function.comp_apply,
    Function.comp_apply, Pi.add_apply]

private lemma reflectSndLpAux_smul {p : ℝ≥0∞} (r : ℝ)
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    reflectSndLpAux p (r • f) = r • reflectSndLpAux p f := by
  ext1
  filter_upwards [reflectSndLpAux_coeFn (r • f), reflectSndLpAux_coeFn f,
    measurePreserving_reflectSnd.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul r f),
    Lp.coeFn_smul r (reflectSndLpAux p f)] with x h1 h2 h3 h4
  rw [h1, h4, Pi.smul_apply, h2, h3, Function.comp_apply, Function.comp_apply, Pi.smul_apply]

private noncomputable def reflectSndLp' (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin 2))) →L[ℝ]
      Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  LinearMap.mkContinuous
    { toFun := reflectSndLpAux p
      map_add' := reflectSndLpAux_add
      map_smul' := fun r f ↦ by rw [RingHom.id_apply]; exact reflectSndLpAux_smul r f }
    1 fun f ↦ by rw [one_mul]; exact (norm_reflectSndLpAux f).le

private lemma reflectSndLp'_coeFn {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ⇑(reflectSndLp' p f) =ᵐ[volume] f ∘ reflectSnd :=
  reflectSndLpAux_coeFn f

private lemma splitPlus_basisPlus (z : ℂ) : splitPlusCLM ((z : ℍ) * basisPlus) = z := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  apply Complex.ext <;> simp [basisPlus_def] <;> field_simp [hne] <;> rw [hs] <;> ring

private lemma splitPlus_basisMinus (z : ℂ) : splitPlusCLM ((z : ℍ) * basisMinus) = 0 := by
  apply Complex.ext <;> simp [basisMinus_def]

private lemma splitMinus_basisPlus (z : ℂ) : splitMinusCLM ((z : ℍ) * basisPlus) = 0 := by
  apply Complex.ext <;> simp [basisPlus_def]

private lemma splitMinus_basisMinus (z : ℂ) : splitMinusCLM ((z : ℍ) * basisMinus) = z := by
  apply Complex.ext <;> simp [basisMinus_def]

/-- The continuous `ℝ`-linear two-sided Quaternionic Fourier Transform
`twoSidedQFTLp p hp₂ : Lp ℍ p volume →L[ℝ] Lp ℍ p.conjExponent volume` for `1 ≤ p ≤ 2`,
defined via the orthogonal complex splitting `ℍ ≃ₗᵢ[ℝ] ℂ ⊕₂ ℂ` and the 2D complex
Hausdorff–Young operator `MeasureTheory.fourierTransformLp`. -/
def twoSidedQFTLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp₂ : p ≤ 2) :
    Lp ℍ p (volume : Measure (EuclideanSpace ℝ (Fin 2))) →L[ℝ]
      Lp ℍ p.conjExponent (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  (recombinePlusCLM.compLpL p.conjExponent volume).comp
      ((reflectSndLp' p.conjExponent).comp
        (((fourierTransformLp (EuclideanSpace ℝ (Fin 2)) p hp₂).restrictScalars ℝ).comp
          (splitPlusCLM.compLpL p volume))) +
    (recombineMinusCLM.compLpL p.conjExponent volume).comp
      (((fourierTransformLp (EuclideanSpace ℝ (Fin 2)) p hp₂).restrictScalars ℝ).comp
        (splitMinusCLM.compLpL p volume))

/-- Almost-everywhere `+1`-eigenspace projection of `twoSidedQFTLp`. -/
theorem splitPlusCLM_coeFn_twoSidedQFTLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₂ : p ≤ 2)
    (f : Lp ℍ p (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    (fun ω ↦ splitPlusCLM (twoSidedQFTLp p hp₂ f ω)) =ᵐ[volume]
      fun ω ↦
        (fourierTransformLp (EuclideanSpace ℝ (Fin 2)) p hp₂
          (splitPlusCLM.compLpL p volume f)) (reflectSnd ω) := by
  let Fp := fourierTransformLp (EuclideanSpace ℝ (Fin 2)) p hp₂ (splitPlusCLM.compLpL p volume f)
  let Fm := fourierTransformLp (EuclideanSpace ℝ (Fin 2)) p hp₂ (splitMinusCLM.compLpL p volume f)
  change (fun ω ↦ splitPlusCLM
      ((recombinePlusCLM.compLp (reflectSndLp' p.conjExponent Fp) +
        recombineMinusCLM.compLp Fm) ω)) =ᵐ[volume]
    fun ω ↦ Fp (reflectSnd ω)
  filter_upwards [Lp.coeFn_add
      (recombinePlusCLM.compLp (reflectSndLp' p.conjExponent Fp))
      (recombineMinusCLM.compLp Fm),
    recombinePlusCLM.coeFn_compLp (reflectSndLp' p.conjExponent Fp),
    recombineMinusCLM.coeFn_compLp Fm,
    reflectSndLp'_coeFn Fp] with ω hadd hrP hrM href
  rw [hadd, Pi.add_apply, hrP, hrM, map_add, recombinePlusCLM_apply, recombineMinusCLM_apply,
    splitPlus_basisPlus, splitPlus_basisMinus, add_zero, href, Function.comp_apply]

/-- Almost-everywhere `-1`-eigenspace projection of `twoSidedQFTLp`. -/
theorem splitMinusCLM_coeFn_twoSidedQFTLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₂ : p ≤ 2)
    (f : Lp ℍ p (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    (fun ω ↦ splitMinusCLM (twoSidedQFTLp p hp₂ f ω)) =ᵐ[volume]
      (fourierTransformLp (EuclideanSpace ℝ (Fin 2)) p hp₂
        (splitMinusCLM.compLpL p volume f)) := by
  let Fp := fourierTransformLp (EuclideanSpace ℝ (Fin 2)) p hp₂ (splitPlusCLM.compLpL p volume f)
  let Fm := fourierTransformLp (EuclideanSpace ℝ (Fin 2)) p hp₂ (splitMinusCLM.compLpL p volume f)
  change (fun ω ↦ splitMinusCLM
      ((recombinePlusCLM.compLp (reflectSndLp' p.conjExponent Fp) +
        recombineMinusCLM.compLp Fm) ω)) =ᵐ[volume] Fm
  filter_upwards [Lp.coeFn_add
      (recombinePlusCLM.compLp (reflectSndLp' p.conjExponent Fp))
      (recombineMinusCLM.compLp Fm),
    recombinePlusCLM.coeFn_compLp (reflectSndLp' p.conjExponent Fp),
    recombineMinusCLM.coeFn_compLp Fm] with ω hadd hrP hrM
  rw [hadd, Pi.add_apply, hrP, hrM, map_add, recombinePlusCLM_apply, recombineMinusCLM_apply,
    splitMinus_basisPlus, splitMinus_basisMinus, zero_add]

private lemma compLpL_toLp_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : MemLp f p volume) :
    L.compLpL p volume (hf.toLp f) = (L.comp_memLp' hf).toLp (L ∘ f) := by
  ext1
  filter_upwards [L.coeFn_compLp (hf.toLp f), hf.coeFn_toLp, (L.comp_memLp' hf).coeFn_toLp]
    with x h1 h2 h3
  change (L.compLp (hf.toLp f)) x = ((L.comp_memLp' hf).toLp (L ∘ f)) x
  rw [h1, h2, h3, Function.comp_apply]

/-- On `L¹(ℝ², ℍ) ∩ L^p(ℝ², ℍ)`, `twoSidedQFTLp` agrees almost everywhere with the classical
quaternionic Fourier integral `Quaternion.twoSidedQFT`. -/
theorem coeFn_twoSidedQFTLp_toLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₂ : p ≤ 2)
    {f : EuclideanSpace ℝ (Fin 2) → ℍ} (hf₁ : Integrable f volume) (hfp : MemLp f p volume) :
    ⇑(twoSidedQFTLp p hp₂ (hfp.toLp f)) =ᵐ[volume] twoSidedQFT f := by
  have hP := splitPlusCLM_coeFn_twoSidedQFTLp hp₂ (hfp.toLp f)
  have hM := splitMinusCLM_coeFn_twoSidedQFTLp hp₂ (hfp.toLp f)
  rw [compLpL_toLp_eq splitPlusCLM p hfp] at hP
  rw [compLpL_toLp_eq splitMinusCLM p hfp] at hM
  filter_upwards [hP, hM,
    measurePreserving_reflectSnd.quasiMeasurePreserving.ae_eq_comp
      (fourierTransformLp_eq_fourier_ae hp₂ (splitPlusCLM.integrable_comp hf₁)
        (splitPlusCLM.comp_memLp' hfp)),
    fourierTransformLp_eq_fourier_ae hp₂ (splitMinusCLM.integrable_comp hf₁)
      (splitMinusCLM.comp_memLp' hfp)] with ω hPω hMω hFPω hFMω
  dsimp only [Function.comp_apply] at hFPω
  rw [eq_splitPlus_mul_basisPlus_add_splitMinus_mul_basisMinus (twoSidedQFTLp p hp₂ (hfp.toLp f) ω),
    eq_splitPlus_mul_basisPlus_add_splitMinus_mul_basisMinus (twoSidedQFT f ω),
    hPω.trans (hFPω.trans (splitPlusCLM_twoSidedQFT hf₁ ω).symm),
    hMω.trans (hFMω.trans (splitMinusCLM_twoSidedQFT hf₁ ω).symm)]

/-! ### Section 2: Lian's Sharp Quaternionic Hausdorff–Young Inequality -/

private lemma eLpNorm_split_sq_sum_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2)
    (f : Lp ℍ p (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ‖splitPlusCLM.compLpL p volume f‖ ^ 2 + ‖splitMinusCLM.compLpL p volume f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le hp₁).ne'
  have hp_ne_top : p ≠ ∞ := (hp₂.trans_lt ENNReal.ofNat_lt_top).ne
  have hp_real_1 : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp_ne_top hp₁
  have hp_real_2 : p.toReal ≤ 2 := by
    simpa using ENNReal.toReal_mono ENNReal.ofNat_ne_top hp₂
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp_real_1
  let fp := splitPlusCLM.compLpL p volume f
  let fm := splitMinusCLM.compLpL p volume f
  have hint_norm (g : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
      ‖g‖ ^ p.toReal = ∫ x, ‖g x‖ ^ p.toReal := by
    have h1 : ‖g‖ = (∫ x, ‖g x‖ ^ p.toReal) ^ (1 / p.toReal) := by
      rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_ne_top
        (Lp.aestronglyMeasurable g), one_div, ← ENNReal.toReal_rpow,
        integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall fun _ ↦ by positivity)
          ((Lp.aestronglyMeasurable g).norm.aemeasurable.pow
            aemeasurable_const).aestronglyMeasurable]
      congr 2; refine lintegral_congr fun x ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
    rw [h1, ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hint_norm_H : ‖f‖ ^ p.toReal = ∫ x, ‖f x‖ ^ p.toReal := by
    have h1 : ‖f‖ = (∫ x, ‖f x‖ ^ p.toReal) ^ (1 / p.toReal) := by
      rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_ne_top
        (Lp.aestronglyMeasurable f), one_div, ← ENNReal.toReal_rpow,
        integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall fun _ ↦ by positivity)
          ((Lp.aestronglyMeasurable f).norm.aemeasurable.pow
            aemeasurable_const).aestronglyMeasurable]
      congr 2; refine lintegral_congr fun x ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
    rw [h1, ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hI_fp : (∫⁻ x, ENNReal.ofReal (‖fp x‖ ^ p.toReal)) = ENNReal.ofReal (‖fp‖ ^ p.toReal) := by
    rw [hint_norm fp]
    exact (ofReal_integral_eq_lintegral_ofReal
      ((Lp.memLp fp).integrable_norm_rpow hp_ne_zero hp_ne_top)
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)).symm
  have hI_fm : (∫⁻ x, ENNReal.ofReal (‖fm x‖ ^ p.toReal)) = ENNReal.ofReal (‖fm‖ ^ p.toReal) := by
    rw [hint_norm fm]
    exact (ofReal_integral_eq_lintegral_ofReal
      ((Lp.memLp fm).integrable_norm_rpow hp_ne_zero hp_ne_top)
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)).symm
  have hI_f : (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ p.toReal)) = ENNReal.ofReal (‖f‖ ^ p.toReal) := by
    rw [hint_norm_H]
    exact (ofReal_integral_eq_lintegral_ofReal
      ((Lp.memLp f).integrable_norm_rpow hp_ne_zero hp_ne_top)
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)).symm
  rcases hp_real_2.eq_or_lt with hp2_eq | hp2_lt
  · have hae :
        (fun x ↦ ENNReal.ofReal (‖fp x‖ ^ p.toReal) + ENNReal.ofReal (‖fm x‖ ^ p.toReal)) =ᵐ[volume]
          fun x ↦ ENNReal.ofReal (‖f x‖ ^ p.toReal) := by
      filter_upwards [splitPlusCLM.coeFn_compLp f, splitMinusCLM.coeFn_compLp f] with x hpx hmx
      rw [show fp x = splitPlusCLM (f x) from hpx, show fm x = splitMinusCLM (f x) from hmx,
        hp2_eq, Real.rpow_two, Real.rpow_two, Real.rpow_two,
        ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ← norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq]
    have hsum := lintegral_add_left (μ := volume)
      (((Lp.stronglyMeasurable fp).measurable.norm.pow_const p.toReal).ennreal_ofReal)
      (fun x ↦ ENNReal.ofReal (‖fm x‖ ^ p.toReal))
    rw [lintegral_congr_ae hae, hI_fp, hI_fm, hI_f,
      ← ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _),
      ENNReal.ofReal_eq_ofReal_iff (Real.rpow_nonneg (norm_nonneg _) _)
        (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (Real.rpow_nonneg (norm_nonneg _) _))] at hsum
    simpa [hp2_eq] using hsum.ge
  · set s : ℝ := p.toReal / 2
    have hs_pos : 0 < s := div_pos hp_pos zero_lt_two
    have hs_lt_one : s < 1 := (div_lt_one zero_lt_two).mpr hp2_lt
    have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_lt_one
    have hholder : Real.HolderConjugate (1 / (1 - s)) (1 / s) := by
      rw [Real.holderConjugate_iff]
      refine ⟨(one_lt_div h1s_pos).mpr (sub_lt_self _ hs_pos), ?_⟩
      field_simp [h1s_pos.ne', hs_pos.ne']; ring
    let U : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖fp x‖ ^ 2)
    let V : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖fm x‖ ^ 2)
    let W : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖f x‖ ^ 2)
    have hU_meas : AEMeasurable U volume :=
      ((Lp.aestronglyMeasurable fp).norm.aemeasurable.pow_const 2).ennreal_ofReal
    have hV_meas : AEMeasurable V volume :=
      ((Lp.aestronglyMeasurable fm).norm.aemeasurable.pow_const 2).ennreal_ofReal
    have hW_meas : AEMeasurable W volume :=
      ((Lp.aestronglyMeasurable f).norm.aemeasurable.pow_const 2).ennreal_ofReal
    have hUVW_ae : U + V =ᵐ[volume] W := by
      filter_upwards [splitPlusCLM.coeFn_compLp f, splitMinusCLM.coeFn_compLp f] with x hpx hmx
      simp only [Pi.add_apply, U, V, W]
      rw [show fp x = splitPlusCLM (f x) from hpx, show fm x = splitMinusCLM (f x) from hmx,
        ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ← norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq]
    have hW_pow_s : (∫⁻ x, W x ^ s) = ENNReal.ofReal (‖f‖ ^ p.toReal) := by
      have heq : (fun x ↦ W x ^ s) = fun x ↦ ENNReal.ofReal (‖f x‖ ^ p.toReal) := by
        funext x; dsimp only [W, s]
        rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (div_nonneg hp_pos.le zero_le_two),
          ← Real.rpow_natCast ‖f x‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 2; push_cast; field_simp
      rw [heq, hI_f]
    have hW_fin : (∫⁻ x, W x ^ s) ≠ ∞ := by rw [hW_pow_s]; exact ENNReal.ofReal_ne_top
    have hpiece (Z : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (hZ_meas : AEMeasurable Z volume)
        (hZ_le : Z ≤ᵐ[volume] W) :
        (∫⁻ x, Z x ^ s) ^ (1 / s) ≤
          (∫⁻ x, W x ^ s) ^ ((1 - s) / s) * ∫⁻ x, Z x * W x ^ (s - 1) := by
      have hfactor : (fun x ↦ Z x ^ s) =ᵐ[volume]
          fun x ↦ W x ^ (s * (1 - s)) * (Z x ^ s * W x ^ (-(s * (1 - s)))) := by
        filter_upwards [hZ_le] with x hx
        by_cases hW0 : W x = 0
        · have hZ0 : Z x = 0 := le_antisymm (hx.trans hW0.le) bot_le
          rw [hZ0, hW0, ENNReal.zero_rpow_of_pos hs_pos,
            ENNReal.zero_rpow_of_pos (mul_pos hs_pos h1s_pos), zero_mul]
        · have hWtop : W x ≠ ∞ := by dsimp only [W]; exact ENNReal.ofReal_ne_top
          rw [mul_left_comm, ← ENNReal.rpow_add _ _ hW0 hWtop,
            add_neg_cancel, ENNReal.rpow_zero, mul_one]
      have hA_meas : AEMeasurable (fun x ↦ W x ^ (s * (1 - s))) volume :=
        hW_meas.pow_const _
      have hB_meas : AEMeasurable (fun x ↦ Z x ^ s * W x ^ (-(s * (1 - s)))) volume :=
        (hZ_meas.pow_const _).mul (hW_meas.pow_const _)
      have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hholder hA_meas hB_meas
      simp only [Pi.mul_apply] at hhol
      rw [← lintegral_congr_ae hfactor] at hhol
      have hA_int : (∫⁻ x, (W x ^ (s * (1 - s))) ^ (1 / (1 - s))) ^ (1 / (1 / (1 - s))) =
          (∫⁻ x, W x ^ s) ^ (1 - s) := by
        have h1 : (fun x ↦ (W x ^ (s * (1 - s))) ^ (1 / (1 - s))) = fun x ↦ W x ^ s := by
          funext x; rw [← ENNReal.rpow_mul]; congr 1; field_simp [h1s_pos.ne']
        rw [h1, one_div_one_div]
      have hB_int :
          (∫⁻ x, (Z x ^ s * W x ^ (-(s * (1 - s)))) ^ (1 / s)) ^ (1 / (1 / s)) =
            (∫⁻ x, Z x * W x ^ (s - 1)) ^ s := by
        have h1 : (fun x ↦ (Z x ^ s * W x ^ (-(s * (1 - s)))) ^ (1 / s)) =
            fun x ↦ Z x * W x ^ (s - 1) := by
          funext x
          rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hs_pos.le),
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hs_pos.ne',
            ENNReal.rpow_one]
          congr 2; field_simp [hs_pos.ne']; ring
        rw [h1, one_div_one_div]
      rw [hA_int, hB_int] at hhol
      calc (∫⁻ x, Z x ^ s) ^ (1 / s)
          ≤ ((∫⁻ x, W x ^ s) ^ (1 - s) * (∫⁻ x, Z x * W x ^ (s - 1)) ^ s) ^ (1 / s) :=
            ENNReal.rpow_le_rpow hhol (one_div_nonneg.2 hs_pos.le)
        _ = (∫⁻ x, W x ^ s) ^ ((1 - s) / s) * ∫⁻ x, Z x * W x ^ (s - 1) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hs_pos.le),
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hs_pos.ne',
              ENNReal.rpow_one, mul_one_div]
    have hU_le : U ≤ᵐ[volume] W := hUVW_ae.mono fun x hx ↦ by
      rw [← hx, Pi.add_apply]; exact le_self_add
    have hV_le : V ≤ᵐ[volume] W := hUVW_ae.mono fun x hx ↦ by
      rw [← hx, Pi.add_apply]; exact le_add_self
    have hU_bound := hpiece U hU_meas hU_le
    have hV_bound := hpiece V hV_meas hV_le
    have hadd_pieces :
        (∫⁻ x, U x * W x ^ (s - 1)) + (∫⁻ x, V x * W x ^ (s - 1)) = ∫⁻ x, W x ^ s := by
      have hUW_meas : AEMeasurable (fun x ↦ U x * W x ^ (s - 1)) volume :=
        hU_meas.mul (hW_meas.pow_const _)
      rw [← lintegral_add_left' hUW_meas]
      refine lintegral_congr_ae (hUVW_ae.mono fun x hx ↦ ?_)
      dsimp only
      rw [← add_mul, ← Pi.add_apply, hx]
      by_cases hW0 : W x = 0
      · rw [hW0, zero_mul]; exact (ENNReal.zero_rpow_of_pos hs_pos).symm
      · have hWtop : W x ≠ ∞ := by dsimp only [W]; exact ENNReal.ofReal_ne_top
        conv_lhs => arg 1; rw [← ENNReal.rpow_one (W x)]
        rw [← ENNReal.rpow_add _ _ hW0 hWtop, add_sub_cancel]
    have hsum_enn :
        (∫⁻ x, U x ^ s) ^ (1 / s) + (∫⁻ x, V x ^ s) ^ (1 / s) ≤ (∫⁻ x, W x ^ s) ^ (1 / s) := by
      calc (∫⁻ x, U x ^ s) ^ (1 / s) + (∫⁻ x, V x ^ s) ^ (1 / s)
          ≤ ((∫⁻ x, W x ^ s) ^ ((1 - s) / s) * ∫⁻ x, U x * W x ^ (s - 1)) +
              ((∫⁻ x, W x ^ s) ^ ((1 - s) / s) * ∫⁻ x, V x * W x ^ (s - 1)) :=
            add_le_add hU_bound hV_bound
        _ = (∫⁻ x, W x ^ s) ^ ((1 - s) / s) *
              ((∫⁻ x, U x * W x ^ (s - 1)) + (∫⁻ x, V x * W x ^ (s - 1))) := by
            rw [mul_add]
        _ = (∫⁻ x, W x ^ s) ^ ((1 - s) / s) * (∫⁻ x, W x ^ s) := by rw [hadd_pieces]
        _ = (∫⁻ x, W x ^ s) ^ (1 / s) := by
            by_cases h0 : (∫⁻ x, W x ^ s) = 0
            · rw [h0, mul_zero]
              exact (ENNReal.zero_rpow_of_pos (one_div_pos.2 hs_pos)).symm
            · conv_lhs => arg 2; rw [← ENNReal.rpow_one (∫⁻ x, W x ^ s)]
              rw [← ENNReal.rpow_add _ _ h0 hW_fin]
              congr 1; field_simp [hs_pos.ne']; ring
    have hpow_base (a : ℝ) (ha : 0 ≤ a) :
        ENNReal.ofReal (a ^ p.toReal) ^ (1 / s) = ENNReal.ofReal (a ^ 2) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ha _) (one_div_nonneg.2 hs_pos.le)]
      congr 1
      rw [← Real.rpow_mul ha]
      have hexp : p.toReal * (1 / s) = (2 : ℕ) := by
        dsimp only [s]; push_cast; field_simp [hp_pos.ne']
      rw [hexp, Real.rpow_natCast]
    have hU_lhs : (∫⁻ x, U x ^ s) ^ (1 / s) = ENNReal.ofReal (‖fp‖ ^ 2) := by
      have heq : (fun x ↦ U x ^ s) = fun x ↦ ENNReal.ofReal (‖fp x‖ ^ p.toReal) := by
        funext x; dsimp only [U, s]
        rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (div_nonneg hp_pos.le zero_le_two),
          ← Real.rpow_natCast ‖fp x‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 2; push_cast; field_simp
      rw [heq, hI_fp]
      exact hpow_base ‖fp‖ (norm_nonneg fp)
    have hV_lhs : (∫⁻ x, V x ^ s) ^ (1 / s) = ENNReal.ofReal (‖fm‖ ^ 2) := by
      have heq : (fun x ↦ V x ^ s) = fun x ↦ ENNReal.ofReal (‖fm x‖ ^ p.toReal) := by
        funext x; dsimp only [V, s]
        rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (div_nonneg hp_pos.le zero_le_two),
          ← Real.rpow_natCast ‖fm x‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 2; push_cast; field_simp
      rw [heq, hI_fm]
      exact hpow_base ‖fm‖ (norm_nonneg fm)
    have hW_rhs : (∫⁻ x, W x ^ s) ^ (1 / s) = ENNReal.ofReal (‖f‖ ^ 2) := by
      rw [hW_pow_s]
      exact hpow_base ‖f‖ (norm_nonneg f)
    have hadd_uv :
        ENNReal.ofReal (‖fp‖ ^ 2) + ENNReal.ofReal (‖fm‖ ^ 2) ≤ ENNReal.ofReal (‖f‖ ^ 2) :=
      (add_le_add hU_lhs.symm.le hV_lhs.symm.le).trans (hsum_enn.trans_eq hW_rhs)
    rwa [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hadd_uv

/-- **Lian's sharp quaternionic Hausdorff–Young inequality (`Lp` operator norm form)**:
for every exponent `1 ≤ p ≤ 2` and every `f ∈ L^p(ℝ², ℍ)`,
`‖twoSidedQFTLp p hp₂ f‖ ≤ becknerYoungConst p.toReal ^ 2 * ‖f‖`. -/
theorem norm_twoSidedQFTLp_le_becknerYoungConst {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp₂ : p ≤ 2)
    (f : Lp ℍ p (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ‖twoSidedQFTLp p hp₂ f‖ ≤ becknerYoungConst p.toReal ^ 2 * ‖f‖ := by
  let fp := splitPlusCLM.compLpL p volume f
  let fm := splitMinusCLM.compLpL p volume f
  let Fp := fourierTransformLp (EuclideanSpace ℝ (Fin 2)) p hp₂ fp
  let Fm := fourierTransformLp (EuclideanSpace ℝ (Fin 2)) p hp₂ fm
  have hFp_bound : ‖Fp‖ ≤ becknerYoungConst p.toReal ^ 2 * ‖fp‖ :=
    ((fourierTransformLp (EuclideanSpace ℝ (Fin 2)) p hp₂).le_opNorm fp).trans
      (mul_le_mul_of_nonneg_right (norm_fourierTransformLp_euclidean_le_becknerYoungConst 2 hp₂)
        (norm_nonneg fp))
  have hFm_bound : ‖Fm‖ ≤ becknerYoungConst p.toReal ^ 2 * ‖fm‖ :=
    ((fourierTransformLp (EuclideanSpace ℝ (Fin 2)) p hp₂).le_opNorm fm).trans
      (mul_le_mul_of_nonneg_right (norm_fourierTransformLp_euclidean_le_becknerYoungConst 2 hp₂)
        (norm_nonneg fm))
  have hsplit_norm_sq : ‖fp‖ ^ 2 + ‖fm‖ ^ 2 ≤ ‖f‖ ^ 2 :=
    eLpNorm_split_sq_sum_le hp.out hp₂ f
  have hC_nn : 0 ≤ becknerYoungConst p.toReal := by
    have hp1 : 1 ≤ p.toReal := by
      simpa using ENNReal.toReal_mono (hp₂.trans_lt ENNReal.ofNat_lt_top).ne hp.out
    rcases hp1.eq_or_lt with h | h
    · rw [← h, becknerYoungConst_one]; exact zero_le_one
    · exact (becknerYoungConst_pos h).le
  have htarget_sq : ‖Fp‖ ^ 2 + ‖Fm‖ ^ 2 ≤ (becknerYoungConst p.toReal ^ 2 * ‖f‖) ^ 2 := by
    calc ‖Fp‖ ^ 2 + ‖Fm‖ ^ 2
        ≤ (becknerYoungConst p.toReal ^ 2 * ‖fp‖) ^ 2 +
            (becknerYoungConst p.toReal ^ 2 * ‖fm‖) ^ 2 := by
          gcongr
      _ = becknerYoungConst p.toReal ^ 4 * (‖fp‖ ^ 2 + ‖fm‖ ^ 2) := by ring
      _ ≤ becknerYoungConst p.toReal ^ 4 * ‖f‖ ^ 2 := by gcongr
      _ = (becknerYoungConst p.toReal ^ 2 * ‖f‖) ^ 2 := by ring
  rcases hp.out.eq_or_lt with rfl | hp₁
  · have hconj1 : (1 : ℝ≥0∞).conjExponent = ∞ :=
      ENNReal.HolderConjugate.conjExponent_eq (h := .one_top)
    have hC1 : becknerYoungConst (1 : ℝ≥0∞).toReal ^ 2 = 1 := by
      rw [ENNReal.toReal_one, becknerYoungConst_one, one_pow]
    rw [hC1, one_mul] at hFp_bound hFm_bound htarget_sq ⊢
    simp only [Lp.norm_def, hconj1, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg f) ?_
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    have hFp_ae : ∀ᵐ ω ∂volume, ‖Fp (reflectSnd ω)‖ₑ ≤ ENNReal.ofReal ‖fp‖ := by
      have hae : ∀ᵐ ω ∂volume, ‖Fp ω‖ₑ ≤ eLpNormEssSup Fp volume := ae_le_essSup
      have hFp_ne_top : eLpNormEssSup Fp volume ≠ ∞ := by
        have h := Lp.eLpNorm_ne_top Fp
        simpa only [hconj1, eLpNorm_exponent_top (Lp.aestronglyMeasurable Fp)] using h
      have hae' : ∀ᵐ ω ∂volume, ‖Fp ω‖ₑ ≤ ENNReal.ofReal ‖fp‖ := hae.mono fun ω hω ↦ hω.trans <| by
        have hFp_ess : (eLpNormEssSup Fp volume).toReal ≤ ‖fp‖ := by
          simpa only [Lp.norm_def, hconj1, eLpNorm_exponent_top (Lp.aestronglyMeasurable Fp)] using
            hFp_bound
        calc eLpNormEssSup Fp volume
            = ENNReal.ofReal (eLpNormEssSup Fp volume).toReal :=
              (ENNReal.ofReal_toReal hFp_ne_top).symm
          _ ≤ ENNReal.ofReal ‖fp‖ := ENNReal.ofReal_le_ofReal hFp_ess
      exact measurePreserving_reflectSnd.quasiMeasurePreserving.tendsto_ae.eventually hae'
    have hFm_ae : ∀ᵐ ω ∂volume, ‖Fm ω‖ₑ ≤ ENNReal.ofReal ‖fm‖ := by
      have hae : ∀ᵐ ω ∂volume, ‖Fm ω‖ₑ ≤ eLpNormEssSup Fm volume := ae_le_essSup
      have hFm_ne_top : eLpNormEssSup Fm volume ≠ ∞ := by
        have h := Lp.eLpNorm_ne_top Fm
        simpa only [hconj1, eLpNorm_exponent_top (Lp.aestronglyMeasurable Fm)] using h
      exact hae.mono fun ω hω ↦ hω.trans <| by
        have hFm_ess : (eLpNormEssSup Fm volume).toReal ≤ ‖fm‖ := by
          simpa only [Lp.norm_def, hconj1, eLpNorm_exponent_top (Lp.aestronglyMeasurable Fm)] using
            hFm_bound
        calc eLpNormEssSup Fm volume
            = ENNReal.ofReal (eLpNormEssSup Fm volume).toReal :=
              (ENNReal.ofReal_toReal hFm_ne_top).symm
          _ ≤ ENNReal.ofReal ‖fm‖ := ENNReal.ofReal_le_ofReal hFm_ess
    filter_upwards [splitPlusCLM_coeFn_twoSidedQFTLp (show (1 : ℝ≥0∞) ≤ 2 by norm_num) f,
      splitMinusCLM_coeFn_twoSidedQFTLp (show (1 : ℝ≥0∞) ≤ 2 by norm_num) f,
      hFp_ae, hFm_ae] with ω hPω hMω hFpω hFmω
    rw [← ofReal_norm, ← Lp.norm_def, ENNReal.ofReal_le_ofReal_iff (norm_nonneg f)]
    have hFp_le : ‖Fp (reflectSnd ω)‖ ≤ ‖fp‖ := by
      rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg fp)] at hFpω; exact hFpω
    have hFm_le : ‖Fm ω‖ ≤ ‖fm‖ := by
      rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg fm)] at hFmω; exact hFmω
    have hsq_ω : ‖twoSidedQFTLp (p := 1) (show (1 : ℝ≥0∞) ≤ 2 by norm_num) f ω‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      rw [norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq
        (twoSidedQFTLp (p := 1) (show (1 : ℝ≥0∞) ≤ 2 by norm_num) f ω), hPω, hMω]
      calc ‖Fp (reflectSnd ω)‖ ^ 2 + ‖Fm ω‖ ^ 2 ≤ ‖fp‖ ^ 2 + ‖fm‖ ^ 2 := by gcongr
        _ ≤ ‖f‖ ^ 2 := hsplit_norm_sq
    nlinarith [norm_nonneg (twoSidedQFTLp (p := 1) (show (1 : ℝ≥0∞) ≤ 2 by norm_num) f ω),
      norm_nonneg f]
  · have hq_ge_two : 2 ≤ p.conjExponent := by
      have h21 : (2 : ℝ≥0∞) - 1 = 1 := by norm_cast
      have h2 : (2 : ℝ≥0∞).conjExponent = 2 := by
        dsimp only [ENNReal.conjExponent]
        rw [h21, inv_one, one_add_one_eq_two]
      rw [← h2]
      dsimp only [ENNReal.conjExponent]
      exact add_le_add_right (ENNReal.inv_le_inv.mpr (tsub_le_tsub_right hp₂ 1)) 1
    have hq_ne_zero : p.conjExponent ≠ 0 := (zero_lt_two.trans_le hq_ge_two).ne'
    have hq_ne_top : p.conjExponent ≠ ∞ :=
      (ENNReal.HolderConjugate.lt_top_iff_one_lt p.conjExponent p |>.mpr hp₁).ne
    have hq_real_ge_two : 2 ≤ p.conjExponent.toReal := by
      simpa using ENNReal.toReal_mono hq_ne_top hq_ge_two
    have hq_pos : 0 < p.conjExponent.toReal := zero_lt_two.trans_le hq_real_ge_two
    have hr : 1 ≤ p.conjExponent.toReal / 2 := (one_le_div zero_lt_two).mpr hq_real_ge_two
    let r := ENNReal.ofReal (p.conjExponent.toReal / 2)
    have hr_one : 1 ≤ r := by simpa [r] using ENNReal.ofReal_le_ofReal hr
    have hr_ne_zero : r ≠ 0 := (zero_lt_one.trans_le hr_one).ne'
    have hr_ne_top : r ≠ ∞ := ENNReal.ofReal_ne_top
    have hr_toReal : r.toReal = p.conjExponent.toReal / 2 := ENNReal.toReal_ofReal (by positivity)
    have hint_r (g : Lp ℂ p.conjExponent (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
        eLpNorm (fun ω ↦ ‖g ω‖ ^ 2) r volume = ENNReal.ofReal (‖g‖ ^ 2) := by
      have haesm : AEStronglyMeasurable (fun ω ↦ ‖g ω‖ ^ 2) volume :=
        ((Lp.aestronglyMeasurable g).norm.aemeasurable.pow_const 2).aestronglyMeasurable
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr_ne_zero hr_ne_top haesm, hr_toReal]
      have hterm : (fun ω ↦ ‖‖g ω‖ ^ 2‖ₑ ^ (p.conjExponent.toReal / 2)) =
          fun ω ↦ ENNReal.ofReal (‖g ω‖ ^ p.conjExponent.toReal) := by
        funext ω
        rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _),
          ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
          ← Real.rpow_natCast ‖g ω‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 2; push_cast; ring
      have hnorm_q : ‖g‖ ^ p.conjExponent.toReal = ∫ ω, ‖g ω‖ ^ p.conjExponent.toReal := by
        have h1 : ‖g‖ = (∫ ω, ‖g ω‖ ^ p.conjExponent.toReal) ^ (1 / p.conjExponent.toReal) := by
          rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne_zero hq_ne_top
            (Lp.aestronglyMeasurable g), one_div, ← ENNReal.toReal_rpow,
            integral_eq_lintegral_of_nonneg_ae
              (Eventually.of_forall fun _ ↦ by positivity)
              ((Lp.aestronglyMeasurable g).norm.aemeasurable.pow
                aemeasurable_const).aestronglyMeasurable]
          congr 2; refine lintegral_congr fun ω ↦ ?_
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
        rw [h1, ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
          one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      have hpow_g : ENNReal.ofReal (‖g‖ ^ p.conjExponent.toReal) ^
          (1 / (p.conjExponent.toReal / 2)) = ENNReal.ofReal (‖g‖ ^ 2) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
            (div_nonneg zero_le_one (div_nonneg hq_pos.le zero_le_two)),
          ← Real.rpow_mul (norm_nonneg _)]
        congr 1
        have hexp : p.conjExponent.toReal * (1 / (p.conjExponent.toReal / 2)) = (2 : ℕ) := by
          push_cast; field_simp [hq_pos.ne']
        rw [hexp, Real.rpow_natCast]
      rw [hterm, ← ofReal_integral_eq_lintegral_ofReal
          ((Lp.memLp g).integrable_norm_rpow hq_ne_zero hq_ne_top)
          (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _), ← hnorm_q, hpow_g]
    have hint_H :
        eLpNorm (fun ω ↦ ‖twoSidedQFTLp p hp₂ f ω‖ ^ 2) r volume =
          ENNReal.ofReal (‖twoSidedQFTLp p hp₂ f‖ ^ 2) := by
      have haesm : AEStronglyMeasurable (fun ω ↦ ‖twoSidedQFTLp p hp₂ f ω‖ ^ 2) volume :=
        ((Lp.aestronglyMeasurable _).norm.aemeasurable.pow_const 2).aestronglyMeasurable
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr_ne_zero hr_ne_top haesm, hr_toReal]
      have hterm : (fun ω ↦ ‖‖twoSidedQFTLp p hp₂ f ω‖ ^ 2‖ₑ ^ (p.conjExponent.toReal / 2)) =
          fun ω ↦ ENNReal.ofReal (‖twoSidedQFTLp p hp₂ f ω‖ ^ p.conjExponent.toReal) := by
        funext ω
        rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _),
          ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
          ← Real.rpow_natCast ‖twoSidedQFTLp p hp₂ f ω‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 2; push_cast; ring
      have hnorm_q : ‖twoSidedQFTLp p hp₂ f‖ ^ p.conjExponent.toReal =
          ∫ ω, ‖twoSidedQFTLp p hp₂ f ω‖ ^ p.conjExponent.toReal := by
        have h1 : ‖twoSidedQFTLp p hp₂ f‖ =
            (∫ ω, ‖twoSidedQFTLp p hp₂ f ω‖ ^ p.conjExponent.toReal) ^
              (1 / p.conjExponent.toReal) := by
          rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne_zero hq_ne_top
            (Lp.aestronglyMeasurable _), one_div, ← ENNReal.toReal_rpow,
            integral_eq_lintegral_of_nonneg_ae
              (Eventually.of_forall fun _ ↦ by positivity)
              ((Lp.aestronglyMeasurable _).norm.aemeasurable.pow
                aemeasurable_const).aestronglyMeasurable]
          congr 2; refine lintegral_congr fun ω ↦ ?_
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
        rw [h1, ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
          one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      have hpow_H : ENNReal.ofReal (‖twoSidedQFTLp p hp₂ f‖ ^ p.conjExponent.toReal) ^
          (1 / (p.conjExponent.toReal / 2)) = ENNReal.ofReal (‖twoSidedQFTLp p hp₂ f‖ ^ 2) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
            (div_nonneg zero_le_one (div_nonneg hq_pos.le zero_le_two)),
          ← Real.rpow_mul (norm_nonneg _)]
        congr 1
        have hexp : p.conjExponent.toReal * (1 / (p.conjExponent.toReal / 2)) = (2 : ℕ) := by
          push_cast; field_simp [hq_pos.ne']
        rw [hexp, Real.rpow_natCast]
      rw [hterm, ← ofReal_integral_eq_lintegral_ofReal
          ((Lp.memLp _).integrable_norm_rpow hq_ne_zero hq_ne_top)
          (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _), ← hnorm_q, hpow_H]
    have hae_split :
        (fun ω ↦ ‖twoSidedQFTLp p hp₂ f ω‖ ^ 2) =ᵐ[volume]
          (fun ω ↦ ‖Fp (reflectSnd ω)‖ ^ 2) + (fun ω ↦ ‖Fm ω‖ ^ 2) := by
      filter_upwards [splitPlusCLM_coeFn_twoSidedQFTLp hp₂ f,
        splitMinusCLM_coeFn_twoSidedQFTLp hp₂ f] with ω hPω hMω
      rw [Pi.add_apply, norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq, hPω, hMω]
    have hFp_refl :
        eLpNorm (fun ω ↦ ‖Fp (reflectSnd ω)‖ ^ 2) r volume =
          eLpNorm (fun ω ↦ ‖Fp ω‖ ^ 2) r volume := by
      have hemb : MeasurableEmbedding reflectSnd :=
        reflectSnd.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      have hcomp : (fun ω ↦ ‖Fp (reflectSnd ω)‖ ^ 2) = (fun ω ↦ ‖Fp ω‖ ^ 2) ∘ reflectSnd := rfl
      rw [hcomp, ← hemb.eLpNorm_map_measure, measurePreserving_reflectSnd.map_eq]
    have hmink_q : ‖twoSidedQFTLp p hp₂ f‖ ^ 2 ≤ ‖Fp‖ ^ 2 + ‖Fm‖ ^ 2 := by
      have hle :
          eLpNorm ((fun ω ↦ ‖Fp (reflectSnd ω)‖ ^ 2) + (fun ω ↦ ‖Fm ω‖ ^ 2)) r volume ≤
            eLpNorm (fun ω ↦ ‖Fp (reflectSnd ω)‖ ^ 2) r volume +
              eLpNorm (fun ω ↦ ‖Fm ω‖ ^ 2) r volume :=
        eLpNorm_add_le hr_one
      rw [← eLpNorm_congr_ae hae_split, hint_H, hFp_refl, hint_r Fp, hint_r Fm,
        ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ENNReal.ofReal_le_ofReal_iff (add_nonneg (sq_nonneg _) (sq_nonneg _))] at hle
      exact hle
    have hsq_final : ‖twoSidedQFTLp p hp₂ f‖ ^ 2 ≤ (becknerYoungConst p.toReal ^ 2 * ‖f‖) ^ 2 :=
      hmink_q.trans htarget_sq
    nlinarith [norm_nonneg (twoSidedQFTLp p hp₂ f),
      mul_nonneg (pow_nonneg hC_nn 2) (norm_nonneg f)]

/-- **Lian's sharp quaternionic Hausdorff–Young inequality (`eLpNorm` form on `Lp`)**:
for every exponent `1 ≤ p ≤ 2` and every `f : Lp ℍ p volume`,
`eLpNorm (twoSidedQFTLp p hp₂ f) p.conjExponent volume ≤`
`ENNReal.ofReal (becknerYoungConst p.toReal ^ 2) * eLpNorm f p volume`. -/
theorem eLpNorm_twoSidedQFTLp_le_becknerYoungConst {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp₂ : p ≤ 2)
    (f : Lp ℍ p (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    eLpNorm (twoSidedQFTLp p hp₂ f) p.conjExponent volume ≤
      ENNReal.ofReal (becknerYoungConst p.toReal ^ 2) * eLpNorm f p volume := by
  have hp1 : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono (hp₂.trans_lt ENNReal.ofNat_lt_top).ne hp.out
  have hC_nn : 0 ≤ becknerYoungConst p.toReal ^ 2 := by
    rcases hp1.eq_or_lt with h | h
    · rw [← h, becknerYoungConst_one]; norm_num
    · exact pow_nonneg (becknerYoungConst_pos h).le 2
  have hnorm : ‖twoSidedQFTLp p hp₂ f‖ ≤ becknerYoungConst p.toReal ^ 2 * ‖f‖ :=
    norm_twoSidedQFTLp_le_becknerYoungConst hp₂ f
  rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal hC_nn, ← ENNReal.toReal_mul] at hnorm
  refine (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _) ?_).mp hnorm
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)

/-- **Lian's sharp quaternionic Hausdorff–Young inequality (integrable functions)**:
for every `f : EuclideanSpace ℝ (Fin 2) → ℍ` with `Integrable f` and `1 ≤ p ≤ 2`,
`eLpNorm (twoSidedQFT f) p.conjExponent volume ≤`
`ENNReal.ofReal (becknerYoungConst p.toReal ^ 2) * eLpNorm f p volume`. -/
theorem Integrable.eLpNorm_twoSidedQFT_le_becknerYoungConst
    {f : EuclideanSpace ℝ (Fin 2) → ℍ} (hf : Integrable f volume) {p : ℝ≥0∞}
    (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    eLpNorm (twoSidedQFT f) p.conjExponent volume ≤
      ENNReal.ofReal (becknerYoungConst p.toReal ^ 2) * eLpNorm f p volume := by
  have hp1 : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono (hp₂.trans_lt ENNReal.ofNat_lt_top).ne hp₁
  have hC_pos : 0 < becknerYoungConst p.toReal ^ 2 := by
    rcases hp1.eq_or_lt with h | h
    · rw [← h, becknerYoungConst_one]; norm_num
    · exact pow_pos (becknerYoungConst_pos h) 2
  by_cases htop : eLpNorm f p volume = ∞
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']
    exact le_top
  · have : Fact (1 ≤ p) := ⟨hp₁⟩
    have hfp : MemLp f p volume :=
      (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp₁)).mpr (lt_top_iff_ne_top.mpr htop)
    rw [← eLpNorm_congr_ae (coeFn_twoSidedQFTLp_toLp hp₂ hf hfp), ← eLpNorm_congr_ae hfp.coeFn_toLp]
    exact eLpNorm_twoSidedQFTLp_le_becknerYoungConst hp₂ (hfp.toLp f)

/-- If `f ∈ L¹(ℝ², ℍ) ∩ L^p(ℝ², ℍ)` with `1 ≤ p ≤ 2`, then `twoSidedQFT f ∈ L^{p'}(ℝ², ℍ)`. -/
theorem Integrable.memLp_twoSidedQFT
    {f : EuclideanSpace ℝ (Fin 2) → ℍ} (hf₁ : Integrable f volume) {p : ℝ≥0∞}
    (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) (hfp : MemLp f p volume) :
    MemLp (twoSidedQFT f) p.conjExponent volume :=
  (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le le_self_add)).mpr
    ((Integrable.eLpNorm_twoSidedQFT_le_becknerYoungConst hf₁ hp₁ hp₂).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfp.eLpNorm_lt_top))

/-! ### Section 3: Exact Quaternionic Gaussian Extremizer Witness -/

/-- **Exact quaternionic Gaussian extremizer for Lian's sharp Hausdorff–Young inequality**:
for every quaternion `q₀ : ℍ` and every `1 ≤ p ≤ 2`, the quaternionic Gaussian
`x ↦ (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ) * q₀` is fixed by `twoSidedQFT` and achieves equality
in `Integrable.eLpNorm_twoSidedQFT_le_becknerYoungConst`. -/
theorem eLpNorm_twoSidedQFT_gaussian_eq (q₀ : ℍ) {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    eLpNorm (twoSidedQFT fun x : EuclideanSpace ℝ (Fin 2) ↦
        (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ) * q₀) p.conjExponent volume =
      ENNReal.ofReal (becknerYoungConst p.toReal ^ 2) *
        eLpNorm (fun x : EuclideanSpace ℝ (Fin 2) ↦
          (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ) * q₀) p volume := by
  have hcoe_comm (r : ℝ) (q : ℍ) : (r : ℍ) * q = q * (r : ℍ) := by ext <;> simp [mul_comm]
  let g₀ : EuclideanSpace ℝ (Fin 2) → ℍ := fun x ↦ (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ)
  let gC : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun x ↦ Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2)
  have hg₀_int : Integrable g₀ volume := by
    have hC_int : Integrable gC volume := by
      simpa [gC] using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (V := EuclideanSpace ℝ (Fin 2)) (b := (Real.pi : ℂ))
        (by simpa using Real.pi_pos) 0 (0 : EuclideanSpace ℝ (Fin 2))
    refine hC_int.norm.mono'
      ((Quaternion.continuous_coe.comp
        (Real.continuous_exp.comp (by fun_prop))).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    dsimp only [g₀, gC]
    rw [Quaternion.norm_coe, Real.norm_of_nonneg (Real.exp_pos _).le,
      show -(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-Real.pi * ‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp, Complex.ofReal_re]
  have hunit (u : ℍ) (hJ : u * quatJ = quatJ * u ∨ u * quatJ = -quatJ * u) :
      twoSidedQFT (fun x ↦ g₀ x * u) = fun x ↦ g₀ x * u := by
    funext ω
    have hint_kern (η : EuclideanSpace ℝ (Fin 2)) :
        Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
          NormedSpace.exp (-(2 * Real.pi * x 0 * η 0) • quatI) * g₀ x *
            NormedSpace.exp (-(2 * Real.pi * x 1 * η 1) • quatJ)) volume := by
      have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
          NormedSpace.exp (-(2 * Real.pi * x 0 * η 0) • quatI) * g₀ x *
            NormedSpace.exp (-(2 * Real.pi * x 1 * η 1) • quatJ)) := by
        simp_rw [exp_smul_quatI, exp_smul_quatJ]
        dsimp only [g₀]
        have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(2 * Real.pi * x 0 * η 0)) := by
          fun_prop
        have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(2 * Real.pi * x 1 * η 1)) := by
          fun_prop
        have hcg : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ -Real.pi * ‖x‖ ^ 2) := by
          fun_prop
        exact (((Quaternion.continuous_coe.comp (Real.continuous_cos.comp hc0)).add
          ((Real.continuous_sin.comp hc0).smul continuous_const)).mul
          (Quaternion.continuous_coe.comp (Real.continuous_exp.comp hcg))).mul
          ((Quaternion.continuous_coe.comp (Real.continuous_cos.comp hc1)).add
          ((Real.continuous_sin.comp hc1).smul continuous_const))
      refine hg₀_int.norm.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [norm_mul, norm_mul, Quaternion.norm_exp_smul_quatI,
        Quaternion.norm_exp_smul_quatJ, one_mul, mul_one]
    let mulR : ℍ →L[ℝ] ℍ :=
      (LinearMap.mulRight ℝ u).mkContinuous ‖u‖ fun x ↦ (norm_mul_le x u).trans_eq (mul_comm _ _)
    rcases hJ with hcomm | hanti
    · have hmul : twoSidedQFT (fun x ↦ g₀ x * u) ω = twoSidedQFT g₀ ω * u := by
        have hcomm_int :
            (∫ x : EuclideanSpace ℝ (Fin 2),
              NormedSpace.exp (-(2 * Real.pi * x 0 * ω 0) • quatI) * g₀ x *
                NormedSpace.exp (-(2 * Real.pi * x 1 * ω 1) • quatJ)) * u =
            ∫ x : EuclideanSpace ℝ (Fin 2),
              (NormedSpace.exp (-(2 * Real.pi * x 0 * ω 0) • quatI) * g₀ x *
                NormedSpace.exp (-(2 * Real.pi * x 1 * ω 1) • quatJ)) * u :=
          (mulR.integral_comp_comm (hint_kern ω)).symm
        rw [twoSidedQFT_def, twoSidedQFT_def, hcomm_int]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        have hexp : u * NormedSpace.exp (-(2 * Real.pi * x 1 * ω 1) • quatJ) =
            NormedSpace.exp (-(2 * Real.pi * x 1 * ω 1) • quatJ) * u := by
          rw [exp_smul_quatJ, mul_add, add_mul, hcoe_comm,
            Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hcomm]
        rw [mul_assoc (NormedSpace.exp (-(2 * Real.pi * x 0 * ω 0) • quatI)),
          mul_assoc (g₀ x), hexp]
        simp only [mul_assoc]
      rw [hmul, twoSidedQFT_gaussian ω]
    · have hmul : twoSidedQFT (fun x ↦ g₀ x * u) ω = twoSidedQFT g₀ (reflectSnd ω) * u := by
        have hcomm_int :
            (∫ x : EuclideanSpace ℝ (Fin 2),
              NormedSpace.exp (-(2 * Real.pi * x 0 * reflectSnd ω 0) • quatI) * g₀ x *
                NormedSpace.exp (-(2 * Real.pi * x 1 * reflectSnd ω 1) • quatJ)) * u =
            ∫ x : EuclideanSpace ℝ (Fin 2),
              (NormedSpace.exp (-(2 * Real.pi * x 0 * reflectSnd ω 0) • quatI) * g₀ x *
                NormedSpace.exp (-(2 * Real.pi * x 1 * reflectSnd ω 1) • quatJ)) * u :=
          (mulR.integral_comp_comm (hint_kern (reflectSnd ω))).symm
        rw [twoSidedQFT_def, twoSidedQFT_def, hcomm_int]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        have hexp : u * NormedSpace.exp (-(2 * Real.pi * x 1 * ω 1) • quatJ) =
            NormedSpace.exp (-(2 * Real.pi * x 1 * reflectSnd ω 1) • quatJ) * u := by
          have h1 : NormedSpace.exp (-(2 * Real.pi * x 1 * ω 1) • quatJ) =
              (Real.cos (2 * Real.pi * x 1 * ω 1) : ℍ) -
                Real.sin (2 * Real.pi * x 1 * ω 1) • quatJ := by
            rw [exp_smul_quatJ, Real.cos_neg, Real.sin_neg, neg_smul, ← sub_eq_add_neg]
          have h2 : NormedSpace.exp (-(2 * Real.pi * x 1 * reflectSnd ω 1) • quatJ) =
              (Real.cos (2 * Real.pi * x 1 * ω 1) : ℍ) +
                Real.sin (2 * Real.pi * x 1 * ω 1) • quatJ := by
            rw [reflectSnd_apply_one, mul_neg, neg_neg, exp_smul_quatJ]
          rw [h1, h2, mul_sub, add_mul, hcoe_comm, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
            hanti, neg_mul, smul_neg, sub_neg_eq_add]
        rw [mul_assoc (NormedSpace.exp (-(2 * Real.pi * x 0 * ω 0) • quatI)),
          mul_assoc (g₀ x), hexp]
        simp only [mul_assoc, reflectSnd_apply_zero]
      rw [hmul, twoSidedQFT_gaussian (reflectSnd ω)]
      dsimp only [g₀]; rw [norm_reflectSnd]
  have hFg : twoSidedQFT (fun x ↦ g₀ x * q₀) = fun x ↦ g₀ x * q₀ := by
    have hdecomp : (fun x ↦ g₀ x * q₀) =
        ((q₀.re • fun x ↦ g₀ x * 1) + (q₀.imI • fun x ↦ g₀ x * quatI)) +
          ((q₀.imJ • fun x ↦ g₀ x * quatJ) + (q₀.imK • fun x ↦ g₀ x * quatK)) := by
      funext x; ext <;> simp [g₀] <;> ring
    have hi1 : Integrable (fun x ↦ g₀ x * 1) volume := by simpa using hg₀_int
    have hiI : Integrable (fun x ↦ g₀ x * quatI) volume := hg₀_int.mul_const quatI
    have hiJ : Integrable (fun x ↦ g₀ x * quatJ) volume := hg₀_int.mul_const quatJ
    have hiK : Integrable (fun x ↦ g₀ x * quatK) volume := hg₀_int.mul_const quatK
    funext ω
    rw [hdecomp, twoSidedQFT_add ((hi1.smul _).add (hiI.smul _)) ((hiJ.smul _).add (hiK.smul _)),
      twoSidedQFT_add (hi1.smul _) (hiI.smul _), twoSidedQFT_add (hiJ.smul _) (hiK.smul _),
      twoSidedQFT_smul, twoSidedQFT_smul, twoSidedQFT_smul, twoSidedQFT_smul,
      hunit 1 (Or.inl (by simp)), hunit quatI (Or.inr (by ext <;> simp)),
      hunit quatJ (Or.inl rfl), hunit quatK (Or.inr (by ext <;> simp))]
    exact (congr_fun hdecomp ω).symm
  rw [hFg]
  have heLp_norm (r : ℝ≥0∞) :
      eLpNorm (fun x : EuclideanSpace ℝ (Fin 2) ↦ g₀ x * q₀) r volume =
        ENNReal.ofReal ‖q₀‖ * eLpNorm gC r volume := by
    have hgC_cont : Continuous gC := by dsimp only [gC]; fun_prop
    have haesm1 : AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ g₀ x * q₀) volume := by
      have hg₀_cont : Continuous g₀ :=
        Quaternion.continuous_coe.comp (Real.continuous_exp.comp (by fun_prop))
      exact (hg₀_cont.mul continuous_const).aestronglyMeasurable
    have haesm2 :
        AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖q₀‖ * ‖gC x‖) volume :=
      (continuous_const.mul hgC_cont.norm).aestronglyMeasurable
    have hpt : ∀ x : EuclideanSpace ℝ (Fin 2), ‖g₀ x * q₀‖ = ‖‖q₀‖ * ‖gC x‖‖ := by
      intro x
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg q₀) (norm_nonneg _))]
      have h1 : ‖g₀ x * q₀‖ = Real.exp (-Real.pi * ‖x‖ ^ 2) * ‖q₀‖ := by
        dsimp only [g₀]
        rw [norm_mul, Quaternion.norm_coe, Real.norm_of_nonneg (Real.exp_pos _).le]
      have h2 : ‖gC x‖ = Real.exp (-Real.pi * ‖x‖ ^ 2) := by
        dsimp only [gC]
        rw [show -(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-Real.pi * ‖x‖ ^ 2 : ℝ) : ℂ) by
          push_cast; ring, Complex.norm_exp, Complex.ofReal_re]
      rw [h1, h2, mul_comm]
    calc eLpNorm (fun x ↦ g₀ x * q₀) r volume
        = eLpNorm (fun x ↦ ‖q₀‖ * ‖gC x‖) r volume :=
          eLpNorm_congr_norm_ae haesm1 haesm2 (ae_of_all _ hpt)
      _ = ENNReal.ofReal ‖q₀‖ * eLpNorm gC r volume := by
          rw [show (fun x ↦ ‖q₀‖ * ‖gC x‖) = ‖q₀‖ • fun x ↦ ‖gC x‖ from rfl,
            eLpNorm_const_smul, eLpNorm_norm]
          · congr 1
            rw [Real.eNorm_eq_ofReal_abs, abs_norm]
          · exact hgC_cont.aestronglyMeasurable
  rw [heLp_norm p.conjExponent, heLp_norm p]
  have hFgC : 𝓕 gC = gC := by
    funext ξ
    have h := fourier_gaussian_innerProductSpace (V := EuclideanSpace ℝ (Fin 2))
      (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos) ξ
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hg_eq : (fun v : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (-(Real.pi : ℂ) * ‖v‖ ^ 2)) = gC :=
      funext fun v ↦ by simp [gC]
    rw [hg_eq] at h
    rw [h, div_self hpi_ne, Complex.one_cpow, one_mul]
    dsimp only [gC]
    congr 1; field_simp [hpi_ne]
  have hgauss_id :
      eLpNorm (𝓕 fun x : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (-(Real.pi : ℂ) * ‖x‖ ^ 2))
        p.conjExponent volume =
      ENNReal.ofReal (becknerYoungConst p.toReal ^ 2) *
        eLpNorm (fun x : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (-(Real.pi : ℂ) * ‖x‖ ^ 2))
          p volume :=
    eLpNorm_fourier_gaussian_pi_euclidean_eq 2 hp₁ hp₂
  have hg_eq2 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (-(Real.pi : ℂ) * ‖x‖ ^ 2)) = gC :=
    funext fun x ↦ by simp [gC]
  rw [hg_eq2, hFgC] at hgauss_id
  rw [hgauss_id, ← mul_assoc, ← mul_assoc, mul_comm (ENNReal.ofReal ‖q₀‖)]

end Quaternion

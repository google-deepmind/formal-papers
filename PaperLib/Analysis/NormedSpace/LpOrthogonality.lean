/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NormedSpace.Orthogonality
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# James Orthogonality Criterion and $p$-Power Pythagorean Inequalities in $L^p(\mu)$

This module establishes James's integral characterization of Birkhoff--James orthogonality in
complex Lebesgue spaces $L^p(\mu)$ for $1 < p < \infty$, together with the $p$-power Pythagorean
(weak parallelogram) inequalities of Bynum and Cheng--Ross:

1. **James's orthogonality criterion**: for $1 < p < \infty$ and $f, g \in L^p(\mu)$,
   `NormedSpace.IsBirkhoffOrthogonal ℂ f g` holds if and only if
   $\int \|f(x)\|^{p-2} \overline{f(x)} g(x)\,d\mu(x) = 0$ (with the integrand interpreted as `0`
   where `f x = 0`). In particular, `IsBirkhoffOrthogonal ℂ f` is additive and `ℂ`-homogeneous in
   its second argument.
2. **$p$-power Pythagorean inequalities in $L^p(\mu)$**: for `IsBirkhoffOrthogonal ℂ f g` in
   $L^p(\mu)$:
   - when $1 < p \le 2$, $\|f + g\|_p^p \le \|f\|_p^p + (2^{p-1} - 1)^{-1} \|g\|_p^p$;
   - when $2 \le p < \infty$, $\|f + g\|_p^p \ge \|f\|_p^p + (2^{p-1} - 1)^{-1} \|g\|_p^p$.
3. **Finite-dimensional witnesses**: orthogonality of standard basis vectors in $\ell^p(\{0, 1\})$.

The companion quadratic Pythagorean inequalities (`\|f + g\|_p^2 \ge \|f\|_p^2 + (p - 1)\|g\|_p^2`
for $1 < p \le 2$ and `\|f + g\|_p^2 \le \|f\|_p^2 + (p - 1)\|g\|_p^2` for $2 \le p < \infty$) live
in `PaperLib.Analysis.NormedSpace.LpQuadraticPythagorean`.

## Main declarations

- `MeasureTheory.Lp.isBirkhoffOrthogonal_iff_integral_eq_zero`: James's integral criterion for
  Birkhoff--James orthogonality in `Lp ℂ p μ` (`1 < p < ∞`).
- `MeasureTheory.Lp.isBirkhoffOrthogonal_add_right`,
  `MeasureTheory.Lp.isBirkhoffOrthogonal_smul_right`: right-linearity of Birkhoff--James
  orthogonality in `Lp ℂ p μ`.
- `MeasureTheory.Lp.norm_add_rpow_le_of_isBirkhoffOrthogonal`: upper $p$-power Pythagorean
  inequality for $1 < p \le 2$.
- `MeasureTheory.Lp.norm_add_rpow_ge_of_isBirkhoffOrthogonal`: lower $p$-power Pythagorean
  inequality for $2 \le p < \infty$.
- `MeasureTheory.Lp.isBirkhoffOrthogonal_piLp_stdBasis`: finite counting-measure witness.

## References

* Raymond Centner, Raymond Cheng, Christopher Felder, *Optimal Polynomial Approximants in
  $H^p$*, arXiv:2305.16068 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ComplexConjugate ENNReal NNReal

namespace MeasureTheory.Lp

/-! ### Section 1: Pointwise Directional Derivative and Integrability Helpers -/

section PointwiseHelpers

private noncomputable def extremalKernel (q : ℝ) (z : ℂ) : ℂ :=
  ((‖z‖ ^ (q - 2) : ℝ) : ℂ) * star z

private lemma extremalKernel_zero (q : ℝ) : extremalKernel q 0 = 0 := by
  simp [extremalKernel]

private lemma norm_extremalKernel {q : ℝ} (hq : 1 < q) (z : ℂ) :
    ‖extremalKernel q z‖ = ‖z‖ ^ (q - 1) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [extremalKernel, Real.zero_rpow (by linarith : q - 1 ≠ 0)]
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    dsimp [extremalKernel]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hz_pos.le _),
      Complex.norm_conj, ← Real.rpow_add_one hz_pos.ne']
    congr 1; ring

private lemma extremalKernel_mul_self {q : ℝ} (hq : 1 < q) (z : ℂ) :
    extremalKernel q z * z = ((‖z‖ ^ q : ℝ) : ℂ) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [extremalKernel, Real.zero_rpow (by linarith : q ≠ 0)]
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    dsimp [extremalKernel]
    rw [mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Real.rpow_two, ← Real.rpow_add hz_pos, sub_add_cancel]

private lemma hasDerivAt_norm_add_smul_rpow {q : ℝ} (hq : 1 < q) (a b : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ‖a + (s : ℂ) * b‖ ^ q)
      (q * Complex.re (extremalKernel q (a + (t : ℂ) * b) * b)) t := by
  set z : ℝ → ℂ := fun s ↦ a + (s : ℂ) * b
  have hz_deriv : HasDerivAt z b t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t :=
      Complex.ofRealCLM.hasDerivAt (x := t)
    simpa [z] using (h1.mul_const b).const_add a
  by_cases hzt : z t = 0
  · have hq0 : q ≠ 0 := by linarith
    have hq1 : 0 < q - 1 := by linarith
    have hval : q * Complex.re (extremalKernel q (z t) * b) = 0 := by
      simp only [hzt, extremalKernel_zero, zero_mul, Complex.zero_re, mul_zero]
    rw [hval, hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
    have ha_eq : a = -((t : ℂ) * b) := eq_neg_of_add_eq_zero_left hzt
    have hnorm_eq : ∀ s : ℝ, s ≠ 0 →
        ‖s⁻¹ • (‖z (t + s)‖ ^ q - ‖z t‖ ^ q)‖ = |s| ^ (q - 1) * ‖b‖ ^ q := by
      intro s hs
      have hzs : z (t + s) = (s : ℂ) * b := by
        dsimp [z]; rw [ha_eq]; push_cast; ring
      have habs_pos : 0 < |s| := abs_pos.mpr hs
      simp only [hzs, hzt, _root_.norm_zero, Real.zero_rpow hq0, sub_zero, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg s) (norm_nonneg b),
        smul_eq_mul, abs_inv]
      rw [abs_of_nonneg (by positivity : 0 ≤ |s| ^ q),
        abs_of_nonneg (by positivity : 0 ≤ ‖b‖ ^ q)]
      conv_lhs =>
        rw [show q = 1 + (q - 1) by ring, Real.rpow_add habs_pos, Real.rpow_one,
          ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ habs_pos.ne', one_mul]
      congr 2; ring
    have hlim : Tendsto (fun s : ℝ ↦ |s| ^ (q - 1) * ‖b‖ ^ q) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : Tendsto (fun s : ℝ ↦ |s| ^ (q - 1)) (𝓝[≠] 0) (𝓝 0) := by
        have hc := ((Real.continuous_rpow_const hq1.le).comp continuous_abs).tendsto (0 : ℝ)
        simp only [Function.comp_apply, abs_zero, Real.zero_rpow hq1.ne'] at hc
        exact hc.mono_left nhdsWithin_le_nhds
      simpa using h0.mul_const (‖b‖ ^ q)
    exact hlim.congr'
      (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (hnorm_eq s hs).symm)
  · have hnormSq : HasDerivAt (fun s : ℝ ↦ ‖z s‖ ^ 2) (2 * Complex.re (star (z t) * b)) t := by
      have hre : HasDerivAt (fun s : ℝ ↦ (z s).re) b.re t :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hz_deriv
      have him : HasDerivAt (fun s : ℝ ↦ (z s).im) b.im t :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hz_deriv
      convert (hre.mul hre).add (him.mul him) using 1
      · funext s
        simp only [Pi.add_apply]
        rw [Complex.sq_norm, Complex.normSq_apply]
        rfl
      · simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re]
        ring
    have hpos : 0 < ‖z t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hzt)
    have hrpow : HasDerivAt (fun u : ℝ ↦ u ^ (q / 2))
        ((q / 2) * (‖z t‖ ^ 2) ^ (q / 2 - 1)) (‖z t‖ ^ 2) :=
      Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
    have hcomp := hrpow.comp t hnormSq
    convert hcomp using 1
    · funext s
      dsimp only [Function.comp_apply]
      rw [← Real.rpow_natCast ‖z s‖ 2, ← Real.rpow_mul (norm_nonneg _),
        Nat.cast_ofNat, mul_div_cancel₀ q two_ne_zero]
    · have hpow_eq : (‖z t‖ ^ 2) ^ (q / 2 - 1) = ‖z t‖ ^ (q - 2) := by
        rw [← Real.rpow_natCast ‖z t‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
        congr 1; ring
      rw [hpow_eq]
      dsimp [extremalKernel, z]
      rw [mul_assoc, Complex.re_ofReal_mul]
      ring

private lemma abs_deriv_norm_add_smul_rpow_le {q : ℝ} (hq : 1 < q) (a b : ℂ) {t : ℝ}
    (ht : |t| ≤ 1) :
    |q * Complex.re (extremalKernel q (a + (t : ℂ) * b) * b)| ≤
      q * (‖a‖ + ‖b‖) ^ (q - 1) * ‖b‖ := by
  have hq0 : 0 ≤ q := by linarith
  have hq1 : 0 ≤ q - 1 := by linarith
  have hnorm_le : ‖a + (t : ℂ) * b‖ ≤ ‖a‖ + ‖b‖ := by
    calc ‖a + (t : ℂ) * b‖ ≤ ‖a‖ + ‖(t : ℂ) * b‖ := norm_add_le _ _
      _ = ‖a‖ + |t| * ‖b‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖a‖ + 1 * ‖b‖ := by gcongr
      _ = ‖a‖ + ‖b‖ := by ring
  calc |q * Complex.re (extremalKernel q (a + (t : ℂ) * b) * b)|
      = q * |Complex.re (extremalKernel q (a + (t : ℂ) * b) * b)| := by
        rw [abs_mul, abs_of_nonneg hq0]
    _ ≤ q * ‖extremalKernel q (a + (t : ℂ) * b) * b‖ := by
        gcongr; exact Complex.abs_re_le_norm _
    _ = q * (‖a + (t : ℂ) * b‖ ^ (q - 1) * ‖b‖) := by
        rw [norm_mul, norm_extremalKernel hq]
    _ ≤ q * ((‖a‖ + ‖b‖) ^ (q - 1) * ‖b‖) := by gcongr
    _ = q * (‖a‖ + ‖b‖) ^ (q - 1) * ‖b‖ := by ring

end PointwiseHelpers

/-! ### Section 2: James's Criterion and Right-Linearity in $L^p(\mu)$ -/

section JamesCriterion

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}

private lemma integrable_of_eLpNorm_mul_lt_top {u v : α → ℂ} {q q' : ℝ≥0∞}
    [q.HolderConjugate q'] (hu_meas : AEStronglyMeasurable u μ)
    (hv_meas : AEStronglyMeasurable v μ) (hu_top : eLpNorm u q μ < ⊤)
    (hv_top : eLpNorm v q' μ < ⊤) :
    Integrable (fun x ↦ u x * v x) μ := by
  have huv_meas : AEStronglyMeasurable (fun x ↦ u x * v x) μ := hu_meas.mul hv_meas
  have hle : eLpNorm (fun x ↦ u x * v x) 1 μ ≤ eLpNorm u q μ * eLpNorm v q' μ := by
    simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (· * ·) 1 continuous_mul
      (ae_of_all _ fun x ↦ by simpa only [NNReal.coe_one, one_mul] using norm_mul_le (u x) (v x))
      zero_lt_one
  have hlt : eLpNorm (fun x ↦ u x * v x) 1 μ < ⊤ :=
    hle.trans_lt (ENNReal.mul_lt_top hu_top hv_top)
  exact ⟨huv_meas, by rw [HasFiniteIntegral, ← eLpNorm_one_eq_lintegral_eNorm huv_meas]; exact hlt⟩

private lemma aestronglyMeasurable_extremalKernel (q : ℝ) (f : Lp ℂ p μ) :
    AEStronglyMeasurable (fun x ↦ extremalKernel q (f x)) μ := by
  have hf := Lp.aestronglyMeasurable f
  exact (Complex.continuous_ofReal.aemeasurable.comp_aemeasurable
    (hf.norm.aemeasurable.pow_const _)).aestronglyMeasurable.mul
    (Complex.conjCLE.continuous.comp_aestronglyMeasurable hf)

private lemma eLpNorm_extremalKernel_lt_top {f : Lp ℂ p μ} (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    eLpNorm (fun x ↦ extremalKernel p.toReal (f x))
      (ENNReal.ofReal (p.toReal / (p.toReal - 1))) μ < ⊤ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hq0 : 0 < p.toReal := by linarith
  have hq1 : 0 < p.toReal - 1 := by linarith
  have hf_int : Integrable (fun x ↦ ‖f x‖ ^ p.toReal) μ :=
    (Lp.memLp f).integrable_norm_rpow hp0 hp_top
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (ENNReal.ofReal_pos.mpr (div_pos hq0 hq1)).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (div_nonneg hq0.le hq1.le)]
  · have hcongr : (fun x ↦ ‖extremalKernel p.toReal (f x)‖ₑ ^ (p.toReal / (p.toReal - 1))) =
        fun x ↦ ENNReal.ofReal (‖f x‖ ^ p.toReal) := by
      funext x
      rw [← ofReal_norm, norm_extremalKernel hq,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (div_nonneg hq0.le hq1.le),
        ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ p.toReal hq1.ne']
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hf_int
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact ENNReal.ofReal_lt_top
  · exact aestronglyMeasurable_extremalKernel p.toReal f

private lemma holderConjugate_ennreal_ofReal (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    (ENNReal.ofReal (p.toReal / (p.toReal - 1))).HolderConjugate p := by
  have hq : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hq0 : 0 < p.toReal := by linarith
  have hq1 : 0 < p.toReal - 1 := by linarith
  have hp_conj : p.toReal.HolderConjugate (p.toReal / (p.toReal - 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨hq, ?_⟩
    field_simp [hq0.ne', hq1.ne']
    ring
  have h := hp_conj.symm.ennrealOfReal
  rwa [ENNReal.ofReal_toReal hp_top] at h

private lemma integrable_extremalKernel_mul {f g : Lp ℂ p μ} (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    Integrable (fun x ↦ extremalKernel p.toReal (f x) * g x) μ := by
  have henn_conj := holderConjugate_ennreal_ofReal hp1 hp_top
  exact integrable_of_eLpNorm_mul_lt_top (aestronglyMeasurable_extremalKernel p.toReal f)
    (Lp.aestronglyMeasurable g)
    (eLpNorm_extremalKernel_lt_top hp1 hp_top) (Lp.memLp g).eLpNorm_lt_top

private lemma integrable_dom_bound {f g : Lp ℂ p μ} (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    Integrable (fun x ↦ p.toReal * (‖f x‖ + ‖g x‖) ^ (p.toReal - 1) * ‖g x‖) μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hq0 : 0 < p.toReal := by linarith
  have hq1 : 0 < p.toReal - 1 := by linarith
  have henn_conj := holderConjugate_ennreal_ofReal hp1 hp_top
  have hsum_int : Integrable (fun x ↦ (‖f x‖ + ‖g x‖) ^ p.toReal) μ := by
    have hnorm_mem : MemLp (fun x ↦ ‖f x‖ + ‖g x‖) p μ :=
      (Lp.memLp f).norm.add (Lp.memLp g).norm
    exact (hnorm_mem.integrable_norm_rpow hp0 hp_top).congr
      (Eventually.of_forall fun x ↦ by
        dsimp only
        rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))])
  let u : α → ℂ := fun x ↦ (((‖f x‖ + ‖g x‖) ^ (p.toReal - 1) : ℝ) : ℂ)
  let v : α → ℂ := fun x ↦ ((‖g x‖ : ℝ) : ℂ)
  have hfg_norm_meas := (Lp.aestronglyMeasurable f).norm.add (Lp.aestronglyMeasurable g).norm
  have hu_meas : AEStronglyMeasurable u μ :=
    (Complex.continuous_ofReal.aemeasurable.comp_aemeasurable
      (hfg_norm_meas.aemeasurable.pow_const _)).aestronglyMeasurable
  have hv_meas : AEStronglyMeasurable v μ :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g).norm
  have hu_top : eLpNorm u (ENNReal.ofReal (p.toReal / (p.toReal - 1))) μ < ⊤ := by
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.mpr (div_pos hq0 hq1)).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (div_nonneg hq0.le hq1.le)]
    · have hcongr : (fun x ↦ ‖u x‖ₑ ^ (p.toReal / (p.toReal - 1))) =
          fun x ↦ ENNReal.ofReal ((‖f x‖ + ‖g x‖) ^ p.toReal) := by
        funext x
        have hnn : 0 ≤ ‖f x‖ + ‖g x‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hnn _),
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hnn _) (div_nonneg hq0.le hq1.le),
          ← Real.rpow_mul hnn, mul_div_cancel₀ p.toReal hq1.ne']
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hsum_int
        (Eventually.of_forall fun _ ↦
          Real.rpow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _)]
      exact ENNReal.ofReal_lt_top
    · exact hu_meas
  have hv_top : eLpNorm v p μ < ⊤ := by
    have hv_eq : eLpNorm v p μ = eLpNorm g p μ :=
      eLpNorm_congr_norm_ae hv_meas (Lp.aestronglyMeasurable g)
        (Eventually.of_forall fun x ↦ by simp [v])
    rw [hv_eq]
    exact (Lp.memLp g).eLpNorm_lt_top
  have hmul_int := integrable_of_eLpNorm_mul_lt_top hu_meas hv_meas hu_top hv_top
  have hre_int := (Complex.reCLM.integrable_comp hmul_int).const_mul p.toReal
  refine hre_int.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp [u, v]
  rw [← Complex.ofReal_mul, Complex.ofReal_re, mul_assoc]

private lemma hasDerivAt_norm_add_smul_lp_rpow (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (f g : Lp ℂ p μ) :
    HasDerivAt (fun t : ℝ ↦ ‖f + (t : ℂ) • g‖ ^ p.toReal)
      (p.toReal * Complex.re (∫ x, extremalKernel p.toReal (f x) * g x ∂μ)) 0 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  let F : ℝ → α → ℝ := fun t x ↦ ‖f x + (t : ℂ) * g x‖ ^ p.toReal
  let F' : α → ℝ := fun x ↦ p.toReal * Complex.re (extremalKernel p.toReal (f x) * g x)
  have hF_eq : ∀ t : ℝ, ‖f + (t : ℂ) • g‖ ^ p.toReal = ∫ x, F t x ∂μ := by
    intro t
    rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add f ((t : ℂ) • g), Lp.coeFn_smul (t : ℂ) g] with x hadd hsmul
    dsimp [F]
    congr 2
    exact hadd.trans (by rw [Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul])
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) μ := by
    refine Eventually.of_forall fun t ↦ ?_
    exact (((Lp.aestronglyMeasurable f).add
      ((Lp.aestronglyMeasurable g).const_mul (t : ℂ))).norm.aemeasurable.pow_const
        _).aestronglyMeasurable
  have hF0_int : Integrable (F 0) μ := by
    simpa [F] using (Lp.memLp f).integrable_norm_rpow hp0 hp_top
  have hF'_meas : AEStronglyMeasurable F' μ :=
    (Complex.reCLM.continuous.comp_aestronglyMeasurable
      (integrable_extremalKernel_mul hp1 hp_top).aestronglyMeasurable).const_mul p.toReal
  have h0_eval :
      (fun a ↦ p.toReal * Complex.re (extremalKernel p.toReal (f a + (0 : ℂ) * g a) * g a)) =
        F' := by
    funext a
    simp only [F', zero_mul, add_zero]
  have hF0'_meas : AEStronglyMeasurable
      (fun a ↦ p.toReal * Complex.re (extremalKernel p.toReal (f a + (0 : ℂ) * g a) * g a)) μ := by
    rw [h0_eval]; exact hF'_meas
  have h_bound : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      ‖p.toReal * Complex.re (extremalKernel p.toReal (f x + (t : ℂ) * g x) * g x)‖ ≤
        p.toReal * (‖f x‖ + ‖g x‖) ^ (p.toReal - 1) * ‖g x‖ := by
    refine Eventually.of_forall fun x t ht ↦ ?_
    rw [Real.norm_eq_abs]
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    exact abs_deriv_norm_add_smul_rpow_le hq (f x) (g x) ht.le
  have h_diff : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun s ↦ F s x)
        (p.toReal * Complex.re (extremalKernel p.toReal (f x + (t : ℂ) * g x) * g x)) t :=
    Eventually.of_forall fun x t _ ↦ hasDerivAt_norm_add_smul_rpow hq (f x) (g x) t
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) hF_meas hF0_int hF0'_meas h_bound
    (integrable_dom_bound hp1 hp_top) h_diff).2
  have hF'_eq : ∫ x, F' x ∂μ =
      p.toReal * Complex.re (∫ x, extremalKernel p.toReal (f x) * g x ∂μ) := by
    have hker_int : ∫ x, Complex.re (extremalKernel p.toReal (f x) * g x) ∂μ =
        Complex.re (∫ x, extremalKernel p.toReal (f x) * g x ∂μ) :=
      Complex.reCLM.integral_comp_comm (integrable_extremalKernel_mul hp1 hp_top)
    dsimp [F']
    rw [integral_const_mul, hker_int]
  have hderiv' : HasDerivAt (fun n : ℝ ↦ ∫ a, F n a ∂μ) (∫ a, F' a ∂μ) 0 := by
    convert hderiv using 2
    funext a
    simp only [F', Complex.ofReal_zero, zero_mul, add_zero]
  rw [hF'_eq] at hderiv'
  exact hderiv'.congr_of_eventuallyEq (Eventually.of_forall hF_eq)

/-- **James's criterion for Birkhoff--James orthogonality in `Lp ℂ p μ` (`1 < p < ∞`)**:
`f` is Birkhoff--James orthogonal to `g` if and only if
`∫ x, (‖f x‖ ^ (p.toReal - 2) : ℂ) * star (f x) * g x ∂μ = 0`. -/
theorem isBirkhoffOrthogonal_iff_integral_eq_zero [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (f g : Lp ℂ p μ) :
    NormedSpace.IsBirkhoffOrthogonal ℂ f g ↔
      ∫ x, ((‖f x‖ ^ (p.toReal - 2) : ℝ) : ℂ) * star (f x) * g x ∂μ = 0 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hq0 : 0 < p.toReal := by linarith
  have hq1 : 0 < p.toReal - 1 := by linarith
  change NormedSpace.IsBirkhoffOrthogonal ℂ f g ↔
    ∫ x, extremalKernel p.toReal (f x) * g x ∂μ = 0
  constructor
  · intro hortho
    rw [NormedSpace.isBirkhoffOrthogonal_def] at hortho
    have hmin_re : IsLocalMin (fun t : ℝ ↦ ‖f + (t : ℂ) • g‖ ^ p.toReal) 0 := by
      refine Filter.Eventually.of_forall fun t ↦ ?_
      simp only [Complex.ofReal_zero, zero_smul, add_zero]
      exact Real.rpow_le_rpow (norm_nonneg f) (hortho (t : ℂ)) hq0.le
    have hre : Complex.re (∫ x, extremalKernel p.toReal (f x) * g x ∂μ) = 0 := by
      have hd := hmin_re.hasDerivAt_eq_zero (hasDerivAt_norm_add_smul_lp_rpow hp1 hp_top f g)
      exact (mul_eq_zero.mp hd).resolve_left hq0.ne'
    have hmin_im : IsLocalMin (fun t : ℝ ↦ ‖f + (t : ℂ) • (Complex.I • g)‖ ^ p.toReal) 0 := by
      refine Filter.Eventually.of_forall fun t ↦ ?_
      simp only [Complex.ofReal_zero, zero_smul, add_zero]
      rw [smul_smul]
      exact Real.rpow_le_rpow (norm_nonneg _) (hortho ((t : ℂ) * Complex.I)) hq0.le
    have him : Complex.im (∫ x, extremalKernel p.toReal (f x) * g x ∂μ) = 0 := by
      have hd := hmin_im.hasDerivAt_eq_zero
        (hasDerivAt_norm_add_smul_lp_rpow hp1 hp_top f (Complex.I • g))
      have hre_I : Complex.re (∫ x, extremalKernel p.toReal (f x) * (Complex.I • g) x ∂μ) = 0 :=
        (mul_eq_zero.mp hd).resolve_left hq0.ne'
      have hint_I : ∫ x, extremalKernel p.toReal (f x) * (Complex.I • g) x ∂μ =
          Complex.I * ∫ x, extremalKernel p.toReal (f x) * g x ∂μ := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul Complex.I g] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul]; ring
      rw [hint_I, Complex.I_mul_re, neg_eq_zero] at hre_I
      exact hre_I
    exact Complex.ext hre him
  · intro hint
    rw [NormedSpace.isBirkhoffOrthogonal_def]
    intro c
    rcases eq_or_ne ‖f‖ 0 with hf0 | hf_pos
    · rw [hf0]; exact norm_nonneg _
    · have hf_norm_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf_pos)
      have hpair_self :
          ∫ x, extremalKernel p.toReal (f x) * f x ∂μ = ((‖f‖ ^ p.toReal : ℝ) : ℂ) := by
        have hpt : (fun x ↦ extremalKernel p.toReal (f x) * f x) =
            fun x ↦ RCLike.ofReal (‖f x‖ ^ p.toReal) :=
          funext fun x ↦ extremalKernel_mul_self hq (f x)
        rw [hpt, integral_ofReal, Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top f]
        rfl
      have hpair_add : ∫ x, extremalKernel p.toReal (f x) * (f + c • g) x ∂μ =
          ((‖f‖ ^ p.toReal : ℝ) : ℂ) := by
        have hint1 := integrable_extremalKernel_mul hp1 hp_top (f := f) (g := f)
        have hint2 := integrable_extremalKernel_mul hp1 hp_top (f := f) (g := g)
        have hcongr : (fun x ↦ extremalKernel p.toReal (f x) * (f + c • g) x) =ᵐ[μ]
            fun x ↦ extremalKernel p.toReal (f x) * f x +
              c * (extremalKernel p.toReal (f x) * g x) := by
          filter_upwards [Lp.coeFn_add f (c • g), Lp.coeFn_smul c g] with x hadd hsmul
          rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hcongr, integral_add hint1 (hint2.const_mul c),
          integral_const_mul, hint, mul_zero, add_zero, hpair_self]
      have henn_conj := holderConjugate_ennreal_ofReal hp1 hp_top
      have hholder := TauCeti.enorm_integral_mul_le (μ := μ)
        (p := ENNReal.ofReal (p.toReal / (p.toReal - 1))) (q := p)
        (u := fun x ↦ extremalKernel p.toReal (f x)) (v := fun x ↦ (f + c • g) x)
      have h_enorm_ext : eLpNorm (fun x ↦ extremalKernel p.toReal (f x))
          (ENNReal.ofReal (p.toReal / (p.toReal - 1))) μ =
          ENNReal.ofReal (‖f‖ ^ (p.toReal - 1)) := by
        rw [eLpNorm_eq_eLpNorm'
          (ENNReal.ofReal_pos.mpr (div_pos hq0 hq1)).ne' ENNReal.ofReal_ne_top
          (aestronglyMeasurable_extremalKernel p.toReal f),
          eLpNorm'_eq_lintegral_eNorm,
          ENNReal.toReal_ofReal (div_nonneg hq0.le hq1.le)]
        have hcongr : (fun x ↦ ‖extremalKernel p.toReal (f x)‖ₑ ^ (p.toReal / (p.toReal - 1))) =
            fun x ↦ ENNReal.ofReal (‖f x‖ ^ p.toReal) := by
          funext x
          rw [← ofReal_norm, norm_extremalKernel hq,
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
              (div_nonneg hq0.le hq1.le),
            ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ p.toReal hq1.ne']
        rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal
          ((Lp.memLp f).integrable_norm_rpow hp0 hp_top)
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
          Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top f,
          ENNReal.ofReal_rpow_of_nonneg (x := ‖f‖ ^ p.toReal)
            (p := 1 / (p.toReal / (p.toReal - 1))) (by positivity) (by positivity),
          ← Real.rpow_mul (norm_nonneg f)]
        congr 2; field_simp [hq0.ne', hq1.ne']
      rw [hpair_add, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg f) _), h_enorm_ext,
        ← MeasureTheory.Lp.eNorm_def, ← ofReal_norm,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg f) _)] at hholder
      have hreal : ‖f‖ ^ p.toReal ≤ ‖f‖ ^ (p.toReal - 1) * ‖f + c • g‖ :=
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg (norm_nonneg f) _)
          (norm_nonneg _))).mp hholder
      have hpow_split : ‖f‖ ^ p.toReal = ‖f‖ ^ (p.toReal - 1) * ‖f‖ := by
        rw [← Real.rpow_add_one hf_norm_pos.ne', sub_add_cancel]
      rw [hpow_split] at hreal
      exact le_of_mul_le_mul_left hreal (Real.rpow_pos_of_pos hf_norm_pos _)

/-- Right-additivity of Birkhoff--James orthogonality in `Lp ℂ p μ` (`1 < p < ∞`). -/
theorem isBirkhoffOrthogonal_add_right [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {f g₁ g₂ : Lp ℂ p μ} (h₁ : NormedSpace.IsBirkhoffOrthogonal ℂ f g₁)
    (h₂ : NormedSpace.IsBirkhoffOrthogonal ℂ f g₂) :
    NormedSpace.IsBirkhoffOrthogonal ℂ f (g₁ + g₂) := by
  rw [isBirkhoffOrthogonal_iff_integral_eq_zero hp1 hp_top] at h₁ h₂ ⊢
  change ∫ x, extremalKernel p.toReal (f x) * (g₁ + g₂) x ∂μ = 0
  change ∫ x, extremalKernel p.toReal (f x) * g₁ x ∂μ = 0 at h₁
  change ∫ x, extremalKernel p.toReal (f x) * g₂ x ∂μ = 0 at h₂
  have hint1 := integrable_extremalKernel_mul hp1 hp_top (f := f) (g := g₁)
  have hint2 := integrable_extremalKernel_mul hp1 hp_top (f := f) (g := g₂)
  have hcongr : (fun x ↦ extremalKernel p.toReal (f x) * (g₁ + g₂) x) =ᵐ[μ]
      fun x ↦ extremalKernel p.toReal (f x) * g₁ x +
        extremalKernel p.toReal (f x) * g₂ x := by
    filter_upwards [Lp.coeFn_add g₁ g₂] with x hx
    rw [hx, Pi.add_apply]; ring
  rw [integral_congr_ae hcongr, integral_add hint1 hint2, h₁, h₂, add_zero]

/-- Right scalar homogeneity of Birkhoff--James orthogonality in `Lp ℂ p μ` (`1 < p < ∞`). -/
theorem isBirkhoffOrthogonal_smul_right [Fact (1 ≤ p)] {f g : Lp ℂ p μ} (c : ℂ)
    (h : NormedSpace.IsBirkhoffOrthogonal ℂ f g) :
    NormedSpace.IsBirkhoffOrthogonal ℂ f (c • g) :=
  h.smul_right c

end JamesCriterion

/-! ### Section 3: $p$-Power Pythagorean Inequalities in $L^p(\mu)$ -/

section RpowPythagorean

private noncomputable def bynumConst (q : ℝ) : ℝ :=
  (2 ^ (q - 1) - 1)⁻¹

private lemma bynumConst_pos {q : ℝ} (hq : 1 < q) : 0 < bynumConst q := by
  dsimp [bynumConst]
  have h1 : (1 : ℝ) < 2 ^ (q - 1) := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (sub_pos.mpr hq)
  exact inv_pos.mpr (by linarith)

private lemma bynum_half_rpow_two_ge {q : ℝ} (hq : 2 ≤ q) :
    bynumConst q * (2 : ℝ) ^ q ≤ q * 2 := by
  have hq1 : 1 < q := by linarith
  have hpos : 0 < (2 : ℝ) ^ (q - 1) - 1 := by
    have h1 : (1 : ℝ) < 2 ^ (q - 1) := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (sub_pos.mpr hq1)
    linarith
  have h2ge : (2 : ℝ) ≤ 2 ^ (q - 1) := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : 1 ≤ q - 1)
  have hpow : (2 : ℝ) ^ q = 2 * (2 : ℝ) ^ (q - 1) := by
    conv_lhs => rw [show q = 1 + (q - 1) by ring, Real.rpow_add two_pos, Real.rpow_one]
  dsimp [bynumConst]
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hpos]
  nlinarith

private lemma bynum_half_rpow_two_le {q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2) :
    q * 2 ≤ bynumConst q * (2 : ℝ) ^ q := by
  have hpos : 0 < (2 : ℝ) ^ (q - 1) - 1 := by
    have h1 : (1 : ℝ) < 2 ^ (q - 1) := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (sub_pos.mpr hq1)
    linarith
  have h2le : (2 : ℝ) ^ (q - 1) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : q - 1 ≤ 1)
  have hpow : (2 : ℝ) ^ q = 2 * (2 : ℝ) ^ (q - 1) := by
    conv_lhs => rw [show q = 1 + (q - 1) by ring, Real.rpow_add two_pos, Real.rpow_one]
  dsimp [bynumConst]
  rw [hpow, inv_mul_eq_div, le_div_iff₀ hpos]
  nlinarith

private noncomputable def bynumH (q x : ℝ) : ℝ :=
  (x - 1) ^ (q - 1) + 1 - bynumConst q * x ^ (q - 1)

private noncomputable def bynumG (q x : ℝ) : ℝ :=
  (x - 1) ^ q - (1 - q * x + bynumConst q * x ^ q)

private lemma hasDerivAt_bynumH {q x : ℝ} (hx : 2 ≤ x) :
    HasDerivAt (bynumH q) ((q - 1) * ((x - 1) ^ (q - 2) - bynumConst q * x ^ (q - 2))) x := by
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x - 1 ≠ 0 := by linarith
  change HasDerivAt (fun t : ℝ ↦ (t - 1) ^ (q - 1) + 1 - bynumConst q * t ^ (q - 1)) _ x
  have hd1 : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ (q - 1))
      ((q - 1) * (x - 1) ^ (q - 1 - 1)) x := by
    simpa using ((hasDerivAt_id' x).sub_const 1).rpow_const (Or.inl hx1)
  have hd2 : HasDerivAt (fun t : ℝ ↦ bynumConst q * t ^ (q - 1))
      (bynumConst q * ((q - 1) * x ^ (q - 1 - 1))) x := by
    simpa using ((hasDerivAt_id' x).rpow_const (Or.inl hx0)).const_mul (bynumConst q)
  convert (hd1.add_const 1).sub hd2 using 1
  ring_nf

private lemma continuousOn_bynumH {q : ℝ} (hq : 1 < q) : ContinuousOn (bynumH q) (Ici 2) := by
  refine ((Continuous.sub continuous_id continuous_const).rpow_const
    fun x ↦ Or.inr (by linarith)).add continuous_const |>.sub
    (continuous_const.mul (continuous_id.rpow_const fun x ↦ Or.inr (by linarith)))
    |>.continuousOn

private lemma hasDerivAt_bynumG {q x : ℝ} (hx : 2 ≤ x) :
    HasDerivAt (bynumG q) (q * bynumH q x) x := by
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x - 1 ≠ 0 := by linarith
  change HasDerivAt (fun t : ℝ ↦ (t - 1) ^ q - (1 - q * t + bynumConst q * t ^ q)) _ x
  have hd1 : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ q) (q * (x - 1) ^ (q - 1)) x := by
    simpa using ((hasDerivAt_id' x).sub_const 1).rpow_const (Or.inl hx1)
  have hd2 : HasDerivAt (fun t : ℝ ↦ 1 - q * t + bynumConst q * t ^ q)
      (0 - q * 1 + bynumConst q * (q * x ^ (q - 1))) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - q * t) (0 - q * 1) x := by
      convert (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id' x).const_mul q) using 1
    have hpow : HasDerivAt (fun t : ℝ ↦ bynumConst q * t ^ q)
        (bynumConst q * (q * x ^ (q - 1))) x := by
      simpa using ((hasDerivAt_id' x).rpow_const (Or.inl hx0)).const_mul (bynumConst q)
    exact hlin.add hpow
  convert hd1.sub hd2 using 1
  dsimp [bynumH]; ring_nf

private lemma continuousOn_bynumG {q : ℝ} (hq : 1 < q) : ContinuousOn (bynumG q) (Ici 2) := by
  refine ((Continuous.sub continuous_id continuous_const).rpow_const
    fun x ↦ Or.inr (by linarith)).sub
    ((continuous_const.sub (continuous_const.mul continuous_id)).add
      (continuous_const.mul (continuous_id.rpow_const fun x ↦ Or.inr (by linarith))))
    |>.continuousOn

private lemma bynum_large_r_ge {q : ℝ} (hq : 2 ≤ q) {r : ℝ} (hr : 2 ≤ r) :
    1 - q * r + bynumConst q * r ^ q ≤ (r - 1) ^ q := by
  have hq1 : 1 < q := by linarith
  have hH_mono : MonotoneOn (bynumH q) (Ici 2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 2) (continuousOn_bynumH hq1) ?_ ?_
    · intro x hx
      rw [interior_Ici] at hx
      exact (hasDerivAt_bynumH (le_of_lt hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici, mem_Ioi] at hx
      rw [(hasDerivAt_bynumH (le_of_lt hx)).deriv]
      have hx_pos : 0 < x := by linarith
      have hpow1 : (x / 2) ^ (q - 2) ≤ (x - 1) ^ (q - 2) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (sub_nonneg.mpr hq)
      have hpow2 : (x / 2) ^ (q - 2) = (2 ^ (q - 2))⁻¹ * x ^ (q - 2) := by
        rw [div_eq_inv_mul, Real.mul_rpow (by positivity) hx_pos.le, Real.inv_rpow zero_le_two]
      have hconst_le : bynumConst q ≤ (2 ^ (q - 2))⁻¹ := by
        dsimp [bynumConst]
        apply inv_anti₀ (Real.rpow_pos_of_pos zero_lt_two _)
        have h2pow : (2 : ℝ) ^ (q - 1) = 2 * (2 : ℝ) ^ (q - 2) := by
          conv_lhs => rw [show q - 1 = 1 + (q - 2) by ring, Real.rpow_add two_pos, Real.rpow_one]
        have h2ge : (1 : ℝ) ≤ 2 ^ (q - 2) := by
          simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (sub_nonneg.mpr hq)
        linarith
      have hterm : bynumConst q * x ^ (q - 2) ≤ (x - 1) ^ (q - 2) := by
        calc bynumConst q * x ^ (q - 2) ≤ (2 ^ (q - 2))⁻¹ * x ^ (q - 2) := by gcongr
          _ = (x / 2) ^ (q - 2) := hpow2.symm
          _ ≤ (x - 1) ^ (q - 2) := hpow1
      exact mul_nonneg (by linarith) (sub_nonneg.mpr hterm)
  have hH2 : 0 ≤ bynumH q 2 := by
    dsimp [bynumH, bynumConst]
    norm_num
    have hpos : 0 < (2 : ℝ) ^ (q - 1) - 1 := by
      have h1 : (1 : ℝ) < 2 ^ (q - 1) := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (sub_pos.mpr hq1)
      linarith
    have h2ge : (2 : ℝ) ≤ 2 ^ (q - 1) := by
      simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : 1 ≤ q - 1)
    rw [← sub_nonneg]
    have hsub : 2 - (2 ^ (q - 1) - 1)⁻¹ * (2 : ℝ) ^ (q - 1) =
        ((2 : ℝ) ^ (q - 1) - 2) / ((2 : ℝ) ^ (q - 1) - 1) := by
      field_simp [hpos.ne']; ring
    rw [hsub]
    exact div_nonneg (by linarith) hpos.le
  have hG_mono : MonotoneOn (bynumG q) (Ici 2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 2) (continuousOn_bynumG hq1) ?_ ?_
    · intro x hx
      rw [interior_Ici] at hx
      exact (hasDerivAt_bynumG (le_of_lt hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hasDerivAt_bynumG (le_of_lt hx)).deriv]
      exact mul_nonneg (by linarith) (hH2.trans (hH_mono (by simp) (le_of_lt hx) (le_of_lt hx)))
  have hG2 : 0 ≤ bynumG q 2 := by
    dsimp [bynumG]; norm_num; linarith [bynum_half_rpow_two_ge hq]
  have hGr := hG2.trans (hG_mono (by simp) hr hr)
  dsimp [bynumG] at hGr
  linarith

private lemma bynum_large_r_le {q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2) {r : ℝ} (hr : 2 ≤ r) :
    (r - 1) ^ q ≤ 1 - q * r + bynumConst q * r ^ q := by
  have hq0 : 0 < q := by linarith
  have hH_anti : AntitoneOn (bynumH q) (Ici 2) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 2) (continuousOn_bynumH hq1) ?_ ?_
    · intro x hx
      rw [interior_Ici] at hx
      exact (hasDerivAt_bynumH (le_of_lt hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici, mem_Ioi] at hx
      rw [(hasDerivAt_bynumH (le_of_lt hx)).deriv]
      have hx_pos : 0 < x := by linarith
      have hpow1 : (x - 1) ^ (q - 2) ≤ (x / 2) ^ (q - 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (sub_nonpos.mpr hq2)
      have hpow2 : (x / 2) ^ (q - 2) = (2 ^ (q - 2))⁻¹ * x ^ (q - 2) := by
        rw [div_eq_inv_mul, Real.mul_rpow (by positivity) hx_pos.le, Real.inv_rpow zero_le_two]
      have hconst_ge : (2 ^ (q - 2))⁻¹ ≤ bynumConst q := by
        dsimp [bynumConst]
        apply inv_anti₀ (by
          have h1 : (1 : ℝ) < 2 ^ (q - 1) := by
            simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (sub_pos.mpr hq1)
          linarith)
        have h2pow : (2 : ℝ) ^ (q - 1) = 2 * (2 : ℝ) ^ (q - 2) := by
          conv_lhs => rw [show q - 1 = 1 + (q - 2) by ring, Real.rpow_add two_pos, Real.rpow_one]
        have h2le : (2 : ℝ) ^ (q - 2) ≤ 1 := by
          simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (sub_nonpos.mpr hq2)
        linarith
      have hterm : (x - 1) ^ (q - 2) ≤ bynumConst q * x ^ (q - 2) := by
        calc (x - 1) ^ (q - 2) ≤ (x / 2) ^ (q - 2) := hpow1
          _ = (2 ^ (q - 2))⁻¹ * x ^ (q - 2) := hpow2
          _ ≤ bynumConst q * x ^ (q - 2) := by gcongr
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hterm)
  have hH2 : bynumH q 2 ≤ 0 := by
    dsimp [bynumH, bynumConst]
    norm_num
    have hpos : 0 < (2 : ℝ) ^ (q - 1) - 1 := by
      have h1 : (1 : ℝ) < 2 ^ (q - 1) := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (sub_pos.mpr hq1)
      linarith
    have h2le : (2 : ℝ) ^ (q - 1) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : q - 1 ≤ 1)
    rw [← sub_nonpos]
    have hsub : 2 - (2 ^ (q - 1) - 1)⁻¹ * (2 : ℝ) ^ (q - 1) =
        ((2 : ℝ) ^ (q - 1) - 2) / ((2 : ℝ) ^ (q - 1) - 1) := by
      field_simp [hpos.ne']; ring
    rw [hsub]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
  have hG_anti : AntitoneOn (bynumG q) (Ici 2) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 2) (continuousOn_bynumG hq1) ?_ ?_
    · intro x hx
      rw [interior_Ici] at hx
      exact (hasDerivAt_bynumG (le_of_lt hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hasDerivAt_bynumG (le_of_lt hx)).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos hq0.le
        ((hH_anti (by simp) (le_of_lt hx) (le_of_lt hx)).trans hH2)
  have hG2 : bynumG q 2 ≤ 0 := by
    dsimp [bynumG]; norm_num; linarith [bynum_half_rpow_two_le hq1 hq2]
  have hGr := (hG_anti (by simp) hr hr).trans hG2
  dsimp [bynumG] at hGr
  linarith

private lemma bynum_polar_decomp {q : ℝ} (_hq0 : 0 < q) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ r u : ℝ, 0 < r ∧ -1 ≤ u ∧ 0 ≤ 1 + 2 * r * u + r ^ 2 ∧
      ‖a + b‖ ^ q = ‖a‖ ^ q * (1 + 2 * r * u + r ^ 2) ^ (q / 2) ∧
      ‖a‖ ^ q + q * Complex.re (extremalKernel q a * b) + bynumConst q * ‖b‖ ^ q =
        ‖a‖ ^ q * (1 + q * (r * u) + bynumConst q * r ^ q) := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hre_ge : -(‖a‖ * ‖b‖) ≤ Complex.re (star a * b) := by
    calc -(‖a‖ * ‖b‖) = -(‖star a‖ * ‖b‖) := by rw [norm_star]
      _ = -‖star a * b‖ := by rw [norm_mul]
      _ ≤ -|Complex.re (star a * b)| := neg_le_neg (Complex.abs_re_le_norm _)
      _ ≤ Complex.re (star a * b) := neg_abs_le _
  set r : ℝ := ‖b‖ / ‖a‖
  set u : ℝ := Complex.re (star a * b) / (‖a‖ * ‖b‖)
  have hr_pos : 0 < r := div_pos hb_pos ha_pos
  have hu_ge : -1 ≤ u := by
    dsimp [u]
    rw [le_div_iff₀ (mul_pos ha_pos hb_pos), neg_one_mul]
    exact hre_ge
  have h2ru : -2 * r ≤ 2 * r * u := by
    have := mul_le_mul_of_nonneg_left hu_ge (by positivity : 0 ≤ 2 * r)
    linarith
  have hbase_nn : 0 ≤ 1 + 2 * r * u + r ^ 2 := by nlinarith [sq_nonneg (r - 1)]
  refine ⟨r, u, hr_pos, hu_ge, hbase_nn, ?_, ?_⟩
  · have hnorm_ab : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 * (1 + 2 * r * u + r ^ 2) := by
      have hconj_re : Complex.re (a * star b) = Complex.re (star a * b) := by
        have hst : starRingEnd ℂ (star a * b) = a * star b := by
          simp only [Complex.star_def, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
            mul_comm]
        rw [← hst, Complex.conj_re]
      have hsq : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * Complex.re (star a * b) + ‖b‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
          Complex.normSq_eq_norm_sq, ← Complex.star_def, hconj_re]
        ring
      have hu_mul : Complex.re (star a * b) = u * (‖a‖ * ‖b‖) :=
        (div_mul_cancel₀ _ (mul_pos ha_pos hb_pos).ne').symm
      rw [hsq, hu_mul]
      dsimp [r]
      field_simp [ha_pos.ne']
    calc ‖a + b‖ ^ q = (‖a + b‖ ^ 2) ^ (q / 2) := by
          rw [← Real.rpow_natCast ‖a + b‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat,
            mul_div_cancel₀ q two_ne_zero]
      _ = (‖a‖ ^ 2 * (1 + 2 * r * u + r ^ 2)) ^ (q / 2) := by rw [hnorm_ab]
      _ = (‖a‖ ^ 2) ^ (q / 2) * (1 + 2 * r * u + r ^ 2) ^ (q / 2) :=
          Real.mul_rpow (sq_nonneg _) hbase_nn
      _ = ‖a‖ ^ q * (1 + 2 * r * u + r ^ 2) ^ (q / 2) := by
          rw [← Real.rpow_natCast ‖a‖ 2, ← Real.rpow_mul ha_pos.le, Nat.cast_ofNat,
            mul_div_cancel₀ q two_ne_zero]
  · have hre_ker : Complex.re (extremalKernel q a * b) = ‖a‖ ^ q * (r * u) := by
      have hu_mul : Complex.re ((starRingEnd ℂ) a * b) = u * (‖a‖ * ‖b‖) :=
        (div_mul_cancel₀ _ (mul_pos ha_pos hb_pos).ne').symm
      dsimp [extremalKernel]
      rw [mul_assoc, Complex.re_ofReal_mul, hu_mul]
      have hpow : ‖a‖ ^ (q - 2) * ‖a‖ ^ 2 = ‖a‖ ^ q := by
        rw [← Real.rpow_natCast ‖a‖ 2, ← Real.rpow_add ha_pos, Nat.cast_ofNat, sub_add_cancel]
      calc ‖a‖ ^ (q - 2) * (u * (‖a‖ * ‖b‖))
          = (‖a‖ ^ (q - 2) * ‖a‖ ^ 2) * (r * u) := by
            dsimp [r]; field_simp [ha_pos.ne']
        _ = ‖a‖ ^ q * (r * u) := by rw [hpow]
    have hb_eq : ‖b‖ ^ q = ‖a‖ ^ q * r ^ q := by
      dsimp [r]
      rw [Real.div_rpow hb_pos.le ha_pos.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos ha_pos q).ne']
    rw [hre_ker, hb_eq]; ring

private lemma pointwise_bynum_ge {q : ℝ} (hq : 2 ≤ q) (a b : ℂ) :
    ‖a‖ ^ q + q * Complex.re (extremalKernel q a * b) + bynumConst q * ‖b‖ ^ q ≤
      ‖a + b‖ ^ q := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 < q := by linarith
  rcases eq_or_ne b 0 with rfl | hb
  · simp [extremalKernel, Real.zero_rpow hq0.ne']
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [extremalKernel_zero, zero_mul, Complex.zero_re, mul_zero, add_zero, zero_add,
      _root_.norm_zero, Real.zero_rpow hq0.ne']
    have hC1 : bynumConst q ≤ 1 := by
      dsimp [bynumConst]
      apply inv_le_one_of_one_le₀
      have h2 : (2 : ℝ) ≤ 2 ^ (q - 1) := by
        simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : 1 ≤ q - 1)
      linarith
    exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg b) q) hC1
  obtain ⟨r, u, hr_pos, hu_ge, hbase_nn, hrhs_eq, hlhs_eq⟩ := bynum_polar_decomp hq0 ha hb
  have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ (q / 2)) :=
    convexOn_rpow (by linarith : 1 ≤ q / 2)
  have h1d : 1 + q * (r * u) + bynumConst q * r ^ q ≤ (1 + 2 * r * u + r ^ 2) ^ (q / 2) := by
    rcases le_or_gt r 2 with hr2 | hr2
    · have ht_deriv : HasDerivAt (fun t : ℝ ↦ t ^ (q / 2)) (q / 2) 1 := by
        simpa using Real.hasDerivAt_rpow_const (p := q / 2) (Or.inl one_ne_zero)
      have htan' : 1 + (q / 2) * ((1 + 2 * r * u + r ^ 2) - 1) ≤
          (1 + 2 * r * u + r ^ 2) ^ (q / 2) := by
        rcases lt_trichotomy (1 + 2 * r * u + r ^ 2) 1 with hlt | heq | hgt
        · have hsl := hconv.slope_le_of_hasDerivAt hbase_nn (by norm_num) hlt ht_deriv
          rw [slope_def_field, Real.one_rpow, div_le_iff₀ (by linarith)] at hsl
          linarith
        · rw [heq]; norm_num
        · have hsl := hconv.le_slope_of_hasDerivAt (by norm_num) hbase_nn hgt ht_deriv
          rw [slope_def_field, Real.one_rpow, le_div_iff₀ (by linarith)] at hsl
          linarith
      have hr_bound : bynumConst q * r ^ q ≤ (q / 2) * r ^ 2 := by
        have hstep : bynumConst q * r ^ (q - 2) ≤ q / 2 := by
          calc bynumConst q * r ^ (q - 2) ≤ bynumConst q * 2 ^ (q - 2) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow hr_pos.le hr2 (sub_nonneg.mpr hq)) (bynumConst_pos hq1).le
            _ = (bynumConst q * 2 ^ q) / 4 := by
                have h2q : (2 : ℝ) ^ q = 4 * (2 : ℝ) ^ (q - 2) := by
                  conv_lhs => rw [show q = 2 + (q - 2) by ring, Real.rpow_add two_pos]
                  norm_num
                rw [h2q]; ring
            _ ≤ (q * 2) / 4 := by linarith [bynum_half_rpow_two_ge hq]
            _ = q / 2 := by ring
        calc bynumConst q * r ^ q = (bynumConst q * r ^ (q - 2)) * r ^ 2 := by
              rw [mul_assoc, ← Real.rpow_natCast r 2, ← Real.rpow_add hr_pos, Nat.cast_ofNat,
                sub_add_cancel]
          _ ≤ (q / 2) * r ^ 2 := by gcongr
      linarith
    · set t0 : ℝ := (r - 1) ^ 2
      have ht0_gt1 : 1 < t0 := by dsimp [t0]; nlinarith
      have ht_deriv : HasDerivAt (fun t : ℝ ↦ t ^ (q / 2)) ((q / 2) * t0 ^ (q / 2 - 1)) t0 :=
        Real.hasDerivAt_rpow_const (Or.inl (by positivity))
      have ht_ge_t0 : t0 ≤ 1 + 2 * r * u + r ^ 2 := by dsimp [t0]; nlinarith
      have htan' : t0 ^ (q / 2) + ((q / 2) * t0 ^ (q / 2 - 1)) * ((1 + 2 * r * u + r ^ 2) - t0) ≤
          (1 + 2 * r * u + r ^ 2) ^ (q / 2) := by
        rcases eq_or_lt_of_le ht_ge_t0 with heq | hgt
        · rw [← heq]; ring_nf; exact le_rfl
        · have hsl := hconv.le_slope_of_hasDerivAt (sq_nonneg (r - 1)) hbase_nn hgt ht_deriv
          rw [slope_def_field, le_div_iff₀ (by linarith)] at hsl
          linarith
      have ht0_rpow : t0 ^ (q / 2) = (r - 1) ^ q := by
        dsimp [t0]
        rw [← Real.rpow_natCast (r - 1) 2, ← Real.rpow_mul (by linarith), Nat.cast_ofNat,
          mul_div_cancel₀ q two_ne_zero]
      have ht0_deriv_ge : q / 2 ≤ (q / 2) * t0 ^ (q / 2 - 1) := by
        have h1 : (1 : ℝ) ≤ t0 ^ (q / 2 - 1) := Real.one_le_rpow ht0_gt1.le (by linarith)
        nlinarith
      have hdiff_eq : (1 + 2 * r * u + r ^ 2) - t0 = 2 * r * (u + 1) := by dsimp [t0]; ring
      have hru_nn : 0 ≤ 2 * r * (u + 1) :=
        mul_nonneg (mul_nonneg zero_le_two hr_pos.le) (by linarith)
      calc 1 + q * (r * u) + bynumConst q * r ^ q
          = (1 - q * r + bynumConst q * r ^ q) + q * r * (u + 1) := by ring
        _ ≤ (r - 1) ^ q + (q / 2) * (2 * r * (u + 1)) := by
            linarith [bynum_large_r_ge hq hr2.le]
        _ ≤ t0 ^ (q / 2) + ((q / 2) * t0 ^ (q / 2 - 1)) * ((1 + 2 * r * u + r ^ 2) - t0) := by
            rw [ht0_rpow, hdiff_eq]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ht0_deriv_ge hru_nn)
        _ ≤ (1 + 2 * r * u + r ^ 2) ^ (q / 2) := htan'
  rw [hlhs_eq, hrhs_eq]
  exact mul_le_mul_of_nonneg_left h1d (Real.rpow_nonneg (norm_nonneg a) q)

private lemma pointwise_bynum_le {q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2) (a b : ℂ) :
    ‖a + b‖ ^ q ≤
      ‖a‖ ^ q + q * Complex.re (extremalKernel q a * b) + bynumConst q * ‖b‖ ^ q := by
  have hq0 : 0 < q := by linarith
  rcases eq_or_ne b 0 with rfl | hb
  · simp [extremalKernel, Real.zero_rpow hq0.ne']
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [extremalKernel_zero, zero_mul, Complex.zero_re, mul_zero, add_zero, zero_add,
      _root_.norm_zero, Real.zero_rpow hq0.ne']
    have hC1 : 1 ≤ bynumConst q := by
      dsimp [bynumConst]
      have hpos : 0 < (2 : ℝ) ^ (q - 1) - 1 := by
        have h1 : (1 : ℝ) < 2 ^ (q - 1) := by
          simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (sub_pos.mpr hq1)
        linarith
      apply one_le_inv₀ hpos |>.mpr
      have h2 : (2 : ℝ) ^ (q - 1) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : q - 1 ≤ 1)
      linarith
    exact le_mul_of_one_le_left (Real.rpow_nonneg (norm_nonneg b) q) hC1
  obtain ⟨r, u, hr_pos, hu_ge, hbase_nn, hlhs_eq, hrhs_eq⟩ := bynum_polar_decomp hq0 ha hb
  have hconc : ConcaveOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ (q / 2)) :=
    Real.concaveOn_rpow (by positivity) (by linarith : q / 2 ≤ 1)
  have h1d : (1 + 2 * r * u + r ^ 2) ^ (q / 2) ≤ 1 + q * (r * u) + bynumConst q * r ^ q := by
    rcases le_or_gt r 2 with hr2 | hr2
    · have ht_deriv : HasDerivAt (fun t : ℝ ↦ t ^ (q / 2)) (q / 2) 1 := by
        simpa using Real.hasDerivAt_rpow_const (p := q / 2) (Or.inl one_ne_zero)
      have htan' : (1 + 2 * r * u + r ^ 2) ^ (q / 2) ≤
          1 + (q / 2) * ((1 + 2 * r * u + r ^ 2) - 1) := by
        rcases lt_trichotomy (1 + 2 * r * u + r ^ 2) 1 with hlt | heq | hgt
        · have hsl := hconc.le_slope_of_hasDerivAt hbase_nn (by norm_num) hlt ht_deriv
          rw [slope_def_field, Real.one_rpow, le_div_iff₀ (by linarith)] at hsl
          linarith
        · rw [heq]; norm_num
        · have hsl := hconc.slope_le_of_hasDerivAt (by norm_num) hbase_nn hgt ht_deriv
          rw [slope_def_field, Real.one_rpow, div_le_iff₀ (by linarith)] at hsl
          linarith
      have hr_bound : (q / 2) * r ^ 2 ≤ bynumConst q * r ^ q := by
        have hstep : q / 2 ≤ bynumConst q * r ^ (q - 2) := by
          calc q / 2 = (q * 2) / 4 := by ring
            _ ≤ (bynumConst q * 2 ^ q) / 4 := by linarith [bynum_half_rpow_two_le hq1 hq2]
            _ = bynumConst q * 2 ^ (q - 2) := by
                have h2q : (2 : ℝ) ^ q = 4 * (2 : ℝ) ^ (q - 2) := by
                  conv_lhs => rw [show q = 2 + (q - 2) by ring, Real.rpow_add two_pos]
                  norm_num
                rw [h2q]; ring
            _ ≤ bynumConst q * r ^ (q - 2) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_nonpos hr_pos hr2 (sub_nonpos.mpr hq2))
                  (bynumConst_pos hq1).le
        calc (q / 2) * r ^ 2 ≤ (bynumConst q * r ^ (q - 2)) * r ^ 2 := by gcongr
          _ = bynumConst q * r ^ q := by
              rw [mul_assoc, ← Real.rpow_natCast r 2, ← Real.rpow_add hr_pos, Nat.cast_ofNat,
                sub_add_cancel]
      linarith
    · set t0 : ℝ := (r - 1) ^ 2
      have ht0_gt1 : 1 < t0 := by dsimp [t0]; nlinarith
      have ht_deriv : HasDerivAt (fun t : ℝ ↦ t ^ (q / 2)) ((q / 2) * t0 ^ (q / 2 - 1)) t0 :=
        Real.hasDerivAt_rpow_const (Or.inl (by positivity))
      have ht_ge_t0 : t0 ≤ 1 + 2 * r * u + r ^ 2 := by dsimp [t0]; nlinarith
      have htan' : (1 + 2 * r * u + r ^ 2) ^ (q / 2) ≤
          t0 ^ (q / 2) + ((q / 2) * t0 ^ (q / 2 - 1)) * ((1 + 2 * r * u + r ^ 2) - t0) := by
        rcases eq_or_lt_of_le ht_ge_t0 with heq | hgt
        · rw [← heq]; ring_nf; exact le_rfl
        · have hsl := hconc.slope_le_of_hasDerivAt (sq_nonneg (r - 1)) hbase_nn hgt ht_deriv
          rw [slope_def_field, div_le_iff₀ (by linarith)] at hsl
          linarith
      have ht0_rpow : t0 ^ (q / 2) = (r - 1) ^ q := by
        dsimp [t0]
        rw [← Real.rpow_natCast (r - 1) 2, ← Real.rpow_mul (by linarith), Nat.cast_ofNat,
          mul_div_cancel₀ q two_ne_zero]
      have ht0_deriv_le : (q / 2) * t0 ^ (q / 2 - 1) ≤ q / 2 := by
        have h1 : t0 ^ (q / 2 - 1) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos ht0_gt1.le (by linarith)
        nlinarith
      have hdiff_eq : (1 + 2 * r * u + r ^ 2) - t0 = 2 * r * (u + 1) := by dsimp [t0]; ring
      have hru_nn : 0 ≤ 2 * r * (u + 1) :=
        mul_nonneg (mul_nonneg zero_le_two hr_pos.le) (by linarith)
      calc (1 + 2 * r * u + r ^ 2) ^ (q / 2)
          ≤ t0 ^ (q / 2) + ((q / 2) * t0 ^ (q / 2 - 1)) * ((1 + 2 * r * u + r ^ 2) - t0) := htan'
        _ ≤ (r - 1) ^ q + (q / 2) * (2 * r * (u + 1)) := by
            rw [ht0_rpow, hdiff_eq]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ht0_deriv_le hru_nn)
        _ ≤ (1 - q * r + bynumConst q * r ^ q) + q * r * (u + 1) := by
            linarith [bynum_large_r_le hq1 hq2 hr2.le]
        _ = 1 + q * (r * u) + bynumConst q * r ^ q := by ring
  rw [hlhs_eq, hrhs_eq]
  exact mul_le_mul_of_nonneg_left h1d (Real.rpow_nonneg (norm_nonneg a) q)

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}

/-- **Upper $p$-power Pythagorean inequality in `Lp ℂ p μ` (`1 < p ≤ 2`)**: if
`IsBirkhoffOrthogonal ℂ f g`, then `‖f + g‖ ^ p ≤ ‖f‖ ^ p + (2 ^ (p - 1) - 1)⁻¹ * ‖g‖ ^ p`. -/
theorem norm_add_rpow_le_of_isBirkhoffOrthogonal [Fact (1 ≤ p)] (hp1 : 1 < p) (hp2 : p ≤ 2)
    {f g : Lp ℂ p μ} (h : NormedSpace.IsBirkhoffOrthogonal ℂ f g) :
    ‖f + g‖ ^ p.toReal ≤
      ‖f‖ ^ p.toReal + (2 ^ (p.toReal - 1) - 1)⁻¹ * ‖g‖ ^ p.toReal := by
  have hp_top : p ≠ ∞ := (hp2.trans_lt ENNReal.coe_lt_top).ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hq2 : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono ENNReal.coe_lt_top.ne hp2
  have hortho := (isBirkhoffOrthogonal_iff_integral_eq_zero hp1 hp_top f g).mp h
  have hint_fg := (Lp.memLp (f + g)).integrable_norm_rpow hp0 hp_top
  have hint_f := (Lp.memLp f).integrable_norm_rpow hp0 hp_top
  have hint_g := (Lp.memLp g).integrable_norm_rpow hp0 hp_top
  have hint_re : Integrable (fun x ↦ Complex.re (extremalKernel p.toReal (f x) * g x)) μ :=
    Complex.reCLM.integrable_comp (integrable_extremalKernel_mul hp1 hp_top (f := f) (g := g))
  have hint12 : Integrable (fun x ↦
      ‖f x‖ ^ p.toReal + p.toReal * Complex.re (extremalKernel p.toReal (f x) * g x)) μ :=
    hint_f.add (hint_re.const_mul p.toReal)
  have hrhs_int : Integrable (fun x ↦
      ‖f x‖ ^ p.toReal + p.toReal * Complex.re (extremalKernel p.toReal (f x) * g x) +
        bynumConst p.toReal * ‖g x‖ ^ p.toReal) μ :=
    hint12.add (hint_g.const_mul _)
  rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (f + g),
    ← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top f,
    ← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top g]
  have hle : ∫ x, ‖(f + g) x‖ ^ p.toReal ∂μ ≤
      ∫ x, (‖f x‖ ^ p.toReal + p.toReal * Complex.re (extremalKernel p.toReal (f x) * g x) +
        bynumConst p.toReal * ‖g x‖ ^ p.toReal) ∂μ := by
    refine integral_mono_ae hint_fg hrhs_int ?_
    filter_upwards [Lp.coeFn_add f g] with x hx
    rw [hx, Pi.add_apply]
    exact pointwise_bynum_le hq1 hq2 (f x) (g x)
  rw [integral_add hint12 (hint_g.const_mul _),
    integral_add hint_f (hint_re.const_mul p.toReal), integral_const_mul, integral_const_mul]
    at hle
  have hker_zero : ∫ x, Complex.re (extremalKernel p.toReal (f x) * g x) ∂μ = 0 := by
    have hcomm : ∫ x, Complex.re (extremalKernel p.toReal (f x) * g x) ∂μ =
        Complex.re (∫ x, extremalKernel p.toReal (f x) * g x ∂μ) :=
      Complex.reCLM.integral_comp_comm (integrable_extremalKernel_mul hp1 hp_top (f := f) (g := g))
    rw [hcomm]
    change Complex.re (∫ x, ((‖f x‖ ^ (p.toReal - 2) : ℝ) : ℂ) * star (f x) * g x ∂μ) = 0
    rw [hortho, Complex.zero_re]
  rw [hker_zero, mul_zero, add_zero] at hle
  exact hle

/-- **Lower $p$-power Pythagorean inequality in `Lp ℂ p μ` (`2 ≤ p < ∞`)**: if
`IsBirkhoffOrthogonal ℂ f g`, then `‖f‖ ^ p + (2 ^ (p - 1) - 1)⁻¹ * ‖g‖ ^ p ≤ ‖f + g‖ ^ p`. -/
theorem norm_add_rpow_ge_of_isBirkhoffOrthogonal [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hp_top : p ≠ ∞)
    {f g : Lp ℂ p μ} (h : NormedSpace.IsBirkhoffOrthogonal ℂ f g) :
    ‖f‖ ^ p.toReal + (2 ^ (p.toReal - 1) - 1)⁻¹ * ‖g‖ ^ p.toReal ≤
      ‖f + g‖ ^ p.toReal := by
  have hp1 : 1 < p := lt_of_lt_of_le (by norm_num) hp2
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq2 : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp2
  have hortho := (isBirkhoffOrthogonal_iff_integral_eq_zero hp1 hp_top f g).mp h
  have hint_fg := (Lp.memLp (f + g)).integrable_norm_rpow hp0 hp_top
  have hint_f := (Lp.memLp f).integrable_norm_rpow hp0 hp_top
  have hint_g := (Lp.memLp g).integrable_norm_rpow hp0 hp_top
  have hint_re : Integrable (fun x ↦ Complex.re (extremalKernel p.toReal (f x) * g x)) μ :=
    Complex.reCLM.integrable_comp (integrable_extremalKernel_mul hp1 hp_top (f := f) (g := g))
  have hint12 : Integrable (fun x ↦
      ‖f x‖ ^ p.toReal + p.toReal * Complex.re (extremalKernel p.toReal (f x) * g x)) μ :=
    hint_f.add (hint_re.const_mul p.toReal)
  have hlhs_int : Integrable (fun x ↦
      ‖f x‖ ^ p.toReal + p.toReal * Complex.re (extremalKernel p.toReal (f x) * g x) +
        bynumConst p.toReal * ‖g x‖ ^ p.toReal) μ :=
    hint12.add (hint_g.const_mul _)
  rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (f + g),
    ← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top f,
    ← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top g]
  have hge : ∫ x, (‖f x‖ ^ p.toReal + p.toReal * Complex.re (extremalKernel p.toReal (f x) * g x) +
        bynumConst p.toReal * ‖g x‖ ^ p.toReal) ∂μ ≤
      ∫ x, ‖(f + g) x‖ ^ p.toReal ∂μ := by
    refine integral_mono_ae hlhs_int hint_fg ?_
    filter_upwards [Lp.coeFn_add f g] with x hx
    rw [hx, Pi.add_apply]
    exact pointwise_bynum_ge hq2 (f x) (g x)
  rw [integral_add hint12 (hint_g.const_mul _),
    integral_add hint_f (hint_re.const_mul p.toReal), integral_const_mul, integral_const_mul]
    at hge
  have hker_zero : ∫ x, Complex.re (extremalKernel p.toReal (f x) * g x) ∂μ = 0 := by
    have hcomm : ∫ x, Complex.re (extremalKernel p.toReal (f x) * g x) ∂μ =
        Complex.re (∫ x, extremalKernel p.toReal (f x) * g x ∂μ) :=
      Complex.reCLM.integral_comp_comm (integrable_extremalKernel_mul hp1 hp_top (f := f) (g := g))
    rw [hcomm]
    change Complex.re (∫ x, ((‖f x‖ ^ (p.toReal - 2) : ℝ) : ℂ) * star (f x) * g x ∂μ) = 0
    rw [hortho, Complex.zero_re]
  rw [hker_zero, mul_zero, add_zero] at hge
  exact hge

end RpowPythagorean

/-! ### Section 4: Finite-Dimensional Orthogonality Witness -/

section Witness

/-- On `Lp ℂ p Measure.count` over `Fin 2` (`1 < p < ∞`), the standard basis vectors `e₀` and `e₁`
are Birkhoff--James orthogonal. -/
theorem isBirkhoffOrthogonal_piLp_stdBasis {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    NormedSpace.IsBirkhoffOrthogonal ℂ
      (MemLp.toLp (p := p) (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else 0)
        (MemLp.of_bound (μ := (Measure.count : Measure (Fin 2)))
          (Measurable.of_discrete.aestronglyMeasurable) 1
          (Eventually.of_forall fun i ↦ by fin_cases i <;> simp)))
      (MemLp.toLp (p := p) (fun i : Fin 2 ↦ if i = 1 then (1 : ℂ) else 0)
        (MemLp.of_bound (μ := (Measure.count : Measure (Fin 2)))
          (Measurable.of_discrete.aestronglyMeasurable) 1
          (Eventually.of_forall fun i ↦ by fin_cases i <;> simp))) := by
  rw [isBirkhoffOrthogonal_iff_integral_eq_zero hp1 hp_top]
  let hf0 : MemLp (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else 0) p
      (Measure.count : Measure (Fin 2)) :=
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Eventually.of_forall fun i ↦ by fin_cases i <;> simp)
  let hf1 : MemLp (fun i : Fin 2 ↦ if i = 1 then (1 : ℂ) else 0) p
      (Measure.count : Measure (Fin 2)) :=
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Eventually.of_forall fun i ↦ by fin_cases i <;> simp)
  have hcongr : (fun x : Fin 2 ↦
      ((‖(hf0.toLp : Fin 2 → ℂ) x‖ ^ (p.toReal - 2) : ℝ) : ℂ) *
        star ((hf0.toLp : Fin 2 → ℂ) x) * (hf1.toLp : Fin 2 → ℂ) x) =ᵐ[Measure.count]
      fun _ ↦ (0 : ℂ) := by
    filter_upwards [hf0.coeFn_toLp, hf1.coeFn_toLp] with i h0 h1
    rw [h0, h1]
    fin_cases i <;> simp
  rw [integral_congr_ae hcongr, integral_zero]

end Witness

end MeasureTheory.Lp

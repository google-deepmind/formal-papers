/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.BabenkoBeckner.CentralLimit
public import PaperLib.Analysis.Fourier.HausdorffYoungLp

import PaperLib.Analysis.Fourier.BecknerHardy.Beckner
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sharp One-Dimensional Hausdorff–Young Inequality and Gaussian Extremizer

This module provides the one-dimensional `babenkoBecknerConst` and `gaussianPi` specializations of
the unified Beckner sharp Hausdorff–Young theory in
`PaperLib.Analysis.Fourier.BecknerHardy.BecknerHypercontractivity` and
`PaperLib.Analysis.Fourier.BecknerHardy.Beckner`:

1. **Self-dual Gaussian & Hermite–Gaussian Fourier transform**: `MeasureTheory.gaussianPi`
   $x \mapsto e^{-\pi x^2}$, `MeasureTheory.fourier_gaussianPi`, and the scaled Hermite–Gaussian
   identity `MeasureTheory.fourier_hermite_mul_gaussian` (derived from
   `MeasureTheory.fourier_normHermite_gaussian`).
2. **Main Babenko–Beckner theorems & exact operator norm**:
   `MeasureTheory.rpow_integral_norm_fourier_poly_mul_gaussian_le`,
   `MeasureTheory.norm_fourierTransformLp_real_le_babenkoBeckner`,
   `MeasureTheory.Integrable.rpow_integral_norm_fourier_le_babenkoBeckner`,
   `MeasureTheory.rpow_integral_norm_gaussianPi_eq`,
   `MeasureTheory.rpow_integral_norm_fourier_gaussianPi_eq`, and
   `MeasureTheory.opNorm_fourierTransformLp_real_eq_babenkoBeckner`.

## Main declarations

* `MeasureTheory.gaussianPi`, `MeasureTheory.fourier_gaussianPi`,
  `MeasureTheory.fourier_hermite_mul_gaussian`,
  `MeasureTheory.rpow_integral_norm_fourier_poly_mul_gaussian_le`.
* `MeasureTheory.norm_fourierTransformLp_real_le_babenkoBeckner`,
  `MeasureTheory.Integrable.rpow_integral_norm_fourier_le_babenkoBeckner`.
* `MeasureTheory.rpow_integral_norm_gaussianPi_eq`,
  `MeasureTheory.rpow_integral_norm_fourier_gaussianPi_eq`,
  `MeasureTheory.opNorm_fourierTransformLp_real_eq_babenkoBeckner`.

## References

* Iñaki Garrido, Filippo Persico, Denis Zelent, *A Note on the Norm of the Embedding of
  $\text{PW}^2$ into $\text{PW}^q$*, arXiv:2609.02541 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BigOperators FourierTransform

namespace MeasureTheory

/-! ### Exact Fourier Identification and One-Dimensional Sharp Bounds -/

section SharpHausdorffYoung

/-- The normalized self-dual Gaussian $x \mapsto e^{-\pi x^2}$ on $\mathbb{R}$. -/
@[expose] def gaussianPi (x : ℝ) : ℂ := Complex.exp (-(Real.pi * x ^ 2 : ℝ))

/-- Definitional unfolding of `MeasureTheory.gaussianPi`. -/
lemma gaussianPi_def (x : ℝ) : gaussianPi x = Complex.exp (-(Real.pi * x ^ 2 : ℝ)) := rfl

lemma gaussianPi_eq_ofReal (x : ℝ) : gaussianPi x = (Real.exp (-Real.pi * x ^ 2) : ℂ) := by
  rw [gaussianPi_def, Complex.ofReal_exp]; congr 1; push_cast; ring

private lemma gaussianPi_eq_cexp (u : ℝ) :
    gaussianPi u = Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2) := by
  rw [gaussianPi_def]; congr 1; push_cast; ring

@[fun_prop] lemma continuous_gaussianPi : Continuous gaussianPi := by unfold gaussianPi; fun_prop

@[simp, grind =] lemma fourier_gaussianPi : 𝓕 gaussianPi = gaussianPi := by
  have hg := fourier_gaussian_pi (b := (1 : ℂ)) zero_lt_one
  simp only [Complex.one_cpow, one_div, one_mul, mul_one, div_one] at hg
  rwa [show (fun x : ℝ ↦ Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)) = gaussianPi from
    funext fun x ↦ (gaussianPi_eq_cexp x).symm] at hg

private lemma integrable_eval_mul_gaussianPi (q : Polynomial ℂ) :
    Integrable (fun u : ℝ ↦ q.eval (u : ℂ) * gaussianPi u) volume := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    exact (hp.add hq).congr (ae_of_all _ fun u ↦ by simp [Polynomial.eval_add, add_mul])
  | monomial n a =>
    refine ((integrable_poly_mul_gaussian (Polynomial.X ^ n) 1).const_mul a).congr
      (ae_of_all _ fun u ↦ ?_)
    simp [Polynomial.eval_monomial, gaussianPi_eq_cexp, mul_assoc]

private lemma memLp_eval_mul_gaussianPi (q : Polynomial ℂ) (p : ℝ≥0∞) (hp : p ≠ 0) :
    MemLp (fun u : ℝ ↦ q.eval (u : ℂ) * gaussianPi u) p volume := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    exact (hp₁.add hp₂).ae_eq (ae_of_all _ fun u ↦ by simp [Polynomial.eval_add, add_mul])
  | monomial n a =>
    refine ((memLp_poly_mul_gaussian (Polynomial.X ^ n) 1 p hp).const_mul a).ae_eq
      (ae_of_all _ fun u ↦ ?_)
    simp [Polynomial.eval_monomial, gaussianPi_eq_cexp, mul_assoc]

/-- Exact Fourier transform of scaled Hermite–Gaussian functions: for $1 < p$,
$p' = p / (p - 1)$, and $m \in \mathbb{N}$,
$\mathcal{F}\bigl(He_m(\sqrt{2\pi p}\, u)\, e^{-\pi u^2}\bigr)(\xi) =
(-i\sqrt{p - 1})^m\, He_m(\sqrt{2\pi p'}\, \xi)\, e^{-\pi \xi^2}$. -/
theorem fourier_hermite_mul_gaussian {p : ℝ} (hp1 : 1 < p) (m : ℕ) (ξ : ℝ) :
    𝓕 (fun u : ℝ ↦ (((TauCeti.hermiteℝ m).eval (Real.sqrt (2 * Real.pi * p) * u) : ℝ) : ℂ) *
        gaussianPi u) ξ =
      (-Complex.I * (Real.sqrt (p - 1) : ℂ)) ^ m *
        (((TauCeti.hermiteℝ m).eval (Real.sqrt (2 * Real.pi * (p / (p - 1))) * ξ) : ℝ) : ℂ) *
        gaussianPi ξ := by
  have hpos : (Real.sqrt (m.factorial : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr m.factorial_pos)).ne'
  have hfun : (fun u : ℝ ↦
        (((TauCeti.hermiteℝ m).eval (Real.sqrt (2 * Real.pi * p) * u) : ℝ) : ℂ) *
          gaussianPi u) =
      (Real.sqrt (m.factorial : ℝ) : ℂ) •
        fun u : ℝ ↦ (ProbabilityTheory.normHermite m (Real.sqrt (2 * Real.pi * p) * u) : ℂ) *
          Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2) := by
    ext u
    rw [Pi.smul_apply, smul_eq_mul, ProbabilityTheory.normHermite_eq_eval_hermiteℝ,
      gaussianPi_eq_cexp]
    push_cast
    field_simp [hpos]
  rw [hfun, Real.fourier_const_smul, Pi.smul_apply, smul_eq_mul,
    fourier_normHermite_gaussian hp1 m ξ, ProbabilityTheory.normHermite_eq_eval_hermiteℝ,
    gaussianPi_eq_cexp]
  push_cast
  field_simp [hpos]

private lemma conjExponent_data {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    p.conjExponent ≠ 0 ∧ p.conjExponent ≠ ∞ ∧
      p.conjExponent.toReal = p.toReal / (p.toReal - 1) := by
  have hpq : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent hp.out
  have hp_real_gt1 : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hp_top hp1
  exact ⟨ENNReal.HolderConjugate.ne_zero p.conjExponent p,
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt p.conjExponent p).mpr hp1).ne,
    (Real.holderConjugate_iff_eq_conjExponent hp_real_gt1).mp (hpq.toReal hp_real_gt1)⟩

private lemma lp_norm_eq_rpow_integral {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq0 : q ≠ 0) (hq_top : q ≠ ∞)
    (u : Lp ℂ q (volume : Measure ℝ)) {g : ℝ → ℂ} (hgu : (u : ℝ → ℂ) =ᵐ[volume] g) :
    ‖u‖ = (∫ x : ℝ, ‖g x‖ ^ q.toReal) ^ (1 / q.toReal) := by
  have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hpow := Lp.integral_norm_rpow_eq_norm_rpow hq0 hq_top u
  rw [integral_congr_ae (hgu.mono fun x hx ↦ by rw [hx])] at hpow
  have hrp := congrArg (fun x : ℝ ↦ x ^ (1 / q.toReal)) hpow
  rw [← Real.rpow_mul (norm_nonneg u), mul_one_div_cancel hqr.ne', Real.rpow_one] at hrp
  exact hrp.symm

/-- **Beckner's Sharp One-Dimensional Hausdorff–Young Inequality on `L^p(ℝ)`**: for every
$1 \le p \le 2$ and $f \in L^p(\mathbb{R}, \mathbb{C})$,
$\|\mathcal{F} f\|_{L^{p'}(\mathbb{R})} \le A_p \|f\|_{L^p(\mathbb{R})}$. -/
theorem norm_fourierTransformLp_real_le_babenkoBeckner {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (hp₂ : p ≤ 2) (f : Lp ℂ p (volume : Measure ℝ)) :
    ‖fourierTransformLp ℝ p hp₂ f‖ ≤ babenkoBecknerConst p.toReal * ‖f‖ := by
  refine (ContinuousLinearMap.le_opNorm _ f).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))
  simpa only [Module.finrank_self, pow_one, becknerConst_eq_babenkoBecknerConst] using
    norm_fourierTransformLp_le_beckner (E := ℝ) hp₂

/-- **Beckner's Sharp One-Dimensional Hausdorff–Young Inequality on `L¹(ℝ) ∩ L^p(ℝ)`**:
for $1 < p \le 2$ and $f \in L^1(\mathbb{R}) \cap L^p(\mathbb{R})$,
$\bigl(\int \|\mathcal{F} f(\xi)\|^{p'}\,d\xi\bigr)^{1/p'} \le
A_p \bigl(\int \|f(x)\|^p\,dx\bigr)^{1/p}$ where $p' = p / (p - 1)$. -/
theorem Integrable.rpow_integral_norm_fourier_le_babenkoBeckner
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) {f : ℝ → ℂ} (hf₁ : Integrable f volume)
    (hfp : MemLp f (ENNReal.ofReal p) volume) :
    (∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) ≤
      babenkoBecknerConst p * (∫ x : ℝ, ‖f x‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set pe : ℝ≥0∞ := ENNReal.ofReal p
  have : Fact (1 ≤ pe) := ⟨ENNReal.one_le_ofReal.mpr hp1.le⟩
  have hpe_gt1 : 1 < pe := by
    simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff hp0).mpr hp1
  have hpe2 : pe ≤ 2 := ENNReal.ofReal_le_ofNat.mpr hp2
  obtain ⟨hq_pos, hq_top, hq_real⟩ := conjExponent_data hpe_gt1 ENNReal.ofReal_ne_top
  have : Fact (1 ≤ pe.conjExponent) := ⟨ENNReal.HolderConjugate.one_le pe.conjExponent pe⟩
  have hbound := norm_fourierTransformLp_real_le_babenkoBeckner hpe2 (hfp.toLp f)
  rwa [lp_norm_eq_rpow_integral hq_pos hq_top _ (fourierTransformLp_eq_fourier_ae hpe2 hf₁ hfp),
    lp_norm_eq_rpow_integral (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top _ hfp.coeFn_toLp, hq_real, ENNReal.toReal_ofReal hp0.le] at hbound

/-- Sharp Babenko–Beckner inequality on polynomial–Gaussian test functions `Q(u) e^{-π u²}`
for `1 < p ≤ 2`. -/
theorem rpow_integral_norm_fourier_poly_mul_gaussian_le {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (Q : Polynomial ℂ) :
    (∫ ξ : ℝ, ‖𝓕 (fun u : ℝ ↦ Q.eval (u : ℂ) * gaussianPi u) ξ‖ ^ (p / (p - 1))) ^
        (1 / (p / (p - 1))) ≤
      babenkoBecknerConst p * (∫ u : ℝ, ‖Q.eval (u : ℂ) * gaussianPi u‖ ^ p) ^ (1 / p) :=
  (integrable_eval_mul_gaussianPi Q).rpow_integral_norm_fourier_le_babenkoBeckner hp1 hp2
    (memLp_eval_mul_gaussianPi Q _ (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp1)).ne')

/-- Exact $L^r(\mathbb{R})$ norm of `gaussianPi` for $r > 0$:
$\bigl(\int \|e^{-\pi x^2}\|^r\,dx\bigr)^{1/r} = r^{-1/(2r)}$. -/
lemma rpow_integral_norm_gaussianPi_eq {r : ℝ} (hr : 0 < r) :
    (∫ x : ℝ, ‖gaussianPi x‖ ^ r) ^ (1 / r) = r ^ (-(1 / (2 * r))) := by
  have hint : ∫ x : ℝ, ‖gaussianPi x‖ ^ r = r ^ (-(1 / 2 : ℝ)) := by
    rw [show (fun x : ℝ ↦ ‖gaussianPi x‖ ^ r) = fun x ↦ Real.exp (-(r * Real.pi) * x ^ 2) from
      funext fun x ↦ by
        rw [gaussianPi_eq_ofReal, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), ← Real.exp_mul]; congr 1; ring,
      integral_gaussian, show Real.pi / (r * Real.pi) = r⁻¹ by field_simp [Real.pi_ne_zero],
      Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hr.le]
  rw [hint, ← Real.rpow_mul hr.le]; congr 1; ring

/-- **Exact Gaussian equality witness**: `gaussianPi x = Complex.exp (-(Real.pi * x ^ 2 : ℝ))`
saturates `Integrable.rpow_integral_norm_fourier_le_babenkoBeckner` with strictly positive norm
for every $1 < p$. -/
theorem rpow_integral_norm_fourier_gaussianPi_eq {p : ℝ} (hp1 : 1 < p) :
    (∫ ξ : ℝ, ‖𝓕 gaussianPi ξ‖ ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) =
        babenkoBecknerConst p * (∫ x : ℝ, ‖gaussianPi x‖ ^ p) ^ (1 / p) ∧
      0 < (∫ x : ℝ, ‖gaussianPi x‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set p' : ℝ := p / (p - 1)
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hp'0 : 0 < p' := div_pos hp0 hp_sub
  rw [fourier_gaussianPi, rpow_integral_norm_gaussianPi_eq hp'0,
    rpow_integral_norm_gaussianPi_eq hp0]
  refine ⟨?_, Real.rpow_pos_of_pos hp0 _⟩
  have hpq : 1 / p + 1 / p' = 1 := by dsimp [p']; field_simp [hp0.ne', hp_sub.ne']; ring
  rw [babenkoBecknerConst_eq_of_conjExponent hp1 hpq, Real.sqrt_eq_rpow,
    Real.div_rpow (Real.rpow_nonneg hp0.le _) (Real.rpow_nonneg hp'0.le _),
    ← Real.rpow_mul hp0.le, ← Real.rpow_mul hp'0.le,
    div_eq_mul_inv (p ^ (1 / p * (1 / 2))), mul_assoc,
    ← Real.rpow_neg hp'0.le, mul_comm (p' ^ _), ← mul_assoc, ← Real.rpow_add hp0,
    show 1 / p * (1 / 2) + -(1 / (2 * p)) = 0 by ring, Real.rpow_zero, one_mul]
  congr 1; ring

/-- Exact operator norm of `fourierTransformLp ℝ p hp₂` for every `1 ≤ p ≤ 2`:
`‖fourierTransformLp ℝ p hp₂‖ = babenkoBecknerConst p.toReal`. -/
theorem opNorm_fourierTransformLp_real_eq_babenkoBeckner {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (hp₂ : p ≤ 2) :
    ‖fourierTransformLp ℝ p hp₂‖ = babenkoBecknerConst p.toReal := by
  simpa only [Module.finrank_self, pow_one, becknerConst_eq_babenkoBecknerConst] using
    norm_fourierTransformLp_eq_beckner (E := ℝ) hp₂

end SharpHausdorffYoung

end MeasureTheory

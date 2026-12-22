/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.CanonicalFactorization

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Covering.DensityTheorem
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.Complex.Poisson.Series

/-!
# Szegő Outer Functions, Taylor Recurrences, and Hardy-Space Realization

Szegő weights on `[0, 1]`, the Schwarz–Herglotz logarithmic potential
`PaperLib.Complex.szegoLogPotential`, the Szegő outer function `PaperLib.Complex.szegoOuter` and
its reciprocal `PaperLib.Complex.invSzegoOuter`, Leibniz Taylor coefficient recurrences,
Hardy-space boundary realization `PaperLib.MeasureTheory.szegoHardy` in `TauCeti.HardySpace`
($H^2(\mathbb{T})$), radial boundary modulus, Beurling outerness, Szegő's autocorrelation theorem,
and the dual $\varphi^{-1}$ theorem.

## Main definitions

- `PaperLib.MeasureTheory.IsSzegoWeight`: log-integrable strictly positive weights on `[0, 1]`.
- `PaperLib.Complex.szegoLogPotential`, `PaperLib.Complex.szegoOuter`,
  `PaperLib.Complex.invSzegoOuter`, `PaperLib.Complex.szegoLogCoeff`,
  `PaperLib.Complex.szegoCoeff`, `PaperLib.Complex.invSzegoCoeff`.
- `PaperLib.MeasureTheory.szegoHardy`: Hardy-space boundary realization in $H^2(\mathbb{T})$.

## Main results

- `PaperLib.Complex.hasSum_szegoLogPotential`, `PaperLib.Complex.analyticOnNhd_szegoOuter`,
  `PaperLib.Complex.deriv_integral_herglotz_mul_log`, `PaperLib.Complex.invSzegoCoeff_succ`,
  `PaperLib.Complex.szegoCoeff_succ`, `PaperLib.Complex.norm_szegoOuter_sq_eq_exp_poisson`,
  `PaperLib.Complex.summable_norm_szegoCoeff_sq`.
- `PaperLib.MeasureTheory.ae_norm_szegoHardy_sq`,
  `PaperLib.MeasureTheory.ae_Icc_norm_szegoHardy_sq`,
  `PaperLib.MeasureTheory.isOuterHardy_szegoHardy`,
  `PaperLib.Complex.hasSum_conj_szegoCoeff_mul`, `PaperLib.Complex.tsum_norm_szegoCoeff_sq`,
  `PaperLib.Complex.hasSum_conj_invSzegoCoeff_mul`.

## References

- Barry Simon, *Orthogonal Polynomials on the Unit Circle*, AMS Colloquium Publications 54
  (2005), DOI `10.1090/coll/054.2`.
- John B. Garnett, *Bounded Analytic Functions*, Springer GTM 236 (2007),
  DOI `10.1007/0-387-49763-3`.
- Marvin Rosenblum and James Rovnyak, *Topics in Hardy Classes and Univalent Functions*,
  Birkhäuser (1994), DOI `10.1007/978-3-0348-8520-1`.
* Safari, Mukeru, Mmboniseni P, Mulaudzi, *On the inverse problem of fractional Brownian motion
  and the inverse of infinite Toeplitz matrices*, arXiv:2107.03805 (2021) (source licensed under
  CC BY 4.0).
-/

public section
noncomputable section
open Filter MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal InnerProductSpace NNReal

namespace PaperLib

/-! ### Szegő weights on `[0, 1]` -/
namespace MeasureTheory

/-- A function `φ : ℝ → ℝ` is a *Szegő weight* on `[0, 1]` if `0 < φ t` almost everywhere on
`[0, 1]`, `φ` is Lebesgue integrable on `[0, 1]`, and `t ↦ Real.log (φ t)` is Lebesgue integrable
on `[0, 1]`. -/
def IsSzegoWeight (φ : ℝ → ℝ) : Prop :=
  (∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 < φ t) ∧
    IntegrableOn φ (Set.Icc (0 : ℝ) 1) ∧ IntegrableOn (fun t ↦ Real.log (φ t)) (Set.Icc (0 : ℝ) 1)

/-- Explicit propositional formula for `PaperLib.MeasureTheory.IsSzegoWeight`. -/
theorem isSzegoWeight_def (φ : ℝ → ℝ) : IsSzegoWeight φ =
    ((∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 < φ t) ∧ IntegrableOn φ (Set.Icc (0 : ℝ) 1) ∧
      IntegrableOn (fun t ↦ Real.log (φ t)) (Set.Icc (0 : ℝ) 1)) := (rfl)
@[grind =] theorem isSzegoWeight_iff {φ : ℝ → ℝ} : IsSzegoWeight φ ↔
    (∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 < φ t) ∧ IntegrableOn φ (Set.Icc (0 : ℝ) 1) ∧
      IntegrableOn (fun t ↦ Real.log (φ t)) (Set.Icc (0 : ℝ) 1) := Iff.rfl

/-- Almost-everywhere strict positivity of a Szegő weight on `[0, 1]`. -/
theorem IsSzegoWeight.ae_pos {φ : ℝ → ℝ} (hφ : IsSzegoWeight φ) :
    ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 < φ t := hφ.1
/-- Almost-everywhere strict positivity of a Szegő weight on `(0, 1)`. -/
theorem IsSzegoWeight.ae_pos_Ioo {φ : ℝ → ℝ} (hφ : IsSzegoWeight φ) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), 0 < φ t :=
  ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Icc_self hφ.1
/-- Lebesgue integrability of a Szegő weight on `[0, 1]`. -/
theorem IsSzegoWeight.integrableOn {φ : ℝ → ℝ} (hφ : IsSzegoWeight φ) :
    IntegrableOn φ (Set.Icc (0 : ℝ) 1) := hφ.2.1
/-- Lebesgue integrability of `t ↦ Real.log (φ t)` on `[0, 1]` for a Szegő weight `φ`. -/
theorem IsSzegoWeight.integrableOn_log {φ : ℝ → ℝ} (hφ : IsSzegoWeight φ) :
    IntegrableOn (fun t ↦ Real.log (φ t)) (Set.Icc (0 : ℝ) 1) := hφ.2.2
/-- Interval integrability of a Szegő weight over `0..1`. -/
theorem IsSzegoWeight.intervalIntegrable {φ : ℝ → ℝ} (hφ : IsSzegoWeight φ) :
    IntervalIntegrable φ volume 0 1 :=
  intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one |>.mpr hφ.integrableOn
/-- Interval integrability of `t ↦ Real.log (φ t)` over `0..1` for a Szegő weight `φ`. -/
theorem IsSzegoWeight.intervalIntegrable_log {φ : ℝ → ℝ} (hφ : IsSzegoWeight φ) :
    IntervalIntegrable (fun t ↦ Real.log (φ t)) volume 0 1 :=
  intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one |>.mpr hφ.integrableOn_log

/-- Every Szegő weight has strictly positive integral over `0..1`. -/
theorem IsSzegoWeight.integral_pos {φ : ℝ → ℝ} (hφ : IsSzegoWeight φ) :
    0 < ∫ t in (0 : ℝ)..1, φ t := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    setIntegral_pos_iff_support_of_nonneg_ae (hφ.ae_pos.mono fun _ ht ↦ ht.le) hφ.integrableOn]
  have hnull : volume (Set.Icc (0 : ℝ) 1 \ Function.support φ) = 0 := by
    have hae := (ae_restrict_iff' measurableSet_Icc).mp hφ.ae_pos
    refine measure_mono_null (fun t ht ↦ ?_) (ae_iff.mp hae)
    exact fun himp ↦ ht.2 (ne_of_gt (himp ht.1))
  have hsub : Set.Icc (0 : ℝ) 1 ⊆
      Function.support φ ∩ Set.Icc (0 : ℝ) 1 ∪ (Set.Icc (0 : ℝ) 1 \ Function.support φ) :=
    fun t ht ↦ (em (t ∈ Function.support φ)).elim (fun h ↦ Or.inl ⟨h, ht⟩) (fun h ↦ Or.inr ⟨ht, h⟩)
  have hmeas := (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
  rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one, hnull, add_zero] at hmeas
  exact zero_lt_one.trans_le hmeas

/-- `IsSzegoWeight` is invariant under almost-everywhere equality on `[0, 1]`. -/
theorem IsSzegoWeight.congr_ae {φ ψ : ℝ → ℝ} (hφ : IsSzegoWeight φ)
    (h : φ =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] ψ) : IsSzegoWeight ψ :=
  ⟨by filter_upwards [hφ.ae_pos, h] with _ ht heq using heq ▸ ht,
    hφ.integrableOn.congr_fun_ae h, hφ.integrableOn_log.congr_fun_ae (h.fun_comp Real.log)⟩

/-- Reciprocal stability: if `φ` is a Szegő weight and `t ↦ (φ t)⁻¹` is integrable on `[0, 1]`,
then `t ↦ (φ t)⁻¹` is a Szegő weight. -/
theorem IsSzegoWeight.inv {φ : ℝ → ℝ} (hφ : IsSzegoWeight φ)
    (hinv : IntegrableOn (fun t ↦ (φ t)⁻¹) (Set.Icc (0 : ℝ) 1)) : IsSzegoWeight (fun t ↦ (φ t)⁻¹) :=
  ⟨hφ.ae_pos.mono fun _ ht ↦ inv_pos.mpr ht, hinv,
    hφ.integrableOn_log.neg.congr_fun (fun t _ ↦ (Real.log_inv (φ t)).symm) measurableSet_Icc⟩
private lemma integrableOn_const_Icc (c : ℝ) : IntegrableOn (fun _ : ℝ ↦ c) (Set.Icc (0 : ℝ) 1) :=
  integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

/-- Coercive criterion: if `φ` is integrable on `[0, 1]` and bounded below almost everywhere on
`[0, 1]` by `c > 0`, then `φ` is a Szegő weight and `(φ ·)⁻¹` is integrable on `[0, 1]`. -/
theorem isSzegoWeight_of_ae_Icc_ge {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hge : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), c ≤ φ t)
    (hint : IntegrableOn φ (Set.Icc (0 : ℝ) 1)) :
    IsSzegoWeight φ ∧ IntegrableOn (fun t ↦ (φ t)⁻¹) (Set.Icc (0 : ℝ) 1) := by
  have hlog : IntegrableOn (fun t ↦ Real.log (φ t)) (Set.Icc (0 : ℝ) 1) := by
    refine Integrable.mono' ((integrableOn_const_Icc |Real.log c|).add hint.norm)
      (Real.measurable_log.comp_aemeasurable hint.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [hge] with t ht
    have hft : 0 < φ t := hc.trans_le ht; simp only [Pi.add_apply, Real.norm_eq_abs]
    rcases le_or_gt (φ t) 1 with hle1 | hgt1
    · rw [abs_of_nonpos (Real.log_nonpos hft.le hle1)]
      linarith [Real.log_le_log hc ht, neg_le_abs (Real.log c), abs_nonneg (φ t)]
    · rw [abs_of_nonneg (Real.log_nonneg hgt1.le), abs_of_pos hft]
      linarith [Real.log_le_sub_one_of_pos hft, abs_nonneg (Real.log c)]
  have hinv : IntegrableOn (fun t ↦ (φ t)⁻¹) (Set.Icc (0 : ℝ) 1) :=
    (integrableOn_const_Icc c⁻¹).mono'
      (measurable_inv.comp_aemeasurable hint.aemeasurable).aestronglyMeasurable
      (hge.mono fun t ht ↦ by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (hc.trans_le ht).le)]; exact inv_anti₀ hc ht)
  exact ⟨⟨hge.mono fun _ ht ↦ hc.trans_le ht, hint, hlog⟩, hinv⟩
/-- Every positive constant function is a Szegő weight on `[0, 1]`. -/
theorem isSzegoWeight_const {c : ℝ} (hc : 0 < c) : IsSzegoWeight (fun _ ↦ c) :=
  (isSzegoWeight_of_ae_Icc_ge hc (Eventually.of_forall fun _ ↦ le_rfl)
    (integrableOn_const_Icc c)).1
/-- Negative witness: the identically zero function is not a Szegő weight on `[0, 1]`. -/
theorem not_isSzegoWeight_zero : ¬ IsSzegoWeight (0 : ℝ → ℝ) := fun h ↦ by
  simpa using h.integral_pos
/-- Negative witness: the indicator `Set.indicator (Set.Icc 0 (1 / 2)) 1` vanishes on `(1 / 2, 1]`,
so it is not a Szegő weight even though `Real.log` vanishes on `0` and `1`. -/
theorem not_isSzegoWeight_indicator_Icc_half :
    ¬ IsSzegoWeight (Set.indicator (Set.Icc (0 : ℝ) (1 / 2)) (1 : ℝ → ℝ)) := fun h ↦ by
  have hsub : Set.Ioc (1 / 2 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := fun _ ht ↦ ⟨by linarith [ht.1], ht.2⟩
  have hfalse : ∀ᵐ _ ∂volume.restrict (Set.Ioc (1 / 2 : ℝ) 1), False := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h.ae_pos,
      ae_restrict_mem measurableSet_Ioc] with t ht hmem
    rw [Set.indicator_of_notMem (fun hc ↦ by linarith [hmem.1, hc.2])] at ht; exact lt_irrefl 0 ht
  rw [ae_iff, show {_a : ℝ | ¬False} = Set.univ from Set.ext fun _ ↦ by simp,
    Measure.restrict_apply_univ, Real.volume_Ioc] at hfalse; norm_num at hfalse
end MeasureTheory

/-! ### Schwarz–Herglotz potential, Szegő outer function, and Leibniz Taylor recurrences -/
namespace Complex
open _root_.Complex

private abbrev unitCircleExp (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)
private lemma unitCircleExp_eq_ofReal_mul_I (t : ℝ) :
    unitCircleExp t = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
  change Complex.exp _ = Complex.exp _; congr 1; push_cast; ring
private lemma norm_unitCircleExp (t : ℝ) : ‖unitCircleExp t‖ = 1 := by
  rw [unitCircleExp_eq_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
private lemma continuous_unitCircleExp : Continuous unitCircleExp := by
  unfold unitCircleExp; fun_prop
private lemma unitCircleExp_sub_ne_zero {z : ℂ} (hz : ‖z‖ < 1) (t : ℝ) :
    unitCircleExp t - z ≠ 0 := fun h ↦ by
  have h1 := norm_unitCircleExp t; rw [sub_eq_zero.mp h] at h1; linarith
private lemma continuous_herglotzFactor {z : ℂ} (hz : ‖z‖ < 1) :
    Continuous fun t : ℝ ↦ (unitCircleExp t + z) / (unitCircleExp t - z) :=
  (continuous_unitCircleExp.add continuous_const).div
    (continuous_unitCircleExp.sub continuous_const) (unitCircleExp_sub_ne_zero hz)
private lemma intervalIntegrable_log_complex {φ : ℝ → ℝ}
    (hlog : IntegrableOn (fun t ↦ Real.log (φ t)) (Set.Icc (0 : ℝ) 1)) :
    IntervalIntegrable (fun t : ℝ ↦ (Real.log (φ t) : ℂ)) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (Complex.ofRealCLM.integrable_comp (hlog.mono_set Set.Ioc_subset_Icc_self))

/-- The Schwarz–Herglotz logarithmic potential of `φ` on `ℂ`:
`G_φ(z) = -(1 / 2) * ∫ t in 0..1, ((e^{2πit} + z) / (e^{2πit} - z)) * log (φ t)`. -/
def szegoLogPotential (φ : ℝ → ℝ) (z : ℂ) : ℂ :=
  -(1 / 2 : ℂ) * ∫ t in (0 : ℝ)..1, ((Complex.exp (2 * Real.pi * Complex.I * t) + z) /
    (Complex.exp (2 * Real.pi * Complex.I * t) - z)) * (Real.log (φ t) : ℂ)
theorem szegoLogPotential_def (φ : ℝ → ℝ) (z : ℂ) : szegoLogPotential φ z =
    -(1 / 2 : ℂ) * ∫ t in (0 : ℝ)..1, ((Complex.exp (2 * Real.pi * Complex.I * t) + z) /
      (Complex.exp (2 * Real.pi * Complex.I * t) - z)) * (Real.log (φ t) : ℂ) := (rfl)

/-- The Szegő outer function of `φ` on `ℂ`:
`S_φ(z) = exp ((1 / 2) * ∫ t in 0..1, ((e^{2πit} + z) / (e^{2πit} - z)) * log (φ t))`. -/
def szegoOuter (φ : ℝ → ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((1 / 2 : ℂ) * ∫ t in (0 : ℝ)..1, ((Complex.exp (2 * Real.pi * Complex.I * t) + z) /
    (Complex.exp (2 * Real.pi * Complex.I * t) - z)) * (Real.log (φ t) : ℂ))
theorem szegoOuter_def (φ : ℝ → ℝ) (z : ℂ) : szegoOuter φ z =
    Complex.exp ((1 / 2 : ℂ) * ∫ t in (0 : ℝ)..1, ((Complex.exp (2 * Real.pi * Complex.I * t) + z) /
      (Complex.exp (2 * Real.pi * Complex.I * t) - z)) * (Real.log (φ t) : ℂ)) := (rfl)

/-- The reciprocal Szegő outer function `ψ_φ(z) = exp (szegoLogPotential φ z)`. -/
def invSzegoOuter (φ : ℝ → ℝ) (z : ℂ) : ℂ := Complex.exp (szegoLogPotential φ z)
theorem invSzegoOuter_def (φ : ℝ → ℝ) (z : ℂ) :
    invSzegoOuter φ z = Complex.exp (szegoLogPotential φ z) := (rfl)
private lemma szegoOuter_eq_exp_neg_szegoLogPotential (φ : ℝ → ℝ) (z : ℂ) :
    szegoOuter φ z = Complex.exp (-szegoLogPotential φ z) := by
  rw [szegoOuter_def, szegoLogPotential_def, neg_mul_eq_neg_mul, neg_neg]

/-- Taylor coefficients of `Complex.szegoLogPotential` at the origin. -/
def szegoLogCoeff (φ : ℝ → ℝ) : ℕ → ℂ
  | 0 => -(1 / 2 : ℂ) * ∫ t in (0 : ℝ)..1, (Real.log (φ t) : ℂ)
  | k + 1 => -∫ t in (0 : ℝ)..1,
      Complex.exp (-2 * Real.pi * Complex.I * ((k + 1 : ℕ) : ℂ) * t) * (Real.log (φ t) : ℂ)
theorem szegoLogCoeff_def (φ : ℝ → ℝ) (m : ℕ) : szegoLogCoeff φ m = match m with
    | 0 => -(1 / 2 : ℂ) * ∫ t in (0 : ℝ)..1, (Real.log (φ t) : ℂ)
    | k + 1 => -∫ t in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * ((k + 1 : ℕ) : ℂ) * t) * (Real.log (φ t) : ℂ) :=
  (rfl)
@[simp, grind =] theorem szegoLogCoeff_zero (φ : ℝ → ℝ) :
    szegoLogCoeff φ 0 = -(1 / 2 : ℂ) * ∫ t in (0 : ℝ)..1, (Real.log (φ t) : ℂ) := (rfl)
@[simp, grind =] theorem szegoLogCoeff_succ (φ : ℝ → ℝ) (k : ℕ) :
    szegoLogCoeff φ (k + 1) = -∫ t in (0 : ℝ)..1,
      Complex.exp (-2 * Real.pi * Complex.I * ((k + 1 : ℕ) : ℂ) * t) * (Real.log (φ t) : ℂ) := (rfl)

/-- The `n`-th Taylor coefficient `S_φ^{(n)}(0) / n!` of `Complex.szegoOuter` at `0`. -/
def szegoCoeff (φ : ℝ → ℝ) (n : ℕ) : ℂ := iteratedDeriv n (szegoOuter φ) 0 / (n.factorial : ℂ)
theorem szegoCoeff_def (φ : ℝ → ℝ) (n : ℕ) :
    szegoCoeff φ n = iteratedDeriv n (szegoOuter φ) 0 / (n.factorial : ℂ) := (rfl)

/-- The `n`-th Taylor coefficient `ψ_φ^{(n)}(0) / n!` of `Complex.invSzegoOuter` at `0`. -/
def invSzegoCoeff (φ : ℝ → ℝ) (n : ℕ) : ℂ :=
  iteratedDeriv n (invSzegoOuter φ) 0 / (n.factorial : ℂ)
theorem invSzegoCoeff_def (φ : ℝ → ℝ) (n : ℕ) :
    invSzegoCoeff φ n = iteratedDeriv n (invSzegoOuter φ) 0 / (n.factorial : ℂ) := (rfl)
private lemma szegoLogPotential_inv (φ : ℝ → ℝ) (z : ℂ) :
    szegoLogPotential (fun t ↦ (φ t)⁻¹) z = -szegoLogPotential φ z := by
  simp only [szegoLogPotential_def, Real.log_inv, ofReal_neg, mul_neg,
    intervalIntegral.integral_neg]
private lemma szegoLogCoeff_inv (φ : ℝ → ℝ) (m : ℕ) :
    szegoLogCoeff (fun t ↦ (φ t)⁻¹) m = -szegoLogCoeff φ m := by
  cases m <;> simp [Real.log_inv, intervalIntegral.integral_neg]

/-- The Szegő outer function of `φ⁻¹` agrees identically with `invSzegoOuter φ`. -/
theorem szegoOuter_inv_eq (φ : ℝ → ℝ) (z : ℂ) :
    szegoOuter (fun t ↦ (φ t)⁻¹) z = invSzegoOuter φ z := by
  rw [szegoOuter_eq_exp_neg_szegoLogPotential, szegoLogPotential_inv, neg_neg, invSzegoOuter_def]
/-- The Taylor coefficients of `szegoOuter (φ⁻¹)` coincide with `invSzegoCoeff φ`. -/
theorem szegoCoeff_inv_eq (φ : ℝ → ℝ) (n : ℕ) :
    szegoCoeff (fun t ↦ (φ t)⁻¹) n = invSzegoCoeff φ n := by
  rw [szegoCoeff_def, funext (szegoOuter_inv_eq φ), invSzegoCoeff_def]
/-- `szegoOuter φ` never vanishes on `ℂ`. -/
theorem szegoOuter_ne_zero (φ : ℝ → ℝ) (z : ℂ) : szegoOuter φ z ≠ 0 := Complex.exp_ne_zero _
/-- `invSzegoOuter φ` never vanishes on `ℂ`. -/
theorem invSzegoOuter_ne_zero (φ : ℝ → ℝ) (z : ℂ) : invSzegoOuter φ z ≠ 0 := Complex.exp_ne_zero _
/-- `invSzegoOuter φ z` is the multiplicative inverse of `szegoOuter φ z`. -/
theorem invSzegoOuter_eq_inv (φ : ℝ → ℝ) (z : ℂ) : invSzegoOuter φ z = (szegoOuter φ z)⁻¹ := by
  rw [szegoOuter_eq_exp_neg_szegoLogPotential, invSzegoOuter_def, Complex.exp_neg, inv_inv]
@[simp, grind =] theorem szegoOuter_mul_invSzegoOuter (φ : ℝ → ℝ) (z : ℂ) :
    szegoOuter φ z * invSzegoOuter φ z = 1 := by
  rw [invSzegoOuter_eq_inv, mul_inv_cancel₀ (szegoOuter_ne_zero φ z)]
@[simp, grind =] theorem szegoOuter_zero (φ : ℝ → ℝ) :
    szegoOuter φ 0 = (Real.exp ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, Real.log (φ t)) : ℂ) := by
  rw [szegoOuter_def, ofReal_exp]; congr 1
  have hcongr : (fun t : ℝ ↦ ((Complex.exp (2 * Real.pi * Complex.I * t) + 0) /
      (Complex.exp (2 * Real.pi * Complex.I * t) - 0)) * (Real.log (φ t) : ℂ)) =
      fun t : ℝ ↦ (Real.log (φ t) : ℂ) :=
    funext fun _ ↦ by rw [add_zero, sub_zero, div_self (Complex.exp_ne_zero _), one_mul]
  rw [hcongr, intervalIntegral.integral_ofReal]; push_cast; ring
@[simp, grind =] theorem invSzegoOuter_zero (φ : ℝ → ℝ) :
    invSzegoOuter φ 0 = (Real.exp (-(1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, Real.log (φ t)) : ℂ) := by
  rw [← szegoOuter_inv_eq, szegoOuter_zero]
  simp only [Real.log_inv, intervalIntegral.integral_neg, mul_neg, neg_mul]
/-- Squared modulus of `invSzegoOuter φ` at the origin:
`‖invSzegoOuter φ 0‖ ^ 2 = exp (-∫ t in 0..1, log (φ t))`. -/
theorem norm_invSzegoOuter_zero_sq (φ : ℝ → ℝ) :
    ‖invSzegoOuter φ 0‖ ^ 2 = Real.exp (-∫ t in (0 : ℝ)..1, Real.log (φ t)) := by
  rw [invSzegoOuter_zero, Complex.norm_of_nonneg (Real.exp_pos _).le, sq, ← Real.exp_add]
  congr 1; ring
@[simp, grind =] theorem szegoCoeff_zero (φ : ℝ → ℝ) : szegoCoeff φ 0 = szegoOuter φ 0 := by
  simp [szegoCoeff_def]
@[simp, grind =] theorem invSzegoCoeff_zero (φ : ℝ → ℝ) :
    invSzegoCoeff φ 0 = invSzegoOuter φ 0 := by simp [invSzegoCoeff_def]
/-- The zeroth Taylor coefficient `szegoCoeff φ 0` has strictly positive real part. -/
theorem szegoCoeff_zero_re_pos (φ : ℝ → ℝ) : 0 < (szegoCoeff φ 0).re := by
  rw [szegoCoeff_zero, szegoOuter_zero, ofReal_re]; exact Real.exp_pos _
/-- The zeroth Taylor coefficient `szegoCoeff φ 0` has zero imaginary part. -/
@[grind =] theorem szegoCoeff_zero_im (φ : ℝ → ℝ) : (szegoCoeff φ 0).im = 0 := by
  rw [szegoCoeff_zero, szegoOuter_zero, ofReal_im]
/-- The zeroth Taylor coefficient `invSzegoCoeff φ 0` has strictly positive real part. -/
theorem invSzegoCoeff_zero_re_pos (φ : ℝ → ℝ) : 0 < (invSzegoCoeff φ 0).re := by
  rw [invSzegoCoeff_zero, invSzegoOuter_zero, ofReal_re]; exact Real.exp_pos _
/-- The zeroth Taylor coefficient `invSzegoCoeff φ 0` has zero imaginary part. -/
@[grind =] theorem invSzegoCoeff_zero_im (φ : ℝ → ℝ) : (invSzegoCoeff φ 0).im = 0 := by
  rw [invSzegoCoeff_zero, invSzegoOuter_zero, ofReal_im]

/-- Power-series expansion of `Complex.szegoLogPotential` on the open unit disc `‖z‖ < 1`. -/
theorem hasSum_szegoLogPotential {φ : ℝ → ℝ}
    (hlog : IntegrableOn (fun t ↦ Real.log (φ t)) (Set.Icc (0 : ℝ) 1)) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ ↦ szegoLogCoeff φ m * z ^ m) (szegoLogPotential φ z) := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hlog_int : Integrable (fun t ↦ Real.log (φ t)) μ₀ := hlog.mono_set Set.Ioc_subset_Icc_self
  let g : ℕ → ℝ → ℂ := fun m t ↦ match m with
    | 0 => -(1 / 2 : ℂ) * (Real.log (φ t) : ℂ)
    | k + 1 => -(Complex.exp (-2 * Real.pi * Complex.I * ((k + 1 : ℕ) : ℂ) * t) *
        (Real.log (φ t) : ℂ)) * z ^ (k + 1)
  let b : ℕ → ℝ → ℝ := fun m t ↦ |Real.log (φ t)| * ‖z‖ ^ m
  have hexp_pow (k : ℕ) (t : ℝ) : (z / unitCircleExp t) ^ (k + 1) =
      Complex.exp (-2 * Real.pi * Complex.I * ((k + 1 : ℕ) : ℂ) * t) * z ^ (k + 1) := by
    rw [div_pow, div_eq_mul_inv, mul_comm, ← inv_pow, ← Complex.exp_neg, ← exp_natCast_mul]
    congr 2; change ↑(k + 1) * -(2 * ↑Real.pi * Complex.I * ↑t) = _; ring
  have hpt (t : ℝ) : HasSum (fun m ↦ g m t)
      (-(1 / 2 : ℂ) * (((unitCircleExp t + z) / (unitCircleExp t - z)) *
        (Real.log (φ t) : ℂ))) := by
    have hker := TauCeti.hasSum_herglotzRieszKernel (c := 0) (w := z) (z := unitCircleExp t)
      (by simpa [norm_unitCircleExp] using hz)
    have hmul := (hker.mul_left (-(1 / 2 : ℂ))).mul_right (Real.log (φ t) : ℂ)
    refine (hasSum_nat_add_iff' (f := fun m ↦ g m t) 1).mp ?_; rw [Finset.sum_range_one]
    convert hmul using 1
    · funext k; dsimp [g]; rw [sub_zero, sub_zero, hexp_pow k t]; ring
    · dsimp [g]; rw [herglotzRieszKernel_def, sub_zero, sub_zero]; ring
  have hmeas (m : ℕ) : AEStronglyMeasurable (g m) μ₀ := by
    cases m with
    | zero =>
      exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
        hlog_int.aestronglyMeasurable).const_mul _
    | succ k =>
      have hc : Continuous fun t : ℝ ↦
          Complex.exp (-2 * Real.pi * Complex.I * ((k + 1 : ℕ) : ℂ) * t) := by fun_prop
      exact ((hc.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable
        hlog_int.aestronglyMeasurable)).neg).mul_const _
  have hbd (m : ℕ) : ∀ᵐ t ∂μ₀, ‖g m t‖ ≤ b m t := Eventually.of_forall fun t ↦ by
    cases m with
    | zero =>
      dsimp [g, b]; rw [pow_zero, mul_one, norm_mul, norm_neg, norm_div, norm_one,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      linarith [abs_nonneg (Real.log (φ t))]
    | succ k =>
      dsimp [g, b]
      have h1 : -2 * Real.pi * Complex.I * ((k + 1 : ℕ) : ℂ) * t =
          ((-2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [norm_mul, norm_neg, norm_mul, h1, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, norm_pow]
  have hsumb : ∀ᵐ t ∂μ₀, Summable (fun m ↦ b m t) := Eventually.of_forall fun t ↦
    (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left |Real.log (φ t)|
  have hint_tsum : Integrable (fun t ↦ ∑' m, b m t) μ₀ := by
    rw [show (fun t ↦ ∑' m, b m t) = fun t ↦ |Real.log (φ t)| * (1 - ‖z‖)⁻¹ from funext fun t ↦ by
      dsimp [b]; rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg z) hz]]
    exact hlog_int.norm.mul_const _
  refine ((hasSum_integral_of_dominated_convergence b hmeas hbd hsumb hint_tsum
    (Eventually.of_forall hpt)).congr_fun fun m ↦ ?_).trans_eq ?_
  · cases m with
    | zero =>
      dsimp [g, μ₀]; rw [← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_const_mul, szegoLogCoeff_zero, pow_zero, mul_one]
    | succ k =>
      dsimp [g, μ₀]; rw [← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_mul_const, intervalIntegral.integral_neg, szegoLogCoeff_succ]
  · dsimp [μ₀]; rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul, szegoLogPotential_def]
private lemma norm_szegoLogCoeff_le (φ : ℝ → ℝ) (m : ℕ) :
    ‖szegoLogCoeff φ m‖ ≤ ∫ t in Set.Ioc (0 : ℝ) 1, ‖Real.log (φ t)‖ := by
  cases m with
  | zero =>
    rw [szegoLogCoeff_zero, intervalIntegral.integral_of_le zero_le_one, norm_mul, norm_neg,
      norm_div, norm_one, Complex.norm_ofNat]
    have h1 : ‖∫ t in Set.Ioc (0 : ℝ) 1, (Real.log (φ t) : ℂ)‖ ≤
        ∫ t in Set.Ioc (0 : ℝ) 1, ‖Real.log (φ t)‖ :=
      (norm_integral_le_integral_norm _).trans_eq (by simp)
    have hnn : 0 ≤ ∫ t in Set.Ioc (0 : ℝ) 1, ‖Real.log (φ t)‖ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    linarith
  | succ k =>
    rw [szegoLogCoeff_succ, intervalIntegral.integral_of_le zero_le_one, norm_neg]
    refine (norm_integral_le_integral_norm _).trans_eq (setIntegral_congr_fun measurableSet_Ioc ?_)
    intro t _; dsimp only
    have h1 : -2 * Real.pi * Complex.I * ((k + 1 : ℕ) : ℂ) * t =
        ((-2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [norm_mul, h1, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]

/-- `Complex.szegoLogPotential φ` admits `FormalMultilinearSeries.ofScalars ℂ (szegoLogCoeff φ)`
as a formal power series on the open unit ball `B(0, 1)`. -/
theorem hasFPowerSeriesOnBall_szegoLogPotential {φ : ℝ → ℝ}
    (hlog : IntegrableOn (fun t ↦ Real.log (φ t)) (Set.Icc (0 : ℝ) 1)) :
    HasFPowerSeriesOnBall (szegoLogPotential φ)
      (FormalMultilinearSeries.ofScalars ℂ (szegoLogCoeff φ)) 0 1 := by
  let p := FormalMultilinearSeries.ofScalars ℂ (szegoLogCoeff φ)
  have hrad : 1 ≤ p.radius := by
    simpa using p.le_radius_of_bound (∫ t in Set.Ioc (0 : ℝ) 1, ‖Real.log (φ t)‖) (r := 1)
      fun m ↦ by
        rw [NNReal.coe_one, one_pow, mul_one, FormalMultilinearSeries.ofScalars_norm]
        exact norm_szegoLogCoeff_le φ m
  refine ((p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad).congr
    fun z hz ↦ ?_
  have hz1 : ‖z‖ < 1 := by simpa [← ENNReal.coe_one, Metric.eball_coe] using hz
  rw [FormalMultilinearSeries.sum, ← (hasSum_szegoLogPotential hlog hz1).tsum_eq]
  exact tsum_congr fun _ ↦ by rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
/-- `Complex.szegoLogPotential φ` is analytic on the open unit disc `B(0, 1)`. -/
theorem analyticOnNhd_szegoLogPotential {φ : ℝ → ℝ}
    (hlog : IntegrableOn (fun t ↦ Real.log (φ t)) (Set.Icc (0 : ℝ) 1)) :
    AnalyticOnNhd ℂ (szegoLogPotential φ) (Metric.ball 0 1) := fun _ hz ↦ by
  simpa using (hasFPowerSeriesOnBall_szegoLogPotential hlog).analyticAt_of_mem
    (by simpa [← ENNReal.coe_one, Metric.eball_coe] using hz)
/-- `Complex.invSzegoOuter φ` is analytic on the open unit disc `B(0, 1)`. -/
theorem analyticOnNhd_invSzegoOuter {φ : ℝ → ℝ}
    (hlog : IntegrableOn (fun t ↦ Real.log (φ t)) (Set.Icc (0 : ℝ) 1)) :
    AnalyticOnNhd ℂ (invSzegoOuter φ) (Metric.ball 0 1) := fun z hz ↦
  (analyticOnNhd_szegoLogPotential hlog z hz).cexp
/-- `Complex.szegoOuter φ` is analytic on the open unit disc `B(0, 1)`. -/
theorem analyticOnNhd_szegoOuter {φ : ℝ → ℝ}
    (hlog : IntegrableOn (fun t ↦ Real.log (φ t)) (Set.Icc (0 : ℝ) 1)) :
    AnalyticOnNhd ℂ (szegoOuter φ) (Metric.ball 0 1) := fun z hz ↦ by
  rw [funext (szegoOuter_eq_exp_neg_szegoLogPotential φ)]
  exact (analyticOnNhd_szegoLogPotential hlog z hz).neg.cexp

/-- Differentiation under the integral sign for the Schwarz–Herglotz logarithmic integral on
`‖z‖ < 1`. -/
theorem deriv_integral_herglotz_mul_log {φ : ℝ → ℝ}
    (hlog : IntegrableOn (fun t ↦ Real.log (φ t)) (Set.Icc (0 : ℝ) 1)) {z : ℂ} (hz : ‖z‖ < 1) :
    deriv (fun w ↦ ∫ t in (0 : ℝ)..1,
      ((Complex.exp (2 * Real.pi * Complex.I * t) + w) /
        (Complex.exp (2 * Real.pi * Complex.I * t) - w)) * (Real.log (φ t) : ℂ)) z =
      ∫ t in (0 : ℝ)..1,
        deriv (fun w ↦ (Complex.exp (2 * Real.pi * Complex.I * t) + w) /
          (Complex.exp (2 * Real.pi * Complex.I * t) - w)) z * (Real.log (φ t) : ℂ) := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hlog_int : Integrable (fun t ↦ Real.log (φ t)) μ₀ := hlog.mono_set Set.Ioc_subset_Icc_self
  set ε : ℝ := (1 - ‖z‖) / 2; have hε : 0 < ε := by dsimp [ε]; linarith
  have hball_lt1 : ∀ w ∈ Metric.ball z ε, ‖w‖ < 1 := fun w hw ↦ by
    have h1 := mem_ball_iff_norm.mp hw; have h2 := norm_le_norm_add_norm_sub' w z
    dsimp [ε] at h1; linarith
  have hdist : ∀ w ∈ Metric.ball z ε, ∀ t : ℝ, ε ≤ ‖unitCircleExp t - w‖ := fun w hw t ↦ by
    have h1 := mem_ball_iff_norm.mp hw; have h2 := norm_sub_norm_le (unitCircleExp t) w
    have h3 := norm_le_norm_add_norm_sub' w z; rw [norm_unitCircleExp] at h2; dsimp [ε] at h1 ⊢
    linarith
  let F : ℂ → ℝ → ℂ :=
    fun w t ↦ ((unitCircleExp t + w) / (unitCircleExp t - w)) * (Real.log (φ t) : ℂ)
  let F' : ℂ → ℝ → ℂ :=
    fun w t ↦ (2 * unitCircleExp t / (unitCircleExp t - w) ^ 2) * (Real.log (φ t) : ℂ)
  have hderiv_ker (t : ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
      HasDerivAt (fun u ↦ (unitCircleExp t + u) / (unitCircleExp t - u))
        (2 * unitCircleExp t / (unitCircleExp t - w) ^ 2) w :=
    (((hasDerivAt_id' w).const_add (unitCircleExp t)).div
      ((hasDerivAt_id' w).const_sub (unitCircleExp t))
      (unitCircleExp_sub_ne_zero hw t)).congr_deriv (by ring)
  have hF_meas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w) μ₀ :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds z hε) fun w hw ↦
      (continuous_herglotzFactor (hball_lt1 w hw)).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hlog_int.aestronglyMeasurable)
  have hF_int : Integrable (F z) μ₀ := (intervalIntegrable_iff_integrableOn_Ioc_of_le
    zero_le_one).mp ((intervalIntegrable_log_complex hlog).continuousOn_mul
      (continuous_herglotzFactor hz).continuousOn)
  have hF'_meas : AEStronglyMeasurable (F' z) μ₀ :=
    ((continuous_const.mul continuous_unitCircleExp).div
      ((continuous_unitCircleExp.sub continuous_const).pow 2)
      (fun t ↦ pow_ne_zero 2 (unitCircleExp_sub_ne_zero hz t))).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hlog_int.aestronglyMeasurable)
  have hbound : ∀ᵐ t ∂μ₀, ∀ w ∈ Metric.ball z ε, ‖F' w t‖ ≤ (2 / ε ^ 2) * ‖Real.log (φ t)‖ :=
    Eventually.of_forall fun t w hw ↦ by
      dsimp [F']; rw [norm_mul, norm_div, norm_mul, Complex.norm_ofNat, norm_unitCircleExp, mul_one,
        norm_pow, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left zero_le_two (pow_pos hε 2)
        (pow_le_pow_left₀ hε.le (hdist w hw t) 2)) (norm_nonneg _)
  have hhas := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z hε)
    hF_meas hF_int hF'_meas hbound (hlog_int.norm.const_mul _)
    (Eventually.of_forall fun t w hw ↦
      (hderiv_ker t (hball_lt1 w hw)).mul_const (Real.log (φ t) : ℂ))).2
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact hhas.deriv.trans (integral_congr_ae (Eventually.of_forall fun t ↦ by
    dsimp [F', μ₀]; rw [(hderiv_ker t hz).deriv]))
/-- Complex derivative of `Complex.invSzegoOuter` on the open unit disc `‖z‖ < 1`. -/
theorem deriv_invSzegoOuter {φ : ℝ → ℝ}
    (hlog : IntegrableOn (fun t ↦ Real.log (φ t)) (Set.Icc (0 : ℝ) 1)) {z : ℂ} (hz : ‖z‖ < 1) :
    deriv (invSzegoOuter φ) z = deriv (szegoLogPotential φ) z * invSzegoOuter φ z := by
  have hd := (analyticOnNhd_szegoLogPotential hlog z (mem_ball_zero_iff.mpr hz)).differentiableAt
  change deriv (fun w ↦ Complex.exp (szegoLogPotential φ w)) z = _
  rw [deriv_cexp hd, mul_comm]; rfl
/-- Taylor series of `Complex.szegoOuter` on the open unit disc `‖z‖ < 1`. -/
theorem hasSum_szegoCoeff {φ : ℝ → ℝ}
    (hlog : IntegrableOn (fun t ↦ Real.log (φ t)) (Set.Icc (0 : ℝ) 1)) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ szegoCoeff φ n * z ^ n) (szegoOuter φ z) :=
  (Complex.hasSum_taylorSeries_on_ball (analyticOnNhd_szegoOuter hlog).differentiableOn
    (mem_ball_zero_iff.mpr hz)).congr_fun fun _ ↦ by
      simp only [sub_zero, smul_eq_mul, szegoCoeff_def]; ring
/-- Taylor series of `Complex.invSzegoOuter` on the open unit disc `‖z‖ < 1`. -/
theorem hasSum_invSzegoCoeff {φ : ℝ → ℝ}
    (hlog : IntegrableOn (fun t ↦ Real.log (φ t)) (Set.Icc (0 : ℝ) 1)) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ invSzegoCoeff φ n * z ^ n) (invSzegoOuter φ z) :=
  (Complex.hasSum_taylorSeries_on_ball (analyticOnNhd_invSzegoOuter hlog).differentiableOn
    (mem_ball_zero_iff.mpr hz)).congr_fun fun _ ↦ by
      simp only [sub_zero, smul_eq_mul, invSzegoCoeff_def]; ring
/-- Cauchy-product identity for `szegoCoeff` and `invSzegoCoeff`:
`∑ r ∈ range (n + 1), szegoCoeff φ r * invSzegoCoeff φ (n - r) = δ_{n, 0}`. -/
theorem sum_range_szegoCoeff_mul_invSzegoCoeff {φ : ℝ → ℝ}
    (hlog : IntegrableOn (fun t ↦ Real.log (φ t)) (Set.Icc (0 : ℝ) 1)) (n : ℕ) :
    ∑ r ∈ Finset.range (n + 1), szegoCoeff φ r * invSzegoCoeff φ (n - r) =
      if n = 0 then 1 else 0 := by
  have hS := analyticOnNhd_szegoOuter hlog 0 (mem_ball_self zero_lt_one)
  have hI := analyticOnNhd_invSzegoOuter hlog 0 (mem_ball_self zero_lt_one)
  have hprod : szegoOuter φ * invSzegoOuter φ = fun _ : ℂ ↦ (1 : ℂ) :=
    funext (szegoOuter_mul_invSzegoOuter φ)
  have hleib := iteratedDeriv_mul (n := n) hS.contDiffAt hI.contDiffAt
  rw [hprod, iteratedDeriv_const] at hleib
  refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) ?_; rw [Finset.mul_sum]
  calc ∑ r ∈ Finset.range (n + 1), (n.factorial : ℂ) * (szegoCoeff φ r * invSzegoCoeff φ (n - r))
      = ∑ r ∈ Finset.range (n + 1), (n.choose r : ℂ) * iteratedDeriv r (szegoOuter φ) 0 *
          iteratedDeriv (n - r) (invSzegoOuter φ) 0 := Finset.sum_congr rfl fun r hr ↦ by
        have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hfac : (n.choose r : ℂ) * (r.factorial : ℂ) * ((n - r).factorial : ℂ) =
            (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrn
        have hrf : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
        have hnrf : ((n - r).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - r))
        simp only [szegoCoeff_def, invSzegoCoeff_def, ← hfac]; field_simp [hrf, hnrf]
    _ = (n.factorial : ℂ) * if n = 0 then 1 else 0 := by
      rw [← hleib]; split_ifs with hn0 <;> simp [hn0]
/-- Higher derivatives at `0` of `Complex.szegoLogPotential` recover `szegoLogCoeff`. -/
theorem iteratedDeriv_szegoLogPotential_zero_succ {φ : ℝ → ℝ}
    (hlog : IntegrableOn (fun t ↦ Real.log (φ t)) (Set.Icc (0 : ℝ) 1)) (k : ℕ) :
    iteratedDeriv (k + 1) (szegoLogPotential φ) 0 =
      ((k + 1).factorial : ℂ) * szegoLogCoeff φ (k + 1) := by
  rw [(hasFPowerSeriesOnBall_szegoLogPotential
    hlog).iteratedDeriv_eq_tsum_descFactorial_mul_pow (y := 0) (by simp) (k + 1),
    tsum_eq_single (k + 1) fun m hm ↦ ?_]
  · rw [Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
  · rcases hm.lt_or_gt with hlt | hgt
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_mul, zero_mul]
    · rw [zero_pow (Nat.sub_ne_zero_of_lt hgt), mul_zero]
/-- Leibniz recurrence for the iterated derivatives of `Complex.invSzegoOuter` at `0`. -/
theorem iteratedDeriv_invSzegoOuter_zero_succ {φ : ℝ → ℝ}
    (hlog : IntegrableOn (fun t ↦ Real.log (φ t)) (Set.Icc (0 : ℝ) 1)) (n : ℕ) :
    iteratedDeriv (n + 1) (invSzegoOuter φ) 0 = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℂ) * iteratedDeriv (k + 1) (szegoLogPotential φ) 0 *
        iteratedDeriv (n - k) (invSzegoOuter φ) 0 := by
  have hG := analyticOnNhd_szegoLogPotential hlog 0 (mem_ball_self zero_lt_one)
  have hI := analyticOnNhd_invSzegoOuter hlog 0 (mem_ball_self zero_lt_one)
  have hev : deriv (invSzegoOuter φ) =ᶠ[𝓝 (0 : ℂ)] deriv (szegoLogPotential φ) * invSzegoOuter φ :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one) fun _ hz ↦
      deriv_invSzegoOuter hlog (mem_ball_zero_iff.mp hz)
  rw [iteratedDeriv_succ', hev.iteratedDeriv_eq n,
    iteratedDeriv_mul hG.deriv.contDiffAt hI.contDiffAt]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← iteratedDeriv_succ']
/-- Recurrence for the Taylor coefficients `Complex.invSzegoCoeff` of `ψ_φ = S_φ⁻¹`. -/
theorem invSzegoCoeff_succ {φ : ℝ → ℝ}
    (hlog : IntegrableOn (fun t ↦ Real.log (φ t)) (Set.Icc (0 : ℝ) 1)) (n : ℕ) :
    invSzegoCoeff φ (n + 1) = (1 / ((n + 1 : ℕ) : ℂ)) * ∑ k ∈ Finset.range (n + 1),
      ((k + 1 : ℕ) : ℂ) * szegoLogCoeff φ (k + 1) * invSzegoCoeff φ (n - k) := by
  have hn1_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hnfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [invSzegoCoeff_def, iteratedDeriv_invSzegoOuter_zero_succ hlog n, Nat.factorial_succ,
    Nat.cast_mul, div_eq_iff (mul_ne_zero hn1_ne hnfac_ne)]
  calc ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℂ) * iteratedDeriv (k + 1) (szegoLogPotential φ) 0 *
            iteratedDeriv (n - k) (invSzegoOuter φ) 0
      = ∑ k ∈ Finset.range (n + 1), (n.factorial : ℂ) *
          (((k + 1 : ℕ) : ℂ) * szegoLogCoeff φ (k + 1) * invSzegoCoeff φ (n - k)) :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hfac : (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) =
              (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
          have hnkf : ((n - k).factorial : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
          rw [iteratedDeriv_szegoLogPotential_zero_succ hlog k, Nat.factorial_succ, Nat.cast_mul,
            invSzegoCoeff_def, ← hfac]; field_simp [hnkf]
    _ = 1 / ((n + 1 : ℕ) : ℂ) * (∑ k ∈ Finset.range (n + 1),
          ((k + 1 : ℕ) : ℂ) * szegoLogCoeff φ (k + 1) * invSzegoCoeff φ (n - k)) *
        (((n + 1 : ℕ) : ℂ) * (n.factorial : ℂ)) := by rw [← Finset.mul_sum]; field_simp [hn1_ne]
/-- Recurrence for the Taylor coefficients `Complex.szegoCoeff` of `S_φ`. -/
theorem szegoCoeff_succ {φ : ℝ → ℝ}
    (hlog : IntegrableOn (fun t ↦ Real.log (φ t)) (Set.Icc (0 : ℝ) 1)) (n : ℕ) :
    szegoCoeff φ (n + 1) = (1 / ((n + 1 : ℕ) : ℂ)) * ∑ k ∈ Finset.range (n + 1),
      ((k + 1 : ℕ) : ℂ) * (-szegoLogCoeff φ (k + 1)) * szegoCoeff φ (n - k) := by
  have h1 := invSzegoCoeff_succ
    (hlog.neg.congr_fun (fun t _ ↦ (Real.log_inv (φ t)).symm) measurableSet_Icc) n
  have hcoeff (m : ℕ) : invSzegoCoeff (fun t ↦ (φ t)⁻¹) m = szegoCoeff φ m := by
    rw [← szegoCoeff_inv_eq]; congr 1; funext t; exact inv_inv (φ t)
  simpa only [hcoeff, szegoLogCoeff_inv] using h1
/-- For any positive constant `c > 0` and `z ∈ B(0, 1)`, `szegoOuter (fun _ ↦ c) z = √c`. -/
theorem szegoOuter_const {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    szegoOuter (fun _ ↦ c) z = (Real.sqrt c : ℂ) := by
  have hsum := hasSum_szegoLogPotential (MeasureTheory.isSzegoWeight_const hc).integrableOn_log
    (mem_ball_zero_iff.mp hz)
  have hzero (k : ℕ) : szegoLogCoeff (fun _ ↦ c) (k + 1) = 0 := by
    rw [szegoLogCoeff_succ, intervalIntegral.integral_mul_const]
    have hc_ne : (-2 * Real.pi * Complex.I * ((k + 1 : ℕ) : ℂ)) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, Nat.cast_add_one_ne_zero]
    rw [integral_exp_mul_complex hc_ne, ofReal_one, ofReal_zero, mul_one, mul_zero,
      Complex.exp_zero, show (-2 * (Real.pi : ℂ) * Complex.I * ((k + 1 : ℕ) : ℂ)) =
        (((-(k + 1 : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div, zero_mul, neg_zero]
  have hpot : szegoLogPotential (fun _ ↦ c) z = -(1 / 2 : ℂ) * (Real.log c : ℂ) := by
    rw [← hsum.tsum_eq, tsum_eq_single 0 fun m hm ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm; rw [hzero k, zero_mul]]
    simp [szegoLogCoeff_zero, intervalIntegral.integral_const]
  rw [szegoOuter_eq_exp_neg_szegoLogPotential, hpot, neg_mul_eq_neg_mul, neg_neg,
    Real.sqrt_eq_rpow, Real.rpow_def_of_pos hc, ofReal_exp]; congr 1; push_cast; ring
/-- For any positive constant `c > 0` and `z ∈ B(0, 1)`, `invSzegoOuter (fun _ ↦ c) z = (√c)⁻¹`. -/
theorem invSzegoOuter_const {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    invSzegoOuter (fun _ ↦ c) z = ((Real.sqrt c)⁻¹ : ℂ) := by
  rw [invSzegoOuter_eq_inv, szegoOuter_const hc hz, ← ofReal_inv]
end Complex

/-! ### Hardy-space boundary realization, radial modulus, outerness, and autocorrelation -/

section HardyAndAutocorrelation
private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev L2T := Lp ℂ 2 μT
private abbrev LinfT := Lp ℂ ∞ μT
private abbrev toC (s : UnitAddCircle) : ℂ := (AddCircle.toCircle s : ℂ)
private lemma haar_vol : (volume : Measure UnitAddCircle) = μT := by
  simp [μT, AddCircle.volume_eq_smul_haarAddCircle]
private lemma ae_haar_iff {P : UnitAddCircle → Prop} :
    (∀ᵐ s ∂μT, P s) ↔ (∀ᵐ s ∂(volume : Measure UnitAddCircle), P s) := by rw [haar_vol]
private lemma toC_coe (t : ℝ) :
    toC (t : UnitAddCircle) = Complex.exp (2 * Real.pi * Complex.I * t) := by
  rw [toC, AddCircle.toCircle_apply_mk, Circle.coe_exp]; congr 1; push_cast; ring
private lemma measurePreserving_equivIoc_unit :
    MeasurePreserving (fun s : UnitAddCircle ↦ (AddCircle.equivIoc 1 0 s : ℝ))
      volume (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  simpa only [Function.comp_def, zero_add] using
    (measurePreserving_subtypeVal (μa := (volume : Measure ℝ)) measurableSet_Ioc).comp
      (AddCircle.measurePreserving_equivIoc 1 (a := 0))
private lemma integral_pk_unit {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ∫ s : UnitAddCircle, poissonKernel 0 w (toC s) ∂volume = 1 := by
  rw [haar_vol]
  have h := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) (poissonKernel 0 w) 0 1
  simp only [Complex.ofReal_one, one_mul, add_zero] at h
  rw [h]; exact TauCeti.circleAverage_poissonKernel (by simpa using hw)
private lemma intervalIntegral_pk_unit {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ∫ t in (0 : ℝ)..1, poissonKernel 0 w (Complex.exp (2 * Real.pi * Complex.I * t)) = 1 := by
  have h := AddCircle.intervalIntegral_preimage 1 0
    (fun s : UnitAddCircle ↦ poissonKernel 0 w (toC s))
  rw [zero_add, integral_pk_unit hw] at h
  exact (intervalIntegral.integral_congr fun _ _ ↦ by rw [toC_coe]).trans h
private lemma cont_pk_unit {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    Continuous fun s : UnitAddCircle ↦ poissonKernel 0 w (toC s) :=
  (TauCeti.continuousOn_poissonKernel (c := 0) (w := w) (s := sphere 0 1) fun h ↦
    (mem_ball_zero_iff.mp hw).ne (mem_sphere_zero_iff_norm.mp h)).comp_continuous
    (continuous_subtypeVal.comp AddCircle.continuous_toCircle) fun _ ↦ by
      rw [mem_sphere_zero_iff_norm, Circle.norm_coe]
private lemma pk_unit_nonneg {w : ℂ} (hw : ‖w‖ ≤ 1) (s : UnitAddCircle) :
    0 ≤ poissonKernel 0 w (toC s) :=
  TauCeti.poissonKernel_nonneg (by simpa [toC, Circle.norm_coe] using hw)
private lemma pk_exp_nonneg {w : ℂ} (hw : ‖w‖ ≤ 1) (t : ℝ) :
    0 ≤ poissonKernel 0 w (Complex.exp (2 * Real.pi * Complex.I * t)) := by
  rw [← toC_coe]; exact pk_unit_nonneg hw (t : UnitAddCircle)
private lemma pk_circle_symm {r : ℝ} (z ζ : Circle) :
    poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (z : ℂ) = poissonKernel 0 ((r : ℂ) * (z : ℂ)) (ζ : ℂ) := by
  simp only [poissonKernel_def, sub_zero, norm_mul, Circle.norm_coe, mul_one]; congr 2
  have hfac (a b : Circle) :
      (a : ℂ) - (r : ℂ) * (b : ℂ) = (b : ℂ) * ((a : ℂ) * starRingEnd ℂ (b : ℂ) - (r : ℂ)) := by
    have hb : (b : ℂ) * starRingEnd ℂ (b : ℂ) = 1 := by
      rw [Complex.mul_conj', Circle.norm_coe]; norm_num
    linear_combination -(a : ℂ) * hb
  rw [hfac z ζ, hfac ζ z, norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul, one_mul,
    ← Complex.norm_conj ((z : ℂ) * starRingEnd ℂ (ζ : ℂ) - (r : ℂ)), map_sub, map_mul,
    Complex.conj_ofReal, starRingEnd_self_apply, mul_comm]

namespace Complex
open _root_.Complex
/-- Squared modulus of `Complex.szegoOuter φ` on `B(0, 1)` as the exponential of the Poisson
integral of `Real.log ∘ φ`. -/
theorem norm_szegoOuter_sq_eq_exp_poisson {φ : ℝ → ℝ} (hφ : MeasureTheory.IsSzegoWeight φ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖szegoOuter φ z‖ ^ 2 = Real.exp (∫ t in (0 : ℝ)..1,
      poissonKernel 0 z (Complex.exp (2 * Real.pi * Complex.I * t)) * Real.log (φ t)) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hint := (intervalIntegrable_log_complex hφ.integrableOn_log).continuousOn_mul
    (continuous_herglotzFactor hz1).continuousOn
  rw [szegoOuter_def, Complex.norm_exp, sq, ← Real.exp_add]; congr 1
  have hre : (((1 / 2 : ℂ) * ∫ t in (0 : ℝ)..1,
      ((unitCircleExp t + z) / (unitCircleExp t - z)) * (Real.log (φ t) : ℂ)).re) =
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1,
        ((unitCircleExp t + z) / (unitCircleExp t - z)) * (Real.log (φ t) : ℂ)).re := by
    simp [Complex.mul_re]
  rw [hre, show (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1,
      ((unitCircleExp t + z) / (unitCircleExp t - z)) * (Real.log (φ t) : ℂ)).re +
    (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1,
      ((unitCircleExp t + z) / (unitCircleExp t - z)) * (Real.log (φ t) : ℂ)).re =
    (∫ t in (0 : ℝ)..1,
      ((unitCircleExp t + z) / (unitCircleExp t - z)) * (Real.log (φ t) : ℂ)).re by ring,
    ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  change (((unitCircleExp t + z) / (unitCircleExp t - z)) * (Real.log (φ t) : ℂ)).re = _
  rw [Complex.mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
    poissonKernel_eq_re_herglotzRieszKernel]; simp [herglotzRieszKernel_def, unitCircleExp]
private lemma norm_szegoOuter_sq_le_integral_poisson {φ : ℝ → ℝ}
    (hφ : MeasureTheory.IsSzegoWeight φ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖szegoOuter φ z‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1,
      poissonKernel 0 z (Complex.exp (2 * Real.pi * Complex.I * t)) * φ t := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let P : ℝ → ℝ := fun t ↦ poissonKernel 0 z (Complex.exp (2 * Real.pi * Complex.I * t))
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hP_cont : Continuous P := ((cont_pk_unit hz).comp
    (AddCircle.continuous_mk' (p := (1 : ℝ)))).congr fun t ↦ by dsimp [P]; rw [toC_coe]
  have hP_nn : ∀ t, 0 ≤ P t := pk_exp_nonneg hz1.le
  have hP_int : Integrable P μ₀ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hP_cont.intervalIntegrable 0 1)
  let ν : Measure ℝ := μ₀.withDensity (fun t ↦ ENNReal.ofReal (P t))
  have hprob : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hP_int (Eventually.of_forall hP_nn),
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral_pk_unit hz,
      ENNReal.ofReal_one]⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hP_cont.continuousOn
  have hbd_int {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Icc (0 : ℝ) 1)) :
      Integrable (fun t ↦ P t * g t) μ₀ := by
    have hg0 : Integrable g μ₀ := hg.mono_set Set.Ioc_subset_Icc_self
    refine (hg0.norm.const_mul M).mono'
      (hP_cont.aestronglyMeasurable.mul hg0.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM t (Set.Ioc_subset_Icc_self ht))
      (norm_nonneg _)
  have hlog_ν : Integrable (fun t ↦ Real.log (φ t)) ν :=
    (integrable_withDensity_iff hP_cont.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mpr <|
      (hbd_int hφ.integrableOn_log).congr (Eventually.of_forall fun t ↦ by
        simp [ENNReal.toReal_ofReal (hP_nn t), mul_comm])
  have hae_pos_ν : ∀ᵐ t ∂ν, 0 < φ t := withDensity_absolutelyContinuous μ₀ _
    (ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hφ.ae_pos)
  have hφ_ν : Integrable φ ν :=
    (integrable_withDensity_iff hP_cont.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mpr <|
      (hbd_int hφ.integrableOn).congr (Eventually.of_forall fun t ↦ by
        simp [ENNReal.toReal_ofReal (hP_nn t), mul_comm])
  have hexp_ν : Integrable (Real.exp ∘ fun t ↦ Real.log (φ t)) ν :=
    hφ_ν.congr (hae_pos_ν.mono fun t ht ↦ (Real.exp_log ht).symm)
  have hjensen := convexOn_exp.map_integral_le (μ := ν) Real.continuous_exp.continuousOn
    isClosed_univ (Eventually.of_forall fun t ↦ mem_univ (Real.log (φ t))) hlog_ν hexp_ν
  have hint_log_eq : ∫ t, Real.log (φ t) ∂ν = ∫ t in (0 : ℝ)..1, P t * Real.log (φ t) := by
    rw [integral_withDensity_eq_integral_toReal_smul hP_cont.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      intervalIntegral.integral_of_le zero_le_one]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by simp [ENNReal.toReal_ofReal (hP_nn t)])
  have hint_exp_eq : ∫ t, Real.exp (Real.log (φ t)) ∂ν = ∫ t in (0 : ℝ)..1, P t * φ t := by
    rw [integral_congr_ae (hae_pos_ν.mono fun t ht ↦ Real.exp_log ht),
      integral_withDensity_eq_integral_toReal_smul hP_cont.measurable.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      intervalIntegral.integral_of_le zero_le_one]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by simp [ENNReal.toReal_ofReal (hP_nn t)])
  change ‖szegoOuter φ z‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, P t * φ t
  rwa [norm_szegoOuter_sq_eq_exp_poisson hφ hz, ← hint_log_eq, ← hint_exp_eq]
private lemma summable_norm_szegoCoeff_mul_of_lt_one {φ : ℝ → ℝ}
    (hlog : IntegrableOn (fun t ↦ Real.log (φ t)) (Set.Icc (0 : ℝ) 1)) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) : Summable fun n : ℕ ↦ ‖szegoCoeff φ n‖ * r ^ n := by
  set R : ℝ := (r + 1) / 2
  have hR0 : 0 < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hnormR : ‖(R : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hR0.le]; exact hR1
  obtain ⟨C, hC⟩ := (hasSum_szegoCoeff hlog hnormR).summable.tendsto_cofinite_zero.norm
    |>.bddAbove_range_of_cofinite
  have hgeom : Summable fun n : ℕ ↦ C * (r / R) ^ n :=
    (summable_geometric_of_lt_one (div_nonneg hr0 hR0.le)
      ((div_lt_one hR0).mpr (by dsimp [R]; linarith))).mul_left C
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _))
    (fun n ↦ ?_) hgeom
  have hCn : ‖szegoCoeff φ n‖ * R ^ n ≤ C := by
    have h1 : ‖szegoCoeff φ n * (R : ℂ) ^ n‖ ≤ C := hC ⟨n, rfl⟩
    rwa [norm_mul, norm_pow, Complex.norm_of_nonneg hR0.le] at h1
  rw [show ‖szegoCoeff φ n‖ * r ^ n = (‖szegoCoeff φ n‖ * R ^ n) * (r / R) ^ n by
    rw [div_pow r R n, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero n hR0.ne')]]
  exact mul_le_mul_of_nonneg_right hCn (pow_nonneg (div_nonneg hr0 hR0.le) n)
private lemma sum_range_norm_szegoCoeff_mul_pow_le {φ : ℝ → ℝ}
    (hφ : MeasureTheory.IsSzegoWeight φ) (N : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∑ n ∈ Finset.range N, ‖szegoCoeff φ n‖ ^ 2 * r ^ (2 * n) ≤ ∫ t in (0 : ℝ)..1, φ t := by
  have hsum_abs := summable_norm_szegoCoeff_mul_of_lt_one hφ.integrableOn_log hr0.le hr1
  let g_n : ℕ → C(UnitAddCircle, ℂ) :=
      fun n ↦ (szegoCoeff φ n * (r : ℂ) ^ n) • AddCircle.fourier (n : ℤ)
  have hg_sum : Summable g_n := Summable.of_norm_bounded hsum_abs fun n ↦ by
    rw [norm_smul, AddCircle.fourier_norm, mul_one, norm_mul, norm_pow, Complex.norm_of_nonneg
        hr0.le]
  let u_n : ℕ → L2T := fun n ↦ (szegoCoeff φ n * (r : ℂ) ^ n) • AddCircle.fourierBasis (T :=
      1) (n : ℤ)
  have hu_sum : Summable u_n := Summable.of_norm_bounded hsum_abs fun n ↦ by
    rw [norm_smul, (AddCircle.fourierBasis (T :=
        1)).orthonormal.1 (n : ℤ), mul_one, norm_mul, norm_pow,
      Complex.norm_of_nonneg hr0.le]
  let Fr : C(UnitAddCircle, ℂ) := ∑' n, g_n n
  have hFr_eval (s : UnitAddCircle) : Fr s = szegoOuter φ ((r : ℂ) * toC s) := by
    rw [tsum_apply hg_sum s,
      ← (hasSum_szegoCoeff hφ.integrableOn_log (z := (r : ℂ) * toC s) (by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr0.le]; exact hr1)).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp only [g_n, smul_apply, smul_eq_mul, AddCircle.fourier_apply, natCast_zsmul,
      AddCircle.toCircle_nsmul, Circle.coe_pow, toC]; ring
  let Fr_L2 : L2T := ContinuousMap.toLp 2 μT ℂ Fr
  have hFr_tsum : Fr_L2 = ∑' n, u_n n := by
    rw [show Fr_L2 = ContinuousMap.toLp 2 μT ℂ (∑' n, g_n n) from rfl,
      (ContinuousMap.toLp 2 μT ℂ).map_tsum hg_sum]
    exact tsum_congr fun n ↦ by simp [g_n, u_n, AddCircle.coe_fourierBasis]
  have hrepr (n : ℕ) :
      (AddCircle.fourierBasis (T := 1)).repr Fr_L2 (n : ℤ) = szegoCoeff φ n * (r : ℂ) ^ n := by
    rw [HilbertBasis.repr_apply_apply, hFr_tsum, ← innerSL_apply_apply ℂ,
      ContinuousLinearMap.map_tsum _ hu_sum, tsum_eq_single n fun m hm ↦ by
        dsimp only [u_n]; rw [innerSL_apply_apply, inner_smul_right (𝕜 := ℂ),
          (orthonormal_iff_ite.mp (AddCircle.fourierBasis (T :=
              1)).orthonormal (n : ℤ) (m : ℤ)).trans
            (ite_eq_right (by omega)), mul_zero]]
    dsimp only [u_n]; rw [innerSL_apply_apply, inner_smul_right (𝕜 := ℂ),
      inner_self_eq_one_of_norm_eq_one ((AddCircle.fourierBasis (T :=
          1)).orthonormal.1 (n : ℤ)), mul_one]
  have hsum_repr : Summable fun k : ℤ ↦ ‖(AddCircle.fourierBasis (T := 1)).repr Fr_L2 k‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp ((AddCircle.fourierBasis (T := 1)).repr Fr_L2)).summable (by norm_num)
  have htsum_eq : ∑' k : ℤ, ‖(AddCircle.fourierBasis (T := 1)).repr Fr_L2 k‖ ^ 2 = ‖Fr_L2‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ((AddCircle.fourierBasis (T :=
        1)).repr Fr_L2)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] using h.symm
  have hpart_le : ∑ n ∈ Finset.range N, ‖szegoCoeff φ n‖ ^ 2 * r ^ (2 * n) ≤ ‖Fr_L2‖ ^ 2 := by
    rw [← htsum_eq, show ∑ n ∈ Finset.range N, ‖szegoCoeff φ n‖ ^ 2 * r ^ (2 * n) =
        ∑ k ∈ (Finset.range N).image Int.ofNat, ‖(AddCircle.fourierBasis (T :=
            1)).repr Fr_L2 k‖ ^ 2 by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Int.ofNat.inj h)]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Int.ofNat_eq_natCast, hrepr n, norm_mul, norm_pow, Complex.norm_of_nonneg hr0.le,
        mul_pow, ← pow_mul, mul_comm 2 n]]
    exact hsum_repr.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
  have hnorm_Fr : ‖Fr_L2‖ ^ 2 = ∫ s : UnitAddCircle, ‖szegoOuter φ ((r : ℂ) * toC s)‖ ^ 2 ∂μT := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]; refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μT Fr] with s hs
    change ‖Fr_L2 s‖ ^ 2 = _; rw [hs, hFr_eval s]
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hφ0 : Integrable φ μ₀ := hφ.integrableOn.mono_set Set.Ioc_subset_Icc_self
  let K_prod : UnitAddCircle × ℝ → ℝ :=
    fun p ↦ poissonKernel 0 ((r : ℂ) * toC p.1) (unitCircleExp p.2)
  have hK_cont : Continuous K_prod := by
    have hc : Continuous fun p : UnitAddCircle × ℝ ↦
        (1 - r ^ 2) / ‖unitCircleExp p.2 - (r : ℂ) * toC p.1‖ ^ 2 :=
      continuous_const.div (((continuous_unitCircleExp.comp continuous_snd).sub
        (continuous_const.mul (continuous_subtypeVal.comp
          (AddCircle.continuous_toCircle.comp continuous_fst)))).norm.pow 2) fun p ↦ by
            have htri := norm_sub_norm_le (unitCircleExp p.2) ((r : ℂ) * toC p.1)
            rw [norm_unitCircleExp, norm_mul, Circle.norm_coe, mul_one,
              Complex.norm_of_nonneg hr0.le] at htri; exact pow_ne_zero 2 (by linarith)
    exact hc.congr fun p ↦ by simp [K_prod, poissonKernel_def, norm_unitCircleExp, Circle.norm_coe]
  have hK_le (p : UnitAddCircle × ℝ) : ‖K_prod p‖ ≤ (1 + r) / (1 - r) := by
    have hnn : 0 ≤ K_prod p := pk_exp_nonneg
      (by rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr0.le]; exact hr1.le) p.2
    rw [Real.norm_of_nonneg hnn]; dsimp [K_prod]
    rw [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply, herglotzRieszKernel_def]
    simpa using (re_herglotzRieszKernel_le (c := 0) (R := 1)
      (z := unitCircleExp p.2) (w := (r : ℂ) * toC p.1)
      (by rw [mem_sphere_zero_iff_norm, norm_unitCircleExp])
      (by rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one,
        Complex.norm_of_nonneg hr0.le]; exact hr1)).trans_eq
      (by rw [sub_zero, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr0.le])
  have hprod_int : Integrable (fun p : UnitAddCircle × ℝ ↦ K_prod p * φ p.2) (μT.prod μ₀) :=
    ((integrable_const ((1 + r) / (1 - r))).mul_prod hφ0.norm).mono'
      (hK_cont.aestronglyMeasurable.mul (hφ0.aestronglyMeasurable.comp_snd))
      (Eventually.of_forall fun p ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hK_le p) (norm_nonneg _))
  have hint_le : ∫ s : UnitAddCircle, ‖szegoOuter φ ((r : ℂ) * toC s)‖ ^ 2 ∂μT ≤
      ∫ t in (0 : ℝ)..1, φ t := by
    have h1 : ∫ s : UnitAddCircle, ‖szegoOuter φ ((r : ℂ) * toC s)‖ ^ 2 ∂μT ≤
        ∫ s : UnitAddCircle, (∫ t, K_prod (s, t) * φ t ∂μ₀) ∂μT :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
        hprod_int.integral_prod_left (Eventually.of_forall fun s ↦ by
          simpa only [intervalIntegral.integral_of_le zero_le_one] using
            norm_szegoOuter_sq_le_integral_poisson hφ (by
              rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one,
                Complex.norm_of_nonneg hr0.le]; exact hr1))
    refine h1.trans_eq ?_; rw [integral_integral_swap hprod_int]
    have hinner (t : ℝ) : ∫ s : UnitAddCircle, K_prod (s, t) * φ t ∂μT = φ t := by
      rw [integral_mul_const, show (fun s : UnitAddCircle ↦ K_prod (s, t)) =
          fun s : UnitAddCircle ↦ poissonKernel 0 ((r : ℂ) * unitCircleExp t) (toC s) from
        funext fun s ↦ pk_circle_symm ⟨unitCircleExp t,
          mem_sphere_zero_iff_norm.mpr (norm_unitCircleExp t)⟩ (AddCircle.toCircle s),
        ← haar_vol, integral_pk_unit (by
          rw [mem_ball_zero_iff, norm_mul, norm_unitCircleExp, mul_one,
            Complex.norm_of_nonneg hr0.le]; exact hr1), one_mul]
    simp only [hinner]; exact (intervalIntegral.integral_of_le zero_le_one).symm
  exact hpart_le.trans (hnorm_Fr.trans_le hint_le)
/-- Square-summability of the Taylor coefficients `Complex.szegoCoeff φ` of a Szegő weight. -/
theorem summable_norm_szegoCoeff_sq {φ : ℝ → ℝ} (hφ : MeasureTheory.IsSzegoWeight φ) :
    Summable fun n : ℕ ↦ ‖szegoCoeff φ n‖ ^ 2 := by
  refine summable_of_sum_range_le (c := ∫ t in (0 : ℝ)..1, φ t) (fun _ ↦ sq_nonneg _) fun N ↦ ?_
  have hcont : Continuous fun r : ℝ ↦ ∑ n ∈ Finset.range N, ‖szegoCoeff φ n‖ ^ 2 * r ^ (2 * n) := by
    fun_prop
  exact le_of_tendsto (by simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds)
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one)
      fun _ hr ↦ sum_range_norm_szegoCoeff_mul_pow_le hφ N hr.1 hr.2)
end Complex

namespace MeasureTheory

/-! ### Private Poisson–Lebesgue radial limit helpers on `UnitAddCircle` -/

private lemma mul_toC_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : UnitAddCircle) :
    (r : ℂ) * toC t ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr0]; exact hr1
private lemma int_pk_mul_vol {g : UnitAddCircle → ℝ} (hg : Integrable g volume) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    Integrable (fun s : UnitAddCircle ↦ poissonKernel 0 w (toC s) * g s) volume := by
  have hK := cont_pk_unit hw
  obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  exact (hg.norm.const_mul MK).mono' (hK.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun s ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hMK s (mem_univ s)) (norm_nonneg _))
private lemma pk_unit_le {r : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r < 1) (t s : UnitAddCircle) :
    poissonKernel 0 ((r : ℂ) * toC t) (toC s) ≤ 2 * (1 - r) / ((1 - r) ^ 2 + dist s t ^ 2) := by
  set h : ℝ := 1 - r; have _ : 0 < h := sub_pos.mpr hr1; have hr_pos : 0 < r := by linarith
  have hnum : ‖toC s - 0‖ ^ 2 - ‖(r : ℂ) * toC t - 0‖ ^ 2 = (1 + r) * h := by
    rw [sub_zero, sub_zero, Circle.norm_coe, one_pow, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_of_nonneg hr_pos.le]; dsimp [h]; ring
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective (s - t); set v : ℝ := u - round u
  have hv_coe : (v : UnitAddCircle) = s - t := by
    rw [← hu]; change ((u - (round u : ℝ) : ℝ) : UnitAddCircle) = (u : UnitAddCircle)
    rw [QuotientAddGroup.mk_sub, show ((round u : ℝ) : UnitAddCircle) = 0 by
      rw [show (round u : ℝ) = round u • (1 : ℝ) by simp, QuotientAddGroup.mk_zsmul,
        AddCircle.coe_period, smul_zero], sub_zero]
  have hv_abs : |v| = dist s t := by rw [dist_eq_norm, ← hu, AddCircle.norm_eq]; simp [v]
  have hsin_ge : 2 * |v| ≤ |Real.sin (Real.pi * v)| := by
    have h1 := Real.mul_le_sin (x := Real.pi * |v|) (by positivity)
      (by nlinarith [Real.pi_pos, abs_sub_round u])
    rw [show 2 / Real.pi * (Real.pi * |v|) = 2 * |v| by field_simp [Real.pi_ne_zero]] at h1
    rcases le_or_gt 0 v with hv0 | hv0
    · rw [abs_of_nonneg hv0] at h1 ⊢; exact h1.trans (le_abs_self _)
    · rw [abs_of_neg hv0] at h1 ⊢
      rw [show Real.pi * -v = -(Real.pi * v) by ring, Real.sin_neg] at h1
      linarith [neg_le_abs (Real.sin (Real.pi * v))]
  have hden_eq : ‖toC s - 0 - ((r : ℂ) * toC t - 0)‖ ^ 2 =
      h ^ 2 + 4 * r * Real.sin (Real.pi * v) ^ 2 := by
    rw [sub_zero, sub_zero, show toC s - (r : ℂ) * toC t = toC t * (toC (s - t) - (r : ℂ)) by
      dsimp [toC]; rw [mul_sub, ← Circle.coe_mul, ← AddCircle.toCircle_add, add_sub_cancel,
        mul_comm (AddCircle.toCircle t : ℂ)], norm_mul, Circle.norm_coe, one_mul]; dsimp [toC]
    rw [← hv_coe, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    have h2 := Real.cos_two_mul' (Real.pi * v)
    rw [show 2 * (Real.pi * v) = 2 * Real.pi * v by ring] at h2
    dsimp [h]; nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * v),
      Real.cos_sq_add_sin_sq (Real.pi * v), h2]
  have hsq : 4 * dist s t ^ 2 ≤ Real.sin (Real.pi * v) ^ 2 := by
    rw [← hv_abs, ← sq_abs (Real.sin (Real.pi * v))]; nlinarith [hsin_ge, abs_nonneg v]
  rw [poissonKernel_def, hnum, hden_eq]
  exact div_le_div₀ (by positivity) (by nlinarith) (by positivity) (by nlinarith)
private lemma setIntegral_closedBall_dyadic {ψ : UnitAddCircle → ℝ} (hψ : Integrable ψ volume)
    (t : UnitAddCircle) {h : ℝ} (hh : 0 ≤ h) (N : ℕ) :
    ∫ s in closedBall t ((2 : ℝ) ^ (N + 1) * h), ψ s =
      (∫ s in closedBall t h, ψ s) + ∑ k ∈ Finset.range (N + 1),
        ∫ s in closedBall t ((2 : ℝ) ^ (k + 1) * h) \ closedBall t ((2 : ℝ) ^ k * h), ψ s := by
  induction N with
  | zero =>
    rw [Finset.sum_range_one, pow_zero, one_mul, pow_one, ← setIntegral_union
      disjoint_sdiff_self_right (measurableSet_closedBall.diff measurableSet_closedBall)
      hψ.integrableOn hψ.integrableOn,
      union_sdiff_cancel (closedBall_subset_closedBall (by linarith))]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, ← setIntegral_union disjoint_sdiff_self_right
      (measurableSet_closedBall.diff measurableSet_closedBall) hψ.integrableOn hψ.integrableOn,
      union_sdiff_cancel (closedBall_subset_closedBall (by
        rw [pow_succ (2 : ℝ) (n + 1)]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (n + 1)]))]
private lemma tendsto_pk_integral_of_lebesgue {g : UnitAddCircle → ℝ} (hg : Integrable g volume)
    {t : UnitAddCircle}
    (hleb : Tendsto (fun δ : ℝ ↦ ⨍ s in closedBall t δ, ‖g s - g t‖ ∂volume) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ ∫ s : UnitAddCircle,
      poissonKernel 0 ((r : ℂ) * toC t) (toC s) * g s ∂volume) (𝓝[<] (1 : ℝ)) (𝓝 (g t)) := by
  let ψ : UnitAddCircle → ℝ := fun s ↦ ‖g s - g t‖
  have hψ_int : Integrable ψ volume := (hg.sub (integrable_const (g t))).norm
  have hψ_nn : ∀ s, 0 ≤ ψ s := fun _ ↦ norm_nonneg _
  rw [Metric.tendsto_nhds]; intro ε₀ hε₀; set ε : ℝ := ε₀ / 22; have hε : 0 < ε := by positivity
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.mem_nhdsWithin_iff.mp (hleb.eventually (gt_mem_nhds hε))
  set η : ℝ := min (1 / 4) (η₀ / 3); have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hball_le : ∀ {δ : ℝ}, 0 < δ → δ ≤ 2 * η → ∫ s in closedBall t δ, ψ s ≤ 2 * δ * ε := by
    intro δ hδ_pos hδ_le
    have havg : ⨍ s in closedBall t δ, ψ s ∂volume < ε := hη₀ ⟨by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hδ_pos]
      linarith [min_le_right (1 / 4 : ℝ) (η₀ / 3)], hδ_pos⟩
    rw [setAverage_eq, smul_eq_mul, Measure.real, AddCircle.volume_closedBall,
      min_eq_right (by linarith [min_le_left (1 / 4 : ℝ) (η₀ / 3)] : 2 * δ ≤ 1),
      ENNReal.toReal_ofReal (by positivity), inv_mul_lt_iff₀ (by positivity)] at havg; linarith
  set Iψ : ℝ := ∫ s, ψ s; have _ : 0 ≤ Iψ := integral_nonneg hψ_nn
  set h_max : ℝ := min (1 / 2) (min η (ε * η ^ 2 / (2 * (Iψ + 1))))
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self 1
    (lt_min (by norm_num) (lt_min hη_pos (by positivity)) : 0 < h_max))] with r ⟨hr_lo, hr_hi⟩
  set h : ℝ := 1 - r; have hh_pos : 0 < h := sub_pos.mpr hr_hi
  have hh_lt : h < h_max := by dsimp [h]; linarith
  have hr_half : 1 / 2 ≤ r := by linarith [hh_lt.trans_le (min_le_left _ _)]
  have hh_lt_η : h < η := hh_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hh_tail : 2 * h / η ^ 2 * Iψ ≤ ε := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Iψ + 1))).mp
      (hh_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact (mul_le_mul_of_nonneg_left (show Iψ ≤ Iψ + 1 by linarith) (by positivity)).trans
      (by rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hη_pos 2)]; linarith)
  let w : ℂ := (r : ℂ) * toC t
  have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := mul_toC_mem_ball (by linarith) hr_hi t
  let K : UnitAddCircle → ℝ := fun s ↦ poissonKernel 0 w (toC s)
  have hK_nn : ∀ s, 0 ≤ K s := pk_unit_nonneg (mem_ball_zero_iff.mp hw_ball).le
  have hK_le : ∀ s, K s ≤ 2 * h / (h ^ 2 + dist s t ^ 2) := pk_unit_le hr_half hr_hi t
  have hKψ_int : Integrable (fun s ↦ K s * ψ s) volume := int_pk_mul_vol hψ_int hw_ball
  have hpart_le : ∀ (S : Set UnitAddCircle) (c : ℝ), MeasurableSet S → (∀ s ∈ S, K s ≤ c) →
      ∫ s in S, K s * ψ s ≤ c * ∫ s in S, ψ s := fun S c hS hKc ↦ by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hKψ_int.integrableOn (hψ_int.const_mul _).integrableOn hS
      fun s hs ↦ mul_le_mul_of_nonneg_right (hKc s hs) (hψ_nn s)
  have hdist_le : dist (∫ s, K s * g s) (g t) ≤ ∫ s, K s * ψ s := by
    rw [dist_eq_norm]
    have hgt_eq : g t = ∫ s, K s * g t := by
      rw [integral_mul_const, integral_pk_unit hw_ball, one_mul]
    conv_lhs => rw [hgt_eq, ← integral_sub (int_pk_mul_vol hg hw_ball)
      (int_pk_mul_vol (integrable_const (g t)) hw_ball)]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall ?_))
    intro s; dsimp only [ψ]; rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hK_nn s)]
  have hex_nat : ∃ n : ℕ, η ≤ (2 : ℝ) ^ n * h := by
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1 : ℝ) < 2)).eventually (eventually_ge_atTop (η / h))).exists
    exact ⟨n, (div_le_iff₀ hh_pos).mp hn⟩
  classical
  let m : ℕ := Nat.find hex_nat; have hm_ge : η ≤ (2 : ℝ) ^ m * h := Nat.find_spec hex_nat
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) fun hm0 ↦ by
    rw [hm0, pow_zero, one_mul] at hm_ge; linarith
  have hm_ge' : η ≤ (2 : ℝ) ^ (N + 1) * h := by simpa [hN] using hm_ge
  have hN1_le : (2 : ℝ) ^ (N + 1) * h ≤ 2 * η := by
    have := not_le.mp (Nat.find_min hex_nat (show N < m by rw [hN]; exact Nat.lt_succ_self N))
    rw [pow_succ']; linarith
  have hB0 : ∫ s in closedBall t h, K s * ψ s ≤ 4 * ε :=
    (hpart_le _ (2 / h) measurableSet_closedBall fun s _ ↦ (hK_le s).trans (by
      rw [div_le_div_iff₀ (by positivity) hh_pos]; nlinarith [sq_nonneg (dist s t)])).trans <|
      (mul_le_mul_of_nonneg_left (hball_le hh_pos (by linarith)) (by positivity)).trans_eq
        (by field_simp [hh_pos.ne']; ring)
  have hAk : ∀ k ∈ Finset.range (N + 1),
      ∫ s in closedBall t ((2 : ℝ) ^ (k + 1) * h) \ closedBall t ((2 : ℝ) ^ k * h), K s * ψ s ≤
        8 * (1 / 2 : ℝ) ^ k * ε := fun k hk ↦ by
    have hp : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (N + 1) := pow_le_pow_right₀ (by norm_num)
      (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have h1 := hpart_le (closedBall t ((2 : ℝ) ^ (k + 1) * h) \ closedBall t ((2 : ℝ) ^ k * h))
      (2 * h / ((2 : ℝ) ^ k * h) ^ 2) (measurableSet_closedBall.diff measurableSet_closedBall)
      fun s hs ↦ (hK_le s).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by
        have hgt : (2 : ℝ) ^ k * h < dist s t := not_le.mp (by simpa using hs.2)
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ k * h := by positivity
        nlinarith [sq_nonneg h]))
    have h2 : ∫ s in closedBall t ((2 : ℝ) ^ (k + 1) * h) \ closedBall t ((2 : ℝ) ^ k * h), ψ s ≤
        2 * ((2 : ℝ) ^ (k + 1) * h) * ε :=
      (setIntegral_mono_set hψ_int.integrableOn (Eventually.of_forall hψ_nn)
        sdiff_subset.eventuallySubset).trans (hball_le (by positivity) (by nlinarith))
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_)
    rw [pow_succ', mul_pow, one_div, inv_pow]
    field_simp [hh_pos.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) k).ne']; ring
  have hsum_le : ∑ k ∈ Finset.range (N + 1),
      ∫ s in closedBall t ((2 : ℝ) ^ (k + 1) * h) \ closedBall t ((2 : ℝ) ^ k * h), K s * ψ s ≤
      16 * ε := by
    refine (Finset.sum_le_sum hAk).trans ?_
    rw [show ∑ k ∈ Finset.range (N + 1), 8 * (1 / 2 : ℝ) ^ k * ε =
      (8 * ε) * ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ k by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    have hgeom : ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ k ≤ 2 := by
      rw [geom_sum_eq (by norm_num), show ((1 / 2 : ℝ) ^ (N + 1) - 1) / (1 / 2 - 1) =
        2 * (1 - (1 / 2 : ℝ) ^ (N + 1)) by ring]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (N + 1)]
    nlinarith
  have hTail : ∫ s in (closedBall t ((2 : ℝ) ^ (N + 1) * h))ᶜ, K s * ψ s ≤ ε :=
    (hpart_le _ (2 * h / η ^ 2) measurableSet_closedBall.compl fun s hs ↦
      (hK_le s).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by
        have hgt : η < dist s t := hm_ge'.trans_lt (not_le.mp (by simpa using hs))
        nlinarith [sq_nonneg h]))).trans <|
      (mul_le_mul_of_nonneg_left (setIntegral_le_integral hψ_int (Eventually.of_forall hψ_nn))
        (by positivity)).trans hh_tail
  rw [← integral_add_compl measurableSet_closedBall hKψ_int,
    setIntegral_closedBall_dyadic hKψ_int t hh_pos.le N] at hdist_le
  dsimp [ε] at hB0 hsum_le hTail hdist_le; linarith
private lemma ae_tendsto_pk_integral {g : UnitAddCircle → ℝ} (hg : Integrable g volume) :
    ∀ᵐ t : UnitAddCircle ∂volume,
      Tendsto (fun r : ℝ ↦ ∫ s : UnitAddCircle,
        poissonKernel 0 ((r : ℂ) * toC t) (toC s) * g s ∂volume) (𝓝[<] (1 : ℝ)) (𝓝 (g t)) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub
    (μ := (volume : Measure UnitAddCircle)) hg.locallyIntegrable 1] with t ht
  exact tendsto_pk_integral_of_lebesgue hg
    (ht (fun _ : ℝ ↦ t) id tendsto_id (Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦
      mem_closedBall_self (by simp only [id_eq, one_mul]; exact le_of_lt hδ)))
private def radialSeq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)
private lemma radialSeq_pos (n : ℕ) : 0 < radialSeq n := by
  have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  dsimp [radialSeq]; linarith
private lemma radialSeq_lt_one (n : ℕ) : radialSeq n < 1 := sub_lt_self 1 (by positivity)
private lemma tendsto_radialSeq_nhdsLT : Tendsto radialSeq atTop (𝓝[<] (1 : ℝ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
    (Eventually.of_forall radialSeq_lt_one)
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

/-! ### Boundary Hardy realization, radial modulus, and outerness -/

/-- The boundary Hardy function `f_φ ∈ H²(𝕋)` of a Szegő weight `φ`, constructed from the
square-summable Taylor sequence `Complex.szegoCoeff φ` via `TauCeti.hardyBasis`. -/
def szegoHardy (φ : ℝ → ℝ) (hφ : MeasureTheory.IsSzegoWeight φ) : HardySpace :=
  hardyBasis.repr.symm ⟨Complex.szegoCoeff φ, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      Complex.summable_norm_szegoCoeff_sq hφ)⟩
theorem szegoHardy_def (φ : ℝ → ℝ) (hφ : MeasureTheory.IsSzegoWeight φ) :
    szegoHardy φ hφ = hardyBasis.repr.symm ⟨Complex.szegoCoeff φ, memℓp_gen (by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        Complex.summable_norm_szegoCoeff_sq hφ)⟩ := (rfl)
@[simp, grind =]
theorem fourierCoeff_szegoHardy_nat (φ : ℝ → ℝ) (hφ : MeasureTheory.IsSzegoWeight φ) (n : ℕ) :
    AddCircle.fourierCoeff (szegoHardy φ hφ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (n : ℤ) =
      Complex.szegoCoeff φ n := by
  rw [← hardyBasis_repr, szegoHardy_def, LinearIsometryEquiv.apply_symm_apply, lp.coe_mk]
/-- The holomorphic disk function of `TauCeti.szegoHardy φ hφ` agrees on `B(0, 1)` with
`Complex.szegoOuter φ`. -/
theorem diskFunction_szegoHardy (φ : ℝ → ℝ) (hφ : MeasureTheory.IsSzegoWeight φ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (szegoHardy φ hφ).diskFunction z = Complex.szegoOuter φ z := by
  rw [HardySpace.diskFunction_def,
    ← (Complex.hasSum_szegoCoeff hφ.integrableOn_log (mem_ball_zero_iff.mp hz)).tsum_eq]
  exact tsum_congr fun n ↦ by rw [fourierCoeff_szegoHardy_nat]
private lemma integrable_log_equivIoc {φ : ℝ → ℝ} (hφ : MeasureTheory.IsSzegoWeight φ) :
    Integrable (fun s : UnitAddCircle ↦ Real.log (φ (AddCircle.equivIoc 1 0 s))) volume :=
  measurePreserving_equivIoc_unit.integrable_comp_of_integrable
    (g := fun t : ℝ ↦ Real.log (φ t)) (hφ.integrableOn_log.mono_set Set.Ioc_subset_Icc_self)
private lemma intervalIntegral_pk_log_eq {φ : ℝ → ℝ} {z : ℂ} :
    ∫ u : UnitAddCircle,
        poissonKernel 0 z (toC u) * Real.log (φ (AddCircle.equivIoc 1 0 u)) ∂volume =
      ∫ t in (0 : ℝ)..1,
        poissonKernel 0 z (Complex.exp (2 * Real.pi * Complex.I * t)) * Real.log (φ t) := by
  have hpre := (AddCircle.intervalIntegral_preimage 1 0 fun u : UnitAddCircle ↦
    poissonKernel 0 z (toC u) * Real.log (φ (AddCircle.equivIoc 1 0 u))).symm
  have hcongr : (∫ t in (0 : ℝ)..0 + 1, poissonKernel 0 z (toC (t : UnitAddCircle)) *
        Real.log (φ (AddCircle.equivIoc 1 0 (t : UnitAddCircle)))) =
      ∫ t in (0 : ℝ)..0 + 1,
        poissonKernel 0 z (Complex.exp (2 * Real.pi * Complex.I * t)) * Real.log (φ t) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
    rw [Set.uIoc_of_le (by linarith)] at ht
    have heq : (AddCircle.equivIoc 1 0 (t : UnitAddCircle) : ℝ) = t := by
      rw [AddCircle.equivIoc_coe_eq ht]
    rw [toC_coe, heq]
  rw [hpre, hcongr, zero_add]

/-- Boundary modulus identity on `UnitAddCircle`: `‖szegoHardy φ hφ s‖ ^ 2 = φ (equivIoc 1 0 s)`
almost everywhere with respect to normalized Haar measure. -/
theorem ae_norm_szegoHardy_sq {φ : ℝ → ℝ} (hφ : MeasureTheory.IsSzegoWeight φ) :
    ∀ᵐ s : UnitAddCircle ∂AddCircle.haarAddCircle (T := 1),
      ‖(szegoHardy φ hφ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) s‖ ^ 2 =
        φ (AddCircle.equivIoc 1 0 s) := by
  have hae_pos : ∀ᵐ s : UnitAddCircle ∂volume, 0 < φ (AddCircle.equivIoc 1 0 s) :=
    measurePreserving_equivIoc_unit.quasiMeasurePreserving.ae (p := fun t ↦ 0 < φ t)
      (ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hφ.ae_pos)
  obtain ⟨ns, hns_mono, hae_rad⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero
    ((szegoHardy φ hφ).tendsto_eLpNorm_diskFunction_sub.comp
      tendsto_radialSeq_nhdsLT)).exists_seq_tendsto_ae
  refine ae_haar_iff.mpr ?_
  filter_upwards [ae_tendsto_pk_integral (integrable_log_equivIoc hφ), hae_pos,
    ae_haar_iff.mp hae_rad] with s hleb hs_pos hs_rad
  have hseq_L2 : Tendsto
      (fun k ↦ ‖Complex.szegoOuter φ ((radialSeq (ns k) : ℂ) * toC s)‖ ^ 2)
      atTop (𝓝 (‖(szegoHardy φ hφ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) s‖ ^ 2)) :=
    ((hs_rad.norm).pow 2).congr fun _ ↦ by
      rw [diskFunction_szegoHardy φ hφ
        (mul_toC_mem_ball (radialSeq_pos _).le (radialSeq_lt_one _) s)]
  have hseq_pk : Tendsto
      (fun k ↦ ‖Complex.szegoOuter φ ((radialSeq (ns k) : ℂ) * toC s)‖ ^ 2)
      atTop (𝓝 (φ (AddCircle.equivIoc 1 0 s))) := by
    let L_s : ℝ := Real.log (φ (AddCircle.equivIoc 1 0 s))
    have hexp := (Real.continuous_exp.tendsto L_s).comp
      (hleb.comp (tendsto_radialSeq_nhdsLT.comp hns_mono.tendsto_atTop))
    rw [show Real.exp L_s = φ (AddCircle.equivIoc 1 0 s) from Real.exp_log hs_pos] at hexp
    refine hexp.congr fun k ↦ ?_
    have hw := mul_toC_mem_ball (radialSeq_pos (ns k)).le (radialSeq_lt_one (ns k)) s
    dsimp only [Function.comp_apply]
    rw [intervalIntegral_pk_log_eq, ← Complex.norm_szegoOuter_sq_eq_exp_poisson hφ hw]
  exact tendsto_nhds_unique hseq_L2 hseq_pk

/-- Interval `[0, 1]` boundary modulus identity:
`‖(szegoHardy φ hφ) (t : UnitAddCircle)‖ ^ 2 = φ t` almost everywhere on `[0, 1]`. -/
theorem ae_Icc_norm_szegoHardy_sq {φ : ℝ → ℝ} (hφ : MeasureTheory.IsSzegoWeight φ) :
    ∀ᵐ (t : ℝ) ∂MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1),
      ‖(szegoHardy φ hφ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (t : UnitAddCircle)‖ ^ 2 =
        φ t := by
  rw [← (Measure.restrict_congr_set Ioc_ae_eq_Icc :
    volume.restrict (Set.Ioc (0 : ℝ) 1) = volume.restrict (Set.Icc (0 : ℝ) 1))]
  have hae : ∀ᵐ (t : ℝ) ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
      ‖(szegoHardy φ hφ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (t : UnitAddCircle)‖ ^ 2 =
        φ (AddCircle.equivIoc 1 0 (t : UnitAddCircle)) := by
    simpa only [zero_add] using (UnitAddCircle.measurePreserving_mk 0).quasiMeasurePreserving.ae
      (ae_haar_iff.mp (ae_norm_szegoHardy_sq hφ))
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioc] with t ht hmem
  have heq : (AddCircle.equivIoc 1 0 (t : UnitAddCircle) : ℝ) = t := by
    rw [AddCircle.equivIoc_coe_eq (by simpa only [zero_add] using hmem)]
  rw [ht, heq]

private lemma diskFunction_zero_sq_le_exp_add_eps {φ : ℝ → ℝ} (hφ : MeasureTheory.IsSzegoWeight φ)
    {g : HardySpace}
    (hg_norm : ∀ᵐ u : UnitAddCircle ∂μT, ‖(g : L2T) u‖ ^ 2 = φ (AddCircle.equivIoc 1 0 u))
    {ε : ℝ} (hε : 0 < ε) :
    ‖g.diskFunction 0‖ ^ 2 ≤ Real.exp (∫ t in (0 : ℝ)..1, Real.log (φ t + ε)) := by
  have hφε_data := MeasureTheory.isSzegoWeight_of_ae_Icc_ge (φ := fun t ↦ φ t + ε) hε
    (hφ.ae_pos.mono fun _ ht ↦ by linarith)
    (hφ.integrableOn.add (MeasureTheory.integrableOn_const_Icc ε))
  have hφε_inv : MeasureTheory.IsSzegoWeight (fun t ↦ (φ t + ε)⁻¹) := hφε_data.1.inv hφε_data.2
  let qε : HardySpace := szegoHardy (fun t ↦ (φ t + ε)⁻¹) hφε_inv
  have hqε_ae := ae_norm_szegoHardy_sq hφε_inv
  have hae_pos_u : ∀ᵐ u : UnitAddCircle ∂μT, 0 < φ (AddCircle.equivIoc 1 0 u) :=
    ae_haar_iff.mpr (measurePreserving_equivIoc_unit.quasiMeasurePreserving.ae
      (p := fun t ↦ 0 < φ t)
      (ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hφ.ae_pos))
  have hqε_bd : ∀ᵐ u : UnitAddCircle ∂μT, ‖(qε : L2T) u‖ ≤ Real.sqrt (ε⁻¹) := by
    filter_upwards [hqε_ae, hae_pos_u] with u hqu hpu
    rw [← Real.sqrt_sq (norm_nonneg _), hqu]; exact Real.sqrt_le_sqrt (inv_anti₀ hε (by linarith))
  have hmem_inf : MemLp (qε : UnitAddCircle → ℂ) ∞ μT :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) (Real.sqrt (ε⁻¹)) hqε_bd
  let ψε : LinfT := hmem_inf.toLp (qε : UnitAddCircle → ℂ)
  have hψε_mult : ψε ∈ hardyMultiplierAlgebra := (mem_hardyMultiplierAlgebra_iff ψε).mpr fun m hm ↦
    (congrFun (AddCircle.fourierCoeff_congr_ae hmem_inf.coeFn_toLp) m).trans
        (qε.fourierCoeff_eq_zero hm)
  have hψε_e0 : toeplitz ψε (hardyBasis 0) = qε := by
    apply Subtype.ext; apply Lp.ext
    rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hψε_mult]
    filter_upwards [Lp.multiplicationOperator_ae ψε ((hardyBasis 0 : HardySpace) : L2T),
      AddCircle.coeFn_fourierLp (T := 1) 2 0, hmem_inf.coeFn_toLp] with u hmul h0 hto
    rw [hmul, coe_hardyBasis, AddCircle.coe_fourierBasis, Nat.cast_zero, h0,
        AddCircle.fourier_zero, smul_eq_mul,
      mul_one, hto]
  let hε_vec : HardySpace := toeplitz ψε g
  have hh0 : hε_vec.diskFunction 0 =
      Complex.invSzegoOuter (fun t ↦ φ t + ε) 0 * g.diskFunction 0 := by
    rw [diskFunction_toeplitz_apply hψε_mult g (by simp), hψε_e0,
      diskFunction_szegoHardy _ hφε_inv (mem_ball_self zero_lt_one), Complex.szegoOuter_inv_eq]
  have hnorm_le1 : ‖hε_vec‖ ^ 2 ≤ 1 := by
    rw [← Submodule.norm_coe, ← Lp.integral_norm_sq_eq_norm_sq]
    have hcoe := coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hψε_mult g
    have hle_ae : ∀ᵐ u : UnitAddCircle ∂μT, ‖(hε_vec : L2T) u‖ ^ 2 ≤ 1 := by
      filter_upwards [Lp.multiplicationOperator_ae ψε (g : L2T), hmem_inf.coeFn_toLp,
        hqε_ae, hg_norm, hae_pos_u] with u hmul hto hqu hgu hpu
      rw [hcoe]; change ‖(Lp.multiplicationOperator ψε (g : L2T)) u‖ ^ 2 ≤ 1
      rw [hmul, norm_smul, mul_pow, hto, hqu, hgu]
      exact inv_mul_le_one_of_le₀ (by linarith) (by positivity)
    exact (integral_mono_ae (Lp.memLp _).norm.integrable_sq (integrable_const 1) hle_ae).trans_eq
      (by simp)
  have h0_le : ‖hε_vec.diskFunction 0‖ ^ 2 ≤ 1 := by
    rw [HardySpace.diskFunction_apply_zero]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hε_vec.norm_fourierCoeff_le 0) 2).trans hnorm_le1
  rw [hh0, norm_mul, mul_pow, Complex.norm_invSzegoOuter_zero_sq] at h0_le
  have hmul := mul_le_mul_of_nonneg_left h0_le
    (Real.exp_pos (∫ t in (0 : ℝ)..1, Real.log (φ t + ε))).le
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul
private lemma tendsto_exp_integral_log_add_inv {φ : ℝ → ℝ} (hφ : MeasureTheory.IsSzegoWeight φ) :
    Tendsto (fun n : ℕ ↦ Real.exp (∫ t in (0 : ℝ)..1, Real.log (φ t + 1 / ((n : ℝ) + 1))))
      atTop (𝓝 (Real.exp (∫ t in (0 : ℝ)..1, Real.log (φ t)))) := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hφ0 : Integrable φ μ₀ := hφ.integrableOn.mono_set Set.Ioc_subset_Icc_self
  have hlog0 : Integrable (fun t ↦ Real.log (φ t)) μ₀ :=
    hφ.integrableOn_log.mono_set Set.Ioc_subset_Icc_self
  let fn : ℕ → ℝ → ℝ := fun n t ↦ Real.log (φ t + 1 / ((n : ℝ) + 1))
  let bnd : ℝ → ℝ := fun t ↦ |Real.log (φ t)| + |φ t| + 1
  have hbnd_int : Integrable bnd μ₀ := by
    change Integrable (fun t ↦ ‖Real.log (φ t)‖ + ‖φ t‖ + 1) μ₀
    exact (hlog0.norm.add hφ0.norm).add (integrable_const 1)
  have hfn_meas (n : ℕ) : AEStronglyMeasurable (fn n) μ₀ :=
    (Real.measurable_log.comp_aemeasurable (hφ0.aemeasurable.add_const _)).aestronglyMeasurable
  have hae0 : ∀ᵐ t ∂μ₀, 0 < φ t :=
    ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hφ.ae_pos
  have hfn_bd (n : ℕ) : ∀ᵐ t ∂μ₀, ‖fn n t‖ ≤ bnd t := by
    filter_upwards [hae0] with t ht; dsimp [fn, bnd]
    have h1n : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h1n_le : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    rw [abs_of_pos ht]
    rcases le_or_gt (φ t + 1 / ((n : ℝ) + 1)) 1 with hle1 | hgt1
    · rw [abs_of_nonpos (Real.log_nonpos (by positivity) hle1)]
      linarith [Real.log_le_log ht (show φ t ≤ φ t + 1 / ((n : ℝ) + 1) by linarith),
        neg_le_abs (Real.log (φ t))]
    · rw [abs_of_nonneg (Real.log_nonneg hgt1.le)]
      linarith [Real.log_le_sub_one_of_pos (show 0 < φ t + 1 / ((n : ℝ) + 1) by positivity),
        abs_nonneg (Real.log (φ t))]
  have hfn_lim : ∀ᵐ t ∂μ₀, Tendsto (fun n ↦ fn n t) atTop (𝓝 (Real.log (φ t))) := by
    filter_upwards [hae0] with t ht
    exact (Real.continuousAt_log ht.ne').tendsto.comp <| by
      simpa only [add_zero] using (tendsto_const_nhds (x := φ t)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hint_lim := tendsto_integral_of_dominated_convergence bnd hfn_meas hbnd_int hfn_bd hfn_lim
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact (Real.continuous_exp.tendsto _).comp hint_lim

/-- For every Szegő weight `φ`, `TauCeti.szegoHardy φ hφ` is an outer function in
`TauCeti.HardySpace`. -/
theorem isOuterHardy_szegoHardy {φ : ℝ → ℝ} (hφ : MeasureTheory.IsSzegoWeight φ) :
    IsOuterHardy (szegoHardy φ hφ) := by
  let f := szegoHardy φ hφ
  have hf_ne : f ≠ 0 := fun h0 ↦ Complex.szegoOuter_ne_zero φ 0 <| by
    have h0' : f.diskFunction 0 = 0 := by rw [h0, HardySpace.diskFunction_zero]
    rwa [diskFunction_szegoHardy φ hφ (mem_ball_self zero_lt_one)] at h0'
  obtain ⟨b, s, g, hb, hs, hg, hfac⟩ := exists_canonical_factorization hf_ne
  refine isOuterHardy_of_canonical_factorization_const hb hg hfac
    (fun w hw ↦ by rw [diskFunction_szegoHardy φ hφ hw]; exact Complex.szegoOuter_ne_zero φ w) ?_
  have hg_norm_ae : ∀ᵐ u : UnitAddCircle ∂μT, ‖(g : L2T) u‖ ^ 2 = φ (AddCircle.equivIoc 1 0 u) := by
    have h1 : (f : L2T) = Lp.multiplicationOperator b (Lp.multiplicationOperator s (g : L2T)) := by
      rw [hfac, coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra
        hb.isInnerMultiplier.mem_hardyMultiplierAlgebra,
        coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra
          hs.isInnerMultiplier.mem_hardyMultiplierAlgebra]
    filter_upwards [ae_norm_szegoHardy_sq hφ,
      Lp.multiplicationOperator_ae b (Lp.multiplicationOperator s (g : L2T)),
      Lp.multiplicationOperator_ae s (g : L2T), hb.isInnerMultiplier.ae_norm_eq_one,
      hs.isInnerMultiplier.ae_norm_eq_one] with u hf_u hmb hms hb1 hs1
    rw [← hf_u, h1, hmb, hms, norm_smul, norm_smul, hb1, hs1, one_mul, one_mul]
  have hg0_le : ‖g.diskFunction 0‖ ^ 2 ≤ ‖f.diskFunction 0‖ ^ 2 := by
    rw [show ‖f.diskFunction 0‖ ^ 2 = Real.exp (∫ t in (0 : ℝ)..1, Real.log (φ t)) by
      rw [diskFunction_szegoHardy φ hφ (mem_ball_self zero_lt_one), Complex.szegoOuter_zero,
        Complex.norm_of_nonneg (Real.exp_pos _).le, sq, ← Real.exp_add]; congr 1; ring]
    exact ge_of_tendsto (tendsto_exp_integral_log_add_inv hφ) (Eventually.of_forall fun _ ↦
      diskFunction_zero_sq_le_exp_add_eps hφ hg_norm_ae (by positivity))
  let s0 : HardySpace := toeplitz s (hardyBasis 0)
  have hs0_le1 : ‖s0.diskFunction 0‖ ≤ 1 :=
    (norm_diskFunction_toeplitz_hardyBasis_zero_le hs.isInnerMultiplier.mem_hardyMultiplierAlgebra
      (mem_ball_self zero_lt_one)).trans hs.isInnerMultiplier.norm_eq_one.le
  have hb0_le1 : ‖(toeplitz b (hardyBasis 0)).diskFunction 0‖ ≤ 1 :=
    (norm_diskFunction_toeplitz_hardyBasis_zero_le hb.isInnerMultiplier.mem_hardyMultiplierAlgebra
      (mem_ball_self zero_lt_one)).trans hb.isInnerMultiplier.norm_eq_one.le
  have hf0_pos : 0 < ‖f.diskFunction 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr <| by
    rw [diskFunction_szegoHardy φ hφ (mem_ball_self zero_lt_one)]
    exact Complex.szegoOuter_ne_zero φ 0)
  have hf0_fac : f.diskFunction 0 =
      (toeplitz b (hardyBasis 0)).diskFunction 0 * (s0.diskFunction 0 * g.diskFunction 0) := by
    rw [hfac, diskFunction_toeplitz_apply hb.isInnerMultiplier.mem_hardyMultiplierAlgebra _
      (by simp), diskFunction_toeplitz_apply hs.isInnerMultiplier.mem_hardyMultiplierAlgebra _
      (by simp)]
  have hs0_ge1 : 1 ≤ ‖s0.diskFunction 0‖ ^ 2 := by
    have hchain : ‖f.diskFunction 0‖ ^ 2 ≤ ‖s0.diskFunction 0‖ ^ 2 * ‖f.diskFunction 0‖ ^ 2 :=
      calc ‖f.diskFunction 0‖ ^ 2
          = ‖(toeplitz b (hardyBasis 0)).diskFunction 0‖ ^ 2 *
              (‖s0.diskFunction 0‖ ^ 2 * ‖g.diskFunction 0‖ ^ 2) := by
            rw [hf0_fac, norm_mul, norm_mul, mul_pow, mul_pow]
        _ ≤ 1 * (‖s0.diskFunction 0‖ ^ 2 * ‖g.diskFunction 0‖ ^ 2) :=
            mul_le_mul_of_nonneg_right
              (by nlinarith [norm_nonneg ((toeplitz b (hardyBasis 0)).diskFunction 0)])
              (by positivity)
        _ ≤ ‖s0.diskFunction 0‖ ^ 2 * ‖f.diskFunction 0‖ ^ 2 := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left hg0_le (sq_nonneg _)
    nlinarith
  have hs0_eq1 : ‖s0.diskFunction 0‖ = 1 :=
    le_antisymm hs0_le1 (by nlinarith [norm_nonneg (s0.diskFunction 0)])
  have hs0_norm : ‖s0‖ = 1 := by
    rw [show s0 = toeplitz s (hardyBasis 0) from rfl,
      norm_toeplitz_apply_eq_of_isInnerMultiplier hs.isInnerMultiplier, hardyBasis.orthonormal.1 0]
  have hs0_tsum : ∑' n : ℕ, ‖hardyBasis.repr s0 n‖ ^ 2 = 1 := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (hardyBasis.repr s0)
    rw [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map, hs0_norm, one_pow] at h
    simpa only [Real.rpow_two] using h.symm
  have hs0_repr_zero : ‖hardyBasis.repr s0 0‖ ^ 2 = 1 := by
    rw [hardyBasis_repr, Nat.cast_zero, ← HardySpace.diskFunction_apply_zero, hs0_eq1, one_pow]
  have hs0_succ (k : ℕ) : hardyBasis.repr s0 (k + 1) = 0 := by
    have hsum : Summable fun n : ℕ ↦ ‖hardyBasis.repr s0 n‖ ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp (hardyBasis.repr s0)).summable (by norm_num)
    have hsub := hsum.sum_le_tsum ({0, k + 1} : Finset ℕ) fun _ _ ↦ sq_nonneg _
    rw [Finset.sum_pair (Nat.zero_ne_add_one k), hs0_repr_zero] at hsub
    have hpair := hsub.trans_eq hs0_tsum
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith [hpair]) (sq_nonneg _)))
  let u : Circle := ⟨s0.diskFunction 0, mem_sphere_zero_iff_norm.mpr hs0_eq1⟩
  refine ⟨u, eq_of_eqOn_diskFunction_toeplitz hs.isInnerMultiplier.mem_hardyMultiplierAlgebra
    (Subalgebra.smul_mem hardyMultiplierAlgebra (one_mem _) (u : ℂ)) fun w _ ↦ ?_⟩
  have hs0_const : s0.diskFunction w = (u : ℂ) := by
    rw [HardySpace.diskFunction_def, tsum_eq_single 0 fun n hn ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [← hardyBasis_repr, hs0_succ k, zero_mul]]
    rw [pow_zero, mul_one, Nat.cast_zero, ← HardySpace.diskFunction_apply_zero]
  rw [hs0_const, show ((u : ℂ) • (1 : LinfT)) = algebraMap ℂ LinfT (u : ℂ) from
    (Algebra.algebraMap_eq_smul_one (u : ℂ)).symm, toeplitz_algebraMap, smul_apply,
    ContinuousLinearMap.id_apply, HardySpace.diskFunction_smul, HardySpace.diskFunction_hardyBasis,
    pow_zero, mul_one]
end MeasureTheory

/-! ### Szegő's autocorrelation theorem and the dual `φ⁻¹` theorem -/

namespace Complex
open _root_.Complex
/-- **Szegő's Autocorrelation Theorem.** For every Szegő weight `φ` and `k : ℕ`,
`∑_{m=0}^∞ conj(c_m) * c_{m + k} = ∫ t in 0..1, e^{-2πikt} φ(t)`. -/
theorem hasSum_conj_szegoCoeff_mul {φ : ℝ → ℝ} (hφ : MeasureTheory.IsSzegoWeight φ) (k : ℕ) :
    HasSum (fun m : ℕ ↦ starRingEnd ℂ (szegoCoeff φ m) * szegoCoeff φ (m + k))
      (∫ t in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t) * (φ t : ℂ)) := by
  let f : TauCeti.HardySpace := MeasureTheory.szegoHardy φ hφ
  have hshift_repr (r : ℕ) :
      TauCeti.hardyBasis.repr ((TauCeti.hardyShift ^ k) f) r =
        if k ≤ r then szegoCoeff φ (r - k) else 0 := by
    rw [TauCeti.hardyBasis_repr, TauCeti.hardyShift_pow,
      TauCeti.coe_toeplitz_fourierLp_natCast_apply, TauCeti.fourierCoeff_fourierLp_smul]
    split_ifs with hkr
    · rw [show ((r : ℤ) - (k : ℤ)) = ((r - k : ℕ) : ℤ) by omega,
        MeasureTheory.fourierCoeff_szegoHardy_nat]
    · exact f.fourierCoeff_eq_zero (by omega)
  have hhasSum_inner : HasSum (fun m : ℕ ↦ starRingEnd ℂ (szegoCoeff φ m) * szegoCoeff φ (m + k))
      ⟪(TauCeti.hardyShift ^ k) f, f⟫_ℂ := by
    have hl2 := lp.hasSum_inner (𝕜 := ℂ) (TauCeti.hardyBasis.repr ((TauCeti.hardyShift ^ k) f))
      (TauCeti.hardyBasis.repr f)
    rw [LinearIsometryEquiv.inner_map_map] at hl2
    have hl2' : HasSum (fun r : ℕ ↦
        starRingEnd ℂ (if k ≤
            r then szegoCoeff φ (r - k) else 0) * AddCircle.fourierCoeff (f : L2T) (r : ℤ))
        ⟪(TauCeti.hardyShift ^ k) f, f⟫_ℂ := hl2.congr_fun fun r ↦ by
      change _ = ⟪TauCeti.hardyBasis.repr ((TauCeti.hardyShift ^ k) f) r,
        TauCeti.hardyBasis.repr f r⟫_ℂ
      rw [hshift_repr r, TauCeti.hardyBasis_repr, RCLike.inner_apply, mul_comm]
    have hl2'' := ((add_left_injective k).hasSum_iff fun r hr ↦ by
      have hlt : r < k := not_le.mp fun hkr ↦ hr ⟨r - k, Nat.sub_add_cancel hkr⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hlt)), map_zero, zero_mul]).mpr hl2'
    refine hl2''.congr_fun fun m ↦ ?_; dsimp only [Function.comp_apply]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.le_add_left k m) h),
      Nat.add_sub_cancel, MeasureTheory.fourierCoeff_szegoHardy_nat]
  refine hhasSum_inner.trans_eq ?_
  have hL2 : ⟪(TauCeti.hardyShift ^ k) f, f⟫_ℂ =
      ∫ s : UnitAddCircle, inner ℂ (((TauCeti.hardyShift ^ k) f : L2T) s) ((f : L2T) s) ∂μT := by
    rw [← TauCeti.hardySubmodule.subtypeₗᵢ.inner_map_map, L2.inner_def]; rfl
  have hint_eq : ∫ s : UnitAddCircle,
      inner ℂ (((TauCeti.hardyShift ^ k) f : L2T) s) ((f : L2T) s) ∂μT =
      ∫ s : UnitAddCircle,
        starRingEnd ℂ (AddCircle.fourier (T :=
            1) (k : ℤ) s) * (φ (AddCircle.equivIoc 1 0 s) : ℂ) ∂μT := by
    refine integral_congr_ae ?_
    have hshift_coe : ((TauCeti.hardyShift ^ k) f : L2T) =
        Lp.multiplicationOperator (AddCircle.fourierLp (T := 1) ∞ (k : ℤ)) (f : L2T) := by
      rw [TauCeti.hardyShift_pow, TauCeti.coe_toeplitz_fourierLp_natCast_apply,
        Lp.multiplicationOperator_apply]
    filter_upwards [Lp.multiplicationOperator_ae (AddCircle.fourierLp (T := 1) ∞ (k : ℤ)) (f : L2T),
      AddCircle.coeFn_fourierLp (T := 1) ∞ (k : ℤ), MeasureTheory.ae_norm_szegoHardy_sq hφ] with
      s hmul hfour hmod
    rw [hshift_coe, RCLike.inner_apply, hmul, smul_eq_mul, map_mul, hfour, mul_comm ((f : L2T) s),
      mul_assoc, show starRingEnd ℂ ((f : L2T) s) * (f : L2T) s =
        (f : L2T) s * starRingEnd ℂ ((f : L2T) s) by ring,
      Complex.mul_conj', ← ofReal_pow, hmod]
  rw [hL2, hint_eq, ← haar_vol]
  have hint1 := (AddCircle.intervalIntegral_preimage 1 0 fun s : UnitAddCircle ↦
    starRingEnd ℂ (AddCircle.fourier (T := 1) (k : ℤ) s) * (φ (AddCircle.equivIoc 1 0 s) : ℂ)).symm
  have hcongr : (∫ t in (0 : ℝ)..0 + 1,
        starRingEnd ℂ (AddCircle.fourier (T := 1) (k : ℤ) (t : UnitAddCircle)) *
          (φ (AddCircle.equivIoc 1 0 (t : UnitAddCircle)) : ℂ)) =
      ∫ t in (0 : ℝ)..0 + 1,
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t) * (φ t : ℂ) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
    rw [Set.uIoc_of_le (by linarith)] at ht
    have heq : (AddCircle.equivIoc 1 0 (t : UnitAddCircle) : ℝ) = t := by
      rw [AddCircle.equivIoc_coe_eq ht]
    rw [heq, AddCircle.fourier_coe_apply, ofReal_one, div_one, ← Complex.exp_conj]
    congr 2; simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
    push_cast; ring
  rw [hint1, hcongr, zero_add]

/-- Parseval total-mass identity for `Complex.szegoCoeff`:
`∑' m : ℕ, ‖szegoCoeff φ m‖ ^ 2 = ∫ t in 0..1, φ t`. -/
theorem tsum_norm_szegoCoeff_sq {φ : ℝ → ℝ} (hφ : MeasureTheory.IsSzegoWeight φ) :
    ∑' m : ℕ, ‖szegoCoeff φ m‖ ^ 2 = ∫ t in (0 : ℝ)..1, φ t := by
  have h0 := (hasSum_conj_szegoCoeff_mul hφ 0).tsum_eq
  simp only [add_zero, Complex.conj_mul', Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
    one_mul, intervalIntegral.integral_ofReal] at h0
  exact Complex.ofReal_injective (by simpa only [ofReal_tsum, ofReal_pow] using h0)
/-- Square-summability of `Complex.invSzegoCoeff φ` when `φ` is a Szegő weight with
`(φ ·)⁻¹ ∈ L¹([0, 1])`. -/
theorem summable_norm_invSzegoCoeff_sq {φ : ℝ → ℝ} (hφ : MeasureTheory.IsSzegoWeight φ)
    (hinv : MeasureTheory.IntegrableOn (fun t ↦ (φ t)⁻¹) (Set.Icc (0 : ℝ) 1)) :
    Summable fun n : ℕ ↦ ‖invSzegoCoeff φ n‖ ^ 2 := by
  simpa only [szegoCoeff_inv_eq] using summable_norm_szegoCoeff_sq (hφ.inv hinv)
/-- Parseval identity for `Complex.invSzegoCoeff φ` under `(φ ·)⁻¹ ∈ L¹([0, 1])`:
`∑' n : ℕ, ‖invSzegoCoeff φ n‖ ^ 2 = ∫ t in 0..1, (φ t)⁻¹`. -/
theorem tsum_norm_invSzegoCoeff_sq {φ : ℝ → ℝ} (hφ : MeasureTheory.IsSzegoWeight φ)
    (hinv : MeasureTheory.IntegrableOn (fun t ↦ (φ t)⁻¹) (Set.Icc (0 : ℝ) 1)) :
    ∑' n : ℕ, ‖invSzegoCoeff φ n‖ ^ 2 = ∫ t in (0 : ℝ)..1, (φ t)⁻¹ := by
  simpa only [szegoCoeff_inv_eq] using tsum_norm_szegoCoeff_sq (hφ.inv hinv)
/-- Dual autocorrelation identity for `Complex.invSzegoCoeff φ` under `(φ ·)⁻¹ ∈ L¹([0, 1])`. -/
theorem hasSum_conj_invSzegoCoeff_mul {φ : ℝ → ℝ} (hφ : MeasureTheory.IsSzegoWeight φ)
    (hinv : MeasureTheory.IntegrableOn (fun t ↦ (φ t)⁻¹) (Set.Icc (0 : ℝ) 1)) (n : ℕ) :
    HasSum (fun m : ℕ ↦ starRingEnd ℂ (invSzegoCoeff φ m) * invSzegoCoeff φ (n + m))
      (∫ t in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * t) * ((φ t)⁻¹ : ℂ)) := by
  simpa only [ofReal_inv] using (hasSum_conj_szegoCoeff_mul (hφ.inv hinv) n).congr_fun fun m ↦ by
    rw [szegoCoeff_inv_eq, szegoCoeff_inv_eq, Nat.add_comm m n]
end Complex
end HardyAndAutocorrelation

end PaperLib

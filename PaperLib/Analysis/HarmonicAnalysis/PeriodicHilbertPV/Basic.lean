module

public import PaperLib.Analysis.Fourier.TruncatedHilbert
public import PaperLib.Analysis.Holder.PeriodicHilbert
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import PaperLib.Analysis.SpecialFunctions.ComplexSinc
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.MeasureTheory.Measure.Haar.Unique

import all PaperLib.Analysis.Holder.PeriodicHilbert

/-!
# Pointwise Cauchy Principal-Value `2π`-Periodic Hilbert Transform

Pointwise Cauchy principal-value `2π`-periodic Hilbert transform on singular $L^1$ functions,
extending `MeasureTheory.HasCauchyPV` / `MeasureTheory.cauchyPV`
(`PaperLib.Analysis.Fourier.TruncatedHilbert`) and connecting to
`TauCeti.PeriodicHolderSpace.periodicHilbertFun` (`PaperLib.Analysis.Holder.PeriodicHilbert`).

## Main declarations

* `PaperLib.MeasureTheory.cotHalfSubInv` (`_def`, `_zero`, `_of_ne_zero`, `_neg`,
  `_eq_deriv_sinc_div`, `contDiffOn_cotHalfSubInv`, `hasSum_cotHalfSubInv`,
  `abs_cotHalfSubInv_term_le`): cotangent Mittag-Leffler correction kernel.
* `PaperLib.MeasureTheory.periodicHilbertPVTrunc`, `PaperLib.MeasureTheory.HasPeriodicHilbertPV`,
  `PaperLib.MeasureTheory.periodicHilbertPV` (`_def`, `unique`, `const`, `zero`, `neg`, `smul`,
  `add`, `sub`, `congr_ae`, `periodic_add`, `periodic_periodicHilbertPV`, `neg_arg_of_even`,
  `neg_arg_of_odd`): pointwise Cauchy PV `2π`-periodic Hilbert transform.
* `PaperLib.MeasureTheory.periodicHilbertCorrection` (`_def`,
  `contDiffOn_periodicHilbertCorrection`, `_neg_of_even`, `_neg_of_odd`),
  `PaperLib.MeasureTheory.hasPeriodicHilbertPV_iff_hasCauchyPV`,
  `PaperLib.MeasureTheory.periodicHilbertPV_eq_cauchyPV_add_correction`,
  `PaperLib.MeasureTheory.tendsto_periodicHilbert_series`,
  `PaperLib.MeasureTheory.hasPeriodicHilbertPV_of_differentiableAt`: smooth correction, `(-π, π)`
  decomposition, Mittag-Leffler series, and differentiable-point existence.
* `PaperLib.MeasureTheory.hasPeriodicHilbertPV_of_periodicHolder`,
  `PaperLib.MeasureTheory.periodicHilbertPV_eq_neg_periodicHilbertFun`,
  `PaperLib.MeasureTheory.hasPeriodicHilbertPV_cos_mul`,
  `PaperLib.MeasureTheory.periodicHilbertPV_cos_mul`,
  `PaperLib.MeasureTheory.hasPeriodicHilbertPV_sin_mul`,
  `PaperLib.MeasureTheory.periodicHilbertPV_sin_mul`,
  `PaperLib.MeasureTheory.periodicHilbertPV_cos_one_ne_zero`,
  `PaperLib.MeasureTheory.periodicHilbertPV_const_one_eq_zero`: `PeriodicHolderSpace` bridge and
  modes.

## References

* Spencer Locke, Dmitry E. Pelinovsky, *Peaked Stokes waves as solutions of Babenko's equation*,
  arXiv:2410.20452 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval NNReal

namespace PaperLib.MeasureTheory

/-! ### 1. Cotangent Mittag-Leffler Correction Kernel -/

section CotHalfSubInv

private lemma real_cot_neg (x : ℝ) : Real.cot (-x) = -Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]

private lemma real_cot_add_pi (x : ℝ) : Real.cot (x + Real.pi) = Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_add_pi, Real.sin_add_pi,
    neg_div_neg_eq]

private lemma integral_set_neg_eq {S : Set ℝ} (hS : MeasurableSet S)
    (hS_symm : ∀ t : ℝ, -t ∈ S ↔ t ∈ S) (f : ℝ → ℝ) : ∫ t in S, f (-t) = ∫ t in S, f t := by
  rw [← integral_indicator hS, ← integral_indicator hS,
    ← integral_sub_left_eq_self (S.indicator fun t ↦ f (-t)) volume 0]
  congr 1; funext t; rw [zero_sub]
  by_cases ht : t ∈ S
  · rw [indicator_of_mem ((hS_symm t).mpr ht), indicator_of_mem ht, neg_neg]
  · rw [indicator_of_notMem (mt (hS_symm t).mp ht), indicator_of_notMem ht]

private lemma integral_set_eq_zero_of_odd {S : Set ℝ} (hS : MeasurableSet S)
    (hS_symm : ∀ t : ℝ, -t ∈ S ↔ t ∈ S) {f : ℝ → ℝ} (hf : ∀ t, f (-t) = -f t) :
    ∫ t in S, f t = 0 := by
  have h1 := integral_set_neg_eq hS hS_symm f
  have h2 : ∫ t in S, f (-t) = -(∫ t in S, f t) := by simp_rw [hf, integral_neg]
  linarith

/-- Cotangent Mittag-Leffler correction kernel
`(1 / 2) * Real.cot (z / 2) - 1 / z` for `z ≠ 0` and `0` at `z = 0`. -/
@[expose] noncomputable def cotHalfSubInv (z : ℝ) : ℝ :=
  if z = 0 then 0 else (1 / 2) * Real.cot (z / 2) - 1 / z

/-- Definitional expansion of `PaperLib.MeasureTheory.cotHalfSubInv`. -/
theorem cotHalfSubInv_def (z : ℝ) :
    cotHalfSubInv z = if z = 0 then 0 else (1 / 2) * Real.cot (z / 2) - 1 / z := rfl

@[simp, grind =] theorem cotHalfSubInv_zero : cotHalfSubInv 0 = 0 := by simp [cotHalfSubInv]

/-- Away from `0`, `cotHalfSubInv z = (1 / 2) * Real.cot (z / 2) - 1 / z`. -/
theorem cotHalfSubInv_of_ne_zero {z : ℝ} (hz : z ≠ 0) :
    cotHalfSubInv z = (1 / 2) * Real.cot (z / 2) - 1 / z := by simp [cotHalfSubInv, hz]

@[simp, grind =] theorem cotHalfSubInv_neg (z : ℝ) : cotHalfSubInv (-z) = -cotHalfSubInv z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [cotHalfSubInv_of_ne_zero (neg_ne_zero.mpr hz), cotHalfSubInv_of_ne_zero hz,
      neg_div, real_cot_neg, div_neg]; ring

/-- Smooth quotient representation of `cotHalfSubInv` on `(-2π, 2π)` via `Real.sinc`:
`cotHalfSubInv z = (1 / 2) * deriv Real.sinc (z / 2) / Real.sinc (z / 2)`. -/
theorem cotHalfSubInv_eq_deriv_sinc_div {z : ℝ} (hz : z ∈ Ioo (-(2 * Real.pi)) (2 * Real.pi)) :
    cotHalfSubInv z = (1 / 2) * deriv Real.sinc (z / 2) / Real.sinc (z / 2) := by
  by_cases hz0 : z = 0
  · subst hz0; simp [PaperLib.Real.deriv_sinc_zero]
  · set w : ℝ := z / 2
    have hw : w ≠ 0 := div_ne_zero hz0 two_ne_zero
    have hw_abs : |w| < Real.pi :=
      abs_lt.mpr ⟨by dsimp [w]; linarith [hz.1], by dsimp [w]; linarith [hz.2]⟩
    have hsin : Real.sin w ≠ 0 := fun h0 ↦
      (Real.sinc_pos hw_abs).ne' (by rw [Real.sinc_of_ne_zero hw, h0, zero_div])
    have hderiv_sinc : deriv Real.sinc w = (Real.cos w * w - Real.sin w) / w ^ 2 := by
      simpa using (((Real.hasDerivAt_sin w).div (hasDerivAt_id w) hw).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_ne.mem_nhds hw) fun _ ht ↦ Real.sinc_of_ne_zero ht)).deriv
    rw [cotHalfSubInv_of_ne_zero hz0, hderiv_sinc, Real.sinc_of_ne_zero hw,
      Real.cot_eq_cos_div_sin, show z = 2 * w by dsimp [w]; ring]
    field_simp [hw, hsin]

/-- `cotHalfSubInv` is $C^\infty$-smooth on the open interval `(-2π, 2π)`. -/
theorem contDiffOn_cotHalfSubInv :
    ContDiffOn ℝ (⊤ : ℕ∞) cotHalfSubInv (Ioo (-(2 * Real.pi)) (2 * Real.pi)) := by
  have hsinc_top : ContDiff ℝ (⊤ : ℕ∞) Real.sinc := PaperLib.Real.contDiff_sinc.of_le le_top
  refine (((contDiff_const.mul ((contDiff_infty_iff_deriv.mp hsinc_top).2.comp
    (contDiff_id.div_const 2))).contDiffOn).div
      ((hsinc_top.comp (contDiff_id.div_const 2)).contDiffOn) fun z hz ↦ ?_).congr
      fun _ hz ↦ cotHalfSubInv_eq_deriv_sinc_div hz
  exact (Real.sinc_pos (abs_lt.mpr ⟨by dsimp; linarith [hz.1], by dsimp; linarith [hz.2]⟩)).ne'

/-- Exact Mittag-Leffler partial-fraction series of `cotHalfSubInv` on `(-2π, 2π)`. -/
theorem hasSum_cotHalfSubInv {z : ℝ} (hz : z ∈ Ioo (-(2 * Real.pi)) (2 * Real.pi)) :
    HasSum (fun n : ℕ+ ↦ 1 / (z + 2 * Real.pi * n) + 1 / (z - 2 * Real.pi * n))
      (cotHalfSubInv z) := by
  by_cases hz0 : z = 0
  · subst hz0; simp [cotHalfSubInv_zero, hasSum_zero]
  · set x : ℂ := ((z / (2 * Real.pi) : ℝ) : ℂ)
    have hx_compl : x ∈ Complex.integerComplement := by
      rintro ⟨m, hm⟩
      have hre : (m : ℝ) = z / (2 * Real.pi) := by
        simpa only [x, Complex.intCast_re, Complex.ofReal_re] using congrArg Complex.re hm
      have hlt1 : z / (2 * Real.pi) < 1 := (div_lt_one Real.two_pi_pos).mpr hz.2
      have hgt1 : -1 < z / (2 * Real.pi) := (lt_div_iff₀ Real.two_pi_pos).mpr (by linarith [hz.1])
      have hm0 : m = 0 := by
        rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
        · linarith [show (m : ℝ) ≤ -1 by exact_mod_cast Int.le_sub_one_of_lt hm_neg]
        · rfl
        · linarith [show (1 : ℝ) ≤ m by exact_mod_cast Int.add_one_le_of_lt hm_pos]
      subst hm0; simp only [Int.cast_zero] at hre
      exact hz0 (div_eq_zero_iff.mp hre.symm |>.resolve_right Real.two_pi_pos.ne')
    have hhasC : HasSum (fun n : ℕ+ ↦ 1 / (x - n) + 1 / (x + n))
        (↑Real.pi * Complex.cot (↑Real.pi * x) - 1 / x) := by
      have hinj : Function.Injective (fun n : ℕ+ ↦ (n : ℕ) - 1) := fun a b h ↦ Subtype.ext <| by
        have h' := congrArg (· + 1) h
        rwa [Nat.sub_add_cancel a.pos, Nat.sub_add_cancel b.pos] at h'
      rw [show (↑Real.pi * Complex.cot (↑Real.pi * x) - 1 / x) =
          ∑' n : ℕ+, (1 / (x - n) + 1 / (x + n)) by rw [cot_series_rep hx_compl]; ring]
      exact (((summable_cotTerm hx_compl).comp_injective hinj).congr fun n ↦ by
        simp only [Function.comp_apply, cotTerm, show (((n : ℕ) - 1 : ℕ) : ℂ) + 1 = n by
          exact_mod_cast Nat.sub_add_cancel n.pos]).hasSum
    have hhasR := (hhasC.mul_left (1 / (2 * Real.pi : ℂ))).map Complex.reCLM
      Complex.reCLM.continuous
    have hpiC : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    rw [show Complex.reCLM
        ((1 / (2 * Real.pi : ℂ)) * (↑Real.pi * Complex.cot (↑Real.pi * x) - 1 / x)) =
          cotHalfSubInv z by
      rw [Complex.reCLM_apply, mul_sub,
        show (↑Real.pi : ℂ) * x = ((z / 2 : ℝ) : ℂ) by dsimp [x]; push_cast; field_simp,
        ← Complex.ofReal_cot,
        show (1 / (2 * Real.pi : ℂ)) * ((Real.pi : ℂ) * (Real.cot (z / 2) : ℂ)) =
          (((1 / 2) * Real.cot (z / 2) : ℝ) : ℂ) by push_cast; field_simp,
        show (1 / (2 * Real.pi : ℂ)) * (1 / x) = 1 / (z : ℂ) by
          dsimp [x]; push_cast; field_simp [Real.pi_ne_zero, hz0],
        cotHalfSubInv_of_ne_zero hz0]; norm_cast] at hhasR
    refine hhasR.congr_fun fun n ↦ ?_
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast n.pos
    have haddC : (z : ℂ) + 2 * Real.pi * n ≠ 0 := by
      exact_mod_cast (by nlinarith [Real.pi_pos, hz.1] : z + 2 * Real.pi * n ≠ 0)
    have hsubC : (z : ℂ) - 2 * Real.pi * n ≠ 0 := by
      exact_mod_cast (by nlinarith [Real.pi_pos, hz.2] : z - 2 * Real.pi * n ≠ 0)
    have htermC : (1 / (2 * Real.pi : ℂ)) * (1 / (x - n) + 1 / (x + n)) =
        (((1 / (z + 2 * Real.pi * n) + 1 / (z - 2 * Real.pi * n) : ℝ)) : ℂ) := by
      rw [show x - n = ((z - 2 * Real.pi * n : ℝ) : ℂ) / (2 * Real.pi) by
          dsimp [x]; push_cast; field_simp,
        show x + n = ((z + 2 * Real.pi * n : ℝ) : ℂ) / (2 * Real.pi) by
          dsimp [x]; push_cast; field_simp]
      push_cast; field_simp [hpiC, haddC, hsubC]; ring
    simp only [Function.comp_apply, Complex.reCLM_apply, htermC, Complex.ofReal_re]

/-- Uniform majorant for the Mittag-Leffler summands of `cotHalfSubInv` on `|z| ≤ R < 2π`. -/
theorem abs_cotHalfSubInv_term_le {R z : ℝ} (hR₀ : 0 < R) (hR₁ : R < 2 * Real.pi)
    (hz : |z| ≤ R) (n : ℕ+) :
    |1 / (z + 2 * Real.pi * n) + 1 / (z - 2 * Real.pi * n)| ≤
      2 * R / ((2 * Real.pi * n) ^ 2 - R ^ 2) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast n.pos
  have hpi_n : R < 2 * Real.pi * n := by nlinarith [Real.pi_pos]
  have hza : |z| < 2 * Real.pi * n := hz.trans_lt hpi_n
  have hz_abs : z ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by simpa [abs_of_pos hR₀] using hz)
  have hden_pos : 0 < (2 * Real.pi * n) ^ 2 - R ^ 2 := by nlinarith
  have hden_z : 0 < (2 * Real.pi * n) ^ 2 - z ^ 2 := by linarith
  have hadd_ne : z + 2 * Real.pi * n ≠ 0 := by linarith [abs_lt.mp hza]
  have hsub_ne : z - 2 * Real.pi * n ≠ 0 := by linarith [abs_lt.mp hza]
  rw [show 1 / (z + 2 * Real.pi * n) + 1 / (z - 2 * Real.pi * n) =
      -(2 * z) / ((2 * Real.pi * n) ^ 2 - z ^ 2) by
    rw [div_add_div _ _ hadd_ne hsub_ne, div_eq_div_iff (mul_ne_zero hadd_ne hsub_ne) hden_z.ne']
    ring, abs_div, abs_neg, abs_mul, abs_of_pos two_pos, abs_of_pos hden_z]
  exact div_le_div₀ (by positivity) (by linarith) hden_pos (by linarith)

end CotHalfSubInv

/-! ### 2. Pointwise Cauchy Principal-Value `2π`-Periodic Hilbert Transform -/

section PeriodicHilbertPV

/-- Symmetrically truncated `2π`-periodic Hilbert transform of `f` at point `u` and inner cutoff
`η`: `(2π)⁻¹ * ∫_{η < |t| < π} f(u + t) cot(t / 2) dt`. -/
@[expose] noncomputable def periodicHilbertPVTrunc (f : ℝ → ℝ) (u η : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ t in {t : ℝ | η < |t| ∧ |t| < Real.pi}, f (u + t) * Real.cot (t / 2)

/-- Definitional expansion of `PaperLib.MeasureTheory.periodicHilbertPVTrunc`. -/
theorem periodicHilbertPVTrunc_def (f : ℝ → ℝ) (u η : ℝ) :
    periodicHilbertPVTrunc f u η =
      (2 * Real.pi)⁻¹ * ∫ t in {t : ℝ | η < |t| ∧ |t| < Real.pi}, f (u + t) * Real.cot (t / 2) :=
  rfl

/-- `HasPeriodicHilbertPV f u L` holds when the pointwise `2π`-periodic Cauchy principal-value
Hilbert transform of `f` at `u` exists and equals `L`. -/
@[expose] def HasPeriodicHilbertPV (f : ℝ → ℝ) (u L : ℝ) : Prop :=
  Tendsto (periodicHilbertPVTrunc f u) (𝓝[>] 0) (𝓝 L)

/-- Definitional expansion of `PaperLib.MeasureTheory.HasPeriodicHilbertPV`. -/
theorem hasPeriodicHilbertPV_def (f : ℝ → ℝ) (u L : ℝ) :
    HasPeriodicHilbertPV f u L ↔ Tendsto (periodicHilbertPVTrunc f u) (𝓝[>] 0) (𝓝 L) := Iff.rfl

/-- Pointwise Cauchy principal-value `2π`-periodic Hilbert transform of `f` at `u`, matching the
Fourier multiplier `+i * sgn(k)` (`H(cos(k·))(u) = -sin(ku)` and `H(sin(k·))(u) = cos(ku)`). -/
@[expose] noncomputable def periodicHilbertPV (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  limUnder (𝓝[>] 0) (periodicHilbertPVTrunc f u)

/-- Definitional expansion of `PaperLib.MeasureTheory.periodicHilbertPV`. -/
theorem periodicHilbertPV_def (f : ℝ → ℝ) (u : ℝ) :
    periodicHilbertPV f u = limUnder (𝓝[>] 0) (periodicHilbertPVTrunc f u) := rfl

/-- If `HasPeriodicHilbertPV f u L`, then `periodicHilbertPV f u = L`. -/
theorem HasPeriodicHilbertPV.periodicHilbertPV_eq {f : ℝ → ℝ} {u L : ℝ}
    (h : HasPeriodicHilbertPV f u L) : periodicHilbertPV f u = L := h.limUnder_eq

/-- Uniqueness of the pointwise periodic Hilbert principal value. -/
theorem HasPeriodicHilbertPV.unique {f : ℝ → ℝ} {u L₁ L₂ : ℝ}
    (h₁ : HasPeriodicHilbertPV f u L₁) (h₂ : HasPeriodicHilbertPV f u L₂) : L₁ = L₂ :=
  tendsto_nhds_unique h₁ h₂

private lemma measurableSet_annulus_abs_lt (η : ℝ) :
    MeasurableSet {t : ℝ | η < |t| ∧ |t| < Real.pi} :=
  ((isOpen_lt continuous_const continuous_abs).inter
    (isOpen_lt continuous_abs continuous_const)).measurableSet

/-- Constant functions have periodic Hilbert principal value `0` everywhere. -/
theorem HasPeriodicHilbertPV.const (c u : ℝ) : HasPeriodicHilbertPV (fun _ ↦ c) u 0 :=
  tendsto_const_nhds.congr fun η ↦ by
    rw [periodicHilbertPVTrunc_def, integral_set_eq_zero_of_odd (measurableSet_annulus_abs_lt η)
      (fun t ↦ by simp [abs_neg]) (fun t ↦ by rw [neg_div, real_cot_neg, mul_neg]), mul_zero]

@[simp] theorem periodicHilbertPV_const (c u : ℝ) : periodicHilbertPV (fun _ ↦ c) u = 0 :=
  (HasPeriodicHilbertPV.const c u).periodicHilbertPV_eq

/-- The zero function has periodic Hilbert principal value `0` everywhere. -/
theorem HasPeriodicHilbertPV.zero (u : ℝ) : HasPeriodicHilbertPV (0 : ℝ → ℝ) u 0 :=
  HasPeriodicHilbertPV.const 0 u

@[simp] theorem periodicHilbertPV_zero (u : ℝ) : periodicHilbertPV (0 : ℝ → ℝ) u = 0 :=
  (HasPeriodicHilbertPV.zero u).periodicHilbertPV_eq

/-- Negation of a pointwise periodic Hilbert principal value. -/
theorem HasPeriodicHilbertPV.neg {f : ℝ → ℝ} {u L : ℝ} (h : HasPeriodicHilbertPV f u L) :
    HasPeriodicHilbertPV (fun x ↦ -f x) u (-L) :=
  (Filter.Tendsto.neg h).congr fun _ ↦ by
    simp only [periodicHilbertPVTrunc_def, neg_mul, integral_neg, mul_neg]

/-- Scalar multiplication of a pointwise periodic Hilbert principal value. -/
theorem HasPeriodicHilbertPV.smul (c : ℝ) {f : ℝ → ℝ} {u L : ℝ}
    (h : HasPeriodicHilbertPV f u L) : HasPeriodicHilbertPV (fun x ↦ c * f x) u (c * L) :=
  (h.const_mul c).congr fun _ ↦ by
    simp only [periodicHilbertPVTrunc_def, mul_assoc, integral_const_mul]; ring

/-- Additivity of `HasPeriodicHilbertPV` under eventual integrability on the excised sets
`{t : ℝ | η < |t| ∧ |t| < π}`. -/
theorem HasPeriodicHilbertPV.add {f g : ℝ → ℝ} {u L₁ L₂ : ℝ}
    (hf : HasPeriodicHilbertPV f u L₁) (hg : HasPeriodicHilbertPV g u L₂)
    (hf_int : ∀ᶠ η in 𝓝[>] 0,
      IntegrableOn (fun t ↦ f (u + t) * Real.cot (t / 2)) {t : ℝ | η < |t| ∧ |t| < Real.pi})
    (hg_int : ∀ᶠ η in 𝓝[>] 0,
      IntegrableOn (fun t ↦ g (u + t) * Real.cot (t / 2)) {t : ℝ | η < |t| ∧ |t| < Real.pi}) :
    HasPeriodicHilbertPV (fun x ↦ f x + g x) u (L₁ + L₂) :=
  (Filter.Tendsto.add hf hg).congr' <| (hf_int.and hg_int).mono fun _ ⟨hfi, hgi⟩ ↦ by
    simp only [periodicHilbertPVTrunc_def, add_mul]; rw [integral_add hfi hgi, mul_add]

/-- Subtractivity of `HasPeriodicHilbertPV` under eventual integrability on the excised sets
`{t : ℝ | η < |t| ∧ |t| < π}`. -/
theorem HasPeriodicHilbertPV.sub {f g : ℝ → ℝ} {u L₁ L₂ : ℝ}
    (hf : HasPeriodicHilbertPV f u L₁) (hg : HasPeriodicHilbertPV g u L₂)
    (hf_int : ∀ᶠ η in 𝓝[>] 0,
      IntegrableOn (fun t ↦ f (u + t) * Real.cot (t / 2)) {t : ℝ | η < |t| ∧ |t| < Real.pi})
    (hg_int : ∀ᶠ η in 𝓝[>] 0,
      IntegrableOn (fun t ↦ g (u + t) * Real.cot (t / 2)) {t : ℝ | η < |t| ∧ |t| < Real.pi}) :
    HasPeriodicHilbertPV (fun x ↦ f x - g x) u (L₁ - L₂) :=
  (Filter.Tendsto.sub hf hg).congr' <| (hf_int.and hg_int).mono fun _ ⟨hfi, hgi⟩ ↦ by
    simp only [periodicHilbertPVTrunc_def, sub_mul]; rw [integral_sub hfi hgi, mul_sub]

/-- Congruence of `HasPeriodicHilbertPV` under almost-everywhere equality on `ℝ`. -/
theorem HasPeriodicHilbertPV.congr_ae {f g : ℝ → ℝ} {u L : ℝ}
    (hf : HasPeriodicHilbertPV f u L) (hfg : f =ᵐ[volume] g) : HasPeriodicHilbertPV g u L := by
  have hshift := (measurePreserving_add_left volume u).quasiMeasurePreserving.ae_eq_comp hfg
  refine hf.congr fun η ↦ ?_; simp only [periodicHilbertPVTrunc_def]; congr 1
  exact integral_congr_ae (ae_restrict_of_ae (hshift.mono fun t (ht : f (u + t) = g (u + t)) ↦ by
    dsimp only; rw [ht]))

private lemma periodicHilbertPVTrunc_periodic_add {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (u : ℝ) :
    periodicHilbertPVTrunc f (u + 2 * Real.pi) = periodicHilbertPVTrunc f u := by
  funext η; simp only [periodicHilbertPVTrunc_def]; congr 2; ext t; rw [add_right_comm, hf (u + t)]

/-- Periodicity of `HasPeriodicHilbertPV` under `2π`-periodicity of `f`. -/
theorem HasPeriodicHilbertPV.periodic_add {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi))
    (u L : ℝ) : HasPeriodicHilbertPV f (u + 2 * Real.pi) L ↔ HasPeriodicHilbertPV f u L := by
  simp only [hasPeriodicHilbertPV_def, periodicHilbertPVTrunc_periodic_add hf u]

/-- For a `2π`-periodic function `f`, `periodicHilbertPV f` is `2π`-periodic. -/
theorem periodic_periodicHilbertPV {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (periodicHilbertPV f) (2 * Real.pi) := fun u ↦ by
  simp only [periodicHilbertPV_def, periodicHilbertPVTrunc_periodic_add hf u]

private lemma periodicHilbertPVTrunc_neg_arg (f : ℝ → ℝ) (u η : ℝ) :
    periodicHilbertPVTrunc f (-u) η = -(2 * Real.pi)⁻¹ *
      ∫ t in {t : ℝ | η < |t| ∧ |t| < Real.pi}, f (-(u + t)) * Real.cot (t / 2) := by
  rw [periodicHilbertPVTrunc_def]
  have heq := integral_set_neg_eq (measurableSet_annulus_abs_lt η) (fun t ↦ by simp [abs_neg])
    fun t ↦ f (-(u + t)) * Real.cot (t / 2)
  rw [show (fun t : ℝ ↦ f (-(u + -t)) * Real.cot (-t / 2)) =
      fun t : ℝ ↦ -(f (-u + t) * Real.cot (t / 2)) from funext fun t ↦ by
    rw [show -(u + -t) = -u + t by ring, neg_div, real_cot_neg]; ring, integral_neg] at heq
  rw [show ∫ t in {t : ℝ | η < |t| ∧ |t| < Real.pi}, f (-u + t) * Real.cot (t / 2) =
      -(∫ t in {t : ℝ | η < |t| ∧ |t| < Real.pi}, f (-(u + t)) * Real.cot (t / 2)) by linarith]
  ring

/-- An even function has odd periodic Hilbert principal value. -/
theorem HasPeriodicHilbertPV.neg_arg_of_even {f : ℝ → ℝ} (hf : Function.Even f) {u L : ℝ}
    (h : HasPeriodicHilbertPV f u L) : HasPeriodicHilbertPV f (-u) (-L) :=
  (Filter.Tendsto.neg h).congr fun η ↦ by
    rw [periodicHilbertPVTrunc_neg_arg, periodicHilbertPVTrunc_def]; simp_rw [hf _]; ring

/-- An odd function has even periodic Hilbert principal value. -/
theorem HasPeriodicHilbertPV.neg_arg_of_odd {f : ℝ → ℝ} (hf : Function.Odd f) {u L : ℝ}
    (h : HasPeriodicHilbertPV f u L) : HasPeriodicHilbertPV f (-u) L :=
  h.congr fun η ↦ by
    rw [periodicHilbertPVTrunc_neg_arg, periodicHilbertPVTrunc_def]
    simp_rw [hf _, neg_mul, integral_neg]; ring

end PeriodicHilbertPV

/-! ### 3. Smooth Periodic Correction Integral and Decomposition on `(-π, π)` -/

section CorrectionAndDecomp

/-- Smooth periodic correction integral on `(-π, π)`:
`periodicHilbertCorrection f u = (1 / π) * ∫ y in Ioo (-π) π, f y * cotHalfSubInv (y - u)`. -/
@[expose] noncomputable def periodicHilbertCorrection (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ y in Ioo (-Real.pi) Real.pi, f y * cotHalfSubInv (y - u)

/-- Definitional expansion of `PaperLib.MeasureTheory.periodicHilbertCorrection`. -/
theorem periodicHilbertCorrection_def (f : ℝ → ℝ) (u : ℝ) :
    periodicHilbertCorrection f u =
      (1 / Real.pi) * ∫ y in Ioo (-Real.pi) Real.pi, f y * cotHalfSubInv (y - u) := rfl

private lemma cotHalfSubInv_iteratedDeriv_smooth (m : ℕ) :
    ContinuousOn (iteratedDeriv m cotHalfSubInv) (Ioo (-(2 * Real.pi)) (2 * Real.pi)) ∧
      DifferentiableOn ℝ (iteratedDeriv m cotHalfSubInv)
        (Ioo (-(2 * Real.pi)) (2 * Real.pi)) := by
  have heq : EqOn (iteratedDerivWithin m cotHalfSubInv (Ioo (-(2 * Real.pi)) (2 * Real.pi)))
      (iteratedDeriv m cotHalfSubInv) (Ioo (-(2 * Real.pi)) (2 * Real.pi)) :=
    iteratedDerivWithin_of_isOpen isOpen_Ioo
  exact ⟨(contDiffOn_cotHalfSubInv.continuousOn_iteratedDerivWithin (mod_cast le_top)
      isOpen_Ioo.uniqueDiffOn).congr fun _ hz ↦ (heq hz).symm,
    (contDiffOn_cotHalfSubInv.differentiableOn_iteratedDerivWithin
      (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top m))
      isOpen_Ioo.uniqueDiffOn).congr fun _ hz ↦ (heq hz).symm⟩

private lemma periodicHilbertCorrection_hasDerivAt_aux {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo (-Real.pi) Real.pi)) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < Real.pi) :
    let J : ℕ → ℝ → ℝ := fun k u ↦ ∫ y in Ioo (-Real.pi) Real.pi,
      f y * ((-1 : ℝ) ^ k * iteratedDeriv k cotHalfSubInv (y - u))
    ∀ (k : ℕ) (u₀ : ℝ), u₀ ∈ Ioo (-r) r → HasDerivAt (J k) (J (k + 1) u₀) u₀ := by
  intro J k u₀ hu₀
  set K : Set ℝ := Icc (-(Real.pi + r)) (Real.pi + r)
  have hKU : K ⊆ Ioo (-(2 * Real.pi)) (2 * Real.pi) := fun _ hz ↦
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hsub_mem : ∀ u ∈ Ioo (-r) r, ∀ y ∈ Ioo (-Real.pi) Real.pi, y - u ∈ K := fun _ hu _ hy ↦
    ⟨by linarith [hy.1, hu.2], by linarith [hy.2, hu.1]⟩
  have hm_meas : ∀ (m : ℕ) (u : ℝ), u ∈ Ioo (-r) r →
      AEStronglyMeasurable
        (fun y : ℝ ↦ f y * ((-1 : ℝ) ^ m * iteratedDeriv m cotHalfSubInv (y - u)))
        (volume.restrict (Ioo (-Real.pi) Real.pi)) := fun m u hu ↦
    hf.aestronglyMeasurable.mul
      ((continuousOn_const.mul ((cotHalfSubInv_iteratedDeriv_smooth m).1.comp
        (continuousOn_id.sub continuousOn_const) fun y hy ↦ hKU (hsub_mem u hu y hy)))
        |>.aestronglyMeasurable measurableSet_Ioo)
  have hbd : ∀ m : ℕ, ∃ M : ℝ, ∀ z ∈ K, |iteratedDeriv m cotHalfSubInv z| ≤ M := fun m ↦ by
    obtain ⟨z₀, -, hz₀⟩ := isCompact_Icc.exists_isMaxOn
      ⟨0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
      (continuous_abs.comp_continuousOn ((cotHalfSubInv_iteratedDeriv_smooth m).1.mono hKU))
    exact ⟨|iteratedDeriv m cotHalfSubInv z₀|, fun _ hz ↦ hz₀ hz⟩
  obtain ⟨Mk, hMk⟩ := hbd k; obtain ⟨Mk1, hMk1⟩ := hbd (k + 1)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioo (-Real.pi) Real.pi)) (s := Ioo (-r) r) (x₀ := u₀)
    (F := fun u y ↦ f y * ((-1 : ℝ) ^ k * iteratedDeriv k cotHalfSubInv (y - u)))
    (F' := fun u y ↦ f y * ((-1 : ℝ) ^ (k + 1) * iteratedDeriv (k + 1) cotHalfSubInv (y - u)))
    (bound := fun y ↦ |f y| * Mk1) (isOpen_Ioo.mem_nhds hu₀)
    (eventually_of_mem (isOpen_Ioo.mem_nhds hu₀) fun u hu ↦ hm_meas k u hu)
    ((hf.norm.mul_const Mk).mono' (hm_meas k u₀ hu₀) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hMk _ (hsub_mem u₀ hu₀ y hy)) (abs_nonneg _)))
    (hm_meas (k + 1) u₀ hu₀)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy u hu
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact mul_le_mul_of_nonneg_left (hMk1 _ (hsub_mem u hu y hy)) (abs_nonneg _))
    (hf.norm.mul_const Mk1) ?_).2
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy u hu
  have hd_sub : HasDerivAt (fun x : ℝ ↦ iteratedDeriv k cotHalfSubInv (y - x))
      (iteratedDeriv (k + 1) cotHalfSubInv (y - u) * (-1)) u := by
    rw [iteratedDeriv_succ]
    simpa [Function.comp_def] using ((cotHalfSubInv_iteratedDeriv_smooth k).2.differentiableAt
      (isOpen_Ioo.mem_nhds (hKU (hsub_mem u hu y hy)))).hasDerivAt.comp u
      ((hasDerivAt_id u).const_sub y)
  convert (hd_sub.const_mul ((-1 : ℝ) ^ k)).const_mul (f y) using 1; rw [pow_succ]; ring

/-- If `f` is integrable on `(-π, π)`, then `periodicHilbertCorrection f` is $C^\infty$-smooth on
the open interval `(-π, π)`. -/
theorem contDiffOn_periodicHilbertCorrection {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo (-Real.pi) Real.pi)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (periodicHilbertCorrection f) (Ioo (-Real.pi) Real.pi) := by
  intro u hu
  set r : ℝ := (|u| + Real.pi) / 2
  have hu_abs : |u| < Real.pi := abs_lt.mpr hu
  have hr₀ : 0 < r := by positivity
  have hr₁ : r < Real.pi := by dsimp [r]; linarith
  have hur : u ∈ Ioo (-r) r := mem_Ioo.mpr (abs_lt.mp (by dsimp [r]; linarith [abs_nonneg u]))
  set J : ℕ → ℝ → ℝ := fun k x ↦
    ∫ y in Ioo (-Real.pi) Real.pi, f y * ((-1 : ℝ) ^ k * iteratedDeriv k cotHalfSubInv (y - x))
  have hstep := periodicHilbertCorrection_hasDerivAt_aux hf hr₀ hr₁
  have hiter : ∀ k : ℕ, EqOn (iteratedDerivWithin k (J 0) (Ioo (-r) r)) (J k) (Ioo (-r) r) := by
    intro k; induction k with
    | zero => intro _ _; simp
    | succ k ih =>
      intro x hx; rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih hx),
        derivWithin_of_isOpen isOpen_Ioo hx, (hstep k x hx).deriv]
  have hJ0 : ContDiffOn ℝ (⊤ : ℕ∞) (J 0) (Ioo (-r) r) :=
    contDiffOn_of_differentiableOn_deriv fun k _ ↦ DifferentiableOn.congr
      (fun x hx ↦ (hstep k x hx).differentiableAt.differentiableWithinAt) fun x hx ↦ hiter k hx
  have hrew : periodicHilbertCorrection f = fun x ↦ (1 / Real.pi) * J 0 x :=
    funext fun _ ↦ by simp [periodicHilbertCorrection_def, J]
  rw [hrew]
  exact ((contDiffOn_const.mul hJ0).contDiffAt (isOpen_Ioo.mem_nhds hur)).contDiffWithinAt

private lemma Ioo_neg_pi_pi_symm (y : ℝ) :
    -y ∈ Ioo (-Real.pi) Real.pi ↔ y ∈ Ioo (-Real.pi) Real.pi := by
  simp only [mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- An even function produces an odd smooth correction `periodicHilbertCorrection f`. -/
theorem periodicHilbertCorrection_neg_of_even {f : ℝ → ℝ} (hf : Function.Even f) (u : ℝ) :
    periodicHilbertCorrection f (-u) = -periodicHilbertCorrection f u := by
  simp only [periodicHilbertCorrection_def, ← mul_neg]; congr 1
  have heq := integral_set_neg_eq measurableSet_Ioo Ioo_neg_pi_pi_symm
    fun y ↦ f y * cotHalfSubInv (y - u)
  rw [show (fun y : ℝ ↦ f (-y) * cotHalfSubInv (-y - u)) =
      fun y : ℝ ↦ -(f y * cotHalfSubInv (y - -u)) from funext fun y ↦ by
    rw [hf y, show -y - u = -(y - -u) by ring, cotHalfSubInv_neg, mul_neg], integral_neg] at heq
  linarith

/-- An odd function produces an even smooth correction `periodicHilbertCorrection f`. -/
theorem periodicHilbertCorrection_neg_of_odd {f : ℝ → ℝ} (hf : Function.Odd f) (u : ℝ) :
    periodicHilbertCorrection f (-u) = periodicHilbertCorrection f u := by
  simp only [periodicHilbertCorrection_def]; congr 1
  have heq := integral_set_neg_eq measurableSet_Ioo Ioo_neg_pi_pi_symm
    fun y ↦ f y * cotHalfSubInv (y - u)
  have hrew : (fun y : ℝ ↦ f (-y) * cotHalfSubInv (-y - u)) =
      fun y : ℝ ↦ f y * cotHalfSubInv (y - -u) := funext fun y ↦ by
    rw [hf y, show -y - u = -(y - -u) by ring, cotHalfSubInv_neg, neg_mul_neg]
  rwa [hrew] at heq

private lemma periodic_intervalIntegrable_Ioo {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_int : IntegrableOn f (Ioo (-Real.pi) Real.pi))
    (a b : ℝ) : IntervalIntegrable f volume a b :=
  hf_per.intervalIntegrable Real.two_pi_pos.ne' (by
    rw [show (-Real.pi) + 2 * Real.pi = Real.pi by ring]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])).mpr
      ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hf_int)) a b

private lemma intervalIntegrable_mul_cot_half_sub {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_int : IntegrableOn f (Ioo (-Real.pi) Real.pi))
    (u η a b : ℝ) (hη : 0 < η) (hab : a ≤ b)
    (hbd : ∀ y ∈ Icc a b, η ≤ |y - u| ∧ |y - u| < 2 * Real.pi) :
    IntervalIntegrable (fun y : ℝ ↦ f y * Real.cot ((y - u) / 2)) volume a b := by
  refine (periodic_intervalIntegrable_Ioo hf_per hf_int a b).mul_continuousOn ?_
  simpa [sub_eq_add_neg] using TauCeti.continuousOn_cot_half_add (h := -u) (a := a) (b := b)
    fun y hy ↦ by
      rw [uIcc_of_le hab] at hy
      simpa [sub_eq_add_neg] using And.intro (lt_of_lt_of_le hη (hbd y hy).1) (hbd y hy).2

private lemma setIntegral_Ioo_union_Ioo {g : ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hi1 : IntervalIntegrable g volume a b) (hi2 : IntervalIntegrable g volume c d) :
    ∫ t in Ioo a b ∪ Ioo c d, g t = (∫ t in a..b, g t) + ∫ t in c..d, g t := by
  rw [setIntegral_union (Set.disjoint_left.2 fun _ h1 h2 ↦ by linarith [h1.2, h2.1])
      measurableSet_Ioo
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hi1 |>.mono_set Ioo_subset_Ioc_self)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).mp hi2 |>.mono_set Ioo_subset_Ioc_self),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hcd]

private lemma intervalIntegral_split_mid {H : ℝ → ℝ} {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b)
    (hH : IntervalIntegrable H volume a b) :
    (∫ y in a..m, H y) + ∫ y in m..b, H y = ∫ y in a..b, H y :=
  intervalIntegral.integral_add_adjacent_intervals
    (hH.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le (ham.trans hmb)]; exact ⟨le_rfl, ham.trans hmb⟩)
      (by rw [uIcc_of_le (ham.trans hmb)]; exact ⟨ham, hmb⟩)))
    (hH.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (ham.trans hmb)]; exact ⟨ham, hmb⟩)
      (by rw [uIcc_of_le (ham.trans hmb)]; exact ⟨ham.trans hmb, le_rfl⟩)))

private lemma measurableSet_gt_abs_sub (u η : ℝ) : MeasurableSet {y : ℝ | η < |u - y|} :=
  (isOpen_lt continuous_const (continuous_abs.comp (continuous_const.sub continuous_id)))
    |>.measurableSet

private lemma integral_periodicHilbert_change_var {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_int : IntegrableOn f (Ioo (-Real.pi) Real.pi))
    {u η : ℝ} (hu : u ∈ Ioo (-Real.pi) Real.pi) (hη₀ : 0 < η) (hη₁ : η < Real.pi - |u|) :
    ∫ t in {t : ℝ | η < |t| ∧ |t| < Real.pi}, f (u + t) * Real.cot (t / 2) =
      ∫ y in {y : ℝ | y ∈ Ioo (-Real.pi) Real.pi ∧ η < |u - y|}, f y * Real.cot ((y - u) / 2) := by
  set H : ℝ → ℝ := fun y ↦ f y * Real.cot ((y - u) / 2)
  have hH_per : Function.Periodic H (2 * Real.pi) := fun y ↦ by
    dsimp only [H]
    rw [hf_per y, show (y + 2 * Real.pi - u) / 2 = (y - u) / 2 + Real.pi by ring, real_cot_add_pi]
  have hu_abs : |u| < Real.pi := abs_lt.mpr hu
  have hm1 : u - Real.pi ≤ u - η := by linarith [abs_nonneg u]
  have hp1 : u + η ≤ u + Real.pi := by linarith [abs_nonneg u]
  have hm2 : -Real.pi ≤ u - η := by linarith [abs_lt.mp (by linarith [hu_abs] : |u| < Real.pi - η)]
  have hp2 : u + η ≤ Real.pi := by linarith [abs_lt.mp (by linarith [hu_abs] : |u| < Real.pi - η)]
  have hH_neg1 := intervalIntegrable_mul_cot_half_sub hf_per hf_int u η _ _ hη₀ hm1 fun y hy ↦ by
    rw [abs_of_nonpos (by linarith [hy.2])]
    exact ⟨by linarith [hy.2], by linarith [hy.1, Real.pi_pos]⟩
  have hH_pos1 := intervalIntegrable_mul_cot_half_sub hf_per hf_int u η _ _ hη₀ hp1 fun y hy ↦ by
    rw [abs_of_nonneg (by linarith [hy.1])]
    exact ⟨by linarith [hy.1], by linarith [hy.2, Real.pi_pos]⟩
  have hH_neg2 := intervalIntegrable_mul_cot_half_sub hf_per hf_int u η _ _ hη₀ hm2 fun y hy ↦ by
    rw [abs_of_nonpos (by linarith [hy.2])]; exact ⟨by linarith [hy.2], by linarith [hy.1, hu.2]⟩
  have hH_pos2 := intervalIntegrable_mul_cot_half_sub hf_per hf_int u η _ _ hη₀ hp2 fun y hy ↦ by
    rw [abs_of_nonneg (by linarith [hy.1])]; exact ⟨by linarith [hy.1], by linarith [hy.2, hu.1]⟩
  have hLHS_set : {t : ℝ | η < |t| ∧ |t| < Real.pi} = Ioo (-Real.pi) (-η) ∪ Ioo η Real.pi := by
    ext t; simp only [mem_ofPred_eq, mem_union, mem_Ioo, abs_lt]
    rcases lt_or_ge t 0 with ht | ht <;> simp [abs_of_neg, abs_of_nonneg, ht] <;> grind
  have hRHS_set : {y : ℝ | y ∈ Ioo (-Real.pi) Real.pi ∧ η < |u - y|} =
      Ioo (-Real.pi) (u - η) ∪ Ioo (u + η) Real.pi := by
    ext y; simp only [mem_ofPred_eq, mem_union, mem_Ioo]
    rcases le_or_gt y u with hy | hy
    · rw [abs_of_nonneg (sub_nonneg.mpr hy)]
      exact ⟨fun ⟨⟨h1, _⟩, _⟩ ↦ Or.inl ⟨h1, by linarith⟩,
        fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ ⟨⟨h1, by linarith [hu.2]⟩, by linarith⟩)
          (fun ⟨_, _⟩ ↦ by linarith)⟩
    · rw [abs_of_neg (sub_neg.mpr hy)]
      exact ⟨fun ⟨⟨_, h2⟩, _⟩ ↦ Or.inr ⟨by linarith, h2⟩,
        fun h ↦ h.elim (fun ⟨_, _⟩ ↦ by linarith)
          (fun ⟨_, h2⟩ ↦ ⟨⟨by linarith [hu.1], h2⟩, by linarith⟩)⟩
  have hLHS_eq : ∫ t in {t : ℝ | η < |t| ∧ |t| < Real.pi}, f (u + t) * Real.cot (t / 2) =
      (∫ y in (u - Real.pi)..(u - η), H y) + (∫ y in (u + η)..(u + Real.pi), H y) := by
    have hshift : ∀ a b : ℝ, IntervalIntegrable H volume (a + u) (b + u) →
        IntervalIntegrable (fun t ↦ f (u + t) * Real.cot (t / 2)) volume a b := fun _ _ hi ↦ by
      simpa [H, add_comm u] using hi.comp_add_right u
    rw [hLHS_set, setIntegral_Ioo_union_Ioo (by linarith) (by linarith) (by linarith)
      (hshift _ _ (by rw [show -Real.pi + u = u - Real.pi by ring,
        show -η + u = u - η by ring]; exact hH_neg1))
      (hshift _ _ (by rw [add_comm η, add_comm Real.pi]; exact hH_pos1))]
    have h1 := intervalIntegral.integral_comp_add_right H u (a := -Real.pi) (b := -η)
    have h2 := intervalIntegral.integral_comp_add_right H u (a := η) (b := Real.pi)
    have hfun : (fun x ↦ H (x + u)) = fun t ↦ f (u + t) * Real.cot (t / 2) :=
      funext fun t ↦ by simp [H, add_comm u]
    rw [hfun, show -Real.pi + u = u - Real.pi by ring, show -η + u = u - η by ring] at h1
    rw [hfun, add_comm η, add_comm Real.pi] at h2; rw [h1, h2]
  rw [hLHS_eq, hRHS_set, setIntegral_Ioo_union_Ioo hm2 (by linarith) hp2 hH_neg2 hH_pos2]
  have hshift_fn : ∀ a b : ℝ,
      ∫ y in a..b, H y = ∫ y in (a + 2 * Real.pi)..(b + 2 * Real.pi), H y := fun a b ↦ by
    simpa [intervalIntegral.integral_congr fun x _ ↦ hH_per x] using
      intervalIntegral.integral_comp_add_right H (2 * Real.pi) (a := a) (b := b)
  rcases le_total 0 u with hu0 | hu0
  · have := intervalIntegral_split_mid (m := u - Real.pi) (by linarith) hm1 hH_neg2
    have := intervalIntegral_split_mid (m := Real.pi) hp2 (by linarith) hH_pos1
    have hs := hshift_fn (-Real.pi) (u - Real.pi)
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring,
      show u - Real.pi + 2 * Real.pi = u + Real.pi by ring] at hs; linarith
  · have := intervalIntegral_split_mid (m := -Real.pi) (by linarith) hm2 hH_neg1
    have := intervalIntegral_split_mid (m := u + Real.pi) hp1 (by linarith) hH_pos2
    have hs := hshift_fn (u - Real.pi) (-Real.pi)
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring,
      show u - Real.pi + 2 * Real.pi = u + Real.pi by ring] at hs; linarith

private lemma integrableOn_div_sub_of_gt {f : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (hfS : IntegrableOn f S) {u η : ℝ} (hη : 0 < η) (hbd : ∀ y ∈ S, η ≤ |u - y|) :
    IntegrableOn (fun y : ℝ ↦ f y / (y - u)) S := by
  refine (hfS.norm.mul_const η⁻¹).mono' ((hfS.aestronglyMeasurable.aemeasurable.div
    ((continuous_id.sub continuous_const).measurable.aemeasurable)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hS] with y hy
  rw [Real.norm_eq_abs, abs_div, Real.norm_eq_abs, div_eq_mul_inv, abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hη (hbd y hy)) (abs_nonneg _)

private lemma integrable_indicator_mul_cotHalfSubInv {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Ioo (-Real.pi) Real.pi)) {u : ℝ} (hu : u ∈ Ioo (-Real.pi) Real.pi) :
    Integrable ((Ioo (-Real.pi) Real.pi).indicator fun y : ℝ ↦ f y * cotHalfSubInv (y - u))
      volume := by
  rw [integrable_indicator_iff measurableSet_Ioo]
  set K : Set ℝ := Icc (-(Real.pi + |u|)) (Real.pi + |u|)
  have hKU : K ⊆ Ioo (-(2 * Real.pi)) (2 * Real.pi) := fun _ hz ↦ by
    have := abs_lt.mpr hu; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨z₀, -, hz₀⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, ⟨by linarith [Real.pi_pos, abs_nonneg u], by linarith [Real.pi_pos, abs_nonneg u]⟩⟩
    (continuous_abs.comp_continuousOn (contDiffOn_cotHalfSubInv.continuousOn.mono hKU))
  have hsub_K : ∀ y ∈ Ioo (-Real.pi) Real.pi, y - u ∈ K := fun _ hy ↦
    ⟨by linarith [hy.1, le_abs_self u], by linarith [hy.2, neg_abs_le u]⟩
  refine (hf_int.norm.mul_const |cotHalfSubInv z₀|).mono'
    (hf_int.aestronglyMeasurable.mul
      ((contDiffOn_cotHalfSubInv.continuousOn.comp (continuousOn_id.sub continuousOn_const)
        fun y hy ↦ hKU (hsub_K y hy)).aestronglyMeasurable measurableSet_Ioo)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hz₀ (hsub_K y hy)) (abs_nonneg _)

/-- On `(-π, π)`, `HasPeriodicHilbertPV f u L` is equivalent to `HasCauchyPV` of the truncated
Hilbert kernel `1 / (y - u)` on `(-π, π)` shifted by `periodicHilbertCorrection f u`. -/
theorem hasPeriodicHilbertPV_iff_hasCauchyPV {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_int : IntegrableOn f (Ioo (-Real.pi) Real.pi))
    {u L : ℝ} (hu : u ∈ Ioo (-Real.pi) Real.pi) :
    HasPeriodicHilbertPV f u L ↔
      HasCauchyPV ((Ioo (-Real.pi) Real.pi).indicator fun y ↦ f y / (y - u)) u
        (Real.pi * (L - periodicHilbertCorrection f u)) := by
  set g : ℝ → ℝ := (Ioo (-Real.pi) Real.pi).indicator fun y ↦ f y / (y - u)
  set hcorr : ℝ → ℝ := (Ioo (-Real.pi) Real.pi).indicator fun y ↦ f y * cotHalfSubInv (y - u)
  have hcorr_int := integrable_indicator_mul_cotHalfSubInv hf_int hu
  have hcorr_lim : Tendsto (fun η ↦ (1 / Real.pi) * cauchyPVTrunc hcorr u η)
      (𝓝[>] 0) (𝓝 (periodicHilbertCorrection f u)) := by
    have hpv := HasCauchyPV.of_integrable hcorr_int u
    rw [hasCauchyPV_def, integral_indicator measurableSet_Ioo] at hpv
    simpa [periodicHilbertCorrection_def] using hpv.const_mul (1 / Real.pi)
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), periodicHilbertPVTrunc f u η =
      (1 / Real.pi) * cauchyPVTrunc g u η + (1 / Real.pi) * cauchyPVTrunc hcorr u η := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr (abs_lt.mpr hu))] with η hη
    rw [periodicHilbertPVTrunc_def, integral_periodicHilbert_change_var hf_per hf_int hu hη.1 hη.2,
      cauchyPVTrunc_def, cauchyPVTrunc_def]
    set S : Set ℝ := Ioo (-Real.pi) Real.pi ∩ {y : ℝ | η < |u - y|}
    have hS_meas : MeasurableSet S := measurableSet_Ioo.inter (measurableSet_gt_abs_sub u η)
    have hind_eq : ∀ φ : ℝ → ℝ,
        ∫ y in {y : ℝ | η < |u - y|}, (Ioo (-Real.pi) Real.pi).indicator φ y = ∫ y in S, φ y := by
      intro φ
      rw [← integral_indicator (measurableSet_gt_abs_sub u η), ← integral_indicator hS_meas]
      congr 1; funext y
      by_cases hy : y ∈ Ioo (-Real.pi) Real.pi <;> by_cases hηy : η < |u - y| <;> simp [S, hy, hηy]
    have hg_intS := integrableOn_div_sub_of_gt hS_meas (hf_int.mono_set inter_subset_left)
      hη.1 fun _ hy ↦ hy.2.le
    have hcorr_intS : IntegrableOn (fun y : ℝ ↦ f y * cotHalfSubInv (y - u)) S :=
      ((integrable_indicator_iff measurableSet_Ioo).mp hcorr_int).mono_set inter_subset_left
    have hcomb : ∫ y in S, (1 / 2) * (f y * Real.cot ((y - u) / 2)) =
        ∫ y in S, (f y / (y - u) + f y * cotHalfSubInv (y - u)) :=
      setIntegral_congr_fun hS_meas fun y hy ↦ by
        have hyu : y - u ≠ 0 := fun h0 ↦ lt_asymm hη.1 <| by
          have hy2 : η < |u - y| := hy.2; rwa [← abs_neg, neg_sub, h0, abs_zero] at hy2
        rw [cotHalfSubInv_of_ne_zero hyu]; ring
    rw [show {y : ℝ | y ∈ Ioo (-Real.pi) Real.pi ∧ η < |u - y|} = S from rfl,
      hind_eq (fun y ↦ f y / (y - u)), hind_eq (fun y ↦ f y * cotHalfSubInv (y - u)),
      show (2 * Real.pi)⁻¹ * ∫ y in S, f y * Real.cot ((y - u) / 2) =
        (1 / Real.pi) * ∫ y in S, (1 / 2) * (f y * Real.cot ((y - u) / 2)) by
          rw [integral_const_mul]; ring,
      hcomb, integral_add hg_intS hcorr_intS, mul_add]
  rw [hasPeriodicHilbertPV_def, hasCauchyPV_def]
  refine ⟨fun hL ↦ ((hL.sub hcorr_lim).const_mul Real.pi).congr'
    (hev.mono fun η hη ↦ by rw [hη]; field_simp [Real.pi_ne_zero]; ring), fun hC ↦ ?_⟩
  refine (?_ : Tendsto _ _ (𝓝 L)).congr' (hev.mono fun _ h ↦ h.symm)
  convert (hC.const_mul (1 / Real.pi)).add hcorr_lim using 2; field_simp [Real.pi_ne_zero]; ring

/-- Decomposition of `periodicHilbertPV f u` on `(-π, π)` into `cauchyPV` plus
`periodicHilbertCorrection f u`. -/
theorem periodicHilbertPV_eq_cauchyPV_add_correction {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_int : IntegrableOn f (Ioo (-Real.pi) Real.pi))
    {u L : ℝ} (hu : u ∈ Ioo (-Real.pi) Real.pi) (hL : HasPeriodicHilbertPV f u L) :
    periodicHilbertPV f u =
      (1 / Real.pi) * cauchyPV ((Ioo (-Real.pi) Real.pi).indicator fun y ↦ f y / (y - u)) u +
        periodicHilbertCorrection f u := by
  have hC := (hasPeriodicHilbertPV_iff_hasCauchyPV hf_per hf_int hu).mp hL
  rw [hL.periodicHilbertPV_eq, hC.cauchyPV_eq]; field_simp [Real.pi_ne_zero]; ring

/-- Exact Mittag-Leffler series convergence formulation of `periodicHilbertPV` on `(-π, π)`. -/
theorem tendsto_periodicHilbert_series {f : ℝ → ℝ} (hf_per : Function.Periodic f (2 * Real.pi))
    (hf_int : IntegrableOn f (Ioo (-Real.pi) Real.pi)) {u L : ℝ}
    (hu : u ∈ Ioo (-Real.pi) Real.pi) (hL : HasPeriodicHilbertPV f u L) :
    Tendsto (fun N : ℕ ↦ (1 / Real.pi) *
      (cauchyPV ((Ioo (-Real.pi) Real.pi).indicator fun y ↦ f y / (y - u)) u +
        ∑ n ∈ Finset.Icc 1 N, ∫ y in Ioo (-Real.pi) Real.pi,
          (f y / (y - u + 2 * Real.pi * n) + f y / (y - u - 2 * Real.pi * n)))) atTop (𝓝 L) := by
  set R : ℝ := Real.pi + |u|
  have hu_abs : |u| < Real.pi := abs_lt.mpr hu
  have hR₀ : 0 < R := by positivity
  have hR₁ : R < 2 * Real.pi := by dsimp [R]; linarith
  let F : ℕ+ → ℝ → ℝ := fun n y ↦
    f y / (y - u + 2 * Real.pi * n) + f y / (y - u - 2 * Real.pi * n)
  let b : ℕ+ → ℝ := fun n ↦ 2 * R / ((2 * Real.pi * n) ^ 2 - R ^ 2)
  have hb_sum : Summable b := by
    set C : ℝ := 2 * R / ((2 * Real.pi) ^ 2 - R ^ 2)
    have hden_base : 0 < (2 * Real.pi) ^ 2 - R ^ 2 := by nlinarith
    refine (((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left C).comp_injective
      Subtype.val_injective).of_nonneg_of_le (fun n ↦ ?_) fun n ↦ ?_
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast n.pos
      have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      exact div_nonneg (by positivity) (by nlinarith [sq_nonneg R])
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast n.pos
      have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by nlinarith [sq_nonneg R] :
          ((2 * Real.pi) ^ 2 - R ^ 2) * (n : ℝ) ^ 2 ≤ (2 * Real.pi * n) ^ 2 - R ^ 2)).trans_eq ?_
      change 2 * R / (((2 * Real.pi) ^ 2 - R ^ 2) * (n : ℝ) ^ 2) = C * (((n : ℕ) : ℝ) ^ 2)⁻¹
      dsimp only [C]; rw [← div_div, div_eq_mul_inv]
  have hhasSum : HasSum (fun n : ℕ+ ↦ ∫ y in Ioo (-Real.pi) Real.pi, F n y)
      (∫ y in Ioo (-Real.pi) Real.pi, f y * cotHalfSubInv (y - u)) := by
    refine hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioo (-Real.pi) Real.pi))
      (fun n y ↦ |f y| * b n) (fun n ↦
        ((hf_int.aestronglyMeasurable.aemeasurable.div
          (by fun_prop : Continuous _).measurable.aemeasurable).aestronglyMeasurable).add
          ((hf_int.aestronglyMeasurable.aemeasurable.div
          (by fun_prop : Continuous _).measurable.aemeasurable).aestronglyMeasurable))
      (fun n ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        rw [Real.norm_eq_abs, show F n y =
            f y * (1 / ((y - u) + 2 * Real.pi * n) + 1 / ((y - u) - 2 * Real.pi * n)) by
            dsimp [F]; ring, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_cotHalfSubInv_term_le hR₀ hR₁ ((abs_sub y u).trans (by linarith [abs_lt.mpr hy])) n)
          (abs_nonneg _))
      (Eventually.of_forall fun y ↦ hb_sum.mul_left |f y|)
      (by simp_rw [tsum_mul_left, mul_comm |f _|]; exact hf_int.norm.const_mul _)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
          rw [show (fun n : ℕ+ ↦ F n y) = fun n : ℕ+ ↦
              f y * (1 / ((y - u) + 2 * Real.pi * n) + 1 / ((y - u) - 2 * Real.pi * n)) from
            funext fun _ ↦ by dsimp [F]; ring]
          exact (hasSum_cotHalfSubInv ⟨by linarith [hy.1, hu.2], by linarith [hy.2, hu.1]⟩).mul_left
            (f y))
  let e : ℕ ≃ ℕ+ := ⟨fun k ↦ ⟨k + 1, Nat.succ_pos k⟩, fun n ↦ (n : ℕ) - 1, fun _ ↦ rfl,
    fun n ↦ Subtype.ext (Nat.sub_add_cancel n.pos)⟩
  have hhasSum_nat := (e.hasSum_iff.mpr hhasSum).tendsto_sum_nat
  have hp := periodicHilbertPV_eq_cauchyPV_add_correction hf_per hf_int hu hL
  rw [hL.periodicHilbertPV_eq, periodicHilbertCorrection_def] at hp
  rw [show L = (1 / Real.pi) *
      (cauchyPV ((Ioo (-Real.pi) Real.pi).indicator fun y ↦ f y / (y - u)) u +
        ∫ y in Ioo (-Real.pi) Real.pi, f y * cotHalfSubInv (y - u)) by linarith]
  refine ((hhasSum_nat.const_add _).const_mul (1 / Real.pi)).congr fun N ↦ ?_
  congr 2; rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    show Order.succ N - 1 = N from rfl]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : (((e k : ℕ+) : ℕ) : ℝ) = ((1 + k : ℕ) : ℝ) := by exact_mod_cast Nat.add_comm k 1
  dsimp only [Function.comp_apply, F]; rw [hk]

private lemma hasPeriodicHilbertPV_of_differentiableAt_zero {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_int : IntegrableOn f (Ioo (-Real.pi) Real.pi))
    (hf_meas : AEStronglyMeasurable f volume) (hf_diff : DifferentiableAt ℝ f 0) :
    ∃ L : ℝ, HasPeriodicHilbertPV f 0 L := by
  have h0_mem : (0 : ℝ) ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
  have hbound_nhds : ∀ᶠ y in 𝓝 (0 : ℝ), |f y - f 0| ≤ (|deriv f 0| + 1) * |0 - y| := by
    filter_upwards [(hf_diff.hasDerivAt.isLittleO).bound (by positivity : (0 : ℝ) < 1)] with y hy
    have hy1 : |f y - f 0 - (y - 0) * deriv f 0| ≤ 1 * |y - 0| := by
      simpa [Real.norm_eq_abs, sub_zero, smul_eq_mul] using hy
    calc |f y - f 0| = |(f y - f 0 - (y - 0) * deriv f 0) + (y - 0) * deriv f 0| := by ring_nf
      _ ≤ 1 * |y - 0| + |y - 0| * |deriv f 0| :=
          (abs_add_le _ _).trans (add_le_add hy1 (by rw [abs_mul]))
      _ = (|deriv f 0| + 1) * |0 - y| := by rw [abs_sub_comm y 0]; ring
  obtain ⟨δ, hδ₀, hδ⟩ := Metric.eventually_nhds_iff.mp hbound_nhds
  set r : ℝ := min (Real.pi / 2) (δ / 2)
  have hr₀ : 0 < r := lt_min (half_pos Real.pi_pos) (half_pos hδ₀)
  set g : ℝ → ℝ := (Ioo (-Real.pi) Real.pi).indicator f
  have hg_meas : AEStronglyMeasurable g volume := hf_meas.indicator measurableSet_Ioo
  have hg_lip : ∃ M : ℝ, ∀ y : ℝ, |0 - y| ≤ r → |g y - g 0| ≤ M * |0 - y| := by
    refine ⟨|deriv f 0| + 1, fun y hy ↦ ?_⟩
    have hy_pi : y ∈ Ioo (-Real.pi) Real.pi := by
      have := abs_le.mp (show |y| ≤ Real.pi / 2 by simpa [abs_neg] using hy.trans (min_le_left _ _))
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hy_δ : dist y 0 < δ := by
      rw [Real.dist_eq, sub_zero]
      linarith [show |y| ≤ δ / 2 by simpa [abs_neg] using hy.trans (min_le_right _ _)]
    simp only [g, indicator_of_mem hy_pi, indicator_of_mem h0_mem]; exact hδ hy_δ
  have hg_far : IntegrableOn (fun y : ℝ ↦ g y / (0 - y)) {y : ℝ | r < |0 - y|} :=
    (integrableOn_div_sub_of_gt (measurableSet_gt_abs_sub 0 r)
      ((integrable_indicator_iff measurableSet_Ioo).mpr hf_int).integrableOn hr₀
      fun _ hy ↦ hy.le).neg.congr_fun
      (fun _ _ ↦ by dsimp only [Pi.neg_apply, g]; rw [sub_zero, zero_sub, div_neg])
      (measurableSet_gt_abs_sub 0 r)
  have hpv := (hasCauchyPV_div_sub_of_lipschitz hr₀ hg_meas hg_lip hg_far).neg
  have hneg_eq : (fun y : ℝ ↦ -(g y / (0 - y))) =
      (Ioo (-Real.pi) Real.pi).indicator fun y ↦ f y / (y - 0) := by
    funext y; by_cases hy : y ∈ Ioo (-Real.pi) Real.pi <;> simp [g, hy, zero_sub, div_neg]
  rw [hneg_eq] at hpv
  refine ⟨(1 / Real.pi) * -((∫ y in {y : ℝ | |0 - y| ≤ r}, (g y - g 0) / (0 - y)) +
      ∫ y in {y : ℝ | r < |0 - y|}, g y / (0 - y)) + periodicHilbertCorrection f 0, ?_⟩
  rw [hasPeriodicHilbertPV_iff_hasCauchyPV hf_per hf_int h0_mem]
  convert hpv using 2; field_simp [Real.pi_ne_zero]; ring

/-- Existence of `HasPeriodicHilbertPV f u` at every point `u` where `f` is differentiable,
for `2π`-periodic `f ∈ L¹(-π, π)`. -/
theorem hasPeriodicHilbertPV_of_differentiableAt {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_int : IntegrableOn f (Ioo (-Real.pi) Real.pi))
    (hf_meas : AEStronglyMeasurable f volume) {u : ℝ} (hf_diff : DifferentiableAt ℝ f u) :
    ∃ L : ℝ, HasPeriodicHilbertPV f u L := by
  set g : ℝ → ℝ := fun x ↦ f (x + u)
  have hg_per : Function.Periodic g (2 * Real.pi) := fun x ↦ by
    dsimp only [g]; rw [add_right_comm, hf_per]
  have hg_int : IntegrableOn g (Ioo (-Real.pi) Real.pi) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mp
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])).mp (by
        simpa [g] using (periodic_intervalIntegrable_Ioo hf_per hf_int (-Real.pi + u)
          (Real.pi + u)).comp_add_right u))
  obtain ⟨L, hL⟩ := hasPeriodicHilbertPV_of_differentiableAt_zero hg_per hg_int
    (hf_meas.comp_measurePreserving (measurePreserving_add_right volume u))
    ((by rwa [zero_add] : DifferentiableAt ℝ f (0 + u)).comp 0 ((differentiableAt_id).add_const u))
  have htrunc : periodicHilbertPVTrunc g 0 = periodicHilbertPVTrunc f u := by
    funext η; simp only [periodicHilbertPVTrunc_def, g, zero_add]; congr 2; ext t; rw [add_comm]
  exact ⟨L, by rwa [hasPeriodicHilbertPV_def, htrunc] at hL⟩

end CorrectionAndDecomp

/-! ### 4. Bridge to `TauCeti.PeriodicHolderSpace.periodicHilbertFun` -/

section HolderBridge

private lemma periodicHilbertFun_eq {β : ℝ≥0}
    (u : TauCeti.PeriodicHolderSpace (2 * Real.pi) β ℝ) (θ : ℝ) :
    TauCeti.PeriodicHolderSpace.periodicHilbertFun u θ =
      (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, (u (θ - t) - u θ) * Real.cot (t / 2) := rfl

/-- For every `β > 0`, every `u : PeriodicHolderSpace (2 * π) β ℝ`, and every `θ : ℝ`,
the pointwise periodic Hilbert principal value exists and equals `-periodicHilbertFun u θ`. -/
theorem hasPeriodicHilbertPV_of_periodicHolder {β : ℝ≥0} (hβ : 0 < β)
    (u : TauCeti.PeriodicHolderSpace (2 * Real.pi) β ℝ) (θ : ℝ) :
    HasPeriodicHilbertPV u θ (-TauCeti.PeriodicHolderSpace.periodicHilbertFun u θ) := by
  set g : ℝ → ℝ := fun t ↦ (u (θ + t) - u θ) * Real.cot (t / 2)
  have hg_int : IntegrableOn g (Ioo (-Real.pi) Real.pi) := by
    have hioc' := ((IntervalIntegrable.iff_comp_neg).mp
      (TauCeti.PeriodicHolderSpace.intervalIntegrable_hilbertKernel hβ u θ le_rfl le_rfl
        (by linarith [Real.pi_pos]))).symm
    rw [neg_neg] at hioc'
    refine ((integrableOn_Ioc_iff_integrableOn_Ioo).mp
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])).mp
        hioc')).neg.congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
    dsimp only [Pi.neg_apply, g]; rw [sub_neg_eq_add, neg_div, real_cot_neg]; ring
  have hpv_g :=
    HasCauchyPV.of_integrable ((integrable_indicator_iff measurableSet_Ioo).mpr hg_int) 0
  rw [hasCauchyPV_def, integral_indicator measurableSet_Ioo] at hpv_g
  have htrunc_eq : ∀ᶠ η in 𝓝[>] (0 : ℝ), periodicHilbertPVTrunc u θ η =
      (2 * Real.pi)⁻¹ * cauchyPVTrunc ((Ioo (-Real.pi) Real.pi).indicator g) 0 η := by
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    set S : Set ℝ := {t : ℝ | η < |t| ∧ |t| < Real.pi}
    have hS_meas := measurableSet_annulus_abs_lt η
    have hS_sub : S ⊆ Ioo (-Real.pi) Real.pi := fun _ ht ↦ abs_lt.mp ht.2
    have hconst_int : IntegrableOn (fun t : ℝ ↦ u θ * Real.cot (t / 2)) S := by
      have hfin : IsFiniteMeasure (volume.restrict S) :=
        ⟨by simpa using (measure_mono hS_sub).trans_lt measure_Ioo_lt_top⟩
      refine Integrable.of_bound
        ((measurable_const.mul TauCeti.measurable_cot_half).aestronglyMeasurable.mono_measure
          Measure.restrict_le_self) (|u θ| * (Real.pi * η⁻¹)) ?_
      filter_upwards [ae_restrict_mem hS_meas] with t ht
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left ((TauCeti.abs_cot_half_le ht.2.le).trans
        (mul_le_mul_of_nonneg_left (inv_anti₀ hη ht.1.le) Real.pi_pos.le)) (abs_nonneg _)
    have hc_int0 : ∫ t in S, u θ * Real.cot (t / 2) = 0 :=
      integral_set_eq_zero_of_odd hS_meas (fun t ↦ by simp)
        fun t ↦ by rw [neg_div, real_cot_neg, mul_neg]
    have hcauchy_eq : cauchyPVTrunc ((Ioo (-Real.pi) Real.pi).indicator g) 0 η = ∫ t in S, g t := by
      rw [cauchyPVTrunc_def, ← integral_indicator (measurableSet_gt_abs_sub 0 η),
        ← integral_indicator hS_meas]
      congr 1; funext t
      by_cases ht1 : η < |t| <;> by_cases ht2 : |t| < Real.pi
      · simp [ht1, ht2, abs_lt.mp ht2]
      · simp [ht1, ht2, show t ∉ Ioo (-Real.pi) Real.pi from fun h ↦ ht2 (abs_lt.mpr h)]
      · simp [ht1]
      · simp [ht1]
    rw [periodicHilbertPVTrunc_def,
      show (fun t : ℝ ↦ u (θ + t) * Real.cot (t / 2)) = fun t ↦ g t + u θ * Real.cot (t / 2) from
        funext fun _ ↦ by dsimp [g]; ring,
      integral_add (hg_int.mono_set hS_sub) hconst_int, hc_int0, add_zero, hcauchy_eq]
  have hneg_int : ∫ x in Ioo (-Real.pi) Real.pi, g x =
      -(∫ t in (-Real.pi)..Real.pi, (u (θ - t) - u θ) * Real.cot (t / 2)) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
    have heq := integral_set_neg_eq measurableSet_Ioo Ioo_neg_pi_pi_symm g
    rw [show (fun t : ℝ ↦ g (-t)) = fun t : ℝ ↦ -((u (θ - t) - u θ) * Real.cot (t / 2)) from
      funext fun t ↦ by dsimp [g]; rw [show θ + -t = θ - t by ring, neg_div, real_cot_neg]; ring,
      integral_neg] at heq; linarith
  have hlim := (hpv_g.const_mul (2 * Real.pi)⁻¹).congr' (htrunc_eq.mono fun _ h ↦ h.symm)
  rwa [hneg_int, mul_neg, ← periodicHilbertFun_eq] at hlim

/-- Pointwise identity `periodicHilbertPV u θ = -periodicHilbertFun u θ` for `β > 0`. -/
theorem periodicHilbertPV_eq_neg_periodicHilbertFun {β : ℝ≥0} (hβ : 0 < β)
    (u : TauCeti.PeriodicHolderSpace (2 * Real.pi) β ℝ) (θ : ℝ) :
    periodicHilbertPV u θ = -TauCeti.PeriodicHolderSpace.periodicHilbertFun u θ :=
  (hasPeriodicHilbertPV_of_periodicHolder hβ u θ).periodicHilbertPV_eq

/-- Action on cosine modes (`n ≥ 1`):
`HasPeriodicHilbertPV (fun t ↦ Real.cos (n * t)) θ (-Real.sin (n * θ))`. -/
theorem hasPeriodicHilbertPV_cos_mul {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    HasPeriodicHilbertPV (fun t : ℝ ↦ Real.cos ((n : ℝ) * t)) θ (-Real.sin ((n : ℝ) * θ)) := by
  have hβ0 : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hβ1 : (1 / 2 : ℝ≥0) < 1 := by norm_num
  set u := TauCeti.PeriodicHolderSpace.cosModeL hβ1.le n (1 : ℝ)
  have hmode := DFunLike.congr_fun
    (TauCeti.PeriodicHolderSpace.periodicHilbertL_cosModeL hβ0 hβ1 hn (1 : ℝ)) θ
  simp only [TauCeti.PeriodicHolderSpace.periodicHilbertL_apply,
    TauCeti.PeriodicHolderSpace.sinModeL_apply, smul_eq_mul, mul_one] at hmode
  have h := hasPeriodicHilbertPV_of_periodicHolder hβ0 u θ
  rwa [show (u : ℝ → ℝ) = fun t : ℝ ↦ Real.cos ((n : ℝ) * t) from funext fun _ ↦ by simp [u],
    hmode] at h

/-- Pointwise evaluation `periodicHilbertPV (fun t ↦ Real.cos (n * t)) θ = -Real.sin (n * θ)`. -/
theorem periodicHilbertPV_cos_mul {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    periodicHilbertPV (fun t : ℝ ↦ Real.cos ((n : ℝ) * t)) θ = -Real.sin ((n : ℝ) * θ) :=
  (hasPeriodicHilbertPV_cos_mul hn θ).periodicHilbertPV_eq

/-- Action on sine modes (`n ≥ 1`):
`HasPeriodicHilbertPV (fun t ↦ Real.sin (n * t)) θ (Real.cos (n * θ))`. -/
theorem hasPeriodicHilbertPV_sin_mul {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    HasPeriodicHilbertPV (fun t : ℝ ↦ Real.sin ((n : ℝ) * t)) θ (Real.cos ((n : ℝ) * θ)) := by
  have hβ0 : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hβ1 : (1 / 2 : ℝ≥0) < 1 := by norm_num
  set u := TauCeti.PeriodicHolderSpace.sinModeL hβ1.le n (1 : ℝ)
  have hmode := DFunLike.congr_fun
    (TauCeti.PeriodicHolderSpace.periodicHilbertL_sinModeL hβ0 hβ1 hn (1 : ℝ)) θ
  simp only [TauCeti.PeriodicHolderSpace.periodicHilbertL_apply,
    TauCeti.PeriodicHolderSpace.neg_apply,
    TauCeti.PeriodicHolderSpace.cosModeL_apply, smul_eq_mul, mul_one] at hmode
  have h := hasPeriodicHilbertPV_of_periodicHolder hβ0 u θ
  rwa [show (u : ℝ → ℝ) = fun t : ℝ ↦ Real.sin ((n : ℝ) * t) from funext fun _ ↦ by simp [u],
    hmode, neg_neg] at h

/-- Pointwise evaluation `periodicHilbertPV (fun t ↦ Real.sin (n * t)) θ = Real.cos (n * θ)`. -/
theorem periodicHilbertPV_sin_mul {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    periodicHilbertPV (fun t : ℝ ↦ Real.sin ((n : ℝ) * t)) θ = Real.cos ((n : ℝ) * θ) :=
  (hasPeriodicHilbertPV_sin_mul hn θ).periodicHilbertPV_eq

/-- Positive non-vacuity witness: `periodicHilbertPV Real.cos (π / 2) ≠ 0`. -/
theorem periodicHilbertPV_cos_one_ne_zero : periodicHilbertPV Real.cos (Real.pi / 2) ≠ 0 := by
  rw [show Real.cos = fun t : ℝ ↦ Real.cos (((1 : ℕ) : ℝ) * t) from funext fun _ ↦ by simp,
    periodicHilbertPV_cos_mul le_rfl (Real.pi / 2)]
  simp [Real.sin_pi_div_two]

/-- Negative / annihilation witness: `periodicHilbertPV (fun _ ↦ 1) u = 0`. -/
theorem periodicHilbertPV_const_one_eq_zero (u : ℝ) :
    periodicHilbertPV (fun _ : ℝ ↦ (1 : ℝ)) u = 0 := periodicHilbertPV_const 1 u

end HolderBridge

end PaperLib.MeasureTheory
